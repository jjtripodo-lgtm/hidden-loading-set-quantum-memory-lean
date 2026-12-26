module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private lemma oddComponents_ncard_eq_of_iso {V W : Type} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  let f : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map e.toHom
      invFun := SimpleGraph.ConnectedComponent.map e.symm.toHom
      left_inv := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ x => simp [SimpleGraph.ConnectedComponent.map_mk]
      right_inv := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ y => simp [SimpleGraph.ConnectedComponent.map_mk] }
  have hsupp : ∀ c : G₁.ConnectedComponent, (f c).supp = e '' c.supp := by
    intro c
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hy' : G₂.connectedComponentMk y = f c := hy
      have h := congrArg f.symm hy'
      rw [f.symm_apply_apply] at h
      simpa [f, SimpleGraph.ConnectedComponent.map_mk] using h
    · rintro ⟨x, hx, rfl⟩
      change G₂.connectedComponentMk (e x) = SimpleGraph.ConnectedComponent.map e.toHom c
      rw [← hx]
      rfl
  have hodd : ∀ c : G₁.ConnectedComponent, Odd c.supp.ncard ↔ Odd (f c).supp.ncard := by
    intro c
    rw [hsupp c, Set.ncard_image_of_injective _ e.injective]
  simp only [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ => ⟨f c, (hodd c).mp hc⟩
      invFun := fun ⟨c, hc⟩ => ⟨f.symm c, (hodd (f.symm c)).mpr (by simpa using hc)⟩
      left_inv := fun ⟨c, _⟩ => by ext; simp
      right_inv := fun ⟨c, _⟩ => by ext; simp }

private noncomputable def oddCount {V : Type} (G : SimpleGraph V) (W : Finset V) : ℕ :=
  (((⊤ : G.Subgraph).deleteVerts (W : Set V)).coe.oddComponents).ncard

private lemma natCard_deleteVerts_top {V : Type} [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts (W : Set V)).verts = Fintype.card V - W.card := by
  classical
  have hverts : ((⊤ : G.Subgraph).deleteVerts (W : Set V)).verts = (W : Set V)ᶜ := by
    ext v
    simp
  rw [hverts, Nat.card_coe_set_eq, Set.ncard_compl (W : Set V), Nat.card_eq_fintype_card,
    Set.ncard_coe_finset]

private lemma oddCount_parity {V : Type} [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    (oddCount G W : ℤ) % 2 = ((Fintype.card V : ℤ) - (W.card : ℤ)) % 2 := by
  have hodd : Odd (oddCount G W) ↔ Odd (Fintype.card V - W.card) := by
    rw [oddCount, SimpleGraph.odd_ncard_oddComponents, natCard_deleteVerts_top]
  have hW : W.card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ W
  by_cases h : Odd (oddCount G W)
  · have h' := hodd.mp h
    rw [Nat.odd_iff] at h h'
    omega
  · have h' : ¬ Odd (Fintype.card V - W.card) := mt hodd.mpr h
    rw [Nat.not_odd_iff_even, Nat.even_iff] at h h'
    omega

private def augGraph {V : Type} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr _, Sum.inl _ => True
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr a, Sum.inr b => a ≠ b
  symm := ⟨by
    rintro (u | a) (v | b) h
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | a) h
    · exact G.loopless.irrefl u h
    · exact h rfl⟩

private lemma augGraph_no_violator {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ)
    (heven : Even (Fintype.card V + d))
    (hmax : ∀ W : Finset V, oddCount G W ≤ W.card + d)
    (U : Set (V ⊕ Fin d)) :
    ¬ (augGraph G d).IsTutteViolator U := by
  classical
  rw [SimpleGraph.IsTutteViolator, not_lt]
  let G' := augGraph G d
  let H' := ((⊤ : G'.Subgraph).deleteVerts U).coe
  change H'.oddComponents.ncard ≤ U.ncard
  by_cases hmiss : ∃ a : Fin d, Sum.inr a ∉ U
  · obtain ⟨a, ha⟩ := hmiss
    let r : ((⊤ : G'.Subgraph).deleteVerts U).verts := ⟨Sum.inr a, by simp [ha]⟩
    have hpre : H'.Preconnected := by
      have hreach_r : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U).verts, H'.Reachable r x := by
        intro x
        by_cases hxr : x = r
        · subst hxr; exact SimpleGraph.Reachable.refl r
        · refine SimpleGraph.Adj.reachable ?_
          change ((⊤ : G'.Subgraph).deleteVerts U).Adj r.1 x.1
          rw [SimpleGraph.Subgraph.deleteVerts_adj]
          refine ⟨trivial, ha, trivial, x.2.2, ?_⟩
          rw [SimpleGraph.Subgraph.top_adj]
          cases hx : x.1 with
          | inl v => simp [r, G', augGraph]
          | inr b =>
            have hba : a ≠ b := by
              intro hab
              apply hxr
              ext
              simp [r, hx, hab]
            simp [r, G', augGraph, hba]
      intro x y
      exact (hreach_r x).symm.trans (hreach_r y)
    have hsub : Subsingleton H'.ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ y => exact SimpleGraph.ConnectedComponent.sound (hpre x y)
    have hle1 : H'.oddComponents.ncard ≤ 1 := by
      calc H'.oddComponents.ncard
          ≤ (Set.univ : Set H'.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Nat.card H'.ConnectedComponent := by rw [Set.ncard_univ]
        _ = Fintype.card H'.ConnectedComponent := Nat.card_eq_fintype_card
        _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    by_cases hU0 : U.ncard = 0
    · have hUempty : U = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite U)).mp hU0
      have hVeven : Even (Nat.card ((⊤ : G'.Subgraph).deleteVerts U).verts) := by
        rw [hUempty, SimpleGraph.Subgraph.deleteVerts_empty, SimpleGraph.Subgraph.verts_top,
          Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, Fintype.card_fin]
        exact heven
      have hnotodd : ¬ Odd H'.oddComponents.ncard := by
        rw [SimpleGraph.odd_ncard_oddComponents]
        exact Nat.not_odd_iff_even.mpr hVeven
      have hev : Even H'.oddComponents.ncard := Nat.not_odd_iff_even.mp hnotodd
      rw [hU0]
      rcases hev with ⟨t, ht⟩
      omega
    · omega
  · push Not at hmiss
    let W : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ U
    have hUeq : U = (Sum.inl '' (W : Set V)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
      ext x
      cases x with
      | inl v => simp [W]
      | inr a => simp [hmiss a]
    have hUcard : U.ncard = W.card + d := by
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective,
          Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_iff]
        rintro _ ⟨⟨v, _, rfl⟩, ⟨a, _, h⟩⟩
        exact Sum.inl_ne_inr h.symm
    let e : ((⊤ : G.Subgraph).deleteVerts (W : Set V)).coe ≃g H' :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨Sum.inl v, by
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, true_and] at hv ⊢
            intro hmem
            apply hv
            simp [W, hmem]⟩
        invFun := fun ⟨x, hx⟩ =>
          match x, hx with
          | Sum.inl v, hv =>
            ⟨v, by
              simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, true_and] at hv ⊢
              simpa [W] using hv⟩
          | Sum.inr a, ha =>
            absurd (hmiss a) (by
              simpa [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
                using ha)
        left_inv := fun ⟨v, hv⟩ => rfl
        right_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl v => rfl
          | inr a =>
            exact absurd (hmiss a) (by
              simpa [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
                using hx)
        map_rel_iff' := by
          rintro ⟨u, hu⟩ ⟨v, hv⟩
          have hu' : Sum.inl u ∉ U := by simpa [W] using hu.2
          have hv' : Sum.inl v ∉ U := by simpa [W] using hv.2
          change ((⊤ : G'.Subgraph).deleteVerts U).Adj (Sum.inl u) (Sum.inl v) ↔
            ((⊤ : G.Subgraph).deleteVerts (W : Set V)).Adj u v
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_adj]
          constructor
          · rintro ⟨-, -, -, -, huv⟩
            refine ⟨by rw [SimpleGraph.Subgraph.verts_top]; trivial, hu.2,
              by rw [SimpleGraph.Subgraph.verts_top]; trivial, hv.2, ?_⟩
            exact (SimpleGraph.Subgraph.top_adj (G := G)).mpr
              (show G.Adj u v from (SimpleGraph.Subgraph.top_adj (G := G')).mp huv)
          · rintro ⟨-, -, -, -, huv⟩
            refine ⟨by rw [SimpleGraph.Subgraph.verts_top]; trivial, hu',
              by rw [SimpleGraph.Subgraph.verts_top]; trivial, hv', ?_⟩
            exact (SimpleGraph.Subgraph.top_adj (G := G')).mpr
              (show G'.Adj (Sum.inl u) (Sum.inl v) from (SimpleGraph.Subgraph.top_adj (G := G)).mp huv) }
    rw [← oddComponents_ncard_eq_of_iso e, hUcard]
    exact hmax W

theorem Q1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ c : V → Option V,
      (∀ i j, G.Adj i j → c i ≠ none → c j ≠ none → c i = c j) ∧
      Fintype.card V - nu G ≤
        ∑ k : V, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2 := by
  classical
  -- Step 1: maximize deficiency defic(W) = oddCount G W - |W| over W : Finset V
  let defic : Finset V → ℤ := fun W => (oddCount G W : ℤ) - (W.card : ℤ)
  obtain ⟨W₀, -, hW₀_max⟩ := Finset.exists_max_image Finset.univ defic Finset.univ_nonempty
  have hdefic_nonneg : 0 ≤ defic W₀ := by
    calc (0 : ℤ) ≤ (oddCount G ∅ : ℤ) := Int.natCast_nonneg _
      _ = defic ∅ := by simp [defic]
      _ ≤ defic W₀ := hW₀_max ∅ (Finset.mem_univ _)
  let d : ℕ := (defic W₀).toNat
  have hd_eq : (d : ℤ) = (oddCount G W₀ : ℤ) - (W₀.card : ℤ) :=
    Int.toNat_of_nonneg hdefic_nonneg
  have hodd_W₀ : oddCount G W₀ = d + W₀.card := by omega
  have hmax : ∀ W : Finset V, oddCount G W ≤ W.card + d := by
    intro W
    have hle := hW₀_max W (Finset.mem_univ _)
    simp only [defic] at hle
    omega
  have heven : Even (Fintype.card V + d) := by
    have hpar := oddCount_parity G W₀
    rw [Nat.even_iff]
    omega
  -- Step 2-4: apply Tutte's theorem to augGraph G d
  have hno_viol : ∀ U : Set (V ⊕ Fin d), ¬ (augGraph G d).IsTutteViolator U :=
    augGraph_no_violator G d heven hmax
  obtain ⟨M', hM'⟩ := (SimpleGraph.tutte (G := augGraph G d)).mpr hno_viol
  -- Step 5: restrict M' to edges inside V
  let partner : V ⊕ Fin d → V ⊕ Fin d := fun x => (hM'.1 (hM'.2 x)).choose
  have hpadj : ∀ x, M'.Adj x (partner x) := fun x => (hM'.1 (hM'.2 x)).choose_spec.1
  have hpuniq : ∀ x y, M'.Adj x y → y = partner x :=
    fun x y hy => (hM'.1 (hM'.2 x)).choose_spec.2 y hy
  have hpinv : ∀ x, partner (partner x) = x :=
    fun x => (hpuniq (partner x) x (hpadj x).symm).symm
  have hpinj : Function.Injective partner := by
    intro x y hxy
    calc x = partner (partner x) := (hpinv x).symm
      _ = partner (partner y) := by rw [hxy]
      _ = y := hpinv y
  let M : Finset (Sym2 V) :=
    Finset.univ.filter fun e => ∃ u v : V, e = s(u, v) ∧ M'.Adj (Sum.inl u) (Sum.inl v)
  have hM_match : IsMatchingSet G M := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨u, v, rfl, huv⟩ := he
      exact huv.adj_sub
    · intro e he e' he' x hxe hxe'
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      obtain ⟨u, v, rfl, huv⟩ := he
      obtain ⟨u', v', rfl, huv'⟩ := he'
      have hx1 : ∃ y, s(u, v) = s(x, y) ∧ M'.Adj (Sum.inl x) (Sum.inl y) := by
        simp only [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact ⟨v, rfl, huv⟩
        · exact ⟨u, Sym2.eq_swap, huv.symm⟩
      have hx2 : ∃ y', s(u', v') = s(x, y') ∧ M'.Adj (Sum.inl x) (Sum.inl y') := by
        simp only [Sym2.mem_iff] at hxe'
        rcases hxe' with rfl | rfl
        · exact ⟨v', rfl, huv'⟩
        · exact ⟨u', Sym2.eq_swap, huv'.symm⟩
      obtain ⟨y, hy_eq, hy_adj⟩ := hx1
      obtain ⟨y', hy'_eq, hy'_adj⟩ := hx2
      have hyy' : y = y' := Sum.inl_injective ((hpuniq _ _ hy_adj).trans (hpuniq _ _ hy'_adj).symm)
      rw [hy_eq, hy'_eq, hyy']
  have hM_le_nu : M.card ≤ nu G := by
    refine le_csSup ?_ ⟨M, hM_match, rfl⟩
    refine ⟨Fintype.card (Sym2 V), ?_⟩
    rintro m ⟨M0, -, rfl⟩
    exact Finset.card_le_univ M0
  let SV : Finset V := Finset.univ.filter fun u => ∃ v : V, M'.Adj (Sum.inl u) (Sum.inl v)
  let SK : Finset V := Finset.univ.filter fun u => ∃ a : Fin d, M'.Adj (Sum.inl u) (Sum.inr a)
  have hV_le : Fintype.card V ≤ SV.card + SK.card := by
    have hunion : (Finset.univ : Finset V) ⊆ SV ∪ SK := by
      intro u _
      cases hp : partner (Sum.inl u) with
      | inl v =>
        refine Finset.mem_union_left _ ?_
        simp only [SV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hp ▸ hpadj (Sum.inl u)⟩
      | inr a =>
        refine Finset.mem_union_right _ ?_
        simp only [SK, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, hp ▸ hpadj (Sum.inl u)⟩
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (SV ∪ SK).card := Finset.card_le_card hunion
      _ ≤ SV.card + SK.card := Finset.card_union_le SV SK
  have hSK_le : SK.card ≤ d := by
    let s1 : Finset (V ⊕ Fin d) := SK.image (fun u => partner (Sum.inl u))
    let s2 : Finset (V ⊕ Fin d) := (Finset.univ : Finset (Fin d)).image Sum.inr
    have hsub : s1 ⊆ s2 := by
      intro x hx
      simp only [s1, Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      simp only [SK, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨a, ha⟩ := hu
      have hpa : partner (Sum.inl u) = Sum.inr a := (hpuniq _ _ ha).symm
      rw [hpa]
      exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ a)
    calc SK.card
        = s1.card := (Finset.card_image_of_injective _ (hpinj.comp Sum.inl_injective)).symm
      _ ≤ s2.card := Finset.card_le_card hsub
      _ = d := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hSV_le : SV.card ≤ 2 * M.card := by
    have hsub : SV ⊆ M.biUnion Sym2.toFinset := by
      intro u hu
      simp only [SV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨v, huv⟩ := hu
      refine Finset.mem_biUnion.mpr ⟨s(u, v), ?_, by simp⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, v, rfl, huv⟩
    calc SV.card ≤ (M.biUnion Sym2.toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e _ => by
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.toFinset_mk_eq]
            exact Finset.card_le_two
      _ = 2 * M.card := by simp [mul_comm]
  have hnu_bound : Fintype.card V ≤ 2 * nu G + d := by omega
  -- Step 6: construct coloring from W₀ and its connected components
  let H₀ := ((⊤ : G.Subgraph).deleteVerts (W₀ : Set V)).coe
  let rep : H₀.ConnectedComponent → V := fun C => C.out.val
  have hrep_inj : Function.Injective rep := by
    intro C₁ C₂ h
    have hout : C₁.out = C₂.out := Subtype.ext h
    calc C₁ = H₀.connectedComponentMk C₁.out := C₁.out_eq.symm
      _ = H₀.connectedComponentMk C₂.out := by rw [hout]
      _ = C₂ := C₂.out_eq
  let c : V → Option V := fun v =>
    if hv : v ∉ W₀ then
      some (rep (H₀.connectedComponentMk ⟨v, by simp [hv]⟩))
    else
      none
  refine ⟨c, ?_, ?_⟩
  · intro i j hij hci hcj
    have hi : i ∉ W₀ := fun h => hci (by simp [c, h])
    have hj : j ∉ W₀ := fun h => hcj (by simp [c, h])
    simp only [c, dite_eq_left hi, dite_eq_left hj, Option.some.injEq]
    apply congrArg rep
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    change ((⊤ : G.Subgraph).deleteVerts (W₀ : Set V)).Adj i j
    rw [SimpleGraph.Subgraph.deleteVerts_adj]
    exact ⟨trivial, hi, trivial, hj, hij⟩
  · have hsum_eq :
        ∑ k : V, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2 =
        ∑ C : H₀.ConnectedComponent, (C.supp.ncard + 1) / 2 := by
      let img : Finset V := Finset.univ.image rep
      have hzero : ∀ k ∈ Finset.univ, k ∉ img →
          ((Finset.univ.filter fun i => c i = some k).card + 1) / 2 = 0 := by
        intro k _ hk
        have hemp : (Finset.univ.filter fun i => c i = some k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hi
          by_cases hiv : i ∉ W₀
          · simp only [c, dite_eq_left hiv, Option.some.injEq] at hi
            apply hk
            exact Finset.mem_image.mpr ⟨H₀.connectedComponentMk ⟨i, by simp [hiv]⟩,
              Finset.mem_univ _, hi⟩
          · simp [c, hiv] at hi
        simp [hemp]
      rw [← Finset.sum_subset (Finset.subset_univ img) hzero]
      rw [Finset.sum_image (fun C₁ _ C₂ _ h => hrep_inj h)]
      refine Finset.sum_congr rfl fun C _ => ?_
      congr 1
      have hset : (Finset.univ.filter fun i => c i = some (rep C)) =
          (Subtype.val '' C.supp).toFinset := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_image]
        constructor
        · intro hi
          by_cases hiv : i ∉ W₀
          · simp only [c, dite_eq_left hiv, Option.some.injEq] at hi
            have hC : H₀.connectedComponentMk ⟨i, by simp [hiv]⟩ = C := hrep_inj hi
            exact ⟨⟨i, by simp [hiv]⟩, hC, rfl⟩
          · simp [c, hiv] at hi
        · rintro ⟨⟨j, hj⟩, hjC, rfl⟩
          have hjv : j ∉ W₀ := by
            simpa [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top] using hj
          simp only [c, dite_eq_left hjv, Option.some.injEq]
          exact congrArg rep hjC
      rw [hset, ← Set.ncard_coe_finset, Set.coe_toFinset,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have h2mul : ∀ n : ℕ, 2 * ((n + 1) / 2) = n + if Odd n then 1 else 0 := by
      intro n
      by_cases hn : Odd n
      · simp only [hn, ↓reduceIte]; obtain ⟨t, rfl⟩ := hn; omega
      · simp only [hn, ↓reduceIte]; obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hn; omega
    have hsum_twice :
        2 * ∑ C : H₀.ConnectedComponent, (C.supp.ncard + 1) / 2 =
        (∑ C : H₀.ConnectedComponent, C.supp.ncard) +
        (∑ C : H₀.ConnectedComponent, if Odd C.supp.ncard then 1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ => h2mul C.supp.ncard
    have hsum_sizes : ∑ C : H₀.ConnectedComponent, C.supp.ncard = Fintype.card V - W₀.card := by
      have hcard := natCard_deleteVerts_top G W₀
      rw [← hcard, Nat.card_eq_fintype_card]
      have huniv : (Finset.univ : Finset ((⊤ : G.Subgraph).deleteVerts (W₀ : Set V)).verts) =
          Finset.univ.biUnion fun C : H₀.ConnectedComponent => C.supp.toFinset := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_iff]
        exact ⟨H₀.connectedComponentMk x, trivial, rfl⟩
      rw [← Finset.card_univ, huniv, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      · intro C₁ _ C₂ _ hne
        exact Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent H₀ hne)
    have hsum_odds : (∑ C : H₀.ConnectedComponent, if Odd C.supp.ncard then 1 else 0) =
        oddCount G W₀ := by
      simp only [Finset.sum_boole, Nat.cast_id]
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext C; simp [SimpleGraph.oddComponents]; rfl)
    have hW₀_le : W₀.card ≤ Fintype.card V := by simpa using Finset.card_le_univ W₀
    rw [hsum_eq]
    omega

end Matching

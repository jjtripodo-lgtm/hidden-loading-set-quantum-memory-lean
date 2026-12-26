module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private def q4_E {V : Type} [Fintype V] [DecidableEq V]
    (c : V → Option V) (S : Finset V) : ℕ :=
  ∑ k ∈ S, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2

private def q4_genSet {V n : Type} (A : V → Matrix n n ℂ) (c : V → Option V) (S : Finset V) :
    Set (Matrix n n ℂ) :=
  {M | ∃ i : V, ∃ k ∈ S, c i = some k ∧ M = A i}

private def q4_algSub {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (c : V → Option V) (S : Finset V) : Subalgebra ℂ (Matrix n n ℂ) :=
  Algebra.adjoin ℂ (q4_genSet A c S)

private def q4_inColorSub {V : Type} (c : V → Option V) (S : Finset V) :
    Subalgebra ℂ (FreeAlgebra ℂ V) :=
  Algebra.adjoin ℂ {x | ∃ i : V, ∃ k ∈ S, c i = some k ∧ x = FreeAlgebra.ι ℂ i}

private lemma q4_algSub_mono {V n : Type} [Fintype n] [DecidableEq n]
    {A : V → Matrix n n ℂ} {c : V → Option V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    q4_algSub A c S₁ ≤ q4_algSub A c S₂ := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨i, k, hk, hi, rfl⟩
  exact ⟨i, k, h hk, hi, rfl⟩

private lemma q4_inColorSub_mono {V : Type}
    {c : V → Option V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    q4_inColorSub c S₁ ≤ q4_inColorSub c S₂ := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨i, k, hk, hi, rfl⟩
  exact ⟨i, k, h hk, hi, rfl⟩

private lemma q4_algSub_fiber_le {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (c : V → Option V) (k : V) :
    Algebra.adjoin ℂ (Set.range fun x : {i : V // c i = some k} => A x.1) ≤
      q4_algSub A c {k} := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, k, Finset.mem_singleton_self k, x.2, rfl⟩

private lemma q4_commute_of_disjoint {V n : Type} [Fintype n] [DecidableEq n]
    {A : V → Matrix n n ℂ} {c : V → Option V}
    (hc : ∀ i j, c i ≠ none → c j ≠ none → c i ≠ c j → A i * A j = A j * A i)
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    {x y : Matrix n n ℂ} (hx : x ∈ q4_algSub A c S₁) (hy : y ∈ q4_algSub A c S₂) :
    x * y = y * x := by
  have hgen_y : ∀ z ∈ q4_genSet A c S₁, z * y = y * z := by
    rintro _ ⟨i, k₁, hk₁, hi, rfl⟩
    induction hy using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with ⟨j, k₂, hk₂, hj, rfl⟩
      apply hc
      · simp [hi]
      · simp [hj]
      · intro heq
        rw [hi, hj] at heq
        have hk : k₁ = k₂ := Option.some.inj heq
        subst hk
        exact Finset.disjoint_left.mp hdisj hk₁ hk₂
    | algebraMap r =>
      exact (Algebra.commutes r (A i)).symm
    | add a b _ _ ha hb =>
      rw [mul_add, add_mul, ha, hb]
    | mul a b _ _ ha hb =>
      rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    exact hgen_y z hz
  | algebraMap r =>
    exact Algebra.commutes r y
  | add a b _ _ ha hb =>
    rw [add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb =>
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private lemma q4_evalSigned_mem_algSub {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (c : V → Option V) (S : Finset V) (g : V → Bool)
    {P : FreeAlgebra ℂ V} (hP : P ∈ q4_inColorSub c S) :
    evalSigned A g P ∈ q4_algSub A c S := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, k, hk, hi, rfl⟩
    show (FreeAlgebra.lift ℂ fun j => sgn (g j) • A j) (FreeAlgebra.ι ℂ i) ∈ q4_algSub A c S
    rw [FreeAlgebra.lift_ι_apply]
    have hmem : A i ∈ q4_algSub A c S :=
      Algebra.subset_adjoin (show A i ∈ q4_genSet A c S from ⟨i, k, hk, hi, rfl⟩)
    exact Subalgebra.smul_mem (q4_algSub A c S) hmem (sgn (g i))
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb

private lemma q4_evalSigned_congr {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (c : V → Option V) (S : Finset V) {g₁ g₂ : V → Bool}
    (hg : ∀ i, (∃ k ∈ S, c i = some k) → g₁ i = g₂ i)
    {P : FreeAlgebra ℂ V} (hP : P ∈ q4_inColorSub c S) :
    evalSigned A g₁ P = evalSigned A g₂ P := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, k, hk, hi, rfl⟩
    simp [evalSigned, FreeAlgebra.lift_ι_apply, hg i ⟨k, hk, hi⟩]
  | algebraMap r =>
    simp [AlgHom.commutes]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, ha, hb]

private noncomputable def q4_liftColor {V : Type} (c : V → Option V) (k : V) :
    FreeAlgebra ℂ {i : V // c i = some k} →ₐ[ℂ] FreeAlgebra ℂ V :=
  FreeAlgebra.lift ℂ fun x => FreeAlgebra.ι ℂ x.1

private lemma q4_evalSigned_liftColor {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (c : V → Option V) (k : V) (g : V → Bool)
    (P : FreeAlgebra ℂ {i : V // c i = some k}) :
    evalSigned A g (q4_liftColor c k P) =
      evalSigned (fun x : {i : V // c i = some k} => A x.1) (fun x => g x.1) P := by
  have hhom : (evalSigned A g).comp (q4_liftColor c k) =
      evalSigned (fun x : {i : V // c i = some k} => A x.1) (fun x => g x.1) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [evalSigned, q4_liftColor, FreeAlgebra.lift_ι_apply]
  exact congrArg (fun f => f P) hhom

private lemma q4_liftColor_mem {V : Type} (c : V → Option V) (k : V)
    (P : FreeAlgebra ℂ {i : V // c i = some k}) :
    q4_liftColor c k P ∈ q4_inColorSub c {k} := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 x =>
    simp only [q4_liftColor, FreeAlgebra.lift_ι_apply]
    exact Algebra.subset_adjoin ⟨x.1, k, Finset.mem_singleton_self k, x.2, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

private lemma q4_induct
    (hQ3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 → (∀ i, f * A i = A i * f) →
      ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
        f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
        (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
          if k = l then evalSigned A g (Q k) else 0) ∧
        ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
          u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u')
    {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : V → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (c : V → Option V)
    (hc : ∀ i j, c i ≠ none → c j ≠ none → c i ≠ c j → A i * A j = A j * A i)
    (S : Finset V) :
    ∃ (Q : Fin (2 ^ q4_E c S) → FreeAlgebra ℂ V) (f : Matrix n n ℂ),
      f ∈ q4_algSub A c S ∧
      f ≠ 0 ∧
      (∀ a, Q a ∈ q4_inColorSub c S) ∧
      (∀ g a b, evalSigned A g (Q a) * evalSigned A g (Q b) =
        if a = b then evalSigned A g (Q a) else 0) ∧
      (∀ a, ∃ g, ∃ u ∈ q4_algSub A c S, ∃ u' ∈ q4_algSub A c S,
        u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q a) = u * f * u') := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, 1, Subalgebra.one_mem _, ?_, fun _ => Subalgebra.one_mem _, ?_, ?_⟩
    · intro h10
      let i : n := Classical.arbitrary n
      have h := congrFun (congrFun h10 i) i
      simp at h
    · intro g a b
      have hab : a = b := by
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        simp [q4_E] at ha hb
        omega
      simp [hab, map_one]
    · intro a
      exact ⟨fun _ => false, 1, Subalgebra.one_mem _, 1, Subalgebra.one_mem _,
        one_mul 1, one_mul 1, by simp [map_one]⟩
  | @insert k S hk ih =>
    rcases ih with ⟨Q_S, f_S, hf_S_mem, hf_S_ne, hQ_S_mem, hQ_S_orth, hQ_S_conj⟩
    let ι := {i : V // c i = some k}
    let A_k : ι → Matrix n n ℂ := fun x => A x.1
    have hdisj_Sk : Disjoint S {k} := Finset.disjoint_singleton_right.mpr hk
    have hcomm_Sk : ∀ x ∈ q4_algSub A c S, ∀ y ∈ q4_algSub A c {k}, x * y = y * x :=
      fun _ hx _ hy => q4_commute_of_disjoint hc hdisj_Sk hx hy
    have hf_comm_k : ∀ x : ι, f_S * A_k x = A_k x * f_S := fun x =>
      hcomm_Sk f_S hf_S_mem (A x.1)
        (Algebra.subset_adjoin ⟨x.1, k, Finset.mem_singleton_self k, x.2, rfl⟩)
    obtain ⟨Q_k, f0_k, hf0_k_mem', hf_prod_ne, hQ_k_orth, hQ_k_conj⟩ :=
      hQ3 A_k (fun x => hA x.1) (fun x => hA2 x.1) f_S hf_S_ne hf_comm_k
    have hf0_k_mem : f0_k ∈ q4_algSub A c {k} := q4_algSub_fiber_le A c k hf0_k_mem'
    have hcard_eq : Fintype.card ι = (Finset.univ.filter fun i => c i = some k).card :=
      Fintype.card_subtype _
    have hE_eq : q4_E c (insert k S) = q4_E c S + (Fintype.card ι + 1) / 2 := by
      unfold q4_E
      rw [Finset.sum_insert hk, hcard_eq, add_comm]
    have hpow_eq : 2 ^ q4_E c (insert k S) =
        2 ^ q4_E c S * 2 ^ ((Fintype.card ι + 1) / 2) := by
      rw [hE_eq, pow_add]
    let split : Fin (2 ^ q4_E c (insert k S)) ≃
        Fin (2 ^ q4_E c S) × Fin (2 ^ ((Fintype.card ι + 1) / 2)) :=
      (finCongr hpow_eq).trans finProdFinEquiv.symm
    let Q' : Fin (2 ^ q4_E c (insert k S)) → FreeAlgebra ℂ V :=
      fun a => Q_S (split a).1 * q4_liftColor c k (Q_k (split a).2)
    let f' : Matrix n n ℂ := f_S * f0_k
    have hsub_S : q4_algSub A c S ≤ q4_algSub A c (insert k S) :=
      q4_algSub_mono (Finset.subset_insert k S)
    have hsub_k : q4_algSub A c {k} ≤ q4_algSub A c (insert k S) :=
      q4_algSub_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k S))
    have hin_S : q4_inColorSub c S ≤ q4_inColorSub c (insert k S) :=
      q4_inColorSub_mono (Finset.subset_insert k S)
    have hin_k : q4_inColorSub c {k} ≤ q4_inColorSub c (insert k S) :=
      q4_inColorSub_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k S))
    refine ⟨Q', f', Subalgebra.mul_mem _ (hsub_S hf_S_mem) (hsub_k hf0_k_mem),
      hf_prod_ne, ?_, ?_, ?_⟩
    · intro a
      exact Subalgebra.mul_mem _ (hin_S (hQ_S_mem (split a).1))
        (hin_k (q4_liftColor_mem c k (Q_k (split a).2)))
    · intro g a b
      have hcomm_mid :
          evalSigned A g (q4_liftColor c k (Q_k (split a).2)) *
            evalSigned A g (Q_S (split b).1) =
          evalSigned A g (Q_S (split b).1) *
            evalSigned A g (q4_liftColor c k (Q_k (split a).2)) :=
        (hcomm_Sk _ (q4_evalSigned_mem_algSub A c S g (hQ_S_mem (split b).1))
          _ (q4_evalSigned_mem_algSub A c {k} g (q4_liftColor_mem c k (Q_k (split a).2)))).symm
      have h1 : evalSigned A g (Q_S (split a).1) * evalSigned A g (Q_S (split b).1) =
          if (split a).1 = (split b).1 then evalSigned A g (Q_S (split a).1) else 0 :=
        hQ_S_orth g (split a).1 (split b).1
      have h2 : evalSigned A g (q4_liftColor c k (Q_k (split a).2)) *
            evalSigned A g (q4_liftColor c k (Q_k (split b).2)) =
          if (split a).2 = (split b).2 then
            evalSigned A g (q4_liftColor c k (Q_k (split a).2)) else 0 := by
        rw [q4_evalSigned_liftColor, q4_evalSigned_liftColor]
        exact hQ_k_orth (fun x => g x.1) (split a).2 (split b).2
      have hprod : evalSigned A g (Q' a) * evalSigned A g (Q' b) =
          (evalSigned A g (Q_S (split a).1) * evalSigned A g (Q_S (split b).1)) *
            (evalSigned A g (q4_liftColor c k (Q_k (split a).2)) *
              evalSigned A g (q4_liftColor c k (Q_k (split b).2))) := by
        simp only [Q', map_mul]
        rw [mul_assoc (evalSigned A g (Q_S (split a).1)),
          ← mul_assoc (evalSigned A g (q4_liftColor c k (Q_k (split a).2))),
          hcomm_mid, mul_assoc (evalSigned A g (Q_S (split b).1)),
          ← mul_assoc (evalSigned A g (Q_S (split a).1))]
      rw [hprod, h1, h2]
      have hab_iff : a = b ↔ (split a).1 = (split b).1 ∧ (split a).2 = (split b).2 := by
        rw [← split.injective.eq_iff, Prod.ext_iff]
      by_cases hfst : (split a).1 = (split b).1 <;>
        by_cases hsnd : (split a).2 = (split b).2 <;>
        simp [Q', map_mul, hab_iff, hfst, hsnd]
    · intro a
      obtain ⟨g_S, u_S, hu_S_mem, u'_S, hu'_S_mem, hu_S_mul, hu'_S_mul, hconj_S⟩ :=
        hQ_S_conj (split a).1
      obtain ⟨g_k, u_k, hu_k_mem', u'_k, hu'_k_mem', hu_k_mul, hu'_k_mul, hconj_k⟩ :=
        hQ_k_conj (split a).2
      have hu_k_mem : u_k ∈ q4_algSub A c {k} := q4_algSub_fiber_le A c k hu_k_mem'
      have hu'_k_mem : u'_k ∈ q4_algSub A c {k} := q4_algSub_fiber_le A c k hu'_k_mem'
      let g : V → Bool := fun i => if hi : c i = some k then g_k ⟨i, hi⟩ else g_S i
      have heval_S : evalSigned A g (Q_S (split a).1) = evalSigned A g_S (Q_S (split a).1) := by
        refine q4_evalSigned_congr A c S (fun i ⟨k', hk', hi⟩ => ?_) (hQ_S_mem (split a).1)
        have hne : c i ≠ some k := by
          intro hki
          rw [hi] at hki
          exact hk (Option.some.inj hki ▸ hk')
        simp [g, hne]
      have heval_k : evalSigned A g (q4_liftColor c k (Q_k (split a).2)) =
          evalSigned A_k g_k (Q_k (split a).2) := by
        rw [q4_evalSigned_liftColor]
        have hgk : (fun x : ι => g x.1) = g_k := by
          funext x
          simp [g, x.2]
        rw [hgk]
      have hc_uk_u'S : u_k * u'_S = u'_S * u_k := (hcomm_Sk _ hu'_S_mem _ hu_k_mem).symm
      have hc_u'k_uS : u'_k * u_S = u_S * u'_k := (hcomm_Sk _ hu_S_mem _ hu'_k_mem).symm
      have hc_uk_fS : u_k * f_S = f_S * u_k := (hcomm_Sk _ hf_S_mem _ hu_k_mem).symm
      have hc_u'S_f0k : u'_S * f0_k = f0_k * u'_S := hcomm_Sk _ hu'_S_mem _ hf0_k_mem
      refine ⟨g, u_S * u_k, Subalgebra.mul_mem _ (hsub_S hu_S_mem) (hsub_k hu_k_mem),
        u'_S * u'_k, Subalgebra.mul_mem _ (hsub_S hu'_S_mem) (hsub_k hu'_k_mem), ?_, ?_, ?_⟩
      · calc (u_S * u_k) * (u'_S * u'_k)
            = u_S * (u_k * u'_S) * u'_k := by simp only [mul_assoc]
          _ = u_S * (u'_S * u_k) * u'_k := by rw [hc_uk_u'S]
          _ = (u_S * u'_S) * (u_k * u'_k) := by simp only [mul_assoc]
          _ = 1 := by rw [hu_S_mul, hu_k_mul, one_mul]
      · calc (u'_S * u'_k) * (u_S * u_k)
            = u'_S * (u'_k * u_S) * u_k := by simp only [mul_assoc]
          _ = u'_S * (u_S * u'_k) * u_k := by rw [hc_u'k_uS]
          _ = (u'_S * u_S) * (u'_k * u_k) := by simp only [mul_assoc]
          _ = 1 := by rw [hu'_S_mul, hu'_k_mul, one_mul]
      · calc evalSigned A g (Q' a)
            = evalSigned A g (Q_S (split a).1) *
                evalSigned A g (q4_liftColor c k (Q_k (split a).2)) := map_mul _ _ _
          _ = (u_S * f_S * u'_S) * (u_k * f0_k * u'_k) := by
                rw [heval_S, heval_k, hconj_S, hconj_k]
          _ = u_S * (f_S * ((u'_S * u_k) * (f0_k * u'_k))) := by simp only [mul_assoc]
          _ = u_S * (f_S * ((u_k * u'_S) * (f0_k * u'_k))) := by rw [← hc_uk_u'S]
          _ = u_S * ((f_S * u_k) * ((u'_S * f0_k) * u'_k)) := by simp only [mul_assoc]
          _ = u_S * ((u_k * f_S) * ((f0_k * u'_S) * u'_k)) := by rw [← hc_uk_fS, hc_u'S_f0k]
          _ = (u_S * u_k) * f' * (u'_S * u'_k) := by simp only [f', mul_assoc]

private theorem q4_partA
    (hQ3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 → (∀ i, f * A i = A i * f) →
      ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
        f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
        (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
          if k = l then evalSigned A g (Q k) else 0) ∧
        ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
          u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u')
    {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : V → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (c : V → Option V)
    (hc : ∀ i j, c i ≠ none → c j ≠ none → c i ≠ c j → A i * A j = A j * A i) :
    ∃ Q : Fin (2 ^ (∑ k : V, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2)) →
        FreeAlgebra ℂ V,
      (∀ g a b, evalSigned A g (Q a) * evalSigned A g (Q b) =
        if a = b then evalSigned A g (Q a) else 0) ∧
      (∀ a, ∃ g, evalSigned A g (Q a) ≠ 0) := by
  obtain ⟨Q, f, _, hf_ne, _, hQ_orth, hQ_conj⟩ := q4_induct hQ3 A hA hA2 c hc Finset.univ
  refine ⟨Q, hQ_orth, fun a => ?_⟩
  obtain ⟨g, u, _, u', _, _, hu'_mul, hconj⟩ := hQ_conj a
  refine ⟨g, fun hzero => hf_ne ?_⟩
  calc f
      = (u' * u) * f * (u' * u) := by rw [hu'_mul, one_mul, mul_one]
    _ = u' * (u * f * u') * u := by simp only [mul_assoc]
    _ = u' * evalSigned A g (Q a) * u := by rw [hconj]
    _ = 0 := by rw [hzero, mul_zero, zero_mul]

private lemma kronecker_one_mul {m κ : Type} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X Y : Matrix m m ℂ) :
    Matrix.kroneckerMap (· * ·) (X * Y) (1 : Matrix κ κ ℂ) =
      Matrix.kroneckerMap (· * ·) X (1 : Matrix κ κ ℂ) *
      Matrix.kroneckerMap (· * ·) Y (1 : Matrix κ κ ℂ) := by
  ext ⟨y, k⟩ ⟨y', k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  by_cases hk : k = k'
  · simp [hk]
  · simp [hk]

private lemma kronecker_one_add {m κ : Type} [DecidableEq κ]
    (X Y : Matrix m m ℂ) :
    Matrix.kroneckerMap (· * ·) (X + Y) (1 : Matrix κ κ ℂ) =
      Matrix.kroneckerMap (· * ·) X (1 : Matrix κ κ ℂ) +
      Matrix.kroneckerMap (· * ·) Y (1 : Matrix κ κ ℂ) := by
  ext ⟨y, k⟩ ⟨y', k'⟩
  simp [Matrix.kroneckerMap_apply, add_mul]

private lemma kronecker_one_smul_one {m κ : Type} [DecidableEq m] [DecidableEq κ] (r : ℂ) :
    Matrix.kroneckerMap (· * ·) (r • (1 : Matrix m m ℂ)) (1 : Matrix κ κ ℂ) =
      r • (1 : Matrix (m × κ) (m × κ) ℂ) := by
  ext ⟨y, k⟩ ⟨y', k'⟩
  by_cases hy : y = y' <;> by_cases hk : k = k' <;>
    simp [Matrix.kroneckerMap_apply, hy, hk]

private lemma kronecker_one_mulVec {m κ : Type} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m m ℂ) (w : m × κ → ℂ) (y : m) (k : κ) :
    (Matrix.kroneckerMap (· * ·) X (1 : Matrix κ κ ℂ) *ᵥ w) (y, k) =
      (X *ᵥ fun y' => w (y', k)) y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma kronecker_intertwine
    {V n m κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ]
    (A : V → Matrix n n ℂ) (F : V → Matrix m m ℂ) (J : (V → Bool) → Matrix (m × κ) n ℂ)
    (hJF : ∀ g i, Matrix.kroneckerMap (· * ·) (F i) (1 : Matrix κ κ ℂ) * J g =
      sgn (g i) • (J g * A i))
    (g : V → Bool) (P : FreeAlgebra ℂ V) :
    Matrix.kroneckerMap (· * ·) (FreeAlgebra.lift ℂ F P) (1 : Matrix κ κ ℂ) * J g =
      J g * evalSigned A g P := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, kronecker_one_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | grade1 i =>
    simpa only [FreeAlgebra.lift_ι_apply, evalSigned, Matrix.mul_smul] using hJF g i
  | mul a b ha hb =>
    rw [map_mul, map_mul, kronecker_one_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha,
      Matrix.mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, kronecker_one_add, Matrix.add_mul, Matrix.mul_add, ha, hb]

private lemma linearIndependent_of_distinct_eigenvalues
    {m ι : Type} [Fintype m] [DecidableEq m] [DecidableEq ι]
    (M : Matrix m m ℂ) (μ : ι → ℂ) (v : ι → (m → ℂ))
    (hμ : Function.Injective μ)
    (hne : ∀ i, v i ≠ 0)
    (heig : ∀ i, M *ᵥ v i = μ i • v i) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _ i hi; simp at hi
  | @insert a s has ih =>
    intro g hsum i hi
    have hM : M.mulVecLin (∑ j ∈ insert a s, g j • v j) = 0 := by
      rw [hsum, map_zero]
    have hμa : μ a • (∑ j ∈ insert a s, g j • v j) = 0 := by
      rw [hsum, smul_zero]
    have hdiff : ∑ j ∈ s, ((μ j - μ a) * g j) • v j = 0 := by
      have h1 : M.mulVecLin (∑ j ∈ insert a s, g j • v j) =
          ∑ j ∈ insert a s, (μ j * g j) • v j := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change g j • (M *ᵥ v j) = (μ j * g j) • v j
        rw [heig j, smul_smul, mul_comm]
      have h2 : μ a • (∑ j ∈ insert a s, g j • v j) =
          ∑ j ∈ insert a s, (μ a * g j) • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      rw [h1] at hM
      rw [h2] at hμa
      have hsub : (∑ j ∈ insert a s, (μ j * g j) • v j) -
          (∑ j ∈ insert a s, (μ a * g j) • v j) = 0 := by
        rw [hM, hμa, sub_zero]
      rw [Finset.sum_insert has, Finset.sum_insert has] at hsub
      have hrew : ((μ a * g a) • v a + ∑ j ∈ s, (μ j * g j) • v j) -
          ((μ a * g a) • v a + ∑ j ∈ s, (μ a * g j) • v j) =
          ∑ j ∈ s, ((μ j - μ a) * g j) • v j := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sub_smul, ← sub_mul]
      exact hrew.symm.trans hsub
    have hgs : ∀ j ∈ s, g j = 0 := by
      intro j hj
      have hmul0 := ih (fun k => (μ k - μ a) * g k) hdiff j hj
      have hne_μ : μ j - μ a ≠ 0 := sub_ne_zero.mpr (fun h => has (hμ h ▸ hj))
      exact (mul_eq_zero.mp hmul0).resolve_left hne_μ
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert has,
        Finset.sum_eq_zero fun j hj => by rw [hgs j hj, zero_smul], add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hne i)
    · exact hgs i his

private theorem q4_partB
    {V n m κ : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : V → Matrix n n ℂ)
    (F : V → Matrix m m ℂ) (J : (V → Bool) → Matrix (m × κ) n ℂ)
    (hJ : ∀ g, (J g)ᴴ * J g = 1)
    (hJF : ∀ g i, Matrix.kroneckerMap (· * ·) (F i) (1 : Matrix κ κ ℂ) * J g =
      sgn (g i) • (J g * A i))
    {N : ℕ} (Q : Fin N → FreeAlgebra ℂ V)
    (horth : ∀ g a b, evalSigned A g (Q a) * evalSigned A g (Q b) =
      if a = b then evalSigned A g (Q a) else 0)
    (hne : ∀ a, ∃ g, evalSigned A g (Q a) ≠ 0) :
    N ≤ Fintype.card m := by
  let μ : Fin N → ℂ := fun a => (a.1 : ℂ) + 1
  have hμ : Function.Injective μ := by
    intro a b h
    ext
    have h1 : ((a.1 + 1 : ℕ) : ℂ) = ((b.1 + 1 : ℕ) : ℂ) := by
      simpa [μ] using h
    have h2 := Nat.cast_injective (R := ℂ) h1
    omega
  let X_alg : FreeAlgebra ℂ V := ∑ a : Fin N, μ a • Q a
  let XF : Matrix m m ℂ := FreeAlgebra.lift ℂ F X_alg
  have hex : ∀ a : Fin N, ∃ v : m → ℂ, v ≠ 0 ∧ XF *ᵥ v = μ a • v := by
    intro a
    obtain ⟨g, hg⟩ := hne a
    have ⟨i, j, hij⟩ : ∃ i j : n, evalSigned A g (Q a) i j ≠ 0 := by
      by_contra hall
      exact hg (Matrix.ext fun i j => Classical.not_not.mp fun hne' => hall ⟨i, j, hne'⟩)
    let u : n → ℂ := evalSigned A g (Q a) *ᵥ Pi.single j 1
    have hu : u ≠ 0 := by
      intro h0
      apply hij
      have := congr_fun h0 i
      simpa [u, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hmul_Q : evalSigned A g X_alg * evalSigned A g (Q a) =
        μ a • evalSigned A g (Q a) := by
      simp only [X_alg, map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, horth]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [hba]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    have hu_eig : evalSigned A g X_alg *ᵥ u = μ a • u := by
      calc evalSigned A g X_alg *ᵥ u
          = (evalSigned A g X_alg * evalSigned A g (Q a)) *ᵥ Pi.single j 1 :=
            Matrix.mulVec_mulVec _ _ _
        _ = (μ a • evalSigned A g (Q a)) *ᵥ Pi.single j 1 := by rw [hmul_Q]
        _ = μ a • u := Matrix.smul_mulVec _ _ _
    let w : m × κ → ℂ := J g *ᵥ u
    have hw : w ≠ 0 := by
      intro hw0
      apply hu
      calc u = (1 : Matrix n n ℂ) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = ((J g)ᴴ * J g) *ᵥ u := by rw [hJ g]
        _ = (J g)ᴴ *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hw_eig : Matrix.kroneckerMap (· * ·) XF (1 : Matrix κ κ ℂ) *ᵥ w = μ a • w := by
      calc Matrix.kroneckerMap (· * ·) XF (1 : Matrix κ κ ℂ) *ᵥ (J g *ᵥ u)
          = (Matrix.kroneckerMap (· * ·) XF (1 : Matrix κ κ ℂ) * J g) *ᵥ u :=
            Matrix.mulVec_mulVec _ _ _
        _ = (J g * evalSigned A g X_alg) *ᵥ u := by
            rw [kronecker_intertwine A F J hJF g X_alg]
        _ = J g *ᵥ (evalSigned A g X_alg *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = J g *ᵥ (μ a • u) := by rw [hu_eig]
        _ = μ a • w := Matrix.mulVec_smul _ _ _
    obtain ⟨⟨y₀, k₀⟩, hwk⟩ := Function.ne_iff.mp hw
    refine ⟨fun y => w (y, k₀), ?_, ?_⟩
    · intro h0
      exact hwk (congr_fun h0 y₀)
    · ext y
      calc (XF *ᵥ fun y' => w (y', k₀)) y
          = (Matrix.kroneckerMap (· * ·) XF (1 : Matrix κ κ ℂ) *ᵥ w) (y, k₀) :=
            (kronecker_one_mulVec XF w y k₀).symm
        _ = (μ a • w) (y, k₀) := by rw [hw_eig]
        _ = (μ a • fun y' => w (y', k₀)) y := rfl
  choose vec hvec_ne hvec_eig using hex
  have hli : LinearIndependent ℂ vec :=
    linearIndependent_of_distinct_eigenvalues XF μ vec hμ hvec_ne hvec_eig
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

theorem Q4
    (hQ3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 → (∀ i, f * A i = A i * f) →
      ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
        f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
        (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
          if k = l then evalSigned A g (Q k) else 0) ∧
        ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
          u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u')
    {V n m κ : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : V → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (c : V → Option V)
    (hc : ∀ i j, c i ≠ none → c j ≠ none → c i ≠ c j → A i * A j = A j * A i)
    (F : V → Matrix m m ℂ) (J : (V → Bool) → Matrix (m × κ) n ℂ)
    (hJ : ∀ g, (J g)ᴴ * J g = 1)
    (hJF : ∀ g i, Matrix.kroneckerMap (· * ·) (F i) (1 : Matrix κ κ ℂ) * J g =
      sgn (g i) • (J g * A i)) :
    2 ^ (∑ k : V, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2) ≤
      Fintype.card m := by
  obtain ⟨Q, horth, hne⟩ := q4_partA hQ3 A hA hA2 c hc
  exact q4_partB A F J hJ hJF Q horth hne

end Matching

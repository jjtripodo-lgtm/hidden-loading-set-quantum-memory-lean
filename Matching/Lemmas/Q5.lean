module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma star_sgn (b : Bool) : star (sgn b) = sgn b := by
  cases b <;> simp [sgn]

private def pZ : Matrix Bool Bool ℂ := Matrix.of fun a b =>
  if a = b then sgn a else 0

private def pX : Matrix Bool Bool ℂ := Matrix.of fun a b =>
  if a = b then 0 else 1

private def pauli (ax : Bool) : Matrix Bool Bool ℂ :=
  if ax then pX else pZ

private lemma pZ_herm : pZᴴ = pZ := by
  ext a b; cases a <;> cases b <;> simp [pZ, Matrix.conjTranspose_apply, sgn]

private lemma pX_herm : pXᴴ = pX := by
  ext a b; cases a <;> cases b <;> simp [pX, Matrix.conjTranspose_apply]

private lemma pauli_herm (ax : Bool) : (pauli ax)ᴴ = pauli ax := by
  cases ax <;> simp [pauli, pZ_herm, pX_herm]

private lemma pZ_mul_self : pZ * pZ = 1 := by
  ext a b; cases a <;> cases b <;> simp [pZ, Matrix.mul_apply, sgn]

private lemma pX_mul_self : pX * pX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pX, Matrix.mul_apply]

private lemma pauli_mul_self (ax : Bool) : pauli ax * pauli ax = 1 := by
  cases ax <;> simp [pauli, pZ_mul_self, pX_mul_self]

private lemma pZ_mul_pX : pZ * pX = -(pX * pZ) := by
  ext a b; cases a <;> cases b <;> simp [pZ, pX, Matrix.mul_apply, sgn]

private lemma pX_mul_pZ : pX * pZ = -(pZ * pX) := by
  rw [pZ_mul_pX, neg_neg]

private lemma pZ_trace : pZ.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, pZ, sgn]

private lemma pX_trace : pX.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, pX]

private lemma pauli_trace (ax : Bool) : (pauli ax).trace = 0 := by
  cases ax <;> simp [pauli, pZ_trace, pX_trace]

private lemma one_bool_trace : (1 : Matrix Bool Bool ℂ).trace = 2 := by
  simp [Matrix.trace, Matrix.diag]

private lemma pZ_mul_pX_trace : (pZ * pX).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, pZ, pX, Matrix.mul_apply, sgn]

private lemma pX_mul_pZ_trace : (pX * pZ).trace = 0 := by
  rw [pX_mul_pZ, Matrix.trace_neg, pZ_mul_pX_trace, neg_zero]

private lemma pauli_mul_not_trace (ax : Bool) : (pauli ax * pauli (!ax)).trace = 0 := by
  cases ax <;> simp [pauli, pZ_mul_pX_trace, pX_mul_pZ_trace]

private def clifford (fz fx : Bool) : Matrix Bool Bool ℂ :=
  match fz, fx with
  | false, false => 1
  | true,  false => pX
  | false, true  => pZ
  | true,  true  => pZ * pX

private lemma clifford_unitary (fz fx : Bool) :
    (clifford fz fx)ᴴ * clifford fz fx = 1 := by
  cases fz <;> cases fx
  · simp [clifford]
  · simp [clifford, pZ_herm, pZ_mul_self]
  · simp [clifford, pX_herm, pX_mul_self]
  · simp only [clifford, Matrix.conjTranspose_mul, pX_herm, pZ_herm]
    calc pX * pZ * (pZ * pX) = pX * (pZ * pZ) * pX := by simp [Matrix.mul_assoc]
      _ = pX * pX := by simp [pZ_mul_self]
      _ = 1 := pX_mul_self

private lemma clifford_conj_pZ (fz fx : Bool) :
    (clifford fz fx)ᴴ * pZ * clifford fz fx = sgn fz • pZ := by
  cases fz <;> cases fx
  · simp [clifford, sgn]
  · simp only [clifford, pZ_herm, sgn, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [pZ_mul_self, Matrix.one_mul]
  · simp only [clifford, pX_herm, sgn, ↓reduceIte, neg_smul, one_smul]
    rw [pX_mul_pZ, Matrix.neg_mul, Matrix.mul_assoc, pX_mul_self, Matrix.mul_one]
  · simp only [clifford, Matrix.conjTranspose_mul, pX_herm, pZ_herm, sgn, ↓reduceIte,
      neg_smul, one_smul]
    calc pX * pZ * pZ * (pZ * pX) = pX * (pZ * pZ) * pZ * pX := by simp [Matrix.mul_assoc]
      _ = pX * pZ * pX := by simp [pZ_mul_self, Matrix.mul_assoc]
      _ = -(pZ * pX * pX) := by rw [pX_mul_pZ, Matrix.neg_mul]
      _ = -pZ := by rw [Matrix.mul_assoc, pX_mul_self, Matrix.mul_one]

private lemma clifford_conj_pX (fz fx : Bool) :
    (clifford fz fx)ᴴ * pX * clifford fz fx = sgn fx • pX := by
  cases fz <;> cases fx
  · simp [clifford, sgn]
  · simp only [clifford, pZ_herm, sgn, ↓reduceIte, neg_smul, one_smul]
    rw [pZ_mul_pX, Matrix.neg_mul, Matrix.mul_assoc, pZ_mul_self, Matrix.mul_one]
  · simp only [clifford, pX_herm, sgn, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [pX_mul_self, Matrix.one_mul]
  · simp only [clifford, Matrix.conjTranspose_mul, pX_herm, pZ_herm, sgn, ↓reduceIte,
      neg_smul, one_smul]
    calc pX * pZ * pX * (pZ * pX)
        = pX * (pZ * pX) * (pZ * pX) := by simp [Matrix.mul_assoc]
      _ = pX * (-(pX * pZ)) * (pZ * pX) := by rw [pZ_mul_pX]
      _ = -((pX * pX) * (pZ * pZ) * pX) := by simp [Matrix.mul_assoc]
      _ = -pX := by simp [pX_mul_self, pZ_mul_self]

private lemma clifford_conj_pauli (fz fx ax : Bool) :
    (clifford fz fx)ᴴ * pauli ax * clifford fz fx =
      sgn (if ax then fx else fz) • pauli ax := by
  cases ax <;> simp [pauli, clifford_conj_pZ, clifford_conj_pX]

private def prodMat {Q : Type} [Fintype Q] (T : Q → Matrix Bool Bool ℂ) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  Matrix.of fun x y => ∏ r : Q, T r (x r) (y r)

private lemma prodMat_mul {Q : Type} [Fintype Q] [DecidableEq Q]
    (A B : Q → Matrix Bool Bool ℂ) :
    prodMat A * prodMat B = prodMat (fun r => A r * B r) := by
  ext x y
  simp only [prodMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

private lemma prodMat_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    prodMat (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [prodMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma prodMat_conjTranspose {Q : Type} [Fintype Q] (A : Q → Matrix Bool Bool ℂ) :
    (prodMat A)ᴴ = prodMat (fun r => (A r)ᴴ) := by
  ext x y
  simp only [prodMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private lemma prodMat_trace {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : Q → Matrix Bool Bool ℂ) :
    (prodMat A).trace = ∏ r : Q, (A r).trace := by
  change ∑ x : Q → Bool, ∏ r : Q, A r (x r) (x r) = ∏ r : Q, ∑ b : Bool, A r b b
  rw [Fintype.prod_sum]

private lemma inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma star_inv_sqrt2 :
    star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp

private lemma one_add_sgn_smul_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hH : Aᴴ = A) (h2 : A * A = 1) (s : ℂ)
    (hs : star s = s) (hs2 : s * s = 1) : (1 + s • A).PosSemidef := by
  let B : Matrix n n ℂ := (Real.sqrt 2 : ℂ)⁻¹ • (1 + s • A)
  have hBB : Bᴴ * B = 1 + s • A := by
    simp only [B, Matrix.conjTranspose_smul, star_inv_sqrt2, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hH, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_sqrt2_mul_self]
    have hsq : (1 + s • A) * (1 + s • A) = (2 : ℂ) • (1 + s • A) := by
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, h2, hs2, one_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsq, smul_smul]
    norm_num
  rw [← hBB]
  exact Matrix.posSemidef_conjTranspose_mul_self B

private lemma proj_trace_one (ax b : Bool) :
    ((1 / 2 : ℂ) • (1 + sgn b • pauli ax)).trace = 1 := by
  rw [Matrix.trace_smul, Matrix.trace_add, one_bool_trace, Matrix.trace_smul, pauli_trace]
  simp

private lemma half_one_trace : ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)).trace = 1 := by
  rw [Matrix.trace_smul, one_bool_trace]; norm_num

private lemma pauli_mul_proj_trace (ax b : Bool) :
    (pauli ax * ((1 / 2 : ℂ) • (1 + sgn b • pauli ax))).trace = sgn b := by
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    pauli_mul_self, Matrix.trace_add, pauli_trace, Matrix.trace_smul, one_bool_trace]
  simp; ring

private lemma pauli_mul_other_proj_trace (ax b : Bool) :
    (pauli ax * ((1 / 2 : ℂ) • (1 + sgn b • pauli (!ax)))).trace = 0 := by
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_add, pauli_trace, Matrix.trace_smul, pauli_mul_not_trace]
  simp

private lemma pauli_mul_half_one_trace (ax : Bool) :
    (pauli ax * ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ))).trace = 0 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, pauli_trace]
  simp

private lemma sum_proj_eq_one (ax : Bool) :
    ∑ b : Bool, (1 / 2 : ℂ) • (1 + sgn b • pauli ax) = (1 : Matrix Bool Bool ℂ) := by
  ext x y
  simp [sgn, Matrix.add_apply, Matrix.smul_apply]
  ring

private lemma exists_max_matching {d : ℕ} (G : SimpleGraph (Fin d)) :
    ∃ M₀ : Finset (Sym2 (Fin d)), IsMatchingSet G M₀ ∧ M₀.card = nu G := by
  have hne : {k | ∃ M : Finset (Sym2 (Fin d)), IsMatchingSet G M ∧ M.card = k}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove {k | ∃ M : Finset (Sym2 (Fin d)), IsMatchingSet G M ∧ M.card = k} :=
    ⟨Fintype.card (Sym2 (Fin d)), by rintro k ⟨M, _, rfl⟩; exact M.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

private lemma card_edge_vertices {d : ℕ} {G : SimpleGraph (Fin d)}
    {e : Sym2 (Fin d)} (he : e ∈ G.edgeSet) :
    (Finset.univ.filter fun v : Fin d => v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (by simpa [SimpleGraph.mem_edgeSet] using he)
    have hset : (Finset.univ.filter fun w : Fin d => w ∈ s(u, v)) = {u, v} := by
      ext w; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair huv]

private lemma card_covered {d : ℕ} {G : SimpleGraph (Fin d)}
    {M₀ : Finset (Sym2 (Fin d))} (hM : IsMatchingSet G M₀) :
    (Finset.univ.filter fun v : Fin d => ∃ e ∈ M₀, v ∈ e).card = 2 * M₀.card := by
  have hbi : (Finset.univ.filter fun v : Fin d => ∃ e ∈ M₀, v ∈ e) =
      M₀.biUnion fun e => Finset.univ.filter fun v : Fin d => v ∈ e := by
    ext v; simp
  rw [hbi, Finset.card_biUnion]
  · calc ∑ e ∈ M₀, (Finset.univ.filter fun v : Fin d => v ∈ e).card
        = ∑ _e ∈ M₀, 2 := Finset.sum_congr rfl fun e he => card_edge_vertices (hM.1 e he)
      _ = 2 * M₀.card := by simp [mul_comm]
  · intro e he e' he' hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hne (hM.2 e he e' he' v hv hv')

private lemma pair_adj_of_mem_edge {d : ℕ} {G : SimpleGraph (Fin d)}
    {e : Sym2 (Fin d)} (he : e ∈ G.edgeSet) {i j : Fin d}
    (hij : i ≠ j) (hi : i ∈ e) (hj : j ∈ e) : G.Adj i j := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeSet] using he
    simp only [Sym2.mem_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact huv
    · exact huv.symm
    · exact absurd rfl hij

private lemma lt_mem_edge_iff {d : ℕ} {e : Sym2 (Fin d)} {i j : Fin d}
    (hij : i ≠ j) (hi : i ∈ e) (hj : j ∈ e) :
    (∃ k ∈ e, k < i) ↔ j < i := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · constructor
      · rintro ⟨k, hk, hki⟩
        simp only [Sym2.mem_iff] at hk
        rcases hk with rfl | rfl
        · exact absurd hki (lt_irrefl _)
        · exact hki
      · intro hji; exact ⟨j, by simp [Sym2.mem_iff], hji⟩
    · constructor
      · rintro ⟨k, hk, hki⟩
        simp only [Sym2.mem_iff] at hk
        rcases hk with rfl | rfl
        · exact hki
        · exact absurd hki (lt_irrefl _)
      · intro hji; exact ⟨j, by simp [Sym2.mem_iff], hji⟩
    · exact absurd rfl hij

private lemma sum_prod_rhoLoc_eq {d : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (q : Fin d → Q) (ax : Fin d → Bool) (S : Finset (Fin d))
    (hq_inj : ∀ i ∈ S, ∀ j ∈ S, q i = q j → i = j)
    (ρLoc : (Fin d → Bool) → Q → Matrix Bool Bool ℂ)
    (hρ : ∀ B r, ρLoc B r =
      if h : ∃ i ∈ S, q i = r then
        (1 / 2 : ℂ) • (1 + sgn (B (Classical.choose h)) • pauli (ax (Classical.choose h)))
      else
        (1 / 2 : ℂ) • 1) :
    ∑ B : Fin d → Bool, prodMat (ρLoc B) =
      (2 ^ d : ℂ) • prodMat (fun _ : Q => (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
  classical
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodMat, Matrix.of_apply, smul_eq_mul]
  let p : Q → Prop := fun r => ∃ i ∈ S, q i = r
  let Q_in := {r : Q // p r}
  let Q_out := {r : Q // ¬ p r}
  let eQ : Q_in ⊕ Q_out ≃ Q := Equiv.sumCompl p
  let eS : {i : Fin d // i ∈ S} ≃ Q_in :=
    Equiv.ofBijective (fun i => ⟨q i.1, ⟨i.1, i.2, rfl⟩⟩)
      ⟨fun i j h => Subtype.ext (hq_inj i.1 i.2 j.1 j.2 (congrArg Subtype.val h)),
       fun ⟨r, i, hi, hr⟩ => ⟨⟨i, hi⟩, Subtype.ext hr⟩⟩
  let eB : (Fin d → Bool) ≃ (Q_in → Bool) × ({i : Fin d // i ∉ S} → Bool) :=
    ((Equiv.sumCompl (fun i : Fin d => i ∈ S)).symm.arrowCongr (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        (Equiv.prodCongr (eS.arrowCongr (Equiv.refl Bool)) (Equiv.refl _)))
  have hfactor_B : ∀ B : Fin d → Bool,
      ∏ r : Q, ρLoc B r (x r) (y r) =
        (∏ r : Q_in,
          ((1 / 2 : ℂ) • (1 + sgn ((eB B).1 r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
        (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) := by
    intro B
    rw [← Equiv.prod_comp eQ, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      have heQ_inl : eQ (Sum.inl r) = r.1 := rfl
      rw [heQ_inl, hρ B r.1]
      have hr : ∃ i ∈ S, q i = r.1 := r.2
      have hch : Classical.choose hr = (eS.symm r).1 := by
        have h1 := Classical.choose_spec hr
        have h2 := eS.apply_symm_apply r
        exact hq_inj _ h1.1 _ (eS.symm r).2 (h1.2.trans (congrArg Subtype.val h2).symm)
      have hBeq : (eB B).1 r = B (eS.symm r).1 := rfl
      rw [dite_eq_left hr, hch, hBeq]
    · refine Finset.prod_congr rfl fun r _ => ?_
      have heQ_inr : eQ (Sum.inr r) = r.1 := rfl
      rw [heQ_inr, hρ B r.1, dite_eq_right r.2]
  have hreindex :
      ∑ B : Fin d → Bool,
        (∏ r : Q_in,
          ((1 / 2 : ℂ) • (1 + sgn ((eB B).1 r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
        (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) =
      ∑ pair : (Q_in → Bool) × ({i : Fin d // i ∉ S} → Bool),
        (∏ r : Q_in,
          ((1 / 2 : ℂ) • (1 + sgn (pair.1 r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
        (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) :=
    Fintype.sum_equiv eB _ _ fun _ => rfl
  have hsum_in :
      ∑ B_in : Q_in → Bool,
        ∏ r : Q_in,
          ((1 / 2 : ℂ) • (1 + sgn (B_in r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1) =
      (2 : ℂ) ^ Fintype.card Q_in *
        ∏ r : Q_in, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1) := by
    let f : Q_in → Bool → ℂ := fun r b =>
      ((1 / 2 : ℂ) • (1 + sgn b • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)
    have hpt : ∀ r : Q_in,
        ∑ b : Bool, f r b =
          (2 : ℂ) * ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1) := by
      intro r
      have hsp := congrFun (congrFun (sum_proj_eq_one (ax (eS.symm r).1)) (x r.1)) (y r.1)
      simp only [Matrix.sum_apply] at hsp
      change (∑ b : Bool, ((1 / 2 : ℂ) • (1 + sgn b • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) = _
      rw [hsp, Matrix.smul_apply, smul_eq_mul]; ring
    calc ∑ B_in : Q_in → Bool, ∏ r : Q_in, f r (B_in r)
        = ∏ r : Q_in, ∑ b : Bool, f r b := (Fintype.prod_sum f).symm
      _ = ∏ r : Q_in, (2 : ℂ) * ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1) :=
          Finset.prod_congr rfl fun r _ => hpt r
      _ = (2 : ℂ) ^ Fintype.card Q_in *
            ∏ r : Q_in, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcard_sum : Fintype.card Q_in + Fintype.card {i : Fin d // i ∉ S} = d := by
    rw [← Fintype.card_congr eS, ← Fintype.card_sum]
    simpa [Fintype.card_fin] using Fintype.card_congr (Equiv.sumCompl (fun i : Fin d => i ∈ S))
  have hprod_Q :
      (∏ r : Q_in, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) *
      (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) =
      ∏ r : Q, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r) (y r) := by
    rw [← Equiv.prod_comp eQ, Fintype.prod_sum_type]
    rfl
  calc ∑ B : Fin d → Bool, ∏ r : Q, ρLoc B r (x r) (y r)
      = ∑ B : Fin d → Bool,
          (∏ r : Q_in,
            ((1 / 2 : ℂ) • (1 + sgn ((eB B).1 r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
          (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) :=
        Finset.sum_congr rfl fun B _ => hfactor_B B
    _ = ∑ pair : (Q_in → Bool) × ({i : Fin d // i ∉ S} → Bool),
          (∏ r : Q_in,
            ((1 / 2 : ℂ) • (1 + sgn (pair.1 r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
          (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) := hreindex
    _ = (∑ B_in : Q_in → Bool,
          ∏ r : Q_in,
            ((1 / 2 : ℂ) • (1 + sgn (B_in r) • pauli (ax (eS.symm r).1))) (x r.1) (y r.1)) *
        (2 : ℂ) ^ Fintype.card {i : Fin d // i ∉ S} *
        (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun B_in _ => ?_
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_bool]
        ring
    _ = (2 : ℂ) ^ Fintype.card Q_in *
          (∏ r : Q_in, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) *
        (2 : ℂ) ^ Fintype.card {i : Fin d // i ∉ S} *
        (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) := by
        rw [hsum_in]
    _ = ((2 : ℂ) ^ Fintype.card Q_in * (2 : ℂ) ^ Fintype.card {i : Fin d // i ∉ S}) *
        ((∏ r : Q_in, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1)) *
         (∏ r : Q_out, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r.1) (y r.1))) := by ring
    _ = (2 ^ d : ℂ) * ∏ r : Q, ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (x r) (y r) := by
        rw [← pow_add, hcard_sum, hprod_Q]

theorem Q5 {d : ℕ} (Allowed : Set (Finset (Fin d))) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m),
      Fintype.card m = 2 ^ (d - nu (neverTogether Allowed)) ∧
      ∃ M : QMachine d Allowed m m Unit, M.HidesSet := by
  classical
  let G := neverTogether Allowed
  obtain ⟨M₀, hM₀, hM₀_card⟩ := exists_max_matching G
  let Q : Type := {e : Sym2 (Fin d) // e ∈ M₀} ⊕ {v : Fin d // ∀ e ∈ M₀, v ∉ e}
  have hcov_card : (Finset.univ.filter fun v : Fin d => ∃ e ∈ M₀, v ∈ e).card = 2 * M₀.card :=
    card_covered hM₀
  have h2le : 2 * M₀.card ≤ d := by
    calc 2 * M₀.card = (Finset.univ.filter fun v : Fin d => ∃ e ∈ M₀, v ∈ e).card := hcov_card.symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := Fintype.card_fin d
  have hcard_unmatched : Fintype.card {v : Fin d // ∀ e ∈ M₀, v ∉ e} = d - 2 * M₀.card := by
    rw [Fintype.card_subtype]
    have hcomp : (Finset.univ.filter fun v : Fin d => ∀ e ∈ M₀, v ∉ e) =
        (Finset.univ.filter fun v : Fin d => ∃ e ∈ M₀, v ∈ e)ᶜ := by
      ext v; simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hcov_card]
  have hcard_Q : Fintype.card Q = d - nu G := by
    rw [Fintype.card_sum, Fintype.card_coe, hcard_unmatched, ← hM₀_card]
    omega
  refine ⟨Q → Bool, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_bool, hcard_Q]
  · let q : Fin d → Q := fun i =>
      if h : ∃ e ∈ M₀, i ∈ e then
        Sum.inl ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      else
        Sum.inr ⟨i, fun e he hi => h ⟨e, he, hi⟩⟩
    let ax : Fin d → Bool := fun i =>
      if h : ∃ e ∈ M₀, i ∈ e then
        decide (∃ k ∈ Classical.choose h, k < i)
      else
        false
    have hq_adj : ∀ i j : Fin d, i ≠ j → q i = q j → G.Adj i j := by
      intro i j hij hq
      simp only [q] at hq
      split_ifs at hq with hi hj hj
      · have heq : Classical.choose hi = Classical.choose hj :=
          congrArg Subtype.val (Sum.inl.inj hq)
        have hmem_i : i ∈ Classical.choose hi := (Classical.choose_spec hi).2
        have hmem_j : j ∈ Classical.choose hi := heq ▸ (Classical.choose_spec hj).2
        exact pair_adj_of_mem_edge (hM₀.1 _ (Classical.choose_spec hi).1) hij hmem_i hmem_j
      · exact absurd (congrArg Subtype.val (Sum.inr.inj hq)) hij
    have hq_ax_ne : ∀ i j : Fin d, i ≠ j → q i = q j → ax i ≠ ax j := by
      intro i j hij hq
      simp only [q] at hq
      simp only [ax]
      split_ifs at hq ⊢ with hi hj hj
      · have heq : Classical.choose hi = Classical.choose hj :=
          congrArg Subtype.val (Sum.inl.inj hq)
        have hmem_i : i ∈ Classical.choose hi := (Classical.choose_spec hi).2
        have hmem_j : j ∈ Classical.choose hi := heq ▸ (Classical.choose_spec hj).2
        rw [← heq, ne_eq, decide_eq_decide]
        rw [lt_mem_edge_iff hij hmem_i hmem_j, lt_mem_edge_iff hij.symm hmem_j hmem_i]
        intro h
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact lt_asymm hlt (h.mpr hlt)
        · exact lt_asymm hgt (h.mp hgt)
      · exact absurd (congrArg Subtype.val (Sum.inr.inj hq)) hij
    have hq_inj : ∀ S ∈ Allowed, ∀ i ∈ S, ∀ j ∈ S, q i = q j → i = j := by
      intro S hS i hi j hj hq
      by_contra hij
      exact (hq_adj i j hij hq).2 S hS ⟨hi, hj⟩
    let flipZ : (Fin d → Bool) → Q → Bool := fun g r =>
      decide (∃ i : Fin d, q i = r ∧ ax i = false ∧ g i = true)
    let flipX : (Fin d → Bool) → Q → Bool := fun g r =>
      decide (∃ i : Fin d, q i = r ∧ ax i = true ∧ g i = true)
    have hflip_eq : ∀ g i, (if ax i then flipX g (q i) else flipZ g (q i)) = g i := by
      intro g i
      cases hax : ax i
      · simp only [Bool.false_eq_true, ↓reduceIte, flipZ]
        cases hgi : g i
        · rw [decide_eq_false_iff_not]
          rintro ⟨j, hjq, hjax, hjg⟩
          have hji : j = i := by
            by_contra hne
            exact hq_ax_ne j i hne hjq (hjax.trans hax.symm)
          subst hji; simp [hgi] at hjg
        · rw [decide_eq_true_iff]; exact ⟨i, rfl, hax, hgi⟩
      · simp only [↓reduceIte, flipX]
        cases hgi : g i
        · rw [decide_eq_false_iff_not]
          rintro ⟨j, hjq, hjax, hjg⟩
          have hji : j = i := by
            by_contra hne
            exact hq_ax_ne j i hne hjq (hjax.trans hax.symm)
          subst hji; simp [hgi] at hjg
        · rw [decide_eq_true_iff]; exact ⟨i, rfl, hax, hgi⟩
    let ρLoc : Finset (Fin d) → (Fin d → Bool) → Q → Matrix Bool Bool ℂ := fun S B r =>
      if h : ∃ i ∈ S, q i = r then
        let i := Classical.choose h
        (1 / 2 : ℂ) • (1 + sgn (B i) • pauli (ax i))
      else
        (1 / 2 : ℂ) • 1
    let ρLocSqrt : Finset (Fin d) → (Fin d → Bool) → Q → Matrix Bool Bool ℂ := fun S B r =>
      if h : ∃ i ∈ S, q i = r then
        let i := Classical.choose h
        (1 / 2 : ℂ) • (1 + sgn (B i) • pauli (ax i))
      else
        (Real.sqrt 2 : ℂ)⁻¹ • 1
    let F_loc : Fin d → Q → Matrix Bool Bool ℂ := fun i =>
      Function.update (fun _ => 1) (q i) (pauli (ax i))
    let K_loc : (Fin d → Bool) → Q → Matrix Bool Bool ℂ := fun g r =>
      clifford (flipZ g r) (flipX g r)
    let M : QMachine d Allowed (Q → Bool) (Q → Bool) Unit :=
      { ρ := fun S B => prodMat (ρLoc S B)
        K := fun g _ => prodMat (K_loc g)
        F := fun i => prodMat (F_loc i)
        ρ_psd := fun S _ B => by
          have hfactor : prodMat (ρLoc S B) =
              (prodMat (ρLocSqrt S B))ᴴ * prodMat (ρLocSqrt S B) := by
            rw [prodMat_conjTranspose, prodMat_mul]
            congr 1; funext r
            simp only [ρLoc, ρLocSqrt]
            split_ifs with h
            · set i := Classical.choose h
              have hstar_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
              simp only [Matrix.conjTranspose_smul, hstar_half, Matrix.conjTranspose_add,
                Matrix.conjTranspose_one, pauli_herm, star_sgn, Matrix.smul_mul,
                Matrix.mul_smul, smul_smul]
              have hsq : (1 + sgn (B i) • pauli (ax i)) * (1 + sgn (B i) • pauli (ax i)) =
                  (2 : ℂ) • (1 + sgn (B i) • pauli (ax i)) := by
                ext a b
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, pauli_mul_self,
                  sgn_mul_self, one_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                ring
              rw [hsq, smul_smul]; norm_num
            · simp only [Matrix.conjTranspose_smul, star_inv_sqrt2, Matrix.conjTranspose_one,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_mul_self, Matrix.one_mul]
          rw [hfactor]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        ρ_trace := fun S _ B => by
          rw [prodMat_trace]
          refine Finset.prod_eq_one fun r _ => ?_
          simp only [ρLoc]
          split_ifs with h
          · exact proj_trace_one _ _
          · exact half_one_trace
        ρ_loc := fun S _ B B' hBB' => by
          congr 1; funext r
          simp only [ρLoc]
          split_ifs with h
          · rw [hBB' (Classical.choose h) (Classical.choose_spec h).1]
          · rfl
        K_tp := fun g => by
          simp only [Finset.univ_unique, Finset.sum_singleton]
          rw [prodMat_conjTranspose, prodMat_mul]
          have : (fun r => (K_loc g r)ᴴ * K_loc g r) = fun _ => (1 : Matrix Bool Bool ℂ) := by
            funext r; exact clifford_unitary _ _
          rw [this, prodMat_one]
        F_le := fun i => by
          have hH : (prodMat (F_loc i))ᴴ = prodMat (F_loc i) := by
            rw [prodMat_conjTranspose]
            congr 1; funext r; simp only [F_loc]
            by_cases hr : r = q i
            · subst hr; simp [pauli_herm]
            · simp [hr]
          have h2 : prodMat (F_loc i) * prodMat (F_loc i) = 1 := by
            rw [prodMat_mul]
            have : (fun r => F_loc i r * F_loc i r) = fun _ => (1 : Matrix Bool Bool ℂ) := by
              funext r; simp only [F_loc]
              by_cases hr : r = q i
              · subst hr; simp [pauli_mul_self]
              · simp [hr]
            rw [this, prodMat_one]
          have hsub : (1 : Matrix (Q → Bool) (Q → Bool) ℂ) - prodMat (F_loc i) =
              1 + (-1 : ℂ) • prodMat (F_loc i) := by simp [sub_eq_add_neg]
          rw [hsub]
          exact one_add_sgn_smul_posSemidef _ hH h2 (-1) (by simp) (by norm_num)
        F_ge := fun i => by
          have hH : (prodMat (F_loc i))ᴴ = prodMat (F_loc i) := by
            rw [prodMat_conjTranspose]
            congr 1; funext r; simp only [F_loc]
            by_cases hr : r = q i
            · subst hr; simp [pauli_herm]
            · simp [hr]
          have h2 : prodMat (F_loc i) * prodMat (F_loc i) = 1 := by
            rw [prodMat_mul]
            have : (fun r => F_loc i r * F_loc i r) = fun _ => (1 : Matrix Bool Bool ℂ) := by
              funext r; simp only [F_loc]
              by_cases hr : r = q i
              · subst hr; simp [pauli_mul_self]
              · simp [hr]
            rw [this, prodMat_one]
          simpa using one_add_sgn_smul_posSemidef _ hH h2 1 (by simp) (by norm_num)
        read_loaded := fun S hS B g i hi => by
          simp only [Finset.univ_unique, Finset.sum_singleton]
          rw [prodMat_conjTranspose, prodMat_mul, prodMat_mul, prodMat_mul, prodMat_trace]
          rw [Finset.prod_eq_single (q i)]
          · simp only [F_loc, Function.update_self, K_loc]
            have htr : (pauli (ax i) * (clifford (flipZ g (q i)) (flipX g (q i)) *
                ρLoc S B (q i) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ)).trace =
                (((clifford (flipZ g (q i)) (flipX g (q i)))ᴴ * pauli (ax i) *
                clifford (flipZ g (q i)) (flipX g (q i))) * ρLoc S B (q i)).trace := by
              rw [show pauli (ax i) * (clifford (flipZ g (q i)) (flipX g (q i)) *
                  ρLoc S B (q i) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ) =
                  (pauli (ax i) * clifford (flipZ g (q i)) (flipX g (q i)) *
                  ρLoc S B (q i)) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ by
                    simp [Matrix.mul_assoc]]
              rw [Matrix.trace_mul_comm]
              simp [Matrix.mul_assoc]
            rw [htr, clifford_conj_pauli, hflip_eq, Matrix.smul_mul, Matrix.trace_smul]
            have hρi : ρLoc S B (q i) = (1 / 2 : ℂ) • (1 + sgn (B i) • pauli (ax i)) := by
              simp only [ρLoc]
              have hex : ∃ j ∈ S, q j = q i := ⟨i, hi, rfl⟩
              rw [dite_eq_left hex]
              have hjeq : Classical.choose hex = i :=
                hq_inj S hS _ (Classical.choose_spec hex).1 i hi (Classical.choose_spec hex).2
              simp [hjeq]
            rw [hρi, pauli_mul_proj_trace, smul_eq_mul, mul_comm]
          · intro r _ hr
            simp only [F_loc, Function.update_of_ne hr, Matrix.one_mul, K_loc]
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, clifford_unitary, Matrix.one_mul]
            simp only [ρLoc]
            split_ifs
            · exact proj_trace_one _ _
            · exact half_one_trace
          · intro h; exact absurd (Finset.mem_univ _) h
        read_other := fun S _ B g i hi => by
          simp only [Finset.univ_unique, Finset.sum_singleton]
          rw [prodMat_conjTranspose, prodMat_mul, prodMat_mul, prodMat_mul, prodMat_trace]
          refine Finset.prod_eq_zero (Finset.mem_univ (q i)) ?_
          simp only [F_loc, Function.update_self, K_loc]
          have htr : (pauli (ax i) * (clifford (flipZ g (q i)) (flipX g (q i)) *
              ρLoc S B (q i) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ)).trace =
              (((clifford (flipZ g (q i)) (flipX g (q i)))ᴴ * pauli (ax i) *
              clifford (flipZ g (q i)) (flipX g (q i))) * ρLoc S B (q i)).trace := by
            rw [show pauli (ax i) * (clifford (flipZ g (q i)) (flipX g (q i)) *
                ρLoc S B (q i) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ) =
                (pauli (ax i) * clifford (flipZ g (q i)) (flipX g (q i)) *
                ρLoc S B (q i)) * (clifford (flipZ g (q i)) (flipX g (q i)))ᴴ by
                  simp [Matrix.mul_assoc]]
            rw [Matrix.trace_mul_comm]
            simp [Matrix.mul_assoc]
          rw [htr, clifford_conj_pauli, hflip_eq, Matrix.smul_mul, Matrix.trace_smul]
          simp only [ρLoc]
          split_ifs with hex
          · set j := Classical.choose hex
            have hjS : j ∈ S := (Classical.choose_spec hex).1
            have hjq : q j = q i := (Classical.choose_spec hex).2
            have hji : j ≠ i := fun h => hi (h ▸ hjS)
            have hax_ne : ax j ≠ ax i := hq_ax_ne j i hji hjq
            have hax_eq : ax j = !(ax i) := by
              cases h1 : ax j <;> cases h2 : ax i <;> simp_all
            rw [hax_eq, pauli_mul_other_proj_trace, smul_zero]
          · rw [pauli_mul_half_one_trace, smul_zero] }
    refine ⟨M, ?_⟩
    have hsum : ∀ S ∈ Allowed, ∑ B : Fin d → Bool, M.ρ S B =
        (2 ^ d : ℂ) • prodMat (fun _ : Q => (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) :=
      fun S hS => sum_prod_rhoLoc_eq q ax S (hq_inj S hS) (ρLoc S) (fun _ _ => rfl)
    intro S hS S' hS'
    rw [hsum S hS, hsum S' hS']

end Matching

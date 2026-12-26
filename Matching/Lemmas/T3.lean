module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private lemma one_mem_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) : (1 : Matrix n n ℂ) ∈ evenSpan A :=
  Submodule.subset_span ⟨[], fun _ => by simp, by simp⟩

private lemma mul_mem_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) {x y : Matrix n n ℂ}
    (hx : x ∈ evenSpan A) (hy : y ∈ evenSpan A) : x * y ∈ evenSpan A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l1, hl1, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨l2, hl2, rfl⟩
      refine Submodule.subset_span ⟨l1 ++ l2, fun i => ?_, ?_⟩
      · rw [List.count_append]
        exact (hl1 i).add (hl2 i)
      · rw [List.map_append, List.prod_append]
    | zero => simp
    | add y1 y2 _ _ hy1 hy2 =>
      rw [mul_add]
      exact (evenSpan A).add_mem hy1 hy2
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact (evenSpan A).smul_mem c hy
  | zero => simp
  | add x1 x2 _ _ hx1 hx2 =>
    rw [add_mul]
    exact (evenSpan A).add_mem hx1 hx2
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact (evenSpan A).smul_mem c hx

private lemma list_prod_conjTranspose {ι n : Type} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (l : List ι) :
    (l.map A).prodᴴ = (l.reverse.map A).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [Matrix.conjTranspose_mul, (hA a).eq, ih, List.reverse_cons, List.map_append,
      List.prod_append]

private lemma conjTranspose_mem_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) {x : Matrix n n ℂ}
    (hx : x ∈ evenSpan A) : xᴴ ∈ evenSpan A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨l.reverse, fun i => ?_, list_prod_conjTranspose A hA l⟩
    simpa [List.count_reverse] using hl i
  | zero => simp
  | add x1 x2 _ _ hx1 hx2 =>
    rw [Matrix.conjTranspose_add]
    exact (evenSpan A).add_mem hx1 hx2
  | smul c x _ hx =>
    rw [Matrix.conjTranspose_smul]
    exact (evenSpan A).smul_mem (star c) hx

private lemma mul_pow_mem_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) {e y : Matrix n n ℂ}
    (he : e ∈ evenSpan A) (hy : y ∈ evenSpan A) (k : ℕ) : e * y ^ k ∈ evenSpan A := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem_evenSpan A ih hy

private lemma mul_aeval_mem_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) {e y : Matrix n n ℂ}
    (he : e ∈ evenSpan A) (hy : y ∈ evenSpan A) (p : Polynomial ℂ) :
    e * Polynomial.aeval y p ∈ evenSpan A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add]
    exact (evenSpan A).add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]
    exact (evenSpan A).smul_mem c (mul_pow_mem_evenSpan A he hy k)

private lemma rank_lt_of_orth_split {n : Type} [Fintype n] [DecidableEq n]
    {e e1 e2 : Matrix n n ℂ}
    (h1 : e1 * e1 = e1) (h2 : e2 * e2 = e2)
    (h12 : e1 * e2 = 0) (h21 : e2 * e1 = 0)
    (hsum : e1 + e2 = e) (hne1 : e1 ≠ 0) (hne2 : e2 ≠ 0) :
    e1.rank < e.rank ∧ e2.rank < e.rank := by
  let V := LinearMap.range e.mulVecLin
  let V1 := LinearMap.range e1.mulVecLin
  let V2 := LinearMap.range e2.mulVecLin
  have hle1 : V1 ≤ V := by
    rintro v ⟨w, rfl⟩
    refine ⟨e1 *ᵥ w, ?_⟩
    change e *ᵥ (e1 *ᵥ w) = e1 *ᵥ w
    rw [Matrix.mulVec_mulVec, ← hsum, add_mul, h1, h21, add_zero]
  have hle2 : V2 ≤ V := by
    rintro v ⟨w, rfl⟩
    refine ⟨e2 *ᵥ w, ?_⟩
    change e *ᵥ (e2 *ᵥ w) = e2 *ᵥ w
    rw [Matrix.mulVec_mulVec, ← hsum, add_mul, h12, h2, zero_add]
  have hsup : V1 ⊔ V2 = V := by
    refine le_antisymm (sup_le hle1 hle2) ?_
    rintro v ⟨w, rfl⟩
    have : e.mulVecLin w = e1.mulVecLin w + e2.mulVecLin w := by
      change e *ᵥ w = e1 *ᵥ w + e2 *ᵥ w
      rw [← hsum, Matrix.add_mulVec]
    rw [this]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  have hinf : V1 ⊓ V2 = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    have hv1 : e1 *ᵥ v = v := by
      rw [← hw1]; change e1 *ᵥ (e1 *ᵥ w1) = e1 *ᵥ w1
      rw [Matrix.mulVec_mulVec, h1]
    have hv2 : e2 *ᵥ v = v := by
      rw [← hw2]; change e2 *ᵥ (e2 *ᵥ w2) = e2 *ᵥ w2
      rw [Matrix.mulVec_mulVec, h2]
    change v = 0
    rw [← hv1, ← hv2, Matrix.mulVec_mulVec, h12, Matrix.zero_mulVec]
  have hadd : Module.finrank ℂ V1 + Module.finrank ℂ V2 = Module.finrank ℂ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
    rw [hsup, hinf, finrank_bot, add_zero] at this
    exact this.symm
  have hpos1 : 0 < Module.finrank ℂ V1 := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    by_contra h
    push Not at h
    apply hne1
    ext i j
    have : e1.mulVecLin (Pi.single j 1) = 0 := by
      have := h ⟨e1.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
      exact congrArg Subtype.val this
    have hij := congrFun this i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hij
  have hpos2 : 0 < Module.finrank ℂ V2 := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    by_contra h
    push Not at h
    apply hne2
    ext i j
    have : e2.mulVecLin (Pi.single j 1) = 0 := by
      have := h ⟨e2.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
      exact congrArg Subtype.val this
    have hij := congrFun this i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hij
  change Module.finrank ℂ V1 < Module.finrank ℂ V ∧ Module.finrank ℂ V2 < Module.finrank ℂ V
  omega

private lemma hermitian_comm_scalar_of_minimal {ι n : Type} [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ)
    {e y f : Matrix n n ℂ}
    (he_mem : e ∈ evenSpan A) (he_H : e.IsHermitian) (he_idem : e * e = e)
    (hfe : f * e ≠ 0)
    (hmin : ∀ e' ∈ evenSpan A, e'.IsHermitian → e' * e' = e' → f * e' ≠ 0 → e.rank ≤ e'.rank)
    (hy_mem : y ∈ evenSpan A) (hy_H : y.IsHermitian)
    (hey : e * y = y) (hye : y * e = y) :
    ∃ z : ℂ, y = z • e := by
  let U : Matrix n n ℂ := (hy_H.eigenvectorUnitary : Matrix n n ℂ)
  let μ : n → ℝ := hy_H.eigenvalues
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hy_H.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hy_H.eigenvectorUnitary
  have hspec : y = U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hy_H.spectral_theorem
  let S : Finset ℝ := Finset.univ.image μ
  let P : ℝ → Matrix n n ℂ := fun c =>
    U * Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) * Uᴴ
  have hP_aeval : ∀ c ∈ S, ∃ p : Polynomial ℂ, P c = Polynomial.aeval y p := by
    intro c hc
    let q : Polynomial ℝ := ∏ r ∈ S.erase c, Polynomial.C (c - r)⁻¹ * (Polynomial.X - Polynomial.C r)
    refine ⟨q.map (algebraMap ℝ ℂ), ?_⟩
    have hpow : ∀ k : ℕ, y ^ k = U * Matrix.diagonal (fun j => (μ j : ℂ) ^ k) * Uᴴ := by
      intro k
      induction k with
      | zero => simp [hU_mul]
      | succ k ih =>
        rw [pow_succ, ih, hspec]
        calc U * Matrix.diagonal (fun j => (μ j : ℂ) ^ k) * Uᴴ *
                (U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun j => (μ j : ℂ) ^ k) * (Uᴴ * U) *
                Matrix.diagonal (fun j => (μ j : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun j => (μ j : ℂ) ^ k) *
                Matrix.diagonal (fun j => (μ j : ℂ))) * Uᴴ := by rw [hU_mul', mul_one]
          _ = U * Matrix.diagonal (fun j => (μ j : ℂ) ^ (k + 1)) * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                simp [pow_succ]
    have hgen : ∀ p : Polynomial ℂ, Polynomial.aeval y p =
        U * Matrix.diagonal (fun j => p.eval (μ j : ℂ)) * Uᴴ := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 =>
        have hd : Matrix.diagonal (fun j => p1.eval (μ j : ℂ)) +
            Matrix.diagonal (fun j => p2.eval (μ j : ℂ)) =
            Matrix.diagonal (fun j => (p1 + p2).eval (μ j : ℂ)) := by
          ext i j
          by_cases h : i = j <;> simp [h]
        rw [map_add, hp1, hp2, ← add_mul, ← mul_add, hd]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          hpow k, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
        simp only [Polynomial.eval_monomial]
        rfl
    have hdiag : (fun j => (q.map (algebraMap ℝ ℂ)).eval (μ j : ℂ)) =
        (fun j => if μ j = c then (1 : ℂ) else 0) := by
      funext j
      have hj : μ j ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ j)
      have hqeval : (q.map (algebraMap ℝ ℂ)).eval (μ j : ℂ) = ((q.eval (μ j) : ℝ) : ℂ) := by
        simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) (μ j)
      rw [hqeval]
      by_cases hμ : μ j = c
      · simp only [hμ, ite_true]
        have : q.eval c = 1 := by
          simp only [q, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X]
          refine Finset.prod_eq_one ?_
          intro r hr
          have hne : c - r ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm
          exact inv_mul_cancel₀ hne
        simp [this]
      · simp only [hμ, ite_false]
        have : q.eval (μ j) = 0 := by
          simp only [q, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμ, hj⟩) ?_
          simp
        simp [this]
    rw [hgen (q.map (algebraMap ℝ ℂ)), hdiag]
  have hP_sum : ∑ c ∈ S, P c = 1 := by
    have : ∑ c ∈ S, Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) = 1 := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hi : μ i ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ i)
        simp [Finset.sum_ite_eq, hi]
      · simp [hij]
    calc ∑ c ∈ S, P c
        = ∑ c ∈ S, U * Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) * Uᴴ := rfl
      _ = U * (∑ c ∈ S, Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
            simp [Finset.mul_sum, Finset.sum_mul]
      _ = U * 1 * Uᴴ := by rw [this]
      _ = 1 := by simp [hU_mul]
  have he_sum : ∑ c ∈ S, e * P c = e := by
    rw [← Finset.mul_sum, hP_sum, mul_one]
  have hex : ∃ c ∈ S, e * P c ≠ 0 := by
    by_contra h
    push Not at h
    have : e = 0 := by
      rw [← he_sum]
      exact Finset.sum_eq_zero h
    exact hfe (by simp [this])
  rcases hex with ⟨c, hcS, hne_c⟩
  rcases hP_aeval c hcS with ⟨p, hp⟩
  have hcomm_ey : Commute e y := by
    change e * y = y * e
    rw [hey, hye]
  have hcomm_eP : e * P c = P c * e := by
    have hcomm_poly : ∀ q : Polynomial ℂ, e * Polynomial.aeval y q = Polynomial.aeval y q * e := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => rw [map_add, mul_add, add_mul, hp1, hp2]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, smul_mul_assoc]
        congr 1
        exact (Commute.pow_right hcomm_ey k).eq
    rw [hp]
    exact hcomm_poly p
  have hP_H : (P c).IsHermitian := by
    have hdiag_star : star (fun j => if μ j = c then (1 : ℂ) else 0) =
        (fun j => if μ j = c then (1 : ℂ) else 0) := by
      funext j
      by_cases hμ : μ j = c <;> simp [hμ]
    rw [Matrix.IsHermitian]
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, hdiag_star]
  have hP_idem : P c * P c = P c := by
    have hsq : (fun j => (if μ j = c then (1 : ℂ) else 0) * (if μ j = c then (1 : ℂ) else 0)) =
        (fun j => if μ j = c then (1 : ℂ) else 0) := by
      funext j
      by_cases hμ : μ j = c <;> simp [hμ]
    calc P c * P c
        = U * (Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) * (Uᴴ * U) *
            Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
              simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) *
            Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
              rw [hU_mul', mul_one]
      _ = P c := by
              rw [Matrix.diagonal_mul_diagonal, hsq]
  let e1 : Matrix n n ℂ := e * P c
  let e2 : Matrix n n ℂ := e - e1
  have he1_mem : e1 ∈ evenSpan A := by
    change e * P c ∈ evenSpan A
    rw [hp]
    exact mul_aeval_mem_evenSpan A he_mem hy_mem p
  have he2_mem : e2 ∈ evenSpan A := (evenSpan A).sub_mem he_mem he1_mem
  have he1_H : e1.IsHermitian := by
    rw [Matrix.IsHermitian]
    change (e * P c)ᴴ = e * P c
    rw [Matrix.conjTranspose_mul, hP_H.eq, he_H.eq, hcomm_eP]
  have he2_H : e2.IsHermitian := he_H.sub he1_H
  have he1_idem : e1 * e1 = e1 := by
    calc e1 * e1
        = e * (P c * e) * P c := by simp only [e1, Matrix.mul_assoc]
      _ = e * (e * P c) * P c := by rw [← hcomm_eP]
      _ = (e * e) * (P c * P c) := by simp only [Matrix.mul_assoc]
      _ = e1 := by rw [he_idem, hP_idem]
  have he_e1 : e * e1 = e1 := by
    change e * (e * P c) = e * P c
    rw [← Matrix.mul_assoc, he_idem]
  have he1_e : e1 * e = e1 := by
    change (e * P c) * e = e * P c
    rw [Matrix.mul_assoc, ← hcomm_eP, ← Matrix.mul_assoc, he_idem]
  have he2_idem : e2 * e2 = e2 := by
    calc e2 * e2
        = e * e - e * e1 - e1 * e + e1 * e1 := by
            simp only [e2, sub_mul, mul_sub]
            abel
      _ = e2 := by
            rw [he_idem, he_e1, he1_e, he1_idem]
            simp only [e2]
            abel
  have h12 : e1 * e2 = 0 := by
    simp only [e2, mul_sub, he1_e, he1_idem, sub_self]
  have h21 : e2 * e1 = 0 := by
    simp only [e2, sub_mul, he_e1, he1_idem, sub_self]
  have hsum : e1 + e2 = e := by simp only [e2, add_sub_cancel]
  have he2_zero : e2 = 0 := by
    by_contra hne2
    have ⟨hlt1, hlt2⟩ := rank_lt_of_orth_split he1_idem he2_idem h12 h21 hsum hne_c hne2
    have hsplit : f * e1 + f * e2 = f * e := by rw [← mul_add, hsum]
    by_cases hf1 : f * e1 = 0
    · have hf2 : f * e2 ≠ 0 := by
        intro hf2
        exact hfe (by rw [← hsplit, hf1, hf2, add_zero])
      exact not_lt_of_ge (hmin e2 he2_mem he2_H he2_idem hf2) hlt2
    · exact not_lt_of_ge (hmin e1 he1_mem he1_H he1_idem hf1) hlt1
  have he_eq : e = e * P c := sub_eq_zero.mp he2_zero
  have hyP : y * P c = (c : ℂ) • P c := by
    have hdiag_mul : (fun j => (μ j : ℂ) * (if μ j = c then (1 : ℂ) else 0)) =
        (fun j => (c : ℂ) * (if μ j = c then (1 : ℂ) else 0)) := by
      funext j
      by_cases hμ : μ j = c <;> simp [hμ]
    calc y * P c
        = U * (Matrix.diagonal (fun j => (μ j : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
              rw [hspec]; simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => (μ j : ℂ)) *
            Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
              rw [hU_mul', mul_one]
      _ = U * Matrix.diagonal (fun j => (c : ℂ) * (if μ j = c then (1 : ℂ) else 0)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal, hdiag_mul]
      _ = (c : ℂ) • P c := by
              have hs : Matrix.diagonal (fun j => (c : ℂ) * (if μ j = c then (1 : ℂ) else 0)) =
                  (c : ℂ) • Matrix.diagonal (fun j => if μ j = c then (1 : ℂ) else 0) := by
                rw [← Matrix.diagonal_smul]
                rfl
              rw [hs, mul_smul_comm, smul_mul_assoc]
  refine ⟨(c : ℂ), ?_⟩
  calc y = y * e := hye.symm
    _ = y * (e * P c) := by rw [← he_eq]
    _ = e * (y * P c) := by rw [← Matrix.mul_assoc, ← hcomm_ey.eq, Matrix.mul_assoc]
    _ = e * ((c : ℂ) • P c) := by rw [hyP]
    _ = (c : ℂ) • (e * P c) := by rw [mul_smul_comm]
    _ = (c : ℂ) • e := by rw [← he_eq]

theorem T3 {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (f : Matrix n n ℂ) (hf : f ≠ 0) :
    ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
      ∀ x ∈ evenSpan A, ∃ z : ℂ, e * x * e = z • e := by
  have _ := hA2
  have hex : ∃ k : ℕ, ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧ e.rank = k :=
    ⟨(1 : Matrix n n ℂ).rank, 1, one_mem_evenSpan A, Matrix.isHermitian_one, one_mul 1,
      by simpa using hf, rfl⟩
  classical
  obtain ⟨e, he_mem, he_H, he_idem, hfe, he_rank⟩ := Nat.find_spec hex
  have hmin : ∀ e' ∈ evenSpan A, e'.IsHermitian → e' * e' = e' → f * e' ≠ 0 → e.rank ≤ e'.rank := by
    intro e' he'_mem he'_H he'_idem hfe'
    rw [he_rank]
    exact Nat.find_min' hex ⟨e', he'_mem, he'_H, he'_idem, hfe', rfl⟩
  refine ⟨e, he_mem, he_H, he_idem, hfe, ?_⟩
  intro x hx
  let w : Matrix n n ℂ := e * x * e
  have hw_mem : w ∈ evenSpan A := mul_mem_evenSpan A (mul_mem_evenSpan A he_mem hx) he_mem
  have hwH_mem : wᴴ ∈ evenSpan A := conjTranspose_mem_evenSpan A hA hw_mem
  have hew : e * w = w := by
    change e * (e * x * e) = e * x * e
    simp only [← Matrix.mul_assoc, he_idem]
  have hwe : w * e = w := by
    change (e * x * e) * e = e * x * e
    rw [Matrix.mul_assoc, he_idem]
  have hewH : e * wᴴ = wᴴ := by
    have := congrArg Matrix.conjTranspose hwe
    simpa [Matrix.conjTranspose_mul, he_H.eq] using this
  have hwHe : wᴴ * e = wᴴ := by
    have := congrArg Matrix.conjTranspose hew
    simpa [Matrix.conjTranspose_mul, he_H.eq] using this
  let y1 : Matrix n n ℂ := (2⁻¹ : ℂ) • (w + wᴴ)
  let y2 : Matrix n n ℂ := (-Complex.I * 2⁻¹) • (w - wᴴ)
  have hy1_mem : y1 ∈ evenSpan A := (evenSpan A).smul_mem _ ((evenSpan A).add_mem hw_mem hwH_mem)
  have hy2_mem : y2 ∈ evenSpan A := (evenSpan A).smul_mem _ ((evenSpan A).sub_mem hw_mem hwH_mem)
  have hy1_H : y1.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [y1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    rw [hstar, add_comm]
  have hy2_H : y2.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [y2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hstar : star (-Complex.I * 2⁻¹) = -(-Complex.I * 2⁻¹) := by simp
    rw [hstar, neg_smul, ← smul_neg, neg_sub]
  have hey1 : e * y1 = y1 := by
    simp only [y1, mul_smul_comm, mul_add, hew, hewH]
  have hy1e : y1 * e = y1 := by
    simp only [y1, smul_mul_assoc, add_mul, hwe, hwHe]
  have hey2 : e * y2 = y2 := by
    simp only [y2, mul_smul_comm, mul_sub, hew, hewH]
  have hy2e : y2 * e = y2 := by
    simp only [y2, smul_mul_assoc, sub_mul, hwe, hwHe]
  obtain ⟨z1, hz1⟩ := hermitian_comm_scalar_of_minimal A he_mem he_H he_idem hfe hmin
    hy1_mem hy1_H hey1 hy1e
  obtain ⟨z2, hz2⟩ := hermitian_comm_scalar_of_minimal A he_mem he_H he_idem hfe hmin
    hy2_mem hy2_H hey2 hy2e
  refine ⟨z1 + Complex.I * z2, ?_⟩
  have hdecomp : w = y1 + Complex.I • y2 := by
    simp only [y1, y2, smul_smul]
    have hI : Complex.I * (-Complex.I * 2⁻¹) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-Complex.I * 2⁻¹)
          = -(Complex.I * Complex.I) * 2⁻¹ := by ring
        _ = (2⁻¹ : ℂ) := by simp
    rw [hI, ← smul_add, show (w + wᴴ) + (w - wᴴ) = (2 : ℂ) • w by
      rw [two_smul]; abel, smul_smul]
    norm_num
  change w = (z1 + Complex.I * z2) • e
  rw [hdecomp, hz1, hz2, add_smul, smul_smul]

end Matching

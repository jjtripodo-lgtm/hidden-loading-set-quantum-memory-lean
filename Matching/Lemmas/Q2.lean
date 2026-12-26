module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

private lemma sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by
  cases a <;> simp [sgn]

private lemma sgn_false : sgn false = 1 := by
  simp [sgn]

private lemma rect_mul_sum {α p q r : Type} [Fintype q]
    (s : Finset α) (A : Matrix p q ℂ) (f : α → Matrix q r ℂ) :
    A * ∑ a ∈ s, f a = ∑ a ∈ s, A * f a := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma rect_sum_mul {α p q r : Type} [Fintype q]
    (s : Finset α) (f : α → Matrix p q ℂ) (B : Matrix q r ℂ) :
    (∑ a ∈ s, f a) * B = ∑ a ∈ s, f a * B := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma posSemidef_sum {α n : Type} [Fintype n] [DecidableEq n]
    (s : Finset α) (f : α → Matrix n n ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma exists_herm_sqrt {n : Type} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    ∃ S : Matrix n n ℂ, Sᴴ = S ∧ S * S = Q := by
  have hQh : Q.IsHermitian := hQ.isHermitian
  let U : Matrix n n ℂ := (hQh.eigenvectorUnitary : Matrix n n ℂ)
  let ev : n → ℝ := hQh.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hQh.eigenvectorUnitary)
  have hQ_spec : Q = U * Matrix.diagonal (fun x => (ev x : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using hQh.spectral_theorem
  let Dsqrt : Matrix n n ℂ := Matrix.diagonal fun x => (Real.sqrt (ev x) : ℂ)
  refine ⟨U * Dsqrt * Uᴴ, ?_, ?_⟩
  · have hDh : Dsqrtᴴ = Dsqrt := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [Dsqrt, Matrix.conjTranspose_apply]
      · simp [Dsqrt, hxy, Ne.symm hxy, Matrix.conjTranspose_apply]
    simp [Matrix.conjTranspose_mul, hDh, Matrix.mul_assoc]
  · rw [hQ_spec]
    have hDsq : Dsqrt * Dsqrt = Matrix.diagonal fun x => (ev x : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext x
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hQ.eigenvalues_nonneg x)]
    calc
      (U * Dsqrt * Uᴴ) * (U * Dsqrt * Uᴴ)
          = U * Dsqrt * (Uᴴ * U) * Dsqrt * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᴴ := by rw [hU_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun x => (ev x : ℂ)) * Uᴴ := by rw [hDsq]

private lemma trace_im_eq_zero_of_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : A.trace.im = 0 :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm

private lemma trace_re_nonneg_of_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private lemma proj_mul_posSemidef_trace_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have heq : (P * Q).trace = (P * Q * Pᴴ).trace := by
    rw [Matrix.trace_mul_comm (P * Q) Pᴴ, ← Matrix.mul_assoc, hPh, hPidem]
  rw [heq]
  exact trace_re_nonneg_of_posSemidef (hQ.mul_mul_conjTranspose_same P)

private lemma proj_mul_posSemidef_eq_zero_of_trace_re_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hQ : Q.PosSemidef)
    (htr : (P * Q).trace.re = 0) : P * Q = 0 := by
  obtain ⟨S, hSh, hSS⟩ := exists_herm_sqrt hQ
  have heq : (P * Q).trace = ((P * S)ᴴ * (P * S)).trace := by
    calc
      (P * Q).trace = (P * (S * S)).trace := by rw [hSS]
      _ = ((P * P) * (S * S)).trace := by rw [hPidem]
      _ = (P * (P * (S * S))).trace := by rw [Matrix.mul_assoc]
      _ = ((P * (S * S)) * P).trace := Matrix.trace_mul_comm P _
      _ = ((P * S) * (S * P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * P) * (P * S)).trace := Matrix.trace_mul_comm (P * S) (S * P)
      _ = ((P * S)ᴴ * (P * S)).trace := by
        rw [Matrix.conjTranspose_mul, hSh, hPh]
  have him : ((P * S)ᴴ * (P * S)).trace.im = 0 :=
    trace_im_eq_zero_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (P * S))
  have hre : ((P * S)ᴴ * (P * S)).trace.re = 0 := by
    rw [← heq]; exact htr
  have hcz : ((P * S)ᴴ * (P * S)).trace = 0 := Complex.ext hre him
  have hPS : P * S = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hcz
  calc
    P * Q = P * (S * S) := by rw [hSS]
    _ = (P * S) * S := (Matrix.mul_assoc P S S).symm
    _ = 0 := by rw [hPS, Matrix.zero_mul]

private lemma posSemidef_kronecker_one {m κ : Type} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) A (1 : Matrix κ κ ℂ)).PosSemidef :=
  hA.kronecker Matrix.PosSemidef.one

private lemma kronecker_one_sub {m κ : Type} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] (F : Matrix m m ℂ) :
    (1 : Matrix (m × κ) (m × κ) ℂ) - Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ) =
      Matrix.kroneckerMap (· * ·) (1 - F) (1 : Matrix κ κ ℂ) := by
  ext ⟨y₁, k₁⟩ ⟨y₂, k₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y₁ = y₂ <;> by_cases hk : k₁ = k₂ <;> simp [hy, hk]

private lemma kronecker_one_add {m κ : Type} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] (F : Matrix m m ℂ) :
    (1 : Matrix (m × κ) (m × κ) ℂ) + Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ) =
      Matrix.kroneckerMap (· * ·) (1 + F) (1 : Matrix κ κ ℂ) := by
  ext ⟨y₁, k₁⟩ ⟨y₂, k₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y₁ = y₂ <;> by_cases hk : k₁ = k₂ <;> simp [hy, hk]

private lemma one_sub_kronecker_one_posSemidef {m κ : Type} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {F : Matrix m m ℂ} (h : (1 - F).PosSemidef) :
    (1 - Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ)).PosSemidef := by
  rw [kronecker_one_sub]
  exact posSemidef_kronecker_one h

private lemma one_add_kronecker_one_posSemidef {m κ : Type} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {F : Matrix m m ℂ} (h : (1 + F).PosSemidef) :
    (1 + Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ)).PosSemidef := by
  rw [kronecker_one_add]
  exact posSemidef_kronecker_one h

private lemma stack_conjTranspose_mul {m κ r : Type} [Fintype m] [Fintype κ]
    (A B : κ → Matrix m r ℂ) :
    (Matrix.of (fun (p : m × κ) t => A p.2 p.1 t))ᴴ *
        (Matrix.of (fun (p : m × κ) t => B p.2 p.1 t)) =
      ∑ k : κ, (A k)ᴴ * B k := by
  ext t₁ t₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  rfl

private lemma kronecker_one_mul_stack {m κ r : Type} [Fintype m] [Fintype κ] [DecidableEq κ]
    (F : Matrix m m ℂ) (A : κ → Matrix m r ℂ) :
    Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ) *
        Matrix.of (fun (p : m × κ) t => A p.2 p.1 t) =
      Matrix.of (fun (p : m × κ) t => (F * A p.2) p.1 t) := by
  ext ⟨y, k⟩ t
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  have hk_term : ∀ k' : κ,
      (∑ y' : m, (Matrix.kroneckerMap (· * ·) F (1 : Matrix κ κ ℂ)) (y, k) (y', k') *
          (Matrix.of (fun (p : m × κ) t => A p.2 p.1 t)) (y', k') t) =
        if k = k' then (F * A k') y t else 0 := by
    intro k'
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_eq]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun y' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
  simp_rw [hk_term]
  simp [Matrix.of_apply]

private theorem q2_partA
    (hT1 : ∀ {n : Type} [Fintype n] [DecidableEq n] (X ρ : Matrix n n ℂ),
      (1 - X).PosSemidef → (1 + X).PosSemidef → ρ.PosSemidef → ∀ b : Bool,
      (X * ρ).trace = sgn b * ρ.trace → X * ρ = sgn b • ρ)
    {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) {n m κ : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (M : QMachine d Allowed n m κ) (hM : M.HidesSet) :
    ∃ (r : ℕ) (D : Matrix (Fin r) (Fin r) ℂ)
      (ρ' : Finset (Fin d) → (Fin d → Bool) → Matrix (Fin r) (Fin r) ℂ)
      (A : Fin d → Matrix (Fin r) (Fin r) ℂ)
      (J : (Fin d → Bool) → Matrix (m × κ) (Fin r) ℂ),
      0 < r ∧ D.PosDef ∧
      (∀ S ∈ Allowed, ∑ B, ρ' S B = D) ∧
      (∀ i, (A i).IsHermitian ∧ A i * A i = 1) ∧
      (∀ S ∈ Allowed, ∀ i ∈ S, ∀ B, A i * ρ' S B = sgn (B i) • ρ' S B) ∧
      (∀ g, (J g)ᴴ * J g = 1) ∧
      (∀ g i, (J g)ᴴ * Matrix.kroneckerMap (· * ·) (M.F i) (1 : Matrix κ κ ℂ) * J g =
        sgn (g i) • A i) := by
  classical
  -- Step 1: Pick S₀ ∈ Allowed and define the common average loaded state σ
  obtain ⟨S₀, hS₀⟩ := hne
  let σ : Matrix n n ℂ := ∑ B : Fin d → Bool, M.ρ S₀ B
  have hσ_eq : ∀ S ∈ Allowed, ∑ B : Fin d → Bool, M.ρ S B = σ := fun S hS =>
    hM S hS S₀ hS₀
  have hσ_psd : σ.PosSemidef :=
    posSemidef_sum Finset.univ (fun B => M.ρ S₀ B) (fun B _ => M.ρ_psd S₀ hS₀ B)
  have hσ_tr : σ.trace = (2 ^ d : ℂ) := by
    calc
      σ.trace = ∑ B : Fin d → Bool, (M.ρ S₀ B).trace := by
        simp [σ, Matrix.trace_sum]
      _ = ∑ _B : Fin d → Bool, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun B _ => M.ρ_trace S₀ hS₀ B
      _ = (Fintype.card (Fin d → Bool) : ℂ) := by simp
      _ = (2 ^ d : ℂ) := by simp
  have hσ_tr_ne : σ.trace ≠ 0 := by
    rw [hσ_tr]
    exact pow_ne_zero d (by norm_num)
  -- Step 2: Spectral decomposition of σ and restriction to its positive eigenspace
  have hσ_h : σ.IsHermitian := hσ_psd.isHermitian
  let U : Matrix n n ℂ := (hσ_h.eigenvectorUnitary : Matrix n n ℂ)
  let ev : n → ℝ := hσ_h.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hσ_h.eigenvectorUnitary)
  have hσ_spec : σ = U * Matrix.diagonal (fun x => (ev x : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using hσ_h.spectral_theorem
  have hev_nonneg : ∀ x : n, 0 ≤ ev x := hσ_psd.eigenvalues_nonneg
  have hpos_exists : ∃ x : n, 0 < ev x := by
    by_contra hall
    push Not at hall
    have hev_zero : ∀ x : n, ev x = 0 := fun x => le_antisymm (hall x) (hev_nonneg x)
    have hdiag_zero : Matrix.diagonal (fun x : n => (ev x : ℂ)) = 0 := by
      ext x y
      by_cases hxy : x = y <;> simp [hxy, hev_zero]
    have hσ_zero : σ = 0 := by
      rw [hσ_spec, hdiag_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact hσ_tr_ne (by simp [hσ_zero])
  let posType := {x : n // 0 < ev x}
  let r : ℕ := Fintype.card posType
  have hr_pos : 0 < r := by
    have : Nonempty posType := ⟨⟨hpos_exists.choose, hpos_exists.choose_spec⟩⟩
    exact Fintype.card_pos
  let e : Fin r ≃ posType := (Fintype.equivFin posType).symm
  let V : Matrix n (Fin r) ℂ := Matrix.of fun x t => U x (e t).1
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun t => (ev (e t).1 : ℂ)
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun t => ((ev (e t).1 : ℂ))⁻¹
  have hV_iso : Vᴴ * V = 1 := by
    ext t₁ t₂
    have h1 : (Vᴴ * V) t₁ t₂ = (Uᴴ * U) (e t₁).1 (e t₂).1 := by
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hU_mul, Matrix.one_apply, Matrix.one_apply]
    have hinj : (e t₁).1 = (e t₂).1 ↔ t₁ = t₂ := by
      constructor
      · intro h; exact e.injective (Subtype.ext h)
      · intro h; subst h; rfl
    simp [hinj]
  have hD_posDef : D.PosDef := by
    refine Matrix.PosDef.diagonal fun t => ?_
    exact Complex.zero_lt_real.mpr (e t).2
  have hD_mul_inv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext t₁ t₂
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hne0 : (ev (e t₁).1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (e t₁).2)
      exact mul_inv_cancel₀ hne0
    · simp [ht]
  have hcancel_D : ∀ X Y : Matrix (Fin r) (Fin r) ℂ, X * D = Y * D → X = Y := by
    intro X Y hXY
    calc
      X = X * (D * Dinv) := by rw [hD_mul_inv, Matrix.mul_one]
      _ = (X * D) * Dinv := (Matrix.mul_assoc X D Dinv).symm
      _ = (Y * D) * Dinv := by rw [hXY]
      _ = Y * (D * Dinv) := Matrix.mul_assoc Y D Dinv
      _ = Y := by rw [hD_mul_inv, Matrix.mul_one]
  have hVDV : V * D * Vᴴ = σ := by
    rw [hσ_spec]
    ext x y
    calc
      (V * D * Vᴴ) x y
          = ∑ t : Fin r, (U x (e t).1 * (ev (e t).1 : ℂ)) * star (U y (e t).1) := by
              simp [V, D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      _ = ∑ z : posType, (U x z.1 * (ev z.1 : ℂ)) * star (U y z.1) :=
            Equiv.sum_comp e (fun z : posType => (U x z.1 * (ev z.1 : ℂ)) * star (U y z.1))
      _ = ∑ z ∈ Finset.univ.filter (fun z : n => 0 < ev z),
            (U x z * (ev z : ℂ)) * star (U y z) := by
              symm
              exact Finset.sum_subtype (Finset.univ.filter (fun z : n => 0 < ev z))
                (p := fun z : n => 0 < ev z) (fun z => by simp)
                (fun z : n => (U x z * (ev z : ℂ)) * star (U y z))
      _ = ∑ z : n, (U x z * (ev z : ℂ)) * star (U y z) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
            have hz0 : ev z = 0 := le_antisymm hz (hev_nonneg z)
            simp [hz0]
      _ = (U * Matrix.diagonal (fun z => (ev z : ℂ)) * Uᴴ) x y := by
            simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hVσV : Vᴴ * σ * V = D := by
    rw [← hVDV]
    calc
      Vᴴ * (V * D * Vᴴ) * V = (Vᴴ * V) * D * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hV_iso, Matrix.one_mul, Matrix.mul_one]
  -- Support projection P = 1 - V * Vᴴ
  let P : Matrix n n ℂ := 1 - V * Vᴴ
  have hPh : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hPidem : P * P = P := by
    calc
      (1 - V * Vᴴ) * (1 - V * Vᴴ)
          = 1 - V * Vᴴ - V * Vᴴ + V * (Vᴴ * V) * Vᴴ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]
              abel
      _ = 1 - V * Vᴴ := by
            rw [hV_iso, Matrix.mul_one]
            abel
  have hPσ : P * σ = 0 := by
    rw [← hVDV]
    calc
      (1 - V * Vᴴ) * (V * D * Vᴴ)
          = V * D * Vᴴ - (V * (Vᴴ * V)) * D * Vᴴ := by
              simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hV_iso, Matrix.mul_one, sub_self]
  have hVV_ρ : ∀ S ∈ Allowed, ∀ B, V * Vᴴ * M.ρ S B = M.ρ S B := by
    intro S hS B
    have hsum_re : ∑ B' : Fin d → Bool, (P * M.ρ S B').trace.re = 0 := by
      have h1 : ∑ B' : Fin d → Bool, (P * M.ρ S B').trace = 0 := by
        calc
          ∑ B' : Fin d → Bool, (P * M.ρ S B').trace
              = (∑ B' : Fin d → Bool, P * M.ρ S B').trace := (Matrix.trace_sum _ _).symm
          _ = (P * ∑ B' : Fin d → Bool, M.ρ S B').trace := by rw [rect_mul_sum]
          _ = (P * σ).trace := by rw [hσ_eq S hS]
          _ = 0 := by rw [hPσ, Matrix.trace_zero]
      have := congrArg Complex.re h1
      simpa using this
    have hall_re : ∀ B' ∈ (Finset.univ : Finset (Fin d → Bool)),
        (P * M.ρ S B').trace.re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun B' _ =>
        proj_mul_posSemidef_trace_re_nonneg hPh hPidem (M.ρ_psd S hS B')).mp hsum_re
    have hPρ : P * M.ρ S B = 0 :=
      proj_mul_posSemidef_eq_zero_of_trace_re_eq_zero hPh hPidem (M.ρ_psd S hS B)
        (hall_re B (Finset.mem_univ B))
    have : M.ρ S B - V * Vᴴ * M.ρ S B = 0 := by
      simpa [P, Matrix.sub_mul] using hPρ
    exact (sub_eq_zero.mp this).symm
  have hρ_VV : ∀ S ∈ Allowed, ∀ B, M.ρ S B * V * Vᴴ = M.ρ S B := by
    intro S hS B
    have h := congrArg Matrix.conjTranspose (hVV_ρ S hS B)
    have hρh : (M.ρ S B)ᴴ = M.ρ S B := (M.ρ_psd S hS B).isHermitian
    simpa [Matrix.conjTranspose_mul, hρh, Matrix.mul_assoc] using h
  -- Compressed states ρ'
  let ρ' : Finset (Fin d) → (Fin d → Bool) → Matrix (Fin r) (Fin r) ℂ :=
    fun S B => Vᴴ * M.ρ S B * V
  have hVρ'V : ∀ S ∈ Allowed, ∀ B, V * ρ' S B * Vᴴ = M.ρ S B := by
    intro S hS B
    calc
      V * (Vᴴ * M.ρ S B * V) * Vᴴ
          = (V * Vᴴ * M.ρ S B) * V * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = M.ρ S B * V * Vᴴ := by rw [hVV_ρ S hS B]
      _ = M.ρ S B := hρ_VV S hS B
  have hρ'_psd : ∀ S ∈ Allowed, ∀ B, (ρ' S B).PosSemidef := fun S hS B =>
    (M.ρ_psd S hS B).conjTranspose_mul_mul_same V
  have hρ'_tr : ∀ S ∈ Allowed, ∀ B, (ρ' S B).trace = 1 := by
    intro S hS B
    calc
      (Vᴴ * M.ρ S B * V).trace = (V * (Vᴴ * M.ρ S B)).trace := Matrix.trace_mul_comm _ V
      _ = (V * Vᴴ * M.ρ S B).trace := by rw [Matrix.mul_assoc]
      _ = (M.ρ S B).trace := by rw [hVV_ρ S hS B]
      _ = 1 := M.ρ_trace S hS B
  have hρ'_sum : ∀ S ∈ Allowed, ∑ B : Fin d → Bool, ρ' S B = D := by
    intro S hS
    calc
      ∑ B : Fin d → Bool, Vᴴ * M.ρ S B * V
          = (∑ B : Fin d → Bool, Vᴴ * M.ρ S B) * V :=
              (rect_sum_mul Finset.univ (fun B => Vᴴ * M.ρ S B) V).symm
      _ = (Vᴴ * ∑ B : Fin d → Bool, M.ρ S B) * V := by
            rw [rect_mul_sum Finset.univ Vᴴ (fun B => M.ρ S B)]
      _ = Vᴴ * σ * V := by rw [hσ_eq S hS]
      _ = D := hVσV
  -- Stinespring isometries J g and dilated observables X g i
  let J : (Fin d → Bool) → Matrix (m × κ) (Fin r) ℂ :=
    fun g => Matrix.of fun p t => (M.K g p.2 * V) p.1 t
  have hJ_iso : ∀ g, (J g)ᴴ * J g = 1 := by
    intro g
    calc
      (J g)ᴴ * J g = ∑ k : κ, (M.K g k * V)ᴴ * (M.K g k * V) :=
        stack_conjTranspose_mul (fun k => M.K g k * V) (fun k => M.K g k * V)
      _ = ∑ k : κ, Vᴴ * ((M.K g k)ᴴ * M.K g k) * V := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (∑ k : κ, Vᴴ * ((M.K g k)ᴴ * M.K g k)) * V :=
            (rect_sum_mul Finset.univ (fun k => Vᴴ * ((M.K g k)ᴴ * M.K g k)) V).symm
      _ = (Vᴴ * ∑ k : κ, (M.K g k)ᴴ * M.K g k) * V := by
            rw [rect_mul_sum Finset.univ Vᴴ (fun k => (M.K g k)ᴴ * M.K g k)]
      _ = (Vᴴ * (1 : Matrix n n ℂ)) * V := by rw [M.K_tp g]
      _ = Vᴴ * V := by rw [Matrix.mul_one]
      _ = 1 := hV_iso
  let G : Fin d → Matrix (m × κ) (m × κ) ℂ :=
    fun i => Matrix.kroneckerMap (· * ·) (M.F i) (1 : Matrix κ κ ℂ)
  let X : (Fin d → Bool) → Fin d → Matrix (Fin r) (Fin r) ℂ :=
    fun g i => (J g)ᴴ * G i * J g
  have hX_le : ∀ g i, (1 - X g i).PosSemidef := by
    intro g i
    have heq : 1 - X g i = (J g)ᴴ *
        Matrix.kroneckerMap (· * ·) (1 - M.F i) (1 : Matrix κ κ ℂ) * J g := by
      calc
        1 - (J g)ᴴ * G i * J g
            = (J g)ᴴ * (1 : Matrix (m × κ) (m × κ) ℂ) * J g - (J g)ᴴ * G i * J g := by
                rw [Matrix.mul_one, hJ_iso g]
        _ = (J g)ᴴ * ((1 : Matrix (m × κ) (m × κ) ℂ) - G i) * J g := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = (J g)ᴴ * Matrix.kroneckerMap (· * ·) (1 - M.F i) (1 : Matrix κ κ ℂ) * J g := by
              rw [kronecker_one_sub]
    rw [heq]
    exact (posSemidef_kronecker_one (M.F_le i)).conjTranspose_mul_mul_same (J g)
  have hX_ge : ∀ g i, (1 + X g i).PosSemidef := by
    intro g i
    have heq : 1 + X g i = (J g)ᴴ *
        Matrix.kroneckerMap (· * ·) (1 + M.F i) (1 : Matrix κ κ ℂ) * J g := by
      calc
        1 + (J g)ᴴ * G i * J g
            = (J g)ᴴ * (1 : Matrix (m × κ) (m × κ) ℂ) * J g + (J g)ᴴ * G i * J g := by
                rw [Matrix.mul_one, hJ_iso g]
        _ = (J g)ᴴ * ((1 : Matrix (m × κ) (m × κ) ℂ) + G i) * J g := by
              simp only [Matrix.mul_add, Matrix.add_mul]
        _ = (J g)ᴴ * Matrix.kroneckerMap (· * ·) (1 + M.F i) (1 : Matrix κ κ ℂ) * J g := by
              rw [kronecker_one_add]
    rw [heq]
    exact (posSemidef_kronecker_one (M.F_ge i)).conjTranspose_mul_mul_same (J g)
  have hX_eq_sum : ∀ g i, X g i = Vᴴ * (∑ k : κ, (M.K g k)ᴴ * M.F i * M.K g k) * V := by
    intro g i
    have hGJ : G i * J g = Matrix.of (fun (p : m × κ) t => (M.F i * (M.K g p.2 * V)) p.1 t) :=
      kronecker_one_mul_stack (M.F i) (fun k => M.K g k * V)
    calc
      X g i = (J g)ᴴ * (G i * J g) := Matrix.mul_assoc (J g)ᴴ (G i) (J g)
      _ = (Matrix.of (fun (p : m × κ) t => (M.K g p.2 * V) p.1 t))ᴴ *
            Matrix.of (fun (p : m × κ) t => (M.F i * (M.K g p.2 * V)) p.1 t) := by
            rw [hGJ]
      _ = ∑ k : κ, (M.K g k * V)ᴴ * (M.F i * (M.K g k * V)) :=
            stack_conjTranspose_mul (fun k => M.K g k * V) (fun k => M.F i * (M.K g k * V))
      _ = ∑ k : κ, Vᴴ * ((M.K g k)ᴴ * M.F i * M.K g k) * V := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (∑ k : κ, Vᴴ * ((M.K g k)ᴴ * M.F i * M.K g k)) * V :=
            (rect_sum_mul Finset.univ (fun k => Vᴴ * ((M.K g k)ᴴ * M.F i * M.K g k)) V).symm
      _ = Vᴴ * (∑ k : κ, (M.K g k)ᴴ * M.F i * M.K g k) * V := by
            rw [rect_mul_sum Finset.univ Vᴴ (fun k => (M.K g k)ᴴ * M.F i * M.K g k)]
  have hX_tr : ∀ S ∈ Allowed, ∀ B g i,
      (X g i * ρ' S B).trace =
        (M.F i * ∑ k : κ, M.K g k * M.ρ S B * (M.K g k)ᴴ).trace := by
    intro S hS B g i
    rw [hX_eq_sum]
    set Q : Matrix n n ℂ := ∑ k : κ, (M.K g k)ᴴ * M.F i * M.K g k
    calc
      (Vᴴ * Q * V * ρ' S B).trace
          = (Vᴴ * (Q * V * ρ' S B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q * V * ρ' S B) * Vᴴ).trace := Matrix.trace_mul_comm Vᴴ _
      _ = (Q * (V * ρ' S B * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * M.ρ S B).trace := by rw [hVρ'V S hS B]
      _ = ∑ k : κ, ((M.K g k)ᴴ * M.F i * M.K g k * M.ρ S B).trace := by
            simp only [Q, Finset.sum_mul, Matrix.trace_sum]
      _ = ∑ k : κ, (M.F i * (M.K g k * M.ρ S B * (M.K g k)ᴴ)).trace := by
            refine Finset.sum_congr rfl fun k _ => ?_
            calc
              ((M.K g k)ᴴ * M.F i * M.K g k * M.ρ S B).trace
                  = ((M.K g k)ᴴ * (M.F i * M.K g k * M.ρ S B)).trace := by
                      simp only [Matrix.mul_assoc]
              _ = ((M.F i * M.K g k * M.ρ S B) * (M.K g k)ᴴ).trace :=
                    Matrix.trace_mul_comm (M.K g k)ᴴ _
              _ = (M.F i * (M.K g k * M.ρ S B * (M.K g k)ᴴ)).trace := by
                    simp only [Matrix.mul_assoc]
      _ = (M.F i * ∑ k : κ, M.K g k * M.ρ S B * (M.K g k)ᴴ).trace := by
            rw [← Matrix.trace_sum, ← Finset.mul_sum]
  have hX_eig : ∀ S ∈ Allowed, ∀ i ∈ S, ∀ B g,
      X g i * ρ' S B = (sgn (B i) * sgn (g i)) • ρ' S B := by
    intro S hS i hi B g
    have htr : (X g i * ρ' S B).trace = sgn (xor (B i) (g i)) * (ρ' S B).trace := by
      rw [hX_tr S hS B g i, M.read_loaded S hS B g i hi, hρ'_tr S hS B, mul_one, sgn_xor]
    have hres := hT1 (X g i) (ρ' S B) (hX_le g i) (hX_ge g i) (hρ'_psd S hS B)
      (xor (B i) (g i)) htr
    rwa [sgn_xor] at hres
  -- Define A i := X (fun _ => false) i and conclude Part A
  let A : Fin d → Matrix (Fin r) (Fin r) ℂ := fun i => X (fun _ => false) i
  have hA_eig : ∀ S ∈ Allowed, ∀ i ∈ S, ∀ B, A i * ρ' S B = sgn (B i) • ρ' S B := by
    intro S hS i hi B
    simpa [A, sgn_false] using hX_eig S hS i hi B (fun _ => false)
  have hX_eq_A : ∀ g i, X g i = sgn (g i) • A i := by
    intro g i
    obtain ⟨Si, hSi, hiSi⟩ := hcov i
    refine hcancel_D (X g i) (sgn (g i) • A i) ?_
    rw [← hρ'_sum Si hSi, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hX_eig Si hSi i hiSi B g, Matrix.smul_mul, hA_eig Si hSi i hiSi B, smul_smul, mul_comm]
  have hA_herm : ∀ i, (A i).IsHermitian := by
    intro i
    have h1 : (1 - A i)ᴴ = 1 - A i := (hX_le (fun _ => false) i).isHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one] at h1
    exact sub_right_inj.mp h1
  have hA_sq : ∀ i, A i * A i = 1 := by
    intro i
    obtain ⟨Si, hSi, hiSi⟩ := hcov i
    refine hcancel_D (A i * A i) 1 ?_
    rw [← hρ'_sum Si hSi, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_assoc, hA_eig Si hSi i hiSi B, Matrix.mul_smul, hA_eig Si hSi i hiSi B,
      smul_smul, sgn_mul_self, one_smul, Matrix.one_mul]
  exact ⟨r, D, ρ', A, J, hr_pos, hD_posDef, hρ'_sum, fun i => ⟨hA_herm i, hA_sq i⟩,
    hA_eig, hJ_iso, hX_eq_A⟩

private lemma q2_step3_commute {d r : ℕ} {Allowed : Set (Finset (Fin d))}
    (D : Matrix (Fin r) (Fin r) ℂ) (hD : D.PosDef)
    (ρ' : Finset (Fin d) → (Fin d → Bool) → Matrix (Fin r) (Fin r) ℂ)
    (hsum : ∀ S ∈ Allowed, ∑ B, ρ' S B = D)
    (A : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hact : ∀ S ∈ Allowed, ∀ i ∈ S, ∀ B, A i * ρ' S B = sgn (B i) • ρ' S B) :
    ∀ i j, ¬ (neverTogether Allowed).Adj i j → A i * A j = A j * A i := by
  intro i j hnot
  by_cases hij : i = j
  · subst hij
    rfl
  · have hex : ∃ S ∈ Allowed, i ∈ S ∧ j ∈ S := by
      by_contra h
      push Not at h
      exact hnot ⟨hij, fun S hS ⟨hi, hj⟩ => h S hS hi hj⟩
    rcases hex with ⟨S, hS, hi, hj⟩
    have hmul : (A i * A j) * D = (A j * A i) * D := by
      rw [← hsum S hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Matrix.mul_assoc, hact S hS j hj B, Matrix.mul_smul, hact S hS i hi B, smul_smul,
          Matrix.mul_assoc, hact S hS i hi B, Matrix.mul_smul, hact S hS j hj B, smul_smul,
          mul_comm]
    have hinj : Function.Injective D.mulVec := by
      intro u v huv
      by_contra hne
      have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < star (u - v) ⬝ᵥ D *ᵥ (u - v) := hD.dotProduct_mulVec_pos hsub
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsurj : Function.Surjective D.mulVec := by
      have hlin : Function.Injective D.toLin' := by
        intro u v huv
        exact hinj (by simpa [Matrix.toLin'_apply] using huv)
      intro v
      obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hlin v
      exact ⟨w, by simpa [Matrix.toLin'_apply] using hw⟩
    have hvec : ∀ v, (A i * A j) *ᵥ v = (A j * A i) *ᵥ v := by
      intro v
      obtain ⟨w, rfl⟩ := hsurj v
      simpa [Matrix.mulVec_mulVec] using congrArg (fun M => M *ᵥ w) hmul
    ext a b
    have hcol := congrFun (hvec (Pi.single b 1)) a
    simpa [Matrix.mulVec_single] using hcol

private lemma q2_step4_intertwine
    (hT2 : ∀ {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
      (G : Matrix a a ℂ), (1 - G).PosSemidef → (1 + G).PosSemidef → ∀ J : Matrix a n ℂ,
      Jᴴ * J = 1 → ∀ A : Matrix n n ℂ, A.IsHermitian → A * A = 1 →
      Jᴴ * G * J = A → G * J = J * A)
    {r : ℕ} {mT κT : Type} [Fintype mT] [DecidableEq mT] [Fintype κT] [DecidableEq κT]
    (F : Matrix mT mT ℂ) (hF1 : (1 - F).PosSemidef) (hF2 : (1 + F).PosSemidef)
    (J : Matrix (mT × κT) (Fin r) ℂ) (hJ : Jᴴ * J = 1)
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (b : Bool)
    (h : Jᴴ * Matrix.kroneckerMap (· * ·) F (1 : Matrix κT κT ℂ) * J = sgn b • A) :
    Matrix.kroneckerMap (· * ·) F (1 : Matrix κT κT ℂ) * J = sgn b • (J * A) := by
  have hG1 : (1 - Matrix.kroneckerMap (· * ·) F (1 : Matrix κT κT ℂ)).PosSemidef :=
    one_sub_kronecker_one_posSemidef hF1
  have hG2 : (1 + Matrix.kroneckerMap (· * ·) F (1 : Matrix κT κT ℂ)).PosSemidef :=
    one_add_kronecker_one_posSemidef hF2
  have hAsgn : (sgn b • A).IsHermitian := by
    cases b <;> simp [sgn, hA]
  have hA2sgn : (sgn b • A) * (sgn b • A) = 1 := by
    cases b <;> simp [sgn, hA2]
  have hres := hT2 (Matrix.kroneckerMap (· * ·) F (1 : Matrix κT κT ℂ)) hG1 hG2 J hJ (sgn b • A)
    hAsgn hA2sgn h
  simpa [Matrix.mul_smul] using hres

theorem Q2
    (hT1 : ∀ {n : Type} [Fintype n] [DecidableEq n] (X ρ : Matrix n n ℂ),
      (1 - X).PosSemidef → (1 + X).PosSemidef → ρ.PosSemidef → ∀ b : Bool,
      (X * ρ).trace = sgn b * ρ.trace → X * ρ = sgn b • ρ)
    (hT2 : ∀ {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
      (G : Matrix a a ℂ), (1 - G).PosSemidef → (1 + G).PosSemidef → ∀ J : Matrix a n ℂ,
      Jᴴ * J = 1 → ∀ A : Matrix n n ℂ, A.IsHermitian → A * A = 1 →
      Jᴴ * G * J = A → G * J = J * A)
    {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) {n m κ : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (M : QMachine d Allowed n m κ) (hM : M.HidesSet) :
    ∃ (r : ℕ) (A : Fin d → Matrix (Fin r) (Fin r) ℂ)
      (J : (Fin d → Bool) → Matrix (m × κ) (Fin r) ℂ), 0 < r ∧
      (∀ i, (A i).IsHermitian ∧ A i * A i = 1) ∧
      (∀ i j, ¬ (neverTogether Allowed).Adj i j → A i * A j = A j * A i) ∧
      (∀ g, (J g)ᴴ * J g = 1) ∧
      ∀ g i, Matrix.kroneckerMap (· * ·) (M.F i) (1 : Matrix κ κ ℂ) * J g =
        sgn (g i) • (J g * A i) := by
  obtain ⟨r, D, ρ', A, J, hr_pos, hD_posDef, hρ'_sum, hA, hA_eig, hJ_iso, hJG⟩ :=
    q2_partA hT1 Allowed hne hcov M hM
  refine ⟨r, A, J, hr_pos, hA, ?_, hJ_iso, ?_⟩
  · exact q2_step3_commute D hD_posDef ρ' hρ'_sum A hA_eig
  · intro g i
    exact q2_step4_intertwine hT2 (M.F i) (M.F_le i) (M.F_ge i) (J g) (hJ_iso g)
      (A i) (hA i).1 (hA i).2 (g i) (hJG g i)

end Matching

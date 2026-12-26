module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private noncomputable def loadProb {d : ℕ} (S : Finset (Fin d)) (B z : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, if i ∈ S then (if z i = B i then (1 : ℝ) else 0) else (1 / 2 : ℝ)

private def cmdMap {d : ℕ} (g z y : Fin d → Bool) : ℝ :=
  if y = (fun i => xor (z i) (g i)) then 1 else 0

private def readBit {d : ℕ} (i : Fin d) (y : Fin d → Bool) : ℝ :=
  if y i then -1 else 1

private lemma sum_pi_bool_prod {d : ℕ} (w : Fin d → Bool → ℝ) :
    ∑ z : Fin d → Bool, ∏ j : Fin d, w j (z j) = ∏ j : Fin d, ∑ b : Bool, w j b :=
  (Fintype.prod_sum w).symm

private lemma bool_xor_sign (a b : Bool) :
    (if xor a b then (-1 : ℝ) else 1) = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp

private lemma sum_bool_eq_left (a : Bool) :
    ∑ b : Bool, (if b = a then (1 : ℝ) else 0) = 1 := by
  cases a <;> simp

private lemma sum_bool_eq_right (a : Bool) :
    ∑ b : Bool, (if a = b then (1 : ℝ) else 0) = 1 := by
  cases a <;> simp

private lemma sum_bool_eq_mul_sign (a b : Bool) :
    ∑ c : Bool, (if c = a then (1 : ℝ) else 0) * (if c = b then (1 : ℝ) else -1) =
      if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp

private lemma sum_bool_half_mul_sign (b : Bool) :
    ∑ c : Bool, (1 / 2 : ℝ) * (if c = b then (1 : ℝ) else -1) = 0 := by
  cases b <;> norm_num

private lemma prod_loadProb_mul_sign {d : ℕ} (S : Finset (Fin d)) (B g : Fin d → Bool) (i : Fin d) :
    ∑ z : Fin d → Bool, loadProb S B z * (if z i = g i then (1 : ℝ) else -1) =
      if i ∈ S then (if B i = g i then 1 else -1) else 0 := by
  let w : Fin d → Bool → ℝ := fun j b =>
    (if j ∈ S then (if b = B j then (1 : ℝ) else 0) else (1 / 2 : ℝ)) *
      (if j = i then (if b = g j then (1 : ℝ) else -1) else 1)
  have hfactor : ∀ z : Fin d → Bool,
      loadProb S B z * (if z i = g i then (1 : ℝ) else -1) = ∏ j : Fin d, w j (z j) := by
    intro z
    dsimp only [w]
    rw [Finset.prod_mul_distrib]
    simp [loadProb]
  simp_rw [hfactor]
  rw [sum_pi_bool_prod]
  have hterm : ∀ j : Fin d,
      ∑ b : Bool, w j b =
        if j = i then (if i ∈ S then (if B i = g i then 1 else -1) else 0) else 1 := by
    intro j
    dsimp only [w]
    by_cases hji : j = i
    · subst hji
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte]
        exact sum_bool_eq_mul_sign (B j) (g j)
      · simp only [hjS, ↓reduceIte]
        exact sum_bool_half_mul_sign (g j)
    · simp only [hji, ↓reduceIte, mul_one]
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte]
        exact sum_bool_eq_left (B j)
      · simp only [hjS, ↓reduceIte]
        norm_num
  simp_rw [hterm]
  simp

private lemma sum_loadProb_mul_cmd_read {d : ℕ} (S : Finset (Fin d)) (B g : Fin d → Bool) (i : Fin d) :
    ∑ z : Fin d → Bool, ∑ y : Fin d → Bool, loadProb S B z * cmdMap g z y * readBit i y =
      if i ∈ S then (if B i = g i then 1 else -1) else 0 := by
  have hinner : ∀ z : Fin d → Bool,
      ∑ y : Fin d → Bool, loadProb S B z * cmdMap g z y * readBit i y =
        loadProb S B z * (if z i = g i then (1 : ℝ) else -1) := by
    intro z
    have hsum : ∑ y : Fin d → Bool, loadProb S B z * cmdMap g z y * readBit i y =
        loadProb S B z * readBit i (fun j => xor (z j) (g j)) := by
      simp [cmdMap]
    rw [hsum]
    congr 1
    exact bool_xor_sign (z i) (g i)
  simp_rw [hinner]
  exact prod_loadProb_mul_sign S B g i

theorem C2 {d : ℕ} (Allowed : Set (Finset (Fin d))) :
    ∃ M : CMachine d Allowed (Fin d → Bool) (Fin d → Bool), M.HidesSet := by
  refine ⟨{
    p := loadProb
    T := cmdMap
    f := readBit
    p_nonneg := ?_
    p_sum := ?_
    p_loc := ?_
    T_nonneg := ?_
    T_sum := ?_
    f_abs := ?_
    read_loaded := ?_
    read_other := ?_
  }, ?_⟩
  · intro S _ B z
    exact Finset.prod_nonneg fun i _ => by
      split_ifs <;> norm_num
  · intro S _ B
    let w : Fin d → Bool → ℝ := fun i b =>
      if i ∈ S then (if b = B i then (1 : ℝ) else 0) else (1 / 2 : ℝ)
    change ∑ z : Fin d → Bool, ∏ i : Fin d, w i (z i) = 1
    rw [sum_pi_bool_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [w]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact sum_bool_eq_left (B i)
    · simp only [hi, ↓reduceIte]
      norm_num
  · intro S _ B B' hBB'
    funext z
    simp only [loadProb]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, hBB' i hi]
    · simp [hi]
  · intro g z y
    simp only [cmdMap]
    split_ifs <;> norm_num
  · intro g z
    simp [cmdMap]
  · intro i y
    simp only [readBit]
    cases y i <;> norm_num
  · intro S _ B g i hi
    rw [sum_loadProb_mul_cmd_read]
    simp [hi]
  · intro S _ B g i hi
    rw [sum_loadProb_mul_cmd_read]
    simp [hi]
  · intro S _ S' _
    funext z
    have hsum : ∀ U : Finset (Fin d), ∑ B : Fin d → Bool, loadProb U B z = 1 := by
      intro U
      let w : Fin d → Bool → ℝ := fun i b =>
        if i ∈ U then (if z i = b then (1 : ℝ) else 0) else (1 / 2 : ℝ)
      change ∑ B : Fin d → Bool, ∏ i : Fin d, w i (B i) = 1
      rw [sum_pi_bool_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      dsimp only [w]
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        exact sum_bool_eq_right (z i)
      · simp only [hi, ↓reduceIte]
        norm_num
    simp only [Finset.sum_apply, hsum]

end Matching

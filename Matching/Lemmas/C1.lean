module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

theorem C1 {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) {n m : Type} [Fintype n] [Fintype m]
    (M : CMachine d Allowed n m) (hM : M.HidesSet) :
    2 ^ d ≤ Fintype.card m := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hS₀_sum : ∑ z : n, ∑ B : Fin d → Bool, M.p S₀ B z = (2 : ℝ) ^ d := by
    rw [Finset.sum_comm]
    calc
      ∑ B : Fin d → Bool, ∑ z : n, M.p S₀ B z
        = ∑ _B : Fin d → Bool, (1 : ℝ) := Finset.sum_congr rfl fun B _ => M.p_sum S₀ hS₀ B
      _ = (Fintype.card (Fin d → Bool) : ℝ) := by simp
      _ = (2 : ℝ) ^ d := by simp
  have hz_ex : ∃ z : n, 0 < ∑ B : Fin d → Bool, M.p S₀ B z := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hle : ∑ z : n, ∑ B : Fin d → Bool, M.p S₀ B z ≤ 0 :=
      Finset.sum_nonpos fun z _ => h z
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    linarith
  obtain ⟨z, hz⟩ := hz_ex
  have hpos_of_mem : ∀ S ∈ Allowed, ∃ B : Fin d → Bool, 0 < M.p S B z := by
    intro S hS
    have hEq := congr_fun (hM S hS S₀ hS₀) z
    simp only [Finset.sum_apply] at hEq
    by_contra h
    simp only [not_exists, not_lt] at h
    have hle : ∑ B : Fin d → Bool, M.p S B z ≤ 0 :=
      Finset.sum_nonpos fun B _ => h B
    linarith
  have hSB : ∀ i : Fin d, ∃ S ∈ Allowed, ∃ B : Fin d → Bool, i ∈ S ∧ 0 < M.p S B z := by
    intro i
    obtain ⟨S, hS, hi⟩ := hcov i
    obtain ⟨B, hB⟩ := hpos_of_mem S hS
    exact ⟨S, hS, B, hi, hB⟩
  choose S hS B hi hB using hSB
  let b : Fin d → Bool := fun i => B i i
  have hy_ex : ∀ g : Fin d → Bool, ∃ y : m, 0 < M.T g z y := by
    intro g
    by_contra h
    simp only [not_exists, not_lt] at h
    have hle : ∑ y : m, M.T g z y ≤ 0 := Finset.sum_nonpos fun y _ => h y
    linarith [M.T_sum g z]
  choose y hy using hy_ex
  have hf_val : ∀ g : Fin d → Bool, ∀ i : Fin d,
      M.f i (y g) = if b i = g i then 1 else -1 := by
    intro g i
    let s : ℝ := if b i = g i then 1 else -1
    have hs_sq : s * s = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    have h1s_nn : ∀ y' : m, 0 ≤ 1 - s * M.f i y' := by
      intro y'
      have hfab := abs_le.mp (M.f_abs i y')
      dsimp [s]
      split_ifs <;> linarith
    have hsum_zero :
        ∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' * (1 - s * M.f i y') = 0 := by
      calc
        ∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' * (1 - s * M.f i y')
          = ∑ z' : n, ∑ y' : m,
              (M.p (S i) (B i) z' * M.T g z' y' -
                s * (M.p (S i) (B i) z' * M.T g z' y' * M.f i y')) := by
            refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y' _ => ?_
            ring
        _ = (∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y') -
              s * (∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' * M.f i y') := by
            simp [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = 1 - s * s := by
            have h1 : ∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' = 1 := by
              simp_rw [← Finset.mul_sum, M.T_sum, mul_one]
              exact M.p_sum (S i) (hS i) (B i)
            have h2 : ∑ z' : n, ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' * M.f i y' = s :=
              M.read_loaded (S i) (hS i) (B i) g i (hi i)
            rw [h1, h2]
        _ = 0 := by rw [hs_sq, sub_self]
    have hinner_nn : ∀ z' : n,
        0 ≤ ∑ y' : m, M.p (S i) (B i) z' * M.T g z' y' * (1 - s * M.f i y') := fun z' =>
      Finset.sum_nonneg fun y' _ =>
        mul_nonneg
          (mul_nonneg (M.p_nonneg (S i) (hS i) (B i) z') (M.T_nonneg g z' y'))
          (h1s_nn y')
    have hinner_zero :
        ∑ y' : m, M.p (S i) (B i) z * M.T g z y' * (1 - s * M.f i y') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hinner_nn z').mp hsum_zero z (Finset.mem_univ z)
    have hterm_zero :
        M.p (S i) (B i) z * M.T g z (y g) * (1 - s * M.f i (y g)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ =>
        mul_nonneg
          (mul_nonneg (M.p_nonneg (S i) (hS i) (B i) z) (M.T_nonneg g z y'))
          (h1s_nn y')).mp hinner_zero (y g) (Finset.mem_univ (y g))
    have hfactor : 1 - s * M.f i (y g) = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (mul_pos (hB i) (hy g)))
    dsimp [s] at hfactor
    split_ifs at hfactor ⊢ <;> linarith
  have hy_inj : Function.Injective y := by
    intro g g' hgg'
    funext i
    have h1 := hf_val g i
    have h2 := hf_val g' i
    rw [hgg'] at h1
    have heq : (if b i = g i then (1 : ℝ) else -1) = if b i = g' i then 1 else -1 :=
      h1.symm.trans h2
    cases hb : b i <;> cases hg : g i <;> cases hg' : g' i <;>
      simp [hb, hg, hg'] at heq ⊢ <;> norm_num at heq
  have hcard := Fintype.card_le_of_injective y hy_inj
  simpa using hcard

end Matching

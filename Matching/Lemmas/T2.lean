module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

theorem T2 {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (G : Matrix a a ℂ) (h1 : (1 - G).PosSemidef) (h2 : (1 + G).PosSemidef)
    (J : Matrix a n ℂ) (hJ : Jᴴ * J = 1) (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (h : Jᴴ * G * J = A) : G * J = J * A := by
  have hG : G.IsHermitian := by
    have h1h : (1 - G)ᴴ = 1 - G := h1.isHermitian
    rw [conjTranspose_sub, conjTranspose_one] at h1h
    exact sub_right_inj.mp h1h
  have hPQP : ((1 - G) * (1 + G) * (1 - G)).PosSemidef := by
    have := h2.conjTranspose_mul_mul_same (1 - G)
    rwa [h1.isHermitian.eq] at this
  have hQPQ : ((1 + G) * (1 - G) * (1 + G)).PosSemidef := by
    have := h1.conjTranspose_mul_mul_same (1 + G)
    rwa [h2.isHermitian.eq] at this
  have hsum_psd : ((1 - G * G) + (1 - G * G)).PosSemidef := by
    have hEq : (1 - G) * (1 + G) * (1 - G) + (1 + G) * (1 - G) * (1 + G) =
        (1 - G * G) + (1 - G * G) := by
      noncomm_ring
    rw [← hEq]
    exact hPQP.add hQPQ
  let D : Matrix a n ℂ := G * J - J * A
  have hDD : Dᴴ * D = Jᴴ * G * G * J - 1 := by
    change (G * J - J * A)ᴴ * (G * J - J * A) = Jᴴ * G * G * J - 1
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hG.eq, hA.eq]
    calc
      (Jᴴ * G - A * Jᴴ) * (G * J - J * A)
          = Jᴴ * G * G * J - Jᴴ * G * J * A - A * (Jᴴ * G * J) + A * (Jᴴ * J) * A := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
              abel
      _ = Jᴴ * G * G * J - A * A - A * A + A * 1 * A := by
              rw [h, hJ]
      _ = Jᴴ * G * G * J - 1 := by
              rw [Matrix.mul_one, hA2]
              abel
  have hneg_eq : Jᴴ * ((1 - G * G) + (1 - G * G)) * J = -(Dᴴ * D) + -(Dᴴ * D) := by
    have h1GG : Jᴴ * (1 - G * G) * J = -(Dᴴ * D) := by
      rw [hDD]
      calc
        Jᴴ * (1 - G * G) * J = Jᴴ * J - Jᴴ * G * G * J := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 1 - Jᴴ * G * G * J := by rw [hJ]
        _ = -(Jᴴ * G * G * J - 1) := by abel
    calc
      Jᴴ * ((1 - G * G) + (1 - G * G)) * J
          = Jᴴ * (1 - G * G) * J + Jᴴ * (1 - G * G) * J := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = -(Dᴴ * D) + -(Dᴴ * D) := by rw [h1GG]
  have hneg2_psd : (-(Dᴴ * D) + -(Dᴴ * D)).PosSemidef := by
    rw [← hneg_eq]
    exact hsum_psd.conjTranspose_mul_mul_same J
  have htr_zero : (Dᴴ * D).trace = 0 := by
    have htr_nonneg : 0 ≤ (Dᴴ * D).trace := (posSemidef_conjTranspose_mul_self D).trace_nonneg
    have htr2_nonneg : 0 ≤ (-(Dᴴ * D) + -(Dᴴ * D)).trace := hneg2_psd.trace_nonneg
    rw [Matrix.trace_add, Matrix.trace_neg] at htr2_nonneg
    have h1_re : 0 ≤ (Dᴴ * D).trace.re := by
      simpa using (Complex.le_def.mp htr_nonneg).1
    have h1_im : (Dᴴ * D).trace.im = 0 := by
      simpa using (Complex.le_def.mp htr_nonneg).2.symm
    have h2_re : 0 ≤ (-(Dᴴ * D).trace + -(Dᴴ * D).trace).re := by
      simpa using (Complex.le_def.mp htr2_nonneg).1
    simp only [Complex.add_re, Complex.neg_re] at h2_re
    exact Complex.ext (by simp; linarith) (by simp [h1_im])
  have hD_zero : D = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp htr_zero
  exact sub_eq_zero.mp hD_zero

end Matching

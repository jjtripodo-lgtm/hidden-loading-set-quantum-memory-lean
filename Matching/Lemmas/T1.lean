module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

open scoped MatrixOrder in
private lemma mul_eq_zero_of_posSemidef_trace_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {A ρ : Matrix n n ℂ} (hA : A.PosSemidef) (hρ : ρ.PosSemidef)
    (htr : (A * ρ).trace = 0) : A * ρ = 0 := by
  let R := CFC.sqrt A
  let S := CFC.sqrt ρ
  have hR : Rᴴ * R = A := by
    have hRh : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1.eq
    rw [hRh, CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
  have hS : Sᴴ * S = ρ := by
    have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1.eq
    rw [hSh, CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)]
  let M := R * Sᴴ
  have hMtr : (Mᴴ * M).trace = 0 := by
    calc (Mᴴ * M).trace
        = ((S * Rᴴ) * (R * Sᴴ)).trace := by simp [M, Matrix.conjTranspose_mul]
      _ = (S * (Rᴴ * R * Sᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = (Rᴴ * R * Sᴴ * S).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Rᴴ * R) * (Sᴴ * S)).trace := by rw [Matrix.mul_assoc]
      _ = (A * ρ).trace := by rw [hR, hS]
      _ = 0 := htr
  have hM : M = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hMtr
  calc A * ρ
      = (Rᴴ * R) * (Sᴴ * S) := by rw [hR, hS]
    _ = Rᴴ * M * S := by simp [M, Matrix.mul_assoc]
    _ = 0 := by simp [hM]

theorem T1 {n : Type} [Fintype n] [DecidableEq n]
    (X ρ : Matrix n n ℂ) (h1 : (1 - X).PosSemidef) (h2 : (1 + X).PosSemidef)
    (hρ : ρ.PosSemidef) (b : Bool) (h : (X * ρ).trace = sgn b * ρ.trace) :
    X * ρ = sgn b • ρ := by
  have hs : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
  have hA : (1 - sgn b • X).PosSemidef := by
    cases b
    · simpa [sgn] using h1
    · simpa [sgn, sub_eq_add_neg] using h2
  have htr : ((1 - sgn b • X) * ρ).trace = 0 := by
    rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h]
    rw [← mul_assoc, hs, one_mul, sub_self]
  have hzero : (1 - sgn b • X) * ρ = 0 :=
    mul_eq_zero_of_posSemidef_trace_eq_zero hA hρ htr
  have hsub : ρ = sgn b • (X * ρ) := by
    rw [sub_mul, one_mul, Matrix.smul_mul, sub_eq_zero] at hzero
    exact hzero
  calc X * ρ
      = (sgn b * sgn b) • (X * ρ) := by rw [hs, one_smul]
    _ = sgn b • (sgn b • (X * ρ)) := by rw [smul_smul]
    _ = sgn b • ρ := by rw [← hsub]

end Matching

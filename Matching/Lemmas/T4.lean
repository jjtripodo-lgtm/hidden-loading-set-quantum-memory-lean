module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

theorem T4 {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [FiniteDimensional (ZMod 2) P]
    (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2) (hω : ∀ x, ω x x = 0) :
    ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
      Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I := by
  have hsymm : ∀ x y : P, ω x y = ω y x := by
    intro x y
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
    have aux : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact aux (ω y x) (ω x y) h
  let S : Set ℕ :=
    {k | ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
      Module.finrank (ZMod 2) I = k}
  have hSne : S.Nonempty := ⟨_, ⊥, by simp, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Module.finrank (ZMod 2) P, ?_⟩
    rintro k ⟨I, -, rfl⟩
    exact Submodule.finrank_le I
  obtain ⟨I, hI, hIcard⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨I, hI, ?_⟩
  let φ : P →ₗ[ZMod 2] (I →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (ω x).comp I.subtype
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  have hker_le : LinearMap.ker φ ≤ I := by
    intro x hx
    have hox : ∀ y ∈ I, ω x y = 0 := by
      intro y hy
      have := LinearMap.congr_fun hx ⟨y, hy⟩
      simpa [φ] using this
    let J : Submodule (ZMod 2) P := I ⊔ Submodule.span (ZMod 2) {x}
    have hJ : ∀ u ∈ J, ∀ v ∈ J, ω u v = 0 := by
      intro u hu v hv
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hI u₁ hu₁ v₁ hv₁, hox v₁ hv₁, hsymm u₁ x, hox u₁ hu₁, hω x]
      ring
    have hJle : Module.finrank (ZMod 2) J ≤ Module.finrank (ZMod 2) I := by
      rw [hIcard]
      exact le_csSup hSbdd ⟨J, hJ, rfl⟩
    have hIJ : I = J := Submodule.eq_of_le_of_finrank_le le_sup_left hJle
    rw [hIJ]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
  have hrn : Module.finrank (ZMod 2) (LinearMap.range φ) +
      Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) P :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ Module.finrank (ZMod 2) I := by
    calc Module.finrank (ZMod 2) (LinearMap.range φ)
        ≤ Module.finrank (ZMod 2) (I →ₗ[ZMod 2] ZMod 2) := Submodule.finrank_le _
      _ = Module.finrank (ZMod 2) I := Subspace.dual_finrank_eq
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ Module.finrank (ZMod 2) I :=
    Submodule.finrank_mono hker_le
  omega

end Matching

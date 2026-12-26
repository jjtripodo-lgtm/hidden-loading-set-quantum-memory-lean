module
public import Mathlib

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Matching

/-- The sign of a bit: `true` is -1, `false` is +1. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- A quantum memory for `d` sites. `Allowed` is the family of sets that can be loaded.
`n` indexes the levels before the command, `m` the levels after it, `κ` the Kraus operators.
`ρ S B` is the loaded state, `K g` the Kraus operators of the command `g` (any channel),
and `F i` the signed reading of site `i`. -/
structure QMachine (d : ℕ) (Allowed : Set (Finset (Fin d))) (n m κ : Type)
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ] where
  ρ : Finset (Fin d) → (Fin d → Bool) → Matrix n n ℂ
  K : (Fin d → Bool) → κ → Matrix m n ℂ
  F : Fin d → Matrix m m ℂ
  ρ_psd : ∀ S ∈ Allowed, ∀ B, (ρ S B).PosSemidef
  ρ_trace : ∀ S ∈ Allowed, ∀ B, (ρ S B).trace = 1
  ρ_loc : ∀ S ∈ Allowed, ∀ B B', (∀ i ∈ S, B i = B' i) → ρ S B = ρ S B'
  K_tp : ∀ g, ∑ k, (K g k)ᴴ * K g k = 1
  F_le : ∀ i, (1 - F i).PosSemidef
  F_ge : ∀ i, (1 + F i).PosSemidef
  read_loaded : ∀ S ∈ Allowed, ∀ B g, ∀ i ∈ S,
    (F i * ∑ k, K g k * ρ S B * (K g k)ᴴ).trace = sgn (B i) * sgn (g i)
  read_other : ∀ S ∈ Allowed, ∀ B g, ∀ i ∉ S,
    (F i * ∑ k, K g k * ρ S B * (K g k)ᴴ).trace = 0

/-- The average loaded state does not depend on which set was loaded.
In the physical theorem this is what minimum heat gives. Here it is an assumption. -/
def QMachine.HidesSet {d : ℕ} {Allowed : Set (Finset (Fin d))} {n m κ : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]
    (M : QMachine d Allowed n m κ) : Prop :=
  ∀ S ∈ Allowed, ∀ S' ∈ Allowed, ∑ B, M.ρ S B = ∑ B, M.ρ S' B

/-- The classical version: probability vectors, stochastic maps and readings in [-1, 1]. -/
structure CMachine (d : ℕ) (Allowed : Set (Finset (Fin d))) (n m : Type)
    [Fintype n] [Fintype m] where
  p : Finset (Fin d) → (Fin d → Bool) → n → ℝ
  T : (Fin d → Bool) → n → m → ℝ
  f : Fin d → m → ℝ
  p_nonneg : ∀ S ∈ Allowed, ∀ B z, 0 ≤ p S B z
  p_sum : ∀ S ∈ Allowed, ∀ B, ∑ z, p S B z = 1
  p_loc : ∀ S ∈ Allowed, ∀ B B', (∀ i ∈ S, B i = B' i) → p S B = p S B'
  T_nonneg : ∀ g z y, 0 ≤ T g z y
  T_sum : ∀ g z, ∑ y, T g z y = 1
  f_abs : ∀ i y, |f i y| ≤ 1
  read_loaded : ∀ S ∈ Allowed, ∀ B g, ∀ i ∈ S,
    ∑ z, ∑ y, p S B z * T g z y * f i y = (if B i = g i then 1 else -1)
  read_other : ∀ S ∈ Allowed, ∀ B g, ∀ i ∉ S,
    ∑ z, ∑ y, p S B z * T g z y * f i y = 0

def CMachine.HidesSet {d : ℕ} {Allowed : Set (Finset (Fin d))} {n m : Type}
    [Fintype n] [Fintype m] (M : CMachine d Allowed n m) : Prop :=
  ∀ S ∈ Allowed, ∀ S' ∈ Allowed, ∑ B, M.p S B = ∑ B, M.p S' B

/-- Join two different sites when no allowed set contains both. -/
def neverTogether {d : ℕ} (Allowed : Set (Finset (Fin d))) : SimpleGraph (Fin d) where
  Adj i j := i ≠ j ∧ ∀ S ∈ Allowed, ¬ (i ∈ S ∧ j ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun S hS hij => h.2 S hS hij.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A set of pairwise disjoint edges. -/
def IsMatchingSet {V : Type} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e'

/-- The largest number of disjoint edges. -/
noncomputable def nu {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ M : Finset (Sym2 V), IsMatchingSet G M ∧ M.card = k}

/-- Flip the signs of the operators `A i` according to `g`, then evaluate a noncommutative polynomial. -/
noncomputable def evalSigned {V n : Type} [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) (g : V → Bool) : FreeAlgebra ℂ V →ₐ[ℂ] Matrix n n ℂ :=
  FreeAlgebra.lift ℂ fun i => sgn (g i) • A i

/-- The span of all products in which every `A i` appears an even number of times. -/
def evenSpan {V n : Type} [DecidableEq V] [Fintype n] [DecidableEq n]
    (A : V → Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ {x | ∃ l : List V, (∀ i, Even (l.count i)) ∧ x = (l.map A).prod}

end Matching

namespace Matching

theorem C1 {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) {n m : Type} [Fintype n] [Fintype m]
    (M : CMachine d Allowed n m) (hM : M.HidesSet) :
    2 ^ d ≤ Fintype.card m := by
  sorry

theorem C2 {d : ℕ} (Allowed : Set (Finset (Fin d))) :
    ∃ M : CMachine d Allowed (Fin d → Bool) (Fin d → Bool), M.HidesSet := by
  sorry

theorem T1 {n : Type} [Fintype n] [DecidableEq n]
    (X ρ : Matrix n n ℂ) (h1 : (1 - X).PosSemidef) (h2 : (1 + X).PosSemidef)
    (hρ : ρ.PosSemidef) (b : Bool) (h : (X * ρ).trace = sgn b * ρ.trace) :
    X * ρ = sgn b • ρ := by
  sorry

theorem T2 {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (G : Matrix a a ℂ) (h1 : (1 - G).PosSemidef) (h2 : (1 + G).PosSemidef)
    (J : Matrix a n ℂ) (hJ : Jᴴ * J = 1) (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (h : Jᴴ * G * J = A) : G * J = J * A := by
  sorry

theorem T3 {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (f : Matrix n n ℂ) (hf : f ≠ 0) :
    ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
      ∀ x ∈ evenSpan A, ∃ z : ℂ, e * x * e = z • e := by
  sorry

theorem T4 {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [FiniteDimensional (ZMod 2) P]
    (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2) (hω : ∀ x, ω x x = 0) :
    ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
      Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I := by
  sorry

theorem Q1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ c : V → Option V,
      (∀ i j, G.Adj i j → c i ≠ none → c j ≠ none → c i = c j) ∧
      Fintype.card V - nu G ≤
        ∑ k : V, ((Finset.univ.filter fun i => c i = some k).card + 1) / 2 := by
  sorry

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
  sorry

theorem Q3
    (hT3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 →
      ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
        ∀ x ∈ evenSpan A, ∃ z : ℂ, e * x * e = z • e)
    (hT4 : ∀ {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [FiniteDimensional (ZMod 2) P]
      (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2), (∀ x, ω x x = 0) →
      ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
        Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I)
    {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (f : Matrix n n ℂ) (hf : f ≠ 0) (hfA : ∀ i, f * A i = A i * f) :
    ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
      f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
      (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
        if k = l then evalSigned A g (Q k) else 0) ∧
      ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
        u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u' := by
  sorry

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
  sorry

theorem Q5 {d : ℕ} (Allowed : Set (Finset (Fin d))) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m),
      Fintype.card m = 2 ^ (d - nu (neverTogether Allowed)) ∧
      ∃ M : QMachine d Allowed m m Unit, M.HidesSet := by
  sorry

theorem MAIN {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) :
    (∀ (n m κ : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      [Fintype κ] [DecidableEq κ] (M : QMachine d Allowed n m κ), M.HidesSet →
        2 ^ (d - nu (neverTogether Allowed)) ≤ Fintype.card m) ∧
    (∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m),
      Fintype.card m = 2 ^ (d - nu (neverTogether Allowed)) ∧
      ∃ M : QMachine d Allowed m m Unit, M.HidesSet) := by
  sorry

end Matching

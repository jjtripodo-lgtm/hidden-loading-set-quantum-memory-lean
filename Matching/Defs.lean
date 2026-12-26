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

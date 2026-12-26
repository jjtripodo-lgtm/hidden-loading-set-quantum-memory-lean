module
public import Matching.Lemmas.C1
public import Matching.Lemmas.C2
public import Matching.Lemmas.Q1
public import Matching.Lemmas.T1
public import Matching.Lemmas.T2
public import Matching.Lemmas.T3
public import Matching.Lemmas.T4
public import Matching.Lemmas.Q2
public import Matching.Lemmas.Q3
public import Matching.Lemmas.Q4
public import Matching.Lemmas.Q5

public section

open Matrix
open scoped ComplexOrder

namespace Matching

theorem MAIN {d : ℕ} (Allowed : Set (Finset (Fin d))) (hne : Allowed.Nonempty)
    (hcov : ∀ i, ∃ S ∈ Allowed, i ∈ S) :
    (∀ (n m κ : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      [Fintype κ] [DecidableEq κ] (M : QMachine d Allowed n m κ), M.HidesSet →
        2 ^ (d - nu (neverTogether Allowed)) ≤ Fintype.card m) ∧
    (∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m),
      Fintype.card m = 2 ^ (d - nu (neverTogether Allowed)) ∧
      ∃ M : QMachine d Allowed m m Unit, M.HidesSet) := by
  refine ⟨?_, Q5 Allowed⟩
  intro n m κ _ _ _ _ _ _ M hM
  obtain ⟨r, A, J, hr, hA, hcomm, hJ, hJF⟩ := Q2 T1 T2 Allowed hne hcov M hM
  obtain ⟨c, hc, hle⟩ := Q1 (neverTogether Allowed)
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Fintype.card_fin] at hle
  exact (Nat.pow_le_pow_right two_pos hle).trans
    (Q4 (fun A h1 h2 f hf hfA => Q3 T3 T4 A h1 h2 f hf hfA) A (fun i => (hA i).1) (fun i => (hA i).2) c
      (fun i j hi hj hij => hcomm i j fun h => hij (hc i j h hi hj)) M.F J hJ hJF)

end Matching

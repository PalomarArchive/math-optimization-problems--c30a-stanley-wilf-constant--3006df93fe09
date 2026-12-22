module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Canonical definitions for the Lean 4.36.0 formalization of the lower bound
`C_30a ≥ 10753 / 1000` (`10.753`) on the Stanley-Wilf growth rate of
`1324`-avoiding permutations (`teorth/optimizationproblems` constant `30a`).
-/

namespace Av1324C30aLB

/-- A permutation `σ` of `Fin n` avoids the pattern `1324`. -/
def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    ¬ (σ i < σ k ∧ σ k < σ j ∧ σ j < σ l)

instance instDecidableAvoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  @Fintype.decidableForallFintype _ _ (fun _ =>
    @Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableForallFintype _ _ (fun _ =>
        @Fintype.decidableForallFintype _ _ (fun _ =>
          inferInstance) _) _) _) _

/-- Target theorem: for every `0 < r < 10753 / 1000`, `r ^ n ≤ |Av_n(1324)|` holds
for all sufficiently large `n`, certifying that the Stanley-Wilf growth rate of `Av(1324)`
is at least `10753 / 1000`. -/
def TargetStatement : Prop :=
  ∀ r : ℝ, 0 < r → r < (10753 : ℝ) / 1000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      r ^ n ≤ (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ)

end Av1324C30aLB

/-- Target theorem certifying `C_30a ≥ 10753 / 1000`. -/
theorem solution : Av1324C30aLB.TargetStatement := by
  sorry

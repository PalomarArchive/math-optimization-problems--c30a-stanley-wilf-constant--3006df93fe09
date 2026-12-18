module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Canonical definitions for the Lean 4.36.0 formalization of the upper bound
on the Stanley-Wilf growth rate of `1324`-avoiding permutations (`C_30a`).
-/

namespace Av1324C30aUB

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

/-- `1324`-avoiding permutations of length `n`. -/
abbrev Av1324 (n : ℕ) : Type :=
  { σ : Equiv.Perm (Fin n) // Avoids1324 σ }

instance instFintypeAv1324 (n : ℕ) : Fintype (Av1324 n) := Subtype.fintype _

/-- Target theorem: exponential upper bound
`|Av_n(1324)| ≤ C * (3217999 / 250000)^n` (`12.871996`). -/
def TargetStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤
      C * ((3217999 : ℝ) / 250000) ^ n

end Av1324C30aUB

/-- Target theorem certifying the exponential upper bound on `|Av_n(1324)|`. -/
theorem solution : Av1324C30aUB.TargetStatement := by
  sorry

module

public import C30aV2.CertQ512Main

@[expose] public section

namespace Av1324C30aUB

def TargetStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤
      C * ((3217999 : ℝ) / 250000) ^ n

end Av1324C30aUB

theorem solution : Av1324C30aUB.TargetStatement :=
  Av1324C30aUB.targetBound_q512

module

public import C30aV2.WeightedDominoEnum
public import C30aV2.ReverseDfaBridge
public import C30aV2.CertQ512Cfg
public import C30aV2.CertQ512Shard00
public import C30aV2.CertQ512Shard01
public import C30aV2.CertQ512Shard02
public import C30aV2.CertQ512Shard03
public import C30aV2.CertQ512Shard04
public import C30aV2.CertQ512Shard05
public import C30aV2.CertQ512Shard06
public import C30aV2.CertQ512Shard07

@[expose] public section

namespace Av1324C30aUB

private theorem certQ512_all_states :
    ∀ p, p < certQ512.Q →
      (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
      (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  intro p hp
  have hp512 : p < 512 := hp
  have hrow :
      (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
      (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
    if h0 : p < 40 then
      exact certQ512_shard_00 p (by omega) (by omega)
    else
      if h1 : p < 83 then
        exact certQ512_shard_01 p (by omega) (by omega)
      else
        if h2 : p < 129 then
          exact certQ512_shard_02 p (by omega) (by omega)
        else
          if h3 : p < 179 then
            exact certQ512_shard_03 p (by omega) (by omega)
          else
            if h4 : p < 236 then
              exact certQ512_shard_04 p (by omega) (by omega)
            else
              if h5 : p < 302 then
                exact certQ512_shard_05 p (by omega) (by omega)
              else
                if h6 : p < 385 then
                  exact certQ512_shard_06 p (by omega) (by omega)
                else
                  exact certQ512_shard_07 p (by omega) (by omega)
  exact hrow

theorem targetBound_q512 : TargetBound ((3217999 : ℝ) / 250000) := by
  let x : ℝ := (39 : ℝ) / 50
  let y : ℝ := (453 : ℝ) / 500
  let r0 : ℝ := (4237549 : ℝ) / 10000000
  let M_hi : ℝ := (591712577 : ℝ) / 100000000
  let K_hi : ℝ := (5789433 : ℝ) / 2500000
  have hx : 0 < x := by dsimp only [x]; norm_num
  have hy : 0 < y := by dsimp only [y]; norm_num
  have hr0 : 0 < r0 := by dsimp only [r0]; norm_num
  have hM_pos : 0 < M_hi := by dsimp only [M_hi]; norm_num
  have hK_pos : 0 < K_hi := by dsimp only [K_hi]; norm_num
  have hB_pos : (0 : ℝ) < (3217999 : ℝ) / 250000 := by norm_num
  have hD_raw := weightedDominoSum_le_M_pow hx hy hr0
  have hM_le : (x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3) / r0 ≤ M_hi := by
    dsimp only [x, y, r0, M_hi]; norm_num
  have hM_raw_nn : 0 ≤ (x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3) / r0 := by positivity
  have hD : ∃ C_D : ℝ, 0 < C_D ∧ ∀ n : ℕ, weightedDominoSum x y n ≤ C_D * M_hi ^ n := by
    rcases hD_raw with ⟨C_D, hCD_pos, hCD⟩
    exact ⟨C_D, hCD_pos, fun n => le_trans (hCD n)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_raw_nn hM_le n) (le_of_lt hCD_pos))⟩
  have hwTT : x⁻¹ ^ 7 ≤ (certQ512.wTT : ℝ) / (certQ512.wDen : ℝ) := by
    dsimp only [x, certQ512]; norm_num
  have hwTF : (x * y)⁻¹ ^ 7 ≤ (certQ512.wTF : ℝ) / (certQ512.wDen : ℝ) := by
    dsimp only [x, y, certQ512]; norm_num
  have hT : ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ, shuffleMoment8 x y n ≤ C_T * K_hi ^ (8 * n) :=
    certQ512.shuffleMoment8_bound_of_revDfa hx hy hwTT hwTF certQ512_dfa certQ512_all_states
  have hProd : M_hi ^ 14 * K_hi ^ 16 ≤ ((3217999 : ℝ) / 250000) ^ 15 := by
    dsimp only [M_hi, K_hi]; norm_num
  exact targetBound_of_domino_and_T8 hx hy hM_pos hK_pos hB_pos hD hT hProd

end Av1324C30aUB

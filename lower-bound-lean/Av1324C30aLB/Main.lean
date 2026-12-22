module

public import Av1324C30aLB.CertFinalCheck

@[expose] public section

namespace Av1324C30aLB

theorem main_solution : TargetStatement := by
  refine targetStatement_of_not_summable fun z₁ hz₁ hsum => ?_
  have hz₁' : zVal < z₁ := by unfold zVal; exact hz₁
  have hZ_fin : Z_enn zVal t0Val vVal ≠ ⊤ := cert_Zfinite_of_summable hz₁' hsum
  rcases cert_envelope_margin with ⟨deltaF, rho_lo, hdelta_nn, hdeficit, hSmall_dens, hmargin⟩
  have hM_all := prop_Mbound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    AWeightVal lamVal (smallForestsFinset 7) deltaF hdeficit
  dsimp only at hM_all
  have hA_nn : ∀ i : Fin 7, 0 ≤ AWeightVal i := by
    intro i; fin_cases i <;> (unfold AWeightVal; norm_num)
  have hlam_rng : ∀ i : Fin 7, 0 ≤ lamVal i ∧ lamVal i < 1 := by
    intro i; fin_cases i
    · exact ⟨le_of_lt cert_exp_density_0.1, cert_exp_density_0.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_1.1, cert_exp_density_1.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_2.1, cert_exp_density_2.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_3.1, cert_exp_density_3.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_4.1, cert_exp_density_4.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_5.1, cert_exp_density_5.2.1⟩
    · exact ⟨le_of_lt cert_exp_density_6.1, cert_exp_density_6.2.1⟩
  have hExp_dens : ∀ i : Fin 7, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda (lamVal i) q.1 + Lambda (lamVal i) q.2.mirror)) / S2_re w ≤
          muHiVal i + ε := by
    intro i; fin_cases i
    · exact cert_exp_density_0.2.2
    · exact cert_exp_density_1.2.2
    · exact cert_exp_density_2.2.2
    · exact cert_exp_density_3.2.2
    · exact cert_exp_density_4.2.2
    · exact cert_exp_density_5.2.2
    · exact cert_exp_density_6.2.2
  have hM_bound : ∀ T : PlaneForest,
      (M_enn t0Val vVal T.mirror ≠ ⊤) ∧ 0 < (M_enn t0Val vVal T.mirror).toReal ∧
      Real.log (M_enn t0Val vVal T.mirror).toReal ≥
        (T.size : ℝ) * Real.log ((1 - qVal * vVal)⁻¹ * (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹))) -
        (∑ i : Fin 7, AWeightVal i * Lambda (lamVal i) T) +
        ∑ F ∈ smallForestsFinset 7, deltaF F * countRightSib F.mirror T := by
    intro T
    have hfinM : M_enn t0Val vVal T.mirror ≠ ⊤ :=
      M_enn_ne_top qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal T.mirror
    have hW_pos : 0 < (W_enn qVal T.mirror vVal).toReal :=
      lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero])
        (W_enn_ne_top qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal T.mirror))
    have hM_pos : 0 < (M_enn t0Val vVal T.mirror).toReal :=
      lt_of_lt_of_le hW_pos (ENNReal.toReal_mono hfinM (W_enn_le_M_enn qVal T.mirror vVal))
    exact ⟨hfinM, hM_pos, hM_all T⟩
  exact domino_jensen_contradiction
    (by unfold zVal; norm_num) (by unfold qVal vVal; norm_num) (by unfold qVal vVal; norm_num)
    hZ_fin AWeightVal lamVal muHiVal hA_nn hlam_rng (smallForestsFinset 7) deltaF rho_lo
    hdelta_nn hM_bound hExp_dens hSmall_dens hmargin

end Av1324C30aLB

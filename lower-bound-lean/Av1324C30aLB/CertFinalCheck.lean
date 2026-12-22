module

public import Av1324C30aLB.CertSmallCheck
public import Av1324C30aLB.CertLP0
public import Av1324C30aLB.CertLP1
public import Av1324C30aLB.CertLP2
public import Av1324C30aLB.CertLP3

@[expose] public section

namespace Av1324C30aLB

lemma cert_APow : checkAPowTable lpParamsVal.a_iv APowData = true := by decide +kernel
lemma cert_HHi : checkHHiTable lpParamsVal APowData HHiData = true := by decide +kernel
lemma cert_rhoPowLo : checkRhoPowLo rhoIvData.1 rhoPowLoData = true := by decide +kernel
lemma cert_KtTables : checkKtTables 1000000000 1169 5000 YTabData YRTabData rhoPowLoData = true := by decide +kernel
lemma cert_lamLoTab : checkLamLoTab lamLoData lamLoTabData = true := by decide +kernel
lemma cert_envMid : checkEnvelopeMid cIvData 1000000000 A_loData lamLoTabData YTabData = true := by decide +kernel
lemma cert_envTail : checkEnvelopeTail cIvData KtHiData YTailHiData A_loData lamOverRhoLoData geRhoMaskData = true := by decide +kernel
lemma cert_smallMargin : checkSmallDeltaAndMargin cIvData XFinalIvData A_loData A_hiData mu_hi_intData lamLoTabData y0TableData rhoMirTableData = true := by decide +kernel
lemma cert_Ysmall_prefix : ∀ m ≤ 7, YTabData.getD m [] = YsmallData.getD m [] := by
  have h : (List.range 8).all (fun m => YTabData.getD m [] == YsmallData.getD m []) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro m hm; exact h m (by omega)
lemma cert_YRsmall_prefix : ∀ m ≤ 6, YRTabData.getD m [] = YRsmallData.getD m [] := by
  have h : (List.range 7).all (fun m => YRTabData.getD m [] == YRsmallData.getD m []) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro m hm; exact h m (by omega)
lemma cert_tau80_pow : ∀ k i : Fin 8, k.val ≠ 0 → k.val < i.val →
    (lpParamsVal.tau80_hi.getD k.val []).getD i.val 0 = intPowHi ((tauStepHiData.getD k.val []).getD i.val 0) 80 := by
  have h : (List.range 8).all (fun k => (List.range 8).all fun i =>
      if 0 < k && k < i then (lpParamsVal.tau80_hi.getD k []).getD i 0 == intPowHi ((tauStepHiData.getD k []).getD i 0) 80 else true) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range] at h
  intro k i hk0 hlt
  have hki := h k.val k.isLt i.val i.isLt
  have hc : (0 < k.val && k.val < i.val) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hc] at hki; simp only [↓reduceIte, beq_iff_eq] at hki; exact hki

lemma lpParamsVal_ok : LPParamsOk qVal vVal ptsVal lpParamsVal := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lpParamsVal qVal vVal; norm_num
  · unfold lpParamsVal qVal vVal; norm_num
  · unfold lpParamsVal qVal vVal ptsVal; norm_num
  · intro i; fin_cases i <;> (dsimp only [ivMem, lpParamsVal, ptsVal, qVal, vVal, S_REAL, S_INT, List.getD]; norm_num)
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ptsVal, qVal] <;> norm_num
  · unfold lpParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold lpParamsVal qVal S_REAL S_INT; norm_num
  · unfold qVal vVal; norm_num
  · intro k hk; fin_cases k <;> simp_all [ptsVal, lpParamsVal, qVal, vVal, S_REAL, S_INT] <;> norm_num
  · intro k i hk0 hlt
    rw [cert_tau80_pow k i hk0 hlt]
    refine intPowHi_sound (by fin_cases k <;> fin_cases i <;> simp_all [ptsVal, vVal] <;> norm_num) ?_ 80
    fin_cases k <;> fin_cases i <;> simp_all [ptsVal, tauStepHiData, vVal, S_REAL, S_INT] <;> norm_num

noncomputable def expP_0 : ℝ := ((57 : ℝ) / 200)
noncomputable def expLam_0 : ℝ := (hFun rhoDom expP_0 / (1 + hFun rhoDom expP_0 / (1 - rhoDom * (1 + expP_0) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_0 : ℝ :=
  let hp_v := hFun rhoDom expP_0
  let Ep := 1 - rhoDom * (1 + expP_0) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_0 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((1209286163 : ℝ) / 10000000000)) / (c_star - 2 * ((151160771 : ℝ) / 1250000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((5732911209 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((1209286163 : ℝ) / 10000000000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((1433227801 : ℝ) / 2500000000)) / ((1 / 3 : ℝ) - ((151160771 : ℝ) / 1250000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((5732911209 : ℝ) / 10000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((151160771 : ℝ) / 1250000000))
  let V_hi := (1 / 2 : ℝ) + ((151160771 : ℝ) / 1250000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((151160771 : ℝ) / 1250000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_0 :
    0 < expLam_0 ∧ expLam_0 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_0 q.1 + Lambda expLam_0 q.2.mirror)) / S2_re w ≤
        expMuHi_0 + ε := by
  exact prop_density (p := expP_0) (tV0_lo := ((1433227801 : ℝ) / 2500000000)) (tV0_hi := ((5732911209 : ℝ) / 10000000000))
    (g_lo := ((1209286163 : ℝ) / 10000000000)) (g_hi := ((151160771 : ℝ) / 1250000000))
    (by unfold expP_0; norm_num) (by unfold expP_0; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num) (by unfold expP_0 rhoDom; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num) (by unfold expP_0 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_0 hFun bFun rhoDom; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_0 hFun rhoDom; norm_num)

noncomputable def expP_1 : ℝ := ((287 : ℝ) / 1000)
noncomputable def expLam_1 : ℝ := (hFun rhoDom expP_1 / (1 + hFun rhoDom expP_1 / (1 - rhoDom * (1 + expP_1) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_1 : ℝ :=
  let hp_v := hFun rhoDom expP_1
  let Ep := 1 - rhoDom * (1 + expP_1) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_1 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((38541019 : ℝ) / 312500000)) / (c_star - 2 * ((1233312613 : ℝ) / 10000000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((575923103 : ℝ) / 1000000000)) / ((1 / 3 : ℝ) - ((38541019 : ℝ) / 312500000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((230369241 : ℝ) / 400000000)) / ((1 / 3 : ℝ) - ((1233312613 : ℝ) / 10000000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((575923103 : ℝ) / 1000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((1233312613 : ℝ) / 10000000000))
  let V_hi := (1 / 2 : ℝ) + ((1233312613 : ℝ) / 10000000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((1233312613 : ℝ) / 10000000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_1 :
    0 < expLam_1 ∧ expLam_1 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_1 q.1 + Lambda expLam_1 q.2.mirror)) / S2_re w ≤
        expMuHi_1 + ε := by
  exact prop_density (p := expP_1) (tV0_lo := ((230369241 : ℝ) / 400000000)) (tV0_hi := ((575923103 : ℝ) / 1000000000))
    (g_lo := ((38541019 : ℝ) / 312500000)) (g_hi := ((1233312613 : ℝ) / 10000000000))
    (by unfold expP_1; norm_num) (by unfold expP_1; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num) (by unfold expP_1 rhoDom; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num) (by unfold expP_1 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_1 hFun bFun rhoDom; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_1 hFun rhoDom; norm_num)

noncomputable def expP_2 : ℝ := ((343 : ℝ) / 1000)
noncomputable def expLam_2 : ℝ := (hFun rhoDom expP_2 / (1 + hFun rhoDom expP_2 / (1 - rhoDom * (1 + expP_2) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_2 : ℝ :=
  let hp_v := hFun rhoDom expP_2
  let Ep := 1 - rhoDom * (1 + expP_2) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_2 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((54161737 : ℝ) / 312500000)) / (c_star - 2 * ((1733175589 : ℝ) / 10000000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((3183499921 : ℝ) / 5000000000)) / ((1 / 3 : ℝ) - ((54161737 : ℝ) / 312500000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((6366999837 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((1733175589 : ℝ) / 10000000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((3183499921 : ℝ) / 5000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((1733175589 : ℝ) / 10000000000))
  let V_hi := (1 / 2 : ℝ) + ((1733175589 : ℝ) / 10000000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((1733175589 : ℝ) / 10000000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_2 :
    0 < expLam_2 ∧ expLam_2 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_2 q.1 + Lambda expLam_2 q.2.mirror)) / S2_re w ≤
        expMuHi_2 + ε := by
  exact prop_density (p := expP_2) (tV0_lo := ((6366999837 : ℝ) / 10000000000)) (tV0_hi := ((3183499921 : ℝ) / 5000000000))
    (g_lo := ((54161737 : ℝ) / 312500000)) (g_hi := ((1733175589 : ℝ) / 10000000000))
    (by unfold expP_2; norm_num) (by unfold expP_2; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num) (by unfold expP_2 rhoDom; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num) (by unfold expP_2 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_2 hFun bFun rhoDom; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_2 hFun rhoDom; norm_num)

noncomputable def expP_3 : ℝ := ((69 : ℝ) / 200)
noncomputable def expLam_3 : ℝ := (hFun rhoDom expP_3 / (1 + hFun rhoDom expP_3 / (1 - rhoDom * (1 + expP_3) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_3 : ℝ :=
  let hp_v := hFun rhoDom expP_3
  let Ep := 1 - rhoDom * (1 + expP_3) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_3 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((43656367 : ℝ) / 250000000)) / (c_star - 2 * ((349250937 : ℝ) / 2000000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((3192262049 : ℝ) / 5000000000)) / ((1 / 3 : ℝ) - ((43656367 : ℝ) / 250000000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((6384524093 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((349250937 : ℝ) / 2000000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((3192262049 : ℝ) / 5000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((349250937 : ℝ) / 2000000000))
  let V_hi := (1 / 2 : ℝ) + ((349250937 : ℝ) / 2000000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((349250937 : ℝ) / 2000000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_3 :
    0 < expLam_3 ∧ expLam_3 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_3 q.1 + Lambda expLam_3 q.2.mirror)) / S2_re w ≤
        expMuHi_3 + ε := by
  exact prop_density (p := expP_3) (tV0_lo := ((6384524093 : ℝ) / 10000000000)) (tV0_hi := ((3192262049 : ℝ) / 5000000000))
    (g_lo := ((43656367 : ℝ) / 250000000)) (g_hi := ((349250937 : ℝ) / 2000000000))
    (by unfold expP_3; norm_num) (by unfold expP_3; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num) (by unfold expP_3 rhoDom; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num) (by unfold expP_3 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_3 hFun bFun rhoDom; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_3 hFun rhoDom; norm_num)

noncomputable def expP_4 : ℝ := ((3 : ℝ) / 8)
noncomputable def expLam_4 : ℝ := (hFun rhoDom expP_4 / (1 + hFun rhoDom expP_4 / (1 - rhoDom * (1 + expP_4) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_4 : ℝ :=
  let hp_v := hFun rhoDom expP_4
  let Ep := 1 - rhoDom * (1 + expP_4) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_4 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((1914322451 : ℝ) / 10000000000)) / (c_star - 2 * ((239290307 : ℝ) / 1250000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((6616621703 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((1914322451 : ℝ) / 10000000000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((3308310849 : ℝ) / 5000000000)) / ((1 / 3 : ℝ) - ((239290307 : ℝ) / 1250000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((6616621703 : ℝ) / 10000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((239290307 : ℝ) / 1250000000))
  let V_hi := (1 / 2 : ℝ) + ((239290307 : ℝ) / 1250000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((239290307 : ℝ) / 1250000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_4 :
    0 < expLam_4 ∧ expLam_4 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_4 q.1 + Lambda expLam_4 q.2.mirror)) / S2_re w ≤
        expMuHi_4 + ε := by
  exact prop_density (p := expP_4) (tV0_lo := ((3308310849 : ℝ) / 5000000000)) (tV0_hi := ((6616621703 : ℝ) / 10000000000))
    (g_lo := ((1914322451 : ℝ) / 10000000000)) (g_hi := ((239290307 : ℝ) / 1250000000))
    (by unfold expP_4; norm_num) (by unfold expP_4; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num) (by unfold expP_4 rhoDom; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num) (by unfold expP_4 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_4 hFun bFun rhoDom; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_4 hFun rhoDom; norm_num)

noncomputable def expP_5 : ℝ := ((89 : ℝ) / 200)
noncomputable def expLam_5 : ℝ := (hFun rhoDom expP_5 / (1 + hFun rhoDom expP_5 / (1 - rhoDom * (1 + expP_5) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_5 : ℝ :=
  let hp_v := hFun rhoDom expP_5
  let Ep := 1 - rhoDom * (1 + expP_5) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_5 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((2151754107 : ℝ) / 10000000000)) / (c_star - 2 * ((16810579 : ℝ) / 78125000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((6952675711 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((2151754107 : ℝ) / 10000000000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((3476337853 : ℝ) / 5000000000)) / ((1 / 3 : ℝ) - ((16810579 : ℝ) / 78125000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((6952675711 : ℝ) / 10000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((16810579 : ℝ) / 78125000))
  let V_hi := (1 / 2 : ℝ) + ((16810579 : ℝ) / 78125000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((16810579 : ℝ) / 78125000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_5 :
    0 < expLam_5 ∧ expLam_5 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_5 q.1 + Lambda expLam_5 q.2.mirror)) / S2_re w ≤
        expMuHi_5 + ε := by
  exact prop_density (p := expP_5) (tV0_lo := ((3476337853 : ℝ) / 5000000000)) (tV0_hi := ((6952675711 : ℝ) / 10000000000))
    (g_lo := ((2151754107 : ℝ) / 10000000000)) (g_hi := ((16810579 : ℝ) / 78125000))
    (by unfold expP_5; norm_num) (by unfold expP_5; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num) (by unfold expP_5 rhoDom; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num) (by unfold expP_5 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_5 hFun bFun rhoDom; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_5 hFun rhoDom; norm_num)

noncomputable def expP_6 : ℝ := ((447 : ℝ) / 1000)
noncomputable def expLam_6 : ℝ := (hFun rhoDom expP_6 / (1 + hFun rhoDom expP_6 / (1 - rhoDom * (1 + expP_6) ^ 2)) ^ 2) / rhoDom
noncomputable def expMuHi_6 : ℝ :=
  let hp_v := hFun rhoDom expP_6
  let Ep := 1 - rhoDom * (1 + expP_6) ^ 2
  let Wlp := 1 + hp_v / Ep
  let u_star := hp_v / Wlp ^ 2
  let D_lam := (1 - expP_6 ^ 2) * Wlp / Ep
  let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
  let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
  let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * ((215602623 : ℝ) / 1000000000)) / (c_star - 2 * ((431205247 : ℝ) / 2000000000))
  let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((3479158451 : ℝ) / 5000000000)) / ((1 / 3 : ℝ) - ((215602623 : ℝ) / 1000000000))
  let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * ((6958316897 : ℝ) / 10000000000)) / ((1 / 3 : ℝ) - ((431205247 : ℝ) / 2000000000))
  let dtV_hi := (1 + (16 / 27 : ℝ) * ((3479158451 : ℝ) / 5000000000) - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - ((431205247 : ℝ) / 2000000000))
  let V_hi := (1 / 2 : ℝ) + ((431205247 : ℝ) / 2000000000) * tV_hi
  let dV_hi := 1 + dg_hi * tV_hi + ((431205247 : ℝ) / 2000000000) * dtV_hi
  (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi

lemma cert_exp_density_6 :
    0 < expLam_6 ∧ expLam_6 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda expLam_6 q.1 + Lambda expLam_6 q.2.mirror)) / S2_re w ≤
        expMuHi_6 + ε := by
  exact prop_density (p := expP_6) (tV0_lo := ((6958316897 : ℝ) / 10000000000)) (tV0_hi := ((3479158451 : ℝ) / 5000000000))
    (g_lo := ((215602623 : ℝ) / 1000000000)) (g_hi := ((431205247 : ℝ) / 2000000000))
    (by unfold expP_6; norm_num) (by unfold expP_6; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num) (by unfold expP_6 rhoDom; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num) (by unfold expP_6 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_6 hFun bFun rhoDom; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num)
    (by norm_num)
    (by unfold expP_6 hFun rhoDom; norm_num)

noncomputable def AWeightVal (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => ((8014551 : ℝ) / 100000000)
  | 1 => ((25920431 : ℝ) / 100000000)
  | 2 => ((462249 : ℝ) / 50000000)
  | 3 => ((495819 : ℝ) / 50000000)
  | 4 => ((210067 : ℝ) / 20000000)
  | 5 => ((311 : ℝ) / 1000000)
  | _ => ((2163 : ℝ) / 20000000)

noncomputable def lamVal (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => expLam_0 | 1 => expLam_1 | 2 => expLam_2 | 3 => expLam_3
  | 4 => expLam_4 | 5 => expLam_5 | _ => expLam_6

noncomputable def muHiVal (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => expMuHi_0 | 1 => expMuHi_1 | 2 => expMuHi_2 | 3 => expMuHi_3
  | 4 => expMuHi_4 | 5 => expMuHi_5 | _ => expMuHi_6

noncomputable def zVal : ℝ := ((1000 : ℝ) / 10753)
noncomputable def t0Val : ℝ := qVal * (1 - qVal)
noncomputable def thetaVal : ℝ := t0Val / zVal
noncomputable def qhatVal : ℝ := (1 - Real.sqrt (1 - 4 * (zVal * thetaVal ^ 2))) / 2
noncomputable def rhoLastVal : ℝ :=
  ((1 - qVal * ptsVal ⟨7, by omega⟩)⁻¹ / (1 - qVal * vVal)⁻¹) *
    (1 + ((1 - qVal)⁻¹ - 1) * ptsVal ⟨7, by omega⟩ / (ptsVal ⟨7, by omega⟩ - (1 - qVal)⁻¹)) /
    (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹))

lemma cert_leaf_bounds :
    (∀ S₁ S Sp, IsLeafAdd S Sp → thetaVal * H zVal S₁ S ≤ H zVal S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafAdd S Sp → thetaVal * H zVal S S₂ ≤ H zVal Sp S₂) := by
  exact prop_leaf (z := zVal) (μ₀ := ((176709 : ℝ) / 156250)) (μ₁ := ((7753 : ℝ) / 6753))
    (T2_lo := ((1194741 : ℝ) / 10000000)) (q_eff_lo := ((11966081 : ℝ) / 100000000)) (θ := thetaVal)
    (by unfold zVal; norm_num) (by unfold zVal; norm_num)
    (by norm_num) (by unfold zVal; norm_num)
    (by norm_num) (by unfold zVal; norm_num)
    (by norm_num) (by norm_num)
    (by unfold zVal; norm_num) (by unfold zVal; norm_num)
    (by unfold zVal; norm_num) (by unfold zVal; norm_num)
    (by norm_num) (by norm_num)
    (by unfold zVal; norm_num) (by norm_num)
    (by unfold thetaVal t0Val qVal zVal; norm_num)

lemma cert_Zfinite_of_summable {z₁ : ℝ} (hz₁ : zVal < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn zVal t0Val vVal ≠ ⊤ := by
  have hdisc_pos : (0 : ℝ) < 1 - 4 * (zVal * thetaVal ^ 2) := by unfold thetaVal t0Val qVal zVal; norm_num
  have hdisc_lt1 : 1 - 4 * (zVal * thetaVal ^ 2) < 1 := by unfold thetaVal t0Val qVal zVal; norm_num
  have hsq_pos : 0 < Real.sqrt (1 - 4 * (zVal * thetaVal ^ 2)) := Real.sqrt_pos.mpr hdisc_pos
  have hsq_lt1 : Real.sqrt (1 - 4 * (zVal * thetaVal ^ 2)) < 1 := by
    calc Real.sqrt (1 - 4 * (zVal * thetaVal ^ 2)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hdisc_lt1
    _ = 1 := Real.sqrt_one
  have hq0 : 0 < qhatVal := by unfold qhatVal; linarith
  have hq1 : qhatVal < 1 / 2 := by unfold qhatVal; linarith
  have hq_eq : qhatVal * (1 - qhatVal) = zVal * thetaVal ^ 2 := by
    unfold qhatVal
    have hsq : Real.sqrt (1 - 4 * (zVal * thetaVal ^ 2)) ^ 2 = 1 - 4 * (zVal * thetaVal ^ 2) := Real.sq_sqrt (le_of_lt hdisc_pos)
    nlinarith only [hsq]
  have hvq : vVal ^ 2 * qhatVal < 1 := by
    have hhar : zVal * thetaVal ^ 2 < vVal⁻¹ ^ 2 * (1 - vVal⁻¹ ^ 2) := by unfold thetaVal t0Val qVal zVal vVal; norm_num
    have hv2_lt : vVal⁻¹ ^ 2 < 1 / 2 := by unfold vVal; norm_num
    have hv2_pos : 0 < vVal ^ 2 := by unfold vVal; norm_num
    have hq_lt : qhatVal < vVal⁻¹ ^ 2 := by
      by_contra hge; push Not at hge
      have hdiff : qhatVal * (1 - qhatVal) - vVal⁻¹ ^ 2 * (1 - vVal⁻¹ ^ 2) =
          (qhatVal - vVal⁻¹ ^ 2) * (1 - qhatVal - vVal⁻¹ ^ 2) := by ring
      nlinarith only [hdiff, hge, hq1, hv2_lt, hq_eq, hhar]
    have hmul := mul_lt_mul_of_pos_left hq_lt hv2_pos
    have hinv : vVal ^ 2 * vVal⁻¹ ^ 2 = 1 := by unfold vVal; norm_num
    linarith only [hmul, hinv]
  have hleaf := cert_leaf_bounds
  have hZ := prop_Zfinite (z := zVal) (z₁ := z₁) (θ := thetaVal) (t0 := t0Val) (qhat := qhatVal) (v := vVal)
    (by unfold zVal; norm_num) hz₁ (by unfold thetaVal t0Val qVal zVal; norm_num)
    (by unfold thetaVal t0Val qVal zVal; norm_num) hq0 hq1 hq_eq (by unfold vVal; norm_num) hvq
    hleaf.1 hleaf.2 (H_enn_ne_top (by unfold zVal; norm_num) (by unfold zVal; norm_num)) hsum
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ

lemma cert_rhoLast_bounds : ivMem rhoLastVal rhoIvData ∧ 0 < rhoLastVal ∧ rhoLastVal < 1 := by
  unfold ivMem rhoLastVal rhoIvData ptsVal qVal vVal S_REAL S_INT; norm_num

lemma cert_Kt_tail_bound :
    ∀ F : PlaneForest, 135 ≤ F.size → Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ (1169 : ℝ) / 5000 * rhoLastVal ^ F.size := by
  have hAPow := checkAPowTable_sound lpParamsVal_ok.2.2.2.2.2.2.2.2.1 cert_APow
  have hHHi := checkHHiTable_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow cert_HHi
  have hSWL := cert_smallWL_sound
  have hLP := lp_tables_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow hHHi
    (fun F hF k => by rw [cert_Ysmall_prefix F.size hF]; exact hSWL.1 F hF k)
    (fun F hF k => by rw [cert_YRsmall_prefix F.size hF]; exact hSWL.2.1 F hF k)
    (fun m hm1 hm2 => by
      by_cases h0 : m < 39
      · exact cert_lp_shard0_rows m hm1 h0
      · by_cases h1 : m < 71
        · exact cert_lp_shard1_rows m (by omega) h1
        · by_cases h2 : m < 103
          · exact cert_lp_shard2_rows m (by omega) h2
          · exact cert_lp_shard3_rows m (by omega) hm2)
  have hRhoPow := checkRhoPowLo_sound cert_rhoLast_bounds.1.1 cert_rhoPowLo
  have hYtail_ge : ((1169 : ℝ) / (5000 : ℝ)) * rhoLastVal ^ 135 ≤ (YTailHiData : ℝ) / S_REAL := by
    have hpow := intPowHi_sound (le_of_lt cert_rhoLast_bounds.2.1) cert_rhoLast_bounds.1.2 135
    have hKt_le : ((1169 : ℝ) / (5000 : ℝ)) ≤ (KtHiData : ℝ) / S_REAL := by unfold KtHiData S_REAL S_INT; norm_num
    have hKt_nn : (0 : ℝ) ≤ ((1169 : ℝ) / (5000 : ℝ)) := by norm_num
    have hmul := mul_le_mul hKt_le hpow (pow_nonneg (le_of_lt cert_rhoLast_bounds.2.1) 135) (le_trans hKt_nn hKt_le)
    have hchk_yt : cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT ≤ YTailHiData := by decide +kernel
    have hS := S_REAL_pos
    have hrew : (KtHiData : ℝ) / S_REAL * ((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL = ((KtHiData * intPowHi rhoIvData.2 135 : Int) : ℝ) / (S_INT : ℝ) / S_REAL := by push_cast; unfold S_REAL; ring
    have hstep1 : (KtHiData : ℝ) / S_REAL * (((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL) ≤ ((cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT : Int) : ℝ) / S_REAL := by
      rw [← mul_div_assoc, hrew]; exact div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS)
    exact le_trans hmul (le_trans hstep1 (div_le_div_of_nonneg_right (by exact_mod_cast hchk_yt) (le_of_lt hS)))
  exact kt_tables_sound (DEN_Y := 1000000000) (Kt_num := 1169) (Kt_den := 5000) (Y_tail := (YTailHiData : ℝ) / S_REAL)
    qVal_pos qVal_lt_half qVal_mul_vVal_lt_one ptsVal_zero
    (ptsVal_rng ⟨7, by omega⟩ (by simp)).1 (ptsVal_rng ⟨7, by omega⟩ (by simp)).2
    (fun F hF => by have h := hLP.1 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h)
    (fun F hF => by have h := hLP.2 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h)
    (fun j hj => (hRhoPow j hj).2) cert_KtTables
    (by unfold ptsVal qVal; norm_num)
    cert_rhoLast_bounds.2.2
    (by unfold YTailHiData S_REAL S_INT; norm_num)
    hYtail_ge
    (by unfold ptsVal qVal vVal YTailHiData S_REAL S_INT; norm_num)

lemma cert_Y0_mid_bound :
    ∀ F : PlaneForest, F.size ≤ 135 → Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ ((YTabData.getD F.size []).getD 0 0 : ℝ) / (1000000000 : ℝ) := by
  have hAPow := checkAPowTable_sound lpParamsVal_ok.2.2.2.2.2.2.2.2.1 cert_APow
  have hHHi := checkHHiTable_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow cert_HHi
  have hSWL := cert_smallWL_sound
  have hLP := lp_tables_sound qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal ptsVal_zero ptsVal_rng lpParamsVal_ok hAPow hHHi
    (fun F hF k => by rw [cert_Ysmall_prefix F.size hF]; exact hSWL.1 F hF k)
    (fun F hF k => by rw [cert_YRsmall_prefix F.size hF]; exact hSWL.2.1 F hF k)
    (fun m hm1 hm2 => by
      by_cases h0 : m < 39
      · exact cert_lp_shard0_rows m hm1 h0
      · by_cases h1 : m < 71
        · exact cert_lp_shard1_rows m (by omega) h1
        · by_cases h2 : m < 103
          · exact cert_lp_shard2_rows m (by omega) h2
          · exact cert_lp_shard3_rows m (by omega) hm2)
  intro F hF; have h := hLP.1 F hF ⟨0, by omega⟩; rw [ptsVal_zero] at h; exact h

theorem cert_envelope_margin :
    ∃ (deltaF rho_lo : PlaneForest → ℝ),
      (∀ F ∈ smallForestsFinset 7, 0 ≤ deltaF F) ∧
      (∀ L : PlaneForest,
        let r := (1 - qVal)⁻¹
        let c := (r - 1) * vVal / (vVal - r)
        let y := Y_pt (wCoeff qVal L) r vVal
        Real.log (1 + c * y / (1 + c * (1 - y))) ≤
          (∑ i : Fin 7, AWeightVal i * lamVal i ^ L.size) - (if L ∈ smallForestsFinset 7 then deltaF L else 0)) ∧
      (∀ F ∈ smallForestsFinset 7, ∀ ε : ℝ, 0 < ε →
        ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
          rho_lo F - ε ≤
            (∑' p : PlaneForest × PlaneForest, domWeight w p * (countRightSib F.mirror p.1 + countRightSib F.mirror p.2.mirror)) / S2_re w) ∧
      ((∑ i : Fin 7, AWeightVal i * muHiVal i) - (∑ F ∈ smallForestsFinset 7, deltaF F * rho_lo F) <
        Real.log (zVal * (1 - qVal * vVal)⁻¹ * (1 + ((1 - qVal)⁻¹ - 1) * vVal / (vVal - (1 - qVal)⁻¹)) / rhoDom)) := by
  have hlam_lo : ∀ i : Fin 7, ((lamLoData.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lamVal i := by
    intro i; fin_cases i <;>
      (unfold lamVal expLam_0 expLam_1 expLam_2 expLam_3 expLam_4 expLam_5 expLam_6
        expP_0 expP_1 expP_2 expP_3 expP_4 expP_5 expP_6 hFun rhoDom lamLoData S_REAL S_INT;
        dsimp only [List.getD]; norm_num)
  have hlamTab := checkLamLoTab_sound hlam_lo cert_lamLoTab
  have hYtail_ge : ((1169 : ℝ) / (5000 : ℝ)) * rhoLastVal ^ 135 ≤ (YTailHiData : ℝ) / S_REAL := by
    have hpow := intPowHi_sound (le_of_lt cert_rhoLast_bounds.2.1) cert_rhoLast_bounds.1.2 135
    have hKt_le : ((1169 : ℝ) / (5000 : ℝ)) ≤ (KtHiData : ℝ) / S_REAL := by unfold KtHiData S_REAL S_INT; norm_num
    have hKt_nn : (0 : ℝ) ≤ ((1169 : ℝ) / (5000 : ℝ)) := by norm_num
    have hmul := mul_le_mul hKt_le hpow (pow_nonneg (le_of_lt cert_rhoLast_bounds.2.1) 135) (le_trans hKt_nn hKt_le)
    have hchk_yt : cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT ≤ YTailHiData := by decide +kernel
    have hS := S_REAL_pos
    have hrew : (KtHiData : ℝ) / S_REAL * ((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL = ((KtHiData * intPowHi rhoIvData.2 135 : Int) : ℝ) / (S_INT : ℝ) / S_REAL := by push_cast; unfold S_REAL; ring
    have hstep1 : (KtHiData : ℝ) / S_REAL * (((intPowHi rhoIvData.2 135 : Int) : ℝ) / S_REAL) ≤ ((cdiv (KtHiData * intPowHi rhoIvData.2 135) S_INT : Int) : ℝ) / S_REAL := by
      rw [← mul_div_assoc, hrew]; exact div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS)
    exact le_trans hmul (le_trans hstep1 (div_le_div_of_nonneg_right (by exact_mod_cast hchk_yt) (le_of_lt hS)))
  have hmask_ok : ∀ i : Fin 7, geRhoMaskData.getD i.val false = true →
      rhoLastVal ≤ lamVal i ∧ 0 ≤ lamOverRhoLoData.getD i.val 0 ∧
      ((lamOverRhoLoData.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lamVal i / rhoLastVal := by
    intro i hi
    fin_cases i
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · simp [geRhoMaskData] at hi
    · dsimp only [lamVal, expLam_5, expP_5, hFun, rhoDom, rhoLastVal, ptsVal, qVal, vVal, lamOverRhoLoData, S_REAL, S_INT, List.getD]; norm_num
    · dsimp only [lamVal, expLam_6, expP_6, hFun, rhoDom, rhoLastVal, ptsVal, qVal, vVal, lamOverRhoLoData, S_REAL, S_INT, List.getD]; norm_num
  exact envelope_and_margin_sound (z := zVal) (q := qVal) (v := vVal) (rho_last := rhoLastVal)
    (K_t := (1169 : ℝ) / 5000) (Y_tail := (YTailHiData : ℝ) / S_REAL)
    (c_iv := cIvData) (X_final_iv := XFinalIvData) (DEN_Y := 1000000000) (Kt_hi := KtHiData) (Y_tail_hi := YTailHiData)
    (A_w := AWeightVal) (lam := lamVal) (mu_hi := muHiVal)
    (A_lo := A_loData) (A_hi := A_hiData) (mu_hi_int := mu_hi_intData) (lamOverRhoLo := lamOverRhoLoData)
    (geRhoMask := geRhoMaskData) (lamLoTab := lamLoTabData) (YTab := YTabData)
    (y0Table := y0TableData) (rhoMirTable := rhoMirTableData)
    qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    (by unfold ivMem cIvData qVal vVal S_REAL S_INT; norm_num) (by decide)
    (by unfold zVal qVal vVal rhoDom; norm_num)
    (by unfold ivMem XFinalIvData zVal qVal vVal rhoDom S_REAL S_INT; norm_num)
    cert_rhoLast_bounds.2.1 cert_rhoLast_bounds.2.2
    (by norm_num) (by unfold KtHiData S_REAL S_INT; norm_num)
    (le_refl _) hYtail_ge
    (fun i => by fin_cases i <;> (unfold AWeightVal A_loData S_REAL S_INT; dsimp only [List.getD]; norm_num))
    (fun i => by fin_cases i <;> (unfold AWeightVal A_hiData S_REAL S_INT; dsimp only [List.getD]; norm_num))
    (fun i => by fin_cases i <;> (unfold muHiVal expMuHi_0 expMuHi_1 expMuHi_2 expMuHi_3 expMuHi_4 expMuHi_5 expMuHi_6 expP_0 expP_1 expP_2 expP_3 expP_4 expP_5 expP_6 hFun rhoDom mu_hi_intData S_REAL S_INT; dsimp only [List.getD]; norm_num))
    (fun i => by fin_cases i <;> [exact le_of_lt cert_exp_density_0.1; exact le_of_lt cert_exp_density_1.1; exact le_of_lt cert_exp_density_2.1; exact le_of_lt cert_exp_density_3.1; exact le_of_lt cert_exp_density_4.1; exact le_of_lt cert_exp_density_5.1; exact le_of_lt cert_exp_density_6.1])
    hlamTab hmask_ok
    cert_Y0_mid_bound cert_Kt_tail_bound cert_smallWL_sound.2.2 cert_smallRhoMir_sound
    cert_envMid cert_envTail cert_smallMargin

end Av1324C30aLB

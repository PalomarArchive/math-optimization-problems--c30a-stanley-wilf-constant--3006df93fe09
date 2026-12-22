module

public import Av1324C30aLB.CertSmallWLData
public import Av1324C30aLB.CertSmallDualData

@[expose] public section

namespace Av1324C30aLB

noncomputable def qVal : ℝ := ((1226773 : ℝ) / 10000000)
noncomputable def vVal : ℝ := ((327337 : ℝ) / 125000)

noncomputable def ptsVal (k : Fin 8) : ℝ :=
  match k.val with
  | 0 => (1 - qVal)⁻¹
  | 1 => ((31 : ℝ) / 25)
  | 2 => ((273 : ℝ) / 200)
  | 3 => ((301 : ℝ) / 200)
  | 4 => ((329 : ℝ) / 200)
  | 5 => ((359 : ℝ) / 200)
  | 6 => ((389 : ℝ) / 200)
  | _ => ((21 : ℝ) / 10)

lemma qVal_pos : 0 < qVal := by unfold qVal; norm_num
lemma qVal_lt_half : qVal < 1 / 2 := by unfold qVal; norm_num
lemma qVal_mul_vVal_lt_one : qVal * vVal < 1 := by unfold qVal vVal; norm_num
lemma rVal_lt_vVal : (1 - qVal)⁻¹ < vVal := by unfold qVal vVal; norm_num
lemma ptsVal_zero : ptsVal ⟨0, by omega⟩ = (1 - qVal)⁻¹ := rfl
lemma ptsVal_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - qVal)⁻¹ < ptsVal k ∧ ptsVal k < vVal := by
  intro k hk; fin_cases k <;> simp_all [ptsVal, qVal, vVal] <;> norm_num

lemma wlParamsVal_ok : WLParamsOk qVal vVal ptsVal wlParamsVal := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, ?_⟩
  · unfold ivMem wlParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal vVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal S_REAL S_INT; norm_num
  · unfold ivMem wlParamsVal qVal S_REAL S_INT; norm_num
  · intro k hk
    fin_cases k <;> simp_all [ptsVal, wlParamsVal, ivMem, qVal, S_REAL, S_INT] <;> norm_num
  · intro d hd
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold ivMem wlParamsVal qVal S_REAL S_INT; dsimp only [List.getD]; norm_num)

lemma dualParamsVal_ok : DualParamsOk dualParamsVal := by
  have hq_br : ivMem qRho qRhoIvData := by
    have h := qRho_bracket (q_lo := (180857630746 : ℝ) / S_REAL) (q_hi := (180857630749 : ℝ) / S_REAL)
      (by unfold S_REAL S_INT; norm_num) (by unfold S_REAL S_INT; norm_num) (by unfold S_REAL S_INT; norm_num)
      (by unfold rhoDom S_REAL S_INT; norm_num) (by unfold rhoDom S_REAL S_INT; norm_num)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  exact buildDualParams_sound hq_br (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cert_wl0 : wlTableData.getD 0 [] = [wlNilNode] := by decide +kernel
lemma cert_rl_0 : checkRLTableStep wlParamsVal wlTableData rlTableData 0 = true := by decide +kernel
lemma cert_rl_1 : checkRLTableStep wlParamsVal wlTableData rlTableData 1 = true := by decide +kernel
lemma cert_rl_2 : checkRLTableStep wlParamsVal wlTableData rlTableData 2 = true := by decide +kernel
lemma cert_rl_3 : checkRLTableStep wlParamsVal wlTableData rlTableData 3 = true := by decide +kernel
lemma cert_rl_4 : checkRLTableStep wlParamsVal wlTableData rlTableData 4 = true := by decide +kernel
lemma cert_rl_5 : checkRLTableStep wlParamsVal wlTableData rlTableData 5 = true := by decide +kernel
lemma cert_rl_6 : checkRLTableStep wlParamsVal wlTableData rlTableData 6 = true := by decide +kernel
lemma cert_wl_1 : checkWLTableStep wlTableData rlTableData 1 = true := by decide +kernel
lemma cert_wl_2 : checkWLTableStep wlTableData rlTableData 2 = true := by decide +kernel
lemma cert_wl_3 : checkWLTableStep wlTableData rlTableData 3 = true := by decide +kernel
lemma cert_wl_4 : checkWLTableStep wlTableData rlTableData 4 = true := by decide +kernel
lemma cert_wl_5 : checkWLTableStep wlTableData rlTableData 5 = true := by decide +kernel
lemma cert_wl_6 : checkWLTableStep wlTableData rlTableData 6 = true := by decide +kernel
lemma cert_Ysmall_0 : checkNodesYBound 1000000000 (wlTableData.getD 0 []) (YsmallData.getD 0 []) = true := by decide +kernel
lemma cert_YRsmall_0 : checkNodesYBound 1000000000 (rlTableData.getD 0 []) (YRsmallData.getD 0 []) = true := by decide +kernel
lemma cert_y0_0 : checkY0TableSmall wlTableData y0TableData 0 = true := by decide +kernel
lemma cert_Ysmall_1 : checkNodesYBound 1000000000 (wlTableData.getD 1 []) (YsmallData.getD 1 []) = true := by decide +kernel
lemma cert_YRsmall_1 : checkNodesYBound 1000000000 (rlTableData.getD 1 []) (YRsmallData.getD 1 []) = true := by decide +kernel
lemma cert_y0_1 : checkY0TableSmall wlTableData y0TableData 1 = true := by decide +kernel
lemma cert_Ysmall_2 : checkNodesYBound 1000000000 (wlTableData.getD 2 []) (YsmallData.getD 2 []) = true := by decide +kernel
lemma cert_YRsmall_2 : checkNodesYBound 1000000000 (rlTableData.getD 2 []) (YRsmallData.getD 2 []) = true := by decide +kernel
lemma cert_y0_2 : checkY0TableSmall wlTableData y0TableData 2 = true := by decide +kernel
lemma cert_Ysmall_3 : checkNodesYBound 1000000000 (wlTableData.getD 3 []) (YsmallData.getD 3 []) = true := by decide +kernel
lemma cert_YRsmall_3 : checkNodesYBound 1000000000 (rlTableData.getD 3 []) (YRsmallData.getD 3 []) = true := by decide +kernel
lemma cert_y0_3 : checkY0TableSmall wlTableData y0TableData 3 = true := by decide +kernel
lemma cert_Ysmall_4 : checkNodesYBound 1000000000 (wlTableData.getD 4 []) (YsmallData.getD 4 []) = true := by decide +kernel
lemma cert_YRsmall_4 : checkNodesYBound 1000000000 (rlTableData.getD 4 []) (YRsmallData.getD 4 []) = true := by decide +kernel
lemma cert_y0_4 : checkY0TableSmall wlTableData y0TableData 4 = true := by decide +kernel
lemma cert_Ysmall_5 : checkNodesYBound 1000000000 (wlTableData.getD 5 []) (YsmallData.getD 5 []) = true := by decide +kernel
lemma cert_YRsmall_5 : checkNodesYBound 1000000000 (rlTableData.getD 5 []) (YRsmallData.getD 5 []) = true := by decide +kernel
lemma cert_y0_5 : checkY0TableSmall wlTableData y0TableData 5 = true := by decide +kernel
lemma cert_Ysmall_6 : checkNodesYBound 1000000000 (wlTableData.getD 6 []) (YsmallData.getD 6 []) = true := by decide +kernel
lemma cert_YRsmall_6 : checkNodesYBound 1000000000 (rlTableData.getD 6 []) (YRsmallData.getD 6 []) = true := by decide +kernel
lemma cert_y0_6 : checkY0TableSmall wlTableData y0TableData 6 = true := by decide +kernel
lemma cert_wl7 : checkWLSize7 1000000000 wlTableData rlTableData (YsmallData.getD 7 []) (y0TableData.getD 7 []) = true := by decide +kernel

lemma cert_wRhoSer : checkWRhoSer dualParamsVal wRhoSerData = true := by decide +kernel
lemma cert_wc0 : wcTableData.getD 0 [] = [wcNilNode] := by decide +kernel
lemma cert_of0 : ofTableData.getD 0 [] = [ofNilNode wRhoSerData] := by decide +kernel
lemma cert_wcR_0 : checkDualRStep dualParamsVal wcTableData wcRTableData 0 = true := by decide +kernel
lemma cert_ofR_0 : checkDualRStep dualParamsVal ofTableData ofRTableData 0 = true := by decide +kernel
lemma cert_wcR_1 : checkDualRStep dualParamsVal wcTableData wcRTableData 1 = true := by decide +kernel
lemma cert_ofR_1 : checkDualRStep dualParamsVal ofTableData ofRTableData 1 = true := by decide +kernel
lemma cert_wcR_2 : checkDualRStep dualParamsVal wcTableData wcRTableData 2 = true := by decide +kernel
lemma cert_ofR_2 : checkDualRStep dualParamsVal ofTableData ofRTableData 2 = true := by decide +kernel
lemma cert_wcR_3 : checkDualRStep dualParamsVal wcTableData wcRTableData 3 = true := by decide +kernel
lemma cert_ofR_3 : checkDualRStep dualParamsVal ofTableData ofRTableData 3 = true := by decide +kernel
lemma cert_wcR_4 : checkDualRStep dualParamsVal wcTableData wcRTableData 4 = true := by decide +kernel
lemma cert_ofR_4 : checkDualRStep dualParamsVal ofTableData ofRTableData 4 = true := by decide +kernel
lemma cert_wcR_5 : checkDualRStep dualParamsVal wcTableData wcRTableData 5 = true := by decide +kernel
lemma cert_ofR_5 : checkDualRStep dualParamsVal ofTableData ofRTableData 5 = true := by decide +kernel
lemma cert_wcR_6 : checkDualRStep dualParamsVal wcTableData wcRTableData 6 = true := by decide +kernel
lemma cert_ofR_6 : checkDualRStep dualParamsVal ofTableData ofRTableData 6 = true := by decide +kernel
lemma cert_wcS_1 : checkDualStep wcTableData wcRTableData wcTableData 1 = true := by decide +kernel
lemma cert_ofS_1 : checkDualStep ofTableData ofRTableData wcTableData 1 = true := by decide +kernel
lemma cert_wcS_2 : checkDualStep wcTableData wcRTableData wcTableData 2 = true := by decide +kernel
lemma cert_ofS_2 : checkDualStep ofTableData ofRTableData wcTableData 2 = true := by decide +kernel
lemma cert_wcS_3 : checkDualStep wcTableData wcRTableData wcTableData 3 = true := by decide +kernel
lemma cert_ofS_3 : checkDualStep ofTableData ofRTableData wcTableData 3 = true := by decide +kernel
lemma cert_wcS_4 : checkDualStep wcTableData wcRTableData wcTableData 4 = true := by decide +kernel
lemma cert_ofS_4 : checkDualStep ofTableData ofRTableData wcTableData 4 = true := by decide +kernel
lemma cert_wcS_5 : checkDualStep wcTableData wcRTableData wcTableData 5 = true := by decide +kernel
lemma cert_ofS_5 : checkDualStep ofTableData ofRTableData wcTableData 5 = true := by decide +kernel
lemma cert_wcS_6 : checkDualStep wcTableData wcRTableData wcTableData 6 = true := by decide +kernel
lemma cert_ofS_6 : checkDualStep ofTableData ofRTableData wcTableData 6 = true := by decide +kernel
lemma cert_rhoS_0 : checkRhoSmall ofTableData rhoTableData 0 = true := by decide +kernel
lemma cert_rhoS_1 : checkRhoSmall ofTableData rhoTableData 1 = true := by decide +kernel
lemma cert_rhoS_2 : checkRhoSmall ofTableData rhoTableData 2 = true := by decide +kernel
lemma cert_rhoS_3 : checkRhoSmall ofTableData rhoTableData 3 = true := by decide +kernel
lemma cert_rhoS_4 : checkRhoSmall ofTableData rhoTableData 4 = true := by decide +kernel
lemma cert_rhoS_5 : checkRhoSmall ofTableData rhoTableData 5 = true := by decide +kernel
lemma cert_rhoS_6 : checkRhoSmall ofTableData rhoTableData 6 = true := by decide +kernel
lemma cert_rho7 : checkRhoSize7 ofRTableData wcTableData (rhoTableData.getD 7 []) = true := by decide +kernel

lemma cert_mir_0 : checkMirrorPairing 0 (rhoTableData.getD 0 []) (rhoMirTableData.getD 0 []) (mirLocsData.getD 0 []) = true := by decide +kernel
lemma cert_mir_1 : checkMirrorPairing 1 (rhoTableData.getD 1 []) (rhoMirTableData.getD 1 []) (mirLocsData.getD 1 []) = true := by decide +kernel
lemma cert_mir_2 : checkMirrorPairing 2 (rhoTableData.getD 2 []) (rhoMirTableData.getD 2 []) (mirLocsData.getD 2 []) = true := by decide +kernel
lemma cert_mir_3 : checkMirrorPairing 3 (rhoTableData.getD 3 []) (rhoMirTableData.getD 3 []) (mirLocsData.getD 3 []) = true := by decide +kernel
lemma cert_mir_4 : checkMirrorPairing 4 (rhoTableData.getD 4 []) (rhoMirTableData.getD 4 []) (mirLocsData.getD 4 []) = true := by decide +kernel
lemma cert_mir_5 : checkMirrorPairing 5 (rhoTableData.getD 5 []) (rhoMirTableData.getD 5 []) (mirLocsData.getD 5 []) = true := by decide +kernel
lemma cert_mir_6 : checkMirrorPairing 6 (rhoTableData.getD 6 []) (rhoMirTableData.getD 6 []) (mirLocsData.getD 6 []) = true := by decide +kernel
lemma cert_mir_7 : checkMirrorPairing 7 (rhoTableData.getD 7 []) (rhoMirTableData.getD 7 []) (mirLocsData.getD 7 []) = true := by decide +kernel

theorem cert_smallWL_sound :
    (∀ F : PlaneForest, F.size ≤ 7 → ∀ k : Fin 8,
      Y_pt (wCoeff qVal F) (ptsVal k) vVal ≤ ((YsmallData.getD F.size []).getD k.val 0 : ℝ) / (1000000000 : ℝ)) ∧
    (∀ F : PlaneForest, F.size ≤ 6 → ∀ k : Fin 8,
      Y_pt (R_coeff qVal (wCoeff qVal F)) (ptsVal k) vVal ≤ ((YRsmallData.getD F.size []).getD k.val 0 : ℝ) / (1000000000 : ℝ)) ∧
    (∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) => Y_pt (wCoeff qVal F) (1 - qVal)⁻¹ vVal ≤ (y0 : ℝ) / S_REAL)
      (canonForests m) (y0TableData.getD m [])) := by
  refine smallWL_tables_sound (DEN_Y := 1000000000) qVal_pos qVal_lt_half qVal_mul_vVal_lt_one rVal_lt_vVal
    ptsVal_zero ptsVal_rng (by decide) wlParamsVal_ok wlTableData rlTableData YsmallData YRsmallData y0TableData
    cert_wl0 ?_ ?_ ?_ ?_ ?_ cert_wl7
  · intro m hm; have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_rl_0
    · exact cert_rl_1
    · exact cert_rl_2
    · exact cert_rl_3
    · exact cert_rl_4
    · exact cert_rl_5
    · exact cert_rl_6
  · intro m hm1 hm6; have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_wl_1
    · exact cert_wl_2
    · exact cert_wl_3
    · exact cert_wl_4
    · exact cert_wl_5
    · exact cert_wl_6
  · intro m hm; have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_Ysmall_0
    · exact cert_Ysmall_1
    · exact cert_Ysmall_2
    · exact cert_Ysmall_3
    · exact cert_Ysmall_4
    · exact cert_Ysmall_5
    · exact cert_Ysmall_6
  · intro m hm; have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_YRsmall_0
    · exact cert_YRsmall_1
    · exact cert_YRsmall_2
    · exact cert_YRsmall_3
    · exact cert_YRsmall_4
    · exact cert_YRsmall_5
    · exact cert_YRsmall_6
  · intro m hm; have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_y0_0
    · exact cert_y0_1
    · exact cert_y0_2
    · exact cert_y0_3
    · exact cert_y0_4
    · exact cert_y0_5
    · exact cert_y0_6

theorem cert_smallRhoMir_sound :
    ∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (rm : Int) =>
      DerivSummable (OF_coeff qRho F.mirror) (3 / 2) ∧
      (rm : ℝ) / S_REAL ≤ rhoDom ^ F.mirror.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F.mirror) (3 / 2)).toReal +
         (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F.mirror) (3 / 2)))
      (canonForests m) (rhoMirTableData.getD m []) := by
  have hsrc := smallRhoDom_tables_sound dualParamsVal_ok wRhoSerData cert_wRhoSer
    wcTableData wcRTableData ofTableData ofRTableData rhoTableData cert_wc0 cert_of0
    (fun m hm => by
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_wcR_0
      · exact cert_wcR_1
      · exact cert_wcR_2
      · exact cert_wcR_3
      · exact cert_wcR_4
      · exact cert_wcR_5
      · exact cert_wcR_6)
    (fun m hm => by
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_ofR_0
      · exact cert_ofR_1
      · exact cert_ofR_2
      · exact cert_ofR_3
      · exact cert_ofR_4
      · exact cert_ofR_5
      · exact cert_ofR_6)
    (fun m hm1 hm6 => by
      have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_wcS_1
      · exact cert_wcS_2
      · exact cert_wcS_3
      · exact cert_wcS_4
      · exact cert_wcS_5
      · exact cert_wcS_6)
    (fun m hm1 hm6 => by
      have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_ofS_1
      · exact cert_ofS_2
      · exact cert_ofS_3
      · exact cert_ofS_4
      · exact cert_ofS_5
      · exact cert_ofS_6)
    (fun m hm => by
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert_rhoS_0
      · exact cert_rhoS_1
      · exact cert_rhoS_2
      · exact cert_rhoS_3
      · exact cert_rhoS_4
      · exact cert_rhoS_5
      · exact cert_rhoS_6)
    cert_rho7
  intro m hm
  have hmir : checkMirrorPairing m (rhoTableData.getD m []) (rhoMirTableData.getD m []) (mirLocsData.getD m []) = true := by
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_mir_0
    · exact cert_mir_1
    · exact cert_mir_2
    · exact cert_mir_3
    · exact cert_mir_4
    · exact cert_mir_5
    · exact cert_mir_6
    · exact cert_mir_7
  exact checkMirrorPairing_sound (hsrc m hm) hmir

end Av1324C30aLB

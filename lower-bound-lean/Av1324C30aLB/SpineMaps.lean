module

public import Av1324C30aLB.LeafOps

@[expose] public section

namespace Av1324C30aLB


lemma prePathsForest_getElem!_head_lt (i : ℕ) (F : PlaneForest) {j : ℕ}
    (hj : j < F.size) :
    ∃ a r, (prePathsForest i F)[j]! = a :: r ∧ i ≤ a ∧ a < i + F.length := by
  have hm : (prePathsForest i F)[j]! ∈ prePathsForest i F := by
    rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_prePathsForest]; exact hj), Option.getD_some]
    exact List.getElem_mem _
  exact prePathsForest_head_lt i F _ hm

lemma prePaths_getElem!_head_lt (F : PlaneForest) {j : ℕ} (hj : j < F.size) :
    ∃ a r, (prePaths F)[j]! = a :: r ∧ a < F.length := by
  rcases prePathsForest_getElem!_head_lt 0 F hj with ⟨a, r, h, _, h2⟩
  exact ⟨a, r, h, by simpa using h2⟩

lemma lt_of_isProperAnc_prePaths (F : PlaneForest) {a b : ℕ}
    (ha : a < F.size) (hb : b < F.size)
    (hanc : isProperAnc ((prePaths F)[a]!) ((prePaths F)[b]!) = true) : a < b := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hba
  · rw [isProperAnc_irrefl] at hanc; cases hanc
  · have hlen : (prePaths F).length = F.size := length_prePaths F
    have hpw := List.pairwise_iff_getElem.mp (pairwise_prePaths F) b a (by omega) (by omega) hba
    have h1 : (prePaths F)[b]! = (prePaths F)[b]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : (prePaths F)[a]! = (prePaths F)[a]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h1, h2] at hanc
    have hpre := preLt_of_isProperAnc hanc
    have htr := preLt_trans hpw hpre
    rw [preLt_irrefl] at htr; cases htr

lemma shiftIdx_lt {k M i n : ℕ} (_hk : k ≤ n) (hi : i < n) : shiftIdx k M i < n + M := by
  unfold shiftIdx; split_ifs <;> omega

lemma shiftIdx_lt_of_lt {k M i : ℕ} (h : i < k) : shiftIdx k M i = i := by
  unfold shiftIdx; simp [h]

lemma shiftIdx_ge_of_ge {k M i : ℕ} (h : k ≤ i) : shiftIdx k M i = i + M := by
  unfold shiftIdx; simp [show ¬ i < k by omega]

structure PreRightEndEmbed (F Fp : PlaneForest) (M s : ℕ) : Prop where
  hsize : Fp.size = F.size + M
  anc_iff : ∀ i j : ℕ, i < F.size → j < F.size →
    isProperAnc ((prePaths Fp)[i]!) ((prePaths Fp)[j]!) =
      isProperAnc ((prePaths F)[i]!) ((prePaths F)[j]!)
  old_anc_new : ∀ i m : ℕ, i < F.size → m < M →
    isProperAnc ((prePaths Fp)[i]!) ((prePaths Fp)[F.size + m]!) = true →
    i ∈ (rightSpineEndPreIdxs 0 F).take s

structure PreCutEmbed (U Up : PlaneForest) (k M s : ℕ) : Prop where
  hk : k ≤ U.size
  hsize : Up.size = U.size + M
  anc_iff : ∀ i j : ℕ, i < U.size → j < U.size →
    isProperAnc ((prePaths Up)[shiftIdx k M i]!) ((prePaths Up)[shiftIdx k M j]!) =
      isProperAnc ((prePaths U)[i]!) ((prePaths U)[j]!)
  new_no_old_desc : ∀ m j : ℕ, m < M → j < U.size →
    isProperAnc ((prePaths Up)[k + m]!) ((prePaths Up)[shiftIdx k M j]!) = false
  old_anc_new : ∀ i m : ℕ, i < U.size → m < M →
    isProperAnc ((prePaths Up)[shiftIdx k M i]!) ((prePaths Up)[k + m]!) = true →
    i < k ∧
      ((k < U.size ∧ isProperAnc ((prePaths U)[i]!) ((prePaths U)[k]!) = true) ∨
       i ∈ (cutSpinePreIdxs 0 U k).take s)

private lemma prePaths_cons_getElem! (C ts : PlaneForest) {j : ℕ}
    (hj : j < 1 + C.size + ts.size) :
    (prePaths (PNode.node C :: ts))[j]! =
      if j = 0 then [0]
      else if j < 1 + C.size then 0 :: (prePaths C)[j - 1]!
      else (prePathsForest 1 ts)[j - (1 + C.size)]! := by
  have heq : prePaths (PNode.node C :: ts) =
      ([0] :: (prePaths C).map (0 :: ·)) ++ prePathsForest 1 ts := by
    unfold prePaths
    simp [prePathsForest, prePathsNode]
  rw [heq]
  have hlenL : ([0] :: (prePaths C).map (0 :: ·)).length = 1 + C.size := by
    simp [length_prePaths]; omega
  have hlenR : (prePathsForest 1 ts).length = ts.size := length_prePathsForest 1 ts
  by_cases h0 : j = 0
  · subst h0
    simp only [↓reduceIte]
    rw [getElem!_append_left_of_lt _ _ 0 (by omega)]
    rfl
  · simp only [h0, ↓reduceIte]
    by_cases h1 : j < 1 + C.size
    · simp only [h1, ↓reduceIte]
      rw [getElem!_append_left_of_lt _ _ j (by omega)]
      cases j with
      | zero => exact absurd rfl h0
      | succ j' =>
        simp only [Nat.add_sub_cancel]
        have hlt : j' < ((prePaths C).map (0 :: ·)).length := by simp [length_prePaths]; omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map]
        rw [List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [length_prePaths]; omega), Option.getD_some]
    · simp only [h1, ↓reduceIte]
      rw [getElem!_append_right_of_le _ _ j (by omega) (by omega), hlenL]

lemma preRightEndEmbed_attachRightEnd :
    ∀ (F : PlaneForest) (As : List PlaneForest) (s : ℕ),
      As.length ≤ 1 + s → s ≤ rightSpineEnd F →
      PreRightEndEmbed F (attachRightEnd F As) (totalSize As) s := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (As : List PlaneForest) (s : ℕ),
        As.length ≤ 1 + s → s ≤ rightSpineEnd F →
        PreRightEndEmbed F (attachRightEnd F As) (totalSize As) s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz As s hAs hs
      cases As with
      | nil =>
        refine ⟨by simp [attachRightEnd], fun i j _ _ => by simp [attachRightEnd],
          fun _ _ _ hm => by simp at hm⟩
      | cons A0 As' =>
        match F with
        | [] =>
          simp only [rightSpineEnd] at hs
          have hs0 : s = 0 := by omega
          subst hs0
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hAs; omega)
          subst hAs'
          refine ⟨by simp [attachRightEnd], fun i _ hi _ => by simp at hi,
            fun i _ hi _ => by simp at hi⟩
        | [PNode.node C] =>
          simp only [rightSpineEnd, rightSpineNode] at hs
          have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
          have hszF : PlaneForest.size [PNode.node C] = 1 + PlaneForest.size C := by simp
          cases As' with
          | nil =>
            have hFp : attachRightEnd [PNode.node C] [A0] = PNode.node C :: A0 := rfl
            rw [hFp]
            refine ⟨by simp, ?_, ?_⟩
            · intro i j hi hj
              have hi' : i < 1 + PlaneForest.size C := by omega
              have hj' : j < 1 + PlaneForest.size C := by omega
              rw [prePaths_cons_getElem! C A0 (by omega), prePaths_cons_getElem! C A0 (by omega),
                  prePaths_cons_getElem! C [] (by omega), prePaths_cons_getElem! C [] (by omega)]
              simp only [hi', hj', ↓reduceIte]
            · intro i m hi hm hanc
              have hmA0 : m < A0.size := by simp at hm; exact hm
              rw [prePaths_cons_getElem! C A0 (by omega), prePaths_cons_getElem! C A0 (by omega)] at hanc
              have hi' : i < 1 + PlaneForest.size C := by omega
              have hm' : ¬ (1 + PlaneForest.size C + m < 1 + PlaneForest.size C) := by omega
              have hm0 : 1 + PlaneForest.size C + m ≠ 0 := by omega
              rw [hszF] at hanc
              simp only [hi', hm', hm0, ↓reduceIte, Nat.add_sub_cancel_left] at hanc
              rcases prePathsForest_getElem!_head_lt 1 A0 hmA0 with ⟨b, rb, hb, hb1, _⟩
              rw [hb] at hanc
              split_ifs at hanc with hi0
              · rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
              · rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
          | cons A1 As'' =>
            have hs_pos : 1 ≤ s := by simp at hAs; omega
            have hFp : attachRightEnd [PNode.node C] (A0 :: A1 :: As'') =
                PNode.node (attachRightEnd C (A1 :: As'')) :: A0 := rfl
            rw [hFp]
            have hrec := ih (PlaneForest.size C) hC_lt C (le_refl _) (A1 :: As'') (s - 1)
              (by simp at hAs ⊢; omega) (by omega)
            have hszC' : (attachRightEnd C (A1 :: As'')).size = PlaneForest.size C + totalSize (A1 :: As'') :=
              hrec.hsize
            refine ⟨by simp [hszC']; omega, ?_, ?_⟩
            · intro i j hi hj
              have hi' : i < 1 + PlaneForest.size C := by omega
              have hj' : j < 1 + PlaneForest.size C := by omega
              rw [prePaths_cons_getElem! (attachRightEnd C (A1 :: As'')) A0 (by omega),
                  prePaths_cons_getElem! (attachRightEnd C (A1 :: As'')) A0 (by omega),
                  prePaths_cons_getElem! C [] (by omega), prePaths_cons_getElem! C [] (by omega)]
              have hiC' : i < 1 + (attachRightEnd C (A1 :: As'')).size := by omega
              have hjC' : j < 1 + (attachRightEnd C (A1 :: As'')).size := by omega
              simp only [hi', hj', hiC', hjC', ↓reduceIte]
              by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
              · simp [hi0, hj0]
              · simp only [hi0, hj0, ↓reduceIte]
                rcases prePaths_getElem!_head_lt C (j := j - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                rcases prePaths_getElem!_head_lt (attachRightEnd C (A1 :: As'')) (j := j - 1) (by omega) with ⟨c2, rc2, hc2, _⟩
                rw [hc1, hc2]
                have hb1 : ([0] != 0 :: c1 :: rc1) = true := by simp [bne_iff_ne]
                have hb2 : ([0] != 0 :: c2 :: rc2) = true := by simp [bne_iff_ne]
                simp [isProperAnc, hb1, hb2]
              · simp only [hi0, hj0, ↓reduceIte]
                rcases prePaths_getElem!_head_lt C (j := i - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                rcases prePaths_getElem!_head_lt (attachRightEnd C (A1 :: As'')) (j := i - 1) (by omega) with ⟨c2, rc2, hc2, _⟩
                rw [hc1, hc2]; simp [isProperAnc]
              · simp only [hi0, hj0, ↓reduceIte]
                apply Bool.eq_iff_iff.mpr
                simp only [isProperAnc_cons_iff, true_and, hrec.anc_iff (i - 1) (j - 1) (by omega) (by omega)]
            · intro i m hi hm hanc
              rw [hszF] at hi hanc
              rw [prePaths_cons_getElem! (attachRightEnd C (A1 :: As'')) A0 (by omega),
                  prePaths_cons_getElem! (attachRightEnd C (A1 :: As'')) A0 (by rw [totalSize_cons] at hm; omega)] at hanc
              have hiC' : i < 1 + (attachRightEnd C (A1 :: As'')).size := by omega
              have hm0 : 1 + PlaneForest.size C + m ≠ 0 := by omega
              simp only [hiC', hm0, ↓reduceIte] at hanc
              by_cases hm_in : m < totalSize (A1 :: As'')
              · have hm_lt : 1 + PlaneForest.size C + m < 1 + (attachRightEnd C (A1 :: As'')).size := by omega
                simp only [hm_lt, ↓reduceIte] at hanc
                have htake : (rightSpineEndPreIdxs 0 [PNode.node C]).take s =
                    0 :: (rightSpineEndPreIdxs 1 C).take (s - 1) := by
                  simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs]
                  cases s with
                  | zero => omega
                  | succ s' => simp
                rw [htake, List.mem_cons]
                by_cases hi0 : i = 0
                · left; exact hi0
                · right
                  simp only [hi0, ↓reduceIte] at hanc
                  rw [isProperAnc_cons_iff] at hanc
                  have hsub : 1 + PlaneForest.size C + m - 1 = PlaneForest.size C + m := by omega
                  rw [hsub] at hanc
                  have hmem := hrec.old_anc_new (i - 1) m (by omega) hm_in hanc.2
                  rw [rightSpineEndPreIdxs_shift C 1, ← List.map_take, List.mem_map]
                  exact ⟨i - 1, hmem, by omega⟩
              · have hm_ge : ¬ 1 + PlaneForest.size C + m < 1 + (attachRightEnd C (A1 :: As'')).size := by omega
                simp only [hm_ge, ↓reduceIte] at hanc
                have hsubA : 1 + PlaneForest.size C + m - (1 + (attachRightEnd C (A1 :: As'')).size) < A0.size := by
                  rw [totalSize_cons] at hm; omega
                rcases prePathsForest_getElem!_head_lt 1 A0 hsubA with ⟨b, rb, hb, hb1, _⟩
                rw [hb] at hanc
                split_ifs at hanc with hi0
                · rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
                · rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
        | PNode.node C :: t2 :: ts =>
          simp only [rightSpineEnd] at hs
          have ht1 : 1 ≤ (PNode.node C).size := by simp
          have htail_lt : PlaneForest.size (t2 :: ts) < n := by
            rw [PlaneForest.size_cons] at hsz; omega
          have hrec := ih (PlaneForest.size (t2 :: ts)) htail_lt (t2 :: ts) (le_refl _) (A0 :: As') s hAs hs
          have hFp : attachRightEnd (PNode.node C :: t2 :: ts) (A0 :: As') =
              PNode.node C :: attachRightEnd (t2 :: ts) (A0 :: As') := rfl
          rw [hFp]
          have hszF : PlaneForest.size (PNode.node C :: t2 :: ts) = 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) := by
            rw [PlaneForest.size_cons, PNode.size_node]
          have hszFp : PlaneForest.size (PNode.node C :: attachRightEnd (t2 :: ts) (A0 :: As')) =
              1 + PlaneForest.size C + (attachRightEnd (t2 :: ts) (A0 :: As')).size := by
            rw [PlaneForest.size_cons, PNode.size_node]
          refine ⟨by rw [hszFp, hszF, hrec.hsize]; omega, ?_, ?_⟩
          · intro i j hi hj
            rw [prePaths_cons_getElem! C (attachRightEnd (t2 :: ts) (A0 :: As')) (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! C (attachRightEnd (t2 :: ts) (A0 :: As')) (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! C (t2 :: ts) (by omega),
                prePaths_cons_getElem! C (t2 :: ts) (by omega)]
            by_cases hi1 : i < 1 + PlaneForest.size C <;> by_cases hj1 : j < 1 + PlaneForest.size C
            · simp only [hi1, hj1, ↓reduceIte]
            · simp only [hi1, hj1, show j ≠ 0 by omega, ↓reduceIte]
              have hjsub : j - (1 + PlaneForest.size C) < PlaneForest.size (t2 :: ts) := by omega
              rcases prePathsForest_getElem!_head_lt 1 (attachRightEnd (t2 :: ts) (A0 :: As'))
                (j := j - (1 + PlaneForest.size C)) (by rw [hrec.hsize]; omega) with ⟨b1, rb1, hb1, hb1', _⟩
              rcases prePathsForest_getElem!_head_lt 1 (t2 :: ts) hjsub with ⟨b2, rb2, hb2, hb2', _⟩
              rw [hb1, hb2]
              split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
            · simp only [hi1, hj1, show i ≠ 0 by omega, ↓reduceIte]
              have hisub : i - (1 + PlaneForest.size C) < PlaneForest.size (t2 :: ts) := by omega
              rcases prePathsForest_getElem!_head_lt 1 (attachRightEnd (t2 :: ts) (A0 :: As'))
                (j := i - (1 + PlaneForest.size C)) (by rw [hrec.hsize]; omega) with ⟨b1, rb1, hb1, hb1', _⟩
              rcases prePathsForest_getElem!_head_lt 1 (t2 :: ts) hisub with ⟨b2, rb2, hb2, hb2', _⟩
              rw [hb1, hb2]
              split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
            · simp only [show i ≠ 0 by omega, show j ≠ 0 by omega, hi1, hj1, ↓reduceIte]
              rw [prePathsForest_anc_eq 1 (attachRightEnd (t2 :: ts) (A0 :: As')) (by rw [hrec.hsize]; omega) (by rw [hrec.hsize]; omega),
                  prePathsForest_anc_eq 1 (t2 :: ts) (by omega) (by omega)]
              exact hrec.anc_iff _ _ (by omega) (by omega)
          · intro i m hi hm hanc
            rw [hszF] at hi hanc
            rw [prePaths_cons_getElem! C (attachRightEnd (t2 :: ts) (A0 :: As')) (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! C (attachRightEnd (t2 :: ts) (A0 :: As')) (by rw [hrec.hsize]; omega)] at hanc
            have hm0 : 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) + m ≠ 0 := by omega
            have hm1 : ¬ 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) + m < 1 + PlaneForest.size C := by omega
            simp only [hm0, hm1, ↓reduceIte] at hanc
            have hsubm : 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) + m - (1 + PlaneForest.size C) =
                PlaneForest.size (t2 :: ts) + m := by omega
            rw [hsubm] at hanc
            by_cases hi1 : i < 1 + PlaneForest.size C
            · simp only [hi1, ↓reduceIte] at hanc
              rcases prePathsForest_getElem!_head_lt 1 (attachRightEnd (t2 :: ts) (A0 :: As'))
                (j := PlaneForest.size (t2 :: ts) + m) (by rw [hrec.hsize]; omega) with ⟨b, rb, hb, hb1, _⟩
              rw [hb] at hanc
              split_ifs at hanc <;> (rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc)
            · simp only [show i ≠ 0 by omega, hi1, ↓reduceIte] at hanc
              rw [prePathsForest_anc_eq 1 (attachRightEnd (t2 :: ts) (A0 :: As'))
                (by rw [hrec.hsize]; omega) (by rw [hrec.hsize]; omega)] at hanc
              have hmem := hrec.old_anc_new (i - (1 + PlaneForest.size C)) m (by omega) hm hanc
              simp only [rightSpineEndPreIdxs]
              rw [rightSpineEndPreIdxs_shift (t2 :: ts) (0 + (PNode.node C).size), ← List.map_take, List.mem_map]
              exact ⟨i - (1 + PlaneForest.size C), hmem, by simp; omega⟩
  exact fun F As s hAs hs => hmain F.size F (le_refl _) As s hAs hs

lemma preCutEmbed_attachAtCut :
    ∀ (U : PlaneForest) (k : ℕ) (As : List PlaneForest) (s : ℕ),
      k ≤ U.size → As.length ≤ 1 + s → s ≤ cutSpineLen U k →
      PreCutEmbed U (attachAtCut U k As) k (totalSize As) s := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k : ℕ) (As : List PlaneForest) (s : ℕ),
        k ≤ U.size → As.length ≤ 1 + s → s ≤ cutSpineLen U k →
        PreCutEmbed U (attachAtCut U k As) k (totalSize As) s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k As s hk hAs hs
      match U, k with
      | U, 0 =>
        simp only [cutSpineLen, cutSpinePreIdxs, List.length_nil] at hs
        have hs0 : s = 0 := by omega
        subst hs0
        cases As with
        | nil =>
          refine ⟨by omega, by simp [attachAtCut], fun i j _ _ => by simp [attachAtCut, shiftIdx],
            fun _ _ hm _ => by simp at hm, fun _ _ _ hm _ => by simp at hm⟩
        | cons A0 As' =>
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hAs; omega)
          subst hAs'
          have hUp : attachAtCut U 0 [A0] = A0 ++ U := by rw [attachAtCut.eq_def]
          rw [hUp]
          have hM : totalSize [A0] = A0.size := by simp
          rw [hM]
          have hpre : prePaths (A0 ++ U) = prePathsForest 0 A0 ++ prePathsForest A0.length U := by
            simpa [prePaths] using prePathsForest_append 0 A0 U
          have hlenA0 : (prePathsForest 0 A0).length = A0.size := length_prePathsForest 0 A0
          have hlenU : (prePathsForest A0.length U).length = U.size := length_prePathsForest A0.length U
          refine ⟨by omega, by rw [PlaneForest.size_append, Nat.add_comm], ?_, ?_, ?_⟩
          · intro i j hi hj
            rw [shiftIdx_ge_of_ge (Nat.zero_le i), shiftIdx_ge_of_ge (Nat.zero_le j), hpre,
                getElem!_append_right_of_le (prePathsForest 0 A0) _ _ (by omega) (by omega),
                getElem!_append_right_of_le (prePathsForest 0 A0) _ _ (by omega) (by omega), hlenA0]
            simp only [Nat.add_sub_cancel]
            exact prePathsForest_anc_eq A0.length U hi hj
          · intro m j hm hj
            rw [shiftIdx_ge_of_ge (Nat.zero_le j), Nat.zero_add, hpre,
                getElem!_append_left_of_lt (prePathsForest 0 A0) _ m (by omega),
                getElem!_append_right_of_le (prePathsForest 0 A0) _ _ (by omega) (by omega), hlenA0]
            simp only [Nat.add_sub_cancel]
            rcases prePathsForest_getElem!_head_lt 0 A0 hm with ⟨a, ra, ha, _, ha2⟩
            rcases prePathsForest_getElem!_head_lt A0.length U hj with ⟨b, rb, hb, hb1, _⟩
            rw [ha, hb]; exact isProperAnc_false_of_head_ne (by omega)
          · intro i m hi hm hanc
            rw [shiftIdx_ge_of_ge (Nat.zero_le i), Nat.zero_add] at hanc
            have hlt := lt_of_isProperAnc_prePaths (A0 ++ U) (by rw [PlaneForest.size_append]; omega)
              (by rw [PlaneForest.size_append]; omega) hanc
            omega
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
        have hts_lt : PlaneForest.size ts < n := by simp at hsz; omega
        have hszU : PlaneForest.size (PNode.node C :: ts) = 1 + PlaneForest.size C + PlaneForest.size ts := by
          rw [PlaneForest.size_cons, PNode.size_node]
        split_ifs with h1 h2
        ·
          have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hs
          have hrec := ih (PlaneForest.size C) hC_lt C (le_refl _) k As s (by omega) hAs hs
          have hshift_sub : ∀ u, 1 ≤ u → u < 1 + PlaneForest.size C →
              shiftIdx (k + 1) (totalSize As) u - 1 = shiftIdx k (totalSize As) (u - 1) := by
            intro u h1u h2u; unfold shiftIdx; split_ifs <;> omega
          have hshift_gt : ∀ u, 1 + PlaneForest.size C ≤ u →
              shiftIdx (k + 1) (totalSize As) u = u + totalSize As := by
            intro u hu; unfold shiftIdx; split_ifs <;> omega
          refine ⟨hk, by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize, hszU]; omega, ?_, ?_, ?_⟩
          · intro i j hi hj
            rw [prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hi; omega),
                prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hj; omega),
                prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            by_cases hi0 : i = 0
            · subst hi0
              simp only [shiftIdx_lt_of_lt (Nat.succ_pos k), ↓reduceIte]
              by_cases hj0 : j = 0
              · subst hj0; simp [shiftIdx_lt_of_lt (Nat.succ_pos k)]
              · have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by unfold shiftIdx; split_ifs <;> omega
                simp only [hj0, hj0', ↓reduceIte]
                by_cases hjC : j < 1 + PlaneForest.size C
                · have hjC' : shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                    rw [hrec.hsize]; unfold shiftIdx; split_ifs <;> omega
                  simp only [hjC, hjC', ↓reduceIte]
                  rcases prePaths_getElem!_head_lt C (j := j - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                  rcases prePaths_getElem!_head_lt (attachAtCut C k As) (j := shiftIdx (k + 1) (totalSize As) j - 1) (by omega) with ⟨c2, rc2, hc2, _⟩
                  rw [hc1, hc2]
                  have hb1 : ([0] != 0 :: c1 :: rc1) = true := by simp [bne_iff_ne]
                  have hb2 : ([0] != 0 :: c2 :: rc2) = true := by simp [bne_iff_ne]
                  simp [isProperAnc, hb1, hb2]
                · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                    rw [hrec.hsize, hshift_gt j (by omega)]; omega
                  simp only [hjC, hjC', ↓reduceIte]
                  have hsub : shiftIdx (k + 1) (totalSize As) j - (1 + (attachAtCut C k As).size) = j - (1 + PlaneForest.size C) := by
                    rw [hrec.hsize, hshift_gt j (by omega)]; omega
                  rw [hsub]
            · have hi0' : shiftIdx (k + 1) (totalSize As) i ≠ 0 := by unfold shiftIdx; split_ifs <;> omega
              simp only [hi0, hi0', ↓reduceIte]
              by_cases hiC : i < 1 + PlaneForest.size C
              · have hiC' : shiftIdx (k + 1) (totalSize As) i < 1 + (attachAtCut C k As).size := by
                  rw [hrec.hsize]; unfold shiftIdx; split_ifs <;> omega
                simp only [hiC, hiC', ↓reduceIte, hshift_sub i (by omega) hiC]
                by_cases hj0 : j = 0
                · subst hj0
                  simp only [shiftIdx_lt_of_lt (Nat.succ_pos k), ↓reduceIte]
                  rcases prePaths_getElem!_head_lt C (j := i - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                  rcases prePaths_getElem!_head_lt (attachAtCut C k As) (j := shiftIdx k (totalSize As) (i - 1))
                    (by rw [hrec.hsize]; exact shiftIdx_lt (by omega) (by omega)) with ⟨c2, rc2, hc2, _⟩
                  rw [hc1, hc2]; simp [isProperAnc]
                · have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by unfold shiftIdx; split_ifs <;> omega
                  simp only [hj0, hj0', ↓reduceIte]
                  by_cases hjC : j < 1 + PlaneForest.size C
                  · have hjC' : shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                      rw [hrec.hsize]; unfold shiftIdx; split_ifs <;> omega
                    simp only [hjC, hjC', ↓reduceIte, hshift_sub j (by omega) hjC]
                    apply Bool.eq_iff_iff.mpr
                    simp only [isProperAnc_cons_iff, true_and, hrec.anc_iff (i - 1) (j - 1) (by omega) (by omega)]
                  · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                      rw [hrec.hsize, hshift_gt j (by omega)]; omega
                    simp only [hjC, hjC', ↓reduceIte]
                    have hsub : shiftIdx (k + 1) (totalSize As) j - (1 + (attachAtCut C k As).size) = j - (1 + PlaneForest.size C) := by
                      rw [hrec.hsize, hshift_gt j (by omega)]; omega
                    rw [hsub]
                    rcases prePathsForest_getElem!_head_lt 1 ts (j := j - (1 + PlaneForest.size C)) (by omega) with ⟨b, rb, hb, hb1, _⟩
                    rw [hb, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
              · have hiC' : ¬ shiftIdx (k + 1) (totalSize As) i < 1 + (attachAtCut C k As).size := by
                  rw [hrec.hsize, hshift_gt i (by omega)]; omega
                simp only [hiC, hiC', ↓reduceIte]
                have hsubi : shiftIdx (k + 1) (totalSize As) i - (1 + (attachAtCut C k As).size) = i - (1 + PlaneForest.size C) := by
                  rw [hrec.hsize, hshift_gt i (by omega)]; omega
                rw [hsubi]
                rcases prePathsForest_getElem!_head_lt 1 ts (j := i - (1 + PlaneForest.size C)) (by omega) with ⟨b, rb, hb, hb1, _⟩
                by_cases hj0 : j = 0
                · subst hj0; simp [shiftIdx_lt_of_lt (Nat.succ_pos k)]
                · have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by unfold shiftIdx; split_ifs <;> omega
                  simp only [hj0, hj0', ↓reduceIte]
                  by_cases hjC : j < 1 + PlaneForest.size C
                  · have hjC' : shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                      rw [hrec.hsize]; unfold shiftIdx; split_ifs <;> omega
                    simp only [hjC, hjC', ↓reduceIte]
                    rw [hb, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
                  · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                      rw [hrec.hsize, hshift_gt j (by omega)]; omega
                    simp only [hjC, hjC', ↓reduceIte]
                    have hsubj : shiftIdx (k + 1) (totalSize As) j - (1 + (attachAtCut C k As).size) = j - (1 + PlaneForest.size C) := by
                      rw [hrec.hsize, hshift_gt j (by omega)]; omega
                    rw [hsubj]
          · intro m j hm hj
            rw [prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hj; omega)]
            have hm0 : k + 1 + m ≠ 0 := by omega
            have hmC : k + 1 + m < 1 + (attachAtCut C k As).size := by rw [hrec.hsize]; omega
            simp only [hm0, hmC, ↓reduceIte, show k + 1 + m - 1 = k + m by omega]
            by_cases hj0 : j = 0
            · subst hj0
              simp only [shiftIdx_lt_of_lt (Nat.succ_pos k), ↓reduceIte]
              rcases prePaths_getElem!_head_lt (attachAtCut C k As) (j := k + m) (by rw [hrec.hsize]; omega) with ⟨c, rc, hc, _⟩
              rw [hc]; simp [isProperAnc]
            · have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by unfold shiftIdx; split_ifs <;> omega
              simp only [hj0', ↓reduceIte]
              by_cases hjC : j < 1 + PlaneForest.size C
              · have hjC' : shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                  rw [hrec.hsize]; unfold shiftIdx; split_ifs <;> omega
                simp only [hjC', ↓reduceIte, hshift_sub j (by omega) hjC]
                cases hc : isProperAnc (0 :: (prePaths (attachAtCut C k As))[k + m]!)
                    (0 :: (prePaths (attachAtCut C k As))[shiftIdx k (totalSize As) (j - 1)]!)
                · rfl
                · exfalso
                  have h' := ((isProperAnc_cons_iff _ _ _ _).mp hc).2
                  rw [hrec.new_no_old_desc m (j - 1) hm (by omega)] at h'; cases h'
              · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + (attachAtCut C k As).size := by
                  rw [hrec.hsize, hshift_gt j (by omega)]; omega
                simp only [hjC', ↓reduceIte]
                have hsubj : shiftIdx (k + 1) (totalSize As) j - (1 + (attachAtCut C k As).size) < PlaneForest.size ts := by
                  rw [hrec.hsize, hshift_gt j (by omega)]; omega
                rcases prePathsForest_getElem!_head_lt 1 ts hsubj with ⟨b, rb, hb, hb1, _⟩
                rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
          · intro i m hi hm hanc
            have hlt_i : shiftIdx (k + 1) (totalSize As) i < k + 1 + m :=
              lt_of_isProperAnc_prePaths (PNode.node (attachAtCut C k As) :: ts)
                (by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hi; omega)
                (by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize]; omega) hanc
            have hik : i < k + 1 := by unfold shiftIdx at hlt_i; split_ifs at hlt_i <;> omega
            refine ⟨hik, ?_⟩
            rw [shiftIdx_lt_of_lt hik] at hanc
            rw [prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! (attachAtCut C k As) ts (by rw [hrec.hsize]; omega)] at hanc
            have hiC' : i < 1 + (attachAtCut C k As).size := by rw [hrec.hsize]; omega
            have hm0 : k + 1 + m ≠ 0 := by omega
            have hmC : k + 1 + m < 1 + (attachAtCut C k As).size := by rw [hrec.hsize]; omega
            simp only [hiC', hm0, hmC, ↓reduceIte, show k + 1 + m - 1 = k + m by omega] at hanc
            by_cases hi0 : i = 0
            · subst hi0
              left
              refine ⟨by omega, ?_⟩
              rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
              simp only [show k + 1 ≠ 0 by omega, show k + 1 < 1 + PlaneForest.size C by omega,
                ↓reduceIte, Nat.add_sub_cancel]
              rcases prePaths_getElem!_head_lt C (j := k) h1 with ⟨c, rc, hc, _⟩
              rw [hc]; simp [isProperAnc]
            · simp only [hi0, ↓reduceIte] at hanc
              rw [isProperAnc_cons_iff] at hanc
              have hrec_anc := hrec.old_anc_new (i - 1) m (by omega) hm
                (by simpa [shiftIdx_lt_of_lt (show i - 1 < k by omega)] using hanc.2)
              rcases hrec_anc.2 with ⟨hkC, hancC⟩ | hmemC
              · left
                refine ⟨by omega, ?_⟩
                rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
                simp only [hi0, show i < 1 + PlaneForest.size C by omega, show k + 1 ≠ 0 by omega,
                  show k + 1 < 1 + PlaneForest.size C by omega, ↓reduceIte, Nat.add_sub_cancel,
                  isProperAnc_cons_iff, true_and]
                exact hancC
              · right
                simp only [cutSpinePreIdxs, h1, ↓reduceIte]
                rw [cutSpinePreIdxs_shift C k 1, ← List.map_take, List.mem_map]
                exact ⟨i - 1, hmemC, by omega⟩
        ·
          have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hs
          cases As with
          | nil =>
            refine ⟨hk, by simp, fun i j _ _ => by simp [shiftIdx],
              fun _ _ hm _ => by simp at hm, fun _ _ _ hm _ => by simp at hm⟩
          | cons A0 As' =>
            have hrec := preRightEndEmbed_attachRightEnd C As' (s - 1)
              (by simp at hAs; omega) (by omega)
            have hszC' : (attachRightEnd C As').size = PlaneForest.size C + totalSize As' := hrec.hsize
            have hM : totalSize (A0 :: As') = A0.size + totalSize As' := rfl
            have hshift_lt : ∀ u, u < k + 1 → shiftIdx (k + 1) (totalSize (A0 :: As')) u = u := by
              intro u hu; unfold shiftIdx; simp [hu]
            have hshift_ge : ∀ u, k + 1 ≤ u → shiftIdx (k + 1) (totalSize (A0 :: As')) u = u + totalSize (A0 :: As') := by
              intro u hu; unfold shiftIdx; simp [show ¬ u < k + 1 by omega]
            have hpre_A0ts : prePathsForest 1 (A0 ++ ts) =
                prePathsForest 1 A0 ++ prePathsForest (1 + A0.length) ts :=
              prePathsForest_append 1 A0 ts
            have hlenA0 : (prePathsForest 1 A0).length = A0.size := length_prePathsForest 1 A0
            have hlents : (prePathsForest (1 + A0.length) ts).length = PlaneForest.size ts := length_prePathsForest _ ts
            refine ⟨hk, by rw [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, hszC', hszU]; omega, ?_, ?_, ?_⟩
            · intro i j hi hj
              rw [prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts)
                    (by rw [PlaneForest.size_append, hszC']; have := shiftIdx_lt (M := totalSize (A0 :: As')) hk hi; omega),
                  prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts)
                    (by rw [PlaneForest.size_append, hszC']; have := shiftIdx_lt (M := totalSize (A0 :: As')) hk hj; omega),
                  prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
              by_cases hiC : i < 1 + PlaneForest.size C
              · have hiC' : shiftIdx (k + 1) (totalSize (A0 :: As')) i = i := hshift_lt i (by omega)
                rw [hiC']
                have hiC'' : i < 1 + (attachRightEnd C As').size := by omega
                simp only [hiC, hiC'', ↓reduceIte]
                by_cases hjC : j < 1 + PlaneForest.size C
                · have hjC' : shiftIdx (k + 1) (totalSize (A0 :: As')) j = j := hshift_lt j (by omega)
                  rw [hjC']
                  have hjC'' : j < 1 + (attachRightEnd C As').size := by omega
                  simp only [hjC, hjC'', ↓reduceIte]
                  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
                  · simp [hi0, hj0]
                  · simp only [hi0, hj0, ↓reduceIte]
                    rcases prePaths_getElem!_head_lt C (j := j - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                    rcases prePaths_getElem!_head_lt (attachRightEnd C As') (j := j - 1) (by omega) with ⟨c2, rc2, hc2, _⟩
                    rw [hc1, hc2]
                    have hb1 : ([0] != 0 :: c1 :: rc1) = true := by simp [bne_iff_ne]
                    have hb2 : ([0] != 0 :: c2 :: rc2) = true := by simp [bne_iff_ne]
                    simp [isProperAnc, hb1, hb2]
                  · simp only [hi0, hj0, ↓reduceIte]
                    rcases prePaths_getElem!_head_lt C (j := i - 1) (by omega) with ⟨c1, rc1, hc1, _⟩
                    rcases prePaths_getElem!_head_lt (attachRightEnd C As') (j := i - 1) (by omega) with ⟨c2, rc2, hc2, _⟩
                    rw [hc1, hc2]; simp [isProperAnc]
                  · simp only [hi0, hj0, ↓reduceIte]
                    apply Bool.eq_iff_iff.mpr
                    simp only [isProperAnc_cons_iff, true_and, hrec.anc_iff (i - 1) (j - 1) (by omega) (by omega)]
                · have hjC' : shiftIdx (k + 1) (totalSize (A0 :: As')) j = j + totalSize (A0 :: As') := hshift_ge j (by omega)
                  rw [hjC']
                  have hj0' : j + totalSize (A0 :: As') ≠ 0 := by omega
                  have hj0 : j ≠ 0 := by omega
                  have hjC'' : ¬ j + totalSize (A0 :: As') < 1 + (attachRightEnd C As').size := by omega
                  simp only [hj0, hj0', hjC, hjC'', ↓reduceIte]
                  rcases prePathsForest_getElem!_head_lt 1 (A0 ++ ts)
                    (j := j + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size))
                    (by rw [PlaneForest.size_append]; omega) with ⟨b1, rb1, hb1, hb1', _⟩
                  rcases prePathsForest_getElem!_head_lt 1 ts (j := j - (1 + PlaneForest.size C)) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
                  rw [hb1, hb2]
                  split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
              · have hiC' : shiftIdx (k + 1) (totalSize (A0 :: As')) i = i + totalSize (A0 :: As') := hshift_ge i (by omega)
                rw [hiC']
                have hi0' : i + totalSize (A0 :: As') ≠ 0 := by omega
                have hi0 : i ≠ 0 := by omega
                have hiC'' : ¬ i + totalSize (A0 :: As') < 1 + (attachRightEnd C As').size := by omega
                simp only [hi0, hi0', hiC, hiC'', ↓reduceIte]
                by_cases hjC : j < 1 + PlaneForest.size C
                · have hjC' : shiftIdx (k + 1) (totalSize (A0 :: As')) j = j := hshift_lt j (by omega)
                  rw [hjC']
                  have hjC'' : j < 1 + (attachRightEnd C As').size := by omega
                  simp only [hjC, hjC'', ↓reduceIte]
                  rcases prePathsForest_getElem!_head_lt 1 (A0 ++ ts)
                    (j := i + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size))
                    (by rw [PlaneForest.size_append]; omega) with ⟨b1, rb1, hb1, hb1', _⟩
                  rcases prePathsForest_getElem!_head_lt 1 ts (j := i - (1 + PlaneForest.size C)) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
                  rw [hb1, hb2]
                  split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
                · have hjC' : shiftIdx (k + 1) (totalSize (A0 :: As')) j = j + totalSize (A0 :: As') := hshift_ge j (by omega)
                  rw [hjC']
                  have hj0' : j + totalSize (A0 :: As') ≠ 0 := by omega
                  have hj0 : j ≠ 0 := by omega
                  have hjC'' : ¬ j + totalSize (A0 :: As') < 1 + (attachRightEnd C As').size := by omega
                  simp only [hj0, hj0', hjC, hjC'', ↓reduceIte]
                  rw [hpre_A0ts,
                      getElem!_append_right_of_le (prePathsForest 1 A0) _ _ (by omega) (by omega),
                      getElem!_append_right_of_le (prePathsForest 1 A0) _ _ (by omega) (by omega), hlenA0]
                  have hsi : i + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size) - A0.size =
                      i - (1 + PlaneForest.size C) := by omega
                  have hsj : j + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size) - A0.size =
                      j - (1 + PlaneForest.size C) := by omega
                  rw [hsi, hsj, prePathsForest_anc_eq (1 + A0.length) ts (by omega) (by omega),
                      prePathsForest_anc_eq 1 ts (by omega) (by omega)]
            · intro m j hm hj
              by_cases hjC : j < k + 1
              ·
                cases hc : isProperAnc ((prePaths (PNode.node (attachRightEnd C As') :: (A0 ++ ts)))[k + 1 + m]!)
                    ((prePaths (PNode.node (attachRightEnd C As') :: (A0 ++ ts)))[shiftIdx (k + 1) (totalSize (A0 :: As')) j]!)
                · rfl
                · exfalso
                  have hlt := lt_of_isProperAnc_prePaths (PNode.node (attachRightEnd C As') :: (A0 ++ ts))
                    (by rw [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, hszC']; omega)
                    (by rw [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, hszC']; rw [hshift_lt j hjC]; omega) hc
                  rw [hshift_lt j hjC] at hlt; omega
              · rw [hshift_ge j (by omega)]
                rw [prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts) (by rw [PlaneForest.size_append, hszC']; omega),
                    prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts) (by rw [PlaneForest.size_append, hszC']; omega)]
                have hm0 : k + 1 + m ≠ 0 := by omega
                have hj0' : j + totalSize (A0 :: As') ≠ 0 := by omega
                have hjC'' : ¬ j + totalSize (A0 :: As') < 1 + (attachRightEnd C As').size := by omega
                simp only [hm0, hj0', hjC'', ↓reduceIte]
                by_cases hm_in : k + 1 + m < 1 + (attachRightEnd C As').size
                · simp only [hm_in, ↓reduceIte, hpre_A0ts]
                  rw [getElem!_append_right_of_le (prePathsForest 1 A0) _ _ (by omega) (by omega), hlenA0]
                  rcases prePathsForest_getElem!_head_lt (1 + A0.length) ts
                    (j := j + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size) - A0.size) (by omega) with ⟨b, rb, hb, hb1, _⟩
                  rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
                · simp only [hm_in, ↓reduceIte, hpre_A0ts]
                  rw [getElem!_append_left_of_lt (prePathsForest 1 A0) _
                        (k + 1 + m - (1 + (attachRightEnd C As').size)) (by omega),
                      getElem!_append_right_of_le (prePathsForest 1 A0) _
                        (j + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size)) (by omega) (by omega), hlenA0]
                  rcases prePathsForest_getElem!_head_lt 1 A0
                    (j := k + 1 + m - (1 + (attachRightEnd C As').size)) (by omega) with ⟨a, ra, ha, _, ha2⟩
                  rcases prePathsForest_getElem!_head_lt (1 + A0.length) ts
                    (j := j + totalSize (A0 :: As') - (1 + (attachRightEnd C As').size) - A0.size) (by omega) with ⟨b, rb, hb, hb1, _⟩
                  rw [ha, hb]; exact isProperAnc_false_of_head_ne (by omega)
            · intro i m hi hm hanc
              have hlt_i : shiftIdx (k + 1) (totalSize (A0 :: As')) i < k + 1 + m :=
                lt_of_isProperAnc_prePaths (PNode.node (attachRightEnd C As') :: (A0 ++ ts))
                  (by rw [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, hszC']; have := shiftIdx_lt (M := totalSize (A0 :: As')) hk hi; omega)
                  (by rw [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, hszC']; omega) hanc
              have hik : i < k + 1 := by unfold shiftIdx at hlt_i; split_ifs at hlt_i <;> omega
              refine ⟨hik, Or.inr ?_⟩
              rw [hshift_lt i hik] at hanc
              rw [prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts) (by rw [PlaneForest.size_append, hszC']; omega),
                  prePaths_cons_getElem! (attachRightEnd C As') (A0 ++ ts) (by rw [PlaneForest.size_append, hszC']; omega)] at hanc
              have hiC' : i < 1 + (attachRightEnd C As').size := by omega
              have hm0 : k + 1 + m ≠ 0 := by omega
              simp only [hiC', hm0, ↓reduceIte] at hanc
              by_cases hm_in : k + 1 + m < 1 + (attachRightEnd C As').size
              · simp only [hm_in, ↓reduceIte] at hanc
                have hs_pos : 1 ≤ s := by
                  cases As' with
                  | nil => simp [attachRightEnd] at hm_in; omega
                  | cons _ _ => simp at hAs; omega
                simp only [cutSpinePreIdxs, h2, Nat.lt_irrefl, ↓reduceIte]
                have htake : (0 :: rightSpineEndPreIdxs (0 + 1) C).take s =
                    0 :: (rightSpineEndPreIdxs 1 C).take (s - 1) := by
                  cases s with
                  | zero => omega
                  | succ s' => simp
                rw [htake, List.mem_cons]
                by_cases hi0 : i = 0
                · left; exact hi0
                · right
                  simp only [hi0, ↓reduceIte] at hanc
                  rw [isProperAnc_cons_iff] at hanc
                  have hsub : k + 1 + m - 1 = PlaneForest.size C + m := by omega
                  rw [hsub] at hanc
                  have hmem := hrec.old_anc_new (i - 1) m (by omega) (by omega) hanc.2
                  rw [rightSpineEndPreIdxs_shift C 1, ← List.map_take, List.mem_map]
                  exact ⟨i - 1, hmem, by omega⟩
              · simp only [hm_in, ↓reduceIte] at hanc
                rcases prePathsForest_getElem!_head_lt 1 (A0 ++ ts)
                  (j := k + 1 + m - (1 + (attachRightEnd C As').size))
                  (by rw [PlaneForest.size_append]; omega) with ⟨b, rb, hb, hb1, _⟩
                rw [hb] at hanc
                split_ifs at hanc <;> (rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc)
        ·
          have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hs
          have hrec := ih (PlaneForest.size ts) hts_lt ts (le_refl _) (k - PlaneForest.size C) As s
            (by omega) hAs hs
          have hshift_ltC : ∀ u, u < 1 + PlaneForest.size C → shiftIdx (k + 1) (totalSize As) u = u := by
            intro u hu; unfold shiftIdx; split_ifs <;> omega
          have hshift_ts : ∀ u, 1 + PlaneForest.size C ≤ u →
              shiftIdx (k + 1) (totalSize As) u - (1 + PlaneForest.size C) =
                shiftIdx (k - PlaneForest.size C) (totalSize As) (u - (1 + PlaneForest.size C)) := by
            intro u hu; unfold shiftIdx; split_ifs <;> omega
          refine ⟨hk, by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize, hszU]; omega, ?_, ?_, ?_⟩
          · intro i j hi hj
            rw [prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As)
                  (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hi; omega),
                prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As)
                  (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hj; omega),
                prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            by_cases hiC : i < 1 + PlaneForest.size C
            · rw [hshift_ltC i hiC]
              simp only [hiC, ↓reduceIte]
              by_cases hjC : j < 1 + PlaneForest.size C
              · rw [hshift_ltC j hjC]; simp only [hjC, ↓reduceIte]
              · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + PlaneForest.size C := by
                  unfold shiftIdx; split_ifs <;> omega
                have hj0 : j ≠ 0 := by omega
                have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by omega
                simp only [hj0, hj0', hjC, hjC', ↓reduceIte]
                rcases prePathsForest_getElem!_head_lt 1 (attachAtCut ts (k - PlaneForest.size C) As)
                  (j := shiftIdx (k + 1) (totalSize As) j - (1 + PlaneForest.size C))
                  (by rw [hrec.hsize, hshift_ts j (by omega)]; exact shiftIdx_lt (by omega) (by omega)) with ⟨b1, rb1, hb1, hb1', _⟩
                rcases prePathsForest_getElem!_head_lt 1 ts (j := j - (1 + PlaneForest.size C)) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
                rw [hb1, hb2]
                split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
            · have hiC' : ¬ shiftIdx (k + 1) (totalSize As) i < 1 + PlaneForest.size C := by
                unfold shiftIdx; split_ifs <;> omega
              have hi0 : i ≠ 0 := by omega
              have hi0' : shiftIdx (k + 1) (totalSize As) i ≠ 0 := by omega
              simp only [hi0, hi0', hiC, hiC', ↓reduceIte]
              by_cases hjC : j < 1 + PlaneForest.size C
              · rw [hshift_ltC j hjC]
                simp only [hjC, ↓reduceIte]
                rcases prePathsForest_getElem!_head_lt 1 (attachAtCut ts (k - PlaneForest.size C) As)
                  (j := shiftIdx (k + 1) (totalSize As) i - (1 + PlaneForest.size C))
                  (by rw [hrec.hsize, hshift_ts i (by omega)]; exact shiftIdx_lt (by omega) (by omega)) with ⟨b1, rb1, hb1, hb1', _⟩
                rcases prePathsForest_getElem!_head_lt 1 ts (j := i - (1 + PlaneForest.size C)) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
                rw [hb1, hb2]
                split_ifs <;> rw [isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
              · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + PlaneForest.size C := by
                  unfold shiftIdx; split_ifs <;> omega
                have hj0 : j ≠ 0 := by omega
                have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by omega
                simp only [hj0, hj0', hjC, hjC', ↓reduceIte, hshift_ts i (by omega), hshift_ts j (by omega)]
                rw [prePathsForest_anc_eq 1 (attachAtCut ts (k - PlaneForest.size C) As)
                      (by rw [hrec.hsize]; exact shiftIdx_lt (by omega) (by omega))
                      (by rw [hrec.hsize]; exact shiftIdx_lt (by omega) (by omega)),
                    prePathsForest_anc_eq 1 ts (by omega) (by omega)]
                exact hrec.anc_iff _ _ (by omega) (by omega)
          · intro m j hm hj
            rw [prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As) (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As)
                  (by rw [hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hj; omega)]
            have hm0 : k + 1 + m ≠ 0 := by omega
            have hmC : ¬ k + 1 + m < 1 + PlaneForest.size C := by omega
            simp only [hm0, hmC, ↓reduceIte]
            by_cases hjC : j < 1 + PlaneForest.size C
            · rw [hshift_ltC j hjC]
              simp only [hjC, ↓reduceIte]
              rcases prePathsForest_getElem!_head_lt 1 (attachAtCut ts (k - PlaneForest.size C) As)
                (j := k + 1 + m - (1 + PlaneForest.size C)) (by rw [hrec.hsize]; omega) with ⟨b, rb, hb, hb1, _⟩
              rw [hb]
              split_ifs <;> exact isProperAnc_false_of_head_ne (by omega)
            · have hjC' : ¬ shiftIdx (k + 1) (totalSize As) j < 1 + PlaneForest.size C := by
                unfold shiftIdx; split_ifs <;> omega
              have hj0' : shiftIdx (k + 1) (totalSize As) j ≠ 0 := by omega
              simp only [hj0', hjC', ↓reduceIte, hshift_ts j (by omega)]
              have hsubm : k + 1 + m - (1 + PlaneForest.size C) = (k - PlaneForest.size C) + m := by omega
              rw [hsubm, prePathsForest_anc_eq 1 (attachAtCut ts (k - PlaneForest.size C) As)
                (by rw [hrec.hsize]; omega) (by rw [hrec.hsize]; exact shiftIdx_lt (by omega) (by omega))]
              exact hrec.new_no_old_desc m (j - (1 + PlaneForest.size C)) hm (by omega)
          · intro i m hi hm hanc
            have hlt_i : shiftIdx (k + 1) (totalSize As) i < k + 1 + m :=
              lt_of_isProperAnc_prePaths (PNode.node C :: attachAtCut ts (k - PlaneForest.size C) As)
                (by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize]; have := shiftIdx_lt (M := totalSize As) hk hi; omega)
                (by rw [PlaneForest.size_cons, PNode.size_node, hrec.hsize]; omega) hanc
            have hik : i < k + 1 := by unfold shiftIdx at hlt_i; split_ifs at hlt_i <;> omega
            refine ⟨hik, ?_⟩
            rw [shiftIdx_lt_of_lt hik] at hanc
            rw [prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As) (by rw [hrec.hsize]; omega),
                prePaths_cons_getElem! C (attachAtCut ts (k - PlaneForest.size C) As) (by rw [hrec.hsize]; omega)] at hanc
            have hm0 : k + 1 + m ≠ 0 := by omega
            have hmC : ¬ k + 1 + m < 1 + PlaneForest.size C := by omega
            simp only [hm0, hmC, ↓reduceIte] at hanc
            by_cases hiC : i < 1 + PlaneForest.size C
            · simp only [hiC, ↓reduceIte] at hanc
              rcases prePathsForest_getElem!_head_lt 1 (attachAtCut ts (k - PlaneForest.size C) As)
                (j := k + 1 + m - (1 + PlaneForest.size C)) (by rw [hrec.hsize]; omega) with ⟨b, rb, hb, hb1, _⟩
              rw [hb] at hanc
              split_ifs at hanc <;> (rw [isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc)
            · have hi0 : i ≠ 0 := by omega
              simp only [hi0, hiC, ↓reduceIte] at hanc
              have hsubm : k + 1 + m - (1 + PlaneForest.size C) = (k - PlaneForest.size C) + m := by omega
              rw [hsubm, prePathsForest_anc_eq 1 (attachAtCut ts (k - PlaneForest.size C) As)
                (by rw [hrec.hsize]; omega) (by rw [hrec.hsize]; omega)] at hanc
              have hrec_anc := hrec.old_anc_new (i - (1 + PlaneForest.size C)) m (by omega) hm
                (by simpa [shiftIdx_lt_of_lt (show i - (1 + PlaneForest.size C) < k - PlaneForest.size C by omega)] using hanc)
              rcases hrec_anc.2 with ⟨hkts, hancts⟩ | hmemts
              · left
                refine ⟨by omega, ?_⟩
                rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
                simp only [hi0, hiC, show k + 1 ≠ 0 by omega, show ¬ k + 1 < 1 + PlaneForest.size C by omega, ↓reduceIte]
                have hsubk : k + 1 - (1 + PlaneForest.size C) = k - PlaneForest.size C := by omega
                rw [hsubk, prePathsForest_anc_eq 1 ts (by omega) (by omega)]
                exact hancts
              · right
                simp only [cutSpinePreIdxs, h1, h2, ↓reduceIte]
                rw [cutSpinePreIdxs_shift ts (k - PlaneForest.size C) (0 + 1 + PlaneForest.size C),
                    ← List.map_take, List.mem_map]
                exact ⟨i - (1 + PlaneForest.size C), hmemts, by omega⟩
  exact fun U k As s hk hAs hs => hmain U.size U (le_refl _) k As s hk hAs hs


lemma rightSpineEndPreIdxs_mem_lt :
    ∀ (F : PlaneForest) (w : ℕ), w ∈ rightSpineEndPreIdxs 0 F → w < F.size := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (w : ℕ), w ∈ rightSpineEndPreIdxs 0 F → w < F.size := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz w hw
      match F with
      | [] => simp [rightSpineEndPreIdxs] at hw
      | [PNode.node C] =>
        simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · simp
        · rw [rightSpineEndPreIdxs_shift C 1, List.mem_map] at hw'
          rcases hw' with ⟨w', hw', rfl⟩
          have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
          have := ih (PlaneForest.size C) hC_lt C (le_refl _) w' hw'
          simp; omega
      | t :: t2 :: ts =>
        simp only [rightSpineEndPreIdxs] at hw
        rw [rightSpineEndPreIdxs_shift (t2 :: ts) (0 + t.size), List.mem_map] at hw
        rcases hw with ⟨w', hw', rfl⟩
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz ⊢
        have := ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) w' hw'
        omega
  exact fun F w hw => hmain F.size F (le_refl _) w hw

lemma rightSpineEndPreIdxs_eq_or_anc_last :
    ∀ (F : PlaneForest) (w : ℕ), w ∈ rightSpineEndPreIdxs 0 F →
      w = F.size - 1 ∨ isProperAnc ((prePaths F)[w]!) ((prePaths F)[F.size - 1]!) = true := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (w : ℕ), w ∈ rightSpineEndPreIdxs 0 F →
        w = F.size - 1 ∨ isProperAnc ((prePaths F)[w]!) ((prePaths F)[F.size - 1]!) = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz w hw
      match F with
      | [] => simp [rightSpineEndPreIdxs] at hw
      | [PNode.node C] =>
        simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs, List.mem_cons] at hw
        have hszF : PlaneForest.size [PNode.node C] = 1 + PlaneForest.size C := by simp
        rw [hszF]
        rcases hw with rfl | hw'
        · cases hC : PlaneForest.size C with
          | zero => left; omega
          | succ m =>
            right
            rw [prePaths_cons_getElem! C [] (by omega), prePaths_cons_getElem! C [] (by omega)]
            simp only [show 1 + (m + 1) - 1 ≠ 0 by omega, show 1 + (m + 1) - 1 < 1 + PlaneForest.size C by omega, ↓reduceIte]
            rcases prePaths_getElem!_head_lt C (j := 1 + (m + 1) - 1 - 1) (by omega) with ⟨c, rc, hc, _⟩
            rw [hc]; simp [isProperAnc]
        · rw [rightSpineEndPreIdxs_shift C 1, List.mem_map] at hw'
          rcases hw' with ⟨w', hw', rfl⟩
          have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
          have hw'_lt : w' < PlaneForest.size C := rightSpineEndPreIdxs_mem_lt C w' hw'
          rcases ih (PlaneForest.size C) hC_lt C (le_refl _) w' hw' with rfl | hanc
          · left; omega
          · right
            rw [prePaths_cons_getElem! C [] (by omega), prePaths_cons_getElem! C [] (by omega)]
            simp only [show w' + 1 ≠ 0 by omega, show w' + 1 < 1 + PlaneForest.size C by omega,
              show 1 + PlaneForest.size C - 1 ≠ 0 by omega,
              show 1 + PlaneForest.size C - 1 < 1 + PlaneForest.size C by omega,
              ↓reduceIte, Nat.add_sub_cancel, show 1 + PlaneForest.size C - 1 - 1 = PlaneForest.size C - 1 by omega,
              isProperAnc_cons_iff, true_and]
            exact hanc
      | PNode.node C :: t2 :: ts =>
        simp only [rightSpineEndPreIdxs] at hw
        rw [rightSpineEndPreIdxs_shift (t2 :: ts) (0 + (PNode.node C).size), List.mem_map] at hw
        rcases hw with ⟨w', hw', rfl⟩
        have htail_lt : PlaneForest.size (t2 :: ts) < n := by
          rw [PlaneForest.size_cons, PNode.size_node] at hsz; omega
        have hw'_lt : w' < PlaneForest.size (t2 :: ts) := rightSpineEndPreIdxs_mem_lt (t2 :: ts) w' hw'
        have hszF : PlaneForest.size (PNode.node C :: t2 :: ts) = 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) := by
          rw [PlaneForest.size_cons, PNode.size_node]
        rcases ih (PlaneForest.size (t2 :: ts)) htail_lt (t2 :: ts) (le_refl _) w' hw' with rfl | hanc
        · left; simp only [hszF, PNode.size_node]; omega
        · right
          rw [hszF, prePaths_cons_getElem! C (t2 :: ts) (by simp only [PNode.size_node]; omega),
              prePaths_cons_getElem! C (t2 :: ts) (by omega)]
          have hw0 : w' + (0 + (PNode.node C).size) ≠ 0 := by simp only [PNode.size_node]; omega
          have hwC : ¬ w' + (0 + (PNode.node C).size) < 1 + PlaneForest.size C := by simp only [PNode.size_node]; omega
          have hl0 : 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) - 1 ≠ 0 := by omega
          have hlC : ¬ 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) - 1 < 1 + PlaneForest.size C := by omega
          simp only [hw0, hwC, hl0, hlC, ↓reduceIte]
          have hsub1 : w' + (0 + (PNode.node C).size) - (1 + PlaneForest.size C) = w' := by
            simp only [PNode.size_node]; omega
          have hsub2 : 1 + PlaneForest.size C + PlaneForest.size (t2 :: ts) - 1 - (1 + PlaneForest.size C) =
              PlaneForest.size (t2 :: ts) - 1 := by omega
          rw [hsub1, hsub2, prePathsForest_anc_eq 1 (t2 :: ts) hw'_lt (by omega)]
          exact hanc
  exact fun F w hw => hmain F.size F (le_refl _) w hw

lemma cutSpinePreIdxs_eq_or_anc_last :
    ∀ (U : PlaneForest) (k w : ℕ), k ≤ U.size → w ∈ cutSpinePreIdxs 0 U k →
      w = k - 1 ∨ isProperAnc ((prePaths U)[w]!) ((prePaths U)[k - 1]!) = true := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k w : ℕ), k ≤ U.size → w ∈ cutSpinePreIdxs 0 U k →
        w = k - 1 ∨ isProperAnc ((prePaths U)[w]!) ((prePaths U)[k - 1]!) = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k w hk hw
      match U, k with
      | _, 0 => simp [cutSpinePreIdxs] at hw
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        simp only [cutSpinePreIdxs] at hw
        have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
        have hts_lt : PlaneForest.size ts < n := by simp at hsz; omega
        have hszU : PlaneForest.size (PNode.node C :: ts) = 1 + PlaneForest.size C + PlaneForest.size ts := by
          rw [PlaneForest.size_cons, PNode.size_node]
        split_ifs at hw with h1 h2
        · rw [cutSpinePreIdxs_shift C k 1, List.mem_map] at hw
          rcases hw with ⟨w', hw', rfl⟩
          have hw'_lt : w' < k := cutSpinePreIdxs_mem_lt C k (by omega) hw'
          rcases ih (PlaneForest.size C) hC_lt C (le_refl _) k w' (by omega) hw' with rfl | hanc
          · left; omega
          · right
            rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            simp only [Nat.add_sub_cancel, show w' + 1 ≠ 0 by omega, show w' + 1 < 1 + PlaneForest.size C by omega,
              show k ≠ 0 by omega, show k < 1 + PlaneForest.size C by omega, ↓reduceIte,
              isProperAnc_cons_iff, true_and]
            exact hanc
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | hw'
          · cases hC : PlaneForest.size C with
            | zero => left; omega
            | succ m =>
              right
              rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
              simp only [Nat.add_sub_cancel, show k ≠ 0 by omega, show k < 1 + PlaneForest.size C by omega, ↓reduceIte]
              rcases prePaths_getElem!_head_lt C (j := k - 1) (by omega) with ⟨c, rc, hc, _⟩
              rw [hc]; simp [isProperAnc]
          · rw [rightSpineEndPreIdxs_shift C 1, List.mem_map] at hw'
            rcases hw' with ⟨w', hw', rfl⟩
            have hw'_lt : w' < PlaneForest.size C := rightSpineEndPreIdxs_mem_lt C w' hw'
            rcases rightSpineEndPreIdxs_eq_or_anc_last C w' hw' with rfl | hanc
            · left; omega
            · right
              rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
              simp only [Nat.add_sub_cancel, show w' + 1 ≠ 0 by omega, show w' + 1 < 1 + PlaneForest.size C by omega,
                show k ≠ 0 by omega, show k < 1 + PlaneForest.size C by omega, ↓reduceIte,
                isProperAnc_cons_iff, true_and, show k - 1 = PlaneForest.size C - 1 by omega]
              exact hanc
        · rw [cutSpinePreIdxs_shift ts (k - PlaneForest.size C) (0 + 1 + PlaneForest.size C), List.mem_map] at hw
          rcases hw with ⟨w', hw', rfl⟩
          have hw'_lt : w' < k - PlaneForest.size C := cutSpinePreIdxs_mem_lt ts _ (by omega) hw'
          rcases ih (PlaneForest.size ts) hts_lt ts (le_refl _) (k - PlaneForest.size C) w' (by omega) hw' with rfl | hanc
          · left; omega
          · right
            rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            simp only [Nat.add_sub_cancel, show w' + (0 + 1 + PlaneForest.size C) ≠ 0 by omega,
              show ¬ w' + (0 + 1 + PlaneForest.size C) < 1 + PlaneForest.size C by omega,
              show k ≠ 0 by omega, show ¬ k < 1 + PlaneForest.size C by omega, ↓reduceIte]
            have hsub2 : k - (1 + PlaneForest.size C) = k - PlaneForest.size C - 1 := by omega
            rw [hsub2, prePathsForest_anc_eq 1 ts (by omega) (by omega)]
            exact hanc
  exact fun U k w hk hw => hmain U.size U (le_refl _) k w hk hw

lemma cutSpineLen_eq_zero_anc_next :
    ∀ (U : PlaneForest) (k : ℕ), 1 ≤ k → k ≤ U.size → cutSpineLen U k = 0 →
      k < U.size ∧ isProperAnc ((prePaths U)[k - 1]!) ((prePaths U)[k]!) = true := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k : ℕ), 1 ≤ k → k ≤ U.size → cutSpineLen U k = 0 →
        k < U.size ∧ isProperAnc ((prePaths U)[k - 1]!) ((prePaths U)[k]!) = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k hkpos hk h0
      match U, k with
      | _, 0 => omega
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        have hC_lt : PlaneForest.size C < n := by simp at hsz; omega
        have hts_lt : PlaneForest.size ts < n := by simp at hsz; omega
        have hszU : PlaneForest.size (PNode.node C :: ts) = 1 + PlaneForest.size C + PlaneForest.size ts := by
          rw [PlaneForest.size_cons, PNode.size_node]
        by_cases h1 : k < PlaneForest.size C
        · rw [cutSpineLen_cons_lt C ts h1] at h0
          cases k with
          | zero =>
            refine ⟨by omega, ?_⟩
            rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            simp only [show 1 - 1 = 0 by omega, show (1 : ℕ) ≠ 0 by omega,
              show 1 < 1 + PlaneForest.size C by omega, ↓reduceIte]
            rcases prePaths_getElem!_head_lt C (j := 0) h1 with ⟨c, rc, hc, _⟩
            rw [hc]; simp [isProperAnc]
          | succ k' =>
            rcases ih (PlaneForest.size C) hC_lt C (le_refl _) (k' + 1) (by omega) (by omega) h0 with ⟨hlt, hanc⟩
            refine ⟨by omega, ?_⟩
            rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            simp only [show k' + 1 ≠ 0 by omega,
              show k' + 1 < 1 + PlaneForest.size C by omega, show k' + 1 + 1 ≠ 0 by omega,
              show k' + 1 + 1 < 1 + PlaneForest.size C by omega, ↓reduceIte,
              show k' + 1 - 1 = k' by omega, show k' + 1 + 1 - 1 = k' + 1 by omega,
              isProperAnc_cons_iff, true_and]
            exact hanc
        · by_cases h2 : k = PlaneForest.size C
          · rw [cutSpineLen_cons_eq C ts h2] at h0; omega
          · rw [cutSpineLen_cons_gt C ts (by omega)] at h0
            rcases ih (PlaneForest.size ts) hts_lt ts (le_refl _) (k - PlaneForest.size C) (by omega) (by omega) h0 with ⟨hlt, hanc⟩
            refine ⟨by omega, ?_⟩
            rw [prePaths_cons_getElem! C ts (by omega), prePaths_cons_getElem! C ts (by omega)]
            simp only [Nat.add_sub_cancel, show k ≠ 0 by omega, show ¬ k < 1 + PlaneForest.size C by omega,
              show k + 1 ≠ 0 by omega, show ¬ k + 1 < 1 + PlaneForest.size C by omega, ↓reduceIte]
            have hsub1 : k - (1 + PlaneForest.size C) = k - PlaneForest.size C - 1 := by omega
            have hsub2 : k + 1 - (1 + PlaneForest.size C) = k - PlaneForest.size C := by omega
            rw [hsub1, hsub2, prePathsForest_anc_eq 1 ts (by omega) hlt]
            exact hanc
  exact fun U k hkpos hk h0 => hmain U.size U (le_refl _) k hkpos hk h0


def posFalse : List Bool → ℕ → ℕ
  | [], _ => 0
  | false :: _, 0 => 0
  | false :: ws, r + 1 => 1 + posFalse ws r
  | true :: ws, r => 1 + posFalse ws r

lemma posFalse_le_length : ∀ (w : List Bool) (r : ℕ), posFalse w r ≤ w.length
  | [], _ => le_refl 0
  | false :: _, 0 => Nat.zero_le _
  | false :: ws, r + 1 => by have := posFalse_le_length ws r; simp [posFalse]; omega
  | true :: ws, r => by have := posFalse_le_length ws r; simp [posFalse]; omega

lemma posFalse_lt_length : ∀ (w : List Bool) (r : ℕ), r < w.count false → posFalse w r < w.length
  | [], _, h => by simp at h
  | false :: _, 0, _ => by simp [posFalse]
  | false :: ws, r + 1, h => by
    simp only [List.count_cons_self] at h
    simp only [posFalse, List.length_cons]
    have := posFalse_lt_length ws r (by omega); omega
  | true :: ws, r, h => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h
    simp only [posFalse, List.length_cons]
    have := posFalse_lt_length ws r h; omega

lemma posFalse_eq_length : ∀ (w : List Bool) (r : ℕ), w.count false ≤ r → posFalse w r = w.length
  | [], _, _ => rfl
  | false :: _, 0, h => by simp at h
  | false :: ws, r + 1, h => by
    simp only [List.count_cons_self] at h
    simp only [posFalse, List.length_cons, posFalse_eq_length ws r (by omega)]; omega
  | true :: ws, r, h => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h
    simp only [posFalse, List.length_cons, posFalse_eq_length ws r h]; omega

lemma getElem_posFalse : ∀ (w : List Bool) (r : ℕ) (h : r < w.count false),
    w[posFalse w r]'(posFalse_lt_length w r h) = false
  | [], _, h => by simp at h
  | false :: _, 0, _ => rfl
  | false :: ws, r + 1, h => by
    simp only [List.count_cons_self] at h
    have hlt := posFalse_lt_length ws r (by omega)
    have heq : (1 + posFalse ws r) = posFalse ws r + 1 := by omega
    simpa [posFalse, Nat.add_comm] using getElem_posFalse ws r (by omega)
  | true :: ws, r, h => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h
    simpa [posFalse, Nat.add_comm] using getElem_posFalse ws r h

lemma count_false_take_posFalse : ∀ (w : List Bool) (r : ℕ),
    r ≤ w.count false → (w.take (posFalse w r)).count false = r
  | [], r, h => by simp at h; subst h; rfl
  | false :: _, 0, _ => rfl
  | false :: ws, r + 1, h => by
    simp only [List.count_cons_self] at h
    simp only [posFalse, show 1 + posFalse ws r = posFalse ws r + 1 by omega,
      List.take_succ_cons, List.count_cons_self, count_false_take_posFalse ws r (by omega)]
  | true :: ws, r, h => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h
    simp only [posFalse, show 1 + posFalse ws r = posFalse ws r + 1 by omega,
      List.take_succ_cons, List.count_cons_of_ne (by decide : true ≠ false),
      count_false_take_posFalse ws r h]

lemma posFalse_append : ∀ (a b : List Bool) (r : ℕ),
    posFalse (a ++ b) r =
      if r < a.count false then posFalse a r else a.length + posFalse b (r - a.count false)
  | [], b, r => by simp
  | false :: as, b, 0 => by simp [posFalse]
  | false :: as, b, r + 1 => by
    simp only [List.cons_append, posFalse, List.count_cons_self, List.length_cons, posFalse_append as b r]
    split_ifs with h1 h2 <;> try omega
    rw [Nat.succ_sub_succ]; omega
  | true :: as, b, r => by
    simp only [List.cons_append, posFalse, List.count_cons_of_ne (by decide : true ≠ false),
      List.length_cons, posFalse_append as b r]
    split_ifs <;> omega

lemma posFalse_strictMono : ∀ (w : List Bool) {r₁ r₂ : ℕ},
    r₁ < r₂ → r₂ ≤ w.count false → posFalse w r₁ < posFalse w r₂
  | [], _, _, _, h => by simp at h; omega
  | false :: ws, 0, r₂ + 1, _, _ => by simp [posFalse]
  | false :: ws, r₁ + 1, r₂ + 1, h12, h2 => by
    simp only [List.count_cons_self] at h2
    simp only [posFalse]
    have := posFalse_strictMono ws (by omega : r₁ < r₂) (by omega); omega
  | true :: ws, r₁, r₂, h12, h2 => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h2
    simp only [posFalse]
    have := posFalse_strictMono ws h12 h2; omega

lemma count_take_mono (b : Bool) (w : List Bool) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    (w.take p₁).count b ≤ (w.take p₂).count b := by
  have h1 : w.take p₂ = w.take p₁ ++ (w.drop p₁).take (p₂ - p₁) := by
    rw [← List.take_append_drop p₁ (w.take p₂)]
    simp [List.take_take, Nat.min_eq_left h, List.drop_take]
  rw [h1, List.count_append]; omega

lemma count_take_strictMono (b : Bool) (w : List Bool) {p₁ p₂ : ℕ}
    (hp1 : p₁ < w.length) (h12 : p₁ < p₂) (hb : w[p₁] = b) :
    (w.take p₁).count b + 1 ≤ (w.take p₂).count b := by
  have h1 : (w.take (p₁ + 1)).count b = (w.take p₁).count b + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp1, Option.toList_some, List.count_append, hb]
    simp
  have h2 := count_take_mono b w (p₁ := p₁ + 1) (p₂ := p₂) (by omega)
  omega

lemma count_false_take_le_posFalse (w : List Bool) {r p : ℕ}
    (hr : r ≤ w.count false) (hp : p ≤ posFalse w r) : (w.take p).count false ≤ r := by
  have h1 := count_take_mono false w hp
  rw [count_false_take_posFalse w r hr] at h1
  exact h1

lemma getElem_true_between_posFalse {w : List Bool} {r p : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ w.count false)
    (hp1 : posFalse w (r - 1) < p) (hp2 : p < posFalse w r) :
    w[p]'(lt_of_lt_of_le hp2 (posFalse_le_length w r)) = true := by
  have hlt_len : p < w.length := lt_of_lt_of_le hp2 (posFalse_le_length w r)
  cases hw : w[p]
  · exfalso
    have hlt_r := count_take_strictMono false w hlt_len hp2 hw
    rw [count_false_take_posFalse w r hr2] at hlt_r
    have hge_r : (w.take (posFalse w (r - 1))).count false + 1 ≤ (w.take p).count false :=
      count_take_strictMono false w (posFalse_lt_length w (r - 1) (by omega)) hp1
        (getElem_posFalse w (r - 1) (by omega))
    rw [count_false_take_posFalse w (r - 1) (by omega)] at hge_r
    omega
  · rfl

lemma count_true_take_eq_of_getElem_false {w : List Bool} {p : ℕ} (hp : p < w.length) (h : w[p] = false) :
    (w.take (p + 1)).count true = (w.take p).count true := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.count_append, h]
  simp

lemma posFalse_drop_eq_zero_of_posFalse (w : List Bool) (r : ℕ) (h : r ≤ w.count false) :
    posFalse (w.drop (posFalse w r)) 0 = 0 := by
  by_cases hlt : r < w.count false
  · have hd := List.drop_eq_getElem_cons (posFalse_lt_length w r hlt)
    rw [getElem_posFalse w r hlt] at hd
    rw [hd]; rfl
  · have hlen := posFalse_eq_length w r (by omega)
    rw [hlen, List.drop_length]; rfl

def IsSafeSpine (_U S : PlaneForest) (w : List Bool) (J w_idx : ℕ) : Prop :=
  ∀ p₁ p₂ p₃ : Fin w.length, p₁ < p₂ → p₂ < p₃ → p₃.val < J →
    w[p₁] = false → w[p₂] = true → w[p₃] = false →
    (w.take p₂.val).count true = w_idx →
    isProperAnc ((postPaths S)[(w.take p₃.val).count false]!)
                ((postPaths S)[(w.take p₁.val).count false]!) = false

instance instDecidableIsSafeSpine (U S : PlaneForest) (w : List Bool) (J w_idx : ℕ) :
    Decidable (IsSafeSpine U S w J w_idx) := by
  unfold IsSafeSpine; infer_instance

def safeSpineLen (U S : PlaneForest) (w : List Bool) (J : ℕ) : ℕ :=
  ((cutSpinePreIdxs 0 U ((w.take J).count true)).takeWhile
    (fun w_idx => decide (IsSafeSpine U S w J w_idx))).length

lemma safeSpineLen_le_cutSpineLen (U S : PlaneForest) (w : List Bool) (J : ℕ) :
    safeSpineLen U S w J ≤ cutSpineLen U ((w.take J).count true) := by
  unfold safeSpineLen cutSpineLen
  exact List.Sublist.length_le (List.takeWhile_sublist _)

lemma isSafeSpine_of_mem_take_safeSpineLen (U S : PlaneForest) (w : List Bool) (J w_idx : ℕ)
    (h : w_idx ∈ (cutSpinePreIdxs 0 U ((w.take J).count true)).take (safeSpineLen U S w J)) :
    IsSafeSpine U S w J w_idx := by
  have htw : ∀ (p : ℕ → Bool) (l : List ℕ),
      l.take (l.takeWhile p).length = l.takeWhile p := by
    intro p l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.takeWhile_cons]
      cases hpa : p a
      · simp
      · simp [ih]
  have htw_mem : ∀ (p : ℕ → Bool) (l : List ℕ) (x : ℕ), x ∈ l.takeWhile p → p x = true := by
    intro p l x
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.takeWhile_cons]
      cases hpa : p a
      · simp
      · simp only [↓reduceIte, List.mem_cons]
        rintro (rfl | hx)
        · exact hpa
        · exact ih hx
  unfold safeSpineLen at h
  rw [htw] at h
  exact of_decide_eq_true (htw_mem _ _ _ h)

lemma safeSpineLen_eq_cutSpineLen_of_prev_true {U S : PlaneForest} {w : List Bool} {J : ℕ}
    (hadm : Admissible U S w) (hJ1 : 1 ≤ J) (hJ2 : J ≤ w.length)
    (hprev : w[J - 1]'(by omega) = true) :
    safeSpineLen U S w J = cutSpineLen U ((w.take J).count true) := by
  have hall : ∀ w_idx ∈ cutSpinePreIdxs 0 U ((w.take J).count true),
      decide (IsSafeSpine U S w J w_idx) = true := by
    intro w_idx hw_idx
    rw [decide_eq_true_iff]
    intro p₁ p₂ p₃ h12 h23 hp3 hw1 hw2 hw3 hp2_cnt
    have hkU_le : (w.take J).count true ≤ U.size := by
      have := count_take_mono true w (p₁ := J) (p₂ := w.length) hJ2
      rw [List.take_length, hadm.1] at this; exact this
    have hprev_cnt : (w.take (J - 1)).count true = (w.take J).count true - 1 := by
      have h1 : w.take J = w.take (J - 1) ++ [w[J - 1]'(by omega)] := by
        have := List.take_add_one (l := w) (i := J - 1)
        rw [show J - 1 + 1 = J by omega, List.getElem?_eq_getElem (by omega), Option.toList_some] at this
        exact this
      rw [h1, List.count_append, hprev]; simp
    rcases cutSpinePreIdxs_eq_or_anc_last U ((w.take J).count true) w_idx hkU_le hw_idx with heq | hanc
    · exfalso
      have hp2_lt : p₂.val < J - 1 := by
        have : p₃.val ≤ J - 1 := by omega
        omega
      have hlt := count_take_strictMono true w p₂.isLt hp2_lt hw2
      omega
    · cases hc : isProperAnc ((postPaths S)[(w.take p₃.val).count false]!)
          ((postPaths S)[(w.take p₁.val).count false]!)
      · rfl
      · exfalso
        have hp3_lt : p₃.val < J - 1 := by
          by_contra hge
          have heq3 : p₃.val = J - 1 := by omega
          have h1 : w[p₃.val]'p₃.isLt = w[J - 1]'(by omega) := by simp only [heq3]
          change w[p₃.val]'p₃.isLt = false at hw3
          rw [hw3, hprev] at h1; cases h1
        let p₄ : Fin w.length := ⟨J - 1, by omega⟩
        have h34 : p₃ < p₄ := by simp [p₄, Fin.lt_def]; omega
        have hw4 : w[p₄] = true := hprev
        rw [← hp2_cnt, ← hprev_cnt] at hanc
        exact hadm.2.2 p₁ p₂ p₃ p₄ h12 h23 h34 hw1 hw2 hw3 hw4 ⟨hc, hanc⟩
  have htw_all : ∀ (p : ℕ → Bool) (l : List ℕ), (∀ x ∈ l, p x = true) → l.takeWhile p = l := by
    intro p l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      simp only [List.takeWhile_cons, h a (by simp), ↓reduceIte, ih (fun x hx => h x (by simp [hx]))]
  unfold safeSpineLen cutSpineLen
  rw [htw_all _ _ hall]

lemma safeSpineLen_eq_at_leaf_sib {U S : PlaneForest} {w : List Bool} {kS I0 : ℕ}
    (hadm : Admissible U S w) (hk1 : 1 ≤ kS) (hk2 : kS ≤ S.size)
    (hI0 : I0 = posFalse w (kS - 1))
    (hsib : ∀ j < S.size, isProperAnc ((postPaths S)[kS - 1]!) ((postPaths S)[j]!) = false) :
    safeSpineLen U S w I0 = safeSpineLen U S w (I0 + 1) := by
  have hI0_lt : I0 < w.length := by rw [hI0]; exact posFalse_lt_length w (kS - 1) (by rw [hadm.2.1]; omega)
  have hwI0 : w[I0]'hI0_lt = false := by subst hI0; exact getElem_posFalse w (kS - 1) (by rw [hadm.2.1]; omega)
  have hcnt_eq : (w.take (I0 + 1)).count true = (w.take I0).count true :=
    count_true_take_eq_of_getElem_false hI0_lt hwI0
  have hpred : ∀ w_idx, decide (IsSafeSpine U S w I0 w_idx) = decide (IsSafeSpine U S w (I0 + 1) w_idx) := by
    intro w_idx
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · intro h p₁ p₂ p₃ h12 h23 hp3 hw1 hw2 hw3 hp2c
      by_cases hlt : p₃.val < I0
      · exact h p₁ p₂ p₃ h12 h23 hlt hw1 hw2 hw3 hp2c
      · have heq : p₃.val = I0 := by omega
        have hf3 : (w.take p₃.val).count false = kS - 1 := by
          rw [heq, hI0]; exact count_false_take_posFalse w (kS - 1) (by rw [hadm.2.1]; omega)
        have hf1 : (w.take p₁.val).count false < S.size := by
          have h2 : (w.take p₁.val).count false + 1 ≤ w.count false := by
            simpa [List.take_length] using count_take_strictMono false w p₁.isLt p₁.isLt hw1
          rw [hadm.2.1] at h2; omega
        rw [hf3]
        exact hsib _ hf1
    · intro h p₁ p₂ p₃ h12 h23 hp3 hw1 hw2 hw3 hp2c
      exact h p₁ p₂ p₃ h12 h23 (by omega) hw1 hw2 hw3 hp2c
  unfold safeSpineLen
  rw [hcnt_eq]
  have hfun : (fun w_idx => decide (IsSafeSpine U S w I0 w_idx)) =
      (fun w_idx => decide (IsSafeSpine U S w (I0 + 1) w_idx)) := funext hpred
  rw [hfun]


private lemma count_take_lt_of_eq {b : Bool} {w : List Bool} (p : Fin w.length) (hb : w[p] = b) :
    (w.take p.val).count b < w.count b := by
  have h := count_take_strictMono b w p.isLt p.isLt hb
  rw [List.take_length] at h; omega

private lemma mem_take_of_le {l : List ℕ} {a b : ℕ} (h : a ≤ b) {x : ℕ} (hx : x ∈ l.take a) :
    x ∈ l.take b := by
  induction l generalizing a b with
  | nil => simp at hx
  | cons y ys ih =>
    cases a with
    | zero => simp at hx
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · left; rfl
        · right; exact ih (by omega) hx'

lemma exists_true_at_rank {w : List Bool} {J k : ℕ}
    (hJ : J ≤ w.length) (hJt : (w.take J).count true = k) (hk : k < w.count true) :
    ∃ q : Fin w.length, J ≤ q.val ∧ w[q] = true ∧ (w.take q.val).count true = k := by
  have hdrop_pos : 0 < (w.drop J).count true := by
    have := count_take_add_drop true w J; omega
  have hmem : true ∈ w.drop J := List.count_pos_iff.mp hdrop_pos
  have hex_first : ∀ (l : List Bool), true ∈ l →
      ∃ d : ℕ, d < l.length ∧ l[d]? = some true ∧ (l.take d).count true = 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons b bs ih =>
      intro h
      cases b
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · rcases ih h with ⟨d, hd, hget, hcnt⟩
          exact ⟨d + 1, by simp; omega, by simpa using hget, by simp [hcnt]⟩
      · exact ⟨0, by simp, rfl, rfl⟩
  rcases hex_first (w.drop J) hmem with ⟨d, hd, hget, hcnt⟩
  have hq_lt : J + d < w.length := by simp at hd; omega
  refine ⟨⟨J + d, hq_lt⟩, by dsimp; omega, ?_, ?_⟩
  · have h1 : (w.drop J)[d]? = w[J + d]? := List.getElem?_drop
    rw [h1, List.getElem?_eq_getElem hq_lt, Option.some.injEq] at hget
    exact hget
  · have htake : w.take (J + d) = w.take J ++ (w.drop J).take d := by
      rw [← List.take_append_drop J (w.take (J + d))]
      simp [List.take_take, List.drop_take]
    rw [htake, List.count_append, hJt, hcnt, Nat.add_zero]

def spliceFT (w : List Bool) (J M : ℕ) : List Bool :=
  w.take J ++ [false] ++ List.replicate M true ++ w.drop J

lemma spliceFT_length {w : List Bool} {J M : ℕ} (hJ : J ≤ w.length) :
    (spliceFT w J M).length = w.length + 1 + M := by
  unfold spliceFT
  simp [List.length_take_of_le hJ]; omega

lemma spliceFT_count_true (w : List Bool) (J M : ℕ) :
    (spliceFT w J M).count true = w.count true + M := by
  unfold spliceFT
  have h := count_take_add_drop true w J
  simp only [List.count_append, List.count_singleton, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
    List.count_replicate, beq_self_eq_true]
  omega

lemma spliceFT_count_false (w : List Bool) (J M : ℕ) :
    (spliceFT w J M).count false = w.count false + 1 := by
  unfold spliceFT
  have h := count_take_add_drop false w J
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
    List.count_replicate, beq_iff_eq, Bool.true_eq_false]
  omega

lemma spliceFT_getElem_lt {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length) (hp : p < J) :
    (spliceFT w J M)[p]'(by rw [spliceFT_length hJ]; omega) = w[p]'(by omega) := by
  unfold spliceFT
  have h1 : p < (w.take J).length := by rw [List.length_take_of_le hJ]; exact hp
  simp only [List.append_assoc, List.getElem_append_left h1, List.getElem_take]

lemma spliceFT_getElem_eq {w : List Bool} {J M : ℕ} (hJ : J ≤ w.length) :
    (spliceFT w J M)[J]'(by rw [spliceFT_length hJ]; omega) = false := by
  unfold spliceFT
  have hlen : (w.take J).length = J := List.length_take_of_le hJ
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

lemma spliceFT_getElem_mid {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length)
    (hp1 : J < p) (hp2 : p < J + 1 + M) :
    (spliceFT w J M)[p]'(by rw [spliceFT_length hJ]; omega) = true := by
  unfold spliceFT
  have hlen : (w.take J).length = J := List.length_take_of_le hJ
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega),
      List.getElem_append_left (by simp; omega)]
  simp

lemma spliceFT_getElem_ge {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length)
    (hp1 : J + 1 + M ≤ p) (hp2 : p < w.length + 1 + M) :
    (spliceFT w J M)[p]'(by rw [spliceFT_length hJ]; exact hp2) = w[p - (1 + M)]'(by omega) := by
  have hlen1 : (w.take J ++ [false] ++ List.replicate M true).length = J + 1 + M := by
    simp [List.length_take_of_le hJ]; omega
  change (w.take J ++ [false] ++ List.replicate M true ++ w.drop J)[p]'(by rw [List.length_append, hlen1, List.length_drop]; omega) = _
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

lemma spliceFT_take_lt {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length) (hp : p ≤ J) :
    (spliceFT w J M).take p = w.take p := by
  unfold spliceFT
  have hlen : (w.take J).length = J := List.length_take_of_le hJ
  rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_take, Nat.min_eq_left hp]

lemma spliceFT_take_mid {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length)
    (hp1 : J + 1 ≤ p) (hp2 : p ≤ J + 1 + M) :
    (spliceFT w J M).take p = w.take J ++ [false] ++ List.replicate (p - (J + 1)) true := by
  unfold spliceFT
  have hlen1 : (w.take J ++ [false]).length = J + 1 := by simp [List.length_take_of_le hJ]
  have hlen2 : (w.take J ++ [false] ++ List.replicate M true).length = J + 1 + M := by
    simp [List.length_take_of_le hJ]; omega
  rw [List.take_append_of_le_length (by omega), List.take_append,
      List.take_of_length_le (by omega), List.take_replicate, Nat.min_eq_left (by omega)]
  simp [hlen1]

lemma spliceFT_take_ge {w : List Bool} {J M p : ℕ} (hJ : J ≤ w.length) (hp : J + 1 + M ≤ p) :
    (spliceFT w J M).take p = w.take J ++ [false] ++ List.replicate M true ++ (w.drop J).take (p - (J + 1 + M)) := by
  unfold spliceFT
  have hlen : (w.take J ++ [false] ++ List.replicate M true).length = J + 1 + M := by
    simp [List.length_take_of_le hJ]; omega
  rw [List.take_append, List.take_of_length_le (by omega), hlen]

lemma count_append_take_drop (b : Bool) (w : List Bool) {J q : ℕ} (hq : J ≤ q) :
    (w.take J).count b + ((w.drop J).take (q - J)).count b = (w.take q).count b := by
  rw [← List.count_append]
  have h : w.take J ++ (w.drop J).take (q - J) = w.take q := by
    rw [← List.take_append_drop J (w.take q)]
    simp [List.take_take, Nat.min_eq_left hq, List.drop_take]
  rw [h]

lemma admissible_spliceFT {S Sp U Up : PlaneForest} {kS kU M s J : ℕ} {w : List Bool}
    (hS : PostLeafEmbed S Sp kS) (hU : PreCutEmbed U Up kU M s)
    (hadm : Admissible U S w) (hJ : J ≤ w.length)
    (hJf : (w.take J).count false = kS) (hJt : (w.take J).count true = kU)
    (hs_safe : s ≤ safeSpineLen U S w J)
    (hAfter : ∀ (p₂ p₃ : Fin w.length), J ≤ p₂.val → p₂ < p₃ →
      w[p₂] = true → w[p₃] = false →
      isProperAnc ((postPaths Sp)[skipIdx kS ((w.take p₃.val).count false)]!) ((postPaths Sp)[kS]!) = true →
      ∃ q₁ : Fin w.length, q₁ < p₂ ∧ w[q₁] = false ∧
        isProperAnc ((postPaths S)[(w.take p₃.val).count false]!) ((postPaths S)[(w.take q₁.val).count false]!) = true) :
    Admissible Up Sp (spliceFT w J M) := by
  refine ⟨by rw [spliceFT_count_true, hadm.1, hU.hsize],
          by rw [spliceFT_count_false, hadm.2.1, hS.hsize], ?_⟩
  intro p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancS, hancU⟩
  have hlen_sp : (spliceFT w J M).length = w.length + 1 + M := spliceFT_length hJ
  have h_not_f_mid : ∀ p : Fin (spliceFT w J M).length, (spliceFT w J M)[p] = false →
      p.val < J ∨ p.val = J ∨ J + 1 + M ≤ p.val := by
    intro p hp
    by_cases h1 : p.val < J
    · left; exact h1
    · by_cases h2 : p.val = J
      · right; left; exact h2
      · by_cases h3 : p.val < J + 1 + M
        · exfalso
          have htr := spliceFT_getElem_mid (M := M) hJ (p := p.val) (by omega) h3
          have : (spliceFT w J M)[p] = true := htr
          rw [hp] at this; cases this
        · right; right; omega
  have h_not_t_J : ∀ p : Fin (spliceFT w J M).length, (spliceFT w J M)[p] = true → p.val ≠ J := by
    intro p hp heq
    have hfl := spliceFT_getElem_eq (M := M) hJ
    have : (spliceFT w J M)[p.val]'p.isLt = false := by simpa [heq] using hfl
    change (spliceFT w J M)[p.val]'p.isLt = true at hp
    rw [hp] at this; cases this
  have hf_lt : ∀ p : Fin (spliceFT w J M).length, p.val < J →
      (spliceFT w J M)[p] = false →
      ((spliceFT w J M).take p.val).count false = skipIdx kS ((w.take p.val).count false) ∧
      (w.take p.val).count false < S.size := by
    intro p hlt hf
    rw [spliceFT_take_lt hJ (le_of_lt hlt)]
    have hwp : w[p.val]'(by omega) = false := by
      have := spliceFT_getElem_lt (M := M) hJ hlt
      exact this.symm.trans hf
    have hlt_kS : (w.take p.val).count false < kS := by
      have := count_take_strictMono false w (by omega) hlt hwp; omega
    have hlt_S : (w.take p.val).count false < S.size := by
      have := hS.hk; omega
    exact ⟨by unfold skipIdx; simp [hlt_kS], hlt_S⟩
  have hf_ge : ∀ p : Fin (spliceFT w J M).length, J + 1 + M ≤ p.val →
      (spliceFT w J M)[p] = false →
      ((spliceFT w J M).take p.val).count false = skipIdx kS ((w.take (p.val - (1 + M))).count false) ∧
      (w.take (p.val - (1 + M))).count false < S.size := by
    intro p hge hf
    rw [spliceFT_take_ge hJ hge]
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
      List.count_replicate, beq_iff_eq, Bool.true_eq_false]
    have hsub_eq : p.val - (J + 1 + M) = (p.val - (1 + M)) - J := by omega
    rw [hsub_eq]
    have hsum := count_append_take_drop false w (J := J) (q := p.val - (1 + M)) (by omega)
    have hge_kS : kS ≤ (w.take (p.val - (1 + M))).count false := by omega
    have hwp : w[p.val - (1 + M)]'(by omega) = false := by
      have := spliceFT_getElem_ge (M := M) hJ hge (by omega)
      exact this.symm.trans hf
    have hlt_S : (w.take (p.val - (1 + M))).count false < S.size := by
      have := count_take_lt_of_eq ⟨p.val - (1 + M), by omega⟩ hwp
      rw [hadm.2.1] at this; exact this
    refine ⟨?_, hlt_S⟩
    unfold skipIdx; simp only [show ¬ (w.take (p.val - (1 + M))).count false < kS by omega, ↓reduceIte]
    omega
  have ht_lt : ∀ p : Fin (spliceFT w J M).length, p.val < J →
      (spliceFT w J M)[p] = true →
      ((spliceFT w J M).take p.val).count true = shiftIdx kU M ((w.take p.val).count true) ∧
      (w.take p.val).count true < U.size := by
    intro p hlt ht
    rw [spliceFT_take_lt hJ (le_of_lt hlt)]
    have hwp : w[p.val]'(by omega) = true := by
      have := spliceFT_getElem_lt (M := M) hJ hlt
      exact this.symm.trans ht
    have hlt_kU : (w.take p.val).count true < kU := by
      have := count_take_strictMono true w (by omega) hlt hwp; omega
    have hlt_U : (w.take p.val).count true < U.size := by have := hU.hk; omega
    exact ⟨by unfold shiftIdx; simp [hlt_kU], hlt_U⟩
  have ht_ge : ∀ p : Fin (spliceFT w J M).length, J + 1 + M ≤ p.val →
      (spliceFT w J M)[p] = true →
      ((spliceFT w J M).take p.val).count true = shiftIdx kU M ((w.take (p.val - (1 + M))).count true) ∧
      (w.take (p.val - (1 + M))).count true < U.size := by
    intro p hge ht
    rw [spliceFT_take_ge hJ hge]
    simp only [List.count_append, List.count_singleton, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
      List.count_replicate, beq_self_eq_true]
    have hsub_eq : p.val - (J + 1 + M) = (p.val - (1 + M)) - J := by omega
    rw [hsub_eq]
    have hsum := count_append_take_drop true w (J := J) (q := p.val - (1 + M)) (by omega)
    have hge_kU : kU ≤ (w.take (p.val - (1 + M))).count true := by omega
    have hwp : w[p.val - (1 + M)]'(by omega) = true := by
      have := spliceFT_getElem_ge (M := M) hJ hge (by omega)
      exact this.symm.trans ht
    have hlt_U : (w.take (p.val - (1 + M))).count true < U.size := by
      have := count_take_lt_of_eq ⟨p.val - (1 + M), by omega⟩ hwp
      rw [hadm.1] at this; exact this
    refine ⟨?_, hlt_U⟩
    unfold shiftIdx; simp only [show ¬ (w.take (p.val - (1 + M))).count true < kU by omega, ↓reduceIte]
    omega
  rcases h_not_f_mid p₃ hp3 with hp3_lt | hp3_eq | hp3_ge
  ·
    have hp1_lt : p₁.val < J := by omega
    have hp2_lt : p₂.val < J := by omega
    rcases hf_lt p₁ hp1_lt hp1 with ⟨hcf1, hltS1⟩
    rcases hf_lt p₃ hp3_lt hp3 with ⟨hcf3, hltS3⟩
    rcases ht_lt p₂ hp2_lt hp2 with ⟨hct2, hltU2⟩
    rw [hcf1, hcf3, hS.anc_iff _ _ hltS3 hltS1] at hancS
    have hp4_neJ : p₄.val ≠ J := h_not_t_J p₄ hp4
    by_cases hp4_lt : p₄.val < J
    · rcases ht_lt p₄ hp4_lt hp4 with ⟨hct4, hltU4⟩
      rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
      exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩ ⟨p₄.val, by omega⟩
        h12 h23 h34
        ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
        ((spliceFT_getElem_lt hJ hp2_lt).symm.trans hp2)
        ((spliceFT_getElem_lt hJ hp3_lt).symm.trans hp3)
        ((spliceFT_getElem_lt hJ hp4_lt).symm.trans hp4)
        ⟨hancS, hancU⟩
    · by_cases hp4_mid : p₄.val < J + 1 + M
      ·
        have hct4 : ((spliceFT w J M).take p₄.val).count true = kU + (p₄.val - (J + 1)) := by
          rw [spliceFT_take_mid hJ (by omega) (by omega)]
          simp [hJt]
        rw [hct2, hct4] at hancU
        rcases hU.old_anc_new _ (p₄.val - (J + 1)) hltU2 (by omega) hancU with ⟨_, ⟨hkU_lt, hanc_e⟩ | hmem_sp⟩
        · rcases exists_true_at_rank hJ hJt (by rw [hadm.1]; exact hkU_lt) with ⟨q₄, hq4_ge, hq4_t, hq4_cnt⟩
          rw [← hq4_cnt] at hanc_e
          exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩ q₄
            h12 h23 (by simp [Fin.lt_def]; omega)
            ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
            ((spliceFT_getElem_lt hJ hp2_lt).symm.trans hp2)
            ((spliceFT_getElem_lt hJ hp3_lt).symm.trans hp3)
            hq4_t ⟨hancS, hanc_e⟩
        · have hsub_take : (cutSpinePreIdxs 0 U kU).take s ⊆ (cutSpinePreIdxs 0 U ((w.take J).count true)).take (safeSpineLen U S w J) := by
            rw [hJt]
            intro x hx
            exact mem_take_of_le hs_safe hx
          have hsafe := isSafeSpine_of_mem_take_safeSpineLen U S w J _ (hsub_take hmem_sp)
          have hfalse := hsafe ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩
            h12 h23 hp3_lt
            ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
            ((spliceFT_getElem_lt hJ hp2_lt).symm.trans hp2)
            ((spliceFT_getElem_lt hJ hp3_lt).symm.trans hp3) rfl
          rw [hfalse] at hancS; cases hancS
      ·
        rcases ht_ge p₄ (by omega) hp4 with ⟨hct4, hltU4⟩
        rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
        exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩ ⟨p₄.val - (1 + M), by omega⟩
          h12 h23 (by simp [Fin.lt_def]; omega)
          ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
          ((spliceFT_getElem_lt hJ hp2_lt).symm.trans hp2)
          ((spliceFT_getElem_lt hJ hp3_lt).symm.trans hp3)
          ((spliceFT_getElem_ge hJ (by omega) (by omega)).symm.trans hp4)
          ⟨hancS, hancU⟩
  ·
    have hcf3 : ((spliceFT w J M).take p₃.val).count false = kS := by
      rw [hp3_eq, spliceFT_take_lt hJ (le_refl _), hJf]
    have hcf1_lt : ((spliceFT w J M).take p₁.val).count false < Sp.size := by
      have := count_take_lt_of_eq p₁ hp1
      rw [spliceFT_count_false, hadm.2.1, ← hS.hsize] at this; exact this
    rw [hcf3, hS.leaf_no_desc _ hcf1_lt] at hancS; cases hancS
  ·
    have hp4_ge : J + 1 + M ≤ p₄.val := by omega
    rcases hf_ge p₃ hp3_ge hp3 with ⟨hcf3, hltS3⟩
    rcases ht_ge p₄ hp4_ge hp4 with ⟨hct4, hltU4⟩
    have hp2_neJ : p₂.val ≠ J := h_not_t_J p₂ hp2
    by_cases hp2_mid : J < p₂.val ∧ p₂.val < J + 1 + M
    · have hct2 : ((spliceFT w J M).take p₂.val).count true = kU + (p₂.val - (J + 1)) := by
        rw [spliceFT_take_mid hJ (by omega) (by omega)]
        simp [hJt]
      rw [hct2, hct4, hU.new_no_old_desc (p₂.val - (J + 1)) _ (by omega) hltU4] at hancU
      cases hancU
    ·
      rcases h_not_f_mid p₁ hp1 with hp1_lt | hp1_eq | hp1_ge
      ·
        rcases hf_lt p₁ hp1_lt hp1 with ⟨hcf1, hltS1⟩
        rw [hcf1, hcf3, hS.anc_iff _ _ hltS3 hltS1] at hancS
        by_cases hp2_lt : p₂.val < J
        · rcases ht_lt p₂ hp2_lt hp2 with ⟨hct2, hltU2⟩
          rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
          exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val - (1 + M), by omega⟩ ⟨p₄.val - (1 + M), by omega⟩
            h12 (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
            ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
            ((spliceFT_getElem_lt hJ hp2_lt).symm.trans hp2)
            ((spliceFT_getElem_ge hJ hp3_ge (by omega)).symm.trans hp3)
            ((spliceFT_getElem_ge hJ hp4_ge (by omega)).symm.trans hp4)
            ⟨hancS, hancU⟩
        · have hp2_ge : J + 1 + M ≤ p₂.val := by omega
          rcases ht_ge p₂ hp2_ge hp2 with ⟨hct2, hltU2⟩
          rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
          exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val - (1 + M), by omega⟩ ⟨p₃.val - (1 + M), by omega⟩ ⟨p₄.val - (1 + M), by omega⟩
            (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
            ((spliceFT_getElem_lt hJ hp1_lt).symm.trans hp1)
            ((spliceFT_getElem_ge hJ hp2_ge (by omega)).symm.trans hp2)
            ((spliceFT_getElem_ge hJ hp3_ge (by omega)).symm.trans hp3)
            ((spliceFT_getElem_ge hJ hp4_ge (by omega)).symm.trans hp4)
            ⟨hancS, hancU⟩
      ·
        have hp2_ge : J + 1 + M ≤ p₂.val := by omega
        rcases ht_ge p₂ hp2_ge hp2 with ⟨hct2, hltU2⟩
        rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
        have hcf1 : ((spliceFT w J M).take p₁.val).count false = kS := by
          rw [hp1_eq, spliceFT_take_lt hJ (le_refl _), hJf]
        rw [hcf1, hcf3] at hancS
        rcases hAfter ⟨p₂.val - (1 + M), by omega⟩ ⟨p₃.val - (1 + M), by omega⟩ (by dsimp; omega)
          (by simp [Fin.lt_def]; omega)
          ((spliceFT_getElem_ge hJ hp2_ge (by omega)).symm.trans hp2)
          ((spliceFT_getElem_ge hJ hp3_ge (by omega)).symm.trans hp3) hancS with ⟨q₁, hq1_lt, hq1_f, hq1_anc⟩
        exact hadm.2.2 q₁ ⟨p₂.val - (1 + M), by omega⟩ ⟨p₃.val - (1 + M), by omega⟩ ⟨p₄.val - (1 + M), by omega⟩
          hq1_lt (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
          hq1_f
          ((spliceFT_getElem_ge hJ hp2_ge (by omega)).symm.trans hp2)
          ((spliceFT_getElem_ge hJ hp3_ge (by omega)).symm.trans hp3)
          ((spliceFT_getElem_ge hJ hp4_ge (by omega)).symm.trans hp4)
          ⟨hq1_anc, hancU⟩
      ·
        have hp2_ge : J + 1 + M ≤ p₂.val := by omega
        rcases hf_ge p₁ hp1_ge hp1 with ⟨hcf1, hltS1⟩
        rcases ht_ge p₂ hp2_ge hp2 with ⟨hct2, hltU2⟩
        rw [hcf1, hcf3, hS.anc_iff _ _ hltS3 hltS1] at hancS
        rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
        exact hadm.2.2 ⟨p₁.val - (1 + M), by omega⟩ ⟨p₂.val - (1 + M), by omega⟩
          ⟨p₃.val - (1 + M), by omega⟩ ⟨p₄.val - (1 + M), by omega⟩
          (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
          ((spliceFT_getElem_ge hJ hp1_ge (by omega)).symm.trans hp1)
          ((spliceFT_getElem_ge hJ hp2_ge (by omega)).symm.trans hp2)
          ((spliceFT_getElem_ge hJ hp3_ge (by omega)).symm.trans hp3)
          ((spliceFT_getElem_ge hJ hp4_ge (by omega)).symm.trans hp4)
          ⟨hancS, hancU⟩

def spliceT (w : List Bool) (J : ℕ) : List Bool :=
  w.take J ++ [true] ++ w.drop J

lemma spliceT_length {w : List Bool} {J : ℕ} (hJ : J ≤ w.length) :
    (spliceT w J).length = w.length + 1 := by
  unfold spliceT; simp [List.length_take_of_le hJ]; omega

lemma spliceT_count_true (w : List Bool) (J : ℕ) :
    (spliceT w J).count true = w.count true + 1 := by
  unfold spliceT; have h := count_take_add_drop true w J; simp; omega

lemma spliceT_count_false (w : List Bool) (J : ℕ) :
    (spliceT w J).count false = w.count false := by
  unfold spliceT; have h := count_take_add_drop false w J; simp; omega

lemma spliceT_getElem_lt {w : List Bool} {J p : ℕ} (hJ : J ≤ w.length) (hp : p < J) :
    (spliceT w J)[p]'(by rw [spliceT_length hJ]; omega) = w[p]'(by omega) := by
  unfold spliceT
  have h1 : p < (w.take J).length := by rw [List.length_take_of_le hJ]; exact hp
  simp only [List.append_assoc, List.getElem_append_left h1, List.getElem_take]

lemma spliceT_getElem_eq {w : List Bool} {J : ℕ} (hJ : J ≤ w.length) :
    (spliceT w J)[J]'(by rw [spliceT_length hJ]; omega) = true := by
  unfold spliceT
  have hlen : (w.take J).length = J := List.length_take_of_le hJ
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

lemma spliceT_getElem_gt {w : List Bool} {J p : ℕ} (hJ : J ≤ w.length)
    (hp1 : J < p) (hp2 : p < w.length + 1) :
    (spliceT w J)[p]'(by rw [spliceT_length hJ]; exact hp2) = w[p - 1]'(by omega) := by
  have hlen : (w.take J ++ [true]).length = J + 1 := by simp [List.length_take_of_le hJ]
  change (w.take J ++ [true] ++ w.drop J)[p]'(by rw [List.length_append, hlen, List.length_drop]; omega) = _
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

lemma spliceT_take_le {w : List Bool} {J p : ℕ} (hJ : J ≤ w.length) (hp : p ≤ J) :
    (spliceT w J).take p = w.take p := by
  unfold spliceT
  have hlen : (w.take J).length = J := List.length_take_of_le hJ
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hp]

lemma spliceT_take_gt {w : List Bool} {J p : ℕ} (hJ : J ≤ w.length) (hp : J < p) :
    (spliceT w J).take p = w.take J ++ [true] ++ (w.drop J).take (p - (J + 1)) := by
  unfold spliceT
  have hlen : (w.take J ++ [true]).length = J + 1 := by simp [List.length_take_of_le hJ]
  rw [List.take_append, List.take_of_length_le (by omega), hlen]

lemma admissible_spliceT {S U Up : PlaneForest} {kU s J : ℕ} {w : List Bool}
    (hU : PreCutEmbed U Up kU 1 s) (hadm : Admissible U S w)
    (hJ : J ≤ w.length) (hJt : (w.take J).count true = kU)
    (hs_safe : s ≤ safeSpineLen U S w J) :
    Admissible Up S (spliceT w J) := by
  refine ⟨by rw [spliceT_count_true, hadm.1, hU.hsize],
          by rw [spliceT_count_false, hadm.2.1], ?_⟩
  intro p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancS, hancU⟩
  have hlen_sp : (spliceT w J).length = w.length + 1 := spliceT_length hJ
  have h_not_f_J : ∀ p : Fin (spliceT w J).length, (spliceT w J)[p] = false → p.val ≠ J := by
    intro p hp heq
    have htr := spliceT_getElem_eq hJ
    have : (spliceT w J)[p.val]'p.isLt = true := by simpa [heq] using htr
    change (spliceT w J)[p.val]'p.isLt = false at hp
    rw [hp] at this; cases this
  have hf_lt : ∀ p : Fin (spliceT w J).length, p.val < J →
      ((spliceT w J).take p.val).count false = (w.take p.val).count false := by
    intro p hlt; rw [spliceT_take_le hJ (le_of_lt hlt)]
  have hf_gt : ∀ p : Fin (spliceT w J).length, J < p.val →
      ((spliceT w J).take p.val).count false = (w.take (p.val - 1)).count false := by
    intro p hgt
    rw [spliceT_take_gt hJ hgt]
    simp only [List.count_append, List.count_singleton, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
    have hsub : p.val - (J + 1) = (p.val - 1) - J := by omega
    rw [hsub, count_append_take_drop false w (J := J) (q := p.val - 1) (by omega)]
  have ht_lt : ∀ p : Fin (spliceT w J).length, p.val < J → (spliceT w J)[p] = true →
      ((spliceT w J).take p.val).count true = shiftIdx kU 1 ((w.take p.val).count true) ∧
      (w.take p.val).count true < U.size := by
    intro p hlt ht
    rw [spliceT_take_le hJ (le_of_lt hlt)]
    have hwp : w[p.val]'(by omega) = true := (spliceT_getElem_lt hJ hlt).symm.trans ht
    have hlt_kU : (w.take p.val).count true < kU := by
      have := count_take_strictMono true w (by omega) hlt hwp; omega
    exact ⟨by unfold shiftIdx; simp [hlt_kU], by have := hU.hk; omega⟩
  have ht_gt : ∀ p : Fin (spliceT w J).length, J < p.val → (spliceT w J)[p] = true →
      ((spliceT w J).take p.val).count true = shiftIdx kU 1 ((w.take (p.val - 1)).count true) ∧
      (w.take (p.val - 1)).count true < U.size := by
    intro p hgt ht
    rw [spliceT_take_gt hJ hgt]
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
    have hsub : p.val - (J + 1) = (p.val - 1) - J := by omega
    rw [hsub]
    have hsum := count_append_take_drop true w (J := J) (q := p.val - 1) (by omega)
    have hge_kU : kU ≤ (w.take (p.val - 1)).count true := by omega
    have hwp : w[p.val - 1]'(by omega) = true := (spliceT_getElem_gt hJ hgt (by omega)).symm.trans ht
    have hlt_U : (w.take (p.val - 1)).count true < U.size := by
      have := count_take_lt_of_eq ⟨p.val - 1, by omega⟩ hwp; rw [hadm.1] at this; exact this
    refine ⟨?_, hlt_U⟩
    unfold shiftIdx; simp only [show ¬ (w.take (p.val - 1)).count true < kU by omega, ↓reduceIte]; omega
  by_cases hp2_eq : p₂.val = J
  · have hp4_gt : J < p₄.val := by omega
    rcases ht_gt p₄ hp4_gt hp4 with ⟨hct4, hltU4⟩
    have hct2 : ((spliceT w J).take p₂.val).count true = kU + 0 := by
      rw [hp2_eq, spliceT_take_le hJ (le_refl _), hJt, Nat.add_zero]
    rw [hct2, hct4, hU.new_no_old_desc 0 _ (by omega) hltU4] at hancU; cases hancU
  · by_cases hp4_eq : p₄.val = J
    · have hp1_lt : p₁.val < J := by omega
      have hp2_lt : p₂.val < J := by omega
      have hp3_lt : p₃.val < J := by omega
      rw [hf_lt p₁ hp1_lt, hf_lt p₃ hp3_lt] at hancS
      rcases ht_lt p₂ hp2_lt hp2 with ⟨hct2, hltU2⟩
      have hct4 : ((spliceT w J).take p₄.val).count true = kU + 0 := by
        rw [hp4_eq, spliceT_take_le hJ (le_refl _), hJt, Nat.add_zero]
      rw [hct2, hct4] at hancU
      rcases hU.old_anc_new _ 0 hltU2 (by omega) hancU with ⟨_, ⟨hkU_lt, hanc_e⟩ | hmem_sp⟩
      · rcases exists_true_at_rank hJ hJt (by rw [hadm.1]; exact hkU_lt) with ⟨q₄, hq4_ge, hq4_t, hq4_cnt⟩
        rw [← hq4_cnt] at hanc_e
        exact hadm.2.2 ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩ q₄
          h12 h23 (by simp [Fin.lt_def]; omega)
          ((spliceT_getElem_lt hJ hp1_lt).symm.trans hp1)
          ((spliceT_getElem_lt hJ hp2_lt).symm.trans hp2)
          ((spliceT_getElem_lt hJ hp3_lt).symm.trans hp3) hq4_t ⟨hancS, hanc_e⟩
      · have hsub_take : (cutSpinePreIdxs 0 U kU).take s ⊆ (cutSpinePreIdxs 0 U ((w.take J).count true)).take (safeSpineLen U S w J) := by
          rw [hJt]; intro x hx; exact mem_take_of_le hs_safe hx
        have hsafe := isSafeSpine_of_mem_take_safeSpineLen U S w J _ (hsub_take hmem_sp)
        have hfalse := hsafe ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ ⟨p₃.val, by omega⟩
          h12 h23 hp3_lt
          ((spliceT_getElem_lt hJ hp1_lt).symm.trans hp1)
          ((spliceT_getElem_lt hJ hp2_lt).symm.trans hp2)
          ((spliceT_getElem_lt hJ hp3_lt).symm.trans hp3) rfl
        rw [hfalse] at hancS; cases hancS
    ·
      have hne1 : p₁.val ≠ J := h_not_f_J p₁ hp1
      have hne3 : p₃.val ≠ J := h_not_f_J p₃ hp3
      let oldIdx : Fin (spliceT w J).length → Fin w.length := fun p =>
        ⟨if p.val < J then p.val else p.val - 1, by split_ifs <;> omega⟩
      have hold_lt : ∀ a b : Fin (spliceT w J).length, a < b → a.val ≠ J → b.val ≠ J → oldIdx a < oldIdx b := by
        intro a b hab ha hb; simp only [oldIdx, Fin.lt_def]; split_ifs <;> omega
      have hold_get : ∀ p : Fin (spliceT w J).length, p.val ≠ J → w[oldIdx p] = (spliceT w J)[p] := by
        intro p hne
        simp only [oldIdx]
        split_ifs with hlt
        · exact (spliceT_getElem_lt hJ hlt).symm
        · exact (spliceT_getElem_gt hJ (by omega) (by omega)).symm
      have hold_f : ∀ p : Fin (spliceT w J).length, p.val ≠ J →
          ((spliceT w J).take p.val).count false = (w.take (oldIdx p).val).count false := by
        intro p hne; simp only [oldIdx]; split_ifs with hlt
        · exact hf_lt p hlt
        · exact hf_gt p (by omega)
      have hold_t : ∀ p : Fin (spliceT w J).length, p.val ≠ J → (spliceT w J)[p] = true →
          ((spliceT w J).take p.val).count true = shiftIdx kU 1 ((w.take (oldIdx p).val).count true) ∧
          (w.take (oldIdx p).val).count true < U.size := by
        intro p hne ht; simp only [oldIdx]; split_ifs with hlt
        · exact ht_lt p hlt ht
        · exact ht_gt p (by omega) ht
      rw [hold_f p₁ hne1, hold_f p₃ hne3] at hancS
      rcases hold_t p₂ hp2_eq hp2 with ⟨hct2, hltU2⟩
      rcases hold_t p₄ hp4_eq hp4 with ⟨hct4, hltU4⟩
      rw [hct2, hct4, hU.anc_iff _ _ hltU2 hltU4] at hancU
      exact hadm.2.2 (oldIdx p₁) (oldIdx p₂) (oldIdx p₃) (oldIdx p₄)
        (hold_lt p₁ p₂ h12 hne1 hp2_eq) (hold_lt p₂ p₃ h23 hp2_eq hne3) (hold_lt p₃ p₄ h34 hne3 hp4_eq)
        ((hold_get p₁ hne1).trans hp1) ((hold_get p₂ hp2_eq).trans hp2)
        ((hold_get p₃ hne3).trans hp3) ((hold_get p₄ hp4_eq).trans hp4)
        ⟨hancS, hancU⟩


def countLeadingTrue : List Bool → ℕ
  | true :: ws => 1 + countLeadingTrue ws
  | _ => 0

lemma countLeadingTrue_replicate_append (M : ℕ) (rest : List Bool) (h : rest.head? ≠ some true) :
    countLeadingTrue (List.replicate M true ++ rest) = M := by
  induction M with
  | zero =>
    cases rest with
    | nil => rfl
    | cons b bs => cases b; rfl; exfalso; exact h rfl
  | succ M ih => simp [List.replicate_succ, countLeadingTrue, ih]; omega

def mapAttach (kS : ℕ) (U : PlaneForest) (w : List Bool) (As : List PlaneForest) :
    PlaneForest × List Bool :=
  let I := posFalse w kS
  let kU := (w.take I).count true
  (attachAtCut U kU As, spliceFT w I (totalSize As))

lemma mapAttach_admissible {S Sp U : PlaneForest} {kS : ℕ} {w : List Bool} {As : List PlaneForest}
    (hS : PostLeafEmbed S Sp kS) (hadm : Admissible U S w)
    (hAs : As.length ≤ 1 + safeSpineLen U S w (posFalse w kS)) :
    Admissible (mapAttach kS U w As).1 Sp (mapAttach kS U w As).2 := by
  unfold mapAttach; dsimp only
  set I := posFalse w kS
  set kU := (w.take I).count true
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hIf : (w.take I).count false = kS := count_false_take_posFalse w kS (by rw [hadm.2.1]; exact hS.hk)
  have hkU_le : kU ≤ U.size := by
    have := count_take_mono true w hI_le; rw [List.take_length, hadm.1] at this; exact this
  have hPre := preCutEmbed_attachAtCut U kU As (safeSpineLen U S w I) hkU_le hAs
    (safeSpineLen_le_cutSpineLen U S w I)
  refine admissible_spliceFT hS hPre hadm hI_le hIf rfl (le_refl _) ?_
  intro p₂ p₃ hp2 h23 hw2 hw3 hanc
  have hltS3 : (w.take p₃.val).count false < S.size := by
    have := count_take_lt_of_eq p₃ hw3; rw [hadm.2.1] at this; exact this
  rcases hS.leaf_anc_imp _ hltS3 hanc with ⟨hkS_lt, heq | hanc_d⟩
  · exfalso
    have hI_lt : I < w.length := posFalse_lt_length w kS (by rw [hadm.2.1]; exact hkS_lt)
    have hwI : w[I]'hI_lt = false := getElem_posFalse w kS (by rw [hadm.2.1]; exact hkS_lt)
    have hne : I ≠ p₂.val := by
      intro h
      have h1 : w[p₂.val]'p₂.isLt = false := by simpa [h] using hwI
      change w[p₂.val]'p₂.isLt = true at hw2
      rw [hw2] at h1; cases h1
    have hlt3 := count_take_strictMono false w hI_lt (by omega : I < p₃.val) hwI
    omega
  · have hI_lt : I < w.length := posFalse_lt_length w kS (by rw [hadm.2.1]; exact hkS_lt)
    have hwI : w[I]'hI_lt = false := getElem_posFalse w kS (by rw [hadm.2.1]; exact hkS_lt)
    have hne : I ≠ p₂.val := by
      intro h
      have h1 : w[p₂.val]'p₂.isLt = false := by simpa [h] using hwI
      change w[p₂.val]'p₂.isLt = true at hw2
      rw [hw2] at h1; cases h1
    refine ⟨⟨I, hI_lt⟩, by simp [Fin.lt_def]; omega, hwI, ?_⟩
    rw [hIf]; exact hanc_d

lemma mapAttach_posFalse {S : PlaneForest} {kS : ℕ} {w : List Bool} {As : List PlaneForest}
    (hkS : kS ≤ S.size) (hf : w.count false = S.size) :
    posFalse (spliceFT w (posFalse w kS) (totalSize As)) kS = posFalse w kS ∧
    posFalse (spliceFT w (posFalse w kS) (totalSize As)) (kS + 1) = posFalse w kS + 1 + totalSize As := by
  set I := posFalse w kS
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hIf : (w.take I).count false = kS := count_false_take_posFalse w kS (by omega)
  have hlenI : (w.take I).length = I := List.length_take_of_le hI_le
  have hdrop0 : posFalse (w.drop I) 0 = 0 := posFalse_drop_eq_zero_of_posFalse w kS (by omega)
  constructor
  · unfold spliceFT
    rw [List.append_assoc, List.append_assoc, posFalse_append]
    simp [hIf, hlenI, posFalse]
  · unfold spliceFT
    rw [posFalse_append]
    have hcnt : (w.take I ++ [false] ++ List.replicate (totalSize As) true).count false = kS + 1 := by
      simp [List.count_append, List.count_replicate, hIf]
    have hlen : (w.take I ++ [false] ++ List.replicate (totalSize As) true).length = I + 1 + totalSize As := by
      simp [hlenI]; omega
    rw [hcnt, hlen]; simp [hdrop0]

lemma mapAttach_injective {S : PlaneForest} {kS : ℕ} (hkS : kS ≤ S.size)
    {U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool} {As₁ As₂ : List PlaneForest}
    (h1 : Admissible U₁ S w₁) (h2 : Admissible U₂ S w₂)
    (hlen1 : As₁.length = 1 + safeSpineLen U₁ S w₁ (posFalse w₁ kS))
    (hlen2 : As₂.length = 1 + safeSpineLen U₂ S w₂ (posFalse w₂ kS))
    (heq : mapAttach kS U₁ w₁ As₁ = mapAttach kS U₂ w₂ As₂) :
    U₁ = U₂ ∧ w₁ = w₂ ∧ As₁ = As₂ := by
  have hU_eq : (mapAttach kS U₁ w₁ As₁).1 = (mapAttach kS U₂ w₂ As₂).1 := congrArg Prod.fst heq
  have hw_eq : (mapAttach kS U₁ w₁ As₁).2 = (mapAttach kS U₂ w₂ As₂).2 := congrArg Prod.snd heq
  unfold mapAttach at hU_eq hw_eq; dsimp only at hU_eq hw_eq
  have hp1 := mapAttach_posFalse (As := As₁) hkS h1.2.1
  have hp2 := mapAttach_posFalse (As := As₂) hkS h2.2.1
  have hI_eq : posFalse w₁ kS = posFalse w₂ kS := by
    rw [← hp1.1, ← hp2.1, hw_eq]
  have hM_eq : totalSize As₁ = totalSize As₂ := by
    have hpos_eq : posFalse w₁ kS + 1 + totalSize As₁ = posFalse w₂ kS + 1 + totalSize As₂ := by
      rw [← hp1.2, ← hp2.2, hw_eq]
    omega
  have hw_rec : ∀ (w : List Bool) (M : ℕ),
      posFalse w kS ≤ w.length →
      (spliceFT w (posFalse w kS) M).take (posFalse w kS) ++
        (spliceFT w (posFalse w kS) M).drop (posFalse w kS + 1 + M) = w := by
    intro w M hle
    have hlen1 : (w.take (posFalse w kS) ++ [false] ++ List.replicate M true).length = posFalse w kS + 1 + M := by
      simp [List.length_take_of_le hle]; omega
    rw [spliceFT_take_lt hle (le_refl _)]
    unfold spliceFT
    rw [← hlen1, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append, List.take_append_drop]
  have hweq : w₁ = w₂ := by
    rw [← hw_rec w₁ (totalSize As₁) (posFalse_le_length w₁ kS),
        ← hw_rec w₂ (totalSize As₂) (posFalse_le_length w₂ kS),
        hw_eq, hI_eq, hM_eq]
  subst hweq
  set I := posFalse w₁ kS
  set kU := (w₁.take I).count true
  have hkU1 : kU ≤ U₁.size := by
    have := count_take_mono true w₁ (posFalse_le_length w₁ kS); rw [List.take_length, h1.1] at this; exact this
  have hkU2 : kU ≤ U₂.size := by
    have := count_take_mono true w₁ (posFalse_le_length w₁ kS); rw [List.take_length, h2.1] at this; exact this
  have hd1 := detachAtCut_attachAtCut U₁ kU As₁ hkU1 (by have := safeSpineLen_le_cutSpineLen U₁ S w₁ I; dsimp only [kU] at *; omega)
  have hd2 := detachAtCut_attachAtCut U₂ kU As₂ hkU2 (by have := safeSpineLen_le_cutSpineLen U₂ S w₁ I; dsimp only [kU] at *; omega)
  rw [hU_eq, hM_eq] at hd1
  have hdet := hd1.symm.trans hd2
  have hUeq : U₁ = U₂ := congrArg Prod.fst hdet
  subst hUeq
  have hAs_pad := congrArg Prod.snd hdet
  have hAs_eq : As₁ = As₂ := by
    have htake := congrArg (List.take (1 + safeSpineLen U₁ S w₁ I)) hAs_pad
    rw [List.take_left' hlen1, List.take_left' hlen2] at htake
    exact htake
  exact ⟨rfl, rfl, hAs_eq⟩

def mapStep1 (kS r : ℕ) (U : PlaneForest) (w : List Bool) : PlaneForest × List Bool :=
  let I := posFalse w kS
  let kU := (w.take I).count true
  (attachAtCut U kU (leafStepAs r), spliceT w I)

lemma mapStep1_admissible {S U : PlaneForest} {kS r : ℕ} {w : List Bool}
    (hadm : Admissible U S w) (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + safeSpineLen U S w (posFalse w kS)) :
    Admissible (mapStep1 kS r U w).1 S (mapStep1 kS r U w).2 := by
  unfold mapStep1; dsimp only
  set I := posFalse w kS
  set kU := (w.take I).count true
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hkU_le : kU ≤ U.size := by
    have := count_take_mono true w hI_le; rw [List.take_length, hadm.1] at this; exact this
  have hPre := preCutEmbed_attachAtCut U kU (leafStepAs r) (safeSpineLen U S w I) hkU_le
    (by rw [leafStepAs_length hr1]; exact hr2) (safeSpineLen_le_cutSpineLen U S w I)
  rw [totalSize_leafStepAs] at hPre
  exact admissible_spliceT hPre hadm hI_le rfl (le_refl _)

lemma mapStep1_posFalse {S : PlaneForest} {kS : ℕ} {w : List Bool}
    (hkS : kS ≤ S.size) (hf : w.count false = S.size) :
    posFalse (spliceT w (posFalse w kS)) kS = posFalse w kS + 1 := by
  set I := posFalse w kS
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hIf : (w.take I).count false = kS := count_false_take_posFalse w kS (by omega)
  have hlenI : (w.take I).length = I := List.length_take_of_le hI_le
  have hdrop0 : posFalse (w.drop I) 0 = 0 := posFalse_drop_eq_zero_of_posFalse w kS (by omega)
  unfold spliceT
  rw [posFalse_append]
  have hcnt : (w.take I ++ [true]).count false = kS := by simp [List.count_append, hIf]
  have hlen : (w.take I ++ [true]).length = I + 1 := by simp [hlenI]
  simp [hcnt, hlen, hdrop0]

lemma mapStep1_props {S U : PlaneForest} {kS r : ℕ} {w : List Bool}
    (hkS : kS ≤ S.size) (hadm : Admissible U S w)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + safeSpineLen U S w (posFalse w kS)) :
    let res := mapStep1 kS r U w
    let I' := posFalse res.2 kS
    I' = posFalse w kS + 1 ∧
    (res.2)[I' - 1]'(by
      have h1 : I' = posFalse w kS + 1 := mapStep1_posFalse hkS hadm.2.1
      have h2 : res.2.length = w.length + 1 := spliceT_length (posFalse_le_length w kS)
      have h3 := posFalse_le_length w kS; omega) = true ∧
    safeSpineLen res.1 S res.2 I' = r ∧
    cutSpineLen res.1 ((res.2.take I').count true) = r := by
  intro res I'
  have hI_le : posFalse w kS ≤ w.length := posFalse_le_length w kS
  have hI' : I' = posFalse w kS + 1 := mapStep1_posFalse hkS hadm.2.1
  have hlen_res : res.2.length = w.length + 1 := spliceT_length hI_le
  have hprev : (res.2)[I' - 1]'(by omega) = true := by
    have := spliceT_getElem_eq (w := w) hI_le
    simpa [res, mapStep1, hI'] using this
  have hadm' := mapStep1_admissible hadm hr1 hr2
  have hsafe_eq := safeSpineLen_eq_cutSpineLen_of_prev_true (J := I') hadm' (by omega) (posFalse_le_length _ _) hprev
  have hkU' : (res.2.take I').count true = (w.take (posFalse w kS)).count true + 1 := by
    have htk : res.2.take I' = w.take (posFalse w kS) ++ [true] := by
      show (spliceT w (posFalse w kS)).take I' = _
      rw [hI', spliceT_take_gt hI_le (by omega)]
      simp
    rw [htk, List.count_append]; simp
  have hkU_le : (w.take (posFalse w kS)).count true ≤ U.size := by
    have := count_take_mono true w hI_le; rw [List.take_length, hadm.1] at this; exact this
  have hcut : cutSpineLen res.1 ((res.2.take I').count true) = r := by
    rw [hkU']
    exact cutSpineLen_attachAtCut_leafStep U _ r hkU_le hr1
      (le_trans hr2 (by have := safeSpineLen_le_cutSpineLen U S w (posFalse w kS); omega))
  exact ⟨hI', hprev, hsafe_eq.trans hcut, hcut⟩

lemma mapStep1_injective {S : PlaneForest} {kS r : ℕ} (hkS : kS ≤ S.size) (hr1 : 1 ≤ r)
    {U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool}
    (h1 : Admissible U₁ S w₁) (h2 : Admissible U₂ S w₂)
    (hr_1 : r ≤ 1 + safeSpineLen U₁ S w₁ (posFalse w₁ kS))
    (hr_2 : r ≤ 1 + safeSpineLen U₂ S w₂ (posFalse w₂ kS))
    (heq : mapStep1 kS r U₁ w₁ = mapStep1 kS r U₂ w₂) :
    U₁ = U₂ ∧ w₁ = w₂ := by
  have hU_eq : (mapStep1 kS r U₁ w₁).1 = (mapStep1 kS r U₂ w₂).1 := congrArg Prod.fst heq
  have hw_eq : (mapStep1 kS r U₁ w₁).2 = (mapStep1 kS r U₂ w₂).2 := congrArg Prod.snd heq
  unfold mapStep1 at hU_eq hw_eq; dsimp only at hU_eq hw_eq
  have hI_eq : posFalse w₁ kS = posFalse w₂ kS := by
    have p1 := mapStep1_posFalse hkS h1.2.1
    have p2 := mapStep1_posFalse hkS h2.2.1
    rw [hw_eq] at p1; omega
  have hw_rec : ∀ w : List Bool, posFalse w kS ≤ w.length →
      (spliceT w (posFalse w kS)).take (posFalse w kS) ++
        (spliceT w (posFalse w kS)).drop (posFalse w kS + 1) = w := by
    intro w hle
    have hlen1 : (w.take (posFalse w kS) ++ [true]).length = posFalse w kS + 1 := by
      simp [List.length_take_of_le hle]
    rw [spliceT_take_le hle (le_refl _)]
    unfold spliceT
    rw [← hlen1, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append, List.take_append_drop]
  have hweq : w₁ = w₂ := by
    rw [← hw_rec w₁ (posFalse_le_length w₁ kS), ← hw_rec w₂ (posFalse_le_length w₂ kS), hw_eq, hI_eq]
  subst hweq
  set I := posFalse w₁ kS
  set kU := (w₁.take I).count true
  have hkU1 : kU ≤ U₁.size := by
    have := count_take_mono true w₁ (posFalse_le_length w₁ kS); rw [List.take_length, h1.1] at this; exact this
  have hkU2 : kU ≤ U₂.size := by
    have := count_take_mono true w₁ (posFalse_le_length w₁ kS); rw [List.take_length, h2.1] at this; exact this
  have hd1 := detachAtCut_attachAtCut U₁ kU (leafStepAs r) hkU1
    (by rw [leafStepAs_length hr1]; have := safeSpineLen_le_cutSpineLen U₁ S w₁ I; dsimp only [kU] at *; omega)
  have hd2 := detachAtCut_attachAtCut U₂ kU (leafStepAs r) hkU2
    (by rw [leafStepAs_length hr1]; have := safeSpineLen_le_cutSpineLen U₂ S w₁ I; dsimp only [kU] at *; omega)
  rw [hU_eq, totalSize_leafStepAs] at hd1
  rw [totalSize_leafStepAs] at hd2
  exact ⟨congrArg Prod.fst (hd1.symm.trans hd2), rfl⟩

def mapStep0 (kS r : ℕ) (U : PlaneForest) (w : List Bool) : PlaneForest × List Bool :=
  let I0 := posFalse w (kS - 1)
  let kU := (w.take I0).count true
  (attachAtCut U kU (leafStepAs r), spliceT w I0)

lemma mapStep0_props {S Sp U : PlaneForest} {kS r : ℕ} {w : List Bool}
    (hS : PostLeafSibEmbed S Sp kS) (hadm : Admissible U S w)
    (hA : posFalse w kS = posFalse w (kS - 1) + 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + safeSpineLen U S w (posFalse w kS)) :
    let res := mapStep0 kS r U w
    Admissible res.1 S res.2 ∧
    posFalse res.2 kS = posFalse res.2 (kS - 1) + 1 ∧
    safeSpineLen res.1 S res.2 (posFalse res.2 kS) = r := by
  intro res
  have hk1 : 1 ≤ kS := hS.hk_pos
  have hk2 : kS ≤ S.size := hS.hk
  have hsafe01 := safeSpineLen_eq_at_leaf_sib hadm hk1 hk2 rfl hS.sib_no_desc
  have hr2' : r ≤ 1 + safeSpineLen U S w (posFalse w (kS - 1)) := by rw [← hA] at hsafe01; omega
  have hadm' : Admissible res.1 S res.2 := by
    simpa [res, mapStep0, mapStep1] using mapStep1_admissible (kS := kS - 1) hadm hr1 hr2'
  have hI0_le : posFalse w (kS - 1) ≤ w.length := posFalse_le_length w (kS - 1)
  have hI0_lt : posFalse w (kS - 1) < w.length := posFalse_lt_length w (kS - 1) (by rw [hadm.2.1]; omega)
  have hpos_m1 : posFalse res.2 (kS - 1) = posFalse w (kS - 1) + 1 :=
    mapStep1_posFalse (kS := kS - 1) (by omega) hadm.2.1
  have hpos_kS : posFalse res.2 kS = posFalse w (kS - 1) + 2 := by
    have hw0 : w[posFalse w (kS - 1)]'hI0_lt = false := getElem_posFalse w (kS - 1) (by rw [hadm.2.1]; omega)
    have hdrop : w.drop (posFalse w (kS - 1)) = false :: w.drop (posFalse w (kS - 1) + 1) := by
      rw [List.drop_eq_getElem_cons hI0_lt, hw0]
    have hdrop_kS : posFalse (w.drop (posFalse w (kS - 1) + 1)) 0 = 0 := by
      rw [← hA]; exact posFalse_drop_eq_zero_of_posFalse w kS (by rw [hadm.2.1]; exact hk2)
    show posFalse (spliceT w (posFalse w (kS - 1))) kS = _
    unfold spliceT
    rw [posFalse_append]
    have hcnt : (w.take (posFalse w (kS - 1)) ++ [true]).count false = kS - 1 := by
      simp [List.count_append, count_false_take_posFalse w (kS - 1) (by rw [hadm.2.1]; omega)]
    have hlen : (w.take (posFalse w (kS - 1)) ++ [true]).length = posFalse w (kS - 1) + 1 := by
      simp [List.length_take_of_le hI0_le]
    simp only [hcnt, show ¬ kS < kS - 1 by omega, ↓reduceIte, hlen, show kS - (kS - 1) = 1 by omega, hdrop, posFalse, hdrop_kS]
  have hA' : posFalse res.2 kS = posFalse res.2 (kS - 1) + 1 := by omega
  have hstep1 := mapStep1_props (kS := kS - 1) (by omega) hadm hr1 hr2'
  have hsafe' := safeSpineLen_eq_at_leaf_sib hadm' hk1 hk2 rfl hS.sib_no_desc
  refine ⟨hadm', hA', ?_⟩
  rw [hA', ← hsafe']
  exact hstep1.2.2.1

lemma mapStep0_injective {S Sp : PlaneForest} {kS r : ℕ} (hS : PostLeafSibEmbed S Sp kS) (hr1 : 1 ≤ r)
    {U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool}
    (h1 : Admissible U₁ S w₁) (h2 : Admissible U₂ S w₂)
    (hA1 : posFalse w₁ kS = posFalse w₁ (kS - 1) + 1)
    (hA2 : posFalse w₂ kS = posFalse w₂ (kS - 1) + 1)
    (hr_1 : r ≤ 1 + safeSpineLen U₁ S w₁ (posFalse w₁ kS))
    (hr_2 : r ≤ 1 + safeSpineLen U₂ S w₂ (posFalse w₂ kS))
    (heq : mapStep0 kS r U₁ w₁ = mapStep0 kS r U₂ w₂) :
    U₁ = U₂ ∧ w₁ = w₂ := by
  have hs1 := safeSpineLen_eq_at_leaf_sib h1 hS.hk_pos hS.hk rfl hS.sib_no_desc
  have hs2 := safeSpineLen_eq_at_leaf_sib h2 hS.hk_pos hS.hk rfl hS.sib_no_desc
  rw [← hA1] at hs1; rw [← hA2] at hs2
  exact mapStep1_injective (kS := kS - 1) (by have := hS.hk; omega) hr1 h1 h2 (by omega) (by omega) heq

def mapB0 (kS : ℕ) (U : PlaneForest) (w : List Bool) (A1 : PlaneForest) :
    PlaneForest × List Bool :=
  let J := posFalse w kS - 1
  let kU' := (w.take J).count true
  (attachAtCut U kU' [A1], spliceFT w J A1.size)

lemma mapB0_admissible {S Sp U : PlaneForest} {kS : ℕ} {w : List Bool} {A1 : PlaneForest}
    (hS : PostLeafSibEmbed S Sp kS) (hadm : Admissible U S w)
    (hB : posFalse w (kS - 1) + 1 < posFalse w kS) :
    Admissible (mapB0 kS U w A1).1 Sp (mapB0 kS U w A1).2 := by
  unfold mapB0; dsimp only
  set I := posFalse w kS
  set J := I - 1
  set kU' := (w.take J).count true
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hJ_lt : J < w.length := by omega
  have hJ_le : J ≤ w.length := by omega
  have hI0_lt_J : posFalse w (kS - 1) < J := by omega
  have hJ_lt_I : J < I := by omega
  have hwJ : w[J]'hJ_lt = true :=
    getElem_true_between_posFalse hS.hk_pos (by rw [hadm.2.1]; exact hS.hk) hI0_lt_J hJ_lt_I
  have htakeI : w.take I = w.take J ++ [true] := by
    have h1 := List.take_add_one (l := w) (i := J)
    rw [show J + 1 = I by omega, List.getElem?_eq_getElem hJ_lt, Option.toList_some, hwJ] at h1
    exact h1
  have hJf : (w.take J).count false = kS := by
    have h1 := count_false_take_posFalse w kS (by rw [hadm.2.1]; exact hS.hk)
    rw [show posFalse w kS = I from rfl, htakeI, List.count_append] at h1
    simp at h1; exact h1
  have hkU'_le : kU' ≤ U.size := by
    have := count_take_mono true w hJ_le; rw [List.take_length, hadm.1] at this; exact this
  have hPre := preCutEmbed_attachAtCut U kU' [A1] 0 hkU'_le (by simp) (Nat.zero_le _)
  simp only [totalSize_cons, totalSize_nil, Nat.add_zero] at hPre
  refine admissible_spliceFT hS.toPostLeafEmbed hPre hadm hJ_le hJf rfl (Nat.zero_le _) ?_
  intro p₂ p₃ hp2 h23 hw2 hw3 hanc
  have hltS3 : (w.take p₃.val).count false < S.size := by
    have := count_take_lt_of_eq p₃ hw3; rw [hadm.2.1] at this; exact this
  rw [hS.leaf_anc_eq_sib _ hltS3] at hanc
  have hI0_lt : posFalse w (kS - 1) < w.length :=
    posFalse_lt_length w (kS - 1) (by rw [hadm.2.1]; have := hS.hk_pos; have := hS.hk; omega)
  have hwI0 : w[posFalse w (kS - 1)]'hI0_lt = false :=
    getElem_posFalse w (kS - 1) (by rw [hadm.2.1]; have := hS.hk_pos; have := hS.hk; omega)
  refine ⟨⟨posFalse w (kS - 1), hI0_lt⟩, by simp [Fin.lt_def]; omega, hwI0, ?_⟩
  rw [count_false_take_posFalse w (kS - 1) (by rw [hadm.2.1]; have := hS.hk; omega)]
  exact hanc

lemma mapB0_posFalse {S : PlaneForest} {kS : ℕ} {w : List Bool} {A1 : PlaneForest}
    (hk1 : 1 ≤ kS) (hk2 : kS ≤ S.size) (hf : w.count false = S.size)
    (hB : posFalse w (kS - 1) + 1 < posFalse w kS) :
    posFalse (spliceFT w (posFalse w kS - 1) A1.size) kS = posFalse w kS - 1 ∧
    posFalse (spliceFT w (posFalse w kS - 1) A1.size) (kS + 1) = posFalse w kS + 1 + A1.size := by
  set I := posFalse w kS
  set J := I - 1
  have hI_le : I ≤ w.length := posFalse_le_length w kS
  have hJ_lt : J < w.length := by omega
  have hJ_le : J ≤ w.length := by omega
  have hwJ : w[J]'hJ_lt = true :=
    getElem_true_between_posFalse hk1 (by omega) (by omega) (by omega)
  have htakeI : w.take I = w.take J ++ [true] := by
    have h1 := List.take_add_one (l := w) (i := J)
    rw [show J + 1 = I by omega, List.getElem?_eq_getElem hJ_lt, Option.toList_some, hwJ] at h1
    exact h1
  have hJf : (w.take J).count false = kS := by
    have h1 := count_false_take_posFalse w kS (by omega)
    rw [show posFalse w kS = I from rfl, htakeI, List.count_append] at h1
    simp at h1; exact h1
  have hlenJ : (w.take J).length = J := List.length_take_of_le hJ_le
  have hdropJ : posFalse (w.drop J) 0 = 1 := by
    have hd : w.drop J = true :: w.drop I := by
      have := List.drop_eq_getElem_cons hJ_lt
      rw [hwJ, show J + 1 = I by omega] at this; exact this
    rw [hd, posFalse, posFalse_drop_eq_zero_of_posFalse w kS (by omega)]
  constructor
  · unfold spliceFT
    rw [List.append_assoc, List.append_assoc, posFalse_append]
    simp [hJf, hlenJ, posFalse]
  · unfold spliceFT
    rw [posFalse_append]
    have hcnt : (w.take J ++ [false] ++ List.replicate A1.size true).count false = kS + 1 := by
      simp [List.count_append, List.count_replicate, hJf]
    have hlen : (w.take J ++ [false] ++ List.replicate A1.size true).length = J + 1 + A1.size := by
      simp [hlenJ]; omega
    rw [hcnt, hlen]; simp [hdropJ]; omega

lemma mapB0_injective {S Sp : PlaneForest} {kS : ℕ} (hS : PostLeafSibEmbed S Sp kS)
    {U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool} {A₁ A₂ : PlaneForest}
    (h1 : Admissible U₁ S w₁) (h2 : Admissible U₂ S w₂)
    (hB1 : posFalse w₁ (kS - 1) + 1 < posFalse w₁ kS)
    (hB2 : posFalse w₂ (kS - 1) + 1 < posFalse w₂ kS)
    (heq : mapB0 kS U₁ w₁ A₁ = mapB0 kS U₂ w₂ A₂) :
    U₁ = U₂ ∧ w₁ = w₂ ∧ A₁ = A₂ := by
  have hU_eq : (mapB0 kS U₁ w₁ A₁).1 = (mapB0 kS U₂ w₂ A₂).1 := congrArg Prod.fst heq
  have hw_eq : (mapB0 kS U₁ w₁ A₁).2 = (mapB0 kS U₂ w₂ A₂).2 := congrArg Prod.snd heq
  unfold mapB0 at hU_eq hw_eq; dsimp only at hU_eq hw_eq
  have hp1 := mapB0_posFalse (A1 := A₁) hS.hk_pos hS.hk h1.2.1 hB1
  have hp2 := mapB0_posFalse (A1 := A₂) hS.hk_pos hS.hk h2.2.1 hB2
  have hJ_eq : posFalse w₁ kS - 1 = posFalse w₂ kS - 1 := by
    rw [← hp1.1, ← hp2.1, hw_eq]
  have hI_eq : posFalse w₁ kS = posFalse w₂ kS := by omega
  have hM_eq : A₁.size = A₂.size := by
    have hpos_eq : posFalse w₁ kS + 1 + A₁.size = posFalse w₂ kS + 1 + A₂.size := by
      rw [← hp1.2, ← hp2.2, hw_eq]
    omega
  have hw_rec : ∀ (w : List Bool) (J M : ℕ), J ≤ w.length →
      (spliceFT w J M).take J ++ (spliceFT w J M).drop (J + 1 + M) = w := by
    intro w J M hle
    have hlen1 : (w.take J ++ [false] ++ List.replicate M true).length = J + 1 + M := by
      simp [List.length_take_of_le hle]; omega
    rw [spliceFT_take_lt hle (le_refl _)]
    unfold spliceFT
    rw [← hlen1, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append, List.take_append_drop]
  have hweq : w₁ = w₂ := by
    rw [← hw_rec w₁ (posFalse w₁ kS - 1) A₁.size (by have := posFalse_le_length w₁ kS; omega),
        ← hw_rec w₂ (posFalse w₂ kS - 1) A₂.size (by have := posFalse_le_length w₂ kS; omega),
        hw_eq, hJ_eq, hM_eq]
  subst hweq
  set J := posFalse w₁ kS - 1
  set kU' := (w₁.take J).count true
  have hkU1 : kU' ≤ U₁.size := by
    have := count_take_mono true w₁ (p₁ := J) (p₂ := w₁.length) (by have := posFalse_le_length w₁ kS; omega)
    rw [List.take_length, h1.1] at this; exact this
  have hkU2 : kU' ≤ U₂.size := by
    have := count_take_mono true w₁ (p₁ := J) (p₂ := w₁.length) (by have := posFalse_le_length w₁ kS; omega)
    rw [List.take_length, h2.1] at this; exact this
  have hd1 := detachAtCut_attachAtCut U₁ kU' [A₁] hkU1 (by simp)
  have hd2 := detachAtCut_attachAtCut U₂ kU' [A₂] hkU2 (by simp)
  simp only [totalSize_cons, totalSize_nil, Nat.add_zero] at hd1 hd2
  rw [hU_eq, hM_eq] at hd1
  have hdet := hd1.symm.trans hd2
  have hUeq : U₁ = U₂ := congrArg Prod.fst hdet
  subst hUeq
  have hAs := congrArg (fun p => p.2.head?) hdet
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hAs
  exact ⟨rfl, rfl, hAs⟩

lemma mapAttach_disjoint_mapB0 {S Sp : PlaneForest} {kS : ℕ} (hS : PostLeafSibEmbed S Sp kS)
    {U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool} {As : List PlaneForest} {A1 : PlaneForest}
    (h1 : Admissible U₁ S w₁) (h2 : Admissible U₂ S w₂)
    (hAs : As.length ≤ 1 + safeSpineLen U₁ S w₁ (posFalse w₁ kS))
    (hB2 : posFalse w₂ (kS - 1) + 1 < posFalse w₂ kS)
    (h0 : safeSpineLen U₂ S w₂ (posFalse w₂ kS) = 0) :
    mapAttach kS U₁ w₁ As ≠ mapB0 kS U₂ w₂ A1 := by
  intro heq
  set Up := (mapAttach kS U₁ w₁ As).1
  set wp := (mapAttach kS U₁ w₁ As).2
  have hUp2 : Up = (mapB0 kS U₂ w₂ A1).1 := congrArg Prod.fst heq
  have hwp2 : wp = (mapB0 kS U₂ w₂ A1).2 := congrArg Prod.snd heq
  set I₁ := posFalse w₁ kS
  set M₁ := totalSize As
  set kU₁ := (w₁.take I₁).count true
  set I₂ := posFalse w₂ kS
  set J₂ := I₂ - 1
  set kU₂ := (w₂.take I₂).count true
  set kU₂' := (w₂.take J₂).count true
  have hI1_le : I₁ ≤ w₁.length := posFalse_le_length w₁ kS
  have hI2_le : I₂ ≤ w₂.length := posFalse_le_length w₂ kS
  have hJ2_lt : J₂ < w₂.length := by omega
  have hw2J : w₂[J₂]'hJ2_lt = true :=
    getElem_true_between_posFalse hS.hk_pos (by rw [h2.2.1]; exact hS.hk) (by omega) (by omega)
  have htakeI2 : w₂.take I₂ = w₂.take J₂ ++ [true] := by
    have h := List.take_add_one (l := w₂) (i := J₂)
    rw [show J₂ + 1 = I₂ by omega, List.getElem?_eq_getElem hJ2_lt, Option.toList_some, hw2J] at h
    exact h
  have hkU2_eq : kU₂ = kU₂' + 1 := by
    show (w₂.take I₂).count true = (w₂.take J₂).count true + 1
    rw [htakeI2, List.count_append]; simp
  have hkU2_le : kU₂ ≤ U₂.size := by
    have := count_take_mono true w₂ hI2_le; rw [List.take_length, h2.1] at this; exact this
  have hcut0 : cutSpineLen U₂ kU₂ = 0 := by
    have hse := safeSpineLen_eq_cutSpineLen_of_prev_true h2 (by omega) hI2_le hw2J
    dsimp only [kU₂] at *; omega
  rcases cutSpineLen_eq_zero_anc_next U₂ kU₂ (by omega) hkU2_le hcut0 with ⟨hkU2_lt, hanc2⟩
  have hp1 := mapAttach_posFalse (As := As) hS.hk h1.2.1
  have hp2 := mapB0_posFalse (A1 := A1) hS.hk_pos hS.hk h2.2.1 hB2
  have hwp2' : wp = spliceFT w₂ J₂ A1.size := hwp2
  set posD := posFalse wp (kS + 1)
  have hposD1 : posD = I₁ + 1 + M₁ := hp1.2
  have hposD2 : posD = I₂ + 1 + A1.size := by rw [show posD = posFalse wp (kS + 1) from rfl, hwp2']; exact hp2.2
  have hlen_wp2 : wp.length = w₂.length + 1 + A1.size := by rw [hwp2']; exact spliceFT_length (by omega)
  have hlen_wp1 : wp.length = w₁.length + 1 + M₁ := spliceFT_length hI1_le
  have hwp_prev_true : wp[posD - 1]'(by omega) = true := by
    have hget := spliceFT_getElem_ge (w := w₂) (J := J₂) (M := A1.size) (p := posD - 1) (by omega) (by omega) (by omega)
    have hsub : posD - 1 - (1 + A1.size) = J₂ := by omega
    have hopt : wp[posD - 1]? = some true := by
      rw [hwp2', List.getElem?_eq_getElem (by rw [spliceFT_length (by omega)]; omega), hget, Option.some.injEq]
      simpa [hsub] using hw2J
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hopt
    exact hopt
  have hM1_pos : 1 ≤ M₁ := by
    by_contra hM0
    have hM : M₁ = 0 := by omega
    have hfl := spliceFT_getElem_eq (w := w₁) (J := I₁) (M := M₁) hI1_le
    have hEq : posD - 1 = I₁ := by omega
    have : wp[posD - 1]'(by omega) = false := by
      show (spliceFT w₁ I₁ M₁)[posD - 1]'(by rw [spliceFT_length hI1_le]; omega) = false
      simpa [hEq] using hfl
    rw [hwp_prev_true] at this; cases this
  set k' := (wp.take posD).count true
  have hk'_from1 : k' = kU₁ + M₁ := by
    show ((spliceFT w₁ I₁ M₁).take posD).count true = kU₁ + M₁
    rw [hposD1, spliceFT_take_mid hI1_le (by omega) (by omega)]
    simp [kU₁]
  have hk'_from2 : k' = kU₂ + A1.size := by
    have htk : wp.take posD = w₂.take J₂ ++ [false] ++ List.replicate A1.size true ++ [true] := by
      rw [hwp2']
      have h1 := spliceFT_take_ge (w := w₂) (J := J₂) (M := A1.size) (p := posD) (by omega) (by omega)
      have hsub : posD - (J₂ + 1 + A1.size) = 1 := by omega
      rw [h1, hsub]
      have hd : (w₂.drop J₂).take 1 = [true] := by
        rw [List.drop_eq_getElem_cons hJ2_lt, hw2J]; rfl
      rw [hd]
    show (wp.take posD).count true = kU₂ + A1.size
    rw [htk]; simp [List.count_append, hkU2_eq, kU₂']; omega
  have hPre2 := preCutEmbed_attachAtCut U₂ kU₂' [A1] 0 (by omega) (by simp) (Nat.zero_le _)
  simp only [totalSize_cons, totalSize_nil, Nat.add_zero] at hPre2
  have hUp_sz2 : Up.size = U₂.size + A1.size := by rw [hUp2]; exact hPre2.hsize
  have hanc_Up_true : isProperAnc ((prePaths Up)[k' - 1]!) ((prePaths Up)[k']!) = true := by
    have hsh1 : shiftIdx kU₂' A1.size kU₂' = k' - 1 := by unfold shiftIdx; simp [hk'_from2, hkU2_eq]
    have hsh2 : shiftIdx kU₂' A1.size kU₂ = k' := by
      unfold shiftIdx; simp [show ¬ kU₂ < kU₂' by omega, hk'_from2]
    rw [hUp2]
    show isProperAnc ((prePaths (attachAtCut U₂ kU₂' [A1]))[k' - 1]!)
        ((prePaths (attachAtCut U₂ kU₂' [A1]))[k']!) = true
    rw [← hsh1, ← hsh2, hPre2.anc_iff kU₂' kU₂ (by omega) hkU2_lt]
    rw [show kU₂' = kU₂ - 1 by omega]; exact hanc2
  have hkU1_le : kU₁ ≤ U₁.size := by
    have := count_take_mono true w₁ hI1_le; rw [List.take_length, h1.1] at this; exact this
  have hPre1 := preCutEmbed_attachAtCut U₁ kU₁ As (safeSpineLen U₁ S w₁ I₁) hkU1_le hAs
    (safeSpineLen_le_cutSpineLen U₁ S w₁ I₁)
  have hkU1_lt : kU₁ < U₁.size := by
    have hsz1 : Up.size = U₁.size + M₁ := hPre1.hsize
    omega
  have hanc_Up_false : isProperAnc ((prePaths Up)[k' - 1]!) ((prePaths Up)[k']!) = false := by
    have heq1 : k' - 1 = kU₁ + (M₁ - 1) := by omega
    have heq2 : k' = shiftIdx kU₁ M₁ kU₁ := by unfold shiftIdx; simp [hk'_from1]
    rw [heq1, heq2]
    exact hPre1.new_no_old_desc (M₁ - 1) kU₁ (by omega) hkU1_lt
  rw [hanc_Up_false] at hanc_Up_true; cases hanc_Up_true

end Av1324C30aLB

module

public import Av1324C30aLB.PostorderR

@[expose] public section

namespace Av1324C30aLB


def endsBlueOrNil (w : List Bool) : Bool :=
  match w.reverse with
  | [] => true
  | b :: _ => b

lemma endsBlueOrNil_nil : endsBlueOrNil [] = true := rfl

lemma endsBlueOrNil_append_singleton (w : List Bool) (b : Bool) :
    endsBlueOrNil (w ++ [b]) = b := by
  simp [endsBlueOrNil]

lemma endsBlueOrNil_append_right (w₁ w₂ : List Bool) (hne : w₂ ≠ []) :
    endsBlueOrNil (w₁ ++ w₂) = endsBlueOrNil w₂ := by
  unfold endsBlueOrNil
  rw [List.reverse_append]
  cases h : w₂.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
  | cons b bs => rfl

lemma endsBlueOrNil_append_true_append (w₁ w₂ : List Bool) :
    endsBlueOrNil (w₁ ++ [true] ++ w₂) = endsBlueOrNil w₂ := by
  by_cases h₂ : w₂ = []
  · subst h₂; simp [endsBlueOrNil]
  · exact endsBlueOrNil_append_right (w₁ ++ [true]) w₂ h₂

lemma eq_nil_of_count_true_zero_of_endsBlueOrNil {w : List Bool}
    (hc : w.count true = 0) (he : endsBlueOrNil w = true) : w = [] := by
  cases hrev : w.reverse with
  | nil => exact List.reverse_eq_nil_iff.mp hrev
  | cons b bs =>
    unfold endsBlueOrNil at he
    rw [hrev] at he
    subst he
    have hmem : true ∈ w.reverse := by rw [hrev]; simp
    have hmem' : true ∈ w := List.mem_reverse.mp hmem
    have hpos : 0 < w.count true := List.count_pos_iff.mpr hmem'
    omega

lemma getLast_eq_true_of_count_true_pos {w : List Bool}
    (hc : 0 < w.count true) (he : endsBlueOrNil w = true) :
    ∃ hlen : 0 < w.length, w[w.length - 1] = true := by
  have hne : w ≠ [] := by
    intro h; subst h; simp at hc
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hne
  refine ⟨hlen, ?_⟩
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons b bs =>
    unfold endsBlueOrNil at he
    rw [hrev] at he
    subst he
    have hget : w.reverse[0]'(by rw [hrev]; simp) = true := by simp [hrev]
    rw [List.getElem_reverse] at hget
    simpa using hget

def stripTrailingFalse (w : List Bool) : List Bool :=
  (w.reverse.dropWhile (· == false)).reverse

def countTrailingFalse (w : List Bool) : ℕ :=
  (w.reverse.takeWhile (· == false)).length

lemma takeWhile_false_eq_replicate (L : List Bool) :
    L.takeWhile (· == false) = List.replicate (L.takeWhile (· == false)).length false := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp
    | false =>
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ]
      congr 1

lemma stripTrailingFalse_append_replicate (w : List Bool) :
    stripTrailingFalse w ++ List.replicate (countTrailingFalse w) false = w := by
  unfold stripTrailingFalse countTrailingFalse
  have h1 := List.takeWhile_append_dropWhile (p := (· == false)) (l := w.reverse)
  have h2 := takeWhile_false_eq_replicate w.reverse
  have h3 : (w.reverse.takeWhile (· == false)).reverse =
      List.replicate (w.reverse.takeWhile (· == false)).length false := by
    rw [← List.reverse_replicate]
    exact congrArg List.reverse h2
  rw [← h3, ← List.reverse_append, h1, List.reverse_reverse]

lemma endsBlueOrNil_stripTrailingFalse (w : List Bool) :
    endsBlueOrNil (stripTrailingFalse w) = true := by
  unfold endsBlueOrNil stripTrailingFalse
  rw [List.reverse_reverse]
  induction w.reverse with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp
    | false => simpa using ih

lemma stripTrailingFalse_append_false_replicate {w' : List Bool}
    (he : endsBlueOrNil w' = true) (a : ℕ) :
    stripTrailingFalse (w' ++ List.replicate a false) = w' := by
  unfold stripTrailingFalse
  rw [List.reverse_append, List.reverse_replicate]
  have hdrop : ∀ n : ℕ, ((List.replicate n false) ++ w'.reverse).dropWhile (· == false) = w'.reverse := by
    intro n
    induction n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      unfold endsBlueOrNil at he
      cases h : w'.reverse with
      | nil => rfl
      | cons b bs => rw [h] at he; subst he; rfl
    | succ n ih =>
      simpa [List.replicate_succ] using ih
  rw [hdrop a, List.reverse_reverse]

lemma countTrailingFalse_append_false_replicate {w' : List Bool}
    (he : endsBlueOrNil w' = true) (a : ℕ) :
    countTrailingFalse (w' ++ List.replicate a false) = a := by
  unfold countTrailingFalse
  rw [List.reverse_append, List.reverse_replicate]
  have htake : ∀ n : ℕ, ((List.replicate n false) ++ w'.reverse).takeWhile (· == false) = List.replicate n false := by
    intro n
    induction n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      unfold endsBlueOrNil at he
      cases h : w'.reverse with
      | nil => rfl
      | cons b bs => rw [h] at he; subst he; rfl
    | succ n ih =>
      simpa [List.replicate_succ] using ih
  rw [htake a, List.length_replicate]


def AdmissibleBlue (T U : PlaneForest) (w : List Bool) : Prop :=
  Admissible T U w ∧ endsBlueOrNil w = true

instance instDecidableAdmissibleBlue (T U : PlaneForest) (w : List Bool) :
    Decidable (AdmissibleBlue T U w) := by
  unfold AdmissibleBlue
  infer_instance

def fBlue (T U : PlaneForest) : ℕ :=
  ((allInterleavings T.size U.size).filter (fun w => decide (AdmissibleBlue T U w))).length

noncomputable def wCoeff (q : ℝ) (T : PlaneForest) (k : ℕ) : ENNReal :=
  ∑' U : { U : PlaneForest // U.length = k },
    ENNReal.ofReal (q * (1 - q)) ^ U.1.size * (fBlue T U.1 : ENNReal)

noncomputable def mCoeff (q : ℝ) (T : PlaneForest) (k : ℕ) : ENNReal :=
  ∑' U : { U : PlaneForest // U.length = k },
    ENNReal.ofReal (q * (1 - q)) ^ U.1.size * (f T U.1 : ENNReal)

noncomputable def W_enn (q : ℝ) (T : PlaneForest) (v : ℝ) : ENNReal :=
  evalS (wCoeff q T) v

lemma mCoeff_eq_L_enn (q : ℝ) (T : PlaneForest) (k : ℕ) :
    mCoeff q T k = L_enn (q * (1 - q)) k T := rfl

lemma evalS_mCoeff_eq_M_enn (q : ℝ) (T : PlaneForest) (v : ℝ) :
    evalS (mCoeff q T) v = M_enn (q * (1 - q)) v T := by
  unfold evalS mCoeff M_enn L_enn
  apply tsum_congr; intro k; rw [mul_comm]

private lemma pnode_size_pos (t : PNode) : 1 ≤ t.size := by
  cases t with | node cs => simp [PNode.size_node]

lemma fBlue_nil_nil : fBlue [] [] = 1 := by
  unfold fBlue
  have hall : allInterleavings 0 0 = [[]] := by simp [allInterleavings]
  have hsz : PlaneForest.size [] = 0 := rfl
  rw [hsz, hall]
  have hadm : AdmissibleBlue [] [] [] := by
    refine ⟨⟨rfl, rfl, ?_⟩, rfl⟩
    intro p₁; exact absurd p₁.isLt (by simp)
  simp [hadm]

lemma fBlue_nil_of_ne_nil {U : PlaneForest} (hne : U ≠ []) : fBlue [] U = 0 := by
  unfold fBlue
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro w _
  simp only [decide_eq_true_eq]
  intro ⟨⟨ht, hf, _⟩, he⟩
  have hnil : w = [] := eq_nil_of_count_true_zero_of_endsBlueOrNil ht he
  subst hnil
  simp only [List.count_nil] at hf
  cases U with
  | nil => exact absurd rfl hne
  | cons t ts =>
    have hpos : 1 ≤ t.size := pnode_size_pos t
    simp only [PlaneForest.size_cons] at hf
    omega

lemma fBlue_of_nil_right (T : PlaneForest) : fBlue T [] = 1 := by
  unfold fBlue
  have hU : PlaneForest.size [] = 0 := rfl
  rw [hU]
  have hrep : allInterleavings T.size 0 = [List.replicate T.size true] := by
    have hmem : ∀ w, w ∈ allInterleavings T.size 0 ↔ w = List.replicate T.size true := by
      intro w
      rw [mem_allInterleavings]
      constructor
      · rintro ⟨ht, hf⟩
        have hall : ∀ b ∈ w, b = true := by
          intro b hb
          cases b with
          | true => rfl
          | false =>
            have : 0 < w.count false := List.count_pos_iff.mpr hb
            omega
        have hlen : w.length = T.size := by
          have := List.length_eq_countP_add_countP (l := w) (· == true)
          have hcf : w.count false = w.countP (fun a => decide ¬(a == true) = true) := by
            rw [List.count_eq_countP]; apply List.countP_congr; intro b _; cases b <;> rfl
          rw [List.count_eq_countP] at ht
          omega
        exact List.eq_replicate_iff.mpr ⟨hlen, hall⟩
      · rintro rfl
        simp [List.count_replicate]
    have hnd := nodup_allInterleavings T.size 0
    cases hL : allInterleavings T.size 0 with
    | nil =>
      have := (hmem (List.replicate T.size true)).mpr rfl
      rw [hL] at this; cases this
    | cons a as =>
      have ha := (hmem a).mp (by rw [hL]; simp)
      subst ha
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb := (hmem b).mp (by rw [hL]; simp)
        subst hb; rw [hL] at hnd; simp at hnd
  rw [hrep]
  have hadm : AdmissibleBlue T [] (List.replicate T.size true) := by
    refine ⟨⟨by simp, by simp [List.count_replicate, show (true == false) = false by rfl], ?_⟩, ?_⟩
    · intro p₁ _ _ _ _ _ _ hw1
      have hw1' : (List.replicate T.size true)[p₁.val] = false := hw1
      simp only [List.getElem_replicate] at hw1'
      cases hw1'
    · unfold endsBlueOrNil
      rw [List.reverse_replicate]
      cases T.size <;> rfl
  simp [hadm]

lemma wCoeff_nil (q : ℝ) (k : ℕ) : wCoeff q [] k = if k = 0 then 1 else 0 := by
  unfold wCoeff
  split_ifs with hk
  · subst hk
    let e : Unit ≃ { U : PlaneForest // U.length = 0 } :=
      { toFun := fun _ => ⟨[], rfl⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨U, hU⟩ => Subtype.ext (List.eq_nil_of_length_eq_zero hU).symm }
    rw [← Equiv.tsum_eq e, tsum_fintype, Fintype.sum_unique]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [fBlue_nil_nil]
    simp
  · rw [tsum_eq_zero_iff]
    rintro ⟨U, hU⟩
    have hne : U ≠ [] := by intro h; subst h; simp at hU; exact hk hU.symm
    rw [fBlue_nil_of_ne_nil hne]; simp

lemma wCoeff_zero (q : ℝ) (T : PlaneForest) : wCoeff q T 0 = 1 := by
  unfold wCoeff
  let e : Unit ≃ { U : PlaneForest // U.length = 0 } :=
    { toFun := fun _ => ⟨[], rfl⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨U, hU⟩ => Subtype.ext (List.eq_nil_of_length_eq_zero hU).symm }
  rw [← Equiv.tsum_eq e, tsum_fintype, Fintype.sum_unique]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [fBlue_of_nil_right T]
  simp

lemma one_le_W_enn (q : ℝ) (T : PlaneForest) (v : ℝ) : 1 ≤ W_enn q T v := by
  unfold W_enn evalS
  have h0 := le_tsum (fun k => wCoeff q T k * ENNReal.ofReal v ^ k) 0
  simpa [wCoeff_zero] using h0


lemma postPaths_extendAt_anc (U : PlaneForest) (k : ℕ) (i j : ℕ)
    (hi : i < U.size) (hj : j < U.size) :
    isProperAnc ((postPaths (extendAt U k))[j]!) ((postPaths (extendAt U k))[i]!) =
      isProperAnc ((postPaths U)[j]!) ((postPaths U)[i]!) := by
  set A : PlaneForest := U.take (U.length - k)
  set B : PlaneForest := U.drop (U.length - k)
  have hAB : A ++ B = U := List.take_append_drop (U.length - k) U
  have hszU : U.size = A.size + B.size := by rw [← hAB, PlaneForest.size_append]
  have hU_post : postPaths U = postPathsForest 0 A ++ postPathsForest A.length B := by
    rw [← hAB]; unfold postPaths; rw [postPathsForest_append, zero_add]
  have hExt_post : postPaths (extendAt U k) =
      postPathsForest 0 A ++ (postPathsForest 0 B).map (A.length :: ·) ++ [[A.length]] := by
    unfold extendAt postPaths
    change postPathsForest 0 (A ++ [PNode.node B]) = _
    rw [postPathsForest_append, zero_add]
    simp [postPathsForest, postPathsNode, List.map_append, List.append_assoc]
  have hlenA : (postPathsForest 0 A).length = A.size := length_postPathsForest 0 A
  have hlenB0 : (postPathsForest 0 B).length = B.size := length_postPathsForest 0 B
  have hshiftB := postPathsForest_shift 0 A.length B
  rw [zero_add] at hshiftB
  have hget_lt : ∀ (m : ℕ) (hm : m < A.size),
      (postPaths (extendAt U k))[m]! = (postPathsForest 0 A)[m]'(by rw [hlenA]; exact hm) ∧
      (postPaths U)[m]! = (postPathsForest 0 A)[m]'(by rw [hlenA]; exact hm) := by
    intro m hm
    have hmA : m < (postPathsForest 0 A).length := by omega
    constructor
    · rw [hExt_post, List.append_assoc, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hmA, List.getElem?_eq_getElem hmA, Option.getD_some]
    · rw [hU_post, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hmA, List.getElem?_eq_getElem hmA, Option.getD_some]
  have hget_ge : ∀ (m : ℕ) (hm1 : A.size ≤ m) (hm2 : m < U.size),
      ∃ c r, (postPathsForest 0 B)[m - A.size]'(by rw [hlenB0]; omega) = c :: r ∧
        (postPaths (extendAt U k))[m]! = A.length :: c :: r ∧
        (postPaths U)[m]! = (c + A.length) :: r := by
    intro m hm1 hm2
    have hmB : m - A.size < (postPathsForest 0 B).length := by omega
    have hmem : (postPathsForest 0 B)[m - A.size]'hmB ∈ postPathsForest 0 B := List.getElem_mem hmB
    rcases postPathsForest_head_ge 0 B _ hmem with ⟨c, r, hcr, _⟩
    refine ⟨c, r, hcr, ?_, ?_⟩
    · rw [hExt_post, List.append_assoc, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlenA,
          List.getElem?_append_left (by simp [hlenB0]; omega),
          List.getElem?_eq_getElem (by simp [hlenB0]; omega), Option.getD_some,
          List.getElem_map, hcr]
    · rw [hU_post, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlenA, hshiftB,
          List.getElem?_eq_getElem (by simp [hlenB0]; omega), Option.getD_some,
          List.getElem_map, hcr]
  by_cases hiA : i < A.size
  · by_cases hjA : j < A.size
    · rw [(hget_lt i hiA).1, (hget_lt i hiA).2, (hget_lt j hjA).1, (hget_lt j hjA).2]
    · rcases hget_ge j (by omega) hj with ⟨cj, rj, _, hEj, hUj⟩
      have hmi : (postPathsForest 0 A)[i]'(by omega) ∈ postPathsForest 0 A := List.getElem_mem (by omega)
      rcases postPathsForest_head_lt 0 A _ hmi with ⟨ci, ri, hci, _, hci_lt⟩
      rw [(hget_lt i hiA).1, (hget_lt i hiA).2, hci, hEj, hUj]
      have hne1 : A.length ≠ ci := by omega
      have hne2 : cj + A.length ≠ ci := by omega
      have h1 : isProperAnc (A.length :: cj :: rj) (ci :: ri) = false := by
        cases h : isProperAnc (A.length :: cj :: rj) (ci :: ri)
        · rfl
        · exfalso; exact hne1 ((isProperAnc_cons_iff _ _ _ _).mp h).1
      have h2 : isProperAnc ((cj + A.length) :: rj) (ci :: ri) = false := by
        cases h : isProperAnc ((cj + A.length) :: rj) (ci :: ri)
        · rfl
        · exfalso; exact hne2 ((isProperAnc_cons_iff _ _ _ _).mp h).1
      rw [h1, h2]
  · by_cases hjA : j < A.size
    · rcases hget_ge i (by omega) hi with ⟨ci, ri, _, hEi, hUi⟩
      have hmj : (postPathsForest 0 A)[j]'(by omega) ∈ postPathsForest 0 A := List.getElem_mem (by omega)
      rcases postPathsForest_head_lt 0 A _ hmj with ⟨cj, rj, hcj, _, hcj_lt⟩
      rw [(hget_lt j hjA).1, (hget_lt j hjA).2, hcj, hEi, hUi]
      have hne1 : cj ≠ A.length := by omega
      have hne2 : cj ≠ ci + A.length := by omega
      have h1 : isProperAnc (cj :: rj) (A.length :: ci :: ri) = false := by
        cases h : isProperAnc (cj :: rj) (A.length :: ci :: ri)
        · rfl
        · exfalso; exact hne1 ((isProperAnc_cons_iff _ _ _ _).mp h).1
      have h2 : isProperAnc (cj :: rj) ((ci + A.length) :: ri) = false := by
        cases h : isProperAnc (cj :: rj) ((ci + A.length) :: ri)
        · rfl
        · exfalso; exact hne2 ((isProperAnc_cons_iff _ _ _ _).mp h).1
      rw [h1, h2]
    · rcases hget_ge i (by omega) hi with ⟨ci, ri, _, hEi, hUi⟩
      rcases hget_ge j (by omega) hj with ⟨cj, rj, _, hEj, hUj⟩
      rw [hEi, hUi, hEj, hUj]
      apply Bool.eq_iff_iff.mpr
      rw [isProperAnc_cons_iff, isProperAnc_cons_iff, isProperAnc_cons_iff]
      simp only [true_and]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨heq, h⟩; exact ⟨by omega, h⟩

lemma postPaths_extendsN_anc {s : ℕ} {U₁ U : PlaneForest} (h : ExtendsN s U₁ U)
    {i j : ℕ} (hi : i < U₁.size) (hj : j < U₁.size) :
    isProperAnc ((postPaths U)[j]!) ((postPaths U)[i]!) =
      isProperAnc ((postPaths U₁)[j]!) ((postPaths U₁)[i]!) := by
  induction h with
  | zero => rfl
  | @succ s U₁ U'' U' hprev hstep ih =>
    rcases hstep with ⟨k, _, rfl⟩
    have hsz : U₁.size ≤ U''.size := by rw [extendsN_size hprev]; omega
    rw [postPaths_extendAt_anc U'' k i j (by omega) (by omega), ih hi hj]


lemma admissible_append_false_iff {a : ℕ} {T U₁ U : PlaneForest} (hE : ExtendsN a U₁ U)
    {w' : List Bool} (he : endsBlueOrNil w' = true) :
    Admissible T U (w' ++ List.replicate a false) ↔ AdmissibleBlue T U₁ w' := by
  have hsz : U.size = U₁.size + a := extendsN_size hE
  constructor
  · intro ⟨ht, hf, hquad⟩
    simp only [List.count_append, List.count_replicate, show (false == true) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ht
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hf
    have hf' : w'.count false = U₁.size := by omega
    refine ⟨⟨ht, hf', ?_⟩, he⟩
    intro p₁ p₂ p₃ p₄ h12 h23 h34 hw1 hw2 hw3 hw4 ⟨hancU, hancT⟩
    have hlen : w'.length ≤ (w' ++ List.replicate a false).length := by simp
    let q₁ : Fin (w' ++ List.replicate a false).length := ⟨p₁.val, lt_of_lt_of_le p₁.isLt hlen⟩
    let q₂ : Fin (w' ++ List.replicate a false).length := ⟨p₂.val, lt_of_lt_of_le p₂.isLt hlen⟩
    let q₃ : Fin (w' ++ List.replicate a false).length := ⟨p₃.val, lt_of_lt_of_le p₃.isLt hlen⟩
    let q₄ : Fin (w' ++ List.replicate a false).length := ⟨p₄.val, lt_of_lt_of_le p₄.isLt hlen⟩
    have htake : ∀ (p : Fin w'.length), (w' ++ List.replicate a false).take p.val = w'.take p.val := fun p =>
      List.take_append_of_le_length (le_of_lt p.isLt)
    have hcnt_lt : ∀ (p : Fin w'.length), w'[p] = false → (w'.take p.val).count false < U₁.size := by
      intro p hwp
      have h1 := count_take_add_drop false w' p.val
      have hwp' : w'[p.val] = false := hwp
      have h2 : w'.drop p.val = false :: w'.drop (p.val + 1) := by
        rw [List.drop_eq_getElem_cons p.isLt, hwp']
      rw [h2, List.count_cons_self] at h1; omega
    have hancU' : isProperAnc ((postPaths U)[((w' ++ List.replicate a false).take q₃.val).count false]!)
        ((postPaths U)[((w' ++ List.replicate a false).take q₁.val).count false]!) = true := by
      rw [htake p₃, htake p₁, postPaths_extendsN_anc hE (hcnt_lt p₁ hw1) (hcnt_lt p₃ hw3)]
      exact hancU
    have hancT' : isProperAnc ((prePaths T)[((w' ++ List.replicate a false).take q₂.val).count true]!)
        ((prePaths T)[((w' ++ List.replicate a false).take q₄.val).count true]!) = true := by
      rw [htake p₂, htake p₄]; exact hancT
    have hgetL : ∀ (p : Fin w'.length), (w' ++ List.replicate a false)[p.val]'(lt_of_lt_of_le p.isLt hlen) = w'[p] := fun p =>
      List.getElem_append_left p.isLt
    exact hquad q₁ q₂ q₃ q₄ h12 h23 h34
      ((hgetL p₁).trans hw1) ((hgetL p₂).trans hw2) ((hgetL p₃).trans hw3) ((hgetL p₄).trans hw4)
      ⟨hancU', hancT'⟩
  · intro ⟨⟨ht, hf, hquad⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.count_append, List.count_replicate, show (false == true) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ht
    · simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte, hf, hsz]
    · intro q₁ q₂ q₃ q₄ h12 h23 h34 hq1 hq2 hq3 hq4 ⟨hancU, hancT⟩
      have hq4_lt : q₄.val < w'.length := by
        by_contra hge
        have hge' : w'.length ≤ q₄.val := by omega
        have hval : (w' ++ List.replicate a false)[q₄] = false := by
          simp [List.getElem_append_right hge']
        exact absurd (hq4.symm.trans hval) (by decide)
      let p₁ : Fin w'.length := ⟨q₁.val, by omega⟩
      let p₂ : Fin w'.length := ⟨q₂.val, by omega⟩
      let p₃ : Fin w'.length := ⟨q₃.val, by omega⟩
      let p₄ : Fin w'.length := ⟨q₄.val, hq4_lt⟩
      have htake : ∀ (p : Fin w'.length), (w' ++ List.replicate a false).take p.val = w'.take p.val := fun p =>
        List.take_append_of_le_length (le_of_lt p.isLt)
      have hp1 : w'[p₁] = false := by simpa [p₁, List.getElem_append_left p₁.isLt] using hq1
      have hp2 : w'[p₂] = true := by simpa [p₂, List.getElem_append_left p₂.isLt] using hq2
      have hp3 : w'[p₃] = false := by simpa [p₃, List.getElem_append_left p₃.isLt] using hq3
      have hp4 : w'[p₄] = true := by simpa [p₄, List.getElem_append_left p₄.isLt] using hq4
      have hcnt_lt : ∀ (p : Fin w'.length), w'[p] = false → (w'.take p.val).count false < U₁.size := by
        intro p hwp
        have h1 := count_take_add_drop false w' p.val
        have hwp' : w'[p.val] = false := hwp
        have h2 : w'.drop p.val = false :: w'.drop (p.val + 1) := by
          rw [List.drop_eq_getElem_cons p.isLt, hwp']
        rw [h2, List.count_cons_self] at h1; omega
      have hancU' : isProperAnc ((postPaths U₁)[(w'.take p₃.val).count false]!)
          ((postPaths U₁)[(w'.take p₁.val).count false]!) = true := by
        rw [← postPaths_extendsN_anc hE (hcnt_lt p₁ hp1) (hcnt_lt p₃ hp3), ← htake p₃, ← htake p₁]
        exact hancU
      have hancT' : isProperAnc ((prePaths T)[(w'.take p₂.val).count true]!)
          ((prePaths T)[(w'.take p₄.val).count true]!) = true := by
        rw [← htake p₂, ← htake p₄]; exact hancT
      exact hquad p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancU', hancT'⟩

lemma f_eq_sum_fBlue (T U : PlaneForest) :
    f T U = ∑ a ∈ Finset.range (U.size + 1), fBlue T (stripLast^[a] U) := by
  unfold f
  set L := (allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))
  have hbound : ∀ w ∈ L, countTrailingFalse w < U.size + 1 := by
    intro w hw
    rw [List.mem_filter] at hw
    have hcnt := (mem_allInterleavings _ _ _).mp hw.1
    have hsp := stripTrailingFalse_append_replicate w
    have hcf := congrArg (List.count false) hsp
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hcf
    omega
  have hpart : ∀ (M : List (List Bool)), (∀ w ∈ M, countTrailingFalse w < U.size + 1) →
      M.length = ∑ a ∈ Finset.range (U.size + 1), (M.filter (fun w => countTrailingFalse w == a)).length := by
    intro M hM
    induction M with
    | nil => simp
    | cons x xs ih =>
      have hx : countTrailingFalse x < U.size + 1 := hM x (by simp)
      have hxs : ∀ w ∈ xs, countTrailingFalse w < U.size + 1 := fun w hw => hM w (by simp [hw])
      simp only [List.length_cons, ih hxs]
      have hstep : ∑ a ∈ Finset.range (U.size + 1), ((x :: xs).filter (fun w => countTrailingFalse w == a)).length =
          1 + ∑ a ∈ Finset.range (U.size + 1), (xs.filter (fun w => countTrailingFalse w == a)).length := by
        have hterm : ∀ a ∈ Finset.range (U.size + 1),
            ((x :: xs).filter (fun w => countTrailingFalse w == a)).length =
            (if a = countTrailingFalse x then 1 else 0) + (xs.filter (fun w => countTrailingFalse w == a)).length := by
          intro a _
          by_cases ha : a = countTrailingFalse x
          · subst ha; simp; omega
          · have hne : (countTrailingFalse x == a) = false := beq_false_of_ne (Ne.symm ha)
            simp [ha, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' (Finset.range (U.size + 1)) (countTrailingFalse x)]
        simp [Finset.mem_range, hx]
      omega
  rw [hpart L hbound]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.mem_range] at ha
  have ha_le : a ≤ U.size := by omega
  have hE : ExtendsN a (stripLast^[a] U) U := extendsN_stripLast_iterate a U ha_le
  have hsz : (stripLast^[a] U).size + a = U.size := (extendsN_size hE).symm
  set L1 := L.filter (fun w => countTrailingFalse w == a)
  set L2 := (allInterleavings T.size (stripLast^[a] U).size).filter (fun w' => decide (AdmissibleBlue T (stripLast^[a] U) w'))
  change L1.length = L2.length
  have hnd1 : L1.Nodup := ((nodup_allInterleavings T.size U.size).filter _).filter _
  have hnd2 : L2.Nodup := (nodup_allInterleavings T.size (stripLast^[a] U).size).filter _
  apply le_antisymm
  · have hsub : L1.map stripTrailingFalse ⊆ L2 := by
      intro w' hw'
      rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
      simp only [L1, L, List.mem_filter, beq_iff_eq, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨_, hadm⟩, hct⟩
      have hsp : stripTrailingFalse w ++ List.replicate a false = w := by
        rw [← hct]; exact stripTrailingFalse_append_replicate w
      rw [← hsp] at hadm
      have hadmB : AdmissibleBlue T (stripLast^[a] U) (stripTrailingFalse w) :=
        (admissible_append_false_iff hE (endsBlueOrNil_stripTrailingFalse w)).mp hadm
      simp only [L2, List.mem_filter, mem_allInterleavings, decide_eq_true_eq]
      exact ⟨⟨hadmB.1.1, hadmB.1.2.1⟩, hadmB⟩
    have hinj : (L1.map stripTrailingFalse).Nodup := by
      refine hnd1.map_on ?_
      intro w₁ hw₁ w₂ hw₂ heq
      simp only [L1, List.mem_filter, beq_iff_eq] at hw₁ hw₂
      rw [← stripTrailingFalse_append_replicate w₁, ← stripTrailingFalse_append_replicate w₂,
          hw₁.2, hw₂.2, heq]
    simpa using (List.subperm_of_subset hinj hsub).length_le
  · have hsub : L2.map (fun w' => w' ++ List.replicate a false) ⊆ L1 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
      simp only [L2, List.mem_filter, decide_eq_true_eq] at hw'
      have hadm : Admissible T U (w' ++ List.replicate a false) :=
        (admissible_append_false_iff hE hw'.2.2).mpr hw'.2
      simp only [L1, L, List.mem_filter, mem_allInterleavings, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨hadm.1, hadm.2.1⟩, hadm⟩, countTrailingFalse_append_false_replicate hw'.2.2 a⟩
    have hinj : (L2.map (fun w' => w' ++ List.replicate a false)).Nodup := by
      refine hnd2.map ?_
      intro w₁ w₂ heq; exact List.append_cancel_right heq
    simpa using (List.subperm_of_subset hinj hsub).length_le

theorem mCoeff_eq_R_coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (T : PlaneForest) (l : ℕ) :
    mCoeff q T l = R_coeff q (wCoeff q T) l := by
  unfold mCoeff
  set t : ℝ := q * (1 - q)
  have hstep1 : ∀ U : { U : PlaneForest // U.length = l },
      ENNReal.ofReal t ^ U.1.size * (f T U.1 : ENNReal) =
      ∑' a : Fin (U.1.size + 1), ENNReal.ofReal t ^ U.1.size * (fBlue T (stripLast^[a.val] U.1) : ENNReal) := by
    intro U
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun a => ENNReal.ofReal t ^ U.1.size * (fBlue T (stripLast^[a] U.1) : ENNReal)) (U.1.size + 1),
        ← Finset.mul_sum, f_eq_sum_fBlue T U.1, Nat.cast_sum]
  simp_rw [hstep1]
  rw [← tsum_sigma' (f := fun p : Σ U : { U : PlaneForest // U.length = l }, Fin (U.1.size + 1) =>
      ENNReal.ofReal t ^ p.1.1.size * (fBlue T (stripLast^[p.2.val] p.1.1) : ENNReal))]
  let e : (Σ U : { U : PlaneForest // U.length = l }, Fin (U.1.size + 1)) ≃
      (Σ U₁ : PlaneForest, { U : PlaneForest // Extends U₁ U ∧ U.length = l }) :=
    { toFun := fun ⟨U, a⟩ => ⟨stripLast^[a.val] U.1, ⟨U.1, ⟨a.val, extendsN_stripLast_iterate a.val U.1 (by omega)⟩, U.2⟩⟩
      invFun := fun ⟨U₁, ⟨U, hE, hl⟩⟩ =>
        ⟨⟨U, hl⟩, ⟨U.size - U₁.size, by
          rcases hE with ⟨s, hs⟩
          have := extendsN_size hs; dsimp only; omega⟩⟩
      left_inv := fun ⟨⟨U, hl⟩, a⟩ => by
        have ha_lt : a.val < U.size + 1 := a.isLt
        have hE := extendsN_stripLast_iterate a.val U (by omega)
        have hsz := extendsN_size hE
        refine Sigma.ext rfl ?_
        exact heq_of_eq (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨U₁, ⟨U, hE, hl⟩⟩ => by
        rcases hE with ⟨s, hs⟩
        have hsz := extendsN_size hs
        have hs_eq : U.size - U₁.size = s := by omega
        have hU1 : stripLast^[U.size - U₁.size] U = U₁ := by
          rw [hs_eq]; exact (extendsN_eq_stripLast_iterate hs).symm
        refine Sigma.ext hU1 ?_
        have hheq : ∀ {A B : PlaneForest} (h : A = B) {p₁ : Extends A U ∧ U.length = l}
            {p₂ : Extends B U ∧ U.length = l},
            (⟨U, p₁⟩ : { U // Extends A U ∧ U.length = l }) ≍ (⟨U, p₂⟩ : { U // Extends B U ∧ U.length = l }) := by
          intro A B h p₁ p₂; subst h; rfl
        exact hheq hU1 }
  rw [← Equiv.tsum_eq e.symm, tsum_sigma']
  have hinner : ∀ U₁ : PlaneForest,
      (∑' U : { U : PlaneForest // Extends U₁ U ∧ U.length = l },
        ENNReal.ofReal t ^ (e.symm ⟨U₁, U⟩).1.1.size *
          (fBlue T (stripLast^[(e.symm ⟨U₁, U⟩).2.val] (e.symm ⟨U₁, U⟩).1.1) : ENNReal)) =
      ENNReal.ofReal t ^ U₁.size * (fBlue T U₁ : ENNReal) * extWeight q U₁.length l := by
    intro U₁
    rw [← tsum_extends_eq_extWeight hq0 hq1 U₁ l, ← ENNReal.tsum_mul_left]
    apply tsum_congr; rintro ⟨U, hE, hl⟩
    dsimp only [e, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
    rcases hE with ⟨s, hs⟩
    have hsz := extendsN_size hs
    have hs_eq : U.size - U₁.size = s := by omega
    have hU1 : stripLast^[U.size - U₁.size] U = U₁ := by
      rw [hs_eq]; exact (extendsN_eq_stripLast_iterate hs).symm
    rw [hU1]
    have hpow : ENNReal.ofReal t ^ U.size = ENNReal.ofReal t ^ U₁.size * ENNReal.ofReal t ^ (U.size - U₁.size) := by
      rw [← pow_add, show U₁.size + (U.size - U₁.size) = U.size by omega]
    rw [hpow]; dsimp only [t]; ring
  simp_rw [hinner]
  let e2 : (Σ j : ℕ, { U₁ : PlaneForest // U₁.length = j }) ≃ PlaneForest :=
    { toFun := fun ⟨_, U₁⟩ => U₁.1
      invFun := fun U₁ => ⟨U₁.length, ⟨U₁, rfl⟩⟩
      left_inv := fun ⟨j, ⟨U₁, hj⟩⟩ => by subst hj; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq e2, tsum_sigma']
  unfold R_coeff wCoeff
  apply tsum_congr; intro j
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr; rintro ⟨U₁, hj⟩
  dsimp only [e2, Equiv.coe_fn_mk]
  rw [hj]

theorem M_enn_eq_evalS_R_coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (T : PlaneForest) (v : ℝ) :
    M_enn (q * (1 - q)) v T = evalS (R_coeff q (wCoeff q T)) v := by
  rw [← evalS_mCoeff_eq_M_enn]
  unfold evalS
  apply tsum_congr; intro l
  rw [mCoeff_eq_R_coeff hq0 hq1 T l]

lemma W_enn_le_M_enn (q : ℝ) (T : PlaneForest) (v : ℝ) : W_enn q T v ≤ M_enn (q * (1 - q)) v T := by
  rw [← evalS_mCoeff_eq_M_enn]
  unfold W_enn evalS wCoeff mCoeff
  apply tsum_le_tsum; intro k
  refine mul_le_mul_of_nonneg_right (tsum_le_tsum fun ⟨U, _⟩ => ?_) zero_le
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hle : fBlue T U ≤ f T U := by
    unfold fBlue f
    have hsub : ((allInterleavings T.size U.size).filter (fun w => decide (AdmissibleBlue T U w))) ⊆
        ((allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))) := by
      intro w hw; simp only [List.mem_filter, decide_eq_true_eq] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
    exact (List.subperm_of_subset ((nodup_allInterleavings _ _).filter _) hsub).length_le
  exact_mod_cast hle


lemma prePaths_appendNode (L C : PlaneForest) :
    prePaths (L.appendNode C) = prePaths L ++ [[L.length]] ++ (prePaths C).map (L.length :: ·) := by
  unfold prePaths PlaneForest.appendNode
  rw [prePathsForest_append, zero_add]
  simp [prePathsForest, prePathsNode, List.append_assoc]

lemma postPaths_append_anc (U₁ U₂ : PlaneForest) (i j : ℕ)
    (hi : i < (U₁ ++ U₂).size) (hj : j < (U₁ ++ U₂).size) :
    (i < U₁.size → j < U₁.size →
      isProperAnc ((postPaths (U₁ ++ U₂))[j]!) ((postPaths (U₁ ++ U₂))[i]!) =
        isProperAnc ((postPaths U₁)[j]!) ((postPaths U₁)[i]!)) ∧
    (U₁.size ≤ i → U₁.size ≤ j →
      isProperAnc ((postPaths (U₁ ++ U₂))[j]!) ((postPaths (U₁ ++ U₂))[i]!) =
        isProperAnc ((postPaths U₂)[j - U₁.size]!) ((postPaths U₂)[i - U₁.size]!)) ∧
    (i < U₁.size → U₁.size ≤ j →
      isProperAnc ((postPaths (U₁ ++ U₂))[j]!) ((postPaths (U₁ ++ U₂))[i]!) = false) := by
  have hpost : postPaths (U₁ ++ U₂) = postPathsForest 0 U₁ ++ postPathsForest U₁.length U₂ := by
    unfold postPaths; rw [postPathsForest_append, zero_add]
  have hlen1 : (postPathsForest 0 U₁).length = U₁.size := length_postPathsForest 0 U₁
  have hlen2 : (postPathsForest 0 U₂).length = U₂.size := length_postPathsForest 0 U₂
  have hsz : (U₁ ++ U₂).size = U₁.size + U₂.size := PlaneForest.size_append U₁ U₂
  have hshift := postPathsForest_shift 0 U₁.length U₂
  rw [zero_add] at hshift
  have hget1 : ∀ m, m < U₁.size → (postPaths (U₁ ++ U₂))[m]! = (postPaths U₁)[m]! := by
    intro m hm
    unfold postPaths
    rw [postPathsForest_append, zero_add, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
  have hget2 : ∀ m, U₁.size ≤ m → m < (U₁ ++ U₂).size →
      ∃ c r, (postPaths U₂)[m - U₁.size]! = c :: r ∧
        (postPaths (U₁ ++ U₂))[m]! = (c + U₁.length) :: r := by
    intro m hm1 hm2
    have hlt2 : m - U₁.size < (postPathsForest 0 U₂).length := by omega
    have hmem := List.getElem_mem hlt2
    rcases postPathsForest_head_ge 0 U₂ _ hmem with ⟨c, r, hcr, _⟩
    refine ⟨c, r, ?_, ?_⟩
    · unfold postPaths
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some, hcr]
    · rw [hpost, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
          hlen1, hshift, List.getElem?_eq_getElem (by simp [hlen2]; omega), Option.getD_some,
          List.getElem_map, hcr]
  refine ⟨fun hi1 hj1 => by rw [hget1 i hi1, hget1 j hj1], fun hi2 hj2 => ?_, fun hi1 hj2 => ?_⟩
  · rcases hget2 i hi2 hi with ⟨ci, ri, hUi, hABi⟩
    rcases hget2 j hj2 hj with ⟨cj, rj, hUj, hABj⟩
    rw [hUi, hUj, hABi, hABj]
    apply Bool.eq_iff_iff.mpr
    rw [isProperAnc_cons_iff, isProperAnc_cons_iff]
    constructor
    · rintro ⟨heq, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rcases hget2 j hj2 hj with ⟨cj, rj, _, hABj⟩
    have hlt1 : i < (postPathsForest 0 U₁).length := by omega
    rcases postPathsForest_head_lt 0 U₁ _ (List.getElem_mem hlt1) with ⟨ci, ri, hci, _, hci_lt⟩
    have hABi : (postPaths (U₁ ++ U₂))[i]! = ci :: ri := by
      rw [hget1 i hi1]; unfold postPaths
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some, hci]
    rw [hABi, hABj]
    cases h : isProperAnc ((cj + U₁.length) :: rj) (ci :: ri)
    · rfl
    · exfalso; have := ((isProperAnc_cons_iff _ _ _ _).mp h).1; omega

lemma exists_take_size_of_no_cross_anc : ∀ (U : PlaneForest) (n₁ : ℕ), n₁ ≤ U.size →
    (∀ i j, i < n₁ → n₁ ≤ j → j < U.size →
      isProperAnc ((postPaths U)[j]!) ((postPaths U)[i]!) = false) →
    ∃ k ≤ U.length, PlaneForest.size (U.take k) = n₁
  | [], n₁, hn, _ => ⟨0, le_refl _, by simp [PlaneForest.size_nil] at hn ⊢; omega⟩
  | t :: ts, n₁, hn, hno => by
    by_cases h0 : n₁ = 0
    · exact ⟨0, Nat.zero_le _, by simp [PlaneForest.size_nil, h0]⟩
    · by_cases hge : t.size ≤ n₁
      · have hno_ts : ∀ i j, i < n₁ - t.size → n₁ - t.size ≤ j → j < PlaneForest.size ts →
            isProperAnc ((postPaths ts)[j]!) ((postPaths ts)[i]!) = false := by
          intro i j hi hj1 hj2
          have hcat : t :: ts = [t] ++ ts := rfl
          have hsz1 : PlaneForest.size [t] = t.size := by simp [PlaneForest.size_cons, PlaneForest.size_nil]
          have hsz2 : PlaneForest.size ([t] ++ ts) = t.size + PlaneForest.size ts := by
            rw [PlaneForest.size_append, hsz1]
          have hanc := (postPaths_append_anc [t] ts (i + t.size) (j + t.size) (by omega) (by omega)).2.1
            (by omega) (by omega)
          have hfalse := hno (i + t.size) (j + t.size) (by omega) (by omega) (by rw [PlaneForest.size_cons]; omega)
          rw [hcat] at hfalse
          rw [hfalse] at hanc
          simpa [hsz1] using hanc.symm
        rcases exists_take_size_of_no_cross_anc ts (n₁ - t.size) (by rw [PlaneForest.size_cons] at hn; omega) hno_ts with
          ⟨k, hk, hksz⟩
        exact ⟨k + 1, by simp; omega, by simp only [List.take_succ_cons, PlaneForest.size_cons, hksz]; omega⟩
      ·
        exfalso
        have hlt_t : n₁ < t.size := by omega
        have hpos_n1 : 0 < n₁ := by omega
        have hfalse := hno 0 (t.size - 1) hpos_n1 (by omega) (by rw [PlaneForest.size_cons]; omega)
        cases t with
        | node cs =>
          have hcs_pos : 0 < PlaneForest.size cs := by simp only [PNode.size_node] at hlt_t; omega
          have hpost : postPaths (PNode.node cs :: ts) =
              ((postPathsForest 0 cs).map (0 :: ·) ++ [[0]]) ++ postPathsForest 1 ts := by
            unfold postPaths
            simp [postPathsForest, postPathsNode, List.map_append]
          have hlen_cs : ((postPathsForest 0 cs).map (0 :: ·)).length = PlaneForest.size cs := by
            simp [length_postPathsForest]
          have h0_eq : (postPaths (PNode.node cs :: ts))[0]! =
              0 :: (postPathsForest 0 cs)[0]'(by rw [length_postPathsForest]; omega) := by
            rw [hpost, List.append_assoc, List.getElem!_eq_getElem?_getD,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
                Option.getD_some, List.getElem_map]
          have hroot_eq : (postPaths (PNode.node cs :: ts))[(PNode.node cs).size - 1]! = [0] := by
            have hidx : (PNode.node cs).size - 1 = PlaneForest.size cs := by simp [PNode.size_node]
            rw [hidx, hpost, List.append_assoc, List.getElem!_eq_getElem?_getD,
                List.getElem?_append_right (by omega), hlen_cs, Nat.sub_self]
            rfl
          rw [h0_eq, hroot_eq] at hfalse
          have hmem := List.getElem_mem (l := postPathsForest 0 cs) (n := 0) (by rw [length_postPathsForest]; omega)
          rcases postPathsForest_head_ge 0 cs _ hmem with ⟨c, r, hcr, _⟩
          rw [hcr] at hfalse
          simp [isProperAnc] at hfalse

lemma take_size_strictMono (U : PlaneForest) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ U.length) (hk₂ : k₂ ≤ U.length)
    (heq : PlaneForest.size (U.take k₁) = PlaneForest.size (U.take k₂)) :
    k₁ = k₂ := by
  induction U generalizing k₁ k₂ with
  | nil => simp at hk₁ hk₂; omega
  | cons t ts ih =>
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => rfl
      | succ k₂ =>
        simp only [List.take_zero, List.take_succ_cons, PlaneForest.size_nil, PlaneForest.size_cons] at heq
        have := pnode_size_pos t; omega
    | succ k₁ =>
      cases k₂ with
      | zero =>
        simp only [List.take_zero, List.take_succ_cons, PlaneForest.size_nil, PlaneForest.size_cons] at heq
        have := pnode_size_pos t; omega
      | succ k₂ =>
        simp only [List.take_succ_cons, PlaneForest.size_cons] at heq
        simp only [List.length_cons] at hk₁ hk₂
        congr 1; exact ih (by omega) (by omega) (by omega)

def splitAtNthTrue : ℕ → List Bool → List Bool × List Bool
  | _, [] => ([], [])
  | n, true :: bs =>
    match n with
    | 0 => ([], bs)
    | m + 1 =>
      let p := splitAtNthTrue m bs
      (true :: p.1, p.2)
  | n, false :: bs =>
    let p := splitAtNthTrue n bs
    (false :: p.1, p.2)

lemma splitAtNthTrue_spec : ∀ (n : ℕ) (w : List Bool), n < w.count true →
    let p := splitAtNthTrue n w
    w = p.1 ++ [true] ++ p.2 ∧ p.1.count true = n
  | n, [], h => by simp at h
  | 0, true :: bs, _ => ⟨rfl, rfl⟩
  | m + 1, true :: bs, h => by
    simp only [List.count_cons_self] at h
    have ih := splitAtNthTrue_spec m bs (by omega)
    dsimp only at ih
    simp only [splitAtNthTrue, List.cons_append, List.count_cons_self]
    exact ⟨congrArg (true :: ·) ih.1, by omega⟩
  | n, false :: bs, h => by
    simp only [List.count_cons_of_ne (by decide : false ≠ true)] at h
    have ih := splitAtNthTrue_spec n bs h
    dsimp only at ih
    simp only [splitAtNthTrue, List.cons_append, List.count_cons_of_ne (by decide : false ≠ true)]
    exact ⟨congrArg (false :: ·) ih.1, ih.2⟩

lemma splitAtNthTrue_append_true (w₁ w₂ : List Bool) :
    splitAtNthTrue (w₁.count true) (w₁ ++ [true] ++ w₂) = (w₁, w₂) := by
  induction w₁ with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [List.count_cons_self, List.cons_append, splitAtNthTrue, ih]
    | false =>
      simp only [List.count_cons_of_ne (by decide : false ≠ true), List.cons_append, splitAtNthTrue, ih]

lemma exists_nth_false : ∀ (w : List Bool) (k : ℕ), k < w.count false →
    ∃ p : Fin w.length, w[p] = false ∧ (w.take p.val).count false = k
  | [], _, h => by simp at h
  | true :: bs, k, h => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at h
    rcases exists_nth_false bs k h with ⟨p, hp, hcnt⟩
    refine ⟨⟨p.val + 1, by simp⟩, hp, ?_⟩
    simpa [List.take_succ_cons, List.count_cons_of_ne (by decide : true ≠ false)] using hcnt
  | false :: bs, k, h => by
    cases k with
    | zero => exact ⟨⟨0, by simp⟩, rfl, rfl⟩
    | succ k =>
      simp only [List.count_cons_self] at h
      rcases exists_nth_false bs k (by omega) with ⟨p, hp, hcnt⟩
      refine ⟨⟨p.val + 1, by simp⟩, hp, ?_⟩
      simp [List.take_succ_cons, List.count_cons_self, hcnt]

private lemma getElem_append_true_left (w₁ w₂ : List Bool) {m : ℕ} (hm : m < w₁.length) :
    (w₁ ++ [true] ++ w₂)[m]'(by simp; omega) = w₁[m] := by
  have h1 : m < (w₁ ++ [true]).length := by simp; omega
  rw [List.getElem_append_left h1, List.getElem_append_left hm]

private lemma getElem_append_true_mid (w₁ w₂ : List Bool) :
    (w₁ ++ [true] ++ w₂)[w₁.length]'(by simp) = true := by
  have h1 : w₁.length < (w₁ ++ [true]).length := by simp
  rw [List.getElem_append_left h1, List.getElem_append_right (le_refl _)]
  simp

private lemma getElem_append_true_right (w₁ w₂ : List Bool) {m : ℕ} (hm : m < w₂.length) :
    (w₁ ++ [true] ++ w₂)[w₁.length + 1 + m]'(by simp; omega) = w₂[m] := by
  have h1 : (w₁ ++ [true]).length ≤ w₁.length + 1 + m := by simp
  rw [List.getElem_append_right h1]
  congr 1; simp

private lemma take_append_true_right (w₁ w₂ : List Bool) (m : ℕ) :
    (w₁ ++ [true] ++ w₂).take (w₁.length + 1 + m) = (w₁ ++ [true]) ++ w₂.take m := by
  rw [List.take_append, List.take_of_length_le (by simp),
      show w₁.length + 1 + m - (w₁ ++ [true]).length = m by simp]

lemma prePaths_appendNode_anc (L C : PlaneForest) (i j : ℕ)
    (hi : i < (L.appendNode C).size) (hj : j < (L.appendNode C).size) :
    (i < L.size → j < L.size →
      isProperAnc ((prePaths (L.appendNode C))[i]!) ((prePaths (L.appendNode C))[j]!) =
        isProperAnc ((prePaths L)[i]!) ((prePaths L)[j]!)) ∧
    (i < L.size → L.size ≤ j →
      isProperAnc ((prePaths (L.appendNode C))[i]!) ((prePaths (L.appendNode C))[j]!) = false) ∧
    (i = L.size → L.size < j →
      isProperAnc ((prePaths (L.appendNode C))[i]!) ((prePaths (L.appendNode C))[j]!) = true) ∧
    (L.size < i → L.size < j →
      isProperAnc ((prePaths (L.appendNode C))[i]!) ((prePaths (L.appendNode C))[j]!) =
        isProperAnc ((prePaths C)[i - L.size - 1]!) ((prePaths C)[j - L.size - 1]!)) := by
  have hTsz : (L.appendNode C).size = L.size + 1 + C.size := PlaneForest.size_appendNode L C
  have hpreT := prePaths_appendNode L C
  have hlenL : (prePaths L).length = L.size := length_prePaths L
  have hlenC : (prePaths C).length = C.size := length_prePaths C
  have hpre_lt : ∀ m, m < L.size → (prePaths (L.appendNode C))[m]! = (prePaths L)[m]! := by
    intro m hm
    rw [hpreT, List.append_assoc, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
  have hpre_eq : (prePaths (L.appendNode C))[L.size]! = [L.length] := by
    rw [hpreT, List.append_assoc, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlenL, Nat.sub_self]; rfl
  have hpre_gt : ∀ m, L.size < m → m < (L.appendNode C).size →
      (prePaths (L.appendNode C))[m]! = L.length :: (prePaths C)[m - L.size - 1]! := by
    intro m hm1 hm2
    have hltC : m - L.size - 1 < (prePaths C).length := by omega
    rw [hpreT, List.append_assoc, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlenL, List.singleton_append]
    have hsub : m - L.size = (m - L.size - 1) + 1 := by omega
    conv_lhs => rw [hsub]
    rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp [hltC]), Option.getD_some,
        List.getElem_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltC, Option.getD_some]
  refine ⟨fun hi1 hj1 => by rw [hpre_lt i hi1, hpre_lt j hj1], fun hi1 hj2 => ?_, fun hi2 hj2 => ?_, fun hi2 hj2 => ?_⟩
  · have hlti : i < (prePathsForest 0 L).length := by rw [length_prePathsForest]; exact hi1
    rcases prePathsForest_head_lt 0 L _ (List.getElem_mem hlti) with ⟨ci, ri, hci, _, hci_lt⟩
    have hpi : (prePaths (L.appendNode C))[i]! = ci :: ri := by
      rw [hpre_lt i hi1]; unfold prePaths
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlti, Option.getD_some, hci]
    rw [hpi]
    by_cases hjeq : j = L.size
    · subst hjeq; rw [hpre_eq]
      cases h : isProperAnc (ci :: ri) [L.length]
      · rfl
      · exfalso; have := ((isProperAnc_cons_iff _ _ _ _).mp h).1; omega
    · rw [hpre_gt j (by omega) hj]
      cases h : isProperAnc (ci :: ri) (L.length :: (prePaths C)[j - L.size - 1]!)
      · rfl
      · exfalso; have := ((isProperAnc_cons_iff _ _ _ _).mp h).1; omega
  · subst hi2; rw [hpre_eq, hpre_gt j hj2 hj]
    have hltC : j - L.size - 1 < (prePathsForest 0 C).length := by rw [length_prePathsForest]; omega
    rcases prePathsForest_head_ge 0 C _ (List.getElem_mem hltC) with ⟨cj, rj, hcj, _⟩
    have hpj : (prePaths C)[j - L.size - 1]! = cj :: rj := by
      unfold prePaths
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltC, Option.getD_some, hcj]
    rw [hpj]; simp [isProperAnc]
  · rw [hpre_gt i hi2 hi, hpre_gt j hj2 hj]
    apply Bool.eq_iff_iff.mpr
    rw [isProperAnc_cons_iff]
    simp

lemma admissibleBlue_appendNode_no_cross {L C U : PlaneForest} {w₁ w₂ : List Bool}
    (hw : AdmissibleBlue (L.appendNode C) U (w₁ ++ [true] ++ w₂))
    (hw1t : w₁.count true = L.size) :
    ∀ i j, i < w₁.count false → w₁.count false ≤ j → j < U.size →
      isProperAnc ((postPaths U)[j]!) ((postPaths U)[i]!) = false := by
  rcases hw with ⟨⟨ht, hf, hquad⟩, he⟩
  have hTsz : (L.appendNode C).size = L.size + 1 + C.size := PlaneForest.size_appendNode L C
  have he2 : endsBlueOrNil w₂ = true := by rwa [endsBlueOrNil_append_true_append] at he
  have ht2 : w₂.count true = C.size := by
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at ht; omega
  have hf2 : w₁.count false + w₂.count false = U.size := by
    simp only [List.count_append, List.count_singleton, show (true == false) = false by rfl,
      Bool.false_eq_true, ↓reduceIte] at hf; omega
  intro i j hi hj1 hj2
  by_cases hC : C.size = 0
  · have hw2_nil : w₂ = [] := eq_nil_of_count_true_zero_of_endsBlueOrNil (by omega) he2
    subst hw2_nil; simp at hf2; omega
  · have hCpos : 0 < w₂.count true := by omega
    rcases getLast_eq_true_of_count_true_pos hCpos he2 with ⟨hw2_pos, hw2_last⟩
    cases hanc : isProperAnc ((postPaths U)[j]!) ((postPaths U)[i]!)
    · rfl
    · exfalso
      rcases exists_nth_false w₁ i hi with ⟨p₁', hp1', hcnt1'⟩
      rcases exists_nth_false w₂ (j - w₁.count false) (by omega) with ⟨p₃', hp3', hcnt3'⟩
      have hp3'_lt : p₃'.val < w₂.length - 1 := by
        by_contra hge
        have heq : p₃'.val = w₂.length - 1 := by omega
        have : w₂[p₃'.val] = true := by simpa [heq] using hw2_last
        exact absurd (hp3'.symm.trans this) (by decide)
      set w := w₁ ++ [true] ++ w₂
      have hwlen : w.length = w₁.length + 1 + w₂.length := by simp [w]; omega
      let q₁ : Fin w.length := ⟨p₁'.val, by omega⟩
      let q₂ : Fin w.length := ⟨w₁.length, by omega⟩
      let q₃ : Fin w.length := ⟨w₁.length + 1 + p₃'.val, by omega⟩
      let q₄ : Fin w.length := ⟨w₁.length + 1 + (w₂.length - 1), by omega⟩
      have hq1_w : w[q₁] = false := (getElem_append_true_left w₁ w₂ p₁'.isLt).trans hp1'
      have hq2_w : w[q₂] = true := getElem_append_true_mid w₁ w₂
      have hq3_w : w[q₃] = false := (getElem_append_true_right w₁ w₂ p₃'.isLt).trans hp3'
      have hq4_w : w[q₄] = true := (getElem_append_true_right w₁ w₂ (by omega : w₂.length - 1 < w₂.length)).trans hw2_last
      have hc1 : (w.take q₁.val).count false = i := by
        have : w.take q₁.val = w₁.take p₁'.val := by
          simp only [w, q₁, List.append_assoc]
          exact List.take_append_of_le_length (le_of_lt p₁'.isLt)
        rw [this, hcnt1']
      have hc2 : (w.take q₂.val).count true = L.size := by
        have : w.take q₂.val = w₁ := by
          simp only [w, q₂, List.append_assoc, List.take_left]
        rw [this, hw1t]
      have hc3 : (w.take q₃.val).count false = j := by
        have htk : w.take q₃.val = (w₁ ++ [true]) ++ w₂.take p₃'.val :=
          take_append_true_right w₁ w₂ p₃'.val
        rw [htk, List.count_append, List.count_append, List.count_singleton,
            show (true == false) = false by rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcnt3']; omega
      have hc4 : L.size < (w.take q₄.val).count true ∧ (w.take q₄.val).count true < (L.appendNode C).size := by
        have htk : w.take q₄.val = (w₁ ++ [true]) ++ w₂.take (w₂.length - 1) :=
          take_append_true_right w₁ w₂ (w₂.length - 1)
        rw [htk, List.count_append, List.count_append, List.count_singleton]
        simp only [beq_self_eq_true, ↓reduceIte, hw1t]
        have hle : (w₂.take (w₂.length - 1)).count true < w₂.count true := by
          have h1 := count_take_add_drop true w₂ (w₂.length - 1)
          have h2 : w₂.drop (w₂.length - 1) = true :: w₂.drop w₂.length := by
            rw [List.drop_eq_getElem_cons (by omega), hw2_last, show w₂.length - 1 + 1 = w₂.length by omega]
          rw [h2, List.count_cons_self] at h1; omega
        omega
      have hancT : isProperAnc ((prePaths (L.appendNode C))[(w.take q₂.val).count true]!)
          ((prePaths (L.appendNode C))[(w.take q₄.val).count true]!) = true := by
        rw [hc2]
        exact (prePaths_appendNode_anc L C L.size ((w.take q₄.val).count true) (by omega) hc4.2).2.2.1 rfl hc4.1
      rw [← hc1, ← hc3] at hanc
      exact hquad q₁ q₂ q₃ q₄ (by simp [q₁, q₂, Fin.lt_def])
        (by simp [q₂, q₃, Fin.lt_def]; omega) (by simp [q₃, q₄, Fin.lt_def]; exact hp3'_lt)
        hq1_w hq2_w hq3_w hq4_w ⟨hanc, hancT⟩

lemma admissibleBlue_appendNode_iff_split {L C U₁ U₂ : PlaneForest} {w₁ w₂ : List Bool}
    (hw1t : w₁.count true = L.size) (hw1f : w₁.count false = U₁.size) :
    AdmissibleBlue (L.appendNode C) (U₁ ++ U₂) (w₁ ++ [true] ++ w₂) ↔
      Admissible L U₁ w₁ ∧ AdmissibleBlue C U₂ w₂ := by
  have hTsz : (L.appendNode C).size = L.size + 1 + C.size := PlaneForest.size_appendNode L C
  have hUsz : (U₁ ++ U₂).size = U₁.size + U₂.size := PlaneForest.size_append U₁ U₂
  set w := w₁ ++ [true] ++ w₂
  have hw_len : w.length = w₁.length + 1 + w₂.length := by simp [w]; omega
  have htake_left : ∀ m, m < w₁.length → w.take m = w₁.take m := fun m hm => by
    simp only [w, List.append_assoc]; exact List.take_append_of_le_length (le_of_lt hm)
  have htake_right : ∀ m, w.take (w₁.length + 1 + m) = (w₁ ++ [true]) ++ w₂.take m :=
    take_append_true_right w₁ w₂
  have hcnt_lt : ∀ (s : List Bool) (p : Fin s.length) (b : Bool), s[p] = b → (s.take p.val).count b < s.count b := by
    intro s p b hsb
    have h1 := count_take_add_drop b s p.val
    have hsb' : s[p.val] = b := hsb
    have h2 : s.drop p.val = b :: s.drop (p.val + 1) := by rw [List.drop_eq_getElem_cons p.isLt, hsb']
    rw [h2, List.count_cons_self] at h1; omega
  constructor
  · intro ⟨⟨ht, hf, hquad⟩, he⟩
    have he2 : endsBlueOrNil w₂ = true := by rwa [endsBlueOrNil_append_true_append] at he
    have ht2 : w₂.count true = C.size := by
      simp only [w, List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at ht; omega
    have hf2 : w₂.count false = U₂.size := by
      simp only [w, List.count_append, List.count_singleton, show (true == false) = false by rfl,
        Bool.false_eq_true, ↓reduceIte] at hf; omega
    refine ⟨⟨hw1t, hw1f, ?_⟩, ⟨⟨ht2, hf2, ?_⟩, he2⟩⟩
    · intro p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancU, hancT⟩
      let q₁ : Fin w.length := ⟨p₁.val, by omega⟩
      let q₂ : Fin w.length := ⟨p₂.val, by omega⟩
      let q₃ : Fin w.length := ⟨p₃.val, by omega⟩
      let q₄ : Fin w.length := ⟨p₄.val, by omega⟩
      have h1 : (w.take q₁.val).count false = (w₁.take p₁.val).count false := by rw [htake_left p₁.val p₁.isLt]
      have h2 : (w.take q₂.val).count true = (w₁.take p₂.val).count true := by rw [htake_left p₂.val p₂.isLt]
      have h3 : (w.take q₃.val).count false = (w₁.take p₃.val).count false := by rw [htake_left p₃.val p₃.isLt]
      have h4 : (w.take q₄.val).count true = (w₁.take p₄.val).count true := by rw [htake_left p₄.val p₄.isLt]
      have hc1 : (w₁.take p₁.val).count false < U₁.size := by rw [← hw1f]; exact hcnt_lt w₁ p₁ false hp1
      have hc3 : (w₁.take p₃.val).count false < U₁.size := by rw [← hw1f]; exact hcnt_lt w₁ p₃ false hp3
      have hc2 : (w₁.take p₂.val).count true < L.size := by rw [← hw1t]; exact hcnt_lt w₁ p₂ true hp2
      have hc4 : (w₁.take p₄.val).count true < L.size := by rw [← hw1t]; exact hcnt_lt w₁ p₄ true hp4
      have hU' : isProperAnc ((postPaths (U₁ ++ U₂))[(w.take q₃.val).count false]!)
          ((postPaths (U₁ ++ U₂))[(w.take q₁.val).count false]!) = true := by
        rw [h1, h3, (postPaths_append_anc U₁ U₂ _ _ (by omega) (by omega)).1 hc1 hc3]; exact hancU
      have hT' : isProperAnc ((prePaths (L.appendNode C))[(w.take q₂.val).count true]!)
          ((prePaths (L.appendNode C))[(w.take q₄.val).count true]!) = true := by
        rw [h2, h4, (prePaths_appendNode_anc L C _ _ (by omega) (by omega)).1 hc2 hc4]; exact hancT
      exact hquad q₁ q₂ q₃ q₄ h12 h23 h34
        ((getElem_append_true_left w₁ w₂ p₁.isLt).trans hp1)
        ((getElem_append_true_left w₁ w₂ p₂.isLt).trans hp2)
        ((getElem_append_true_left w₁ w₂ p₃.isLt).trans hp3)
        ((getElem_append_true_left w₁ w₂ p₄.isLt).trans hp4)
        ⟨hU', hT'⟩
    · intro p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancU, hancT⟩
      let q₁ : Fin w.length := ⟨w₁.length + 1 + p₁.val, by omega⟩
      let q₂ : Fin w.length := ⟨w₁.length + 1 + p₂.val, by omega⟩
      let q₃ : Fin w.length := ⟨w₁.length + 1 + p₃.val, by omega⟩
      let q₄ : Fin w.length := ⟨w₁.length + 1 + p₄.val, by omega⟩
      have hcf : ∀ p : Fin w₂.length, (w.take (w₁.length + 1 + p.val)).count false = U₁.size + (w₂.take p.val).count false := fun p => by
        rw [htake_right p.val, List.count_append, List.count_append, List.count_singleton,
            show (true == false) = false by rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hw1f]
      have hct : ∀ p : Fin w₂.length, (w.take (w₁.length + 1 + p.val)).count true = L.size + 1 + (w₂.take p.val).count true := fun p => by
        rw [htake_right p.val, List.count_append, List.count_append, List.count_singleton]
        simp only [beq_self_eq_true, ↓reduceIte, hw1t]
      have hc1 : (w₂.take p₁.val).count false < U₂.size := by rw [← hf2]; exact hcnt_lt w₂ p₁ false hp1
      have hc3 : (w₂.take p₃.val).count false < U₂.size := by rw [← hf2]; exact hcnt_lt w₂ p₃ false hp3
      have hc2 : (w₂.take p₂.val).count true < C.size := by rw [← ht2]; exact hcnt_lt w₂ p₂ true hp2
      have hc4 : (w₂.take p₄.val).count true < C.size := by rw [← ht2]; exact hcnt_lt w₂ p₄ true hp4
      have hU' : isProperAnc ((postPaths (U₁ ++ U₂))[(w.take q₃.val).count false]!)
          ((postPaths (U₁ ++ U₂))[(w.take q₁.val).count false]!) = true := by
        dsimp only [q₁, q₃]
        rw [hcf p₁, hcf p₃, (postPaths_append_anc U₁ U₂ _ _ (by omega) (by omega)).2.1 (by omega) (by omega)]
        simpa using hancU
      have hT' : isProperAnc ((prePaths (L.appendNode C))[(w.take q₂.val).count true]!)
          ((prePaths (L.appendNode C))[(w.take q₄.val).count true]!) = true := by
        dsimp only [q₂, q₄]
        rw [hct p₂, hct p₄, (prePaths_appendNode_anc L C _ _ (by omega) (by omega)).2.2.2 (by omega) (by omega)]
        simpa [show L.size + 1 + (w₂.take p₂.val).count true - L.size - 1 = (w₂.take p₂.val).count true by omega,
               show L.size + 1 + (w₂.take p₄.val).count true - L.size - 1 = (w₂.take p₄.val).count true by omega] using hancT
      exact hquad q₁ q₂ q₃ q₄
        (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h12) _))
        (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h23) _))
        (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h34) _))
        ((getElem_append_true_right w₁ w₂ p₁.isLt).trans hp1)
        ((getElem_append_true_right w₁ w₂ p₂.isLt).trans hp2)
        ((getElem_append_true_right w₁ w₂ p₃.isLt).trans hp3)
        ((getElem_append_true_right w₁ w₂ p₄.isLt).trans hp4)
        ⟨hU', hT'⟩
  · rintro ⟨⟨_, _, hquad1⟩, ⟨⟨ht2, hf2, hquad2⟩, he2⟩⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [w, List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hw1t, ht2, hTsz]
    · simp only [w, List.count_append, List.count_singleton, show (true == false) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hw1f, hf2, hUsz]
    · intro q₁ q₂ q₃ q₄ h12 h23 h34 hq1 hq2 hq3 hq4 ⟨hancU, hancT⟩
      have hq_all_t : ∀ q : Fin w.length, w[q] = true → (w.take q.val).count true < (L.appendNode C).size := by
        intro q hqt
        have hht : w.count true = (L.appendNode C).size := by
          simp only [w, List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hw1t, ht2, hTsz]
        rw [← hht]; exact hcnt_lt w q true hqt
      have hq_all_f : ∀ q : Fin w.length, w[q] = false → (w.take q.val).count false < (U₁ ++ U₂).size := by
        intro q hqf
        have hhf : w.count false = (U₁ ++ U₂).size := by
          simp only [w, List.count_append, List.count_singleton, show (true == false) = false by rfl,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hw1f, hf2, hUsz]
        rw [← hhf]; exact hcnt_lt w q false hqf
      by_cases hq2_lt : q₂.val < w₁.length
      · have hget_l : ∀ (q : Fin w.length) (hq : q.val < w₁.length), w[q] = w₁[q.val]'hq := fun q hq =>
          getElem_append_true_left w₁ w₂ hq
        have hc2 : (w.take q₂.val).count true < L.size := by
          rw [htake_left q₂.val hq2_lt, ← hw1t]
          exact hcnt_lt w₁ ⟨q₂.val, hq2_lt⟩ true ((hget_l q₂ hq2_lt).symm.trans hq2)
        have hq4_lt : q₄.val < w₁.length := by
          by_contra hge
          have hc4_ge : L.size ≤ (w.take q₄.val).count true := by
            by_cases heq : q₄.val = w₁.length
            · rw [heq, show w.take w₁.length = w₁ by simp [w, List.append_assoc], hw1t]
            · have h1 := htake_right (q₄.val - w₁.length - 1)
              rw [show w₁.length + 1 + (q₄.val - w₁.length - 1) = q₄.val by omega] at h1
              rw [h1, List.count_append, List.count_append, List.count_singleton]
              simp only [beq_self_eq_true, ↓reduceIte, hw1t]; omega
          have hfalse := (prePaths_appendNode_anc L C _ _ (hq_all_t q₂ hq2) (hq_all_t q₄ hq4)).2.1 hc2 hc4_ge
          rw [hfalse] at hancT; cases hancT
        let p₁ : Fin w₁.length := ⟨q₁.val, by omega⟩
        let p₂ : Fin w₁.length := ⟨q₂.val, hq2_lt⟩
        let p₃ : Fin w₁.length := ⟨q₃.val, by omega⟩
        let p₄ : Fin w₁.length := ⟨q₄.val, hq4_lt⟩
        have hp1 : w₁[p₁] = false := (hget_l q₁ p₁.isLt).symm.trans hq1
        have hp2 : w₁[p₂] = true := (hget_l q₂ p₂.isLt).symm.trans hq2
        have hp3 : w₁[p₃] = false := (hget_l q₃ p₃.isLt).symm.trans hq3
        have hp4 : w₁[p₄] = true := (hget_l q₄ p₄.isLt).symm.trans hq4
        have hc1 : (w₁.take p₁.val).count false < U₁.size := by rw [← hw1f]; exact hcnt_lt w₁ p₁ false hp1
        have hc3 : (w₁.take p₃.val).count false < U₁.size := by rw [← hw1f]; exact hcnt_lt w₁ p₃ false hp3
        have hc4 : (w₁.take p₄.val).count true < L.size := by rw [← hw1t]; exact hcnt_lt w₁ p₄ true hp4
        have hc2' : (w₁.take p₂.val).count true < L.size := by rwa [← htake_left p₂.val p₂.isLt]
        rw [htake_left p₁.val p₁.isLt, htake_left p₃.val p₃.isLt,
            (postPaths_append_anc U₁ U₂ _ _ (by omega) (by omega)).1 hc1 hc3] at hancU
        rw [htake_left p₂.val p₂.isLt, htake_left p₄.val p₄.isLt,
            (prePaths_appendNode_anc L C _ _ (by omega) (by omega)).1 hc2' hc4] at hancT
        exact hquad1 p₁ p₂ p₃ p₄ h12 h23 h34 hp1 hp2 hp3 hp4 ⟨hancU, hancT⟩
      · have hq3_gt : w₁.length < q₃.val := by
          have : w₁.length ≤ q₂.val := by omega
          exact lt_of_le_of_lt this h23
        have hq1_gt : w₁.length < q₁.val := by
          by_contra hle
          have hq1_ne : q₁.val ≠ w₁.length := by
            intro heq
            have hget : w[q₁] = true := by
              change (w₁ ++ [true] ++ w₂)[q₁.val] = true
              simp [heq]
            exact absurd (hq1.symm.trans hget) (by decide)
          have hq1_lt : q₁.val < w₁.length := by omega
          have hc1 : (w.take q₁.val).count false < U₁.size := by
            rw [htake_left q₁.val hq1_lt, ← hw1f]
            exact hcnt_lt w₁ ⟨q₁.val, hq1_lt⟩ false ((getElem_append_true_left w₁ w₂ hq1_lt).symm.trans hq1)
          have hc3 : U₁.size ≤ (w.take q₃.val).count false := by
            have h1 := htake_right (q₃.val - w₁.length - 1)
            rw [show w₁.length + 1 + (q₃.val - w₁.length - 1) = q₃.val by omega] at h1
            rw [h1, List.count_append, List.count_append, List.count_singleton,
                show (true == false) = false by rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hw1f]; omega
          have hfalse := (postPaths_append_anc U₁ U₂ _ _ (hq_all_f q₁ hq1) (hq_all_f q₃ hq3)).2.2 hc1 hc3
          rw [hfalse] at hancU; cases hancU
        let p₁ : Fin w₂.length := ⟨q₁.val - w₁.length - 1, by omega⟩
        let p₂ : Fin w₂.length := ⟨q₂.val - w₁.length - 1, by omega⟩
        let p₃ : Fin w₂.length := ⟨q₃.val - w₁.length - 1, by omega⟩
        let p₄ : Fin w₂.length := ⟨q₄.val - w₁.length - 1, by omega⟩
        have hget : ∀ (q : Fin w.length) (hq : w₁.length < q.val),
            w[q] = w₂[q.val - w₁.length - 1]'(by omega) := fun q hq => by
          have hr := getElem_append_true_right w₁ w₂ (m := q.val - w₁.length - 1) (by omega)
          have hidx : w₁.length + 1 + (q.val - w₁.length - 1) = q.val := by omega
          change (w₁ ++ [true] ++ w₂)[q.val] = w₂[q.val - w₁.length - 1]'(by omega)
          simpa [hidx] using hr
        have hp1 : w₂[p₁] = false := (hget q₁ hq1_gt).symm.trans hq1
        have hp2 : w₂[p₂] = true := (hget q₂ (by omega)).symm.trans hq2
        have hp3 : w₂[p₃] = false := (hget q₃ hq3_gt).symm.trans hq3
        have hp4 : w₂[p₄] = true := (hget q₄ (by omega)).symm.trans hq4
        have hcf : ∀ (q : Fin w.length) (hq : w₁.length < q.val),
            (w.take q.val).count false = U₁.size + (w₂.take (q.val - w₁.length - 1)).count false := fun q hq => by
          have h1 := htake_right (q.val - w₁.length - 1)
          rw [show w₁.length + 1 + (q.val - w₁.length - 1) = q.val by omega] at h1
          rw [h1, List.count_append, List.count_append, List.count_singleton,
              show (true == false) = false by rfl]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hw1f]
        have hct : ∀ (q : Fin w.length) (hq : w₁.length < q.val),
            (w.take q.val).count true = L.size + 1 + (w₂.take (q.val - w₁.length - 1)).count true := fun q hq => by
          have h1 := htake_right (q.val - w₁.length - 1)
          rw [show w₁.length + 1 + (q.val - w₁.length - 1) = q.val by omega] at h1
          rw [h1, List.count_append, List.count_append, List.count_singleton]
          simp only [beq_self_eq_true, ↓reduceIte, hw1t]
        rw [hcf q₁ hq1_gt, hcf q₃ hq3_gt,
            (postPaths_append_anc U₁ U₂ _ _ (by rw [← hcf q₁ hq1_gt]; exact hq_all_f q₁ hq1)
              (by rw [← hcf q₃ hq3_gt]; exact hq_all_f q₃ hq3)).2.1 (by omega) (by omega)] at hancU
        rw [hct q₂ (by omega), hct q₄ (by omega),
            (prePaths_appendNode_anc L C _ _ (by rw [← hct q₂ (by omega)]; exact hq_all_t q₂ hq2)
              (by rw [← hct q₄ (by omega)]; exact hq_all_t q₄ hq4)).2.2.2 (by omega) (by omega)] at hancT
        simp only [Nat.add_sub_cancel_left] at hancU
        have hs2 : L.size + 1 + (w₂.take p₂.val).count true - L.size - 1 = (w₂.take p₂.val).count true := by omega
        have hs4 : L.size + 1 + (w₂.take p₄.val).count true - L.size - 1 = (w₂.take p₄.val).count true := by omega
        rw [hs2, hs4] at hancT
        exact hquad2 p₁ p₂ p₃ p₄ (by simp [p₁, p₂, Fin.lt_def]; omega)
          (by simp [p₂, p₃, Fin.lt_def]; omega) (by simp [p₃, p₄, Fin.lt_def]; omega)
          hp1 hp2 hp3 hp4 ⟨hancU, hancT⟩
    · rw [endsBlueOrNil_append_true_append]; exact he2

lemma fBlue_appendNode (L C U : PlaneForest) :
    fBlue (L.appendNode C) U =
      ∑ k ∈ Finset.range (U.length + 1), f L (U.take k) * fBlue C (U.drop k) := by
  unfold fBlue
  set M := (allInterleavings (L.appendNode C).size U.size).filter (fun w => decide (AdmissibleBlue (L.appendNode C) U w))
  have hTsz : (L.appendNode C).size = L.size + 1 + C.size := PlaneForest.size_appendNode L C
  let slice : ℕ → List (List Bool) := fun k =>
    M.filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))
  have hmem_slice : ∀ w ∈ M, ∃ k ∈ Finset.range (U.length + 1),
      (splitAtNthTrue L.size w).1.count false = PlaneForest.size (U.take k) := by
    intro w hw
    simp only [M, List.mem_filter, decide_eq_true_eq] at hw
    have hadm := hw.2
    have hlt : L.size < w.count true := by rw [hadm.1.1, hTsz]; omega
    have hsp := splitAtNthTrue_spec L.size w hlt
    dsimp only at hsp
    have hadm' : AdmissibleBlue (L.appendNode C) U ((splitAtNthTrue L.size w).1 ++ [true] ++ (splitAtNthTrue L.size w).2) := by
      rwa [← hsp.1]
    have hno := admissibleBlue_appendNode_no_cross hadm' hsp.2
    have hle : (splitAtNthTrue L.size w).1.count false ≤ U.size := by
      have hf := congrArg (List.count false) hsp.1
      rw [hadm.1.2.1] at hf
      simp only [List.count_append, List.count_singleton, show (true == false) = false by rfl,
        Bool.false_eq_true, ↓reduceIte] at hf; omega
    rcases exists_take_size_of_no_cross_anc U _ hle hno with ⟨k, hk, hksz⟩
    exact ⟨k, Finset.mem_range.mpr (by omega), hksz.symm⟩
  have hpart : ∀ (N : List (List Bool)),
      (∀ w ∈ N, ∃ k ∈ Finset.range (U.length + 1), (splitAtNthTrue L.size w).1.count false = PlaneForest.size (U.take k)) →
      N.length = ∑ k ∈ Finset.range (U.length + 1),
        (N.filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))).length := by
    intro N hN
    induction N with
    | nil => simp
    | cons x xs ih =>
      rcases hN x (by simp) with ⟨kx, hkx, hkx_eq⟩
      have hxs : ∀ w ∈ xs, ∃ k ∈ Finset.range (U.length + 1), (splitAtNthTrue L.size w).1.count false = PlaneForest.size (U.take k) :=
        fun w hw => hN w (by simp [hw])
      simp only [List.length_cons, ih hxs]
      have hstep : ∑ k ∈ Finset.range (U.length + 1),
          ((x :: xs).filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))).length =
          1 + ∑ k ∈ Finset.range (U.length + 1),
            (xs.filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))).length := by
        have hterm : ∀ k ∈ Finset.range (U.length + 1),
            ((x :: xs).filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))).length =
            (if k = kx then 1 else 0) +
              (xs.filter (fun w => (splitAtNthTrue L.size w).1.count false == PlaneForest.size (U.take k))).length := by
          intro k hk
          rw [Finset.mem_range] at hk hkx
          by_cases hkeq : k = kx
          · subst hkeq; simp [hkx_eq]; omega
          · have hne : PlaneForest.size (U.take kx) ≠ PlaneForest.size (U.take k) := fun heq =>
              hkeq (take_size_strictMono U (by omega) (by omega) heq).symm
            have hbf : ((splitAtNthTrue L.size x).1.count false == PlaneForest.size (U.take k)) = false := by
              rw [hkx_eq]; exact beq_false_of_ne hne
            simp [hkeq, hbf]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' (Finset.range (U.length + 1)) kx]
        simp [hkx]
      omega
  rw [hpart M hmem_slice]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk
  set A1 := (allInterleavings L.size (PlaneForest.size (U.take k))).filter (fun w₁ => decide (Admissible L (U.take k) w₁))
  set A2 := (allInterleavings C.size (PlaneForest.size (U.drop k))).filter (fun w₂ => decide (AdmissibleBlue C (U.drop k) w₂))
  change (slice k).length = A1.length * A2.length
  have hndM : (slice k).Nodup := ((nodup_allInterleavings _ _).filter _).filter _
  have hndP : (A1 ×ˢ A2).Nodup :=
    ((nodup_allInterleavings _ _).filter _).product ((nodup_allInterleavings _ _).filter _)
  rw [← List.length_product]
  have hsplitU : U.take k ++ U.drop k = U := List.take_append_drop k U
  apply le_antisymm
  · have hsub : (slice k).map (splitAtNthTrue L.size) ⊆ A1 ×ˢ A2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
      simp only [slice, M, List.mem_filter, decide_eq_true_eq, beq_iff_eq] at hw
      rcases hw with ⟨⟨_, hadm⟩, hf1⟩
      have hlt : L.size < w.count true := by rw [hadm.1.1, hTsz]; omega
      have hsp := splitAtNthTrue_spec L.size w hlt
      dsimp only at hsp
      have hadm' : AdmissibleBlue (L.appendNode C) (U.take k ++ U.drop k)
          ((splitAtNthTrue L.size w).1 ++ [true] ++ (splitAtNthTrue L.size w).2) := by
        rwa [hsplitU, ← hsp.1]
      rcases (admissibleBlue_appendNode_iff_split hsp.2 hf1).mp hadm' with ⟨h1, h2⟩
      rw [show splitAtNthTrue L.size w = ((splitAtNthTrue L.size w).1, (splitAtNthTrue L.size w).2) from rfl,
          List.mem_product]
      simp only [A1, A2, List.mem_filter, mem_allInterleavings, decide_eq_true_eq]
      exact ⟨⟨⟨h1.1, h1.2.1⟩, h1⟩, ⟨⟨h2.1.1, h2.1.2.1⟩, h2⟩⟩
    have hinj : ((slice k).map (splitAtNthTrue L.size)).Nodup := by
      refine hndM.map_on ?_
      intro w₁ hw₁ w₂ hw₂ heq
      simp only [slice, M, List.mem_filter, decide_eq_true_eq] at hw₁ hw₂
      have hsp1 := splitAtNthTrue_spec L.size w₁ (by rw [hw₁.1.2.1.1, hTsz]; omega)
      have hsp2 := splitAtNthTrue_spec L.size w₂ (by rw [hw₂.1.2.1.1, hTsz]; omega)
      dsimp only at hsp1 hsp2
      rw [hsp1.1, hsp2.1, heq]
    simpa using (List.subperm_of_subset hinj hsub).length_le
  · have hsub : (A1 ×ˢ A2).map (fun p => p.1 ++ [true] ++ p.2) ⊆ slice k := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨⟨w₁, w₂⟩, hp, rfl⟩
      rw [List.mem_product] at hp
      simp only [A1, A2, List.mem_filter, decide_eq_true_eq] at hp
      have hadm : AdmissibleBlue (L.appendNode C) (U.take k ++ U.drop k) (w₁ ++ [true] ++ w₂) :=
        (admissibleBlue_appendNode_iff_split hp.1.2.1 hp.1.2.2.1).mpr ⟨hp.1.2, hp.2.2⟩
      rw [hsplitU] at hadm
      simp only [slice, M, List.mem_filter, mem_allInterleavings, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨hadm.1.1, hadm.1.2.1⟩, hadm⟩, ?_⟩
      rw [← hp.1.2.1, splitAtNthTrue_append_true]
      exact hp.1.2.2.1
    have hinj : ((A1 ×ˢ A2).map (fun p => p.1 ++ [true] ++ p.2)).Nodup := by
      refine hndP.map_on ?_
      rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
      rw [List.mem_product] at ha hb
      simp only [A1, List.mem_filter, decide_eq_true_eq] at ha hb
      have h1 := congrArg (splitAtNthTrue L.size) heq
      rw [← ha.1.2.1, splitAtNthTrue_append_true] at h1
      rw [ha.1.2.1, ← hb.1.2.1, splitAtNthTrue_append_true] at h1
      exact h1
    simpa using (List.subperm_of_subset hinj hsub).length_le

theorem wCoeff_appendNode {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (L C : PlaneForest) (l : ℕ) :
    wCoeff q (L.appendNode C) l = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) l := by
  have hconv : wCoeff q (L.appendNode C) l = convENN (mCoeff q L) (wCoeff q C) l := by
    unfold wCoeff
    set t : ℝ := q * (1 - q)
    have hstep : ∀ U : { U : PlaneForest // U.length = l },
        ENNReal.ofReal t ^ U.1.size * (fBlue (L.appendNode C) U.1 : ENNReal) =
        ∑' k : Fin (l + 1), ENNReal.ofReal t ^ U.1.size *
          ((f L (U.1.take k.val) : ENNReal) * (fBlue C (U.1.drop k.val) : ENNReal)) := by
      rintro ⟨U, rfl⟩
      rw [tsum_fintype,
          Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal t ^ U.size *
            ((f L (U.take k) : ENNReal) * (fBlue C (U.drop k) : ENNReal))) (U.length + 1),
          ← Finset.mul_sum, fBlue_appendNode L C U, Nat.cast_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; rw [Nat.cast_mul]
    simp_rw [hstep]
    rw [← tsum_sigma' (f := fun p : Σ U : { U : PlaneForest // U.length = l }, Fin (l + 1) =>
        ENNReal.ofReal t ^ p.1.1.size * ((f L (p.1.1.take p.2.val) : ENNReal) * (fBlue C (p.1.1.drop p.2.val) : ENNReal)))]
    let e : (Σ U : { U : PlaneForest // U.length = l }, Fin (l + 1)) ≃
        (Σ k : Fin (l + 1), { U₁ : PlaneForest // U₁.length = k.val } × { U₂ : PlaneForest // U₂.length = l - k.val }) :=
      { toFun := fun ⟨U, k⟩ =>
          ⟨k, ⟨U.1.take k.val, by simp [U.2]; omega⟩, ⟨U.1.drop k.val, by simp [U.2]⟩⟩
        invFun := fun ⟨k, U₁, U₂⟩ =>
          ⟨⟨U₁.1 ++ U₂.1, by simp [U₁.2, U₂.2]; omega⟩, k⟩
        left_inv := fun ⟨⟨U, hU⟩, k⟩ => by
          refine Sigma.ext (Subtype.ext (List.take_append_drop k.val U)) ?_
          exact heq_of_eq rfl
        right_inv := fun ⟨k, ⟨U₁, h1⟩, ⟨U₂, h2⟩⟩ => by
          refine Sigma.ext rfl ?_
          apply heq_of_eq
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · simp [← h1]
          · simp [← h1] }
    rw [← Equiv.tsum_eq e.symm, tsum_sigma', tsum_fintype]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ∑' j : { U₁ : PlaneForest // U₁.length = k } × { U₂ : PlaneForest // U₂.length = l - k },
        ENNReal.ofReal t ^ (j.1.1 ++ j.2.1).size *
          ((f L ((j.1.1 ++ j.2.1).take k) : ENNReal) * (fBlue C ((j.1.1 ++ j.2.1).drop k) : ENNReal))) (l + 1)]
    unfold convENN mCoeff
    dsimp only
    apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mem_range] at hk
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    apply tsum_congr; rintro ⟨U₁, h1⟩
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; rintro ⟨U₂, h2⟩
    rw [PlaneForest.size_append, pow_add, show (U₁ ++ U₂).take k = U₁ by simp [← h1],
        show (U₁ ++ U₂).drop k = U₂ by simp [← h1]]
    dsimp only [t]; ring
  rw [hconv]
  unfold convENN
  apply Finset.sum_congr rfl; intro k _
  rw [mCoeff_eq_R_coeff hq0 hq1 L k]

theorem W_enn_appendNode {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (L C : PlaneForest) (v : ℝ) :
    W_enn q (L.appendNode C) v = evalS (R_coeff q (wCoeff q L)) v * W_enn q C v := by
  unfold W_enn
  rw [← evalS_convENN]
  unfold evalS
  apply tsum_congr; intro l
  rw [wCoeff_appendNode hq0 hq1 L C l]

lemma W_enn_nil (q : ℝ) (v : ℝ) : W_enn q [] v = 1 := by
  unfold W_enn evalS
  rw [tsum_eq_single 0]
  · simp [wCoeff_nil]
  · intro k hk; simp [wCoeff_nil, hk]

end Av1324C30aLB

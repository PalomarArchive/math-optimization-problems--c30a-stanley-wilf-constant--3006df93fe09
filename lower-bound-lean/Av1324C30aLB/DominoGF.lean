module

public import Av1324C30aLB.MomentBound
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Av1324C30aLB


noncomputable def rhoDom : ℝ := 4 / 27

noncomputable def tOfW (w : ℝ) : ℝ := w / (1 + w) ^ 3

noncomputable def qOfW (w : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * tOfW w)) / 2

noncomputable def qRho : ℝ := qOfW (1 / 2)

noncomputable def hFun (t s : ℝ) : ℝ := 1 - t * (1 + s) ^ 2 / s

noncomputable def bFun (t s : ℝ) : ℝ := t * (1 + s) / s

lemma tOfW_half : tOfW (1 / 2) = rhoDom := by
  unfold tOfW rhoDom; norm_num

lemma tOfW_pos {w : ℝ} (hw0 : 0 < w) : 0 < tOfW w :=
  div_pos hw0 (pow_pos (by linarith) 3)

lemma tOfW_nonneg {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ tOfW w :=
  div_nonneg hw0 (pow_nonneg (by linarith) 3)

lemma tOfW_sub_tOfW {u w : ℝ} (hu0 : 0 ≤ u) (hw0 : 0 ≤ w) :
    tOfW w - tOfW u = (w - u) * (1 - u * w * (3 + u + w)) / ((1 + w) ^ 3 * (1 + u) ^ 3) := by
  unfold tOfW
  have h1 : (1 + w) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  have h2 : (1 + u) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  field_simp [h1, h2]; ring

lemma tOfW_strictMono {u w : ℝ} (hu0 : 0 ≤ u) (huw : u < w) (hw : w ≤ 1 / 2) :
    tOfW u < tOfW w := by
  have hsub := tOfW_sub_tOfW hu0 (by linarith : 0 ≤ w)
  have hden : 0 < (1 + w) ^ 3 * (1 + u) ^ 3 :=
    mul_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)
  have hu_lt : u < 1 / 2 := lt_of_lt_of_le huw hw
  have huw_lt : u * w < 1 / 4 := by nlinarith
  have hsum_lt : 3 + u + w < 4 := by linarith
  have hfac : 0 < 1 - u * w * (3 + u + w) := by
    have hnn : 0 ≤ u * w := mul_nonneg hu0 (by linarith)
    nlinarith
  have hpos : 0 < tOfW w - tOfW u := by
    rw [hsub]; exact div_pos (mul_pos (by linarith) hfac) hden
  linarith

lemma tOfW_le_rho {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : tOfW w ≤ rhoDom := by
  rw [← tOfW_half]
  rcases eq_or_lt_of_le hw with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (tOfW_strictMono hw0 hlt (le_refl _))

lemma hasDerivAt_tOfW {w : ℝ} (hw : -1 < w) :
    HasDerivAt tOfW ((1 - 2 * w) / (1 + w) ^ 4) w := by
  have hden : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + w) ^ 2) w := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 w := (hasDerivAt_id w).const_add 1
    exact (h1.pow 3).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ => x / (1 + x) ^ 3)
      ((1 * (1 + w) ^ 3 - w * (3 * (1 + w) ^ 2)) / ((1 + w) ^ 3) ^ 2) w :=
    (hasDerivAt_id w).fun_div hden (pow_ne_zero 3 (by linarith))
  refine hdiv.congr_deriv ?_
  have hne : 1 + w ≠ 0 := by linarith
  field_simp [hne]; ring

lemma qOfW_mul_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    qOfW w * (1 - qOfW w) = tOfW w := by
  have hle : tOfW w ≤ 4 / 27 := tOfW_le_rho hw0 hw
  have hdisc : 0 ≤ 1 - 4 * tOfW w := by linarith
  unfold qOfW
  have hsq : Real.sqrt (1 - 4 * tOfW w) ^ 2 = 1 - 4 * tOfW w := Real.sq_sqrt hdisc
  nlinarith

lemma qOfW_pos {w : ℝ} (hw0 : 0 < w) (_hw : w ≤ 1 / 2) : 0 < qOfW w := by
  have ht0 : 0 < tOfW w := tOfW_pos hw0
  have hlt1 : Real.sqrt (1 - 4 * tOfW w) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  unfold qOfW; linarith

lemma qOfW_lt_half {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : qOfW w < 1 / 2 := by
  have hle : tOfW w ≤ 4 / 27 := tOfW_le_rho hw0 hw
  have hpos : 0 < Real.sqrt (1 - 4 * tOfW w) := Real.sqrt_pos.mpr (by linarith)
  unfold qOfW; linarith

lemma qOfW_le_qRho {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : qOfW w ≤ qRho := by
  unfold qRho qOfW
  have hle : tOfW w ≤ tOfW (1 / 2) := by rw [tOfW_half]; exact tOfW_le_rho hw0 hw
  have hsq : Real.sqrt (1 - 4 * tOfW (1 / 2)) ≤ Real.sqrt (1 - 4 * tOfW w) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

lemma qOfW_mul_three_halves_lt_one {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    qOfW w * (3 / 2) < 1 := by
  have := qOfW_lt_half hw0 hw; linarith

lemma qRho_val : qRho = (1 - Real.sqrt (11 / 27)) / 2 := by
  unfold qRho qOfW; rw [tOfW_half]; unfold rhoDom; norm_num

lemma qRho_pos : 0 < qRho := qOfW_pos (by norm_num) (le_refl _)

lemma qRho_lt_half : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)

lemma qRho_mul_one_sub : qRho * (1 - qRho) = rhoDom := by
  unfold qRho; rw [qOfW_mul_one_sub (by norm_num) (le_refl _), tOfW_half]

lemma r_of_qRho_eq : (1 - qRho)⁻¹ = (27 - 3 * Real.sqrt 33) / 8 := by
  rw [qRho_val]
  have h33 : Real.sqrt (11 / 27) = Real.sqrt 33 / 9 := by
    have h1 : (11 : ℝ) / 27 = 33 / 81 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h33]
  have hmul : (1 - (1 - Real.sqrt 33 / 9) / 2) * ((27 - 3 * Real.sqrt 33) / 8) = 1 := by
    have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact inv_eq_of_mul_eq_one_right hmul

lemma r_of_qOfW_lt_one_add {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    (1 - qOfW w)⁻¹ < 1 + w := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have hmul := qOfW_mul_one_sub (le_of_lt hw0) hw
  have hq_lt : qOfW w < w / (1 + w) := by
    have hu_lt : w / (1 + w) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hprod_lt : qOfW w * (1 - qOfW w) < (w / (1 + w)) * (1 - w / (1 + w)) := by
      rw [hmul]; unfold tOfW
      have h1 : 1 - w / (1 + w) = 1 / (1 + w) := by field_simp [show 1 + w ≠ 0 by linarith]; ring
      rw [h1]
      have h2 : w / (1 + w) * (1 / (1 + w)) - w / (1 + w) ^ 3 = w ^ 2 / (1 + w) ^ 3 := by
        field_simp [show 1 + w ≠ 0 by linarith]; ring
      have hpos : 0 < w ^ 2 / (1 + w) ^ 3 := div_pos (sq_pos_of_pos hw0) (pow_pos (by linarith) 3)
      linarith
    by_contra hge
    push Not at hge
    have : (qOfW w - w / (1 + w)) * (1 - qOfW w - w / (1 + w)) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
  have h1 : qOfW w * (1 + w) < w := (lt_div_iff₀ (by linarith)).mp hq_lt
  linarith

lemma hFun_at_w {w : ℝ} (hw0 : 0 < w) : hFun (tOfW w) w = w / (1 + w) := by
  unfold hFun tOfW
  have h1 : 1 + w ≠ 0 := by linarith
  have h2 : w ≠ 0 := ne_of_gt hw0
  field_simp [h1, h2]; ring

lemma bFun_at_w {w : ℝ} (hw0 : 0 < w) : bFun (tOfW w) w = 1 / (1 + w) ^ 2 := by
  unfold bFun tOfW
  have h1 : 1 + w ≠ 0 := by linarith
  have h2 : w ≠ 0 := ne_of_gt hw0
  field_simp [h1, h2]

lemma hFun_at_r_sub_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    hFun (q * (1 - q)) ((1 - q)⁻¹ - 1) = 0 := by
  unfold hFun
  have h1mq : 1 - q ≠ 0 := by linarith
  have hrm1 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [h1mq]; ring
  rw [hrm1]
  have h1 : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp [h1mq]; ring
  rw [h1]
  have hqne : q ≠ 0 := ne_of_gt hq0
  field_simp [h1mq, hqne]; ring

lemma bFun_at_r_sub_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    bFun (q * (1 - q)) ((1 - q)⁻¹ - 1) = 1 - q := by
  unfold bFun
  have h1mq : 1 - q ≠ 0 := by linarith
  have hrm1 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [h1mq]; ring
  rw [hrm1]
  have h1 : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp [h1mq]; ring
  rw [h1]
  have hqne : q ≠ 0 := ne_of_gt hq0
  field_simp [h1mq, hqne]

lemma hFun_pos_of_gt_r_sub_one {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hs1 : (1 - q)⁻¹ - 1 < s) (hs2 : s ≤ 1 / 2) :
    0 < hFun (q * (1 - q)) s := by
  have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hs0 : 0 < s := by linarith
  have h1qs : (1 - q) * (1 + s) > 1 := by
    have hlt : (1 - q)⁻¹ < 1 + s := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 1 - q by linarith)
    rw [mul_inv_cancel₀ (by linarith)] at hmul
    exact hmul
  have hqs : q * (1 + s) < 1 := by nlinarith
  have hprod : 0 < ((1 - q) * (1 + s) - 1) * (1 - q * (1 + s)) :=
    mul_pos (by linarith) (by linarith)
  have hrew : s - q * (1 - q) * (1 + s) ^ 2 = ((1 - q) * (1 + s) - 1) * (1 - q * (1 + s)) := by ring
  unfold hFun
  rw [sub_pos, div_lt_one hs0]
  linarith


noncomputable def W_coeff (lam q : ℝ) (k : ℕ) : ENNReal :=
  ∑' T : PlaneForest, ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * wCoeff q T k

noncomputable def W_ser (lam q v : ℝ) : ENNReal :=
  evalS (W_coeff lam q) v

noncomputable def A_ser (lam q v : ℝ) : ENNReal :=
  evalS (R_coeff q (W_coeff lam q)) v

noncomputable def D_ser (lam q : ℝ) : ENNReal :=
  A_ser lam q 1

lemma W_ser_eq_tsum (lam q v : ℝ) :
    W_ser lam q v = ∑' T : PlaneForest, ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * W_enn q T v := by
  unfold W_ser W_coeff W_enn evalS
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro k; ring

lemma R_coeff_W_coeff (lam q : ℝ) (l : ℕ) :
    R_coeff q (W_coeff lam q) l =
      ∑' T : PlaneForest, ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * R_coeff q (wCoeff q T) l := by
  unfold R_coeff W_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j; ring

lemma A_ser_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (lam v : ℝ) :
    A_ser lam q v = ∑' T : PlaneForest, ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * M_enn (q * (1 - q)) v T := by
  unfold A_ser evalS
  simp_rw [R_coeff_W_coeff, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  rw [M_enn_eq_evalS_R_coeff hq0 hq1 T v, evalS, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro l; ring

lemma D_ser_eq_double_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    D_ser lam q =
      ∑' p : PlaneForest × PlaneForest,
        ENNReal.ofReal lam ^ p.1.size * ENNReal.ofReal (q * (1 - q)) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) := by
  unfold D_ser
  rw [A_ser_eq_tsum hq0 hq1 lam 1, tsum_prod']
  apply tsum_congr; intro T
  have hM : M_enn (q * (1 - q)) 1 T = ∑' U : PlaneForest, ENNReal.ofReal (q * (1 - q)) ^ U.size * (f T U : ENNReal) := by
    unfold M_enn L_enn
    let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
      { toFun := fun ⟨_, U⟩ => U.1
        invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
        left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    simp only [ENNReal.ofReal_one, one_pow, one_mul, e, Equiv.coe_fn_mk]
  rw [hM, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro U
  rw [ENNReal.ofReal_mul hlam, mul_pow, pow_add]; ring

def forestAppendEquiv : Option (PlaneForest × PlaneForest) ≃ PlaneForest where
  toFun
    | none => []
    | some (L, C) => L.appendNode C
  invFun T :=
    match T.reverse with
    | [] => none
    | .node C :: rest => some (rest.reverse, C)
  left_inv o := by
    cases o with
    | none => rfl
    | some p => rcases p with ⟨L, C⟩; simp [PlaneForest.appendNode]
  right_inv T := by
    rcases PlaneForest.eq_nil_or_appendNode T with rfl | ⟨L, C, rfl⟩
    · rfl
    · simp [PlaneForest.appendNode]

private lemma tsum_finset_sum_enn {α ι : Type*} (S : Finset ι) (F : ι → α → ENNReal) :
    (∑' x : α, ∑ i ∈ S, F i x) = ∑ i ∈ S, ∑' x : α, F i x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp_rw [Finset.sum_cons]; rw [tsum_add, ih]

private lemma tsum_option_enn {α : Type*} (f : Option α → ENNReal) :
    (∑' o : Option α, f o) = f none + ∑' a : α, f (some a) := by
  rw [tsum_eq_add_tsum_ite (b := none)]
  congr 1
  let esome : α ≃ { o : Option α // o ≠ none } :=
    { toFun := fun a => ⟨some a, by simp⟩
      invFun := fun o => Option.get o.1 (Option.isSome_iff_ne_none.mpr o.2)
      left_inv := fun a => rfl
      right_inv := fun ⟨o, ho⟩ => by cases o with | none => exact absurd rfl ho | some a => rfl }
  have hR : (∑' a : α, f (some a)) = ∑' o : { o : Option α // o ≠ none }, f o.1 :=
    Equiv.tsum_eq esome (fun o => f o.1)
  rw [hR, ← tsum_subtype_eq_of_support_subset (s := { o : Option α | o ≠ none })]
  · apply tsum_congr; rintro ⟨o, ho⟩
    dsimp only
    split_ifs with h
    · exact absurd h ho
    · rfl
  · intro o ho; simp only [Function.mem_support, ne_eq] at ho
    intro heq; subst heq; simp at ho

theorem W_coeff_eq_one_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (lam : ℝ) (k : ℕ) :
    W_coeff lam q k =
      (if k = 0 then 1 else 0) +
        ENNReal.ofReal (lam * (q * (1 - q))) * convENN (R_coeff q (W_coeff lam q)) (W_coeff lam q) k := by
  unfold W_coeff
  rw [← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn]
  congr 1
  · simp [forestAppendEquiv, PlaneForest.size_nil, wCoeff_nil]
  · rw [tsum_prod']
    have hstep : ∀ L C : PlaneForest,
        ENNReal.ofReal (lam * (q * (1 - q))) ^ (forestAppendEquiv (some (L, C))).size *
          wCoeff q (forestAppendEquiv (some (L, C))) k =
        ENNReal.ofReal (lam * (q * (1 - q))) *
          ∑ i ∈ Finset.range (k + 1),
            (ENNReal.ofReal (lam * (q * (1 - q))) ^ L.size * R_coeff q (wCoeff q L) i) *
            (ENNReal.ofReal (lam * (q * (1 - q))) ^ C.size * wCoeff q C (k - i)) := by
      intro L C
      change ENNReal.ofReal (lam * (q * (1 - q))) ^ (L.appendNode C).size * wCoeff q (L.appendNode C) k = _
      rw [PlaneForest.size_appendNode, wCoeff_appendNode hq0 hq1 L C k, convENN, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [pow_add, pow_add, pow_one]; ring
    simp_rw [hstep, ENNReal.tsum_mul_left]
    congr 1
    simp_rw [tsum_finset_sum_enn]
    unfold convENN
    apply Finset.sum_congr rfl; intro i _
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    congr 1
    unfold R_coeff
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    apply tsum_congr; intro L
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro j; ring

theorem W_ser_eq_one_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (lam v : ℝ) :
    W_ser lam q v = 1 + ENNReal.ofReal (lam * (q * (1 - q))) * A_ser lam q v * W_ser lam q v := by
  unfold W_ser A_ser
  calc
    evalS (W_coeff lam q) v
      = ∑' k : ℕ, ((if k = 0 then 1 else 0) +
          ENNReal.ofReal (lam * (q * (1 - q))) * convENN (R_coeff q (W_coeff lam q)) (W_coeff lam q) k) *
          ENNReal.ofReal v ^ k := by
        unfold evalS; apply tsum_congr; intro k; rw [W_coeff_eq_one_add hq0 hq1 lam k]
    _ = (∑' k : ℕ, (if k = 0 then 1 else 0) * ENNReal.ofReal v ^ k) +
        (∑' k : ℕ, ENNReal.ofReal (lam * (q * (1 - q))) *
          (convENN (R_coeff q (W_coeff lam q)) (W_coeff lam q) k * ENNReal.ofReal v ^ k)) := by
        simp_rw [add_mul, mul_assoc]; rw [tsum_add]
    _ = 1 + ENNReal.ofReal (lam * (q * (1 - q))) * evalS (convENN (R_coeff q (W_coeff lam q)) (W_coeff lam q)) v := by
        congr 1
        · rw [tsum_eq_single 0]
          · simp
          · intro k hk; simp [hk]
        · rw [ENNReal.tsum_mul_left]; rfl
    _ = 1 + ENNReal.ofReal (lam * (q * (1 - q))) * evalS (R_coeff q (W_coeff lam q)) v * evalS (W_coeff lam q) v := by
        rw [evalS_convENN, mul_assoc]

lemma K_kern_linear_id {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (j : ℕ) :
    (v - 1 - q * (1 - q) * v ^ 2) * K_kern q j v + q * (1 - q) * v * K_kern q j 1 =
      (v - 1) * v ^ j := by
  set r := (1 - q)⁻¹
  have h1mq : 1 - q ≠ 0 := by linarith
  have h1mqv : 1 - q * v ≠ 0 := by linarith
  have hr_eq : (1 - q) * r = 1 := mul_inv_cancel₀ h1mq
  rw [K_kern_at_one hq0 hq1 j]
  have hLHS_fac : v - 1 - q * (1 - q) * v ^ 2 = (1 - q) * (v - r) * (1 - q * v) := by
    have h1 : (1 - q) * (v - r) = (1 - q) * v - 1 := by rw [mul_sub, hr_eq]
    rw [h1]; ring
  rw [hLHS_fac]
  unfold K_kern
  dsimp only
  have hcancel : (1 - q) * (v - r) * (1 - q * v) *
      ((1 - q * v)⁻¹ * (v ^ j + (r - 1) * v * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m))) =
      (1 - q) * ((v - r) * v ^ j + (r - 1) * v * ((v - r) * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m))) := by
    have hinv : (1 - q * v) * (1 - q * v)⁻¹ = 1 := mul_inv_cancel₀ h1mqv
    calc
      (1 - q) * (v - r) * (1 - q * v) *
          ((1 - q * v)⁻¹ * (v ^ j + (r - 1) * v * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m)))
        = (1 - q) * (v - r) * ((1 - q * v) * (1 - q * v)⁻¹) *
          (v ^ j + (r - 1) * v * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m)) := by ring
      _ = (1 - q) * (v - r) * 1 *
          (v ^ j + (r - 1) * v * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m)) := by rw [hinv]
      _ = _ := by ring
  rw [hcancel, geom_sum2_mul_sub]
  have hqr : q * (1 - q) * r ^ (j + 1) = q * r ^ j := by
    rw [pow_succ', show q * (1 - q) * (r * r ^ j) = q * ((1 - q) * r) * r ^ j by ring, hr_eq, mul_one]
  have hr1 : (1 - q) * (r - 1) = q := by rw [mul_sub, hr_eq, mul_one]; ring
  calc
    (1 - q) * ((v - r) * v ^ j + (r - 1) * v * (v ^ j - r ^ j)) + q * (1 - q) * v * r ^ (j + 1)
      = ((1 - q) * v - (1 - q) * r) * v ^ j + ((1 - q) * (r - 1)) * v * (v ^ j - r ^ j) +
          v * (q * (1 - q) * r ^ (j + 1)) := by ring
    _ = ((1 - q) * v - 1) * v ^ j + q * v * (v ^ j - r ^ j) + v * (q * r ^ j) := by rw [hr_eq, hr1, hqr]
    _ = (v - 1) * v ^ j := by ring

lemma evalS_R_coeff_at_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (a : ℕ → ENNReal) :
    evalS (R_coeff q a) 1 = ENNReal.ofReal (1 - q)⁻¹ * evalS a (1 - q)⁻¹ := by
  rw [evalS_R_coeff_eq hq0 hq1 (by norm_num) (by linarith)]
  unfold evalS
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j
  rw [K_kern_at_one hq0 hq1 j, ENNReal.ofReal_pow (inv_nonneg.mpr (by linarith)), pow_succ']; ring

theorem evalS_R_coeff_linear_id {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (a : ℕ → ENNReal)
    (hfin_a : evalS a v ≠ ⊤) (hfin_R : evalS (R_coeff q a) v ≠ ⊤) (hfin_R1 : evalS (R_coeff q a) 1 ≠ ⊤) :
    (v - 1 - q * (1 - q) * v ^ 2) * (evalS (R_coeff q a) v).toReal +
      q * (1 - q) * v * (evalS (R_coeff q a) 1).toReal =
      (v - 1) * (evalS a v).toReal := by
  have ht0 : 0 ≤ q * (1 - q) := mul_nonneg (le_of_lt hq0) (by linarith)
  have h1 : ∀ j : ℕ, a j ≠ ⊤ ∨ v ^ j = 0 := by
    intro j
    by_cases hv : v = 0
    · cases j with
      | zero =>
        left; intro htop
        have hle := le_tsum (fun m => a m * ENNReal.ofReal v ^ m) 0
        rw [htop, pow_zero, mul_one] at hle
        exact hfin_a (top_unique hle)
      | succ j => right; rw [hv, zero_pow (Nat.succ_ne_zero j)]
    · left; intro htop
      have hpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
      have hle := le_tsum (fun m => a m * ENNReal.ofReal v ^ m) j
      rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)))] at hle
      exact hfin_a (top_unique hle)
  have ha_ne_top : ∀ j : ℕ, a j ≠ ⊤ := by
    intro j htop
    have hle := le_tsum (fun m => a m * ENNReal.ofReal (K_kern q m 1)) j
    have hKpos : 0 < K_kern q j 1 := by
      rw [K_kern_at_one hq0 hq1 j]; exact pow_pos (inv_pos.mpr (by linarith)) _
    rw [htop, ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hKpos))] at hle
    rw [← evalS_R_coeff_eq hq0 hq1 (by norm_num) (by linarith)] at hle
    exact hfin_R1 (top_unique hle)
  have hsum_a : Summable (fun j => (a j).toReal * v ^ j) := by
    refine summable_of_sum_range_le (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j))
      (c := (evalS a v).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal v ^ j ≤ evalS a v := sum_le_tsum _
    have hto := ENNReal.toReal_mono hfin_a hle
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (ha_ne_top j) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal v ^ j).toReal = (a j).toReal * v ^ j := fun j _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hv0]
    rwa [Finset.sum_congr rfl hpt] at hto
  have hsum_R : Summable (fun j => (a j).toReal * K_kern q j v) := by
    refine summable_of_sum_range_le (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 hv0 hqv j))
      (c := (evalS (R_coeff q a) v).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal (K_kern q j v) ≤ evalS (R_coeff q a) v := by
      rw [evalS_R_coeff_eq hq0 hq1 hv0 hqv]; exact sum_le_tsum _
    have hto := ENNReal.toReal_mono hfin_R hle
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (ha_ne_top j) ENNReal.ofReal_ne_top)] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal (K_kern q j v)).toReal = (a j).toReal * K_kern q j v :=
      fun j _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (K_kern_nonneg hq0 hq1 hv0 hqv j)]
    rwa [Finset.sum_congr rfl hpt] at hto
  have hsum_R1 : Summable (fun j => (a j).toReal * K_kern q j 1) := by
    refine summable_of_sum_range_le (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j))
      (c := (evalS (R_coeff q a) 1).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal (K_kern q j 1) ≤ evalS (R_coeff q a) 1 := by
      rw [evalS_R_coeff_eq hq0 hq1 (by norm_num) (by linarith)]; exact sum_le_tsum _
    have hto := ENNReal.toReal_mono hfin_R1 hle
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (ha_ne_top j) ENNReal.ofReal_ne_top)] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal (K_kern q j 1)).toReal = (a j).toReal * K_kern q j 1 :=
      fun j _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j)]
    rwa [Finset.sum_congr rfl hpt] at hto
  have heq_a : (evalS a v).toReal = ∑' j, (a j).toReal * v ^ j := by
    have h : evalS a v = ENNReal.ofReal (∑' j, (a j).toReal * v ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j)) hsum_a]
      unfold evalS; apply tsum_congr; intro j
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j), ENNReal.ofReal_pow hv0]
    rw [h, ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j))]
  have heq_R : (evalS (R_coeff q a) v).toReal = ∑' j, (a j).toReal * K_kern q j v := by
    have h : evalS (R_coeff q a) v = ENNReal.ofReal (∑' j, (a j).toReal * K_kern q j v) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 hv0 hqv j)) hsum_R,
          evalS_R_coeff_eq hq0 hq1 hv0 hqv]
      apply tsum_congr; intro j
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
    rw [h, ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 hv0 hqv j))]
  have heq_R1 : (evalS (R_coeff q a) 1).toReal = ∑' j, (a j).toReal * K_kern q j 1 := by
    have h : evalS (R_coeff q a) 1 = ENNReal.ofReal (∑' j, (a j).toReal * K_kern q j 1) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j)) hsum_R1,
          evalS_R_coeff_eq hq0 hq1 (by norm_num) (by linarith)]
      apply tsum_congr; intro j
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
    rw [h, ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j))]
  rw [heq_a, heq_R, heq_R1, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum_R.mul_left _).tsum_add (hsum_R1.mul_left _)]
  apply tsum_congr; intro j
  have hk := K_kern_linear_id hq0 hq1 hqv j
  have hpt : (v - 1 - q * (1 - q) * v ^ 2) * ((a j).toReal * K_kern q j v) +
      q * (1 - q) * v * ((a j).toReal * K_kern q j 1) =
      (a j).toReal * ((v - 1 - q * (1 - q) * v ^ 2) * K_kern q j v + q * (1 - q) * v * K_kern q j 1) := by ring
  rw [hpt, hk]; ring

lemma R_coeff_mono (q : ℝ) {a b : ℕ → ENNReal} (hab : ∀ j, a j ≤ b j) (l : ℕ) :
    R_coeff q a l ≤ R_coeff q b l :=
  tsum_le_tsum fun j => mul_le_mul_of_nonneg_right (hab j) zero_le

lemma convENN_mono {a₁ a₂ b₁ b₂ : ℕ → ENNReal} (ha : ∀ i, a₁ i ≤ a₂ i) (hb : ∀ j, b₁ j ≤ b₂ j) (k : ℕ) :
    convENN a₁ b₁ k ≤ convENN a₂ b₂ k :=
  Finset.sum_le_sum fun i _ => mul_le_mul' (ha i) (hb (k - i))

noncomputable def W_trunc (lam q : ℝ) (n k : ℕ) : ENNReal :=
  ∑' T : PlaneForest, if T.size ≤ n then ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * wCoeff q T k else 0

theorem W_coeff_le_of_super {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (lam : ℝ)
    (G : ℕ → ENNReal)
    (hG : ∀ k, (if k = 0 then 1 else 0) + ENNReal.ofReal (lam * (q * (1 - q))) * convENN (R_coeff q G) G k ≤ G k) :
    ∀ k, W_coeff lam q k ≤ G k := by
  have htrunc : ∀ n k, W_trunc lam q n k ≤ G k := by
    intro n
    induction n with
    | zero =>
      intro k
      unfold W_trunc
      rw [tsum_eq_single ([] : PlaneForest)]
      · simp only [PlaneForest.size_nil, le_refl, ↓reduceIte, pow_zero, one_mul, wCoeff_nil]
        exact le_trans le_self_add (hG k)
      · intro T hT
        rcases PlaneForest.eq_nil_or_appendNode T with rfl | ⟨L, C, rfl⟩
        · exact absurd rfl hT
        · rw [PlaneForest.size_appendNode]; simp
    | succ n ih =>
      intro k
      have hstep : W_trunc lam q (n + 1) k ≤
          (if k = 0 then 1 else 0) +
            ENNReal.ofReal (lam * (q * (1 - q))) * convENN (R_coeff q (W_trunc lam q n)) (W_trunc lam q n) k := by
        unfold W_trunc
        rw [← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn]
        refine add_le_add ?_ ?_
        · simp [forestAppendEquiv, PlaneForest.size_nil, wCoeff_nil]
        · rw [tsum_prod']
          have hpt : ∀ L C : PlaneForest,
              (if (L.appendNode C).size ≤ n + 1 then
                ENNReal.ofReal (lam * (q * (1 - q))) ^ (L.appendNode C).size * wCoeff q (L.appendNode C) k
              else 0) ≤
              ENNReal.ofReal (lam * (q * (1 - q))) *
                ∑ i ∈ Finset.range (k + 1),
                  (if L.size ≤ n then ENNReal.ofReal (lam * (q * (1 - q))) ^ L.size * R_coeff q (wCoeff q L) i else 0) *
                  (if C.size ≤ n then ENNReal.ofReal (lam * (q * (1 - q))) ^ C.size * wCoeff q C (k - i) else 0) := by
            intro L C
            rw [PlaneForest.size_appendNode]
            by_cases hLC : L.size + 1 + C.size ≤ n + 1
            · have hL : L.size ≤ n := by omega
              have hC : C.size ≤ n := by omega
              simp only [hLC, hL, hC, ↓reduceIte]
              rw [wCoeff_appendNode hq0 hq1 L C k, convENN, Finset.mul_sum, Finset.mul_sum]
              refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
              rw [pow_add, pow_add, pow_one]; ring
            · simp only [hLC, ↓reduceIte]; exact zero_le
          have hle_sum : (∑' L : PlaneForest, ∑' C : PlaneForest,
              if (forestAppendEquiv (some (L, C))).size ≤ n + 1 then
                ENNReal.ofReal (lam * (q * (1 - q))) ^ (forestAppendEquiv (some (L, C))).size *
                  wCoeff q (forestAppendEquiv (some (L, C))) k
              else 0) ≤
              ∑' L : PlaneForest, ∑' C : PlaneForest,
                ENNReal.ofReal (lam * (q * (1 - q))) *
                  ∑ i ∈ Finset.range (k + 1),
                    (if L.size ≤ n then ENNReal.ofReal (lam * (q * (1 - q))) ^ L.size * R_coeff q (wCoeff q L) i else 0) *
                    (if C.size ≤ n then ENNReal.ofReal (lam * (q * (1 - q))) ^ C.size * wCoeff q C (k - i) else 0) :=
            tsum_le_tsum fun L => tsum_le_tsum fun C => hpt L C
          refine le_trans hle_sum (le_of_eq ?_)
          simp_rw [ENNReal.tsum_mul_left]
          congr 1
          simp_rw [tsum_finset_sum_enn]
          unfold convENN
          apply Finset.sum_congr rfl; intro i _
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          congr 1
          unfold R_coeff
          simp_rw [← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          apply tsum_congr; intro L
          by_cases hL : L.size ≤ n
          · simp only [hL, ↓reduceIte, ← ENNReal.tsum_mul_left]
            apply tsum_congr; intro j; ring
          · simp [hL]
      refine le_trans hstep (le_trans (add_le_add (le_refl _) ?_) (hG k))
      exact mul_le_mul_of_nonneg_left (convENN_mono (R_coeff_mono q ih) ih k) zero_le
  intro k
  unfold W_coeff
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  set N := s.sup PlaneForest.size
  calc
    ∑ T ∈ s, ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * wCoeff q T k
      = ∑ T ∈ s, if T.size ≤ N then ENNReal.ofReal (lam * (q * (1 - q))) ^ T.size * wCoeff q T k else 0 :=
        Finset.sum_congr rfl fun T hT => by
          have hle : T.size ≤ N := Finset.le_sup (f := PlaneForest.size) hT
          simp only [hle, ↓reduceIte]
    _ ≤ W_trunc lam q N k := sum_le_tsum _
    _ ≤ G k := htrunc N k


noncomputable def hCrit : ℕ → ℝ
  | 0 => 3 * Real.sqrt 33
  | 1 => -(36 / 11 : ℝ) * Real.sqrt 33
  | n + 2 =>
      ((28 * ((n + 1 : ℕ) : ℝ) - 36) * hCrit (n + 1) + (12 - 4 * ((n + 1 : ℕ) : ℝ)) * hCrit n) /
        (33 * ((n + 2 : ℕ) : ℝ))

private lemma hCrit_rec (n : ℕ) :
    33 * ((n + 2 : ℕ) : ℝ) * hCrit (n + 2) =
      (28 * ((n + 1 : ℕ) : ℝ) - 36) * hCrit (n + 1) + (12 - 4 * ((n + 1 : ℕ) : ℝ)) * hCrit n := by
  rw [hCrit]
  have hden : 33 * ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hden

private lemma hCrit_two : hCrit 2 = (92 / 121 : ℝ) * Real.sqrt 33 := by
  have := hCrit_rec 0; norm_num [hCrit] at this ⊢; linarith

private lemma hCrit_three : hCrit 3 = (256 / 11979 : ℝ) * Real.sqrt 33 := by
  have := hCrit_rec 1; rw [hCrit_two] at this; norm_num [hCrit] at this ⊢; linarith

private lemma hCrit_four : hCrit 4 = (4 / 11 : ℝ) * hCrit 3 := by
  have := hCrit_rec 2
  rw [hCrit_two] at this
  norm_num at this
  linarith

private lemma hCrit_bounds :
    ∀ m : ℕ, 0 < hCrit (m + 3) ∧
      (1 / 3 : ℝ) * hCrit (m + 3) ≤ hCrit (m + 4) ∧
      hCrit (m + 4) ≤ (2 / 3 : ℝ) * (((m + 3 : ℕ) : ℝ) / ((m + 5 : ℕ) : ℝ)) * hCrit (m + 3) := by
  intro m
  induction m with
  | zero =>
    have h3 : 0 < hCrit 3 := by rw [hCrit_three]; positivity
    rw [hCrit_four]
    refine ⟨h3, ?_, ?_⟩
    · norm_num; linarith
    · norm_num; linarith
  | succ m ih =>
    rcases ih with ⟨hpos_prev, hlo_prev, hhi_prev⟩
    have hpos : 0 < hCrit (m + 4) := lt_of_lt_of_le (mul_pos (by norm_num) hpos_prev) hlo_prev
    have hrec := hCrit_rec (m + 3)
    set n : ℝ := ((m + 4 : ℕ) : ℝ)
    have hn4 : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show 4 ≤ m + 4 by omega)
    have hrec' : 33 * (n + 1) * hCrit (m + 5) = (28 * n - 36) * hCrit (m + 4) - 4 * (n - 3) * hCrit (m + 3) := by
      have h1 : m + 3 + 2 = m + 5 := by omega
      have h2 : m + 3 + 1 = m + 4 := by omega
      rw [h1, h2] at hrec
      have hcast : ((m + 5 : ℕ) : ℝ) = n + 1 := by dsimp only [n]; push_cast; ring
      rw [hcast] at hrec
      change 33 * (n + 1) * hCrit (m + 5) = (28 * n - 36) * hCrit (m + 4) + (12 - 4 * n) * hCrit (m + 3) at hrec
      linarith
    have hlo : (1 / 3 : ℝ) * hCrit (m + 4) ≤ hCrit (m + 5) := by
      have h1 : hCrit (m + 3) ≤ 3 * hCrit (m + 4) := by linarith
      have h2 : 11 * (n + 1) * hCrit (m + 4) ≤ 33 * (n + 1) * hCrit (m + 5) := by
        nlinarith only [hrec', h1, hn4, hpos]
      have hden : 0 < 33 * (n + 1) := by linarith
      nlinarith only [h2, hden]
    have hhi : hCrit (m + 5) ≤ (2 / 3 : ℝ) * (n / (n + 2)) * hCrit (m + 4) := by
      have hhi_prev' : hCrit (m + 4) ≤ (2 / 3 : ℝ) * ((n - 1) / (n + 1)) * hCrit (m + 3) := by
        have ha : ((m + 3 : ℕ) : ℝ) = n - 1 := by dsimp only [n]; push_cast; ring
        have hb : ((m + 5 : ℕ) : ℝ) = n + 1 := by dsimp only [n]; push_cast; ring
        rwa [ha, hb] at hhi_prev
      have hnm1 : 0 < n - 1 := by linarith
      have hnp1 : 0 < n + 1 := by linarith
      have hprev_lb : (3 / 2 : ℝ) * ((n + 1) / (n - 1)) * hCrit (m + 4) ≤ hCrit (m + 3) := by
        have hmul := mul_le_mul_of_nonneg_left hhi_prev' (show 0 ≤ (3 / 2 : ℝ) * ((n + 1) / (n - 1)) by positivity)
        have hcancel : (3 / 2 : ℝ) * ((n + 1) / (n - 1)) * ((2 / 3 : ℝ) * ((n - 1) / (n + 1)) * hCrit (m + 3)) =
            hCrit (m + 3) := by
          field_simp [ne_of_gt hnm1, ne_of_gt hnp1]
        linarith only [hmul, hcancel]
      have h1 : 33 * (n + 1) * hCrit (m + 5) ≤
          (28 * n - 36 - 4 * (n - 3) * ((3 / 2 : ℝ) * ((n + 1) / (n - 1)))) * hCrit (m + 4) := by
        nlinarith only [hrec', hprev_lb, hn4]
      have h2 : 28 * n - 36 - 4 * (n - 3) * ((3 / 2 : ℝ) * ((n + 1) / (n - 1))) ≤
          22 * n * (n + 1) / (n + 2) := by
        have hnp2 : 0 < n + 2 := by linarith
        have hdiff : 22 * n * (n + 1) / (n + 2) -
            (28 * n - 36 - 4 * (n - 3) * ((3 / 2 : ℝ) * ((n + 1) / (n - 1)))) =
            4 * (2 * n ^ 2 + 7 * n - 27) / ((n - 1) * (n + 2)) := by
          field_simp [ne_of_gt hnm1, ne_of_gt hnp2]; ring
        have hnum : 0 < 2 * n ^ 2 + 7 * n - 27 := by nlinarith only [hn4]
        have hpos_d : 0 < 4 * (2 * n ^ 2 + 7 * n - 27) / ((n - 1) * (n + 2)) :=
          div_pos (by linarith) (mul_pos hnm1 hnp2)
        linarith only [hdiff, hpos_d]
      have h3 : 33 * (n + 1) * hCrit (m + 5) ≤ (22 * n * (n + 1) / (n + 2)) * hCrit (m + 4) :=
        le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hpos))
      have h4 : (22 * n * (n + 1) / (n + 2)) * hCrit (m + 4) =
          33 * (n + 1) * ((2 / 3 : ℝ) * (n / (n + 2)) * hCrit (m + 4)) := by
        field_simp [show n + 2 ≠ 0 by linarith]; ring
      rw [h4] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    exact ⟨hpos, hlo, by
      have hb : ((m + 1 + 5 : ℕ) : ℝ) = n + 2 := by dsimp only [n]; push_cast; ring
      rw [show m + 1 + 4 = m + 5 by omega, show m + 1 + 3 = m + 4 by omega]
      rw [hb]
      exact hhi⟩

private lemma hCrit_tail_le (m : ℕ) :
    hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3) ≤
      (12 / (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ))) * (hCrit 3 * (3 / 2 : ℝ) ^ 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hhi := (hCrit_bounds m).2.2
    have hpos := (hCrit_bounds m).1
    have hstep : hCrit (m + 4) * (3 / 2 : ℝ) ^ (m + 4) ≤
        (((m + 3 : ℕ) : ℝ) / ((m + 5 : ℕ) : ℝ)) * (hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) := by
      rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ (3 / 2 : ℝ) ^ (m + 3) * (3 / 2 : ℝ))
      have hrhs : (2 / 3 : ℝ) * (((m + 3 : ℕ) : ℝ) / ((m + 5 : ℕ) : ℝ)) * hCrit (m + 3) *
          ((3 / 2 : ℝ) ^ (m + 3) * (3 / 2 : ℝ)) =
          (((m + 3 : ℕ) : ℝ) / ((m + 5 : ℕ) : ℝ)) * (hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) := by ring
      linarith only [hmul, hrhs]
    refine le_trans hstep (le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) (le_of_eq ?_))
    have hne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne4 : ((m + 4 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne5 : ((m + 5 : ℕ) : ℝ) ≠ 0 := by positivity
    have ha : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by push_cast; ring
    have hb : ((m + 1 + 4 : ℕ) : ℝ) = ((m + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [ha, hb]; field_simp [hne, hne4, hne5]

private lemma summable_inv_mul_succ : Summable (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
  refine summable_of_sum_range_le (fun m => by positivity) (c := 1) (fun N => ?_)
  have htele : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h3]; field_simp [h1, h2]; push_cast; ring
  rw [htele N]
  have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma summable_hCrit_three_halves : Summable (fun n : ℕ => |hCrit n| * (3 / 2 : ℝ) ^ n) := by
  rw [← summable_nat_add_iff 3]
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_inv_mul_succ.mul_left (12 * (hCrit 3 * (3 / 2 : ℝ) ^ 3)))
  rw [abs_of_pos (hCrit_bounds m).1]
  refine le_trans (hCrit_tail_le m) ?_
  have h3pos : 0 ≤ hCrit 3 * (3 / 2 : ℝ) ^ 3 := by rw [hCrit_three]; positivity
  have hle : (1 : ℝ) / (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) ≤
      1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ m + 3 by omega)
    have h2 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (show m + 2 ≤ m + 4 by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 12 * (hCrit 3 * (3 / 2 : ℝ) ^ 3) by linarith)
  calc
    12 / (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * (hCrit 3 * (3 / 2 : ℝ) ^ 3)
      = 12 * (hCrit 3 * (3 / 2 : ℝ) ^ 3) * (1 / (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ))) := by ring
    _ ≤ 12 * (hCrit 3 * (3 / 2 : ℝ) ^ 3) * (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := hmul

noncomputable def Hcrit (v : ℝ) : ℝ := ∑' n : ℕ, hCrit n * v ^ n

private lemma Hcrit_continuousOn : ContinuousOn Hcrit (Set.Icc 0 (3 / 2)) := by
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
    summable_hCrit_three_halves (fun n v hv => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hv.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 n) (abs_nonneg _)

private lemma Hcrit_sq_eq {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    Hcrit v ^ 2 = (3 - 2 * v) ^ 3 * (11 - 2 * v) := by
  have hopen : ∀ r0 : ℝ, 0 < r0 → r0 < 3 / 2 → ∀ x ∈ Set.Icc (0 : ℝ) r0,
      Hcrit x ^ 2 = (3 - 2 * x) ^ 3 * (11 - 2 * x) := by
    intro r0 hr0 hr0_lt
    set r1 : ℝ := (r0 + 3 / 2) / 2
    have hr0_r1 : r0 < r1 := by dsimp only [r1]; linarith
    have hr1_lt : r1 < 3 / 2 := by dsimp only [r1]; linarith
    have hr1_pos : 0 < r1 := by linarith
    have hrat_lt : r1 / (3 / 2 : ℝ) < 1 := (div_lt_one (by norm_num)).mpr hr1_lt
    have hrat_nn : 0 ≤ r1 / (3 / 2 : ℝ) := div_nonneg (le_of_lt hr1_pos) (by norm_num)
    have hC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |hCrit n| * (3 / 2 : ℝ) ^ n ≤ C := by
      have ht := summable_hCrit_three_halves.tendsto_atTop_zero
      rcases Metric.tendsto_atTop.mp ht 1 zero_lt_one with ⟨N0, hN0⟩
      let S := (Finset.range (N0 + 1)).image (fun n => |hCrit n| * (3 / 2 : ℝ) ^ n)
      refine ⟨max 1 (S.sup' ⟨|hCrit 0| * (3 / 2 : ℝ) ^ 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩ id),
        le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n < N0 + 1
      · have hle_sup : id (|hCrit n| * (3 / 2 : ℝ) ^ n) ≤
            S.sup' ⟨|hCrit 0| * (3 / 2 : ℝ) ^ 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩ id := by
          dsimp only [S]
          exact Finset.le_sup' (f := id)
            (Finset.mem_image_of_mem (fun k => |hCrit k| * (3 / 2 : ℝ) ^ k) (Finset.mem_range.mpr hn))
        exact le_trans hle_sup (le_max_right _ _)
      · have h1 := hN0 n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact le_trans (le_of_lt h1) (le_max_left _ _)
    rcases hC_bound with ⟨C, hC_nn, hC_le⟩
    have hsum_d : Summable (fun n : ℕ => ((n : ℝ) * (2 / 3 : ℝ) * C) * (r1 / (3 / 2 : ℝ)) ^ (n - 1)) := by
      have hbase : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r1 / (3 / 2 : ℝ)) ^ n) := by
        have hlim := tendsto_sum_range_succ_mul_pow hrat_nn hrat_lt
        refine summable_of_sum_range_le (fun n => by positivity) (c := 1 / (1 - r1 / (3 / 2 : ℝ)) ^ 2) (fun N => ?_)
        exact Monotone.ge_of_tendsto (fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => by positivity) hlim N
      rw [← summable_nat_add_iff 1]
      have hrew : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) * C) * (r1 / (3 / 2 : ℝ)) ^ (n + 1 - 1)) =
          fun n => ((2 / 3 : ℝ) * C) * (((n + 1 : ℕ) : ℝ) * (r1 / (3 / 2 : ℝ)) ^ n) := by
        funext n; simp only [Nat.add_sub_cancel]; ring
      rw [hrew]; exact hbase.mul_left _
    have hderiv_H : ∀ x ∈ Set.Ioo (-r1) r1,
        HasDerivAt Hcrit (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) x := by
      intro x hx
      refine hasDerivAt_tsum_of_isPreconnected hsum_d isOpen_Ioo isPreconnected_Ioo
        (fun n y _ => (hasDerivAt_pow n y).const_mul (hCrit n))
        (fun n y hy => ?_) (y₀ := 0) (by constructor <;> linarith)
        (summable_of_ne_finset_zero (s := {0}) fun n hn => by
          have hne : n ≠ 0 := Finset.mem_singleton.not.mp hn
          rw [zero_pow hne, mul_zero]) hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
      have hy_abs : |y| ≤ r1 := le_of_lt (abs_lt.mpr hy)
      have hpow : |y| ^ (n - 1) ≤ r1 ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy_abs _
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have h1 : |hCrit (n + 1)| * r1 ^ n = (2 / 3 : ℝ) * (|hCrit (n + 1)| * (3 / 2 : ℝ) ^ (n + 1)) * (r1 / (3 / 2 : ℝ)) ^ n := by
          rw [pow_succ, div_eq_mul_inv (a := r1), mul_pow]
          have h32 : (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ)⁻¹) ^ n = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
          calc
            |hCrit (n + 1)| * r1 ^ n
              = |hCrit (n + 1)| * r1 ^ n * ((3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ)⁻¹) ^ n) := by rw [h32, mul_one]
            _ = _ := by ring
        have h2 := hC_le (n + 1)
        calc
          |hCrit (n + 1)| * (((n + 1 : ℕ) : ℝ) * |y| ^ n)
            ≤ |hCrit (n + 1)| * (((n + 1 : ℕ) : ℝ) * r1 ^ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (abs_nonneg _)
          _ = ((n + 1 : ℕ) : ℝ) * (|hCrit (n + 1)| * r1 ^ n) := by ring
          _ = ((n + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (|hCrit (n + 1)| * (3 / 2 : ℝ) ^ (n + 1)) * (r1 / (3 / 2 : ℝ)) ^ n) := by rw [h1]
          _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * C * (r1 / (3 / 2 : ℝ)) ^ n) := by
              gcongr
          _ = (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) * C) * (r1 / (3 / 2 : ℝ)) ^ n := by ring
    have hODE : ∀ x ∈ Set.Ioo (-r1) r1,
        (33 - 28 * x + 4 * x ^ 2) * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) = (8 * x - 36) * Hcrit x := by
      intro x hx
      have hx_abs : |x| ≤ r1 := le_of_lt (abs_lt.mpr hx)
      have hsum_H : Summable (fun n : ℕ => hCrit n * x ^ n) := by
        refine Summable.of_norm_bounded summable_hCrit_three_halves (fun n => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (le_trans hx_abs (le_of_lt hr1_lt)) n) (abs_nonneg _)
      have hsum_Hp : Summable (fun n : ℕ => hCrit n * ((n : ℝ) * x ^ (n - 1))) := by
        refine Summable.of_norm_bounded hsum_d (fun n => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
        have hpow : |x| ^ (n - 1) ≤ r1 ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg x) hx_abs _
        cases n with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel]
          have h1 : |hCrit (n + 1)| * r1 ^ n = (2 / 3 : ℝ) * (|hCrit (n + 1)| * (3 / 2 : ℝ) ^ (n + 1)) * (r1 / (3 / 2 : ℝ)) ^ n := by
            rw [pow_succ, div_eq_mul_inv (a := r1), mul_pow]
            have h32 : (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ)⁻¹) ^ n = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
            calc
              |hCrit (n + 1)| * r1 ^ n
                = |hCrit (n + 1)| * r1 ^ n * ((3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ)⁻¹) ^ n) := by rw [h32, mul_one]
              _ = _ := by ring
          have h2 := hC_le (n + 1)
          calc
            |hCrit (n + 1)| * (((n + 1 : ℕ) : ℝ) * |x| ^ n)
              ≤ |hCrit (n + 1)| * (((n + 1 : ℕ) : ℝ) * r1 ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (abs_nonneg _)
            _ = ((n + 1 : ℕ) : ℝ) * (|hCrit (n + 1)| * r1 ^ n) := by ring
            _ = ((n + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (|hCrit (n + 1)| * (3 / 2 : ℝ) ^ (n + 1)) * (r1 / (3 / 2 : ℝ)) ^ n) := by rw [h1]
            _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * C * (r1 / (3 / 2 : ℝ)) ^ n) := by gcongr
            _ = (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) * C) * (r1 / (3 / 2 : ℝ)) ^ n := by ring
      have hHp_shift : (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) =
          ∑' n : ℕ, hCrit (n + 1) * (((n + 1 : ℕ) : ℝ) * x ^ n) := by
        rw [hsum_Hp.tsum_eq_zero_add]; simp
      have hsum_Hp1 : Summable (fun n : ℕ => hCrit (n + 1) * (((n + 1 : ℕ) : ℝ) * x ^ n)) :=
        (summable_nat_add_iff 1).mpr hsum_Hp
      have hxHp : x * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) =
          ∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ n) := by
        rw [← tsum_mul_left]
        apply tsum_congr; intro n
        cases n with
        | zero => simp
        | succ n => simp only [Nat.add_sub_cancel, pow_succ']; ring
      have hsum_xHp : Summable (fun n : ℕ => hCrit n * ((n : ℝ) * x ^ n)) := by
        have hrew : (fun n : ℕ => hCrit n * ((n : ℝ) * x ^ n)) = fun n => x * (hCrit n * ((n : ℝ) * x ^ (n - 1))) := by
          funext n; cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel, pow_succ']; ring
        rw [hrew]; exact hsum_Hp.mul_left x
      have hx2Hp : x ^ 2 * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) =
          ∑' n : ℕ, (if 1 ≤ n then hCrit (n - 1) * (((n - 1 : ℕ) : ℝ) * x ^ n) else 0) := by
        rw [← tsum_mul_left]
        have hsum_lhs : Summable (fun n : ℕ => x ^ 2 * (hCrit n * ((n : ℝ) * x ^ (n - 1)))) :=
          hsum_Hp.mul_left (x ^ 2)
        have hsum_rhs : Summable (fun n : ℕ => if 1 ≤ n then hCrit (n - 1) * (((n - 1 : ℕ) : ℝ) * x ^ n) else 0) := by
          rw [← summable_nat_add_iff 1]
          have hrew : (fun n : ℕ => if 1 ≤ n + 1 then hCrit (n + 1 - 1) * (((n + 1 - 1 : ℕ) : ℝ) * x ^ (n + 1)) else 0) =
              fun n => x ^ 2 * (hCrit n * ((n : ℝ) * x ^ (n - 1))) := by
            funext n; simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
            cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring
          rw [hrew]; exact hsum_lhs
        rw [hsum_rhs.tsum_eq_zero_add]
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add]
        apply tsum_congr; intro n
        simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring
      have hxH : x * Hcrit x = ∑' n : ℕ, (if 1 ≤ n then hCrit (n - 1) * x ^ n else 0) := by
        unfold Hcrit; rw [← tsum_mul_left]
        have hsum_rhs : Summable (fun n : ℕ => if 1 ≤ n then hCrit (n - 1) * x ^ n else 0) := by
          rw [← summable_nat_add_iff 1]
          have hrew : (fun n : ℕ => if 1 ≤ n + 1 then hCrit (n + 1 - 1) * x ^ (n + 1) else 0) =
              fun n => x * (hCrit n * x ^ n) := by
            funext n; simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ']; ring
          rw [hrew]; exact hsum_H.mul_left x
        rw [hsum_rhs.tsum_eq_zero_add]
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add]
        apply tsum_congr; intro n
        simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ']; ring
      have hsum_x2Hp : Summable (fun n : ℕ => if 1 ≤ n then hCrit (n - 1) * (((n - 1 : ℕ) : ℝ) * x ^ n) else 0) := by
        rw [← summable_nat_add_iff 1]
        have hrew : (fun n : ℕ => if 1 ≤ n + 1 then hCrit (n + 1 - 1) * (((n + 1 - 1 : ℕ) : ℝ) * x ^ (n + 1)) else 0) =
            fun n => x ^ 2 * (hCrit n * ((n : ℝ) * x ^ (n - 1))) := by
          funext n; simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring
        rw [hrew]; exact hsum_Hp.mul_left (x ^ 2)
      have hsum_xH : Summable (fun n : ℕ => if 1 ≤ n then hCrit (n - 1) * x ^ n else 0) := by
        rw [← summable_nat_add_iff 1]
        have hrew : (fun n : ℕ => if 1 ≤ n + 1 then hCrit (n + 1 - 1) * x ^ (n + 1) else 0) =
            fun n => x * (hCrit n * x ^ n) := by
          funext n; simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ']; ring
        rw [hrew]; exact hsum_H.mul_left x
      have hdiff_zero :
          (33 - 28 * x + 4 * x ^ 2) * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) - (8 * x - 36) * Hcrit x = 0 := by
        have hexp : (33 - 28 * x + 4 * x ^ 2) * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) - (8 * x - 36) * Hcrit x =
            33 * (∑' n : ℕ, hCrit (n + 1) * (((n + 1 : ℕ) : ℝ) * x ^ n)) +
            (-28) * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ n)) +
            4 * (∑' n : ℕ, if 1 ≤ n then hCrit (n - 1) * (((n - 1 : ℕ) : ℝ) * x ^ n) else 0) +
            (-8) * (∑' n : ℕ, if 1 ≤ n then hCrit (n - 1) * x ^ n else 0) +
            36 * (∑' n : ℕ, hCrit n * x ^ n) := by
          rw [← hHp_shift, ← hxHp, ← hx2Hp, ← hxH]; unfold Hcrit; ring
        rw [hexp, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        rw [← (hsum_Hp1.mul_left 33).tsum_add (hsum_xHp.mul_left (-28)),
            ← ((hsum_Hp1.mul_left 33).add (hsum_xHp.mul_left (-28))).tsum_add (hsum_x2Hp.mul_left 4),
            ← (((hsum_Hp1.mul_left 33).add (hsum_xHp.mul_left (-28))).add (hsum_x2Hp.mul_left 4)).tsum_add (hsum_xH.mul_left (-8)),
            ← ((((hsum_Hp1.mul_left 33).add (hsum_xHp.mul_left (-28))).add (hsum_x2Hp.mul_left 4)).add (hsum_xH.mul_left (-8))).tsum_add (hsum_H.mul_left 36)]
        have hzero_fn : (fun n : ℕ =>
            33 * (hCrit (n + 1) * (((n + 1 : ℕ) : ℝ) * x ^ n)) +
            -28 * (hCrit n * ((n : ℝ) * x ^ n)) +
            4 * (if 1 ≤ n then hCrit (n - 1) * (((n - 1 : ℕ) : ℝ) * x ^ n) else 0) +
            -8 * (if 1 ≤ n then hCrit (n - 1) * x ^ n else 0) +
            36 * (hCrit n * x ^ n)) = fun _ => 0 := by
          funext n
          cases n with
          | zero =>
            simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add, Nat.cast_zero, pow_zero, mul_one, mul_zero, add_zero]
            norm_num [hCrit]; ring
          | succ n =>
            simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
            have hr := hCrit_rec n
            have hgoal : 33 * (hCrit (n + 2) * (((n + 2 : ℕ) : ℝ) * x ^ (n + 1))) +
                -28 * (hCrit (n + 1) * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1))) +
                4 * (hCrit n * ((n : ℝ) * x ^ (n + 1))) +
                -8 * (hCrit n * x ^ (n + 1)) +
                36 * (hCrit (n + 1) * x ^ (n + 1)) =
                (33 * ((n + 2 : ℕ) : ℝ) * hCrit (n + 2) -
                  ((28 * ((n + 1 : ℕ) : ℝ) - 36) * hCrit (n + 1) + (12 - 4 * ((n + 1 : ℕ) : ℝ)) * hCrit n)) * x ^ (n + 1) := by
              push_cast; ring
            rw [hgoal, hr, sub_self, zero_mul]
        rw [hzero_fn, tsum_zero]
      linarith
    let Q : ℝ → ℝ := fun x => Hcrit x ^ 2 / ((3 - 2 * x) ^ 3 * (11 - 2 * x))
    have hQ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) r0, HasDerivAt Q 0 x := by
      intro x hx
      have hx_open : x ∈ Set.Ioo (-r1) r1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hH := hderiv_H x hx_open
      have hH2 : HasDerivAt (fun y => Hcrit y ^ 2) (2 * Hcrit x * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1)))) x :=
        (hH.pow 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y : ℝ => 3 - 2 * y) (-2) x :=
        ((hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by norm_num)
      have h3p : HasDerivAt (fun y : ℝ => (3 - 2 * y) ^ 3) (3 * (3 - 2 * x) ^ 2 * (-2)) x :=
        (h3.pow 3).congr_deriv (by ring)
      have h11 : HasDerivAt (fun y : ℝ => 11 - 2 * y) (-2) x :=
        ((hasDerivAt_const x (11 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by norm_num)
      have hden : HasDerivAt (fun y : ℝ => (3 - 2 * y) ^ 3 * (11 - 2 * y))
          (3 * (3 - 2 * x) ^ 2 * (-2) * (11 - 2 * x) + (3 - 2 * x) ^ 3 * (-2)) x := h3p.mul h11
      have hden_ne : (3 - 2 * x) ^ 3 * (11 - 2 * x) ≠ 0 := by
        have h1 : 0 < 3 - 2 * x := by linarith [hx.2]
        have h2 : 0 < 11 - 2 * x := by linarith [hx.2]
        exact ne_of_gt (mul_pos (pow_pos h1 3) h2)
      have hdiv : HasDerivAt Q
          ((2 * Hcrit x * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) * ((3 - 2 * x) ^ 3 * (11 - 2 * x)) -
            Hcrit x ^ 2 * (3 * (3 - 2 * x) ^ 2 * (-2) * (11 - 2 * x) + (3 - 2 * x) ^ 3 * (-2))) /
            ((3 - 2 * x) ^ 3 * (11 - 2 * x)) ^ 2) x :=
        hH2.fun_div hden hden_ne
      refine hdiv.congr_deriv ?_
      have hnum0 : 2 * Hcrit x * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) *
          ((3 - 2 * x) ^ 3 * (11 - 2 * x)) -
          Hcrit x ^ 2 * (3 * (3 - 2 * x) ^ 2 * (-2) * (11 - 2 * x) + (3 - 2 * x) ^ 3 * (-2)) = 0 := by
        have hfac : 2 * Hcrit x * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) *
            ((3 - 2 * x) ^ 3 * (11 - 2 * x)) -
            Hcrit x ^ 2 * (3 * (3 - 2 * x) ^ 2 * (-2) * (11 - 2 * x) + (3 - 2 * x) ^ 3 * (-2)) =
            2 * Hcrit x * (3 - 2 * x) ^ 2 *
              ((33 - 28 * x + 4 * x ^ 2) * (∑' n : ℕ, hCrit n * ((n : ℝ) * x ^ (n - 1))) - (8 * x - 36) * Hcrit x) := by ring
        rw [hfac, hODE x hx_open, sub_self, mul_zero]
      rw [hnum0, zero_div]
    have hQ_cont : ContinuousOn Q (Set.Icc 0 r0) := fun x hx => (hQ_deriv x hx).continuousAt.continuousWithinAt
    have hQ_diff : DifferentiableOn ℝ Q (interior (Set.Icc 0 r0)) := fun x hx =>
      (hQ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    have hQ_d0 : ∀ x ∈ interior (Set.Icc 0 r0), deriv Q x = 0 := fun x hx =>
      (hQ_deriv x (interior_subset hx)).deriv
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r0) hQ_cont hQ_diff (fun x hx => by rw [hQ_d0 x hx])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 r0) hQ_cont hQ_diff (fun x hx => by rw [hQ_d0 x hx])
    have hQ0 : Q 0 = 1 := by
      have hH0 : Hcrit 0 = 3 * Real.sqrt 33 := by
        unfold Hcrit; rw [tsum_eq_single 0]
        · simp [hCrit]
        · intro n hn; rw [zero_pow hn, mul_zero]
      dsimp only [Q]; rw [hH0]
      have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      have hnum : (3 * Real.sqrt 33) ^ 2 = 297 := by nlinarith
      rw [hnum]; norm_num
    intro x hx
    have hle := hmono ⟨le_refl 0, le_of_lt hr0⟩ hx hx.1
    have hge := hanti ⟨le_refl 0, le_of_lt hr0⟩ hx hx.1
    have hQx : Q x = 1 := by linarith
    have hden_ne : (3 - 2 * x) ^ 3 * (11 - 2 * x) ≠ 0 := by
      have h1 : 0 < 3 - 2 * x := by linarith [hx.2]
      have h2 : 0 < 11 - 2 * x := by linarith [hx.2]
      exact ne_of_gt (mul_pos (pow_pos h1 3) h2)
    have hQx' : Hcrit x ^ 2 = 1 * ((3 - 2 * x) ^ 3 * (11 - 2 * x)) := (div_eq_iff hden_ne).mp hQx
    linarith
  by_cases hv_lt : v < 3 / 2
  · exact hopen ((v + 3 / 2) / 2) (by linarith) (by linarith) v ⟨hv0, by linarith⟩
  · have hv_eq : v = 3 / 2 := le_antisymm hv (not_lt.mp hv_lt)
    subst hv_eq
    let f : ℝ → ℝ := fun x => Hcrit x ^ 2 - (3 - 2 * x) ^ 3 * (11 - 2 * x)
    have hf_cont : ContinuousOn f (Set.Icc 0 (3 / 2)) :=
      (Hcrit_continuousOn.pow 2).sub
        (((continuous_const.sub (continuous_const.mul continuous_id)).pow 3).mul
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    have hf_lim : Filter.Tendsto (fun k : ℕ => f (3 / 2 - 1 / ((k + 2 : ℕ) : ℝ))) Filter.atTop (nhds (f (3 / 2))) := by
      have hseq : Filter.Tendsto (fun k : ℕ => (3 / 2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhdsWithin (3 / 2) (Set.Icc 0 (3 / 2))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_atTop.mpr ⟨0, fun k _ => ?_⟩⟩
        · have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
            have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
            exact hbase.congr fun k => by dsimp only [Function.comp]; push_cast; ring
          simpa using tendsto_const_nhds.sub h0
        · have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
          have hinv : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
          have hinv0 : 0 < (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
          exact ⟨by linarith, by linarith⟩
      exact (hf_cont (3 / 2) ⟨by norm_num, le_refl _⟩).tendsto.comp hseq
    have hf_zero : ∀ k : ℕ, f (3 / 2 - 1 / ((k + 2 : ℕ) : ℝ)) = 0 := by
      intro k
      set x := (3 / 2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
      have hinv : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      have hinv0 : 0 < (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
      have hx0 : 0 ≤ x := by dsimp only [x]; linarith
      have hxlt : x < 3 / 2 := by dsimp only [x]; linarith
      have := hopen ((x + 3 / 2) / 2) (by linarith) (by linarith) x ⟨hx0, by linarith⟩
      dsimp only [f]; linarith
    have hf32 : f (3 / 2) = 0 := tendsto_nhds_unique hf_lim (by simp_rw [hf_zero]; exact tendsto_const_nhds)
    dsimp only [f] at hf32; linarith

private lemma Hcrit_eq {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    Hcrit v = (3 - 2 * v) * Real.sqrt ((3 - 2 * v) * (11 - 2 * v)) := by
  have hsq := Hcrit_sq_eq hv0 hv
  have hR_nn : 0 ≤ (3 - 2 * v) * Real.sqrt ((3 - 2 * v) * (11 - 2 * v)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hR_sq : ((3 - 2 * v) * Real.sqrt ((3 - 2 * v) * (11 - 2 * v))) ^ 2 = (3 - 2 * v) ^ 3 * (11 - 2 * v) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
  have hH_nn : 0 ≤ Hcrit v := by
    by_cases hv32 : v = 3 / 2
    · subst hv32; nlinarith [hsq]
    · by_contra hneg
      push Not at hneg
      have hH0 : 0 < Hcrit 0 := by
        unfold Hcrit; rw [tsum_eq_single 0]
        · simp only [pow_zero, mul_one, hCrit]; positivity
        · intro n hn; rw [zero_pow hn, mul_zero]
      have hcont := Hcrit_continuousOn.mono (Set.Icc_subset_Icc_right hv)
      have h0mem : (0 : ℝ) ∈ Set.Icc (Hcrit v) (Hcrit 0) := ⟨le_of_lt hneg, le_of_lt hH0⟩
      rcases intermediate_value_Icc' hv0 hcont h0mem with ⟨c, hc, hc0⟩
      have hcsq := Hcrit_sq_eq hc.1 (le_trans hc.2 hv)
      rw [hc0] at hcsq
      have hclt : c < 3 / 2 := lt_of_le_of_lt hc.2 (lt_of_le_of_ne hv hv32)
      have hpos : 0 < (3 - 2 * c) ^ 3 * (11 - 2 * c) := mul_pos (pow_pos (by linarith) 3) (by linarith)
      nlinarith
  nlinarith

noncomputable def aCrit : ℕ → ℝ
  | 0 => hCrit 0
  | 1 => 1 + hCrit 1
  | 2 => -4 + hCrit 2
  | m + 3 => hCrit (m + 3)

private lemma summable_aCrit_three_halves : Summable (fun m : ℕ => |aCrit m| * (3 / 2 : ℝ) ^ m) := by
  rw [← summable_nat_add_iff 3]
  have hrew : (fun m : ℕ => |aCrit (m + 3)| * (3 / 2 : ℝ) ^ (m + 3)) =
      fun m => |hCrit (m + 3)| * (3 / 2 : ℝ) ^ (m + 3) := by funext m; rfl
  rw [hrew]
  exact (summable_nat_add_iff 3).mpr summable_hCrit_three_halves

private lemma summable_aCrit : Summable aCrit := by
  refine Summable.of_norm_bounded summable_aCrit_three_halves (fun m => ?_)
  rw [Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg (aCrit m)]

private lemma tsum_aCrit_mul_pow {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    (∑' m : ℕ, aCrit m * v ^ m) = -4 * v ^ 2 + v + Hcrit v := by
  have hsum_a : Summable (fun m : ℕ => aCrit m * v ^ m) := by
    refine Summable.of_norm_bounded summable_aCrit_three_halves (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv m) (abs_nonneg _)
  have hsum_h : Summable (fun m : ℕ => hCrit m * v ^ m) := by
    refine Summable.of_norm_bounded summable_hCrit_three_halves (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv m) (abs_nonneg _)
  unfold Hcrit
  rw [← hsum_a.sum_add_tsum_nat_add 3, ← hsum_h.sum_add_tsum_nat_add 3]
  have htail : (∑' m : ℕ, aCrit (m + 3) * v ^ (m + 3)) = ∑' m : ℕ, hCrit (m + 3) * v ^ (m + 3) := rfl
  rw [htail, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp only [aCrit]; ring

private lemma tsum_aCrit_eq_zero : (∑' m : ℕ, aCrit m) = 0 := by
  have h1 := tsum_aCrit_mul_pow (v := 1) (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at h1
  rw [h1, Hcrit_eq (by norm_num) (by norm_num)]
  have h9 : Real.sqrt ((3 - 2 * 1) * (11 - 2 * 1)) = 3 := by
    rw [show (3 - 2 * 1 : ℝ) * (11 - 2 * 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]; norm_num

noncomputable def gCrit : ℕ → ℝ
  | 0 => (27 - hCrit 0) / 8
  | k + 1 => (1 / 8 : ℝ) * ∑' m : ℕ, aCrit (k + 2 + m)

private lemma gCrit_tail_eq (k : ℕ) :
    gCrit k - (if k = 0 then (27 / 8 : ℝ) else 0) = (1 / 8 : ℝ) * ∑' m : ℕ, aCrit (k + 1 + m) := by
  cases k with
  | zero =>
    simp only [↓reduceIte, gCrit]
    have h0 := summable_aCrit.tsum_eq_zero_add
    rw [tsum_aCrit_eq_zero] at h0
    have hsh : (∑' m : ℕ, aCrit (0 + 1 + m)) = ∑' m : ℕ, aCrit (m + 1) := by
      apply tsum_congr; intro m; congr 1; omega
    have ha0 : aCrit 0 = hCrit 0 := rfl
    rw [hsh]; rw [ha0] at h0; linarith
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, gCrit]

private lemma gCrit_nonneg (k : ℕ) : 0 ≤ gCrit k := by
  cases k with
  | zero =>
    dsimp only [gCrit, hCrit]
    have hsq : Real.sqrt 33 ≤ 9 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  | succ k =>
    cases k with
    | zero =>
      dsimp only [gCrit]
      have h2 := summable_aCrit.sum_add_tsum_nat_add 2
      rw [tsum_aCrit_eq_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h2
      have hsh : (∑' m : ℕ, aCrit (0 + 2 + m)) = ∑' m : ℕ, aCrit (m + 2) := by
        apply tsum_congr; intro m; congr 1; omega
      rw [hsh]
      have hsum2 : ∑' m : ℕ, aCrit (m + 2) = -(aCrit 0 + aCrit 1) := by linarith
      rw [hsum2]; dsimp only [aCrit, hCrit]
      have h33 : (11 : ℝ) ≤ 3 * Real.sqrt 33 := by
        have h1 : (11 / 3 : ℝ) ≤ Real.sqrt 33 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      linarith
    | succ k =>
      dsimp only [gCrit]
      refine mul_nonneg (by norm_num) (tsum_nonneg fun m => ?_)
      have hm : k + 1 + 2 + m = (k + m) + 3 := by omega
      rw [hm]; dsimp only [aCrit]; exact le_of_lt (hCrit_bounds (k + m)).1

private lemma summable_gCrit_three_halves : Summable (fun k : ℕ => gCrit k * (3 / 2 : ℝ) ^ k) := by
  rw [← summable_nat_add_iff 2]
  refine summable_of_sum_range_le (fun k => mul_nonneg (gCrit_nonneg _) (by positivity))
    (c := (1 / 4 : ℝ) * ∑' m : ℕ, hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) (fun N => ?_)
  have hsum_h3 : Summable (fun m : ℕ => hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) := by
    have h1 := (summable_nat_add_iff 3).mpr summable_hCrit_three_halves
    exact h1.congr fun m => by rw [abs_of_pos (hCrit_bounds m).1]
  have hsum_k : ∀ k ∈ Finset.range N,
      gCrit (k + 2) * (3 / 2 : ℝ) ^ (k + 2) =
        ∑' m : ℕ, if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0 := by
    intro k _
    have hsum_m : Summable (fun m : ℕ => if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) := by
      rw [← summable_nat_add_iff k]
      have hrew : (fun m : ℕ => if k ≤ m + k then (1 / 8 : ℝ) * hCrit (m + k + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) =
          fun m => ((1 / 8 : ℝ) * (3 / 2 : ℝ) ^ (k + 2)) * aCrit (k + 3 + m) := by
        funext m; simp only [Nat.le_add_left, ↓reduceIte]
        have hm : k + 3 + m = (m + k) + 3 := by omega
        rw [hm]; dsimp only [aCrit]; ring
      rw [hrew]; exact ((summable_nat_add_iff (k + 3)).mpr summable_aCrit).congr (fun m => by
        congr 1; omega) |>.mul_left _
    rw [← hsum_m.sum_add_tsum_nat_add k]
    have h0 : ∑ m ∈ Finset.range k, (if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [Finset.mem_range] at hm; simp [show ¬ (k ≤ m) by omega]
    rw [h0, zero_add]; dsimp only [gCrit]
    rw [mul_comm _ ((3 / 2 : ℝ) ^ (k + 2)), ← mul_assoc, ← tsum_mul_left]
    apply tsum_congr; intro m
    simp only [Nat.le_add_left, ↓reduceIte]
    have hm : k + 1 + 2 + m = (m + k) + 3 := by omega
    rw [hm]; dsimp only [aCrit]; ring
  rw [Finset.sum_congr rfl hsum_k]
  have hsum_each : ∀ k ∈ Finset.range N,
      Summable (fun m : ℕ => if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) := by
    intro k _
    rw [← summable_nat_add_iff k]
    have hrew : (fun m : ℕ => if k ≤ m + k then (1 / 8 : ℝ) * hCrit (m + k + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) =
        fun m => ((1 / 8 : ℝ) * (3 / 2 : ℝ) ^ (k + 2)) * aCrit (m + (k + 3)) := by
      funext m; simp only [Nat.le_add_left, ↓reduceIte]
      have hm : m + (k + 3) = (m + k) + 3 := by omega
      rw [hm]; dsimp only [aCrit]; ring
    rw [hrew]; exact ((summable_nat_add_iff (k + 3)).mpr summable_aCrit).mul_left _
  rw [← Summable.tsum_finsetSum hsum_each]
  have hsum_tot : Summable (fun m : ℕ => ∑ k ∈ Finset.range N,
      if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) := by
    refine Summable.of_nonneg_of_le (fun m => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hCrit_bounds m).1)) (by positivity)
      · exact le_refl 0)
      (fun m => ?_) (hsum_h3.mul_left (1 / 4 : ℝ))
    have hle : (∑ k ∈ Finset.range N, if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) ≤
        ∑ k ∈ Finset.range (m + 1), (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ =>
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hCrit_bounds m).1)) (by positivity))
      rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr (by omega)
    refine le_trans hle ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2) ≤ 2 * (3 / 2 : ℝ) ^ (m + 3) := by
      have h1 : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2) = (9 / 4 : ℝ) * ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add]; norm_num; ring
      have h2 := geom_sum_mul (3 / 2 : ℝ) (m + 1)
      have h3 : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ k = 2 * ((3 / 2 : ℝ) ^ (m + 1) - 1) := by linarith
      rw [h1, h3]
      have hpow : (3 / 2 : ℝ) ^ (m + 3) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_add]; norm_num; ring
      rw [hpow]; linarith
    have hnn : 0 ≤ (1 / 8 : ℝ) * hCrit (m + 3) := mul_nonneg (by norm_num) (le_of_lt (hCrit_bounds m).1)
    calc
      (1 / 8 : ℝ) * hCrit (m + 3) * ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2)
        ≤ (1 / 8 : ℝ) * hCrit (m + 3) * (2 * (3 / 2 : ℝ) ^ (m + 3)) := mul_le_mul_of_nonneg_left hgeom hnn
      _ = (1 / 4 : ℝ) * (hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) := by ring
  rw [← tsum_mul_left]
  refine hsum_tot.tsum_le_tsum (fun m => ?_) (hsum_h3.mul_left (1 / 4 : ℝ))
  have hle : (∑ k ∈ Finset.range N, if k ≤ m then (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) else 0) ≤
      ∑ k ∈ Finset.range (m + 1), (1 / 8 : ℝ) * hCrit (m + 3) * (3 / 2 : ℝ) ^ (k + 2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hCrit_bounds m).1)) (by positivity))
    rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr (by omega)
  refine le_trans hle ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2) ≤ 2 * (3 / 2 : ℝ) ^ (m + 3) := by
    have h1 : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2) = (9 / 4 : ℝ) * ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_add]; norm_num; ring
    have h2 := geom_sum_mul (3 / 2 : ℝ) (m + 1)
    have h3 : ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ k = 2 * ((3 / 2 : ℝ) ^ (m + 1) - 1) := by linarith
    rw [h1, h3]
    have hpow : (3 / 2 : ℝ) ^ (m + 3) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_add]; norm_num; ring
    rw [hpow]; linarith
  have hnn : 0 ≤ (1 / 8 : ℝ) * hCrit (m + 3) := mul_nonneg (by norm_num) (le_of_lt (hCrit_bounds m).1)
  calc
    (1 / 8 : ℝ) * hCrit (m + 3) * ∑ k ∈ Finset.range (m + 1), (3 / 2 : ℝ) ^ (k + 2)
      ≤ (1 / 8 : ℝ) * hCrit (m + 3) * (2 * (3 / 2 : ℝ) ^ (m + 3)) := mul_le_mul_of_nonneg_left hgeom hnn
    _ = (1 / 4 : ℝ) * (hCrit (m + 3) * (3 / 2 : ℝ) ^ (m + 3)) := by ring

private lemma Gcrit_eq {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    8 * (v - 1) * ((∑' k : ℕ, gCrit k * v ^ k) - 27 / 8) =
      -4 * v ^ 2 + v + (3 - 2 * v) * Real.sqrt ((3 - 2 * v) * (11 - 2 * v)) := by
  have hsum_g : Summable (fun k : ℕ => gCrit k * v ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hv0 k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv k) (gCrit_nonneg k))
      summable_gCrit_three_halves
  let tailA : ℕ → ℝ := fun k => ∑' m : ℕ, aCrit (k + 1 + m)
  have hsum_t : Summable (fun k : ℕ => tailA k * v ^ k) := by
    have hrew : (fun k : ℕ => tailA k * v ^ k) =
        fun k => 8 * (gCrit k * v ^ k - (if k = 0 then (27 / 8 : ℝ) * v ^ k else 0)) := by
      funext k; have h := gCrit_tail_eq k; dsimp only [tailA]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, pow_zero, mul_one] at h ⊢; linarith
      · simp only [hk, ↓reduceIte, sub_zero] at h ⊢
        have h1 : ∑' m : ℕ, aCrit (k + 1 + m) = 8 * gCrit k := by linarith
        rw [h1]; ring
    rw [hrew]
    refine (hsum_g.sub (summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp [Finset.mem_singleton.not.mp hk])).mul_left 8
  have htsum_t : ∑' k : ℕ, tailA k * v ^ k = 8 * ((∑' k : ℕ, gCrit k * v ^ k) - 27 / 8) := by
    have hrew : (fun k : ℕ => tailA k * v ^ k) =
        fun k => 8 * (gCrit k * v ^ k) - (if k = 0 then (27 : ℝ) else 0) := by
      funext k; have h := gCrit_tail_eq k; dsimp only [tailA]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, pow_zero, mul_one] at h ⊢; linarith
      · simp only [hk, ↓reduceIte, sub_zero] at h ⊢
        have h1 : ∑' m : ℕ, aCrit (k + 1 + m) = 8 * gCrit k := by linarith
        rw [h1]; ring
    have hite : (∑' k : ℕ, if k = 0 then (27 : ℝ) else 0) = 27 := by
      rw [tsum_eq_single 0 (fun k hk => by simp [hk])]; simp
    rw [hrew, (hsum_g.mul_left 8).tsum_sub (summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp [Finset.mem_singleton.not.mp hk]), tsum_mul_left, hite]
    ring
  have htele : (v - 1) * ∑' k : ℕ, tailA k * v ^ k = ∑' m : ℕ, aCrit m * v ^ m := by
    have hsum_v : Summable (fun k : ℕ => tailA k * v ^ (k + 1)) := by
      have hrew : (fun k : ℕ => tailA k * v ^ (k + 1)) = fun k => v * (tailA k * v ^ k) := by
        funext k; rw [pow_succ']; ring
      rw [hrew]; exact hsum_t.mul_left v
    have hsum_t1 : Summable (fun k : ℕ => tailA (k + 1) * v ^ (k + 1)) := (summable_nat_add_iff 1).mpr hsum_t
    have hsub : (v - 1) * ∑' k : ℕ, tailA k * v ^ k =
        (∑' k : ℕ, tailA k * v ^ (k + 1)) - ∑' k : ℕ, tailA k * v ^ k := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      congr 1; apply tsum_congr; intro k; rw [pow_succ']; ring
    rw [hsub, hsum_t.tsum_eq_zero_add, pow_zero, mul_one]
    have h1 : (∑' k : ℕ, tailA k * v ^ (k + 1)) - (tailA 0 + ∑' k : ℕ, tailA (k + 1) * v ^ (k + 1)) =
        -tailA 0 + ∑' k : ℕ, (tailA k - tailA (k + 1)) * v ^ (k + 1) := by
      have hdiff : (∑' k : ℕ, tailA k * v ^ (k + 1)) - ∑' k : ℕ, tailA (k + 1) * v ^ (k + 1) =
          ∑' k : ℕ, (tailA k - tailA (k + 1)) * v ^ (k + 1) := by
        rw [← hsum_v.tsum_sub hsum_t1]; apply tsum_congr; intro k; ring
      linarith
    rw [h1]
    have hstep : ∀ k : ℕ, tailA k - tailA (k + 1) = aCrit (k + 1) := by
      intro k; dsimp only [tailA]
      have hsk : Summable (fun m : ℕ => aCrit (k + 1 + m)) :=
        ((summable_nat_add_iff (k + 1)).mpr summable_aCrit).congr fun m => by congr 1; omega
      rw [hsk.tsum_eq_zero_add]
      have hsh : (∑' m : ℕ, aCrit (k + 1 + (m + 1))) = ∑' m : ℕ, aCrit (k + 1 + 1 + m) := by
        apply tsum_congr; intro m; congr 1; omega
      rw [hsh]; simp
    have ht0 : -tailA 0 = aCrit 0 := by
      have h0 := summable_aCrit.tsum_eq_zero_add
      rw [tsum_aCrit_eq_zero] at h0
      dsimp only [tailA]
      have hsh : (∑' m : ℕ, aCrit (0 + 1 + m)) = ∑' m : ℕ, aCrit (m + 1) := by
        apply tsum_congr; intro m; congr 1; omega
      rw [hsh]; linarith
    simp_rw [hstep, ht0]
    have hsum_a : Summable (fun m : ℕ => aCrit m * v ^ m) := by
      refine Summable.of_norm_bounded summable_aCrit_three_halves (fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hv0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv m) (abs_nonneg _)
    rw [hsum_a.tsum_eq_zero_add, pow_zero, mul_one]
  rw [← Hcrit_eq hv0 hv, ← tsum_aCrit_mul_pow hv0 hv, ← htele, htsum_t]; ring

private lemma Gcrit_at_three_halves : (∑' k : ℕ, gCrit k * (3 / 2 : ℝ) ^ k) = 3 / 2 := by
  have h := Gcrit_eq (v := 3 / 2) (by norm_num) (le_refl _)
  norm_num at h; linarith

private lemma Gcrit_quad {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) (hv1 : v ≠ 1) :
    let W := ∑' k : ℕ, gCrit k * v ^ k
    rhoDom * ((v - 1) * W - rhoDom * v * (27 / 16 : ℝ)) * W =
      (v - 1 - rhoDom * v ^ 2) * (W - 1) := by
  intro W
  have h := Gcrit_eq hv0 hv
  change 8 * (v - 1) * (W - 27 / 8) = -4 * v ^ 2 + v + (3 - 2 * v) * Real.sqrt ((3 - 2 * v) * (11 - 2 * v)) at h
  have hsq : (8 * (v - 1) * (W - 27 / 8) - (-4 * v ^ 2 + v)) ^ 2 = (3 - 2 * v) ^ 3 * (11 - 2 * v) := by
    rw [h, add_sub_cancel_left, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
  have hpoly : (8 * (v - 1) * (W - 27 / 8) - (-4 * v ^ 2 + v)) ^ 2 - (3 - 2 * v) ^ 3 * (11 - 2 * v) =
      432 * (v - 1) * (rhoDom * ((v - 1) * W - rhoDom * v * (27 / 16 : ℝ)) * W -
        (v - 1 - rhoDom * v ^ 2) * (W - 1)) := by
    unfold rhoDom; ring
  have hmul0 : 432 * (v - 1) * (rhoDom * ((v - 1) * W - rhoDom * v * (27 / 16 : ℝ)) * W -
      (v - 1 - rhoDom * v ^ 2) * (W - 1)) = 0 := by linarith
  have hne : 432 * (v - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hv1)
  have h0 := (mul_eq_zero.mp hmul0).resolve_left hne
  linarith

private lemma Gcrit_at_rRho :
    (∑' k : ℕ, gCrit k * ((1 - qRho)⁻¹) ^ k) = (27 / 16 : ℝ) * (1 - qRho) := by
  have hq0 := qRho_pos
  have hq1 := qRho_lt_half
  have hr_gt1 : 1 < (1 - qRho)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hr_lt : (1 - qRho)⁻¹ < 3 / 2 := by
    have h := r_of_qOfW_lt_one_add (w := 1 / 2) (by norm_num) (le_refl _)
    change (1 - qRho)⁻¹ < 1 + 1 / 2 at h; linarith
  have hq := Gcrit_quad (by linarith : 0 ≤ (1 - qRho)⁻¹) (le_of_lt hr_lt) (ne_of_gt hr_gt1)
  dsimp only at hq
  set W := ∑' k : ℕ, gCrit k * ((1 - qRho)⁻¹) ^ k
  have hzero : (1 - qRho)⁻¹ - 1 - rhoDom * ((1 - qRho)⁻¹) ^ 2 = 0 := by
    rw [← qRho_mul_one_sub]
    have h1mq : 1 - qRho ≠ 0 := by linarith
    field_simp [h1mq]; ring
  rw [hzero, zero_mul] at hq
  have hW_pos : 0 < W := by
    have hsum_g : Summable (fun k : ℕ => gCrit k * ((1 - qRho)⁻¹) ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (gCrit_nonneg k) (by positivity))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_of_lt hr_lt) k) (gCrit_nonneg k))
        summable_gCrit_three_halves
    have h0 := hsum_g.le_tsum 0 (fun k _ => mul_nonneg (gCrit_nonneg k) (by positivity))
    have hg0 : 0 < gCrit 0 := by
      dsimp only [gCrit, hCrit]
      have hsq : Real.sqrt 33 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    simp only [pow_zero, mul_one] at h0
    exact lt_of_lt_of_le hg0 h0
  have hfac : ((1 - qRho)⁻¹ - 1) * W - rhoDom * (1 - qRho)⁻¹ * (27 / 16 : ℝ) = 0 := by
    have hrho0 : rhoDom ≠ 0 := by unfold rhoDom; norm_num
    have hne : rhoDom * W ≠ 0 := mul_ne_zero hrho0 (ne_of_gt hW_pos)
    have : rhoDom * W * (((1 - qRho)⁻¹ - 1) * W - rhoDom * (1 - qRho)⁻¹ * (27 / 16 : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have h1mq : 1 - qRho ≠ 0 := by linarith
  have hqne : qRho ≠ 0 := ne_of_gt hq0
  have hr_eq : (1 - qRho)⁻¹ - 1 = qRho * (1 - qRho)⁻¹ := by field_simp [h1mq]; ring
  rw [hr_eq, ← qRho_mul_one_sub] at hfac
  have hcancel : qRho * (1 - qRho)⁻¹ * (W - (27 / 16 : ℝ) * (1 - qRho)) = 0 := by
    have : qRho * (1 - qRho)⁻¹ * W - qRho * (1 - qRho) * (1 - qRho)⁻¹ * (27 / 16 : ℝ) =
        qRho * (1 - qRho)⁻¹ * (W - (27 / 16 : ℝ) * (1 - qRho)) := by ring
    linarith
  have hne2 : qRho * (1 - qRho)⁻¹ ≠ 0 := mul_ne_zero hqne (inv_ne_zero h1mq)
  have h0 := (mul_eq_zero.mp hcancel).resolve_left hne2
  linarith

theorem W_ser_le_three_halves {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (_hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    W_ser lam (qOfW w) v ≤ ENNReal.ofReal (3 / 2) := by
  let G : ℕ → ENNReal := fun k => ENNReal.ofReal (gCrit k)
  have hG_eval : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 2 →
      evalS G x = ENNReal.ofReal (∑' k : ℕ, gCrit k * x ^ k) := by
    intro x hx0 hx
    have hsum_x : Summable (fun k : ℕ => gCrit k * x ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hx0 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx k) (gCrit_nonneg k))
        summable_gCrit_three_halves
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hx0 k)) hsum_x]
    unfold evalS G; apply tsum_congr; intro k
    rw [ENNReal.ofReal_mul (gCrit_nonneg k), ENNReal.ofReal_pow hx0]
  have hG_R1 : evalS (R_coeff qRho G) 1 = ENNReal.ofReal (27 / 16) := by
    rw [evalS_R_coeff_at_one qRho_pos qRho_lt_half G]
    have hr0 : 0 ≤ (1 - qRho)⁻¹ := inv_nonneg.mpr (by linarith [qRho_lt_half])
    have hr_lt : (1 - qRho)⁻¹ ≤ 3 / 2 := by
      have h := r_of_qOfW_lt_one_add (w := 1 / 2) (by norm_num) (le_refl _)
      change (1 - qRho)⁻¹ < 1 + 1 / 2 at h; linarith
    rw [hG_eval _ hr0 hr_lt, Gcrit_at_rRho, ← ENNReal.ofReal_mul hr0]
    congr 1; field_simp [show 1 - qRho ≠ 0 by linarith [qRho_lt_half]]
  have hG_R_ne_top : ∀ x : ℝ, 0 ≤ x → x < 1 → evalS (R_coeff qRho G) x ≠ ⊤ := by
    intro x hx0 hx1
    have hle : evalS (R_coeff qRho G) x ≤ evalS (R_coeff qRho G) 1 := by
      unfold evalS; exact tsum_le_tsum fun l => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (le_of_lt hx1)) l) zero_le
    rw [hG_R1] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let ΦG : ℕ → ENNReal := fun k =>
    (if k = 0 then 1 else 0) + ENNReal.ofReal (1 * (qRho * (1 - qRho))) * convENN (R_coeff qRho G) G k
  have hΦG_eval_eq : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
      evalS ΦG x = evalS G x := by
    intro x hx0 hx
    have hqx : qRho * x < 1 := by nlinarith [qRho_lt_half]
    have hfin_G : evalS G x ≠ ⊤ := by rw [hG_eval x hx0 (by linarith)]; exact ENNReal.ofReal_ne_top
    have hfin_R : evalS (R_coeff qRho G) x ≠ ⊤ := hG_R_ne_top x hx0 (by linarith)
    have hfin_R1 : evalS (R_coeff qRho G) 1 ≠ ⊤ := by rw [hG_R1]; exact ENNReal.ofReal_ne_top
    have hlin := evalS_R_coeff_linear_id qRho_pos qRho_lt_half hx0 hqx G hfin_G hfin_R hfin_R1
    rw [qRho_mul_one_sub, hG_R1, ENNReal.toReal_ofReal (by norm_num),
        hG_eval x hx0 (by linarith), ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hx0 k))] at hlin
    set W := ∑' k : ℕ, gCrit k * x ^ k
    have hquad := Gcrit_quad hx0 (by linarith) (by linarith : x ≠ 1)
    change rhoDom * ((x - 1) * W - rhoDom * x * (27 / 16 : ℝ)) * W = (x - 1 - rhoDom * x ^ 2) * (W - 1) at hquad
    have hden_ne : x - 1 - rhoDom * x ^ 2 ≠ 0 := by unfold rhoDom; nlinarith
    have hreal_eq : 1 + rhoDom * (evalS (R_coeff qRho G) x).toReal * W = W := by
      have h1 : (x - 1 - rhoDom * x ^ 2) * (1 + rhoDom * (evalS (R_coeff qRho G) x).toReal * W - W) = 0 := by
        have h2 : (x - 1 - rhoDom * x ^ 2) * (evalS (R_coeff qRho G) x).toReal = (x - 1) * W - rhoDom * x * (27 / 16 : ℝ) := by linarith
        calc
          (x - 1 - rhoDom * x ^ 2) * (1 + rhoDom * (evalS (R_coeff qRho G) x).toReal * W - W)
            = rhoDom * ((x - 1 - rhoDom * x ^ 2) * (evalS (R_coeff qRho G) x).toReal) * W -
              (x - 1 - rhoDom * x ^ 2) * (W - 1) := by ring
          _ = rhoDom * ((x - 1) * W - rhoDom * x * (27 / 16 : ℝ)) * W - (x - 1 - rhoDom * x ^ 2) * (W - 1) := by rw [h2]
          _ = 0 := by linarith
      linarith [(mul_eq_zero.mp h1).resolve_left hden_ne]
    have hΦ_eval : evalS ΦG x = 1 + ENNReal.ofReal rhoDom * evalS (R_coeff qRho G) x * evalS G x := by
      calc
        evalS ΦG x
          = (∑' k : ℕ, (if k = 0 then 1 else 0) * ENNReal.ofReal x ^ k) +
            (∑' k : ℕ, ENNReal.ofReal rhoDom * (convENN (R_coeff qRho G) G k * ENNReal.ofReal x ^ k)) := by
            unfold evalS ΦG
            simp_rw [one_mul, qRho_mul_one_sub, add_mul, mul_assoc]
            rw [tsum_add]
        _ = 1 + ENNReal.ofReal rhoDom * evalS (convENN (R_coeff qRho G) G) x := by
            congr 1
            · rw [tsum_eq_single 0]
              · simp
              · intro k hk; simp [hk]
            · rw [ENNReal.tsum_mul_left]; rfl
        _ = 1 + ENNReal.ofReal rhoDom * evalS (R_coeff qRho G) x * evalS G x := by
            rw [evalS_convENN, mul_assoc]
    rw [hΦ_eval, hG_eval x hx0 (by linarith), ← ENNReal.ofReal_toReal hfin_R,
        ← ENNReal.ofReal_mul (by unfold rhoDom; norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by unfold rhoDom; norm_num) ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
          (mul_nonneg (mul_nonneg (by unfold rhoDom; norm_num) ENNReal.toReal_nonneg)
            (tsum_nonneg fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hx0 k)))]
    congr 1
  have hΦG_eq_G : ∀ k : ℕ, ΦG k = G k := by
    have hfin_Φ : evalS ΦG (1 / 4) ≠ ⊤ := by
      rw [hΦG_eval_eq (1 / 4) (by norm_num) (by norm_num), hG_eval (1 / 4) (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_ne_top
    have hΦ_ne_top : ∀ k : ℕ, ΦG k ≠ ⊤ := by
      intro k htop
      have hle := le_tsum (fun m => ΦG m * ENNReal.ofReal (1 / 4 : ℝ) ^ m) k
      rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))))] at hle
      exact hfin_Φ (top_unique hle)
    have hsum_Φ : Summable (fun k : ℕ => (ΦG k).toReal * (1 / 4 : ℝ) ^ k) := by
      refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (by positivity))
        (c := (evalS ΦG (1 / 4)).toReal) (fun N => ?_)
      have hle : ∑ k ∈ Finset.range N, ΦG k * ENNReal.ofReal (1 / 4 : ℝ) ^ k ≤ evalS ΦG (1 / 4) := sum_le_tsum _
      have hto := ENNReal.toReal_mono hfin_Φ hle
      rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (hΦ_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
      have hpt : ∀ k ∈ Finset.range N, (ΦG k * ENNReal.ofReal (1 / 4 : ℝ) ^ k).toReal = (ΦG k).toReal * (1 / 4 : ℝ) ^ k :=
        fun k _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
      rwa [Finset.sum_congr rfl hpt] at hto
    have hsum_G : Summable (fun k : ℕ => gCrit k * (1 / 4 : ℝ) ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (gCrit_nonneg k) (by positivity))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (gCrit_nonneg k))
        summable_gCrit_three_halves
    have heq_series : ∀ x : ℝ, 0 ≤ x → x < 1 / 4 →
        (∑' k : ℕ, (ΦG k).toReal * x ^ k) = ∑' k : ℕ, gCrit k * x ^ k := by
      intro x hx0 hx
      have h1 := hΦG_eval_eq x hx0 (by linarith)
      rw [hG_eval x hx0 (by linarith)] at h1
      have hsum_Φx : Summable (fun k : ℕ => (ΦG k).toReal * x ^ k) :=
        hsum_Φ.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))
          (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hx) k) ENNReal.toReal_nonneg)
      have hΦx : evalS ΦG x = ENNReal.ofReal (∑' k : ℕ, (ΦG k).toReal * x ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)) hsum_Φx]
        unfold evalS; apply tsum_congr; intro k
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hΦ_ne_top k), ENNReal.ofReal_pow hx0]
      rw [hΦx] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)),
          ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg (gCrit_nonneg k) (pow_nonneg hx0 k))] at h2
      exact h2
    intro k
    have heq_k := nonneg_power_series_coeff_eq (δ := 1 / 4) (by norm_num)
      (fun _ => ENNReal.toReal_nonneg) gCrit_nonneg hsum_Φ hsum_G heq_series k
    rw [← ENNReal.ofReal_toReal (hΦ_ne_top k), heq_k]
  have hW_le_G : ∀ k : ℕ, W_coeff 1 qRho k ≤ G k :=
    W_coeff_le_of_super qRho_pos qRho_lt_half 1 G (fun k => le_of_eq (hΦG_eq_G k))
  have ht_le : qOfW w * (1 - qOfW w) ≤ qRho * (1 - qRho) := by
    rw [qOfW_mul_one_sub (le_of_lt hw0) hw, qRho_mul_one_sub]
    exact tOfW_le_rho (le_of_lt hw0) hw
  have hW_mono : ∀ k : ℕ, W_coeff lam (qOfW w) k ≤ W_coeff 1 qRho k := by
    intro k; unfold W_coeff
    refine tsum_le_tsum fun T => mul_le_mul' ?_ ?_
    · refine pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ?_) T.size
      have htw0 : 0 ≤ qOfW w * (1 - qOfW w) := by
        rw [qOfW_mul_one_sub (le_of_lt hw0) hw]; exact tOfW_nonneg (le_of_lt hw0)
      nlinarith
    · unfold wCoeff
      exact tsum_le_tsum fun U => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ht_le) _) zero_le
  calc
    W_ser lam (qOfW w) v = evalS (W_coeff lam (qOfW w)) v := rfl
    _ ≤ evalS G (3 / 2) := by
      unfold evalS
      refine tsum_le_tsum fun k => mul_le_mul' (le_trans (hW_mono k) (hW_le_G k))
        (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hv) k)
    _ = ENNReal.ofReal (3 / 2) := by rw [hG_eval (3 / 2) (by norm_num) (le_refl _), Gcrit_at_three_halves]

lemma W_ser_ne_top {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    W_ser lam (qOfW w) v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W_ser_le_three_halves hw0 hw hlam0 hlam1 hv0 hv)

lemma D_ser_ne_top {w lam : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    D_ser lam (qOfW w) ≠ ⊤ := by
  unfold D_ser A_ser
  rw [evalS_R_coeff_at_one (qOfW_pos hw0 hw) (qOfW_lt_half (le_of_lt hw0) hw)]
  have hr_le : (1 - qOfW w)⁻¹ ≤ 3 / 2 := le_trans (le_of_lt (r_of_qOfW_lt_one_add hw0 hw)) (by linarith)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (W_ser_ne_top hw0 hw hlam0 hlam1 (inv_nonneg.mpr (by linarith [qOfW_lt_half (le_of_lt hw0) hw])) hr_le)

lemma A_ser_ne_top {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (_hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    A_ser lam (qOfW w) v ≠ ⊤ := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have hfin_32 := W_ser_ne_top hw0 hw hlam0 hlam1 (by norm_num) (le_refl _)
  have hle : A_ser lam (qOfW w) v ≤ evalS (R_coeff (qOfW w) (W_coeff lam (qOfW w))) (3 / 2) := by
    unfold A_ser evalS
    exact tsum_le_tsum fun l => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hv) l) zero_le
  set D32 : ℝ := (3 / 2 : ℝ) - 1 - qOfW w * (1 - qOfW w) * (3 / 2 : ℝ) ^ 2
  have hhr : 0 < D32 := by
    dsimp only [D32]; rw [qOfW_mul_one_sub (le_of_lt hw0) hw]
    have := tOfW_le_rho (le_of_lt hw0) hw; unfold rhoDom at this; linarith
  set C : ℝ := ((3 / 2 : ℝ) - 1) / D32
  have hC0 : 0 ≤ C := div_nonneg (by norm_num) (le_of_lt hhr)
  have hK_le : ∀ j : ℕ, K_kern (qOfW w) j (3 / 2) ≤ C * (3 / 2 : ℝ) ^ j := by
    intro j
    have hl := K_kern_linear_id hq0 hq1 (qOfW_mul_three_halves_lt_one (le_of_lt hw0) hw) j
    have hK1_nn : 0 ≤ qOfW w * (1 - qOfW w) * (3 / 2) * K_kern (qOfW w) j 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hq0) (by linarith)) (by norm_num))
        (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j)
    have h1 : D32 * K_kern (qOfW w) j (3 / 2) ≤ ((3 / 2 : ℝ) - 1) * (3 / 2 : ℝ) ^ j := by
      dsimp only [D32]; linarith
    dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀' hhr]; exact h1
  have hA32 : evalS (R_coeff (qOfW w) (W_coeff lam (qOfW w))) (3 / 2) ≠ ⊤ := by
    rw [evalS_R_coeff_eq hq0 hq1 (by norm_num) (qOfW_mul_three_halves_lt_one (le_of_lt hw0) hw)]
    have hbd : (∑' j : ℕ, W_coeff lam (qOfW w) j * ENNReal.ofReal (K_kern (qOfW w) j (3 / 2))) ≤
        ENNReal.ofReal C * evalS (W_coeff lam (qOfW w)) (3 / 2) := by
      unfold evalS; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j => ?_
      calc
        W_coeff lam (qOfW w) j * ENNReal.ofReal (K_kern (qOfW w) j (3 / 2))
          ≤ W_coeff lam (qOfW w) j * ENNReal.ofReal (C * (3 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hK_le j)) zero_le
        _ = ENNReal.ofReal C * (W_coeff lam (qOfW w) j * ENNReal.ofReal (3 / 2 : ℝ) ^ j) := by
            rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow (by norm_num)]; ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_32) hbd
  exact ne_top_of_le_ne_top hA32 hle


noncomputable def W_re (lam w v : ℝ) : ℝ := (W_ser lam (qOfW w) v).toReal
noncomputable def A_re (lam w v : ℝ) : ℝ := (A_ser lam (qOfW w) v).toReal
noncomputable def D_re (lam w : ℝ) : ℝ := (D_ser lam (qOfW w)).toReal

lemma one_le_W_re {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    1 ≤ W_re lam w v := by
  unfold W_re
  have h1 : (1 : ENNReal) ≤ W_ser lam (qOfW w) v := by
    rw [W_ser_eq_one_add (qOfW_pos hw0 hw) (qOfW_lt_half (le_of_lt hw0) hw)]
    exact le_self_add
  simpa using ENNReal.toReal_mono (W_ser_ne_top hw0 hw hlam0 hlam1 hv0 hv) h1

lemma one_lt_W_re {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    1 < W_re lam w v := by
  unfold W_re
  have hlt : ENNReal.ofReal (1 + lam * tOfW w) ≤ W_ser lam (qOfW w) v := by
    rw [W_ser_eq_tsum]
    have h2 : ∑ T ∈ ({[], [PNode.node []]} : Finset PlaneForest),
        ENNReal.ofReal (lam * (qOfW w * (1 - qOfW w))) ^ T.size * W_enn (qOfW w) T v ≤
        ∑' T : PlaneForest, ENNReal.ofReal (lam * (qOfW w * (1 - qOfW w))) ^ T.size * W_enn (qOfW w) T v :=
      sum_le_tsum _
    have hne : ([] : PlaneForest) ≠ [PNode.node []] := by decide
    rw [Finset.sum_pair hne] at h2
    refine le_trans ?_ h2
    rw [qOfW_mul_one_sub (le_of_lt hw0) hw, ENNReal.ofReal_add (by norm_num) (mul_nonneg (le_of_lt hlam0) (tOfW_nonneg (le_of_lt hw0))),
        ENNReal.ofReal_one]
    refine add_le_add ?_ ?_
    · rw [PlaneForest.size_nil, pow_zero, one_mul, W_enn_nil]
    · have hsz : PlaneForest.size [PNode.node []] = 1 := rfl
      rw [hsz, pow_one]
      have h1 : (1 : ENNReal) ≤ W_enn (qOfW w) [PNode.node []] v := one_le_W_enn _ _ _
      simpa using mul_le_mul_of_nonneg_left h1 zero_le
  have hto := ENNReal.toReal_mono (W_ser_ne_top hw0 hw (le_of_lt hlam0) hlam1 hv0 hv) hlt
  rw [ENNReal.toReal_ofReal (by linarith [mul_pos hlam0 (tOfW_pos hw0)])] at hto
  linarith [mul_pos hlam0 (tOfW_pos hw0)]

lemma one_le_D_re {w lam : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    1 ≤ D_re lam w := by
  unfold D_re D_ser A_ser
  rw [evalS_R_coeff_at_one (qOfW_pos hw0 hw) (qOfW_lt_half (le_of_lt hw0) hw)]
  have hr1 : 1 ≤ (1 - qOfW w)⁻¹ := (one_le_inv₀ (by linarith [qOfW_lt_half (le_of_lt hw0) hw])).mpr (by linarith [qOfW_pos hw0 hw])
  have hr_le : (1 - qOfW w)⁻¹ ≤ 3 / 2 := le_trans (le_of_lt (r_of_qOfW_lt_one_add hw0 hw)) (by linarith)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  have hW1 := one_le_W_re hw0 hw hlam0 hlam1 (by linarith) hr_le
  unfold W_re W_ser at hW1
  nlinarith

lemma W_re_le_three_halves {w lam v : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    W_re lam w v ≤ 3 / 2 := by
  unfold W_re
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (W_ser_le_three_halves hw0 hw hlam0 hlam1 hv0 hv)
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h

lemma W_re_continuousOn {w lam : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ContinuousOn (fun v => W_re lam w v) (Set.Icc 0 (3 / 2)) := by
  have hfin32 := W_ser_ne_top hw0 hw hlam0 hlam1 (by norm_num) (le_refl _)
  have hc_ne_top : ∀ k : ℕ, W_coeff lam (qOfW w) k ≠ ⊤ := by
    intro k htop
    have hle := le_tsum (fun m => W_coeff lam (qOfW w) m * ENNReal.ofReal (3 / 2 : ℝ) ^ m) k
    rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))))] at hle
    exact hfin32 (top_unique hle)
  have hsum32 : Summable (fun k : ℕ => (W_coeff lam (qOfW w) k).toReal * (3 / 2 : ℝ) ^ k) := by
    refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (by positivity))
      (c := (W_ser lam (qOfW w) (3 / 2)).toReal) (fun N => ?_)
    have hle : ∑ k ∈ Finset.range N, W_coeff lam (qOfW w) k * ENNReal.ofReal (3 / 2 : ℝ) ^ k ≤ W_ser lam (qOfW w) (3 / 2) :=
      sum_le_tsum _
    have hto := ENNReal.toReal_mono hfin32 hle
    rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (hc_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
    have hpt : ∀ k ∈ Finset.range N, (W_coeff lam (qOfW w) k * ENNReal.ofReal (3 / 2 : ℝ) ^ k).toReal =
        (W_coeff lam (qOfW w) k).toReal * (3 / 2 : ℝ) ^ k := fun k _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
    rwa [Finset.sum_congr rfl hpt] at hto
  have heq : Set.EqOn (fun v => W_re lam w v) (fun v => ∑' k : ℕ, (W_coeff lam (qOfW w) k).toReal * v ^ k) (Set.Icc 0 (3 / 2)) := by
    intro v hv
    unfold W_re W_ser
    have hsum_v : Summable (fun k : ℕ => (W_coeff lam (qOfW w) k).toReal * v ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv.1 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 k) ENNReal.toReal_nonneg) hsum32
    have h : evalS (W_coeff lam (qOfW w)) v = ENNReal.ofReal (∑' k : ℕ, (W_coeff lam (qOfW w) k).toReal * v ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv.1 k)) hsum_v]
      unfold evalS; apply tsum_congr; intro k
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hc_ne_top k), ENNReal.ofReal_pow hv.1]
    dsimp only
    rw [h, ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv.1 k))]
  refine (continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn) hsum32 (fun k v hv => ?_)).congr heq
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow, abs_of_nonneg hv.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 k) ENNReal.toReal_nonneg

theorem lem_fe_lambda {w lam s : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    let t := tOfW w
    let W := W_re lam w (1 + s)
    let A := A_re lam w (1 + s)
    let D := D_re lam w
    W = 1 + (lam * t) * A * W ∧
    hFun t s * A + bFun t s * D = W ∧
    (lam * t) * W ^ 2 - (hFun t s + (lam * t) * D * bFun t s) * W + hFun t s = 0 := by
  intro t W A D
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have ht_eq : qOfW w * (1 - qOfW w) = t := qOfW_mul_one_sub (le_of_lt hw0) hw
  have hv0 : 0 ≤ 1 + s := by linarith
  have hv32 : 1 + s ≤ 3 / 2 := by linarith
  have hqv : qOfW w * (1 + s) < 1 := by
    have := qOfW_mul_three_halves_lt_one (le_of_lt hw0) hw; nlinarith
  have hfin_W := W_ser_ne_top hw0 hw hlam0 hlam1 hv0 hv32
  have hfin_A := A_ser_ne_top hw0 hw hlam0 hlam1 hv0 hv32
  have hfin_D := D_ser_ne_top hw0 hw hlam0 hlam1
  have h1 : W = 1 + (lam * t) * A * W := by
    have h := W_ser_eq_one_add hq0 hq1 lam (1 + s)
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_A) hfin_W),
        ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_mul, ht_eq,
        ENNReal.toReal_ofReal (mul_nonneg hlam0 (tOfW_nonneg (le_of_lt hw0)))] at hto
    exact hto
  have h2 : hFun t s * A + bFun t s * D = W := by
    have hlin := evalS_R_coeff_linear_id hq0 hq1 hv0 hqv (W_coeff lam (qOfW w)) hfin_W hfin_A hfin_D
    rw [ht_eq] at hlin
    change (1 + s - 1 - t * (1 + s) ^ 2) * A + t * (1 + s) * D = (1 + s - 1) * W at hlin
    have hsimp : (s - t * (1 + s) ^ 2) * A + t * (1 + s) * D = s * W := by linarith
    have hsne : s ≠ 0 := ne_of_gt hs0
    unfold hFun bFun
    apply mul_left_cancel₀ hsne
    have hLHS : s * ((1 - t * (1 + s) ^ 2 / s) * A + t * (1 + s) / s * D) =
        (s - t * (1 + s) ^ 2) * A + t * (1 + s) * D := by field_simp [hsne]
    rw [hLHS, hsimp]
  have h3 : (lam * t) * W ^ 2 - (hFun t s + (lam * t) * D * bFun t s) * W + hFun t s = 0 := by
    have hAW : (lam * t) * A * W = W - 1 := by linarith
    calc
      (lam * t) * W ^ 2 - (hFun t s + (lam * t) * D * bFun t s) * W + hFun t s
        = (lam * t) * W * (W - bFun t s * D) - hFun t s * (W - 1) := by ring
      _ = (lam * t) * W * (hFun t s * A) - hFun t s * ((lam * t) * A * W) := by
          rw [show W - bFun t s * D = hFun t s * A by linarith, hAW]
      _ = 0 := by ring
  exact ⟨h1, h2, h3⟩

lemma W_re_at_r {w lam : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    W_re lam w (1 - qOfW w)⁻¹ = (1 - qOfW w) * D_re lam w := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have h1 := evalS_R_coeff_at_one hq0 hq1 (W_coeff lam (qOfW w))
  have hto := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))] at hto
  change D_re lam w = (1 - qOfW w)⁻¹ * W_re lam w (1 - qOfW w)⁻¹ at hto
  have hne : 1 - qOfW w ≠ 0 := by linarith
  calc
    W_re lam w (1 - qOfW w)⁻¹ = (1 - qOfW w) * ((1 - qOfW w)⁻¹ * W_re lam w (1 - qOfW w)⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = (1 - qOfW w) * D_re lam w := by rw [← hto]

theorem domino_exact_one {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    D_re 1 w = (1 - w) * (1 + w) ^ 3 ∧
    W_re 1 w (1 + w) = 1 + w ∧
    A_re 1 w (1 + w) = (1 + w) ^ 2 := by
  set t := tOfW w
  set D := D_re 1 w
  set Dstar : ℝ := (1 - w) * (1 + w) ^ 3
  have ht0 : 0 < t := tOfW_pos hw0
  have hD_ge : Dstar ≤ D := by
    have hfe := lem_fe_lambda hw0 hw (by norm_num) (le_refl _) hw0 hw
    have hquad := hfe.2.2
    rw [one_mul, hFun_at_w hw0, bFun_at_w hw0] at hquad
    set P : ℝ := w / (1 + w) + t * D * (1 / (1 + w) ^ 2)
    have hdisc : 0 ≤ P ^ 2 - 4 * t * (w / (1 + w)) := by
      have hsq : (2 * t * W_re 1 w (1 + w) - P) ^ 2 = P ^ 2 - 4 * t * (w / (1 + w)) := by
        dsimp only [P] at hquad ⊢; nlinarith
      rw [← hsq]; exact sq_nonneg _
    have h4th : 4 * t * (w / (1 + w)) = (2 * w / (1 + w) ^ 2) ^ 2 := by
      dsimp only [t]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]; ring
    have hP_diff : P = 2 * w / (1 + w) ^ 2 + t * (1 / (1 + w) ^ 2) * (D - Dstar) := by
      dsimp only [P, Dstar, t]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]; ring
    have hP_pos : 0 < P := by
      dsimp only [P]
      have hD1 := one_le_D_re hw0 hw (by norm_num) (le_refl _)
      positivity
    rw [h4th] at hdisc
    have hP_ge : 2 * w / (1 + w) ^ 2 ≤ P := by nlinarith [show 0 < 2 * w / (1 + w) ^ 2 by positivity]
    rw [hP_diff] at hP_ge
    have hc_pos : 0 < t * (1 / (1 + w) ^ 2) := by positivity
    nlinarith
  have hD_le : D ≤ Dstar := by
    by_contra hgt
    push Not at hgt
    have hq0 := qOfW_pos hw0 hw
    have hq1 := qOfW_lt_half (le_of_lt hw0) hw
    set sr := (1 - qOfW w)⁻¹ - 1
    have hsr_pos : 0 < sr := by
      have : 1 < (1 - qOfW w)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith); linarith
    have hsr_lt : sr < 1 / 2 := by
      have := r_of_qOfW_lt_one_add hw0 hw; linarith
    let F : ℝ → ℝ := fun s => 2 * t * W_re 1 w (1 + s) - (hFun t s + t * D * bFun t s)
    have hF_sr : 0 < F sr := by
      dsimp only [F]
      have h1 : 1 + sr = (1 - qOfW w)⁻¹ := by dsimp only [sr]; ring
      have htq : t = qOfW w * (1 - qOfW w) := (qOfW_mul_one_sub (le_of_lt hw0) hw).symm
      rw [h1, W_re_at_r hw0 hw, htq, hFun_at_r_sub_one hq0 hq1, bFun_at_r_sub_one hq0 hq1, ← htq]
      have hD1 : 1 ≤ D := one_le_D_re hw0 hw (by norm_num) (le_refl _)
      have h1mq : 0 < 1 - qOfW w := by linarith
      have hpos : 0 < t * D * (1 - qOfW w) := mul_pos (mul_pos ht0 (by linarith)) h1mq
      linarith only [hpos]
    have hF_half : F (1 / 2) < 0 := by
      dsimp only [F]
      have hW32 := W_re_le_three_halves hw0 hw (by norm_num) (le_refl _) (by norm_num) (le_refl _)
      have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h1]
      have h2 : 2 * t * W_re 1 w (3 / 2) ≤ 3 * t := by nlinarith only [ht0, hW32]
      have h3 : hFun t (1 / 2) + t * Dstar * bFun t (1 / 2) - 3 * t =
          (1 - 2 * w) ^ 2 * (2 - w) / (2 * (1 + w) ^ 3) := by
        dsimp only [Dstar, t]; unfold hFun bFun tOfW
        field_simp [show 1 + w ≠ 0 by linarith]; ring
      have hnn : 0 ≤ (1 - 2 * w) ^ 2 * (2 - w) / (2 * (1 + w) ^ 3) := by
        have h2mw : 0 ≤ 2 - w := by linarith
        have h1pw : 0 < 1 + w := by linarith
        positivity
      have hb_pos : 0 < bFun t (1 / 2) := by unfold bFun; positivity
      have hstrict : t * Dstar * bFun t (1 / 2) < t * D * bFun t (1 / 2) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt ht0) hb_pos
      linarith only [h2, h3, hnn, hstrict]
    have hF_cont : ContinuousOn F (Set.Icc sr (1 / 2)) := by
      have hW_c : ContinuousOn (fun s => W_re 1 w (1 + s)) (Set.Icc sr (1 / 2)) :=
        (W_re_continuousOn hw0 hw (by norm_num) (le_refl _)).comp
          (continuous_const.add continuous_id).continuousOn (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hh_c : ContinuousOn (fun s => hFun t s) (Set.Icc sr (1 / 2)) :=
        continuousOn_const.sub ((continuousOn_const.mul ((continuous_const.add continuous_id).pow 2).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1)))
      have hb_c : ContinuousOn (fun s => bFun t s) (Set.Icc sr (1 / 2)) :=
        (continuousOn_const.mul (continuous_const.add continuous_id).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1))
      exact (continuousOn_const.mul hW_c).sub (hh_c.add (continuousOn_const.mul hb_c))
    rcases intermediate_value_Icc' (le_of_lt hsr_lt) hF_cont ⟨le_of_lt hF_half, le_of_lt hF_sr⟩ with ⟨s0, hs0, hFs0⟩
    have hs0_pos : 0 < s0 := lt_of_lt_of_le hsr_pos hs0.1
    have hfe0 := lem_fe_lambda hw0 hw (by norm_num) (le_refl _) hs0_pos hs0.2
    have hq0_eq := hfe0.2.2; rw [one_mul] at hq0_eq
    set P0 := hFun t s0 + t * D * bFun t s0
    set Ps0 := hFun t s0 + t * Dstar * bFun t s0
    have hdisc0 : P0 ^ 2 - 4 * t * hFun t s0 = 0 := by
      have hF0 : 2 * t * W_re 1 w (1 + s0) = P0 := by dsimp only [F, P0] at hFs0 ⊢; linarith only [hFs0]
      change t * W_re 1 w (1 + s0) ^ 2 - P0 * W_re 1 w (1 + s0) + hFun t s0 = 0 at hq0_eq
      have hid : P0 ^ 2 - 4 * t * hFun t s0 =
          (P0 - 2 * t * W_re 1 w (1 + s0)) ^ 2 -
            4 * t * (t * W_re 1 w (1 + s0) ^ 2 - P0 * W_re 1 w (1 + s0) + hFun t s0) := by ring
      rw [hid, hq0_eq, hF0]; ring
    set Qws : ℝ := s0 ^ 2 * w ^ 2 - 6 * s0 * w ^ 3 + 2 * s0 * w ^ 2 - 2 * s0 * w +
        w ^ 4 - 2 * w ^ 3 + 3 * w ^ 2 - 2 * w + 1
    have hdisc_s : Ps0 ^ 2 - 4 * t * hFun t s0 = (s0 - w) ^ 2 * Qws / (s0 ^ 2 * (1 + w) ^ 6) := by
      dsimp only [Ps0, Dstar, Qws, t]; unfold hFun bFun tOfW
      field_simp [ne_of_gt hs0_pos, show 1 + w ≠ 0 by linarith]; ring
    have hQ_nn : 0 ≤ Qws := by
      have hdiff : Qws - (1 - 2 * w) * (4 - 4 * w + 9 * w ^ 2 - 2 * w ^ 3) / 4 =
          (1 / 2 - s0) * w * (2 - 2 * w + 6 * w ^ 2 - w * (s0 + 1 / 2)) := by dsimp only [Qws]; ring
      have h1 : 0 ≤ (1 - 2 * w) * (4 - 4 * w + 9 * w ^ 2 - 2 * w ^ 3) / 4 := by
        have ha : 0 ≤ 1 - 2 * w := by linarith
        have hb : 0 ≤ 4 - 4 * w + 9 * w ^ 2 - 2 * w ^ 3 := by nlinarith only [hw0, hw]
        positivity
      have h2 : 0 ≤ (1 / 2 - s0) * w * (2 - 2 * w + 6 * w ^ 2 - w * (s0 + 1 / 2)) := by
        have ha : 0 ≤ 1 / 2 - s0 := by linarith [hs0.2]
        have hb : 0 ≤ 2 - 2 * w + 6 * w ^ 2 - w * (s0 + 1 / 2) := by nlinarith only [hw0, hw, hs0_pos, hs0.2]
        exact mul_nonneg (mul_nonneg ha (le_of_lt hw0)) hb
      linarith only [hdiff, h1, h2]
    have hdisc_s_nn : 0 ≤ Ps0 ^ 2 - 4 * t * hFun t s0 := by rw [hdisc_s]; positivity
    have hh_nn : 0 ≤ hFun t s0 := by
      rcases eq_or_lt_of_le hs0.1 with rfl | hlt
      · have htq : t = qOfW w * (1 - qOfW w) := (qOfW_mul_one_sub (le_of_lt hw0) hw).symm
        rw [htq, hFun_at_r_sub_one hq0 hq1]
      · have htq : t = qOfW w * (1 - qOfW w) := (qOfW_mul_one_sub (le_of_lt hw0) hw).symm
        rw [htq]; exact le_of_lt (hFun_pos_of_gt_r_sub_one hq0 hq1 hlt hs0.2)
    have hb_pos : 0 < bFun t s0 := by unfold bFun; positivity
    have hDstar_pos : 0 < Dstar := by
      dsimp only [Dstar]
      have h1 : 0 < 1 - w := by linarith
      have h2 : 0 < 1 + w := by linarith
      positivity
    have hPs0_pos : 0 < Ps0 := by
      dsimp only [Ps0]
      have hprod : 0 < t * Dstar * bFun t s0 := mul_pos (mul_pos ht0 hDstar_pos) hb_pos
      linarith only [hh_nn, hprod]
    have hP0_gt : Ps0 < P0 := by
      dsimp only [P0, Ps0]
      have hprod : t * Dstar * bFun t s0 < t * D * bFun t s0 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt ht0) hb_pos
      linarith only [hprod]
    nlinarith only [hdisc0, hdisc_s_nn, hPs0_pos, hP0_gt]
  have hD_eq : D = Dstar := le_antisymm hD_le hD_ge
  have hfe := lem_fe_lambda hw0 hw (by norm_num) (le_refl _) hw0 hw
  have hquad := hfe.2.2; rw [one_mul, hFun_at_w hw0, bFun_at_w hw0] at hquad
  change t * W_re 1 w (1 + w) ^ 2 - (w / (1 + w) + t * D * (1 / (1 + w) ^ 2)) * W_re 1 w (1 + w) + w / (1 + w) = 0 at hquad
  rw [hD_eq] at hquad
  have hfac : t * (W_re 1 w (1 + w) - (1 + w)) ^ 2 = 0 := by
    have h1 : t * W_re 1 w (1 + w) ^ 2 - (w / (1 + w) + t * Dstar * (1 / (1 + w) ^ 2)) * W_re 1 w (1 + w) + w / (1 + w) =
        t * (W_re 1 w (1 + w) - (1 + w)) ^ 2 := by
      dsimp only [Dstar, t]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]; ring
    linarith
  have hW_eq : W_re 1 w (1 + w) = 1 + w := by
    have hsq0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt ht0)
    have h0 := sq_eq_zero_iff.mp hsq0
    linarith
  have hA_eq : A_re 1 w (1 + w) = (1 + w) ^ 2 := by
    have h1 := hfe.1
    rw [one_mul, hW_eq] at h1
    change 1 + w = 1 + t * A_re 1 w (1 + w) * (1 + w) at h1
    have h2 : t * (1 + w) * (A_re 1 w (1 + w) - (1 + w) ^ 2) = 0 := by
      have : t * (1 + w) * (1 + w) ^ 2 = w := by
        dsimp only [t]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]
      linarith
    have hne : t * (1 + w) ≠ 0 := mul_ne_zero (ne_of_gt ht0) (by linarith)
    linarith [(mul_eq_zero.mp h2).resolve_left hne]
  exact ⟨hD_eq, hW_eq, hA_eq⟩

theorem F_one_rho_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) :
    hFun rhoDom s + rhoDom * (27 / 16 : ℝ) * bFun rhoDom s < 2 * rhoDom * W_re 1 (1 / 2) (1 + s) := by
  have hD := (domino_exact_one (w := 1 / 2) (by norm_num) (le_refl _)).1
  have hD_val : D_re 1 (1 / 2) = 27 / 16 := by rw [hD]; norm_num
  have hq0 := qRho_pos
  have hq1 := qRho_lt_half
  set sr := (1 - qRho)⁻¹ - 1
  have hsr_pos : 0 < sr := by
    have : 1 < (1 - qRho)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith); linarith
  have hsr_lt : sr < 1 / 2 := by
    have h := r_of_qOfW_lt_one_add (w := 1 / 2) (by norm_num) (le_refl _)
    change (1 - qRho)⁻¹ < 1 + 1 / 2 at h; linarith
  let F : ℝ → ℝ := fun x => 2 * rhoDom * W_re 1 (1 / 2) (1 + x) - (hFun rhoDom x + rhoDom * (27 / 16 : ℝ) * bFun rhoDom x)
  have hF_ne_zero : ∀ x : ℝ, 0 < x → x < 1 / 2 → F x ≠ 0 := by
    intro x hx0 hx h0
    have hfe := lem_fe_lambda (w := 1 / 2) (lam := 1) (s := x) (by norm_num) (le_refl _) (by norm_num) (le_refl _) hx0 (le_of_lt hx)
    have hquad := hfe.2.2
    rw [one_mul, tOfW_half, hD_val] at hquad
    set P := hFun rhoDom x + rhoDom * (27 / 16 : ℝ) * bFun rhoDom x
    have hdisc0 : P ^ 2 - 4 * rhoDom * hFun rhoDom x = 0 := by
      have hF0 : 2 * rhoDom * W_re 1 (1 / 2) (1 + x) = P := by dsimp only [F, P] at h0 ⊢; linarith only [h0]
      change rhoDom * W_re 1 (1 / 2) (1 + x) ^ 2 - P * W_re 1 (1 / 2) (1 + x) + hFun rhoDom x = 0 at hquad
      have hid : P ^ 2 - 4 * rhoDom * hFun rhoDom x =
          (P - 2 * rhoDom * W_re 1 (1 / 2) (1 + x)) ^ 2 -
            4 * rhoDom * (rhoDom * W_re 1 (1 / 2) (1 + x) ^ 2 - P * W_re 1 (1 / 2) (1 + x) + hFun rhoDom x) := by ring
      rw [hid, hquad, hF0]; ring
    have hdisc_pos : P ^ 2 - 4 * rhoDom * hFun rhoDom x =
        (1 - 2 * x) ^ 3 * (9 - 2 * x) / (729 * x ^ 2) := by
      dsimp only [P]; unfold hFun bFun rhoDom; field_simp [ne_of_gt hx0]; ring
    rw [hdisc_pos] at hdisc0
    have hpos : 0 < (1 - 2 * x) ^ 3 * (9 - 2 * x) / (729 * x ^ 2) := by
      have h1 : 0 < 1 - 2 * x := by linarith
      have h2 : 0 < 9 - 2 * x := by linarith
      positivity
    linarith
  have hF_sr : 0 < F sr := by
    dsimp only [F]
    have h1 : 1 + sr = (1 - qOfW (1 / 2))⁻¹ := by dsimp only [sr, qRho]; ring
    rw [h1, W_re_at_r (by norm_num) (le_refl _), hD_val,
        ← qRho_mul_one_sub, hFun_at_r_sub_one hq0 hq1, bFun_at_r_sub_one hq0 hq1, qRho_mul_one_sub]
    change 0 < 2 * rhoDom * ((1 - qRho) * (27 / 16 : ℝ)) - (0 + rhoDom * (27 / 16 : ℝ) * (1 - qRho))
    have h1mq : 0 < 1 - qRho := by linarith
    have hpos : 0 < rhoDom * (27 / 16 : ℝ) * (1 - qRho) := by unfold rhoDom; positivity
    linarith only [hpos]
  have hF_cont : ∀ a b : ℝ, 0 < a → b < 1 / 2 → ContinuousOn F (Set.Icc a b) := by
    intro a b ha hb
    have hW_c : ContinuousOn (fun x => W_re 1 (1 / 2) (1 + x)) (Set.Icc a b) :=
      (W_re_continuousOn (by norm_num) (le_refl _) (by norm_num) (le_refl _)).comp
        (continuous_const.add continuous_id).continuousOn (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hh_c : ContinuousOn (fun x => hFun rhoDom x) (Set.Icc a b) :=
      continuousOn_const.sub ((continuousOn_const.mul ((continuous_const.add continuous_id).pow 2).continuousOn).div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)))
    have hb_c : ContinuousOn (fun x => bFun rhoDom x) (Set.Icc a b) :=
      (continuousOn_const.mul (continuous_const.add continuous_id).continuousOn).div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact (continuousOn_const.mul hW_c).sub (hh_c.add (continuousOn_const.mul hb_c))
  by_contra hle
  push Not at hle
  have hFs_neg : F s < 0 := lt_of_le_of_ne (by dsimp only [F]; linarith) (hF_ne_zero s hs0 hs)
  rcases le_total s sr with hssr | hsrs
  · rcases intermediate_value_Icc hssr (hF_cont s sr hs0 hsr_lt) ⟨le_of_lt hFs_neg, le_of_lt hF_sr⟩ with ⟨c, hc, hc0⟩
    exact hF_ne_zero c (lt_of_lt_of_le hs0 hc.1) (lt_of_le_of_lt hc.2 hsr_lt) hc0
  · rcases intermediate_value_Icc' hsrs (hF_cont sr s hsr_pos hs) ⟨le_of_lt hFs_neg, le_of_lt hF_sr⟩ with ⟨c, hc, hc0⟩
    exact hF_ne_zero c (lt_of_lt_of_le hsr_pos hc.1) (lt_of_le_of_lt hc.2 hs) hc0

private noncomputable def EfnRho (s : ℝ) : ℝ := 1 - rhoDom * (1 + s) ^ 2
private noncomputable def WfnRho (s : ℝ) : ℝ := 1 + hFun rhoDom s / EfnRho s
private noncomputable def ufnRho (s : ℝ) : ℝ := hFun rhoDom s / WfnRho s ^ 2

private lemma srRho_bounds :
    (1 / 5 : ℝ) < (1 - qRho)⁻¹ - 1 ∧ (1 - qRho)⁻¹ - 1 < 1 / 2 := by
  have h1 : (1 / 5 : ℝ) < (1 - qRho)⁻¹ - 1 := by
    rw [r_of_qRho_eq]
    have h33 : Real.sqrt 33 < 29 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h2 : (1 - qRho)⁻¹ - 1 < 1 / 2 := by
    have h := r_of_qOfW_lt_one_add (w := 1 / 2) (by norm_num) (le_refl _)
    change (1 - qRho)⁻¹ < 1 + 1 / 2 at h; linarith
  exact ⟨h1, h2⟩

private lemma WfnRho_simp {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    WfnRho s = 2 * (2 - s) * (2 * s ^ 2 + 10 * s - 1) / (s * (23 - 8 * s - 4 * s ^ 2)) := by
  have hsne : s ≠ 0 := ne_of_gt hs0
  have h23 : 23 - 8 * s - 4 * s ^ 2 ≠ 0 := by nlinarith
  have hEne : EfnRho s ≠ 0 := ne_of_gt (by unfold EfnRho rhoDom; nlinarith)
  rw [eq_div_iff (mul_ne_zero hsne h23)]
  have hE_eq : EfnRho s = (23 - 8 * s - 4 * s ^ 2) / 27 := by unfold EfnRho rhoDom; ring
  have hh_eq : s * hFun rhoDom s = (27 * s - 4 * (1 + s) ^ 2) / 27 := by
    unfold hFun rhoDom; rw [mul_sub, mul_one, mul_div_cancel₀ _ hsne]; ring
  have h1 : WfnRho s * EfnRho s = EfnRho s + hFun rhoDom s := by
    unfold WfnRho; rw [add_mul, one_mul, div_mul_cancel₀ _ hEne]
  have h2 : WfnRho s * (s * (23 - 8 * s - 4 * s ^ 2)) = 27 * (s * (WfnRho s * EfnRho s)) := by
    rw [hE_eq]; ring
  rw [h2, h1, mul_add, hE_eq, hh_eq]; ring

private lemma ufnRho_strictMono : StrictMonoOn ufnRho (Set.Icc ((1 - qRho)⁻¹ - 1) (1 / 2)) := by
  set sr := (1 - qRho)⁻¹ - 1
  have hsr_gt : (1 / 5 : ℝ) < sr := srRho_bounds.1
  have hsr_pos : 0 < sr := by linarith
  have hufn_deriv : ∀ s ∈ Set.Icc sr (1 / 2),
      HasDerivAt ufnRho
        (2 * (s + 1) * (1 - 2 * s) * (23 - 8 * s - 4 * s ^ 2) *
          (2 * s ^ 5 + 13 * s ^ 4 - 85 * s ^ 3 + 146 * s ^ 2 + 22 * s + 23) /
          (27 * (2 - s) ^ 3 * (2 * s ^ 2 + 10 * s - 1) ^ 3)) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hsr_pos hs.1
    have hEpos : 0 < EfnRho s := by unfold EfnRho rhoDom; nlinarith [hs.2]
    have hpoly_pos : 0 < 2 * s ^ 2 + 10 * s - 1 := by nlinarith [hs.1, hsr_gt]
    have h23_pos : 0 < 23 - 8 * s - 4 * s ^ 2 := by nlinarith [hs.2]
    have h2ms_pos : 0 < 2 - s := by linarith [hs.2]
    have hh_d : HasDerivAt (fun x => hFun rhoDom x) (rhoDom * (1 - s ^ 2) / s ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ => rhoDom * (1 + x) ^ 2) (rhoDom * (2 * (1 + s))) s :=
        ((((hasDerivAt_id s).const_add 1).pow 2).const_mul rhoDom).congr_deriv (by simp only [id]; ring)
      have h2 := h1.fun_div (hasDerivAt_id s) (ne_of_gt hs0)
      exact ((hasDerivAt_const s (1 : ℝ)).sub h2).congr_deriv (by simp only [id, zero_sub, ← neg_div]; congr 1; ring)
    have hE_d : HasDerivAt EfnRho (-2 * rhoDom * (1 + s)) s := by
      have h1 : HasDerivAt (fun x : ℝ => rhoDom * (1 + x) ^ 2) (rhoDom * (2 * (1 + s))) s :=
        ((((hasDerivAt_id s).const_add 1).pow 2).const_mul rhoDom).congr_deriv (by simp only [id]; ring)
      exact ((hasDerivAt_const s (1 : ℝ)).sub h1).congr_deriv (by ring)
    have hW_d : HasDerivAt WfnRho
        ((rhoDom * (1 - s ^ 2) / s ^ 2 * EfnRho s - hFun rhoDom s * (-2 * rhoDom * (1 + s))) / EfnRho s ^ 2) s :=
      (hh_d.fun_div hE_d (ne_of_gt hEpos)).const_add 1
    have hW_pos : 0 < WfnRho s := by rw [WfnRho_simp hs0 hs.2]; positivity
    have hW2_d : HasDerivAt (fun x => WfnRho x ^ 2)
        (2 * WfnRho s * ((rhoDom * (1 - s ^ 2) / s ^ 2 * EfnRho s - hFun rhoDom s * (-2 * rhoDom * (1 + s))) / EfnRho s ^ 2)) s :=
      (hW_d.pow 2).congr_deriv (by ring)
    have hu_d := hh_d.fun_div hW2_d (pow_ne_zero 2 (ne_of_gt hW_pos))
    refine hu_d.congr_deriv ?_
    rw [WfnRho_simp hs0 hs.2]
    have hE_eq : EfnRho s = (23 - 8 * s - 4 * s ^ 2) / 27 := by unfold EfnRho rhoDom; ring
    have hh_eq : hFun rhoDom s = (27 * s - 4 * (1 + s) ^ 2) / (27 * s) := by
      unfold hFun rhoDom; field_simp [ne_of_gt hs0]
    rw [hE_eq, hh_eq]; unfold rhoDom
    field_simp [ne_of_gt hs0, ne_of_gt h23_pos, ne_of_gt h2ms_pos, ne_of_gt hpoly_pos]; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc sr (1 / 2))
    (fun s hs => (hufn_deriv s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
  rw [interior_Icc] at hs
  rw [(hufn_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
  have h1 : 0 < s + 1 := by linarith [hs.1]
  have h2 : 0 < 1 - 2 * s := by linarith [hs.2]
  have h3 : 0 < 23 - 8 * s - 4 * s ^ 2 := by nlinarith [hs.2]
  have h4 : 0 < 2 * s ^ 5 + 13 * s ^ 4 - 85 * s ^ 3 + 146 * s ^ 2 + 22 * s + 23 := by
    have hs0 : 0 < s := lt_trans hsr_pos hs.1
    have h5 : 0 ≤ 2 * s ^ 5 := by positivity
    have h6 : 0 ≤ 13 * s ^ 4 := by positivity
    have h7 : 0 < 146 * s ^ 2 - 85 * s ^ 3 := by nlinarith [hs.2]
    linarith
  have h5 : 0 < 2 - s := by linarith [hs.2]
  have h6 : 0 < 2 * s ^ 2 + 10 * s - 1 := by nlinarith [hs.1, hsr_gt]
  positivity

private lemma chi_le_at_p {p s0 : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hsr_lt_p : (1 - qRho)⁻¹ - 1 < p) (hs0 : s0 ∈ Set.Icc ((1 - qRho)⁻¹ - 1) (1 / 2)) :
    let u_star := ufnRho p
    (2 * Real.sqrt (u_star * hFun rhoDom s0) - hFun rhoDom s0) / bFun rhoDom s0 ≤
      (2 * Real.sqrt (u_star * hFun rhoDom p) - hFun rhoDom p) / bFun rhoDom p := by
  intro u_star
  set sr := (1 - qRho)⁻¹ - 1
  have hq0 := qRho_pos
  have hq1 := qRho_lt_half
  have hsr_pos : 0 < sr := by linarith [srRho_bounds.1]
  have hhp : 0 < hFun rhoDom p := by
    rw [← qRho_mul_one_sub]; exact hFun_pos_of_gt_r_sub_one hq0 hq1 hsr_lt_p (le_of_lt hp)
  have hEp : 0 < EfnRho p := by unfold EfnRho rhoDom; nlinarith
  have hWlp_gt1 : 1 < WfnRho p := by unfold WfnRho; linarith [div_pos hhp hEp]
  have hu_pos : 0 < u_star := div_pos hhp (sq_pos_of_pos (by linarith))
  let chi : ℝ → ℝ := fun s => (2 * Real.sqrt (u_star * hFun rhoDom s) - hFun rhoDom s) / bFun rhoDom s
  have hchi_deriv : ∀ s ∈ Set.Ioo sr (1 / 2),
      HasDerivAt chi
        ((Real.sqrt (u_star / hFun rhoDom s) * (4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2))) *
          (WfnRho s - Real.sqrt (hFun rhoDom s / u_star)) / bFun rhoDom s ^ 2) s := by
    intro s hs
    have hs0' : 0 < s := lt_trans hsr_pos hs.1
    have hhs : 0 < hFun rhoDom s := by
      rw [← qRho_mul_one_sub]; exact hFun_pos_of_gt_r_sub_one hq0 hq1 hs.1 (le_of_lt hs.2)
    have hb_pos : 0 < bFun rhoDom s := by unfold bFun rhoDom; positivity
    have hh_d : HasDerivAt (fun x => hFun rhoDom x) (rhoDom * (1 - s ^ 2) / s ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ => rhoDom * (1 + x) ^ 2) (rhoDom * (2 * (1 + s))) s :=
        ((((hasDerivAt_id s).const_add 1).pow 2).const_mul rhoDom).congr_deriv (by simp only [id]; ring)
      exact ((hasDerivAt_const s (1 : ℝ)).sub (h1.fun_div (hasDerivAt_id s) (ne_of_gt hs0'))).congr_deriv
        (by simp only [id, zero_sub, ← neg_div]; congr 1; ring)
    have hb_d : HasDerivAt (fun x => bFun rhoDom x) (-rhoDom / s ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ => rhoDom * (1 + x)) rhoDom s :=
        (((hasDerivAt_id s).const_add 1).const_mul rhoDom).congr_deriv (by ring)
      exact (h1.fun_div (hasDerivAt_id s) (ne_of_gt hs0')).congr_deriv (by simp only [id]; congr 1; ring)
    have hsq_d : HasDerivAt (fun x => 2 * Real.sqrt (u_star * hFun rhoDom x))
        (Real.sqrt (u_star / hFun rhoDom s) * (rhoDom * (1 - s ^ 2) / s ^ 2)) s := by
      have h1 := ((Real.hasDerivAt_sqrt (ne_of_gt (mul_pos hu_pos hhs))).comp s (hh_d.const_mul u_star)).const_mul 2
      refine h1.congr_deriv ?_
      rw [Real.sqrt_mul (le_of_lt hu_pos), Real.sqrt_div (le_of_lt hu_pos)]
      have hsq_u_ne : Real.sqrt u_star ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
      have hsq_h_ne : Real.sqrt (hFun rhoDom s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hhs)
      field_simp [hsq_u_ne, hsq_h_ne]
      rw [Real.sq_sqrt (le_of_lt hu_pos)]
    have hdiv := (hsq_d.sub hh_d).fun_div hb_d (ne_of_gt hb_pos)
    refine hdiv.congr_deriv ?_
    congr 1
    have hprod1 : Real.sqrt (u_star / hFun rhoDom s) * Real.sqrt (hFun rhoDom s / u_star) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hu_pos) (le_of_lt hhs))]
      have : u_star / hFun rhoDom s * (hFun rhoDom s / u_star) = 1 := by field_simp [ne_of_gt hu_pos, ne_of_gt hhs]
      rw [this, Real.sqrt_one]
    have hprod2 : Real.sqrt (u_star * hFun rhoDom s) = Real.sqrt (u_star / hFun rhoDom s) * hFun rhoDom s := by
      rw [Real.sqrt_mul (le_of_lt hu_pos), Real.sqrt_div (le_of_lt hu_pos)]
      have hsh : Real.sqrt (hFun rhoDom s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hhs)
      field_simp [hsh]; rw [Real.sq_sqrt (le_of_lt hhs)]
    have hW_id : (4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2)) * WfnRho s =
        (rhoDom * (1 - s ^ 2) / s ^ 2) * bFun rhoDom s - 2 * hFun rhoDom s * (-rhoDom / s ^ 2) := by
      rw [WfnRho_simp hs0' (le_of_lt hs.2)]
      have h23 : 23 - 8 * s - 4 * s ^ 2 ≠ 0 := by nlinarith [hs.2]
      unfold hFun bFun rhoDom; field_simp [ne_of_gt hs0', h23]; ring
    have hA_id : 4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2) =
        (rhoDom * (1 - s ^ 2) / s ^ 2) * bFun rhoDom s - hFun rhoDom s * (-rhoDom / s ^ 2) := by
      unfold hFun bFun rhoDom; field_simp [ne_of_gt hs0']; ring
    dsimp only [Pi.sub_apply]
    rw [hprod2]
    calc
      (Real.sqrt (u_star / hFun rhoDom s) * (rhoDom * (1 - s ^ 2) / s ^ 2) - rhoDom * (1 - s ^ 2) / s ^ 2) * bFun rhoDom s -
          (2 * (Real.sqrt (u_star / hFun rhoDom s) * hFun rhoDom s) - hFun rhoDom s) * (-rhoDom / s ^ 2)
        = Real.sqrt (u_star / hFun rhoDom s) * ((rhoDom * (1 - s ^ 2) / s ^ 2) * bFun rhoDom s - 2 * hFun rhoDom s * (-rhoDom / s ^ 2)) -
            ((rhoDom * (1 - s ^ 2) / s ^ 2) * bFun rhoDom s - hFun rhoDom s * (-rhoDom / s ^ 2)) := by ring
      _ = Real.sqrt (u_star / hFun rhoDom s) * ((4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2)) * WfnRho s) -
            (4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2)) * (Real.sqrt (u_star / hFun rhoDom s) * Real.sqrt (hFun rhoDom s / u_star)) := by
          rw [← hW_id, ← hA_id, hprod1, mul_one]
      _ = _ := by ring
  have hchi_cont : ContinuousOn chi (Set.Icc sr (1 / 2)) := by
    have hh_c : ContinuousOn (fun s => hFun rhoDom s) (Set.Icc sr (1 / 2)) :=
      continuousOn_const.sub ((continuousOn_const.mul ((continuous_const.add continuous_id).pow 2).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1)))
    have hb_c : ContinuousOn (fun s => bFun rhoDom s) (Set.Icc sr (1 / 2)) :=
      (continuousOn_const.mul (continuous_const.add continuous_id).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1))
    refine ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hh_c))).sub hh_c).div hb_c ?_
    intro s hs; exact ne_of_gt (by unfold bFun rhoDom; have := lt_of_lt_of_le hsr_pos hs.1; positivity)
  change chi s0 ≤ chi p
  rcases le_total s0 p with hs0p | hps0
  · have hmono : MonotoneOn chi (Set.Icc sr p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc sr p) (hchi_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hp))) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact (hchi_deriv s ⟨hs.1, lt_trans hs.2 hp⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hchi_deriv s ⟨hs.1, lt_trans hs.2 hp⟩).deriv]
        have hs0' : 0 < s := lt_trans hsr_pos hs.1
        have hhs : 0 < hFun rhoDom s := by rw [← qRho_mul_one_sub]; exact hFun_pos_of_gt_r_sub_one hq0 hq1 hs.1 (le_of_lt (lt_trans hs.2 hp))
        have hW_pos : 0 < WfnRho s := by
          unfold WfnRho EfnRho; have : 0 < 1 - rhoDom * (1 + s) ^ 2 := by unfold rhoDom; nlinarith [hs.2]
          linarith [div_pos hhs this]
        have hu_lt : ufnRho s < ufnRho p := ufnRho_strictMono ⟨le_of_lt hs.1, le_of_lt (lt_trans hs.2 hp)⟩ ⟨le_of_lt hsr_lt_p, le_of_lt hp⟩ hs.2
        have hsq_lt : hFun rhoDom s / u_star < WfnRho s ^ 2 := by
          have h1 : hFun rhoDom s / WfnRho s ^ 2 < u_star := hu_lt
          have h2 := (div_lt_iff₀ (sq_pos_of_pos hW_pos)).mp h1
          exact (div_lt_iff₀ hu_pos).mpr (by linarith)
        have hdiff_nn : 0 ≤ WfnRho s - Real.sqrt (hFun rhoDom s / u_star) := by
          have h1 : Real.sqrt (hFun rhoDom s / u_star) ≤ WfnRho s := by
            rw [Real.sqrt_le_left (le_of_lt hW_pos)]; exact le_of_lt hsq_lt
          linarith
        have h23 : 0 < 23 - 8 * s - 4 * s ^ 2 := by nlinarith [hs.2]
        positivity
    exact hmono ⟨hs0.1, hs0p⟩ ⟨le_of_lt hsr_lt_p, le_refl _⟩ hs0p
  · have hanti : AntitoneOn chi (Set.Icc p (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p (1 / 2)) (hchi_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hsr_lt_p))) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact (hchi_deriv s ⟨lt_trans hsr_lt_p hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hchi_deriv s ⟨lt_trans hsr_lt_p hs.1, hs.2⟩).deriv]
        have hs0' : 0 < s := lt_trans hp0 hs.1
        have hhs : 0 < hFun rhoDom s := by rw [← qRho_mul_one_sub]; exact hFun_pos_of_gt_r_sub_one hq0 hq1 (lt_trans hsr_lt_p hs.1) (le_of_lt hs.2)
        have hW_pos : 0 < WfnRho s := by
          unfold WfnRho EfnRho; have : 0 < 1 - rhoDom * (1 + s) ^ 2 := by unfold rhoDom; nlinarith [hs.2]
          linarith [div_pos hhs this]
        have hu_gt : ufnRho p < ufnRho s := ufnRho_strictMono ⟨le_of_lt hsr_lt_p, le_of_lt hp⟩ ⟨le_of_lt (lt_trans hsr_lt_p hs.1), le_of_lt hs.2⟩ hs.1
        have hsq_gt : WfnRho s ^ 2 < hFun rhoDom s / u_star := by
          have h1 : u_star < hFun rhoDom s / WfnRho s ^ 2 := hu_gt
          have h2 := (lt_div_iff₀ (sq_pos_of_pos hW_pos)).mp h1
          exact (lt_div_iff₀ hu_pos).mpr (by linarith)
        have hdiff_np : WfnRho s - Real.sqrt (hFun rhoDom s / u_star) ≤ 0 := by
          have h1 : WfnRho s ≤ Real.sqrt (hFun rhoDom s / u_star) := by
            rw [Real.le_sqrt (le_of_lt hW_pos) (div_nonneg (le_of_lt hhs) (le_of_lt hu_pos))]; exact le_of_lt hsq_gt
          linarith
        have h23 : 0 < 23 - 8 * s - 4 * s ^ 2 := by nlinarith [hs.2]
        have hfac_nn : 0 ≤ Real.sqrt (u_star / hFun rhoDom s) * (4 * (23 - 8 * s - 4 * s ^ 2) / (729 * s ^ 2)) := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac_nn hdiff_np) (sq_nonneg _)
    exact hanti ⟨le_refl _, le_of_lt hp⟩ ⟨hps0, hs0.2⟩ hps0

theorem lem_Dlambda {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hhp : 0 < hFun rhoDom p) (hEp : 0 < 1 - rhoDom * (1 + p) ^ 2) :
    let hp_v := hFun rhoDom p
    let Ep := 1 - rhoDom * (1 + p) ^ 2
    let Wlp := 1 + hp_v / Ep
    let u_star := hp_v / Wlp ^ 2
    let lam := u_star / rhoDom
    let Dstar := (1 - p ^ 2) * Wlp / Ep
    0 < lam ∧ lam < 1 ∧
    D_re lam (1 / 2) = Dstar ∧
    u_star * W_re lam (1 / 2) (3 / 2) < (1 / 3 + (4 / 9) * u_star * Dstar) / 2 := by
  intro hp_v Ep Wlp u_star lam Dstar
  have hWlp_gt1 : 1 < Wlp := by dsimp only [Wlp]; linarith [div_pos hhp hEp]
  have hu_pos : 0 < u_star := div_pos hhp (sq_pos_of_pos (by linarith))
  have hrho_pos : 0 < rhoDom := by unfold rhoDom; norm_num
  have hlam_pos : 0 < lam := div_pos hu_pos hrho_pos
  have hq0 := qRho_pos
  have hq1 := qRho_lt_half
  set sr := (1 - qRho)⁻¹ - 1
  have hsr_gt : (1 / 5 : ℝ) < sr := srRho_bounds.1
  have hsr_pos : 0 < sr := by linarith
  have hsr_lt : sr < 1 / 2 := srRho_bounds.2
  have hsr_lt_p : sr < p := by
    by_contra hle; push Not at hle
    have hp1 : 1 + p ≤ (1 - qRho)⁻¹ := by dsimp only [sr] at hle; linarith
    have h1mqp : (1 - qRho) * (1 + p) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hp1 (by linarith : 0 ≤ 1 - qRho)
      rwa [mul_inv_cancel₀ (by linarith)] at hmul
    have hqp : qRho * (1 + p) < 1 := by nlinarith
    have hprod : ((1 - qRho) * (1 + p) - 1) * (1 - qRho * (1 + p)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hrew : p - rhoDom * (1 + p) ^ 2 = ((1 - qRho) * (1 + p) - 1) * (1 - qRho * (1 + p)) := by
      rw [← qRho_mul_one_sub]; ring
    have hhp_le : hFun rhoDom p ≤ 0 := by
      unfold hFun; rw [sub_nonpos, le_div_iff₀ hp0]; linarith
    linarith
  have hufn_half : ufnRho (1 / 2) = rhoDom := by
    unfold ufnRho WfnRho EfnRho hFun rhoDom; norm_num
  have hu_lt_rho : u_star < rhoDom := by
    rw [← hufn_half]
    exact ufnRho_strictMono ⟨le_of_lt hsr_lt_p, le_of_lt hp⟩ ⟨le_of_lt hsr_lt, le_refl _⟩ hp
  have hlam_lt1 : lam < 1 := (div_lt_one hrho_pos).mpr hu_lt_rho
  have hlam_u : lam * rhoDom = u_star := div_mul_cancel₀ u_star (ne_of_gt hrho_pos)
  have hPs_eq : hp_v + u_star * Dstar * bFun rhoDom p = 2 * hp_v / Wlp := by
    have hEp_sub : Ep - hp_v = (1 - p ^ 2) * bFun rhoDom p := by
      dsimp only [Ep, hp_v]; unfold hFun bFun; field_simp [ne_of_gt hp0]; ring
    have hW_sub : 2 - Wlp = (Ep - hp_v) / Ep := by
      dsimp only [Wlp]; rw [sub_div, div_self (ne_of_gt hEp)]; ring
    have hprod : u_star * Dstar * bFun rhoDom p = (hp_v / Wlp) * (2 - Wlp) := by
      rw [hW_sub, hEp_sub]
      dsimp only [u_star, Dstar]
      have hWne : Wlp ≠ 0 := ne_of_gt (by linarith)
      have hEne : Ep ≠ 0 := ne_of_gt hEp
      field_simp [hWne, hEne]
    rw [hprod]
    have hWne : Wlp ≠ 0 := ne_of_gt (by linarith)
    field_simp [hWne]; ring
  set D := D_re lam (1 / 2)
  have hD_ge : Dstar ≤ D := by
    have hfe := lem_fe_lambda (w := 1 / 2) (lam := lam) (s := p) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1) hp0 (le_of_lt hp)
    have hquad := hfe.2.2
    rw [tOfW_half, hlam_u] at hquad
    set Pp := hp_v + u_star * D * bFun rhoDom p
    have hdisc : 0 ≤ Pp ^ 2 - 4 * u_star * hp_v := by
      have hsq : (2 * u_star * W_re lam (1 / 2) (1 + p) - Pp) ^ 2 = Pp ^ 2 - 4 * u_star * hp_v := by
        change u_star * W_re lam (1 / 2) (1 + p) ^ 2 - Pp * W_re lam (1 / 2) (1 + p) + hp_v = 0 at hquad
        have hid : (2 * u_star * W_re lam (1 / 2) (1 + p) - Pp) ^ 2 - (Pp ^ 2 - 4 * u_star * hp_v) =
            4 * u_star * (u_star * W_re lam (1 / 2) (1 + p) ^ 2 - Pp * W_re lam (1 / 2) (1 + p) + hp_v) := by ring
        rw [hquad] at hid; linarith only [hid]
      rw [← hsq]; exact sq_nonneg _
    have h4u : 4 * u_star * hp_v = (2 * hp_v / Wlp) ^ 2 := by
      dsimp only [u_star]; field_simp [show Wlp ≠ 0 by linarith]; ring
    rw [h4u] at hdisc
    have hPp_pos : 0 < Pp := by
      dsimp only [Pp]
      have hD1 : 1 ≤ D := one_le_D_re (w := 1 / 2) (lam := lam) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
      have hb : 0 < bFun rhoDom p := by unfold bFun rhoDom; positivity
      have hprod : 0 < u_star * D * bFun rhoDom p := mul_pos (mul_pos hu_pos (by linarith)) hb
      linarith only [hhp, hprod]
    have hPp_ge : 2 * hp_v / Wlp ≤ Pp := by
      nlinarith only [hdisc, hPp_pos, div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hhp) (by linarith : 0 < Wlp)]
    rw [← hPs_eq] at hPp_ge
    have hub : 0 < u_star * bFun rhoDom p := mul_pos hu_pos (by unfold bFun rhoDom; positivity)
    dsimp only [Pp] at hPp_ge; nlinarith only [hPp_ge, hub]
  have h3u_lt : 3 * u_star < 1 / 3 + (4 / 9) * u_star * Dstar := by
    set A := 23 - 8 * p - 4 * p ^ 2
    set B := 2 * p ^ 2 + 10 * p - 1
    set C := 2 - p
    have hA_pos : 0 < A := by dsimp only [A]; nlinarith
    have hB_pos : 0 < B := by dsimp only [B]; nlinarith [hsr_lt_p, hsr_gt]
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    have hEp_eq : Ep = A / 27 := by dsimp only [Ep, A]; unfold rhoDom; ring
    have hhp_eq : hp_v = (-4 * p ^ 2 + 19 * p - 4) / (27 * p) := by
      dsimp only [hp_v]; unfold hFun rhoDom; rw [eq_div_iff (by positivity)]; rw [sub_mul, one_mul]
      field_simp [ne_of_gt hp0]; ring
    have hWlp_eq : Wlp = 2 * C * B / (p * A) := WfnRho_simp hp0 (le_of_lt hp)
    have hu_eq : 36 * C ^ 2 * B ^ 2 * (3 * u_star) = p * (-4 * p ^ 2 + 19 * p - 4) * A ^ 2 := by
      dsimp only [u_star]; rw [hhp_eq, hWlp_eq]
      have hne1 : p ≠ 0 := ne_of_gt hp0
      have hne2 : A ≠ 0 := ne_of_gt hA_pos
      have hne3 : B ≠ 0 := ne_of_gt hB_pos
      have hne4 : C ≠ 0 := ne_of_gt hC_pos
      field_simp [hne1, hne2, hne3, hne4]; ring
    have huD_eq : 36 * C ^ 2 * B ^ 2 * ((4 / 9 : ℝ) * u_star * Dstar) =
        8 * C * B * (-4 * p ^ 2 + 19 * p - 4) * (1 - p ^ 2) := by
      have h1 : u_star * Dstar = hp_v * (1 - p ^ 2) / (Wlp * Ep) := by
        dsimp only [u_star, Dstar]
        have hWne : Wlp ≠ 0 := ne_of_gt (by linarith)
        have hEne : Ep ≠ 0 := ne_of_gt hEp
        field_simp [hWne, hEne]
      have hWE : Wlp * Ep = 2 * C * B / (27 * p) := by
        rw [hWlp_eq, hEp_eq]
        have hne1 : p ≠ 0 := ne_of_gt hp0
        have hne2 : A ≠ 0 := ne_of_gt hA_pos
        field_simp [hne1, hne2]
      calc
        36 * C ^ 2 * B ^ 2 * ((4 / 9 : ℝ) * u_star * Dstar)
          = 16 * C ^ 2 * B ^ 2 * (u_star * Dstar) := by ring
        _ = 16 * C ^ 2 * B ^ 2 * (hp_v * (1 - p ^ 2) / (Wlp * Ep)) := by rw [h1]
        _ = 8 * C * B * (-4 * p ^ 2 + 19 * p - 4) * (1 - p ^ 2) := by
            rw [hhp_eq, hWE]
            have hne1 : p ≠ 0 := ne_of_gt hp0
            have hne3 : B ≠ 0 := ne_of_gt hB_pos
            have hne4 : C ≠ 0 := ne_of_gt hC_pos
            field_simp [hne1, hne3, hne4]; ring
    have hmul_diff : 36 * C ^ 2 * B ^ 2 * ((1 / 3 + (4 / 9) * u_star * Dstar) - 3 * u_star) =
        (1 - 2 * p) ^ 2 * (28 * p ^ 4 + 88 * p ^ 3 - 687 * p ^ 2 + 580 * p + 112) := by
      have hlin : 36 * C ^ 2 * B ^ 2 * ((1 / 3 + (4 / 9) * u_star * Dstar) - 3 * u_star) =
          12 * C ^ 2 * B ^ 2 + 36 * C ^ 2 * B ^ 2 * ((4 / 9 : ℝ) * u_star * Dstar) -
            36 * C ^ 2 * B ^ 2 * (3 * u_star) := by ring
      rw [hlin, huD_eq, hu_eq]; dsimp only [A, B, C]; ring
    have hnum_pos : 0 < 28 * p ^ 4 + 88 * p ^ 3 - 687 * p ^ 2 + 580 * p + 112 := by
      have h1 : 0 ≤ 28 * p ^ 4 := by positivity
      have h2 : 0 ≤ 88 * p ^ 3 := by positivity
      have h3 : 0 < 580 * p - 687 * p ^ 2 := by nlinarith
      linarith
    have hprod_pos : 0 < 36 * C ^ 2 * B ^ 2 * ((1 / 3 + (4 / 9) * u_star * Dstar) - 3 * u_star) := by
      rw [hmul_diff]; exact mul_pos (sq_pos_of_pos (by linarith)) hnum_pos
    have hden_pos : 0 < 36 * C ^ 2 * B ^ 2 := by positivity
    have hdiff_pos : 0 < (1 / 3 + (4 / 9) * u_star * Dstar) - 3 * u_star :=
      pos_of_mul_pos_right hprod_pos (le_of_lt hden_pos)
    linarith only [hdiff_pos]
  have hg_lt : u_star * W_re lam (1 / 2) (3 / 2) < (1 / 3 + (4 / 9) * u_star * Dstar) / 2 := by
    have hW32 := W_re_le_three_halves (w := 1 / 2) (lam := lam) (v := 3 / 2) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by norm_num) (le_refl _)
    nlinarith only [hu_pos, hW32, h3u_lt]
  let F : ℝ → ℝ := fun s => 2 * u_star * W_re lam (1 / 2) (1 + s) - (hFun rhoDom s + u_star * D * bFun rhoDom s)
  have hF_sr : 0 < F sr := by
    dsimp only [F]
    have h1 : 1 + sr = (1 - qOfW (1 / 2))⁻¹ := by dsimp only [sr, qRho]; ring
    rw [h1, W_re_at_r (by norm_num) (le_refl _),
        ← qRho_mul_one_sub, hFun_at_r_sub_one hq0 hq1, bFun_at_r_sub_one hq0 hq1]
    change 0 < 2 * u_star * ((1 - qRho) * D) - (0 + u_star * D * (1 - qRho))
    have hD1 : 1 ≤ D := one_le_D_re (w := 1 / 2) (lam := lam) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
    have h1mq : 0 < 1 - qRho := by linarith
    have hpos : 0 < u_star * D * (1 - qRho) := by positivity
    linarith only [hpos]
  have hF_half : F (1 / 2) < 0 := by
    dsimp only [F]
    have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h2 : hFun rhoDom (1 / 2) = 1 / 3 := by unfold hFun rhoDom; norm_num
    have h3 : bFun rhoDom (1 / 2) = 4 / 9 := by unfold bFun rhoDom; norm_num
    rw [h1, h2, h3]; nlinarith only [hg_lt, hD_ge, hu_pos]
  have hF_cont : ContinuousOn F (Set.Icc sr (1 / 2)) := by
    have hW_c : ContinuousOn (fun s => W_re lam (1 / 2) (1 + s)) (Set.Icc sr (1 / 2)) :=
      (W_re_continuousOn (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1)).comp
        (continuous_const.add continuous_id).continuousOn (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hh_c : ContinuousOn (fun s => hFun rhoDom s) (Set.Icc sr (1 / 2)) :=
      continuousOn_const.sub ((continuousOn_const.mul ((continuous_const.add continuous_id).pow 2).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1)))
    have hb_c : ContinuousOn (fun s => bFun rhoDom s) (Set.Icc sr (1 / 2)) :=
      (continuousOn_const.mul (continuous_const.add continuous_id).continuousOn).div continuousOn_id (fun s hs => ne_of_gt (lt_of_lt_of_le hsr_pos hs.1))
    exact (continuousOn_const.mul hW_c).sub (hh_c.add (continuousOn_const.mul hb_c))
  rcases intermediate_value_Icc' (le_of_lt hsr_lt) hF_cont ⟨le_of_lt hF_half, le_of_lt hF_sr⟩ with ⟨s0, hs0, hFs0⟩
  have hs0_gt_sr : sr < s0 := lt_of_le_of_ne hs0.1 (fun heq => by rw [← heq] at hFs0; linarith)
  have hs0_pos : 0 < s0 := lt_trans hsr_pos hs0_gt_sr
  have hhs0_pos : 0 < hFun rhoDom s0 := by
    rw [← qRho_mul_one_sub]; exact hFun_pos_of_gt_r_sub_one hq0 hq1 hs0_gt_sr hs0.2
  have hfe0 := lem_fe_lambda (w := 1 / 2) (lam := lam) (s := s0) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1) hs0_pos hs0.2
  have hq0_eq := hfe0.2.2; rw [tOfW_half, hlam_u] at hq0_eq
  have hchi_s0 : u_star * D = (2 * Real.sqrt (u_star * hFun rhoDom s0) - hFun rhoDom s0) / bFun rhoDom s0 := by
    set Ps0 := hFun rhoDom s0 + u_star * D * bFun rhoDom s0
    have hF0 : 2 * u_star * W_re lam (1 / 2) (1 + s0) = Ps0 := by dsimp only [F, Ps0] at hFs0 ⊢; linarith only [hFs0]
    change u_star * W_re lam (1 / 2) (1 + s0) ^ 2 - Ps0 * W_re lam (1 / 2) (1 + s0) + hFun rhoDom s0 = 0 at hq0_eq
    have hid : Ps0 ^ 2 - 4 * u_star * hFun rhoDom s0 =
        (Ps0 - 2 * u_star * W_re lam (1 / 2) (1 + s0)) ^ 2 -
          4 * u_star * (u_star * W_re lam (1 / 2) (1 + s0) ^ 2 - Ps0 * W_re lam (1 / 2) (1 + s0) + hFun rhoDom s0) := by ring
    rw [hq0_eq, hF0] at hid
    have hsq : Ps0 ^ 2 = 4 * u_star * hFun rhoDom s0 := by linarith only [hid]
    have hP_nn : 0 ≤ Ps0 := by
      dsimp only [Ps0]
      have hD1 := one_le_D_re (w := 1 / 2) (lam := lam) (by norm_num) (le_refl _) (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
      have hb : 0 < bFun rhoDom s0 := by unfold bFun rhoDom; positivity
      have hprod : 0 < u_star * D * bFun rhoDom s0 := mul_pos (mul_pos hu_pos (by linarith)) hb
      linarith only [hhs0_pos, hprod]
    have hsqrt : Ps0 = 2 * Real.sqrt (u_star * hFun rhoDom s0) := by
      have h2 : (2 * Real.sqrt (u_star * hFun rhoDom s0)) ^ 2 = 4 * u_star * hFun rhoDom s0 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hu_pos) (le_of_lt hhs0_pos))]; ring
      nlinarith only [hsq, h2, hP_nn, Real.sqrt_nonneg (u_star * hFun rhoDom s0)]
    have hb_ne : bFun rhoDom s0 ≠ 0 := ne_of_gt (by unfold bFun rhoDom; positivity)
    exact (eq_div_iff hb_ne).mpr (by dsimp only [Ps0] at hsqrt; linarith only [hsqrt])
  have hchi_p : (2 * Real.sqrt (u_star * hp_v) - hp_v) / bFun rhoDom p = u_star * Dstar := by
    have hsqrt : Real.sqrt (u_star * hp_v) = hp_v / Wlp := by
      have hsq : (hp_v / Wlp) ^ 2 = u_star * hp_v := by dsimp only [u_star]; ring
      rw [← hsq, Real.sqrt_sq (div_nonneg (le_of_lt hhp) (by linarith))]
    rw [hsqrt]
    have hb_ne : bFun rhoDom p ≠ 0 := ne_of_gt (by unfold bFun rhoDom; positivity)
    rw [div_eq_iff hb_ne, ← mul_div_assoc]; linarith only [hPs_eq]
  have hchi_le : (2 * Real.sqrt (u_star * hFun rhoDom s0) - hFun rhoDom s0) / bFun rhoDom s0 ≤
      (2 * Real.sqrt (u_star * hp_v) - hp_v) / bFun rhoDom p :=
    chi_le_at_p hp0 hp hsr_lt_p hs0
  rw [← hchi_s0, hchi_p] at hchi_le
  have hD_le : D ≤ Dstar := le_of_mul_le_mul_left hchi_le hu_pos
  exact ⟨hlam_pos, hlam_lt1, le_antisymm hD_le hD_ge, hg_lt⟩

end Av1324C30aLB

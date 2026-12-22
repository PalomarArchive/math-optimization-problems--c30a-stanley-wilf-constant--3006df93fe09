module

public import Av1324C30aLB.ForestRecursion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Av1324C30aLB


theorem W_enn_ne_top {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v) :
    ∀ F : PlaneForest, W_enn q F v ≠ ⊤ := by
  intro F
  suffices h : ∀ n (F : PlaneForest), F.size ≤ n → W_enn q F v ≠ ⊤ from h F.size F (le_refl _)
  intro n
  induction n with
  | zero =>
    intro F hF
    rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
    · rw [W_enn_nil]; exact ENNReal.one_ne_top
    · rw [PlaneForest.size_appendNode] at hF; omega
  | succ n ih =>
    intro F hF
    rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
    · rw [W_enn_nil]; exact ENNReal.one_ne_top
    · rw [PlaneForest.size_appendNode] at hF
      have hL : W_enn q L v ≠ ⊤ := ih L (by omega)
      have hC : W_enn q C v ≠ ⊤ := ih C (by omega)
      have hv0 : 0 ≤ v := le_trans (inv_nonneg.mpr (by linarith)) (le_of_lt hrv)
      rw [W_enn_appendNode hq0 hq1 L C v]
      exact ENNReal.mul_ne_top (evalS_R_coeff_ne_top hq0 hq1 hv0 hqv hrv (wCoeff q L) hL) hC

theorem M_enn_ne_top {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v) (F : PlaneForest) :
    M_enn (q * (1 - q)) v F ≠ ⊤ := by
  have hv0 : 0 ≤ v := le_trans (inv_nonneg.mpr (by linarith)) (le_of_lt hrv)
  rw [M_enn_eq_evalS_R_coeff hq0 hq1 F v]
  exact evalS_R_coeff_ne_top hq0 hq1 hv0 hqv hrv (wCoeff q F) (W_enn_ne_top hq0 hq1 hqv hrv F)

noncomputable def Y_pt (a : ℕ → ENNReal) (s v : ℝ) : ℝ :=
  (evalS a s).toReal / (evalS a v).toReal

lemma evalS_mono {a : ℕ → ENNReal} {s v : ℝ} (_hs : 0 ≤ s) (hsv : s ≤ v) :
    evalS a s ≤ evalS a v := by
  unfold evalS
  exact tsum_le_tsum fun j =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hsv) j) zero_le

lemma one_le_evalS_of_a0 {a : ℕ → ENNReal} (ha0 : 1 ≤ a 0) (v : ℝ) : 1 ≤ evalS a v := by
  unfold evalS
  have h0 := le_tsum (fun j => a j * ENNReal.ofReal v ^ j) 0
  simp only [pow_zero, mul_one] at h0
  exact le_trans ha0 h0

lemma one_le_evalS_toReal {a : ℕ → ENNReal} (ha0 : 1 ≤ a 0) {v : ℝ} (hfin : evalS a v ≠ ⊤) :
    1 ≤ (evalS a v).toReal := by
  have h1 := ENNReal.toReal_mono hfin (one_le_evalS_of_a0 ha0 v)
  simpa using h1

lemma Y_pt_bounds {a : ℕ → ENNReal} (ha0 : 1 ≤ a 0) {s v : ℝ}
    (hs0 : 0 ≤ s) (hsv : s ≤ v) (hfin : evalS a v ≠ ⊤) :
    0 < Y_pt a s v ∧ Y_pt a s v ≤ 1 := by
  have hfin_s : evalS a s ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono hs0 hsv)
  have h1s : 1 ≤ (evalS a s).toReal := one_le_evalS_toReal ha0 hfin_s
  have h1v : 1 ≤ (evalS a v).toReal := one_le_evalS_toReal ha0 hfin
  have hle : (evalS a s).toReal ≤ (evalS a v).toReal := ENNReal.toReal_mono hfin (evalS_mono hs0 hsv)
  unfold Y_pt
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr hle⟩

lemma evalS_R_coeff_ge_self {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (a : ℕ → ENNReal) :
    evalS a v ≤ evalS (R_coeff q a) v := by
  rw [evalS_R_coeff_eq hq0 hq1 hv0 hqv a]
  unfold evalS
  apply tsum_le_tsum; intro j
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← ENNReal.ofReal_pow hv0]
  apply ENNReal.ofReal_le_ofReal
  unfold K_kern
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ h1mq).mpr (by linarith)
  have hB1 : 1 ≤ (1 - q * v)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by nlinarith)
  have hsum_nn : 0 ≤ ((1 - q)⁻¹ - 1) * v * ∑ m ∈ Finset.range j, v ^ m * (1 - q)⁻¹ ^ (j - 1 - m) :=
    mul_nonneg (mul_nonneg (by linarith) hv0)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hv0 _) (pow_nonneg (by linarith) _))
  have hvj : 0 ≤ v ^ j := pow_nonneg hv0 j
  nlinarith

lemma Y_pt_convENN {a b : ℕ → ENNReal} {s v : ℝ} (_hs0 : 0 ≤ s) (_hsv : s ≤ v)
    (_hfinA : evalS a v ≠ ⊤) (_hfinB : evalS b v ≠ ⊤) :
    Y_pt (convENN a b) s v = Y_pt a s v * Y_pt b s v := by
  unfold Y_pt
  rw [evalS_convENN, evalS_convENN,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

lemma evalS_toReal_tsum {a : ℕ → ENNReal} {v : ℝ} (hv0 : 0 < v) (hfin : evalS a v ≠ ⊤) :
    Summable (fun j => (a j).toReal * v ^ j) ∧
    (evalS a v).toReal = ∑' j : ℕ, (a j).toReal * v ^ j := by
  have ha_ne_top : ∀ j, a j ≠ ⊤ := by
    intro j htop
    have hle := le_tsum (fun k => a k * ENNReal.ofReal v ^ k) j
    have hpow : ENNReal.ofReal v ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hv0))
    rw [htop, ENNReal.top_mul hpow] at hle
    exact hfin (top_unique hle)
  have hsum : Summable (fun j => (a j).toReal * v ^ j) := by
    refine summable_of_sum_range_le (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hv0) j))
      (c := (evalS a v).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal v ^ j ≤ evalS a v := sum_le_tsum _
    have hfin_j : ∀ j, a j * ENNReal.ofReal v ^ j ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top hfin (le_tsum (fun k => a k * ENNReal.ofReal v ^ k) j)
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum (fun j _ => hfin_j j)] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal v ^ j).toReal = (a j).toReal * v ^ j := fun j _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hv0)]
    rwa [Finset.sum_congr rfl hpt] at hto
  refine ⟨hsum, ?_⟩
  unfold evalS
  have hpt : ∀ j : ℕ, a j * ENNReal.ofReal v ^ j = ENNReal.ofReal ((a j).toReal * v ^ j) := fun j => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j), ENNReal.ofReal_pow (le_of_lt hv0)]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hv0) j)) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hv0) j))]

lemma evalS_R_coeff_at_r_toReal {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (a : ℕ → ENNReal) (hfin : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Br := (1 - q * r)⁻¹
    Summable (fun j : ℕ => (a j).toReal * (Br * r ^ j * (1 + (j : ℝ) * (r - 1)))) ∧
    (evalS (R_coeff q a) r).toReal = ∑' j : ℕ, (a j).toReal * (Br * r ^ j * (1 + (j : ℝ) * (r - 1))) := by
  intro r Br
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hqr : q * r < 1 := by
    have : q * r < q * v := mul_lt_mul_of_pos_left hrv hq0
    linarith
  have hfinR_v : evalS (R_coeff q a) v ≠ ⊤ := evalS_R_coeff_ne_top hq0 hq1 (le_of_lt hv_pos) hqv hrv a hfin
  have hfinR_r : evalS (R_coeff q a) r ≠ ⊤ :=
    ne_top_of_le_ne_top hfinR_v (evalS_mono (le_of_lt hr_pos) (le_of_lt hrv))
  have ha_ne_top : ∀ j, a j ≠ ⊤ := by
    intro j htop
    have hle := le_tsum (fun k => a k * ENNReal.ofReal v ^ k) j
    have hpow : ENNReal.ofReal v ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hv_pos))
    rw [htop, ENNReal.top_mul hpow] at hle
    exact hfin (top_unique hle)
  have hEq := evalS_R_coeff_eq hq0 hq1 (le_of_lt hr_pos) hqr a
  have hK : ∀ j : ℕ, K_kern q j r = Br * r ^ j * (1 + (j : ℝ) * (r - 1)) := fun j =>
    K_kern_eq_at_r hq0 hq1 j
  have hK_nn : ∀ j : ℕ, 0 ≤ Br * r ^ j * (1 + (j : ℝ) * (r - 1)) := fun j => by
    rw [← hK j]; exact K_kern_nonneg hq0 hq1 (le_of_lt hr_pos) hqr j
  have hsum : Summable (fun j : ℕ => (a j).toReal * (Br * r ^ j * (1 + (j : ℝ) * (r - 1)))) := by
    refine summable_of_sum_range_le (fun j => mul_nonneg ENNReal.toReal_nonneg (hK_nn j))
      (c := (evalS (R_coeff q a) r).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal (K_kern q j r) ≤ evalS (R_coeff q a) r := by
      rw [hEq]; exact sum_le_tsum _
    have hfin_j : ∀ j, a j * ENNReal.ofReal (K_kern q j r) ≠ ⊤ := fun j =>
      ENNReal.mul_ne_top (ha_ne_top j) ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfinR_r hle
    rw [ENNReal.toReal_sum (fun j _ => hfin_j j)] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal (K_kern q j r)).toReal =
        (a j).toReal * (Br * r ^ j * (1 + (j : ℝ) * (r - 1))) := fun j _ => by
      rw [ENNReal.toReal_mul, hK j, ENNReal.toReal_ofReal (hK_nn j)]
    rwa [Finset.sum_congr rfl hpt] at hto
  refine ⟨hsum, ?_⟩
  rw [hEq]
  have hpt : ∀ j : ℕ, a j * ENNReal.ofReal (K_kern q j r) =
      ENNReal.ofReal ((a j).toReal * (Br * r ^ j * (1 + (j : ℝ) * (r - 1)))) := fun j => by
    rw [hK j, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (hK_nn j)) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (hK_nn j))]


lemma evalS_R_coeff_v_ratio {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (a : ℕ → ENNReal) (ha0 : 1 ≤ a 0) (hfin : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let c := (r - 1) * v / (v - r)
    (evalS (R_coeff q a) v).toReal =
      Bv * (evalS a v).toReal * (1 + c * (1 - Y_pt a r v)) := by
  intro r Bv c
  have hv_pos : 0 < v := lt_trans (inv_pos.mpr (by linarith)) hrv
  have hFv_pos : 0 < (evalS a v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal ha0 hfin)
  have hform := evalS_R_coeff_formula hq0 hq1 (le_of_lt hv_pos) hqv hrv a hfin
  change (evalS (R_coeff q a) v).toReal = Bv * ((1 + c) * (evalS a v).toReal - c * (evalS a r).toReal) at hform
  rw [hform]; unfold Y_pt
  have hne : (evalS a v).toReal ≠ 0 := ne_of_gt hFv_pos
  field_simp [hne]; ring

noncomputable def H_kern {K : ℕ} (q v : ℝ) (pts : Fin K → ℝ) (k : Fin K) (j : ℕ) : ℝ :=
  let r := (1 - q)⁻¹
  let Bv := (1 - q * v)⁻¹
  let a0 := r / v
  if k.val = 0 then
    ((1 - q * r)⁻¹ / Bv) * a0 ^ j * (1 + (j : ℝ) * (r - 1))
  else
    let sk := pts k
    let Bk := (1 - q * sk)⁻¹
    let ck := (r - 1) * sk / (sk - r)
    (Bk / Bv) * ((1 + ck) * (sk / v) ^ j - ck * a0 ^ j)

theorem lem_moment_lp {K : ℕ} (hK : 0 < K) {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (pts : Fin K → ℝ) (hpts0 : pts ⟨0, hK⟩ = (1 - q)⁻¹)
    (hpts_range : ∀ i : Fin K, i.val ≠ 0 → (1 - q)⁻¹ < pts i ∧ pts i < v)
    (a : ℕ → ENNReal) (ha0 : 1 ≤ a 0) (hfin : evalS a v ≠ ⊤)
    (Y_bd : Fin K → ℝ) (hY_bd : ∀ i : Fin K, Y_pt a (pts i) v ≤ Y_bd i)
    (k : Fin K) (R : ℝ) (_hR : 0 ≤ R) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (wc : ℝ) (_hwc : 0 ≤ wc)
    (hobj : (∑ i : Fin K, w i * Y_bd i) + wc ≤ (1 + ( (1 - q)⁻¹ - 1 ) * v / (v - (1 - q)⁻¹)) * R)
    (hpt : ∀ j : ℕ, H_kern q v pts k j + (( (1 - q)⁻¹ - 1 ) * v / (v - (1 - q)⁻¹)) * R * ((1 - q)⁻¹ / v) ^ j ≤
        (∑ i : Fin K, w i * (pts i / v) ^ j) + wc) :
    Y_pt (R_coeff q a) (pts k) v ≤ R := by
  set r := (1 - q)⁻¹
  set Bv := (1 - q * v)⁻¹
  set c := (r - 1) * v / (v - r)
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  have hFv_pos : 0 < (evalS a v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal ha0 hfin)
  have hsum_v := evalS_toReal_tsum hv_pos hfin
  let p : ℕ → ℝ := fun j => (a j).toReal * v ^ j / (evalS a v).toReal
  have hp_nn : ∀ j, 0 ≤ p j := fun j => div_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hv_pos) j)) (le_of_lt hFv_pos)
  have hp_sum : Summable p := hsum_v.1.div_const _
  have hp_one : (∑' j : ℕ, p j) = 1 := by
    dsimp only [p]; rw [tsum_div_const, ← hsum_v.2, div_self (ne_of_gt hFv_pos)]
  have hp_mom : ∀ i : Fin K, Summable (fun j => p j * (pts i / v) ^ j) ∧
      (∑' j : ℕ, p j * (pts i / v) ^ j) = Y_pt a (pts i) v := by
    intro i
    have hsi_pos : 0 < pts i := by
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, hK⟩ := Fin.ext hi0; rw [this, hpts0]; exact hr_pos
      · exact lt_trans hr_pos (hpts_range i hi0).1
    have hsi_le : pts i ≤ v := by
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, hK⟩ := Fin.ext hi0; rw [this, hpts0]; exact le_of_lt hrv
      · exact le_of_lt (hpts_range i hi0).2
    have hfin_i : evalS a (pts i) ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hsi_pos) hsi_le)
    have hsum_i := evalS_toReal_tsum hsi_pos hfin_i
    have hrew : (fun j : ℕ => p j * (pts i / v) ^ j) = fun j => ((a j).toReal * (pts i) ^ j) / (evalS a v).toReal := by
      funext j; dsimp only [p]
      have hvne : v ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hv_pos)
      rw [div_pow]; field_simp [hvne]
    rw [hrew]
    refine ⟨hsum_i.1.div_const _, ?_⟩
    rw [tsum_div_const, ← hsum_i.2]; rfl
  have hRHS_sum : Summable (fun j : ℕ => p j * ((∑ i : Fin K, w i * (pts i / v) ^ j) + wc)) ∧
      (∑' j : ℕ, p j * ((∑ i : Fin K, w i * (pts i / v) ^ j) + wc)) =
        (∑ i : Fin K, w i * Y_pt a (pts i) v) + wc := by
    have hfin_s : ∀ S : Finset (Fin K),
        Summable (fun j : ℕ => ∑ i ∈ S, w i * (p j * (pts i / v) ^ j)) ∧
        (∑' j : ℕ, ∑ i ∈ S, w i * (p j * (pts i / v) ^ j)) = ∑ i ∈ S, w i * Y_pt a (pts i) v := by
      intro S
      induction S using Finset.cons_induction with
      | empty => exact ⟨by simp [summable_zero], by simp⟩
      | cons u s hu ih =>
        have hrewS : (fun j : ℕ => ∑ i ∈ Finset.cons u s hu, w i * (p j * (pts i / v) ^ j)) =
            fun j => w u * (p j * (pts u / v) ^ j) + ∑ i ∈ s, w i * (p j * (pts i / v) ^ j) := by
          funext j; exact Finset.sum_cons hu
        rw [hrewS]
        have hu_sum := (hp_mom u).1.mul_left (w u)
        refine ⟨hu_sum.add ih.1, ?_⟩
        rw [hu_sum.tsum_add ih.1, tsum_mul_left, (hp_mom u).2, ih.2, Finset.sum_cons]
    have hall := hfin_s Finset.univ
    have hrew : (fun j : ℕ => p j * ((∑ i : Fin K, w i * (pts i / v) ^ j) + wc)) =
        fun j => (∑ i : Fin K, w i * (p j * (pts i / v) ^ j)) + wc * p j := by
      funext j; rw [mul_add, Finset.mul_sum]; congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · ring
    rw [hrew]
    refine ⟨hall.1.add (hp_sum.mul_left wc), ?_⟩
    rw [hall.1.tsum_add (hp_sum.mul_left wc), hall.2, tsum_mul_left, hp_one, mul_one]
  have hLHS_sum : Summable (fun j : ℕ => p j * (H_kern q v pts k j + c * R * (r / v) ^ j)) ∧
      (∑' j : ℕ, p j * (H_kern q v pts k j + c * R * (r / v) ^ j)) =
        (evalS (R_coeff q a) (pts k)).toReal / (Bv * (evalS a v).toReal) + c * R * Y_pt a r v := by
    have ha0_sum : Summable (fun j => (c * R) * (p j * (r / v) ^ j)) := by
      have h0 := (hp_mom ⟨0, hK⟩).1; rw [hpts0] at h0; exact h0.mul_left (c * R)
    have ha0_val : (∑' j : ℕ, (c * R) * (p j * (r / v) ^ j)) = c * R * Y_pt a r v := by
      rw [tsum_mul_left]
      have h0 := (hp_mom ⟨0, hK⟩).2; rw [hpts0] at h0; rw [h0]
    have hH_sum : Summable (fun j => p j * H_kern q v pts k j) ∧
        (∑' j : ℕ, p j * H_kern q v pts k j) =
          (evalS (R_coeff q a) (pts k)).toReal / (Bv * (evalS a v).toReal) := by
      unfold H_kern
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hk_eq : k = ⟨0, hK⟩ := Fin.ext hk0
        rw [hk_eq, hpts0]
        have hRr := evalS_R_coeff_at_r_toReal hq0 hq1 hqv hrv a hfin
        dsimp only at hRr
        have hrew : (fun j : ℕ => p j * (((1 - q * r)⁻¹ / Bv) * (r / v) ^ j * (1 + (j : ℝ) * (r - 1)))) =
            fun j => ((a j).toReal * ((1 - q * r)⁻¹ * r ^ j * (1 + (j : ℝ) * (r - 1)))) / (Bv * (evalS a v).toReal) := by
          funext j; dsimp only [p]
          have hvne : v ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hv_pos)
          have hBvne : Bv ≠ 0 := ne_of_gt hBv_pos
          have hFvne : (evalS a v).toReal ≠ 0 := ne_of_gt hFv_pos
          rw [div_pow]; field_simp [hvne, hBvne, hFvne]
        rw [hrew]
        refine ⟨hRr.1.div_const _, ?_⟩
        rw [tsum_div_const, ← hRr.2]
      · simp only [hk0, ↓reduceIte]
        set sk := pts k
        set Bk := (1 - q * sk)⁻¹
        set ck := (r - 1) * sk / (sk - r)
        have hsk_gt : r < sk := (hpts_range k hk0).1
        have hsk_lt : sk < v := (hpts_range k hk0).2
        have hsk_pos : 0 < sk := lt_trans hr_pos hsk_gt
        have hqsk : q * sk < 1 := by nlinarith
        have hfin_sk : evalS a sk ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hsk_pos) (le_of_lt hsk_lt))
        have hform_k := evalS_R_coeff_formula hq0 hq1 (le_of_lt hsk_pos) hqsk hsk_gt a hfin_sk
        change (evalS (R_coeff q a) sk).toReal = Bk * ((1 + ck) * (evalS a sk).toReal - ck * (evalS a r).toReal) at hform_k
        have hmom_k := hp_mom k
        have hmom_0 := hp_mom ⟨0, hK⟩; rw [hpts0] at hmom_0
        have hrew : (fun j : ℕ => p j * ((Bk / Bv) * ((1 + ck) * (sk / v) ^ j - ck * (r / v) ^ j))) =
            fun j => ((Bk / Bv) * (1 + ck)) * (p j * (sk / v) ^ j) - ((Bk / Bv) * ck) * (p j * (r / v) ^ j) := by
          funext j; ring
        rw [hrew]
        have hs1 := hmom_k.1.mul_left ((Bk / Bv) * (1 + ck))
        have hs2 := hmom_0.1.mul_left ((Bk / Bv) * ck)
        refine ⟨hs1.sub hs2, ?_⟩
        rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left, hmom_k.2, hmom_0.2, hform_k]
        unfold Y_pt
        have hBvne : Bv ≠ 0 := ne_of_gt hBv_pos
        have hFvne : (evalS a v).toReal ≠ 0 := ne_of_gt hFv_pos
        field_simp [hBvne, hFvne]; rfl
    have hrew : (fun j : ℕ => p j * (H_kern q v pts k j + c * R * (r / v) ^ j)) =
        fun j => p j * H_kern q v pts k j + (c * R) * (p j * (r / v) ^ j) := by
      funext j; ring
    rw [hrew]
    refine ⟨hH_sum.1.add ha0_sum, ?_⟩
    rw [hH_sum.1.tsum_add ha0_sum, hH_sum.2, ha0_val]
  have hineq1 : (∑' j : ℕ, p j * (H_kern q v pts k j + c * R * (r / v) ^ j)) ≤
      ∑' j : ℕ, p j * ((∑ i : Fin K, w i * (pts i / v) ^ j) + wc) :=
    hLHS_sum.1.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hpt j) (hp_nn j)) hRHS_sum.1
  rw [hLHS_sum.2, hRHS_sum.2] at hineq1
  have hineq2 : (∑ i : Fin K, w i * Y_pt a (pts i) v) + wc ≤ (∑ i : Fin K, w i * Y_bd i) + wc := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hY_bd i) (hw i)
    linarith
  have hineq3 : (evalS (R_coeff q a) (pts k)).toReal / (Bv * (evalS a v).toReal) ≤
      R * (1 + c * (1 - Y_pt a r v)) := by
    linarith only [hineq1, hineq2, hobj]
  have hRv := evalS_R_coeff_v_ratio hq0 hq1 hqv hrv a ha0 hfin
  dsimp only at hRv
  have hRv_pos : 0 < (evalS (R_coeff q a) v).toReal := by
    have hY0 := Y_pt_bounds ha0 (le_of_lt hr_pos) (le_of_lt hrv) hfin
    rw [hRv]; exact mul_pos (mul_pos hBv_pos hFv_pos) (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_right hineq3 (le_of_lt (mul_pos hBv_pos hFv_pos))
  have hLHS_simp : (evalS (R_coeff q a) (pts k)).toReal / (Bv * (evalS a v).toReal) * (Bv * (evalS a v).toReal) =
      (evalS (R_coeff q a) (pts k)).toReal := div_mul_cancel₀ _ (ne_of_gt (mul_pos hBv_pos hFv_pos))
  have hRHS_simp : R * (1 + c * (1 - Y_pt a r v)) * (Bv * (evalS a v).toReal) = R * (evalS (R_coeff q a) v).toReal := by
    rw [hRv]; ring
  rw [hLHS_simp, hRHS_simp] at hmul
  unfold Y_pt
  exact (div_le_iff₀ hRv_pos).mpr hmul

lemma lin_geom_decreasing {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {J : ℕ} (hJ : ((J : ℝ) + 1) * τ ≤ (J : ℝ)) :
    ∀ j : ℕ, J ≤ j → (A + (j : ℝ) * B) * τ ^ j ≤ (A + (J : ℝ) * B) * τ ^ J := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    have hstep : (A + ((m + 1 : ℕ) : ℝ) * B) * τ ^ (m + 1) ≤ (A + (m : ℝ) * B) * τ ^ m := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hle_m : ((m : ℝ) + 1) * τ ≤ (m : ℝ) := by
        have hm_cast : (J : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith only [hJ, hm_cast, hτ1]
      have hfactor : (A + ((m : ℝ) + 1) * B) * τ ≤ A + (m : ℝ) * B := by
        nlinarith only [hA, hB, hτ1, hle_m]
      calc
        (A + ((m : ℝ) + 1) * B) * (τ ^ m * τ) = ((A + ((m : ℝ) + 1) * B) * τ) * τ ^ m := by ring
        _ ≤ (A + (m : ℝ) * B) * τ ^ m := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hτ0 m)
    exact le_trans hstep ih

lemma lem_tail_0 {K : ℕ} (hK : 0 < K) {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (pts : Fin K → ℝ) (hpts_pos : ∀ i : Fin K, 0 < pts i) (_hpts_lt : ∀ i : Fin K, pts i < v)
    (R : ℝ) (hR : 0 ≤ R) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (wc : ℝ) (hwc : 0 ≤ wc)
    (J : ℕ)
    (htail :
      let r := (1 - q)⁻¹
      let Bv := (1 - q * v)⁻¹
      let beta := (1 - q * r)⁻¹ / Bv
      let c := (r - 1) * v / (v - r)
      let a0 := r / v
      ((((J : ℝ) + 1) * a0 ≤ (J : ℝ) ∧ (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * a0 ^ J ≤ wc) ∨
       (∃ i : Fin K, a0 < pts i / v ∧
          ((J : ℝ) + 1) * (a0 / (pts i / v)) ≤ (J : ℝ) ∧
          (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * (a0 / (pts i / v)) ^ J ≤ w i))) :
    ∀ j : ℕ, J ≤ j →
      H_kern q v pts ⟨0, hK⟩ j + (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * R * ((1 - q)⁻¹ / v) ^ j ≤
        (∑ i : Fin K, w i * (pts i / v) ^ j) + wc := by
  set r := (1 - q)⁻¹
  set Bv := (1 - q * v)⁻¹
  set beta := (1 - q * r)⁻¹ / Bv
  set c := (r - 1) * v / (v - r)
  set a0 := r / v
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hqr : q * r < 1 := by nlinarith
  have hbeta_nn : 0 ≤ beta := div_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (by linarith) (le_of_lt hv_pos)) (by linarith)
  have ha0_nn : 0 ≤ a0 := div_nonneg (le_of_lt hr_pos) (le_of_lt hv_pos)
  have ha0_lt1 : a0 < 1 := (div_lt_one hv_pos).mpr hrv
  intro j hj
  have hLHS_eq : H_kern q v pts ⟨0, hK⟩ j + c * R * a0 ^ j =
      ((beta + c * R) + (j : ℝ) * (beta * (r - 1))) * a0 ^ j := by
    unfold H_kern; simp only [↓reduceIte]; dsimp only [r, Bv, beta, c, a0]; ring
  rw [hLHS_eq]
  have hsum_nn : 0 ≤ ∑ i : Fin K, w i * (pts i / v) ^ j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (div_nonneg (le_of_lt (hpts_pos i)) (le_of_lt hv_pos)) j)
  rcases htail with ⟨hJ1, hJ2⟩ | ⟨istar, hlt_i, hJ1, hJ2⟩
  · change ((J : ℝ) + 1) * a0 ≤ (J : ℝ) at hJ1
    change (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * a0 ^ J ≤ wc at hJ2
    have hdec := lin_geom_decreasing (add_nonneg hbeta_nn (mul_nonneg hc_nn hR))
      (mul_nonneg hbeta_nn (by linarith : 0 ≤ r - 1)) ha0_nn ha0_lt1 hJ1 j hj
    have hEqJ : (beta + c * R + (J : ℝ) * (beta * (r - 1))) * a0 ^ J =
        (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * a0 ^ J := by ring
    linarith only [hdec, hEqJ, hJ2, hsum_nn]
  · set ai := pts istar / v
    have hai_pos : 0 < ai := div_pos (hpts_pos istar) hv_pos
    set τ := a0 / ai
    change a0 < ai at hlt_i
    change ((J : ℝ) + 1) * τ ≤ (J : ℝ) at hJ1
    change (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * τ ^ J ≤ w istar at hJ2
    have hτ_nn : 0 ≤ τ := div_nonneg ha0_nn (le_of_lt hai_pos)
    have hτ_lt1 : τ < 1 := (div_lt_one hai_pos).mpr hlt_i
    have hdec := lin_geom_decreasing (add_nonneg hbeta_nn (mul_nonneg hc_nn hR))
      (mul_nonneg hbeta_nn (by linarith : 0 ≤ r - 1)) hτ_nn hτ_lt1 hJ1 j hj
    have hEqJ : (beta + c * R + (J : ℝ) * (beta * (r - 1))) * τ ^ J =
        (beta * (1 + (J : ℝ) * (r - 1)) + c * R) * τ ^ J := by ring
    have hle_w : (beta + c * R + (j : ℝ) * (beta * (r - 1))) * τ ^ j ≤ w istar := by
      linarith only [hdec, hEqJ, hJ2]
    have hmul := mul_le_mul_of_nonneg_right hle_w (pow_nonneg (le_of_lt hai_pos) j)
    have hpow_eq : τ ^ j * ai ^ j = a0 ^ j := by
      rw [← mul_pow]; dsimp only [τ]; rw [div_mul_cancel₀ _ (ne_of_gt hai_pos)]
    have hterm_le : w istar * ai ^ j ≤ ∑ i : Fin K, w i * (pts i / v) ^ j :=
      Finset.single_le_sum (f := fun i : Fin K => w i * (pts i / v) ^ j)
        (fun i _ => mul_nonneg (hw i) (pow_nonneg (div_nonneg (le_of_lt (hpts_pos i)) (le_of_lt hv_pos)) j))
        (Finset.mem_univ istar)
    have hLHS_rew : (beta + c * R + (j : ℝ) * (beta * (r - 1))) * τ ^ j * ai ^ j =
        (beta + c * R + (j : ℝ) * (beta * (r - 1))) * a0 ^ j := by
      rw [mul_assoc, hpow_eq]
    linarith only [hmul, hLHS_rew, hterm_le, hwc]

lemma lem_tail_k {K : ℕ} {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (pts : Fin K → ℝ) (hpts_pos : ∀ i : Fin K, 0 < pts i) (hpts_lt : ∀ i : Fin K, pts i < v)
    (k : Fin K) (hk0 : k.val ≠ 0) (hsk_gt : (1 - q)⁻¹ < pts k)
    (R : ℝ) (hR1 : R ≤ 1) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (wc : ℝ) (hwc : 0 ≤ wc)
    (hdom : ((1 - q * pts k)⁻¹ / (1 - q * v)⁻¹) * (((1 - q)⁻¹ - 1) * pts k / (pts k - (1 - q)⁻¹)) ≥
      ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))
    (J : ℕ)
    (htail :
      let r := (1 - q)⁻¹
      let Bv := (1 - q * v)⁻¹
      let Bk := (1 - q * pts k)⁻¹
      let ck := (r - 1) * pts k / (pts k - r)
      let coeff := (Bk / Bv) * (1 + ck)
      let ak := pts k / v
      (∃ i : Fin K, ak ≤ pts i / v ∧ coeff ≤ w i) ∨
      (∃ i : Fin K, ak < pts i / v ∧ coeff * (ak / (pts i / v)) ^ J ≤ w i) ∨
      (coeff * ak ^ J ≤ wc)) :
    ∀ j : ℕ, J ≤ j →
      H_kern q v pts k j + (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * R * ((1 - q)⁻¹ / v) ^ j ≤
        (∑ i : Fin K, w i * (pts i / v) ^ j) + wc := by
  set r := (1 - q)⁻¹
  set Bv := (1 - q * v)⁻¹
  set c := (r - 1) * v / (v - r)
  set Bk := (1 - q * pts k)⁻¹
  set ck := (r - 1) * pts k / (pts k - r)
  set coeff := (Bk / Bv) * (1 + ck)
  set ak := pts k / v
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (by have : 1 ≤ r := (one_le_inv₀ (by linarith)).mpr (by linarith); linarith) (le_of_lt hv_pos)) (by linarith)
  have hak_pos : 0 < ak := div_pos (hpts_pos k) hv_pos
  have hak_lt1 : ak < 1 := (div_lt_one hv_pos).mpr (hpts_lt k)
  have hcoeff_nn : 0 ≤ coeff := by
    have hqsk : q * pts k < 1 := by have := hpts_lt k; nlinarith
    have hBk_nn : 0 ≤ Bk := inv_nonneg.mpr (by linarith)
    have hBv_nn : 0 ≤ Bv := inv_nonneg.mpr (by linarith)
    have hck_nn : 0 ≤ ck := div_nonneg (mul_nonneg (by have : 1 ≤ r := (one_le_inv₀ (by linarith)).mpr (by linarith); linarith) (le_of_lt (hpts_pos k))) (by linarith)
    exact mul_nonneg (div_nonneg hBk_nn hBv_nn) (by linarith)
  intro j hj
  have hLHS_le : H_kern q v pts k j + c * R * (r / v) ^ j ≤ coeff * ak ^ j := by
    unfold H_kern; simp only [hk0, ↓reduceIte]
    have ha0j_nn : 0 ≤ (r / v) ^ j := pow_nonneg (div_nonneg (le_of_lt hr_pos) (le_of_lt hv_pos)) j
    have hdiff : c * R ≤ (Bk / Bv) * ck := by
      have h1 : c * R ≤ c := by nlinarith only [hc_nn, hR1]
      linarith only [h1, hdom]
    have hmul : (c * R - (Bk / Bv) * ck) * (r / v) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hdiff]) ha0j_nn
    have halg : (Bk / Bv) * ((1 + ck) * ak ^ j - ck * (r / v) ^ j) + c * R * (r / v) ^ j =
        coeff * ak ^ j + (c * R - (Bk / Bv) * ck) * (r / v) ^ j := by dsimp only [coeff]; ring
    dsimp only [r, Bv, c, Bk, ck, ak] at halg ⊢
    linarith only [halg, hmul]
  have hsum_nn : 0 ≤ ∑ i : Fin K, w i * (pts i / v) ^ j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (div_nonneg (le_of_lt (hpts_pos i)) (le_of_lt hv_pos)) j)
  rcases htail with ⟨istar, hle_a, hle_w⟩ | ⟨istar, hlt_a, hle_w⟩ | hle_wc
  · have hpow : ak ^ j ≤ (pts istar / v) ^ j := pow_le_pow_left₀ (le_of_lt hak_pos) hle_a j
    have h1 : coeff * ak ^ j ≤ w istar * (pts istar / v) ^ j :=
      le_trans (mul_le_mul_of_nonneg_left hpow hcoeff_nn)
        (mul_le_mul_of_nonneg_right hle_w (pow_nonneg (div_nonneg (le_of_lt (hpts_pos istar)) (le_of_lt hv_pos)) j))
    have h2 : w istar * (pts istar / v) ^ j ≤ ∑ i : Fin K, w i * (pts i / v) ^ j :=
      Finset.single_le_sum (f := fun i : Fin K => w i * (pts i / v) ^ j)
        (fun i _ => mul_nonneg (hw i) (pow_nonneg (div_nonneg (le_of_lt (hpts_pos i)) (le_of_lt hv_pos)) j))
        (Finset.mem_univ istar)
    linarith only [hLHS_le, h1, h2, hwc]
  · set ai := pts istar / v
    have hai_pos : 0 < ai := div_pos (hpts_pos istar) hv_pos
    have hτ_nn : 0 ≤ ak / ai := div_nonneg (le_of_lt hak_pos) (le_of_lt hai_pos)
    have hτ_le1 : ak / ai ≤ 1 := le_of_lt ((div_lt_one hai_pos).mpr hlt_a)
    have hpow_le : (ak / ai) ^ j ≤ (ak / ai) ^ J := pow_le_pow_of_le_one hτ_nn hτ_le1 hj
    have h1 : coeff * (ak / ai) ^ j ≤ w istar :=
      le_trans (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn) hle_w
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hai_pos) j)
    have hpow_eq : (ak / ai) ^ j * ai ^ j = ak ^ j := by
      rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hai_pos)]
    have h2 : w istar * ai ^ j ≤ ∑ i : Fin K, w i * (pts i / v) ^ j :=
      Finset.single_le_sum (f := fun i : Fin K => w i * (pts i / v) ^ j)
        (fun i _ => mul_nonneg (hw i) (pow_nonneg (div_nonneg (le_of_lt (hpts_pos i)) (le_of_lt hv_pos)) j))
        (Finset.mem_univ istar)
    have hrew : coeff * (ak / ai) ^ j * ai ^ j = coeff * ak ^ j := by rw [mul_assoc, hpow_eq]
    linarith only [hLHS_le, hmul, hrew, h2, hwc]
  · have hpow_le : ak ^ j ≤ ak ^ J := pow_le_pow_of_le_one (le_of_lt hak_pos) (le_of_lt hak_lt1) hj
    have h1 : coeff * ak ^ j ≤ wc := le_trans (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn) hle_wc
    linarith only [hLHS_le, h1, hsum_nn]

theorem lem_closed_last {q s v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrs : (1 - q)⁻¹ < s) (hsv : s < v)
    (a : ℕ → ENNReal) (ha0 : 1 ≤ a 0) (hfin : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let Bs := (1 - q * s)⁻¹
    let c := (r - 1) * v / (v - r)
    let cs := (r - 1) * s / (s - r)
    let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
    Y_pt (R_coeff q a) s v ≤ rho_s * Y_pt a s v := by
  intro r Bv Bs c cs rho_s
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hs_pos : 0 < s := lt_trans hr_pos hrs
  have hv_pos : 0 < v := lt_trans hs_pos hsv
  have hrv : r < v := lt_trans hrs hsv
  have hqs : q * s < 1 := by nlinarith
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hBs_pos : 0 < Bs := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  have hcs_gt_c : c < cs := by
    dsimp only [c, cs]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < (r - 1) * r * (v - s) := mul_pos (mul_pos (by linarith) hr_pos) (by linarith)
    linarith only [hpos, show (r - 1) * s * (v - r) - (r - 1) * v * (s - r) = (r - 1) * r * (v - s) by ring]
  have hFv_pos : 0 < (evalS a v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal ha0 hfin)
  have hfin_s : evalS a s ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hs_pos) (le_of_lt hsv))
  have hRv := evalS_R_coeff_v_ratio hq0 hq1 hqv hrv a ha0 hfin
  have hRs := evalS_R_coeff_formula hq0 hq1 (le_of_lt hs_pos) hqs hrs a hfin_s
  change (evalS (R_coeff q a) v).toReal = Bv * (evalS a v).toReal * (1 + c * (1 - Y_pt a r v)) at hRv
  change (evalS (R_coeff q a) s).toReal = Bs * ((1 + cs) * (evalS a s).toReal - cs * (evalS a r).toReal) at hRs
  have hY0 := Y_pt_bounds ha0 (le_of_lt hr_pos) (le_of_lt hrv) hfin
  have hYs := Y_pt_bounds ha0 (le_of_lt hs_pos) (le_of_lt hsv) hfin
  have hden_pos : 0 < 1 + c * (1 - Y_pt a r v) := by nlinarith only [hc_pos, hY0.2]
  have hRv_pos : 0 < (evalS (R_coeff q a) v).toReal := by
    rw [hRv]; exact mul_pos (mul_pos hBv_pos hFv_pos) hden_pos
  have hRs_div : (evalS (R_coeff q a) s).toReal =
      Bs * (evalS a v).toReal * ((1 + cs) * Y_pt a s v - cs * Y_pt a r v) := by
    rw [hRs]; unfold Y_pt
    have hne : (evalS a v).toReal ≠ 0 := ne_of_gt hFv_pos
    field_simp [hne]
  unfold Y_pt at hRs_div ⊢
  rw [div_le_iff₀ hRv_pos, hRs_div, hRv]
  have hmain : (Bs / Bv) * ((1 + cs) * Y_pt a s v - cs * Y_pt a r v) ≤
      rho_s * Y_pt a s v * (1 + c * (1 - Y_pt a r v)) := by
    have hdiff : rho_s * Y_pt a s v * (1 + c * (1 - Y_pt a r v)) -
        (Bs / Bv) * ((1 + cs) * Y_pt a s v - cs * Y_pt a r v) =
        (Bs / Bv) / (1 + c) * Y_pt a r v * ((1 + c) * cs - (1 + cs) * c * Y_pt a s v) := by
      dsimp only [rho_s]; have h1c : 1 + c ≠ 0 := by linarith
      field_simp [h1c]; ring
    have hpos1 : 0 ≤ (Bs / Bv) / (1 + c) * Y_pt a r v :=
      mul_nonneg (div_nonneg (div_nonneg (le_of_lt hBs_pos) (le_of_lt hBv_pos)) (by linarith)) (le_of_lt hY0.1)
    have hpos2 : 0 ≤ (1 + c) * cs - (1 + cs) * c * Y_pt a s v := by
      have h1 : (1 + cs) * c * Y_pt a s v ≤ (1 + cs) * c :=
        mul_le_of_le_one_right (mul_nonneg (by linarith) (le_of_lt hc_pos)) hYs.2
      nlinarith only [hcs_gt_c, h1]
    have hnn := mul_nonneg hpos1 hpos2
    linarith only [hdiff, hnn]
  have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt (mul_pos hBv_pos hFv_pos))
  have h1 : Bv * (evalS a v).toReal * ((Bs / Bv) * ((1 + cs) * Y_pt a s v - cs * Y_pt a r v)) =
      Bs * (evalS a v).toReal * ((1 + cs) * Y_pt a s v - cs * Y_pt a r v) := by
    have hBvne : Bv ≠ 0 := ne_of_gt hBv_pos
    field_simp [hBvne]
  have h2 : Bv * (evalS a v).toReal * (rho_s * Y_pt a s v * (1 + c * (1 - Y_pt a r v))) =
      rho_s * Y_pt a s v * (Bv * (evalS a v).toReal * (1 + c * (1 - Y_pt a r v))) := by ring
  unfold Y_pt at h1 h2 hmul ⊢
  linarith only [h1, h2, hmul]

theorem lem_Y_last_bound {q s v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrs : (1 - q)⁻¹ < s) (hsv : s < v) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let Bs := (1 - q * s)⁻¹
    let c := (r - 1) * v / (v - r)
    let cs := (r - 1) * s / (s - r)
    let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
    let K_last := (1 + c) / (1 + cs)
    ∀ F : PlaneForest, 1 ≤ F.size → Y_pt (wCoeff q F) s v ≤ K_last * rho_s ^ F.size := by
  intro r Bv Bs c cs rho_s K_last
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hs_pos : 0 < s := lt_trans hr_pos hrs
  have hv_pos : 0 < v := lt_trans hs_pos hsv
  have hrv : r < v := lt_trans hrs hsv
  have hqs : q * s < 1 := by nlinarith
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hBs_pos : 0 < Bs := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  have hcs_gt_c : c < cs := by
    dsimp only [c, cs]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < (r - 1) * r * (v - s) := mul_pos (mul_pos (by linarith) hr_pos) (by linarith)
    linarith only [hpos, show (r - 1) * s * (v - r) - (r - 1) * v * (s - r) = (r - 1) * r * (v - s) by ring]
  have hK_lt1 : K_last < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hK_pos : 0 < K_last := div_pos (by linarith) (by linarith)
  have hrho_pos : 0 < rho_s := div_pos (mul_pos (div_pos hBs_pos hBv_pos) (by linarith)) (by linarith)
  have hnil_R : Y_pt (R_coeff q (wCoeff q [])) s v = K_last * rho_s := by
    have hfin_nil_s : evalS (wCoeff q []) s ≠ ⊤ :=
      ne_top_of_le_ne_top (W_enn_ne_top hq0 hq1 hqv hrv []) (evalS_mono (le_of_lt hs_pos) (le_of_lt hsv))
    have hRs := evalS_R_coeff_formula hq0 hq1 (le_of_lt hs_pos) hqs hrs (wCoeff q []) hfin_nil_s
    have hRv := evalS_R_coeff_formula hq0 hq1 (le_of_lt hv_pos) hqv hrv (wCoeff q []) (W_enn_ne_top hq0 hq1 hqv hrv [])
    change (evalS (R_coeff q (wCoeff q [])) s).toReal =
      Bs * ((1 + cs) * (evalS (wCoeff q []) s).toReal - cs * (evalS (wCoeff q []) r).toReal) at hRs
    change (evalS (R_coeff q (wCoeff q [])) v).toReal =
      Bv * ((1 + c) * (evalS (wCoeff q []) v).toReal - c * (evalS (wCoeff q []) r).toReal) at hRv
    have hw1 : ∀ x : ℝ, (evalS (wCoeff q []) x).toReal = 1 := fun x => by
      change (W_enn q [] x).toReal = 1; rw [W_enn_nil]; simp
    rw [hw1, hw1] at hRs hRv
    unfold Y_pt; rw [hRs, hRv]
    dsimp only [K_last, rho_s]
    have h1c : 1 + c ≠ 0 := by linarith
    have h1cs : 1 + cs ≠ 0 := by linarith
    have hBvne : Bv ≠ 0 := ne_of_gt hBv_pos
    field_simp [h1c, h1cs, hBvne]; ring
  suffices h : ∀ n (F : PlaneForest), F.size ≤ n →
      (1 ≤ F.size → Y_pt (wCoeff q F) s v ≤ K_last * rho_s ^ F.size) ∧
      Y_pt (wCoeff q F) s v ≤ rho_s ^ F.size by
    intro F hF; exact (h F.size F (le_refl _)).1 hF
  intro n
  induction n with
  | zero =>
    intro F hF
    rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
    · refine ⟨fun h => by simp at h, ?_⟩
      unfold Y_pt; change (W_enn q [] s).toReal / (W_enn q [] v).toReal ≤ _; rw [W_enn_nil, W_enn_nil]; simp
    · rw [PlaneForest.size_appendNode] at hF; omega
  | succ n ih =>
    intro F hF
    rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
    · refine ⟨fun h => by simp at h, ?_⟩
      unfold Y_pt; change (W_enn q [] s).toReal / (W_enn q [] v).toReal ≤ _; rw [W_enn_nil, W_enn_nil]; simp
    · rw [PlaneForest.size_appendNode] at hF
      have hW_eq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
        funext fun l => wCoeff_appendNode hq0 hq1 L C l
      have hfinL : evalS (R_coeff q (wCoeff q L)) v ≠ ⊤ :=
        evalS_R_coeff_ne_top hq0 hq1 (le_of_lt hv_pos) hqv hrv _ (W_enn_ne_top hq0 hq1 hqv hrv L)
      have hfinC : evalS (wCoeff q C) v ≠ ⊤ := W_enn_ne_top hq0 hq1 hqv hrv C
      have hprod : Y_pt (wCoeff q (L.appendNode C)) s v =
          Y_pt (R_coeff q (wCoeff q L)) s v * Y_pt (wCoeff q C) s v := by
        rw [hW_eq]; exact Y_pt_convENN (le_of_lt hs_pos) (le_of_lt hsv) hfinL hfinC
      have hC_bd := (ih C (by omega)).2
      have hRL_bd : Y_pt (R_coeff q (wCoeff q L)) s v ≤ K_last * rho_s ^ (L.size + 1) := by
        rcases PlaneForest.eq_nil_or_appendNode L with rfl | ⟨L', C', hLeq⟩
        · rw [hnil_R, PlaneForest.size_nil, zero_add, pow_one]
        · have hLpos : 1 ≤ L.size := by rw [hLeq, PlaneForest.size_appendNode]; omega
          have hL_bd := (ih L (by omega)).1 hLpos
          have hcl := lem_closed_last hq0 hq1 hqv hrs hsv (wCoeff q L) (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv L)
          dsimp only at hcl
          calc
            Y_pt (R_coeff q (wCoeff q L)) s v ≤ rho_s * Y_pt (wCoeff q L) s v := hcl
            _ ≤ rho_s * (K_last * rho_s ^ L.size) := mul_le_mul_of_nonneg_left hL_bd (le_of_lt hrho_pos)
            _ = K_last * rho_s ^ (L.size + 1) := by rw [pow_succ']; ring
      have hC_nn : 0 ≤ Y_pt (wCoeff q C) s v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hmain : Y_pt (wCoeff q (L.appendNode C)) s v ≤ K_last * rho_s ^ (L.appendNode C).size := by
        rw [hprod, PlaneForest.size_appendNode]
        calc
          Y_pt (R_coeff q (wCoeff q L)) s v * Y_pt (wCoeff q C) s v
            ≤ (K_last * rho_s ^ (L.size + 1)) * rho_s ^ C.size :=
              mul_le_mul hRL_bd hC_bd hC_nn (mul_nonneg (le_of_lt hK_pos) (pow_nonneg (le_of_lt hrho_pos) _))
          _ = K_last * rho_s ^ (L.size + 1 + C.size) := by rw [pow_add]; ring
      refine ⟨fun _ => hmain, le_trans hmain ?_⟩
      exact mul_le_of_le_one_left (pow_nonneg (le_of_lt hrho_pos) _) (le_of_lt hK_lt1)


lemma lem_R_at_r_le_convex {q s v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrs : (1 - q)⁻¹ < s) (hsv : s < v)
    (a : ℕ → ENNReal) (ha0 : 1 ≤ a 0) (hfin : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let beta := (1 - q * r)⁻¹ / Bv
    let c0 := (r - 1) * r / (s - r)
    (evalS (R_coeff q a) r).toReal / (Bv * (evalS a v).toReal) ≤
      beta * ((1 - c0) * Y_pt a r v + c0 * Y_pt a s v) := by
  intro r Bv beta c0
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hs_pos : 0 < s := lt_trans hr_pos hrs
  have hv_pos : 0 < v := lt_trans hs_pos hsv
  have hrv : r < v := lt_trans hrs hsv
  have hqr : q * r < 1 := by nlinarith
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hBr_pos : 0 < (1 - q * r)⁻¹ := inv_pos.mpr (by linarith)
  have hFv_pos : 0 < (evalS a v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal ha0 hfin)
  have hRr := evalS_R_coeff_at_r_toReal hq0 hq1 hqv hrv a hfin
  change Summable (fun j : ℕ => (a j).toReal * ((1 - q * r)⁻¹ * r ^ j * (1 + (j : ℝ) * (r - 1)))) ∧
    (evalS (R_coeff q a) r).toReal =
      ∑' j : ℕ, (a j).toReal * ((1 - q * r)⁻¹ * r ^ j * (1 + (j : ℝ) * (r - 1))) at hRr
  have hfin_r : evalS a r ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hr_pos) (le_of_lt hrv))
  have hfin_s : evalS a s ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hs_pos) (le_of_lt hsv))
  have hsum_r := evalS_toReal_tsum hr_pos hfin_r
  have hsum_s := evalS_toReal_tsum hs_pos hfin_s
  have hpt : ∀ j : ℕ, r ^ j * (1 + (j : ℝ) * (r - 1)) ≤ (1 - c0) * r ^ j + c0 * s ^ j := by
    intro j
    set x := s / r
    have hx_gt1 : 1 < x := (one_lt_div hr_pos).mpr hrs
    have hbern := bernoulli_ge (show 0 ≤ x - 1 by linarith) j
    have h1x : 1 + (x - 1) = x := by ring
    rw [h1x] at hbern
    have hc0x : c0 * (x - 1) = r - 1 := by
      dsimp only [c0, x]
      have hsr : s - r ≠ 0 := by linarith
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp [hsr, hrne]
    have hc0_pos : 0 < c0 := div_pos (mul_pos (by linarith) hr_pos) (by linarith)
    have hstep : 1 + (j : ℝ) * (r - 1) ≤ (1 - c0) + c0 * x ^ j := by
      have h1 : (j : ℝ) * (r - 1) = c0 * ((j : ℝ) * (x - 1)) := by rw [← hc0x]; ring
      have h2 : c0 * ((j : ℝ) * (x - 1)) ≤ c0 * (x ^ j - 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hbern]) (le_of_lt hc0_pos)
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt hr_pos) j)
    have hpow_eq : r ^ j * x ^ j = s ^ j := by
      rw [← mul_pow]; dsimp only [x]; rw [mul_div_cancel₀ _ (ne_of_gt hr_pos)]
    have hRHS_eq : r ^ j * ((1 - c0) + c0 * x ^ j) = (1 - c0) * r ^ j + c0 * s ^ j := by
      calc
        r ^ j * ((1 - c0) + c0 * x ^ j) = (1 - c0) * r ^ j + c0 * (r ^ j * x ^ j) := by ring
        _ = (1 - c0) * r ^ j + c0 * s ^ j := by rw [hpow_eq]
    linarith only [hmul, hRHS_eq]
  have hRHS_sum : Summable (fun j : ℕ => (1 - q * r)⁻¹ * (1 - c0) * ((a j).toReal * r ^ j) +
      (1 - q * r)⁻¹ * c0 * ((a j).toReal * s ^ j)) :=
    (hsum_r.1.mul_left _).add (hsum_s.1.mul_left _)
  have htsum_le : (evalS (R_coeff q a) r).toReal ≤
      (1 - q * r)⁻¹ * ((1 - c0) * (evalS a r).toReal + c0 * (evalS a s).toReal) := by
    rw [hRr.2]
    have hle1 := hRr.1.tsum_le_tsum (fun j => by
      have ha_nn : 0 ≤ (a j).toReal := ENNReal.toReal_nonneg
      have h1 := mul_le_mul_of_nonneg_left (hpt j) (mul_nonneg ha_nn (le_of_lt hBr_pos))
      linarith only [h1]) hRHS_sum
    rw [(hsum_r.1.mul_left _).tsum_add (hsum_s.1.mul_left _), tsum_mul_left, tsum_mul_left,
        ← hsum_r.2, ← hsum_s.2] at hle1
    linarith only [hle1]
  have hdiv := div_le_div_of_nonneg_right htsum_le (le_of_lt (mul_pos hBv_pos hFv_pos))
  have halg : (1 - q * r)⁻¹ * ((1 - c0) * (evalS a r).toReal + c0 * (evalS a s).toReal) / (Bv * (evalS a v).toReal) =
      beta * ((1 - c0) * Y_pt a r v + c0 * Y_pt a s v) := by
    dsimp only [beta]; unfold Y_pt
    have hBvne : Bv ≠ 0 := ne_of_gt hBv_pos
    have hFvne : (evalS a v).toReal ≠ 0 := ne_of_gt hFv_pos
    field_simp [hBvne, hFvne]
  linarith only [hdiv, halg]

theorem lem_geom_tail_Kt {q s v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrs : (1 - q)⁻¹ < s) (hsv : s < v)
    (M_max : ℕ) (hM_pos : 1 ≤ M_max)
    (Y0 YR0 : ℕ → ℝ) (K_t Y_tail : ℝ)
    (hKt_pos : 0 < K_t) (hKt_le1 : K_t ≤ 1)
    (hYt_lt1 : Y_tail < 1)
    (hY0_valid : ∀ (F : PlaneForest), F.size ≤ M_max → Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ Y0 F.size)
    (hYR0_valid : ∀ (F : PlaneForest), F.size < M_max → Y_pt (R_coeff q (wCoeff q F)) (1 - q)⁻¹ v ≤ YR0 F.size)
    (hc0_le1 : ((1 - q)⁻¹ - 1) * (1 - q)⁻¹ / (s - (1 - q)⁻¹) ≤ 1)
    (hY_rho : ∀ j ≤ M_max, Y0 j ≤ (((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ j)
    (hYR_rho : ∀ j < M_max, YR0 j ≤ (((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ (j + 1))
    (hrho_lt1 : ((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) < 1)
    (hKt_base : Y0 M_max ≤ K_t * (((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ M_max)
    (hKt_conv : ∀ m₁ < M_max, ∀ m₂ < M_max, M_max ≤ m₁ + 1 + m₂ →
      YR0 m₁ * Y0 m₂ ≤ K_t * (((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ (m₁ + 1 + m₂))
    (hYt_ge : K_t * (((1 - q * s)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * s / (s - (1 - q)⁻¹)) / (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ M_max ≤ Y_tail)
    (hKt_contr :
      let r := (1 - q)⁻¹
      let Bv := (1 - q * v)⁻¹
      let Bs := (1 - q * s)⁻¹
      let beta := (1 - q * r)⁻¹ / Bv
      let c := (r - 1) * v / (v - r)
      let cs := (r - 1) * s / (s - r)
      let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
      let K_last := (1 + c) / (1 + cs)
      let c0 := (r - 1) * r / (s - r)
      beta * ((1 - c0) * K_t + c0 * K_last) ≤ K_t * rho_s * (1 + c * (1 - Y_tail))) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let Bs := (1 - q * s)⁻¹
    let c := (r - 1) * v / (v - r)
    let cs := (r - 1) * s / (s - r)
    let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
    ∀ F : PlaneForest, M_max ≤ F.size → Y_pt (wCoeff q F) r v ≤ K_t * rho_s ^ F.size := by
  intro r Bv Bs c cs rho_s
  set beta := (1 - q * r)⁻¹ / Bv
  set K_last := (1 + c) / (1 + cs)
  set c0 := (r - 1) * r / (s - r)
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hs_pos : 0 < s := lt_trans hr_pos hrs
  have hv_pos : 0 < v := lt_trans hs_pos hsv
  have hrv : r < v := lt_trans hrs hsv
  have hqs : q * s < 1 := by nlinarith
  have hqr : q * r < 1 := by nlinarith
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hBs_pos : 0 < Bs := inv_pos.mpr (by linarith)
  have hbeta_pos : 0 < beta := div_pos (inv_pos.mpr (by linarith)) hBv_pos
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  have hcs_pos : 0 < cs := div_pos (mul_pos (by linarith) hs_pos) (by linarith)
  have hc0_pos : 0 < c0 := div_pos (mul_pos (by linarith) hr_pos) (by linarith)
  have hrho_pos : 0 < rho_s := div_pos (mul_pos (div_pos hBs_pos hBv_pos) (by linarith)) (by linarith)
  suffices h : ∀ n (F : PlaneForest), F.size ≤ n →
      (M_max ≤ F.size → Y_pt (wCoeff q F) r v ≤ K_t * rho_s ^ F.size) ∧
      Y_pt (wCoeff q F) r v ≤ rho_s ^ F.size by
    intro F hF; exact (h F.size F (le_refl _)).1 hF
  intro n
  induction n with
  | zero =>
    intro F hF
    exact ⟨fun hm => by omega, le_trans (hY0_valid F (by omega)) (hY_rho F.size (by omega))⟩
  | succ n ih =>
    intro F hF
    by_cases hleM : F.size ≤ M_max
    · refine ⟨fun hgeM => ?_, le_trans (hY0_valid F hleM) (hY_rho F.size hleM)⟩
      have heq : F.size = M_max := by omega
      rw [heq]; exact le_trans (by rw [← heq]; exact hY0_valid F hleM) hKt_base
    · rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
      · simp at hleM
      · rw [PlaneForest.size_appendNode] at hF hleM
        have hW_eq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
          funext fun l => wCoeff_appendNode hq0 hq1 L C l
        have hfinL : evalS (R_coeff q (wCoeff q L)) v ≠ ⊤ :=
          evalS_R_coeff_ne_top hq0 hq1 (le_of_lt hv_pos) hqv hrv _ (W_enn_ne_top hq0 hq1 hqv hrv L)
        have hfinC : evalS (wCoeff q C) v ≠ ⊤ := W_enn_ne_top hq0 hq1 hqv hrv C
        have hprod : Y_pt (wCoeff q (L.appendNode C)) r v =
            Y_pt (R_coeff q (wCoeff q L)) r v * Y_pt (wCoeff q C) r v := by
          rw [hW_eq]; exact Y_pt_convENN (le_of_lt hr_pos) (le_of_lt hrv) hfinL hfinC
        have hC_nn : 0 ≤ Y_pt (wCoeff q C) r v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have hmain : Y_pt (wCoeff q (L.appendNode C)) r v ≤ K_t * rho_s ^ (L.appendNode C).size := by
          rw [hprod, PlaneForest.size_appendNode]
          by_cases hL_ge : M_max ≤ L.size
          ·
            have hL0 : Y_pt (wCoeff q L) r v ≤ K_t * rho_s ^ L.size := (ih L (by omega)).1 hL_ge
            have hLs : Y_pt (wCoeff q L) s v ≤ K_last * rho_s ^ L.size :=
              lem_Y_last_bound hq0 hq1 hqv hrs hsv L (by omega)
            have hL0_le_Yt : Y_pt (wCoeff q L) r v ≤ Y_tail := by
              have hpow_le : rho_s ^ L.size ≤ rho_s ^ M_max := pow_le_pow_of_le_one (le_of_lt hrho_pos) (le_of_lt hrho_lt1) hL_ge
              exact le_trans hL0 (le_trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hKt_pos)) hYt_ge)
            have hconv_r := lem_R_at_r_le_convex hq0 hq1 hqv hrs hsv (wCoeff q L) (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv L)
            dsimp only at hconv_r
            have hnum_le : (evalS (R_coeff q (wCoeff q L)) r).toReal / (Bv * (evalS (wCoeff q L) v).toReal) ≤
                K_t * rho_s ^ (L.size + 1) * (1 + c * (1 - Y_pt (wCoeff q L) r v)) := by
              have h1 : (1 - c0) * Y_pt (wCoeff q L) r v + c0 * Y_pt (wCoeff q L) s v ≤
                  ((1 - c0) * K_t + c0 * K_last) * rho_s ^ L.size := by
                have ha := mul_le_mul_of_nonneg_left hL0 (by linarith only [hc0_le1] : 0 ≤ 1 - c0)
                have hb := mul_le_mul_of_nonneg_left hLs (le_of_lt hc0_pos)
                linarith only [ha, hb]
              have h2 : beta * ((1 - c0) * Y_pt (wCoeff q L) r v + c0 * Y_pt (wCoeff q L) s v) ≤
                  K_t * rho_s * (1 + c * (1 - Y_tail)) * rho_s ^ L.size := by
                have h2a := mul_le_mul_of_nonneg_left h1 (le_of_lt hbeta_pos)
                have h2b := mul_le_mul_of_nonneg_right hKt_contr (pow_nonneg (le_of_lt hrho_pos) L.size)
                linarith only [h2a, h2b]
              have h3 : 1 + c * (1 - Y_tail) ≤ 1 + c * (1 - Y_pt (wCoeff q L) r v) := by
                nlinarith only [hc_pos, hL0_le_Yt]
              have h4 : K_t * rho_s * (1 + c * (1 - Y_tail)) * rho_s ^ L.size ≤
                  K_t * rho_s ^ (L.size + 1) * (1 + c * (1 - Y_pt (wCoeff q L) r v)) := by
                have heq : K_t * rho_s * (1 + c * (1 - Y_tail)) * rho_s ^ L.size =
                    K_t * rho_s ^ (L.size + 1) * (1 + c * (1 - Y_tail)) := by rw [pow_succ']; ring
                rw [heq]
                exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hKt_pos) (pow_nonneg (le_of_lt hrho_pos) _))
              linarith only [hconv_r, h2, h4]
            have hRv := evalS_R_coeff_v_ratio hq0 hq1 hqv hrv (wCoeff q L) (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv L)
            dsimp only at hRv
            have hFv_pos : 0 < (evalS (wCoeff q L) v).toReal :=
              lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv L))
            have hden_pos : 0 < 1 + c * (1 - Y_pt (wCoeff q L) r v) := by
              nlinarith only [hc_pos, hL0_le_Yt, hYt_lt1]
            have hRv_pos : 0 < (evalS (R_coeff q (wCoeff q L)) v).toReal := by
              rw [hRv]; exact mul_pos (mul_pos hBv_pos hFv_pos) hden_pos
            have hRL_le : Y_pt (R_coeff q (wCoeff q L)) r v ≤ K_t * rho_s ^ (L.size + 1) := by
              unfold Y_pt; rw [div_le_iff₀ hRv_pos]
              have hmul := mul_le_mul_of_nonneg_right hnum_le (le_of_lt (mul_pos hBv_pos hFv_pos))
              rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hBv_pos hFv_pos))] at hmul
              have hrhs : K_t * rho_s ^ (L.size + 1) * (1 + c * (1 - Y_pt (wCoeff q L) r v)) *
                  (Bv * (evalS (wCoeff q L) v).toReal) = K_t * rho_s ^ (L.size + 1) * (evalS (R_coeff q (wCoeff q L)) v).toReal := by
                rw [hRv]; ring
              linarith only [hmul, hrhs]
            have hC_rho : Y_pt (wCoeff q C) r v ≤ rho_s ^ C.size := (ih C (by omega)).2
            calc
              Y_pt (R_coeff q (wCoeff q L)) r v * Y_pt (wCoeff q C) r v
                ≤ (K_t * rho_s ^ (L.size + 1)) * rho_s ^ C.size :=
                  mul_le_mul hRL_le hC_rho hC_nn (mul_nonneg (le_of_lt hKt_pos) (pow_nonneg (le_of_lt hrho_pos) _))
              _ = K_t * rho_s ^ (L.size + 1 + C.size) := by rw [pow_add]; ring
          · have hL_lt : L.size < M_max := by omega
            have hRL_Y : Y_pt (R_coeff q (wCoeff q L)) r v ≤ YR0 L.size := hYR0_valid L hL_lt
            have hRL_nn : 0 ≤ Y_pt (R_coeff q (wCoeff q L)) r v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            by_cases hC_lt : C.size < M_max
            ·
              have hC_Y : Y_pt (wCoeff q C) r v ≤ Y0 C.size := hY0_valid C (by omega)
              have hY0_nn : 0 ≤ Y0 C.size := le_trans hC_nn hC_Y
              have hYR_nn : 0 ≤ YR0 L.size := le_trans hRL_nn hRL_Y
              exact le_trans (mul_le_mul hRL_Y hC_Y hC_nn hYR_nn) (hKt_conv L.size hL_lt C.size hC_lt (by omega))
            ·
              have hC_ge : M_max ≤ C.size := by omega
              have hC_Kt : Y_pt (wCoeff q C) r v ≤ K_t * rho_s ^ C.size := (ih C (by omega)).1 hC_ge
              have hRL_rho : Y_pt (R_coeff q (wCoeff q L)) r v ≤ rho_s ^ (L.size + 1) :=
                le_trans hRL_Y (hYR_rho L.size hL_lt)
              calc
                Y_pt (R_coeff q (wCoeff q L)) r v * Y_pt (wCoeff q C) r v
                  ≤ rho_s ^ (L.size + 1) * (K_t * rho_s ^ C.size) :=
                    mul_le_mul hRL_rho hC_Kt hC_nn (pow_nonneg (le_of_lt hrho_pos) _)
                _ = K_t * rho_s ^ (L.size + 1 + C.size) := by rw [pow_add]; ring
        refine ⟨fun _ => hmain, le_trans hmain ?_⟩
        exact mul_le_of_le_one_left (pow_nonneg (le_of_lt hrho_pos) _) hKt_le1


mutual
  def sumRightSibNode (g : PlaneForest → ℝ) : PNode → ℝ
    | .node cs => sumRightSib g cs

  def sumRightSib (g : PlaneForest → ℝ) : PlaneForest → ℝ
    | [] => 0
    | t :: ts => g ts + sumRightSibNode g t + sumRightSib g ts
end

def sumLeftSib (g : PlaneForest → ℝ) (T : PlaneForest) : ℝ :=
  sumRightSib (fun F => g F.mirror) T.mirror

lemma sumRightSib_add (g₁ g₂ : PlaneForest → ℝ) :
    ∀ T : PlaneForest, sumRightSib (fun F => g₁ F + g₂ F) T = sumRightSib g₁ T + sumRightSib g₂ T
  | [] => by simp [sumRightSib]
  | .node cs :: ts => by
    simp only [sumRightSib, sumRightSibNode]
    rw [sumRightSib_add g₁ g₂ cs, sumRightSib_add g₁ g₂ ts]; ring

lemma sumRightSib_sub (g₁ g₂ : PlaneForest → ℝ) :
    ∀ T : PlaneForest, sumRightSib (fun F => g₁ F - g₂ F) T = sumRightSib g₁ T - sumRightSib g₂ T
  | [] => by simp [sumRightSib]
  | .node cs :: ts => by
    simp only [sumRightSib, sumRightSibNode]
    rw [sumRightSib_sub g₁ g₂ cs, sumRightSib_sub g₁ g₂ ts]; ring

lemma sumRightSib_const_mul (α : ℝ) (g : PlaneForest → ℝ) :
    ∀ T : PlaneForest, sumRightSib (fun F => α * g F) T = α * sumRightSib g T
  | [] => by simp [sumRightSib]
  | .node cs :: ts => by
    simp only [sumRightSib, sumRightSibNode]
    rw [sumRightSib_const_mul α g cs, sumRightSib_const_mul α g ts]; ring

lemma sumRightSib_finset_sum {ι : Type*} (S : Finset ι) (g : ι → PlaneForest → ℝ) (T : PlaneForest) :
    sumRightSib (fun F => ∑ i ∈ S, g i F) T = ∑ i ∈ S, sumRightSib (g i) T := by
  induction S using Finset.cons_induction with
  | empty =>
    have hzero : ∀ F : PlaneForest, sumRightSib (fun _ => 0) F = 0 := by
      intro F
      suffices ∀ n (F : PlaneForest), F.size ≤ n → sumRightSib (fun _ => 0) F = 0 from this F.size F (le_refl _)
      intro n; induction n with
      | zero =>
        intro F hF; cases F with | nil => rfl | cons t ts => cases t; simp [PlaneForest.size_cons, PNode.size_node] at hF
      | succ n ih =>
        intro F hF; cases F with
        | nil => rfl
        | cons t ts =>
          cases t with
          | node cs =>
            simp only [PlaneForest.size_cons, PNode.size_node] at hF
            simp [sumRightSib, sumRightSibNode, ih cs (by omega), ih ts (by omega)]
    simpa using hzero T
  | cons a s ha ih =>
    have hrew : (fun F => ∑ i ∈ Finset.cons a s ha, g i F) = fun F => g a F + ∑ i ∈ s, g i F := by
      funext F; exact Finset.sum_cons ha
    rw [hrew, sumRightSib_add, ih, Finset.sum_cons]

lemma PlaneForest.mirror_appendNode (L C : PlaneForest) :
    (L.appendNode C).mirror = PNode.node C.mirror :: L.mirror := by
  unfold PlaneForest.appendNode
  rw [PlaneForest.mirror_append]
  rfl

lemma sumLeftSib_nil (g : PlaneForest → ℝ) : sumLeftSib g [] = 0 := rfl

lemma sumLeftSib_appendNode (g : PlaneForest → ℝ) (L C : PlaneForest) :
    sumLeftSib g (L.appendNode C) = g L + sumLeftSib g L + sumLeftSib g C := by
  unfold sumLeftSib
  rw [PlaneForest.mirror_appendNode, sumRightSib, sumRightSibNode, PlaneForest.mirror_mirror]
  ring

lemma sumLeftSib_mirror (g : PlaneForest → ℝ) (T : PlaneForest) :
    sumLeftSib g T.mirror = sumRightSib (fun F => g F.mirror) T := by
  unfold sumLeftSib
  rw [PlaneForest.mirror_mirror]

def Lambda (lam : ℝ) (T : PlaneForest) : ℝ :=
  sumRightSib (fun F => lam ^ F.size) T

def countRightSib (F₀ T : PlaneForest) : ℝ :=
  sumRightSib (fun F => if F = F₀ then 1 else 0) T

theorem prop_Mbound {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    {E : ℕ} (A_w lam : Fin E → ℝ)
    (smallF : Finset PlaneForest) (deltaF : PlaneForest → ℝ)
    (hdeficit : ∀ L : PlaneForest,
      let r := (1 - q)⁻¹
      let c := (r - 1) * v / (v - r)
      let y := Y_pt (wCoeff q L) r v
      Real.log (1 + c * y / (1 + c * (1 - y))) ≤
        (∑ i : Fin E, A_w i * lam i ^ L.size) - (if L ∈ smallF then deltaF L else 0)) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let c := (r - 1) * v / (v - r)
    ∀ T : PlaneForest,
      Real.log (M_enn (q * (1 - q)) v T.mirror).toReal ≥
        (T.size : ℝ) * Real.log (Bv * (1 + c)) -
        (∑ i : Fin E, A_w i * Lambda (lam i) T) +
        ∑ F ∈ smallF, deltaF F * countRightSib F.mirror T := by
  intro r Bv c
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  let g : PlaneForest → ℝ := fun L =>
    (∑ i : Fin E, A_w i * lam i ^ L.size) - (if L ∈ smallF then deltaF L else 0)
  have hW_bound : ∀ S : PlaneForest,
      (S.size : ℝ) * Real.log (Bv * (1 + c)) - sumLeftSib g S ≤ Real.log (W_enn q S v).toReal := by
    intro S
    suffices h : ∀ n (S : PlaneForest), S.size ≤ n →
        (S.size : ℝ) * Real.log (Bv * (1 + c)) - sumLeftSib g S ≤ Real.log (W_enn q S v).toReal from
      h S.size S (le_refl _)
    intro n
    induction n with
    | zero =>
      intro S hS
      rcases PlaneForest.eq_nil_or_appendNode S with rfl | ⟨L, C, rfl⟩
      · simp [sumLeftSib_nil, W_enn_nil]
      · rw [PlaneForest.size_appendNode] at hS; omega
    | succ n ih =>
      intro S hS
      rcases PlaneForest.eq_nil_or_appendNode S with rfl | ⟨L, C, rfl⟩
      · simp [sumLeftSib_nil, W_enn_nil]
      · rw [PlaneForest.size_appendNode] at hS
        have hL := ih L (by omega)
        have hC := ih C (by omega)
        have hfinL := W_enn_ne_top hq0 hq1 hqv hrv L
        have hfinC := W_enn_ne_top hq0 hq1 hqv hrv C
        have hWL_pos : 0 < (W_enn q L v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero]) hfinL)
        have hWC_pos : 0 < (W_enn q C v).toReal := lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero]) hfinC)
        have hRL := evalS_R_coeff_v_ratio hq0 hq1 hqv hrv (wCoeff q L) (by rw [wCoeff_zero]) hfinL
        change (evalS (R_coeff q (wCoeff q L)) v).toReal =
          Bv * (W_enn q L v).toReal * (1 + c * (1 - Y_pt (wCoeff q L) r v)) at hRL
        have hY0 := Y_pt_bounds (by rw [wCoeff_zero]) (le_of_lt hr_pos) (le_of_lt hrv) hfinL
        have h1cy_pos : 0 < 1 + c * (1 - Y_pt (wCoeff q L) r v) := by nlinarith only [hc_pos, hY0.2]
        have hfac_pos : 0 < 1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v)) :=
          add_pos zero_lt_one (div_pos (mul_pos hc_pos hY0.1) h1cy_pos)
        have hW_step : (W_enn q (L.appendNode C) v).toReal =
            (Bv * (1 + c)) / (1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v))) *
            (W_enn q L v).toReal * (W_enn q C v).toReal := by
          rw [W_enn_appendNode hq0 hq1 L C v, ENNReal.toReal_mul, hRL]
          have hne : 1 + c * (1 - Y_pt (wCoeff q L) r v) ≠ 0 := ne_of_gt h1cy_pos
          have hdiv_eq : (1 + c) / (1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v))) =
              1 + c * (1 - Y_pt (wCoeff q L) r v) := by
            rw [div_eq_iff (ne_of_gt hfac_pos)]; field_simp [hne]; ring
          calc
            Bv * (W_enn q L v).toReal * (1 + c * (1 - Y_pt (wCoeff q L) r v)) * (W_enn q C v).toReal
              = Bv * ((1 + c) / (1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v)))) *
                  (W_enn q L v).toReal * (W_enn q C v).toReal := by rw [hdiv_eq]; ring
            _ = _ := by ring
        have hlog_step : Real.log (W_enn q (L.appendNode C) v).toReal =
            Real.log (Bv * (1 + c)) -
            Real.log (1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v))) +
            Real.log (W_enn q L v).toReal + Real.log (W_enn q C v).toReal := by
          rw [hW_step, Real.log_mul (ne_of_gt (mul_pos (div_pos (mul_pos hBv_pos (by linarith)) hfac_pos) hWL_pos)) (ne_of_gt hWC_pos),
              Real.log_mul (ne_of_gt (div_pos (mul_pos hBv_pos (by linarith)) hfac_pos)) (ne_of_gt hWL_pos),
              Real.log_div (ne_of_gt (mul_pos hBv_pos (by linarith))) (ne_of_gt hfac_pos)]
        have hdefL : Real.log (1 + c * Y_pt (wCoeff q L) r v / (1 + c * (1 - Y_pt (wCoeff q L) r v))) ≤ g L :=
          hdeficit L
        rw [PlaneForest.size_appendNode, Nat.cast_add, Nat.cast_add, Nat.cast_one,
            sumLeftSib_appendNode, hlog_step]
        linarith only [hL, hC, hdefL]
  intro T
  have hWT := hW_bound T.mirror
  rw [PlaneForest.size_mirror, sumLeftSib_mirror] at hWT
  have hW_le_M : (W_enn q T.mirror v).toReal ≤ (M_enn (q * (1 - q)) v T.mirror).toReal :=
    ENNReal.toReal_mono (M_enn_ne_top hq0 hq1 hqv hrv T.mirror) (W_enn_le_M_enn q T.mirror v)
  have hWT_pos : 0 < (W_enn q T.mirror v).toReal :=
    lt_of_lt_of_le zero_lt_one (one_le_evalS_toReal (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv T.mirror))
  have hlog_le : Real.log (W_enn q T.mirror v).toReal ≤ Real.log (M_enn (q * (1 - q)) v T.mirror).toReal :=
    Real.log_le_log hWT_pos hW_le_M
  have hsum_split : sumRightSib (fun F => g F.mirror) T =
      (∑ i : Fin E, A_w i * Lambda (lam i) T) - ∑ F ∈ smallF, deltaF F * countRightSib F.mirror T := by
    have hrew : (fun F : PlaneForest => g F.mirror) =
        fun F => (∑ i : Fin E, A_w i * lam i ^ F.size) -
                 (∑ F₀ ∈ smallF, deltaF F₀ * (if F = F₀.mirror then 1 else 0)) := by
      funext F; dsimp only [g]; rw [PlaneForest.size_mirror]
      congr 1
      have hif : (if F.mirror ∈ smallF then deltaF F.mirror else 0) =
          ∑ F₀ ∈ smallF, if F₀ = F.mirror then deltaF F₀ else 0 := by
        rw [Finset.sum_ite_eq']
      rw [hif]
      apply Finset.sum_congr rfl; intro F₀ _
      by_cases heq : F₀ = F.mirror
      · subst heq; simp [PlaneForest.mirror_mirror]
      · have hne : F ≠ F₀.mirror := fun h => heq (by rw [h, PlaneForest.mirror_mirror])
        simp [heq, hne]
    rw [hrew, sumRightSib_sub, sumRightSib_finset_sum, sumRightSib_finset_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      rw [sumRightSib_const_mul]; rfl
    · apply Finset.sum_congr rfl; intro F₀ _
      rw [sumRightSib_const_mul]; rfl
  rw [hsum_split] at hWT
  linarith only [hWT, hlog_le]

end Av1324C30aLB

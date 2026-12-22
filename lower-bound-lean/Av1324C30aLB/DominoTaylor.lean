module

public import Av1324C30aLB.DominoSmall
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

namespace Av1324C30aLB


noncomputable def rRho : ℝ := (1 - qRho)⁻¹

lemma qRho_mul_one_sub' : qRho * (1 - qRho) = rhoDom := by
  have h := qOfW_mul_one_sub (w := 1 / 2) (by norm_num) (le_refl _)
  rwa [tOfW_half] at h

lemma qRho_lt_third : qRho < 1 / 3 := by
  have hq0 : 0 < qRho := qRho_pos
  have hq1 : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)
  have hmul : qRho * (1 - qRho) = 4 / 27 := qRho_mul_one_sub'
  by_contra hle; push Not at hle
  have hdiff : qRho * (1 - qRho) - (1 / 3 : ℝ) * (1 - 1 / 3) = (qRho - 1 / 3) * (2 / 3 - qRho) := by ring
  nlinarith only [hmul, hle, hq1, hdiff]

lemma rRho_bounds : 1 < rRho ∧ rRho < 3 / 2 ∧ qRho * rRho < 1 ∧ qRho * (3 / 2) < 1 := by
  have hq0 := qRho_pos
  have hq3 := qRho_lt_third
  have h1mq : 2 / 3 < 1 - qRho := by linarith
  have hr1 : 1 < rRho := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hr32 : rRho < 3 / 2 := by
    unfold rRho
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hqr : qRho * rRho < 1 := by
    have : (1 - qRho) * (qRho * rRho) = qRho := by
      unfold rRho; field_simp [show 1 - qRho ≠ 0 by linarith]
    nlinarith
  exact ⟨hr1, hr32, hqr, by linarith⟩

lemma qRho_bracket {q_lo q_hi : ℝ} (_h0 : 0 < q_lo) (hord : q_lo < q_hi) (hhi : q_hi < 1 / 2)
    (hlo_lt : q_lo * (1 - q_lo) < rhoDom) (hhi_gt : rhoDom < q_hi * (1 - q_hi)) :
    q_lo < qRho ∧ qRho < q_hi := by
  have hq0 := qRho_pos
  have hq1 : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)
  have hmul := qRho_mul_one_sub'
  have hmono : ∀ a b : ℝ, a ≤ b → b < 1 / 2 → a * (1 - a) ≤ b * (1 - b) := by
    intro a b hab hb
    have : b * (1 - b) - a * (1 - a) = (b - a) * (1 - a - b) := by ring
    nlinarith only [this, hab, hb]
  constructor
  · by_contra hle; push Not at hle
    have := hmono qRho q_lo hle (lt_trans hord hhi)
    linarith only [this, hmul, hlo_lt]
  · by_contra hle; push Not at hle
    have := hmono q_hi qRho hle hq1
    linarith only [this, hmul, hhi_gt]

lemma abs_power_series_coeff_eq {A : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsum : Summable (fun k : ℕ => |A k| * δ ^ k))
    (hzero : ∀ x : ℝ, 0 ≤ x → x < δ → (∑' k : ℕ, A k * x ^ k) = 0) :
    ∀ k : ℕ, A k = 0 := by
  let Ap : ℕ → ℝ := fun k => max (A k) 0
  let An : ℕ → ℝ := fun k => max (-A k) 0
  have hAp_nn : ∀ k, 0 ≤ Ap k := fun k => le_max_right _ _
  have hAn_nn : ∀ k, 0 ≤ An k := fun k => le_max_right _ _
  have hAp_le : ∀ k, Ap k ≤ |A k| := fun k => max_le (le_abs_self _) (abs_nonneg _)
  have hAn_le : ∀ k, An k ≤ |A k| := fun k => max_le (neg_le_abs _) (abs_nonneg _)
  have hsumAp : Summable (fun k => Ap k * δ ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hAp_nn k) (pow_nonneg (le_of_lt hδ) k))
      (fun k => mul_le_mul_of_nonneg_right (hAp_le k) (pow_nonneg (le_of_lt hδ) k)) hsum
  have hsumAn : Summable (fun k => An k * δ ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hAn_nn k) (pow_nonneg (le_of_lt hδ) k))
      (fun k => mul_le_mul_of_nonneg_right (hAn_le k) (pow_nonneg (le_of_lt hδ) k)) hsum
  have heq_pn : ∀ x : ℝ, 0 ≤ x → x < δ → (∑' k : ℕ, Ap k * x ^ k) = ∑' k : ℕ, An k * x ^ k := by
    intro x hx0 hxlt
    have hsp : Summable (fun k => Ap k * x ^ k) :=
      hsumAp.of_nonneg_of_le (fun k => mul_nonneg (hAp_nn k) (pow_nonneg hx0 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (hAp_nn k))
    have hsn : Summable (fun k => An k * x ^ k) :=
      hsumAn.of_nonneg_of_le (fun k => mul_nonneg (hAn_nn k) (pow_nonneg hx0 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (hAn_nn k))
    have hsub : (fun k => Ap k * x ^ k - An k * x ^ k) = fun k => A k * x ^ k := by
      funext k; dsimp only [Ap, An]
      rcases le_total (A k) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have h0 := hzero x hx0 hxlt
    rw [← hsub, hsp.tsum_sub hsn] at h0
    linarith only [h0]
  have heq := nonneg_power_series_coeff_eq hδ hAp_nn hAn_nn hsumAp hsumAn heq_pn
  intro k
  have hk := heq k
  dsimp only [Ap, An] at hk
  rcases le_total (A k) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)] at hk; linarith
  · rw [max_eq_left h, max_eq_right (by linarith)] at hk; linarith

lemma evalS_add_eq_tsum_taylorCoeff (a : ℕ → ENNReal) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    evalS a (r + x) = ∑' k : ℕ, taylorCoeff a r k * ENNReal.ofReal x ^ k := by
  unfold evalS taylorCoeff
  have hLHS : (∑' l : ℕ, a l * ENNReal.ofReal (r + x) ^ l) =
      ∑' l : ℕ, ∑' k : ℕ, a l * ENNReal.ofReal ((l.choose k : ℝ) * r ^ (l - k)) * ENNReal.ofReal x ^ k := by
    apply tsum_congr; intro l
    rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun k hk => by
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k)]; simp)]
    rw [← ENNReal.ofReal_pow (by linarith), add_comm r x, add_pow,
        ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hx k) (pow_nonneg hr _)) (Nat.cast_nonneg _)),
        Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [← ENNReal.ofReal_pow hx, mul_assoc (a l),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))]
    congr 2; ring
  rw [hLHS, tsum_comm]
  apply tsum_congr; intro k
  rw [ENNReal.tsum_mul_right]


noncomputable def invSrCoeff (k : ℕ) : ℝ := (-1 : ℝ) ^ k * (rRho - 1)⁻¹ ^ (k + 1)

noncomputable def bRhoCoeff (k : ℕ) : ℝ :=
  rhoDom * (rRho * invSrCoeff k + if 1 ≤ k then invSrCoeff (k - 1) else 0)

noncomputable def hRhoCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0
  else -rhoDom * (rRho ^ 2 * invSrCoeff k +
    (if 1 ≤ k then 2 * rRho * invSrCoeff (k - 1) else 0) +
    (if 2 ≤ k then invSrCoeff (k - 2) else 0))

noncomputable def pRhoCoeff (k : ℕ) : ℝ := hRhoCoeff k + rhoDom * (27 / 16 : ℝ) * bRhoCoeff k

def cauchyProd (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

private lemma summable_cauchyProd_abs {a b : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : Summable (fun k => |a k| * δ ^ k)) (hb : Summable (fun k => |b k| * δ ^ k)) :
    Summable (fun k => |cauchyProd a b k| * δ ^ k) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ δ →
      (∑' k : ℕ, cauchyProd a b k * x ^ k) = (∑' i : ℕ, a i * x ^ i) * (∑' j : ℕ, b j * x ^ j) := by
  let f : ℕ × ℕ → ℝ := fun p => (|a p.1| * δ ^ p.1) * (|b p.2| * δ ^ p.2)
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; positivity
  have hsum_sig : Summable (fun k : ℕ => ∑ i ∈ Finset.range (k + 1), |a i| * |b (k - i)| * δ ^ k) := by
    refine summable_of_sum_range_le (fun k => Finset.sum_nonneg fun i _ => by positivity)
      (c := (∑' i, |a i| * δ ^ i) * (∑' j, |b j| * δ ^ j)) (fun N => ?_)
    have hbij : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), |a i| * |b (k - i)| * δ ^ k =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), f p := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
        simp only [Prod.mk.injEq] at heq
        have hk : k1 = k2 := by omega
        subst hk
        exact Sigma.ext rfl (by simp [heq.1])
      · intro ⟨i, j⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
        exact ⟨⟨i + j, i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩
      · intro ⟨k, i⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        dsimp only [f]
        rw [show δ ^ k = δ ^ i * δ ^ (k - i) by rw [← pow_add, show i + (k - i) = k by omega]]; ring
    rw [hbij]
    calc ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), f p
      _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hf_nn p)
      _ = (∑ i ∈ Finset.range N, |a i| * δ ^ i) * (∑ j ∈ Finset.range N, |b j| * δ ^ j) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (∑' i, |a i| * δ ^ i) * (∑' j, |b j| * δ ^ j) :=
          mul_le_mul (ha.sum_le_tsum _ (fun i _ => by positivity)) (hb.sum_le_tsum _ (fun j _ => by positivity))
            (Finset.sum_nonneg fun j _ => by positivity) (tsum_nonneg fun i => by positivity)
  have hsum_cp : Summable (fun k => |cauchyProd a b k| * δ ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum_sig
    unfold cauchyProd
    calc |∑ i ∈ Finset.range (k + 1), a i * b (k - i)| * δ ^ k
      _ ≤ (∑ i ∈ Finset.range (k + 1), |a i * b (k - i)|) * δ ^ k :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hδ k)
      _ = ∑ i ∈ Finset.range (k + 1), |a i| * |b (k - i)| * δ ^ k := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [abs_mul]
  refine ⟨hsum_cp, fun x hx0 hxle => ?_⟩
  have hax : Summable (fun i => ‖a i * x ^ i‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) ha
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxle i) (abs_nonneg _)
  have hbx : Summable (fun j => ‖b j * x ^ j‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxle j) (abs_nonneg _)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hax hbx]
  apply tsum_congr; intro k
  unfold cauchyProd; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.mem_range] at hi
  rw [show x ^ k = x ^ i * x ^ (k - i) by rw [← pow_add, show i + (k - i) = k by omega]]; ring

private lemma invSr_series_eval {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < rRho - 1) :
    Summable (fun k : ℕ => |invSrCoeff k| * x ^ k) ∧
    (∑' k : ℕ, invSrCoeff k * x ^ k) = (rRho - 1 + x)⁻¹ := by
  have hsr : 0 < rRho - 1 := by have := rRho_bounds.1; linarith
  have hrat0 : 0 ≤ x / (rRho - 1) := div_nonneg hx0 (le_of_lt hsr)
  have hrat1 : x / (rRho - 1) < 1 := (div_lt_one hsr).mpr hxlt
  have hsum_abs : Summable (fun k : ℕ => |invSrCoeff k| * x ^ k) := by
    have hrew : (fun k : ℕ => |invSrCoeff k| * x ^ k) = fun k => (rRho - 1)⁻¹ * (x / (rRho - 1)) ^ k := by
      funext k; unfold invSrCoeff
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt hsr)) _),
          pow_succ', div_pow, div_eq_mul_inv]; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hrat0 hrat1).mul_left _
  refine ⟨hsum_abs, ?_⟩
  have hrew : (fun k : ℕ => invSrCoeff k * x ^ k) = fun k => (rRho - 1)⁻¹ * (-(x / (rRho - 1))) ^ k := by
    funext k; unfold invSrCoeff
    conv_rhs => rw [neg_eq_neg_one_mul, mul_pow, div_pow, div_eq_mul_inv]
    rw [pow_succ']; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_nonneg hrat0]; exact hrat1)]
  have h1 : (rRho - 1) * (1 - -(x / (rRho - 1))) = rRho - 1 + x := by
    field_simp [ne_of_gt hsr]; ring
  rw [← h1, mul_inv, mul_comm]

private lemma taylorCoeff_W_rho_ne_top (k : ℕ) :
    taylorCoeff (W_coeff 1 qRho) rRho k ≠ ⊤ := by
  have hr := rRho_bounds
  have hδ : 0 < 3 / 2 - rRho := by linarith [hr.2.1]
  have hfin : evalS (W_coeff 1 qRho) (3 / 2) ≠ ⊤ :=
    W_ser_ne_top (w := 1 / 2) (lam := 1) (v := 3 / 2) (by norm_num) (le_refl _) zero_le_one (le_refl _) (by norm_num) (le_refl _)
  rw [show (3 / 2 : ℝ) = rRho + (3 / 2 - rRho) by ring,
      evalS_add_eq_tsum_taylorCoeff _ (by linarith [hr.1]) (le_of_lt hδ)] at hfin
  intro htop
  have hle := le_tsum (fun m => taylorCoeff (W_coeff 1 qRho) rRho m * ENNReal.ofReal (3 / 2 - rRho) ^ m) k
  rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)))] at hle
  exact hfin (top_unique hle)

theorem W_rho_taylor_rec :
    let w : ℕ → ℝ := fun k => (taylorCoeff (W_coeff 1 qRho) rRho k).toReal
    w 0 = (27 / 16 : ℝ) / rRho ∧
    0 < 2 * rhoDom * w 0 - pRhoCoeff 0 ∧
    ∀ k : ℕ, 1 ≤ k →
      (2 * rhoDom * w 0 - pRhoCoeff 0) * w k =
        -hRhoCoeff k - rhoDom * (∑ i ∈ Finset.Ico 1 k, w i * w (k - i)) +
          ∑ i ∈ Finset.Icc 1 k, pRhoCoeff i * w (k - i) := by
  intro w
  have hr := rRho_bounds
  have hsr : 0 < rRho - 1 := by linarith [hr.1]
  have h32mr : 0 < 3 / 2 - rRho := by linarith [hr.2.1]
  set δ : ℝ := min ((rRho - 1) / 2) ((3 / 2 - rRho) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_sr : δ < rRho - 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_32 : δ < 3 / 2 - rRho := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => ENNReal.toReal_nonneg
  have hsum_w_all : Summable (fun k => w k * (3 / 2 - rRho) ^ k) := by
    have hfin : evalS (W_coeff 1 qRho) (3 / 2) ≠ ⊤ :=
      W_ser_ne_top (w := 1 / 2) (lam := 1) (v := 3 / 2) (by norm_num) (le_refl _) zero_le_one (le_refl _) (by norm_num) (le_refl _)
    refine summable_of_sum_range_le (fun k => mul_nonneg (hw_nn k) (pow_nonneg (le_of_lt h32mr) k))
      (c := (evalS (W_coeff 1 qRho) (3 / 2)).toReal) (fun N => ?_)
    have hle : ∑ k ∈ Finset.range N, taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k ≤
        evalS (W_coeff 1 qRho) (3 / 2) := by
      conv_rhs =>
        rw [show (3 / 2 : ℝ) = rRho + (3 / 2 - rRho) by ring,
            evalS_add_eq_tsum_taylorCoeff _ (r := rRho) (by linarith [hr.1]) (le_of_lt h32mr)]
      exact sum_le_tsum (Finset.range N)
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (taylorCoeff_W_rho_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
    have hpt : ∀ k ∈ Finset.range N, (taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k).toReal =
        w k * (3 / 2 - rRho) ^ k := fun k _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt h32mr)]
    rwa [Finset.sum_congr rfl hpt] at hto
  have hsum_w : Summable (fun k => |w k| * δ ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
      rw [abs_of_nonneg (hw_nn k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hδ) (le_of_lt hδ_32) k) (hw_nn k)) hsum_w_all
  have hW_eval : ∀ x : ℝ, 0 ≤ x → x ≤ δ → (∑' k : ℕ, w k * x ^ k) = W_re 1 (1 / 2) (rRho + x) := by
    intro x hx0 hxle
    have hsum_x : Summable (fun k => w k * x ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hw_nn k) (pow_nonneg hx0 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_trans hxle (le_of_lt hδ_32)) k) (hw_nn k)) hsum_w_all
    have h1 := evalS_add_eq_tsum_taylorCoeff (W_coeff 1 qRho) (r := rRho) (by linarith [hr.1]) hx0
    have hpt : ∀ k, taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal x ^ k = ENNReal.ofReal (w k * x ^ k) := fun k => by
      rw [ENNReal.ofReal_mul (hw_nn k), ENNReal.ofReal_toReal (taylorCoeff_W_rho_ne_top k), ENNReal.ofReal_pow hx0]
    simp_rw [hpt] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hw_nn k) (pow_nonneg hx0 k)) hsum_x] at h1
    unfold W_re W_ser
    unfold qRho at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg (hw_nn k) (pow_nonneg hx0 k))] at h2
    exact h2.symm
  have hinv_sum := (invSr_series_eval (le_of_lt hδ) hδ_sr).1
  have htr2 : rhoDom * rRho ^ 2 = rRho - 1 := by
    have h1 : (1 - qRho) * (rhoDom * rRho ^ 2) = qRho := by
      rw [← qRho_mul_one_sub']; unfold rRho
      field_simp [show 1 - qRho ≠ 0 by linarith [qRho_lt_third]]
    have h2 : (1 - qRho) * (rRho - 1) = qRho := by
      unfold rRho; field_simp [show 1 - qRho ≠ 0 by linarith [qRho_lt_third]]; ring
    exact mul_left_cancel₀ (show 1 - qRho ≠ 0 by linarith [qRho_lt_third]) (h1.trans h2.symm)
  have htr : rhoDom * rRho = qRho := by
    rw [← qRho_mul_one_sub']; unfold rRho
    field_simp [show 1 - qRho ≠ 0 by linarith [qRho_lt_third]]
  have hb_sum : Summable (fun k => |bRhoCoeff k| * δ ^ k) := by
    let p1 : ℕ → ℝ := fun k => if k = 0 then rhoDom * rRho else if k = 1 then rhoDom else 0
    have hp1 : Summable (fun k => |p1 k| * δ ^ k) :=
      summable_of_ne_finset_zero (s := {0, 1}) fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [p1, hk.1, hk.2]
    have hcp := (summable_cauchyProd_abs (le_of_lt hδ) hp1 hinv_sum).1
    refine hcp.congr fun k => ?_
    congr 1; congr 1
    unfold cauchyProd bRhoCoeff
    cases k with
    | zero => simp [p1]; ring
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hz : ∑ i ∈ Finset.range m, p1 (i + 1 + 1) * invSrCoeff (m + 1 - (i + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [p1]
      rw [hz, zero_add]; simp [p1]; ring
  have hh_sum : Summable (fun k => |hRhoCoeff k| * δ ^ k) := by
    let p2 : ℕ → ℝ := fun k =>
      if k = 0 then -rhoDom * rRho ^ 2 else if k = 1 then -2 * rhoDom * rRho else if k = 2 then -rhoDom else 0
    have hp2 : Summable (fun k => |p2 k| * δ ^ k) :=
      summable_of_ne_finset_zero (s := {0, 1, 2}) fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [p2, hk.1, hk.2.1, hk.2.2]
    have hcp := (summable_cauchyProd_abs (le_of_lt hδ) hp2 hinv_sum).1
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hcp
    cases k with
    | zero => simp [hRhoCoeff]
    | succ m =>
      apply le_of_eq; congr 1; congr 1
      unfold cauchyProd hRhoCoeff
      cases m with
      | zero =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp [p2]; ring
      | succ m2 =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hz : ∑ i ∈ Finset.range m2, p2 (i + 1 + 1 + 1) * invSrCoeff (m2 + 2 - (i + 1 + 1 + 1)) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [p2]
        rw [hz, zero_add]; simp [p2]; ring
  have hp_sum : Summable (fun k => |pRhoCoeff k| * δ ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hh_sum.add (hb_sum.mul_left (rhoDom * (27 / 16 : ℝ))))
    unfold pRhoCoeff
    have h1 := abs_add_le (hRhoCoeff k) (rhoDom * (27 / 16 : ℝ) * bRhoCoeff k)
    rw [abs_mul, abs_of_nonneg (by unfold rhoDom; norm_num : (0 : ℝ) ≤ rhoDom * (27 / 16))] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hδ) k)
    linarith
  have hb_eval : ∀ x : ℝ, 0 ≤ x → x ≤ δ → (∑' k : ℕ, bRhoCoeff k * x ^ k) = bFun rhoDom (rRho - 1 + x) := by
    intro x hx0 hxle
    let p1 : ℕ → ℝ := fun k => if k = 0 then rhoDom * rRho else if k = 1 then rhoDom else 0
    have hp1 : Summable (fun k => |p1 k| * δ ^ k) :=
      summable_of_ne_finset_zero (s := {0, 1}) fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [p1, hk.1, hk.2]
    have hcp := (summable_cauchyProd_abs (le_of_lt hδ) hp1 hinv_sum).2 x hx0 hxle
    have hrew : (fun k => bRhoCoeff k * x ^ k) = fun k => cauchyProd p1 invSrCoeff k * x ^ k := by
      funext k; congr 1; unfold cauchyProd bRhoCoeff
      cases k with
      | zero => simp [p1]; ring
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hz : ∑ i ∈ Finset.range m, p1 (i + 1 + 1) * invSrCoeff (m + 1 - (i + 1 + 1)) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [p1]
        rw [hz, zero_add]; simp [p1]; ring
    rw [hrew, hcp, (invSr_series_eval hx0 (lt_of_le_of_lt hxle hδ_sr)).2]
    rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by rw [Finset.mem_range] at hk; simp [p1, show k ≠ 0 by omega, show k ≠ 1 by omega])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, p1, ↓reduceIte,
      Nat.one_ne_zero, pow_zero, pow_one, mul_one]
    unfold bFun; rw [div_eq_mul_inv]; ring
  have hh_eval : ∀ x : ℝ, 0 ≤ x → x ≤ δ → (∑' k : ℕ, hRhoCoeff k * x ^ k) = hFun rhoDom (rRho - 1 + x) := by
    intro x hx0 hxle
    let p2 : ℕ → ℝ := fun k =>
      if k = 0 then -rhoDom * rRho ^ 2 else if k = 1 then -2 * rhoDom * rRho else if k = 2 then -rhoDom else 0
    have hp2 : Summable (fun k => |p2 k| * δ ^ k) :=
      summable_of_ne_finset_zero (s := {0, 1, 2}) fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [p2, hk.1, hk.2.1, hk.2.2]
    have hcp := (summable_cauchyProd_abs (le_of_lt hδ) hp2 hinv_sum).2 x hx0 hxle
    have hsum_h : Summable (fun k => hRhoCoeff k * x ^ k) :=
      (Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxle k) (abs_nonneg _)) hh_sum).of_abs
    have hsum_cp : Summable (fun k => cauchyProd p2 invSrCoeff k * x ^ k) :=
      (Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxle k) (abs_nonneg _))
        (summable_cauchyProd_abs (le_of_lt hδ) hp2 hinv_sum).1).of_abs
    have hdiff_k : ∀ k : ℕ, hRhoCoeff k * x ^ k = (if k = 0 then 1 else 0) + cauchyProd p2 invSrCoeff k * x ^ k := by
      intro k; cases k with
      | zero =>
        unfold hRhoCoeff cauchyProd invSrCoeff
        simp only [↓reduceIte, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero,
          one_mul, pow_one, mul_one, p2]
        have : -rhoDom * rRho ^ 2 * (rRho - 1)⁻¹ = -1 := by
          rw [show -rhoDom * rRho ^ 2 = -(rhoDom * rRho ^ 2) by ring, htr2, neg_mul, mul_inv_cancel₀ (ne_of_gt hsr)]
        linarith only [this]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
        congr 1; unfold cauchyProd hRhoCoeff
        cases m with
        | zero =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [p2]; ring
        | succ m2 =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
          have hz : ∑ i ∈ Finset.range m2, p2 (i + 1 + 1 + 1) * invSrCoeff (m2 + 2 - (i + 1 + 1 + 1)) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [p2]
          rw [hz, zero_add]; simp [p2]; ring
    have hsum_d0 : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
    have htsum_d0 : (∑' k : ℕ, if k = 0 then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single 0 (fun k hk => by simp [hk])]; simp
    have hrew : (fun k => hRhoCoeff k * x ^ k) = fun k => (if k = 0 then 1 else 0) + cauchyProd p2 invSrCoeff k * x ^ k :=
      funext hdiff_k
    rw [hrew, hsum_d0.tsum_add hsum_cp, htsum_d0, hcp, (invSr_series_eval hx0 (lt_of_le_of_lt hxle hδ_sr)).2]
    rw [tsum_eq_sum (s := Finset.range 3) (fun k hk => by
      rw [Finset.mem_range] at hk; simp [p2, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, p2, ↓reduceIte,
      Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, pow_zero, pow_one, mul_one]
    unfold hFun; rw [div_eq_mul_inv]; ring
  let C : ℕ → ℝ := fun k => rhoDom * cauchyProd w w k - cauchyProd pRhoCoeff w k + hRhoCoeff k
  have hsum_ww := summable_cauchyProd_abs (le_of_lt hδ) hsum_w hsum_w
  have hsum_pw := summable_cauchyProd_abs (le_of_lt hδ) hp_sum hsum_w
  have hsum_C : Summable (fun k => |C k| * δ ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (((hsum_ww.1.mul_left rhoDom).add hsum_pw.1).add hh_sum)
    dsimp only [C]
    have h1 : |rhoDom * cauchyProd w w k - cauchyProd pRhoCoeff w k + hRhoCoeff k| ≤
        rhoDom * |cauchyProd w w k| + |cauchyProd pRhoCoeff w k| + |hRhoCoeff k| := by
      have ha := abs_add_le (rhoDom * cauchyProd w w k - cauchyProd pRhoCoeff w k) (hRhoCoeff k)
      have hb := abs_sub (rhoDom * cauchyProd w w k) (cauchyProd pRhoCoeff w k)
      rw [abs_mul, abs_of_nonneg (by unfold rhoDom; norm_num : (0 : ℝ) ≤ rhoDom)] at hb
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hδ) k)
    linarith
  have hC_zero_eval : ∀ x : ℝ, 0 ≤ x → x < δ → (∑' k : ℕ, C k * x ^ k) = 0 := by
    intro x hx0 hxlt
    have hs1 : Summable (fun k => (rhoDom * cauchyProd w w k) * x ^ k) := by
      have h1 : Summable (fun k => |cauchyProd w w k * x ^ k|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (abs_nonneg _)) hsum_ww.1
      have := h1.of_abs.mul_left rhoDom
      exact this.congr fun k => by ring
    have hs2 : Summable (fun k => cauchyProd pRhoCoeff w k * x ^ k) :=
      (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (abs_nonneg _)) hsum_pw.1).of_abs
    have hs3 : Summable (fun k => hRhoCoeff k * x ^ k) :=
      (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (abs_nonneg _)) hh_sum).of_abs
    have hrew : (fun k => C k * x ^ k) = fun k =>
        ((rhoDom * cauchyProd w w k) * x ^ k - cauchyProd pRhoCoeff w k * x ^ k) + hRhoCoeff k * x ^ k := by
      funext k; dsimp only [C]; ring
    rw [hrew, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2]
    have h1eq : (∑' k, (rhoDom * cauchyProd w w k) * x ^ k) = rhoDom * W_re 1 (1 / 2) (rRho + x) ^ 2 := by
      have : (fun k => (rhoDom * cauchyProd w w k) * x ^ k) = fun k => rhoDom * (cauchyProd w w k * x ^ k) := by
        funext k; ring
      rw [this, tsum_mul_left, hsum_ww.2 x hx0 (le_of_lt hxlt), hW_eval x hx0 (le_of_lt hxlt), sq]
    have hp_val : (∑' k, pRhoCoeff k * x ^ k) =
        hFun rhoDom (rRho - 1 + x) + rhoDom * (27 / 16 : ℝ) * bFun rhoDom (rRho - 1 + x) := by
      have hsb : Summable (fun k => bRhoCoeff k * x ^ k) :=
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) (abs_nonneg _)) hb_sum).of_abs
      have hrewp : (fun k => pRhoCoeff k * x ^ k) = fun k => hRhoCoeff k * x ^ k + (rhoDom * (27 / 16 : ℝ)) * (bRhoCoeff k * x ^ k) := by
        funext k; unfold pRhoCoeff; ring
      rw [hrewp, hs3.tsum_add (hsb.mul_left _), tsum_mul_left, hh_eval x hx0 (le_of_lt hxlt), hb_eval x hx0 (le_of_lt hxlt)]
    rw [h1eq, hsum_pw.2 x hx0 (le_of_lt hxlt), hp_val, hW_eval x hx0 (le_of_lt hxlt), hh_eval x hx0 (le_of_lt hxlt)]
    have hfe := (lem_fe_lambda (w := 1 / 2) (lam := 1) (s := rRho - 1 + x) (by norm_num) (le_refl _)
      zero_le_one (le_refl _) (by linarith) (by linarith)).2.2
    have hD1 := (domino_exact_one (w := 1 / 2) (by norm_num) (le_refl _)).1
    have hD1_v : D_re 1 (1 / 2) = 27 / 16 := by rw [hD1]; norm_num
    rw [one_mul, tOfW_half, hD1_v, show 1 + (rRho - 1 + x) = rRho + x by ring] at hfe
    exact hfe
  have hC0 := abs_power_series_coeff_eq hδ hsum_C hC_zero_eval
  have hb0 : bRhoCoeff 0 = rRho⁻¹ := by
    unfold bRhoCoeff invSrCoeff
    simp only [Nat.zero_add, pow_zero, one_mul, pow_one, show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
    have h1 : (rRho - 1) * (rhoDom * (rRho * (rRho - 1)⁻¹)) = rhoDom * rRho := by
      field_simp [ne_of_gt hsr]
    have h2 : (rRho - 1) * rRho⁻¹ = rhoDom * rRho := by
      rw [← htr2]; field_simp [show rRho ≠ 0 by linarith [hr.1]]
    exact mul_left_cancel₀ (ne_of_gt hsr) (h1.trans h2.symm)
  have hp0 : pRhoCoeff 0 = rhoDom * (27 / 16 : ℝ) / rRho := by
    unfold pRhoCoeff hRhoCoeff; simp only [↓reduceIte, zero_add, hb0, div_eq_mul_inv]
  have hw0_eq : w 0 = (27 / 16 : ℝ) / rRho := by
    have hc0 := hC0 0
    dsimp only [C] at hc0
    unfold cauchyProd hRhoCoeff at hc0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte, add_zero] at hc0
    rw [hp0] at hc0
    have hw0_pos : 0 < w 0 := by
      have h1 := hW_eval 0 (le_refl _) (le_of_lt hδ)
      rw [add_zero, tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero]), pow_zero, mul_one] at h1
      have h2 := one_le_W_re (w := 1 / 2) (lam := 1) (v := rRho) (by norm_num) (le_refl _) zero_le_one (le_refl _)
        (by linarith [hr.1]) (by linarith [hr.2.1])
      linarith only [h1, h2]
    have hrho_ne : rhoDom ≠ 0 := by unfold rhoDom; norm_num
    have hfac : rhoDom * w 0 * (w 0 - (27 / 16 : ℝ) / rRho) = 0 := by rw [← hc0]; ring
    have := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hrho_ne (ne_of_gt hw0_pos))
    linarith only [this]
  have hden_pos : 0 < 2 * rhoDom * w 0 - pRhoCoeff 0 := by
    rw [hw0_eq, hp0]
    have hval : 2 * rhoDom * ((27 / 16 : ℝ) / rRho) - rhoDom * (27 / 16 : ℝ) / rRho = rhoDom * (27 / 16 : ℝ) / rRho := by ring
    rw [hval]; unfold rhoDom
    have : 0 < rRho := by linarith [hr.1]
    positivity
  refine ⟨hw0_eq, hden_pos, fun k hk => ?_⟩
  have hck := hC0 k
  dsimp only [C] at hck
  have hww_split : cauchyProd w w k = 2 * w 0 * w k + ∑ i ∈ Finset.Ico 1 k, w i * w (k - i) := by
    unfold cauchyProd
    rw [Finset.sum_range_succ]
    have hico : ∑ i ∈ Finset.range (k - 1), w (i + 1) * w (k - (i + 1)) = ∑ i ∈ Finset.Ico 1 k, w i * w (k - i) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hsub : k - 1 + 1 = k := by omega
    have hhead : ∑ i ∈ Finset.range k, w i * w (k - i) = w 0 * w k + ∑ i ∈ Finset.Ico 1 k, w i * w (k - i) := by
      conv_lhs => rw [← hsub, Finset.sum_range_succ']
      simp_rw [hsub]
      rw [Nat.sub_zero, hico]; ring
    rw [Nat.sub_self, hhead]; ring
  have hpw_split : cauchyProd pRhoCoeff w k = pRhoCoeff 0 * w k + ∑ i ∈ Finset.Icc 1 k, pRhoCoeff i * w (k - i) := by
    unfold cauchyProd
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hicc : ∑ i ∈ Finset.range k, pRhoCoeff (i + 1) * w (k - (i + 1)) = ∑ i ∈ Finset.Icc 1 k, pRhoCoeff i * w (k - i) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hicc]; ring
  rw [hww_split, hpw_split] at hck
  linarith only [hck]


noncomputable def evalDerivRe (a : ℕ → ENNReal) (v : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (a k).toReal * v ^ (k - 1)

def DerivSummable (a : ℕ → ENNReal) (v : ℝ) : Prop :=
  (∀ k, a k ≠ ⊤) ∧ evalS a v ≠ ⊤ ∧ Summable (fun k : ℕ => (k : ℝ) * (a k).toReal * v ^ (k - 1))

private lemma evalS_toReal_eq_tsum {a : ℕ → ENNReal} {v : ℝ} (hv0 : 0 ≤ v)
    (hfin : evalS a v ≠ ⊤) :
    Summable (fun k : ℕ => (a k).toReal * v ^ k) ∧
    (evalS a v).toReal = ∑' k : ℕ, (a k).toReal * v ^ k := by
  have hka : ∀ k : ℕ, v = 0 → k = 0 → a k ≠ ⊤ := fun k hv0' hk0 => by
    subst hk0; intro htop
    have hle := le_tsum (fun m => a m * ENNReal.ofReal v ^ m) 0
    rw [htop, pow_zero, mul_one] at hle; exact hfin (top_unique hle)
  have hterm_ne : ∀ k : ℕ, a k * ENNReal.ofReal v ^ k ≠ ⊤ := fun k htop =>
    hfin (top_unique (le_trans (le_of_eq htop.symm) (le_tsum (fun m => a m * ENNReal.ofReal v ^ m) k)))
  have hsum : Summable (fun k : ℕ => (a k).toReal * v ^ k) := by
    refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 k))
      (c := (evalS a v).toReal) (fun N => ?_)
    have hle : ∑ k ∈ Finset.range N, a k * ENNReal.ofReal v ^ k ≤ evalS a v := sum_le_tsum (Finset.range N)
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum (fun k _ => hterm_ne k)] at hto
    have hpt : ∀ k ∈ Finset.range N, (a k * ENNReal.ofReal v ^ k).toReal = (a k).toReal * v ^ k := fun k _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hv0]
    rwa [Finset.sum_congr rfl hpt] at hto
  refine ⟨hsum, ?_⟩
  have heq : evalS a v = ENNReal.ofReal (∑' k : ℕ, (a k).toReal * v ^ k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 k)) hsum]
    unfold evalS; apply tsum_congr; intro k
    by_cases hv : v = 0
    · subst hv; cases k with
      | zero =>
        rw [pow_zero, mul_one, pow_zero, mul_one, ENNReal.ofReal_toReal (hka 0 rfl rfl)]
      | succ m => simp
    · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
      have hak : a k ≠ ⊤ := fun htop => hterm_ne k (by rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hvpos)))])
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hak, ENNReal.ofReal_pow hv0]
  rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 k))]

lemma tendsto_left_slope_of_derivSummable {a : ℕ → ENNReal} {v : ℝ} (hv0 : 0 < v)
    (hd : DerivSummable a v) :
    Filter.Tendsto (fun x => ((evalS a v).toReal - (evalS a x).toReal) / (v - x))
      (nhdsWithin v (Set.Iio v)) (nhds (evalDerivRe a v)) := by
  have hsum_v := evalS_toReal_eq_tsum (le_of_lt hv0) hd.2.1
  let Q : ℕ → ℝ → ℝ := fun k x => (a k).toReal * ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j)
  have hQ_eq : ∀ x : ℝ, 0 < x → x < v →
      ((evalS a v).toReal - (evalS a x).toReal) / (v - x) = ∑' k : ℕ, Q k x := by
    intro x hx0 hxv
    have hfin_x : evalS a x ≠ ⊤ := ne_top_of_le_ne_top hd.2.1 (evalS_mono (le_of_lt hx0) (le_of_lt hxv))
    have hsum_x := evalS_toReal_eq_tsum (le_of_lt hx0) hfin_x
    rw [hsum_v.2, hsum_x.2, ← hsum_v.1.tsum_sub hsum_x.1, ← tsum_div_const]
    apply tsum_congr; intro k
    have hdiff : v ^ k - x ^ k = (v - x) * ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j) := by
      rw [← geom_sum₂_mul v x k, mul_comm]
    have hne : v - x ≠ 0 := by linarith
    dsimp only [Q]
    rw [← mul_sub, hdiff]; field_simp [hne]
  have hQ_tend : Filter.Tendsto (fun x => ∑' k : ℕ, Q k x) (nhdsWithin v (Set.Iio v)) (nhds (evalDerivRe a v)) := by
    unfold evalDerivRe
    refine tendsto_tsum_of_dominated_convergence hd.2.2 (fun k => ?_) ?_
    · have hc : ContinuousAt (Q k) v := by
        dsimp only [Q]
        exact continuousAt_const.mul (continuousAt_finset_sum' _ fun j _ => continuousAt_const.mul (continuousAt_id.pow _))
      have ht : Filter.Tendsto (Q k) (nhdsWithin v (Set.Iio v)) (nhds (Q k v)) := hc.continuousWithinAt
      have hval : Q k v = (k : ℝ) * (a k).toReal * v ^ (k - 1) := by
        dsimp only [Q]
        have hpt : ∀ j ∈ Finset.range k, v ^ j * v ^ (k - 1 - j) = v ^ (k - 1) := fun j hj => by
          rw [Finset.mem_range] at hj; rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rwa [hval] at ht
    · filter_upwards [Ioo_mem_nhdsLT hv0] with x hx k
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        dsimp only [Q]; exact mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (le_of_lt hv0) _) (pow_nonneg (le_of_lt hx.1) _)))]
      dsimp only [Q]
      have hsum_le : ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j) ≤ (k : ℝ) * v ^ (k - 1) := by
        calc ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j)
          _ ≤ ∑ j ∈ Finset.range k, v ^ (k - 1) := Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_range] at hj
              calc v ^ j * x ^ (k - 1 - j) ≤ v ^ j * v ^ (k - 1 - j) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) _) (pow_nonneg (le_of_lt hv0) _)
                _ = v ^ (k - 1) := by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
          _ = (k : ℝ) * v ^ (k - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum_le (ENNReal.toReal_nonneg (a := a k))
      linarith
  refine hQ_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hv0] with x hx
  exact (hQ_eq x hx.1 hx.2).symm

lemma derivSummable_of_tendsto_left_slope {a : ℕ → ENNReal} {v L : ℝ} (hv0 : 0 < v)
    (hfin : evalS a v ≠ ⊤)
    (htend : Filter.Tendsto (fun x => ((evalS a v).toReal - (evalS a x).toReal) / (v - x))
      (nhdsWithin v (Set.Iio v)) (nhds L)) :
    DerivSummable a v ∧ evalDerivRe a v = L := by
  have hak : ∀ k : ℕ, a k ≠ ⊤ := fun k htop => by
    have hle := le_tsum (fun m => a m * ENNReal.ofReal v ^ m) k
    rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hv0)))] at hle
    exact hfin (top_unique hle)
  have hsum_v := evalS_toReal_eq_tsum (le_of_lt hv0) hfin
  have hpart_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * v ^ (k - 1) ≤ L := by
    intro N
    have hlow_t : Filter.Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * x ^ (k - 1))
        (nhdsWithin v (Set.Iio v)) (nhds (∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * v ^ (k - 1))) := by
      have hc : ContinuousAt (fun x : ℝ => ∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * x ^ (k - 1)) v :=
        continuousAt_finset_sum' _ fun k _ => continuousAt_const.mul (continuousAt_id.pow _)
      exact hc.continuousWithinAt
    have hle_ev : (fun x : ℝ => ∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * x ^ (k - 1)) ≤ᶠ[nhdsWithin v (Set.Iio v)]
        fun x => ((evalS a v).toReal - (evalS a x).toReal) / (v - x) := by
      filter_upwards [Ioo_mem_nhdsLT hv0] with x hx
      have hfin_x : evalS a x ≠ ⊤ := ne_top_of_le_ne_top hfin (evalS_mono (le_of_lt hx.1) (le_of_lt hx.2))
      have hsum_x := evalS_toReal_eq_tsum (le_of_lt hx.1) hfin_x
      have hterm_nn : ∀ k : ℕ, 0 ≤ (a k).toReal * (v ^ k - x ^ k) / (v - x) := fun k =>
        div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) k)))
          (by linarith [hx.2])
      have hsum_q : Summable (fun k => (a k).toReal * (v ^ k - x ^ k) / (v - x)) := by
        have hrew : (fun k => (a k).toReal * (v ^ k - x ^ k) / (v - x)) =
            fun k => ((a k).toReal * v ^ k - (a k).toReal * x ^ k) / (v - x) := by funext k; ring
        rw [hrew]; exact (hsum_v.1.sub hsum_x.1).div_const (v - x)
      have htsum_q : ((evalS a v).toReal - (evalS a x).toReal) / (v - x) =
          ∑' k : ℕ, (a k).toReal * (v ^ k - x ^ k) / (v - x) := by
        rw [hsum_v.2, hsum_x.2, ← hsum_v.1.tsum_sub hsum_x.1, ← tsum_div_const]
        apply tsum_congr; intro k; ring
      rw [htsum_q]
      calc ∑ k ∈ Finset.range N, (k : ℝ) * (a k).toReal * x ^ (k - 1)
        _ ≤ ∑ k ∈ Finset.range N, (a k).toReal * (v ^ k - x ^ k) / (v - x) := Finset.sum_le_sum fun k _ => by
            have hdiff : v ^ k - x ^ k = (v - x) * ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j) := by
              rw [← geom_sum₂_mul v x k, mul_comm]
            rw [hdiff, mul_div_assoc, mul_div_cancel_left₀ _ (show v - x ≠ 0 by linarith [hx.2])]
            have hge : (k : ℝ) * x ^ (k - 1) ≤ ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j) := by
              calc (k : ℝ) * x ^ (k - 1) = ∑ j ∈ Finset.range k, x ^ (k - 1) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ∑ j ∈ Finset.range k, v ^ j * x ^ (k - 1 - j) := Finset.sum_le_sum fun j hj => by
                    rw [Finset.mem_range] at hj
                    calc x ^ (k - 1) = x ^ j * x ^ (k - 1 - j) := by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
                      _ ≤ v ^ j * x ^ (k - 1 - j) :=
                        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) j) (pow_nonneg (le_of_lt hx.1) _)
            have := mul_le_mul_of_nonneg_left hge (ENNReal.toReal_nonneg (a := a k)); linarith
        _ ≤ ∑' k : ℕ, (a k).toReal * (v ^ k - x ^ k) / (v - x) := hsum_q.sum_le_tsum _ (fun k _ => hterm_nn k)
    have : (nhdsWithin v (Set.Iio v)).NeBot := nhdsWithin_Iio_neBot (le_refl v)
    exact le_of_tendsto_of_tendsto hlow_t htend hle_ev
  have hsum_d : Summable (fun k : ℕ => (k : ℝ) * (a k).toReal * v ^ (k - 1)) :=
    summable_of_sum_range_le (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg) (pow_nonneg (le_of_lt hv0) _)) hpart_le
  have hd : DerivSummable a v := ⟨hak, hfin, hsum_d⟩
  have ht2 := tendsto_left_slope_of_derivSummable hv0 hd
  have : (nhdsWithin v (Set.Iio v)).NeBot := nhdsWithin_Iio_neBot (le_refl v)
  exact ⟨hd, tendsto_nhds_unique ht2 htend⟩

lemma derivSummable_wCoeff_nil :
    DerivSummable (wCoeff qRho []) (3 / 2) ∧
    (evalS (wCoeff qRho []) (3 / 2)).toReal = 1 ∧
    evalDerivRe (wCoeff qRho []) (3 / 2) = 0 ∧
    (taylorCoeff (wCoeff qRho []) rRho 0).toReal = 1 ∧
    ∀ d : ℕ, 1 ≤ d → (taylorCoeff (wCoeff qRho []) rRho d).toReal = 0 := by
  have hw0 : wCoeff qRho [] 0 = 1 := by
    have h1 := W_enn_nil qRho (0 : ℝ)
    unfold W_enn evalS at h1
    rw [tsum_eq_single 0 (fun k hk => by rw [ENNReal.ofReal_zero, zero_pow hk, mul_zero])] at h1
    simpa using h1
  have hwk : ∀ k : ℕ, k ≠ 0 → wCoeff qRho [] k = 0 := by
    intro k hk
    have h1 : wCoeff qRho [] 0 + wCoeff qRho [] k ≤ evalS (wCoeff qRho []) 1 := by
      have hsub : ({0, k} : Finset ℕ).sum (fun m => wCoeff qRho [] m * ENNReal.ofReal 1 ^ m) ≤
          evalS (wCoeff qRho []) 1 := sum_le_tsum ({0, k} : Finset ℕ)
      rw [Finset.sum_pair hk.symm] at hsub
      simpa using hsub
    rw [hw0, show evalS (wCoeff qRho []) 1 = 1 from W_enn_nil qRho 1] at h1
    by_contra hne
    exact not_lt_of_ge h1 (ENNReal.lt_add_right ENNReal.one_ne_top hne)
  have hev : evalS (wCoeff qRho []) (3 / 2) = 1 := W_enn_nil qRho (3 / 2)
  have hsum : Summable (fun k : ℕ => (k : ℝ) * (wCoeff qRho [] k).toReal * (3 / 2 : ℝ) ^ (k - 1)) := by
    have hzero : (fun k : ℕ => (k : ℝ) * (wCoeff qRho [] k).toReal * (3 / 2 : ℝ) ^ (k - 1)) = fun _ => 0 := by
      funext k; cases k with
      | zero => simp
      | succ m => rw [hwk (m + 1) (Nat.succ_ne_zero m)]; simp
    rw [hzero]; exact summable_zero
  have hne_top : ∀ k : ℕ, wCoeff qRho [] k ≠ ⊤ := fun k => by
    by_cases hk : k = 0
    · subst hk; rw [hw0]; exact ENNReal.one_ne_top
    · rw [hwk k hk]; exact ENNReal.zero_ne_top
  refine ⟨⟨hne_top, by rw [hev]; exact ENNReal.one_ne_top, hsum⟩,
    by rw [hev]; simp, ?_, ?_, ?_⟩
  · unfold evalDerivRe
    have hzero : (fun k : ℕ => (k : ℝ) * (wCoeff qRho [] k).toReal * (3 / 2 : ℝ) ^ (k - 1)) = fun _ => 0 := by
      funext k; cases k with | zero => simp | succ m => rw [hwk (m + 1) (Nat.succ_ne_zero m)]; simp
    rw [hzero, tsum_zero]
  · rw [taylorCoeff_zero _ (by linarith [rRho_bounds.1])]
    change (W_enn qRho [] rRho).toReal = 1
    rw [W_enn_nil]; simp
  · intro d hd; unfold taylorCoeff
    rw [tsum_eq_single 0 (fun k hk => by rw [hwk k hk, zero_mul]), Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
    simp

theorem derivSummable_W_rho :
    DerivSummable (W_coeff 1 qRho) (3 / 2) ∧
    (evalS (W_coeff 1 qRho) (3 / 2)).toReal = 3 / 2 ∧
    evalDerivRe (W_coeff 1 qRho) (3 / 2) = 1 := by
  have hW_fin : evalS (W_coeff 1 qRho) (3 / 2) ≠ ⊤ :=
    W_ser_ne_top (w := 1 / 2) (lam := 1) (v := 3 / 2) (by norm_num) (le_refl _) zero_le_one (le_refl _) (by norm_num) (le_refl _)
  have hW_32 : (evalS (W_coeff 1 qRho) (3 / 2)).toReal = 3 / 2 := by
    have h := (domino_exact_one (w := 1 / 2) (by norm_num) (le_refl _)).2.1
    unfold W_re W_ser at h; norm_num at h; exact h
  have hslope_t : Filter.Tendsto (fun x => ((evalS (W_coeff 1 qRho) (3 / 2)).toReal - (evalS (W_coeff 1 qRho) x).toReal) / (3 / 2 - x))
      (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds 1) := by
    have hbound : ∀ x : ℝ, 5 / 4 < x → x < 3 / 2 →
        |((evalS (W_coeff 1 qRho) (3 / 2)).toReal - (evalS (W_coeff 1 qRho) x).toReal) / (3 / 2 - x) - 1| ≤
          Real.sqrt (3 / 2 - x) * 3 := by
      intro x hx1 hx2
      set s : ℝ := x - 1
      have hs0 : 0 < s := by dsimp only [s]; linarith
      have hs12 : s < 1 / 2 := by dsimp only [s]; linarith
      have h1ps : 1 + s = x := by dsimp only [s]; ring
      have hfe := (lem_fe_lambda (w := 1 / 2) (lam := 1) (s := s) (by norm_num) (le_refl _)
        zero_le_one (le_refl _) hs0 (le_of_lt hs12)).2.2
      have hD1 := (domino_exact_one (w := 1 / 2) (by norm_num) (le_refl _)).1
      have hD1_v : D_re 1 (1 / 2) = 27 / 16 := by rw [hD1]; norm_num
      rw [one_mul, tOfW_half, hD1_v, h1ps] at hfe
      set Wx : ℝ := (evalS (W_coeff 1 qRho) x).toReal
      change rhoDom * Wx ^ 2 - (hFun rhoDom s + rhoDom * (27 / 16) * bFun rhoDom s) * Wx + hFun rhoDom s = 0 at hfe
      set u : ℝ := Wx - x
      have hu_eq : 4 * s * u ^ 2 + 3 * (1 - 2 * s) ^ 2 * u = (1 - 2 * s) ^ 3 := by
        have hmul := congrArg (fun y => 27 * s * y) hfe
        have h1 : 27 * s * (rhoDom * Wx ^ 2 - (hFun rhoDom s + rhoDom * (27 / 16) * bFun rhoDom s) * Wx + hFun rhoDom s) =
            4 * s * (Wx - (1 + s)) ^ 2 + 3 * (1 - 2 * s) ^ 2 * (Wx - (1 + s)) - (1 - 2 * s) ^ 3 := by
          unfold rhoDom hFun bFun; field_simp [ne_of_gt hs0]; ring
        rw [h1, h1ps] at hmul; dsimp only [u]; linarith only [hmul]
      have hu_pos : 0 ≤ u := by
        have hW_ge_s : (1 + s : ℝ) ≤ Wx := by
          have h1 := (domino_exact_one (w := s) hs0 (le_of_lt hs12)).2.1
          rw [← h1]
          have hle_enn : W_ser 1 (qOfW s) x ≤ W_ser 1 qRho x := by
            rw [W_ser_eq_tsum, W_ser_eq_tsum]
            refine tsum_le_tsum fun T => ?_
            have ht_le : qOfW s * (1 - qOfW s) ≤ qRho * (1 - qRho) := by
              rw [qOfW_mul_one_sub (le_of_lt hs0) (le_of_lt hs12), qRho_mul_one_sub']
              exact tOfW_le_rho (le_of_lt hs0) (le_of_lt hs12)
            have hw_le : W_enn (qOfW s) T x ≤ W_enn qRho T x := by
              unfold W_enn evalS wCoeff
              refine tsum_le_tsum fun l => ?_
              gcongr
            gcongr
          have hto := ENNReal.toReal_mono (ne_top_of_le_ne_top hW_fin (evalS_mono (by linarith) (le_of_lt hx2))) hle_enn
          unfold W_re; rw [h1ps]; exact hto
        dsimp only [u]; linarith only [hW_ge_s, h1ps]
      have hu_sq_le : u ^ 2 ≤ (1 - 2 * s) ^ 3 / (4 * s) := by
        have h3_nn : 0 ≤ 3 * (1 - 2 * s) ^ 2 * u := by positivity
        rw [le_div_iff₀ (by positivity : 0 < 4 * s)]; linarith only [hu_eq, h3_nn]
      have hdiff_eq : (3 / 2 - Wx) / (3 / 2 - x) - 1 = -u / (3 / 2 - x) := by
        rw [sub_eq_iff_eq_add, ← div_self (show (3 / 2 : ℝ) - x ≠ 0 by linarith), ← add_div]
        congr 1; dsimp only [u]; ring
      have h32 : 0 < 3 / 2 - x := by linarith
      rw [hW_32, hdiff_eq, abs_div, abs_neg, abs_of_nonneg hu_pos, abs_of_pos h32]
      have h1m2s : 1 - 2 * s = 2 * (3 / 2 - x) := by dsimp only [s]; ring
      have hsq_bd : (u / (3 / 2 - x)) ^ 2 ≤ (Real.sqrt (3 / 2 - x) * 3) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt h32)]
        have h4s_ge : (1 : ℝ) < 4 * s := by dsimp only [s]; linarith
        have h1 : u ^ 2 ≤ 8 * (3 / 2 - x) ^ 3 / (4 * s) := by
          rw [h1m2s] at hu_sq_le; have : (2 * (3 / 2 - x)) ^ 3 = 8 * (3 / 2 - x) ^ 3 := by ring
          rwa [this] at hu_sq_le
        have h2 : 8 * (3 / 2 - x) ^ 3 / (4 * s) ≤ 8 * (3 / 2 - x) ^ 3 :=
          div_le_self (by positivity) (le_of_lt h4s_ge)
        have h3 : u ^ 2 ≤ 8 * (3 / 2 - x) ^ 3 := le_trans h1 h2
        rw [div_le_iff₀ (by positivity : 0 < (3 / 2 - x) ^ 2)]
        nlinarith only [h3, h32]
      have hlhs_nn : 0 ≤ u / (3 / 2 - x) := div_nonneg hu_pos (le_of_lt h32)
      have hrhs_nn : 0 ≤ Real.sqrt (3 / 2 - x) * 3 := by positivity
      nlinarith only [hsq_bd, hlhs_nn, hrhs_nn]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0_t : Filter.Tendsto (fun x : ℝ => Real.sqrt (3 / 2 - x) * 3) (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => Real.sqrt (3 / 2 - x) * 3) (3 / 2) :=
        ((continuousAt_const.sub continuousAt_id).sqrt).mul continuousAt_const
      have ht : Filter.Tendsto (fun x : ℝ => Real.sqrt (3 / 2 - x) * 3) (nhdsWithin (3 / 2) (Set.Iio (3 / 2)))
          (nhds (Real.sqrt (3 / 2 - 3 / 2) * 3)) := hc.continuousWithinAt
      rwa [show Real.sqrt (3 / 2 - 3 / 2 : ℝ) * 3 = 0 by simp] at ht
    filter_upwards [Ioo_mem_nhdsLT (show (5 / 4 : ℝ) < 3 / 2 by norm_num),
        h0_t.eventually (Iio_mem_nhds hε)] with x hx hlt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbound x hx.1 hx.2) hlt
  have hres := derivSummable_of_tendsto_left_slope (by norm_num) hW_fin hslope_t
  exact ⟨hres.1, hW_32, hres.2⟩

theorem derivSummable_OF_nil :
    DerivSummable (OF_coeff qRho []) (3 / 2) ∧
    (evalS (OF_coeff qRho []) (3 / 2)).toReal = 1 / 2 ∧
    evalDerivRe (OF_coeff qRho []) (3 / 2) = 1 ∧
    (taylorCoeff (OF_coeff qRho []) rRho 0).toReal = (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal - 1 ∧
    ∀ d : ℕ, 1 ≤ d → taylorCoeff (OF_coeff qRho []) rRho d = taylorCoeff (W_coeff 1 qRho) rRho d := by
  have hW := derivSummable_W_rho
  have hOF_fin : evalS (OF_coeff qRho []) (3 / 2) ≠ ⊤ := OF_coeff_evalS_ne_top (w := 1 / 2) (by norm_num) (le_refl _) []
  have hOF_32 : (evalS (OF_coeff qRho []) (3 / 2)).toReal = 1 / 2 := by
    have h1 := OF_coeff_nil_evalS qRho (3 / 2)
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add ENNReal.one_ne_top hOF_fin, ENNReal.toReal_one] at hto
    have hW32 : (W_ser 1 qRho (3 / 2)).toReal = 3 / 2 := hW.2.1
    linarith only [hto, hW32]
  have hrel_x : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 2 →
      (evalS (OF_coeff qRho []) x).toReal = (evalS (W_coeff 1 qRho) x).toReal - 1 := by
    intro x hx0 hx32
    have hfx : evalS (OF_coeff qRho []) x ≠ ⊤ := ne_top_of_le_ne_top hOF_fin (evalS_mono hx0 hx32)
    have h1 := OF_coeff_nil_evalS qRho x
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add ENNReal.one_ne_top hfx, ENNReal.toReal_one] at hto
    change 1 + (evalS (OF_coeff qRho []) x).toReal = (evalS (W_coeff 1 qRho) x).toReal at hto
    linarith only [hto]
  have hslope : Filter.Tendsto (fun x => ((evalS (OF_coeff qRho []) (3 / 2)).toReal - (evalS (OF_coeff qRho []) x).toReal) / (3 / 2 - x))
      (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds 1) := by
    have htW := tendsto_left_slope_of_derivSummable (by norm_num) hW.1
    rw [hW.2.2] at htW
    refine htW.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 3 / 2 by norm_num)] with x hx
    rw [hrel_x x (le_of_lt hx.1) (le_of_lt hx.2), hOF_32, hW.2.1]; ring
  have hds := derivSummable_of_tendsto_left_slope (by norm_num) hOF_fin hslope
  have ht0 : (taylorCoeff (OF_coeff qRho []) rRho 0).toReal = (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal - 1 := by
    rw [taylorCoeff_zero _ (by linarith [rRho_bounds.1]), taylorCoeff_zero _ (by linarith [rRho_bounds.1])]
    exact hrel_x rRho (by linarith [rRho_bounds.1]) (le_of_lt rRho_bounds.2.1)
  have htd : ∀ d : ℕ, 1 ≤ d → taylorCoeff (OF_coeff qRho []) rRho d = taylorCoeff (W_coeff 1 qRho) rRho d := by
    intro d hd
    have hδ : 0 < 3 / 2 - rRho := by linarith [rRho_bounds.2.1]
    have hof_k_ne : ∀ k, taylorCoeff (OF_coeff qRho []) rRho k ≠ ⊤ := fun k htop => by
      have h1 := evalS_add_eq_tsum_taylorCoeff (OF_coeff qRho []) (r := rRho) (by linarith [rRho_bounds.1]) (le_of_lt hδ)
      rw [show rRho + (3 / 2 - rRho) = 3 / 2 by ring] at h1
      have hle := le_tsum (fun m => taylorCoeff (OF_coeff qRho []) rRho m * ENNReal.ofReal (3 / 2 - rRho) ^ m) k
      rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)))] at hle
      exact hOF_fin (top_unique (le_trans hle (le_of_eq h1.symm)))
    let A : ℕ → ℝ := fun k => (if k = 0 then (1 : ℝ) else 0) + (taylorCoeff (OF_coeff qRho []) rRho k).toReal
    let B : ℕ → ℝ := fun k => (taylorCoeff (W_coeff 1 qRho) rRho k).toReal
    have hA_nn : ∀ k, 0 ≤ A k := fun k => by dsimp only [A]; split_ifs <;> positivity
    have hB_nn : ∀ k, 0 ≤ B k := fun k => ENNReal.toReal_nonneg
    have hsum_of : Summable (fun k => (taylorCoeff (OF_coeff qRho []) rRho k).toReal * (3 / 2 - rRho) ^ k) := by
      refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hδ) k))
        (c := (evalS (OF_coeff qRho []) (3 / 2)).toReal) (fun N => ?_)
      have hle : ∑ k ∈ Finset.range N, taylorCoeff (OF_coeff qRho []) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k ≤
          evalS (OF_coeff qRho []) (3 / 2) := by
        conv_rhs =>
          rw [show (3 / 2 : ℝ) = rRho + (3 / 2 - rRho) by ring,
              evalS_add_eq_tsum_taylorCoeff _ (r := rRho) (by linarith [rRho_bounds.1]) (le_of_lt hδ)]
        exact sum_le_tsum (Finset.range N)
      have hto := ENNReal.toReal_mono hOF_fin hle
      rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (hof_k_ne k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
      have hpt : ∀ k ∈ Finset.range N, (taylorCoeff (OF_coeff qRho []) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k).toReal =
          (taylorCoeff (OF_coeff qRho []) rRho k).toReal * (3 / 2 - rRho) ^ k := fun k _ => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hδ)]
      rwa [Finset.sum_congr rfl hpt] at hto
    have hsum_A : Summable (fun k => A k * (3 / 2 - rRho) ^ k) := by
      have h1 : Summable (fun k => (if k = 0 then (1 : ℝ) else 0) * (3 / 2 - rRho) ^ k) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
      have hrew : (fun k => A k * (3 / 2 - rRho) ^ k) =
          fun k => (if k = 0 then (1 : ℝ) else 0) * (3 / 2 - rRho) ^ k + (taylorCoeff (OF_coeff qRho []) rRho k).toReal * (3 / 2 - rRho) ^ k := by
        funext k; dsimp only [A]; ring
      rw [hrew]; exact h1.add hsum_of
    have hsum_B : Summable (fun k => B k * (3 / 2 - rRho) ^ k) := by
      refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hδ) k))
        (c := (evalS (W_coeff 1 qRho) (3 / 2)).toReal) (fun N => ?_)
      have hle : ∑ k ∈ Finset.range N, taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k ≤
          evalS (W_coeff 1 qRho) (3 / 2) := by
        conv_rhs =>
          rw [show (3 / 2 : ℝ) = rRho + (3 / 2 - rRho) by ring,
              evalS_add_eq_tsum_taylorCoeff _ (r := rRho) (by linarith [rRho_bounds.1]) (le_of_lt hδ)]
        exact sum_le_tsum (Finset.range N)
      have hto := ENNReal.toReal_mono hW.1.2.1 hle
      rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (taylorCoeff_W_rho_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
      have hpt : ∀ k ∈ Finset.range N, (taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal (3 / 2 - rRho) ^ k).toReal =
          B k * (3 / 2 - rRho) ^ k := fun k _ => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hδ)]
      rwa [Finset.sum_congr rfl hpt] at hto
    have hEq_AB : ∀ x : ℝ, 0 ≤ x → x < 3 / 2 - rRho → (∑' k, A k * x ^ k) = ∑' k, B k * x ^ k := by
      intro x hx0 hxlt
      have hs_of : Summable (fun k => (taylorCoeff (OF_coeff qRho []) rRho k).toReal * x ^ k) :=
        hsum_of.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))
          (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) ENNReal.toReal_nonneg)
      have hs_B : Summable (fun k => B k * x ^ k) :=
        hsum_B.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))
          (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) ENNReal.toReal_nonneg)
      have hs_d0 : Summable (fun k => (if k = 0 then (1 : ℝ) else 0) * x ^ k) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
      have hrew : (fun k => A k * x ^ k) = fun k => (if k = 0 then (1 : ℝ) else 0) * x ^ k + (taylorCoeff (OF_coeff qRho []) rRho k).toReal * x ^ k := by
        funext k; dsimp only [A]; ring
      rw [hrew, hs_d0.tsum_add hs_of, tsum_eq_single 0 (fun k hk => by simp [hk])]
      simp only [↓reduceIte, pow_zero, mul_one]
      have h1 : (∑' k, (taylorCoeff (OF_coeff qRho []) rRho k).toReal * x ^ k) = (evalS (OF_coeff qRho []) (rRho + x)).toReal := by
        have he := evalS_add_eq_tsum_taylorCoeff (OF_coeff qRho []) (r := rRho) (by linarith [rRho_bounds.1]) hx0
        have hpt : ∀ k, taylorCoeff (OF_coeff qRho []) rRho k * ENNReal.ofReal x ^ k =
            ENNReal.ofReal ((taylorCoeff (OF_coeff qRho []) rRho k).toReal * x ^ k) := fun k => by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hof_k_ne k), ENNReal.ofReal_pow hx0]
        simp_rw [hpt] at he
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)) hs_of] at he
        have := congrArg ENNReal.toReal he
        rw [ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))] at this
        exact this.symm
      have h2 : (∑' k, B k * x ^ k) = (evalS (W_coeff 1 qRho) (rRho + x)).toReal := by
        have he := evalS_add_eq_tsum_taylorCoeff (W_coeff 1 qRho) (r := rRho) (by linarith [rRho_bounds.1]) hx0
        have hpt : ∀ k, taylorCoeff (W_coeff 1 qRho) rRho k * ENNReal.ofReal x ^ k =
            ENNReal.ofReal (B k * x ^ k) := fun k => by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (taylorCoeff_W_rho_ne_top k), ENNReal.ofReal_pow hx0]
        simp_rw [hpt] at he
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)) hs_B] at he
        have := congrArg ENNReal.toReal he
        rw [ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))] at this
        exact this.symm
      rw [h1, h2, hrel_x (rRho + x) (by linarith [rRho_bounds.1]) (by linarith)]; ring
    have heqd := nonneg_power_series_coeff_eq hδ hA_nn hB_nn hsum_A hsum_B hEq_AB d
    dsimp only [A, B] at heqd
    simp only [show d ≠ 0 by omega, ↓reduceIte, zero_add] at heqd
    exact (ENNReal.toReal_eq_toReal_iff' (hof_k_ne d) (taylorCoeff_W_rho_ne_top d)).mp heqd
  exact ⟨hds.1, hOF_32, hds.2, ht0, htd⟩

theorem derivSummable_convENN {a b : ℕ → ENNReal} {v : ℝ} (hv0 : 0 < v)
    (ha : DerivSummable a v) (hb : DerivSummable b v) :
    DerivSummable (convENN a b) v ∧
    (evalS (convENN a b) v).toReal = (evalS a v).toReal * (evalS b v).toReal ∧
    evalDerivRe (convENN a b) v =
      (evalS a v).toReal * evalDerivRe b v + evalDerivRe a v * (evalS b v).toReal := by
  have hfin : evalS (convENN a b) v ≠ ⊤ := by
    rw [evalS_convENN]; exact ENNReal.mul_ne_top ha.2.1 hb.2.1
  have hval : (evalS (convENN a b) v).toReal = (evalS a v).toReal * (evalS b v).toReal := by
    rw [evalS_convENN, ENNReal.toReal_mul]
  have hta := tendsto_left_slope_of_derivSummable hv0 ha
  have htb := tendsto_left_slope_of_derivSummable hv0 hb
  have hca : Filter.Tendsto (fun x => (evalS a x).toReal) (nhdsWithin v (Set.Iio v)) (nhds (evalS a v).toReal) := by
    have hmul := hta.mul (((continuousAt_const (y := v)).sub continuousAt_id).continuousWithinAt (s := Set.Iio v))
    dsimp only [Pi.sub_apply, id_eq] at hmul
    have h0 : evalDerivRe a v * (v - v) = 0 := by ring
    rw [h0] at hmul
    have hsub := (tendsto_const_nhds (x := (evalS a v).toReal)).sub hmul
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv0] with x hx
    have hne : v - x ≠ 0 := by linarith [hx.2]
    field_simp [hne]; ring
  have hslope : Filter.Tendsto (fun x => ((evalS (convENN a b) v).toReal - (evalS (convENN a b) x).toReal) / (v - x))
      (nhdsWithin v (Set.Iio v)) (nhds ((evalS a v).toReal * evalDerivRe b v + evalDerivRe a v * (evalS b v).toReal)) := by
    have hcomb := (hca.mul htb).add (hta.mul (tendsto_const_nhds (x := (evalS b v).toReal)))
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv0] with x hx
    rw [evalS_convENN, ENNReal.toReal_mul, evalS_convENN, ENNReal.toReal_mul]
    have hne : v - x ≠ 0 := by linarith [hx.2]
    field_simp [hne]; ring
  have hds := derivSummable_of_tendsto_left_slope hv0 hfin hslope
  exact ⟨hds.1, hval, hds.2⟩

theorem evalS_R_coeff_toReal_of_gt_r {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hrv : (1 - q)⁻¹ < v) (hqv : q * v < 1) {a : ℕ → ENNReal} (hfin_a : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let c := (r - 1) * v / (v - r)
    evalS (R_coeff q a) v ≠ ⊤ ∧
    (evalS (R_coeff q a) v).toReal = Bv * ((evalS a v).toReal + c * ((evalS a v).toReal - (evalS a r).toReal)) := by
  intro r Bv c
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv0 : 0 < v := by linarith
  have hBv : 0 < Bv := inv_pos.mpr (by linarith)
  have hc0 : 0 < c := div_pos (mul_pos (by linarith) hv0) (by linarith)
  have hfin_r : evalS a r ≠ ⊤ := ne_top_of_le_ne_top hfin_a (evalS_mono (by linarith) (le_of_lt hrv))
  have hK_le : ∀ j : ℕ, K_kern q j v ≤ Bv * (1 + c) * v ^ j := fun j => by
    rw [K_kern_eq_of_ne_r hq0 hq1 hqv (ne_of_gt hrv) j]
    have hsub : v ^ j - r ^ j ≤ v ^ j := by have := pow_nonneg (by linarith : (0 : ℝ) ≤ r) j; linarith
    have h1 : (r - 1) * v * (v ^ j - r ^ j) / (v - r) = c * (v ^ j - r ^ j) := by dsimp only [c]; ring
    rw [h1]
    have : v ^ j + c * (v ^ j - r ^ j) ≤ (1 + c) * v ^ j := by nlinarith only [hc0, hsub]
    have := mul_le_mul_of_nonneg_left this (le_of_lt hBv); linarith
  have hR_eq_tsum : evalS (R_coeff q a) v = ∑' j : ℕ, a j * ENNReal.ofReal (K_kern q j v) := by
    unfold evalS R_coeff
    simp_rw [← ENNReal.tsum_mul_right]; rw [tsum_comm]
    apply tsum_congr; intro j
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left, ← evalS_extWeight_eq_K_kern hq0 hq1 (le_of_lt hv0) hqv j]; rfl
  have hfin_R : evalS (R_coeff q a) v ≠ ⊤ := by
    have hle : evalS (R_coeff q a) v ≤ ENNReal.ofReal (Bv * (1 + c)) * evalS a v := by
      rw [hR_eq_tsum]; unfold evalS; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j => ?_
      have h1 : ENNReal.ofReal (K_kern q j v) ≤ ENNReal.ofReal (Bv * (1 + c)) * ENNReal.ofReal v ^ j := by
        rw [← ENNReal.ofReal_pow (le_of_lt hv0), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hK_le j)
      calc a j * ENNReal.ofReal (K_kern q j v)
        _ ≤ a j * (ENNReal.ofReal (Bv * (1 + c)) * ENNReal.ofReal v ^ j) := by gcongr
        _ = ENNReal.ofReal (Bv * (1 + c)) * (a j * ENNReal.ofReal v ^ j) := by ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_a) hle
  refine ⟨hfin_R, ?_⟩
  have hsum_v := evalS_toReal_eq_tsum (le_of_lt hv0) hfin_a
  have hsum_r := evalS_toReal_eq_tsum (by linarith : (0 : ℝ) ≤ r) hfin_r
  have hak : ∀ j : ℕ, a j ≠ ⊤ := fun j htop => by
    have hle := le_tsum (fun m => a m * ENNReal.ofReal v ^ m) j
    rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hv0)))] at hle
    exact hfin_a (top_unique hle)
  have hsum_K : Summable (fun j : ℕ => (a j).toReal * K_kern q j v) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (le_of_lt hv0) hqv j))
      (fun j => by
        have := mul_le_mul_of_nonneg_left (hK_le j) (ENNReal.toReal_nonneg (a := a j)); linarith)
      (hsum_v.1.mul_left (Bv * (1 + c)))
  have hR_to : (evalS (R_coeff q a) v).toReal = ∑' j : ℕ, (a j).toReal * K_kern q j v := by
    have hpt : ∀ j, a j * ENNReal.ofReal (K_kern q j v) = ENNReal.ofReal ((a j).toReal * K_kern q j v) := fun j => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hak j)]
    have he := hR_eq_tsum
    simp_rw [hpt] at he
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (le_of_lt hv0) hqv j)) hsum_K] at he
    rw [he, ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 (le_of_lt hv0) hqv j))]
  rw [hR_to, hsum_v.2, hsum_r.2]
  have hrew : (fun j : ℕ => (a j).toReal * K_kern q j v) =
      fun j => Bv * ((1 + c) * ((a j).toReal * v ^ j) - c * ((a j).toReal * r ^ j)) := by
    funext j; rw [K_kern_eq_of_ne_r hq0 hq1 hqv (ne_of_gt hrv) j]; dsimp only [Bv, c]; ring
  rw [hrew, tsum_mul_left, (hsum_v.1.mul_left (1 + c)).tsum_sub (hsum_r.1.mul_left c),
      tsum_mul_left, tsum_mul_left]; ring

theorem derivSummable_R_coeff_rho {a : ℕ → ENNReal} (ha : DerivSummable a (3 / 2)) :
    let Bw := (1 - qRho * (3 / 2 : ℝ))⁻¹
    let dBw := qRho * Bw ^ 2
    let cw := (rRho - 1) * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - rRho)
    let dcw := -((rRho - 1) * rRho / ((3 / 2 : ℝ) - rRho) ^ 2)
    let f0 := (evalS a rRho).toReal
    let fv := (evalS a (3 / 2)).toReal
    let dfv := evalDerivRe a (3 / 2)
    let iw0 := fv + cw * (fv - f0)
    let iw1 := dfv + dcw * (fv - f0) + cw * dfv
    DerivSummable (R_coeff qRho a) (3 / 2) ∧
    (evalS (R_coeff qRho a) (3 / 2)).toReal = Bw * iw0 ∧
    evalDerivRe (R_coeff qRho a) (3 / 2) = Bw * iw1 + dBw * iw0 := by
  intro Bw dBw cw dcw f0 fv dfv iw0 iw1
  have hq0 := qRho_pos
  have hq1 : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)
  have hr := rRho_bounds
  have hR_32 := evalS_R_coeff_toReal_of_gt_r hq0 hq1 hr.2.1 hr.2.2.2 ha.2.1
  have hta := tendsto_left_slope_of_derivSummable (by norm_num) ha
  have hfa : Filter.Tendsto (fun x => (evalS a x).toReal) (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds fv) := by
    have hmul := hta.mul (((continuousAt_const (y := (3 / 2 : ℝ))).sub continuousAt_id).continuousWithinAt (s := Set.Iio (3 / 2)))
    dsimp only [Pi.sub_apply, id_eq] at hmul
    rw [show evalDerivRe a (3 / 2) * (3 / 2 - 3 / 2) = 0 by ring] at hmul
    have hsub := (tendsto_const_nhds (x := fv)).sub hmul
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 3 / 2 by norm_num)] with x hx
    have hne : 3 / 2 - x ≠ 0 := by linarith [hx.2]
    dsimp only [fv]; rw [div_mul_cancel₀ _ hne]; ring
  let Bfn : ℝ → ℝ := fun x => (1 - qRho * x)⁻¹
  let cfn : ℝ → ℝ := fun x => (rRho - 1) * x / (x - rRho)
  have hB_d : HasDerivAt Bfn dBw (3 / 2) := by
    have h1 : HasDerivAt (fun x => 1 - qRho * x) (-qRho) (3 / 2) :=
      ((hasDerivAt_const (3 / 2) (1 : ℝ)).sub ((hasDerivAt_id (3 / 2)).const_mul qRho)).congr_deriv (by ring)
    have h2 := h1.inv (by linarith [hr.2.2.2])
    exact h2.congr_deriv (by dsimp only [dBw, Bw]; field_simp [show 1 - qRho * (3 / 2) ≠ 0 by linarith [hr.2.2.2]])
  have hc_d : HasDerivAt cfn dcw (3 / 2) := by
    have hnum : HasDerivAt (fun x => (rRho - 1) * x) (rRho - 1) (3 / 2) :=
      ((hasDerivAt_id (3 / 2)).const_mul (rRho - 1)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x => x - rRho) 1 (3 / 2) := (hasDerivAt_id (3 / 2)).sub_const rRho
    have hdiv := hnum.fun_div hden (by linarith [hr.2.1])
    exact hdiv.congr_deriv (by dsimp only [dcw]; field_simp [show (3 / 2 : ℝ) - rRho ≠ 0 by linarith [hr.2.1]]; ring)
  have hB_slope : Filter.Tendsto (fun x => (Bw - Bfn x) / (3 / 2 - x)) (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds dBw) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hB_d).mono_left
      (nhdsWithin_mono (3 / 2) (show Set.Iio (3 / 2 : ℝ) ⊆ ({3 / 2}ᶜ : Set ℝ) from fun x hx => ne_of_lt hx))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2.1] with x _
    rw [slope_def_field, show Bfn (3 / 2) = Bw from rfl, show x - 3 / 2 = -(3 / 2 - x) by ring, div_neg, ← neg_div]
    congr 1; ring
  have hc_slope : Filter.Tendsto (fun x => (cw - cfn x) / (3 / 2 - x)) (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds dcw) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hc_d).mono_left
      (nhdsWithin_mono (3 / 2) (show Set.Iio (3 / 2 : ℝ) ⊆ ({3 / 2}ᶜ : Set ℝ) from fun x hx => ne_of_lt hx))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2.1] with x _
    rw [slope_def_field, show cfn (3 / 2) = cw from rfl, show x - 3 / 2 = -(3 / 2 - x) by ring, div_neg, ← neg_div]
    congr 1; ring
  have hB_cont : Filter.Tendsto Bfn (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds Bw) := hB_d.continuousAt.continuousWithinAt
  have hc_cont : Filter.Tendsto cfn (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds cw) := hc_d.continuousAt.continuousWithinAt
  let Ifn : ℝ → ℝ := fun x => (evalS a x).toReal + cfn x * ((evalS a x).toReal - f0)
  have hI_cont : Filter.Tendsto Ifn (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds iw0) :=
    hfa.add (hc_cont.mul (hfa.sub (tendsto_const_nhds (x := f0))))
  have hI_slope : Filter.Tendsto (fun x => (iw0 - Ifn x) / (3 / 2 - x)) (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds iw1) := by
    have hcomb := (hta.add (hc_slope.mul (hfa.sub (tendsto_const_nhds (x := f0))))).add ((tendsto_const_nhds (x := cw)).mul hta)
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2.1] with x hx
    dsimp only [iw0, Ifn, fv]; field_simp [show 3 / 2 - x ≠ 0 by linarith [hx.2]]; ring
  have hR_slope : Filter.Tendsto (fun x => ((evalS (R_coeff qRho a) (3 / 2)).toReal - (evalS (R_coeff qRho a) x).toReal) / (3 / 2 - x))
      (nhdsWithin (3 / 2) (Set.Iio (3 / 2))) (nhds (Bw * iw1 + dBw * iw0)) := by
    have hcomb := ((tendsto_const_nhds (x := Bw)).mul hI_slope).add (hB_slope.mul hI_cont)
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2.1] with x hx
    have hqx : qRho * x < 1 := by nlinarith [hr.2.2.2, hx.2, hq0]
    have hfx : evalS a x ≠ ⊤ := ne_top_of_le_ne_top ha.2.1 (evalS_mono (by linarith [hx.1, hr.1]) (le_of_lt hx.2))
    have hRx := (evalS_R_coeff_toReal_of_gt_r hq0 hq1 hx.1 hqx hfx).2
    rw [hR_32.2, hRx]
    dsimp only [Bfn, cfn, Ifn, Bw, cw, iw0, f0, fv]
    unfold rRho
    have hne1 : (3 / 2 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hne2 : 1 - qRho * (3 / 2 : ℝ) ≠ 0 := by linarith [hr.2.2.2]
    have hne3 : 1 - qRho * x ≠ 0 := by linarith [hqx]
    have hne4 : x - (1 - qRho)⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (by unfold rRho at hx; exact hx.1))
    have hne5 : (3 / 2 : ℝ) - (1 - qRho)⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (by unfold rRho at hr; exact hr.2.1))
    field_simp [hne1, hne2, hne3, hne4, hne5]; ring
  have hds := derivSummable_of_tendsto_left_slope (by norm_num) hR_32.1 hR_slope
  exact ⟨hds.1, hR_32.2, hds.2⟩

end Av1324C30aLB

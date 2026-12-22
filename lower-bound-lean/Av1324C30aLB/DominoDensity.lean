module

public import Av1324C30aLB.DominoGF

@[expose] public section

namespace Av1324C30aLB


abbrev domPairsOfSize (n : ℕ) : Type :=
  Σ k : Fin (n + 1), ForestOfSize k.val × ForestOfSize (n - k.val)

def pairSizeEquiv : (Σ n : ℕ, domPairsOfSize n) ≃ PlaneForest × PlaneForest where
  toFun p := (p.2.2.1.1, p.2.2.2.1)
  invFun p :=
    ⟨p.1.size + p.2.size,
      ⟨⟨p.1.size, by omega⟩, ⟨p.1, rfl⟩, ⟨p.2, (Nat.add_sub_cancel_left p.1.size p.2.size).symm⟩⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨⟨kv, hkv⟩, ⟨T, hT⟩, ⟨U, hU⟩⟩⟩
    dsimp only at hT hU
    subst hT
    have hn : n = T.size + U.size := by omega
    subst hn
    rfl
  right_inv p := by rcases p with ⟨T, U⟩; rfl

noncomputable def domCoeff (ψ : PlaneForest × PlaneForest → ℝ) (n : ℕ) : ℝ :=
  ∑ q : domPairsOfSize n, (f q.2.1.1 q.2.2.1 : ℝ) * ψ (q.2.1.1, q.2.2.1)

noncomputable def dDom (n : ℕ) : ℝ := domCoeff (fun _ => 1) n

lemma domCoeff_nonneg {ψ : PlaneForest × PlaneForest → ℝ} (hψ : ∀ p, 0 ≤ ψ p) (n : ℕ) :
    0 ≤ domCoeff ψ n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hψ _)

lemma dDom_nonneg (n : ℕ) : 0 ≤ dDom n := domCoeff_nonneg (fun _ => zero_le_one) n

lemma domCoeff_le_of_le {ψ₁ ψ₂ : PlaneForest × PlaneForest → ℝ}
    (hle : ∀ p, ψ₁ p ≤ ψ₂ p) (n : ℕ) :
    domCoeff ψ₁ n ≤ domCoeff ψ₂ n :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hle _) (Nat.cast_nonneg _)

lemma domCoeff_le_mul_dDom {ψ : PlaneForest × PlaneForest → ℝ} {M : ℝ}
    (hψ : ∀ p, ψ p ≤ M) (n : ℕ) :
    domCoeff ψ n ≤ M * dDom n := by
  unfold dDom domCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (hψ (q.2.1.1, q.2.2.1)) (Nat.cast_nonneg (f q.2.1.1 q.2.2.1))
  linarith

lemma domCoeff_le_mul_size_dDom {ψ : PlaneForest × PlaneForest → ℝ} {M : ℝ}
    (hψ : ∀ p, ψ p ≤ M * ((p.1.size + p.2.size : ℕ) : ℝ)) (n : ℕ) :
    domCoeff ψ n ≤ M * (n : ℝ) * dDom n := by
  unfold dDom domCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hsz : q.2.1.1.size + q.2.2.1.size = n := by
    have h1 := q.2.1.2
    have h2 := q.2.2.2
    have hk := q.1.isLt
    omega
  have hle := hψ (q.2.1.1, q.2.2.1)
  rw [hsz] at hle
  have h1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (f q.2.1.1 q.2.2.1))
  linarith

lemma domCoeff_tsum_enn {ψ : PlaneForest × PlaneForest → ℝ} (hψ : ∀ p, 0 ≤ ψ p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑' p : PlaneForest × PlaneForest,
      ENNReal.ofReal (t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p)) =
      ∑' n : ℕ, ENNReal.ofReal (domCoeff ψ n * t ^ n) := by
  rw [← Equiv.tsum_eq pairSizeEquiv, tsum_sigma']
  apply tsum_congr; intro n
  rw [tsum_fintype]
  unfold domCoeff
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun q _ => by
    have := hψ (q.2.1.1, q.2.2.1); positivity)]
  apply Finset.sum_congr rfl; intro q _
  have hsz : q.2.1.1.size + q.2.2.1.size = n := by
    have h1 := q.2.1.2
    have h2 := q.2.2.2
    have hk := q.1.isLt
    omega
  dsimp only [pairSizeEquiv, Equiv.coe_fn_mk]
  rw [hsz]; congr 1; ring

lemma domCoeff_tsum_real {ψ : PlaneForest × PlaneForest → ℝ} (hψ : ∀ p, 0 ≤ ψ p)
    {t : ℝ} (ht : 0 ≤ t) (hsum : Summable (fun n : ℕ => domCoeff ψ n * t ^ n)) :
    Summable (fun p : PlaneForest × PlaneForest => t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p) ∧
    (∑' p : PlaneForest × PlaneForest, t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p) =
      ∑' n : ℕ, domCoeff ψ n * t ^ n := by
  have hnn : ∀ p : PlaneForest × PlaneForest, 0 ≤ t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p :=
    fun p => mul_nonneg (mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)) (hψ p)
  have hnn_n : ∀ n : ℕ, 0 ≤ domCoeff ψ n * t ^ n :=
    fun n => mul_nonneg (domCoeff_nonneg hψ n) (pow_nonneg ht n)
  have heq_enn : (∑' p : PlaneForest × PlaneForest,
      ENNReal.ofReal (t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p)) =
      ENNReal.ofReal (∑' n : ℕ, domCoeff ψ n * t ^ n) := by
    rw [domCoeff_tsum_enn hψ ht, ← ENNReal.ofReal_tsum_of_nonneg hnn_n hsum]
  have hfin : (∑' p : PlaneForest × PlaneForest,
      ENNReal.ofReal (t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p)) ≠ ⊤ := by
    rw [heq_enn]; exact ENNReal.ofReal_ne_top
  have hsum_p : Summable (fun p : PlaneForest × PlaneForest =>
      t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p) := by
    refine summable_of_sum_le hnn (c := ∑' n : ℕ, domCoeff ψ n * t ^ n) (fun s => ?_)
    have hle : ∑ p ∈ s, ENNReal.ofReal (t ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ψ p) ≤
        ENNReal.ofReal (∑' n : ℕ, domCoeff ψ n * t ^ n) := by
      rw [← heq_enn]; exact sum_le_tsum _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn_n)).mp hle
  refine ⟨hsum_p, ?_⟩
  have h2 := ENNReal.ofReal_tsum_of_nonneg hnn hsum_p
  rw [heq_enn] at h2
  have h3 := congrArg ENNReal.toReal h2
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hnn), ENNReal.toReal_ofReal (tsum_nonneg hnn_n)] at h3

lemma dDom_tsum_eq {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    Summable (fun n : ℕ => dDom n * (tOfW w) ^ n) ∧
    (∑' n : ℕ, dDom n * (tOfW w) ^ n) = (1 - w) * (1 + w) ^ 3 := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have ht0 := le_of_lt (tOfW_pos hw0)
  have hD := D_ser_eq_double_tsum hq0 hq1 (lam := 1) zero_le_one
  have hD_val : D_ser 1 (qOfW w) = ENNReal.ofReal ((1 - w) * (1 + w) ^ 3) := by
    have h1 := (domino_exact_one hw0 hw).1
    unfold D_re at h1
    rw [← h1, ENNReal.ofReal_toReal (D_ser_ne_top hw0 hw zero_le_one (le_refl _))]
  have htsum_enn : (∑' n : ℕ, ENNReal.ofReal (dDom n * (tOfW w) ^ n)) =
      ENNReal.ofReal ((1 - w) * (1 + w) ^ 3) := by
    unfold dDom
    rw [← domCoeff_tsum_enn (fun _ => zero_le_one) ht0, ← hD_val, hD]
    apply tsum_congr; intro p
    rw [qOfW_mul_one_sub (le_of_lt hw0) hw, ENNReal.ofReal_one, one_pow, one_mul, mul_one,
        ENNReal.ofReal_mul (pow_nonneg ht0 _), ENNReal.ofReal_pow ht0, ENNReal.ofReal_natCast]
  have hnn : ∀ n : ℕ, 0 ≤ dDom n * (tOfW w) ^ n := fun n => mul_nonneg (dDom_nonneg n) (pow_nonneg ht0 n)
  have hrhs_nn : 0 ≤ (1 - w) * (1 + w) ^ 3 := by
    have h1 : 0 ≤ 1 - w := by linarith
    have h2 : 0 ≤ 1 + w := by linarith
    positivity
  have hsum : Summable (fun n : ℕ => dDom n * (tOfW w) ^ n) := by
    refine summable_of_sum_range_le hnn (c := (1 - w) * (1 + w) ^ 3) (fun N => ?_)
    have hle : ∑ n ∈ Finset.range N, ENNReal.ofReal (dDom n * (tOfW w) ^ n) ≤
        ENNReal.ofReal ((1 - w) * (1 + w) ^ 3) := by
      rw [← htsum_enn]; exact sum_le_tsum _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle
  refine ⟨hsum, ?_⟩
  have h2 := ENNReal.ofReal_tsum_of_nonneg hnn hsum
  rw [htsum_enn] at h2
  have h3 := congrArg ENNReal.toReal h2
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hnn), ENNReal.toReal_ofReal hrhs_nn] at h3

lemma summable_dDom_rho :
    Summable (fun n : ℕ => dDom n * rhoDom ^ n) ∧
    (∑' n : ℕ, dDom n * rhoDom ^ n) = 27 / 16 := by
  have h := dDom_tsum_eq (w := 1 / 2) (by norm_num) (le_refl _)
  rw [tOfW_half] at h
  exact ⟨h.1, by rw [h.2]; norm_num⟩

lemma summable_pow_mul_dDom {r : ℝ} (hr0 : 0 ≤ r) (hr : r < rhoDom) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * dDom n * r ^ n) := by
  have hrho_pos : 0 < rhoDom := by unfold rhoDom; norm_num
  set τ : ℝ := r / rhoDom
  have hτ0 : 0 ≤ τ := div_nonneg hr0 (le_of_lt hrho_pos)
  have hτ1 : τ < 1 := (div_lt_one hrho_pos).mpr hr
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ k * τ ^ n ≤ B := by
    have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * τ ^ n) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one k hτ0 hτ1
      have h2 : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k) * τ ^ (n + 1)) Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 1)
      have h3 : (fun n : ℕ => ((n : ℝ) + 1) ^ k * τ ^ n) =
          fun n => if τ = 0 then (if n = 0 then 1 else 0) else τ⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ k) * τ ^ (n + 1)) := by
        funext n
        by_cases hτz : τ = 0
        · rw [hτz]; cases n with | zero => simp | succ m => simp
        · simp only [hτz, ↓reduceIte, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp [hτz]
      rw [h3]
      by_cases hτz : τ = 0
      · simp only [hτz, ↓reduceIte]
        exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => by simp [show n ≠ 0 by omega]
      · simp only [hτz, ↓reduceIte]
        simpa [mul_zero] using h2.const_mul τ⁻¹
    rcases Metric.tendsto_atTop.mp htend 1 zero_lt_one with ⟨N0, hN0⟩
    let fτ : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ k * τ ^ n
    let S := (Finset.range (N0 + 1)).image fτ
    have hS_ne : S.Nonempty := ⟨fτ 0, Finset.mem_image_of_mem fτ (Finset.mem_range.mpr (Nat.succ_pos N0))⟩
    refine ⟨max 1 (S.sup' hS_ne id), le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < N0 + 1
    · have hle : id (fτ n) ≤ S.sup' hS_ne id :=
        Finset.le_sup' (f := id) (Finset.mem_image_of_mem fτ (Finset.mem_range.mpr hn))
      exact le_trans hle (le_max_right _ _)
    · have h1 := hN0 n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_trans (le_of_lt h1) (le_max_left _ _)
  rcases hbd with ⟨B, hB0, hBle⟩
  refine Summable.of_nonneg_of_le (fun n => by have := dDom_nonneg n; positivity) (fun n => ?_)
    (summable_dDom_rho.1.mul_left B)
  have hpow : r ^ n = τ ^ n * rhoDom ^ n := by
    dsimp only [τ]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hrho_pos))]
  calc
    ((n : ℝ) + 1) ^ k * dDom n * r ^ n
      = (((n : ℝ) + 1) ^ k * τ ^ n) * (dDom n * rhoDom ^ n) := by rw [hpow]; ring
    _ ≤ B * (dDom n * rhoDom ^ n) :=
        mul_le_mul_of_nonneg_right (hBle n) (mul_nonneg (dDom_nonneg n) (pow_nonneg (le_of_lt hrho_pos) n))

lemma hasDerivAt_powser_dom {c : ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hc0 : ∀ n, 0 ≤ c n) (hcle : ∀ n, c n ≤ M * ((n : ℝ) + 1) ^ k * dDom n)
    {t : ℝ} (ht0 : 0 < t) (ht : t < rhoDom) :
    Summable (fun n : ℕ => c n * t ^ n) ∧
    Summable (fun n : ℕ => (n : ℝ) * c n * t ^ (n - 1)) ∧
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, c n * x ^ n) (∑' n : ℕ, (n : ℝ) * c n * t ^ (n - 1)) t := by
  have hM0 : 0 ≤ M := by
    by_contra hlt; push Not at hlt
    have h0 := hcle 0
    have hd0 : 0 < dDom 0 := by
      unfold dDom domCoeff
      have hterm := Finset.single_le_sum
        (f := fun q : domPairsOfSize 0 => (f q.2.1.1 q.2.2.1 : ℝ) * 1)
        (fun q _ => by positivity)
        (Finset.mem_univ (⟨⟨0, by omega⟩, ⟨[], rfl⟩, ⟨[], rfl⟩⟩ : domPairsOfSize 0))
      have hf1 : (1 : ℝ) ≤ (f [] [] : ℝ) := by exact_mod_cast f_pos [] []
      linarith
    have hc_0 := hc0 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    have hneg : M * dDom 0 < 0 := mul_neg_of_neg_of_pos hlt hd0
    linarith only [h0, hc_0, hneg]
  set r1 : ℝ := (t + rhoDom) / 2
  have htr1 : t < r1 := by dsimp only [r1]; linarith
  have hr1_lt : r1 < rhoDom := by dsimp only [r1]; linarith
  have hr1_pos : 0 < r1 := lt_trans ht0 htr1
  have hsum_d : Summable (fun n : ℕ => (M / r1) * (((n : ℝ) + 1) ^ (k + 1) * dDom n * r1 ^ n)) :=
    (summable_pow_mul_dDom (le_of_lt hr1_pos) hr1_lt (k + 1)).mul_left (M / r1)
  have hdom : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r1) r1 →
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ (M / r1) * (((n : ℝ) + 1) ^ (k + 1) * dDom n * r1 ^ n) := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc0 n), Nat.abs_cast, abs_pow]
    have hy_abs : |y| ≤ r1 := le_of_lt (abs_lt.mpr hy)
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      have := dDom_nonneg 0; positivity
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hpow : |y| ^ m ≤ r1 ^ m := pow_le_pow_left₀ (abs_nonneg y) hy_abs m
      have hle_m : c (m + 1) ≤ M * (((m + 1 : ℕ) : ℝ) + 1) ^ k * dDom (m + 1) := hcle (m + 1)
      have h1 : c (m + 1) * (((m + 1 : ℕ) : ℝ) * |y| ^ m) ≤
          (M * (((m + 1 : ℕ) : ℝ) + 1) ^ k * dDom (m + 1)) * ((((m + 1 : ℕ) : ℝ) + 1) * r1 ^ m) := by
        refine mul_le_mul hle_m ?_ (by positivity) (by have := dDom_nonneg (m + 1); positivity)
        have hstep : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
        exact mul_le_mul hstep hpow (by positivity) (by positivity)
      have hrw : (M * (((m + 1 : ℕ) : ℝ) + 1) ^ k * dDom (m + 1)) * ((((m + 1 : ℕ) : ℝ) + 1) * r1 ^ m) =
          (M / r1) * ((((m + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * dDom (m + 1) * r1 ^ (m + 1)) := by
        rw [pow_succ, pow_succ]
        have hrne : r1 ≠ 0 := ne_of_gt hr1_pos
        field_simp [hrne]
      linarith only [h1, hrw]
  have hsum_t : Summable (fun n : ℕ => c n * t ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc0 n) (pow_nonneg (le_of_lt ht0) n)) (fun n => ?_)
      ((summable_pow_mul_dDom (le_of_lt ht0) ht k).mul_left M)
    have h1 := mul_le_mul_of_nonneg_right (hcle n) (pow_nonneg (le_of_lt ht0) n)
    linarith
  have hsum_dt : Summable (fun n : ℕ => (n : ℝ) * c n * t ^ (n - 1)) := by
    have ht_mem : t ∈ Set.Ioo (-r1) r1 := ⟨by linarith, htr1⟩
    refine Summable.of_norm_bounded hsum_d (fun n => ?_)
    have h1 := hdom n t ht_mem
    have heq : (n : ℝ) * c n * t ^ (n - 1) = c n * ((n : ℝ) * t ^ (n - 1)) := by ring
    rwa [heq]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum_d isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n)) hdom (y₀ := 0) ⟨by linarith, hr1_pos⟩
    (summable_of_ne_finset_zero (s := {0}) fun n hn => by
      have hne : n ≠ 0 := Finset.mem_singleton.not.mp hn
      rw [zero_pow hne, mul_zero]) ⟨by linarith, htr1⟩
  have hrew : (∑' n : ℕ, c n * ((n : ℝ) * t ^ (n - 1))) = ∑' n : ℕ, (n : ℝ) * c n * t ^ (n - 1) := by
    apply tsum_congr; intro n; ring
  rw [hrew] at hderiv
  exact ⟨hsum_t, hsum_dt, hderiv⟩

noncomputable def S1_re (w : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ n

noncomputable def S2_re (w : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 * dDom n * (tOfW w) ^ n

lemma S1_re_eq {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    S1_re w = 2 * w * (1 + w) ^ 3 := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]
    exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hpow := hasDerivAt_powser_dom (c := dDom) (M := 1) (k := 0)
    dDom_nonneg (fun n => by simp) ht0 ht_lt
  have hcomp := hpow.2.2.comp w (hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w))
  have hEq : (fun x : ℝ => ∑' n : ℕ, dDom n * (tOfW x) ^ n) =ᶠ[nhds w] (fun x : ℝ => (1 - x) * (1 + x) ^ 3) := by
    filter_upwards [Ioo_mem_nhds hw0 hw] with x hx
    exact (dDom_tsum_eq hx.1 (le_of_lt hx.2)).2
  have hderiv_rhs : HasDerivAt (fun x : ℝ => (1 - x) * (1 + x) ^ 3) (2 * (1 + w) ^ 2 * (1 - 2 * w)) w := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id w).neg.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + w) ^ 2) w :=
      (((hasDerivAt_id w).const_add 1).pow 3).congr_deriv (by simp only [id]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hderiv_eq := (hcomp.congr_of_eventuallyEq hEq.symm).unique hderiv_rhs
  have hS1_mul : S1_re w = tOfW w * ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) := by
    unfold S1_re; rw [← tsum_mul_left]
    apply tsum_congr; intro n
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have h1m2w : 1 - 2 * w ≠ 0 := by linarith
  have h1pw : 1 + w ≠ 0 := by linarith
  have ht'_eq : ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) = 2 * (1 + w) ^ 6 := by
    have hdt_ne : (1 - 2 * w) / (1 + w) ^ 4 ≠ 0 := div_ne_zero h1m2w (pow_ne_zero 4 h1pw)
    apply mul_right_cancel₀ hdt_ne
    rw [hderiv_eq]; field_simp [h1pw]
  rw [hS1_mul, ht'_eq]; unfold tOfW; field_simp [h1pw]

lemma S2_re_eq {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    S2_re w = 2 * w * (1 + w) ^ 3 * (1 + 4 * w) / (1 - 2 * w) := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]
    exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hpow := hasDerivAt_powser_dom (c := fun n => (n : ℝ) * dDom n) (M := 1) (k := 1)
    (fun n => mul_nonneg (Nat.cast_nonneg n) (dDom_nonneg n))
    (fun n => by
      have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hd := dDom_nonneg n
      nlinarith only [h1, hd]) ht0 ht_lt
  have hcomp := hpow.2.2.comp w (hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w))
  have hEq : (fun x : ℝ => ∑' n : ℕ, ((n : ℝ) * dDom n) * (tOfW x) ^ n) =ᶠ[nhds w]
      (fun x : ℝ => 2 * x * (1 + x) ^ 3) := by
    filter_upwards [Ioo_mem_nhds hw0 hw] with x hx
    exact S1_re_eq hx.1 hx.2
  have hderiv_rhs : HasDerivAt (fun x : ℝ => 2 * x * (1 + x) ^ 3) (2 * (1 + w) ^ 2 * (1 + 4 * w)) w := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 w := by
      simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + w) ^ 2) w :=
      (((hasDerivAt_id w).const_add 1).pow 3).congr_deriv (by simp only [id]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hderiv_eq := (hcomp.congr_of_eventuallyEq hEq.symm).unique hderiv_rhs
  have hS2_mul : S2_re w = tOfW w * ∑' n : ℕ, (n : ℝ) * ((n : ℝ) * dDom n) * (tOfW w) ^ (n - 1) := by
    unfold S2_re; rw [← tsum_mul_left]
    apply tsum_congr; intro n
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have h1m2w : 1 - 2 * w ≠ 0 := by linarith
  have h1pw : 1 + w ≠ 0 := by linarith
  have ht'_eq : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) * dDom n) * (tOfW w) ^ (n - 1) =
      2 * (1 + w) ^ 6 * (1 + 4 * w) / (1 - 2 * w) := by
    have hdt_ne : (1 - 2 * w) / (1 + w) ^ 4 ≠ 0 := div_ne_zero h1m2w (pow_ne_zero 4 h1pw)
    apply mul_right_cancel₀ hdt_ne
    rw [hderiv_eq]; field_simp [h1pw, h1m2w]
  rw [hS2_mul, ht'_eq]; unfold tOfW; field_simp [h1pw, h1m2w]

noncomputable def domWeight (w : ℝ) (p : PlaneForest × PlaneForest) : ℝ :=
  ((p.1.size + p.2.size : ℕ) : ℝ) * (tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ)

lemma domWeight_nonneg {w : ℝ} (hw0 : 0 < w) (p : PlaneForest × PlaneForest) :
    0 ≤ domWeight w p := by
  unfold domWeight
  have ht0 := le_of_lt (tOfW_pos hw0)
  positivity

lemma domWeight_tsum {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    Summable (domWeight w) ∧ (∑' p, domWeight w p) = S1_re w := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hsum_n : Summable (fun n : ℕ => domCoeff (fun p => ((p.1.size + p.2.size : ℕ) : ℝ)) n * (tOfW w) ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg (fun _ => Nat.cast_nonneg _) n) (pow_nonneg (le_of_lt ht0) n))
      (fun n => ?_) (summable_pow_mul_dDom (le_of_lt ht0) ht_lt 1)
    have h1 := domCoeff_le_mul_size_dDom (ψ := fun p => ((p.1.size + p.2.size : ℕ) : ℝ)) (M := 1) (fun p => by simp) n
    have hd := dDom_nonneg n
    have hpow := pow_nonneg (le_of_lt ht0) n
    have h2 : (n : ℝ) * dDom n ≤ ((n : ℝ) + 1) ^ 1 * dDom n := by nlinarith only [hd]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [h1]) h2) hpow
  have hdom := domCoeff_tsum_real (fun _ => Nat.cast_nonneg _) (le_of_lt ht0) hsum_n
  have hrew : (fun p : PlaneForest × PlaneForest =>
      (tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * ((p.1.size + p.2.size : ℕ) : ℝ)) = domWeight w := by
    funext p; unfold domWeight; ring
  rw [hrew] at hdom
  refine ⟨hdom.1, ?_⟩
  rw [hdom.2]; unfold S1_re
  apply tsum_congr; intro n
  congr 1; unfold dDom; unfold domCoeff; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  have hsz : q.2.1.1.size + q.2.2.1.size = n := by
    have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
  dsimp only; rw [hsz]; ring

lemma domWeight_mul_size_tsum {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    Summable (fun p : PlaneForest × PlaneForest => domWeight w p * ((p.1.size + p.2.size : ℕ) : ℝ)) ∧
    (∑' p : PlaneForest × PlaneForest, domWeight w p * ((p.1.size + p.2.size : ℕ) : ℝ)) = S2_re w := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hsum_n : Summable (fun n : ℕ => domCoeff (fun p => (((p.1.size + p.2.size : ℕ) : ℝ) ^ 2)) n * (tOfW w) ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg (fun _ => sq_nonneg _) n) (pow_nonneg (le_of_lt ht0) n))
      (fun n => ?_) (summable_pow_mul_dDom (le_of_lt ht0) ht_lt 2)
    have hcf : domCoeff (fun p => (((p.1.size + p.2.size : ℕ) : ℝ) ^ 2)) n = (n : ℝ) ^ 2 * dDom n := by
      unfold dDom; unfold domCoeff; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      have hsz : q.2.1.1.size + q.2.2.1.size = n := by
        have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
      dsimp only; rw [hsz]; ring
    rw [hcf]
    have hd := dDom_nonneg n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hd) (pow_nonneg (le_of_lt ht0) n)
  have hdom := domCoeff_tsum_real (fun _ => sq_nonneg _) (le_of_lt ht0) hsum_n
  have hrew : (fun p : PlaneForest × PlaneForest =>
      (tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * (((p.1.size + p.2.size : ℕ) : ℝ) ^ 2)) =
      fun p => domWeight w p * ((p.1.size + p.2.size : ℕ) : ℝ) := by
    funext p; unfold domWeight; ring
  rw [hrew] at hdom
  refine ⟨hdom.1, ?_⟩
  rw [hdom.2]; unfold S2_re
  apply tsum_congr; intro n
  congr 1; unfold dDom; unfold domCoeff; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  have hsz : q.2.1.1.size + q.2.2.1.size = n := by
    have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
  dsimp only; rw [hsz]; ring

lemma domWeight_tsum_mirror {w : ℝ} (ψ : PlaneForest → ℝ) :
    (∑' p : PlaneForest × PlaneForest, domWeight w p * ψ p.2.mirror) =
      ∑' p : PlaneForest × PlaneForest, domWeight w p * ψ p.1 := by
  let e : (PlaneForest × PlaneForest) ≃ (PlaneForest × PlaneForest) :=
    { toFun := fun p => (p.2.mirror, p.1.mirror)
      invFun := fun p => (p.2.mirror, p.1.mirror)
      left_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror]
      right_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror] }
  rw [← Equiv.tsum_eq e]
  apply tsum_congr; rintro ⟨T, U⟩
  dsimp only [e, Equiv.coe_fn_mk]
  unfold domWeight
  rw [PlaneForest.size_mirror, PlaneForest.size_mirror, add_comm U.size T.size,
      ← f_mirror_swap T U, PlaneForest.mirror_mirror]

lemma domWeight_ratio_eq_deriv {ψ : PlaneForest × PlaneForest → ℝ} {M : ℝ}
    (hψ0 : ∀ p, 0 ≤ ψ p) (hψle : ∀ p, ψ p ≤ M * (((p.1.size + p.2.size : ℕ) : ℝ) + 1))
    {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    let H : ℝ → ℝ := fun x => ∑' n : ℕ, domCoeff ψ n * (tOfW x) ^ n
    Summable (fun p => domWeight w p * ψ p) ∧
    HasDerivAt H ((∑' p, domWeight w p * ψ p) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w))) w := by
  intro H
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hcle : ∀ n : ℕ, domCoeff ψ n ≤ M * ((n : ℝ) + 1) ^ 1 * dDom n := by
    intro n; unfold dDom; unfold domCoeff; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hsz : q.2.1.1.size + q.2.2.1.size = n := by
      have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
    have h1 := hψle (q.2.1.1, q.2.2.1); rw [hsz] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (f q.2.1.1 q.2.2.1))
    rw [pow_one]; linarith
  have hpow := hasDerivAt_powser_dom (domCoeff_nonneg hψ0) hcle ht0 ht_lt
  have hcomp := hpow.2.2.comp w (hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w))
  have hsum_n : Summable (fun n : ℕ => domCoeff (fun p => ((p.1.size + p.2.size : ℕ) : ℝ) * ψ p) n * (tOfW w) ^ n) := by
    have hrew : (fun n : ℕ => domCoeff (fun p => ((p.1.size + p.2.size : ℕ) : ℝ) * ψ p) n * (tOfW w) ^ n) =
        fun n : ℕ => tOfW w * ((n : ℝ) * domCoeff ψ n * (tOfW w) ^ (n - 1)) := by
      funext n
      have hcf : domCoeff (fun p => ((p.1.size + p.2.size : ℕ) : ℝ) * ψ p) n = (n : ℝ) * domCoeff ψ n := by
        unfold domCoeff; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        have hsz : q.2.1.1.size + q.2.2.1.size = n := by
          have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
        dsimp only; rw [hsz]; ring
      rw [hcf]
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    rw [hrew]; exact hpow.2.1.mul_left (tOfW w)
  have hdom := domCoeff_tsum_real (fun p => mul_nonneg (Nat.cast_nonneg _) (hψ0 p)) (le_of_lt ht0) hsum_n
  have hrew_p : (fun p : PlaneForest × PlaneForest =>
      (tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * (((p.1.size + p.2.size : ℕ) : ℝ) * ψ p)) =
      fun p => domWeight w p * ψ p := by
    funext p; unfold domWeight; ring
  rw [hrew_p] at hdom
  refine ⟨hdom.1, hcomp.congr_deriv ?_⟩
  have htsum_eq : (∑' p, domWeight w p * ψ p) =
      tOfW w * ∑' n : ℕ, (n : ℝ) * domCoeff ψ n * (tOfW w) ^ (n - 1) := by
    rw [hdom.2, ← tsum_mul_left]
    apply tsum_congr; intro n
    have hcf : domCoeff (fun p => ((p.1.size + p.2.size : ℕ) : ℝ) * ψ p) n = (n : ℝ) * domCoeff ψ n := by
      unfold domCoeff; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      have hsz : q.2.1.1.size + q.2.2.1.size = n := by
        have h1 := q.2.1.2; have h2 := q.2.2.2; have hk := q.1.isLt; omega
      dsimp only; rw [hsz]; ring
    rw [hcf]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  rw [htsum_eq, S2_re_eq hw0 hw]
  unfold tOfW
  have h1pw : 1 + w ≠ 0 := by linarith
  have h1m2w : 1 - 2 * w ≠ 0 := by linarith
  have h14w : 1 + 4 * w ≠ 0 := by linarith
  have hwne : w ≠ 0 := ne_of_gt hw0
  field_simp [h1pw, h1m2w, h14w, hwne]


def sumRightRoot (g : PlaneForest → ℝ) : PlaneForest → ℝ
  | [] => 0
  | _ :: ts => g ts + sumRightRoot g ts

def sumRightIn (g : PlaneForest → ℝ) : PlaneForest → ℝ
  | [] => 0
  | .node cs :: ts => sumRightSib g cs + sumRightIn g ts

lemma sumRightSib_eq_add (g : PlaneForest → ℝ) :
    ∀ T : PlaneForest, sumRightSib g T = sumRightRoot g T + sumRightIn g T
  | [] => by simp [sumRightSib, sumRightRoot, sumRightIn]
  | .node cs :: ts => by
    simp only [sumRightSib, sumRightSibNode, sumRightRoot, sumRightIn]
    rw [sumRightSib_eq_add g ts]; ring

lemma sumRightRoot_nonneg {g : PlaneForest → ℝ} (hg : ∀ F, 0 ≤ g F) :
    ∀ T : PlaneForest, 0 ≤ sumRightRoot g T
  | [] => le_refl 0
  | _ :: ts => add_nonneg (hg ts) (sumRightRoot_nonneg hg ts)

lemma sumRightSib_nonneg {g : PlaneForest → ℝ} (hg : ∀ F, 0 ≤ g F) (T : PlaneForest) :
    0 ≤ sumRightSib g T := by
  suffices h : ∀ n (T : PlaneForest), T.size ≤ n → 0 ≤ sumRightSib g T from h T.size T (le_refl _)
  intro n; induction n with
  | zero =>
    intro T hT; cases T with
    | nil => exact le_refl 0
    | cons t ts => cases t; simp [PlaneForest.size_cons, PNode.size_node] at hT
  | succ n ih =>
    intro T hT; cases T with
    | nil => exact le_refl 0
    | cons t ts =>
      cases t with
      | node cs =>
        simp only [PlaneForest.size_cons, PNode.size_node] at hT
        simp only [sumRightSib, sumRightSibNode]
        exact add_nonneg (add_nonneg (hg ts) (ih cs (by omega))) (ih ts (by omega))

lemma sumRightIn_nonneg {g : PlaneForest → ℝ} (hg : ∀ F, 0 ≤ g F) :
    ∀ T : PlaneForest, 0 ≤ sumRightIn g T
  | [] => le_refl 0
  | .node cs :: ts => add_nonneg (sumRightSib_nonneg hg cs) (sumRightIn_nonneg hg ts)

lemma sumRightSib_le_size {g : PlaneForest → ℝ} (hg : ∀ F, g F ≤ 1) (T : PlaneForest) :
    sumRightSib g T ≤ (T.size : ℝ) := by
  suffices h : ∀ n (T : PlaneForest), T.size ≤ n → sumRightSib g T ≤ (T.size : ℝ) from h T.size T (le_refl _)
  intro n; induction n with
  | zero =>
    intro T hT; cases T with
    | nil => simp [sumRightSib]
    | cons t ts => cases t; simp [PlaneForest.size_cons, PNode.size_node] at hT
  | succ n ih =>
    intro T hT; cases T with
    | nil => simp [sumRightSib]
    | cons t ts =>
      cases t with
      | node cs =>
        simp only [PlaneForest.size_cons, PNode.size_node] at hT ⊢
        simp only [sumRightSib, sumRightSibNode, Nat.cast_add, Nat.cast_one]
        have h1 := hg ts
        have h2 := ih cs (by omega)
        have h3 := ih ts (by omega)
        linarith

lemma sumRightIn_le_size {g : PlaneForest → ℝ} (hg0 : ∀ F, 0 ≤ g F) (hg1 : ∀ F, g F ≤ 1) (T : PlaneForest) :
    sumRightIn g T ≤ (T.size : ℝ) := by
  have h1 := sumRightSib_eq_add g T
  have h2 := sumRightRoot_nonneg hg0 T
  have h3 := sumRightSib_le_size hg1 T
  linarith

lemma sumRightIn_appendNode (g : PlaneForest → ℝ) (L C : PlaneForest) :
    sumRightIn g (L.appendNode C) = sumRightIn g L + sumRightRoot g C + sumRightIn g C := by
  induction L with
  | nil =>
    simp [PlaneForest.appendNode, sumRightIn, sumRightSib_eq_add]
  | cons t ls ih =>
    cases t with
    | node cs =>
      change sumRightIn g (PNode.node cs :: PlaneForest.appendNode ls C) = _
      simp only [sumRightIn]
      rw [ih]; ring

lemma sumRightRoot_exp_appendNode (lam : ℝ) (L C : PlaneForest) :
    sumRightRoot (fun F => lam ^ F.size) (L.appendNode C) =
      1 + lam ^ (C.size + 1) * sumRightRoot (fun F => lam ^ F.size) L := by
  induction L with
  | nil => simp [PlaneForest.appendNode, sumRightRoot]
  | cons t ls ih =>
    change sumRightRoot (fun F => lam ^ F.size) (t :: PlaneForest.appendNode ls C) = _
    simp only [sumRightRoot]
    rw [ih, PlaneForest.size_appendNode, pow_add, pow_add, pow_one]; ring

lemma sumRightRoot_exp_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (T : PlaneForest) :
    sumRightRoot (fun F => lam ^ F.size) T ≤ (1 - lam)⁻¹ := by
  have hstrong : ∀ S : PlaneForest, sumRightRoot (fun F => lam ^ F.size) S ≤ (1 - lam ^ S.size) / (1 - lam) := by
    intro S; induction S with
    | nil => simp [sumRightRoot]
    | cons t ts ih =>
      cases t with
      | node cs =>
        rw [PlaneForest.size_cons, PNode.size_node]
        simp only [sumRightRoot]
        have h1ml : 0 < 1 - lam := by linarith
        have hstep : lam ^ PlaneForest.size ts + (1 - lam ^ PlaneForest.size ts) / (1 - lam) =
            (1 - lam ^ (PlaneForest.size ts + 1)) / (1 - lam) := by
          rw [pow_succ]; field_simp [ne_of_gt h1ml]; ring
        have hpow : lam ^ (1 + PlaneForest.size cs + PlaneForest.size ts) ≤ lam ^ (PlaneForest.size ts + 1) :=
          pow_le_pow_of_le_one h0 (le_of_lt h1) (by omega)
        have hle2 : (1 - lam ^ (PlaneForest.size ts + 1)) / (1 - lam) ≤
            (1 - lam ^ (1 + PlaneForest.size cs + PlaneForest.size ts)) / (1 - lam) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt h1ml)
        linarith
  refine le_trans (hstrong T) ?_
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by have := pow_nonneg h0 T.size; linarith) (by linarith)

open Classical in
lemma sumRightRoot_count_eq (F' T : PlaneForest) :
    sumRightRoot (fun F => if F = F' then 1 else 0) T =
      if ∃ P : PlaneForest, P ≠ [] ∧ P ++ F' = T then 1 else 0 := by
  induction T with
  | nil =>
    simp only [sumRightRoot]
    simp
  | cons t ts ih =>
    simp only [sumRightRoot]
    rw [ih]
    by_cases hts : ts = F'
    · subst hts
      have hex : ∃ P : PlaneForest, P ≠ [] ∧ P ++ ts = t :: ts := ⟨[t], by simp, rfl⟩
      simp [hex]
    · have hiff : (∃ P : PlaneForest, P ≠ [] ∧ P ++ F' = t :: ts) ↔
          (∃ P : PlaneForest, P ≠ [] ∧ P ++ F' = ts) := by
        constructor
        · rintro ⟨P, hne, heq⟩
          cases P with
          | nil => exact absurd rfl hne
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at heq
            cases as with
            | nil => exact absurd heq.2.symm hts
            | cons b bs => exact ⟨b :: bs, by simp, heq.2⟩
        · rintro ⟨P, _, heq⟩
          exact ⟨t :: P, by simp, by simp [heq]⟩
      simp [hts, hiff]

open Classical in
lemma sumRightRoot_count_le (F' T : PlaneForest) :
    sumRightRoot (fun F => if F = F' then 1 else 0) T ≤ 1 := by
  rw [sumRightRoot_count_eq]; split_ifs <;> norm_num

noncomputable def Vg_coeff (g : PlaneForest → ℝ) (w : ℝ) (k : ℕ) : ENNReal :=
  ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot g T) * wCoeff (qOfW w) T k

noncomputable def Ng_coeff (g : PlaneForest → ℝ) (w : ℝ) (k : ℕ) : ENNReal :=
  ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightIn g T) * wCoeff (qOfW w) T k

lemma evalS_Vg_coeff_eq (g : PlaneForest → ℝ) (w v : ℝ) :
    evalS (Vg_coeff g w) v =
      ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot g T) * W_enn (qOfW w) T v := by
  unfold W_enn evalS Vg_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

lemma evalS_Ng_coeff_eq (g : PlaneForest → ℝ) (w v : ℝ) :
    evalS (Ng_coeff g w) v =
      ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightIn g T) * W_enn (qOfW w) T v := by
  unfold W_enn evalS Ng_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

lemma R_coeff_Vg_coeff (g : PlaneForest → ℝ) (w : ℝ) (l : ℕ) :
    R_coeff (qOfW w) (Vg_coeff g w) l =
      ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot g T) *
        R_coeff (qOfW w) (wCoeff (qOfW w) T) l := by
  unfold R_coeff Vg_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j; ring

lemma R_coeff_Ng_coeff (g : PlaneForest → ℝ) (w : ℝ) (l : ℕ) :
    R_coeff (qOfW w) (Ng_coeff g w) l =
      ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightIn g T) *
        R_coeff (qOfW w) (wCoeff (qOfW w) T) l := by
  unfold R_coeff Ng_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro T
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j; ring

lemma tVg0_eq_double_tsum {g : PlaneForest → ℝ} (_hg0 : ∀ F, 0 ≤ g F)
    {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    evalS (R_coeff (qOfW w) (Vg_coeff g w)) 1 =
      ∑' p : PlaneForest × PlaneForest,
        ENNReal.ofReal ((tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * sumRightRoot g p.1) := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have ht0 := le_of_lt (tOfW_pos hw0)
  unfold evalS
  simp_rw [R_coeff_Vg_coeff, ← ENNReal.tsum_mul_right]
  rw [tsum_comm, tsum_prod']
  apply tsum_congr; intro T
  have hM : (∑' l : ℕ, R_coeff (qOfW w) (wCoeff (qOfW w) T) l * ENNReal.ofReal (1 : ℝ) ^ l) =
      ∑' U : PlaneForest, ENNReal.ofReal (tOfW w) ^ U.size * (f T U : ENNReal) := by
    change evalS (R_coeff (qOfW w) (wCoeff (qOfW w) T)) 1 = _
    have h1 := M_enn_eq_evalS_R_coeff hq0 hq1 T 1
    rw [qOfW_mul_one_sub (le_of_lt hw0) hw] at h1
    rw [← h1]
    unfold M_enn L_enn
    let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
      { toFun := fun ⟨_, U⟩ => U.1
        invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
        left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    simp only [ENNReal.ofReal_one, one_pow, one_mul, e, Equiv.coe_fn_mk]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [hM]; simp_rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro U
  rw [ENNReal.ofReal_mul (pow_nonneg ht0 _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow ht0, ENNReal.ofReal_natCast, pow_add]; ring

lemma tNg0_eq_double_tsum {g : PlaneForest → ℝ} (_hg0 : ∀ F, 0 ≤ g F)
    {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1 =
      ∑' p : PlaneForest × PlaneForest,
        ENNReal.ofReal ((tOfW w) ^ (p.1.size + p.2.size) * (f p.1 p.2 : ℝ) * sumRightIn g p.1) := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have ht0 := le_of_lt (tOfW_pos hw0)
  unfold evalS
  simp_rw [R_coeff_Ng_coeff, ← ENNReal.tsum_mul_right]
  rw [tsum_comm, tsum_prod']
  apply tsum_congr; intro T
  have hM : (∑' l : ℕ, R_coeff (qOfW w) (wCoeff (qOfW w) T) l * ENNReal.ofReal (1 : ℝ) ^ l) =
      ∑' U : PlaneForest, ENNReal.ofReal (tOfW w) ^ U.size * (f T U : ENNReal) := by
    change evalS (R_coeff (qOfW w) (wCoeff (qOfW w) T)) 1 = _
    have h1 := M_enn_eq_evalS_R_coeff hq0 hq1 T 1
    rw [qOfW_mul_one_sub (le_of_lt hw0) hw] at h1
    rw [← h1]
    unfold M_enn L_enn
    let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
      { toFun := fun ⟨_, U⟩ => U.1
        invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
        left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    simp only [ENNReal.ofReal_one, one_pow, one_mul, e, Equiv.coe_fn_mk]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [hM]; simp_rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro U
  rw [ENNReal.ofReal_mul (pow_nonneg ht0 _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow ht0, ENNReal.ofReal_natCast, pow_add]; ring

private lemma evalS_R_coeff_hb_id {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hs0 : 0 < s) (hqs : q * (1 + s) < 1) (a : ℕ → ENNReal)
    (hfin_a : evalS a (1 + s) ≠ ⊤) (hfin_R : evalS (R_coeff q a) (1 + s) ≠ ⊤)
    (hfin_R1 : evalS (R_coeff q a) 1 ≠ ⊤) :
    hFun (q * (1 - q)) s * (evalS (R_coeff q a) (1 + s)).toReal +
      bFun (q * (1 - q)) s * (evalS (R_coeff q a) 1).toReal =
      (evalS a (1 + s)).toReal := by
  have hlin := evalS_R_coeff_linear_id hq0 hq1 (by linarith : (0 : ℝ) ≤ 1 + s) hqs a hfin_a hfin_R hfin_R1
  have hsne : s ≠ 0 := ne_of_gt hs0
  apply mul_left_cancel₀ hsne
  have h1 : s * (hFun (q * (1 - q)) s * (evalS (R_coeff q a) (1 + s)).toReal +
      bFun (q * (1 - q)) s * (evalS (R_coeff q a) 1).toReal) =
      ((1 + s) - 1 - q * (1 - q) * (1 + s) ^ 2) * (evalS (R_coeff q a) (1 + s)).toReal +
      q * (1 - q) * (1 + s) * (evalS (R_coeff q a) 1).toReal := by
    unfold hFun bFun; field_simp [hsne]; ring
  rw [h1, hlin]; ring

private lemma size_mul_W_ser_ne_top {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    (∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (T.size : ℝ) * W_enn (qOfW w) T (3 / 2)) ≠ ⊤ := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hrho_pos : 0 < rhoDom := by unfold rhoDom; norm_num
  set τ : ℝ := tOfW w / rhoDom
  have hτ0 : 0 < τ := div_pos ht0 hrho_pos
  have hτ1 : τ < 1 := (div_lt_one hrho_pos).mpr ht_lt
  have hle_n : ∀ n : ℕ, (n : ℝ) * τ ^ n ≤ (1 - τ)⁻¹ := by
    intro n
    have hgeom : (1 - τ) * ∑ k ∈ Finset.range n, τ ^ k = 1 - τ ^ n := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_ge : (n : ℝ) * τ ^ n ≤ ∑ k ∈ Finset.range n, τ ^ k := by
      calc
        (n : ℝ) * τ ^ n = ∑ _k ∈ Finset.range n, τ ^ n := by simp
        _ ≤ ∑ k ∈ Finset.range n, τ ^ k := Finset.sum_le_sum fun k hk =>
            pow_le_pow_of_le_one (le_of_lt hτ0) (le_of_lt hτ1) (le_of_lt (Finset.mem_range.mp hk))
    have h1mt : 0 < 1 - τ := by linarith
    have hmul : (1 - τ) * ((n : ℝ) * τ ^ n) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt h1mt)
      rw [hgeom] at h2
      have := pow_nonneg (le_of_lt hτ0) n; linarith
    rw [← one_div, le_div_iff₀ h1mt]; linarith
  have hle_sum : (∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (T.size : ℝ) * W_enn (qOfW w) T (3 / 2)) ≤
      ENNReal.ofReal (1 - τ)⁻¹ * W_ser 1 qRho (3 / 2) := by
    rw [W_ser_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun T => ?_
    have hW_mono : W_enn (qOfW w) T (3 / 2) ≤ W_enn qRho T (3 / 2) := by
      unfold W_enn evalS wCoeff
      refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_right (tsum_le_tsum fun U =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (by
          rw [qOfW_mul_one_sub (le_of_lt hw0) (le_of_lt hw), qRho_mul_one_sub]; exact le_of_lt ht_lt)) _) zero_le) zero_le
    have hcoeff : ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (T.size : ℝ) ≤
        ENNReal.ofReal (1 - τ)⁻¹ * ENNReal.ofReal (1 * (qRho * (1 - qRho))) ^ T.size := by
      rw [one_mul, qRho_mul_one_sub, ← ENNReal.ofReal_pow (le_of_lt ht0),
          ← ENNReal.ofReal_pow (le_of_lt hrho_pos),
          ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt ht0) _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (tOfW w) ^ T.size = τ ^ T.size * rhoDom ^ T.size := by
        dsimp only [τ]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hrho_pos))]
      rw [hpow]
      have := mul_le_mul_of_nonneg_right (hle_n T.size) (pow_nonneg (le_of_lt hrho_pos) T.size)
      linarith
    calc
      ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (T.size : ℝ) * W_enn (qOfW w) T (3 / 2)
        ≤ (ENNReal.ofReal (1 - τ)⁻¹ * ENNReal.ofReal (1 * (qRho * (1 - qRho))) ^ T.size) * W_enn qRho T (3 / 2) :=
          mul_le_mul' hcoeff hW_mono
      _ = ENNReal.ofReal (1 - τ)⁻¹ * (ENNReal.ofReal (1 * (qRho * (1 - qRho))) ^ T.size * W_enn qRho T (3 / 2)) := by ring
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (W_ser_ne_top (w := 1 / 2) (by norm_num) (le_refl _) zero_le_one (le_refl _) (by norm_num) (le_refl _))) hle_sum

private lemma tsum_option_enn' {α : Type*} (f : Option α → ENNReal) :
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
    dsimp only; split_ifs with h
    · exact absurd h ho
    · rfl
  · intro o ho; simp only [Function.mem_support, ne_eq] at ho
    intro heq; subst heq; simp at ho

theorem tNg0_eq_mul_Vg {g : PlaneForest → ℝ} (hg0 : ∀ F, 0 ≤ g F) (hg1 : ∀ F, g F ≤ 1)
    {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    (evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1).toReal =
      w * (1 + w) ^ 2 * (evalS (Vg_coeff g w) (1 + w)).toReal := by
  have hq0 := qOfW_pos hw0 (le_of_lt hw)
  have hq1 := qOfW_lt_half (le_of_lt hw0) (le_of_lt hw)
  have ht0 := tOfW_pos hw0
  have hv_le : 1 + w ≤ 3 / 2 := by linarith
  have hv_pos : 0 < 1 + w := by linarith
  have hqv : qOfW w * (1 + w) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv_le (le_of_lt hq0))
      (qOfW_mul_three_halves_lt_one (le_of_lt hw0) (le_of_lt hw))
  have hfin_sz := size_mul_W_ser_ne_top hw0 hw
  have hV_ne_top : evalS (Vg_coeff g w) (3 / 2) ≠ ⊤ := by
    rw [evalS_Vg_coeff_eq]
    refine ne_top_of_le_ne_top hfin_sz (tsum_le_tsum fun T => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le) zero_le)
    have h1 := sumRightSib_eq_add g T
    have h2 := sumRightIn_nonneg hg0 T
    have h3 := sumRightSib_le_size hg1 T
    linarith
  have hN_ne_top : evalS (Ng_coeff g w) (3 / 2) ≠ ⊤ := by
    rw [evalS_Ng_coeff_eq]
    exact ne_top_of_le_ne_top hfin_sz (tsum_le_tsum fun T => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sumRightIn_le_size hg0 hg1 T)) zero_le) zero_le)
  have hN_v_ne_top : evalS (Ng_coeff g w) (1 + w) ≠ ⊤ :=
    ne_top_of_le_ne_top hN_ne_top (evalS_mono (le_of_lt hv_pos) hv_le)
  have hV_v_ne_top : evalS (Vg_coeff g w) (1 + w) ≠ ⊤ :=
    ne_top_of_le_ne_top hV_ne_top (evalS_mono (le_of_lt hv_pos) hv_le)
  have hRN_ne_top : evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w) ≠ ⊤ := by
    rw [evalS_R_coeff_eq hq0 hq1 (le_of_lt hv_pos) hqv]
    set C : ℝ := (1 + w) / w
    have hC0 : 0 ≤ C := div_nonneg (le_of_lt hv_pos) (le_of_lt hw0)
    have hbd : (∑' j : ℕ, Ng_coeff g w j * ENNReal.ofReal (K_kern (qOfW w) j (1 + w))) ≤
        ENNReal.ofReal C * evalS (Ng_coeff g w) (1 + w) := by
      unfold evalS; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j => ?_
      have hKj : K_kern (qOfW w) j (1 + w) ≤ C * (1 + w) ^ j := by
        have hl := K_kern_linear_id hq0 hq1 hqv j
        have hK1_nn : 0 ≤ qOfW w * (1 - qOfW w) * (1 + w) * K_kern (qOfW w) j 1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hq0) (by linarith)) (le_of_lt hv_pos))
            (K_kern_nonneg hq0 hq1 (by norm_num) (by linarith) j)
        have hlin : (1 + w) - 1 - qOfW w * (1 - qOfW w) * (1 + w) ^ 2 = w ^ 2 / (1 + w) := by
          rw [qOfW_mul_one_sub (le_of_lt hw0) (le_of_lt hw)]; unfold tOfW
          field_simp [ne_of_gt hv_pos]; ring
        rw [hlin] at hl
        have h1 : (w ^ 2 / (1 + w)) * K_kern (qOfW w) j (1 + w) ≤ w * (1 + w) ^ j := by linarith only [hl, hK1_nn]
        dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
        have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
        have h5 : (1 + w) * (w ^ 2 / (1 + w) * K_kern (qOfW w) j (1 + w)) = w * (K_kern (qOfW w) j (1 + w) * w) := by
          field_simp [ne_of_gt hv_pos]
        rw [h5] at h4
        exact le_of_mul_le_mul_left (show w * (K_kern (qOfW w) j (1 + w) * w) ≤ w * ((1 + w) * (1 + w) ^ j) by linarith only [h4]) hw0
      calc
        Ng_coeff g w j * ENNReal.ofReal (K_kern (qOfW w) j (1 + w))
          ≤ Ng_coeff g w j * ENNReal.ofReal (C * (1 + w) ^ j) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hKj) zero_le
        _ = ENNReal.ofReal C * (Ng_coeff g w j * ENNReal.ofReal (1 + w) ^ j) := by
            rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow (le_of_lt hv_pos)]; ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN_v_ne_top) hbd
  have hRN0_ne_top : evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hRN_ne_top (evalS_mono zero_le_one (by linarith))
  have hNg_rec : evalS (Ng_coeff g w) (1 + w) =
      ENNReal.ofReal (tOfW w) * W_ser 1 (qOfW w) (1 + w) * evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w) +
      ENNReal.ofReal (tOfW w) * A_ser 1 (qOfW w) (1 + w) * (evalS (Vg_coeff g w) (1 + w) + evalS (Ng_coeff g w) (1 + w)) := by
    have hnil : ENNReal.ofReal (tOfW w) ^ (forestAppendEquiv none).size *
        ENNReal.ofReal (sumRightIn g (forestAppendEquiv none)) * W_enn (qOfW w) (forestAppendEquiv none) (1 + w) = 0 := by
      simp [forestAppendEquiv, sumRightIn]
    have hsplit : ∀ L C : PlaneForest,
        ENNReal.ofReal (tOfW w) ^ (forestAppendEquiv (some (L, C))).size *
          ENNReal.ofReal (sumRightIn g (forestAppendEquiv (some (L, C)))) *
          W_enn (qOfW w) (forestAppendEquiv (some (L, C))) (1 + w) =
        ENNReal.ofReal (tOfW w) *
          (ENNReal.ofReal (tOfW w) ^ L.size * ENNReal.ofReal (sumRightIn g L) * evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) *
          (ENNReal.ofReal (tOfW w) ^ C.size * W_enn (qOfW w) C (1 + w)) +
        ENNReal.ofReal (tOfW w) *
          (ENNReal.ofReal (tOfW w) ^ L.size * evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) *
          (ENNReal.ofReal (tOfW w) ^ C.size * (ENNReal.ofReal (sumRightRoot g C) + ENNReal.ofReal (sumRightIn g C)) * W_enn (qOfW w) C (1 + w)) := by
      intro L C
      change ENNReal.ofReal (tOfW w) ^ (L.appendNode C).size * ENNReal.ofReal (sumRightIn g (L.appendNode C)) *
        W_enn (qOfW w) (L.appendNode C) (1 + w) = _
      rw [PlaneForest.size_appendNode, sumRightIn_appendNode, W_enn_appendNode hq0 hq1,
          ENNReal.ofReal_add (add_nonneg (sumRightIn_nonneg hg0 L) (sumRightRoot_nonneg hg0 C)) (sumRightIn_nonneg hg0 C),
          ENNReal.ofReal_add (sumRightIn_nonneg hg0 L) (sumRightRoot_nonneg hg0 C),
          pow_add, pow_add, pow_one]
      ring
    have hW_eq : (∑' C : PlaneForest, ENNReal.ofReal (tOfW w) ^ C.size * W_enn (qOfW w) C (1 + w)) =
        W_ser 1 (qOfW w) (1 + w) := by
      rw [W_ser_eq_tsum]; apply tsum_congr; intro C
      rw [one_mul, qOfW_mul_one_sub (le_of_lt hw0) (le_of_lt hw)]
    have hRN_eq : (∑' L : PlaneForest, ENNReal.ofReal (tOfW w) ^ L.size * ENNReal.ofReal (sumRightIn g L) *
        evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) =
        evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w) := by
      unfold evalS
      simp_rw [R_coeff_Ng_coeff, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      apply tsum_congr; intro L; simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    have hA_eq : (∑' L : PlaneForest, ENNReal.ofReal (tOfW w) ^ L.size * evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) =
        A_ser 1 (qOfW w) (1 + w) := by
      rw [A_ser_eq_tsum hq0 hq1]; apply tsum_congr; intro L
      rw [one_mul, M_enn_eq_evalS_R_coeff hq0 hq1, qOfW_mul_one_sub (le_of_lt hw0) (le_of_lt hw)]
    have hVN_eq : (∑' C : PlaneForest, ENNReal.ofReal (tOfW w) ^ C.size *
        (ENNReal.ofReal (sumRightRoot g C) + ENNReal.ofReal (sumRightIn g C)) * W_enn (qOfW w) C (1 + w)) =
        evalS (Vg_coeff g w) (1 + w) + evalS (Ng_coeff g w) (1 + w) := by
      rw [evalS_Vg_coeff_eq, evalS_Ng_coeff_eq, ← tsum_add]
      apply tsum_congr; intro C; ring
    calc evalS (Ng_coeff g w) (1 + w)
      _ = ∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightIn g T) * W_enn (qOfW w) T (1 + w) :=
          evalS_Ng_coeff_eq g w (1 + w)
      _ = ∑' p : PlaneForest × PlaneForest,
            ENNReal.ofReal (tOfW w) ^ (forestAppendEquiv (some p)).size *
            ENNReal.ofReal (sumRightIn g (forestAppendEquiv (some p))) *
            W_enn (qOfW w) (forestAppendEquiv (some p)) (1 + w) := by
          rw [← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn', hnil, zero_add]
      _ = (∑' L : PlaneForest, ∑' C : PlaneForest,
            ENNReal.ofReal (tOfW w) *
              (ENNReal.ofReal (tOfW w) ^ L.size * ENNReal.ofReal (sumRightIn g L) * evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) *
              (ENNReal.ofReal (tOfW w) ^ C.size * W_enn (qOfW w) C (1 + w))) +
          (∑' L : PlaneForest, ∑' C : PlaneForest,
            ENNReal.ofReal (tOfW w) *
              (ENNReal.ofReal (tOfW w) ^ L.size * evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + w)) *
              (ENNReal.ofReal (tOfW w) ^ C.size * (ENNReal.ofReal (sumRightRoot g C) + ENNReal.ofReal (sumRightIn g C)) * W_enn (qOfW w) C (1 + w))) := by
          rw [tsum_prod']; simp_rw [hsplit]; rw [tsum_congr fun L => tsum_add, tsum_add]
      _ = ENNReal.ofReal (tOfW w) * W_ser 1 (qOfW w) (1 + w) * evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w) +
          ENNReal.ofReal (tOfW w) * A_ser 1 (qOfW w) (1 + w) * (evalS (Vg_coeff g w) (1 + w) + evalS (Ng_coeff g w) (1 + w)) := by
          congr 1
          · simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            rw [ENNReal.tsum_mul_left, hW_eq, hRN_eq]; ring
          · simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            rw [ENNReal.tsum_mul_left, hA_eq, hVN_eq]
  have hNg_re : (evalS (Ng_coeff g w) (1 + w)).toReal =
      tOfW w * W_re 1 w (1 + w) * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w)).toReal +
      tOfW w * A_re 1 w (1 + w) * ((evalS (Vg_coeff g w) (1 + w)).toReal + (evalS (Ng_coeff g w) (1 + w)).toReal) := by
    have hW_fin := W_ser_ne_top hw0 (le_of_lt hw) zero_le_one (le_refl _) (le_of_lt hv_pos) hv_le
    have hA_fin := A_ser_ne_top hw0 (le_of_lt hw) zero_le_one (le_refl _) (le_of_lt hv_pos) hv_le
    have h1 := congrArg ENNReal.toReal hNg_rec
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_fin) hRN_ne_top)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin) (ENNReal.add_ne_top.mpr ⟨hV_v_ne_top, hN_v_ne_top⟩)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_add hV_v_ne_top hN_v_ne_top, ENNReal.toReal_ofReal (le_of_lt ht0)] at h1
    exact h1
  have hlin := evalS_R_coeff_hb_id hq0 hq1 hw0 hqv (Ng_coeff g w) hN_v_ne_top hRN_ne_top hRN0_ne_top
  rw [qOfW_mul_one_sub (le_of_lt hw0) (le_of_lt hw), hFun_at_w hw0, bFun_at_w hw0] at hlin
  have hex := domino_exact_one hw0 (le_of_lt hw)
  rw [hex.2.1, hex.2.2] at hNg_re
  have ht_mul_A : tOfW w * (1 + w) ^ 2 = w / (1 + w) := by
    unfold tOfW; field_simp [ne_of_gt hv_pos]
  have ht_mul_W : tOfW w * (1 + w) = w / (1 + w) ^ 2 := by
    unfold tOfW; field_simp [ne_of_gt hv_pos]
  rw [ht_mul_A, ht_mul_W] at hNg_re
  have hmult := congrArg (fun x => (1 + w) * x) hNg_re
  have hsimp : (1 + w) * (evalS (Ng_coeff g w) (1 + w)).toReal =
      (w / (1 + w)) * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w)).toReal +
      w * ((evalS (Vg_coeff g w) (1 + w)).toReal + (evalS (Ng_coeff g w) (1 + w)).toReal) := by
    have h1 : (1 + w) * (w / (1 + w) ^ 2 * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w)).toReal +
        w / (1 + w) * ((evalS (Vg_coeff g w) (1 + w)).toReal + (evalS (Ng_coeff g w) (1 + w)).toReal)) =
        (w / (1 + w)) * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) (1 + w)).toReal +
        w * ((evalS (Vg_coeff g w) (1 + w)).toReal + (evalS (Ng_coeff g w) (1 + w)).toReal) := by
      field_simp [ne_of_gt hv_pos]
    linarith only [hmult, h1]
  have hcancel : (1 / (1 + w) ^ 2) * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1).toReal =
      w * (evalS (Vg_coeff g w) (1 + w)).toReal := by
    linarith only [hsimp, hlin]
  have hfin_eq := congrArg (fun x => (1 + w) ^ 2 * x) hcancel
  have hlhs : (1 + w) ^ 2 * (1 / (1 + w) ^ 2 * (evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1).toReal) =
      (evalS (R_coeff (qOfW w) (Ng_coeff g w)) 1).toReal := by
    field_simp [ne_of_gt hv_pos]
  linarith only [hfin_eq, hlhs]


noncomputable def Vexp_re (lam w v : ℝ) : ℝ :=
  (evalS (Vg_coeff (fun F => lam ^ F.size) w) v).toReal

noncomputable def tVexp_re (lam w v : ℝ) : ℝ :=
  (evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) v).toReal

noncomputable def tV0_re (lam w : ℝ) : ℝ := tVexp_re lam w 1

noncomputable def g_re (lam w v : ℝ) : ℝ := lam * tOfW w * W_re lam w v

lemma Vexp_ne_top {lam w v : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hw0 : 0 < w) (hw : w ≤ 1 / 2) (_hv0 : 0 ≤ v) (hv : v ≤ 3 / 2) :
    evalS (Vg_coeff (fun F => lam ^ F.size) w) v ≠ ⊤ := by
  rw [evalS_Vg_coeff_eq]
  have hle : (∑' T : PlaneForest, ENNReal.ofReal (tOfW w) ^ T.size *
      ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) T) * W_enn (qOfW w) T v) ≤
      ENNReal.ofReal (1 - lam)⁻¹ * W_ser 1 (qOfW w) (3 / 2) := by
    rw [W_ser_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun T => ?_
    rw [one_mul, qOfW_mul_one_sub (le_of_lt hw0) hw]
    have hW_le : W_enn (qOfW w) T v ≤ W_enn (qOfW w) T (3 / 2) := by
      unfold W_enn evalS
      exact tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hv) k) zero_le
    calc
      ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) T) * W_enn (qOfW w) T v
        ≤ ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (1 - lam)⁻¹ * W_enn (qOfW w) T (3 / 2) :=
          mul_le_mul' (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sumRightRoot_exp_le hlam0 hlam1 T)) zero_le) hW_le
      _ = ENNReal.ofReal (1 - lam)⁻¹ * (ENNReal.ofReal (tOfW w) ^ T.size * W_enn (qOfW w) T (3 / 2)) := by ring
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (W_ser_ne_top hw0 hw zero_le_one (le_refl _) (by norm_num) (le_refl _))) hle

lemma lem_Vexp_fe {lam w s : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hw0 : 0 < w) (hw : w ≤ 1 / 2) (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    Vexp_re lam w (1 + s) = W_re 1 w (1 + s) - 1 + g_re lam w (1 + s) * tVexp_re lam w (1 + s) ∧
    (hFun (tOfW w) s - g_re lam w (1 + s)) * tVexp_re lam w (1 + s) =
      (W_re 1 w (1 + s) - 1) - bFun (tOfW w) s * tV0_re lam w := by
  have hq0 := qOfW_pos hw0 hw
  have hq1 := qOfW_lt_half (le_of_lt hw0) hw
  have ht0 := tOfW_pos hw0
  have hv0 : 0 ≤ 1 + s := by linarith
  have hv_le : 1 + s ≤ 3 / 2 := by linarith
  have hV_fin := Vexp_ne_top hlam0 hlam1 hw0 hw hv0 hv_le
  have hW1_fin := W_ser_ne_top hw0 hw zero_le_one (le_refl _) hv0 hv_le
  have hWl_fin := W_ser_ne_top hw0 hw hlam0 (le_of_lt hlam1) hv0 hv_le
  have hRV_fin : evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) (1 + s) ≠ ⊤ := by
    have hle : evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) (1 + s) ≤
        ENNReal.ofReal (1 - lam)⁻¹ * A_ser 1 (qOfW w) (1 + s) := by
      unfold A_ser evalS; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun l => ?_
      rw [R_coeff_Vg_coeff, R_coeff_W_coeff, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun T => ?_
      rw [one_mul, qOfW_mul_one_sub (le_of_lt hw0) hw]
      have h1 := ENNReal.ofReal_le_ofReal (sumRightRoot_exp_le hlam0 hlam1 T)
      calc
        ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) T) *
            R_coeff (qOfW w) (wCoeff (qOfW w) T) l * ENNReal.ofReal (1 + s) ^ l
          ≤ ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (1 - lam)⁻¹ *
            R_coeff (qOfW w) (wCoeff (qOfW w) T) l * ENNReal.ofReal (1 + s) ^ l := by
              gcongr
        _ = ENNReal.ofReal (1 - lam)⁻¹ * (ENNReal.ofReal (tOfW w) ^ T.size *
            R_coeff (qOfW w) (wCoeff (qOfW w) T) l * ENNReal.ofReal (1 + s) ^ l) := by ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (A_ser_ne_top hw0 hw zero_le_one (le_refl _) hv0 hv_le)) hle
  have hrec_enn : 1 + evalS (Vg_coeff (fun F => lam ^ F.size) w) (1 + s) =
      W_ser 1 (qOfW w) (1 + s) +
      ENNReal.ofReal (lam * tOfW w) * W_ser lam (qOfW w) (1 + s) *
        evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) (1 + s) := by
    have hV_split : evalS (Vg_coeff (fun F => lam ^ F.size) w) (1 + s) =
        (∑' L : PlaneForest, ∑' C : PlaneForest,
          ENNReal.ofReal (tOfW w) ^ (L.size + 1 + C.size) *
            evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + s) * W_enn (qOfW w) C (1 + s)) +
        ENNReal.ofReal (lam * tOfW w) * W_ser lam (qOfW w) (1 + s) *
          evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) (1 + s) := by
      rw [evalS_Vg_coeff_eq, ← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn']
      have hnil : ENNReal.ofReal (tOfW w) ^ (forestAppendEquiv none).size *
          ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) (forestAppendEquiv none)) *
          W_enn (qOfW w) (forestAppendEquiv none) (1 + s) = 0 := by
        simp [forestAppendEquiv, sumRightRoot]
      rw [hnil, zero_add, tsum_prod']
      have hstep : ∀ L C : PlaneForest,
          ENNReal.ofReal (tOfW w) ^ (forestAppendEquiv (some (L, C))).size *
            ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) (forestAppendEquiv (some (L, C)))) *
            W_enn (qOfW w) (forestAppendEquiv (some (L, C))) (1 + s) =
          (ENNReal.ofReal (tOfW w) ^ (L.size + 1 + C.size) *
            evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + s) * W_enn (qOfW w) C (1 + s)) +
          ENNReal.ofReal (lam * tOfW w) *
            (ENNReal.ofReal (tOfW w) ^ L.size * ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) L) *
              evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + s)) *
            (ENNReal.ofReal (lam * tOfW w) ^ C.size * W_enn (qOfW w) C (1 + s)) := by
        intro L C
        change ENNReal.ofReal (tOfW w) ^ (L.appendNode C).size *
          ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) (L.appendNode C)) *
          W_enn (qOfW w) (L.appendNode C) (1 + s) = _
        rw [PlaneForest.size_appendNode, sumRightRoot_exp_appendNode, W_enn_appendNode hq0 hq1,
            ENNReal.ofReal_add zero_le_one (mul_nonneg (pow_nonneg hlam0 _) (sumRightRoot_nonneg (fun _ => pow_nonneg hlam0 _) L)),
            ENNReal.ofReal_one, ENNReal.ofReal_mul (pow_nonneg hlam0 _),
            ENNReal.ofReal_pow hlam0, ENNReal.ofReal_mul hlam0, mul_pow,
            pow_add, pow_add, pow_one, pow_add, pow_one]
        ring
      simp_rw [hstep]
      rw [tsum_congr fun L => tsum_add, tsum_add]
      congr 1
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_mul_left]
      have hWl_eq : (∑' C : PlaneForest, ENNReal.ofReal (lam * tOfW w) ^ C.size * W_enn (qOfW w) C (1 + s)) =
          W_ser lam (qOfW w) (1 + s) := by
        rw [W_ser_eq_tsum]; apply tsum_congr; intro C
        rw [qOfW_mul_one_sub (le_of_lt hw0) hw]
      have hRV_eq : (∑' L : PlaneForest, ENNReal.ofReal (tOfW w) ^ L.size *
          ENNReal.ofReal (sumRightRoot (fun F => lam ^ F.size) L) *
          evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + s)) =
          evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) (1 + s) := by
        unfold evalS
        simp_rw [R_coeff_Vg_coeff, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        apply tsum_congr; intro L; simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      rw [hWl_eq, hRV_eq]; ring
    have hW1_split : W_ser 1 (qOfW w) (1 + s) =
        1 + ∑' L : PlaneForest, ∑' C : PlaneForest,
          ENNReal.ofReal (tOfW w) ^ (L.size + 1 + C.size) *
            evalS (R_coeff (qOfW w) (wCoeff (qOfW w) L)) (1 + s) * W_enn (qOfW w) C (1 + s) := by
      rw [W_ser_eq_tsum, ← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn']
      congr 1
      · simp [forestAppendEquiv, W_enn_nil]
      · rw [tsum_prod']; apply tsum_congr; intro L; apply tsum_congr; intro C
        change ENNReal.ofReal (1 * (qOfW w * (1 - qOfW w))) ^ (L.appendNode C).size *
          W_enn (qOfW w) (L.appendNode C) (1 + s) = _
        rw [one_mul, qOfW_mul_one_sub (le_of_lt hw0) hw, PlaneForest.size_appendNode, W_enn_appendNode hq0 hq1]
        ring
    rw [hV_split, hW1_split, add_assoc]
  have h1 : 1 + Vexp_re lam w (1 + s) = W_re 1 w (1 + s) + g_re lam w (1 + s) * tVexp_re lam w (1 + s) := by
    have hto := congrArg ENNReal.toReal hrec_enn
    rw [ENNReal.toReal_add ENNReal.one_ne_top hV_fin,
        ENNReal.toReal_add hW1_fin (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWl_fin) hRV_fin),
        ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hlam0 (le_of_lt ht0))] at hto
    exact hto
  have hqs : qOfW w * (1 + s) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv_le (le_of_lt hq0))
      (qOfW_mul_three_halves_lt_one (le_of_lt hw0) hw)
  have hRV1_fin : evalS (R_coeff (qOfW w) (Vg_coeff (fun F => lam ^ F.size) w)) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hRV_fin (evalS_mono zero_le_one (by linarith))
  have hlin := evalS_R_coeff_hb_id hq0 hq1 hs0 hqs (Vg_coeff (fun F => lam ^ F.size) w) hV_fin hRV_fin hRV1_fin
  rw [qOfW_mul_one_sub (le_of_lt hw0) hw] at hlin
  change hFun (tOfW w) s * tVexp_re lam w (1 + s) + bFun (tOfW w) s * tV0_re lam w = Vexp_re lam w (1 + s) at hlin
  exact ⟨by linarith only [h1], by linarith only [h1, hlin]⟩

lemma continuousOn_D_tV0_W {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ContinuousOn (fun w => D_re lam w) (Set.Ioc 0 (1 / 2)) ∧
    ContinuousOn (fun w => tV0_re lam w) (Set.Ioc 0 (1 / 2)) ∧
    ContinuousOn (fun w => W_re lam w (1 + w)) (Set.Ioc 0 (1 / 2)) := by
  have ht_cont : ContinuousOn tOfW (Set.Ioc 0 (1 / 2)) := by
    unfold tOfW
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 3)
      (fun w hw => pow_ne_zero 3 (by linarith [hw.1]))
  have hD_cont : ContinuousOn (fun w => D_re lam w) (Set.Ioc 0 (1 / 2)) := by
    have heq : Set.EqOn (fun w => D_re lam w)
        (fun w => ∑' n : ℕ, domCoeff (fun p => lam ^ p.1.size) n * (tOfW w) ^ n) (Set.Ioc 0 (1 / 2)) := by
      intro w hw
      have hq0 := qOfW_pos hw.1 hw.2; have hq1 := qOfW_lt_half (le_of_lt hw.1) hw.2
      have ht0 := le_of_lt (tOfW_pos hw.1)
      have hsum_n : Summable (fun n : ℕ => domCoeff (fun p => lam ^ p.1.size) n * (tOfW w) ^ n) := by
        refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg (fun p => pow_nonneg hlam0 _) n) (pow_nonneg ht0 n))
          (fun n => ?_) summable_dDom_rho.1
        have h1 := domCoeff_le_mul_dDom (ψ := fun p => lam ^ p.1.size) (M := 1)
          (fun p => pow_le_one₀ hlam0 (le_of_lt hlam1)) n
        rw [one_mul] at h1
        exact mul_le_mul h1 (pow_le_pow_left₀ ht0 (tOfW_le_rho (le_of_lt hw.1) hw.2) n) (pow_nonneg ht0 n) (dDom_nonneg n)
      have hdom := domCoeff_tsum_real (fun p => pow_nonneg hlam0 _) ht0 hsum_n
      have hD_enn := D_ser_eq_double_tsum hq0 hq1 hlam0
      have hD_eq : D_ser lam (qOfW w) = ENNReal.ofReal (∑' n : ℕ, domCoeff (fun p => lam ^ p.1.size) n * (tOfW w) ^ n) := by
        rw [hD_enn, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg (fun p => pow_nonneg hlam0 _) n) (pow_nonneg ht0 n)) hsum_n,
            ← domCoeff_tsum_enn (fun p => pow_nonneg hlam0 _) ht0]
        apply tsum_congr; intro p
        rw [qOfW_mul_one_sub (le_of_lt hw.1) hw.2,
            ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _)),
            ENNReal.ofReal_mul (pow_nonneg ht0 _), ENNReal.ofReal_pow ht0,
            ENNReal.ofReal_pow hlam0, ENNReal.ofReal_natCast]; ring
      dsimp only; unfold D_re
      rw [hD_eq, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg (fun p => pow_nonneg hlam0 _) n) (pow_nonneg ht0 n))]
    refine (continuousOn_tsum (fun n => continuousOn_const.mul (ht_cont.pow n)) summable_dDom_rho.1 (fun n w hw => ?_)).congr heq
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (domCoeff_nonneg (fun p => pow_nonneg hlam0 _) n),
        abs_of_nonneg (le_of_lt (tOfW_pos hw.1))]
    have h1 := domCoeff_le_mul_dDom (ψ := fun p => lam ^ p.1.size) (M := 1)
      (fun p => pow_le_one₀ hlam0 (le_of_lt hlam1)) n
    rw [one_mul] at h1
    exact mul_le_mul h1 (pow_le_pow_left₀ (le_of_lt (tOfW_pos hw.1)) (tOfW_le_rho (le_of_lt hw.1) hw.2) n)
      (pow_nonneg (le_of_lt (tOfW_pos hw.1)) n) (dDom_nonneg n)
  have htV0_cont : ContinuousOn (fun w => tV0_re lam w) (Set.Ioc 0 (1 / 2)) := by
    let ψV : PlaneForest × PlaneForest → ℝ := fun p => sumRightRoot (fun F => lam ^ F.size) p.1
    have hψV0 : ∀ p, 0 ≤ ψV p := fun p => sumRightRoot_nonneg (fun F => pow_nonneg hlam0 _) p.1
    have hψVle : ∀ p, ψV p ≤ (1 - lam)⁻¹ := fun p => sumRightRoot_exp_le hlam0 hlam1 p.1
    have hM_nn : 0 ≤ (1 - lam)⁻¹ := inv_nonneg.mpr (by linarith)
    have heq : Set.EqOn (fun w => tV0_re lam w)
        (fun w => ∑' n : ℕ, domCoeff ψV n * (tOfW w) ^ n) (Set.Ioc 0 (1 / 2)) := by
      intro w hw
      have ht0 := le_of_lt (tOfW_pos hw.1)
      have hsum_n : Summable (fun n : ℕ => domCoeff ψV n * (tOfW w) ^ n) := by
        refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg ht0 n))
          (fun n => ?_) (summable_dDom_rho.1.mul_left (1 - lam)⁻¹)
        have h1 := domCoeff_le_mul_dDom hψVle n
        have h2 := mul_le_mul h1 (pow_le_pow_left₀ ht0 (tOfW_le_rho (le_of_lt hw.1) hw.2) n)
          (pow_nonneg ht0 n) (mul_nonneg hM_nn (dDom_nonneg n))
        linarith
      have h1 := tVg0_eq_double_tsum (g := fun F => lam ^ F.size) (fun F => pow_nonneg hlam0 _) hw.1 hw.2
      rw [domCoeff_tsum_enn hψV0 ht0,
          ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg ht0 n)) hsum_n] at h1
      dsimp only; unfold tV0_re tVexp_re
      rw [h1, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg ht0 n))]
    refine (continuousOn_tsum (fun n => continuousOn_const.mul (ht_cont.pow n))
      (summable_dDom_rho.1.mul_left (1 - lam)⁻¹) (fun n w hw => ?_)).congr heq
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (domCoeff_nonneg hψV0 n), abs_of_nonneg (le_of_lt (tOfW_pos hw.1))]
    have h1 := domCoeff_le_mul_dDom hψVle n
    have h2 := mul_le_mul h1 (pow_le_pow_left₀ (le_of_lt (tOfW_pos hw.1)) (tOfW_le_rho (le_of_lt hw.1) hw.2) n)
      (pow_nonneg (le_of_lt (tOfW_pos hw.1)) n) (mul_nonneg hM_nn (dDom_nonneg n))
    linarith
  have hW_cont : ContinuousOn (fun w => W_re lam w (1 + w)) (Set.Ioc 0 (1 / 2)) := by
    let term : PlaneForest × PlaneForest → ℝ → ℝ := fun p w =>
      (lam * tOfW w) ^ p.1.size * (tOfW w) ^ p.2.size * (fBlue p.1 p.2 : ℝ) * (1 + w) ^ p.2.length
    have hterm_nn : ∀ p w, w ∈ Set.Ioc (0 : ℝ) (1 / 2) → 0 ≤ term p w := fun p w hw => by
      dsimp only [term]; have ht0 := le_of_lt (tOfW_pos hw.1); have h1w : 0 ≤ 1 + w := by linarith [hw.1]
      positivity
    have hW_enn_eq : ∀ w, w ∈ Set.Ioc (0 : ℝ) (1 / 2) →
        W_ser lam (qOfW w) (1 + w) = ∑' p : PlaneForest × PlaneForest, ENNReal.ofReal (term p w) := by
      intro w hw
      have ht0 := le_of_lt (tOfW_pos hw.1); have h1w : 0 ≤ 1 + w := by linarith [hw.1]
      rw [W_ser_eq_tsum, tsum_prod']
      apply tsum_congr; intro T
      rw [qOfW_mul_one_sub (le_of_lt hw.1) hw.2]
      have hW_T : W_enn (qOfW w) T (1 + w) =
          ∑' U : PlaneForest, ENNReal.ofReal (tOfW w) ^ U.size * (fBlue T U : ENNReal) * ENNReal.ofReal (1 + w) ^ U.length := by
        unfold W_enn evalS wCoeff
        let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
          { toFun := fun ⟨_, U⟩ => U.1
            invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
            left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.tsum_eq e, tsum_sigma']
        apply tsum_congr; intro k
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr; rintro ⟨U, hU⟩
        dsimp only [e, Equiv.coe_fn_mk]
        rw [qOfW_mul_one_sub (le_of_lt hw.1) hw.2, hU]
      rw [hW_T, ← ENNReal.tsum_mul_left]
      apply tsum_congr; intro U
      dsimp only [term]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hlam0 ht0) _) (pow_nonneg ht0 _)) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (mul_nonneg hlam0 ht0) _) (pow_nonneg ht0 _)),
          ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hlam0 ht0) _),
          ENNReal.ofReal_pow (mul_nonneg hlam0 ht0), ENNReal.ofReal_pow ht0,
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow h1w]; ring
    have hsum_half : Summable (fun p : PlaneForest × PlaneForest => term p (1 / 2)) := by
      have hfin := W_ser_ne_top (w := 1 / 2) (lam := lam) (v := 3 / 2)
        (by norm_num) (le_refl _) hlam0 (le_of_lt hlam1) (by norm_num) (le_refl _)
      have heq := hW_enn_eq (1 / 2) ⟨by norm_num, le_refl _⟩
      have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h12] at heq
      refine summable_of_sum_le (fun p => hterm_nn p (1 / 2) ⟨by norm_num, le_refl _⟩)
        (c := (W_ser lam (qOfW (1 / 2)) (3 / 2)).toReal) (fun s => ?_)
      have hle : ∑ p ∈ s, ENNReal.ofReal (term p (1 / 2)) ≤ W_ser lam (qOfW (1 / 2)) (3 / 2) := by
        rw [heq]; exact sum_le_tsum _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hterm_nn p (1 / 2) ⟨by norm_num, le_refl _⟩)] at hle
      have hto := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ => hterm_nn p (1 / 2) ⟨by norm_num, le_refl _⟩)] at hto
    have ht12 : 0 ≤ tOfW (1 / 2) := by rw [tOfW_half]; unfold rhoDom; norm_num
    have hterm_le_half : ∀ p w, w ∈ Set.Ioc (0 : ℝ) (1 / 2) → term p w ≤ term p (1 / 2) := by
      intro p w hw
      dsimp only [term]
      have ht_le : tOfW w ≤ tOfW (1 / 2) := by rw [tOfW_half]; exact tOfW_le_rho (le_of_lt hw.1) hw.2
      have ht0 := le_of_lt (tOfW_pos hw.1)
      have h1 : (lam * tOfW w) ^ p.1.size ≤ (lam * tOfW (1 / 2)) ^ p.1.size :=
        pow_le_pow_left₀ (mul_nonneg hlam0 ht0) (mul_le_mul_of_nonneg_left ht_le hlam0) _
      have h2 : (tOfW w) ^ p.2.size ≤ (tOfW (1 / 2)) ^ p.2.size := pow_le_pow_left₀ ht0 ht_le _
      have h3 : (1 + w) ^ p.2.length ≤ (1 + (1 / 2 : ℝ)) ^ p.2.length :=
        pow_le_pow_left₀ (by linarith [hw.1]) (by linarith [hw.2]) _
      have h4 : 0 ≤ (lam * tOfW (1 / 2)) ^ p.1.size * (tOfW (1 / 2)) ^ p.2.size * (fBlue p.1 p.2 : ℝ) := by positivity
      have h5 : 0 ≤ (1 + w) ^ p.2.length := pow_nonneg (by linarith [hw.1]) _
      have h6 : (lam * tOfW w) ^ p.1.size * (tOfW w) ^ p.2.size * (fBlue p.1 p.2 : ℝ) ≤
          (lam * tOfW (1 / 2)) ^ p.1.size * (tOfW (1 / 2)) ^ p.2.size * (fBlue p.1 p.2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (pow_nonneg ht0 _) (by positivity)) (Nat.cast_nonneg _)
      exact mul_le_mul h6 h3 h5 h4
    have hW_eq_tsum : Set.EqOn (fun w => W_re lam w (1 + w))
        (fun w => ∑' p : PlaneForest × PlaneForest, term p w) (Set.Ioc 0 (1 / 2)) := by
      intro w hw
      have hsum_w : Summable (fun p => term p w) :=
        Summable.of_nonneg_of_le (fun p => hterm_nn p w hw) (fun p => hterm_le_half p w hw) hsum_half
      dsimp only; unfold W_re
      rw [hW_enn_eq w hw, ← ENNReal.ofReal_tsum_of_nonneg (fun p => hterm_nn p w hw) hsum_w,
          ENNReal.toReal_ofReal (tsum_nonneg fun p => hterm_nn p w hw)]
    refine (continuousOn_tsum (fun p =>
      (((continuousOn_const.mul ht_cont).pow p.1.size).mul (ht_cont.pow p.2.size)).mul
        continuousOn_const |>.mul ((continuousOn_const.add continuousOn_id).pow p.2.length))
      hsum_half (fun p w hw => ?_)).congr hW_eq_tsum
    change ‖term p w‖ ≤ term p (1 / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn p w hw)]
    exact hterm_le_half p w hw
  exact ⟨hD_cont, htV0_cont, hW_cont⟩

private lemma D_re_deriv_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    ∃ dD : ℝ, HasDerivAt (fun x => D_re lam x) dD w ∧ 0 ≤ dD ∧ dD ≤ 2 * (1 + w) ^ 2 * (1 - 2 * w) := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  have hpow := hasDerivAt_powser_dom (c := domCoeff (fun q => lam ^ q.1.size)) (M := 1) (k := 0)
    (domCoeff_nonneg fun q => pow_nonneg (le_of_lt hlam0) _)
    (fun n => by
      rw [pow_zero, mul_one, one_mul]
      have h1 := domCoeff_le_mul_dDom (ψ := fun q => lam ^ q.1.size) (M := 1)
        (fun q => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) n
      linarith) ht0 ht_lt
  have hcomp := hpow.2.2.comp w (hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w))
  have hEq : (fun x : ℝ => ∑' n : ℕ, domCoeff (fun q => lam ^ q.1.size) n * (tOfW x) ^ n) =ᶠ[nhds w]
      (fun x => D_re lam x) := by
    filter_upwards [Ioo_mem_nhds hw0 hw] with x hx
    have hq0 := qOfW_pos hx.1 (le_of_lt hx.2); have hq1 := qOfW_lt_half (le_of_lt hx.1) (le_of_lt hx.2)
    have htx0 := le_of_lt (tOfW_pos hx.1)
    have hsum_x : Summable (fun n : ℕ => domCoeff (fun q => lam ^ q.1.size) n * (tOfW x) ^ n) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg (fun q => pow_nonneg (le_of_lt hlam0) _) n) (pow_nonneg htx0 n))
        (fun n => ?_) summable_dDom_rho.1
      have h1 := domCoeff_le_mul_dDom (ψ := fun q => lam ^ q.1.size) (M := 1)
        (fun q => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) n
      rw [one_mul] at h1
      exact mul_le_mul h1 (pow_le_pow_left₀ htx0 (tOfW_le_rho (le_of_lt hx.1) (le_of_lt hx.2)) n) (pow_nonneg htx0 n) (dDom_nonneg n)
    have hD_enn := D_ser_eq_double_tsum hq0 hq1 (le_of_lt hlam0)
    have hD_eq_x : D_ser lam (qOfW x) = ENNReal.ofReal (∑' n : ℕ, domCoeff (fun q => lam ^ q.1.size) n * (tOfW x) ^ n) := by
      rw [hD_enn, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg (fun q => pow_nonneg (le_of_lt hlam0) _) n) (pow_nonneg htx0 n)) hsum_x,
          ← domCoeff_tsum_enn (fun q => pow_nonneg (le_of_lt hlam0) _) htx0]
      apply tsum_congr; intro q
      rw [qOfW_mul_one_sub (le_of_lt hx.1) (le_of_lt hx.2),
          ENNReal.ofReal_mul (mul_nonneg (pow_nonneg htx0 _) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul (pow_nonneg htx0 _), ENNReal.ofReal_pow htx0,
          ENNReal.ofReal_pow (le_of_lt hlam0), ENNReal.ofReal_natCast]; ring
    unfold D_re
    rw [hD_eq_x, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg (fun q => pow_nonneg (le_of_lt hlam0) _) n) (pow_nonneg htx0 n))]
  refine ⟨_, hcomp.congr_of_eventuallyEq hEq.symm, ?_, ?_⟩
  · have hdt_nn : 0 ≤ (1 - 2 * w) / (1 + w) ^ 4 := div_nonneg (by linarith) (by positivity)
    exact mul_nonneg (tsum_nonneg fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (domCoeff_nonneg (fun q => pow_nonneg (le_of_lt hlam0) _) n)) (pow_nonneg (le_of_lt ht0) _)) hdt_nn
  · have hpow1 := hasDerivAt_powser_dom (c := dDom) (M := 1) (k := 0) dDom_nonneg (fun n => by simp) ht0 ht_lt
    have hle_tsum : (∑' n : ℕ, (n : ℝ) * domCoeff (fun q => lam ^ q.1.size) n * (tOfW w) ^ (n - 1)) ≤
        ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) := by
      refine hpow.2.1.tsum_le_tsum (fun n => ?_) hpow1.2.1
      have h1 := domCoeff_le_mul_dDom (ψ := fun q => lam ^ q.1.size) (M := 1)
        (fun q => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) n
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) (pow_nonneg (le_of_lt ht0) _)
    have hS1_eq : tOfW w * (∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1)) = 2 * w * (1 + w) ^ 3 := by
      rw [← S1_re_eq hw0 hw]; unfold S1_re; rw [← tsum_mul_left]
      apply tsum_congr; intro n; cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have hD'_eq : (∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1)) * ((1 - 2 * w) / (1 + w) ^ 4) =
        2 * (1 + w) ^ 2 * (1 - 2 * w) := by
      have htne : tOfW w ≠ 0 := ne_of_gt ht0
      have hval : ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) = 2 * (1 + w) ^ 6 := by
        apply mul_left_cancel₀ htne; rw [hS1_eq]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]
      rw [hval]; field_simp [show 1 + w ≠ 0 by linarith]
    have hdt_nn : 0 ≤ (1 - 2 * w) / (1 + w) ^ 4 := div_nonneg (by linarith) (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right hle_tsum hdt_nn) (le_of_eq hD'_eq)

private lemma tV0_re_deriv_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {w : ℝ} (hw0 : 0 < w) (hw : w < 1 / 2) :
    ∃ dV0 : ℝ, HasDerivAt (fun x => tV0_re lam x) dV0 w ∧ 0 ≤ dV0 ∧
      dV0 ≤ (1 - lam)⁻¹ * (2 * (1 + w) ^ 2 * (1 - 2 * w)) := by
  have ht0 := tOfW_pos hw0
  have ht_lt : tOfW w < rhoDom := by
    rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hw0) hw (le_refl _)
  let ψV : PlaneForest × PlaneForest → ℝ := fun q => sumRightRoot (fun F => lam ^ F.size) q.1
  have hψV0 : ∀ q, 0 ≤ ψV q := fun q => sumRightRoot_nonneg (fun F => pow_nonneg (le_of_lt hlam0) _) q.1
  have hψVle : ∀ q, ψV q ≤ (1 - lam)⁻¹ := fun q => sumRightRoot_exp_le (le_of_lt hlam0) hlam1 q.1
  have hpow := hasDerivAt_powser_dom (c := domCoeff ψV) (M := (1 - lam)⁻¹) (k := 0)
    (domCoeff_nonneg hψV0) (fun n => by rw [pow_zero, mul_one]; exact domCoeff_le_mul_dDom hψVle n) ht0 ht_lt
  have hcomp := hpow.2.2.comp w (hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w))
  have hEq : (fun x : ℝ => ∑' n : ℕ, domCoeff ψV n * (tOfW x) ^ n) =ᶠ[nhds w] (fun x => tV0_re lam x) := by
    filter_upwards [Ioo_mem_nhds hw0 hw] with x hx
    have htx0 := le_of_lt (tOfW_pos hx.1)
    have hsum_x : Summable (fun n : ℕ => domCoeff ψV n * (tOfW x) ^ n) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg htx0 n))
        (fun n => ?_) (summable_dDom_rho.1.mul_left (1 - lam)⁻¹)
      have h1 := domCoeff_le_mul_dDom hψVle n
      have h2 := mul_le_mul h1 (pow_le_pow_left₀ htx0 (tOfW_le_rho (le_of_lt hx.1) (le_of_lt hx.2)) n)
        (pow_nonneg htx0 n) (mul_nonneg (inv_nonneg.mpr (by linarith)) (dDom_nonneg n))
      linarith
    have h1 := tVg0_eq_double_tsum (g := fun F => lam ^ F.size) (fun F => pow_nonneg (le_of_lt hlam0) _) hx.1 (le_of_lt hx.2)
    rw [domCoeff_tsum_enn hψV0 htx0,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg htx0 n)) hsum_x] at h1
    unfold tV0_re tVexp_re
    rw [h1, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg hψV0 n) (pow_nonneg htx0 n))]
  refine ⟨_, hcomp.congr_of_eventuallyEq hEq.symm, ?_, ?_⟩
  · have hdt_nn : 0 ≤ (1 - 2 * w) / (1 + w) ^ 4 := div_nonneg (by linarith) (by positivity)
    exact mul_nonneg (tsum_nonneg fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (domCoeff_nonneg hψV0 n))
      (pow_nonneg (le_of_lt ht0) _)) hdt_nn
  · have hpow1 := hasDerivAt_powser_dom (c := dDom) (M := 1) (k := 0) dDom_nonneg (fun n => by simp) ht0 ht_lt
    have hle_tsum : (∑' n : ℕ, (n : ℝ) * domCoeff ψV n * (tOfW w) ^ (n - 1)) ≤
        (1 - lam)⁻¹ * ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) := by
      rw [← tsum_mul_left]
      refine hpow.2.1.tsum_le_tsum (fun n => ?_) (hpow1.2.1.mul_left _)
      have h1 := domCoeff_le_mul_dDom hψVle n
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) (pow_nonneg (le_of_lt ht0) (n - 1))
      linarith
    have hD'_eq : (∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1)) * ((1 - 2 * w) / (1 + w) ^ 4) =
        2 * (1 + w) ^ 2 * (1 - 2 * w) := by
      have htne : tOfW w ≠ 0 := ne_of_gt ht0
      have hS1_eq : tOfW w * (∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1)) = 2 * w * (1 + w) ^ 3 := by
        rw [← S1_re_eq hw0 hw]; unfold S1_re; rw [← tsum_mul_left]
        apply tsum_congr; intro n; cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      have hval : ∑' n : ℕ, (n : ℝ) * dDom n * (tOfW w) ^ (n - 1) = 2 * (1 + w) ^ 6 := by
        apply mul_left_cancel₀ htne; rw [hS1_eq]; unfold tOfW; field_simp [show 1 + w ≠ 0 by linarith]
      rw [hval]; field_simp [show 1 + w ≠ 0 by linarith]
    have hdt_nn : 0 ≤ (1 - 2 * w) / (1 + w) ^ 4 := div_nonneg (by linarith) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hle_tsum hdt_nn
    rw [mul_assoc, hD'_eq] at hmul; exact hmul

private noncomputable def dHfn (w : ℝ) : ℝ := w / (1 + w)
private noncomputable def dBfn (w : ℝ) : ℝ := 1 / (1 + w) ^ 2
private noncomputable def dCfn (lam w : ℝ) : ℝ := dHfn w + lam * tOfW w * D_re lam w * dBfn w
private noncomputable def dTVfn (lam w : ℝ) : ℝ := (w - dBfn w * tV0_re lam w) / (dHfn w - g_re lam w (1 + w))
private noncomputable def dVfn (lam w : ℝ) : ℝ := w + g_re lam w (1 + w) * dTVfn lam w
private noncomputable def dErrD (w : ℝ) : ℝ := 2 * (1 + w) ^ 2 * (1 - 2 * w)
private noncomputable def dErrV0 (lam w : ℝ) : ℝ := (1 - lam)⁻¹ * dErrD w
private noncomputable def dH'fn (w : ℝ) : ℝ := 1 / (1 + w) ^ 2
private noncomputable def dB'fn (w : ℝ) : ℝ := -2 / (1 + w) ^ 3
private noncomputable def dT'fn (w : ℝ) : ℝ := (1 - 2 * w) / (1 + w) ^ 4
private noncomputable def dDgMain (lam w : ℝ) : ℝ :=
  (dH'fn w * lam * tOfW w + dHfn w * lam * dT'fn w -
    (dH'fn w + lam * (dT'fn w * D_re lam w * dBfn w + tOfW w * D_re lam w * dB'fn w)) * g_re lam w (1 + w)) /
    (dCfn lam w - 2 * g_re lam w (1 + w))
private noncomputable def dDgErr (lam w : ℝ) : ℝ :=
  (lam * tOfW w * dErrD w * dBfn w * g_re lam w (1 + w)) / (dCfn lam w - 2 * g_re lam w (1 + w))
private noncomputable def dDtVMain (lam w : ℝ) : ℝ :=
  (1 - dB'fn w * tV0_re lam w - (dH'fn w - dDgMain lam w) * dTVfn lam w) / (dHfn w - g_re lam w (1 + w))
private noncomputable def dDtVErr (lam w : ℝ) : ℝ :=
  (dBfn w * dErrV0 lam w + dDgErr lam w * |dTVfn lam w|) / (dHfn w - g_re lam w (1 + w))
private noncomputable def dDVMain (lam w : ℝ) : ℝ :=
  1 + dDgMain lam w * dTVfn lam w + g_re lam w (1 + w) * dDtVMain lam w
private noncomputable def dDVErr (lam w : ℝ) : ℝ :=
  dDgErr lam w * |dTVfn lam w| + g_re lam w (1 + w) * dDtVErr lam w
private noncomputable def dRootErr (lam w : ℝ) : ℝ := 2 * (1 - lam)⁻¹ * S1_re w / S2_re w
private noncomputable def dTotHi (lam w : ℝ) : ℝ :=
  2 * ((1 + w) * (1 + 3 * w) * dVfn lam w + w * (1 + w) ^ 2 * (dDVMain lam w + dDVErr lam w)) /
    (2 * (1 + w) ^ 2 * (1 + 4 * w)) + dRootErr lam w

private lemma prop_density_brackets {p tV0_lo tV0_hi g_lo g_hi : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2)
    (hhp : 0 < hFun rhoDom p) (hEp : 0 < 1 - rhoDom * (1 + p) ^ 2)
    (hD_rho : rhoDom * ((1 - p ^ 2) * (1 + hFun rhoDom p / (1 - rhoDom * (1 + p) ^ 2)) /
        (1 - rhoDom * (1 + p) ^ 2)) < 1)
    (hs0_range :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let D_lam := (1 - p ^ 2) * (1 + hp_v / Ep) / Ep
      let s0 := rhoDom * D_lam / (1 - rhoDom * D_lam)
      0 < s0 ∧ s0 < 1 / 3)
    (htV0_ord : 0 < tV0_lo ∧ tV0_lo < tV0_hi)
    (hW_bracket :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let D_lam := (1 - p ^ 2) * (1 + hp_v / Ep) / Ep
      let s0 := rhoDom * D_lam / (1 - rhoDom * D_lam)
      let h_s0 := hFun rhoDom s0
      let b_s0 := bFun rhoDom s0
      let H_star := h_s0 / rhoDom
      let P_b := H_star + (27 / 16 : ℝ) * b_s0
      let W_lo := 1 + tV0_lo * b_s0
      let W_hi := 1 + tV0_hi * b_s0
      P_b / 2 < W_lo ∧ W_lo ^ 2 - P_b * W_lo + H_star < 0 ∧ 0 < W_hi ^ 2 - P_b * W_hi + H_star)
    (hg_bracket :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      0 < g_lo ∧ g_lo < g_hi ∧ g_hi < c_star / 2 ∧ g_hi < 1 / 3 ∧
      0 < g_lo ^ 2 - c_star * g_lo + (1 / 3 : ℝ) * u_star ∧
      g_hi ^ 2 - c_star * g_hi + (1 / 3 : ℝ) * u_star < 0)
    (hcoeff_dg_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      0 ≤ (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam)
    (hdg_num_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      0 ≤ (4 / 9 : ℝ) * u_star - coeff_dg * g_lo)
    (hdg_le :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi) ≤ 4 / 9)
    (htV_lo_nn : 0 ≤ ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo))
    (hdtV_num_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi)
      let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo)
      0 ≤ 1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo) :
    let hp_v := hFun rhoDom p
    let Ep := 1 - rhoDom * (1 + p) ^ 2
    let Wlp := 1 + hp_v / Ep
    let u_star := hp_v / Wlp ^ 2
    let lam := u_star / rhoDom
    let D_lam := (1 - p ^ 2) * Wlp / Ep
    let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
    let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
    let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi)
    let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo)
    let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_lo) / ((1 / 3 : ℝ) - g_hi)
    let dtV_hi := (1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - g_hi)
    let V_hi := (1 / 2 : ℝ) + g_hi * tV_hi
    let dV_hi := 1 + dg_hi * tV_hi + g_hi * dtV_hi
    let mu_hi := (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi
    let g_half := g_re lam (1 / 2) (3 / 2)
    let dg_ex := ((4 / 9 : ℝ) * u_star - coeff_dg * g_half) / (c_star - 2 * g_half)
    let tV_ex := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_re lam (1 / 2)) / ((1 / 3 : ℝ) - g_half)
    let dtV_ex := (1 + (16 / 27 : ℝ) * tV0_re lam (1 / 2) - ((4 / 9 : ℝ) - dg_ex) * tV_ex) / ((1 / 3 : ℝ) - g_half)
    let V_ex := (1 / 2 : ℝ) + g_half * tV_ex
    let dV_ex := 1 + dg_ex * tV_ex + g_half * dtV_ex
    let mu_ex := (5 / 9 : ℝ) * V_ex + (1 / 6 : ℝ) * dV_ex
    0 < lam ∧ lam < 1 ∧ D_re lam (1 / 2) = D_lam ∧
    0 < c_star - 2 * g_half ∧ 0 < (1 / 3 : ℝ) - g_half ∧ mu_ex ≤ mu_hi := by
  intro hp_v Ep Wlp u_star lam D_lam c_star coeff_dg dg_hi tV_lo tV_hi dtV_hi V_hi dV_hi mu_hi
    g_half dg_ex tV_ex dtV_ex V_ex dV_ex mu_ex
  have hDl := lem_Dlambda hp0 hp hhp hEp
  rcases hDl with ⟨hlam0, hlam1, hD_eq, hg_half_lt⟩
  change 0 < lam at hlam0
  change lam < 1 at hlam1
  change D_re lam (1 / 2) = D_lam at hD_eq
  change u_star * W_re lam (1 / 2) (3 / 2) < c_star / 2 at hg_half_lt
  have hlam_u : lam * rhoDom = u_star := div_mul_cancel₀ u_star (by unfold rhoDom; norm_num)
  have hu_pos : 0 < u_star := by rw [← hlam_u]; exact mul_pos hlam0 (by unfold rhoDom; norm_num)
  set s0 := rhoDom * D_lam / (1 - rhoDom * D_lam)
  have hs0_pos : 0 < s0 := hs0_range.1
  have hs0_lt : s0 < 1 / 2 := lt_trans hs0_range.2 (by norm_num)
  have hD_pos : 0 < D_lam := by
    have := one_le_D_re (w := 1 / 2) (lam := lam) (by norm_num) (le_refl _) (le_of_lt hlam0) (le_of_lt hlam1)
    linarith only [this, hD_eq]
  have hb_s0_eq : bFun rhoDom s0 = 1 / D_lam := by
    unfold bFun; dsimp only [s0]
    have h1 : 1 - rhoDom * D_lam ≠ 0 := by linarith only [hD_rho]
    have h2 : rhoDom ≠ 0 := by unfold rhoDom; norm_num
    have h3 : D_lam ≠ 0 := ne_of_gt hD_pos
    field_simp [h1, h2, h3]; ring
  have hg_s0_eq : g_re lam (1 / 2) (1 + s0) = hFun rhoDom s0 := by
    have hfe := lem_fe_lambda (w := 1 / 2) (lam := lam) (s := s0) (by norm_num) (le_refl _)
      (le_of_lt hlam0) (le_of_lt hlam1) hs0_pos (le_of_lt hs0_lt)
    have hq := hfe.2.2; rw [tOfW_half, hlam_u, hD_eq, hb_s0_eq] at hq
    have hD_cancel : u_star * D_lam * (1 / D_lam) = u_star := by field_simp [ne_of_gt hD_pos]
    rw [hD_cancel] at hq
    have hW_gt1 : 1 < W_re lam (1 / 2) (1 + s0) :=
      one_lt_W_re (by norm_num) (le_refl _) hlam0 (le_of_lt hlam1) (by linarith only [hs0_pos]) (by linarith only [hs0_lt])
    have hfac : (u_star * W_re lam (1 / 2) (1 + s0) - hFun rhoDom s0) * (W_re lam (1 / 2) (1 + s0) - 1) = 0 := by
      have hid : (u_star * W_re lam (1 / 2) (1 + s0) - hFun rhoDom s0) * (W_re lam (1 / 2) (1 + s0) - 1) =
          u_star * W_re lam (1 / 2) (1 + s0) ^ 2 - (hFun rhoDom s0 + u_star) * W_re lam (1 / 2) (1 + s0) + hFun rhoDom s0 := by ring
      rw [hid]; exact hq
    have h0 := (mul_eq_zero.mp hfac).resolve_right (by linarith only [hW_gt1])
    unfold g_re; rw [tOfW_half, hlam_u]; linarith only [h0]
  have hW_s0_eq : W_re 1 (1 / 2) (1 + s0) = 1 + bFun rhoDom s0 * tV0_re lam (1 / 2) := by
    have hfeV := (lem_Vexp_fe (le_of_lt hlam0) hlam1 (by norm_num) (le_refl _) hs0_pos (le_of_lt hs0_lt)).2
    rw [tOfW_half, hg_s0_eq, sub_self, zero_mul] at hfeV
    linarith only [hfeV]
  have htV0_bracket : tV0_lo < tV0_re lam (1 / 2) ∧ tV0_re lam (1 / 2) < tV0_hi := by
    set h_s0 := hFun rhoDom s0
    set b_s0 := bFun rhoDom s0
    set H_star := h_s0 / rhoDom
    set P_b := H_star + (27 / 16 : ℝ) * b_s0
    set W_lo := 1 + tV0_lo * b_s0
    set W_hi := 1 + tV0_hi * b_s0
    change P_b / 2 < W_lo ∧ W_lo ^ 2 - P_b * W_lo + H_star < 0 ∧ 0 < W_hi ^ 2 - P_b * W_hi + H_star at hW_bracket
    have hfe1 := (lem_fe_lambda (w := 1 / 2) (lam := 1) (s := s0) (by norm_num) (le_refl _)
      zero_le_one (le_refl _) hs0_pos (le_of_lt hs0_lt)).2.2
    have hD1 := (domino_exact_one (w := 1 / 2) (by norm_num) (le_refl _)).1
    have hD1_val : D_re 1 (1 / 2) = 27 / 16 := by rw [hD1]; norm_num
    rw [one_mul, tOfW_half, hD1_val] at hfe1
    have hW_quad : W_re 1 (1 / 2) (1 + s0) ^ 2 - P_b * W_re 1 (1 / 2) (1 + s0) + H_star = 0 := by
      have hrho_ne : rhoDom ≠ 0 := by unfold rhoDom; norm_num
      have h1 : rhoDom * (W_re 1 (1 / 2) (1 + s0) ^ 2 - P_b * W_re 1 (1 / 2) (1 + s0) + H_star) =
          rhoDom * W_re 1 (1 / 2) (1 + s0) ^ 2 - (h_s0 + rhoDom * (27 / 16) * b_s0) * W_re 1 (1 / 2) (1 + s0) + h_s0 := by
        dsimp only [P_b, H_star]; field_simp [hrho_ne]
      rw [hfe1] at h1
      exact (mul_eq_zero.mp h1).resolve_left hrho_ne
    have hW_gt_mid : P_b / 2 < W_re 1 (1 / 2) (1 + s0) := by
      have hF := F_one_rho_pos hs0_pos hs0_lt
      have hrho_pos : 0 < rhoDom := by unfold rhoDom; norm_num
      have h1 : rhoDom * P_b = h_s0 + rhoDom * (27 / 16 : ℝ) * b_s0 := by
        dsimp only [P_b, H_star]; field_simp [ne_of_gt hrho_pos]
      nlinarith only [hF, h1, hrho_pos]
    have hq_inc : ∀ x y : ℝ, P_b / 2 < x → x ≤ y →
        x ^ 2 - P_b * x + H_star ≤ y ^ 2 - P_b * y + H_star := by
      intro x y hx hxy
      have : (y ^ 2 - P_b * y + H_star) - (x ^ 2 - P_b * x + H_star) = (y - x) * (x + y - P_b) := by ring
      nlinarith only [this, hx, hxy]
    have hb_pos : 0 < b_s0 := by rw [hb_s0_eq]; exact div_pos zero_lt_one hD_pos
    have hW_lo_lt : W_lo < W_re 1 (1 / 2) (1 + s0) := by
      by_contra hle; push Not at hle
      have := hq_inc _ _ hW_gt_mid hle
      linarith only [this, hW_quad, hW_bracket.2.1]
    have hW_lt_hi : W_re 1 (1 / 2) (1 + s0) < W_hi := by
      by_contra hle; push Not at hle
      have hW_hi_mid : P_b / 2 < W_hi := by
        have : W_lo < W_hi := by dsimp only [W_lo, W_hi]; nlinarith only [htV0_ord.2, hb_pos]
        linarith only [hW_bracket.1, this]
      have := hq_inc _ _ hW_hi_mid hle
      linarith only [this, hW_quad, hW_bracket.2.2]
    rw [hW_s0_eq] at hW_lo_lt hW_lt_hi
    dsimp only [W_lo, W_hi] at hW_lo_lt hW_lt_hi
    exact ⟨by nlinarith only [hW_lo_lt, hb_pos], by nlinarith only [hW_lt_hi, hb_pos]⟩
  change 0 < g_lo ∧ g_lo < g_hi ∧ g_hi < c_star / 2 ∧ g_hi < 1 / 3 ∧
    0 < g_lo ^ 2 - c_star * g_lo + (1 / 3 : ℝ) * u_star ∧
    g_hi ^ 2 - c_star * g_hi + (1 / 3 : ℝ) * u_star < 0 at hg_bracket
  change 0 ≤ coeff_dg at hcoeff_dg_nn
  change 0 ≤ (4 / 9 : ℝ) * u_star - coeff_dg * g_lo at hdg_num_nn
  change dg_hi ≤ 4 / 9 at hdg_le
  change 0 ≤ tV_lo at htV_lo_nn
  change 0 ≤ 1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo at hdtV_num_nn
  have hg_half_quad : g_half ^ 2 - c_star * g_half + (1 / 3 : ℝ) * u_star = 0 := by
    have hfe := (lem_fe_lambda (w := 1 / 2) (lam := lam) (s := 1 / 2) (by norm_num) (le_refl _)
      (le_of_lt hlam0) (le_of_lt hlam1) (by norm_num) (le_refl _)).2.2
    have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have hh12 : hFun rhoDom (1 / 2) = 1 / 3 := by unfold hFun rhoDom; norm_num
    have hb12 : bFun rhoDom (1 / 2) = 4 / 9 := by unfold bFun rhoDom; norm_num
    rw [tOfW_half, h12, hh12, hb12, hlam_u, hD_eq] at hfe
    have hmul := congrArg (fun x => u_star * x) hfe
    have hg_eq : g_half = u_star * W_re lam (1 / 2) (3 / 2) := by
      dsimp only [g_half]; unfold g_re; rw [tOfW_half, hlam_u]
    rw [hg_eq]; dsimp only [c_star]; linarith only [hmul]
  have hg_bracket_val : g_lo < g_half ∧ g_half < g_hi := by
    have hlt_mid : g_half < c_star / 2 := by
      dsimp only [g_half, c_star]; unfold g_re; rw [tOfW_half, hlam_u]; exact hg_half_lt
    have hq_dec : ∀ x y : ℝ, x ≤ y → y < c_star / 2 →
        y ^ 2 - c_star * y + (1 / 3 : ℝ) * u_star ≤ x ^ 2 - c_star * x + (1 / 3 : ℝ) * u_star := by
      intro x y hxy hy
      have : (x ^ 2 - c_star * x + (1 / 3 : ℝ) * u_star) - (y ^ 2 - c_star * y + (1 / 3 : ℝ) * u_star) =
          (y - x) * (c_star - (x + y)) := by ring
      nlinarith only [this, hxy, hy]
    have h1 : g_lo < g_half := by
      by_contra hle; push Not at hle
      have := hq_dec g_half g_lo hle (lt_trans hg_bracket.2.1 hg_bracket.2.2.1)
      linarith only [this, hg_half_quad, hg_bracket.2.2.2.2.1]
    have h2 : g_half < g_hi := by
      by_contra hle; push Not at hle
      have := hq_dec g_hi g_half hle hlt_mid
      linarith only [this, hg_half_quad, hg_bracket.2.2.2.2.2]
    exact ⟨h1, h2⟩
  have hcm2_pos : 0 < c_star - 2 * g_hi := by linarith only [hg_bracket.2.2.1]
  have hcm2_ge : c_star - 2 * g_hi ≤ c_star - 2 * g_half := by linarith only [hg_bracket_val.2]
  have hdg_le_hi : dg_ex ≤ dg_hi := by
    dsimp only [dg_ex, dg_hi]
    have hnum_le : (4 / 9 : ℝ) * u_star - coeff_dg * g_half ≤ (4 / 9 : ℝ) * u_star - coeff_dg * g_lo := by
      nlinarith only [hcoeff_dg_nn, hg_bracket_val.1]
    exact div_le_div₀ hdg_num_nn hnum_le hcm2_pos hcm2_ge
  have h13m_pos : 0 < (1 / 3 : ℝ) - g_hi := by linarith only [hg_bracket.2.2.2.1]
  have h13m_ge : (1 / 3 : ℝ) - g_hi ≤ (1 / 3 : ℝ) - g_half := by linarith only [hg_bracket_val.2]
  have h13m_le : (1 / 3 : ℝ) - g_half ≤ (1 / 3 : ℝ) - g_lo := by linarith only [hg_bracket_val.1]
  have hnum_tV_lo_nn : 0 ≤ (1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi := by
    have := mul_nonneg htV_lo_nn (show 0 ≤ (1 / 3 : ℝ) - g_lo by linarith only [hg_bracket.2.1, hg_bracket.2.2.2.1])
    rwa [div_mul_cancel₀ _ (by linarith only [hg_bracket.2.1, hg_bracket.2.2.2.1])] at this
  have htV_lo_le : tV_lo ≤ tV_ex := by
    dsimp only [tV_lo, tV_ex]
    exact div_le_div₀ (by linarith only [htV0_bracket.2, hnum_tV_lo_nn]) (by linarith only [htV0_bracket.2])
      (by linarith only [h13m_pos, h13m_ge]) h13m_le
  have htV_le_hi : tV_ex ≤ tV_hi := by
    dsimp only [tV_ex, tV_hi]
    exact div_le_div₀ (by linarith only [htV0_ord.2, hnum_tV_lo_nn]) (by linarith only [htV0_bracket.1])
      h13m_pos h13m_ge
  have htV_ex_nn : 0 ≤ tV_ex := le_trans htV_lo_nn htV_lo_le
  have hdtV_le_hi : dtV_ex ≤ dtV_hi := by
    dsimp only [dtV_ex, dtV_hi]
    have hnum_le : 1 + (16 / 27 : ℝ) * tV0_re lam (1 / 2) - ((4 / 9 : ℝ) - dg_ex) * tV_ex ≤
        1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo := by
      have h1 : ((4 / 9 : ℝ) - dg_hi) * tV_lo ≤ ((4 / 9 : ℝ) - dg_ex) * tV_ex :=
        mul_le_mul (by linarith only [hdg_le_hi]) htV_lo_le htV_lo_nn (by linarith only [hdg_le, hdg_le_hi])
      linarith only [h1, htV0_bracket.2]
    exact div_le_div₀ hdtV_num_nn hnum_le h13m_pos h13m_ge
  have hV_le_hi : V_ex ≤ V_hi := by
    dsimp only [V_ex, V_hi]
    have : g_half * tV_ex ≤ g_hi * tV_hi :=
      mul_le_mul (le_of_lt hg_bracket_val.2) htV_le_hi htV_ex_nn (by linarith only [hg_bracket.1, hg_bracket.2.1])
    linarith only [this]
  have hdV_le_hi : dV_ex ≤ dV_hi := by
    dsimp only [dV_ex, dV_hi]
    have h1 : dg_ex * tV_ex ≤ dg_hi * tV_hi := by
      have hdg_hi_nn : 0 ≤ dg_hi := div_nonneg hdg_num_nn (le_of_lt hcm2_pos)
      calc dg_ex * tV_ex ≤ dg_hi * tV_ex := mul_le_mul_of_nonneg_right hdg_le_hi htV_ex_nn
        _ ≤ dg_hi * tV_hi := mul_le_mul_of_nonneg_left htV_le_hi hdg_hi_nn
    have h2 : g_half * dtV_ex ≤ g_hi * dtV_hi := by
      have hdtV_hi_nn : 0 ≤ dtV_hi := div_nonneg hdtV_num_nn (le_of_lt h13m_pos)
      calc g_half * dtV_ex ≤ g_half * dtV_hi := mul_le_mul_of_nonneg_left hdtV_le_hi (by linarith only [hg_bracket.1, hg_bracket_val.1])
        _ ≤ g_hi * dtV_hi := mul_le_mul_of_nonneg_right (le_of_lt hg_bracket_val.2) hdtV_hi_nn
    linarith only [h1, h2]
  exact ⟨hlam0, hlam1, hD_eq, by linarith only [hcm2_pos, hcm2_ge], by linarith only [h13m_pos, h13m_ge],
    by dsimp only [mu_ex, mu_hi]; linarith only [hV_le_hi, hdV_le_hi]⟩

private lemma prop_density_pointwise {lam w w1 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hw1 : w1 < w) (hw_lt : w < 1 / 2)
    (hnb_props : ∀ x : ℝ, w1 < x → x < 1 / 2 →
      0 < x ∧ x < 1 / 2 ∧ 2 * g_re lam x (1 + x) < dCfn lam x ∧ g_re lam x (1 + x) < dHfn x) :
    (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda lam q.1 + Lambda lam q.2.mirror)) / S2_re w ≤
      dTotHi lam w := by
  have hw_p := hnb_props w hw1 hw_lt
  have hw0 : 0 < w := hw_p.1
  have h2g_lt_c : 2 * g_re lam w (1 + w) < dCfn lam w := hw_p.2.2.1
  have hg_lt_h : g_re lam w (1 + w) < dHfn w := hw_p.2.2.2
  let ψR : PlaneForest × PlaneForest → ℝ := fun q => sumRightRoot (fun F => lam ^ F.size) q.1
  let ψI : PlaneForest × PlaneForest → ℝ := fun q => sumRightIn (fun F => lam ^ F.size) q.1
  have hψR0 : ∀ q, 0 ≤ ψR q := fun q => sumRightRoot_nonneg (fun _ => pow_nonneg (le_of_lt hlam0) _) q.1
  have hψI0 : ∀ q, 0 ≤ ψI q := fun q => sumRightIn_nonneg (fun _ => pow_nonneg (le_of_lt hlam0) _) q.1
  have hψR_le : ∀ q, ψR q ≤ (1 - lam)⁻¹ := fun q => sumRightRoot_exp_le (le_of_lt hlam0) hlam1 q.1
  have hψI_le : ∀ q, ψI q ≤ 1 * (((q.1.size + q.2.size : ℕ) : ℝ) + 1) := fun q => by
    have h1 := sumRightIn_le_size (g := fun F => lam ^ F.size) (fun _ => pow_nonneg (le_of_lt hlam0) _)
      (fun F => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) q.1
    have h2 : (q.1.size : ℝ) ≤ ((q.1.size + q.2.size : ℕ) : ℝ) + 1 := by push_cast; linarith
    linarith
  have hsum_R : Summable (fun q => domWeight w q * ψR q) := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q) (hψR0 q))
      (fun q => by
        have := mul_le_mul_of_nonneg_left (hψR_le q) (domWeight_nonneg hw0 q); linarith)
      ((domWeight_tsum hw0 hw_lt).1.mul_left (1 - lam)⁻¹)
  have hderiv_I := domWeight_ratio_eq_deriv hψI0 hψI_le hw0 hw_lt
  have hsum_I : Summable (fun q => domWeight w q * ψI q) := hderiv_I.1
  have hsum_L1 : Summable (fun q => domWeight w q * Lambda lam q.1) := by
    have hrew : (fun q => domWeight w q * Lambda lam q.1) = fun q => domWeight w q * ψR q + domWeight w q * ψI q := by
      funext q; unfold Lambda; rw [sumRightSib_eq_add]; ring
    rw [hrew]; exact hsum_R.add hsum_I
  have hsum_L2 : Summable (fun q => domWeight w q * Lambda lam q.2.mirror) := by
    let e : (PlaneForest × PlaneForest) ≃ (PlaneForest × PlaneForest) :=
      { toFun := fun q => (q.2.mirror, q.1.mirror)
        invFun := fun q => (q.2.mirror, q.1.mirror)
        left_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror]
        right_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror] }
    have hrew : (fun q => domWeight w q * Lambda lam q.2.mirror) = (fun q => domWeight w q * Lambda lam q.1) ∘ e := by
      funext ⟨T, U⟩; dsimp only [Function.comp_def, e, Equiv.coe_fn_mk]
      unfold domWeight
      rw [PlaneForest.size_mirror, PlaneForest.size_mirror, add_comm U.size T.size, ← f_mirror_swap T U]
    rw [hrew]; exact hsum_L1.comp_injective e.injective
  have htot_split : (∑' q, domWeight w q * (Lambda lam q.1 + Lambda lam q.2.mirror)) =
      2 * (∑' q, domWeight w q * ψR q) + 2 * (∑' q, domWeight w q * ψI q) := by
    have h1 : (∑' q, domWeight w q * (Lambda lam q.1 + Lambda lam q.2.mirror)) =
        (∑' q, domWeight w q * Lambda lam q.1) + (∑' q, domWeight w q * Lambda lam q.2.mirror) := by
      simp_rw [mul_add]; exact hsum_L1.tsum_add hsum_L2
    rw [h1, domWeight_tsum_mirror (Lambda lam)]
    have h2 : (∑' q, domWeight w q * Lambda lam q.1) =
        (∑' q, domWeight w q * ψR q) + (∑' q, domWeight w q * ψI q) := by
      have hrew : (fun q => domWeight w q * Lambda lam q.1) = fun q => domWeight w q * ψR q + domWeight w q * ψI q := by
        funext q; unfold Lambda; rw [sumRightSib_eq_add]; ring
      rw [hrew]; exact hsum_R.tsum_add hsum_I
    linarith only [h2]
  have hS2_pos : 0 < S2_re w := by
    rw [S2_re_eq hw0 hw_lt]
    have h1m2 : 0 < 1 - 2 * w := by linarith only [hw_lt]
    positivity
  have hR_bd : 2 * (∑' q, domWeight w q * ψR q) / S2_re w ≤ dRootErr lam w := by
    have hle : (∑' q, domWeight w q * ψR q) ≤ (1 - lam)⁻¹ * S1_re w := by
      rw [← (domWeight_tsum hw0 hw_lt).2, ← tsum_mul_left]
      refine hsum_R.tsum_le_tsum (fun q => ?_) ((domWeight_tsum hw0 hw_lt).1.mul_left _)
      have := mul_le_mul_of_nonneg_left (hψR_le q) (domWeight_nonneg hw0 q); linarith
    unfold dRootErr; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS2_pos)
  have hHI_eq : (fun x : ℝ => ∑' n : ℕ, domCoeff ψI n * (tOfW x) ^ n) =ᶠ[nhds w]
      (fun x : ℝ => x * (1 + x) ^ 2 * dVfn lam x) := by
    filter_upwards [Ioo_mem_nhds hw1 hw_lt] with x hx
    have hx_p := hnb_props x hx.1 hx.2
    have hx0 : 0 < x := hx_p.1
    have hx_lt : x < 1 / 2 := hx_p.2.1
    have htx0 := le_of_lt (tOfW_pos hx0)
    have htx_lt : tOfW x < rhoDom := by
      rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hx0) hx_lt (le_refl _)
    have hsum_x : Summable (fun n : ℕ => domCoeff ψI n * (tOfW x) ^ n) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n))
        (fun n => ?_) (summable_pow_mul_dDom htx0 htx_lt 1)
      have hcf : domCoeff ψI n ≤ ((n : ℝ) + 1) ^ 1 * dDom n := by
        have h1 := domCoeff_le_mul_size_dDom (ψ := ψI) (M := 1) (fun q => by
          have h2 := sumRightIn_le_size (g := fun F => lam ^ F.size) (fun _ => pow_nonneg (le_of_lt hlam0) _)
            (fun F => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) q.1
          have h3 : (q.1.size : ℝ) ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by push_cast; linarith
          linarith) n
        have hd := dDom_nonneg n; rw [pow_one]; nlinarith only [h1, hd]
      exact mul_le_mul_of_nonneg_right hcf (pow_nonneg htx0 n)
    have h1 := tNg0_eq_double_tsum (g := fun F => lam ^ F.size) (fun _ => pow_nonneg (le_of_lt hlam0) _) hx0 (le_of_lt hx_lt)
    rw [domCoeff_tsum_enn hψI0 htx0,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n)) hsum_x] at h1
    have h2 := tNg0_eq_mul_Vg (g := fun F => lam ^ F.size) (fun _ => pow_nonneg (le_of_lt hlam0) _)
      (fun F => pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)) hx0 hx_lt
    rw [h1, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n))] at h2
    rw [h2]; congr 1
    have hfeV := lem_Vexp_fe (le_of_lt hlam0) hlam1 hx0 (le_of_lt hx_lt) hx0 (le_of_lt hx_lt)
    have hex1 := domino_exact_one hx0 (le_of_lt hx_lt)
    rw [hex1.2.1, hFun_at_w hx0, bFun_at_w hx0] at hfeV
    have htV_eq : tVexp_re lam x (1 + x) = dTVfn lam x := by
      unfold dTVfn dHfn dBfn
      have hgt : g_re lam x (1 + x) < x / (1 + x) := hx_p.2.2.2
      have hne : x / (1 + x) - g_re lam x (1 + x) ≠ 0 := ne_of_gt (by linarith only [hgt])
      apply mul_left_cancel₀ hne; rw [mul_div_cancel₀ _ hne]; linarith only [hfeV.2]
    unfold dVfn; change Vexp_re lam x (1 + x) = _
    rw [hfeV.1, htV_eq]; ring
  rcases D_re_deriv_bound hlam0 hlam1 hw0 hw_lt with ⟨dD, hD_d, hdD0, hdD_le⟩
  rcases tV0_re_deriv_bound hlam0 hlam1 hw0 hw_lt with ⟨dV0, hV0_d, hdV00, hdV0_le⟩
  have hh_d : HasDerivAt dHfn (dH'fn w) w := by
    have h1 := (hasDerivAt_id w).fun_div ((hasDerivAt_id w).const_add 1) (by simp only [id]; linarith only [hw0])
    exact h1.congr_deriv (by unfold dH'fn; simp only [id]; field_simp [show 1 + w ≠ 0 by linarith only [hw0]]; ring)
  have hb_d : HasDerivAt dBfn (dB'fn w) w := by
    have h1 := (hasDerivAt_const w (1 : ℝ)).fun_div (((hasDerivAt_id w).const_add 1).pow 2)
      (by simp only [Pi.pow_apply, id]; positivity)
    exact h1.congr_deriv (by unfold dB'fn; simp only [Pi.pow_apply, id]; field_simp [show 1 + w ≠ 0 by linarith only [hw0]]; ring)
  have ht_d : HasDerivAt tOfW (dT'fn w) w := hasDerivAt_tOfW (by linarith only [hw0] : (-1 : ℝ) < w)
  have hc_d : HasDerivAt (dCfn lam)
      (dH'fn w + lam * (dT'fn w * D_re lam w * dBfn w + tOfW w * dD * dBfn w + tOfW w * D_re lam w * dB'fn w)) w := by
    have h1 := ((ht_d.const_mul lam).mul hD_d).mul hb_d
    exact (hh_d.add h1).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hdisc_pos : 0 < dCfn lam w ^ 2 - 4 * dHfn w * (lam * tOfW w) := by
    have hfe := (lem_fe_lambda hw0 (le_of_lt hw_lt) (le_of_lt hlam0) (le_of_lt hlam1) hw0 (le_of_lt hw_lt)).2.2
    rw [hFun_at_w hw0, bFun_at_w hw0] at hfe
    have hquad : g_re lam w (1 + w) ^ 2 - dCfn lam w * g_re lam w (1 + w) + dHfn w * (lam * tOfW w) = 0 := by
      have hmul := congrArg (fun x => lam * tOfW w * x) hfe
      unfold dCfn dHfn dBfn g_re; linarith only [hmul]
    have hid : dCfn lam w ^ 2 - 4 * dHfn w * (lam * tOfW w) =
        (dCfn lam w - 2 * g_re lam w (1 + w)) ^ 2 - 4 * (g_re lam w (1 + w) ^ 2 - dCfn lam w * g_re lam w (1 + w) + dHfn w * (lam * tOfW w)) := by ring
    rw [hid, hquad]; nlinarith only [h2g_lt_c]
  have hg_eq_sqrt : (fun x => g_re lam x (1 + x)) =ᶠ[nhds w]
      fun x => (dCfn lam x - Real.sqrt (dCfn lam x ^ 2 - 4 * dHfn x * (lam * tOfW x))) / 2 := by
    filter_upwards [Ioo_mem_nhds hw1 hw_lt] with x hx
    have hx_p := hnb_props x hx.1 hx.2
    have hfe := (lem_fe_lambda hx_p.1 (le_of_lt hx_p.2.1) (le_of_lt hlam0) (le_of_lt hlam1) hx_p.1 (le_of_lt hx_p.2.1)).2.2
    rw [hFun_at_w hx_p.1, bFun_at_w hx_p.1] at hfe
    have hquad : g_re lam x (1 + x) ^ 2 - dCfn lam x * g_re lam x (1 + x) + dHfn x * (lam * tOfW x) = 0 := by
      have hmul := congrArg (fun y => lam * tOfW x * y) hfe
      unfold dCfn dHfn dBfn g_re; linarith only [hmul]
    have hsq : (dCfn lam x - 2 * g_re lam x (1 + x)) ^ 2 = dCfn lam x ^ 2 - 4 * dHfn x * (lam * tOfW x) := by linarith only [hquad]
    rw [← hsq, Real.sqrt_sq (by linarith only [hx_p.2.2.1])]; ring
  set dg_val : ℝ := (dH'fn w * lam * tOfW w + dHfn w * lam * dT'fn w -
      (dH'fn w + lam * (dT'fn w * D_re lam w * dBfn w + tOfW w * dD * dBfn w + tOfW w * D_re lam w * dB'fn w)) * g_re lam w (1 + w)) /
      (dCfn lam w - 2 * g_re lam w (1 + w))
  have hg_d : HasDerivAt (fun x => g_re lam x (1 + x)) dg_val w := by
    have hdisc_d : HasDerivAt (fun x => dCfn lam x ^ 2 - 4 * dHfn x * (lam * tOfW x))
        (2 * dCfn lam w * (dH'fn w + lam * (dT'fn w * D_re lam w * dBfn w + tOfW w * dD * dBfn w + tOfW w * D_re lam w * dB'fn w)) -
          4 * (dH'fn w * (lam * tOfW w) + dHfn w * (lam * dT'fn w))) w :=
      ((hc_d.pow 2).sub ((hh_d.const_mul 4).mul (ht_d.const_mul lam))).congr_deriv (by ring)
    have hsq_d := (Real.hasDerivAt_sqrt (ne_of_gt hdisc_pos)).comp w hdisc_d
    have hsub_d := (hc_d.sub hsq_d).div_const 2
    have hsq_val : Real.sqrt (dCfn lam w ^ 2 - 4 * dHfn w * (lam * tOfW w)) = dCfn lam w - 2 * g_re lam w (1 + w) := by
      have h1 := hg_eq_sqrt.self_of_nhds; linarith only [h1]
    refine (hsub_d.congr_of_eventuallyEq hg_eq_sqrt).congr_deriv ?_
    rw [hsq_val]; dsimp only [dg_val]
    have hne : dCfn lam w - 2 * g_re lam w (1 + w) ≠ 0 := by linarith only [h2g_lt_c]
    field_simp [hne]; ring
  set dtV_val : ℝ := (1 - dB'fn w * tV0_re lam w - dBfn w * dV0 - (dH'fn w - dg_val) * dTVfn lam w) / (dHfn w - g_re lam w (1 + w))
  have htV_d : HasDerivAt (dTVfn lam) dtV_val w := by
    have hnum_d : HasDerivAt (fun x => x - dBfn x * tV0_re lam x) (1 - (dB'fn w * tV0_re lam w + dBfn w * dV0)) w :=
      ((hasDerivAt_id w).sub (hb_d.mul hV0_d)).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun x => dHfn x - g_re lam x (1 + x)) (dH'fn w - dg_val) w := hh_d.sub hg_d
    have hdiv := hnum_d.fun_div hden_d (by linarith only [hg_lt_h])
    refine hdiv.congr_deriv ?_
    dsimp only [dtV_val]; unfold dTVfn
    have hne : dHfn w - g_re lam w (1 + w) ≠ 0 := by linarith only [hg_lt_h]
    field_simp [hne]; ring
  set dV_val : ℝ := 1 + dg_val * dTVfn lam w + g_re lam w (1 + w) * dtV_val
  have hV_d : HasDerivAt (dVfn lam) dV_val w :=
    ((hasDerivAt_id w).add (hg_d.mul htV_d)).congr_deriv (by dsimp only [dV_val]; ring)
  have hpre_d : HasDerivAt (fun x : ℝ => x * (1 + x) ^ 2) ((1 + w) * (1 + 3 * w)) w := by
    have h1 := (hasDerivAt_id w).mul (((hasDerivAt_id w).const_add 1).pow 2)
    exact h1.congr_deriv (by simp only [Pi.pow_apply, id]; ring)
  have hHI_d2 := (hpre_d.mul hV_d).congr_of_eventuallyEq hHI_eq
  have hderiv_eq := hderiv_I.2.unique hHI_d2
  have hg_nn : 0 ≤ g_re lam w (1 + w) := by
    unfold g_re
    have hW1 := one_le_W_re (v := 1 + w) hw0 (le_of_lt hw_lt) (le_of_lt hlam0) (le_of_lt hlam1) (by linarith only [hw0]) (by linarith only [hw_lt])
    have hW0 : 0 ≤ W_re lam w (1 + w) := by linarith only [hW1]
    have ht0 := tOfW_pos hw0
    positivity
  have hb_nn : 0 ≤ dBfn w := by unfold dBfn; positivity
  have hdg_abs : |dg_val - dDgMain lam w| ≤ dDgErr lam w := by
    have hdiff : dg_val - dDgMain lam w = -(lam * tOfW w * dD * dBfn w * g_re lam w (1 + w)) / (dCfn lam w - 2 * g_re lam w (1 + w)) := by
      dsimp only [dg_val]; unfold dDgMain; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (show 0 < dCfn lam w - 2 * g_re lam w (1 + w) by linarith only [h2g_lt_c]),
        abs_of_nonneg (by have := tOfW_pos hw0; positivity)]
    unfold dDgErr dErrD
    refine div_le_div_of_nonneg_right ?_ (by linarith only [h2g_lt_c])
    have h1 : 0 ≤ lam * tOfW w := by have := tOfW_pos hw0; positivity
    have h2 : 0 ≤ dBfn w * g_re lam w (1 + w) := mul_nonneg hb_nn hg_nn
    calc
      lam * tOfW w * dD * dBfn w * g_re lam w (1 + w) = (lam * tOfW w) * (dBfn w * g_re lam w (1 + w)) * dD := by ring
      _ ≤ (lam * tOfW w) * (dBfn w * g_re lam w (1 + w)) * (2 * (1 + w) ^ 2 * (1 - 2 * w)) := mul_le_mul_of_nonneg_left hdD_le (mul_nonneg h1 h2)
      _ = lam * tOfW w * (2 * (1 + w) ^ 2 * (1 - 2 * w)) * dBfn w * g_re lam w (1 + w) := by ring
  have hdtV_le : dtV_val ≤ dDtVMain lam w + dDtVErr lam w := by
    have hdiff : dtV_val - dDtVMain lam w = (-dBfn w * dV0 + (dg_val - dDgMain lam w) * dTVfn lam w) / (dHfn w - g_re lam w (1 + w)) := by
      dsimp only [dtV_val]; unfold dDtVMain; ring
    have h1 : -dBfn w * dV0 + (dg_val - dDgMain lam w) * dTVfn lam w ≤ dBfn w * dErrV0 lam w + dDgErr lam w * |dTVfn lam w| := by
      have ha : -dBfn w * dV0 ≤ dBfn w * dErrV0 lam w := by
        have ha1 := mul_nonneg hb_nn hdV00
        have ha2 : 0 ≤ dBfn w * dErrV0 lam w := mul_nonneg hb_nn (le_trans hdV00 hdV0_le)
        linarith only [ha1, ha2]
      have hb : (dg_val - dDgMain lam w) * dTVfn lam w ≤ dDgErr lam w * |dTVfn lam w| := by
        calc (dg_val - dDgMain lam w) * dTVfn lam w ≤ |(dg_val - dDgMain lam w) * dTVfn lam w| := le_abs_self _
          _ = |dg_val - dDgMain lam w| * |dTVfn lam w| := abs_mul _ _
          _ ≤ dDgErr lam w * |dTVfn lam w| := mul_le_mul_of_nonneg_right hdg_abs (abs_nonneg _)
      linarith only [ha, hb]
    have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ dHfn w - g_re lam w (1 + w) by linarith only [hg_lt_h])
    unfold dDtVErr; linarith only [hdiff, h2]
  have hdV_le : dV_val ≤ dDVMain lam w + dDVErr lam w := by
    have h1 : (dg_val - dDgMain lam w) * dTVfn lam w ≤ dDgErr lam w * |dTVfn lam w| := by
      calc (dg_val - dDgMain lam w) * dTVfn lam w ≤ |(dg_val - dDgMain lam w) * dTVfn lam w| := le_abs_self _
        _ = |dg_val - dDgMain lam w| * |dTVfn lam w| := abs_mul _ _
        _ ≤ dDgErr lam w * |dTVfn lam w| := mul_le_mul_of_nonneg_right hdg_abs (abs_nonneg _)
    have h2 : g_re lam w (1 + w) * dtV_val ≤ g_re lam w (1 + w) * (dDtVMain lam w + dDtVErr lam w) :=
      mul_le_mul_of_nonneg_left hdtV_le hg_nn
    dsimp only [dV_val]; unfold dDVMain dDVErr; linarith only [h1, h2]
  have hS1'_pos : 0 < 2 * (1 + w) ^ 2 * (1 + 4 * w) := by positivity
  have hI_bd : 2 * (∑' q, domWeight w q * ψI q) / S2_re w ≤
      2 * ((1 + w) * (1 + 3 * w) * dVfn lam w + w * (1 + w) ^ 2 * (dDVMain lam w + dDVErr lam w)) /
        (2 * (1 + w) ^ 2 * (1 + 4 * w)) := by
    have hratio_eq : (∑' q, domWeight w q * ψI q) / S2_re w =
        ((1 + w) * (1 + 3 * w) * dVfn lam w + w * (1 + w) ^ 2 * dV_val) / (2 * (1 + w) ^ 2 * (1 + 4 * w)) := by
      rw [eq_div_iff (ne_of_gt hS1'_pos)]; exact hderiv_eq
    rw [mul_div_assoc, hratio_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hS1'_pos)
    have hmul := mul_le_mul_of_nonneg_left hdV_le (show 0 ≤ w * (1 + w) ^ 2 by positivity)
    linarith only [hmul]
  rw [htot_split, add_div]
  unfold dTotHi; linarith only [hR_bd, hI_bd]

theorem prop_density {p tV0_lo tV0_hi g_lo g_hi : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2)
    (hhp : 0 < hFun rhoDom p) (hEp : 0 < 1 - rhoDom * (1 + p) ^ 2)
    (hD_rho : rhoDom * ((1 - p ^ 2) * (1 + hFun rhoDom p / (1 - rhoDom * (1 + p) ^ 2)) /
        (1 - rhoDom * (1 + p) ^ 2)) < 1)
    (hs0_range :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let D_lam := (1 - p ^ 2) * (1 + hp_v / Ep) / Ep
      let s0 := rhoDom * D_lam / (1 - rhoDom * D_lam)
      0 < s0 ∧ s0 < 1 / 3)
    (htV0_ord : 0 < tV0_lo ∧ tV0_lo < tV0_hi)
    (hW_bracket :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let D_lam := (1 - p ^ 2) * (1 + hp_v / Ep) / Ep
      let s0 := rhoDom * D_lam / (1 - rhoDom * D_lam)
      let h_s0 := hFun rhoDom s0
      let b_s0 := bFun rhoDom s0
      let H_star := h_s0 / rhoDom
      let P_b := H_star + (27 / 16 : ℝ) * b_s0
      let W_lo := 1 + tV0_lo * b_s0
      let W_hi := 1 + tV0_hi * b_s0
      P_b / 2 < W_lo ∧ W_lo ^ 2 - P_b * W_lo + H_star < 0 ∧ 0 < W_hi ^ 2 - P_b * W_hi + H_star)
    (hg_bracket :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      0 < g_lo ∧ g_lo < g_hi ∧ g_hi < c_star / 2 ∧ g_hi < 1 / 3 ∧
      0 < g_lo ^ 2 - c_star * g_lo + (1 / 3 : ℝ) * u_star ∧
      g_hi ^ 2 - c_star * g_hi + (1 / 3 : ℝ) * u_star < 0)
    (hcoeff_dg_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      0 ≤ (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam)
    (hdg_num_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      0 ≤ (4 / 9 : ℝ) * u_star - coeff_dg * g_lo)
    (hdg_le :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi) ≤ 4 / 9)
    (htV_lo_nn : 0 ≤ ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo))
    (hdtV_num_nn :
      let hp_v := hFun rhoDom p
      let Ep := 1 - rhoDom * (1 + p) ^ 2
      let Wlp := 1 + hp_v / Ep
      let u_star := hp_v / Wlp ^ 2
      let D_lam := (1 - p ^ 2) * Wlp / Ep
      let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
      let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
      let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi)
      let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo)
      0 ≤ 1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo) :
    let hp_v := hFun rhoDom p
    let Ep := 1 - rhoDom * (1 + p) ^ 2
    let Wlp := 1 + hp_v / Ep
    let u_star := hp_v / Wlp ^ 2
    let lam := u_star / rhoDom
    let D_lam := (1 - p ^ 2) * Wlp / Ep
    let c_star := (1 / 3 : ℝ) + (4 / 9 : ℝ) * u_star * D_lam
    let coeff_dg := (4 / 9 : ℝ) - (16 / 27 : ℝ) * u_star * D_lam
    let dg_hi := ((4 / 9 : ℝ) * u_star - coeff_dg * g_lo) / (c_star - 2 * g_hi)
    let tV_lo := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_hi) / ((1 / 3 : ℝ) - g_lo)
    let tV_hi := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_lo) / ((1 / 3 : ℝ) - g_hi)
    let dtV_hi := (1 + (16 / 27 : ℝ) * tV0_hi - ((4 / 9 : ℝ) - dg_hi) * tV_lo) / ((1 / 3 : ℝ) - g_hi)
    let V_hi := (1 / 2 : ℝ) + g_hi * tV_hi
    let dV_hi := 1 + dg_hi * tV_hi + g_hi * dtV_hi
    let mu_hi := (5 / 9 : ℝ) * V_hi + (1 / 6 : ℝ) * dV_hi
    0 < lam ∧ lam < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda lam q.1 + Lambda lam q.2.mirror)) / S2_re w ≤
        mu_hi + ε := by
  intro hp_v Ep Wlp u_star lam D_lam c_star coeff_dg dg_hi tV_lo tV_hi dtV_hi V_hi dV_hi mu_hi
  have hbr := prop_density_brackets hp0 hp hhp hEp hD_rho hs0_range htV0_ord hW_bracket hg_bracket
    hcoeff_dg_nn hdg_num_nn hdg_le htV_lo_nn hdtV_num_nn
  rcases hbr with ⟨hlam0, hlam1, hD_eq, hcm2_half, hhmg_half, hmu_ex_le⟩
  change 0 < lam at hlam0
  change lam < 1 at hlam1
  change D_re lam (1 / 2) = D_lam at hD_eq
  set g_half := g_re lam (1 / 2) (3 / 2)
  change 0 < c_star - 2 * g_half at hcm2_half
  change 0 < (1 / 3 : ℝ) - g_half at hhmg_half
  set dg_ex := ((4 / 9 : ℝ) * u_star - coeff_dg * g_half) / (c_star - 2 * g_half)
  set tV_ex := ((1 / 2 : ℝ) - (4 / 9 : ℝ) * tV0_re lam (1 / 2)) / ((1 / 3 : ℝ) - g_half)
  set dtV_ex := (1 + (16 / 27 : ℝ) * tV0_re lam (1 / 2) - ((4 / 9 : ℝ) - dg_ex) * tV_ex) / ((1 / 3 : ℝ) - g_half)
  set V_ex := (1 / 2 : ℝ) + g_half * tV_ex
  set dV_ex := 1 + dg_ex * tV_ex + g_half * dtV_ex
  set mu_ex := (5 / 9 : ℝ) * V_ex + (1 / 6 : ℝ) * dV_ex
  change mu_ex ≤ mu_hi at hmu_ex_le
  have hlam_u : lam * rhoDom = u_star := div_mul_cancel₀ u_star (by unfold rhoDom; norm_num)
  refine ⟨hlam0, hlam1, fun ε hε => ?_⟩
  have hcont_all := continuousOn_D_tV0_W (le_of_lt hlam0) hlam1
  have hnhds_sub : nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2)) ≤ nhdsWithin (1 / 2 : ℝ) (Set.Ioc 0 (1 / 2)) := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact ⟨hx.1, le_of_lt hx.2⟩
  have hD_tend : Filter.Tendsto (fun w => D_re lam w) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds D_lam) := by
    rw [← hD_eq]; exact (hcont_all.1 (1 / 2) ⟨by norm_num, le_refl _⟩).mono_left hnhds_sub
  have htV0_tend : Filter.Tendsto (fun w => tV0_re lam w) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (tV0_re lam (1 / 2))) :=
    (hcont_all.2.1 (1 / 2) ⟨by norm_num, le_refl _⟩).mono_left hnhds_sub
  have ht_tend : Filter.Tendsto tOfW (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds rhoDom) := by
    rw [← tOfW_half]; exact (hasDerivAt_tOfW (w := 1 / 2) (by norm_num)).continuousAt.continuousWithinAt
  have hg_tend : Filter.Tendsto (fun w => g_re lam w (1 + w)) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds g_half) := by
    have hW_t : Filter.Tendsto (fun w => W_re lam w (1 + w)) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (W_re lam (1 / 2) (3 / 2))) := by
      have h1 : Filter.Tendsto (fun w => W_re lam w (1 + w)) (nhdsWithin (1 / 2) (Set.Ioc 0 (1 / 2))) (nhds (W_re lam (1 / 2) (1 + 1 / 2))) :=
        hcont_all.2.2 (1 / 2) ⟨by norm_num, le_refl _⟩
      have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h12] at h1
      exact h1.mono_left hnhds_sub
    have hmul := ((tendsto_const_nhds (x := lam)).mul ht_tend).mul hW_t
    have heq : lam * rhoDom * W_re lam (1 / 2) (3 / 2) = g_half := by
      dsimp only [g_half]; unfold g_re; rw [tOfW_half]
    rwa [heq] at hmul
  have hh_tend : Filter.Tendsto dHfn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (1 / 3)) := by
    have h1 : ContinuousAt dHfn (1 / 2) := continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have h2 : Filter.Tendsto dHfn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dHfn (1 / 2))) := h1.continuousWithinAt
    rwa [show dHfn (1 / 2) = 1 / 3 by unfold dHfn; norm_num] at h2
  have hb_tend : Filter.Tendsto dBfn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (4 / 9)) := by
    have h1 : ContinuousAt dBfn (1 / 2) := continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
    have h2 : Filter.Tendsto dBfn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dBfn (1 / 2))) := h1.continuousWithinAt
    rwa [show dBfn (1 / 2) = 4 / 9 by unfold dBfn; norm_num] at h2
  have hc_tend : Filter.Tendsto (dCfn lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds c_star) := by
    have h1 := hh_tend.add (((tendsto_const_nhds (x := lam)).mul ht_tend).mul hD_tend |>.mul hb_tend)
    have heq : (1 / 3 : ℝ) + lam * rhoDom * D_lam * (4 / 9) = c_star := by
      dsimp only [c_star]; rw [hlam_u]; ring
    rwa [heq] at h1
  have herrD_t : Filter.Tendsto dErrD (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have h1 : ContinuousAt dErrD (1 / 2) := by unfold dErrD; fun_prop
    have h2 : Filter.Tendsto dErrD (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dErrD (1 / 2))) := h1.continuousWithinAt
    rwa [show dErrD (1 / 2) = 0 by unfold dErrD; norm_num] at h2
  have herrV0_t : Filter.Tendsto (dErrV0 lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have h1 := herrD_t.const_mul (1 - lam)⁻¹
    rw [mul_zero] at h1; exact h1
  have hh'_t : Filter.Tendsto dH'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (4 / 9)) := by
    have h1 : ContinuousAt dH'fn (1 / 2) := continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
    have h2 : Filter.Tendsto dH'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dH'fn (1 / 2))) := h1.continuousWithinAt
    rwa [show dH'fn (1 / 2) = 4 / 9 by unfold dH'fn; norm_num] at h2
  have hb'_t : Filter.Tendsto dB'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (-16 / 27)) := by
    have h1 : ContinuousAt dB'fn (1 / 2) := continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 3) (by norm_num)
    have h2 : Filter.Tendsto dB'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dB'fn (1 / 2))) := h1.continuousWithinAt
    rwa [show dB'fn (1 / 2) = -16 / 27 by unfold dB'fn; norm_num] at h2
  have ht'_t : Filter.Tendsto dT'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have h1 : ContinuousAt dT'fn (1 / 2) := (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      ((continuousAt_const.add continuousAt_id).pow 4) (by norm_num)
    have h2 : Filter.Tendsto dT'fn (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (dT'fn (1 / 2))) := h1.continuousWithinAt
    rwa [show dT'fn (1 / 2) = 0 by unfold dT'fn; norm_num] at h2
  have hdg_main_t : Filter.Tendsto (dDgMain lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds dg_ex) := by
    have hnum := ((hh'_t.mul (tendsto_const_nhds (x := lam))).mul ht_tend).add
        ((hh_tend.mul (tendsto_const_nhds (x := lam))).mul ht'_t) |>.sub
      ((hh'_t.add ((tendsto_const_nhds (x := lam)).mul (((ht'_t.mul hD_tend).mul hb_tend).add ((ht_tend.mul hD_tend).mul hb'_t)))).mul hg_tend)
    have hden := hc_tend.sub (hg_tend.const_mul 2)
    have hdiv := hnum.div hden (ne_of_gt hcm2_half)
    have heq : ((4 / 9 : ℝ) * lam * rhoDom + (1 / 3) * lam * 0 -
        ((4 / 9) + lam * (0 * D_lam * (4 / 9) + rhoDom * D_lam * (-16 / 27))) * g_half) / (c_star - 2 * g_half) = dg_ex := by
      dsimp only [dg_ex, coeff_dg]; rw [mul_assoc (4 / 9 : ℝ) lam rhoDom, hlam_u]
      have h1 : lam * (0 * D_lam * (4 / 9) + rhoDom * D_lam * (-16 / 27)) = -(16 / 27 : ℝ) * u_star * D_lam := by
        calc lam * (0 * D_lam * (4 / 9) + rhoDom * D_lam * (-16 / 27))
          = -(16 / 27 : ℝ) * (lam * rhoDom) * D_lam := by ring
          _ = -(16 / 27 : ℝ) * u_star * D_lam := by rw [hlam_u]
      rw [h1]; ring
    rwa [heq] at hdiv
  have hdg_err_t : Filter.Tendsto (dDgErr lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have hnum := ((((tendsto_const_nhds (x := lam)).mul ht_tend).mul herrD_t).mul hb_tend).mul hg_tend
    have hden := hc_tend.sub (hg_tend.const_mul 2)
    have hdiv := hnum.div hden (ne_of_gt hcm2_half)
    have h0 : lam * rhoDom * 0 * (4 / 9) * g_half / (c_star - 2 * g_half) = 0 := by ring
    rwa [h0] at hdiv
  have hid_t : Filter.Tendsto (fun w : ℝ => w) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (1 / 2)) :=
    continuousAt_id.continuousWithinAt
  have htV_t : Filter.Tendsto (dTVfn lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds tV_ex) :=
    (hid_t.sub (hb_tend.mul htV0_tend)).div (hh_tend.sub hg_tend) (ne_of_gt hhmg_half)
  have hV_t : Filter.Tendsto (dVfn lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds V_ex) :=
    hid_t.add (hg_tend.mul htV_t)
  have hdtV_main_t : Filter.Tendsto (dDtVMain lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds dtV_ex) := by
    have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb'_t.mul htV0_tend)).sub ((hh'_t.sub hdg_main_t).mul htV_t)
    have hdiv := hnum.div (hh_tend.sub hg_tend) (ne_of_gt hhmg_half)
    have heq : (1 - (-16 / 27 : ℝ) * tV0_re lam (1 / 2) - (4 / 9 - dg_ex) * tV_ex) / (1 / 3 - g_half) = dtV_ex := by
      dsimp only [dtV_ex]; ring
    rwa [heq] at hdiv
  have hdtV_err_t : Filter.Tendsto (dDtVErr lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have hdiv := ((hb_tend.mul herrV0_t).add (hdg_err_t.mul htV_t.abs)).div (hh_tend.sub hg_tend) (ne_of_gt hhmg_half)
    have h0 : (4 / 9 * 0 + 0 * |tV_ex|) / (1 / 3 - g_half) = 0 := by ring
    rwa [h0] at hdiv
  have hdV_main_t : Filter.Tendsto (dDVMain lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds dV_ex) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hdg_main_t.mul htV_t)).add (hg_tend.mul hdtV_main_t)
  have hdV_err_t : Filter.Tendsto (dDVErr lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have h1 := (hdg_err_t.mul htV_t.abs).add (hg_tend.mul hdtV_err_t)
    have h0 : 0 * |tV_ex| + g_half * 0 = 0 := by ring
    rwa [h0] at h1
  have hroot_t : Filter.Tendsto (dRootErr lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have hEq : dRootErr lam =ᶠ[nhdsWithin (1 / 2) (Set.Iio (1 / 2))]
        fun w => 2 * (1 - lam)⁻¹ * (1 - 2 * w) / (1 + 4 * w) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
      unfold dRootErr; rw [S1_re_eq hw.1 hw.2, S2_re_eq hw.1 hw.2]
      have hw0 : 0 < w := hw.1
      have hw_ne : w ≠ 0 := ne_of_gt hw0
      have h1pw : 1 + w ≠ 0 := by linarith only [hw0]
      have h2 : 1 - 2 * w ≠ 0 := by linarith only [hw.2]
      have h3 : 1 + 4 * w ≠ 0 := by linarith only [hw0]
      field_simp [hw_ne, h1pw, h2, h3]
    have hc : ContinuousAt (fun w : ℝ => 2 * (1 - lam)⁻¹ * (1 - 2 * w) / (1 + 4 * w)) (1 / 2) :=
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
    have ht0' : Filter.Tendsto (fun w : ℝ => 2 * (1 - lam)⁻¹ * (1 - 2 * w) / (1 + 4 * w))
        (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (2 * (1 - lam)⁻¹ * (1 - 2 * (1 / 2)) / (1 + 4 * (1 / 2)))) :=
      hc.continuousWithinAt
    rw [show 2 * (1 - lam)⁻¹ * (1 - 2 * (1 / 2 : ℝ)) / (1 + 4 * (1 / 2)) = 0 by ring] at ht0'
    exact ht0'.congr' hEq.symm
  have htot_t : Filter.Tendsto (dTotHi lam) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds mu_ex) := by
    have h1 : Filter.Tendsto (fun w : ℝ => (1 + w) * (1 + 3 * w)) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
        (nhds ((1 + 1 / 2) * (1 + 3 * (1 / 2)))) :=
      (show ContinuousAt (fun w : ℝ => (1 + w) * (1 + 3 * w)) (1 / 2) by fun_prop).continuousWithinAt
    have h2 : Filter.Tendsto (fun w : ℝ => w * (1 + w) ^ 2) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
        (nhds (1 / 2 * (1 + 1 / 2) ^ 2)) :=
      (show ContinuousAt (fun w : ℝ => w * (1 + w) ^ 2) (1 / 2) by fun_prop).continuousWithinAt
    have h3 : Filter.Tendsto (fun w : ℝ => 2 * (1 + w) ^ 2 * (1 + 4 * w)) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
        (nhds (2 * (1 + 1 / 2) ^ 2 * (1 + 4 * (1 / 2)))) :=
      (show ContinuousAt (fun w : ℝ => 2 * (1 + w) ^ 2 * (1 + 4 * w)) (1 / 2) by fun_prop).continuousWithinAt
    have hnum := ((h1.mul hV_t).add (h2.mul (hdV_main_t.add hdV_err_t))).const_mul 2
    have hdiv := (hnum.div h3 (by norm_num)).add hroot_t
    have heq : 2 * ((1 + 1 / 2) * (1 + 3 * (1 / 2)) * V_ex + 1 / 2 * (1 + 1 / 2) ^ 2 * (dV_ex + 0)) /
        (2 * (1 + 1 / 2) ^ 2 * (1 + 4 * (1 / 2))) + 0 = mu_ex := by
      dsimp only [mu_ex]; ring
    rwa [heq] at hdiv
  have hev_all : ∀ᶠ w in nhdsWithin (1 / 2) (Set.Iio (1 / 2)),
      (0 < w ∧ w < 1 / 2 ∧ 2 * g_re lam w (1 + w) < dCfn lam w ∧ g_re lam w (1 + w) < dHfn w) ∧
      dTotHi lam w < mu_ex + ε := by
    have h1 := Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : ∀ᶠ w in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), 0 < dCfn lam w - 2 * g_re lam w (1 + w) :=
      (hc_tend.sub (hg_tend.const_mul 2)).eventually (Ioi_mem_nhds hcm2_half)
    have h3 : ∀ᶠ w in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), 0 < dHfn w - g_re lam w (1 + w) :=
      (hh_tend.sub hg_tend).eventually (Ioi_mem_nhds hhmg_half)
    have h4 := htot_t.eventually (Iio_mem_nhds (show mu_ex < mu_ex + ε by linarith only [hε]))
    filter_upwards [h1, h2, h3, h4] with w hw hcm hhm ht
    exact ⟨⟨hw.1, hw.2, by linarith only [hcm], by linarith only [hhm]⟩, ht⟩
  rcases Metric.mem_nhdsWithin_iff.mp hev_all with ⟨δ, hδ_pos, hδ⟩
  set w₀ : ℝ := max (1 / 4) (1 / 2 - δ)
  refine ⟨w₀, by dsimp only [w₀]; positivity,
    by dsimp only [w₀]; rw [max_lt_iff]; exact ⟨by norm_num, by linarith only [hδ_pos]⟩,
    fun w hw1 hw2 => ?_⟩
  have hnb : ∀ x : ℝ, w₀ < x → x < 1 / 2 →
      0 < x ∧ x < 1 / 2 ∧ 2 * g_re lam x (1 + x) < dCfn lam x ∧ g_re lam x (1 + x) < dHfn x := by
    intro x hx1 hx2
    have hdist : dist x (1 / 2) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith only [hx2])]
      have hge : 1 / 2 - δ ≤ w₀ := le_max_right _ _
      linarith only [hx1, hge]
    exact (hδ ⟨hdist, hx2⟩).1
  have hpt := prop_density_pointwise hlam0 hlam1 hw1 hw2 hnb
  have hdist : dist w (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hw2])]
    have hge : 1 / 2 - δ ≤ w₀ := le_max_right _ _
    linarith only [hw1, hge]
  have htot := (hδ ⟨hdist, hw2⟩).2
  linarith only [hpt, htot, hmu_ex_le]

end Av1324C30aLB

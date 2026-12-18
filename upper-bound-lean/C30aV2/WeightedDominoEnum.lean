module

public import C30aV2.WeightedDominoRecur
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Av1324C30aUB

open Polynomial


lemma ps_coeff_mul_range (n : ℕ) (A B : PowerSeries ℝ) :
    PowerSeries.coeff n (A * B) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i A * PowerSeries.coeff (n - i) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) n

lemma ps_coeff_zero_mul (A B : PowerSeries ℝ) :
    PowerSeries.coeff 0 (A * B) = PowerSeries.coeff 0 A * PowerSeries.coeff 0 B := by
  rw [ps_coeff_mul_range]; simp

lemma ps_coeff_one_mul (A B : PowerSeries ℝ) :
    PowerSeries.coeff 1 (A * B) =
      PowerSeries.coeff 0 A * PowerSeries.coeff 1 B + PowerSeries.coeff 1 A * PowerSeries.coeff 0 B := by
  rw [ps_coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp

noncomputable def evalSeries (P : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (Polynomial.aeval W (P k))

lemma coeff_evalSeries (P : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (evalSeries P W) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (Polynomial.aeval W (P k)) :=
  PowerSeries.coeff_mk n _

lemma evalSeries_add (P Q : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) :
    evalSeries (fun k => P k + Q k) W = evalSeries P W + evalSeries Q W := by
  ext n
  simp only [coeff_evalSeries, map_add, Finset.sum_add_distrib]

lemma evalSeries_sub (P Q : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) :
    evalSeries (fun k => P k - Q k) W = evalSeries P W - evalSeries Q W := by
  ext n
  simp only [coeff_evalSeries, map_sub, Finset.sum_sub_distrib]

lemma evalSeries_const_mul (q : Polynomial ℝ) (P : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) :
    evalSeries (fun k => q * P k) W = Polynomial.aeval W q * evalSeries P W := by
  ext n
  rw [coeff_evalSeries, ps_coeff_mul_range]
  simp_rw [map_mul, ps_coeff_mul_range, coeff_evalSeries, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
  · intro _ _ _ _ h
    exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
  · intro x _
    dsimp only; rw [Nat.sub_right_comm]

lemma evalSeries_shift (P : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) :
    evalSeries P W = Polynomial.aeval W (P 0) + PowerSeries.X * evalSeries (fun k => P (k + 1)) W := by
  ext n
  cases n with
  | zero => simp [coeff_evalSeries]
  | succ n =>
    rw [coeff_evalSeries, map_add, PowerSeries.coeff_succ_X_mul, coeff_evalSeries, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]

lemma evalSeries_C (c : ℕ → ℝ) (W : PowerSeries ℝ) :
    evalSeries (fun k => Polynomial.C (c k)) W = PowerSeries.mk c := by
  ext n
  rw [coeff_evalSeries, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single n]
  · simp [Polynomial.aeval_C]
  · intro k hk hne
    have hpos : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.aeval_C, PowerSeries.coeff_C, hpos]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma evalSeries_cauchy (P Q : ℕ → Polynomial ℝ) (W : PowerSeries ℝ) :
    evalSeries (fun n => ∑ i ∈ Finset.range (n + 1), P i * Q (n - i)) W =
      evalSeries P W * evalSeries Q W := by
  ext n
  rw [coeff_evalSeries, ps_coeff_mul_range]
  simp_rw [map_sum, map_mul, ps_coeff_mul_range, coeff_evalSeries, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨⟨x.1.2 + x.2, x.1.2⟩, x.1.1 - x.1.2⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
      Finset.mem_range.mpr (by dsimp only; omega)⟩
  · intro x₁ hx₁ x₂ hx₂ h
    rcases Finset.mem_sigma.mp hx₁ with ⟨h1a, _⟩
    rcases Finset.mem_sigma.mp h1a with ⟨_, h2a⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨h1b, _⟩
    rcases Finset.mem_sigma.mp h1b with ⟨_, h2b⟩
    rw [Finset.mem_range] at h2a h2b
    have hf := congrArg Sigma.fst h
    have hs := congrArg Sigma.snd h
    have h_ia : x₁.1.2 + x₁.2 = x₂.1.2 + x₂.2 := congrArg Sigma.fst hf
    have h_i : x₁.1.2 = x₂.1.2 := congrArg Sigma.snd hf
    have h_ki : x₁.1.1 - x₁.1.2 = x₂.1.1 - x₂.1.2 := hs
    rcases x₁ with ⟨⟨k1, i1⟩, a1⟩
    rcases x₂ with ⟨⟨k2, i2⟩, a2⟩
    dsimp only at h_ia h_i h_ki h2a h2b
    have hk : k1 = k2 := by omega
    have ha : a1 = a2 := by omega
    subst hk; subst h_i; subst ha; rfl
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    refine ⟨⟨⟨y.1.2 + y.2, y.1.2⟩, y.1.1 - y.1.2⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        Finset.mem_range.mpr (by dsimp only; omega)⟩
    · rcases y with ⟨⟨r, i⟩, j⟩
      dsimp only at h1 h2 h3 ⊢
      congr 1
      · congr 1; omega
      · omega
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    dsimp only
    have e1 : x.1.2 + x.2 - x.1.2 = x.2 := by omega
    have e2 : n - (x.1.2 + x.2) - (x.1.1 - x.1.2) = n - x.1.1 - x.2 := by omega
    rw [e1, e2]

lemma coeff_mul_eq_of_le {A₁ A₂ B₁ B₂ : PowerSeries ℝ} (m : ℕ)
    (hA : ∀ j ≤ m, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂)
    (hB : ∀ j ≤ m, PowerSeries.coeff j B₁ = PowerSeries.coeff j B₂) :
    ∀ j ≤ m, PowerSeries.coeff j (A₁ * B₁) = PowerSeries.coeff j (A₂ * B₂) := by
  intro j hj
  rw [ps_coeff_mul_range, ps_coeff_mul_range]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have hj_le : j - i ≤ m := by omega
  rw [hA i hi_le, hB (j - i) hj_le]

lemma coeff_pow_eq_of_le {W₁ W₂ : PowerSeries ℝ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) (d : ℕ) :
    ∀ j ≤ m, PowerSeries.coeff j (W₁ ^ d) = PowerSeries.coeff j (W₂ ^ d) := by
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_le m ih hW j hj

lemma coeff_aeval_eq_of_le {W₁ W₂ : PowerSeries ℝ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) (p : Polynomial ℝ) :
    ∀ j ≤ m, PowerSeries.coeff j (Polynomial.aeval W₁ p) = PowerSeries.coeff j (Polynomial.aeval W₂ p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro j hj; simp only [map_add, ihp j hj, ihq j hj]
  | monomial d a =>
    intro j hj
    simp only [Polynomial.aeval_monomial]
    exact coeff_mul_eq_of_le m (fun _ _ => rfl) (coeff_pow_eq_of_le m hW d) j hj

lemma coeff_evalSeries_eq_of_le (P : ℕ → Polynomial ℝ) {W₁ W₂ : PowerSeries ℝ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) :
    ∀ j ≤ m, PowerSeries.coeff j (evalSeries P W₁) = PowerSeries.coeff j (evalSeries P W₂) := by
  intro j hj
  rw [coeff_evalSeries, coeff_evalSeries]
  apply Finset.sum_congr rfl; intro k _
  exact coeff_aeval_eq_of_le m hW (P k) (j - k) (by omega)

lemma eq_zero_of_mul_eq_zero_at {A B : PowerSeries ℝ} (d : ℕ)
    (hzero : ∀ j < d, PowerSeries.coeff j A = 0)
    (hne : PowerSeries.coeff d A ≠ 0)
    (hmul : A * B = 0) : B = 0 := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : PowerSeries.coeff (d + n) (A * B) = 0 := by rw [hmul]; simp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)] at h0
    have hsingle : ∑ i ∈ Finset.range (d + n + 1),
        PowerSeries.coeff i A * PowerSeries.coeff (d + n - i) B =
        PowerSeries.coeff d A * PowerSeries.coeff n B := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne_d
        by_cases hlt : i < d
        · rw [hzero i hlt, zero_mul]
        · have hsub_lt : d + n - i < n := by have := Finset.mem_range.mp hi; omega
          rw [ih _ hsub_lt, map_zero, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne


noncomputable def weightedDominoSeries (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (weightedDominoSum x y)

lemma coeff_weightedDominoSeries_zero (x y : ℝ) :
    PowerSeries.coeff 0 (weightedDominoSeries x y) = 1 := by
  rw [weightedDominoSeries, PowerSeries.coeff_mk, ← dominoPolyXY_eval_one, dominoPolyXY_zero]
  simp

lemma domino_xy_series_equations (x y : ℝ) (W : PowerSeries ℝ) :
    let z : PowerSeries ℝ := PowerSeries.X
    let cx : PowerSeries ℝ := PowerSeries.C x
    let cy : PowerSeries ℝ := PowerSeries.C y
    let c0 := weightedDominoSeries x y
    let F := evalSeries (dominoPolyXY x y) W
    let G := evalSeries (dominoGPolyXY x y) W
    let Fp := evalSeries (fun k => Polynomial.derivative (dominoPolyXY x y k)) W
    let Gp := evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y k)) W
    (1 - cx * z * F) * G = 1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2 ∧
    (W - 1) * (F - G) = z * ((W - 1) * (1 + cy * (W - 1)) * F + cx * W * (F - c0)) ∧
    (1 - cx * z * F) * Gp = cx * z * Fp * G + (1 - cx) * z * Fp + 2 * cx * (cy - 1) * z ^ 2 * F * Fp ∧
    (F - G) + (W - 1) * (Fp - Gp) =
      z * ((1 + 2 * cy * (W - 1)) * F + (W - 1) * (1 + cy * (W - 1)) * Fp + cx * (F - c0) + cx * W * Fp) := by
  intro z cx cy c0 F G Fp Gp
  have hG_rec_shift : evalSeries (fun k => dominoGPolyXY x y (k + 1)) W =
      (1 - cx) * F + cx * (F * G) + z * (cx * (cy - 1) * (F * F)) := by
    have hsh := evalSeries_shift (fun k => dominoGPolyXY x y (k + 1)) W
    have h1_0 : Polynomial.aeval W (dominoGPolyXY x y 1) = 1 := by
      rw [dominoGPolyXY_one, dominoPolyXY_zero, map_one]
    have h2_fn : (fun k => dominoGPolyXY x y (k + 2)) =
        (fun k =>
          Polynomial.C (1 - x) * dominoPolyXY x y (k + 1) +
          Polynomial.C x * (∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * dominoGPolyXY x y (k + 1 - i)) +
          Polynomial.C (x * (y - 1)) * (∑ i ∈ Finset.range (k + 1), dominoPolyXY x y i * dominoPolyXY x y (k - i))) :=
      funext (dominoGPolyXY_succ_succ x y)
    have hF_sh := evalSeries_shift (dominoPolyXY x y) W
    have hFG_sh := evalSeries_shift (fun n => ∑ i ∈ Finset.range (n + 1), dominoPolyXY x y i * dominoGPolyXY x y (n - i)) W
    rw [dominoPolyXY_zero, map_one] at hF_sh
    rw [evalSeries_cauchy] at hFG_sh
    have hFG0 : Polynomial.aeval W (∑ i ∈ Finset.range 1, dominoPolyXY x y i * dominoGPolyXY x y (0 - i)) = 1 := by
      simp [dominoPolyXY_zero, dominoGPolyXY_zero]
    rw [hFG0] at hFG_sh
    rw [h1_0, h2_fn, evalSeries_add, evalSeries_add, evalSeries_const_mul, evalSeries_const_mul,
        evalSeries_const_mul, evalSeries_cauchy] at hsh
    simp only [Polynomial.aeval_C, map_sub, map_mul, map_one] at hsh
    rw [show algebraMap ℝ (PowerSeries ℝ) = PowerSeries.C from rfl] at hsh
    have hF1 : z * evalSeries (fun k => dominoPolyXY x y (k + 1)) W = F - 1 := by linear_combination -hF_sh
    have hFG1 : z * evalSeries (fun k => ∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * dominoGPolyXY x y (k + 1 - i)) W = F * G - 1 := by
      linear_combination -hFG_sh
    calc evalSeries (fun k => dominoGPolyXY x y (k + 1)) W
        = 1 + (1 - cx) * (z * evalSeries (fun k => dominoPolyXY x y (k + 1)) W)
            + cx * (z * evalSeries (fun k => ∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * dominoGPolyXY x y (k + 1 - i)) W)
            + z * (cx * (cy - 1) * (F * F)) := by
              rw [hsh]; dsimp only [z, cx, cy, F, G]; ring
      _ = 1 + (1 - cx) * (F - 1) + cx * (F * G - 1) + z * (cx * (cy - 1) * (F * F)) := by
            rw [hF1, hFG1]
      _ = (1 - cx) * F + cx * (F * G) + z * (cx * (cy - 1) * (F * F)) := by ring
  have hG_eq : G = 1 + z * ((1 - cx) * F + cx * (F * G) + z * (cx * (cy - 1) * (F * F))) := by
    have hsh := evalSeries_shift (dominoGPolyXY x y) W
    rw [dominoGPolyXY_zero, map_one, hG_rec_shift] at hsh
    exact hsh
  have h1 : (1 - cx * z * F) * G = 1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2 := by
    linear_combination hG_eq
  have hFG_shift : F - G = z * evalSeries (fun k => dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1)) W := by
    have hF := evalSeries_shift (dominoPolyXY x y) W
    have hG := evalSeries_shift (dominoGPolyXY x y) W
    rw [dominoPolyXY_zero, map_one] at hF
    rw [dominoGPolyXY_zero, map_one] at hG
    rw [evalSeries_sub]; linear_combination hF - hG
  have h2 : (W - 1) * (F - G) = z * ((W - 1) * (1 + cy * (W - 1)) * F + cx * W * (F - c0)) := by
    have hmul : evalSeries (fun k => (X - 1 : Polynomial ℝ) * (dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1))) W =
        (W - 1) * evalSeries (fun k => dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1)) W := by
      rw [evalSeries_const_mul]; simp
    have hrhs_fn : (fun k => (X - 1 : Polynomial ℝ) * (dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1))) =
        (fun k =>
          (X - 1) * (1 + Polynomial.C y * (X - 1)) * dominoPolyXY x y k +
          Polynomial.C x * X * (dominoPolyXY x y k - Polynomial.C (weightedDominoSum x y k))) :=
      funext (dominoPolyXY_succ_eq x y)
    rw [hrhs_fn, evalSeries_add, evalSeries_const_mul, evalSeries_const_mul, evalSeries_sub, evalSeries_C] at hmul
    simp only [map_mul, map_add, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at hmul
    rw [hFG_shift]
    calc (W - 1) * (z * evalSeries (fun k => dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1)) W)
        = z * ((W - 1) * evalSeries (fun k => dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1)) W) := by ring
      _ = z * ((W - 1) * (1 + cy * (W - 1)) * F + cx * W * (F - c0)) := by rw [← hmul]; rfl
  have hGp_rec_shift : evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y (k + 1))) W =
      (1 - cx) * Fp + cx * (Fp * G + F * Gp) + z * (2 * cx * (cy - 1) * (F * Fp)) := by
    have hsh := evalSeries_shift (fun k => Polynomial.derivative (dominoGPolyXY x y (k + 1))) W
    have h1_0 : Polynomial.aeval W (Polynomial.derivative (dominoGPolyXY x y 1)) = 0 := by
      rw [dominoGPolyXY_one, dominoPolyXY_zero]; simp
    have hd_rec : ∀ k, Polynomial.derivative (dominoGPolyXY x y (k + 2)) =
        Polynomial.C (1 - x) * Polynomial.derivative (dominoPolyXY x y (k + 1)) +
        Polynomial.C x * ((∑ i ∈ Finset.range (k + 2), Polynomial.derivative (dominoPolyXY x y i) * dominoGPolyXY x y (k + 1 - i)) +
                          (∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * Polynomial.derivative (dominoGPolyXY x y (k + 1 - i)))) +
        Polynomial.C (2 * (x * (y - 1))) * (∑ i ∈ Finset.range (k + 1), dominoPolyXY x y i * Polynomial.derivative (dominoPolyXY x y (k - i))) := by
      intro k
      have hd := congrArg Polynomial.derivative (dominoGPolyXY_succ_succ x y k)
      have hsum1 : Polynomial.derivative (∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * dominoGPolyXY x y (k + 1 - i)) =
          (∑ i ∈ Finset.range (k + 2), Polynomial.derivative (dominoPolyXY x y i) * dominoGPolyXY x y (k + 1 - i)) +
          (∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * Polynomial.derivative (dominoGPolyXY x y (k + 1 - i))) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => Polynomial.derivative_mul)
      have hsum2 : Polynomial.derivative (∑ i ∈ Finset.range (k + 1), dominoPolyXY x y i * dominoPolyXY x y (k - i)) =
          2 * (∑ i ∈ Finset.range (k + 1), dominoPolyXY x y i * Polynomial.derivative (dominoPolyXY x y (k - i))) := by
        rw [map_sum]
        have hsplit : ∑ i ∈ Finset.range (k + 1), Polynomial.derivative (dominoPolyXY x y i * dominoPolyXY x y (k - i)) =
            (∑ i ∈ Finset.range (k + 1), Polynomial.derivative (dominoPolyXY x y i) * dominoPolyXY x y (k - i)) +
            (∑ i ∈ Finset.range (k + 1), dominoPolyXY x y i * Polynomial.derivative (dominoPolyXY x y (k - i))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => Polynomial.derivative_mul)
        rw [hsplit, two_mul]
        congr 1
        rw [← Finset.sum_range_reflect (fun i => dominoPolyXY x y i * Polynomial.derivative (dominoPolyXY x y (k - i))) (k + 1)]
        apply Finset.sum_congr rfl; intro i hi
        have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have e1 : k + 1 - 1 - i = k - i := by omega
        have e2 : k - (k - i) = i := by omega
        rw [e1, e2, mul_comm]
      simp only [map_add, Polynomial.derivative_C_mul] at hd
      rw [hd, hsum1, hsum2]
      simp only [map_mul, map_ofNat]
      ring
    have hFp_sh := evalSeries_shift (fun k => Polynomial.derivative (dominoPolyXY x y k)) W
    have hFp0 : Polynomial.aeval W (Polynomial.derivative (dominoPolyXY x y 0)) = 0 := by
      rw [dominoPolyXY_zero]; simp
    rw [hFp0, zero_add] at hFp_sh
    have hFpG_sh := evalSeries_shift (fun n => ∑ i ∈ Finset.range (n + 1), Polynomial.derivative (dominoPolyXY x y i) * dominoGPolyXY x y (n - i)) W
    have hFGp_sh := evalSeries_shift (fun n => ∑ i ∈ Finset.range (n + 1), dominoPolyXY x y i * Polynomial.derivative (dominoGPolyXY x y (n - i))) W
    rw [evalSeries_cauchy (fun i => Polynomial.derivative (dominoPolyXY x y i)) (dominoGPolyXY x y)] at hFpG_sh
    rw [evalSeries_cauchy (dominoPolyXY x y) (fun i => Polynomial.derivative (dominoGPolyXY x y i))] at hFGp_sh
    have hFpG0 : Polynomial.aeval W (∑ i ∈ Finset.range 1, Polynomial.derivative (dominoPolyXY x y i) * dominoGPolyXY x y (0 - i)) = 0 := by
      simp [dominoPolyXY_zero]
    have hFGp0 : Polynomial.aeval W (∑ i ∈ Finset.range 1, dominoPolyXY x y i * Polynomial.derivative (dominoGPolyXY x y (0 - i))) = 0 := by
      simp [dominoGPolyXY_zero]
    rw [hFpG0, zero_add] at hFpG_sh
    rw [hFGp0, zero_add] at hFGp_sh
    rw [h1_0, zero_add, funext hd_rec, evalSeries_add, evalSeries_add,
        evalSeries_const_mul, evalSeries_const_mul, evalSeries_add,
        evalSeries_const_mul,
        evalSeries_cauchy (dominoPolyXY x y) (fun i => Polynomial.derivative (dominoPolyXY x y i))] at hsh
    simp only [Polynomial.aeval_C, map_mul, map_sub, map_one, map_ofNat] at hsh
    rw [show algebraMap ℝ (PowerSeries ℝ) = PowerSeries.C from rfl] at hsh
    calc evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y (k + 1))) W
        = (1 - cx) * (z * evalSeries (fun k => Polynomial.derivative (dominoPolyXY x y (k + 1))) W)
          + cx * ((z * evalSeries (fun k => ∑ i ∈ Finset.range (k + 2), Polynomial.derivative (dominoPolyXY x y i) * dominoGPolyXY x y (k + 1 - i)) W) +
                  (z * evalSeries (fun k => ∑ i ∈ Finset.range (k + 2), dominoPolyXY x y i * Polynomial.derivative (dominoGPolyXY x y (k + 1 - i))) W))
          + z * (2 * cx * (cy - 1) * (F * Fp)) := by
            rw [hsh]; dsimp only [z, cx, cy, F, G, Fp, Gp]; ring
      _ = (1 - cx) * Fp + cx * (Fp * G + F * Gp) + z * (2 * cx * (cy - 1) * (F * Fp)) := by
            rw [← hFp_sh, ← hFpG_sh, ← hFGp_sh]
  have hGp_eq : Gp = z * ((1 - cx) * Fp + cx * (Fp * G + F * Gp) + z * (2 * cx * (cy - 1) * (F * Fp))) := by
    have hsh := evalSeries_shift (fun k => Polynomial.derivative (dominoGPolyXY x y k)) W
    have h0 : Polynomial.aeval W (Polynomial.derivative (dominoGPolyXY x y 0)) = 0 := by
      rw [dominoGPolyXY_zero]; simp
    rw [h0, zero_add, hGp_rec_shift] at hsh
    exact hsh
  have h3 : (1 - cx * z * F) * Gp = cx * z * Fp * G + (1 - cx) * z * Fp + 2 * cx * (cy - 1) * z ^ 2 * F * Fp := by
    linear_combination hGp_eq
  have hFpGp_shift : Fp - Gp = z * evalSeries (fun k =>
      Polynomial.derivative (dominoPolyXY x y (k + 1)) - Polynomial.derivative (dominoGPolyXY x y (k + 1))) W := by
    have hFp := evalSeries_shift (fun k => Polynomial.derivative (dominoPolyXY x y k)) W
    have hGp := evalSeries_shift (fun k => Polynomial.derivative (dominoGPolyXY x y k)) W
    have h0F : Polynomial.derivative (dominoPolyXY x y 0) = 0 := by rw [dominoPolyXY_zero]; simp
    have h0G : Polynomial.derivative (dominoGPolyXY x y 0) = 0 := by rw [dominoGPolyXY_zero]; simp
    rw [h0F, map_zero, zero_add] at hFp
    rw [h0G, map_zero, zero_add] at hGp
    rw [evalSeries_sub]; linear_combination hFp - hGp
  have h4 : (F - G) + (W - 1) * (Fp - Gp) =
      z * ((1 + 2 * cy * (W - 1)) * F + (W - 1) * (1 + cy * (W - 1)) * Fp + cx * (F - c0) + cx * W * Fp) := by
    have hderiv_rec : ∀ k,
        (dominoPolyXY x y (k + 1) - dominoGPolyXY x y (k + 1)) +
        (X - 1 : Polynomial ℝ) * (Polynomial.derivative (dominoPolyXY x y (k + 1)) - Polynomial.derivative (dominoGPolyXY x y (k + 1))) =
        (1 + 2 * Polynomial.C y * (X - 1)) * dominoPolyXY x y k +
        (X - 1) * (1 + Polynomial.C y * (X - 1)) * Polynomial.derivative (dominoPolyXY x y k) +
        Polynomial.C x * (dominoPolyXY x y k - Polynomial.C (weightedDominoSum x y k)) +
        Polynomial.C x * X * Polynomial.derivative (dominoPolyXY x y k) := by
      intro k
      have hd := congrArg Polynomial.derivative (dominoPolyXY_succ_eq x y k)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_C,
        sub_zero, zero_add, zero_mul, one_mul, mul_one] at hd
      linear_combination hd
    have hev := congrArg (fun fn => evalSeries fn W) (funext hderiv_rec)
    simp only [evalSeries_add, evalSeries_sub, evalSeries_const_mul, evalSeries_C,
      map_add, map_sub, map_mul, map_one, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    rw [show algebraMap ℝ (PowerSeries ℝ) = PowerSeries.C from rfl] at hev
    rw [evalSeries_sub] at hFG_shift hFpGp_shift
    rw [hFG_shift, hFpGp_shift]
    calc z * (evalSeries (fun k => dominoPolyXY x y (k + 1)) W - evalSeries (fun k => dominoGPolyXY x y (k + 1)) W) +
          (W - 1) * (z * (evalSeries (fun k => Polynomial.derivative (dominoPolyXY x y (k + 1))) W - evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y (k + 1))) W))
        = z * ((evalSeries (fun k => dominoPolyXY x y (k + 1)) W - evalSeries (fun k => dominoGPolyXY x y (k + 1)) W) +
            (W - 1) * (evalSeries (fun k => Polynomial.derivative (dominoPolyXY x y (k + 1))) W - evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y (k + 1))) W)) := by ring
      _ = z * ((1 + 2 * cy * (W - 1)) * F + (W - 1) * (1 + cy * (W - 1)) * Fp + cx * (F - c0) + cx * W * Fp) := by
            rw [hev]; rfl
  exact ⟨h1, h2, h3, h4⟩


noncomputable def rhsCoreXY (x y : ℝ) (W : PowerSeries ℝ) : PowerSeries ℝ :=
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  let c0 := weightedDominoSeries x y
  let F := evalSeries (dominoPolyXY x y) W
  (W ^ 2 * cy + W * c0 * cx ^ 2 * z - 2 * W * cy + 2 * W + cx + cy - 2) -
    2 * cx * (W ^ 2 * cy * z + W * cx * z - 3 * W * cy * z + 2 * W * z - W + 2 * cy * z - 2 * z + 1) * F

lemma coeff_rhsCoreXY_eq_of_le (x y : ℝ) {W₁ W₂ : PowerSeries ℝ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) :
    ∀ j ≤ m, PowerSeries.coeff j (rhsCoreXY x y W₁) = PowerSeries.coeff j (rhsCoreXY x y W₂) := by
  intro j hj
  unfold rhsCoreXY
  dsimp only
  have hW2 := coeff_pow_eq_of_le m hW 2
  have hF := coeff_evalSeries_eq_of_le (dominoPolyXY x y) m hW
  have hcm : ∀ (P : PowerSeries ℝ), ∀ i ≤ m, PowerSeries.coeff i P = PowerSeries.coeff i P := fun _ _ _ => rfl
  have h_mul : ∀ {A₁ A₂ B₁ B₂ : PowerSeries ℝ},
      (∀ i ≤ m, PowerSeries.coeff i A₁ = PowerSeries.coeff i A₂) →
      (∀ i ≤ m, PowerSeries.coeff i B₁ = PowerSeries.coeff i B₂) →
      ∀ i ≤ m, PowerSeries.coeff i (A₁ * B₁) = PowerSeries.coeff i (A₂ * B₂) :=
    fun hA hB => coeff_mul_eq_of_le m hA hB
  have h_add : ∀ {A₁ A₂ B₁ B₂ : PowerSeries ℝ},
      (∀ i ≤ m, PowerSeries.coeff i A₁ = PowerSeries.coeff i A₂) →
      (∀ i ≤ m, PowerSeries.coeff i B₁ = PowerSeries.coeff i B₂) →
      ∀ i ≤ m, PowerSeries.coeff i (A₁ + B₁) = PowerSeries.coeff i (A₂ + B₂) :=
    fun hA hB i hi => by simp only [map_add, hA i hi, hB i hi]
  have h_sub : ∀ {A₁ A₂ B₁ B₂ : PowerSeries ℝ},
      (∀ i ≤ m, PowerSeries.coeff i A₁ = PowerSeries.coeff i A₂) →
      (∀ i ≤ m, PowerSeries.coeff i B₁ = PowerSeries.coeff i B₂) →
      ∀ i ≤ m, PowerSeries.coeff i (A₁ - B₁) = PowerSeries.coeff i (A₂ - B₂) :=
    fun hA hB i hi => by simp only [map_sub, hA i hi, hB i hi]
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  let c0 : PowerSeries ℝ := weightedDominoSeries x y
  have h1 := h_sub (h_add (h_add (h_add (h_sub (h_add (h_mul hW2 (hcm cy)) (h_mul (h_mul (h_mul hW (hcm c0)) (hcm (cx ^ 2))) (hcm z))) (h_mul (h_mul (hcm 2) hW) (hcm cy))) (h_mul (hcm 2) hW)) (hcm cx)) (hcm cy)) (hcm 2)
  have h2_in := h_add (h_sub (h_add (h_sub (h_add (h_sub (h_add (h_mul (h_mul hW2 (hcm cy)) (hcm z)) (h_mul (h_mul hW (hcm cx)) (hcm z))) (h_mul (h_mul (h_mul (hcm 3) hW) (hcm cy)) (hcm z))) (h_mul (h_mul (hcm 2) hW) (hcm z))) hW) (h_mul (h_mul (hcm 2) (hcm cy)) (hcm z))) (h_mul (hcm 2) (hcm z))) (hcm 1)
  have h2 := h_mul (h_mul (hcm (2 * cx)) h2_in) hF
  exact h_sub h1 h2 j hj

noncomputable def VTruncXY (x y : ℝ) : ℕ → PowerSeries ℝ
  | 0 => 0
  | n + 1 => PowerSeries.mk fun k =>
      if k ≤ n then PowerSeries.coeff k (VTruncXY x y n)
      else if k = n + 1 then PowerSeries.coeff n (rhsCoreXY x y (1 + VTruncXY x y n))
      else 0

lemma coeff_VTruncXY_mono (x y : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    ∀ k ≤ n, PowerSeries.coeff k (VTruncXY x y m) = PowerSeries.coeff k (VTruncXY x y n) := by
  induction m with
  | zero =>
    intro k hk; have hn : n = 0 := Nat.eq_zero_of_le_zero hnm; subst hn; rfl
  | succ m ih =>
    intro k hk
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hnm' : n ≤ m := Nat.le_of_lt_succ hlt
      have hkm : k ≤ m := le_trans hk hnm'
      simp only [VTruncXY, PowerSeries.coeff_mk, hkm, ↓reduceIte]
      exact ih hnm' k hk

noncomputable def VSeriesXY (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (VTruncXY x y n)

lemma coeff_VSeriesXY_eq_VTruncXY (x y : ℝ) (n : ℕ) :
    ∀ k ≤ n, PowerSeries.coeff k (VSeriesXY x y) = PowerSeries.coeff k (VTruncXY x y n) := by
  intro k hk
  simp only [VSeriesXY, PowerSeries.coeff_mk]
  exact (coeff_VTruncXY_mono x y k n hk k (le_refl k)).symm

lemma VSeriesXY_eq (x y : ℝ) : VSeriesXY x y = PowerSeries.X * rhsCoreXY x y (1 + VSeriesXY x y) := by
  ext n
  cases n with
  | zero => simp [VSeriesXY, VTruncXY]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [VSeriesXY, PowerSeries.coeff_mk]
    have hnot : ¬ (n + 1 ≤ n) := by omega
    simp only [VTruncXY, PowerSeries.coeff_mk, hnot, ↓reduceIte]
    have hW : ∀ j ≤ n, PowerSeries.coeff j (1 + VTruncXY x y n) = PowerSeries.coeff j (1 + VSeriesXY x y) := by
      intro j hj
      simp only [map_add, coeff_VSeriesXY_eq_VTruncXY x y n j hj]
    exact coeff_rhsCoreXY_eq_of_le x y n hW n (le_refl n)

noncomputable def polyE_xy (x y : ℝ) (c0 : PowerSeries ℝ) : PowerSeries ℝ :=
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  2 * c0 ^ 3 * cx ^ 4 * cy * z ^ 5 - 2 * c0 ^ 3 * cx ^ 4 * z ^ 5 + c0 ^ 3 * cx ^ 4 * z ^ 4
  - c0 ^ 2 * cx ^ 4 * z ^ 4 - 6 * c0 ^ 2 * cx ^ 3 * cy * z ^ 4 + 8 * c0 ^ 2 * cx ^ 3 * z ^ 4
  - 4 * c0 ^ 2 * cx ^ 3 * z ^ 3 + 27 * c0 ^ 2 * cx ^ 2 * cy ^ 2 * z ^ 4
  - 36 * c0 ^ 2 * cx ^ 2 * cy * z ^ 4 + 18 * c0 ^ 2 * cx ^ 2 * cy * z ^ 3 + 8 * c0 ^ 2 * cx ^ 2 * z ^ 4
  - 8 * c0 ^ 2 * cx ^ 2 * z ^ 3 + 2 * c0 ^ 2 * cx ^ 2 * z ^ 2 + 4 * c0 * cx ^ 3 * z ^ 3
  - 12 * c0 * cx ^ 2 * cy * z ^ 3 - 4 * c0 * cx ^ 2 * z ^ 3 + 2 * c0 * cx ^ 2 * z ^ 2
  + 36 * c0 * cx * cy * z ^ 3 - 18 * c0 * cx * cy * z ^ 2 - 16 * c0 * cx * z ^ 3 + 16 * c0 * cx * z ^ 2
  - 4 * c0 * cx * z - 8 * c0 * z ^ 3 + 12 * c0 * z ^ 2 - 6 * c0 * z + c0 - 4 * cx ^ 2 * z ^ 2
  + 16 * cx * cy * z ^ 2 - 8 * cx * z ^ 2 + 4 * cx * z - 4 * z ^ 2 + 4 * z - 1

noncomputable def otherFac_xy (x y : ℝ) (c0 : PowerSeries ℝ) : PowerSeries ℝ :=
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  c0 ^ 2 * cx ^ 3 * z ^ 3 - 3 * c0 * cx ^ 2 * z ^ 2 + c0 * cx * cy * z ^ 2 - 2 * c0 * cx * z ^ 2
  + c0 * cx * z + 2 * cx * z + 2 * z - 1

section BezoutIdentity
variable {R : Type*} [CommRing R]

private def bezU0_k0 (cx cy z : R) : R :=
  (((-64 * cx ^ 5 * z ^ 5 + 400 * cx ^ 4 * cy * z ^ 5 - 320 * cx ^ 4 * z ^ 5 + 160 * cx ^ 4 * z ^ 4 - 608 * cx ^ 3 * cy ^ 2 * z ^ 5 + 1296 * cx ^ 3 * cy * z ^ 5 - 648 * cx ^ 3 * cy * z ^ 4 - 640 * cx ^ 3 * z ^ 5) + ((640 * cx ^ 3 * z ^ 4 - 160 * cx ^ 3 * z ^ 3 + 144 * cx ^ 2 * cy ^ 3 * z ^ 5 - 1024 * cx ^ 2 * cy ^ 2 * z ^ 5 + 512 * cx ^ 2 * cy ^ 2 * z ^ 4 + 1488 * cx ^ 2 * cy * z ^ 5 - 1488 * cx ^ 2 * cy * z ^ 4 + 372 * cx ^ 2 * cy * z ^ 3) + (-640 * cx ^ 2 * z ^ 5 + 960 * cx ^ 2 * z ^ 4 - 480 * cx ^ 2 * z ^ 3 + 80 * cx ^ 2 * z ^ 2 + 112 * cx * cy ^ 3 * z ^ 5 - 56 * cx * cy ^ 3 * z ^ 4 - 448 * cx * cy ^ 2 * z ^ 5 + 448 * cx * cy ^ 2 * z ^ 4))) + (((-112 * cx * cy ^ 2 * z ^ 3 + 688 * cx * cy * z ^ 5 - 1032 * cx * cy * z ^ 4 + 516 * cx * cy * z ^ 3 - 86 * cx * cy * z ^ 2 - 320 * cx * z ^ 5 + 640 * cx * z ^ 4 - 480 * cx * z ^ 3) + (160 * cx * z ^ 2 - 20 * cx * z - 32 * cy ^ 2 * z ^ 5 + 48 * cy ^ 2 * z ^ 4 - 24 * cy ^ 2 * z ^ 3 + 4 * cy ^ 2 * z ^ 2 + 96 * cy * z ^ 5 - 192 * cy * z ^ 4)) + ((144 * cy * z ^ 3 - 48 * cy * z ^ 2 + 6 * cy * z - 64 * z ^ 5 + 160 * z ^ 4 - 160 * z ^ 3 + 80 * z ^ 2 - 20 * z) + (2))))
private def bezU0_k1 (cx cy z : R) : R :=
  (((160 * cx ^ 6 * z ^ 6 - 952 * cx ^ 5 * cy * z ^ 6 + 640 * cx ^ 5 * z ^ 6 - 320 * cx ^ 5 * z ^ 5 + 1512 * cx ^ 4 * cy ^ 2 * z ^ 6 - 2400 * cx ^ 4 * cy * z ^ 6 + 1200 * cx ^ 4 * cy * z ^ 5 + 960 * cx ^ 4 * z ^ 6) + (-960 * cx ^ 4 * z ^ 5 + 240 * cx ^ 4 * z ^ 4 - 568 * cx ^ 3 * cy ^ 3 * z ^ 6 + 2000 * cx ^ 3 * cy ^ 2 * z ^ 6 - 1000 * cx ^ 3 * cy ^ 2 * z ^ 5 - 1944 * cx ^ 3 * cy * z ^ 6 + 1944 * cx ^ 3 * cy * z ^ 5 - 486 * cx ^ 3 * cy * z ^ 4)) + ((640 * cx ^ 3 * z ^ 6 - 960 * cx ^ 3 * z ^ 5 + 480 * cx ^ 3 * z ^ 4 - 80 * cx ^ 3 * z ^ 3 + 72 * cx ^ 2 * cy ^ 4 * z ^ 6 - 352 * cx ^ 2 * cy ^ 3 * z ^ 6 + 176 * cx ^ 2 * cy ^ 3 * z ^ 5 + 600 * cx ^ 2 * cy ^ 2 * z ^ 6) + ((-600 * cx ^ 2 * cy ^ 2 * z ^ 5 + 150 * cx ^ 2 * cy ^ 2 * z ^ 4 - 496 * cx ^ 2 * cy * z ^ 6 + 744 * cx ^ 2 * cy * z ^ 5 - 372 * cx ^ 2 * cy * z ^ 4 + 62 * cx ^ 2 * cy * z ^ 3 + 160 * cx ^ 2 * z ^ 6 - 320 * cx ^ 2 * z ^ 5) + (240 * cx ^ 2 * z ^ 4 - 80 * cx ^ 2 * z ^ 3 + 10 * cx ^ 2 * z ^ 2))))
private def bezU0_k2 (cx cy z : R) : R :=
  ((-160 * cx ^ 7 * z ^ 7 + 828 * cx ^ 6 * cy * z ^ 7 - 480 * cx ^ 6 * z ^ 7 + 240 * cx ^ 6 * z ^ 6 - 1112 * cx ^ 5 * cy ^ 2 * z ^ 7 + 1428 * cx ^ 5 * cy * z ^ 7 - 714 * cx ^ 5 * cy * z ^ 6 - 480 * cx ^ 5 * z ^ 7) + ((480 * cx ^ 5 * z ^ 6 - 120 * cx ^ 5 * z ^ 5 + 304 * cx ^ 4 * cy ^ 3 * z ^ 7 - 800 * cx ^ 4 * cy ^ 2 * z ^ 7 + 400 * cx ^ 4 * cy ^ 2 * z ^ 6 + 600 * cx ^ 4 * cy * z ^ 7 - 600 * cx ^ 4 * cy * z ^ 6 + 150 * cx ^ 4 * cy * z ^ 5) + (-160 * cx ^ 4 * z ^ 7 + 240 * cx ^ 4 * z ^ 6 - 120 * cx ^ 4 * z ^ 5 + 20 * cx ^ 4 * z ^ 4)))
private def bezU0_k3 (cx cy z : R) : R :=
  ((80 * cx ^ 8 * z ^ 8 - 314 * cx ^ 7 * cy * z ^ 8 + 160 * cx ^ 7 * z ^ 8 - 80 * cx ^ 7 * z ^ 7 + 254 * cx ^ 6 * cy ^ 2 * z ^ 8 - 276 * cx ^ 6 * cy * z ^ 8 + 138 * cx ^ 6 * cy * z ^ 7 + 80 * cx ^ 6 * z ^ 8) + (-80 * cx ^ 6 * z ^ 7 + 20 * cx ^ 6 * z ^ 6))
private def bezU0_k4 (cx cy z : R) : R :=
  (-20 * cx ^ 9 * z ^ 9 + 44 * cx ^ 8 * cy * z ^ 9 - 20 * cx ^ 8 * z ^ 9 + 10 * cx ^ 8 * z ^ 8)
private def bezU0_k5 (cx _cy z : R) : R :=
  (2 * cx ^ 10 * z ^ 10)
private def bezU0 (cx cy z c0 : R) : R :=
  bezU0_k0 cx cy z + c0 * bezU0_k1 cx cy z + c0 ^ 2 * bezU0_k2 cx cy z + c0 ^ 3 * bezU0_k3 cx cy z + c0 ^ 4 * bezU0_k4 cx cy z + c0 ^ 5 * bezU0_k5 cx cy z

private def bezU1_k0 (cx cy z : R) : R :=
  (((-96 * cx ^ 4 * cy * z ^ 5 + 416 * cx ^ 3 * cy ^ 2 * z ^ 5 - 384 * cx ^ 3 * cy * z ^ 5 + 192 * cx ^ 3 * cy * z ^ 4 - 256 * cx ^ 2 * cy ^ 3 * z ^ 5 + 896 * cx ^ 2 * cy ^ 2 * z ^ 5 - 448 * cx ^ 2 * cy ^ 2 * z ^ 4 - 576 * cx ^ 2 * cy * z ^ 5) + (576 * cx ^ 2 * cy * z ^ 4 - 144 * cx ^ 2 * cy * z ^ 3 - 224 * cx * cy ^ 3 * z ^ 5 + 112 * cx * cy ^ 3 * z ^ 4 + 544 * cx * cy ^ 2 * z ^ 5 - 544 * cx * cy ^ 2 * z ^ 4 + 136 * cx * cy ^ 2 * z ^ 3 - 384 * cx * cy * z ^ 5)) + ((576 * cx * cy * z ^ 4 - 288 * cx * cy * z ^ 3 + 48 * cx * cy * z ^ 2 + 64 * cy ^ 2 * z ^ 5 - 96 * cy ^ 2 * z ^ 4 + 48 * cy ^ 2 * z ^ 3 - 8 * cy ^ 2 * z ^ 2 - 96 * cy * z ^ 5) + (192 * cy * z ^ 4 - 144 * cy * z ^ 3 + 48 * cy * z ^ 2 - 6 * cy * z)))
private def bezU1_k1 (cx cy z : R) : R :=
  ((192 * cx ^ 5 * cy * z ^ 6 - 800 * cx ^ 4 * cy ^ 2 * z ^ 6 + 576 * cx ^ 4 * cy * z ^ 6 - 288 * cx ^ 4 * cy * z ^ 5 + 640 * cx ^ 3 * cy ^ 3 * z ^ 6 - 1248 * cx ^ 3 * cy ^ 2 * z ^ 6 + 624 * cx ^ 3 * cy ^ 2 * z ^ 5 + 576 * cx ^ 3 * cy * z ^ 6) + ((-576 * cx ^ 3 * cy * z ^ 5 + 144 * cx ^ 3 * cy * z ^ 4 - 144 * cx ^ 2 * cy ^ 4 * z ^ 6 + 464 * cx ^ 2 * cy ^ 3 * z ^ 6 - 232 * cx ^ 2 * cy ^ 3 * z ^ 5 - 448 * cx ^ 2 * cy ^ 2 * z ^ 6 + 448 * cx ^ 2 * cy ^ 2 * z ^ 5 - 112 * cx ^ 2 * cy ^ 2 * z ^ 4) + (192 * cx ^ 2 * cy * z ^ 6 - 288 * cx ^ 2 * cy * z ^ 5 + 144 * cx ^ 2 * cy * z ^ 4 - 24 * cx ^ 2 * cy * z ^ 3)))
private def bezU1_k2 (cx cy z : R) : R :=
  ((-144 * cx ^ 6 * cy * z ^ 7 + 488 * cx ^ 5 * cy ^ 2 * z ^ 7 - 288 * cx ^ 5 * cy * z ^ 7 + 144 * cx ^ 5 * cy * z ^ 6 - 264 * cx ^ 4 * cy ^ 3 * z ^ 7 + 400 * cx ^ 4 * cy ^ 2 * z ^ 7 - 200 * cx ^ 4 * cy ^ 2 * z ^ 6 - 144 * cx ^ 4 * cy * z ^ 7) + (144 * cx ^ 4 * cy * z ^ 6 - 36 * cx ^ 4 * cy * z ^ 5))
private def bezU1_k3 (cx cy z : R) : R :=
  (48 * cx ^ 7 * cy * z ^ 8 - 96 * cx ^ 6 * cy ^ 2 * z ^ 8 + 48 * cx ^ 6 * cy * z ^ 8 - 24 * cx ^ 6 * cy * z ^ 7)
private def bezU1_k4 (cx cy z : R) : R :=
  (-6 * cx ^ 8 * cy * z ^ 9)
private def bezU1 (cx cy z c0 : R) : R :=
  bezU1_k0 cx cy z + c0 * bezU1_k1 cx cy z + c0 ^ 2 * bezU1_k2 cx cy z + c0 ^ 3 * bezU1_k3 cx cy z + c0 ^ 4 * bezU1_k4 cx cy z

private def bezU2_k0 (cx cy z : R) : R :=
  ((-32 * cx ^ 3 * cy ^ 2 * z ^ 5 + 112 * cx ^ 2 * cy ^ 3 * z ^ 5 - 96 * cx ^ 2 * cy ^ 2 * z ^ 5 + 48 * cx ^ 2 * cy ^ 2 * z ^ 4 + 112 * cx * cy ^ 3 * z ^ 5 - 56 * cx * cy ^ 3 * z ^ 4 - 96 * cx * cy ^ 2 * z ^ 5 + 96 * cx * cy ^ 2 * z ^ 4) + (-24 * cx * cy ^ 2 * z ^ 3 - 32 * cy ^ 2 * z ^ 5 + 48 * cy ^ 2 * z ^ 4 - 24 * cy ^ 2 * z ^ 3 + 4 * cy ^ 2 * z ^ 2))
private def bezU2_k1 (cx cy z : R) : R :=
  ((48 * cx ^ 4 * cy ^ 2 * z ^ 6 - 168 * cx ^ 3 * cy ^ 3 * z ^ 6 + 96 * cx ^ 3 * cy ^ 2 * z ^ 6 - 48 * cx ^ 3 * cy ^ 2 * z ^ 5 + 72 * cx ^ 2 * cy ^ 4 * z ^ 6 - 112 * cx ^ 2 * cy ^ 3 * z ^ 6 + 56 * cx ^ 2 * cy ^ 3 * z ^ 5 + 48 * cx ^ 2 * cy ^ 2 * z ^ 6) + (-48 * cx ^ 2 * cy ^ 2 * z ^ 5 + 12 * cx ^ 2 * cy ^ 2 * z ^ 4))
private def bezU2_k2 (cx cy z : R) : R :=
  (-24 * cx ^ 5 * cy ^ 2 * z ^ 7 + 56 * cx ^ 4 * cy ^ 3 * z ^ 7 - 24 * cx ^ 4 * cy ^ 2 * z ^ 7 + 12 * cx ^ 4 * cy ^ 2 * z ^ 6)
private def bezU2_k3 (cx cy z : R) : R :=
  (4 * cx ^ 6 * cy ^ 2 * z ^ 8)
private def bezU2 (cx cy z c0 : R) : R :=
  bezU2_k0 cx cy z + c0 * bezU2_k1 cx cy z + c0 ^ 2 * bezU2_k2 cx cy z + c0 ^ 3 * bezU2_k3 cx cy z

private def bezV0_k0 (cx cy z : R) : R :=
  (((-16 * cx ^ 5 * z ^ 5 + 116 * cx ^ 4 * cy * z ^ 5 - 96 * cx ^ 4 * z ^ 5 + 48 * cx ^ 4 * z ^ 4 - 224 * cx ^ 3 * cy ^ 2 * z ^ 5 + 440 * cx ^ 3 * cy * z ^ 5 - 220 * cx ^ 3 * cy * z ^ 4 - 224 * cx ^ 3 * z ^ 5) + ((224 * cx ^ 3 * z ^ 4 - 56 * cx ^ 3 * z ^ 3 + 36 * cx ^ 2 * cy ^ 3 * z ^ 5 - 348 * cx ^ 2 * cy ^ 2 * z ^ 5 + 174 * cx ^ 2 * cy ^ 2 * z ^ 4 + 564 * cx ^ 2 * cy * z ^ 5 - 564 * cx ^ 2 * cy * z ^ 4 + 141 * cx ^ 2 * cy * z ^ 3) + (-256 * cx ^ 2 * z ^ 5 + 384 * cx ^ 2 * z ^ 4 - 192 * cx ^ 2 * z ^ 3 + 32 * cx ^ 2 * z ^ 2 + 28 * cx * cy ^ 3 * z ^ 5 - 14 * cx * cy ^ 3 * z ^ 4 - 140 * cx * cy ^ 2 * z ^ 5 + 140 * cx * cy ^ 2 * z ^ 4))) + (((-35 * cx * cy ^ 2 * z ^ 3 + 272 * cx * cy * z ^ 5 - 408 * cx * cy * z ^ 4 + 204 * cx * cy * z ^ 3 - 34 * cx * cy * z ^ 2 - 144 * cx * z ^ 5 + 288 * cx * z ^ 4 - 216 * cx * z ^ 3) + (72 * cx * z ^ 2 - 9 * cx * z - 8 * cy ^ 2 * z ^ 5 + 12 * cy ^ 2 * z ^ 4 - 6 * cy ^ 2 * z ^ 3 + cy ^ 2 * z ^ 2 + 32 * cy * z ^ 5 - 64 * cy * z ^ 4)) + ((48 * cy * z ^ 3 - 16 * cy * z ^ 2 + 2 * cy * z - 32 * z ^ 5 + 80 * z ^ 4 - 80 * z ^ 3 + 40 * z ^ 2 - 10 * z) + (1))))
private def bezV0_k1 (cx cy z : R) : R :=
  (((32 * cx ^ 6 * z ^ 6 - 228 * cx ^ 5 * cy * z ^ 6 + 160 * cx ^ 5 * z ^ 6 - 80 * cx ^ 5 * z ^ 5 + 464 * cx ^ 4 * cy ^ 2 * z ^ 6 - 708 * cx ^ 4 * cy * z ^ 6 + 354 * cx ^ 4 * cy * z ^ 5 + 288 * cx ^ 4 * z ^ 6) + (-288 * cx ^ 4 * z ^ 5 + 72 * cx ^ 4 * z ^ 4 - 178 * cx ^ 3 * cy ^ 3 * z ^ 6 + 614 * cx ^ 3 * cy ^ 2 * z ^ 6 - 307 * cx ^ 3 * cy ^ 2 * z ^ 5 - 672 * cx ^ 3 * cy * z ^ 6 + 672 * cx ^ 3 * cy * z ^ 5 - 168 * cx ^ 3 * cy * z ^ 4)) + ((224 * cx ^ 3 * z ^ 6 - 336 * cx ^ 3 * z ^ 5 + 168 * cx ^ 3 * z ^ 4 - 28 * cx ^ 3 * z ^ 3 + 18 * cx ^ 2 * cy ^ 4 * z ^ 6 - 106 * cx ^ 2 * cy ^ 3 * z ^ 6 + 53 * cx ^ 2 * cy ^ 3 * z ^ 5 + 220 * cx ^ 2 * cy ^ 2 * z ^ 6) + ((-220 * cx ^ 2 * cy ^ 2 * z ^ 5 + 55 * cx ^ 2 * cy ^ 2 * z ^ 4 - 192 * cx ^ 2 * cy * z ^ 6 + 288 * cx ^ 2 * cy * z ^ 5 - 144 * cx ^ 2 * cy * z ^ 4 + 24 * cx ^ 2 * cy * z ^ 3 + 64 * cx ^ 2 * z ^ 6 - 128 * cx ^ 2 * z ^ 5) + (96 * cx ^ 2 * z ^ 4 - 32 * cx ^ 2 * z ^ 3 + 4 * cx ^ 2 * z ^ 2))))
private def bezV0_k2 (cx cy z : R) : R :=
  ((-24 * cx ^ 7 * z ^ 7 + 153 * cx ^ 6 * cy * z ^ 7 - 96 * cx ^ 6 * z ^ 7 + 48 * cx ^ 6 * z ^ 6 - 262 * cx ^ 5 * cy ^ 2 * z ^ 7 + 348 * cx ^ 5 * cy * z ^ 7 - 174 * cx ^ 5 * cy * z ^ 6 - 120 * cx ^ 5 * z ^ 7) + ((120 * cx ^ 5 * z ^ 6 - 30 * cx ^ 5 * z ^ 5 + 49 * cx ^ 4 * cy ^ 3 * z ^ 7 - 180 * cx ^ 4 * cy ^ 2 * z ^ 7 + 90 * cx ^ 4 * cy ^ 2 * z ^ 6 + 180 * cx ^ 4 * cy * z ^ 7 - 180 * cx ^ 4 * cy * z ^ 6 + 45 * cx ^ 4 * cy * z ^ 5) + (-48 * cx ^ 4 * z ^ 7 + 72 * cx ^ 4 * z ^ 6 - 36 * cx ^ 4 * z ^ 5 + 6 * cx ^ 4 * z ^ 4)))
private def bezV0_k3 (cx cy z : R) : R :=
  ((8 * cx ^ 8 * z ^ 8 - 40 * cx ^ 7 * cy * z ^ 8 + 24 * cx ^ 7 * z ^ 8 - 12 * cx ^ 7 * z ^ 7 + 44 * cx ^ 6 * cy ^ 2 * z ^ 8 - 52 * cx ^ 6 * cy * z ^ 8 + 26 * cx ^ 6 * cy * z ^ 7 + 16 * cx ^ 6 * z ^ 8) + (-16 * cx ^ 6 * z ^ 7 + 4 * cx ^ 6 * z ^ 6))
private def bezV0_k4 (cx cy z : R) : R :=
  (-cx ^ 9 * z ^ 9 + 3 * cx ^ 8 * cy * z ^ 9 - 2 * cx ^ 8 * z ^ 9 + cx ^ 8 * z ^ 8)
private def bezV0 (cx cy z c0 : R) : R :=
  bezV0_k0 cx cy z + c0 * bezV0_k1 cx cy z + c0 ^ 2 * bezV0_k2 cx cy z + c0 ^ 3 * bezV0_k3 cx cy z + c0 ^ 4 * bezV0_k4 cx cy z

private def bezV1_k0 (cx cy z : R) : R :=
  (((32 * cx ^ 5 * z ^ 5 - 208 * cx ^ 4 * cy * z ^ 5 + 160 * cx ^ 4 * z ^ 5 - 80 * cx ^ 4 * z ^ 4 + 348 * cx ^ 3 * cy ^ 2 * z ^ 5 - 688 * cx ^ 3 * cy * z ^ 5 + 344 * cx ^ 3 * cy * z ^ 4 + 320 * cx ^ 3 * z ^ 5) + ((-320 * cx ^ 3 * z ^ 4 + 80 * cx ^ 3 * z ^ 3 - 100 * cx ^ 2 * cy ^ 3 * z ^ 5 + 628 * cx ^ 2 * cy ^ 2 * z ^ 5 - 314 * cx ^ 2 * cy ^ 2 * z ^ 4 - 816 * cx ^ 2 * cy * z ^ 5 + 816 * cx ^ 2 * cy * z ^ 4 - 204 * cx ^ 2 * cy * z ^ 3) + (320 * cx ^ 2 * z ^ 5 - 480 * cx ^ 2 * z ^ 4 + 240 * cx ^ 2 * z ^ 3 - 40 * cx ^ 2 * z ^ 2 - 84 * cx * cy ^ 3 * z ^ 5 + 42 * cx * cy ^ 3 * z ^ 4 + 304 * cx * cy ^ 2 * z ^ 5 - 304 * cx * cy ^ 2 * z ^ 4))) + (((76 * cx * cy ^ 2 * z ^ 3 - 400 * cx * cy * z ^ 5 + 600 * cx * cy * z ^ 4 - 300 * cx * cy * z ^ 3 + 50 * cx * cy * z ^ 2 + 160 * cx * z ^ 5 - 320 * cx * z ^ 4 + 240 * cx * z ^ 3) + (-80 * cx * z ^ 2 + 10 * cx * z + 24 * cy ^ 2 * z ^ 5 - 36 * cy ^ 2 * z ^ 4 + 18 * cy ^ 2 * z ^ 3 - 3 * cy ^ 2 * z ^ 2 - 64 * cy * z ^ 5 + 128 * cy * z ^ 4)) + ((-96 * cy * z ^ 3 + 32 * cy * z ^ 2 - 4 * cy * z + 32 * z ^ 5 - 80 * z ^ 4 + 80 * z ^ 3 - 40 * z ^ 2 + 10 * z) + (-1))))
private def bezV1_k1 (cx cy z : R) : R :=
  (((-80 * cx ^ 6 * z ^ 6 + 488 * cx ^ 5 * cy * z ^ 6 - 320 * cx ^ 5 * z ^ 6 + 160 * cx ^ 5 * z ^ 5 - 822 * cx ^ 4 * cy ^ 2 * z ^ 6 + 1248 * cx ^ 4 * cy * z ^ 6 - 624 * cx ^ 4 * cy * z ^ 5 - 480 * cx ^ 4 * z ^ 6) + (480 * cx ^ 4 * z ^ 5 - 120 * cx ^ 4 * z ^ 4 + 356 * cx ^ 3 * cy ^ 3 * z ^ 6 - 1136 * cx ^ 3 * cy ^ 2 * z ^ 6 + 568 * cx ^ 3 * cy ^ 2 * z ^ 5 + 1032 * cx ^ 3 * cy * z ^ 6 - 1032 * cx ^ 3 * cy * z ^ 5 + 258 * cx ^ 3 * cy * z ^ 4)) + ((-320 * cx ^ 3 * z ^ 6 + 480 * cx ^ 3 * z ^ 5 - 240 * cx ^ 3 * z ^ 4 + 40 * cx ^ 3 * z ^ 3 - 54 * cx ^ 2 * cy ^ 4 * z ^ 6 + 240 * cx ^ 2 * cy ^ 3 * z ^ 6 - 120 * cx ^ 2 * cy ^ 3 * z ^ 5 - 360 * cx ^ 2 * cy ^ 2 * z ^ 6) + ((360 * cx ^ 2 * cy ^ 2 * z ^ 5 - 90 * cx ^ 2 * cy ^ 2 * z ^ 4 + 272 * cx ^ 2 * cy * z ^ 6 - 408 * cx ^ 2 * cy * z ^ 5 + 204 * cx ^ 2 * cy * z ^ 4 - 34 * cx ^ 2 * cy * z ^ 3 - 80 * cx ^ 2 * z ^ 6 + 160 * cx ^ 2 * z ^ 5) + (-120 * cx ^ 2 * z ^ 4 + 40 * cx ^ 2 * z ^ 3 - 5 * cx ^ 2 * z ^ 2))))
private def bezV1_k2 (cx cy z : R) : R :=
  ((80 * cx ^ 7 * z ^ 7 - 420 * cx ^ 6 * cy * z ^ 7 + 240 * cx ^ 6 * z ^ 7 - 120 * cx ^ 6 * z ^ 6 + 584 * cx ^ 5 * cy ^ 2 * z ^ 7 - 732 * cx ^ 5 * cy * z ^ 7 + 366 * cx ^ 5 * cy * z ^ 6 + 240 * cx ^ 5 * z ^ 7) + ((-240 * cx ^ 5 * z ^ 6 + 60 * cx ^ 5 * z ^ 5 - 178 * cx ^ 4 * cy ^ 3 * z ^ 7 + 434 * cx ^ 4 * cy ^ 2 * z ^ 7 - 217 * cx ^ 4 * cy ^ 2 * z ^ 6 - 312 * cx ^ 4 * cy * z ^ 7 + 312 * cx ^ 4 * cy * z ^ 6 - 78 * cx ^ 4 * cy * z ^ 5) + (80 * cx ^ 4 * z ^ 7 - 120 * cx ^ 4 * z ^ 6 + 60 * cx ^ 4 * z ^ 5 - 10 * cx ^ 4 * z ^ 4)))
private def bezV1_k3 (cx cy z : R) : R :=
  ((-40 * cx ^ 8 * z ^ 8 + 158 * cx ^ 7 * cy * z ^ 8 - 80 * cx ^ 7 * z ^ 8 + 40 * cx ^ 7 * z ^ 7 - 130 * cx ^ 6 * cy ^ 2 * z ^ 8 + 140 * cx ^ 6 * cy * z ^ 8 - 70 * cx ^ 6 * cy * z ^ 7 - 40 * cx ^ 6 * z ^ 8) + (40 * cx ^ 6 * z ^ 7 - 10 * cx ^ 6 * z ^ 6))
private def bezV1_k4 (cx cy z : R) : R :=
  (10 * cx ^ 9 * z ^ 9 - 22 * cx ^ 8 * cy * z ^ 9 + 10 * cx ^ 8 * z ^ 9 - 5 * cx ^ 8 * z ^ 8)
private def bezV1_k5 (cx _cy z : R) : R :=
  (-cx ^ 10 * z ^ 10)
private def bezV1 (cx cy z c0 : R) : R :=
  bezV1_k0 cx cy z + c0 * bezV1_k1 cx cy z + c0 ^ 2 * bezV1_k2 cx cy z + c0 ^ 3 * bezV1_k3 cx cy z + c0 ^ 4 * bezV1_k4 cx cy z + c0 ^ 5 * bezV1_k5 cx cy z

private def bezV2_k0 (cx cy z : R) : R :=
  (((32 * cx ^ 4 * cy * z ^ 5 - 140 * cx ^ 3 * cy ^ 2 * z ^ 5 + 128 * cx ^ 3 * cy * z ^ 5 - 64 * cx ^ 3 * cy * z ^ 4 + 92 * cx ^ 2 * cy ^ 3 * z ^ 5 - 304 * cx ^ 2 * cy ^ 2 * z ^ 5 + 152 * cx ^ 2 * cy ^ 2 * z ^ 4 + 192 * cx ^ 2 * cy * z ^ 5) + (-192 * cx ^ 2 * cy * z ^ 4 + 48 * cx ^ 2 * cy * z ^ 3 + 84 * cx * cy ^ 3 * z ^ 5 - 42 * cx * cy ^ 3 * z ^ 4 - 188 * cx * cy ^ 2 * z ^ 5 + 188 * cx * cy ^ 2 * z ^ 4 - 47 * cx * cy ^ 2 * z ^ 3 + 128 * cx * cy * z ^ 5)) + ((-192 * cx * cy * z ^ 4 + 96 * cx * cy * z ^ 3 - 16 * cx * cy * z ^ 2 - 24 * cy ^ 2 * z ^ 5 + 36 * cy ^ 2 * z ^ 4 - 18 * cy ^ 2 * z ^ 3 + 3 * cy ^ 2 * z ^ 2 + 32 * cy * z ^ 5) + (-64 * cy * z ^ 4 + 48 * cy * z ^ 3 - 16 * cy * z ^ 2 + 2 * cy * z)))
private def bezV2_k1 (cx cy z : R) : R :=
  ((-64 * cx ^ 5 * cy * z ^ 6 + 268 * cx ^ 4 * cy ^ 2 * z ^ 6 - 192 * cx ^ 4 * cy * z ^ 6 + 96 * cx ^ 4 * cy * z ^ 5 - 220 * cx ^ 3 * cy ^ 3 * z ^ 6 + 420 * cx ^ 3 * cy ^ 2 * z ^ 6 - 210 * cx ^ 3 * cy ^ 2 * z ^ 5 - 192 * cx ^ 3 * cy * z ^ 6) + ((192 * cx ^ 3 * cy * z ^ 5 - 48 * cx ^ 3 * cy * z ^ 4 + 54 * cx ^ 2 * cy ^ 4 * z ^ 6 - 162 * cx ^ 2 * cy ^ 3 * z ^ 6 + 81 * cx ^ 2 * cy ^ 3 * z ^ 5 + 152 * cx ^ 2 * cy ^ 2 * z ^ 6 - 152 * cx ^ 2 * cy ^ 2 * z ^ 5 + 38 * cx ^ 2 * cy ^ 2 * z ^ 4) + (-64 * cx ^ 2 * cy * z ^ 6 + 96 * cx ^ 2 * cy * z ^ 5 - 48 * cx ^ 2 * cy * z ^ 4 + 8 * cx ^ 2 * cy * z ^ 3)))
private def bezV2_k2 (cx cy z : R) : R :=
  ((48 * cx ^ 6 * cy * z ^ 7 - 163 * cx ^ 5 * cy ^ 2 * z ^ 7 + 96 * cx ^ 5 * cy * z ^ 7 - 48 * cx ^ 5 * cy * z ^ 6 + 89 * cx ^ 4 * cy ^ 3 * z ^ 7 - 134 * cx ^ 4 * cy ^ 2 * z ^ 7 + 67 * cx ^ 4 * cy ^ 2 * z ^ 6 + 48 * cx ^ 4 * cy * z ^ 7) + (-48 * cx ^ 4 * cy * z ^ 6 + 12 * cx ^ 4 * cy * z ^ 5))
private def bezV2_k3 (cx cy z : R) : R :=
  (-16 * cx ^ 7 * cy * z ^ 8 + 32 * cx ^ 6 * cy ^ 2 * z ^ 8 - 16 * cx ^ 6 * cy * z ^ 8 + 8 * cx ^ 6 * cy * z ^ 7)
private def bezV2_k4 (cx cy z : R) : R :=
  (2 * cx ^ 8 * cy * z ^ 9)
private def bezV2 (cx cy z c0 : R) : R :=
  bezV2_k0 cx cy z + c0 * bezV2_k1 cx cy z + c0 ^ 2 * bezV2_k2 cx cy z + c0 ^ 3 * bezV2_k3 cx cy z + c0 ^ 4 * bezV2_k4 cx cy z

private def bezV3_k0 (cx cy z : R) : R :=
  ((8 * cx ^ 3 * cy ^ 2 * z ^ 5 - 28 * cx ^ 2 * cy ^ 3 * z ^ 5 + 24 * cx ^ 2 * cy ^ 2 * z ^ 5 - 12 * cx ^ 2 * cy ^ 2 * z ^ 4 - 28 * cx * cy ^ 3 * z ^ 5 + 14 * cx * cy ^ 3 * z ^ 4 + 24 * cx * cy ^ 2 * z ^ 5 - 24 * cx * cy ^ 2 * z ^ 4) + (6 * cx * cy ^ 2 * z ^ 3 + 8 * cy ^ 2 * z ^ 5 - 12 * cy ^ 2 * z ^ 4 + 6 * cy ^ 2 * z ^ 3 - cy ^ 2 * z ^ 2))
private def bezV3_k1 (cx cy z : R) : R :=
  ((-12 * cx ^ 4 * cy ^ 2 * z ^ 6 + 42 * cx ^ 3 * cy ^ 3 * z ^ 6 - 24 * cx ^ 3 * cy ^ 2 * z ^ 6 + 12 * cx ^ 3 * cy ^ 2 * z ^ 5 - 18 * cx ^ 2 * cy ^ 4 * z ^ 6 + 28 * cx ^ 2 * cy ^ 3 * z ^ 6 - 14 * cx ^ 2 * cy ^ 3 * z ^ 5 - 12 * cx ^ 2 * cy ^ 2 * z ^ 6) + (12 * cx ^ 2 * cy ^ 2 * z ^ 5 - 3 * cx ^ 2 * cy ^ 2 * z ^ 4))
private def bezV3_k2 (cx cy z : R) : R :=
  (6 * cx ^ 5 * cy ^ 2 * z ^ 7 - 14 * cx ^ 4 * cy ^ 3 * z ^ 7 + 6 * cx ^ 4 * cy ^ 2 * z ^ 7 - 3 * cx ^ 4 * cy ^ 2 * z ^ 6)
private def bezV3_k3 (cx cy z : R) : R :=
  (-cx ^ 6 * cy ^ 2 * z ^ 8)
private def bezV3 (cx cy z c0 : R) : R :=
  bezV3_k0 cx cy z + c0 * bezV3_k1 cx cy z + c0 ^ 2 * bezV3_k2 cx cy z + c0 ^ 3 * bezV3_k3 cx cy z

private def bezotherFac_k0 (cx _cy z : R) : R :=
  (2 * cx * z + 2 * z - 1)
private def bezotherFac_k1 (cx cy z : R) : R :=
  (-3 * cx ^ 2 * z ^ 2 + cx * cy * z ^ 2 - 2 * cx * z ^ 2 + cx * z)
private def bezotherFac_k2 (cx _cy z : R) : R :=
  (cx ^ 3 * z ^ 3)
private def bezotherFac (cx cy z c0 : R) : R :=
  bezotherFac_k0 cx cy z + c0 * bezotherFac_k1 cx cy z + c0 ^ 2 * bezotherFac_k2 cx cy z

private def bezpE_k0 (cx cy z : R) : R :=
  (-4 * cx ^ 2 * z ^ 2 + 16 * cx * cy * z ^ 2 - 8 * cx * z ^ 2 + 4 * cx * z - 4 * z ^ 2 + 4 * z - 1)
private def bezpE_k1 (cx cy z : R) : R :=
  ((4 * cx ^ 3 * z ^ 3 - 12 * cx ^ 2 * cy * z ^ 3 - 4 * cx ^ 2 * z ^ 3 + 2 * cx ^ 2 * z ^ 2 + 36 * cx * cy * z ^ 3 - 18 * cx * cy * z ^ 2 - 16 * cx * z ^ 3 + 16 * cx * z ^ 2) + (-4 * cx * z - 8 * z ^ 3 + 12 * z ^ 2 - 6 * z + 1))
private def bezpE_k2 (cx cy z : R) : R :=
  ((-cx ^ 4 * z ^ 4 - 6 * cx ^ 3 * cy * z ^ 4 + 8 * cx ^ 3 * z ^ 4 - 4 * cx ^ 3 * z ^ 3 + 27 * cx ^ 2 * cy ^ 2 * z ^ 4 - 36 * cx ^ 2 * cy * z ^ 4 + 18 * cx ^ 2 * cy * z ^ 3 + 8 * cx ^ 2 * z ^ 4) + (-8 * cx ^ 2 * z ^ 3 + 2 * cx ^ 2 * z ^ 2))
private def bezpE_k3 (cx cy z : R) : R :=
  (2 * cx ^ 4 * cy * z ^ 5 - 2 * cx ^ 4 * z ^ 5 + cx ^ 4 * z ^ 4)
private def bezpE (cx cy z c0 : R) : R :=
  bezpE_k0 cx cy z + c0 * bezpE_k1 cx cy z + c0 ^ 2 * bezpE_k2 cx cy z + c0 ^ 3 * bezpE_k3 cx cy z

private def bezD0_k0 (cx cy z : R) : R :=
  ((cx ^ 2 * z ^ 2 - 6 * cx * cy * z ^ 2 + 4 * cx * z ^ 2 - 2 * cx * z + cy ^ 2 * z ^ 2 - 4 * cy * z ^ 2 + 2 * cy * z + 4 * z ^ 2) + (-4 * z + 1))
private def bezD0 (cx cy z _c0 : R) : R :=
  bezD0_k0 cx cy z

private def bezD1_k0 (cx cy z : R) : R :=
  ((-4 * cx ^ 2 * z ^ 2 + 16 * cx * cy * z ^ 2 - 12 * cx * z ^ 2 + 6 * cx * z - 4 * cy ^ 2 * z ^ 2 + 12 * cy * z ^ 2 - 6 * cy * z - 8 * z ^ 2) + (8 * z - 2))
private def bezD1_k1 (cx cy z : R) : R :=
  (2 * cx ^ 3 * z ^ 3 - 6 * cx ^ 2 * cy * z ^ 3 + 4 * cx ^ 2 * z ^ 3 - 2 * cx ^ 2 * z ^ 2)
private def bezD1 (cx cy z c0 : R) : R :=
  bezD1_k0 cx cy z + c0 * bezD1_k1 cx cy z

private def bezD2_k0 (cx cy z : R) : R :=
  ((4 * cx ^ 2 * z ^ 2 - 14 * cx * cy * z ^ 2 + 8 * cx * z ^ 2 - 4 * cx * z + 6 * cy ^ 2 * z ^ 2 - 12 * cy * z ^ 2 + 6 * cy * z + 4 * z ^ 2) + (-4 * z + 1))
private def bezD2_k1 (cx cy z : R) : R :=
  (-4 * cx ^ 3 * z ^ 3 + 8 * cx ^ 2 * cy * z ^ 3 - 4 * cx ^ 2 * z ^ 3 + 2 * cx ^ 2 * z ^ 2)
private def bezD2_k2 (cx _cy z : R) : R :=
  (cx ^ 4 * z ^ 4)
private def bezD2 (cx cy z c0 : R) : R :=
  bezD2_k0 cx cy z + c0 * bezD2_k1 cx cy z + c0 ^ 2 * bezD2_k2 cx cy z

private def bezD3_k0 (cx cy z : R) : R :=
  (4 * cx * cy * z ^ 2 - 4 * cy ^ 2 * z ^ 2 + 4 * cy * z ^ 2 - 2 * cy * z)
private def bezD3_k1 (cx cy z : R) : R :=
  (-2 * cx ^ 2 * cy * z ^ 3)
private def bezD3 (cx cy z c0 : R) : R :=
  bezD3_k0 cx cy z + c0 * bezD3_k1 cx cy z

private def bezD4_k0 (_cx cy z : R) : R :=
  (cy ^ 2 * z ^ 2)
private def bezD4 (cx cy z _c0 : R) : R :=
  bezD4_k0 cx cy z

private def bezdD0_k0 (cx cy z : R) : R :=
  ((-4 * cx ^ 2 * z ^ 2 + 16 * cx * cy * z ^ 2 - 12 * cx * z ^ 2 + 6 * cx * z - 4 * cy ^ 2 * z ^ 2 + 12 * cy * z ^ 2 - 6 * cy * z - 8 * z ^ 2) + (8 * z - 2))
private def bezdD0_k1 (cx cy z : R) : R :=
  (2 * cx ^ 3 * z ^ 3 - 6 * cx ^ 2 * cy * z ^ 3 + 4 * cx ^ 2 * z ^ 3 - 2 * cx ^ 2 * z ^ 2)
private def bezdD0 (cx cy z c0 : R) : R :=
  bezdD0_k0 cx cy z + c0 * bezdD0_k1 cx cy z

private def bezdD1_k0 (cx cy z : R) : R :=
  ((8 * cx ^ 2 * z ^ 2 - 28 * cx * cy * z ^ 2 + 16 * cx * z ^ 2 - 8 * cx * z + 12 * cy ^ 2 * z ^ 2 - 24 * cy * z ^ 2 + 12 * cy * z + 8 * z ^ 2) + (-8 * z + 2))
private def bezdD1_k1 (cx cy z : R) : R :=
  (-8 * cx ^ 3 * z ^ 3 + 16 * cx ^ 2 * cy * z ^ 3 - 8 * cx ^ 2 * z ^ 3 + 4 * cx ^ 2 * z ^ 2)
private def bezdD1_k2 (cx _cy z : R) : R :=
  (2 * cx ^ 4 * z ^ 4)
private def bezdD1 (cx cy z c0 : R) : R :=
  bezdD1_k0 cx cy z + c0 * bezdD1_k1 cx cy z + c0 ^ 2 * bezdD1_k2 cx cy z

private def bezdD2_k0 (cx cy z : R) : R :=
  (12 * cx * cy * z ^ 2 - 12 * cy ^ 2 * z ^ 2 + 12 * cy * z ^ 2 - 6 * cy * z)
private def bezdD2_k1 (cx cy z : R) : R :=
  (-6 * cx ^ 2 * cy * z ^ 3)
private def bezdD2 (cx cy z c0 : R) : R :=
  bezdD2_k0 cx cy z + c0 * bezdD2_k1 cx cy z

private def bezdD3_k0 (_cx cy z : R) : R :=
  (4 * cy ^ 2 * z ^ 2)
private def bezdD3 (cx cy z _c0 : R) : R :=
  bezdD3_k0 cx cy z

private lemma bez_hc0_c0 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD0_k0 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k0 cx cy z) * bezpE_k0 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k0, bezV0_k0, bezdD0_k0, bezotherFac_k0, bezpE_k0]; ring

private lemma bez_hc0_c1 (cx cy z : R) :
    bezU0_k1 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD0_k1 cx cy z + bezV0_k1 cx cy z * bezdD0_k0 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k0 cx cy z) * bezpE_k1 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k1 cx cy z) * bezpE_k0 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k1, bezV0_k0, bezV0_k1, bezdD0_k0, bezdD0_k1, bezotherFac_k0, bezotherFac_k1, bezpE_k0, bezpE_k1]; ring

private lemma bez_hc0_c2 (cx cy z : R) :
    bezU0_k2 cx cy z * bezD0_k0 cx cy z + bezV0_k1 cx cy z * bezdD0_k1 cx cy z + bezV0_k2 cx cy z * bezdD0_k0 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k0 cx cy z) * bezpE_k2 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k1 cx cy z) * bezpE_k1 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k2 cx cy z) * bezpE_k0 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k2, bezV0_k1, bezV0_k2, bezdD0_k0, bezdD0_k1, bezotherFac_k0, bezotherFac_k1, bezotherFac_k2, bezpE_k0, bezpE_k1, bezpE_k2]; ring

private lemma bez_hc0_c3 (cx cy z : R) :
    bezU0_k3 cx cy z * bezD0_k0 cx cy z + bezV0_k2 cx cy z * bezdD0_k1 cx cy z + bezV0_k3 cx cy z * bezdD0_k0 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k0 cx cy z) * bezpE_k3 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k1 cx cy z) * bezpE_k2 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k2 cx cy z) * bezpE_k1 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k3, bezV0_k2, bezV0_k3, bezdD0_k0, bezdD0_k1, bezotherFac_k0, bezotherFac_k1, bezotherFac_k2, bezpE_k1, bezpE_k2, bezpE_k3]; ring

private lemma bez_hc0_c4 (cx cy z : R) :
    bezU0_k4 cx cy z * bezD0_k0 cx cy z + bezV0_k3 cx cy z * bezdD0_k1 cx cy z + bezV0_k4 cx cy z * bezdD0_k0 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k1 cx cy z) * bezpE_k3 cx cy z + (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k2 cx cy z) * bezpE_k2 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k4, bezV0_k3, bezV0_k4, bezdD0_k0, bezdD0_k1, bezotherFac_k1, bezotherFac_k2, bezpE_k2, bezpE_k3]; ring

private lemma bez_hc0_c5 (cx cy z : R) :
    bezU0_k5 cx cy z * bezD0_k0 cx cy z + bezV0_k4 cx cy z * bezdD0_k1 cx cy z = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac_k2 cx cy z) * bezpE_k3 cx cy z := by
  dsimp only [bezD0_k0, bezU0_k5, bezV0_k4, bezdD0_k1, bezotherFac_k2, bezpE_k3]; ring

private lemma bez_hc0 (cx cy z c0 : R) :
    bezU0 cx cy z c0 * bezD0 cx cy z c0 + bezV0 cx cy z c0 * bezdD0 cx cy z c0 = (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac cx cy z c0) * bezpE cx cy z c0 := by
  dsimp only [bezD0, bezU0, bezV0, bezdD0, bezotherFac, bezpE]
  linear_combination bez_hc0_c0 cx cy z + c0 * bez_hc0_c1 cx cy z + c0 ^ 2 * bez_hc0_c2 cx cy z + c0 ^ 3 * bez_hc0_c3 cx cy z + c0 ^ 4 * bez_hc0_c4 cx cy z + c0 ^ 5 * bez_hc0_c5 cx cy z

private lemma bez_hc1_c0 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD1_k0 cx cy z + bezU1_k0 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD1_k0 cx cy z + bezV1_k0 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezU0_k0, bezU1_k0, bezV0_k0, bezV1_k0, bezdD0_k0, bezdD1_k0]; ring

private lemma bez_hc1_c1 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD1_k1 cx cy z + bezU0_k1 cx cy z * bezD1_k0 cx cy z + bezU1_k1 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD1_k1 cx cy z + bezV0_k1 cx cy z * bezdD1_k0 cx cy z + bezV1_k0 cx cy z * bezdD0_k1 cx cy z + bezV1_k1 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezU0_k0, bezU0_k1, bezU1_k1, bezV0_k0, bezV0_k1, bezV1_k0, bezV1_k1, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1]; ring

private lemma bez_hc1_c2 (cx cy z : R) :
    bezU0_k1 cx cy z * bezD1_k1 cx cy z + bezU0_k2 cx cy z * bezD1_k0 cx cy z + bezU1_k2 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD1_k2 cx cy z + bezV0_k1 cx cy z * bezdD1_k1 cx cy z + bezV0_k2 cx cy z * bezdD1_k0 cx cy z + bezV1_k1 cx cy z * bezdD0_k1 cx cy z + bezV1_k2 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezU0_k1, bezU0_k2, bezU1_k2, bezV0_k0, bezV0_k1, bezV0_k2, bezV1_k1, bezV1_k2, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2]; ring

private lemma bez_hc1_c3 (cx cy z : R) :
    bezU0_k2 cx cy z * bezD1_k1 cx cy z + bezU0_k3 cx cy z * bezD1_k0 cx cy z + bezU1_k3 cx cy z * bezD0_k0 cx cy z + bezV0_k1 cx cy z * bezdD1_k2 cx cy z + bezV0_k2 cx cy z * bezdD1_k1 cx cy z + bezV0_k3 cx cy z * bezdD1_k0 cx cy z + bezV1_k2 cx cy z * bezdD0_k1 cx cy z + bezV1_k3 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezU0_k2, bezU0_k3, bezU1_k3, bezV0_k1, bezV0_k2, bezV0_k3, bezV1_k2, bezV1_k3, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2]; ring

private lemma bez_hc1_c4 (cx cy z : R) :
    bezU0_k3 cx cy z * bezD1_k1 cx cy z + bezU0_k4 cx cy z * bezD1_k0 cx cy z + bezU1_k4 cx cy z * bezD0_k0 cx cy z + bezV0_k2 cx cy z * bezdD1_k2 cx cy z + bezV0_k3 cx cy z * bezdD1_k1 cx cy z + bezV0_k4 cx cy z * bezdD1_k0 cx cy z + bezV1_k3 cx cy z * bezdD0_k1 cx cy z + bezV1_k4 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezU0_k3, bezU0_k4, bezU1_k4, bezV0_k2, bezV0_k3, bezV0_k4, bezV1_k3, bezV1_k4, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2]; ring

private lemma bez_hc1_c5 (cx cy z : R) :
    bezU0_k4 cx cy z * bezD1_k1 cx cy z + bezU0_k5 cx cy z * bezD1_k0 cx cy z + bezV0_k3 cx cy z * bezdD1_k2 cx cy z + bezV0_k4 cx cy z * bezdD1_k1 cx cy z + bezV1_k4 cx cy z * bezdD0_k1 cx cy z + bezV1_k5 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD1_k1, bezU0_k4, bezU0_k5, bezV0_k3, bezV0_k4, bezV1_k4, bezV1_k5, bezdD0_k0, bezdD0_k1, bezdD1_k1, bezdD1_k2]; ring

private lemma bez_hc1_c6 (cx cy z : R) :
    bezU0_k5 cx cy z * bezD1_k1 cx cy z + bezV0_k4 cx cy z * bezdD1_k2 cx cy z + bezV1_k5 cx cy z * bezdD0_k1 cx cy z = 0 := by
  dsimp only [bezD1_k1, bezU0_k5, bezV0_k4, bezV1_k5, bezdD0_k1, bezdD1_k2]; ring

private lemma bez_hc1 (cx cy z c0 : R) :
    bezU0 cx cy z c0 * bezD1 cx cy z c0 + bezU1 cx cy z c0 * bezD0 cx cy z c0 + bezV0 cx cy z c0 * bezdD1 cx cy z c0 + bezV1 cx cy z c0 * bezdD0 cx cy z c0 = 0 := by
  dsimp only [bezD0, bezD1, bezU0, bezU1, bezV0, bezV1, bezdD0, bezdD1]
  linear_combination bez_hc1_c0 cx cy z + c0 * bez_hc1_c1 cx cy z + c0 ^ 2 * bez_hc1_c2 cx cy z + c0 ^ 3 * bez_hc1_c3 cx cy z + c0 ^ 4 * bez_hc1_c4 cx cy z + c0 ^ 5 * bez_hc1_c5 cx cy z + c0 ^ 6 * bez_hc1_c6 cx cy z

private lemma bez_hc2_c0 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD2_k0 cx cy z + bezU1_k0 cx cy z * bezD1_k0 cx cy z + bezU2_k0 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD2_k0 cx cy z + bezV1_k0 cx cy z * bezdD1_k0 cx cy z + bezV2_k0 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD2_k0, bezU0_k0, bezU1_k0, bezU2_k0, bezV0_k0, bezV1_k0, bezV2_k0, bezdD0_k0, bezdD1_k0, bezdD2_k0]; ring

private lemma bez_hc2_c1 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD2_k1 cx cy z + bezU0_k1 cx cy z * bezD2_k0 cx cy z + bezU1_k0 cx cy z * bezD1_k1 cx cy z + bezU1_k1 cx cy z * bezD1_k0 cx cy z + bezU2_k1 cx cy z * bezD0_k0 cx cy z + bezV0_k0 cx cy z * bezdD2_k1 cx cy z + bezV0_k1 cx cy z * bezdD2_k0 cx cy z + bezV1_k0 cx cy z * bezdD1_k1 cx cy z + bezV1_k1 cx cy z * bezdD1_k0 cx cy z + bezV2_k0 cx cy z * bezdD0_k1 cx cy z + bezV2_k1 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezU0_k0, bezU0_k1, bezU1_k0, bezU1_k1, bezU2_k1, bezV0_k0, bezV0_k1, bezV1_k0, bezV1_k1, bezV2_k0, bezV2_k1, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD2_k0, bezdD2_k1]; ring

private lemma bez_hc2_c2 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD2_k2 cx cy z + bezU0_k1 cx cy z * bezD2_k1 cx cy z + bezU0_k2 cx cy z * bezD2_k0 cx cy z + bezU1_k1 cx cy z * bezD1_k1 cx cy z + bezU1_k2 cx cy z * bezD1_k0 cx cy z + bezU2_k2 cx cy z * bezD0_k0 cx cy z + bezV0_k1 cx cy z * bezdD2_k1 cx cy z + bezV0_k2 cx cy z * bezdD2_k0 cx cy z + bezV1_k0 cx cy z * bezdD1_k2 cx cy z + bezV1_k1 cx cy z * bezdD1_k1 cx cy z + bezV1_k2 cx cy z * bezdD1_k0 cx cy z + bezV2_k1 cx cy z * bezdD0_k1 cx cy z + bezV2_k2 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezU0_k0, bezU0_k1, bezU0_k2, bezU1_k1, bezU1_k2, bezU2_k2, bezV0_k1, bezV0_k2, bezV1_k0, bezV1_k1, bezV1_k2, bezV2_k1, bezV2_k2, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1]; ring

private lemma bez_hc2_c3 (cx cy z : R) :
    bezU0_k1 cx cy z * bezD2_k2 cx cy z + bezU0_k2 cx cy z * bezD2_k1 cx cy z + bezU0_k3 cx cy z * bezD2_k0 cx cy z + bezU1_k2 cx cy z * bezD1_k1 cx cy z + bezU1_k3 cx cy z * bezD1_k0 cx cy z + bezU2_k3 cx cy z * bezD0_k0 cx cy z + bezV0_k2 cx cy z * bezdD2_k1 cx cy z + bezV0_k3 cx cy z * bezdD2_k0 cx cy z + bezV1_k1 cx cy z * bezdD1_k2 cx cy z + bezV1_k2 cx cy z * bezdD1_k1 cx cy z + bezV1_k3 cx cy z * bezdD1_k0 cx cy z + bezV2_k2 cx cy z * bezdD0_k1 cx cy z + bezV2_k3 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD0_k0, bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezU0_k1, bezU0_k2, bezU0_k3, bezU1_k2, bezU1_k3, bezU2_k3, bezV0_k2, bezV0_k3, bezV1_k1, bezV1_k2, bezV1_k3, bezV2_k2, bezV2_k3, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1]; ring

private lemma bez_hc2_c4 (cx cy z : R) :
    bezU0_k2 cx cy z * bezD2_k2 cx cy z + bezU0_k3 cx cy z * bezD2_k1 cx cy z + bezU0_k4 cx cy z * bezD2_k0 cx cy z + bezU1_k3 cx cy z * bezD1_k1 cx cy z + bezU1_k4 cx cy z * bezD1_k0 cx cy z + bezV0_k3 cx cy z * bezdD2_k1 cx cy z + bezV0_k4 cx cy z * bezdD2_k0 cx cy z + bezV1_k2 cx cy z * bezdD1_k2 cx cy z + bezV1_k3 cx cy z * bezdD1_k1 cx cy z + bezV1_k4 cx cy z * bezdD1_k0 cx cy z + bezV2_k3 cx cy z * bezdD0_k1 cx cy z + bezV2_k4 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezU0_k2, bezU0_k3, bezU0_k4, bezU1_k3, bezU1_k4, bezV0_k3, bezV0_k4, bezV1_k2, bezV1_k3, bezV1_k4, bezV2_k3, bezV2_k4, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1]; ring

private lemma bez_hc2_c5 (cx cy z : R) :
    bezU0_k3 cx cy z * bezD2_k2 cx cy z + bezU0_k4 cx cy z * bezD2_k1 cx cy z + bezU0_k5 cx cy z * bezD2_k0 cx cy z + bezU1_k4 cx cy z * bezD1_k1 cx cy z + bezV0_k4 cx cy z * bezdD2_k1 cx cy z + bezV1_k3 cx cy z * bezdD1_k2 cx cy z + bezV1_k4 cx cy z * bezdD1_k1 cx cy z + bezV1_k5 cx cy z * bezdD1_k0 cx cy z + bezV2_k4 cx cy z * bezdD0_k1 cx cy z = 0 := by
  dsimp only [bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezU0_k3, bezU0_k4, bezU0_k5, bezU1_k4, bezV0_k4, bezV1_k3, bezV1_k4, bezV1_k5, bezV2_k4, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k1]; ring

private lemma bez_hc2_c6 (cx cy z : R) :
    bezU0_k4 cx cy z * bezD2_k2 cx cy z + bezU0_k5 cx cy z * bezD2_k1 cx cy z + bezV1_k4 cx cy z * bezdD1_k2 cx cy z + bezV1_k5 cx cy z * bezdD1_k1 cx cy z = 0 := by
  dsimp only [bezD2_k1, bezD2_k2, bezU0_k4, bezU0_k5, bezV1_k4, bezV1_k5, bezdD1_k1, bezdD1_k2]; ring

private lemma bez_hc2_c7 (cx cy z : R) :
    bezU0_k5 cx cy z * bezD2_k2 cx cy z + bezV1_k5 cx cy z * bezdD1_k2 cx cy z = 0 := by
  dsimp only [bezD2_k2, bezU0_k5, bezV1_k5, bezdD1_k2]; ring

private lemma bez_hc2 (cx cy z c0 : R) :
    bezU0 cx cy z c0 * bezD2 cx cy z c0 + bezU1 cx cy z c0 * bezD1 cx cy z c0 + bezU2 cx cy z c0 * bezD0 cx cy z c0 + bezV0 cx cy z c0 * bezdD2 cx cy z c0 + bezV1 cx cy z c0 * bezdD1 cx cy z c0 + bezV2 cx cy z c0 * bezdD0 cx cy z c0 = 0 := by
  dsimp only [bezD0, bezD1, bezD2, bezU0, bezU1, bezU2, bezV0, bezV1, bezV2, bezdD0, bezdD1, bezdD2]
  linear_combination bez_hc2_c0 cx cy z + c0 * bez_hc2_c1 cx cy z + c0 ^ 2 * bez_hc2_c2 cx cy z + c0 ^ 3 * bez_hc2_c3 cx cy z + c0 ^ 4 * bez_hc2_c4 cx cy z + c0 ^ 5 * bez_hc2_c5 cx cy z + c0 ^ 6 * bez_hc2_c6 cx cy z + c0 ^ 7 * bez_hc2_c7 cx cy z

private lemma bez_hc3_c0 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD3_k0 cx cy z + bezU1_k0 cx cy z * bezD2_k0 cx cy z + bezU2_k0 cx cy z * bezD1_k0 cx cy z + bezV0_k0 cx cy z * bezdD3_k0 cx cy z + bezV1_k0 cx cy z * bezdD2_k0 cx cy z + bezV2_k0 cx cy z * bezdD1_k0 cx cy z + bezV3_k0 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD2_k0, bezD3_k0, bezU0_k0, bezU1_k0, bezU2_k0, bezV0_k0, bezV1_k0, bezV2_k0, bezV3_k0, bezdD0_k0, bezdD1_k0, bezdD2_k0, bezdD3_k0]; ring

private lemma bez_hc3_c1 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD3_k1 cx cy z + bezU0_k1 cx cy z * bezD3_k0 cx cy z + bezU1_k0 cx cy z * bezD2_k1 cx cy z + bezU1_k1 cx cy z * bezD2_k0 cx cy z + bezU2_k0 cx cy z * bezD1_k1 cx cy z + bezU2_k1 cx cy z * bezD1_k0 cx cy z + bezV0_k1 cx cy z * bezdD3_k0 cx cy z + bezV1_k0 cx cy z * bezdD2_k1 cx cy z + bezV1_k1 cx cy z * bezdD2_k0 cx cy z + bezV2_k0 cx cy z * bezdD1_k1 cx cy z + bezV2_k1 cx cy z * bezdD1_k0 cx cy z + bezV3_k0 cx cy z * bezdD0_k1 cx cy z + bezV3_k1 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD3_k0, bezD3_k1, bezU0_k0, bezU0_k1, bezU1_k0, bezU1_k1, bezU2_k0, bezU2_k1, bezV0_k1, bezV1_k0, bezV1_k1, bezV2_k0, bezV2_k1, bezV3_k0, bezV3_k1, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc3_c2 (cx cy z : R) :
    bezU0_k1 cx cy z * bezD3_k1 cx cy z + bezU0_k2 cx cy z * bezD3_k0 cx cy z + bezU1_k0 cx cy z * bezD2_k2 cx cy z + bezU1_k1 cx cy z * bezD2_k1 cx cy z + bezU1_k2 cx cy z * bezD2_k0 cx cy z + bezU2_k1 cx cy z * bezD1_k1 cx cy z + bezU2_k2 cx cy z * bezD1_k0 cx cy z + bezV0_k2 cx cy z * bezdD3_k0 cx cy z + bezV1_k1 cx cy z * bezdD2_k1 cx cy z + bezV1_k2 cx cy z * bezdD2_k0 cx cy z + bezV2_k0 cx cy z * bezdD1_k2 cx cy z + bezV2_k1 cx cy z * bezdD1_k1 cx cy z + bezV2_k2 cx cy z * bezdD1_k0 cx cy z + bezV3_k1 cx cy z * bezdD0_k1 cx cy z + bezV3_k2 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezU0_k1, bezU0_k2, bezU1_k0, bezU1_k1, bezU1_k2, bezU2_k1, bezU2_k2, bezV0_k2, bezV1_k1, bezV1_k2, bezV2_k0, bezV2_k1, bezV2_k2, bezV3_k1, bezV3_k2, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc3_c3 (cx cy z : R) :
    bezU0_k2 cx cy z * bezD3_k1 cx cy z + bezU0_k3 cx cy z * bezD3_k0 cx cy z + bezU1_k1 cx cy z * bezD2_k2 cx cy z + bezU1_k2 cx cy z * bezD2_k1 cx cy z + bezU1_k3 cx cy z * bezD2_k0 cx cy z + bezU2_k2 cx cy z * bezD1_k1 cx cy z + bezU2_k3 cx cy z * bezD1_k0 cx cy z + bezV0_k3 cx cy z * bezdD3_k0 cx cy z + bezV1_k2 cx cy z * bezdD2_k1 cx cy z + bezV1_k3 cx cy z * bezdD2_k0 cx cy z + bezV2_k1 cx cy z * bezdD1_k2 cx cy z + bezV2_k2 cx cy z * bezdD1_k1 cx cy z + bezV2_k3 cx cy z * bezdD1_k0 cx cy z + bezV3_k2 cx cy z * bezdD0_k1 cx cy z + bezV3_k3 cx cy z * bezdD0_k0 cx cy z = 0 := by
  dsimp only [bezD1_k0, bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezU0_k2, bezU0_k3, bezU1_k1, bezU1_k2, bezU1_k3, bezU2_k2, bezU2_k3, bezV0_k3, bezV1_k2, bezV1_k3, bezV2_k1, bezV2_k2, bezV2_k3, bezV3_k2, bezV3_k3, bezdD0_k0, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc3_c4 (cx cy z : R) :
    bezU0_k3 cx cy z * bezD3_k1 cx cy z + bezU0_k4 cx cy z * bezD3_k0 cx cy z + bezU1_k2 cx cy z * bezD2_k2 cx cy z + bezU1_k3 cx cy z * bezD2_k1 cx cy z + bezU1_k4 cx cy z * bezD2_k0 cx cy z + bezU2_k3 cx cy z * bezD1_k1 cx cy z + bezV0_k4 cx cy z * bezdD3_k0 cx cy z + bezV1_k3 cx cy z * bezdD2_k1 cx cy z + bezV1_k4 cx cy z * bezdD2_k0 cx cy z + bezV2_k2 cx cy z * bezdD1_k2 cx cy z + bezV2_k3 cx cy z * bezdD1_k1 cx cy z + bezV2_k4 cx cy z * bezdD1_k0 cx cy z + bezV3_k3 cx cy z * bezdD0_k1 cx cy z = 0 := by
  dsimp only [bezD1_k1, bezD2_k0, bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezU0_k3, bezU0_k4, bezU1_k2, bezU1_k3, bezU1_k4, bezU2_k3, bezV0_k4, bezV1_k3, bezV1_k4, bezV2_k2, bezV2_k3, bezV2_k4, bezV3_k3, bezdD0_k1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc3_c5 (cx cy z : R) :
    bezU0_k4 cx cy z * bezD3_k1 cx cy z + bezU0_k5 cx cy z * bezD3_k0 cx cy z + bezU1_k3 cx cy z * bezD2_k2 cx cy z + bezU1_k4 cx cy z * bezD2_k1 cx cy z + bezV1_k4 cx cy z * bezdD2_k1 cx cy z + bezV1_k5 cx cy z * bezdD2_k0 cx cy z + bezV2_k3 cx cy z * bezdD1_k2 cx cy z + bezV2_k4 cx cy z * bezdD1_k1 cx cy z = 0 := by
  dsimp only [bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezU0_k4, bezU0_k5, bezU1_k3, bezU1_k4, bezV1_k4, bezV1_k5, bezV2_k3, bezV2_k4, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1]; ring

private lemma bez_hc3_c6 (cx cy z : R) :
    bezU0_k5 cx cy z * bezD3_k1 cx cy z + bezU1_k4 cx cy z * bezD2_k2 cx cy z + bezV1_k5 cx cy z * bezdD2_k1 cx cy z + bezV2_k4 cx cy z * bezdD1_k2 cx cy z = 0 := by
  dsimp only [bezD2_k2, bezD3_k1, bezU0_k5, bezU1_k4, bezV1_k5, bezV2_k4, bezdD1_k2, bezdD2_k1]; ring

private lemma bez_hc3 (cx cy z c0 : R) :
    bezU0 cx cy z c0 * bezD3 cx cy z c0 + bezU1 cx cy z c0 * bezD2 cx cy z c0 + bezU2 cx cy z c0 * bezD1 cx cy z c0 + bezV0 cx cy z c0 * bezdD3 cx cy z c0 + bezV1 cx cy z c0 * bezdD2 cx cy z c0 + bezV2 cx cy z c0 * bezdD1 cx cy z c0 + bezV3 cx cy z c0 * bezdD0 cx cy z c0 = 0 := by
  dsimp only [bezD1, bezD2, bezD3, bezU0, bezU1, bezU2, bezV0, bezV1, bezV2, bezV3, bezdD0, bezdD1, bezdD2, bezdD3]
  linear_combination bez_hc3_c0 cx cy z + c0 * bez_hc3_c1 cx cy z + c0 ^ 2 * bez_hc3_c2 cx cy z + c0 ^ 3 * bez_hc3_c3 cx cy z + c0 ^ 4 * bez_hc3_c4 cx cy z + c0 ^ 5 * bez_hc3_c5 cx cy z + c0 ^ 6 * bez_hc3_c6 cx cy z

private lemma bez_hc4_c0 (cx cy z : R) :
    bezU0_k0 cx cy z * bezD4_k0 cx cy z + bezU1_k0 cx cy z * bezD3_k0 cx cy z + bezU2_k0 cx cy z * bezD2_k0 cx cy z + bezV1_k0 cx cy z * bezdD3_k0 cx cy z + bezV2_k0 cx cy z * bezdD2_k0 cx cy z + bezV3_k0 cx cy z * bezdD1_k0 cx cy z = 0 := by
  dsimp only [bezD2_k0, bezD3_k0, bezD4_k0, bezU0_k0, bezU1_k0, bezU2_k0, bezV1_k0, bezV2_k0, bezV3_k0, bezdD1_k0, bezdD2_k0, bezdD3_k0]; ring

private lemma bez_hc4_c1 (cx cy z : R) :
    bezU0_k1 cx cy z * bezD4_k0 cx cy z + bezU1_k0 cx cy z * bezD3_k1 cx cy z + bezU1_k1 cx cy z * bezD3_k0 cx cy z + bezU2_k0 cx cy z * bezD2_k1 cx cy z + bezU2_k1 cx cy z * bezD2_k0 cx cy z + bezV1_k1 cx cy z * bezdD3_k0 cx cy z + bezV2_k0 cx cy z * bezdD2_k1 cx cy z + bezV2_k1 cx cy z * bezdD2_k0 cx cy z + bezV3_k0 cx cy z * bezdD1_k1 cx cy z + bezV3_k1 cx cy z * bezdD1_k0 cx cy z = 0 := by
  dsimp only [bezD2_k0, bezD2_k1, bezD3_k0, bezD3_k1, bezD4_k0, bezU0_k1, bezU1_k0, bezU1_k1, bezU2_k0, bezU2_k1, bezV1_k1, bezV2_k0, bezV2_k1, bezV3_k0, bezV3_k1, bezdD1_k0, bezdD1_k1, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc4_c2 (cx cy z : R) :
    bezU0_k2 cx cy z * bezD4_k0 cx cy z + bezU1_k1 cx cy z * bezD3_k1 cx cy z + bezU1_k2 cx cy z * bezD3_k0 cx cy z + bezU2_k0 cx cy z * bezD2_k2 cx cy z + bezU2_k1 cx cy z * bezD2_k1 cx cy z + bezU2_k2 cx cy z * bezD2_k0 cx cy z + bezV1_k2 cx cy z * bezdD3_k0 cx cy z + bezV2_k1 cx cy z * bezdD2_k1 cx cy z + bezV2_k2 cx cy z * bezdD2_k0 cx cy z + bezV3_k0 cx cy z * bezdD1_k2 cx cy z + bezV3_k1 cx cy z * bezdD1_k1 cx cy z + bezV3_k2 cx cy z * bezdD1_k0 cx cy z = 0 := by
  dsimp only [bezD2_k0, bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezD4_k0, bezU0_k2, bezU1_k1, bezU1_k2, bezU2_k0, bezU2_k1, bezU2_k2, bezV1_k2, bezV2_k1, bezV2_k2, bezV3_k0, bezV3_k1, bezV3_k2, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc4_c3 (cx cy z : R) :
    bezU0_k3 cx cy z * bezD4_k0 cx cy z + bezU1_k2 cx cy z * bezD3_k1 cx cy z + bezU1_k3 cx cy z * bezD3_k0 cx cy z + bezU2_k1 cx cy z * bezD2_k2 cx cy z + bezU2_k2 cx cy z * bezD2_k1 cx cy z + bezU2_k3 cx cy z * bezD2_k0 cx cy z + bezV1_k3 cx cy z * bezdD3_k0 cx cy z + bezV2_k2 cx cy z * bezdD2_k1 cx cy z + bezV2_k3 cx cy z * bezdD2_k0 cx cy z + bezV3_k1 cx cy z * bezdD1_k2 cx cy z + bezV3_k2 cx cy z * bezdD1_k1 cx cy z + bezV3_k3 cx cy z * bezdD1_k0 cx cy z = 0 := by
  dsimp only [bezD2_k0, bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezD4_k0, bezU0_k3, bezU1_k2, bezU1_k3, bezU2_k1, bezU2_k2, bezU2_k3, bezV1_k3, bezV2_k2, bezV2_k3, bezV3_k1, bezV3_k2, bezV3_k3, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc4_c4 (cx cy z : R) :
    bezU0_k4 cx cy z * bezD4_k0 cx cy z + bezU1_k3 cx cy z * bezD3_k1 cx cy z + bezU1_k4 cx cy z * bezD3_k0 cx cy z + bezU2_k2 cx cy z * bezD2_k2 cx cy z + bezU2_k3 cx cy z * bezD2_k1 cx cy z + bezV1_k4 cx cy z * bezdD3_k0 cx cy z + bezV2_k3 cx cy z * bezdD2_k1 cx cy z + bezV2_k4 cx cy z * bezdD2_k0 cx cy z + bezV3_k2 cx cy z * bezdD1_k2 cx cy z + bezV3_k3 cx cy z * bezdD1_k1 cx cy z = 0 := by
  dsimp only [bezD2_k1, bezD2_k2, bezD3_k0, bezD3_k1, bezD4_k0, bezU0_k4, bezU1_k3, bezU1_k4, bezU2_k2, bezU2_k3, bezV1_k4, bezV2_k3, bezV2_k4, bezV3_k2, bezV3_k3, bezdD1_k1, bezdD1_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc4_c5 (cx cy z : R) :
    bezU0_k5 cx cy z * bezD4_k0 cx cy z + bezU1_k4 cx cy z * bezD3_k1 cx cy z + bezU2_k3 cx cy z * bezD2_k2 cx cy z + bezV1_k5 cx cy z * bezdD3_k0 cx cy z + bezV2_k4 cx cy z * bezdD2_k1 cx cy z + bezV3_k3 cx cy z * bezdD1_k2 cx cy z = 0 := by
  dsimp only [bezD2_k2, bezD3_k1, bezD4_k0, bezU0_k5, bezU1_k4, bezU2_k3, bezV1_k5, bezV2_k4, bezV3_k3, bezdD1_k2, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc4 (cx cy z c0 : R) :
    bezU0 cx cy z c0 * bezD4 cx cy z c0 + bezU1 cx cy z c0 * bezD3 cx cy z c0 + bezU2 cx cy z c0 * bezD2 cx cy z c0 + bezV1 cx cy z c0 * bezdD3 cx cy z c0 + bezV2 cx cy z c0 * bezdD2 cx cy z c0 + bezV3 cx cy z c0 * bezdD1 cx cy z c0 = 0 := by
  dsimp only [bezD2, bezD3, bezD4, bezU0, bezU1, bezU2, bezV1, bezV2, bezV3, bezdD1, bezdD2, bezdD3]
  linear_combination bez_hc4_c0 cx cy z + c0 * bez_hc4_c1 cx cy z + c0 ^ 2 * bez_hc4_c2 cx cy z + c0 ^ 3 * bez_hc4_c3 cx cy z + c0 ^ 4 * bez_hc4_c4 cx cy z + c0 ^ 5 * bez_hc4_c5 cx cy z

private lemma bez_hc5_c0 (cx cy z : R) :
    bezU1_k0 cx cy z * bezD4_k0 cx cy z + bezU2_k0 cx cy z * bezD3_k0 cx cy z + bezV2_k0 cx cy z * bezdD3_k0 cx cy z + bezV3_k0 cx cy z * bezdD2_k0 cx cy z = 0 := by
  dsimp only [bezD3_k0, bezD4_k0, bezU1_k0, bezU2_k0, bezV2_k0, bezV3_k0, bezdD2_k0, bezdD3_k0]; ring

private lemma bez_hc5_c1 (cx cy z : R) :
    bezU1_k1 cx cy z * bezD4_k0 cx cy z + bezU2_k0 cx cy z * bezD3_k1 cx cy z + bezU2_k1 cx cy z * bezD3_k0 cx cy z + bezV2_k1 cx cy z * bezdD3_k0 cx cy z + bezV3_k0 cx cy z * bezdD2_k1 cx cy z + bezV3_k1 cx cy z * bezdD2_k0 cx cy z = 0 := by
  dsimp only [bezD3_k0, bezD3_k1, bezD4_k0, bezU1_k1, bezU2_k0, bezU2_k1, bezV2_k1, bezV3_k0, bezV3_k1, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc5_c2 (cx cy z : R) :
    bezU1_k2 cx cy z * bezD4_k0 cx cy z + bezU2_k1 cx cy z * bezD3_k1 cx cy z + bezU2_k2 cx cy z * bezD3_k0 cx cy z + bezV2_k2 cx cy z * bezdD3_k0 cx cy z + bezV3_k1 cx cy z * bezdD2_k1 cx cy z + bezV3_k2 cx cy z * bezdD2_k0 cx cy z = 0 := by
  dsimp only [bezD3_k0, bezD3_k1, bezD4_k0, bezU1_k2, bezU2_k1, bezU2_k2, bezV2_k2, bezV3_k1, bezV3_k2, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc5_c3 (cx cy z : R) :
    bezU1_k3 cx cy z * bezD4_k0 cx cy z + bezU2_k2 cx cy z * bezD3_k1 cx cy z + bezU2_k3 cx cy z * bezD3_k0 cx cy z + bezV2_k3 cx cy z * bezdD3_k0 cx cy z + bezV3_k2 cx cy z * bezdD2_k1 cx cy z + bezV3_k3 cx cy z * bezdD2_k0 cx cy z = 0 := by
  dsimp only [bezD3_k0, bezD3_k1, bezD4_k0, bezU1_k3, bezU2_k2, bezU2_k3, bezV2_k3, bezV3_k2, bezV3_k3, bezdD2_k0, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc5_c4 (cx cy z : R) :
    bezU1_k4 cx cy z * bezD4_k0 cx cy z + bezU2_k3 cx cy z * bezD3_k1 cx cy z + bezV2_k4 cx cy z * bezdD3_k0 cx cy z + bezV3_k3 cx cy z * bezdD2_k1 cx cy z = 0 := by
  dsimp only [bezD3_k1, bezD4_k0, bezU1_k4, bezU2_k3, bezV2_k4, bezV3_k3, bezdD2_k1, bezdD3_k0]; ring

private lemma bez_hc5 (cx cy z c0 : R) :
    bezU1 cx cy z c0 * bezD4 cx cy z c0 + bezU2 cx cy z c0 * bezD3 cx cy z c0 + bezV2 cx cy z c0 * bezdD3 cx cy z c0 + bezV3 cx cy z c0 * bezdD2 cx cy z c0 = 0 := by
  dsimp only [bezD3, bezD4, bezU1, bezU2, bezV2, bezV3, bezdD2, bezdD3]
  linear_combination bez_hc5_c0 cx cy z + c0 * bez_hc5_c1 cx cy z + c0 ^ 2 * bez_hc5_c2 cx cy z + c0 ^ 3 * bez_hc5_c3 cx cy z + c0 ^ 4 * bez_hc5_c4 cx cy z

private lemma bez_hc6_c0 (cx cy z : R) :
    bezU2_k0 cx cy z * bezD4_k0 cx cy z + bezV3_k0 cx cy z * bezdD3_k0 cx cy z = 0 := by
  dsimp only [bezD4_k0, bezU2_k0, bezV3_k0, bezdD3_k0]; ring

private lemma bez_hc6_c1 (cx cy z : R) :
    bezU2_k1 cx cy z * bezD4_k0 cx cy z + bezV3_k1 cx cy z * bezdD3_k0 cx cy z = 0 := by
  dsimp only [bezD4_k0, bezU2_k1, bezV3_k1, bezdD3_k0]; ring

private lemma bez_hc6_c2 (cx cy z : R) :
    bezU2_k2 cx cy z * bezD4_k0 cx cy z + bezV3_k2 cx cy z * bezdD3_k0 cx cy z = 0 := by
  dsimp only [bezD4_k0, bezU2_k2, bezV3_k2, bezdD3_k0]; ring

private lemma bez_hc6_c3 (cx cy z : R) :
    bezU2_k3 cx cy z * bezD4_k0 cx cy z + bezV3_k3 cx cy z * bezdD3_k0 cx cy z = 0 := by
  dsimp only [bezD4_k0, bezU2_k3, bezV3_k3, bezdD3_k0]; ring

private lemma bez_hc6 (cx cy z c0 : R) :
    bezU2 cx cy z c0 * bezD4 cx cy z c0 + bezV3 cx cy z c0 * bezdD3 cx cy z c0 = 0 := by
  dsimp only [bezD4, bezU2, bezV3, bezdD3]
  linear_combination bez_hc6_c0 cx cy z + c0 * bez_hc6_c1 cx cy z + c0 ^ 2 * bez_hc6_c2 cx cy z + c0 ^ 3 * bez_hc6_c3 cx cy z

private lemma bezout_xy_identity (cx cy z c0 W : R) :
    let A := W ^ 2 * cx * cy * z ^ 2 + W * cx ^ 2 * z ^ 2 - 3 * W * cx * cy * z ^ 2 +
      2 * W * cx * z ^ 2 - W * cx * z + 2 * cx * cy * z ^ 2 - 2 * cx * z ^ 2 + cx * z
    let B := -W ^ 2 * cy * z - W * c0 * cx ^ 2 * z ^ 2 + 2 * W * cy * z - 2 * W * z + W -
      cx * z - cy * z + 2 * z - 1
    let C := W * c0 * cx * z - W + 1
    let Aw := 2 * W * cx * cy * z ^ 2 + cx ^ 2 * z ^ 2 - 3 * cx * cy * z ^ 2 + 2 * cx * z ^ 2 - cx * z
    let Bw := -2 * W * cy * z - c0 * cx ^ 2 * z ^ 2 + 2 * cy * z - 2 * z + 1
    let Cw := c0 * cx * z - 1
    let Δ := B ^ 2 - 4 * A * C
    let dΔ := 2 * B * Bw - 4 * Aw * C - 4 * A * Cw
    let U := bezU0 cx cy z c0 + W * bezU1 cx cy z c0 + W ^ 2 * bezU2 cx cy z c0
    let Vb := bezV0 cx cy z c0 + W * bezV1 cx cy z c0 + W ^ 2 * bezV2 cx cy z c0 + W ^ 3 * bezV3 cx cy z c0
    (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac cx cy z c0) * bezpE cx cy z c0 = U * Δ + Vb * dΔ := by
  intro A B C Aw Bw Cw Δ dΔ U Vb
  have hD : Δ = bezD0 cx cy z c0 + W * bezD1 cx cy z c0 + W ^ 2 * bezD2 cx cy z c0 +
      W ^ 3 * bezD3 cx cy z c0 + W ^ 4 * bezD4 cx cy z c0 := by
    dsimp only [Δ, A, B, C, bezD0, bezD0_k0, bezD1, bezD1_k0, bezD1_k1, bezD2, bezD2_k0, bezD2_k1, bezD2_k2, bezD3, bezD3_k0, bezD3_k1, bezD4, bezD4_k0]; ring
  have hdD : dΔ = bezdD0 cx cy z c0 + W * bezdD1 cx cy z c0 + W ^ 2 * bezdD2 cx cy z c0 +
      W ^ 3 * bezdD3 cx cy z c0 := by
    dsimp only [dΔ, A, B, C, Aw, Bw, Cw, bezdD0, bezdD0_k0, bezdD0_k1, bezdD1, bezdD1_k0, bezdD1_k1, bezdD1_k2, bezdD2, bezdD2_k0, bezdD2_k1, bezdD3, bezdD3_k0]; ring
  rw [hD, hdD]
  dsimp only [U, Vb]
  linear_combination -(bez_hc0 cx cy z c0) - W * (bez_hc1 cx cy z c0) - W ^ 2 * (bez_hc2 cx cy z c0) -
    W ^ 3 * (bez_hc3 cx cy z c0) - W ^ 4 * (bez_hc4 cx cy z c0) - W ^ 5 * (bez_hc5 cx cy z c0) -
    W ^ 6 * (bez_hc6 cx cy z c0)
end BezoutIdentity

theorem polyE_xy_weightedDominoSeries {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    polyE_xy x y (weightedDominoSeries x y) = 0 := by
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  let c0 := weightedDominoSeries x y
  let W : PowerSeries ℝ := 1 + VSeriesXY x y
  let F := evalSeries (dominoPolyXY x y) W
  let G := evalSeries (dominoGPolyXY x y) W
  let Fp := evalSeries (fun k => Polynomial.derivative (dominoPolyXY x y k)) W
  let Gp := evalSeries (fun k => Polynomial.derivative (dominoGPolyXY x y k)) W
  let A := W ^ 2 * cx * cy * z ^ 2 + W * cx ^ 2 * z ^ 2 - 3 * W * cx * cy * z ^ 2 +
    2 * W * cx * z ^ 2 - W * cx * z + 2 * cx * cy * z ^ 2 - 2 * cx * z ^ 2 + cx * z
  let B := -W ^ 2 * cy * z - W * c0 * cx ^ 2 * z ^ 2 + 2 * W * cy * z - 2 * W * z + W -
    cx * z - cy * z + 2 * z - 1
  let C := W * c0 * cx * z - W + 1
  let Aw := 2 * W * cx * cy * z ^ 2 + cx ^ 2 * z ^ 2 - 3 * cx * cy * z ^ 2 + 2 * cx * z ^ 2 - cx * z
  let Bw := -2 * W * cy * z - c0 * cx ^ 2 * z ^ 2 + 2 * cy * z - 2 * z + 1
  let Cw := c0 * cx * z - 1
  let Δ := B ^ 2 - 4 * A * C
  let dΔ := 2 * B * Bw - 4 * Aw * C - 4 * A * Cw
  obtain ⟨h1, h2, h3, h4⟩ := domino_xy_series_equations x y W
  have hP1 : (1 - cx * z * F) * G - (1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2) = 0 :=
    sub_eq_zero.mpr h1
  have hP2 : (W - 1) * (F - G) - z * ((W - 1) * (1 + cy * (W - 1)) * F + cx * W * (F - c0)) = 0 :=
    sub_eq_zero.mpr h2
  have hP3 : (1 - cx * z * F) * Gp - (cx * z * Fp * G + (1 - cx) * z * Fp + 2 * cx * (cy - 1) * z ^ 2 * F * Fp) = 0 :=
    sub_eq_zero.mpr h3
  have hP4 : (F - G) + (W - 1) * (Fp - Gp) -
      z * ((1 + 2 * cy * (W - 1)) * F + (W - 1) * (1 + cy * (W - 1)) * Fp + cx * (F - c0) + cx * W * Fp) = 0 :=
    sub_eq_zero.mpr h4
  have hquad : A * F ^ 2 + B * F + C = 0 := by
    calc A * F ^ 2 + B * F + C
        = (1 - cx * z * F) * ((W - 1) * (F - G) - z * ((W - 1) * (1 + cy * (W - 1)) * F + cx * W * (F - c0))) +
          (W - 1) * ((1 - cx * z * F) * G - (1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2)) := by
            dsimp only [A, B, C]; ring
      _ = 0 := by rw [hP1, hP2]; ring
  have h2AF : 2 * A * F + B = 0 := by
    have hV := VSeriesXY_eq x y
    have hW1 : W - 1 = VSeriesXY x y := by dsimp only [W]; ring
    have hcore : VSeriesXY x y = z * rhsCoreXY x y W := hV
    calc 2 * A * F + B
        = (W - 1) - z * rhsCoreXY x y W := by dsimp only [A, B, rhsCoreXY, z, cx, cy, c0, F]; ring
      _ = (W - 1) - VSeriesXY x y := by rw [← hcore]
      _ = 0 := by rw [hW1, sub_self]
  have hderiv : Aw * F ^ 2 + Bw * F + Cw = 0 := by
    have hmul : (1 - cx * z * F) * (Aw * F ^ 2 + Bw * F + Cw) = 0 := by
      calc (1 - cx * z * F) * (Aw * F ^ 2 + Bw * F + Cw)
          = (1 - cx * z * F) ^ 2 * ((F - G) + (W - 1) * (Fp - Gp) -
              z * ((1 + 2 * cy * (W - 1)) * F + (W - 1) * (1 + cy * (W - 1)) * Fp + cx * (F - c0) + cx * W * Fp))
            + (1 - cx * z * F) * ((1 - cx * z * F) * G - (1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2))
            + (W - 1) * (1 - cx * z * F) * ((1 - cx * z * F) * Gp - (cx * z * Fp * G + (1 - cx) * z * Fp + 2 * cx * (cy - 1) * z ^ 2 * F * Fp))
            + (W - 1) * cx * z * Fp * ((1 - cx * z * F) * G - (1 + (1 - cx) * z * F + cx * (cy - 1) * z ^ 2 * F ^ 2))
            - cx * z * Fp * (A * F ^ 2 + B * F + C)
            - (1 - cx * z * F) * Fp * (2 * A * F + B) := by
              dsimp only [A, B, C, Aw, Bw, Cw]; ring
        _ = 0 := by rw [hP4, hP1, hP3, hquad, h2AF]; ring
    have h1zF0 : PowerSeries.coeff 0 (1 - cx * z * F) = 1 := by simp [z]
    exact eq_zero_of_mul_eq_zero_at 0 (fun _ hj => by omega) (by rw [h1zF0]; norm_num) hmul
  have hDelta : Δ = 0 := by
    calc Δ = (2 * A * F + B) ^ 2 - 4 * A * (A * F ^ 2 + B * F + C) := by dsimp only [Δ]; ring
      _ = 0 := by rw [h2AF, hquad]; ring
  have hV0 : PowerSeries.coeff 0 (VSeriesXY x y) = 0 := by
    rw [VSeriesXY_eq, ps_coeff_zero_mul, PowerSeries.coeff_zero_X, zero_mul]
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    dsimp only [W]; rw [map_add, PowerSeries.coeff_zero_one, hV0, add_zero]
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    simp [F, coeff_evalSeries, dominoPolyXY_zero]
  have hc0_0 : PowerSeries.coeff 0 c0 = 1 := coeff_weightedDominoSeries_zero x y
  let K : PowerSeries ℝ := W ^ 2 * cy * z + W * cx * z - 3 * W * cy * z + 2 * W * z - W + 2 * cy * z - 2 * z + 1
  have hA_eq : A = cx * z * K := by dsimp only [A, K]; ring
  have hK0 : PowerSeries.coeff 0 K = 0 := by
    dsimp only [K, z]
    simp only [map_add, map_sub, ps_coeff_zero_mul, PowerSeries.coeff_zero_X,
      PowerSeries.coeff_zero_one, hW0]
    ring
  have hV1 : PowerSeries.coeff 1 (VSeriesXY x y) = x := by
    rw [VSeriesXY_eq, PowerSeries.coeff_succ_X_mul]
    have hrhs : rhsCoreXY x y W = (W ^ 2 * cy + W * c0 * cx ^ 2 * z - 2 * W * cy + 2 * W + cx + cy - 2) - 2 * cx * K * F := rfl
    rw [hrhs, map_sub, ps_coeff_zero_mul, ps_coeff_zero_mul, hK0, mul_zero, zero_mul, sub_zero]
    simp only [map_add, map_sub, ps_coeff_zero_mul, sq, PowerSeries.coeff_zero_X,
      PowerSeries.coeff_zero_C, hW0, cx, cy, z]
    have h2 : PowerSeries.coeff 0 (2 : PowerSeries ℝ) = 2 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this, PowerSeries.coeff_zero_C]
    rw [h2]; ring
  have hW1 : PowerSeries.coeff 1 W = x := by
    dsimp only [W]; rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega : (1 : ℕ) ≠ 0), zero_add, hV1]
  have hW2_0 : PowerSeries.coeff 0 (W ^ 2) = 1 := by rw [sq, ps_coeff_zero_mul, hW0, one_mul]
  have hW2_1 : PowerSeries.coeff 1 (W ^ 2) = 2 * x := by rw [sq, ps_coeff_one_mul, hW0, hW1]; ring
  have hcz : ∀ (P : PowerSeries ℝ), PowerSeries.coeff 1 (P * z) = PowerSeries.coeff 0 P := fun P => by
    rw [mul_comm P z, PowerSeries.coeff_succ_X_mul]
  have hK1 : PowerSeries.coeff 1 K = 0 := by
    have hK_re : K = (W ^ 2 * cy + W * cx - 3 * W * cy + 2 * W + 2 * cy - 2) * z - W + 1 := by dsimp only [K]; ring
    rw [hK_re, map_add, map_sub, hcz, hW1, PowerSeries.coeff_one, ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
    simp only [map_add, map_sub, ps_coeff_zero_mul, hW2_0, hW0, PowerSeries.coeff_zero_C, cx, cy]
    have h2 : PowerSeries.coeff 0 (2 : PowerSeries ℝ) = 2 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this, PowerSeries.coeff_zero_C]
    have h3 : PowerSeries.coeff 0 (3 : PowerSeries ℝ) = 3 := by
      have : (3 : PowerSeries ℝ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
      rw [this, PowerSeries.coeff_zero_C]
    rw [h2, h3]; ring
  have hV2 : PowerSeries.coeff 2 (VSeriesXY x y) = x ^ 2 + 2 * x := by
    rw [VSeriesXY_eq, PowerSeries.coeff_succ_X_mul]
    have hrhs : rhsCoreXY x y W = (W ^ 2 * cy + W * c0 * cx ^ 2 * z - 2 * W * cy + 2 * W + cx + cy - 2) - 2 * cx * K * F := rfl
    rw [hrhs, map_sub]
    have h2c : PowerSeries.coeff 1 (2 * cx * K * F) = 0 := by
      rw [ps_coeff_one_mul, ps_coeff_zero_mul, hK0, mul_zero, zero_mul, zero_add]
      have hK_mul : PowerSeries.coeff 1 (2 * cx * K) = 0 := by
        rw [ps_coeff_one_mul, hK0, hK1, mul_zero, mul_zero, add_zero]
      rw [hK_mul, zero_mul]
    rw [h2c, sub_zero]
    have hC1 : ∀ (a : ℝ), PowerSeries.coeff 1 (PowerSeries.C a) = 0 := fun a => by
      rw [PowerSeries.coeff_C]; simp
    have h2_1 : PowerSeries.coeff 1 (2 : PowerSeries ℝ) = 0 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this]; exact hC1 2
    have h2_0 : PowerSeries.coeff 0 (2 : PowerSeries ℝ) = 2 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this, PowerSeries.coeff_zero_C]
    have hcx2_0 : PowerSeries.coeff 0 (cx ^ 2) = x ^ 2 := by
      rw [sq, ps_coeff_zero_mul, PowerSeries.coeff_zero_C]; ring
    simp only [map_add, map_sub, hcz, ps_coeff_one_mul, ps_coeff_zero_mul,
      hW2_0, hW2_1, hW0, hW1, hc0_0, hcx2_0, PowerSeries.coeff_zero_C, hC1, h2_0, h2_1, cx, cy]
    ring
  have hW2 : PowerSeries.coeff 2 W = x ^ 2 + 2 * x := by
    dsimp only [W]; rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega : (2 : ℕ) ≠ 0), zero_add, hV2]
  have hK2 : PowerSeries.coeff 2 K = -x * y := by
    have hK_re : K = (W ^ 2 * cy + W * cx - 3 * W * cy + 2 * W + 2 * cy - 2) * z - W + 1 := by dsimp only [K]; ring
    rw [hK_re, map_add, map_sub, mul_comm _ z, PowerSeries.coeff_succ_X_mul, hW2,
        PowerSeries.coeff_one, ite_eq_right (by omega : (2 : ℕ) ≠ 0), add_zero]
    have hC1 : ∀ (a : ℝ), PowerSeries.coeff 1 (PowerSeries.C a) = 0 := fun a => by
      rw [PowerSeries.coeff_C]; simp
    have h2_1 : PowerSeries.coeff 1 (2 : PowerSeries ℝ) = 0 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this]; exact hC1 2
    have h2_0 : PowerSeries.coeff 0 (2 : PowerSeries ℝ) = 2 := by
      have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this, PowerSeries.coeff_zero_C]
    have h3_1 : PowerSeries.coeff 1 (3 : PowerSeries ℝ) = 0 := by
      have : (3 : PowerSeries ℝ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
      rw [this]; exact hC1 3
    have h3_0 : PowerSeries.coeff 0 (3 : PowerSeries ℝ) = 3 := by
      have : (3 : PowerSeries ℝ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
      rw [this, PowerSeries.coeff_zero_C]
    simp only [map_add, map_sub, ps_coeff_one_mul, ps_coeff_zero_mul,
      hW2_0, hW2_1, hW0, hW1, PowerSeries.coeff_zero_C, hC1, h2_0, h2_1, h3_0, h3_1, cx, cy]
    ring
  have hA_zero : ∀ j < 3, PowerSeries.coeff j A = 0 := by
    intro j hj
    have hre : A = cx * (z * K) := by rw [hA_eq]; ring
    rw [hre, PowerSeries.coeff_C_mul]
    match j with
    | 0 => rw [ps_coeff_zero_mul, PowerSeries.coeff_zero_X, zero_mul, mul_zero]
    | 1 => rw [PowerSeries.coeff_succ_X_mul, hK0, mul_zero]
    | 2 => rw [PowerSeries.coeff_succ_X_mul, hK1, mul_zero]
  have hA3 : PowerSeries.coeff 3 A = -(x ^ 2 * y) := by
    have hre : A = cx * (z * K) := by rw [hA_eq]; ring
    rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hK2]; ring
  have hdDelta : dΔ = 0 := by
    have hAd : A * dΔ = 0 := by
      calc A * dΔ
          = -4 * A ^ 2 * (Aw * F ^ 2 + Bw * F + Cw)
            + (2 * A * F + B) * (2 * A * Bw + (2 * A * F - B) * Aw)
            + Aw * Δ := by dsimp only [Δ, dΔ]; ring
        _ = 0 := by rw [hderiv, h2AF, hDelta]; ring
    have hA3_ne : PowerSeries.coeff 3 A ≠ 0 := by rw [hA3]; nlinarith [mul_pos (sq_pos_of_pos hx) hy]
    exact eq_zero_of_mul_eq_zero_at 3 hA_zero hA3_ne hAd
  have hBez : (-8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0) * polyE_xy x y c0 = 0 := by
    have hid := bezout_xy_identity cx cy z c0 W
    have hof : otherFac_xy x y c0 = bezotherFac cx cy z c0 := by
      dsimp only [otherFac_xy, bezotherFac, bezotherFac_k0, bezotherFac_k1, bezotherFac_k2, z, cx, cy]; ring
    have hpe : polyE_xy x y c0 = bezpE cx cy z c0 := by
      dsimp only [polyE_xy, bezpE, bezpE_k0, bezpE_k1, bezpE_k2, bezpE_k3, z, cx, cy]; ring
    rw [hof, hpe]
    calc (-8 * cx ^ 3 * cy * z ^ 4 * bezotherFac cx cy z c0) * bezpE cx cy z c0
        = (bezU0 cx cy z c0 + W * bezU1 cx cy z c0 + W ^ 2 * bezU2 cx cy z c0) * Δ +
          (bezV0 cx cy z c0 + W * bezV1 cx cy z c0 + W ^ 2 * bezV2 cx cy z c0 + W ^ 3 * bezV3 cx cy z c0) * dΔ := hid
      _ = 0 := by rw [hDelta, hdDelta]; ring
  have hfac_zero : ∀ j < 4, PowerSeries.coeff j (-8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0) = 0 := by
    intro j hj
    have hre : -8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0 = z ^ 4 * (-8 * cx ^ 3 * cy * otherFac_xy x y c0) := by ring
    rw [hre, ps_coeff_mul_range]
    apply Finset.sum_eq_zero; intro i hi
    have hi_lt : i < 4 := by have := Finset.mem_range.mp hi; omega
    have hzi : PowerSeries.coeff i (z ^ 4) = 0 := by
      simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
    rw [hzi, zero_mul]
  have hfac_4 : PowerSeries.coeff 4 (-8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0) = 8 * x ^ 3 * y := by
    have hre : -8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0 =
        z ^ 4 * (PowerSeries.C (-8 * x ^ 3 * y) * otherFac_xy x y c0) := by
      dsimp only [cx, cy]
      simp only [map_mul, map_neg, map_ofNat, map_pow]; ring
    rw [hre, ps_coeff_mul_range, Finset.sum_eq_single 4]
    · simp only [Nat.sub_self, z, PowerSeries.coeff_X_pow, ↓reduceIte, one_mul, PowerSeries.coeff_C_mul]
      have ho0 : PowerSeries.coeff 0 (otherFac_xy x y c0) = -1 := by
        simp [otherFac_xy]
      rw [ho0]; ring
    · intro i hi hne
      have hi_lt : i < 4 := by have := Finset.mem_range.mp hi; omega
      simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hfac4_ne : PowerSeries.coeff 4 (-8 * cx ^ 3 * cy * z ^ 4 * otherFac_xy x y c0) ≠ 0 := by
    rw [hfac_4]; positivity
  exact eq_zero_of_mul_eq_zero_at 4 hfac_zero hfac4_ne hBez


private lemma coeff_cubic_in_c_eq_of_le {c₁ c₂ : PowerSeries ℝ} (m : ℕ)
    (hc : ∀ j ≤ m, PowerSeries.coeff j c₁ = PowerSeries.coeff j c₂)
    (p0 p1 p2 p3 : PowerSeries ℝ) :
    PowerSeries.coeff m (p0 + p1 * c₁ + p2 * c₁ ^ 2 + p3 * c₁ ^ 3) =
      PowerSeries.coeff m (p0 + p1 * c₂ + p2 * c₂ ^ 2 + p3 * c₂ ^ 3) := by
  have hc2 := coeff_pow_eq_of_le m hc 2
  have hc3 := coeff_pow_eq_of_le m hc 3
  have h1 := coeff_mul_eq_of_le (A₁ := p1) m (fun _ _ => rfl) hc m (le_refl m)
  have h2 := coeff_mul_eq_of_le (A₁ := p2) m (fun _ _ => rfl) hc2 m (le_refl m)
  have h3 := coeff_mul_eq_of_le (A₁ := p3) m (fun _ _ => rfl) hc3 m (le_refl m)
  simp only [map_add, h1, h2, h3]

theorem polyE_xy_unique (x y : ℝ) {c₁ c₂ : PowerSeries ℝ}
    (h1 : polyE_xy x y c₁ = 0) (h2 : polyE_xy x y c₂ = 0) : c₁ = c₂ := by
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  let q0 : PowerSeries ℝ :=
    -4 * cx ^ 2 * z + 16 * cx * cy * z - 8 * cx * z + 4 * cx - 4 * z + 4
  let q1 : PowerSeries ℝ :=
    4 * cx ^ 3 * z ^ 2 - 12 * cx ^ 2 * cy * z ^ 2 - 4 * cx ^ 2 * z ^ 2 + 2 * cx ^ 2 * z
    + 36 * cx * cy * z ^ 2 - 18 * cx * cy * z - 16 * cx * z ^ 2 + 16 * cx * z - 4 * cx - 8 * z ^ 2
    + 12 * z - 6
  let q2 : PowerSeries ℝ :=
    -cx ^ 4 * z ^ 3 - 6 * cx ^ 3 * cy * z ^ 3 + 8 * cx ^ 3 * z ^ 3 - 4 * cx ^ 3 * z ^ 2
    + 27 * cx ^ 2 * cy ^ 2 * z ^ 3 - 36 * cx ^ 2 * cy * z ^ 3 + 18 * cx ^ 2 * cy * z ^ 2
    + 8 * cx ^ 2 * z ^ 3 - 8 * cx ^ 2 * z ^ 2 + 2 * cx ^ 2 * z
  let q3 : PowerSeries ℝ :=
    2 * cx ^ 4 * cy * z ^ 4 - 2 * cx ^ 4 * z ^ 4 + cx ^ 4 * z ^ 3
  have hre : ∀ c : PowerSeries ℝ, polyE_xy x y c = 0 →
      c = 1 - z * (q0 + q1 * c + q2 * c ^ 2 + q3 * c ^ 3) := by
    intro c hc
    have hsplit : polyE_xy x y c = c - 1 + z * (q0 + q1 * c + q2 * c ^ 2 + q3 * c ^ 3) := by
      dsimp only [polyE_xy, q0, q1, q2, q3, z, cx, cy]; ring
    rw [hsplit] at hc
    linear_combination hc
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [hre c₁ h1, hre c₂ h2]
    cases n with
    | zero => simp [z]
    | succ m =>
      have hc : ∀ j ≤ m, PowerSeries.coeff j c₁ = PowerSeries.coeff j c₂ :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      simp only [map_sub, z, PowerSeries.coeff_succ_X_mul]
      rw [coeff_cubic_in_c_eq_of_le m hc q0 q1 q2 q3]


noncomputable def Rcoeff (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x * y
  | n + 2 =>
      (2 + x) * Rcoeff x y (n + 1) +
      3 * ∑ i : Fin (n + 2), Rcoeff x y i.val * Rcoeff x y (n + 1 - i.val) +
      y⁻¹ * ∑ i : Fin (n + 2),
        Rcoeff x y i.val * ∑ j : Fin (n + 2 - i.val), Rcoeff x y j.val * Rcoeff x y (n + 1 - i.val - j.val)

lemma Rcoeff_succ_succ (x y : ℝ) (n : ℕ) :
    Rcoeff x y (n + 2) =
      (2 + x) * Rcoeff x y (n + 1) +
      3 * ∑ i ∈ Finset.range (n + 2), Rcoeff x y i * Rcoeff x y (n + 1 - i) +
      y⁻¹ * ∑ i ∈ Finset.range (n + 2),
        Rcoeff x y i * ∑ j ∈ Finset.range (n + 2 - i), Rcoeff x y j * Rcoeff x y (n + 1 - i - j) := by
  rw [Rcoeff]
  congr 1
  · congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => Rcoeff x y i * Rcoeff x y (n + 1 - i)) (n + 2)]
  · congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => Rcoeff x y i * ∑ j : Fin (n + 2 - i), Rcoeff x y j.val * Rcoeff x y (n + 1 - i - j.val)) (n + 2)]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => Rcoeff x y j * Rcoeff x y (n + 1 - i - j)) (n + 2 - i)]

lemma Rcoeff_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ n, 0 ≤ Rcoeff x y n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [Rcoeff]
    | 1 => simp only [Rcoeff]; positivity
    | m + 2 =>
      rw [Rcoeff_succ_succ]
      have h1 : 0 ≤ (2 + x) * Rcoeff x y (m + 1) := mul_nonneg (by linarith) (ih (m + 1) (by omega))
      have h2 : 0 ≤ 3 * ∑ i ∈ Finset.range (m + 2), Rcoeff x y i * Rcoeff x y (m + 1 - i) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i hi =>
          mul_nonneg (ih i (by have := Finset.mem_range.mp hi; omega))
            (ih (m + 1 - i) (by omega))))
      have h3 : 0 ≤ y⁻¹ * ∑ i ∈ Finset.range (m + 2),
          Rcoeff x y i * ∑ j ∈ Finset.range (m + 2 - i), Rcoeff x y j * Rcoeff x y (m + 1 - i - j) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun i hi =>
          mul_nonneg (ih i (by have := Finset.mem_range.mp hi; omega))
            (Finset.sum_nonneg (fun j hj =>
              mul_nonneg (ih j (by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega))
                (ih (m + 1 - i - j) (by omega))))))
      linarith

noncomputable def RSeries (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (Rcoeff x y)

lemma coeff_RSeries_pow3 (x y : ℝ) (k : ℕ) :
    PowerSeries.coeff k (RSeries x y ^ 3) =
      ∑ i ∈ Finset.range (k + 1),
        Rcoeff x y i * ∑ j ∈ Finset.range (k + 1 - i), Rcoeff x y j * Rcoeff x y (k - i - j) := by
  have hpow : RSeries x y ^ 3 = RSeries x y * (RSeries x y * RSeries x y) := by ring
  rw [hpow, ps_coeff_mul_range]
  apply Finset.sum_congr rfl; intro i hi
  rw [ps_coeff_mul_range]
  have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have heq : k - i + 1 = k + 1 - i := by omega
  rw [heq]
  simp only [RSeries, PowerSeries.coeff_mk]

lemma coeff_RSeries_pow3_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (RSeries x y ^ 3) := by
  rw [coeff_RSeries_pow3]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (Rcoeff_nonneg hx hy i)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (Rcoeff_nonneg hx hy j) (Rcoeff_nonneg hx hy _))))

lemma RSeries_eq {x y : ℝ} (hy : y ≠ 0) :
    let z : PowerSeries ℝ := PowerSeries.X
    let cx : PowerSeries ℝ := PowerSeries.C x
    let cy : PowerSeries ℝ := PowerSeries.C y
    let R := RSeries x y
    cy * R = z * (cx * cy ^ 2 + (2 + cx) * cy * R + 3 * cy * R ^ 2 + R ^ 3) := by
  intro z cx cy R
  ext n
  cases n with
  | zero =>
    simp [R, RSeries, Rcoeff, z]
  | succ m =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [show PowerSeries.coeff (m + 1) R = Rcoeff x y (m + 1) by simp [R, RSeries]]
    cases m with
    | zero =>
      have hR0 : PowerSeries.coeff 0 R = 0 := by simp [R, RSeries, Rcoeff]
      have hR30 : PowerSeries.coeff 0 (R ^ 3) = 0 := by
        rw [pow_succ, ps_coeff_zero_mul, hR0, mul_zero]
      simp only [map_add, ps_coeff_zero_mul, sq, PowerSeries.coeff_zero_C, cx, cy, hR0, hR30]
      have hR1 : Rcoeff x y (0 + 1) = x * y := by rw [zero_add, Rcoeff]
      rw [hR1]; ring
    | succ k =>
      have hcx_cy2 : PowerSeries.coeff (k + 1) (cx * cy ^ 2) = 0 := by
        have hC : cx * cy ^ 2 = PowerSeries.C (x * y ^ 2) := by
          dsimp only [cx, cy]; simp [map_mul, map_pow]
        rw [hC, PowerSeries.coeff_C]; simp
      have hlin : PowerSeries.coeff (k + 1) ((2 + cx) * cy * RSeries x y) = (2 + x) * y * Rcoeff x y (k + 1) := by
        have hC : (2 + cx) * cy = PowerSeries.C ((2 + x) * y) := by
          dsimp only [cx, cy]; simp [map_mul, map_add, map_ofNat]
        rw [hC, PowerSeries.coeff_C_mul]; simp [RSeries]
      have hquad : PowerSeries.coeff (k + 1) (3 * cy * RSeries x y ^ 2) =
          3 * y * ∑ i ∈ Finset.range (k + 2), Rcoeff x y i * Rcoeff x y (k + 1 - i) := by
        have hC : 3 * cy = PowerSeries.C (3 * y) := by
          dsimp only [cy]; simp [map_mul, map_ofNat]
        rw [hC, PowerSeries.coeff_C_mul, sq, ps_coeff_mul_range]
        simp [RSeries]
      simp only [R, map_add, hcx_cy2, zero_add, hlin, hquad, coeff_RSeries_pow3]
      rw [Rcoeff_succ_succ]
      field_simp [hy]

noncomputable def D_Rcoeff (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (x * y)⁻¹ *
        ((Rcoeff x y (n + 2) - (x * y)⁻¹ * PowerSeries.coeff (n + 2) (RSeries x y ^ 3)) -
          x * ∑ i ∈ Finset.range (n + 1), Rcoeff x y (i + 1) * D_Rcoeff x y (n - i))

noncomputable def D_RSeries (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (D_Rcoeff x y)

lemma D_RSeries_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let z : PowerSeries ℝ := PowerSeries.X
    let cx : PowerSeries ℝ := PowerSeries.C x
    let cy : PowerSeries ℝ := PowerSeries.C y
    let R := RSeries x y
    cx ^ 2 * cy * z * (cy + R) * D_RSeries x y = cx * cy * R - R ^ 3 := by
  intro z cx cy R
  have hmul : (cx * cy + cx * R) * D_RSeries x y =
      PowerSeries.mk (fun n => Rcoeff x y (n + 1) - (x * y)⁻¹ * PowerSeries.coeff (n + 1) (R ^ 3)) := by
    ext n
    rw [add_mul, map_add, PowerSeries.coeff_mk]
    have h1 : PowerSeries.coeff n (cx * cy * D_RSeries x y) = x * y * D_Rcoeff x y n := by
      have hC : cx * cy = PowerSeries.C (x * y) := by dsimp only [cx, cy]; simp [map_mul]
      rw [hC, PowerSeries.coeff_C_mul]; simp [D_RSeries]
    have h2 : PowerSeries.coeff n (cx * R * D_RSeries x y) =
        x * ∑ i ∈ Finset.range (n + 1), Rcoeff x y i * D_Rcoeff x y (n - i) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_mul_range]
      simp [R, RSeries, D_RSeries]
    rw [h1, h2]
    cases n with
    | zero =>
      have hR31 : PowerSeries.coeff 1 (R ^ 3) = 0 := by
        rw [coeff_RSeries_pow3, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Finset.sum_range_succ, Rcoeff]
      simp [D_Rcoeff, Rcoeff, hR31]
    | succ m =>
      rw [Finset.sum_range_succ']
      have hR0 : Rcoeff x y 0 = 0 := by rw [Rcoeff]
      simp only [hR0, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
      rw [show D_Rcoeff x y (m + 1) = (x * y)⁻¹ *
          ((Rcoeff x y (m + 2) - (x * y)⁻¹ * PowerSeries.coeff (m + 2) (RSeries x y ^ 3)) -
            x * ∑ i ∈ Finset.range (m + 1), Rcoeff x y (i + 1) * D_Rcoeff x y (m - i)) by rw [D_Rcoeff]]
      field_simp [hx, hy]
      ring
  have hshift : z * PowerSeries.mk (fun n => Rcoeff x y (n + 1) - (x * y)⁻¹ * PowerSeries.coeff (n + 1) (R ^ 3)) =
      R - PowerSeries.C ((x * y)⁻¹) * R ^ 3 := by
    ext n
    cases n with
    | zero =>
      have hR0 : PowerSeries.constantCoeff R = 0 := by simp [R, RSeries, Rcoeff]
      simp [z, hR0]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul]
      simp [R, RSeries]
  have hscale : cx * cy * (R - PowerSeries.C ((x * y)⁻¹) * R ^ 3) = cx * cy * R - R ^ 3 := by
    have hinv : cx * cy * PowerSeries.C ((x * y)⁻¹) = 1 := by
      dsimp only [cx, cy]
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ (mul_ne_zero hx hy), map_one]
    calc cx * cy * (R - PowerSeries.C ((x * y)⁻¹) * R ^ 3)
        = cx * cy * R - (cx * cy * PowerSeries.C ((x * y)⁻¹)) * R ^ 3 := by ring
      _ = cx * cy * R - R ^ 3 := by rw [hinv, one_mul]
  calc cx ^ 2 * cy * z * (cy + R) * D_RSeries x y
      = cx * cy * (z * ((cx * cy + cx * R) * D_RSeries x y)) := by ring
    _ = cx * cy * (R - PowerSeries.C ((x * y)⁻¹) * R ^ 3) := by rw [hmul, hshift]
    _ = cx * cy * R - R ^ 3 := hscale

theorem polyE_xy_D_RSeries {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    polyE_xy x y (D_RSeries x y) = 0 := by
  let z : PowerSeries ℝ := PowerSeries.X
  let cx : PowerSeries ℝ := PowerSeries.C x
  let cy : PowerSeries ℝ := PowerSeries.C y
  let R := RSeries x y
  let D_den := cx ^ 2 * cy * z * (cy + R)
  let D_num := cx * cy * R - R ^ 3
  have hDR : D_den * D_RSeries x y = D_num := D_RSeries_eq (ne_of_gt hx) (ne_of_gt hy)
  have hReq : cy * R - z * (cx * cy ^ 2 + (2 + cx) * cy * R + 3 * cy * R ^ 2 + R ^ 3) = 0 :=
    sub_eq_zero.mpr (RSeries_eq (ne_of_gt hy))
  let qR : PowerSeries ℝ :=
    2 * R ^ 6 * cy * z ^ 2 - 2 * R ^ 6 * z ^ 2 + R ^ 6 * z - 6 * R ^ 5 * cy ^ 2 * z ^ 2
    + 6 * R ^ 5 * cy * z ^ 2 - 3 * R ^ 5 * cy * z + R ^ 4 * cx ^ 2 * cy * z ^ 2
    - 2 * R ^ 4 * cx * cy ^ 2 * z ^ 2 - 9 * R ^ 4 * cy ^ 3 * z ^ 2 + 14 * R ^ 4 * cy ^ 2 * z ^ 2
    - 7 * R ^ 4 * cy ^ 2 * z - 4 * R ^ 4 * cy * z ^ 2 + 4 * R ^ 4 * cy * z - R ^ 4 * cy
    - 2 * R ^ 3 * cx ^ 2 * cy ^ 2 * z ^ 2 + 16 * R ^ 3 * cx * cy ^ 3 * z ^ 2
    - 12 * R ^ 3 * cx * cy ^ 2 * z ^ 2 + 6 * R ^ 3 * cx * cy ^ 2 * z + 6 * R ^ 3 * cy ^ 3 * z ^ 2
    - 3 * R ^ 3 * cy ^ 3 * z - 8 * R ^ 3 * cy ^ 2 * z ^ 2 + 8 * R ^ 3 * cy ^ 2 * z - 2 * R ^ 3 * cy ^ 2
    + R ^ 2 * cx ^ 3 * cy ^ 2 * z ^ 2 - 10 * R ^ 2 * cx ^ 2 * cy ^ 3 * z ^ 2
    + 4 * R ^ 2 * cx ^ 2 * cy ^ 2 * z ^ 2 - 2 * R ^ 2 * cx ^ 2 * cy ^ 2 * z
    + 21 * R ^ 2 * cx * cy ^ 4 * z ^ 2 - 16 * R ^ 2 * cx * cy ^ 3 * z ^ 2 + 8 * R ^ 2 * cx * cy ^ 3 * z
    + 4 * R ^ 2 * cx * cy ^ 2 * z ^ 2 - 4 * R ^ 2 * cx * cy ^ 2 * z + R ^ 2 * cx * cy ^ 2
    - 4 * R ^ 2 * cy ^ 3 * z ^ 2 + 4 * R ^ 2 * cy ^ 3 * z - R ^ 2 * cy ^ 3
    + 4 * R * cx ^ 3 * cy ^ 3 * z ^ 2 - 20 * R * cx ^ 2 * cy ^ 4 * z ^ 2
    + 12 * R * cx ^ 2 * cy ^ 3 * z ^ 2 - 6 * R * cx ^ 2 * cy ^ 3 * z - 4 * R * cx * cy ^ 4 * z ^ 2
    + 2 * R * cx * cy ^ 4 * z + 8 * R * cx * cy ^ 3 * z ^ 2 - 8 * R * cx * cy ^ 3 * z
    + 2 * R * cx * cy ^ 3 + 4 * cx ^ 3 * cy ^ 4 * z ^ 2 - 16 * cx ^ 2 * cy ^ 5 * z ^ 2
    + 8 * cx ^ 2 * cy ^ 4 * z ^ 2 - 4 * cx ^ 2 * cy ^ 4 * z + 4 * cx * cy ^ 4 * z ^ 2
    - 4 * cx * cy ^ 4 * z + cx * cy ^ 4
  have hhom : D_den ^ 3 * polyE_xy x y (D_RSeries x y) = 0 := by
    have hsub : D_den ^ 3 * polyE_xy x y (D_RSeries x y) =
        cx ^ 4 * z ^ 2 * (cy * R - z * (cx * cy ^ 2 + (2 + cx) * cy * R + 3 * cy * R ^ 2 + R ^ 3)) * qR := by
      have h1 : D_den ^ 3 * polyE_xy x y (D_RSeries x y) =
          (2 * cx ^ 4 * cy * z ^ 5 - 2 * cx ^ 4 * z ^ 5 + cx ^ 4 * z ^ 4) * (D_den * D_RSeries x y) ^ 3 +
          (-cx ^ 4 * z ^ 4 - 6 * cx ^ 3 * cy * z ^ 4 + 8 * cx ^ 3 * z ^ 4 - 4 * cx ^ 3 * z ^ 3 +
            27 * cx ^ 2 * cy ^ 2 * z ^ 4 - 36 * cx ^ 2 * cy * z ^ 4 + 18 * cx ^ 2 * cy * z ^ 3 +
            8 * cx ^ 2 * z ^ 4 - 8 * cx ^ 2 * z ^ 3 + 2 * cx ^ 2 * z ^ 2) * (D_den * D_RSeries x y) ^ 2 * D_den +
          (4 * cx ^ 3 * z ^ 3 - 12 * cx ^ 2 * cy * z ^ 3 - 4 * cx ^ 2 * z ^ 3 + 2 * cx ^ 2 * z ^ 2 +
            36 * cx * cy * z ^ 3 - 18 * cx * cy * z ^ 2 - 16 * cx * z ^ 3 + 16 * cx * z ^ 2 -
            4 * cx * z - 8 * z ^ 3 + 12 * z ^ 2 - 6 * z + 1) * (D_den * D_RSeries x y) * D_den ^ 2 +
          (-4 * cx ^ 2 * z ^ 2 + 16 * cx * cy * z ^ 2 - 8 * cx * z ^ 2 + 4 * cx * z - 4 * z ^ 2 + 4 * z - 1) * D_den ^ 3 := by
        dsimp only [polyE_xy, z, cx, cy]; ring
      rw [h1, hDR]
      dsimp only [D_num, D_den, qR]; ring
    rw [hsub, hReq]; ring
  have hden_zero : ∀ j < 3, PowerSeries.coeff j (D_den ^ 3) = 0 := by
    intro j hj
    have hre : D_den ^ 3 = z ^ 3 * (cx ^ 2 * cy * (cy + R)) ^ 3 := by dsimp only [D_den]; ring
    rw [hre, ps_coeff_mul_range]
    apply Finset.sum_eq_zero; intro i hi
    have hi_lt : i < 3 := by have := Finset.mem_range.mp hi; omega
    simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
  have hden_3 : PowerSeries.coeff 3 (D_den ^ 3) = (x ^ 2 * y ^ 2) ^ 3 := by
    have hre : D_den ^ 3 = z ^ 3 * (cx ^ 2 * cy * (cy + R)) ^ 3 := by dsimp only [D_den]; ring
    rw [hre, ps_coeff_mul_range, Finset.sum_eq_single 3]
    · simp only [Nat.sub_self, z, PowerSeries.coeff_X_pow, ↓reduceIte, one_mul]
      have h0 : PowerSeries.coeff 0 (cx ^ 2 * cy * (cy + R)) = x ^ 2 * y ^ 2 := by
        have hR0 : PowerSeries.coeff 0 R = 0 := by simp [R, RSeries, Rcoeff]
        simp only [ps_coeff_zero_mul, map_add, sq, PowerSeries.coeff_zero_C, hR0, add_zero, cx, cy]; ring
      rw [pow_succ, pow_succ, pow_one, ps_coeff_zero_mul, ps_coeff_zero_mul, h0]; ring
    · intro i hi hne
      have hi_lt : i < 3 := by have := Finset.mem_range.mp hi; omega
      simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hden3_ne : PowerSeries.coeff 3 (D_den ^ 3) ≠ 0 := by rw [hden_3]; positivity
  exact eq_zero_of_mul_eq_zero_at 3 hden_zero hden3_ne hhom

theorem weightedDominoSeries_eq_D_RSeries {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weightedDominoSeries x y = D_RSeries x y :=
  polyE_xy_unique x y (polyE_xy_weightedDominoSeries hx hy) (polyE_xy_D_RSeries hx hy)

theorem weightedDominoSum_le_Rcoeff_succ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    x * y * weightedDominoSum x y n ≤ Rcoeff x y (n + 1) := by
  have hser := weightedDominoSeries_eq_D_RSeries hx hy
  have hEq := D_RSeries_eq (ne_of_gt hx) (ne_of_gt hy)
  rw [← hser] at hEq
  have hc := congrArg (PowerSeries.coeff (n + 1)) hEq
  have hlhs : PowerSeries.coeff (n + 1)
      (PowerSeries.C x ^ 2 * PowerSeries.C y * PowerSeries.X *
        (PowerSeries.C y + RSeries x y) * weightedDominoSeries x y) =
      x ^ 2 * y * (y * weightedDominoSum x y n +
        ∑ i ∈ Finset.range (n + 1), Rcoeff x y i * weightedDominoSum x y (n - i)) := by
    have hre : PowerSeries.C x ^ 2 * PowerSeries.C y * PowerSeries.X *
        (PowerSeries.C y + RSeries x y) * weightedDominoSeries x y =
        PowerSeries.C (x ^ 2 * y) * (PowerSeries.X *
          (PowerSeries.C y * weightedDominoSeries x y + RSeries x y * weightedDominoSeries x y)) := by
      simp only [map_mul, map_pow]; ring
    rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add,
        PowerSeries.coeff_C_mul, ps_coeff_mul_range]
    simp [weightedDominoSeries, RSeries]
  have hrhs : PowerSeries.coeff (n + 1)
      (PowerSeries.C x * PowerSeries.C y * RSeries x y - RSeries x y ^ 3) =
      x * y * Rcoeff x y (n + 1) - PowerSeries.coeff (n + 1) (RSeries x y ^ 3) := by
    have hC : PowerSeries.C x * PowerSeries.C y = PowerSeries.C (x * y) := by simp [map_mul]
    rw [map_sub, hC, PowerSeries.coeff_C_mul]
    simp [RSeries]
  rw [hlhs, hrhs] at hc
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), Rcoeff x y i * weightedDominoSum x y (n - i) := by
    refine Finset.sum_nonneg (fun i _ => mul_nonneg (Rcoeff_nonneg hx hy i) ?_)
    unfold weightedDominoSum
    exact Finset.sum_nonneg (fun D _ => mul_nonneg (wordWeight_nonneg hx hy _) (wordWeight_nonneg hx hy _))
  have hR3_nn : 0 ≤ PowerSeries.coeff (n + 1) (RSeries x y ^ 3) := coeff_RSeries_pow3_nonneg hx hy (n + 1)
  have hxy_pos : 0 < x * y := mul_pos hx hy
  have hstep : x * y * (x * y * weightedDominoSum x y n) ≤ x * y * Rcoeff x y (n + 1) := by
    nlinarith [mul_nonneg (le_of_lt (mul_pos (sq_pos_of_pos hx) hy)) hsum_nn]
  exact le_of_mul_le_mul_left hstep hxy_pos

lemma sum_Rcoeff_inv_pow_le {x y r0 : ℝ} (hx : 0 < x) (hy : 0 < y) (hr0 : 0 < r0) :
    let M : ℝ := (x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3) / r0
    ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Rcoeff x y k * M⁻¹ ^ k ≤ r0 := by
  intro M N
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hMr0 : M * r0 = x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3 := by
    dsimp only [M]; field_simp [ne_of_gt hr0]
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Rcoeff, zero_mul]
    exact le_of_lt hr0
  | succ N ih =>
    set S := ∑ k ∈ Finset.range (N + 1), Rcoeff x y k * M⁻¹ ^ k
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun k _ => mul_nonneg (Rcoeff_nonneg hx hy k) (by positivity))
    have hsplit : ∑ k ∈ Finset.range (N + 2), Rcoeff x y k * M⁻¹ ^ k =
        M⁻¹ * (x * y +
          (2 + x) * (∑ k ∈ Finset.range N, Rcoeff x y (k + 1) * M⁻¹ ^ (k + 1)) +
          3 * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
                (Rcoeff x y i * M⁻¹ ^ i) * (Rcoeff x y (k + 1 - i) * M⁻¹ ^ (k + 1 - i))) +
          y⁻¹ * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
                  (Rcoeff x y i * M⁻¹ ^ i) *
                  ∑ j ∈ Finset.range (k + 2 - i),
                    (Rcoeff x y j * M⁻¹ ^ j) * (Rcoeff x y (k + 1 - i - j) * M⁻¹ ^ (k + 1 - i - j)))) := by
      have hR0 : Rcoeff x y 0 = 0 := by rw [Rcoeff]
      have hR1 : Rcoeff x y 1 = x * y := by rw [Rcoeff]
      rw [Finset.sum_range_succ']
      simp only [hR0, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      simp only [zero_add, hR1, pow_one]
      have hbody : ∀ k ∈ Finset.range N,
          Rcoeff x y (k + 2) * M⁻¹ ^ (k + 2) =
          M⁻¹ * ((2 + x) * (Rcoeff x y (k + 1) * M⁻¹ ^ (k + 1)) +
            3 * (∑ i ∈ Finset.range (k + 2),
                  (Rcoeff x y i * M⁻¹ ^ i) * (Rcoeff x y (k + 1 - i) * M⁻¹ ^ (k + 1 - i))) +
            y⁻¹ * (∑ i ∈ Finset.range (k + 2),
                    (Rcoeff x y i * M⁻¹ ^ i) *
                    ∑ j ∈ Finset.range (k + 2 - i),
                      (Rcoeff x y j * M⁻¹ ^ j) * (Rcoeff x y (k + 1 - i - j) * M⁻¹ ^ (k + 1 - i - j)))) := by
        intro k _
        have hpow2 : ∀ i ∈ Finset.range (k + 2),
            (Rcoeff x y i * M⁻¹ ^ i) * (Rcoeff x y (k + 1 - i) * M⁻¹ ^ (k + 1 - i)) =
            (Rcoeff x y i * Rcoeff x y (k + 1 - i)) * M⁻¹ ^ (k + 1) := by
          intro i hi
          have hle : i ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hadd : i + (k + 1 - i) = k + 1 := Nat.add_sub_of_le hle
          calc (Rcoeff x y i * M⁻¹ ^ i) * (Rcoeff x y (k + 1 - i) * M⁻¹ ^ (k + 1 - i))
              = (Rcoeff x y i * Rcoeff x y (k + 1 - i)) * (M⁻¹ ^ i * M⁻¹ ^ (k + 1 - i)) := by ring
            _ = (Rcoeff x y i * Rcoeff x y (k + 1 - i)) * M⁻¹ ^ (k + 1) := by rw [← pow_add, hadd]
        have hpow3 : ∀ i ∈ Finset.range (k + 2),
            (Rcoeff x y i * M⁻¹ ^ i) *
              ∑ j ∈ Finset.range (k + 2 - i),
                (Rcoeff x y j * M⁻¹ ^ j) * (Rcoeff x y (k + 1 - i - j) * M⁻¹ ^ (k + 1 - i - j)) =
            (Rcoeff x y i * ∑ j ∈ Finset.range (k + 2 - i), Rcoeff x y j * Rcoeff x y (k + 1 - i - j)) * M⁻¹ ^ (k + 1) := by
          intro i hi
          have hi_le : i ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hj_le : j ≤ k + 1 - i := by have := Finset.mem_range.mp hj; omega
          have hadd : i + j + (k + 1 - i - j) = k + 1 := by omega
          calc Rcoeff x y i * M⁻¹ ^ i * (Rcoeff x y j * M⁻¹ ^ j * (Rcoeff x y (k + 1 - i - j) * M⁻¹ ^ (k + 1 - i - j)))
              = (Rcoeff x y i * (Rcoeff x y j * Rcoeff x y (k + 1 - i - j))) *
                  (M⁻¹ ^ i * M⁻¹ ^ j * M⁻¹ ^ (k + 1 - i - j)) := by ring
            _ = Rcoeff x y i * (Rcoeff x y j * Rcoeff x y (k + 1 - i - j)) * M⁻¹ ^ (k + 1) := by
                rw [← pow_add, ← pow_add, hadd]
        rw [Finset.sum_congr rfl hpow2, ← Finset.sum_mul,
            Finset.sum_congr rfl hpow3, ← Finset.sum_mul]
        rw [Rcoeff_succ_succ]
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        ring
      rw [Finset.sum_congr rfl hbody, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    let a : ℕ → ℝ := fun k => Rcoeff x y k * M⁻¹ ^ k
    have ha_nn : ∀ k, 0 ≤ a k := fun k => mul_nonneg (Rcoeff_nonneg hx hy k) (by positivity)
    have hB1 : ∑ k ∈ Finset.range N, a (k + 1) ≤ S := by
      have hS_eq : S = ∑ k ∈ Finset.range N, a (k + 1) := by
        dsimp only [S, a]
        rw [Finset.sum_range_succ']
        simp [Rcoeff]
      exact le_of_eq hS_eq.symm
    have hB2 : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2), a i * a (k + 1 - i) ≤ S ^ 2 := by
      rw [sq]
      have hS2 : S * S = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a p.1 * a p.2 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum]
      rw [hS2, Finset.sum_sigma']
      let f : (Σ k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 + 1 - p.2)
      have hsub : ((Finset.range N).sigma (fun k => Finset.range (k + 2))).image f ⊆
          Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨k, i⟩, hki, rfl⟩
        rcases Finset.mem_sigma.mp hki with ⟨hk, hi⟩
        rw [Finset.mem_range] at hk hi
        dsimp only [f] at hk hi ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hinj : Set.InjOn f ((Finset.range N).sigma (fun k => Finset.range (k + 2))) := by
        rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 heq
        rcases Finset.mem_sigma.mp h1 with ⟨_, hi1⟩
        rcases Finset.mem_sigma.mp h2 with ⟨_, hi2⟩
        rw [Finset.mem_range] at hi1 hi2
        have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
        dsimp only [f] at h1' h2' hi1 hi2
        have hk : k1 = k2 := by omega
        subst hk; subst h1'; rfl
      calc ∑ p ∈ (Finset.range N).sigma (fun k => Finset.range (k + 2)), a p.2 * a (p.1 + 1 - p.2)
          = ∑ q ∈ ((Finset.range N).sigma (fun k => Finset.range (k + 2))).image f, a q.1 * a q.2 := by
              rw [Finset.sum_image hinj]
        _ ≤ ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a q.1 * a q.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => mul_nonneg (ha_nn q.1) (ha_nn q.2))
    have hB3 : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
        a i * ∑ j ∈ Finset.range (k + 2 - i), a j * a (k + 1 - i - j) ≤ S ^ 3 := by
      have hS3 : S ^ 3 = ∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1),
          a q.1.1 * a q.1.2 * a q.2 := by
        rw [Finset.sum_product, Finset.sum_product]
        have h1 : ∀ x ∈ Finset.range (N + 1),
            ∑ y ∈ Finset.range (N + 1), ∑ z ∈ Finset.range (N + 1), a x * a y * a z = a x * S * S := by
          intro x _
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [hS3]
      have hsig : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
          a i * ∑ j ∈ Finset.range (k + 2 - i), a j * a (k + 1 - i - j) =
          ∑ p ∈ ((Finset.range N).sigma (fun k => Finset.range (k + 2))).sigma (fun ki => Finset.range (ki.1 + 2 - ki.2)),
            a p.1.2 * a p.2 * a (p.1.1 + 1 - p.1.2 - p.2) := by
        symm
        rw [Finset.sum_sigma, Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hsig]
      let g : (Σ ki : (Σ _ : ℕ, ℕ), ℕ) → (ℕ × ℕ) × ℕ := fun p => ((p.1.2, p.2), p.1.1 + 1 - p.1.2 - p.2)
      let dom := ((Finset.range N).sigma (fun k => Finset.range (k + 2))).sigma (fun ki => Finset.range (ki.1 + 2 - ki.2))
      have hsub : dom.image g ⊆ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨⟨k, i⟩, j⟩, hmem, rfl⟩
        rcases Finset.mem_sigma.mp hmem with ⟨hki, hj⟩
        rcases Finset.mem_sigma.mp hki with ⟨hk, hi⟩
        rw [Finset.mem_range] at hk hi hj
        dsimp only [g] at hk hi hj ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
          Finset.mem_range.mpr (by dsimp only; omega)⟩
      have hinj : Set.InjOn g dom := by
        rintro ⟨⟨k1, i1⟩, j1⟩ h1 ⟨⟨k2, i2⟩, j2⟩ h2 heq
        rcases Finset.mem_sigma.mp h1 with ⟨hki1, hj1⟩
        rcases Finset.mem_sigma.mp hki1 with ⟨_, hi1⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hki2, hj2⟩
        rcases Finset.mem_sigma.mp hki2 with ⟨_, hi2⟩
        rw [Finset.mem_range] at hi1 hj1 hi2 hj2
        dsimp only [g] at hi1 hj1 hi2 hj2
        have e1 : i1 = i2 := congrArg (fun q => q.1.1) heq
        have e2 : j1 = j2 := congrArg (fun q => q.1.2) heq
        have e3 : k1 + 1 - i1 - j1 = k2 + 1 - i2 - j2 := congrArg Prod.snd heq
        have ek : k1 = k2 := by omega
        subst ek; subst e1; subst e2; rfl
      calc ∑ p ∈ dom, a p.1.2 * a p.2 * a (p.1.1 + 1 - p.1.2 - p.2)
          = ∑ q ∈ dom.image g, a q.1.1 * a q.1.2 * a q.2 := by rw [Finset.sum_image hinj]
        _ ≤ ∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1),
              a q.1.1 * a q.1.2 * a q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => mul_nonneg (mul_nonneg (ha_nn _) (ha_nn _)) (ha_nn _))
    rw [hsplit]
    have hS2_le : S ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ hS_nn ih 2
    have hS3_le : S ^ 3 ≤ r0 ^ 3 := pow_le_pow_left₀ hS_nn ih 3
    have hnum_le : x * y +
        (2 + x) * (∑ k ∈ Finset.range N, a (k + 1)) +
        3 * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2), a i * a (k + 1 - i)) +
        y⁻¹ * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
                a i * ∑ j ∈ Finset.range (k + 2 - i), a j * a (k + 1 - i - j)) ≤
        x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3 := by
      have h1 : (2 + x) * (∑ k ∈ Finset.range N, a (k + 1)) ≤ (2 + x) * r0 :=
        mul_le_mul_of_nonneg_left (le_trans hB1 ih) (by linarith)
      have h2 : 3 * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2), a i * a (k + 1 - i)) ≤ 3 * r0 ^ 2 :=
        mul_le_mul_of_nonneg_left (le_trans hB2 hS2_le) (by norm_num)
      have h3 : y⁻¹ * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 2),
          a i * ∑ j ∈ Finset.range (k + 2 - i), a j * a (k + 1 - i - j)) ≤ y⁻¹ * r0 ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans hB3 hS3_le) (by positivity)
      linarith
    calc M⁻¹ * _ ≤ M⁻¹ * (x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = M⁻¹ * (M * r0) := by rw [← hMr0]
      _ = r0 := by field_simp [ne_of_gt hM_pos]

theorem weightedDominoSum_le_M_pow {x y r0 : ℝ} (hx : 0 < x) (hy : 0 < y) (hr0 : 0 < r0) :
    let M : ℝ := (x * y + (2 + x) * r0 + 3 * r0 ^ 2 + y⁻¹ * r0 ^ 3) / r0
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ n : ℕ, weightedDominoSum x y n ≤ C_D * M ^ n := by
  intro M
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨r0 * M / (x * y), by positivity, fun n => ?_⟩
  have hR_le : Rcoeff x y (n + 1) * M⁻¹ ^ (n + 1) ≤ r0 := by
    have hsum := sum_Rcoeff_inv_pow_le hx hy hr0 (n + 1)
    have hsingle : Rcoeff x y (n + 1) * M⁻¹ ^ (n + 1) ≤
        ∑ k ∈ Finset.range (n + 2), Rcoeff x y k * M⁻¹ ^ k :=
      Finset.single_le_sum (fun k _ => mul_nonneg (Rcoeff_nonneg hx hy k) (by positivity))
        (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
    exact le_trans hsingle hsum
  have hR_pow : Rcoeff x y (n + 1) ≤ r0 * M ^ (n + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hR_le (pow_nonneg (le_of_lt hM_pos) (n + 1))
    have hinv : M⁻¹ ^ (n + 1) * M ^ (n + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hM_pos), one_pow]
    calc Rcoeff x y (n + 1) = Rcoeff x y (n + 1) * (M⁻¹ ^ (n + 1) * M ^ (n + 1)) := by rw [hinv, mul_one]
      _ = (Rcoeff x y (n + 1) * M⁻¹ ^ (n + 1)) * M ^ (n + 1) := by ring
      _ ≤ r0 * M ^ (n + 1) := h1
  have hD := weightedDominoSum_le_Rcoeff_succ hx hy n
  have hxy_pos : 0 < x * y := mul_pos hx hy
  have hmul : x * y * weightedDominoSum x y n ≤ x * y * (r0 * M / (x * y) * M ^ n) := by
    have hrhs : x * y * (r0 * M / (x * y) * M ^ n) = r0 * M ^ (n + 1) := by
      rw [pow_succ]; field_simp [ne_of_gt hxy_pos]
    rw [hrhs]
    exact le_trans hD hR_pow
  exact le_of_mul_le_mul_left hmul hxy_pos

end Av1324C30aUB

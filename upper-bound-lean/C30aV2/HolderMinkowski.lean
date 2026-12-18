module

public import C30aV2.Defs
public import C30aV2.AscentInjective
public import C30aV2.GreedyDoubleInterleave
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Av1324C30aUB

noncomputable section


def wordWeight (x y : ℝ) (w : List Bool) : ℝ :=
  x ^ wordOnes w * y ^ wordRuns w

lemma wordWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : List Bool) :
    0 < wordWeight x y w := by
  unfold wordWeight; positivity

lemma wordWeight_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : List Bool) :
    0 ≤ wordWeight x y w :=
  le_of_lt (wordWeight_pos hx hy w)

def stepInvWeight7 (x y : ℝ) (b0 b1 : Bool) : ℝ :=
  if b0 then (if b1 then x⁻¹ ^ 7 else (x * y)⁻¹ ^ 7) else 1

lemma wordWeight_cons_eq {x y : ℝ} (b : Bool) (bs : List Bool) :
    wordWeight x y (b :: bs) =
      (if b then (if bs.headD false then x else x * y) else 1) * wordWeight x y bs := by
  unfold wordWeight
  rw [wordOnes_cons, wordRuns_cons]
  cases b with
  | false => simp
  | true =>
    cases h : bs.headD false with
    | false =>
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
      rw [pow_add, pow_add, pow_one, pow_one]; ring
    | true =>
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [pow_add, pow_one]; ring

lemma inv_wordWeight_pow7_cons {x y : ℝ} (_hx : 0 < x) (_hy : 0 < y) (b : Bool) (bs : List Bool) :
    (wordWeight x y (b :: bs))⁻¹ ^ 7 =
      stepInvWeight7 x y b (bs.headD false) * (wordWeight x y bs)⁻¹ ^ 7 := by
  rw [wordWeight_cons_eq, mul_inv, mul_pow]
  congr 1
  unfold stepInvWeight7
  cases b <;> cases bs.headD false <;> simp

lemma stepInvWeight7_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y ≤ 1) (b0 b1 : Bool) :
    stepInvWeight7 x y b0 b1 ≤ if b0 then (x * y)⁻¹ ^ 7 else 1 := by
  unfold stepInvWeight7
  cases b0 with
  | false => simp
  | true =>
    cases b1 with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hxy : x * y ≤ x := mul_le_of_le_one_right (le_of_lt hx) hy1
      have hinv : x⁻¹ ≤ (x * y)⁻¹ := inv_anti₀ (mul_pos hx hy) hxy
      exact pow_le_pow_left₀ (by positivity) hinv 7

noncomputable def weightedDominoSum (x y : ℝ) (n : ℕ) : ℝ :=
  ∑ D : Domino n,
    wordWeight x y (ascBot (domBluePerm D).1.symm) *
    wordWeight x y (ascTop (domRedPerm D).1.symm)

def pairTerm8 (x y : ℝ) (c : Bool) (u v : List Bool) : ℝ :=
  (wordWeight x y u * wordWeight x y v)⁻¹ ^ 7 * (s0 c u v : ℝ) ^ 8

lemma pairTerm8_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : Bool) (u v : List Bool) :
    0 ≤ pairTerm8 x y c u v := by
  unfold pairTerm8
  have hw := mul_pos (wordWeight_pos hx hy u) (wordWeight_pos hx hy v)
  positivity

def shuffleMoment8 (x y : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
    pairTerm8 x y false (List.ofFn u) (List.ofFn v)


private lemma cs_sum_mul_sq_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      2 * ((∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have h1 : ∀ i j : ι, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * ((u i * v i) * (u j * v j)) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hswap : (∑ i ∈ s, (∑ j ∈ s, u j ^ 2) * v i ^ 2) =
        (∑ j ∈ s, u j ^ 2) * (∑ i ∈ s, v i ^ 2) := by rw [← Finset.mul_sum]
    rw [hswap]; ring
  linarith

lemma sum_sqrt_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, Real.sqrt (f i * g i)) ^ 2 ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  have hrew : ∑ i ∈ s, Real.sqrt (f i * g i) = ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) := by
    apply Finset.sum_congr rfl; intro i hi
    exact Real.sqrt_mul (hf i hi) (g i)
  rw [hrew]
  have hcs := cs_sum_mul_sq_le s (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  have hsf : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl; intro i hi; exact Real.sq_sqrt (hf i hi)
  have hsg : ∑ i ∈ s, Real.sqrt (g i) ^ 2 = ∑ i ∈ s, g i := by
    apply Finset.sum_congr rfl; intro i hi; exact Real.sq_sqrt (hg i hi)
  rwa [hsf, hsg] at hcs

theorem holder_15_7_7_1 {ι : Type*} (s : Finset ι) (X A B C : ι → ℝ)
    (hX : ∀ i ∈ s, 0 ≤ X i) (hA : ∀ i ∈ s, 0 ≤ A i)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hpt : ∀ i ∈ s, X i ^ 15 ≤ A i ^ 7 * B i ^ 7 * C i) :
    (∑ i ∈ s, X i) ^ 15 ≤ (∑ i ∈ s, A i) ^ 7 * (∑ i ∈ s, B i) ^ 7 * (∑ i ∈ s, C i) := by
  have hSX_nn : 0 ≤ ∑ i ∈ s, X i := Finset.sum_nonneg hX
  have hSA_nn : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg hA
  have hSB_nn : 0 ≤ ∑ i ∈ s, B i := Finset.sum_nonneg hB
  have hSC_nn : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg hC
  rcases eq_or_lt_of_le hSX_nn with hzero | hSX_pos
  · rw [← hzero, zero_pow (by norm_num)]
    exact mul_nonneg (mul_nonneg (pow_nonneg hSA_nn 7) (pow_nonneg hSB_nn 7)) hSC_nn
  let L : ι → ℝ := fun i => Real.sqrt (A i * B i)
  let P : ι → ℝ := fun i => Real.sqrt (C i * X i)
  let RR : ι → ℝ := fun i => Real.sqrt (L i * P i)
  let R : ι → ℝ := fun i => Real.sqrt (L i * RR i)
  let M : ι → ℝ := fun i => Real.sqrt (L i * R i)
  have hL_nn : ∀ i ∈ s, 0 ≤ L i := fun i _ => Real.sqrt_nonneg _
  have hP_nn : ∀ i ∈ s, 0 ≤ P i := fun i _ => Real.sqrt_nonneg _
  have hRR_nn : ∀ i ∈ s, 0 ≤ RR i := fun i _ => Real.sqrt_nonneg _
  have hR_nn : ∀ i ∈ s, 0 ≤ R i := fun i _ => Real.sqrt_nonneg _
  have hM_nn : ∀ i ∈ s, 0 ≤ M i := fun i _ => Real.sqrt_nonneg _
  have hXM : ∀ i ∈ s, X i ≤ M i := by
    intro i hi
    have h1 : L i ^ 2 = A i * B i := Real.sq_sqrt (mul_nonneg (hA i hi) (hB i hi))
    have h2 : P i ^ 2 = C i * X i := Real.sq_sqrt (mul_nonneg (hC i hi) (hX i hi))
    have h3 : RR i ^ 2 = L i * P i := Real.sq_sqrt (mul_nonneg (hL_nn i hi) (hP_nn i hi))
    have h4 : R i ^ 2 = L i * RR i := Real.sq_sqrt (mul_nonneg (hL_nn i hi) (hRR_nn i hi))
    have h5 : M i ^ 2 = L i * R i := Real.sq_sqrt (mul_nonneg (hL_nn i hi) (hR_nn i hi))
    have hM16 : M i ^ 16 = A i ^ 7 * B i ^ 7 * C i * X i := by
      calc M i ^ 16
          = (M i ^ 2) ^ 8 := by ring
        _ = (L i * R i) ^ 8 := by rw [h5]
        _ = (L i ^ 2) ^ 4 * (R i ^ 2) ^ 4 := by ring
        _ = (A i * B i) ^ 4 * (L i * RR i) ^ 4 := by rw [h1, h4]
        _ = (A i * B i) ^ 4 * (L i ^ 2) ^ 2 * (RR i ^ 2) ^ 2 := by ring
        _ = (A i * B i) ^ 4 * (A i * B i) ^ 2 * (L i * P i) ^ 2 := by rw [h1, h3]
        _ = (A i * B i) ^ 6 * (L i ^ 2) * (P i ^ 2) := by ring
        _ = (A i * B i) ^ 6 * (A i * B i) * (C i * X i) := by rw [h1, h2]
        _ = A i ^ 7 * B i ^ 7 * C i * X i := by ring
    have hX16 : X i ^ 16 ≤ M i ^ 16 := by
      rw [hM16]
      calc X i ^ 16 = X i ^ 15 * X i := by ring
        _ ≤ (A i ^ 7 * B i ^ 7 * C i) * X i := mul_le_mul_of_nonneg_right (hpt i hi) (hX i hi)
    exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (hM_nn i hi) hX16
  have hSL : (∑ i ∈ s, L i) ^ 2 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, B i) :=
    sum_sqrt_mul_sq_le s A B hA hB
  have hSP : (∑ i ∈ s, P i) ^ 2 ≤ (∑ i ∈ s, C i) * (∑ i ∈ s, X i) :=
    sum_sqrt_mul_sq_le s C X hC hX
  have hSRR : (∑ i ∈ s, RR i) ^ 2 ≤ (∑ i ∈ s, L i) * (∑ i ∈ s, P i) :=
    sum_sqrt_mul_sq_le s L P hL_nn hP_nn
  have hSR : (∑ i ∈ s, R i) ^ 2 ≤ (∑ i ∈ s, L i) * (∑ i ∈ s, RR i) :=
    sum_sqrt_mul_sq_le s L RR hL_nn hRR_nn
  have hSM : (∑ i ∈ s, M i) ^ 2 ≤ (∑ i ∈ s, L i) * (∑ i ∈ s, R i) :=
    sum_sqrt_mul_sq_le s L R hL_nn hR_nn
  have hSL_nn : 0 ≤ ∑ i ∈ s, L i := Finset.sum_nonneg hL_nn
  have hSP_nn : 0 ≤ ∑ i ∈ s, P i := Finset.sum_nonneg hP_nn
  have hSRR_nn : 0 ≤ ∑ i ∈ s, RR i := Finset.sum_nonneg hRR_nn
  have hSR_nn : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg hR_nn
  have hSM_nn : 0 ≤ ∑ i ∈ s, M i := Finset.sum_nonneg hM_nn
  have hSRR4 : (∑ i ∈ s, RR i) ^ 4 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, B i) * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by
    calc (∑ i ∈ s, RR i) ^ 4
        = ((∑ i ∈ s, RR i) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ s, L i) * (∑ i ∈ s, P i)) ^ 2 := pow_le_pow_left₀ (by positivity) hSRR 2
      _ = (∑ i ∈ s, L i) ^ 2 * (∑ i ∈ s, P i) ^ 2 := by ring
      _ ≤ ((∑ i ∈ s, A i) * (∑ i ∈ s, B i)) * ((∑ i ∈ s, C i) * (∑ i ∈ s, X i)) :=
          mul_le_mul hSL hSP (by positivity) (by positivity)
      _ = (∑ i ∈ s, A i) * (∑ i ∈ s, B i) * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by ring
  have hSR8 : (∑ i ∈ s, R i) ^ 8 ≤ (∑ i ∈ s, A i) ^ 3 * (∑ i ∈ s, B i) ^ 3 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by
    calc (∑ i ∈ s, R i) ^ 8
        = ((∑ i ∈ s, R i) ^ 2) ^ 4 := by ring
      _ ≤ ((∑ i ∈ s, L i) * (∑ i ∈ s, RR i)) ^ 4 := pow_le_pow_left₀ (by positivity) hSR 4
      _ = ((∑ i ∈ s, L i) ^ 2) ^ 2 * (∑ i ∈ s, RR i) ^ 4 := by ring
      _ ≤ ((∑ i ∈ s, A i) * (∑ i ∈ s, B i)) ^ 2 *
            ((∑ i ∈ s, A i) * (∑ i ∈ s, B i) * (∑ i ∈ s, C i) * (∑ i ∈ s, X i)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hSL 2) hSRR4 (by positivity) (by positivity)
      _ = (∑ i ∈ s, A i) ^ 3 * (∑ i ∈ s, B i) ^ 3 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by ring
  have hSX16 : (∑ i ∈ s, X i) ^ 16 ≤
      (∑ i ∈ s, A i) ^ 7 * (∑ i ∈ s, B i) ^ 7 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by
    calc (∑ i ∈ s, X i) ^ 16
        ≤ (∑ i ∈ s, M i) ^ 16 := pow_le_pow_left₀ hSX_nn (Finset.sum_le_sum hXM) 16
      _ = ((∑ i ∈ s, M i) ^ 2) ^ 8 := by ring
      _ ≤ ((∑ i ∈ s, L i) * (∑ i ∈ s, R i)) ^ 8 := pow_le_pow_left₀ (by positivity) hSM 8
      _ = ((∑ i ∈ s, L i) ^ 2) ^ 4 * (∑ i ∈ s, R i) ^ 8 := by ring
      _ ≤ ((∑ i ∈ s, A i) * (∑ i ∈ s, B i)) ^ 4 *
            ((∑ i ∈ s, A i) ^ 3 * (∑ i ∈ s, B i) ^ 3 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hSL 4) hSR8 (by positivity) (by positivity)
      _ = (∑ i ∈ s, A i) ^ 7 * (∑ i ∈ s, B i) ^ 7 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := by ring
  have h15 : (∑ i ∈ s, X i) ^ 15 * (∑ i ∈ s, X i) ≤
      ((∑ i ∈ s, A i) ^ 7 * (∑ i ∈ s, B i) ^ 7 * (∑ i ∈ s, C i)) * (∑ i ∈ s, X i) := by
    calc (∑ i ∈ s, X i) ^ 15 * (∑ i ∈ s, X i) = (∑ i ∈ s, X i) ^ 16 := by ring
      _ ≤ (∑ i ∈ s, A i) ^ 7 * (∑ i ∈ s, B i) ^ 7 * (∑ i ∈ s, C i) * (∑ i ∈ s, X i) := hSX16
  exact le_of_mul_le_mul_right h15 hSX_pos

theorem av1324_pow15_le_domino14_T8_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    (Fintype.card (Av1324 n) : ℝ) ^ 15 ≤
      weightedDominoSum x y n ^ 14 * shuffleMoment8 x y n ^ 2 := by
  let Idx := Σ (m : Fin (n + 1)), Av213 (n - m.val) × Av132 m.val
  let X : Idx → ℝ := fun p =>
    (F_dom p.1 p.2.1 p.2.2 : ℝ) * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ)
  let W_cur : Idx → ℝ := fun p =>
    wordWeight x y (ascBot p.2.1.1) * wordWeight x y (ascTop p.2.2.1)
  let W_inv : Idx → ℝ := fun p =>
    wordWeight x y (ascBot p.2.1.1.symm) * wordWeight x y (ascTop p.2.2.1.symm)
  let A : Idx → ℝ := fun p => W_inv p * (F_dom p.1 p.2.1 p.2.2 : ℝ)
  let B : Idx → ℝ := fun p => W_cur p * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ)
  let C : Idx → ℝ := fun p =>
    (W_cur p)⁻¹ ^ 7 * (F_dom p.1 p.2.1 p.2.2 : ℝ) ^ 8 *
    ((W_inv p)⁻¹ ^ 7 * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ) ^ 8)
  have hW_cur_pos : ∀ p : Idx, 0 < W_cur p := fun p =>
    mul_pos (wordWeight_pos hx hy _) (wordWeight_pos hx hy _)
  have hW_inv_pos : ∀ p : Idx, 0 < W_inv p := fun p =>
    mul_pos (wordWeight_pos hx hy _) (wordWeight_pos hx hy _)
  have hS_le : (Fintype.card (Av1324 n) : ℝ) ≤ ∑ p : Idx, X p := by
    have hnat := card_av1324_le_sum_F_mul_F_inv n
    have hreal : (Fintype.card (Av1324 n) : ℝ) ≤
        ∑ m : Fin (n + 1), ∑ σ : Av213 (n - m.val), ∑ τ : Av132 m.val,
          (F_dom m σ τ : ℝ) * (F_dom m (av213Inv σ) (av132Inv τ) : ℝ) := by
      exact_mod_cast hnat
    refine le_trans hreal (le_of_eq ?_)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro m _
    rw [Fintype.sum_prod_type]
  have hpt : ∀ p ∈ (Finset.univ : Finset Idx), X p ^ 15 ≤ A p ^ 7 * B p ^ 7 * C p := by
    intro p _
    have h1 : W_cur p ≠ 0 := ne_of_gt (hW_cur_pos p)
    have h2 : W_inv p ≠ 0 := ne_of_gt (hW_inv_pos p)
    apply le_of_eq
    dsimp only [X, A, B, C]
    have hc1 : (W_cur p) ^ 7 * (W_cur p)⁻¹ ^ 7 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h1, one_pow]
    have hc2 : (W_inv p) ^ 7 * (W_inv p)⁻¹ ^ 7 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h2, one_pow]
    calc ((F_dom p.1 p.2.1 p.2.2 : ℝ) * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ)) ^ 15
        = 1 * 1 * ((F_dom p.1 p.2.1 p.2.2 : ℝ) ^ 15 * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ) ^ 15) := by ring
      _ = ((W_cur p) ^ 7 * (W_cur p)⁻¹ ^ 7) * ((W_inv p) ^ 7 * (W_inv p)⁻¹ ^ 7) *
            ((F_dom p.1 p.2.1 p.2.2 : ℝ) ^ 15 * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ) ^ 15) := by
            rw [hc1, hc2]
      _ = (W_inv p * (F_dom p.1 p.2.1 p.2.2 : ℝ)) ^ 7 *
            (W_cur p * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ)) ^ 7 *
            ((W_cur p)⁻¹ ^ 7 * (F_dom p.1 p.2.1 p.2.2 : ℝ) ^ 8 *
             ((W_inv p)⁻¹ ^ 7 * (F_dom p.1 (av213Inv p.2.1) (av132Inv p.2.2) : ℝ) ^ 8)) := by ring
  have hSumA : ∑ p : Idx, A p = weightedDominoSum x y n := by
    unfold weightedDominoSum
    have hD : ∑ D : Domino n,
          wordWeight x y (ascBot (domBluePerm D).1.symm) *
          wordWeight x y (ascTop (domRedPerm D).1.symm) =
        ∑ m : Fin (n + 1), ∑ σ : Av213 (n - m.val), ∑ τ : Av132 m.val,
          (F_dom m σ τ : ℝ) * (wordWeight x y (ascBot σ.1.symm) * wordWeight x y (ascTop τ.1.symm)) := by
      let e : (Σ m : Fin (n + 1), DominoWithCut n m) ≃ Domino n :=
        { toFun := fun q => q.2.1
          invFun := fun D => ⟨D.1.2, ⟨D, rfl⟩⟩
          left_inv := fun ⟨m, ⟨D, h⟩⟩ => by subst h; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv e (fun q =>
        wordWeight x y (ascBot (domBluePerm' q.2).1.symm) *
        wordWeight x y (ascTop (domRedPerm' q.2).1.symm)) _]
      · rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl; intro m _
        rw [← Finset.sum_fiberwise Finset.univ (fun D : DominoWithCut n m => (domBluePerm' D, domRedPerm' D))]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro τ _
        have hfilt : Finset.univ.filter (fun D : DominoWithCut n m => (domBluePerm' D, domRedPerm' D) = (σ, τ)) =
            dominoFiber m σ τ := by ext D; simp [dominoFiber, Prod.mk.injEq]
        rw [hfilt]
        have hconst : ∀ D ∈ dominoFiber m σ τ,
            wordWeight x y (ascBot (domBluePerm' D).1.symm) *
            wordWeight x y (ascTop (domRedPerm' D).1.symm) =
            wordWeight x y (ascBot σ.1.symm) * wordWeight x y (ascTop τ.1.symm) := by
          intro D hD; rcases (Finset.mem_filter.mp hD).2 with ⟨hB, hR⟩; rw [hB, hR]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
      · rintro ⟨m, ⟨D, rfl⟩⟩; rfl
    rw [hD, Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro m _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    dsimp only [A, W_inv]; ring
  have hSumB : ∑ p : Idx, B p = weightedDominoSum x y n := by
    rw [← hSumA]
    let eInv : Idx ≃ Idx :=
      { toFun := fun ⟨m, (σ, τ)⟩ => ⟨m, (av213Inv σ, av132Inv τ)⟩
        invFun := fun ⟨m, (σ, τ)⟩ => ⟨m, (av213Inv σ, av132Inv τ)⟩
        left_inv := fun ⟨m, (σ, τ)⟩ => by
          apply Sigma.ext rfl; apply heq_of_eq; apply Prod.ext <;> apply Subtype.ext <;> simp [av213Inv, av132Inv]
        right_inv := fun ⟨m, (σ, τ)⟩ => by
          apply Sigma.ext rfl; apply heq_of_eq; apply Prod.ext <;> apply Subtype.ext <;> simp [av213Inv, av132Inv] }
    exact Fintype.sum_equiv eInv B A (fun ⟨m, (σ, τ)⟩ => by
      have hσ : (av213Inv σ).1.symm = σ.1 := Equiv.symm_symm σ.1
      have hτ : (av132Inv τ).1.symm = τ.1 := Equiv.symm_symm τ.1
      change wordWeight x y (ascBot σ.1) * wordWeight x y (ascTop τ.1) *
          (F_dom m (av213Inv σ) (av132Inv τ) : ℝ) =
        wordWeight x y (ascBot (av213Inv σ).1.symm) * wordWeight x y (ascTop (av132Inv τ).1.symm) *
          (F_dom m (av213Inv σ) (av132Inv τ) : ℝ)
      rw [hσ, hτ])
  have hSumC : ∑ p : Idx, C p ≤ shuffleMoment8 x y n ^ 2 := by
    let WP := Σ (m : Fin (n + 1)), (Fin (n - m.val) → Bool) × (Fin m.val → Bool)
    let termWP : WP → ℝ := fun w => pairTerm8 x y false (List.ofFn w.2.1) (List.ofFn w.2.2)
    have hT_eq : shuffleMoment8 x y n = ∑ w : WP, termWP w := by
      unfold shuffleMoment8
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro m _
      rw [Fintype.sum_prod_type]
    let toWP : Idx → WP := fun ⟨m, (σ, τ)⟩ =>
      ⟨m, (fun i => (ascBot σ.1).getD i.val false, fun j => (ascTop τ.1).getD j.val false)⟩
    let toWPPair : Idx → WP × WP := fun p =>
      (toWP p, toWP ⟨p.1, (av213Inv p.2.1, av132Inv p.2.2)⟩)
    have hof_ascBot : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)),
        List.ofFn (fun i : Fin k => (ascBot σ).getD i.val false) = ascBot σ := by
      intro k σ
      apply List.ext_getElem
      · simp [ascBot_length]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        simp [List.getD_eq_getElem?_getD, hi2]
    have hof_ascTop : ∀ {m : ℕ} (τ : Equiv.Perm (Fin m)),
        List.ofFn (fun j : Fin m => (ascTop τ).getD j.val false) = ascTop τ := by
      intro m τ
      apply List.ext_getElem
      · simp [ascTop_length]
      · intro j hj1 hj2
        rw [List.getElem_ofFn]
        simp [List.getD_eq_getElem?_getD, hj2]
    have hinj : Function.Injective toWPPair := by
      intro p₁ p₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hm : p₁.1 = p₂.1 := by simpa [toWPPair, toWP] using congrArg Sigma.fst h1
      rcases p₁ with ⟨m₁, ⟨σ₁, τ₁⟩⟩
      rcases p₂ with ⟨m₂, ⟨σ₂, τ₂⟩⟩
      dsimp only at hm; subst hm
      have hf1 := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hf2 := eq_of_heq (Sigma.ext_iff.mp h2).2
      have hu1 : ascBot σ₁.1 = ascBot σ₂.1 := by
        rw [← hof_ascBot σ₁.1, ← hof_ascBot σ₂.1]; exact congrArg (fun q => List.ofFn q.1) hf1
      have hv1 : ascTop τ₁.1 = ascTop τ₂.1 := by
        rw [← hof_ascTop τ₁.1, ← hof_ascTop τ₂.1]; exact congrArg (fun q => List.ofFn q.2) hf1
      have hu2 : ascBot σ₁.1.symm = ascBot σ₂.1.symm := by
        rw [← hof_ascBot σ₁.1.symm, ← hof_ascBot σ₂.1.symm]; exact congrArg (fun q => List.ofFn q.1) hf2
      have hv2 : ascTop τ₁.1.symm = ascTop τ₂.1.symm := by
        rw [← hof_ascTop τ₁.1.symm, ← hof_ascTop τ₂.1.symm]; exact congrArg (fun q => List.ofFn q.2) hf2
      have hσ : σ₁ = σ₂ := ascBot_pair_injective_av213 _ (Prod.ext hu1 hu2)
      have hτ : τ₁ = τ₂ := ascTop_pair_injective_av132 _ (Prod.ext hv1 hv2)
      subst hσ; subst hτ; rfl
    have hC_le : ∀ p : Idx, C p ≤ termWP (toWPPair p).1 * termWP (toWPPair p).2 := by
      intro ⟨m, (σ, τ)⟩
      dsimp only [C, termWP, toWPPair, toWP, pairTerm8, W_cur, W_inv, av213Inv, av132Inv]
      rw [hof_ascBot σ.1, hof_ascTop τ.1, hof_ascBot σ.1.symm, hof_ascTop τ.1.symm]
      have hF1 : (F_dom m σ τ : ℝ) ≤ (s0 false (ascBot σ.1) (ascTop τ.1) : ℝ) := by
        exact_mod_cast F_dom_le_s0 m σ τ
      have hF2 : (F_dom m (av213Inv σ) (av132Inv τ) : ℝ) ≤
          (s0 false (ascBot σ.1.symm) (ascTop τ.1.symm) : ℝ) := by
        exact_mod_cast F_dom_le_s0 m (av213Inv σ) (av132Inv τ)
      have hp1 : (wordWeight x y (ascBot σ.1) * wordWeight x y (ascTop τ.1))⁻¹ ^ 7 *
            (F_dom m σ τ : ℝ) ^ 8 ≤
          (wordWeight x y (ascBot σ.1) * wordWeight x y (ascTop τ.1))⁻¹ ^ 7 *
            (s0 false (ascBot σ.1) (ascTop τ.1) : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF1 8)
          (by have := mul_pos (wordWeight_pos hx hy (ascBot σ.1)) (wordWeight_pos hx hy (ascTop τ.1)); positivity)
      have hp2 : (wordWeight x y (ascBot σ.1.symm) * wordWeight x y (ascTop τ.1.symm))⁻¹ ^ 7 *
            (F_dom m (av213Inv σ) (av132Inv τ) : ℝ) ^ 8 ≤
          (wordWeight x y (ascBot σ.1.symm) * wordWeight x y (ascTop τ.1.symm))⁻¹ ^ 7 *
            (s0 false (ascBot σ.1.symm) (ascTop τ.1.symm) : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF2 8)
          (by have := mul_pos (wordWeight_pos hx hy (ascBot σ.1.symm)) (wordWeight_pos hx hy (ascTop τ.1.symm)); positivity)
      exact mul_le_mul hp1 hp2
        (by have := mul_pos (wordWeight_pos hx hy (ascBot σ.1.symm)) (wordWeight_pos hx hy (ascTop τ.1.symm)); positivity)
        (by have := mul_pos (wordWeight_pos hx hy (ascBot σ.1)) (wordWeight_pos hx hy (ascTop τ.1)); positivity)
    calc ∑ p : Idx, C p
        ≤ ∑ p : Idx, termWP (toWPPair p).1 * termWP (toWPPair p).2 :=
          Finset.sum_le_sum (fun p _ => hC_le p)
      _ = ∑ q ∈ Finset.univ.image toWPPair, termWP q.1 * termWP q.2 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      _ ≤ ∑ q : WP × WP, termWP q.1 * termWP q.2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun q => mul_nonneg
            (pairTerm8_nonneg hx hy _ _ _) (pairTerm8_nonneg hx hy _ _ _))
      _ = (∑ w : WP, termWP w) * (∑ w : WP, termWP w) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
      _ = shuffleMoment8 x y n ^ 2 := by rw [hT_eq, sq]
  have hHold := holder_15_7_7_1 Finset.univ X A B C
    (fun p _ => by dsimp only [X]; positivity)
    (fun p _ => by dsimp only [A]; exact mul_nonneg (le_of_lt (hW_inv_pos p)) (by positivity))
    (fun p _ => by dsimp only [B]; exact mul_nonneg (le_of_lt (hW_cur_pos p)) (by positivity))
    (fun p _ => by
      dsimp only [C]
      have := hW_cur_pos p; have := hW_inv_pos p; positivity)
    hpt
  rw [hSumA, hSumB] at hHold
  calc (Fintype.card (Av1324 n) : ℝ) ^ 15
      ≤ (∑ p : Idx, X p) ^ 15 := pow_le_pow_left₀ (by positivity) hS_le 15
    _ ≤ weightedDominoSum x y n ^ 7 * weightedDominoSum x y n ^ 7 * ∑ p : Idx, C p := hHold
    _ = weightedDominoSum x y n ^ 14 * ∑ p : Idx, C p := by ring
    _ ≤ weightedDominoSum x y n ^ 14 * shuffleMoment8 x y n ^ 2 := by
        apply mul_le_mul_of_nonneg_left hSumC
        have hDnn : 0 ≤ weightedDominoSum x y n :=
          Finset.sum_nonneg (fun D _ => mul_nonneg (wordWeight_nonneg hx hy _) (wordWeight_nonneg hx hy _))
        positivity


theorem minkowski_8_two {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSA : ∑ i ∈ s, f i ^ 8 ≤ A ^ 8) (hSB : ∑ i ∈ s, g i ^ 8 ≤ B ^ 8) :
    ∑ i ∈ s, (f i + g i) ^ 8 ≤ (A + B) ^ 8 := by
  have hCS : ∀ (u v : ι → ℝ) (U V : ℝ),
      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, 0 ≤ v i) → 0 ≤ U → 0 ≤ V →
      ∑ i ∈ s, u i ^ 2 ≤ U ^ 2 → ∑ i ∈ s, v i ^ 2 ≤ V ^ 2 →
      ∑ i ∈ s, u i * v i ≤ U * V := by
    intro u v U V hu hv hU hV hsu hsv
    have hsq : (∑ i ∈ s, u i * v i) ^ 2 ≤ (U * V) ^ 2 := by
      calc (∑ i ∈ s, u i * v i) ^ 2
          ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := cs_sum_mul_sq_le s u v
        _ ≤ U ^ 2 * V ^ 2 := mul_le_mul hsu hsv (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _)
        _ = (U * V) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (mul_nonneg hU hV) hsq
  have h44 : ∑ i ∈ s, f i ^ 4 * g i ^ 4 ≤ A ^ 4 * B ^ 4 := by
    have := hCS (fun i => f i ^ 4) (fun i => g i ^ 4) (A ^ 4) (B ^ 4)
      (fun i hi => pow_nonneg (hf i hi) 4) (fun i hi => pow_nonneg (hg i hi) 4)
      (pow_nonneg hA 4) (pow_nonneg hB 4)
      (by simpa [← pow_mul] using hSA) (by simpa [← pow_mul] using hSB)
    exact this
  have h26 : ∑ i ∈ s, f i ^ 2 * g i ^ 6 ≤ A ^ 2 * B ^ 6 := by
    have h1 := hCS (fun i => f i ^ 2 * g i ^ 2) (fun i => g i ^ 4) (A ^ 2 * B ^ 2) (B ^ 4)
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 2) (pow_nonneg (hg i hi) 2))
      (fun i hi => pow_nonneg (hg i hi) 4)
      (mul_nonneg (pow_nonneg hA 2) (pow_nonneg hB 2)) (pow_nonneg hB 4)
      (by rw [show (A ^ 2 * B ^ 2) ^ 2 = A ^ 4 * B ^ 4 by ring]; convert h44 using 1; apply Finset.sum_congr rfl; intro i _; ring)
      (by simpa [← pow_mul] using hSB)
    have heq : ∑ i ∈ s, (f i ^ 2 * g i ^ 2) * g i ^ 4 = ∑ i ∈ s, f i ^ 2 * g i ^ 6 := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show (A ^ 2 * B ^ 2) * B ^ 4 = A ^ 2 * B ^ 6 by ring]
  have h62 : ∑ i ∈ s, f i ^ 6 * g i ^ 2 ≤ A ^ 6 * B ^ 2 := by
    have h1 := hCS (fun i => f i ^ 4) (fun i => f i ^ 2 * g i ^ 2) (A ^ 4) (A ^ 2 * B ^ 2)
      (fun i hi => pow_nonneg (hf i hi) 4)
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 2) (pow_nonneg (hg i hi) 2))
      (pow_nonneg hA 4) (mul_nonneg (pow_nonneg hA 2) (pow_nonneg hB 2))
      (by simpa [← pow_mul] using hSA)
      (by rw [show (A ^ 2 * B ^ 2) ^ 2 = A ^ 4 * B ^ 4 by ring]; convert h44 using 1; apply Finset.sum_congr rfl; intro i _; ring)
    have heq : ∑ i ∈ s, f i ^ 4 * (f i ^ 2 * g i ^ 2) = ∑ i ∈ s, f i ^ 6 * g i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show A ^ 4 * (A ^ 2 * B ^ 2) = A ^ 6 * B ^ 2 by ring]
  have h17 : ∑ i ∈ s, f i * g i ^ 7 ≤ A * B ^ 7 := by
    have h1 := hCS (fun i => f i * g i ^ 3) (fun i => g i ^ 4) (A * B ^ 3) (B ^ 4)
      (fun i hi => mul_nonneg (hf i hi) (pow_nonneg (hg i hi) 3))
      (fun i hi => pow_nonneg (hg i hi) 4)
      (mul_nonneg hA (pow_nonneg hB 3)) (pow_nonneg hB 4)
      (by rw [show (A * B ^ 3) ^ 2 = A ^ 2 * B ^ 6 by ring]; convert h26 using 1; apply Finset.sum_congr rfl; intro i _; ring)
      (by simpa [← pow_mul] using hSB)
    have heq : ∑ i ∈ s, (f i * g i ^ 3) * g i ^ 4 = ∑ i ∈ s, f i * g i ^ 7 := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show (A * B ^ 3) * B ^ 4 = A * B ^ 7 by ring]
  have h35 : ∑ i ∈ s, f i ^ 3 * g i ^ 5 ≤ A ^ 3 * B ^ 5 := by
    have h1 := hCS (fun i => f i * g i ^ 3) (fun i => f i ^ 2 * g i ^ 2) (A * B ^ 3) (A ^ 2 * B ^ 2)
      (fun i hi => mul_nonneg (hf i hi) (pow_nonneg (hg i hi) 3))
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 2) (pow_nonneg (hg i hi) 2))
      (mul_nonneg hA (pow_nonneg hB 3)) (mul_nonneg (pow_nonneg hA 2) (pow_nonneg hB 2))
      (by rw [show (A * B ^ 3) ^ 2 = A ^ 2 * B ^ 6 by ring]; convert h26 using 1; apply Finset.sum_congr rfl; intro i _; ring)
      (by rw [show (A ^ 2 * B ^ 2) ^ 2 = A ^ 4 * B ^ 4 by ring]; convert h44 using 1; apply Finset.sum_congr rfl; intro i _; ring)
    have heq : ∑ i ∈ s, (f i * g i ^ 3) * (f i ^ 2 * g i ^ 2) = ∑ i ∈ s, f i ^ 3 * g i ^ 5 := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show (A * B ^ 3) * (A ^ 2 * B ^ 2) = A ^ 3 * B ^ 5 by ring]
  have h53 : ∑ i ∈ s, f i ^ 5 * g i ^ 3 ≤ A ^ 5 * B ^ 3 := by
    have h1 := hCS (fun i => f i ^ 2 * g i ^ 2) (fun i => f i ^ 3 * g i) (A ^ 2 * B ^ 2) (A ^ 3 * B)
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 2) (pow_nonneg (hg i hi) 2))
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 3) (hg i hi))
      (mul_nonneg (pow_nonneg hA 2) (pow_nonneg hB 2)) (mul_nonneg (pow_nonneg hA 3) hB)
      (by rw [show (A ^ 2 * B ^ 2) ^ 2 = A ^ 4 * B ^ 4 by ring]; convert h44 using 1; apply Finset.sum_congr rfl; intro i _; ring)
      (by rw [show (A ^ 3 * B) ^ 2 = A ^ 6 * B ^ 2 by ring]; convert h62 using 1; apply Finset.sum_congr rfl; intro i _; ring)
    have heq : ∑ i ∈ s, (f i ^ 2 * g i ^ 2) * (f i ^ 3 * g i) = ∑ i ∈ s, f i ^ 5 * g i ^ 3 := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show (A ^ 2 * B ^ 2) * (A ^ 3 * B) = A ^ 5 * B ^ 3 by ring]
  have h71 : ∑ i ∈ s, f i ^ 7 * g i ≤ A ^ 7 * B := by
    have h1 := hCS (fun i => f i ^ 4) (fun i => f i ^ 3 * g i) (A ^ 4) (A ^ 3 * B)
      (fun i hi => pow_nonneg (hf i hi) 4)
      (fun i hi => mul_nonneg (pow_nonneg (hf i hi) 3) (hg i hi))
      (pow_nonneg hA 4) (mul_nonneg (pow_nonneg hA 3) hB)
      (by simpa [← pow_mul] using hSA)
      (by rw [show (A ^ 3 * B) ^ 2 = A ^ 6 * B ^ 2 by ring]; convert h62 using 1; apply Finset.sum_congr rfl; intro i _; ring)
    have heq : ∑ i ∈ s, f i ^ 4 * (f i ^ 3 * g i) = ∑ i ∈ s, f i ^ 7 * g i := by
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [heq, h1, show A ^ 4 * (A ^ 3 * B) = A ^ 7 * B by ring]
  have hexp : ∑ i ∈ s, (f i + g i) ^ 8 =
      (∑ i ∈ s, f i ^ 8) + 8 * (∑ i ∈ s, f i ^ 7 * g i) + 28 * (∑ i ∈ s, f i ^ 6 * g i ^ 2) +
      56 * (∑ i ∈ s, f i ^ 5 * g i ^ 3) + 70 * (∑ i ∈ s, f i ^ 4 * g i ^ 4) +
      56 * (∑ i ∈ s, f i ^ 3 * g i ^ 5) + 28 * (∑ i ∈ s, f i ^ 2 * g i ^ 6) +
      8 * (∑ i ∈ s, f i * g i ^ 7) + (∑ i ∈ s, g i ^ 8) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp]
  have hrhs : (A + B) ^ 8 =
      A ^ 8 + 8 * (A ^ 7 * B) + 28 * (A ^ 6 * B ^ 2) + 56 * (A ^ 5 * B ^ 3) +
      70 * (A ^ 4 * B ^ 4) + 56 * (A ^ 3 * B ^ 5) + 28 * (A ^ 2 * B ^ 6) +
      8 * (A * B ^ 7) + B ^ 8 := by ring
  linarith

theorem minkowski_8_weighted_two {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) {A B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSA : ∑ i ∈ s, w i * f i ^ 8 ≤ A ^ 8) (hSB : ∑ i ∈ s, w i * g i ^ 8 ≤ B ^ 8) :
    ∑ i ∈ s, w i * (f i + g i) ^ 8 ≤ (A + B) ^ 8 := by
  let w8 : ι → ℝ := fun i => Real.sqrt (Real.sqrt (Real.sqrt (w i)))
  have hw8_nn : ∀ i ∈ s, 0 ≤ w8 i := fun i _ => Real.sqrt_nonneg _
  have hw8_pow : ∀ i ∈ s, w8 i ^ 8 = w i := by
    intro i hi
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt (w i))) ^ 2 = Real.sqrt (Real.sqrt (w i)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Real.sqrt (w i)) ^ 2 = Real.sqrt (w i) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i hi)
    calc w8 i ^ 8 = ((w8 i ^ 2) ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt (Real.sqrt (w i))) ^ 2) ^ 2 := by rw [h1]
      _ = (Real.sqrt (w i)) ^ 2 := by rw [h2]
      _ = w i := h3
  have h1 : ∑ i ∈ s, (w8 i * f i) ^ 8 ≤ A ^ 8 := by
    convert hSA using 1; apply Finset.sum_congr rfl; intro i hi; rw [mul_pow, hw8_pow i hi]
  have h2 : ∑ i ∈ s, (w8 i * g i) ^ 8 ≤ B ^ 8 := by
    convert hSB using 1; apply Finset.sum_congr rfl; intro i hi; rw [mul_pow, hw8_pow i hi]
  have hm := minkowski_8_two s (fun i => w8 i * f i) (fun i => w8 i * g i)
    (fun i hi => mul_nonneg (hw8_nn i hi) (hf i hi))
    (fun i hi => mul_nonneg (hw8_nn i hi) (hg i hi)) hA hB h1 h2
  convert hm using 1
  apply Finset.sum_congr rfl; intro i hi
  rw [← mul_add, mul_pow, hw8_pow i hi]

theorem minkowski_8_weighted_finset {ι τ : Type*} (s : Finset ι) (t : Finset τ)
    (w : ι → ℝ) (f : τ → ι → ℝ) (A : τ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ f j i) (hA : ∀ j ∈ t, 0 ≤ A j)
    (hBound : ∀ j ∈ t, ∑ i ∈ s, w i * f j i ^ 8 ≤ A j ^ 8) :
    ∑ i ∈ s, w i * (∑ j ∈ t, f j i) ^ 8 ≤ (∑ j ∈ t, A j) ^ 8 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' ha ih =>
    have hA_t' : ∀ j ∈ t', 0 ≤ A j := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hf_t' : ∀ j ∈ t', ∀ i ∈ s, 0 ≤ f j i := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hB_t' : ∀ j ∈ t', ∑ i ∈ s, w i * f j i ^ 8 ≤ A j ^ 8 :=
      fun j hj => hBound j (Finset.mem_insert_of_mem hj)
    have h_ih := ih hf_t' hA_t' hB_t'
    rw [Finset.sum_insert ha]
    have heq : ∑ i ∈ s, w i * (∑ j ∈ insert a t', f j i) ^ 8 =
        ∑ i ∈ s, w i * (f a i + ∑ j ∈ t', f j i) ^ 8 := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_insert ha]
    rw [heq]
    exact minkowski_8_weighted_two s w (f a) (fun i => ∑ j ∈ t', f j i)
      hw (hf a (Finset.mem_insert_self a t'))
      (fun i hi => Finset.sum_nonneg (fun j hj => hf_t' j hj i hi))
      (hA a (Finset.mem_insert_self a t')) (Finset.sum_nonneg hA_t')
      (hBound a (Finset.mem_insert_self a t')) h_ih


lemma sum_inv_wordWeight_pow7_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y ≤ 1) (L : ℕ) :
    ∑ u : Fin L → Bool, (wordWeight x y (List.ofFn u))⁻¹ ^ 7 ≤ (1 + (x * y)⁻¹ ^ 7) ^ L := by
  induction L with
  | zero =>
    simp [wordWeight, wordOnes, wordRuns, wordRunsAux]
  | succ L ih =>
    let e : (Bool × (Fin L → Bool)) ≃ (Fin (L + 1) → Bool) :=
      { toFun := fun ⟨b, f⟩ i => Fin.cases b f i
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨b, f⟩ => by ext <;> simp
        right_inv := fun g => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e (fun p => (wordWeight x y (p.1 :: List.ofFn p.2))⁻¹ ^ 7)
      (fun u => (wordWeight x y (List.ofFn u))⁻¹ ^ 7)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : ∑ f : Fin L → Bool, (wordWeight x y (true :: List.ofFn f))⁻¹ ^ 7 ≤
          (x * y)⁻¹ ^ 7 * ∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro f _
        rw [inv_wordWeight_pow7_cons hx hy true (List.ofFn f)]
        have hstep := stepInvWeight7_le hx hy hy1 true ((List.ofFn f).headD false)
        simp only [↓reduceIte] at hstep
        exact mul_le_mul_of_nonneg_right hstep (by have := wordWeight_pos hx hy (List.ofFn f); positivity)
      have hF : ∑ f : Fin L → Bool, (wordWeight x y (false :: List.ofFn f))⁻¹ ^ 7 =
          ∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7 := by
        apply Finset.sum_congr rfl; intro f _
        rw [inv_wordWeight_pow7_cons hx hy false (List.ofFn f)]
        simp [stepInvWeight7]
      rw [hF, pow_succ]
      have hpos : 0 ≤ (1 + (x * y)⁻¹ ^ 7) := by positivity
      calc (∑ f : Fin L → Bool, (wordWeight x y (true :: List.ofFn f))⁻¹ ^ 7) +
            (∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7)
          ≤ (x * y)⁻¹ ^ 7 * (∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7) +
            (∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7) := by linarith
        _ = (∑ f : Fin L → Bool, (wordWeight x y (List.ofFn f))⁻¹ ^ 7) * (1 + (x * y)⁻¹ ^ 7) := by ring
        _ ≤ (1 + (x * y)⁻¹ ^ 7) ^ L * (1 + (x * y)⁻¹ ^ 7) := mul_le_mul_of_nonneg_right ih hpos
    · rintro ⟨b, f⟩
      congr 2
      rw [List.ofFn_succ]; simp [e]

def splitMoment8 (x y : ℝ) (c : Bool) (k m : ℕ) : ℝ :=
  ∑ u : Fin k → Bool, ∑ v : Fin m → Bool, pairTerm8 x y c (List.ofFn u) (List.ofFn v)

theorem splitMoment8_short_bound {x y γ K : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hy1 : y ≤ 1)
    (hγ : 0 < γ) (hγK : γ < K)
    (hγ8 : 1 + (x * y)⁻¹ ^ 7 ≤ γ ^ 8) :
    let D : ℝ := max 1 (γ / (K - γ))
    ∀ (n k m : ℕ), k + m = n → ∀ (c : Bool),
      splitMoment8 x y c k m ≤ (D ^ min k m * K ^ n) ^ 8 := by
  intro D n
  have hK : 0 < K := lt_trans hγ hγK
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hD_step : γ + γ * D ≤ K * D := by
    have hKγ : 0 < K - γ := sub_pos.mpr hγK
    have hge : γ / (K - γ) ≤ D := le_max_right _ _
    have hmul : γ ≤ D * (K - γ) := (div_le_iff₀ hKγ).mp hge
    linarith
  induction n with
  | zero =>
    intro k m hkm c
    have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst hk; subst hm
    unfold splitMoment8 pairTerm8
    simp [wordWeight, wordOnes, wordRuns, wordRunsAux, s0]
  | succ n ih =>
    intro k m hkm c
    cases k with
    | zero =>
      have hm : m = n + 1 := by omega
      subst hm
      simp only [Nat.zero_min, pow_zero, one_mul]
      unfold splitMoment8
      rw [Fintype.sum_unique]
      have hle : ∑ v : Fin (n + 1) → Bool, pairTerm8 x y c (List.ofFn (default : Fin 0 → Bool)) (List.ofFn v) ≤
          ∑ v : Fin (n + 1) → Bool, (wordWeight x y (List.ofFn v))⁻¹ ^ 7 := by
        apply Finset.sum_le_sum; intro v _
        unfold pairTerm8
        have hw0 : wordWeight x y (List.ofFn (default : Fin 0 → Bool)) = 1 := by
          simp [wordWeight, wordOnes, wordRuns, wordRunsAux]
        rw [hw0, one_mul]
        have hs0 : (s0 c [] (List.ofFn v) : ℝ) ≤ 1 := by
          cases List.ofFn v with
          | nil => simp [s0]
          | cons v0 vs => cases c <;> cases v0 <;> simp [s0]
        have hpow : (s0 c [] (List.ofFn v) : ℝ) ^ 8 ≤ 1 := by
          simpa using pow_le_pow_left₀ (by positivity) hs0 8
        calc (wordWeight x y (List.ofFn v))⁻¹ ^ 7 * (s0 c (List.ofFn (default : Fin 0 → Bool)) (List.ofFn v) : ℝ) ^ 8
            = (wordWeight x y (List.ofFn v))⁻¹ ^ 7 * (s0 c [] (List.ofFn v) : ℝ) ^ 8 := by simp
          _ ≤ (wordWeight x y (List.ofFn v))⁻¹ ^ 7 * 1 :=
              mul_le_mul_of_nonneg_left hpow (by have := wordWeight_pos hx hy (List.ofFn v); positivity)
          _ = (wordWeight x y (List.ofFn v))⁻¹ ^ 7 := mul_one _
      calc ∑ v : Fin (n + 1) → Bool, pairTerm8 x y c (List.ofFn (default : Fin 0 → Bool)) (List.ofFn v)
          ≤ (1 + (x * y)⁻¹ ^ 7) ^ (n + 1) := le_trans hle (sum_inv_wordWeight_pow7_le hx hy hy1 (n + 1))
        _ ≤ (γ ^ 8) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hγ8 (n + 1)
        _ = (γ ^ (n + 1)) ^ 8 := by ring
        _ ≤ (K ^ (n + 1)) ^ 8 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hγ) (le_of_lt hγK) (n + 1)) 8
    | succ k' =>
      cases m with
      | zero =>
        have hk : k' + 1 = n + 1 := by omega
        simp only [Nat.min_zero, pow_zero, one_mul]
        unfold splitMoment8
        have hle : ∑ u : Fin (k' + 1) → Bool, ∑ v : Fin 0 → Bool, pairTerm8 x y c (List.ofFn u) (List.ofFn v) ≤
            ∑ u : Fin (k' + 1) → Bool, (wordWeight x y (List.ofFn u))⁻¹ ^ 7 := by
          apply Finset.sum_le_sum; intro u _
          rw [Fintype.sum_unique]
          unfold pairTerm8
          have hnil : ∀ f : Fin 0 → Bool, List.ofFn f = [] := fun _ => List.ofFn_zero
          simp only [hnil, wordWeight, wordOnes, wordRuns, wordRunsAux, pow_zero, mul_one,
            s0_nil_right, Nat.cast_one, one_pow, le_refl]
        calc ∑ u : Fin (k' + 1) → Bool, ∑ v : Fin 0 → Bool, pairTerm8 x y c (List.ofFn u) (List.ofFn v)
            ≤ (1 + (x * y)⁻¹ ^ 7) ^ (k' + 1) := le_trans hle (sum_inv_wordWeight_pow7_le hx hy hy1 (k' + 1))
          _ = (1 + (x * y)⁻¹ ^ 7) ^ (n + 1) := by rw [hk]
          _ ≤ (γ ^ 8) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hγ8 (n + 1)
          _ = (γ ^ (n + 1)) ^ 8 := by ring
          _ ≤ (K ^ (n + 1)) ^ 8 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hγ) (le_of_lt hγK) (n + 1)) 8
      | succ m' =>
        let Pair := (Fin (k' + 1) → Bool) × (Fin (m' + 1) → Bool)
        let w : Pair → ℝ := fun p => (wordWeight x y (List.ofFn p.1) * wordWeight x y (List.ofFn p.2))⁻¹ ^ 7
        let fu : Pair → ℝ := fun p => (s0 (p.1 0) (List.ofFn (fun i : Fin k' => p.1 i.succ)) (List.ofFn p.2) : ℝ)
        let fv : Pair → ℝ := fun p => (s0 false (List.ofFn p.1) (List.ofFn (fun j : Fin m' => p.2 j.succ)) : ℝ)
        have hsplit : splitMoment8 x y c (k' + 1) (m' + 1) ≤ ∑ p : Pair, w p * (fu p + fv p) ^ 8 := by
          unfold splitMoment8
          conv_rhs => rw [Fintype.sum_prod_type]
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          unfold pairTerm8
          apply mul_le_mul_of_nonneg_left _ (by have := mul_pos (wordWeight_pos hx hy (List.ofFn u)) (wordWeight_pos hx hy (List.ofFn v)); positivity)
          have hs_le : (s0 c (List.ofFn u) (List.ofFn v) : ℝ) ≤ fu (u, v) + fv (u, v) := by
            have hu_eq : List.ofFn u = u 0 :: List.ofFn (fun i : Fin k' => u i.succ) := List.ofFn_succ
            have hv_eq : List.ofFn v = v 0 :: List.ofFn (fun j : Fin m' => v j.succ) := List.ofFn_succ
            dsimp only [fu, fv]
            conv_lhs => rw [hu_eq, hv_eq, s0, ← hu_eq, ← hv_eq]
            split_ifs <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (s0 false (List.ofFn u) (List.ofFn fun j => v j.succ))]
          exact pow_le_pow_left₀ (by positivity) hs_le 8
        have hTermU : ∑ p : Pair, w p * fu p ^ 8 ≤ (γ * D ^ min k' (m' + 1) * K ^ n) ^ 8 := by
          rw [Fintype.sum_prod_type]
          let eU : (Bool × (Fin k' → Bool)) ≃ (Fin (k' + 1) → Bool) :=
            { toFun := fun ⟨b, f⟩ i => Fin.cases b f i
              invFun := fun g => (g 0, fun i => g i.succ)
              left_inv := fun ⟨b, f⟩ => by ext <;> simp
              right_inv := fun g => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
          rw [← Fintype.sum_equiv eU (fun q => ∑ v : Fin (m' + 1) → Bool,
            (wordWeight x y (q.1 :: List.ofFn q.2) * wordWeight x y (List.ofFn v))⁻¹ ^ 7 *
              (s0 q.1 (List.ofFn q.2) (List.ofFn v) : ℝ) ^ 8)]
          · rw [Fintype.sum_prod_type, Fintype.sum_bool]
            have hEach : ∀ (b : Bool),
                ∑ us : Fin k' → Bool, ∑ v : Fin (m' + 1) → Bool,
                  (wordWeight x y (b :: List.ofFn us) * wordWeight x y (List.ofFn v))⁻¹ ^ 7 *
                    (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8 ≤
                (if b then (x * y)⁻¹ ^ 7 else 1) * splitMoment8 x y b k' (m' + 1) := by
              intro b
              rw [splitMoment8, Finset.mul_sum]
              apply Finset.sum_le_sum; intro us _
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro v _
              unfold pairTerm8
              have h1 : (wordWeight x y (b :: List.ofFn us) * wordWeight x y (List.ofFn v))⁻¹ ^ 7 =
                  stepInvWeight7 x y b ((List.ofFn us).headD false) *
                  ((wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7) := by
                rw [mul_inv, mul_pow, inv_wordWeight_pow7_cons hx hy b (List.ofFn us)]; ring
              have h2 : (wordWeight x y (List.ofFn us) * wordWeight x y (List.ofFn v))⁻¹ ^ 7 =
                  (wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7 := by
                rw [mul_inv, mul_pow]
              rw [h1, h2]
              have hstep := stepInvWeight7_le hx hy hy1 b ((List.ofFn us).headD false)
              have hnn : 0 ≤ (wordWeight x y (List.ofFn us))⁻¹ ^ 7 *
                  (wordWeight x y (List.ofFn v))⁻¹ ^ 7 * (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8 := by
                have := wordWeight_pos hx hy (List.ofFn us); have := wordWeight_pos hx hy (List.ofFn v); positivity
              calc stepInvWeight7 x y b ((List.ofFn us).headD false) *
                    ((wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7) *
                    (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8
                  = stepInvWeight7 x y b ((List.ofFn us).headD false) *
                      ((wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7 *
                       (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8) := by ring
                _ ≤ (if b then (x * y)⁻¹ ^ 7 else 1) *
                      ((wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7 *
                       (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hstep hnn
                _ = (if b then (x * y)⁻¹ ^ 7 else 1) *
                      ((wordWeight x y (List.ofFn us))⁻¹ ^ 7 * (wordWeight x y (List.ofFn v))⁻¹ ^ 7 *
                       (s0 b (List.ofFn us) (List.ofFn v) : ℝ) ^ 8) := rfl
            have hT := hEach true; simp only [↓reduceIte] at hT
            have hF := hEach false; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hF
            have hIH_T := ih k' (m' + 1) (by omega) true
            have hIH_F := ih k' (m' + 1) (by omega) false
            calc _ ≤ (x * y)⁻¹ ^ 7 * splitMoment8 x y true k' (m' + 1) + splitMoment8 x y false k' (m' + 1) := by linarith
              _ ≤ (x * y)⁻¹ ^ 7 * (D ^ min k' (m' + 1) * K ^ n) ^ 8 + (D ^ min k' (m' + 1) * K ^ n) ^ 8 := by
                  have hpos : 0 ≤ (x * y)⁻¹ ^ 7 := by positivity
                  nlinarith
              _ = (1 + (x * y)⁻¹ ^ 7) * (D ^ min k' (m' + 1) * K ^ n) ^ 8 := by ring
              _ ≤ γ ^ 8 * (D ^ min k' (m' + 1) * K ^ n) ^ 8 :=
                  mul_le_mul_of_nonneg_right hγ8 (by positivity)
              _ = (γ * D ^ min k' (m' + 1) * K ^ n) ^ 8 := by ring
          · rintro ⟨b, us⟩
            apply Finset.sum_congr rfl; intro v _
            dsimp only [w, fu]
            have hof : List.ofFn (eU (b, us)) = b :: List.ofFn us := by rw [List.ofFn_succ]; simp [eU]
            have h0 : eU (b, us) 0 = b := rfl
            have htl : (fun i : Fin k' => eU (b, us) i.succ) = us := by funext i; rfl
            rw [hof, h0, htl]
        have hTermV : ∑ p : Pair, w p * fv p ^ 8 ≤ (γ * D ^ min (k' + 1) m' * K ^ n) ^ 8 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          let eV : (Bool × (Fin m' → Bool)) ≃ (Fin (m' + 1) → Bool) :=
            { toFun := fun ⟨b, f⟩ i => Fin.cases b f i
              invFun := fun g => (g 0, fun i => g i.succ)
              left_inv := fun ⟨b, f⟩ => by ext <;> simp
              right_inv := fun g => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
          rw [← Fintype.sum_equiv eV (fun q => ∑ u : Fin (k' + 1) → Bool,
            (wordWeight x y (List.ofFn u) * wordWeight x y (q.1 :: List.ofFn q.2))⁻¹ ^ 7 *
              (s0 false (List.ofFn u) (List.ofFn q.2) : ℝ) ^ 8)]
          · rw [Fintype.sum_prod_type, Fintype.sum_bool]
            have hEach : ∀ (b : Bool),
                ∑ vs : Fin m' → Bool, ∑ u : Fin (k' + 1) → Bool,
                  (wordWeight x y (List.ofFn u) * wordWeight x y (b :: List.ofFn vs))⁻¹ ^ 7 *
                    (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8 ≤
                (if b then (x * y)⁻¹ ^ 7 else 1) * splitMoment8 x y false (k' + 1) m' := by
              intro b
              unfold splitMoment8
              conv_rhs => rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro vs _
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro u _
              unfold pairTerm8
              have h1 : (wordWeight x y (List.ofFn u) * wordWeight x y (b :: List.ofFn vs))⁻¹ ^ 7 =
                  stepInvWeight7 x y b ((List.ofFn vs).headD false) *
                  ((wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7) := by
                rw [mul_inv, mul_pow, inv_wordWeight_pow7_cons hx hy b (List.ofFn vs)]; ring
              have h2 : (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn vs))⁻¹ ^ 7 =
                  (wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7 := by
                rw [mul_inv, mul_pow]
              rw [h1, h2]
              have hstep := stepInvWeight7_le hx hy hy1 b ((List.ofFn vs).headD false)
              have hnn : 0 ≤ (wordWeight x y (List.ofFn u))⁻¹ ^ 7 *
                  (wordWeight x y (List.ofFn vs))⁻¹ ^ 7 * (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8 := by
                have := wordWeight_pos hx hy (List.ofFn u); have := wordWeight_pos hx hy (List.ofFn vs); positivity
              calc stepInvWeight7 x y b ((List.ofFn vs).headD false) *
                    ((wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7) *
                    (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8
                  = stepInvWeight7 x y b ((List.ofFn vs).headD false) *
                      ((wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7 *
                       (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8) := by ring
                _ ≤ (if b then (x * y)⁻¹ ^ 7 else 1) *
                      ((wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7 *
                       (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hstep hnn
                _ = (if b then (x * y)⁻¹ ^ 7 else 1) *
                      ((wordWeight x y (List.ofFn u))⁻¹ ^ 7 * (wordWeight x y (List.ofFn vs))⁻¹ ^ 7 *
                       (s0 false (List.ofFn u) (List.ofFn vs) : ℝ) ^ 8) := rfl
            have hT := hEach true; simp only [↓reduceIte] at hT
            have hF := hEach false; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hF
            have hIH := ih (k' + 1) m' (by omega) false
            calc _ ≤ (x * y)⁻¹ ^ 7 * splitMoment8 x y false (k' + 1) m' + splitMoment8 x y false (k' + 1) m' := by linarith
              _ ≤ (x * y)⁻¹ ^ 7 * (D ^ min (k' + 1) m' * K ^ n) ^ 8 + (D ^ min (k' + 1) m' * K ^ n) ^ 8 := by
                  have hpos : 0 ≤ (x * y)⁻¹ ^ 7 := by positivity
                  nlinarith
              _ = (1 + (x * y)⁻¹ ^ 7) * (D ^ min (k' + 1) m' * K ^ n) ^ 8 := by ring
              _ ≤ γ ^ 8 * (D ^ min (k' + 1) m' * K ^ n) ^ 8 :=
                  mul_le_mul_of_nonneg_right hγ8 (by positivity)
              _ = (γ * D ^ min (k' + 1) m' * K ^ n) ^ 8 := by ring
          · rintro ⟨b, vs⟩
            apply Finset.sum_congr rfl; intro u _
            dsimp only [w, fv]
            have hof : List.ofFn (eV (b, vs)) = b :: List.ofFn vs := by rw [List.ofFn_succ]; simp [eV]
            have htl : (fun j : Fin m' => eV (b, vs) j.succ) = vs := by funext j; rfl
            rw [hof, htl]
        have hMink := minkowski_8_weighted_two Finset.univ w fu fv
          (fun p _ => by have := mul_pos (wordWeight_pos hx hy (List.ofFn p.1)) (wordWeight_pos hx hy (List.ofFn p.2)); positivity)
          (fun _ _ => by dsimp only [fu]; positivity)
          (fun _ _ => by dsimp only [fv]; positivity)
          (by positivity) (by positivity) hTermU hTermV
        have hsum_le : γ * D ^ min k' (m' + 1) * K ^ n + γ * D ^ min (k' + 1) m' * K ^ n ≤
            D ^ min (k' + 1) (m' + 1) * K ^ (n + 1) := by
          have hpow : K ^ (n + 1) = K * K ^ n := by rw [pow_succ, mul_comm]
          rw [hpow]
          have h1 : γ * D ^ min k' (m' + 1) + γ * D ^ min (k' + 1) m' ≤ K * D ^ min (k' + 1) (m' + 1) := by
            rcases le_total k' m' with hle | hge
            · have e1 : min k' (m' + 1) = k' := Nat.min_eq_left (by omega)
              have e2 : min (k' + 1) m' ≤ k' + 1 := Nat.min_le_left _ _
              have e3 : min (k' + 1) (m' + 1) = k' + 1 := Nat.min_eq_left (by omega)
              rw [e1, e3]
              have hd : D ^ min (k' + 1) m' ≤ D ^ (k' + 1) := pow_le_pow_right₀ hD1 e2
              calc γ * D ^ k' + γ * D ^ min (k' + 1) m'
                  ≤ γ * D ^ k' + γ * D ^ (k' + 1) := by nlinarith
                _ = (γ + γ * D) * D ^ k' := by rw [pow_succ]; ring
                _ ≤ (K * D) * D ^ k' := mul_le_mul_of_nonneg_right hD_step (by positivity)
                _ = K * D ^ (k' + 1) := by rw [pow_succ]; ring
            · have e1 : min k' (m' + 1) ≤ m' + 1 := Nat.min_le_right _ _
              have e2 : min (k' + 1) m' = m' := Nat.min_eq_right (by omega)
              have e3 : min (k' + 1) (m' + 1) = m' + 1 := Nat.min_eq_right (by omega)
              rw [e2, e3]
              have hd : D ^ min k' (m' + 1) ≤ D ^ (m' + 1) := pow_le_pow_right₀ hD1 e1
              calc γ * D ^ min k' (m' + 1) + γ * D ^ m'
                  ≤ γ * D ^ (m' + 1) + γ * D ^ m' := by nlinarith
                _ = (γ + γ * D) * D ^ m' := by rw [pow_succ]; ring
                _ ≤ (K * D) * D ^ m' := mul_le_mul_of_nonneg_right hD_step (by positivity)
                _ = K * D ^ (m' + 1) := by rw [pow_succ]; ring
          calc γ * D ^ min k' (m' + 1) * K ^ n + γ * D ^ min (k' + 1) m' * K ^ n
              = (γ * D ^ min k' (m' + 1) + γ * D ^ min (k' + 1) m') * K ^ n := by ring
            _ ≤ (K * D ^ min (k' + 1) (m' + 1)) * K ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = D ^ min (k' + 1) (m' + 1) * (K * K ^ n) := by ring
        calc splitMoment8 x y c (k' + 1) (m' + 1)
            ≤ (γ * D ^ min k' (m' + 1) * K ^ n + γ * D ^ min (k' + 1) m' * K ^ n) ^ 8 :=
              le_trans hsplit hMink
          _ ≤ (D ^ min (k' + 1) (m' + 1) * K ^ (n + 1)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hsum_le 8


def stateSum8 (x y : ℝ) {S : ℕ} (flag : Fin S → Bool)
    (inState : Fin S → List Bool → List Bool → Prop)
    [∀ s u v, Decidable (inState s u v)] (s : Fin S) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
    if inState s (List.ofFn u) (List.ofFn v) then pairTerm8 x y (flag s) (List.ofFn u) (List.ofFn v) else 0

theorem shuffleMoment8_bound_of_finite_state {x y γ K : ℝ} {S : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hy1 : y ≤ 1)
    (hγ : 0 < γ) (hγK : γ < K) (hγ8 : 1 + (x * y)⁻¹ ^ 7 ≤ γ ^ 8)
    (M : ℕ) (flag : Fin S → Bool)
    (inState : Fin S → List Bool → List Bool → Prop)
    [∀ s u v, Decidable (inState s u v)]
    (R : Fin S → ℝ) (_hR_pos : ∀ s, 0 < R s)
    (hCover : ∀ (u v : List Bool), M ≤ u.length → M ≤ v.length →
      ∃ s : Fin S, flag s = false ∧ inState s u v)
    (_hStateShort : ∀ (s : Fin S) (u v : List Bool), inState s u v → M ≤ u.length ∧ M ≤ v.length)
    (hStep : ∀ (cBase : ℝ), 0 < cBase → ∀ (n : ℕ) (s : Fin S),
      (∀ (m : ℕ), m < n → ∀ (s' : Fin S),
        stateSum8 x y flag inState s' m ≤ (cBase * R s' * K ^ m) ^ 8) →
      (∀ (m k l : ℕ), m < n → k + l = m → (k < M ∨ l < M) → ∀ (c : Bool),
        splitMoment8 x y c k l ≤ (cBase * K ^ m) ^ 8) →
      stateSum8 x y flag inState s n ≤ (cBase * R s * K ^ n) ^ 8) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ, shuffleMoment8 x y n ≤ C_T * K ^ (8 * n) := by
  have hK_pos : 0 < K := lt_trans hγ hγK
  let D : ℝ := max 1 (γ / (K - γ))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  let cBase : ℝ := D ^ M
  have hcBase_pos : 0 < cBase := pow_pos hD_pos M
  have hShort : ∀ (m k l : ℕ), k + l = m → (k < M ∨ l < M) → ∀ (c : Bool),
      splitMoment8 x y c k l ≤ (cBase * K ^ m) ^ 8 := by
    intro m k l hkl hklM c
    have hsb := splitMoment8_short_bound hx hy hy1 hγ hγK hγ8 m k l hkl c
    have hmin_le : min k l ≤ M := by rcases hklM with hk | hl <;> omega
    have hDpow : D ^ min k l ≤ cBase := pow_le_pow_right₀ hD1 hmin_le
    refine le_trans hsb ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDpow (by positivity)) 8
  have hInd : ∀ (n : ℕ) (s : Fin S),
      stateSum8 x y flag inState s n ≤ (cBase * R s * K ^ n) ^ 8 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s
      exact hStep cBase hcBase_pos n s ih (fun m k l hmn hkl hklM c => hShort m k l hkl hklM c)
  let C_T : ℝ := (2 * (M : ℝ) + 1) * cBase ^ 8 + ∑ s : Fin S, (cBase * R s) ^ 8
  refine ⟨C_T, ?_, fun n => ?_⟩
  · have hsum_nn : 0 ≤ ∑ s : Fin S, (cBase * R s) ^ 8 := Finset.sum_nonneg (fun s _ => by positivity)
    dsimp only [C_T]; positivity
  ·
    let shortK := (Finset.univ : Finset (Fin (n + 1))).filter (fun k => n - k.val < M ∨ k.val < M)
    let longK := (Finset.univ : Finset (Fin (n + 1))).filter (fun k => ¬ (n - k.val < M ∨ k.val < M))
    have hdisj : Disjoint shortK longK := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : shortK ∪ longK = Finset.univ := by
      ext k; simp only [shortK, longK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    unfold shuffleMoment8
    rw [← hunion, Finset.sum_union hdisj]
    have hshort_card : shortK.card ≤ 2 * M := by
      let A1 := (Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.val < M)
      let A2 := (Finset.univ : Finset (Fin (n + 1))).filter (fun k => n - k.val < M)
      have hsub : shortK ⊆ A1 ∪ A2 := by
        intro k hk
        simp only [shortK, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        tauto
      have hA1 : A1.card ≤ M := by
        calc A1.card ≤ (Finset.range M).card := by
              apply Finset.card_le_card_of_injOn (fun k => k.val)
              · intro k hk; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              · intro a _ b _ h; exact Fin.ext h
          _ = M := Finset.card_range M
      have hA2 : A2.card ≤ M := by
        calc A2.card ≤ (Finset.range M).card := by
              apply Finset.card_le_card_of_injOn (fun k => n - k.val)
              · intro k hk; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              · intro a _ b _ h; dsimp only at h; apply Fin.ext; have := a.isLt; have := b.isLt; omega
          _ = M := Finset.card_range M
      calc shortK.card ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
        _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
        _ ≤ 2 * M := by omega
    have hPart1 : ∑ k ∈ shortK, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
          pairTerm8 x y false (List.ofFn u) (List.ofFn v) ≤
        (2 * (M : ℝ) + 1) * cBase ^ 8 * K ^ (8 * n) := by
      have h1 : ∑ k ∈ shortK, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
            pairTerm8 x y false (List.ofFn u) (List.ofFn v) ≤
          ∑ _k ∈ shortK, (cBase * K ^ n) ^ 8 := by
        apply Finset.sum_le_sum; intro k hk
        exact hShort n (n - k.val) k.val (by have := k.isLt; omega) (Finset.mem_filter.mp hk).2 false
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_r : (shortK.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
        have : (shortK.card : ℝ) ≤ (2 * M : ℕ) := by exact_mod_cast hshort_card
        push_cast at this; linarith
      calc _ ≤ (shortK.card : ℝ) * (cBase * K ^ n) ^ 8 := h1
        _ ≤ (2 * (M : ℝ) + 1) * (cBase * K ^ n) ^ 8 :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (2 * (M : ℝ) + 1) * cBase ^ 8 * K ^ (8 * n) := by rw [mul_pow, ← pow_mul]; ring
    have hPart2 : ∑ k ∈ longK, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
          pairTerm8 x y false (List.ofFn u) (List.ofFn v) ≤
        (∑ s : Fin S, (cBase * R s) ^ 8) * K ^ (8 * n) := by
      have hcov : ∑ k ∈ longK, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
            pairTerm8 x y false (List.ofFn u) (List.ofFn v) ≤
          ∑ s : Fin S, stateSum8 x y flag inState s n := by
        unfold stateSum8
        rw [Finset.sum_comm]
        calc ∑ k ∈ longK, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
              pairTerm8 x y false (List.ofFn u) (List.ofFn v)
            ≤ ∑ k ∈ longK, ∑ s : Fin S, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
                if inState s (List.ofFn u) (List.ofFn v) then
                  pairTerm8 x y (flag s) (List.ofFn u) (List.ofFn v) else 0 := by
              apply Finset.sum_le_sum; intro k hk
              have hnot := (Finset.mem_filter.mp hk).2
              have hge1 : M ≤ n - k.val := by omega
              have hge2 : M ≤ k.val := by omega
              conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_le_sum; intro u _
              conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_le_sum; intro v _
              obtain ⟨s₀, hflag₀, hin₀⟩ := hCover (List.ofFn u) (List.ofFn v)
                (by simpa using hge1) (by simpa using hge2)
              calc pairTerm8 x y false (List.ofFn u) (List.ofFn v)
                  = if inState s₀ (List.ofFn u) (List.ofFn v) then
                      pairTerm8 x y (flag s₀) (List.ofFn u) (List.ofFn v) else 0 := by
                    simp [hflag₀, hin₀]
                _ ≤ ∑ s : Fin S, if inState s (List.ofFn u) (List.ofFn v) then
                      pairTerm8 x y (flag s) (List.ofFn u) (List.ofFn v) else 0 :=
                    Finset.single_le_sum
                      (f := fun s : Fin S => if inState s (List.ofFn u) (List.ofFn v) then
                        pairTerm8 x y (flag s) (List.ofFn u) (List.ofFn v) else 0)
                      (fun s _ => by
                        split_ifs
                        · exact pairTerm8_nonneg hx hy _ _ _
                        · exact le_refl 0) (Finset.mem_univ s₀)
          _ ≤ ∑ k : Fin (n + 1), ∑ s : Fin S, ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
                if inState s (List.ofFn u) (List.ofFn v) then
                  pairTerm8 x y (flag s) (List.ofFn u) (List.ofFn v) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg (fun k => Finset.sum_nonneg (fun s _ =>
                Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by
                  split_ifs; exact pairTerm8_nonneg hx hy _ _ _; exact le_refl 0))))
      calc _ ≤ ∑ s : Fin S, stateSum8 x y flag inState s n := hcov
        _ ≤ ∑ s : Fin S, (cBase * R s * K ^ n) ^ 8 := Finset.sum_le_sum (fun s _ => hInd n s)
        _ = (∑ s : Fin S, (cBase * R s) ^ 8) * K ^ (8 * n) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro s _
            rw [mul_pow, ← pow_mul, mul_comm n 8]
    calc _ ≤ (2 * (M : ℝ) + 1) * cBase ^ 8 * K ^ (8 * n) +
            (∑ s : Fin S, (cBase * R s) ^ 8) * K ^ (8 * n) := add_le_add hPart1 hPart2
      _ = C_T * K ^ (8 * n) := by dsimp only [C_T]; ring


theorem targetBound_of_domino_and_T8 {x y M_hi K_hi B_target : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hM : 0 < M_hi) (hK : 0 < K_hi) (hB : 0 < B_target)
    (hD : ∃ C_D : ℝ, 0 < C_D ∧ ∀ n : ℕ, weightedDominoSum x y n ≤ C_D * M_hi ^ n)
    (hT : ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ, shuffleMoment8 x y n ≤ C_T * K_hi ^ (8 * n))
    (hProd : M_hi ^ 14 * K_hi ^ 16 ≤ B_target ^ 15) :
    TargetBound B_target := by
  rcases hD with ⟨C_D, hCD_pos, hD_bound⟩
  rcases hT with ⟨C_T, hCT_pos, hT_bound⟩
  let C : ℝ := max 1 C_D * max 1 C_T
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hC15 : C_D ^ 14 * C_T ^ 2 ≤ C ^ 15 := by
    have h1 : C_D ^ 14 ≤ (max 1 C_D) ^ 15 := by
      have hge1 : 1 ≤ max 1 C_D := le_max_left _ _
      calc C_D ^ 14 ≤ (max 1 C_D) ^ 14 := pow_le_pow_left₀ (le_of_lt hCD_pos) (le_max_right _ _) 14
        _ ≤ (max 1 C_D) ^ 15 := pow_le_pow_right₀ hge1 (by omega)
    have h2 : C_T ^ 2 ≤ (max 1 C_T) ^ 15 := by
      have hge1 : 1 ≤ max 1 C_T := le_max_left _ _
      calc C_T ^ 2 ≤ (max 1 C_T) ^ 2 := pow_le_pow_left₀ (le_of_lt hCT_pos) (le_max_right _ _) 2
        _ ≤ (max 1 C_T) ^ 15 := pow_le_pow_right₀ hge1 (by omega)
    calc C_D ^ 14 * C_T ^ 2
        ≤ (max 1 C_D) ^ 15 * (max 1 C_T) ^ 15 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C ^ 15 := by dsimp only [C]; rw [mul_pow]
  refine ⟨C, hC_pos, fun n => ?_⟩
  have hpow15 : (Fintype.card (Av1324 n) : ℝ) ^ 15 ≤ (C * B_target ^ n) ^ 15 := by
    have h1 := av1324_pow15_le_domino14_T8_sq hx hy n
    have hD_nn : 0 ≤ weightedDominoSum x y n :=
      Finset.sum_nonneg (fun D _ => mul_nonneg (wordWeight_nonneg hx hy _) (wordWeight_nonneg hx hy _))
    have hT_nn : 0 ≤ shuffleMoment8 x y n := by
      unfold shuffleMoment8
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => pairTerm8_nonneg hx hy _ _ _)))
    have hD14 : weightedDominoSum x y n ^ 14 ≤ (C_D * M_hi ^ n) ^ 14 :=
      pow_le_pow_left₀ hD_nn (hD_bound n) 14
    have hT2 : shuffleMoment8 x y n ^ 2 ≤ (C_T * K_hi ^ (8 * n)) ^ 2 :=
      pow_le_pow_left₀ hT_nn (hT_bound n) 2
    calc (Fintype.card (Av1324 n) : ℝ) ^ 15
        ≤ weightedDominoSum x y n ^ 14 * shuffleMoment8 x y n ^ 2 := h1
      _ ≤ (C_D * M_hi ^ n) ^ 14 * (C_T * K_hi ^ (8 * n)) ^ 2 :=
          mul_le_mul hD14 hT2 (by positivity) (by positivity)
      _ = (C_D ^ 14 * C_T ^ 2) * (M_hi ^ 14 * K_hi ^ 16) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          have e1 : n * 14 = 14 * n := mul_comm _ _
          have e2 : 8 * n * 2 = 16 * n := by ring
          rw [e1, e2]
          ring
      _ ≤ C ^ 15 * (B_target ^ 15) ^ n :=
          mul_le_mul hC15 (pow_le_pow_left₀ (by positivity) hProd n) (by positivity) (by positivity)
      _ = (C * B_target ^ n) ^ 15 := by
          rw [← pow_mul, mul_comm 15 n, pow_mul, ← mul_pow]
  exact le_of_pow_le_pow_left₀ (by norm_num : 15 ≠ 0) (by positivity) hpow15

end

end Av1324C30aUB

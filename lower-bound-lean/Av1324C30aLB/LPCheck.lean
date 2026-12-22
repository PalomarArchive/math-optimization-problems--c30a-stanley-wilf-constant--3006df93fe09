module

public import Av1324C30aLB.SmallForestCheck

@[expose] public section

namespace Av1324C30aLB


def intPowHi (x_hi : Int) : Nat → Int
  | 0 => S_INT
  | n + 1 => cdiv (intPowHi x_hi n * x_hi) S_INT

def intPowLo (x_lo : Int) : Nat → Int
  | 0 => S_INT
  | n + 1 => fdiv (intPowLo x_lo n * x_lo) S_INT

lemma intPowHi_sound {x : ℝ} {x_hi : Int} (hx0 : 0 ≤ x) (hx : x ≤ (x_hi : ℝ) / S_REAL) (n : Nat) :
    x ^ n ≤ ((intPowHi x_hi n : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hx_hi_nn : 0 ≤ (x_hi : ℝ) / S_REAL := le_trans hx0 hx
  induction n with
  | zero =>
    unfold intPowHi S_REAL at hS ⊢
    rw [pow_zero, div_self (ne_of_gt hS)]
  | succ m ih =>
    unfold intPowHi
    rw [pow_succ]
    have hmul : x ^ m * x ≤ ((intPowHi x_hi m : Int) : ℝ) / S_REAL * ((x_hi : ℝ) / S_REAL) :=
      mul_le_mul ih hx hx0 (le_trans (pow_nonneg hx0 m) ih)
    have hc := div_le_cdiv (a := intPowHi x_hi m * x_hi) S_INT_pos
    have hrew : ((intPowHi x_hi m : Int) : ℝ) / S_REAL * ((x_hi : ℝ) / S_REAL) =
        (((intPowHi x_hi m * x_hi : Int) : ℝ) / S_REAL) / S_REAL := by
      push_cast; unfold S_REAL; ring
    rw [hrew] at hmul
    exact le_trans hmul (div_le_div_of_nonneg_right hc (le_of_lt hS))

lemma intPowLo_sound {x : ℝ} {x_lo : Int} (hlo0 : 0 ≤ x_lo) (hx : (x_lo : ℝ) / S_REAL ≤ x) (n : Nat) :
    0 ≤ intPowLo x_lo n ∧ ((intPowLo x_lo n : Int) : ℝ) / S_REAL ≤ x ^ n := by
  have hS := S_REAL_pos
  have hloR : (0 : ℝ) ≤ (x_lo : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hlo0) (le_of_lt hS)
  have hx0 : 0 ≤ x := le_trans hloR hx
  induction n with
  | zero =>
    refine ⟨le_of_lt S_INT_pos, ?_⟩
    unfold intPowLo S_REAL at hS ⊢
    rw [pow_zero, div_self (ne_of_gt hS)]
  | succ m ih =>
    unfold intPowLo
    have hnn : 0 ≤ fdiv (intPowLo x_lo m * x_lo) S_INT := by
      unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg ih.1 hlo0) (le_of_lt S_INT_pos)
    refine ⟨hnn, ?_⟩
    rw [pow_succ]
    have hf := fdiv_le_div (a := intPowLo x_lo m * x_lo) S_INT_pos
    have hrew : (((intPowLo x_lo m * x_lo : Int) : ℝ) / S_REAL) / S_REAL =
        ((intPowLo x_lo m : Int) : ℝ) / S_REAL * ((x_lo : ℝ) / S_REAL) := by
      push_cast; unfold S_REAL; ring
    calc
      ((fdiv (intPowLo x_lo m * x_lo) S_INT : Int) : ℝ) / S_REAL
        ≤ (((intPowLo x_lo m * x_lo : Int) : ℝ) / S_REAL) / S_REAL :=
          div_le_div_of_nonneg_right hf (le_of_lt hS)
      _ = ((intPowLo x_lo m : Int) : ℝ) / S_REAL * ((x_lo : ℝ) / S_REAL) := hrew
      _ ≤ x ^ m * x := mul_le_mul ih.2 hx hloR (pow_nonneg hx0 m)

structure LPParams where
  DEN_Y : Int
  DEN_W : Int
  c_num : Int
  c_den : Int
  opc_num : Int
  opc_den : Int
  rho_num : Int
  rho_den : Int
  a_iv : List Iv
  beta_hi : Int
  r_m1_hi : Int
  c1_hi : List Int
  c2_lo : List Int
  tau80_hi : List (List Int)

def LPParamsOk (q v : ℝ) (pts : Fin 8 → ℝ) (P : LPParams) : Prop :=
  let r := (1 - q)⁻¹
  let Bv := (1 - q * v)⁻¹
  let beta := (1 - q * r)⁻¹ / Bv
  let c := (r - 1) * v / (v - r)
  let s7 := pts ⟨7, by omega⟩
  let B7 := (1 - q * s7)⁻¹
  let c7 := (r - 1) * s7 / (s7 - r)
  let rho_last := (B7 / Bv) * (1 + c7) / (1 + c)
  0 < P.DEN_Y ∧ 0 < P.DEN_W ∧
  0 < P.c_den ∧ c = (P.c_num : ℝ) / (P.c_den : ℝ) ∧
  0 < P.opc_den ∧ 1 + c = (P.opc_num : ℝ) / (P.opc_den : ℝ) ∧
  0 < P.rho_den ∧ rho_last = (P.rho_num : ℝ) / (P.rho_den : ℝ) ∧
  (∀ i : Fin 8, ivMem (pts i / v) (P.a_iv.getD i.val ivZero) ∧ 0 ≤ (P.a_iv.getD i.val ivZero).1) ∧
  (∀ i j : Fin 8, i.val < j.val → pts i < pts j) ∧
  beta ≤ (P.beta_hi : ℝ) / S_REAL ∧
  r - 1 ≤ (P.r_m1_hi : ℝ) / S_REAL ∧
  (((80 : ℕ) : ℝ) + 1) * (r / v) ≤ (80 : ℕ) ∧
  (∀ k : Fin 8, k.val ≠ 0 →
    let Bk := (1 - q * pts k)⁻¹
    let ck := (r - 1) * pts k / (pts k - r)
    (Bk / Bv) * ck ≥ c ∧
    (Bk / Bv) * (1 + ck) ≤ ((P.c1_hi.getD k.val 0 : Int) : ℝ) / S_REAL ∧
    0 ≤ P.c2_lo.getD k.val 0 ∧
    ((P.c2_lo.getD k.val 0 : Int) : ℝ) / S_REAL ≤ (Bk / Bv) * ck) ∧
  (∀ k i : Fin 8, k.val ≠ 0 → k.val < i.val →
    ((pts k / v) / (pts i / v)) ^ 80 ≤ (((P.tau80_hi.getD k.val []).getD i.val 0 : Int) : ℝ) / S_REAL)

def checkAPowTable (a_iv : List Iv) (APow : List (List Iv)) : Bool :=
  (List.range 8).all fun i =>
    let row := APow.getD i []
    let ai := a_iv.getD i ivZero
    row.getD 0 ivZero == ivOne &&
    (List.range 80).all fun j =>
      row.getD (j + 1) ivZero == ivMulNonneg (row.getD j ivZero) ai

lemma checkAPowTable_sound {v : ℝ} {pts : Fin 8 → ℝ} {a_iv : List Iv} {APow : List (List Iv)}
    (ha : ∀ i : Fin 8, ivMem (pts i / v) (a_iv.getD i.val ivZero) ∧ 0 ≤ (a_iv.getD i.val ivZero).1)
    (hchk : checkAPowTable a_iv APow = true) :
    ∀ i : Fin 8, ∀ j ≤ 80,
      ivMem ((pts i / v) ^ j) ((APow.getD i.val []).getD j ivZero) ∧
      0 ≤ ((APow.getD i.val []).getD j ivZero).1 := by
  unfold checkAPowTable at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hchk
  intro i j hj
  have hi := hchk i.val i.isLt
  induction j with
  | zero =>
    rw [hi.1, pow_zero]
    exact ⟨ivMem_one, le_of_lt S_INT_pos⟩
  | succ m ih =>
    have hprev := ih (by omega)
    have hstep := hi.2 m (by omega)
    rw [hstep, pow_succ]
    exact ⟨ivMem_mulNonneg hprev.1 (ha i).1 hprev.2 (ha i).2,
      ivMulNonneg_lo_nonneg hprev.2 (ha i).2⟩

def checkHHiTable (P : LPParams) (APow : List (List Iv)) (HHi : List (List Int)) : Bool :=
  let a0 := APow.getD 0 []
  let h0 := HHi.getD 0 []
  ((List.range 81).all fun j =>
    let fac := S_INT + (j : Int) * P.r_m1_hi
    let t1 := cdiv (P.beta_hi * fac) S_INT
    h0.getD j 0 == cdiv (t1 * (a0.getD j ivZero).2) S_INT) &&
  (List.range 7).all fun k0 =>
    let k := k0 + 1
    let ak := APow.getD k []
    let hk := HHi.getD k []
    let c1k := P.c1_hi.getD k 0
    let c2k := P.c2_lo.getD k 0
    (List.range 81).all fun j =>
      hk.getD j 0 == cdiv (c1k * (ak.getD j ivZero).2) S_INT - fdiv (c2k * (a0.getD j ivZero).1) S_INT

lemma checkHHiTable_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : LPParams}
    {APow : List (List Iv)} {HHi : List (List Int)}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hP : LPParamsOk q v pts P)
    (hAPow : ∀ i : Fin 8, ∀ j ≤ 80,
      ivMem ((pts i / v) ^ j) ((APow.getD i.val []).getD j ivZero) ∧
      0 ≤ ((APow.getD i.val []).getD j ivZero).1)
    (hchk : checkHHiTable P APow HHi = true) :
    ∀ k : Fin 8, ∀ j ≤ 80, H_kern q v pts k j ≤ (((HHi.getD k.val []).getD j 0 : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  set r := (1 - q)⁻¹
  set Bv := (1 - q * v)⁻¹
  set beta := (1 - q * r)⁻¹ / Bv
  have h1mq : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans hr_pos hrv
  have hqr : q * r < 1 := by nlinarith
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hbeta_nn : 0 ≤ beta := div_nonneg (inv_nonneg.mpr (by linarith)) (le_of_lt hBv_pos)
  have hP' := hP; dsimp only [LPParamsOk] at hP'
  unfold checkHHiTable at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  intro k j hj
  unfold H_kern
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]
    have h0eq := hchk.1 j (by omega)
    rw [h0eq]
    have ha0 := (hAPow ⟨0, by omega⟩ j hj).1
    rw [hpts0] at ha0
    have hfac_le : 1 + (j : ℝ) * (r - 1) ≤ (((S_INT + (j : Int) * P.r_m1_hi : Int) : ℝ)) / S_REAL := by
      have hrm1 := hP'.2.2.2.2.2.2.2.2.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hrm1 (Nat.cast_nonneg j)
      have hrew : (((S_INT + (j : Int) * P.r_m1_hi : Int) : ℝ)) / S_REAL =
          1 + (j : ℝ) * ((P.r_m1_hi : ℝ) / S_REAL) := by
        have hSne : (S_INT : ℝ) ≠ 0 := ne_of_gt hS
        push_cast; unfold S_REAL; field_simp [hSne]
      rw [hrew]; linarith
    have hfac_nn : 0 ≤ 1 + (j : ℝ) * (r - 1) := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    have hbeta_le := hP'.2.2.2.2.2.2.2.2.2.2.1
    have ht1_le : beta * (1 + (j : ℝ) * (r - 1)) ≤
        ((cdiv (P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi)) S_INT : Int) : ℝ) / S_REAL := by
      have hm := mul_le_mul hbeta_le hfac_le hfac_nn (le_trans hbeta_nn hbeta_le)
      have hrew : (P.beta_hi : ℝ) / S_REAL * (((S_INT + (j : Int) * P.r_m1_hi : Int) : ℝ) / S_REAL) =
          (((P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi) : Int) : ℝ) / S_REAL) / S_REAL := by
        push_cast; unfold S_REAL; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
    have ht1_nn : 0 ≤ beta * (1 + (j : ℝ) * (r - 1)) := mul_nonneg hbeta_nn hfac_nn
    have ha0_nn : 0 ≤ (r / v) ^ j := pow_nonneg (div_nonneg (le_of_lt hr_pos) (le_of_lt hv_pos)) j
    have hm2 := mul_le_mul ht1_le ha0.2 ha0_nn (le_trans ht1_nn ht1_le)
    have hrew2 : ((cdiv (P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi)) S_INT : Int) : ℝ) / S_REAL *
        (((APow.getD 0 []).getD j ivZero).2 : ℝ) / S_REAL =
        ((((cdiv (P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi)) S_INT * ((APow.getD 0 []).getD j ivZero).2 : Int) : ℝ) / S_REAL)) / S_REAL := by
      push_cast; unfold S_REAL; ring
    have hgoal_eq : (1 - q * (1 - q)⁻¹)⁻¹ / (1 - q * v)⁻¹ * ((1 - q)⁻¹ / v) ^ j * (1 + (j : ℝ) * ((1 - q)⁻¹ - 1)) =
        beta * (1 + (j : ℝ) * (r - 1)) * (r / v) ^ j := by dsimp only [r, Bv, beta]; ring
    rw [hgoal_eq]
    have hmul_rew : ((cdiv (P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi)) S_INT : Int) : ℝ) / S_REAL *
        ((((APow.getD 0 []).getD j ivZero).2 : ℝ) / S_REAL) =
        (((cdiv (P.beta_hi * (S_INT + (j : Int) * P.r_m1_hi)) S_INT * ((APow.getD 0 []).getD j ivZero).2 : Int) : ℝ) / S_REAL) / S_REAL := by
      push_cast; unfold S_REAL; ring
    rw [hmul_rew] at hm2
    exact le_trans hm2 (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
  · simp only [hk0, ↓reduceIte]
    have hkeq := hchk.2 (k.val - 1) (by omega) j (by omega)
    have hkm : k.val - 1 + 1 = k.val := by omega
    rw [hkm] at hkeq
    rw [hkeq]
    have hck_info := hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk0
    have hak := (hAPow k j hj).1
    have ha0 := (hAPow ⟨0, by omega⟩ j hj).1
    have ha0_lo_nn := (hAPow ⟨0, by omega⟩ j hj).2
    rw [hpts0] at ha0
    have hsk_rng := hpts_rng k hk0
    have hsk_pos : 0 < pts k := lt_trans hr_pos hsk_rng.1
    have hqsk : q * pts k < 1 := by nlinarith [hsk_rng.2]
    have hBk_nn : 0 ≤ (1 - q * pts k)⁻¹ := inv_nonneg.mpr (by linarith)
    have hck_nn : 0 ≤ (r - 1) * pts k / (pts k - r) := div_nonneg (mul_nonneg (by linarith) (le_of_lt hsk_pos)) (by linarith [hsk_rng.1])
    have hc1_nn : 0 ≤ ((1 - q * pts k)⁻¹ / Bv) * (1 + (r - 1) * pts k / (pts k - r)) :=
      mul_nonneg (div_nonneg hBk_nn (le_of_lt hBv_pos)) (by linarith)
    have hak_nn : 0 ≤ (pts k / v) ^ j := pow_nonneg (div_nonneg (le_of_lt hsk_pos) (le_of_lt hv_pos)) j
    have hpos_le : ((1 - q * pts k)⁻¹ / Bv) * (1 + (r - 1) * pts k / (pts k - r)) * (pts k / v) ^ j ≤
        ((cdiv (P.c1_hi.getD k.val 0 * ((APow.getD k.val []).getD j ivZero).2) S_INT : Int) : ℝ) / S_REAL := by
      have hm := mul_le_mul hck_info.2.1 hak.2 hak_nn (le_trans hc1_nn hck_info.2.1)
      have hrew : ((P.c1_hi.getD k.val 0 : Int) : ℝ) / S_REAL * ((((APow.getD k.val []).getD j ivZero).2 : ℝ) / S_REAL) =
          (((P.c1_hi.getD k.val 0 * ((APow.getD k.val []).getD j ivZero).2 : Int) : ℝ) / S_REAL) / S_REAL := by
        push_cast; unfold S_REAL; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
    have hneg_le : ((fdiv (P.c2_lo.getD k.val 0 * ((APow.getD 0 []).getD j ivZero).1) S_INT : Int) : ℝ) / S_REAL ≤
        ((1 - q * pts k)⁻¹ / Bv) * ((r - 1) * pts k / (pts k - r)) * (r / v) ^ j := by
      have hc2_loR : (0 : ℝ) ≤ (P.c2_lo.getD k.val 0 : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hck_info.2.2.1) (le_of_lt hS)
      have ha0_loR : (0 : ℝ) ≤ (((APow.getD 0 []).getD j ivZero).1 : ℝ) / S_REAL := div_nonneg (by exact_mod_cast ha0_lo_nn) (le_of_lt hS)
      have hm := mul_le_mul hck_info.2.2.2 ha0.1 ha0_loR (le_trans hc2_loR hck_info.2.2.2)
      have hrew : (((P.c2_lo.getD k.val 0 * ((APow.getD 0 []).getD j ivZero).1 : Int) : ℝ) / (S_INT : ℝ)) / S_REAL =
          ((P.c2_lo.getD k.val 0 : Int) : ℝ) / S_REAL * ((((APow.getD 0 []).getD j ivZero).1 : ℝ) / S_REAL) := by
        push_cast; unfold S_REAL; ring
      exact le_trans (div_le_div_of_nonneg_right (fdiv_le_div S_INT_pos) (le_of_lt hS)) (by rw [hrew]; exact hm)
    push_cast
    rw [sub_div]
    have halg : (1 - q * pts k)⁻¹ / Bv * ((1 + (r - 1) * pts k / (pts k - r)) * (pts k / v) ^ j -
        (r - 1) * pts k / (pts k - r) * (r / v) ^ j) =
        ((1 - q * pts k)⁻¹ / Bv) * (1 + (r - 1) * pts k / (pts k - r)) * (pts k / v) ^ j -
        ((1 - q * pts k)⁻¹ / Bv) * ((r - 1) * pts k / (pts k - r)) * (r / v) ^ j := by ring
    dsimp only [r, Bv] at halg hpos_le hneg_le ⊢
    linarith only [halg, hpos_le, hneg_le]


structure LPEntry where
  R : Int
  closed : Bool
  wSparse : List (Nat × Int)
  wc : Int
  deriving Inhabited

def sparseVal (ws : List (Nat × Int)) (i : Nat) : Int :=
  ws.foldl (fun acc p => if p.1 = i then acc + p.2 else acc) 0

private lemma foldl_int_add_shift {α : Type} (l : List α) (g : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + g a), ih (g a), Int.add_assoc]

private lemma sparseVal_cons (p : Nat × Int) (ws : List (Nat × Int)) (i : Nat) :
    sparseVal (p :: ws) i = (if p.1 = i then p.2 else 0) + sparseVal ws i := by
  unfold sparseVal
  have h1 : ∀ l : List (Nat × Int), ∀ init : Int,
      l.foldl (fun acc q => if q.1 = i then acc + q.2 else acc) init =
      init + l.foldl (fun acc q => if q.1 = i then acc + q.2 else acc) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]
      split_ifs
      · rw [ih (init + a.2), ih (0 + a.2)]; omega
      · rw [ih init, ih 0]
  simp only [List.foldl_cons]
  rw [h1 ws]
  split_ifs <;> omega

private lemma sparseVal_nonneg {ws : List (Nat × Int)} (hnn : ∀ p ∈ ws, 0 ≤ p.2) (i : Nat) :
    0 ≤ sparseVal ws i := by
  induction ws with
  | nil => unfold sparseVal; simp
  | cons a t ih =>
    rw [sparseVal_cons]
    have ha := hnn a List.mem_cons_self
    have ht := ih fun p hp => hnn p (List.mem_cons_of_mem _ hp)
    split_ifs <;> omega

private lemma le_sparseVal_of_mem {ws : List (Nat × Int)} (hnn : ∀ p ∈ ws, 0 ≤ p.2)
    {p : Nat × Int} (hp : p ∈ ws) : p.2 ≤ sparseVal ws p.1 := by
  induction ws with
  | nil => simp at hp
  | cons a t ih =>
    rw [sparseVal_cons]
    have ha := hnn a List.mem_cons_self
    have ht_nn : ∀ q ∈ t, 0 ≤ q.2 := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hpt
    · simp only [↓reduceIte]; have := sparseVal_nonneg ht_nn p.1; omega
    · have := ih ht_nn hpt
      split_ifs <;> omega

private lemma sparse_foldl_eq_fin_sum {ws : List (Nat × Int)} (hbd : ∀ p ∈ ws, p.1 < 8)
    (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, (sparseVal ws i.val : ℝ) * f i =
      ws.foldl (fun acc p => acc + (p.2 : ℝ) * f ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩) 0 := by
  have hshift : ∀ (l : List (Nat × Int)) (init : ℝ),
      l.foldl (fun acc p => acc + (p.2 : ℝ) * f ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩) init =
      init + l.foldl (fun acc p => acc + (p.2 : ℝ) * f ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, zero_add]
      rw [ih, ih ((a.2 : ℝ) * f _)]; ring
  induction ws with
  | nil => simp [sparseVal]
  | cons a t ih =>
    have ha : a.1 < 8 := hbd a List.mem_cons_self
    have ht : ∀ p ∈ t, p.1 < 8 := fun p hp => hbd p (List.mem_cons_of_mem _ hp)
    simp only [List.foldl_cons, zero_add]
    rw [hshift t, ← ih ht]
    have hsplit : (∑ i : Fin 8, (sparseVal (a :: t) i.val : ℝ) * f i) =
        (∑ i : Fin 8, ((if a.1 = i.val then (a.2 : ℝ) else 0) * f i)) +
        (∑ i : Fin 8, (sparseVal t i.val : ℝ) * f i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [sparseVal_cons]; split_ifs <;> push_cast <;> ring
    rw [hsplit]
    congr 1
    have hsingle : (∑ i : Fin 8, (if a.1 = i.val then (a.2 : ℝ) else 0) * f i) =
        (a.2 : ℝ) * f ⟨a.1, ha⟩ := by
      rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp
      · intro i _ hne
        have : a.1 ≠ i.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle]
    congr 2; ext; simp [Nat.mod_eq_of_lt ha]

def checkLPFiniteJ (APow : List (List Iv)) (a0 : List Iv) (hk : List Int)
    (wLo : List (Nat × Int)) (wcLo cRHi : Int) : Bool :=
  (List.range 81).all fun j =>
    let lhs := wLo.foldl (fun acc p => acc + p.2 * ((APow.getD p.1 []).getD j ivZero).1) (wcLo * S_INT)
    let rhs := hk.getD j 0 * S_INT + cRHi * (a0.getD j ivZero).2
    rhs ≤ lhs

def checkLPEntry (P : LPParams) (APow : List (List Iv)) (HHi : List (List Int))
    (Yrow : List Int) (k : Nat) (e : LPEntry) : Bool :=
  if !(0 < e.R && e.R ≤ P.DEN_Y) then false
  else if e.closed then
    k == 7 && P.rho_num * Yrow.getD 7 0 ≤ e.R * P.rho_den
  else
    0 ≤ e.wc &&
    e.wSparse.all (fun p => p.1 < 8 && 0 ≤ p.2) &&
    (let objSum := e.wSparse.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) 0
     (objSum + e.wc * P.DEN_Y) * P.opc_den ≤ P.opc_num * e.R * P.DEN_W) &&
    (let wLo := e.wSparse.map (fun p => (p.1, fdiv (p.2 * S_INT) P.DEN_W))
     let wcLo := fdiv (e.wc * S_INT) P.DEN_W
     let cRHi := cdiv (P.c_num * e.R * S_INT) (P.c_den * P.DEN_Y)
     let a0 := APow.getD 0 []
     let hk := HHi.getD k []
     checkLPFiniteJ APow a0 hk wLo wcLo cRHi &&
     (if k = 0 then
        let betaFacJ := cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT
        cdiv ((betaFacJ + cRHi) * (a0.getD 80 ivZero).2) S_INT ≤ wcLo
      else
        let c1k := P.c1_hi.getD k 0
        wLo.any (fun p => k < p.1 && cdiv (c1k * ((P.tau80_hi.getD k []).getD p.1 0)) S_INT ≤ p.2) ||
        cdiv (c1k * ((APow.getD k []).getD 80 ivZero).2) S_INT ≤ wcLo))

lemma checkLPEntry_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : LPParams}
    {APow : List (List Iv)} {HHi : List (List Int)} {Yrow : List Int}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hP : LPParamsOk q v pts P)
    (hAPow : ∀ i : Fin 8, ∀ j ≤ 80,
      ivMem ((pts i / v) ^ j) ((APow.getD i.val []).getD j ivZero) ∧
      0 ≤ ((APow.getD i.val []).getD j ivZero).1)
    (hHHi : ∀ k : Fin 8, ∀ j ≤ 80, H_kern q v pts k j ≤ (((HHi.getD k.val []).getD j 0 : Int) : ℝ) / S_REAL)
    {a : ℕ → ENNReal} (ha0 : 1 ≤ a 0) (hfin : evalS a v ≠ ⊤)
    (hY : ∀ i : Fin 8, Y_pt a (pts i) v ≤ ((Yrow.getD i.val 0 : Int) : ℝ) / (P.DEN_Y : ℝ))
    (k : Fin 8) (e : LPEntry)
    (hchk : checkLPEntry P APow HHi Yrow k.val e = true) :
    Y_pt (R_coeff q a) (pts k) v ≤ (e.R : ℝ) / (P.DEN_Y : ℝ) := by
  have hS := S_REAL_pos
  have hSne : (S_INT : ℝ) ≠ 0 := ne_of_gt hS
  have hP' := hP; dsimp only [LPParamsOk] at hP'
  have hDY : (0 : ℝ) < (P.DEN_Y : ℝ) := by exact_mod_cast hP'.1
  have hDW : (0 : ℝ) < (P.DEN_W : ℝ) := by exact_mod_cast hP'.2.1
  have hc_den : (0 : ℝ) < (P.c_den : ℝ) := by exact_mod_cast hP'.2.2.1
  have hopc_den : (0 : ℝ) < (P.opc_den : ℝ) := by exact_mod_cast hP'.2.2.2.2.1
  have hrho_den : (0 : ℝ) < (P.rho_den : ℝ) := by exact_mod_cast hP'.2.2.2.2.2.2.1
  have hpts_pos : ∀ i : Fin 8, 0 < pts i := fun i => by
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hpts0]; exact inv_pos.mpr (by linarith)
    · exact lt_trans (inv_pos.mpr (by linarith)) (hpts_rng i hi0).1
  have hpts_lt : ∀ i : Fin 8, pts i < v := fun i => by
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hpts0]; exact hrv
    · exact (hpts_rng i hi0).2
  unfold checkLPEntry at hchk
  have hR_rng : 0 < e.R ∧ e.R ≤ P.DEN_Y := by
    by_contra hbad
    have hf : (!(0 < e.R && e.R ≤ P.DEN_Y)) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hf, ↓reduceIte] at hchk; exact Bool.false_ne_true hchk
  have hR_not_bad : (!(0 < e.R && e.R ≤ P.DEN_Y)) = false := by
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; exact hR_rng
  simp only [hR_not_bad, Bool.false_eq_true, ↓reduceIte] at hchk
  have hR_nn : 0 ≤ (e.R : ℝ) / (P.DEN_Y : ℝ) := div_nonneg (by exact_mod_cast le_of_lt hR_rng.1) (le_of_lt hDY)
  have hR_le1 : (e.R : ℝ) / (P.DEN_Y : ℝ) ≤ 1 := (div_le_one hDY).mpr (by exact_mod_cast hR_rng.2)
  cases hcl : e.closed with
  | true =>
    simp only [hcl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hk7 : k = ⟨7, by omega⟩ := Fin.ext hchk.1
    rw [hk7]
    have hcl_lem := lem_closed_last hq0 hq1 hqv (hpts_rng ⟨7, by omega⟩ (by simp)).1
      (hpts_rng ⟨7, by omega⟩ (by simp)).2 a ha0 hfin
    dsimp only at hcl_lem
    rw [hP'.2.2.2.2.2.2.2.1] at hcl_lem
    have hrho_nn : 0 ≤ (P.rho_num : ℝ) / (P.rho_den : ℝ) := by
      rw [← hP'.2.2.2.2.2.2.2.1]
      have h1mq : 0 < 1 - q := by linarith
      have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ h1mq).mpr (by linarith)
      have hv_pos : 0 < v := lt_trans (inv_pos.mpr h1mq) hrv
      have h7 := hpts_rng ⟨7, by omega⟩ (by simp)
      have hq7 : q * pts ⟨7, by omega⟩ < 1 := by nlinarith [h7.2]
      have hc_nn : 0 ≤ ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹) := div_nonneg (mul_nonneg (by linarith) (le_of_lt hv_pos)) (by linarith)
      have hc7_nn : 0 ≤ ((1 - q)⁻¹ - 1) * pts ⟨7, by omega⟩ / (pts ⟨7, by omega⟩ - (1 - q)⁻¹) :=
        div_nonneg (mul_nonneg (by linarith) (le_of_lt (hpts_pos ⟨7, by omega⟩))) (by linarith [h7.1])
      exact div_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))) (by linarith)) (by linarith)
    have hstep1 := le_trans hcl_lem (mul_le_mul_of_nonneg_left (hY ⟨7, by omega⟩) hrho_nn)
    have hstep2 : ((P.rho_num : ℝ) / (P.rho_den : ℝ)) * (((Yrow.getD 7 0 : Int) : ℝ) / (P.DEN_Y : ℝ)) ≤
        (e.R : ℝ) / (P.DEN_Y : ℝ) := by
      have hleR : ((P.rho_num * Yrow.getD 7 0 : Int) : ℝ) ≤ ((e.R * P.rho_den : Int) : ℝ) := by
        exact_mod_cast hchk.2
      push_cast at hleR
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hrho_den hDY) hDY]
      nlinarith only [hleR, hDY]
    exact le_trans hstep1 hstep2
  | false =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hwc_nn, hw_ok⟩, hobj_int⟩, hfin_chk, htail_chk⟩
    have hw_bd : ∀ p ∈ e.wSparse, p.1 < 8 := fun p hp => (hw_ok p hp).1
    have hw_nn : ∀ p ∈ e.wSparse, 0 ≤ p.2 := fun p hp => (hw_ok p hp).2
    let w : Fin 8 → ℝ := fun i => (sparseVal e.wSparse i.val : ℝ) / (P.DEN_W : ℝ)
    let wc : ℝ := (e.wc : ℝ) / (P.DEN_W : ℝ)
    let Y_bd : Fin 8 → ℝ := fun i => ((Yrow.getD i.val 0 : Int) : ℝ) / (P.DEN_Y : ℝ)
    have hw_real_nn : ∀ i : Fin 8, 0 ≤ w i := fun i =>
      div_nonneg (by exact_mod_cast sparseVal_nonneg hw_nn i.val) (le_of_lt hDW)
    have hwc_real_nn : 0 ≤ wc := div_nonneg (by exact_mod_cast hwc_nn) (le_of_lt hDW)
    have hobj : (∑ i : Fin 8, w i * Y_bd i) + wc ≤
        (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) := by
      rw [hP'.2.2.2.2.2.1]
      have hsum_eq : (∑ i : Fin 8, w i * Y_bd i) =
          ((e.wSparse.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) 0 : Int) : ℝ) / ((P.DEN_W : ℝ) * (P.DEN_Y : ℝ)) := by
        have h1 : (∑ i : Fin 8, w i * Y_bd i) =
            (∑ i : Fin 8, (sparseVal e.wSparse i.val : ℝ) * ((Yrow.getD i.val 0 : Int) : ℝ)) / ((P.DEN_W : ℝ) * (P.DEN_Y : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; dsimp only [w, Y_bd]; ring
        rw [h1, sparse_foldl_eq_fin_sum hw_bd (fun i => ((Yrow.getD i.val 0 : Int) : ℝ))]
        congr 1
        have hcast : ∀ (l : List (Nat × Int)), (∀ p ∈ l, p.1 < 8) → ∀ init : Int,
            l.foldl (fun acc p => acc + (p.2 : ℝ) * ((Yrow.getD (p.1 % 8) 0 : Int) : ℝ)) (init : ℝ) =
            ((l.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) init : Int) : ℝ) := by
          intro l
          induction l with
          | nil => intro _ init; simp
          | cons a t ih =>
            intro hl init
            have ha := hl a List.mem_cons_self
            simp only [List.foldl_cons, Nat.mod_eq_of_lt ha]
            rw [show (init : ℝ) + (a.2 : ℝ) * ((Yrow.getD a.1 0 : Int) : ℝ) = ((init + a.2 * Yrow.getD a.1 0 : Int) : ℝ) by push_cast; rfl]
            exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _
        simpa using hcast e.wSparse hw_bd 0
      rw [hsum_eq]
      have hleR : (((e.wSparse.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) 0 + e.wc * P.DEN_Y) * P.opc_den : Int) : ℝ) ≤
          ((P.opc_num * e.R * P.DEN_W : Int) : ℝ) := by exact_mod_cast hobj_int
      push_cast at hleR
      have hcomb : ((e.wSparse.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) 0 : Int) : ℝ) / ((P.DEN_W : ℝ) * (P.DEN_Y : ℝ)) + wc =
          (((e.wSparse.foldl (fun acc p => acc + p.2 * Yrow.getD p.1 0) 0 : Int) : ℝ) + (e.wc : ℝ) * (P.DEN_Y : ℝ)) /
            ((P.DEN_W : ℝ) * (P.DEN_Y : ℝ)) := by
        dsimp only [wc]; field_simp [ne_of_gt hDW, ne_of_gt hDY]
      rw [hcomb, div_mul_div_comm, div_le_div_iff₀ (mul_pos hDW hDY) (mul_pos hopc_den hDY)]
      nlinarith only [hleR, hDY]
    set wcLo := fdiv (e.wc * S_INT) P.DEN_W
    set cRHi := cdiv (P.c_num * e.R * S_INT) (P.c_den * P.DEN_Y)
    have hwcLo_le : (wcLo : ℝ) / S_REAL ≤ wc := by
      have hf := fdiv_le_div (a := e.wc * S_INT) hP'.2.1
      have hrew : ((e.wc * S_INT : Int) : ℝ) / (P.DEN_W : ℝ) / S_REAL = wc := by
        dsimp only [wc]; push_cast; unfold S_REAL; field_simp [hSne, ne_of_gt hDW]
      rw [← hrew]; exact div_le_div_of_nonneg_right hf (le_of_lt hS)
    have hcR_le : (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) ≤ (cRHi : ℝ) / S_REAL := by
      rw [hP'.2.2.2.1]
      have hc := div_le_cdiv (a := P.c_num * e.R * S_INT) (Int.mul_pos hP'.2.2.1 hP'.1)
      have hrew : ((P.c_num : ℝ) / (P.c_den : ℝ)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) =
          ((P.c_num * e.R * S_INT : Int) : ℝ) / ((P.c_den * P.DEN_Y : Int) : ℝ) / S_REAL := by
        push_cast; unfold S_REAL; field_simp [hSne, ne_of_gt hc_den, ne_of_gt hDY]
      rw [hrew]; exact div_le_div_of_nonneg_right hc (le_of_lt hS)
    have hpt : ∀ j : ℕ,
        H_kern q v pts k j + (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) * ((1 - q)⁻¹ / v) ^ j ≤
          (∑ i : Fin 8, w i * (pts i / v) ^ j) + wc := by
      intro j
      by_cases hj : j ≤ 80
      ·
        unfold checkLPFiniteJ at hfin_chk
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hfin_chk
        have hj_int := hfin_chk j (by omega)
        have ha0j := (hAPow ⟨0, by omega⟩ j hj).1; rw [hpts0] at ha0j
        have hLHS_le : H_kern q v pts k j + (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) * ((1 - q)⁻¹ / v) ^ j ≤
            ((((HHi.getD k.val []).getD j 0 * S_INT + cRHi * ((APow.getD 0 []).getD j ivZero).2 : Int) : ℝ)) / (S_REAL * S_REAL) := by
          have h1 : H_kern q v pts k j ≤ (((HHi.getD k.val []).getD j 0 : Int) : ℝ) / S_REAL := hHHi k j hj
          have hv_pos : 0 < v := lt_trans (inv_pos.mpr (by linarith)) hrv
          have hc_nn : 0 ≤ ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹) := by
            have : 1 < (1 - q)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
            exact div_nonneg (mul_nonneg (by linarith) (le_of_lt hv_pos)) (by linarith)
          have ha0_nn : 0 ≤ ((1 - q)⁻¹ / v) ^ j := pow_nonneg (div_nonneg (inv_nonneg.mpr (by linarith)) (le_of_lt hv_pos)) j
          have h2 : (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) * ((e.R : ℝ) / (P.DEN_Y : ℝ)) * ((1 - q)⁻¹ / v) ^ j ≤
              ((cRHi : ℝ) / S_REAL) * ((((APow.getD 0 []).getD j ivZero).2 : ℝ) / S_REAL) :=
            mul_le_mul hcR_le ha0j.2 ha0_nn (le_trans (mul_nonneg hc_nn hR_nn) hcR_le)
          have hrew : ((((HHi.getD k.val []).getD j 0 * S_INT + cRHi * ((APow.getD 0 []).getD j ivZero).2 : Int) : ℝ)) / (S_REAL * S_REAL) =
              (((HHi.getD k.val []).getD j 0 : Int) : ℝ) / S_REAL + ((cRHi : ℝ) / S_REAL) * ((((APow.getD 0 []).getD j ivZero).2 : ℝ) / S_REAL) := by
            push_cast; unfold S_REAL; field_simp [ne_of_gt hS]
          rw [hrew]; linarith only [h1, h2]
        have hRHS_ge : ((((e.wSparse.map (fun p => (p.1, fdiv (p.2 * S_INT) P.DEN_W))).foldl
            (fun acc p => acc + p.2 * ((APow.getD p.1 []).getD j ivZero).1) (wcLo * S_INT) : Int) : ℝ)) / (S_REAL * S_REAL) ≤
            (∑ i : Fin 8, w i * (pts i / v) ^ j) + wc := by
          have hfold_le : ∀ (l : List (Nat × Int)), (∀ p ∈ l, p.1 < 8 ∧ 0 ≤ p.2) →
              (((l.map (fun p => (p.1, fdiv (p.2 * S_INT) P.DEN_W))).foldl
                (fun acc p => acc + p.2 * ((APow.getD p.1 []).getD j ivZero).1) 0 : Int) : ℝ) / (S_REAL * S_REAL) ≤
              l.foldl (fun acc p => acc + ((p.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j) 0 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro hl
              have ha := hl a List.mem_cons_self
              have ht := fun p hp => hl p (List.mem_cons_of_mem _ hp)
              simp only [List.map_cons, List.foldl_cons, zero_add]
              rw [foldl_int_add_shift _ _ (fdiv (a.2 * S_INT) P.DEN_W * ((APow.getD a.1 []).getD j ivZero).1)]
              have hshiftR : ∀ (u : List (Nat × Int)) (init : ℝ),
                  u.foldl (fun acc p => acc + ((p.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j) init =
                  init + u.foldl (fun acc p => acc + ((p.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j) 0 := by
                intro u; induction u with
                | nil => intro init; simp
                | cons b r ihr => intro init; simp only [List.foldl_cons, zero_add]; rw [ihr, ihr (((b.2 : ℝ) / _) * _)]; ring
              rw [hshiftR t]
              push_cast; rw [add_div]
              refine add_le_add ?_ (ih ht)
              have hai := hAPow ⟨a.1, ha.1⟩ j hj
              have hfl := fdiv_le_div (a := a.2 * S_INT) hP'.2.1
              have hfl_nn : 0 ≤ fdiv (a.2 * S_INT) P.DEN_W := by
                unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg ha.2 (le_of_lt S_INT_pos)) (le_of_lt hP'.2.1)
              have h1 : ((fdiv (a.2 * S_INT) P.DEN_W : Int) : ℝ) / S_REAL ≤ (a.2 : ℝ) / (P.DEN_W : ℝ) := by
                have hrew : ((a.2 * S_INT : Int) : ℝ) / (P.DEN_W : ℝ) / S_REAL = (a.2 : ℝ) / (P.DEN_W : ℝ) := by
                  push_cast; unfold S_REAL; field_simp [hSne, ne_of_gt hDW]
                rw [← hrew]; exact div_le_div_of_nonneg_right hfl (le_of_lt hS)
              have h2 : ((((APow.getD a.1 []).getD j ivZero).1 : Int) : ℝ) / S_REAL ≤
                  (pts ⟨a.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j := by
                have heq : (⟨a.1 % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨a.1, ha.1⟩ := by ext; exact Nat.mod_eq_of_lt ha.1
                rw [heq]; exact hai.1.1
              have hm := mul_le_mul h1 h2 (div_nonneg (by exact_mod_cast hai.2) (le_of_lt hS))
                (div_nonneg (by exact_mod_cast ha.2) (le_of_lt hDW))
              have hrew2 : ((fdiv (a.2 * S_INT) P.DEN_W : Int) : ℝ) * (((APow.getD a.1 []).getD j ivZero).1 : ℝ) / (S_REAL * S_REAL) =
                  ((fdiv (a.2 * S_INT) P.DEN_W : Int) : ℝ) / S_REAL * ((((APow.getD a.1 []).getD j ivZero).1 : ℝ) / S_REAL) := by ring
              rwa [hrew2]
          have hsum_w : (∑ i : Fin 8, w i * (pts i / v) ^ j) =
              e.wSparse.foldl (fun acc p => acc + ((p.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j) 0 := by
            have h1 : (∑ i : Fin 8, w i * (pts i / v) ^ j) =
                (∑ i : Fin 8, (sparseVal e.wSparse i.val : ℝ) * ((pts i / v) ^ j / (P.DEN_W : ℝ))) := by
              apply Finset.sum_congr rfl; intro i _; dsimp only [w]; ring
            rw [h1, sparse_foldl_eq_fin_sum hw_bd]
            have hcongr : ∀ (l : List (Nat × Int)) (init : ℝ),
                l.foldl (fun acc p => acc + (p.2 : ℝ) * ((pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j / (P.DEN_W : ℝ))) init =
                l.foldl (fun acc p => acc + ((p.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j) init := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons a t ih =>
                intro init; simp only [List.foldl_cons]
                rw [show init + (a.2 : ℝ) * ((pts ⟨a.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j / (P.DEN_W : ℝ)) =
                    init + ((a.2 : ℝ) / (P.DEN_W : ℝ)) * (pts ⟨a.1 % 8, Nat.mod_lt _ (by omega)⟩ / v) ^ j by ring]
                exact ih _
            exact hcongr e.wSparse 0
          rw [foldl_int_add_shift _ _ (wcLo * S_INT), hsum_w]
          push_cast; rw [add_div]
          have hwc_term : ((wcLo : ℝ) * (S_INT : ℝ)) / (S_REAL * S_REAL) ≤ wc := by
            have hrew : ((wcLo : ℝ) * (S_INT : ℝ)) / (S_REAL * S_REAL) = (wcLo : ℝ) / S_REAL := by
              unfold S_REAL; field_simp [hSne]
            rw [hrew]; exact hwcLo_le
          have hfl_all := hfold_le e.wSparse hw_ok
          linarith only [hwc_term, hfl_all]
        have hmid : ((((HHi.getD k.val []).getD j 0 * S_INT + cRHi * ((APow.getD 0 []).getD j ivZero).2 : Int) : ℝ)) / (S_REAL * S_REAL) ≤
            ((((e.wSparse.map (fun p => (p.1, fdiv (p.2 * S_INT) P.DEN_W))).foldl
              (fun acc p => acc + p.2 * ((APow.getD p.1 []).getD j ivZero).1) (wcLo * S_INT) : Int) : ℝ)) / (S_REAL * S_REAL) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hj_int) (mul_nonneg (le_of_lt hS) (le_of_lt hS))
        exact le_trans hLHS_le (le_trans hmid hRHS_ge)
      ·
        have hj80 : 80 ≤ j := by omega
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte, decide_eq_true_eq] at htail_chk
          have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk_eq]
          refine lem_tail_0 (by omega) hq0 hq1 hqv hrv pts hpts_pos hpts_lt ((e.R : ℝ) / (P.DEN_Y : ℝ)) hR_nn
            w hw_real_nn wc hwc_real_nn 80 ?_ j hj80
          left
          refine ⟨hP'.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
          set r := (1 - q)⁻¹
          set Bv := (1 - q * v)⁻¹
          set beta := (1 - q * r)⁻¹ / Bv
          set c := (r - 1) * v / (v - r)
          have h1mq : 0 < 1 - q := by linarith
          have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
          have hv_pos : 0 < v := lt_trans (inv_pos.mpr h1mq) hrv
          have hqr : q * r < 1 := by nlinarith
          have hbeta_nn : 0 ≤ beta := div_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
          have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (by linarith) (le_of_lt hv_pos)) (by linarith)
          have hfac_le : 1 + ((80 : ℕ) : ℝ) * (r - 1) ≤ (((S_INT + 80 * P.r_m1_hi : Int) : ℝ)) / S_REAL := by
            have hrm1 := hP'.2.2.2.2.2.2.2.2.2.2.2.1
            have hrew : (((S_INT + 80 * P.r_m1_hi : Int) : ℝ)) / S_REAL = 1 + 80 * ((P.r_m1_hi : ℝ) / S_REAL) := by
              push_cast; unfold S_REAL; field_simp [hSne]
            rw [hrew]; push_cast; linarith
          have hbf_le : beta * (1 + ((80 : ℕ) : ℝ) * (r - 1)) ≤
              ((cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT : Int) : ℝ) / S_REAL := by
            have hbeta_le := hP'.2.2.2.2.2.2.2.2.2.2.1
            have hfac_nn : 0 ≤ 1 + ((80 : ℕ) : ℝ) * (r - 1) := by
              have hrm0 : 0 ≤ r - 1 := by linarith
              positivity
            have hm := mul_le_mul hbeta_le hfac_le hfac_nn (le_trans hbeta_nn hbeta_le)
            have hrew : (P.beta_hi : ℝ) / S_REAL * (((S_INT + 80 * P.r_m1_hi : Int) : ℝ) / S_REAL) =
                (((P.beta_hi * (S_INT + 80 * P.r_m1_hi) : Int) : ℝ) / S_REAL) / S_REAL := by
              push_cast; unfold S_REAL; ring
            rw [hrew] at hm
            exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
          have hsum_le : beta * (1 + ((80 : ℕ) : ℝ) * (r - 1)) + c * ((e.R : ℝ) / (P.DEN_Y : ℝ)) ≤
              (((cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT + cRHi : Int) : ℝ)) / S_REAL := by
            push_cast; rw [add_div]; exact add_le_add hbf_le hcR_le
          have hsum_nn : 0 ≤ beta * (1 + ((80 : ℕ) : ℝ) * (r - 1)) + c * ((e.R : ℝ) / (P.DEN_Y : ℝ)) := by
            have : 0 ≤ r - 1 := by linarith
            exact add_nonneg (mul_nonneg hbeta_nn (by positivity)) (mul_nonneg hc_nn hR_nn)
          have ha080 := (hAPow ⟨0, by omega⟩ 80 (le_refl _)).1; rw [hpts0] at ha080
          have ha0_nn : 0 ≤ (r / v) ^ 80 := pow_nonneg (div_nonneg (inv_nonneg.mpr (by linarith)) (le_of_lt hv_pos)) 80
          have hm2 := mul_le_mul hsum_le ha080.2 ha0_nn (le_trans hsum_nn hsum_le)
          have hrew2 : (((cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT + cRHi : Int) : ℝ)) / S_REAL *
              ((((APow.getD 0 []).getD 80 ivZero).2 : ℝ) / S_REAL) =
              ((((cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT + cRHi) * ((APow.getD 0 []).getD 80 ivZero).2 : Int) : ℝ) / S_REAL) / S_REAL := by
            push_cast; unfold S_REAL; ring
          rw [hrew2] at hm2
          have hle_cdiv := le_trans hm2 (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
          have hle_wcLo : ((cdiv ((cdiv (P.beta_hi * (S_INT + 80 * P.r_m1_hi)) S_INT + cRHi) *
              ((APow.getD 0 []).getD 80 ivZero).2) S_INT : Int) : ℝ) / S_REAL ≤ (wcLo : ℝ) / S_REAL :=
            div_le_div_of_nonneg_right (by exact_mod_cast htail_chk) (le_of_lt hS)
          exact le_trans (le_trans hle_cdiv hle_wcLo) hwcLo_le
        · simp only [hk0, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, List.mem_map] at htail_chk
          have hck_info := hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk0
          refine lem_tail_k hq0 hq1 hqv hrv pts hpts_pos hpts_lt k hk0 (hpts_rng k hk0).1
            ((e.R : ℝ) / (P.DEN_Y : ℝ)) hR_le1 w hw_real_nn wc hwc_real_nn hck_info.1 80 ?_ j hj80
          have hv_pos : 0 < v := lt_trans (inv_pos.mpr (by linarith)) hrv
          have hsk_rng := hpts_rng k hk0
          have hqsk : q * pts k < 1 := by nlinarith [hsk_rng.2]
          have hcoeff_nn : 0 ≤ ((1 - q * pts k)⁻¹ / (1 - q * v)⁻¹) * (1 + ((1 - q)⁻¹ - 1) * pts k / (pts k - (1 - q)⁻¹)) := by
            have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
            have hck_nn : 0 ≤ ((1 - q)⁻¹ - 1) * pts k / (pts k - (1 - q)⁻¹) :=
              div_nonneg (mul_nonneg (by linarith) (le_of_lt (hpts_pos k))) (by linarith [hsk_rng.1])
            exact mul_nonneg (div_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))) (by linarith)
          rcases htail_chk with ⟨⟨_, ⟨p, hp_mem, rfl⟩, hlt_k, htau_int⟩⟩ | hwc_int
          · right; left
            have hp_lt8 : p.1 < 8 := hw_bd p hp_mem
            refine ⟨⟨p.1, hp_lt8⟩, ?_, ?_⟩
            · exact div_lt_div_of_pos_right (hP'.2.2.2.2.2.2.2.2.2.1 k ⟨p.1, hp_lt8⟩ hlt_k) hv_pos
            · have htau := hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k ⟨p.1, hp_lt8⟩ hk0 hlt_k
              have htau_nn : 0 ≤ ((pts k / v) / (pts ⟨p.1, hp_lt8⟩ / v)) ^ 80 :=
                pow_nonneg (div_nonneg (div_nonneg (le_of_lt (hpts_pos k)) (le_of_lt hv_pos))
                  (div_nonneg (le_of_lt (hpts_pos ⟨p.1, hp_lt8⟩)) (le_of_lt hv_pos))) 80
              have hm := mul_le_mul hck_info.2.1 htau htau_nn (le_trans hcoeff_nn hck_info.2.1)
              have hrew : ((P.c1_hi.getD k.val 0 : Int) : ℝ) / S_REAL *
                  ((((P.tau80_hi.getD k.val []).getD p.1 0 : Int) : ℝ) / S_REAL) =
                  (((P.c1_hi.getD k.val 0 * ((P.tau80_hi.getD k.val []).getD p.1 0) : Int) : ℝ) / S_REAL) / S_REAL := by
                push_cast; unfold S_REAL; ring
              rw [hrew] at hm
              have hle1 := le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
              have hle2 : ((cdiv (P.c1_hi.getD k.val 0 * ((P.tau80_hi.getD k.val []).getD p.1 0)) S_INT : Int) : ℝ) / S_REAL ≤
                  ((fdiv (p.2 * S_INT) P.DEN_W : Int) : ℝ) / S_REAL :=
                div_le_div_of_nonneg_right (by exact_mod_cast htau_int) (le_of_lt hS)
              have hle3 : ((fdiv (p.2 * S_INT) P.DEN_W : Int) : ℝ) / S_REAL ≤ w ⟨p.1, hp_lt8⟩ := by
                have hf := fdiv_le_div (a := p.2 * S_INT) hP'.2.1
                have hrew3 : ((p.2 * S_INT : Int) : ℝ) / (P.DEN_W : ℝ) / S_REAL = (p.2 : ℝ) / (P.DEN_W : ℝ) := by
                  push_cast; unfold S_REAL; field_simp [hSne, ne_of_gt hDW]
                have hsp : (p.2 : ℝ) / (P.DEN_W : ℝ) ≤ w ⟨p.1, hp_lt8⟩ :=
                  div_le_div_of_nonneg_right (by exact_mod_cast le_sparseVal_of_mem hw_nn hp_mem) (le_of_lt hDW)
                exact le_trans (by rw [← hrew3]; exact div_le_div_of_nonneg_right hf (le_of_lt hS)) hsp
              exact le_trans (le_trans hle1 hle2) hle3
          · right; right
            have hak80 := (hAPow k 80 (le_refl _)).1
            have hak_nn : 0 ≤ (pts k / v) ^ 80 := pow_nonneg (div_nonneg (le_of_lt (hpts_pos k)) (le_of_lt hv_pos)) 80
            have hm := mul_le_mul hck_info.2.1 hak80.2 hak_nn (le_trans hcoeff_nn hck_info.2.1)
            have hrew : ((P.c1_hi.getD k.val 0 : Int) : ℝ) / S_REAL *
                ((((APow.getD k.val []).getD 80 ivZero).2 : ℝ) / S_REAL) =
                (((P.c1_hi.getD k.val 0 * ((APow.getD k.val []).getD 80 ivZero).2 : Int) : ℝ) / S_REAL) / S_REAL := by
              push_cast; unfold S_REAL; ring
            rw [hrew] at hm
            have hle1 := le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
            have hle2 : ((cdiv (P.c1_hi.getD k.val 0 * ((APow.getD k.val []).getD 80 ivZero).2) S_INT : Int) : ℝ) / S_REAL ≤
                (wcLo : ℝ) / S_REAL :=
              div_le_div_of_nonneg_right (by exact_mod_cast hwc_int) (le_of_lt hS)
            exact le_trans (le_trans hle1 hle2) hwcLo_le
    exact lem_moment_lp (by omega) hq0 hq1 hqv hrv pts hpts0 hpts_rng a ha0 hfin
      Y_bd hY k ((e.R : ℝ) / (P.DEN_Y : ℝ)) hR_nn w hw_real_nn wc hwc_real_nn hobj hpt

def checkLPRow (P : LPParams) (APow : List (List Iv)) (HHi : List (List Int))
    (YTab YRTab : List (List Int)) (m : Nat) (row : List LPEntry) : Bool :=
  let Ym := YTab.getD m []
  let YRm := YRTab.getD m []
  let Ynext := YTab.getD (m + 1) []
  ((List.range 8).all fun k =>
    let e := row.getD k default
    checkLPEntry P APow HHi Ym k e && YRm.getD k 0 == e.R) &&
  (List.range 8).all fun k =>
    let yn := Ynext.getD k 0
    (List.range (m + 1)).all fun m1 =>
      ((YRTab.getD m1 []).getD k 0) * ((YTab.getD (m - m1) []).getD k 0) ≤ yn * P.DEN_Y

def checkLPChunk (P : LPParams) (APow : List (List Iv)) (HHi : List (List Int))
    (YTab YRTab : List (List Int)) (mStart : Nat) (rows : List (List LPEntry)) : Bool :=
  (List.range rows.length).all fun idx =>
    checkLPRow P APow HHi YTab YRTab (mStart + idx) (rows.getD idx [])

theorem lp_tables_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : LPParams}
    {APow : List (List Iv)} {HHi : List (List Int)} {YTab YRTab : List (List Int)}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hP : LPParamsOk q v pts P)
    (hAPow : ∀ i : Fin 8, ∀ j ≤ 80,
      ivMem ((pts i / v) ^ j) ((APow.getD i.val []).getD j ivZero) ∧
      0 ≤ ((APow.getD i.val []).getD j ivZero).1)
    (hHHi : ∀ k : Fin 8, ∀ j ≤ 80, H_kern q v pts k j ≤ (((HHi.getD k.val []).getD j 0 : Int) : ℝ) / S_REAL)
    (hSmallY : ∀ F : PlaneForest, F.size ≤ 7 → ∀ k : Fin 8,
      Y_pt (wCoeff q F) (pts k) v ≤ ((YTab.getD F.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ))
    (hSmallYR : ∀ F : PlaneForest, F.size ≤ 6 → ∀ k : Fin 8,
      Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRTab.getD F.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ))
    (hRows : ∀ m, 7 ≤ m → m < 135 → ∃ row, checkLPRow P APow HHi YTab YRTab m row = true) :
    (∀ F : PlaneForest, F.size ≤ 135 → ∀ k : Fin 8,
      Y_pt (wCoeff q F) (pts k) v ≤ ((YTab.getD F.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) ∧
    (∀ F : PlaneForest, F.size < 135 → ∀ k : Fin 8,
      Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRTab.getD F.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) := by
  have hDY : (0 : ℝ) < (P.DEN_Y : ℝ) := by exact_mod_cast hP.1
  have hv_pos : 0 < v := lt_trans (inv_pos.mpr (by linarith)) hrv
  have hpts_pos : ∀ k : Fin 8, 0 < pts k := fun k => by
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hpts0]; exact inv_pos.mpr (by linarith)
    · exact lt_trans (inv_pos.mpr (by linarith)) (hpts_rng k hk0).1
  have hpts_le : ∀ k : Fin 8, pts k ≤ v := fun k => by
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hpts0]; exact le_of_lt hrv
    · exact le_of_lt (hpts_rng k hk0).2
  have hmain : ∀ m ≤ 135,
      (∀ F : PlaneForest, F.size = m → ∀ k : Fin 8,
        Y_pt (wCoeff q F) (pts k) v ≤ ((YTab.getD m []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) ∧
      (m < 135 → ∀ F : PlaneForest, F.size = m → ∀ k : Fin 8,
        Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRTab.getD m []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hYm : ∀ F : PlaneForest, F.size = m → ∀ k : Fin 8,
          Y_pt (wCoeff q F) (pts k) v ≤ ((YTab.getD m []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ) := by
        by_cases hle7 : m ≤ 7
        · intro F hF k; rw [← hF]; exact hSmallY F (by omega) k
        · intro F hF k
          have hm1 : 7 ≤ m - 1 := by omega
          rcases hRows (m - 1) hm1 (by omega) with ⟨row, hrow⟩
          unfold checkLPRow at hrow
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrow
          rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
          · simp at hF; omega
          · rw [PlaneForest.size_appendNode] at hF
            have hW_eq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
              funext fun l => wCoeff_appendNode hq0 hq1 L C l
            have hfinL : evalS (R_coeff q (wCoeff q L)) v ≠ ⊤ :=
              evalS_R_coeff_ne_top hq0 hq1 (le_of_lt hv_pos) hqv hrv _ (W_enn_ne_top hq0 hq1 hqv hrv L)
            have hfinC : evalS (wCoeff q C) v ≠ ⊤ := W_enn_ne_top hq0 hq1 hqv hrv C
            have hprod : Y_pt (wCoeff q (L.appendNode C)) (pts k) v =
                Y_pt (R_coeff q (wCoeff q L)) (pts k) v * Y_pt (wCoeff q C) (pts k) v := by
              rw [hW_eq]; exact Y_pt_convENN (le_of_lt (hpts_pos k)) (hpts_le k) hfinL hfinC
            have hL_bd := (ih L.size (by omega) (by omega)).2 (by omega) L rfl k
            have hC_bd := (ih C.size (by omega) (by omega)).1 C rfl k
            have hL_nn : 0 ≤ Y_pt (R_coeff q (wCoeff q L)) (pts k) v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            have hC_nn : 0 ≤ Y_pt (wCoeff q C) (pts k) v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            have hmul := mul_le_mul hL_bd hC_bd hC_nn (le_trans hL_nn hL_bd)
            have hupd := hrow.2 k.val k.isLt L.size (by omega)
            rw [show m - 1 + 1 = m by omega, show m - 1 - L.size = C.size by omega] at hupd
            have hupdR : (((YRTab.getD L.size []).getD k.val 0 * (YTab.getD C.size []).getD k.val 0 : Int) : ℝ) ≤
                (((YTab.getD m []).getD k.val 0 * P.DEN_Y : Int) : ℝ) := by exact_mod_cast hupd
            push_cast at hupdR
            have hstep : (((YRTab.getD L.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) *
                (((YTab.getD C.size []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ)) ≤
                ((YTab.getD m []).getD k.val 0 : ℝ) / (P.DEN_Y : ℝ) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hDY hDY) hDY]
              nlinarith only [hupdR, hDY]
            rw [hprod]; exact le_trans hmul hstep
      refine ⟨hYm, fun hlt F hF k => ?_⟩
      by_cases hle6 : m ≤ 6
      · rw [← hF]; exact hSmallYR F (by omega) k
      · rcases hRows m (by omega) hlt with ⟨row, hrow⟩
        unfold checkLPRow at hrow
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hrow
        have hk_ok := hrow.1 k.val k.isLt
        have hsound := checkLPEntry_sound hq0 hq1 hqv hrv hpts0 hpts_rng hP hAPow hHHi
          (by rw [wCoeff_zero]) (W_enn_ne_top hq0 hq1 hqv hrv F) (hYm F hF) k (row.getD k.val default) hk_ok.1
        rwa [← hk_ok.2] at hsound
  exact ⟨fun F hF k => (hmain F.size hF).1 F rfl k,
    fun F hF k => (hmain F.size (by omega)).2 hF F rfl k⟩


def checkRhoPowLo (rhoLo : Int) (rhoPowLo : List Int) : Bool :=
  0 ≤ rhoLo &&
  rhoPowLo.getD 0 0 == S_INT &&
  (List.range 271).all fun j =>
    rhoPowLo.getD (j + 1) 0 == fdiv (rhoPowLo.getD j 0 * rhoLo) S_INT

lemma checkRhoPowLo_sound {rho_last : ℝ} {rhoLo : Int} {rhoPowLo : List Int}
    (hrho : (rhoLo : ℝ) / S_REAL ≤ rho_last)
    (hchk : checkRhoPowLo rhoLo rhoPowLo = true) :
    ∀ j ≤ 271, 0 ≤ rhoPowLo.getD j 0 ∧ ((rhoPowLo.getD j 0 : Int) : ℝ) / S_REAL ≤ rho_last ^ j := by
  have hS := S_REAL_pos
  unfold checkRhoPowLo at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨hlo0, h0⟩, hstep⟩
  have hloR : (0 : ℝ) ≤ (rhoLo : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hlo0) (le_of_lt hS)
  have hrho0 : 0 ≤ rho_last := le_trans hloR hrho
  intro j hj
  induction j with
  | zero =>
    rw [h0, pow_zero]
    exact ⟨le_of_lt S_INT_pos, by unfold S_REAL at hS ⊢; rw [div_self (ne_of_gt hS)]⟩
  | succ m ih =>
    have hprev := ih (by omega)
    rw [hstep m (by omega), pow_succ]
    have hnn : 0 ≤ fdiv (rhoPowLo.getD m 0 * rhoLo) S_INT := by
      unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg hprev.1 hlo0) (le_of_lt S_INT_pos)
    refine ⟨hnn, ?_⟩
    have hf := fdiv_le_div (a := rhoPowLo.getD m 0 * rhoLo) S_INT_pos
    have hrew : (((rhoPowLo.getD m 0 * rhoLo : Int) : ℝ) / S_REAL) / S_REAL =
        ((rhoPowLo.getD m 0 : Int) : ℝ) / S_REAL * ((rhoLo : ℝ) / S_REAL) := by
      push_cast; unfold S_REAL; ring
    calc
      ((fdiv (rhoPowLo.getD m 0 * rhoLo) S_INT : Int) : ℝ) / S_REAL
        ≤ (((rhoPowLo.getD m 0 * rhoLo : Int) : ℝ) / S_REAL) / S_REAL :=
          div_le_div_of_nonneg_right hf (le_of_lt hS)
      _ = ((rhoPowLo.getD m 0 : Int) : ℝ) / S_REAL * ((rhoLo : ℝ) / S_REAL) := hrew
      _ ≤ rho_last ^ m * rho_last := mul_le_mul hprev.2 hrho hloR (pow_nonneg hrho0 m)

def checkKtTables (DEN_Y Kt_num Kt_den : Int) (YTab YRTab : List (List Int)) (rhoPowLo : List Int) : Bool :=
  0 < DEN_Y && 0 < Kt_num && 0 < Kt_den && Kt_num ≤ Kt_den &&
  ((List.range 136).all fun j =>
    (YTab.getD j []).getD 0 0 * S_INT ≤ rhoPowLo.getD j 0 * DEN_Y) &&
  ((List.range 135).all fun j =>
    (YRTab.getD j []).getD 0 0 * S_INT ≤ rhoPowLo.getD (j + 1) 0 * DEN_Y) &&
  ((YTab.getD 135 []).getD 0 0 * S_INT * Kt_den ≤ Kt_num * rhoPowLo.getD 135 0 * DEN_Y) &&
  (List.range 135).all fun m1 =>
    let yr := (YRTab.getD m1 []).getD 0 0
    (List.range 135).all fun m2 =>
      if 135 ≤ m1 + 1 + m2 then
        yr * (YTab.getD m2 []).getD 0 0 * S_INT * Kt_den ≤
          Kt_num * rhoPowLo.getD (m1 + 1 + m2) 0 * DEN_Y * DEN_Y
      else true

theorem kt_tables_sound {q v : ℝ} {pts : Fin 8 → ℝ} {DEN_Y Kt_num Kt_den : Int}
    {YTab YRTab : List (List Int)} {rhoPowLo : List Int} {Y_tail : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hs7_gt : (1 - q)⁻¹ < pts ⟨7, by omega⟩) (hs7_lt : pts ⟨7, by omega⟩ < v)
    (hY0 : ∀ F : PlaneForest, F.size ≤ 135 →
      Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ ((YTab.getD F.size []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    (hYR0 : ∀ F : PlaneForest, F.size < 135 →
      Y_pt (R_coeff q (wCoeff q F)) (1 - q)⁻¹ v ≤ ((YRTab.getD F.size []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    (hRhoPow : ∀ j ≤ 271, ((rhoPowLo.getD j 0 : Int) : ℝ) / S_REAL ≤
      (((1 - q * pts ⟨7, by omega⟩)⁻¹ / (1 - q * v)⁻¹) *
        (1 + ((1 - q)⁻¹ - 1) * pts ⟨7, by omega⟩ / (pts ⟨7, by omega⟩ - (1 - q)⁻¹)) /
        (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ j)
    (hchk : checkKtTables DEN_Y Kt_num Kt_den YTab YRTab rhoPowLo = true)
    (hc0_le1 : ((1 - q)⁻¹ - 1) * (1 - q)⁻¹ / (pts ⟨7, by omega⟩ - (1 - q)⁻¹) ≤ 1)
    (hrho_lt1 : ((1 - q * pts ⟨7, by omega⟩)⁻¹ / (1 - q * v)⁻¹) *
      (1 + ((1 - q)⁻¹ - 1) * pts ⟨7, by omega⟩ / (pts ⟨7, by omega⟩ - (1 - q)⁻¹)) /
      (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) < 1)
    (hYt_lt1 : Y_tail < 1)
    (hYt_ge : ((Kt_num : ℝ) / (Kt_den : ℝ)) *
      (((1 - q * pts ⟨7, by omega⟩)⁻¹ / (1 - q * v)⁻¹) *
        (1 + ((1 - q)⁻¹ - 1) * pts ⟨7, by omega⟩ / (pts ⟨7, by omega⟩ - (1 - q)⁻¹)) /
        (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹))) ^ 135 ≤ Y_tail)
    (hKt_contr :
      let s := pts ⟨7, by omega⟩
      let r := (1 - q)⁻¹
      let Bv := (1 - q * v)⁻¹
      let Bs := (1 - q * s)⁻¹
      let beta := (1 - q * r)⁻¹ / Bv
      let c := (r - 1) * v / (v - r)
      let cs := (r - 1) * s / (s - r)
      let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
      let K_last := (1 + c) / (1 + cs)
      let c0 := (r - 1) * r / (s - r)
      let K_t := (Kt_num : ℝ) / (Kt_den : ℝ)
      beta * ((1 - c0) * K_t + c0 * K_last) ≤ K_t * rho_s * (1 + c * (1 - Y_tail))) :
    let s := pts ⟨7, by omega⟩
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let Bs := (1 - q * s)⁻¹
    let c := (r - 1) * v / (v - r)
    let cs := (r - 1) * s / (s - r)
    let rho_s := (Bs / Bv) * (1 + cs) / (1 + c)
    ∀ F : PlaneForest, 135 ≤ F.size →
      Y_pt (wCoeff q F) r v ≤ ((Kt_num : ℝ) / (Kt_den : ℝ)) * rho_s ^ F.size := by
  have _ := hpts0
  have hS := S_REAL_pos
  unfold checkKtTables at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hDY_i, hKtN_i⟩, hKtD_i⟩, hKt_le⟩, hY_rho_i⟩, hYR_rho_i⟩, hBase_i⟩, hConv_i⟩
  have hDY : (0 : ℝ) < (DEN_Y : ℝ) := by exact_mod_cast hDY_i
  have hKtN : (0 : ℝ) < (Kt_num : ℝ) := by exact_mod_cast hKtN_i
  have hKtD : (0 : ℝ) < (Kt_den : ℝ) := by exact_mod_cast hKtD_i
  refine lem_geom_tail_Kt hq0 hq1 hqv hs7_gt hs7_lt 135 (by omega)
    (fun j => ((YTab.getD j []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    (fun j => ((YRTab.getD j []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    ((Kt_num : ℝ) / (Kt_den : ℝ)) Y_tail
    (div_pos hKtN hKtD) ((div_le_one hKtD).mpr (by exact_mod_cast hKt_le))
    hYt_lt1 hY0 hYR0 hc0_le1 ?_ ?_ hrho_lt1 ?_ ?_ hYt_ge hKt_contr
  · intro j hj
    have h1 : (((YTab.getD j []).getD 0 0 * S_INT : Int) : ℝ) ≤ ((rhoPowLo.getD j 0 * DEN_Y : Int) : ℝ) := by
      exact_mod_cast hY_rho_i j (by omega)
    push_cast at h1
    have h2 : ((YTab.getD j []).getD 0 0 : ℝ) / (DEN_Y : ℝ) ≤ ((rhoPowLo.getD j 0 : Int) : ℝ) / S_REAL := by
      rw [div_le_div_iff₀ hDY hS]; unfold S_REAL; exact h1
    exact le_trans h2 (hRhoPow j (by omega))
  · intro j hj
    have h1 : (((YRTab.getD j []).getD 0 0 * S_INT : Int) : ℝ) ≤ ((rhoPowLo.getD (j + 1) 0 * DEN_Y : Int) : ℝ) := by
      exact_mod_cast hYR_rho_i j (by omega)
    push_cast at h1
    have h2 : ((YRTab.getD j []).getD 0 0 : ℝ) / (DEN_Y : ℝ) ≤ ((rhoPowLo.getD (j + 1) 0 : Int) : ℝ) / S_REAL := by
      rw [div_le_div_iff₀ hDY hS]; unfold S_REAL; exact h1
    exact le_trans h2 (hRhoPow (j + 1) (by omega))
  · have h1 : (((YTab.getD 135 []).getD 0 0 * S_INT * Kt_den : Int) : ℝ) ≤
        ((Kt_num * rhoPowLo.getD 135 0 * DEN_Y : Int) : ℝ) := by exact_mod_cast hBase_i
    push_cast at h1
    have h2 : ((YTab.getD 135 []).getD 0 0 : ℝ) / (DEN_Y : ℝ) ≤
        ((Kt_num : ℝ) / (Kt_den : ℝ)) * (((rhoPowLo.getD 135 0 : Int) : ℝ) / S_REAL) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hDY (mul_pos hKtD hS)]
      unfold S_REAL; linarith only [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_left (hRhoPow 135 (by omega)) (div_nonneg (le_of_lt hKtN) (le_of_lt hKtD)))
  · intro m1 hm1 m2 hm2 hge
    have hc := hConv_i m1 hm1 m2 hm2
    simp only [hge, ↓reduceIte, decide_eq_true_eq] at hc
    have h1 : (((YRTab.getD m1 []).getD 0 0 * (YTab.getD m2 []).getD 0 0 * S_INT * Kt_den : Int) : ℝ) ≤
        ((Kt_num * rhoPowLo.getD (m1 + 1 + m2) 0 * DEN_Y * DEN_Y : Int) : ℝ) := by exact_mod_cast hc
    push_cast at h1
    have h2 : (((YRTab.getD m1 []).getD 0 0 : ℝ) / (DEN_Y : ℝ)) *
        (((YTab.getD m2 []).getD 0 0 : ℝ) / (DEN_Y : ℝ)) ≤
        ((Kt_num : ℝ) / (Kt_den : ℝ)) * (((rhoPowLo.getD (m1 + 1 + m2) 0 : Int) : ℝ) / S_REAL) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (mul_pos hDY hDY) (mul_pos hKtD hS)]
      unfold S_REAL; linarith only [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_left (hRhoPow (m1 + 1 + m2) (by omega)) (div_nonneg (le_of_lt hKtN) (le_of_lt hKtD)))


def uHiOfY (c_iv : Iv) (y_hi : Int) : Int :=
  let u_num := cdiv (c_iv.2 * y_hi) S_INT
  let u_den := S_INT + fdiv (c_iv.1 * (S_INT - y_hi)) S_INT
  cdiv (u_num * S_INT) u_den

def deficitOkY (c_iv : Iv) (y_hi : Int) : Bool :=
  0 ≤ y_hi && y_hi ≤ S_INT &&
  (let u_hi := uHiOfY c_iv y_hi
   let u_iv : Iv := (u_hi, u_hi)
   let t := ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv)
   0 ≤ u_hi && (ivMulNonneg t t).2 < S_INT)

def deficitHiOfY (c_iv : Iv) (y_hi : Int) : Int :=
  let u_hi := uHiOfY c_iv y_hi
  (ivLog1pUpper (u_hi, u_hi)).2

lemma deficitHiOfY_sound {c y : ℝ} {c_iv : Iv} {y_hi : Int}
    (hc_pos : 0 < c) (hc_mem : ivMem c c_iv) (hc_lo : 0 ≤ c_iv.1)
    (hy0 : 0 ≤ y) (hy_le : y ≤ (y_hi : ℝ) / S_REAL)
    (hok : deficitOkY c_iv y_hi = true) :
    Real.log (1 + c * y / (1 + c * (1 - y))) ≤ ((deficitHiOfY c_iv y_hi : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hSne : (S_INT : ℝ) ≠ 0 := ne_of_gt hS
  unfold deficitOkY at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hy_lo0, hy_leS⟩, hu_nn, ht2_lt⟩
  have hy_le1 : y ≤ 1 := le_trans hy_le ((div_le_one hS).mpr (by unfold S_REAL; exact_mod_cast hy_leS))
  have h1cy_pos : 0 < 1 + c * (1 - y) := by nlinarith only [hc_pos, hy_le1]
  have hu_pos_nn : 0 ≤ c * y / (1 + c * (1 - y)) := div_nonneg (mul_nonneg (le_of_lt hc_pos) hy0) (le_of_lt h1cy_pos)
  set u_num := cdiv (c_iv.2 * y_hi) S_INT
  set u_den := S_INT + fdiv (c_iv.1 * (S_INT - y_hi)) S_INT
  have hnum_le : c * y ≤ (u_num : ℝ) / S_REAL := by
    have hm := mul_le_mul hc_mem.2 hy_le hy0 (le_trans (le_of_lt hc_pos) hc_mem.2)
    have hrew : (c_iv.2 : ℝ) / S_REAL * ((y_hi : ℝ) / S_REAL) = (((c_iv.2 * y_hi : Int) : ℝ) / (S_INT : ℝ)) / S_REAL := by
      push_cast; unfold S_REAL; ring
    rw [hrew] at hm
    exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
  have hden_pos_int : 0 < u_den := by
    have h1 : 0 ≤ fdiv (c_iv.1 * (S_INT - y_hi)) S_INT := by
      unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg hc_lo (by omega)) (le_of_lt S_INT_pos)
    have hS0 := S_INT_pos; dsimp only [u_den]; omega
  have hden_ge : (u_den : ℝ) / S_REAL ≤ 1 + c * (1 - y) := by
    have h1my : ((S_INT - y_hi : Int) : ℝ) / S_REAL ≤ 1 - y := by
      have hrew : ((S_INT - y_hi : Int) : ℝ) / S_REAL = 1 - (y_hi : ℝ) / S_REAL := by
        push_cast; unfold S_REAL; field_simp [hSne]
      rw [hrew]; linarith only [hy_le]
    have h1my_nn : (0 : ℝ) ≤ ((S_INT - y_hi : Int) : ℝ) / S_REAL := div_nonneg (by exact_mod_cast (show 0 ≤ S_INT - y_hi by omega)) (le_of_lt hS)
    have hm := mul_le_mul hc_mem.1 h1my h1my_nn (le_of_lt hc_pos)
    have hfl := fdiv_le_div (a := c_iv.1 * (S_INT - y_hi)) S_INT_pos
    have hrew : (((c_iv.1 * (S_INT - y_hi) : Int) : ℝ) / (S_INT : ℝ)) / S_REAL =
        (c_iv.1 : ℝ) / S_REAL * (((S_INT - y_hi : Int) : ℝ) / S_REAL) := by
      push_cast; unfold S_REAL; ring
    have hf_le : ((fdiv (c_iv.1 * (S_INT - y_hi)) S_INT : Int) : ℝ) / S_REAL ≤ c * (1 - y) :=
      le_trans (div_le_div_of_nonneg_right hfl (le_of_lt hS)) (by rw [hrew]; exact hm)
    have hrew2 : (u_den : ℝ) / S_REAL = 1 + ((fdiv (c_iv.1 * (S_INT - y_hi)) S_INT : Int) : ℝ) / S_REAL := by
      dsimp only [u_den]; push_cast; unfold S_REAL; field_simp [hSne]
    rw [hrew2]; linarith only [hf_le]
  have hden_posR : 0 < (u_den : ℝ) / S_REAL := div_pos (by exact_mod_cast hden_pos_int) hS
  have hu_le : c * y / (1 + c * (1 - y)) ≤ (uHiOfY c_iv y_hi : ℝ) / S_REAL := by
    have h1 := div_le_div₀ (le_trans (mul_nonneg (le_of_lt hc_pos) hy0) hnum_le) hnum_le hden_posR hden_ge
    have hrew : ((u_num : ℝ) / S_REAL) / ((u_den : ℝ) / S_REAL) =
        (((u_num * S_INT : Int) : ℝ) / (u_den : ℝ)) / S_REAL := by
      push_cast; unfold S_REAL; field_simp [ne_of_gt hS, ne_of_gt (show (0 : ℝ) < (u_den : ℝ) by exact_mod_cast hden_pos_int)]
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdiv hden_pos_int) (le_of_lt hS))
  have hlog_mono : Real.log (1 + c * y / (1 + c * (1 - y))) ≤ Real.log (1 + (uHiOfY c_iv y_hi : ℝ) / S_REAL) :=
    Real.log_le_log (by linarith only [hu_pos_nn]) (by linarith only [hu_le])
  have hpt_mem : ivMem ((uHiOfY c_iv y_hi : ℝ) / S_REAL) (uHiOfY c_iv y_hi, uHiOfY c_iv y_hi) :=
    ⟨le_refl _, le_refl _⟩
  exact le_trans hlog_mono (ivLog1pUpper_sound (div_nonneg (by exact_mod_cast hu_nn) (le_of_lt hS)) hpt_mem hu_nn ht2_lt)

def checkLamLoTab (lamLo : List Int) (lamLoTab : List (List Int)) : Bool :=
  (List.range 7).all fun i =>
    let li := lamLo.getD i 0
    let row := lamLoTab.getD i []
    0 ≤ li && row.getD 0 0 == S_INT &&
    (List.range 135).all fun m =>
      row.getD (m + 1) 0 == fdiv (row.getD m 0 * li) S_INT

lemma checkLamLoTab_sound {lam : Fin 7 → ℝ} {lamLo : List Int} {lamLoTab : List (List Int)}
    (hlam : ∀ i : Fin 7, ((lamLo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lam i)
    (hchk : checkLamLoTab lamLo lamLoTab = true) :
    ∀ i : Fin 7, ∀ m ≤ 135,
      0 ≤ (lamLoTab.getD i.val []).getD m 0 ∧
      (((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL ≤ lam i ^ m := by
  have hS := S_REAL_pos
  unfold checkLamLoTab at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  intro i m hm
  have hi := hchk i.val i.isLt
  have hli0 : 0 ≤ lamLo.getD i.val 0 := hi.1.1
  have hliR : (0 : ℝ) ≤ (lamLo.getD i.val 0 : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hli0) (le_of_lt hS)
  have hlam0 : 0 ≤ lam i := le_trans hliR (hlam i)
  induction m with
  | zero =>
    rw [hi.1.2, pow_zero]
    exact ⟨le_of_lt S_INT_pos, by unfold S_REAL at hS ⊢; rw [div_self (ne_of_gt hS)]⟩
  | succ k ih =>
    have hprev := ih (by omega)
    rw [hi.2 k (by omega), pow_succ]
    have hnn : 0 ≤ fdiv ((lamLoTab.getD i.val []).getD k 0 * lamLo.getD i.val 0) S_INT := by
      unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg hprev.1 hli0) (le_of_lt S_INT_pos)
    refine ⟨hnn, ?_⟩
    have hf := fdiv_le_div (a := (lamLoTab.getD i.val []).getD k 0 * lamLo.getD i.val 0) S_INT_pos
    have hrew : ((((lamLoTab.getD i.val []).getD k 0 * lamLo.getD i.val 0 : Int) : ℝ) / S_REAL) / S_REAL =
        (((lamLoTab.getD i.val []).getD k 0 : Int) : ℝ) / S_REAL * ((lamLo.getD i.val 0 : ℝ) / S_REAL) := by
      push_cast; unfold S_REAL; ring
    calc
      ((fdiv ((lamLoTab.getD i.val []).getD k 0 * lamLo.getD i.val 0) S_INT : Int) : ℝ) / S_REAL
        ≤ ((((lamLoTab.getD i.val []).getD k 0 * lamLo.getD i.val 0 : Int) : ℝ) / S_REAL) / S_REAL :=
          div_le_div_of_nonneg_right hf (le_of_lt hS)
      _ = (((lamLoTab.getD i.val []).getD k 0 : Int) : ℝ) / S_REAL * ((lamLo.getD i.val 0 : ℝ) / S_REAL) := hrew
      _ ≤ lam i ^ k * lam i := mul_le_mul hprev.2 (hlam i) hliR (pow_nonneg hlam0 k)

def envSupLo (A_lo : List Int) (lamLoTab : List (List Int)) (m : Nat) : Int :=
  (List.range 7).foldl (fun acc i => acc + fdiv (A_lo.getD i 0 * (lamLoTab.getD i []).getD m 0) S_INT) 0

lemma envSupLo_sound {A_w lam : Fin 7 → ℝ} {A_lo : List Int} {lamLoTab : List (List Int)}
    (hA : ∀ i : Fin 7, 0 ≤ A_lo.getD i.val 0 ∧ ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ A_w i)
    (hlamTab : ∀ i : Fin 7, ∀ m ≤ 135,
      0 ≤ (lamLoTab.getD i.val []).getD m 0 ∧ (((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL ≤ lam i ^ m)
    {m : Nat} (hm : m ≤ 135) :
    ((envSupLo A_lo lamLoTab m : Int) : ℝ) / S_REAL ≤ ∑ i : Fin 7, A_w i * lam i ^ m := by
  have hS := S_REAL_pos
  unfold envSupLo
  have hfold : ∀ n ≤ 7,
      ((((List.range n).foldl (fun acc i => acc + fdiv (A_lo.getD i 0 * (lamLoTab.getD i []).getD m 0) S_INT) 0 : Int) : ℝ)) / S_REAL =
      ∑ i ∈ Finset.range n, ((fdiv (A_lo.getD i 0 * (lamLoTab.getD i []).getD m 0) S_INT : Int) : ℝ) / S_REAL := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      push_cast; rw [add_div, ih (by omega)]
  rw [hfold 7 (le_refl _), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  have hAi := hA i
  have hli := hlamTab i m hm
  have hA_nn : 0 ≤ A_w i := le_trans (div_nonneg (by exact_mod_cast hAi.1) (le_of_lt hS)) hAi.2
  have hliR : (0 : ℝ) ≤ (((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL :=
    div_nonneg (by exact_mod_cast hli.1) (le_of_lt hS)
  have hf := fdiv_le_div (a := A_lo.getD i.val 0 * (lamLoTab.getD i.val []).getD m 0) S_INT_pos
  have hrew : ((((A_lo.getD i.val 0 * (lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL)) / S_REAL =
      ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL * ((((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL) := by
    push_cast; unfold S_REAL; ring
  calc
    ((fdiv (A_lo.getD i.val 0 * (lamLoTab.getD i.val []).getD m 0) S_INT : Int) : ℝ) / S_REAL
      ≤ ((((A_lo.getD i.val 0 * (lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL)) / S_REAL :=
        div_le_div_of_nonneg_right hf (le_of_lt hS)
    _ = ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL * ((((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL) := hrew
    _ ≤ A_w i * lam i ^ m := mul_le_mul hAi.2 hli.2 hliR hA_nn

def checkEnvelopeMid (c_iv : Iv) (DEN_Y : Int) (A_lo : List Int) (lamLoTab YTab : List (List Int)) : Bool :=
  0 < DEN_Y &&
  (List.range 136).all fun m =>
    let ym := (YTab.getD m []).getD 0 0
    let y_hi := cdiv (ym * S_INT) DEN_Y
    0 ≤ ym && ym ≤ DEN_Y && deficitOkY c_iv y_hi &&
    deficitHiOfY c_iv y_hi ≤ envSupLo A_lo lamLoTab m

lemma checkEnvelopeMid_sound {q v : ℝ} {c_iv : Iv} {DEN_Y : Int}
    {A_w lam : Fin 7 → ℝ} {A_lo : List Int} {lamLoTab YTab : List (List Int)}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hrv : (1 - q)⁻¹ < v)
    (hc_mem : ivMem (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) c_iv) (hc_lo : 0 ≤ c_iv.1)
    (hA : ∀ i : Fin 7, 0 ≤ A_lo.getD i.val 0 ∧ ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ A_w i)
    (hlamTab : ∀ i : Fin 7, ∀ m ≤ 135,
      0 ≤ (lamLoTab.getD i.val []).getD m 0 ∧ (((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL ≤ lam i ^ m)
    (hY0 : ∀ F : PlaneForest, F.size ≤ 135 →
      Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ ((YTab.getD F.size []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    (hchk : checkEnvelopeMid c_iv DEN_Y A_lo lamLoTab YTab = true) :
    ∀ L : PlaneForest, L.size ≤ 135 →
      let r := (1 - q)⁻¹
      let c := (r - 1) * v / (v - r)
      let y := Y_pt (wCoeff q L) r v
      Real.log (1 + c * y / (1 + c * (1 - y))) ≤ ∑ i : Fin 7, A_w i * lam i ^ L.size := by
  have hS := S_REAL_pos
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans (inv_pos.mpr h1mq) hrv
  have hc_pos : 0 < ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹) := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  unfold checkEnvelopeMid at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨hDY_i, hall⟩
  have hDY : (0 : ℝ) < (DEN_Y : ℝ) := by exact_mod_cast hDY_i
  intro L hL
  rcases hall L.size (by omega) with ⟨⟨⟨_, _⟩, hok⟩, hdef_le⟩
  have hy_nn : 0 ≤ Y_pt (wCoeff q L) (1 - q)⁻¹ v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hy_le : Y_pt (wCoeff q L) (1 - q)⁻¹ v ≤
      ((cdiv ((YTab.getD L.size []).getD 0 0 * S_INT) DEN_Y : Int) : ℝ) / S_REAL := by
    have h1 := hY0 L hL
    have hc := div_le_cdiv (a := (YTab.getD L.size []).getD 0 0 * S_INT) hDY_i
    have hrew : ((YTab.getD L.size []).getD 0 0 : ℝ) / (DEN_Y : ℝ) =
        (((YTab.getD L.size []).getD 0 0 * S_INT : Int) : ℝ) / (DEN_Y : ℝ) / S_REAL := by
      have hSne : (S_INT : ℝ) ≠ 0 := ne_of_gt hS
      push_cast; unfold S_REAL; field_simp [hSne, ne_of_gt hDY]
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right hc (le_of_lt hS))
  have h1 := deficitHiOfY_sound hc_pos hc_mem hc_lo hy_nn hy_le hok
  have h2 : ((deficitHiOfY c_iv (cdiv ((YTab.getD L.size []).getD 0 0 * S_INT) DEN_Y) : Int) : ℝ) / S_REAL ≤
      ((envSupLo A_lo lamLoTab L.size : Int) : ℝ) / S_REAL :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdef_le) (le_of_lt hS)
  exact le_trans (le_trans h1 h2) (envSupLo_sound hA hlamTab hL)

def checkEnvelopeTail (c_iv : Iv) (Kt_hi Y_tail_hi : Int) (A_lo lamOverRhoLo : List Int)
    (geRhoMask : List Bool) : Bool :=
  0 ≤ Y_tail_hi && Y_tail_hi < S_INT &&
  (let num := cdiv (c_iv.2 * Kt_hi) S_INT
   let den := S_INT + fdiv (c_iv.1 * (S_INT - Y_tail_hi)) S_INT
   let tail_req := cdiv (num * S_INT) den
   let tail_sup := (List.range 7).foldl (fun acc i =>
     if geRhoMask.getD i false then
       acc + fdiv (A_lo.getD i 0 * intPowLo (lamOverRhoLo.getD i 0) 136) S_INT
     else acc) 0
   tail_req ≤ tail_sup)

lemma checkEnvelopeTail_sound {q v rho_last K_t Y_tail : ℝ} {c_iv : Iv} {Kt_hi Y_tail_hi : Int}
    {A_w lam : Fin 7 → ℝ} {A_lo lamOverRhoLo : List Int} {geRhoMask : List Bool}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hrv : (1 - q)⁻¹ < v)
    (hc_mem : ivMem (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) c_iv) (hc_lo : 0 ≤ c_iv.1)
    (hrho_pos : 0 < rho_last) (hrho_lt1 : rho_last < 1)
    (hKt_pos : 0 < K_t) (hKt_le : K_t ≤ (Kt_hi : ℝ) / S_REAL)
    (hYt_le : Y_tail ≤ (Y_tail_hi : ℝ) / S_REAL)
    (hYt_ge : K_t * rho_last ^ 135 ≤ Y_tail)
    (hA : ∀ i : Fin 7, 0 ≤ A_lo.getD i.val 0 ∧ ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ A_w i)
    (hlam_nn : ∀ i : Fin 7, 0 ≤ lam i)
    (hmask : ∀ i : Fin 7, geRhoMask.getD i.val false = true →
      rho_last ≤ lam i ∧ 0 ≤ lamOverRhoLo.getD i.val 0 ∧
      ((lamOverRhoLo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lam i / rho_last)
    (hKt_bd : ∀ F : PlaneForest, 135 ≤ F.size → Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ K_t * rho_last ^ F.size)
    (hchk : checkEnvelopeTail c_iv Kt_hi Y_tail_hi A_lo lamOverRhoLo geRhoMask = true) :
    ∀ L : PlaneForest, 136 ≤ L.size →
      let r := (1 - q)⁻¹
      let c := (r - 1) * v / (v - r)
      let y := Y_pt (wCoeff q L) r v
      Real.log (1 + c * y / (1 + c * (1 - y))) ≤ ∑ i : Fin 7, A_w i * lam i ^ L.size := by
  have hS := S_REAL_pos
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans (inv_pos.mpr h1mq) hrv
  set c := ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  unfold checkEnvelopeTail at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hYt0, hYtS⟩, htail_int⟩
  set u_num := cdiv (c_iv.2 * Kt_hi) S_INT
  set u_den := S_INT + fdiv (c_iv.1 * (S_INT - Y_tail_hi)) S_INT
  have hden_pos_int : 0 < u_den := by
    have h1 : 0 ≤ fdiv (c_iv.1 * (S_INT - Y_tail_hi)) S_INT := by
      unfold fdiv; exact Int.ediv_nonneg (Int.mul_nonneg hc_lo (by omega)) (le_of_lt S_INT_pos)
    have hS0 := S_INT_pos; dsimp only [u_den]; omega
  have hYt_lt1 : Y_tail < 1 := lt_of_le_of_lt hYt_le ((div_lt_one hS).mpr (by unfold S_REAL; exact_mod_cast hYtS))
  have hSne : (S_INT : ℝ) ≠ 0 := ne_of_gt hS
  have hreq_le : c * K_t / (1 + c * (1 - Y_tail)) ≤ ((cdiv (u_num * S_INT) u_den : Int) : ℝ) / S_REAL := by
    have hnum_le : c * K_t ≤ (u_num : ℝ) / S_REAL := by
      have hm := mul_le_mul hc_mem.2 hKt_le (le_of_lt hKt_pos) (le_trans (le_of_lt hc_pos) hc_mem.2)
      have hrew : (c_iv.2 : ℝ) / S_REAL * ((Kt_hi : ℝ) / S_REAL) = (((c_iv.2 * Kt_hi : Int) : ℝ) / (S_INT : ℝ)) / S_REAL := by
        push_cast; unfold S_REAL; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
    have hden_ge : (u_den : ℝ) / S_REAL ≤ 1 + c * (1 - Y_tail) := by
      have h1m : ((S_INT - Y_tail_hi : Int) : ℝ) / S_REAL ≤ 1 - Y_tail := by
        have hrew : ((S_INT - Y_tail_hi : Int) : ℝ) / S_REAL = 1 - (Y_tail_hi : ℝ) / S_REAL := by
          push_cast; unfold S_REAL; field_simp [hSne]
        rw [hrew]; linarith only [hYt_le]
      have h1m_nn : (0 : ℝ) ≤ ((S_INT - Y_tail_hi : Int) : ℝ) / S_REAL :=
        div_nonneg (by exact_mod_cast (show 0 ≤ S_INT - Y_tail_hi by omega)) (le_of_lt hS)
      have hm := mul_le_mul hc_mem.1 h1m h1m_nn (le_of_lt hc_pos)
      have hf := fdiv_le_div (a := c_iv.1 * (S_INT - Y_tail_hi)) S_INT_pos
      have hrew : (((c_iv.1 * (S_INT - Y_tail_hi) : Int) : ℝ) / (S_INT : ℝ)) / S_REAL =
          (c_iv.1 : ℝ) / S_REAL * (((S_INT - Y_tail_hi : Int) : ℝ) / S_REAL) := by
        push_cast; unfold S_REAL; ring
      have hf_le : ((fdiv (c_iv.1 * (S_INT - Y_tail_hi)) S_INT : Int) : ℝ) / S_REAL ≤ c * (1 - Y_tail) :=
        le_trans (div_le_div_of_nonneg_right hf (le_of_lt hS)) (by rw [hrew]; exact hm)
      have hrew2 : (u_den : ℝ) / S_REAL = 1 + ((fdiv (c_iv.1 * (S_INT - Y_tail_hi)) S_INT : Int) : ℝ) / S_REAL := by
        dsimp only [u_den]; push_cast; unfold S_REAL; field_simp [hSne]
      rw [hrew2]; linarith only [hf_le]
    have hden_posR : 0 < (u_den : ℝ) / S_REAL := div_pos (by exact_mod_cast hden_pos_int) hS
    have h1 := div_le_div₀ (le_trans (mul_nonneg (le_of_lt hc_pos) (le_of_lt hKt_pos)) hnum_le) hnum_le hden_posR hden_ge
    have hrew : ((u_num : ℝ) / S_REAL) / ((u_den : ℝ) / S_REAL) = (((u_num * S_INT : Int) : ℝ) / (u_den : ℝ)) / S_REAL := by
      push_cast; unfold S_REAL; field_simp [ne_of_gt hS, ne_of_gt (show (0 : ℝ) < (u_den : ℝ) by exact_mod_cast hden_pos_int)]
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdiv hden_pos_int) (le_of_lt hS))
  intro L hL
  set m := L.size
  set y := Y_pt (wCoeff q L) (1 - q)⁻¹ v
  have hy_nn : 0 ≤ y := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hy_Kt : y ≤ K_t * rho_last ^ m := hKt_bd L (by omega)
  have hy_Yt : y ≤ Y_tail := le_trans hy_Kt
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hrho_pos) (le_of_lt hrho_lt1) (by omega)) (le_of_lt hKt_pos)) hYt_ge)
  have h1cYt_pos : 0 < 1 + c * (1 - Y_tail) := by nlinarith only [hc_pos, hYt_lt1]
  have h1cy_ge : 1 + c * (1 - Y_tail) ≤ 1 + c * (1 - y) := by nlinarith only [hc_pos, hy_Yt]
  have hlog_le_u : Real.log (1 + c * y / (1 + c * (1 - y))) ≤ c * y / (1 + c * (1 - y)) := by
    have hpos : 0 < 1 + c * y / (1 + c * (1 - y)) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (le_of_lt hc_pos) hy_nn) (lt_of_lt_of_le h1cYt_pos h1cy_ge).le)
    linarith only [Real.log_le_sub_one_of_pos hpos]
  have hu_le : c * y / (1 + c * (1 - y)) ≤ (c * K_t / (1 + c * (1 - Y_tail))) * rho_last ^ m := by
    have hnum : c * y ≤ c * K_t * rho_last ^ m := by
      have := mul_le_mul_of_nonneg_left hy_Kt (le_of_lt hc_pos); linarith only [this]
    have hdiv := div_le_div₀ (by positivity) hnum h1cYt_pos h1cy_ge
    have hrhs : c * K_t * rho_last ^ m / (1 + c * (1 - Y_tail)) = c * K_t / (1 + c * (1 - Y_tail)) * rho_last ^ m := by ring
    exact le_trans hdiv (le_of_eq hrhs)
  have hsup_le : ((((List.range 7).foldl (fun acc i =>
      if geRhoMask.getD i false then
        acc + fdiv (A_lo.getD i 0 * intPowLo (lamOverRhoLo.getD i 0) 136) S_INT
      else acc) 0 : Int) : ℝ) / S_REAL) * rho_last ^ m ≤ ∑ i : Fin 7, A_w i * lam i ^ m := by
    have hfold : ∀ n ≤ 7,
        ((((List.range n).foldl (fun acc i =>
          if geRhoMask.getD i false then
            acc + fdiv (A_lo.getD i 0 * intPowLo (lamOverRhoLo.getD i 0) 136) S_INT
          else acc) 0 : Int) : ℝ)) / S_REAL =
        ∑ i ∈ Finset.range n,
          if geRhoMask.getD i false then
            ((fdiv (A_lo.getD i 0 * intPowLo (lamOverRhoLo.getD i 0) 136) S_INT : Int) : ℝ) / S_REAL
          else 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        split_ifs
        · push_cast; rw [add_div, ih (by omega)]
        · rw [add_zero, ih (by omega)]
    rw [hfold 7 (le_refl _), ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hAi := hA i
    have hA_nn : 0 ≤ A_w i := le_trans (div_nonneg (by exact_mod_cast hAi.1) (le_of_lt hS)) hAi.2
    split_ifs with hm_i
    · rcases hmask i hm_i with ⟨hge_rho, hlo0, hlo_le⟩
      have hpow := intPowLo_sound hlo0 hlo_le 136
      have hrat_ge1 : 1 ≤ lam i / rho_last := (one_le_div hrho_pos).mpr hge_rho
      have hpow_mono : (lam i / rho_last) ^ 136 ≤ (lam i / rho_last) ^ m := pow_le_pow_right₀ hrat_ge1 hL
      have hpow_le : ((intPowLo (lamOverRhoLo.getD i.val 0) 136 : Int) : ℝ) / S_REAL ≤ (lam i / rho_last) ^ m :=
        le_trans hpow.2 hpow_mono
      have hf := fdiv_le_div (a := A_lo.getD i.val 0 * intPowLo (lamOverRhoLo.getD i.val 0) 136) S_INT_pos
      have hrew : ((((A_lo.getD i.val 0 * intPowLo (lamOverRhoLo.getD i.val 0) 136 : Int) : ℝ) / (S_INT : ℝ))) / S_REAL =
          ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL * (((intPowLo (lamOverRhoLo.getD i.val 0) 136 : Int) : ℝ) / S_REAL) := by
        push_cast; unfold S_REAL; ring
      have hterm1 : ((fdiv (A_lo.getD i.val 0 * intPowLo (lamOverRhoLo.getD i.val 0) 136) S_INT : Int) : ℝ) / S_REAL ≤
          A_w i * (lam i / rho_last) ^ m :=
        le_trans (div_le_div_of_nonneg_right hf (le_of_lt hS))
          (by rw [hrew]; exact mul_le_mul hAi.2 hpow_le (div_nonneg (by exact_mod_cast hpow.1) (le_of_lt hS)) hA_nn)
      have hmul := mul_le_mul_of_nonneg_right hterm1 (pow_nonneg (le_of_lt hrho_pos) m)
      have hcancel : A_w i * (lam i / rho_last) ^ m * rho_last ^ m = A_w i * lam i ^ m := by
        rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (ne_of_gt hrho_pos)]
      rwa [hcancel] at hmul
    · rw [zero_mul]; exact mul_nonneg hA_nn (pow_nonneg (hlam_nn i) m)
  have hmid : ((cdiv (u_num * S_INT) u_den : Int) : ℝ) / S_REAL ≤
      ((((List.range 7).foldl (fun acc i =>
        if geRhoMask.getD i false then
          acc + fdiv (A_lo.getD i 0 * intPowLo (lamOverRhoLo.getD i 0) 136) S_INT
        else acc) 0 : Int) : ℝ) / S_REAL) :=
    div_le_div_of_nonneg_right (by exact_mod_cast htail_int) (le_of_lt hS)
  exact le_trans (le_trans hlog_le_u hu_le)
    (le_trans (mul_le_mul_of_nonneg_right (le_trans hreq_le hmid) (pow_nonneg (le_of_lt hrho_pos) m)) hsup_le)

def lookupCanon (l : List (PlaneForest × Int)) (F : PlaneForest) : Int :=
  match l with
  | [] => 0
  | (F', v) :: rest => if F' = F then v else lookupCanon rest F

lemma lookupCanon_eq_of_nodup {fs : List PlaneForest} {vs : List Int}
    (hnd : fs.Nodup) (hlen : fs.length = vs.length) (i : Nat) (hi : i < fs.length) :
    lookupCanon (fs.zip vs) fs[i] = vs[i]'(by omega) := by
  induction fs generalizing vs i with
  | nil => simp at hi
  | cons a t ih =>
    cases vs with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.zip_cons_cons, lookupCanon]
      rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp
      | succ k =>
        have hne : a ≠ t[k]'(by simp at hi; omega) := fun h => hnd.1 (h ▸ List.getElem_mem _)
        simp only [List.getElem_cons_succ, hne, ↓reduceIte]
        exact ih hnd.2 (by simp at hlen; omega) k (by simp at hi; omega)

def smallSavingsRow (c_iv : Iv) (env_m : Int) (y0s rms : List Int) : Bool × Int :=
  (y0s.zip rms).foldl (fun (ok, acc) (y0, rm) =>
    let d_hi := deficitHiOfY c_iv y0
    let delta := env_m - d_hi
    let stepOk := ok && deficitOkY c_iv y0 && (0 ≤ rm) && (0 ≤ delta)
    (stepOk, acc + fdiv (rm * delta) S_INT)) (true, 0)

def smallSavingsRowEntry (c_iv : Iv) (A_lo : List Int) (lamLoTab y0Table rhoMirTable : List (List Int))
    (m : Nat) : Bool × Int :=
  let env_m := envSupLo A_lo lamLoTab m
  let y0s := y0Table.getD m []
  let rms := rhoMirTable.getD m []
  let r := smallSavingsRow c_iv env_m y0s rms
  (r.1 && (y0s.length == rms.length), r.2)

def checkSmallDeltaAndMargin (c_iv X_final_iv : Iv) (A_lo A_hi mu_hi_int : List Int)
    (lamLoTab y0Table rhoMirTable : List (List Int)) : Bool :=
  let rowRes := (List.range 8).map (smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable)
  let allRowsOk := rowRes.all (fun p => p.1)
  let savingsLo := rowRes.foldl (fun acc p => acc + p.2) 0
  let costHi := (List.range 7).foldl (fun acc i => acc + cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT) 0
  let alphaLo := (ivLogLower X_final_iv).1
  allRowsOk && (costHi - savingsLo < alphaLo)

private lemma smallSavingsRow_foldl_sound (c_iv : Iv) (env_m : Int) (pairs : List (Int × Int)) :
    ∀ (ok0 : Bool) (acc0 : Int),
      (pairs.foldl (fun (ok, acc) (y0, rm) =>
        let d_hi := deficitHiOfY c_iv y0
        let delta := env_m - d_hi
        let stepOk := ok && deficitOkY c_iv y0 && (0 ≤ rm) && (0 ≤ delta)
        (stepOk, acc + fdiv (rm * delta) S_INT)) (ok0, acc0)).1 = true →
        ok0 = true ∧
        (∀ p ∈ pairs, deficitOkY c_iv p.1 = true ∧ 0 ≤ p.2 ∧ 0 ≤ env_m - deficitHiOfY c_iv p.1) ∧
        (((pairs.foldl (fun (ok, acc) (y0, rm) =>
          let d_hi := deficitHiOfY c_iv y0
          let delta := env_m - d_hi
          let stepOk := ok && deficitOkY c_iv y0 && (0 ≤ rm) && (0 ≤ delta)
          (stepOk, acc + fdiv (rm * delta) S_INT)) (ok0, acc0)).2 : ℝ) / S_REAL ≤ (acc0 : ℝ) / S_REAL +
          (pairs.map fun p => (((env_m - deficitHiOfY c_iv p.1 : Int) : ℝ) / S_REAL) * ((p.2 : ℝ) / S_REAL)).sum) := by
  have hS := S_REAL_pos
  induction pairs with
  | nil =>
    intro ok0 acc0 h
    exact ⟨h, fun _ hp => by simp at hp, by simp⟩
  | cons a t ih =>
    intro ok0 acc0 h
    simp only [List.foldl_cons] at h ⊢
    have hstep := ih (ok0 && deficitOkY c_iv a.1 && decide (0 ≤ a.2) && decide (0 ≤ env_m - deficitHiOfY c_iv a.1))
      (acc0 + fdiv (a.2 * (env_m - deficitHiOfY c_iv a.1)) S_INT) h
    have h0 := hstep.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    rcases h0 with ⟨⟨⟨hok0, hdok⟩, harm⟩, hdel⟩
    refine ⟨hok0, fun p hp => ?_, ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hpt
      · exact ⟨hdok, harm, hdel⟩
      · exact hstep.2.1 p hpt
    · simp only [List.map_cons, List.sum_cons]
      have hterm : ((fdiv (a.2 * (env_m - deficitHiOfY c_iv a.1)) S_INT : Int) : ℝ) / S_REAL ≤
          (((env_m - deficitHiOfY c_iv a.1 : Int) : ℝ) / S_REAL) * ((a.2 : ℝ) / S_REAL) := by
        have hf := fdiv_le_div (a := a.2 * (env_m - deficitHiOfY c_iv a.1)) S_INT_pos
        have hrew : ((((a.2 * (env_m - deficitHiOfY c_iv a.1) : Int) : ℝ) / (S_INT : ℝ))) / S_REAL =
            (((env_m - deficitHiOfY c_iv a.1 : Int) : ℝ) / S_REAL) * ((a.2 : ℝ) / S_REAL) := by
          push_cast; unfold S_REAL; ring
        rw [← hrew]; exact div_le_div_of_nonneg_right hf (le_of_lt hS)
      have hacc_eq : ((acc0 + fdiv (a.2 * (env_m - deficitHiOfY c_iv a.1)) S_INT : Int) : ℝ) / S_REAL =
          (acc0 : ℝ) / S_REAL + ((fdiv (a.2 * (env_m - deficitHiOfY c_iv a.1)) S_INT : Int) : ℝ) / S_REAL := by
        push_cast; rw [add_div]
      linarith only [hstep.2.2, hacc_eq, hterm]

private lemma finset_sum_smallForests (g : PlaneForest → ℝ) :
    ∑ F ∈ smallForestsFinset 7, g F =
      ∑ m ∈ Finset.range 8, ((canonForests m).map g).sum := by
  have hnd_all : (smallForestsList 7).Nodup := by
    unfold smallForestsList
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => nodup_canonForests m, ?_⟩
    exact List.nodup_range.imp fun {m₁ m₂} hne F h1 h2 => by
      have s1 := size_of_mem_canonForests m₁ F h1
      have s2 := size_of_mem_canonForests m₂ F h2
      exact hne (by omega)
  unfold smallForestsFinset
  rw [List.sum_toFinset g hnd_all]
  unfold smallForestsList
  have hflat : ∀ l : List Nat, ((l.flatMap fun m => (canonForests m).map g).sum) =
      (l.map fun m => ((canonForests m).map g).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [List.map_flatMap, hflat]
  have hsum_range : ∀ n : Nat, (((List.range n).map fun m => ((canonForests m).map g).sum).sum) =
      ∑ m ∈ Finset.range n, ((canonForests m).map g).sum := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Finset.sum_range_succ, ih]
  exact hsum_range 8

theorem envelope_and_margin_sound {z q v rho_last K_t Y_tail : ℝ}
    {c_iv X_final_iv : Iv} {DEN_Y Kt_hi Y_tail_hi : Int}
    {A_w lam mu_hi : Fin 7 → ℝ} {A_lo A_hi mu_hi_int lamOverRhoLo : List Int}
    {geRhoMask : List Bool} {lamLoTab YTab y0Table rhoMirTable : List (List Int)}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hc_mem : ivMem (((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) c_iv) (hc_lo : 0 ≤ c_iv.1)
    (hX_ge1 : 1 ≤ z * (1 - q * v)⁻¹ * (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) / rhoDom)
    (hX_mem : ivMem (z * (1 - q * v)⁻¹ * (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) / rhoDom) X_final_iv)
    (hrho_pos : 0 < rho_last) (hrho_lt1 : rho_last < 1)
    (hKt_pos : 0 < K_t) (hKt_le : K_t ≤ (Kt_hi : ℝ) / S_REAL)
    (hYt_le : Y_tail ≤ (Y_tail_hi : ℝ) / S_REAL) (hYt_ge : K_t * rho_last ^ 135 ≤ Y_tail)
    (hA_lo : ∀ i : Fin 7, 0 ≤ A_lo.getD i.val 0 ∧ ((A_lo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ A_w i)
    (hA_hi : ∀ i : Fin 7, A_w i ≤ ((A_hi.getD i.val 0 : Int) : ℝ) / S_REAL)
    (hmu_hi : ∀ i : Fin 7, 0 ≤ mu_hi i ∧ mu_hi i ≤ ((mu_hi_int.getD i.val 0 : Int) : ℝ) / S_REAL)
    (hlam_nn : ∀ i : Fin 7, 0 ≤ lam i)
    (hlamTab : ∀ i : Fin 7, ∀ m ≤ 135,
      0 ≤ (lamLoTab.getD i.val []).getD m 0 ∧ (((lamLoTab.getD i.val []).getD m 0 : Int) : ℝ) / S_REAL ≤ lam i ^ m)
    (hmask : ∀ i : Fin 7, geRhoMask.getD i.val false = true →
      rho_last ≤ lam i ∧ 0 ≤ lamOverRhoLo.getD i.val 0 ∧
      ((lamOverRhoLo.getD i.val 0 : Int) : ℝ) / S_REAL ≤ lam i / rho_last)
    (hY0 : ∀ F : PlaneForest, F.size ≤ 135 →
      Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ ((YTab.getD F.size []).getD 0 0 : ℝ) / (DEN_Y : ℝ))
    (hKt_bd : ∀ F : PlaneForest, 135 ≤ F.size → Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ K_t * rho_last ^ F.size)
    (hy0_ok : ∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) =>
      Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ (y0 : ℝ) / S_REAL) (canonForests m) (y0Table.getD m []))
    (hrhoMir_ok : ∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (rm : Int) =>
      DerivSummable (OF_coeff qRho F.mirror) (3 / 2) ∧
      (rm : ℝ) / S_REAL ≤ rhoDom ^ F.mirror.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F.mirror) (3 / 2)).toReal +
         (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F.mirror) (3 / 2)))
      (canonForests m) (rhoMirTable.getD m []))
    (hEnvMid : checkEnvelopeMid c_iv DEN_Y A_lo lamLoTab YTab = true)
    (hEnvTail : checkEnvelopeTail c_iv Kt_hi Y_tail_hi A_lo lamOverRhoLo geRhoMask = true)
    (hMargin : checkSmallDeltaAndMargin c_iv X_final_iv A_lo A_hi mu_hi_int lamLoTab y0Table rhoMirTable = true) :
    ∃ (deltaF rho_lo : PlaneForest → ℝ),
      (∀ F ∈ smallForestsFinset 7, 0 ≤ deltaF F) ∧
      (∀ L : PlaneForest,
        let r := (1 - q)⁻¹
        let c := (r - 1) * v / (v - r)
        let y := Y_pt (wCoeff q L) r v
        Real.log (1 + c * y / (1 + c * (1 - y))) ≤
          (∑ i : Fin 7, A_w i * lam i ^ L.size) - (if L ∈ smallForestsFinset 7 then deltaF L else 0)) ∧
      (∀ F ∈ smallForestsFinset 7, ∀ ε : ℝ, 0 < ε →
        ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
          rho_lo F - ε ≤
            (∑' p : PlaneForest × PlaneForest, domWeight w p * (countRightSib F.mirror p.1 + countRightSib F.mirror p.2.mirror)) / S2_re w) ∧
      ((∑ i : Fin 7, A_w i * mu_hi i) - (∑ F ∈ smallForestsFinset 7, deltaF F * rho_lo F) <
        Real.log (z * (1 - q * v)⁻¹ * (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) / rhoDom)) := by
  have _ := hqv
  have hS := S_REAL_pos
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hv_pos : 0 < v := lt_trans (inv_pos.mpr h1mq) hrv
  have hc_pos : 0 < ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹) := div_pos (mul_pos (by linarith) hv_pos) (by linarith)
  let y0Val : PlaneForest → Int := fun F => lookupCanon ((canonForests F.size).zip (y0Table.getD F.size [])) F
  let rmVal : PlaneForest → Int := fun F => lookupCanon ((canonForests F.size).zip (rhoMirTable.getD F.size [])) F
  let deltaF : PlaneForest → ℝ := fun F =>
    (((envSupLo A_lo lamLoTab F.size - deficitHiOfY c_iv (y0Val F) : Int) : ℝ)) / S_REAL
  let rho_lo : PlaneForest → ℝ := fun F => (rmVal F : ℝ) / S_REAL
  unfold checkSmallDeltaAndMargin at hMargin
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_range] at hMargin
  rcases hMargin with ⟨hAllRows, hMargin_int⟩
  have hRowOk : ∀ m ≤ 7,
      (smallSavingsRow c_iv (envSupLo A_lo lamLoTab m) (y0Table.getD m []) (rhoMirTable.getD m [])).1 = true ∧
      (y0Table.getD m []).length = (rhoMirTable.getD m []).length := by
    intro m hm
    have h1 := hAllRows _ ⟨m, by omega, rfl⟩
    unfold smallSavingsRowEntry at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1
  have hPairProp : ∀ m ≤ 7,
      (∀ p ∈ (y0Table.getD m []).zip (rhoMirTable.getD m []),
        deficitOkY c_iv p.1 = true ∧ 0 ≤ p.2 ∧ 0 ≤ envSupLo A_lo lamLoTab m - deficitHiOfY c_iv p.1) ∧
      ((smallSavingsRow c_iv (envSupLo A_lo lamLoTab m) (y0Table.getD m []) (rhoMirTable.getD m [])).2 : ℝ) / S_REAL ≤
        (((y0Table.getD m []).zip (rhoMirTable.getD m [])).map fun p =>
          (((envSupLo A_lo lamLoTab m - deficitHiOfY c_iv p.1 : Int) : ℝ) / S_REAL) * ((p.2 : ℝ) / S_REAL)).sum := by
    intro m hm
    have hs := smallSavingsRow_foldl_sound c_iv (envSupLo A_lo lamLoTab m)
      ((y0Table.getD m []).zip (rhoMirTable.getD m [])) true 0 (hRowOk m hm).1
    refine ⟨hs.2.1, ?_⟩
    have h2 := hs.2.2
    unfold smallSavingsRow
    simpa only [Int.cast_zero, zero_div, zero_add] using h2
  have hF_idx : ∀ F ∈ smallForestsFinset 7,
      F.size ≤ 7 ∧
      deficitOkY c_iv (y0Val F) = true ∧
      0 ≤ envSupLo A_lo lamLoTab F.size - deficitHiOfY c_iv (y0Val F) ∧
      Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ (y0Val F : ℝ) / S_REAL ∧
      DerivSummable (OF_coeff qRho F.mirror) (3 / 2) ∧
      rho_lo F ≤ rhoDom ^ F.mirror.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F.mirror) (3 / 2)).toReal +
         (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F.mirror) (3 / 2)) := by
    intro F hF
    have hsz : F.size ≤ 7 := mem_smallForestsList.mp (List.mem_toFinset.mp hF)
    have hmem : F ∈ canonForests F.size := mem_canonForests F
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hFi⟩
    have hyF := forall₂_iff_get.mp (hy0_ok F.size hsz)
    have hrF := forall₂_iff_get.mp (hrhoMir_ok F.size hsz)
    have hy_eq : y0Val F = (y0Table.getD F.size [])[i]'(by omega) := by
      have hlk := lookupCanon_eq_of_nodup (nodup_canonForests F.size) hyF.1 i hi
      rw [hFi] at hlk; exact hlk
    have hr_eq : rmVal F = (rhoMirTable.getD F.size [])[i]'(by omega) := by
      have hlk := lookupCanon_eq_of_nodup (nodup_canonForests F.size) hrF.1 i hi
      rw [hFi] at hlk; exact hlk
    have hpair_mem : (y0Val F, rmVal F) ∈ (y0Table.getD F.size []).zip (rhoMirTable.getD F.size []) := by
      rw [hy_eq, hr_eq]
      have hzi : i < ((y0Table.getD F.size []).zip (rhoMirTable.getD F.size [])).length := by
        rw [List.length_zip]; omega
      have := List.getElem_mem hzi
      rwa [List.getElem_zip] at this
    have hp := (hPairProp F.size hsz).1 _ hpair_mem
    have hy_bd := hyF.2 i hi (by omega); rw [hFi, ← hy_eq] at hy_bd
    have hr_bd := hrF.2 i hi (by omega); rw [hFi, ← hr_eq] at hr_bd
    exact ⟨hsz, hp.1, hp.2.2, hy_bd, hr_bd.1, hr_bd.2⟩
  refine ⟨deltaF, rho_lo, ?_, ?_, ?_, ?_⟩
  ·
    intro F hF
    exact div_nonneg (by exact_mod_cast (hF_idx F hF).2.2.1) (le_of_lt hS)
  ·
    intro L
    by_cases hL7 : L ∈ smallForestsFinset 7
    · simp only [hL7, ↓reduceIte]
      have hinfo := hF_idx L hL7
      have hy_nn : 0 ≤ Y_pt (wCoeff q L) (1 - q)⁻¹ v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hdef := deficitHiOfY_sound hc_pos hc_mem hc_lo hy_nn hinfo.2.2.2.1 hinfo.2.1
      have hsup := envSupLo_sound hA_lo hlamTab (by omega : L.size ≤ 135)
      have hsub_eq : (envSupLo A_lo lamLoTab L.size : ℝ) / S_REAL - deltaF L =
          (deficitHiOfY c_iv (y0Val L) : ℝ) / S_REAL := by
        dsimp only [deltaF]; push_cast; rw [sub_div]; ring
      linarith only [hdef, hsup, hsub_eq]
    · simp only [hL7, ↓reduceIte, sub_zero]
      by_cases hL135 : L.size ≤ 135
      · exact checkEnvelopeMid_sound hq0 hq1 hrv hc_mem hc_lo hA_lo hlamTab hY0 hEnvMid L hL135
      · exact checkEnvelopeTail_sound hq0 hq1 hrv hc_mem hc_lo hrho_pos hrho_lt1 hKt_pos hKt_le
          hYt_le hYt_ge hA_lo hlam_nn hmask hKt_bd hEnvTail L (by omega)
  ·
    intro F hF ε hε
    have hinfo := hF_idx F hF
    have hsd := prop_small_density F.mirror hinfo.2.2.2.2.1.2.2 ε hε
    rcases hsd with ⟨w₀, hw0, hw0_lt, hbd⟩
    refine ⟨w₀, hw0, hw0_lt, fun w hw1 hw2 => ?_⟩
    have h1 := hbd w hw1 hw2
    have h2 := hinfo.2.2.2.2.2
    unfold evalDerivRe at h2
    linarith only [h1, h2]
  ·
    have hcost_le : (∑ i : Fin 7, A_w i * mu_hi i) ≤
        ((((List.range 7).foldl (fun acc i => acc + cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT) 0 : Int) : ℝ)) / S_REAL := by
      have hfold : ∀ n ≤ 7,
          ((((List.range n).foldl (fun acc i => acc + cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT) 0 : Int) : ℝ)) / S_REAL =
          ∑ i ∈ Finset.range n, ((cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT : Int) : ℝ) / S_REAL := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
          push_cast; rw [add_div, ih (by omega)]
      rw [hfold 7 (le_refl _), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun i _ => ?_
      have hA_nn : 0 ≤ A_w i := le_trans (div_nonneg (by exact_mod_cast (hA_lo i).1) (le_of_lt hS)) (hA_lo i).2
      have hm := mul_le_mul (hA_hi i) (hmu_hi i).2 (hmu_hi i).1 (le_trans hA_nn (hA_hi i))
      have hrew : ((A_hi.getD i.val 0 : Int) : ℝ) / S_REAL * (((mu_hi_int.getD i.val 0 : Int) : ℝ) / S_REAL) =
          ((((A_hi.getD i.val 0 * mu_hi_int.getD i.val 0 : Int) : ℝ) / (S_INT : ℝ))) / S_REAL := by
        push_cast; unfold S_REAL; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdiv S_INT_pos) (le_of_lt hS))
    set rowRes := (List.range 8).map (smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable)
    have hsav_le : ((rowRes.foldl (fun acc p => acc + p.2) 0 : Int) : ℝ) / S_REAL ≤
        ∑ F ∈ smallForestsFinset 7, deltaF F * rho_lo F := by
      rw [finset_sum_smallForests]
      have hfold_sav : ∀ n ≤ 8,
          ((((((List.range n).map (smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable)).foldl
            (fun acc p => acc + p.2) 0 : Int) : ℝ)) / S_REAL) =
          ∑ m ∈ Finset.range n,
            ((smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable m).2 : ℝ) / S_REAL := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
              Finset.sum_range_succ]
          push_cast; rw [add_div, ih (by omega)]
      rw [show rowRes = (List.range 8).map (smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable) from rfl,
          hfold_sav 8 (le_refl _)]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hpair := (hPairProp m (by omega)).2
      have hentry : (smallSavingsRowEntry c_iv A_lo lamLoTab y0Table rhoMirTable m).2 =
          (smallSavingsRow c_iv (envSupLo A_lo lamLoTab m) (y0Table.getD m []) (rhoMirTable.getD m [])).2 := rfl
      rw [hentry]
      refine le_trans hpair ?_
      have hyF := (hy0_ok m (by omega)).length_eq
      have hrF := (hrhoMir_ok m (by omega)).length_eq
      have hnd := nodup_canonForests m
      have hsz_m := size_of_mem_canonForests m
      have hmap_eq : (((y0Table.getD m []).zip (rhoMirTable.getD m [])).map fun p =>
          (((envSupLo A_lo lamLoTab m - deficitHiOfY c_iv p.1 : Int) : ℝ) / S_REAL) * ((p.2 : ℝ) / S_REAL)) =
          (canonForests m).map (fun F => deltaF F * rho_lo F) := by
        apply List.ext_getElem
        · simp only [List.length_map, List.length_zip]; omega
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_zip]
          have hi : i < (canonForests m).length := by simp at h2; exact h2
          have hFi_sz : (canonForests m)[i].size = m := hsz_m _ (List.getElem_mem hi)
          have hy_eq : y0Val (canonForests m)[i] = (y0Table.getD m [])[i]'(by omega) := by
            dsimp only [y0Val]; rw [hFi_sz]
            exact lookupCanon_eq_of_nodup hnd hyF i hi
          have hr_eq : rmVal (canonForests m)[i] = (rhoMirTable.getD m [])[i]'(by omega) := by
            dsimp only [rmVal]; rw [hFi_sz]
            exact lookupCanon_eq_of_nodup hnd hrF i hi
          dsimp only [deltaF, rho_lo]
          rw [hFi_sz, hy_eq, hr_eq]
      rw [hmap_eq]
    have halpha_le : ((ivLogLower X_final_iv).1 : ℝ) / S_REAL ≤
        Real.log (z * (1 - q * v)⁻¹ * (1 + ((1 - q)⁻¹ - 1) * v / (v - (1 - q)⁻¹)) / rhoDom) :=
      ivLogLower_sound hX_ge1 hX_mem
    have hgap : ((((List.range 7).foldl (fun acc i => acc + cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT) 0 : Int) : ℝ)) / S_REAL -
        ((rowRes.foldl (fun acc p => acc + p.2) 0 : Int) : ℝ) / S_REAL <
        ((ivLogLower X_final_iv).1 : ℝ) / S_REAL := by
      have h1 : (((List.range 7).foldl (fun acc i => acc + cdiv (A_hi.getD i 0 * mu_hi_int.getD i 0) S_INT) 0 -
          rowRes.foldl (fun acc p => acc + p.2) 0 : Int) : ℝ) < ((ivLogLower X_final_iv).1 : ℝ) := by
        exact_mod_cast hMargin_int
      push_cast at h1
      rw [← sub_div]; exact div_lt_div_of_pos_right h1 hS
    linarith only [hcost_le, hsav_le, halpha_le, hgap]

end Av1324C30aLB

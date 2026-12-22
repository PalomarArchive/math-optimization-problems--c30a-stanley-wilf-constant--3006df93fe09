module

public import Av1324C30aLB.DominoTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Av1324C30aLB


def S_INT : Int := 1000000000000

noncomputable def S_REAL : ℝ := (S_INT : ℝ)

lemma S_INT_pos : (0 : Int) < S_INT := by decide
lemma S_REAL_pos : (0 : ℝ) < S_REAL := by unfold S_REAL S_INT; norm_num

abbrev Iv := Int × Int

def ivMem (x : ℝ) (I : Iv) : Prop :=
  (I.1 : ℝ) / S_REAL ≤ x ∧ x ≤ (I.2 : ℝ) / S_REAL

def fdiv (a d : Int) : Int := Int.ediv a d

def cdiv (a d : Int) : Int := -Int.ediv (-a) d

lemma fdiv_mul_le {a d : Int} (hd : 0 < d) : fdiv a d * d ≤ a := by
  unfold fdiv
  have h1 : d * a.ediv d + a.emod d = a := Int.mul_ediv_add_emod a d
  have h2 : 0 ≤ a.emod d := Int.emod_nonneg a (ne_of_gt hd)
  have h3 : a.ediv d * d = d * a.ediv d := Int.mul_comm _ _
  omega

lemma le_cdiv_mul {a d : Int} (hd : 0 < d) : a ≤ cdiv a d * d := by
  unfold cdiv
  have h1 : d * (-a).ediv d + (-a).emod d = -a := Int.mul_ediv_add_emod (-a) d
  have h2 : 0 ≤ (-a).emod d := Int.emod_nonneg (-a) (ne_of_gt hd)
  have h3 : -(-a).ediv d * d = -(d * (-a).ediv d) := by rw [Int.neg_mul, Int.mul_comm]
  omega

lemma fdiv_le_div {a d : Int} (hd : 0 < d) : ((fdiv a d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  exact_mod_cast fdiv_mul_le hd

lemma div_le_cdiv {a d : Int} (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ ((cdiv a d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast le_cdiv_mul hd

def ivZero : Iv := (0, 0)
def ivOne : Iv := (S_INT, S_INT)
def ivOfInt (n : Int) : Iv := (n * S_INT, n * S_INT)
def ivOfFrac (p q : Int) : Iv := (fdiv (p * S_INT) q, cdiv (p * S_INT) q)
def ivOfFracBounds (pLo qLo pHi qHi : Int) : Iv := (fdiv (pLo * S_INT) qLo, cdiv (pHi * S_INT) qHi)
def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : Iv) : Iv := (-a.2, -a.1)
def ivSubNonneg (a b : Iv) : Iv := (max 0 (a.1 - b.2), max 0 (a.2 - b.1))
def ivMulNonneg (a b : Iv) : Iv := (fdiv (a.1 * b.1) S_INT, cdiv (a.2 * b.2) S_INT)

def ivMul (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (fdiv (min (min p1 p2) (min p3 p4)) S_INT, cdiv (max (max p1 p2) (max p3 p4)) S_INT)

def ivDivPos (a b : Iv) : Iv :=
  let n1 := a.1 * S_INT
  let n2 := a.2 * S_INT
  let lo := min (min (fdiv n1 b.2) (fdiv n1 b.1)) (min (fdiv n2 b.2) (fdiv n2 b.1))
  let hi := max (max (cdiv n1 b.2) (cdiv n1 b.1)) (max (cdiv n2 b.2) (cdiv n2 b.1))
  (lo, hi)

def ivPowNonneg (a : Iv) : Nat → Iv
  | 0 => ivOne
  | n + 1 => ivMulNonneg (ivPowNonneg a n) a

def withIv {α : Type} (x : Iv) (f : Iv → α) : α :=
  match x with
  | (a, b) => f (a, b)

lemma withIv_eq {α : Type} (x : Iv) (f : Iv → α) : withIv x f = f x := by
  cases x; rfl

lemma ivAdd_lo_nonneg {a b : Iv} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) : 0 ≤ (ivAdd a b).1 := by
  unfold ivAdd; omega

lemma ivMulNonneg_lo_nonneg {a b : Iv} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) : 0 ≤ (ivMulNonneg a b).1 := by
  unfold ivMulNonneg fdiv
  exact Int.ediv_nonneg (Int.mul_nonneg ha hb) (le_of_lt S_INT_pos)

lemma ivOfFrac_lo_nonneg {p q : Int} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ (ivOfFrac p q).1 := by
  unfold ivOfFrac fdiv
  exact Int.ediv_nonneg (Int.mul_nonneg hp (le_of_lt S_INT_pos)) (le_of_lt hq)

lemma ivMem_zero : ivMem 0 ivZero := by
  unfold ivMem ivZero; simp

lemma ivMem_one : ivMem 1 ivOne := by
  have hS : (S_INT : ℝ) ≠ 0 := ne_of_gt S_REAL_pos
  unfold ivMem ivOne S_REAL; dsimp only
  rw [div_self hS]; exact ⟨le_refl _, le_refl _⟩

lemma ivMem_ofInt (n : Int) : ivMem (n : ℝ) (ivOfInt n) := by
  unfold ivMem ivOfInt
  have hS : (S_INT : ℝ) ≠ 0 := ne_of_gt S_REAL_pos
  have heq : ((n * S_INT : Int) : ℝ) / S_REAL = (n : ℝ) := by
    push_cast; unfold S_REAL; rw [mul_div_cancel_right₀ _ hS]
  rw [heq]; exact ⟨le_refl _, le_refl _⟩

lemma ivMem_ofFrac {p q : Int} (hq : 0 < q) : ivMem ((p : ℝ) / (q : ℝ)) (ivOfFrac p q) := by
  unfold ivMem ivOfFrac
  have hS : 0 < S_REAL := S_REAL_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · have h1 := fdiv_le_div (a := p * S_INT) hq
    rw [div_le_iff₀ hS]
    calc ((fdiv (p * S_INT) q : Int) : ℝ) ≤ ((p * S_INT : Int) : ℝ) / (q : ℝ) := h1
      _ = (p : ℝ) / (q : ℝ) * S_REAL := by push_cast; unfold S_REAL; ring
  · have h2 := div_le_cdiv (a := p * S_INT) hq
    rw [le_div_iff₀ hS]
    calc (p : ℝ) / (q : ℝ) * S_REAL = ((p * S_INT : Int) : ℝ) / (q : ℝ) := by push_cast; unfold S_REAL; ring
      _ ≤ ((cdiv (p * S_INT) q : Int) : ℝ) := h2

lemma ivMem_ofFracBounds {x : ℝ} {pLo qLo pHi qHi : Int}
    (hqLo : 0 < qLo) (hqHi : 0 < qHi)
    (hlo : (pLo : ℝ) / (qLo : ℝ) ≤ x) (hhi : x ≤ (pHi : ℝ) / (qHi : ℝ)) :
    ivMem x (ivOfFracBounds pLo qLo pHi qHi) :=
  ⟨le_trans (ivMem_ofFrac hqLo).1 hlo, le_trans hhi (ivMem_ofFrac hqHi).2⟩

lemma ivMem_add {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x + y) (ivAdd a b) := by
  unfold ivMem ivAdd at *
  push_cast; rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma ivMem_sub {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x - y) (ivSub a b) := by
  unfold ivMem ivSub at *
  push_cast; rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma ivMem_neg {x : ℝ} {a : Iv} (hx : ivMem x a) : ivMem (-x) (ivNeg a) := by
  unfold ivMem ivNeg at *
  push_cast; rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma ivMem_subNonneg {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) (hxy : 0 ≤ x - y) :
    ivMem (x - y) (ivSubNonneg a b) := by
  have hsub := ivMem_sub hx hy
  unfold ivMem ivSubNonneg at *
  have hS := le_of_lt S_REAL_pos
  constructor
  · rw [div_le_iff₀ S_REAL_pos]
    have h1 : ((max (0 : Int) (a.1 - b.2) : Int) : ℝ) = max (0 : ℝ) ((a.1 - b.2 : Int) : ℝ) := by push_cast; rfl
    rw [h1]; exact max_le (mul_nonneg hxy hS) ((div_le_iff₀ S_REAL_pos).mp hsub.1)
  · rw [le_div_iff₀ S_REAL_pos]
    have h2 : ((max (0 : Int) (a.2 - b.1) : Int) : ℝ) = max (0 : ℝ) ((a.2 - b.1 : Int) : ℝ) := by push_cast; rfl
    rw [h2]; exact le_trans ((le_div_iff₀ S_REAL_pos).mp hsub.2) (le_max_right _ _)

lemma ivMem_mulNonneg {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b)
    (ha0 : 0 ≤ a.1) (hb0 : 0 ≤ b.1) :
    ivMem (x * y) (ivMulNonneg a b) := by
  have hS := S_REAL_pos
  have ha0R : (0 : ℝ) ≤ (a.1 : ℝ) / S_REAL := div_nonneg (by exact_mod_cast ha0) (le_of_lt hS)
  have hb0R : (0 : ℝ) ≤ (b.1 : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hb0) (le_of_lt hS)
  have hx0 : 0 ≤ x := le_trans ha0R hx.1
  have hy0 : 0 ≤ y := le_trans hb0R hy.1
  unfold ivMem ivMulNonneg
  constructor
  · have h1 := fdiv_le_div (a := a.1 * b.1) S_INT_pos
    have hmul : ((a.1 : ℝ) / S_REAL) * ((b.1 : ℝ) / S_REAL) ≤ x * y := mul_le_mul hx.1 hy.1 hb0R hx0
    calc ((fdiv (a.1 * b.1) S_INT : Int) : ℝ) / S_REAL
      _ ≤ (((a.1 * b.1 : Int) : ℝ) / S_REAL) / S_REAL := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ = ((a.1 : ℝ) / S_REAL) * ((b.1 : ℝ) / S_REAL) := by push_cast; ring
      _ ≤ x * y := hmul
  · have h2 := div_le_cdiv (a := a.2 * b.2) S_INT_pos
    have hmul : x * y ≤ ((a.2 : ℝ) / S_REAL) * ((b.2 : ℝ) / S_REAL) :=
      mul_le_mul hx.2 hy.2 hy0 (le_trans hx0 hx.2)
    calc x * y ≤ ((a.2 : ℝ) / S_REAL) * ((b.2 : ℝ) / S_REAL) := hmul
      _ = (((a.2 * b.2 : Int) : ℝ) / S_REAL) / S_REAL := by push_cast; ring
      _ ≤ ((cdiv (a.2 * b.2) S_INT : Int) : ℝ) / S_REAL := div_le_div_of_nonneg_right h2 (le_of_lt hS)

private lemma mul_mem_corners {x y a1 a2 b1 b2 : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have h1 : min (a1 * y) (a2 * y) ≤ x * y ∧ x * y ≤ max (a1 * y) (a2 * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hy),
             le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hy),
             le_trans (mul_le_mul_of_nonpos_right hx1 hy) (le_max_left _ _)⟩
  have ha1 : min (a1 * b1) (a1 * b2) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b1) (a1 * b2) := by
    rcases le_total 0 a1 with h | h
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h),
             le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h),
             le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)⟩
  have ha2 : min (a2 * b1) (a2 * b2) ≤ a2 * y ∧ a2 * y ≤ max (a2 * b1) (a2 * b2) := by
    rcases le_total 0 a2 with h | h
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h),
             le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h),
             le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min ha1.1 ha2.1) h1.1, le_trans h1.2 (max_le_max ha1.2 ha2.2)⟩

private lemma min_div_pos {a b c : ℝ} (hc : 0 < c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (le_of_lt hc))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (le_of_lt hc))]

private lemma max_div_pos {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hc))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hc))]

lemma ivMem_mul {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) :
    ivMem (x * y) (ivMul a b) := by
  have hS := S_REAL_pos
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  unfold ivMem ivMul
  dsimp only
  have hpos : (0 : ℝ) < S_REAL ^ 2 := by positivity
  have hcast_min : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) / S_REAL / S_REAL =
      min (min ((a.1 : ℝ) / S_REAL * ((b.1 : ℝ) / S_REAL)) ((a.1 : ℝ) / S_REAL * ((b.2 : ℝ) / S_REAL)))
          (min ((a.2 : ℝ) / S_REAL * ((b.1 : ℝ) / S_REAL)) ((a.2 : ℝ) / S_REAL * ((b.2 : ℝ) / S_REAL))) := by
    simp only [Int.cast_min, Int.cast_mul, div_div, ← sq, min_div_pos hpos]
    congr 1 <;> congr 1 <;> ring
  have hcast_max : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) / S_REAL / S_REAL =
      max (max ((a.1 : ℝ) / S_REAL * ((b.1 : ℝ) / S_REAL)) ((a.1 : ℝ) / S_REAL * ((b.2 : ℝ) / S_REAL)))
          (max ((a.2 : ℝ) / S_REAL * ((b.1 : ℝ) / S_REAL)) ((a.2 : ℝ) / S_REAL * ((b.2 : ℝ) / S_REAL))) := by
    simp only [Int.cast_max, Int.cast_mul, div_div, ← sq, max_div_pos hpos]
    congr 1 <;> congr 1 <;> ring
  constructor
  · have h1 := fdiv_le_div (a := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) S_INT_pos
    calc ((fdiv _ S_INT : Int) : ℝ) / S_REAL
      _ ≤ _ / S_REAL / S_REAL := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ = _ := hcast_min
      _ ≤ x * y := hc.1
  · have h2 := div_le_cdiv (a := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) S_INT_pos
    calc x * y ≤ _ := hc.2
      _ = _ / S_REAL / S_REAL := hcast_max.symm
      _ ≤ ((cdiv _ S_INT : Int) : ℝ) / S_REAL := div_le_div_of_nonneg_right h2 (le_of_lt hS)

lemma ivMem_divPos {x y : ℝ} {a b : Iv} (hx : ivMem x a) (hy : ivMem y b) (hb : 0 < b.1) :
    ivMem (x / y) (ivDivPos a b) := by
  have hS := S_REAL_pos
  have hb1 : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb
  have hb1_div : (0 : ℝ) < (b.1 : ℝ) / S_REAL := div_pos hb1 hS
  have hy_pos : 0 < y := lt_of_lt_of_le hb1_div hy.1
  have hb2_le : b.1 ≤ b.2 := by
    have h1 : (b.1 : ℝ) / S_REAL ≤ (b.2 : ℝ) / S_REAL := le_trans hy.1 hy.2
    have h2 : (b.1 : ℝ) ≤ (b.2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
      rwa [div_mul_cancel₀ _ (ne_of_gt hS), div_mul_cancel₀ _ (ne_of_gt hS)] at this
    exact_mod_cast h2
  have hb2 : 0 < b.2 := lt_of_lt_of_le hb hb2_le
  have hb2R : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2
  have hy_inv1 : ((b.2 : ℝ) / S_REAL)⁻¹ ≤ y⁻¹ := inv_anti₀ hy_pos hy.2
  have hy_inv2 : y⁻¹ ≤ ((b.1 : ℝ) / S_REAL)⁻¹ := inv_anti₀ hb1_div hy.1
  have hc := mul_mem_corners hx.1 hx.2 hy_inv1 hy_inv2
  rw [← div_eq_mul_inv x y] at hc
  have hsimp : ∀ (p q : Int), ((p : ℝ) / S_REAL) * ((q : ℝ) / S_REAL)⁻¹ = ((p * S_INT : Int) : ℝ) / (q : ℝ) / S_REAL := by
    intro p q; push_cast; unfold S_REAL; field_simp [ne_of_gt hS]
  unfold ivMem ivDivPos; dsimp only
  have hfl : ∀ (p q : Int), 0 < q → ((fdiv (p * S_INT) q : Int) : ℝ) / S_REAL ≤ ((p : ℝ) / S_REAL) * ((q : ℝ) / S_REAL)⁻¹ := by
    intro p q hq; rw [hsimp]; exact div_le_div_of_nonneg_right (fdiv_le_div hq) (le_of_lt hS)
  have hcl : ∀ (p q : Int), 0 < q → ((p : ℝ) / S_REAL) * ((q : ℝ) / S_REAL)⁻¹ ≤ ((cdiv (p * S_INT) q : Int) : ℝ) / S_REAL := by
    intro p q hq; rw [hsimp]; exact div_le_div_of_nonneg_right (div_le_cdiv hq) (le_of_lt hS)
  constructor
  · simp only [Int.cast_min, min_div_pos hS]
    exact le_trans (min_le_min (min_le_min (hfl a.1 b.2 hb2) (hfl a.1 b.1 hb))
      (min_le_min (hfl a.2 b.2 hb2) (hfl a.2 b.1 hb))) hc.1
  · simp only [Int.cast_max, max_div_pos hS]
    exact le_trans hc.2 (max_le_max (max_le_max (hcl a.1 b.2 hb2) (hcl a.1 b.1 hb))
      (max_le_max (hcl a.2 b.2 hb2) (hcl a.2 b.1 hb)))

lemma ivMem_powNonneg {x : ℝ} {a : Iv} (hx : ivMem x a) (ha0 : 0 ≤ a.1) (n : Nat) :
    ivMem (x ^ n) (ivPowNonneg a n) ∧ 0 ≤ (ivPowNonneg a n).1 := by
  induction n with
  | zero => exact ⟨by simpa [ivPowNonneg] using ivMem_one, le_of_lt S_INT_pos⟩
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact ivMem_mulNonneg ih.1 hx ih.2 ha0
    · unfold ivPowNonneg ivMulNonneg fdiv
      exact Int.ediv_nonneg (Int.mul_nonneg ih.2 ha0) (le_of_lt S_INT_pos)


noncomputable def atanhSum (t : ℝ) (terms : Nat) : ℝ :=
  ∑ i ∈ Finset.range terms, 2 * t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

theorem atanh_log1p_lower {u : ℝ} (hu : 0 ≤ u) (terms : Nat) :
    atanhSum (u / (2 + u)) terms ≤ Real.log (1 + u) := by
  set t : ℝ := u / (2 + u)
  have ht0 : 0 ≤ t := div_nonneg hu (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1pu : 1 + u = (1 + t) / (1 - t) := by
    dsimp only [t]; field_simp [show 2 + u ≠ 0 by linarith]; ring
  rw [h1pu]
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - atanhSum x terms
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * x ^ (2 * terms) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith
    have hlog_d : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y => 1 - y) (-1) x := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hq := h1.fun_div h2 (ne_of_gt h1mx)
      have hpos : (1 + x) / (1 - x) ≠ 0 := ne_of_gt (div_pos h1px h1mx)
      refine (hq.log hpos).congr_deriv ?_
      have hne1 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt h1px, ne_of_gt h1mx, hne1]; ring
    have hsum_d : HasDerivAt (fun y => atanhSum y terms) (∑ i ∈ Finset.range terms, 2 * x ^ (2 * i)) x := by
      unfold atanhSum
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hpow : HasDerivAt (fun y => y ^ (2 * i + 1)) (((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i)) x := by
        simpa using hasDerivAt_pow (2 * i + 1) x
      have hmul := (hpow.const_mul 2).div_const (2 * (i : ℝ) + 1)
      refine hmul.congr_deriv ?_
      have hne : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    refine (hlog_d.sub hsum_d).congr_deriv ?_
    have hgeom : (∑ i ∈ Finset.range terms, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * terms) := by
      have hrew : (∑ i ∈ Finset.range terms, x ^ (2 * i)) = ∑ i ∈ Finset.range terms, (x ^ 2) ^ i := by
        apply Finset.sum_congr rfl; intro i _; rw [pow_mul]
      rw [hrew, pow_mul]
      have hg := geom_sum_mul (x ^ 2) terms
      linarith only [hg]
    have hsum2 : (∑ i ∈ Finset.range terms, 2 * x ^ (2 * i)) = 2 * ∑ i ∈ Finset.range terms, x ^ (2 * i) := by
      rw [Finset.mul_sum]
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
    rw [hsum2]; field_simp [hne]; linarith only [hgeom]
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 2 * x ^ (2 * terms) / (1 - x ^ 2)) (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hf_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx1 : x < 1 := lt_of_le_of_lt hx'.2 ht1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx1]
      have hnum : 0 ≤ 2 * x ^ (2 * terms) := mul_nonneg (by norm_num) (pow_nonneg hx'.1 _)
      exact div_nonneg hnum (le_of_lt hden)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; unfold atanhSum
    simp only [add_zero, sub_zero, div_one, Real.log_one, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
  have hle := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  rw [hf0] at hle; dsimp only [f] at hle; linarith only [hle]

theorem atanh_log1p_upper {u : ℝ} (hu : 0 ≤ u) (terms : Nat) :
    let t := u / (2 + u)
    Real.log (1 + u) ≤ atanhSum t terms + 2 * t ^ (2 * terms + 1) / ((2 * (terms : ℝ) + 1) * (1 - t ^ 2)) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg hu (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1pu : 1 + u = (1 + t) / (1 - t) := by
    dsimp only [t]; field_simp [show 2 + u ≠ 0 by linarith]; ring
  rw [h1pu]
  let g : ℝ → ℝ := fun x =>
    2 * x ^ (2 * terms + 1) / ((2 * (terms : ℝ) + 1) * (1 - t ^ 2)) -
      (Real.log ((1 + x) / (1 - x)) - atanhSum x terms)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ (2 * terms) / (1 - t ^ 2) - 2 * x ^ (2 * terms) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith
    have hrem_d : HasDerivAt (fun y => 2 * y ^ (2 * terms + 1) / ((2 * (terms : ℝ) + 1) * (1 - t ^ 2)))
        (2 * x ^ (2 * terms) / (1 - t ^ 2)) x := by
      have hpow : HasDerivAt (fun y => y ^ (2 * terms + 1)) (((2 * terms + 1 : ℕ) : ℝ) * x ^ (2 * terms)) x := by
        simpa using hasDerivAt_pow (2 * terms + 1) x
      refine ((hpow.const_mul 2).div_const ((2 * (terms : ℝ) + 1) * (1 - t ^ 2))).congr_deriv ?_
      have hne1 : 2 * (terms : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
      push_cast; field_simp [hne1, hne2]
    have hlog_d : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y => 1 - y) (-1) x := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hq := h1.fun_div h2 (ne_of_gt h1mx)
      refine (hq.log (ne_of_gt (div_pos h1px h1mx))).congr_deriv ?_
      have hne1 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt h1px, ne_of_gt h1mx, hne1]; ring
    have hsum_d : HasDerivAt (fun y => atanhSum y terms) (∑ i ∈ Finset.range terms, 2 * x ^ (2 * i)) x := by
      unfold atanhSum
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hpow : HasDerivAt (fun y => y ^ (2 * i + 1)) (((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i)) x := by
        simpa using hasDerivAt_pow (2 * i + 1) x
      refine ((hpow.const_mul 2).div_const (2 * (i : ℝ) + 1)).congr_deriv ?_
      have hne : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have hf_d : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) - atanhSum y terms) (2 * x ^ (2 * terms) / (1 - x ^ 2)) x := by
      refine (hlog_d.sub hsum_d).congr_deriv ?_
      have hgeom : (∑ i ∈ Finset.range terms, x ^ (2 * i)) * (1 - x ^ 2) = 1 - x ^ (2 * terms) := by
        have hrew : (∑ i ∈ Finset.range terms, x ^ (2 * i)) = ∑ i ∈ Finset.range terms, (x ^ 2) ^ i := by
          apply Finset.sum_congr rfl; intro i _; rw [pow_mul]
        rw [hrew, pow_mul]; have := geom_sum_mul (x ^ 2) terms; linarith only [this]
      have hsum2 : (∑ i ∈ Finset.range terms, 2 * x ^ (2 * i)) = 2 * ∑ i ∈ Finset.range terms, x ^ (2 * i) := by
        rw [Finset.mul_sum]
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
      rw [hsum2]; field_simp [hne]; linarith only [hgeom]
    exact hrem_d.sub hf_d
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 2 * x ^ (2 * terms) / (1 - t ^ 2) - 2 * x ^ (2 * terms) / (1 - x ^ 2)) (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hg_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hnum : 0 ≤ 2 * x ^ (2 * terms) := mul_nonneg (by norm_num) (pow_nonneg hx'.1 _)
      have hle_den : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hdiv := div_le_div_of_nonneg_left hnum h1mt2 hle_den
      linarith only [hdiv]
  have hg0 : g 0 = 0 := by
    dsimp only [g]; unfold atanhSum
    rw [zero_pow (by omega), mul_zero, zero_div, add_zero, sub_zero, div_one, Real.log_one]
    have hz : ∑ i ∈ Finset.range terms, 2 * (0 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
    rw [hz]; ring
  have hle := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  rw [hg0] at hle; dsimp only [g] at hle; linarith only [hle]

def ivLog1pUpper (u_iv : Iv) : Iv :=
  withIv (ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv)) fun t =>
  withIv (ivMulNonneg t t) fun t2 =>
  withIv (ivMulNonneg t t2) fun t3 =>
  withIv (ivMulNonneg t3 t2) fun t5 =>
  withIv (ivMulNonneg t5 t2) fun t7 =>
  withIv (ivMulNonneg t7 t2) fun t9 =>
  withIv (ivMulNonneg t9 t2) fun t11 =>
  withIv (ivMulNonneg t11 t2) fun t13 =>
  withIv (ivMulNonneg t13 t2) fun t15 =>
  let s0 := ivMulNonneg (ivOfFrac 2 1) t
  let s1 := ivMulNonneg (ivOfFrac 2 3) t3
  let s2 := ivMulNonneg (ivOfFrac 2 5) t5
  let s3 := ivMulNonneg (ivOfFrac 2 7) t7
  let s4 := ivMulNonneg (ivOfFrac 2 9) t9
  let s5 := ivMulNonneg (ivOfFrac 2 11) t11
  let s6 := ivMulNonneg (ivOfFrac 2 13) t13
  let acc := ivAdd (ivAdd (ivAdd s0 s1) (ivAdd s2 s3)) (ivAdd (ivAdd s4 s5) s6)
  let rem := ivDivPos (ivMulNonneg (ivOfFrac 2 15) t15) (ivSub ivOne t2)
  ivAdd acc rem

def ivLogLower (x_iv : Iv) : Iv :=
  withIv (ivSubNonneg x_iv ivOne) fun u =>
  withIv (ivDivPos u (ivAdd (ivOfInt 2) u)) fun t =>
  withIv (ivMulNonneg t t) fun t2 =>
  withIv (ivMulNonneg t t2) fun t3 =>
  withIv (ivMulNonneg t3 t2) fun t5 =>
  withIv (ivMulNonneg t5 t2) fun t7 =>
  withIv (ivMulNonneg t7 t2) fun t9 =>
  withIv (ivMulNonneg t9 t2) fun t11 =>
  withIv (ivMulNonneg t11 t2) fun t13 =>
  let s0 := ivMulNonneg (ivOfFrac 2 1) t
  let s1 := ivMulNonneg (ivOfFrac 2 3) t3
  let s2 := ivMulNonneg (ivOfFrac 2 5) t5
  let s3 := ivMulNonneg (ivOfFrac 2 7) t7
  let s4 := ivMulNonneg (ivOfFrac 2 9) t9
  let s5 := ivMulNonneg (ivOfFrac 2 11) t11
  let s6 := ivMulNonneg (ivOfFrac 2 13) t13
  ivAdd (ivAdd (ivAdd s0 s1) (ivAdd s2 s3)) (ivAdd (ivAdd s4 s5) s6)

lemma ivLog1pUpper_sound {u : ℝ} {u_iv : Iv} (hu : 0 ≤ u) (hmem : ivMem u u_iv)
    (hu_lo : 0 ≤ u_iv.1) (ht2_lt : (ivMulNonneg (ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv))
      (ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv))).2 < S_INT) :
    Real.log (1 + u) ≤ ((ivLog1pUpper u_iv).2 : ℝ) / S_REAL := by
  have h2u_pos : 0 < (ivAdd (ivOfInt 2) u_iv).1 := by
    unfold ivAdd ivOfInt S_INT; omega
  have ht_mem : ivMem (u / (2 + u)) (ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv)) :=
    ivMem_divPos hmem (ivMem_add (ivMem_ofInt 2) hmem) h2u_pos
  have ht_lo : 0 ≤ (ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv)).1 := by
    unfold ivDivPos fdiv
    have h1 : 0 ≤ (ivAdd (ivOfInt 2) u_iv).1 := le_of_lt h2u_pos
    have h2 : (ivAdd (ivOfInt 2) u_iv).1 ≤ (ivAdd (ivOfInt 2) u_iv).2 := by
      have hm := ivMem_add (ivMem_ofInt 2) hmem
      have h3 : (((ivAdd (ivOfInt 2) u_iv).1 : Int) : ℝ) / S_REAL ≤ ((ivAdd (ivOfInt 2) u_iv).2 : ℝ) / S_REAL :=
        le_trans hm.1 hm.2
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt S_REAL_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt S_REAL_pos), div_mul_cancel₀ _ (ne_of_gt S_REAL_pos)] at h4
      exact_mod_cast h4
    have hu_hi : 0 ≤ u_iv.2 := by
      have h3 : (u_iv.1 : ℝ) / S_REAL ≤ (u_iv.2 : ℝ) / S_REAL := le_trans hmem.1 hmem.2
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt S_REAL_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt S_REAL_pos), div_mul_cancel₀ _ (ne_of_gt S_REAL_pos)] at h4
      have : u_iv.1 ≤ u_iv.2 := by exact_mod_cast h4
      omega
    have hd1 : 0 ≤ (u_iv.1 * S_INT).ediv (ivAdd (ivOfInt 2) u_iv).2 := Int.ediv_nonneg (Int.mul_nonneg hu_lo (le_of_lt S_INT_pos)) (by omega)
    have hd2 : 0 ≤ (u_iv.1 * S_INT).ediv (ivAdd (ivOfInt 2) u_iv).1 := Int.ediv_nonneg (Int.mul_nonneg hu_lo (le_of_lt S_INT_pos)) h1
    have hd3 : 0 ≤ (u_iv.2 * S_INT).ediv (ivAdd (ivOfInt 2) u_iv).2 := Int.ediv_nonneg (Int.mul_nonneg hu_hi (le_of_lt S_INT_pos)) (by omega)
    have hd4 : 0 ≤ (u_iv.2 * S_INT).ediv (ivAdd (ivOfInt 2) u_iv).1 := Int.ediv_nonneg (Int.mul_nonneg hu_hi (le_of_lt S_INT_pos)) h1
    exact le_min (le_min hd1 hd2) (le_min hd3 hd4)
  set t := u / (2 + u)
  set tiv := ivDivPos u_iv (ivAdd (ivOfInt 2) u_iv)
  set tiv2 := ivMulNonneg tiv tiv
  set tiv3 := ivMulNonneg tiv tiv2
  set tiv5 := ivMulNonneg tiv3 tiv2
  set tiv7 := ivMulNonneg tiv5 tiv2
  set tiv9 := ivMulNonneg tiv7 tiv2
  set tiv11 := ivMulNonneg tiv9 tiv2
  set tiv13 := ivMulNonneg tiv11 tiv2
  set tiv15 := ivMulNonneg tiv13 tiv2
  have ht2 := ivMem_mulNonneg ht_mem ht_mem ht_lo ht_lo
  have ht2_lo : (0 : Int) ≤ tiv2.1 := Int.ediv_nonneg (Int.mul_nonneg ht_lo ht_lo) (le_of_lt S_INT_pos)
  have ht3 := ivMem_mulNonneg ht_mem ht2 ht_lo ht2_lo
  have ht3_lo : (0 : Int) ≤ tiv3.1 := Int.ediv_nonneg (Int.mul_nonneg ht_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht5 := ivMem_mulNonneg ht3 ht2 ht3_lo ht2_lo
  have ht5_lo : (0 : Int) ≤ tiv5.1 := Int.ediv_nonneg (Int.mul_nonneg ht3_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht7 := ivMem_mulNonneg ht5 ht2 ht5_lo ht2_lo
  have ht7_lo : (0 : Int) ≤ tiv7.1 := Int.ediv_nonneg (Int.mul_nonneg ht5_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht9 := ivMem_mulNonneg ht7 ht2 ht7_lo ht2_lo
  have ht9_lo : (0 : Int) ≤ tiv9.1 := Int.ediv_nonneg (Int.mul_nonneg ht7_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht11 := ivMem_mulNonneg ht9 ht2 ht9_lo ht2_lo
  have ht11_lo : (0 : Int) ≤ tiv11.1 := Int.ediv_nonneg (Int.mul_nonneg ht9_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht13 := ivMem_mulNonneg ht11 ht2 ht11_lo ht2_lo
  have ht13_lo : (0 : Int) ≤ tiv13.1 := Int.ediv_nonneg (Int.mul_nonneg ht11_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht15 := ivMem_mulNonneg ht13 ht2 ht13_lo ht2_lo
  have ht15_lo : (0 : Int) ≤ tiv15.1 := Int.ediv_nonneg (Int.mul_nonneg ht13_lo ht2_lo) (le_of_lt S_INT_pos)
  have hf_lo : ∀ p q : Int, 0 ≤ p → 0 < q → 0 ≤ (ivOfFrac p q).1 := fun p q hp hq =>
    Int.ediv_nonneg (Int.mul_nonneg hp (le_of_lt S_INT_pos)) (le_of_lt hq)
  have hs0 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 1) (by decide)) ht_mem (hf_lo 2 1 (by decide) (by decide)) ht_lo
  have hs1 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 3) (by decide)) ht3 (hf_lo 2 3 (by decide) (by decide)) ht3_lo
  have hs2 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 5) (by decide)) ht5 (hf_lo 2 5 (by decide) (by decide)) ht5_lo
  have hs3 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 7) (by decide)) ht7 (hf_lo 2 7 (by decide) (by decide)) ht7_lo
  have hs4 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 9) (by decide)) ht9 (hf_lo 2 9 (by decide) (by decide)) ht9_lo
  have hs5 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 11) (by decide)) ht11 (hf_lo 2 11 (by decide) (by decide)) ht11_lo
  have hs6 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 13) (by decide)) ht13 (hf_lo 2 13 (by decide) (by decide)) ht13_lo
  have hrem_n := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 15) (by decide)) ht15 (hf_lo 2 15 (by decide) (by decide)) ht15_lo
  have hden := ivMem_sub ivMem_one ht2
  have hden_pos : 0 < (ivSub ivOne tiv2).1 := by unfold ivSub ivOne; omega
  have hrem := ivMem_divPos hrem_n hden hden_pos
  have htot := ivMem_add (ivMem_add (ivMem_add (ivMem_add hs0 hs1) (ivMem_add hs2 hs3)) (ivMem_add (ivMem_add hs4 hs5) hs6)) hrem
  simp only [Int.cast_ofNat, Int.cast_one] at htot
  have hupper := atanh_log1p_upper hu 7
  have hsum_eq : atanhSum t 7 + 2 * t ^ (2 * 7 + 1) / ((2 * (7 : ℝ) + 1) * (1 - t ^ 2)) =
      (((2 : ℝ) / 1 * t + (2 : ℝ) / 3 * (t * (t * t))) +
       ((2 : ℝ) / 5 * (t * (t * t) * (t * t)) + (2 : ℝ) / 7 * (t * (t * t) * (t * t) * (t * t)))) +
      (((2 : ℝ) / 9 * (t * (t * t) * (t * t) * (t * t) * (t * t)) +
        (2 : ℝ) / 11 * (t * (t * t) * (t * t) * (t * t) * (t * t) * (t * t))) +
       (2 : ℝ) / 13 * (t * (t * t) * (t * t) * (t * t) * (t * t) * (t * t) * (t * t))) +
      (2 : ℝ) / 15 * (t * (t * t) * (t * t) * (t * t) * (t * t) * (t * t) * (t * t) * (t * t)) / (1 - t * t) := by
    unfold atanhSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show t ^ 2 = t * t by ring, div_mul_eq_div_div]
    push_cast; ring
  dsimp only at hupper; rw [Nat.cast_ofNat] at hupper
  rw [hsum_eq] at hupper
  unfold ivLog1pUpper; simp only [withIv_eq]
  exact le_trans hupper htot.2

lemma ivLogLower_sound {x : ℝ} {x_iv : Iv} (hx : 1 ≤ x) (hmem : ivMem x x_iv) :
    ((ivLogLower x_iv).1 : ℝ) / S_REAL ≤ Real.log x := by
  have hu : 0 ≤ x - 1 := by linarith
  have hu_mem : ivMem (x - 1) (ivSubNonneg x_iv ivOne) := ivMem_subNonneg hmem ivMem_one hu
  have hu_lo : 0 ≤ (ivSubNonneg x_iv ivOne).1 := by unfold ivSubNonneg; exact le_max_left _ _
  have h2u_pos : 0 < (ivAdd (ivOfInt 2) (ivSubNonneg x_iv ivOne)).1 := by
    unfold ivAdd ivOfInt S_INT; omega
  set uiv := ivSubNonneg x_iv ivOne
  have ht_mem : ivMem ((x - 1) / (2 + (x - 1))) (ivDivPos uiv (ivAdd (ivOfInt 2) uiv)) :=
    ivMem_divPos hu_mem (ivMem_add (ivMem_ofInt 2) hu_mem) h2u_pos
  have ht_lo : 0 ≤ (ivDivPos uiv (ivAdd (ivOfInt 2) uiv)).1 := by
    unfold ivDivPos fdiv
    have h1 : 0 ≤ (ivAdd (ivOfInt 2) uiv).1 := le_of_lt h2u_pos
    have h2 : (ivAdd (ivOfInt 2) uiv).1 ≤ (ivAdd (ivOfInt 2) uiv).2 := by
      have hm := ivMem_add (ivMem_ofInt 2) hu_mem
      have h3 := mul_le_mul_of_nonneg_right (le_trans hm.1 hm.2) (le_of_lt S_REAL_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt S_REAL_pos), div_mul_cancel₀ _ (ne_of_gt S_REAL_pos)] at h3
      exact_mod_cast h3
    have hu_hi : 0 ≤ uiv.2 := by unfold uiv ivSubNonneg; exact le_max_left _ _
    have hd1 : 0 ≤ (uiv.1 * S_INT).ediv (ivAdd (ivOfInt 2) uiv).2 := Int.ediv_nonneg (Int.mul_nonneg hu_lo (le_of_lt S_INT_pos)) (by omega)
    have hd2 : 0 ≤ (uiv.1 * S_INT).ediv (ivAdd (ivOfInt 2) uiv).1 := Int.ediv_nonneg (Int.mul_nonneg hu_lo (le_of_lt S_INT_pos)) h1
    have hd3 : 0 ≤ (uiv.2 * S_INT).ediv (ivAdd (ivOfInt 2) uiv).2 := Int.ediv_nonneg (Int.mul_nonneg hu_hi (le_of_lt S_INT_pos)) (by omega)
    have hd4 : 0 ≤ (uiv.2 * S_INT).ediv (ivAdd (ivOfInt 2) uiv).1 := Int.ediv_nonneg (Int.mul_nonneg hu_hi (le_of_lt S_INT_pos)) h1
    exact le_min (le_min hd1 hd2) (le_min hd3 hd4)
  set t := (x - 1) / (2 + (x - 1))
  set tiv := ivDivPos uiv (ivAdd (ivOfInt 2) uiv)
  set tiv2 := ivMulNonneg tiv tiv
  set tiv3 := ivMulNonneg tiv tiv2
  set tiv5 := ivMulNonneg tiv3 tiv2
  set tiv7 := ivMulNonneg tiv5 tiv2
  set tiv9 := ivMulNonneg tiv7 tiv2
  set tiv11 := ivMulNonneg tiv9 tiv2
  set tiv13 := ivMulNonneg tiv11 tiv2
  have ht2 := ivMem_mulNonneg ht_mem ht_mem ht_lo ht_lo
  have ht2_lo : (0 : Int) ≤ tiv2.1 := Int.ediv_nonneg (Int.mul_nonneg ht_lo ht_lo) (le_of_lt S_INT_pos)
  have ht3 := ivMem_mulNonneg ht_mem ht2 ht_lo ht2_lo
  have ht3_lo : (0 : Int) ≤ tiv3.1 := Int.ediv_nonneg (Int.mul_nonneg ht_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht5 := ivMem_mulNonneg ht3 ht2 ht3_lo ht2_lo
  have ht5_lo : (0 : Int) ≤ tiv5.1 := Int.ediv_nonneg (Int.mul_nonneg ht3_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht7 := ivMem_mulNonneg ht5 ht2 ht5_lo ht2_lo
  have ht7_lo : (0 : Int) ≤ tiv7.1 := Int.ediv_nonneg (Int.mul_nonneg ht5_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht9 := ivMem_mulNonneg ht7 ht2 ht7_lo ht2_lo
  have ht9_lo : (0 : Int) ≤ tiv9.1 := Int.ediv_nonneg (Int.mul_nonneg ht7_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht11 := ivMem_mulNonneg ht9 ht2 ht9_lo ht2_lo
  have ht11_lo : (0 : Int) ≤ tiv11.1 := Int.ediv_nonneg (Int.mul_nonneg ht9_lo ht2_lo) (le_of_lt S_INT_pos)
  have ht13 := ivMem_mulNonneg ht11 ht2 ht11_lo ht2_lo
  have ht13_lo : (0 : Int) ≤ tiv13.1 := Int.ediv_nonneg (Int.mul_nonneg ht11_lo ht2_lo) (le_of_lt S_INT_pos)
  have hf_lo : ∀ p q : Int, 0 ≤ p → 0 < q → 0 ≤ (ivOfFrac p q).1 := fun p q hp hq =>
    Int.ediv_nonneg (Int.mul_nonneg hp (le_of_lt S_INT_pos)) (le_of_lt hq)
  have hs0 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 1) (by decide)) ht_mem (hf_lo 2 1 (by decide) (by decide)) ht_lo
  have hs1 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 3) (by decide)) ht3 (hf_lo 2 3 (by decide) (by decide)) ht3_lo
  have hs2 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 5) (by decide)) ht5 (hf_lo 2 5 (by decide) (by decide)) ht5_lo
  have hs3 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 7) (by decide)) ht7 (hf_lo 2 7 (by decide) (by decide)) ht7_lo
  have hs4 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 9) (by decide)) ht9 (hf_lo 2 9 (by decide) (by decide)) ht9_lo
  have hs5 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 11) (by decide)) ht11 (hf_lo 2 11 (by decide) (by decide)) ht11_lo
  have hs6 := ivMem_mulNonneg (ivMem_ofFrac (p := 2) (q := 13) (by decide)) ht13 (hf_lo 2 13 (by decide) (by decide)) ht13_lo
  have htot := ivMem_add (ivMem_add (ivMem_add hs0 hs1) (ivMem_add hs2 hs3)) (ivMem_add (ivMem_add hs4 hs5) hs6)
  simp only [Int.cast_ofNat, Int.cast_one] at htot
  have hlow := atanh_log1p_lower hu 7
  rw [show 1 + (x - 1) = x by ring] at hlow
  have hsum_eq : atanhSum t 7 =
      (((2 : ℝ) / 1 * t + (2 : ℝ) / 3 * (t * (t * t))) +
       ((2 : ℝ) / 5 * (t * (t * t) * (t * t)) + (2 : ℝ) / 7 * (t * (t * t) * (t * t) * (t * t)))) +
      (((2 : ℝ) / 9 * (t * (t * t) * (t * t) * (t * t) * (t * t)) +
        (2 : ℝ) / 11 * (t * (t * t) * (t * t) * (t * t) * (t * t) * (t * t))) +
       (2 : ℝ) / 13 * (t * (t * t) * (t * t) * (t * t) * (t * t) * (t * t) * (t * t))) := by
    unfold atanhSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast; ring
  rw [hsum_eq] at hlow
  unfold ivLogLower; simp only [withIv_eq]
  exact le_trans htot.1 hlow

end Av1324C30aLB

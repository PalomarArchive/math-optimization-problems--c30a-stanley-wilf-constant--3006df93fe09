module

public import Av1324C30aLB.RightSpine

@[expose] public section

namespace Av1324C30aLB


lemma harris_one {m : ℕ} (w g₁ g₂ : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin m, w i = 1)
    (h1 : Monotone g₁) (h2 : Monotone g₂) :
    (∑ i : Fin m, w i * g₁ i) * (∑ i : Fin m, w i * g₂ i) ≤
      ∑ i : Fin m, w i * (g₁ i * g₂ i) := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * w j * (g₁ i - g₁ j) * (g₂ i - g₂ j) := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    have hprod : 0 ≤ (g₁ i - g₁ j) * (g₂ i - g₂ j) := by
      rcases le_total i j with hij | hji
      · have a := h1 hij; have b := h2 hij; nlinarith
      · have a := h1 hji; have b := h2 hji; nlinarith
    have hw_nn : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    nlinarith
  have hexp : ∑ i : Fin m, ∑ j : Fin m, w i * w j * (g₁ i - g₁ j) * (g₂ i - g₂ j) =
      2 * (∑ i : Fin m, w i * (g₁ i * g₂ i)) * (∑ j : Fin m, w j) -
      2 * (∑ i : Fin m, w i * g₁ i) * (∑ j : Fin m, w j * g₂ j) := by
    have hpt : ∀ i j : Fin m,
        w i * w j * (g₁ i - g₁ j) * (g₂ i - g₂ j) =
        (w i * (g₁ i * g₂ i)) * w j + w i * (w j * (g₁ j * g₂ j)) -
        (w i * g₁ i) * (w j * g₂ j) - (w i * g₂ i) * (w j * g₁ j) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp, hw1] at hnn
  linarith

def prodWeight {N m : ℕ} (w : Fin N → Fin m → ℝ) (x : Fin N → Fin m) : ℝ :=
  ∏ a : Fin N, w a (x a)

lemma prodWeight_nonneg {N m : ℕ} {w : Fin N → Fin m → ℝ}
    (hw : ∀ a i, 0 ≤ w a i) (x : Fin N → Fin m) : 0 ≤ prodWeight w x :=
  Finset.prod_nonneg fun a _ => hw a (x a)

lemma sum_prodWeight_eq_one {N m : ℕ} (w : Fin N → Fin m → ℝ)
    (hw1 : ∀ a, ∑ i : Fin m, w a i = 1) :
    ∑ x : Fin N → Fin m, prodWeight w x = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun a _ => hw1 a

def CoordMono {N m : ℕ} (g : (Fin N → Fin m) → ℝ) : Prop :=
  ∀ x y : Fin N → Fin m, (∀ a : Fin N, x a ≤ y a) → g x ≤ g y

lemma harris_prod_two : ∀ (N m : ℕ) (w : Fin N → Fin m → ℝ) (g₁ g₂ : (Fin N → Fin m) → ℝ),
    (∀ a i, 0 ≤ w a i) → (∀ a, ∑ i : Fin m, w a i = 1) →
    CoordMono g₁ → CoordMono g₂ →
    (∑ x : Fin N → Fin m, prodWeight w x * g₁ x) *
      (∑ x : Fin N → Fin m, prodWeight w x * g₂ x) ≤
      ∑ x : Fin N → Fin m, prodWeight w x * (g₁ x * g₂ x) := by
  intro N
  induction N with
  | zero =>
    intro m w g₁ g₂ _ _ _ _
    simp [prodWeight]
  | succ N ih =>
    intro m w g₁ g₂ hw hw1 hg1 hg2
    let e : (Fin (N + 1) → Fin m) ≃ Fin m × (Fin N → Fin m) :=
      { toFun := fun x => (x 0, fun a => x a.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext a; refine Fin.cases ?_ ?_ a <;> simp
        right_inv := fun ⟨i, y⟩ => by ext <;> simp }
    have hpw : ∀ (i : Fin m) (y : Fin N → Fin m),
        prodWeight w (Fin.cons i y) = w 0 i * prodWeight (fun a => w a.succ) y := by
      intro i y; unfold prodWeight; rw [Fin.prod_univ_succ]; simp
    let w' : Fin N → Fin m → ℝ := fun a => w a.succ
    let h₁ : Fin m → ℝ := fun i => ∑ y : Fin N → Fin m, prodWeight w' y * g₁ (Fin.cons i y)
    let h₂ : Fin m → ℝ := fun i => ∑ y : Fin N → Fin m, prodWeight w' y * g₂ (Fin.cons i y)
    have hh1_mono : Monotone h₁ := by
      intro i j hij
      apply Finset.sum_le_sum; intro y _
      refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg (fun a => hw a.succ) y)
      apply hg1; intro a; refine Fin.cases hij (fun _ => le_refl _) a
    have hh2_mono : Monotone h₂ := by
      intro i j hij
      apply Finset.sum_le_sum; intro y _
      refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg (fun a => hw a.succ) y)
      apply hg2; intro a; refine Fin.cases hij (fun _ => le_refl _) a
    have hsplit : ∀ g : (Fin (N + 1) → Fin m) → ℝ,
        ∑ x : Fin (N + 1) → Fin m, prodWeight w x * g x =
          ∑ i : Fin m, w 0 i * (∑ y : Fin N → Fin m, prodWeight w' y * g (Fin.cons i y)) := by
      intro g
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      dsimp [e]; rw [hpw i y]; ring
    rw [hsplit g₁, hsplit g₂, hsplit (fun x => g₁ x * g₂ x)]
    calc
      (∑ i : Fin m, w 0 i * h₁ i) * (∑ i : Fin m, w 0 i * h₂ i)
        ≤ ∑ i : Fin m, w 0 i * (h₁ i * h₂ i) := harris_one (w 0) h₁ h₂ (hw 0) (hw1 0) hh1_mono hh2_mono
      _ ≤ ∑ i : Fin m, w 0 i * (∑ y : Fin N → Fin m, prodWeight w' y * (g₁ (Fin.cons i y) * g₂ (Fin.cons i y))) := by
        apply Finset.sum_le_sum; intro i _
        refine mul_le_mul_of_nonneg_left ?_ (hw 0 i)
        refine ih m w' (fun y => g₁ (Fin.cons i y)) (fun y => g₂ (Fin.cons i y))
          (fun a => hw a.succ) (fun a => hw1 a.succ) ?_ ?_
        · intro y₁ y₂ hy; apply hg1; intro a; refine Fin.cases (le_refl i) hy a
        · intro y₁ y₂ hy; apply hg2; intro a; refine Fin.cases (le_refl i) hy a

lemma harris_prod_fin {k N m : ℕ} (w : Fin N → Fin m → ℝ)
    (g : Fin k → (Fin N → Fin m) → ℝ)
    (hw : ∀ a i, 0 ≤ w a i) (hw1 : ∀ a, ∑ i : Fin m, w a i = 1)
    (hgnn : ∀ r x, 0 ≤ g r x) (hgmono : ∀ r, CoordMono (g r)) :
    ∏ r : Fin k, (∑ x : Fin N → Fin m, prodWeight w x * g r x) ≤
      ∑ x : Fin N → Fin m, prodWeight w x * (∏ r : Fin k, g r x) := by
  induction k with
  | zero =>
    simp [sum_prodWeight_eq_one w hw1]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ]
    have htail_nn : ∀ x, 0 ≤ ∏ r : Fin k, g r.succ x := fun x =>
      Finset.prod_nonneg fun r _ => hgnn r.succ x
    have htail_mono : CoordMono (fun x => ∏ r : Fin k, g r.succ x) := by
      intro x y hxy
      have hsub : ∀ s : Finset (Fin k), ∏ r ∈ s, g r.succ x ≤ ∏ r ∈ s, g r.succ y := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hgmono a.succ x y hxy) ihs
            (Finset.prod_nonneg fun r _ => hgnn r.succ x) (hgnn a.succ y)
      exact hsub Finset.univ
    have h0_nn : 0 ≤ ∑ x : Fin N → Fin m, prodWeight w x * g 0 x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (prodWeight_nonneg hw x) (hgnn 0 x)
    calc
      (∑ x, prodWeight w x * g 0 x) * (∏ r : Fin k, ∑ x, prodWeight w x * g r.succ x)
        ≤ (∑ x, prodWeight w x * g 0 x) * (∑ x, prodWeight w x * ∏ r : Fin k, g r.succ x) :=
          mul_le_mul_of_nonneg_left (ih (fun r => g r.succ) (fun r => hgnn r.succ) (fun r => hgmono r.succ)) h0_nn
      _ ≤ ∑ x, prodWeight w x * (g 0 x * ∏ r : Fin k, g r.succ x) :=
          harris_prod_two N m w (g 0) (fun x => ∏ r : Fin k, g r.succ x) hw hw1 (hgmono 0) htail_mono


def matMulVec {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

def matPow {n : ℕ} (A : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑ r : Fin n, A i r * matPow A k r j

lemma matPow_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 ≤ matPow A k i j
  | 0, i, j => by simp only [matPow]; split_ifs <;> norm_num
  | k + 1, i, j => Finset.sum_nonneg fun r _ => mul_nonneg (hA i r) (matPow_nonneg hA k r j)

lemma matPow_add {n : ℕ} (A : Fin n → Fin n → ℝ) :
    ∀ p q i j, matPow A (p + q) i j = ∑ r : Fin n, matPow A p i r * matPow A q r j
  | 0, q, i, j => by simp [matPow]
  | p + 1, q, i, j => by
    rw [Nat.succ_add, matPow]
    simp_rw [matPow_add A p q, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [matPow, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _
    ring

lemma matPow_symm {n : ℕ} {A : Fin n → Fin n → ℝ} (hsym : ∀ i j, A i j = A j i) :
    ∀ k i j, matPow A k i j = matPow A k j i
  | 0, i, j => by simp only [matPow]; by_cases h : i = j <;> simp [h, eq_comm]
  | k + 1, i, j => by
    have h1 : matPow A (k + 1) i j = ∑ r : Fin n, A i r * matPow A k r j := rfl
    have h2 : matPow A (k + 1) j i = ∑ r : Fin n, matPow A k j r * A r i := by
      have := matPow_add A k 1 j i
      simpa [matPow] using this
    rw [h1, h2]
    apply Finset.sum_congr rfl; intro r _
    rw [hsym i r, matPow_symm hsym k r j, mul_comm]

lemma dot_matMulVec_symm {n : ℕ} {A : Fin n → Fin n → ℝ} (hsym : ∀ i j, A i j = A j i)
    (u v : Fin n → ℝ) :
    ∑ i : Fin n, u i * matMulVec A v i = ∑ i : Fin n, matMulVec A u i * v i := by
  unfold matMulVec
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hsym i j]; ring

lemma matMulVec_pow_succ {n : ℕ} (A : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    matMulVec A (matMulVec (matPow A k) x) = matMulVec (matPow A (k + 1)) x := by
  funext i; unfold matMulVec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [matPow, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  ring

lemma cauchy_schwarz_fin {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  exact h

lemma symm_pos_quad_le {b : ℕ} (A : Fin (b + 1) → Fin (b + 1) → ℝ)
    (hpos : ∀ i j, 0 < A i j) (hsym : ∀ i j, A i j = A j i)
    {C0 ρ : ℝ} (_hC0 : 0 < C0) (hρ : 0 < ρ)
    (hpow : ∀ h : ℕ, 1 ≤ h → matPow A h 0 0 ≤ C0 * ρ ^ h)
    (x : Fin (b + 1) → ℝ) :
    ∑ i : Fin (b + 1), x i * matMulVec A x i ≤ ρ * ∑ i : Fin (b + 1), x i ^ 2 := by
  set norm2 : ℝ := ∑ i : Fin (b + 1), x i ^ 2
  have hnorm2_nn : 0 ≤ norm2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  by_cases hx0 : norm2 = 0
  · have hxi : ∀ i, x i = 0 := by
      intro i
      have hle : x i ^ 2 ≤ norm2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (x i)]
    simp [hxi, hx0]
  · have hnorm2_pos : 0 < norm2 := lt_of_le_of_ne hnorm2_nn (Ne.symm hx0)
    set Q : ℝ := ∑ i : Fin (b + 1), x i * matMulVec A x i
    by_cases hQ0 : Q ≤ 0
    · linarith [mul_pos hρ hnorm2_pos]
    · push Not at hQ0
      let y : ℕ → Fin (b + 1) → ℝ := fun k => matMulVec (matPow A k) x
      let a : ℕ → ℝ := fun k => ∑ i : Fin (b + 1), (y k i) ^ 2
      have ha_nn : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
      have hy0 : y 0 = x := by funext i; simp [y, matMulVec, matPow]
      have ha0 : a 0 = norm2 := by simp [a, hy0, norm2]
      have hy_succ : ∀ k, y (k + 1) = matMulVec A (y k) := fun k => (matMulVec_pow_succ A k x).symm
      have ha_logconv : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
        intro k
        have hdot : a (k + 1) = ∑ i : Fin (b + 1), y k i * y (k + 2) i := by
          dsimp [a]
          have h1 : ∀ i, y (k + 1) i ^ 2 = y (k + 1) i * matMulVec A (y k) i := fun i => by
            rw [hy_succ k]; ring
          simp_rw [h1]
          rw [dot_matMulVec_symm hsym (y (k + 1)) (y k)]
          apply Finset.sum_congr rfl; intro i _
          rw [← hy_succ (k + 1), mul_comm]
        rw [hdot]
        exact cauchy_schwarz_fin (y k) (y (k + 2))
      have hQ_sq : Q ^ 2 ≤ a 0 * a 1 := by
        have hQ_eq : Q = ∑ i : Fin (b + 1), y 0 i * y 1 i := by
          dsimp [Q]; rw [hy0, hy_succ 0, hy0]
        rw [hQ_eq]
        exact cauchy_schwarz_fin (y 0) (y 1)
      have ha_pos : ∀ k, 0 < a k := by
        intro k
        induction k with
        | zero => rwa [ha0]
        | succ k ih =>
          cases k with
          | zero => nlinarith [hQ_sq, hQ0, ha0, hnorm2_pos]
          | succ k' =>
            have h1 := ha_logconv k'
            have hprev := ih
            by_contra hle
            have h0 : a (k' + 2) = 0 := le_antisymm (not_lt.mp hle) (ha_nn _)
            rw [h0, mul_zero] at h1
            nlinarith [sq_nonneg (a (k' + 1))]
      have ha_ratio : ∀ k, a k * a 1 ≤ a 0 * a (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := ha_logconv k
          have h2 : a k * a (k + 1) * a 1 ≤ a 0 * a k * a (k + 2) := by
            calc
              a k * a (k + 1) * a 1 = (a k * a 1) * a (k + 1) := by ring
              _ ≤ (a 0 * a (k + 1)) * a (k + 1) := mul_le_mul_of_nonneg_right ih (ha_nn _)
              _ = a 0 * a (k + 1) ^ 2 := by ring
              _ ≤ a 0 * (a k * a (k + 2)) := mul_le_mul_of_nonneg_left h1 (ha_nn 0)
              _ = a 0 * a k * a (k + 2) := by ring
          have hk_pos : 0 < a k := ha_pos k
          nlinarith
      have ha_pow : ∀ m : ℕ, 1 ≤ m → a 1 ^ m ≤ a 0 ^ (m - 1) * a m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
            have hih := ih (by omega)
            have hr := ha_ratio (m' + 1)
            have hstep : a 0 * a 1 ^ (m' + 2) ≤ a 0 * (a 0 ^ (m' + 1) * a (m' + 2)) := by
              calc
                a 0 * a 1 ^ (m' + 2) = a 0 * (a 1 ^ (m' + 1) * a 1) := by rw [pow_succ]
                _ ≤ a 0 * (a 0 ^ m' * a (m' + 1) * a 1) := by
                  have := mul_le_mul_of_nonneg_right hih (ha_nn 1)
                  exact mul_le_mul_of_nonneg_left this (ha_nn 0)
                _ = a 0 ^ (m' + 1) * (a (m' + 1) * a 1) := by rw [pow_succ]; ring
                _ ≤ a 0 ^ (m' + 1) * (a 0 * a (m' + 2)) :=
                  mul_le_mul_of_nonneg_left hr (pow_nonneg (ha_nn 0) _)
                _ = a 0 * (a 0 ^ (m' + 1) * a (m' + 2)) := by ring
            have h0pos : 0 < a 0 := ha_pos 0
            exact le_of_mul_le_mul_left hstep h0pos
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin (b + 1), δ ≤ A 0 i := by
        let s : Finset ℝ := Finset.univ.image (fun i => A 0 i)
        have hsne : s.Nonempty := ⟨A 0 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
        refine ⟨s.min' hsne, ?_, fun i => Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
        rcases Finset.mem_image.mp (Finset.min'_mem s hsne) with ⟨i, _, hi⟩
        rw [← hi]; exact hpos 0 i
      rcases hδ_ex with ⟨δ, hδ_pos, hδ_le⟩
      have ha_m_eq : ∀ m : ℕ, a m = ∑ i : Fin (b + 1), ∑ j : Fin (b + 1), x i * x j * matPow A (2 * m) i j := by
        intro m
        have hdot : a m = ∑ i : Fin (b + 1), x i * matMulVec (matPow A (2 * m)) x i := by
          dsimp [a, y, matMulVec]
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          have hrearr : ∑ i : Fin (b + 1), ∑ j : Fin (b + 1), ∑ r : Fin (b + 1),
              (matPow A m i j * x j) * (matPow A m i r * x r) =
              ∑ j : Fin (b + 1), ∑ r : Fin (b + 1),
                x j * (x r * ∑ i : Fin (b + 1), matPow A m j i * matPow A m i r) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [matPow_symm hsym m i j]; ring
          rw [hrearr]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro r _
          rw [← matPow_add A m m j r, show m + m = 2 * m by omega]; ring
        rw [hdot]
        apply Finset.sum_congr rfl; intro i _
        unfold matMulVec; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have ha_m_le : ∀ m : ℕ, a m ≤ (norm2 / δ ^ 2) * C0 * ρ ^ (2 * m + 2) := by
        intro m
        rw [ha_m_eq m]
        have hxi_le : ∀ i, |x i| ≤ Real.sqrt norm2 := fun i => by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
        have hstep1 : ∑ i, ∑ j, x i * x j * matPow A (2 * m) i j ≤
            norm2 * ∑ i, ∑ j, matPow A (2 * m) i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have hmp := matPow_nonneg (fun u v => le_of_lt (hpos u v)) (2 * m) i j
          have hxy : x i * x j ≤ norm2 := by
            calc
              x i * x j ≤ |x i * x j| := le_abs_self _
              _ = |x i| * |x j| := abs_mul _ _
              _ ≤ Real.sqrt norm2 * Real.sqrt norm2 :=
                mul_le_mul (hxi_le i) (hxi_le j) (abs_nonneg _) (Real.sqrt_nonneg _)
              _ = norm2 := Real.mul_self_sqrt hnorm2_nn
          exact mul_le_mul_of_nonneg_right hxy hmp
        have hstep2 : δ ^ 2 * ∑ i, ∑ j, matPow A (2 * m) i j ≤ matPow A (2 * m + 2) 0 0 := by
          have hexp : matPow A (2 * m + 2) 0 0 =
              ∑ i : Fin (b + 1), ∑ j : Fin (b + 1), A 0 i * matPow A (2 * m) i j * A j 0 := by
            rw [show 2 * m + 2 = 1 + (2 * m + 1) by omega, matPow_add]
            apply Finset.sum_congr rfl; intro i _
            rw [show matPow A 1 0 i = A 0 i by simp [matPow]]
            rw [matPow_add A (2 * m) 1 i 0, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [show matPow A 1 j 0 = A j 0 by simp [matPow]]; ring
          rw [hexp, Finset.mul_sum]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have hmp := matPow_nonneg (fun u v => le_of_lt (hpos u v)) (2 * m) i j
          have hi := hδ_le i
          have hj : δ ≤ A j 0 := by rw [hsym j 0]; exact hδ_le j
          have hprod : δ ^ 2 ≤ A 0 i * A j 0 := by nlinarith
          nlinarith
        have hstep3 := hpow (2 * m + 2) (by omega)
        have hsum_le : ∑ i, ∑ j, matPow A (2 * m) i j ≤ (C0 * ρ ^ (2 * m + 2)) / δ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          linarith
        calc
          ∑ i, ∑ j, x i * x j * matPow A (2 * m) i j
            ≤ norm2 * ∑ i, ∑ j, matPow A (2 * m) i j := hstep1
          _ ≤ norm2 * ((C0 * ρ ^ (2 * m + 2)) / δ ^ 2) := mul_le_mul_of_nonneg_left hsum_le hnorm2_nn
          _ = (norm2 / δ ^ 2) * C0 * ρ ^ (2 * m + 2) := by ring
      by_contra hgt
      push Not at hgt
      set r : ℝ := Q / (ρ * norm2)
      have hr_gt1 : 1 < r := (one_lt_div (mul_pos hρ hnorm2_pos)).mpr hgt
      have hbound_r : ∀ m : ℕ, 1 ≤ m → r ^ (2 * m) ≤ C0 * ρ ^ 2 / δ ^ 2 := by
        intro m hm
        have h1 : Q ^ (2 * m) ≤ a 0 ^ (2 * m - 1) * a m := by
          calc
            Q ^ (2 * m) = (Q ^ 2) ^ m := by rw [pow_mul]
            _ ≤ (a 0 * a 1) ^ m := pow_le_pow_left₀ (sq_nonneg Q) hQ_sq m
            _ = a 0 ^ m * a 1 ^ m := mul_pow _ _ _
            _ ≤ a 0 ^ m * (a 0 ^ (m - 1) * a m) := mul_le_mul_of_nonneg_left (ha_pow m hm) (pow_nonneg (ha_nn 0) m)
            _ = a 0 ^ (2 * m - 1) * a m := by rw [← mul_assoc, ← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
        have h2 : Q ^ (2 * m) ≤ (C0 * ρ ^ 2 / δ ^ 2) * (ρ * norm2) ^ (2 * m) := by
          calc
            Q ^ (2 * m) ≤ norm2 ^ (2 * m - 1) * ((norm2 / δ ^ 2) * C0 * ρ ^ (2 * m + 2)) := by
              rw [ha0] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_left (ha_m_le m) (pow_nonneg hnorm2_nn _))
            _ = (C0 * ρ ^ 2 / δ ^ 2) * (ρ ^ (2 * m) * norm2 ^ (2 * m)) := by
              have hnp : norm2 ^ (2 * m - 1) * norm2 = norm2 ^ (2 * m) := by
                rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
              have hrp : ρ ^ (2 * m + 2) = ρ ^ 2 * ρ ^ (2 * m) := by rw [pow_add, mul_comm]
              rw [hrp]
              calc
                norm2 ^ (2 * m - 1) * (norm2 / δ ^ 2 * C0 * (ρ ^ 2 * ρ ^ (2 * m)))
                  = (C0 * ρ ^ 2 / δ ^ 2) * (ρ ^ (2 * m) * (norm2 ^ (2 * m - 1) * norm2)) := by ring
                _ = (C0 * ρ ^ 2 / δ ^ 2) * (ρ ^ (2 * m) * norm2 ^ (2 * m)) := by rw [hnp]
            _ = (C0 * ρ ^ 2 / δ ^ 2) * (ρ * norm2) ^ (2 * m) := by rw [mul_pow]
        dsimp [r]; rw [div_pow, div_le_iff₀ (pow_pos (mul_pos hρ hnorm2_pos) _)]
        exact h2
      obtain ⟨M0, hM0⟩ := exists_nat_gt ((C0 * ρ ^ 2 / δ ^ 2) / (r - 1))
      set m : ℕ := M0 + 1
      have hbern := bernoulli_ge (x := r - 1) (by linarith) (2 * m)
      have h1r : 1 + (r - 1) = r := by ring
      rw [h1r] at hbern
      have hlt : C0 * ρ ^ 2 / δ ^ 2 < (M0 : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).mp hM0
      have h2m : (M0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : M0 ≤ 2 * m)
      have hbm := hbound_r m (by omega)
      nlinarith


abbrev IsLeafAddStar : PlaneForest → PlaneForest → Prop :=
  Relation.ReflTransGen IsLeafAdd

lemma IsLeafAddStar.append_left (L : PlaneForest) {S Sp : PlaneForest} (h : IsLeafAddStar S Sp) :
    IsLeafAddStar (L ++ S) (L ++ Sp) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.append_left L)

lemma IsLeafAddStar.append_right (R : PlaneForest) {S Sp : PlaneForest} (h : IsLeafAddStar S Sp) :
    IsLeafAddStar (S ++ R) (Sp ++ R) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.append_right R)

lemma IsLeafAddStar.inside {C Cp : PlaneForest} (h : IsLeafAddStar C Cp) :
    IsLeafAddStar [PNode.node C] [PNode.node Cp] := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (by simpa using IsLeafAdd.inside [] [] _ _ hstep)

lemma IsLeafAddStar.append_both {A Ap B Bp : PlaneForest}
    (hA : IsLeafAddStar A Ap) (hB : IsLeafAddStar B Bp) :
    IsLeafAddStar (A ++ B) (Ap ++ Bp) :=
  Relation.ReflTransGen.trans (hA.append_right B) (hB.append_left Ap)

lemma isLeafAddStar_nil : ∀ F : PlaneForest, IsLeafAddStar [] F := by
  have hmain : ∀ n : ℕ, ∀ F : PlaneForest, F.size ≤ n → IsLeafAddStar [] F := by
    intro n
    induction n with
    | zero =>
      intro F hF
      cases F with
      | nil => exact Relation.ReflTransGen.refl
      | cons t ts => cases t; simp at hF
    | succ n ih =>
      intro F hF
      cases F with
      | nil => exact Relation.ReflTransGen.refl
      | cons t ts =>
        cases t with
        | node C =>
          rw [PlaneForest.size_cons, PNode.size_node] at hF
          have h1 : IsLeafAddStar [] [PNode.node []] :=
            Relation.ReflTransGen.single (by simpa using IsLeafAdd.root [] [])
          have h2 : IsLeafAddStar [PNode.node []] [PNode.node C] := (ih C (by omega)).inside
          have h3 : IsLeafAddStar ([PNode.node C] ++ []) ([PNode.node C] ++ ts) :=
            (ih ts (by omega)).append_left [PNode.node C]
          simpa using Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h1 h2) h3
  exact fun F => hmain F.size F (le_refl _)

noncomputable def H_star (z θ : ℝ) (S₁ S₂ : PlaneForest) : ℝ :=
  H z S₁ S₂ / (θ ^ S₁.size * θ ^ S₂.size)

lemma H_star_nonneg {z θ : ℝ} (hθ : 0 < θ) (S₁ S₂ : PlaneForest) :
    0 ≤ H_star z θ S₁ S₂ :=
  div_nonneg (H_nonneg z S₁ S₂) (mul_nonneg (pow_nonneg (le_of_lt hθ) _) (pow_nonneg (le_of_lt hθ) _))

lemma H_star_mirror_symm (z θ : ℝ) (S₁ S₂ : PlaneForest) :
    H_star z θ S₁ S₂ = H_star z θ S₂.mirror S₁.mirror := by
  unfold H_star
  rw [H_mirror_symm, PlaneForest.size_mirror, PlaneForest.size_mirror, mul_comm (θ ^ S₂.size)]

lemma H_star_mono {z θ : ℝ} (hθ : 0 < θ)
    (hR : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp)
    (hL : ∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂)
    {S₁ S₁' S₂ S₂' : PlaneForest}
    (h1 : IsLeafAddStar S₁ S₁') (h2 : IsLeafAddStar S₂ S₂') :
    H_star z θ S₁ S₂ ≤ H_star z θ S₁' S₂' := by
  have hstepR : ∀ A B Bp, IsLeafAdd B Bp → H_star z θ A B ≤ H_star z θ A Bp := by
    intro A B Bp hB
    unfold H_star
    rw [hB.size, pow_succ']
    have hden1 : 0 < θ ^ A.size * θ ^ B.size := mul_pos (pow_pos hθ _) (pow_pos hθ _)
    have hden2 : 0 < θ ^ A.size * (θ * θ ^ B.size) := mul_pos (pow_pos hθ _) (mul_pos hθ (pow_pos hθ _))
    rw [div_le_div_iff₀ hden1 hden2]
    have := hR A B Bp hB
    have hpos : 0 ≤ θ ^ A.size * θ ^ B.size := le_of_lt hden1
    nlinarith
  have hstepL : ∀ A Ap B, IsLeafAdd A Ap → H_star z θ A B ≤ H_star z θ Ap B := by
    intro A Ap B hA
    unfold H_star
    rw [hA.size, pow_succ']
    have hden1 : 0 < θ ^ A.size * θ ^ B.size := mul_pos (pow_pos hθ _) (pow_pos hθ _)
    have hden2 : 0 < θ * θ ^ A.size * θ ^ B.size := mul_pos (mul_pos hθ (pow_pos hθ _)) (pow_pos hθ _)
    rw [div_le_div_iff₀ hden1 hden2]
    have := hL A Ap B hA
    have hpos : 0 ≤ θ ^ A.size * θ ^ B.size := le_of_lt hden1
    nlinarith
  have hm1 : H_star z θ S₁ S₂ ≤ H_star z θ S₁' S₂ := by
    induction h1 with
    | refl => exact le_refl _
    | tail _ hs ih => exact le_trans ih (hstepL _ _ _ hs)
  have hm2 : H_star z θ S₁' S₂ ≤ H_star z θ S₁' S₂' := by
    induction h2 with
    | refl => exact le_refl _
    | tail _ hs ih => exact le_trans ih (hstepR _ _ _ hs)
  exact le_trans hm1 hm2


lemma forestSum_eq_of_quad {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    forestSum (ENNReal.ofReal (q * (1 - q))) = ENNReal.ofReal (1 / (1 - q)) := by
  set t : ℝ := q * (1 - q)
  set tE : ENNReal := ENNReal.ofReal t
  have ht0 : 0 < t := mul_pos hq0 (by linarith)
  have hge := forestSum_ge_of_quad hq0 hq1 (le_refl t)
  let S : ℕ → ENNReal := fun N =>
    ∑ n ∈ Finset.range (N + 1), ((forestsOfSize n).length : ENNReal) * tE ^ n
  have hS_step : ∀ N : ℕ, S (N + 1) ≤ 1 + tE * S N * S N := by
    intro N
    have hcard_m : ∀ m : ℕ, 1 ≤ m →
        ((forestsOfSize m).length : ENNReal) * tE ^ m ≤
        tE * ∑ a ∈ Finset.range m,
          (((forestsOfSize a).length : ENNReal) * tE ^ a) *
          (((forestsOfSize (m - 1 - a)).length : ENNReal) * tE ^ (m - 1 - a)) := by
      intro m hm
      let L := forestsOfSize m
      have hnd : L.Nodup := nodup_forestsOfSize m
      let Big : Finset (Σ a : Fin m, Fin (forestsOfSize a.val).length × Fin (forestsOfSize (m - 1 - a.val)).length) :=
        Finset.univ
      let φ : Fin L.length →
          (Σ a : Fin m, Fin (forestsOfSize a.val).length × Fin (forestsOfSize (m - 1 - a.val)).length) := fun i =>
        match hF : L[i.val] with
        | [] => False.elim (by
            have hsz := (mem_forestsOfSize m L[i.val]).mp (List.getElem_mem i.isLt)
            rw [hF] at hsz; simp at hsz; omega)
        | PNode.node C :: ts =>
          have hsz : 1 + PlaneForest.size C + PlaneForest.size ts = m := by
            have h1 := (mem_forestsOfSize m L[i.val]).mp (List.getElem_mem i.isLt)
            rw [hF, PlaneForest.size_cons, PNode.size_node] at h1; exact h1
          ⟨⟨PlaneForest.size C, by omega⟩,
            ⟨(forestsOfSize (PlaneForest.size C)).idxOf C,
              List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (PlaneForest.size C) C).mpr rfl)⟩,
            ⟨(forestsOfSize (m - 1 - PlaneForest.size C)).idxOf ts,
              List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (m - 1 - PlaneForest.size C) ts).mpr (by omega))⟩⟩
      have hφ_inj : Function.Injective φ := by
        intro i j hij
        cases hFi : L[i.val] with
        | nil =>
          have hsz := (mem_forestsOfSize m L[i.val]).mp (List.getElem_mem i.isLt)
          rw [hFi] at hsz; simp at hsz; omega
        | cons t1 ts1 =>
          cases t1 with
          | node C1 =>
            cases hFj : L[j.val] with
            | nil =>
              have hsz := (mem_forestsOfSize m L[j.val]).mp (List.getElem_mem j.isLt)
              rw [hFj] at hsz; simp at hsz; omega
            | cons t2 ts2 =>
              cases t2 with
              | node C2 =>
                have hsz1 : 1 + PlaneForest.size C1 + PlaneForest.size ts1 = m := by
                  have h := (mem_forestsOfSize m L[i.val]).mp (List.getElem_mem i.isLt)
                  rw [hFi, PlaneForest.size_cons, PNode.size_node] at h; exact h
                have hsz2 : 1 + PlaneForest.size C2 + PlaneForest.size ts2 = m := by
                  have h := (mem_forestsOfSize m L[j.val]).mp (List.getElem_mem j.isLt)
                  rw [hFj, PlaneForest.size_cons, PNode.size_node] at h; exact h
                have hφi : φ i = ⟨⟨PlaneForest.size C1, by omega⟩,
                    ⟨(forestsOfSize (PlaneForest.size C1)).idxOf C1,
                      List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (PlaneForest.size C1) C1).mpr rfl)⟩,
                    ⟨(forestsOfSize (m - 1 - PlaneForest.size C1)).idxOf ts1,
                      List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (m - 1 - PlaneForest.size C1) ts1).mpr (by omega))⟩⟩ := by
                  dsimp only [φ]; split <;> rename_i hF
                  · rw [hFi] at hF; cases hF
                  · rw [hFi] at hF; injection hF with ht hts; injection ht with hC; subst hC; subst hts; rfl
                have hφj : φ j = ⟨⟨PlaneForest.size C2, by omega⟩,
                    ⟨(forestsOfSize (PlaneForest.size C2)).idxOf C2,
                      List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (PlaneForest.size C2) C2).mpr rfl)⟩,
                    ⟨(forestsOfSize (m - 1 - PlaneForest.size C2)).idxOf ts2,
                      List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize (m - 1 - PlaneForest.size C2) ts2).mpr (by omega))⟩⟩ := by
                  dsimp only [φ]; split <;> rename_i hF
                  · rw [hFj] at hF; cases hF
                  · rw [hFj] at hF; injection hF with ht hts; injection ht with hC; subst hC; subst hts; rfl
                rw [hφi, hφj] at hij
                have hszC : PlaneForest.size C1 = PlaneForest.size C2 := congrArg (fun x => x.1.val) hij
                have hC_eq : C1 = C2 := by
                  have h1 : (forestsOfSize (PlaneForest.size C1)).idxOf C1 =
                      (forestsOfSize (PlaneForest.size C2)).idxOf C2 :=
                    congrArg (fun x => x.2.1.val) hij
                  have hm1 : C1 ∈ forestsOfSize (PlaneForest.size C1) := (mem_forestsOfSize (PlaneForest.size C1) C1).mpr rfl
                  have hm2 : C2 ∈ forestsOfSize (PlaneForest.size C1) := (mem_forestsOfSize (PlaneForest.size C1) C2).mpr hszC.symm
                  rw [← hszC] at h1
                  have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm1)
                  have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm2)
                  rw [← hg1, ← hg2]; simp only [h1]
                have hts_eq : ts1 = ts2 := by
                  have h1 : (forestsOfSize (m - 1 - PlaneForest.size C1)).idxOf ts1 =
                      (forestsOfSize (m - 1 - PlaneForest.size C2)).idxOf ts2 :=
                    congrArg (fun x => x.2.2.val) hij
                  have hm1 : ts1 ∈ forestsOfSize (m - 1 - PlaneForest.size C1) := (mem_forestsOfSize _ ts1).mpr (by omega)
                  have hm2 : ts2 ∈ forestsOfSize (m - 1 - PlaneForest.size C1) := (mem_forestsOfSize _ ts2).mpr (by omega)
                  rw [← hszC] at h1
                  have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm1)
                  have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm2)
                  rw [← hg1, ← hg2]; simp only [h1]
                have hLeq : L[i.val] = L[j.val] := by rw [hFi, hFj, hC_eq, hts_eq]
                ext
                exact (List.Nodup.getElem_inj_iff hnd).mp hLeq
      have hcard_le : L.length ≤ ∑ a ∈ Finset.range m, (forestsOfSize a).length * (forestsOfSize (m - 1 - a)).length := by
        have h1 := Fintype.card_le_of_injective φ hφ_inj
        simp only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod] at h1
        rwa [Fin.sum_univ_eq_sum_range (fun a => (forestsOfSize a).length * (forestsOfSize (m - 1 - a)).length) m] at h1
      have hcast : (L.length : ENNReal) ≤
          ∑ a ∈ Finset.range m, ((forestsOfSize a).length : ENNReal) * ((forestsOfSize (m - 1 - a)).length : ENNReal) := by
        exact_mod_cast hcard_le
      calc
        ((forestsOfSize m).length : ENNReal) * tE ^ m
          ≤ (∑ a ∈ Finset.range m, ((forestsOfSize a).length : ENNReal) * ((forestsOfSize (m - 1 - a)).length : ENNReal)) * tE ^ m :=
            mul_le_mul_of_nonneg_right hcast zero_le
        _ = tE * ∑ a ∈ Finset.range m,
              (((forestsOfSize a).length : ENNReal) * tE ^ a) *
              (((forestsOfSize (m - 1 - a)).length : ENNReal) * tE ^ (m - 1 - a)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a ha
            rw [Finset.mem_range] at ha
            have hm_eq : m = 1 + a + (m - 1 - a) := by omega
            have hpow : tE ^ m = tE * tE ^ a * tE ^ (m - 1 - a) := by
              conv_lhs => rw [hm_eq, pow_add, pow_add, pow_one]
            rw [hpow]; ring
    have hsplit : S (N + 1) = 1 + ∑ k ∈ Finset.range (N + 1), ((forestsOfSize (k + 1)).length : ENNReal) * tE ^ (k + 1) := by
      dsimp [S]
      rw [Finset.sum_range_succ']
      have h0 : ((forestsOfSize 0).length : ENNReal) * tE ^ 0 = 1 := by
        have hlen0 : (forestsOfSize 0).length = 1 := by
          have hmem := mem_forestsOfSize 0
          have hsub : forestsOfSize 0 = [[]] := by
            have h1 : [] ∈ forestsOfSize 0 := (hmem []).mpr rfl
            cases hL : forestsOfSize 0 with
            | nil => rw [hL] at h1; cases h1
            | cons x xs =>
              have hx : x = [] := by
                have := (hmem x).mp (by rw [hL]; simp)
                cases x with
                | nil => rfl
                | cons t ts => cases t; simp at this
              subst hx
              have hxs : xs = [] := by
                cases xs with
                | nil => rfl
                | cons y ys =>
                  have hy : y = [] := by
                    have := (hmem y).mp (by rw [hL]; simp)
                    cases y with
                    | nil => rfl
                    | cons t ts => cases t; simp at this
                  subst hy
                  have hnd := nodup_forestsOfSize 0
                  rw [hL] at hnd; simp at hnd
              subst hxs; rfl
          rw [hsub]; rfl
        rw [hlen0]; simp
      rw [h0, add_comm]
    rw [hsplit]
    gcongr
    calc
      ∑ k ∈ Finset.range (N + 1), ((forestsOfSize (k + 1)).length : ENNReal) * tE ^ (k + 1)
        ≤ ∑ k ∈ Finset.range (N + 1),
            tE * ∑ a ∈ Finset.range (k + 1),
              (((forestsOfSize a).length : ENNReal) * tE ^ a) *
              (((forestsOfSize (k - a)).length : ENNReal) * tE ^ (k - a)) := by
          apply Finset.sum_le_sum; intro k _
          simpa using hcard_m (k + 1) (by omega)
      _ = tE * ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (k + 1),
            (((forestsOfSize a).length : ENNReal) * tE ^ a) *
            (((forestsOfSize (k - a)).length : ENNReal) * tE ^ (k - a)) := by
          rw [← Finset.mul_sum]
      _ ≤ tE * (S N * S N) := by
          gcongr
          dsimp [S]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hpair : ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (k + 1),
              (((forestsOfSize a).length : ENNReal) * tE ^ a) *
              (((forestsOfSize (k - a)).length : ENNReal) * tE ^ (k - a)) =
              ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
                (((forestsOfSize p.1).length : ENNReal) * tE ^ p.1) *
                (((forestsOfSize p.2).length : ENNReal) * tE ^ p.2) := by
            rw [Finset.sum_sigma']
            let ψ : (Σ k : ℕ, ℕ) → ℕ × ℕ := fun ⟨k, a⟩ => (a, k - a)
            refine Finset.sum_bij (fun x _ => ψ x) ?_ ?_ ?_ ?_
            · rintro ⟨k, a⟩ hka
              simp only [Finset.mem_sigma, Finset.mem_range] at hka
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ψ]; omega
            · rintro ⟨k₁, a₁⟩ h1 ⟨k₂, a₂⟩ h2 heq
              simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
              simp only [ψ, Prod.mk.injEq] at heq
              have ha : a₁ = a₂ := heq.1
              have hk : k₁ = k₂ := by omega
              subst ha; subst hk; rfl
            · rintro ⟨a, b⟩ hab
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
              refine ⟨⟨a + b, a⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_range]; omega
              · simp [ψ]
            · rintro ⟨k, a⟩ _; rfl
          rw [hpair, ← Finset.sum_product']
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = tE * S N * S N := by ring
  have hS_le : ∀ N : ℕ, S N ≤ ENNReal.ofReal (1 / (1 - q)) := by
    intro N
    induction N with
    | zero =>
      have h0 : S 0 = 1 := by
        dsimp [S]; simp only [Finset.sum_singleton, pow_zero, mul_one]
        have hlen0 : (forestsOfSize 0).length = 1 := by
          have hmem := mem_forestsOfSize 0
          have hsub : forestsOfSize 0 = [[]] := by
            have h1 : [] ∈ forestsOfSize 0 := (hmem []).mpr rfl
            cases hL : forestsOfSize 0 with
            | nil => rw [hL] at h1; cases h1
            | cons x xs =>
              have hx : x = [] := by
                have := (hmem x).mp (by rw [hL]; simp)
                cases x with | nil => rfl | cons t ts => cases t; simp at this
              subst hx
              cases xs with
              | nil => rfl
              | cons y ys =>
                have hy : y = [] := by
                  have := (hmem y).mp (by rw [hL]; simp)
                  cases y with | nil => rfl | cons t ts => cases t; simp at this
                subst hy; have hnd := nodup_forestsOfSize 0; rw [hL] at hnd; simp at hnd
          rw [hsub]; rfl
        rw [hlen0]; simp
      rw [h0, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [one_le_div (by linarith)]; linarith)
    | succ N ih =>
      calc
        S (N + 1) ≤ 1 + tE * S N * S N := hS_step N
        _ ≤ 1 + tE * ENNReal.ofReal (1 / (1 - q)) * ENNReal.ofReal (1 / (1 - q)) := by gcongr
        _ = ENNReal.ofReal (1 + t * (1 / (1 - q)) * (1 / (1 - q))) := by
            have h1mq : 0 < 1 - q := by linarith
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (le_of_lt ht0),
                ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt ht0) (by positivity)),
                ← ENNReal.ofReal_add zero_le_one (by positivity)]
        _ = ENNReal.ofReal (1 / (1 - q)) := by
            congr 1; dsimp [t]; field_simp [show 1 - q ≠ 0 by linarith]; ring
  have hle : forestSum tE ≤ ENNReal.ofReal (1 / (1 - q)) := by
    unfold forestSum
    let eSz : (Σ n : ℕ, { F : PlaneForest // F.size = n }) ≃ PlaneForest :=
      ⟨fun ⟨_, ⟨F, _⟩⟩ => F, fun F => ⟨F.size, ⟨F, rfl⟩⟩, fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl, fun _ => rfl⟩
    rw [← Equiv.tsum_eq eSz, tsum_sigma']
    have hinner : ∀ n : ℕ,
        (∑' F : { F : PlaneForest // F.size = n }, tE ^ F.1.size) = ((forestsOfSize n).length : ENNReal) * tE ^ n := by
      intro n
      let L := forestsOfSize n
      have hnd : L.Nodup := nodup_forestsOfSize n
      let eF : Fin L.length ≃ { F : PlaneForest // F.size = n } :=
        { toFun := fun i => ⟨L[i.val], (mem_forestsOfSize n _).mp (List.getElem_mem i.isLt)⟩
          invFun := fun ⟨F, hF⟩ => ⟨L.idxOf F, List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize n F).mpr hF)⟩
          left_inv := fun i => by ext; exact List.Nodup.idxOf_getElem hnd i.val i.isLt
          right_inv := fun ⟨F, hF⟩ => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize n F).mpr hF))) }
      rw [← Equiv.tsum_eq eF, tsum_fintype]
      have hc : ∀ i : Fin L.length, tE ^ (eF i).1.size = tE ^ n := fun i => by rw [(eF i).2]
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    dsimp only [eSz, Equiv.coe_fn_mk]
    simp_rw [hinner]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N => exact hS_le N
  exact le_antisymm hle hge

lemma tsum_pnode_pow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∑' t : PNode, ENNReal.ofReal (q * (1 - q)) ^ t.size) = ENNReal.ofReal q := by
  have h1 : (∑' t : PNode, ENNReal.ofReal (q * (1 - q)) ^ t.size) =
      ENNReal.ofReal (q * (1 - q)) * forestSum (ENNReal.ofReal (q * (1 - q))) := by
    have := bfsTreeSum_eq (ENNReal.ofReal (q * (1 - q))) 1
    rw [bfsForestSum_one_eq_forestSum] at this
    rw [← this]; unfold bfsTreeSum
    apply tsum_congr; intro t; exact ((bfs_one_eq_pow _).1 t).symm
  rw [h1, forestSum_eq_of_quad hq0 hq1, ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hq0) (by linarith))]
  congr 1; field_simp [show 1 - q ≠ 0 by linarith]

private lemma harris_tsum_unique {α : Type} [Unique α] (f : α → ENNReal) :
    (∑' a : α, f a) = f default := by
  rw [tsum_fintype, Fintype.sum_unique]

lemma tsum_forest_len_pow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (i : ℕ) :
    (∑' S : { S : PlaneForest // S.length = i }, ENNReal.ofReal (q * (1 - q)) ^ S.1.size) =
      ENNReal.ofReal (q ^ i) := by
  induction i with
  | zero =>
    have hU : Unique { S : PlaneForest // S.length = 0 } :=
      ⟨⟨⟨[], rfl⟩⟩, fun ⟨S, hS⟩ => Subtype.ext (List.eq_nil_of_length_eq_zero hS)⟩
    rw [@harris_tsum_unique _ hU]
    have hnil : (@default _ hU.toInhabited).1 = [] := List.eq_nil_of_length_eq_zero (@default _ hU.toInhabited).2
    rw [hnil]; simp
  | succ i ih =>
    let e : { S : PlaneForest // S.length = i + 1 } ≃ PNode × { S : PlaneForest // S.length = i } :=
      { toFun := fun ⟨S, hS⟩ =>
          match S, hS with
          | t :: ts, h => (t, ⟨ts, by simp at h; exact h⟩)
        invFun := fun ⟨t, ⟨ts, h⟩⟩ => ⟨t :: ts, by simp [h]⟩
        left_inv := fun ⟨S, hS⟩ => by cases S with | nil => simp at hS | cons t ts => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [← Equiv.tsum_eq e.symm, tsum_prod']
    have hstep : ∀ t : PNode,
        (∑' ts : { S : PlaneForest // S.length = i },
          ENNReal.ofReal (q * (1 - q)) ^ (e.symm (t, ts)).1.size) =
        ENNReal.ofReal (q * (1 - q)) ^ t.size * ENNReal.ofReal (q ^ i) := by
      intro t
      have hEq : (fun ts : { S : PlaneForest // S.length = i } =>
          ENNReal.ofReal (q * (1 - q)) ^ (e.symm (t, ts)).1.size) =
          fun ts => ENNReal.ofReal (q * (1 - q)) ^ t.size * ENNReal.ofReal (q * (1 - q)) ^ ts.1.size := by
        funext ts; dsimp [e]; rw [pow_add]
      rw [hEq, ENNReal.tsum_mul_left, ih]
    simp_rw [hstep, ENNReal.tsum_mul_right, tsum_pnode_pow_eq hq0 hq1,
        ← ENNReal.ofReal_mul (le_of_lt hq0), pow_succ']

noncomputable def nuWeight (qhat : ℝ) (i : ℕ) (S : PlaneForest) : ℝ :=
  (qhat * (1 - qhat)) ^ S.size / qhat ^ i

lemma nuWeight_nonneg {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (i : ℕ) (S : PlaneForest) :
    0 ≤ nuWeight qhat i S :=
  div_nonneg (pow_nonneg (mul_nonneg (le_of_lt hq0) (by linarith)) _) (pow_nonneg (le_of_lt hq0) _)

lemma nuWeight_mirror (qhat : ℝ) (i : ℕ) (S : PlaneForest) :
    nuWeight qhat i S.mirror = nuWeight qhat i S := by
  unfold nuWeight; rw [PlaneForest.size_mirror]

lemma tsum_nuWeight_eq_one {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (i : ℕ) :
    (∑' S : { S : PlaneForest // S.length = i }, ENNReal.ofReal (nuWeight qhat i S.1)) = 1 := by
  have h1 : ∀ S : { S : PlaneForest // S.length = i },
      ENNReal.ofReal (nuWeight qhat i S.1) =
        ENNReal.ofReal (qhat ^ i)⁻¹ * ENNReal.ofReal (qhat * (1 - qhat)) ^ S.1.size := by
    intro S
    unfold nuWeight
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (le_of_lt hq0) _)),
        ENNReal.ofReal_pow (mul_nonneg (le_of_lt hq0) (by linarith))]
  simp_rw [h1, ENNReal.tsum_mul_left, tsum_forest_len_pow_eq hq0 hq1 i,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (le_of_lt hq0) _)),
      inv_mul_cancel₀ (pow_ne_zero i (ne_of_gt hq0)), ENNReal.ofReal_one]


private lemma PlaneForest.length_le_size : ∀ S : PlaneForest, S.length ≤ S.size
  | [] => by simp
  | PNode.node C :: rest => by
    have ih := PlaneForest.length_le_size rest
    simp only [List.length_cons, PlaneForest.size_cons, PNode.size_node]
    omega

private lemma size_le_of_mem : ∀ {S : PlaneForest} {t : PNode}, t ∈ S → t.size ≤ S.size
  | [], _, h => by simp at h
  | t' :: rest, t, h => by
    rw [PlaneForest.size_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := size_le_of_mem hm; omega

def truncTree (M : ℕ) : ℕ → PNode → PNode
  | 0, _ => PNode.node []
  | d + 1, PNode.node C => PNode.node ((C.take M).map (truncTree M d))

def truncForest (M d : ℕ) (S : PlaneForest) : PlaneForest :=
  S.map (truncTree M d)

lemma truncForest_length (M d : ℕ) (S : PlaneForest) :
    (truncForest M d S).length = S.length := List.length_map _

lemma isLeafAddStar_truncTree (M : ℕ) : ∀ d t, IsLeafAddStar [truncTree M d t] [t]
  | 0, PNode.node C => (isLeafAddStar_nil C).inside
  | d + 1, PNode.node C => by
    have hmap : ∀ L : PlaneForest, IsLeafAddStar (L.map (truncTree M d)) L := by
      intro L
      induction L with
      | nil => exact Relation.ReflTransGen.refl
      | cons t rest ih =>
        simpa using (isLeafAddStar_truncTree M d t).append_both ih
    have htake := hmap (C.take M)
    have hdrop := isLeafAddStar_nil (C.drop M)
    have hall : IsLeafAddStar ((C.take M).map (truncTree M d)) C := by
      have := htake.append_both hdrop
      simpa [List.take_append_drop] using this
    exact hall.inside

lemma isLeafAddStar_truncForest (M d : ℕ) : ∀ S : PlaneForest, IsLeafAddStar (truncForest M d S) S
  | [] => Relation.ReflTransGen.refl
  | t :: rest => by
    simpa [truncForest] using (isLeafAddStar_truncTree M d t).append_both (isLeafAddStar_truncForest M d rest)

lemma truncTree_eq_self (M : ℕ) : ∀ d (t : PNode), t.size ≤ M → t.size ≤ d → truncTree M d t = t
  | 0, PNode.node C, _, hd => by simp only [PNode.size_node] at hd; omega
  | d + 1, PNode.node C, hM, hd => by
    simp only [PNode.size_node] at hM hd
    have hlen : C.length ≤ M := le_trans (PlaneForest.length_le_size C) (by omega)
    simp only [truncTree, List.take_of_length_le hlen]
    congr 1
    apply List.ext_getElem (List.length_map _)
    intro i h1 h2
    rw [List.getElem_map]
    have hcsz := size_le_of_mem (List.getElem_mem h2)
    exact truncTree_eq_self M d C[i] (by omega) (by omega)

lemma truncForest_eq_self {M d : ℕ} {S : PlaneForest} (hM : S.size ≤ M) (hd : S.size ≤ d) :
    truncForest M d S = S := by
  unfold truncForest
  apply List.ext_getElem (List.length_map _)
  intro i h1 h2
  rw [List.getElem_map]
  have htsz := size_le_of_mem (List.getElem_mem h2)
  exact truncTree_eq_self M d S[i] (by omega) (by omega)

def wTrunc (qhat : ℝ) (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  if j.val < M then (1 - qhat) * qhat ^ j.val else qhat ^ M

lemma wTrunc_nonneg {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (M : ℕ) (j : Fin (M + 1)) :
    0 ≤ wTrunc qhat M j := by
  unfold wTrunc; split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _)
  · exact pow_nonneg (le_of_lt hq0) _

lemma sum_wTrunc_eq_one (qhat : ℝ) (M : ℕ) : ∑ j : Fin (M + 1), wTrunc qhat M j = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : wTrunc qhat M (Fin.last M) = qhat ^ M := by simp [wTrunc]
  rw [hlast]
  have hgeom : ∀ n : ℕ, ∑ j : Fin n, (1 - qhat) * qhat ^ j.val = 1 - qhat ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]; ring
  have hcast : ∑ j : Fin M, wTrunc qhat M j.castSucc = ∑ j : Fin M, (1 - qhat) * qhat ^ j.val := by
    apply Finset.sum_congr rfl; intro j _; simp [wTrunc, j.isLt]
  rw [hcast, hgeom M]; ring

def finMulEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b p.1.isLt
    have h2 : p.1.val * b + b = (p.1.val + 1) * b := by ring
    omega⟩
  invFun i :=
    have hb : 0 < b := by cases b with | zero => simp at i; exact i.elim0 | succ _ => omega
    (⟨i.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm a b))⟩,
     ⟨i.val % b, Nat.mod_lt i.val hb⟩)
  left_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
    have hb : 0 < b := by omega
    ext
    · dsimp only
      rw [Nat.mul_comm u b, Nat.mul_add_div hb, Nat.div_eq_of_lt hv, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm u b, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  right_inv := fun ⟨k, hk⟩ => by
    ext; dsimp only
    rw [Nat.mul_comm (k / b) b, Nat.div_add_mod]

def slotsTree (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + M * slotsTree M d

def splitTreeVec (M d : ℕ) (x : Fin (slotsTree M (d + 1)) → Fin (M + 1)) :
    Fin (M + 1) × (Fin M → (Fin (slotsTree M d) → Fin (M + 1))) :=
  (x ⟨0, by simp [slotsTree]⟩,
   fun r k => x ⟨1 + (finMulEquiv M (slotsTree M d) (r, k)).val, by
     have h := (finMulEquiv M (slotsTree M d) (r, k)).isLt; simp [slotsTree]⟩)

def joinTreeVec (M d : ℕ) (p : Fin (M + 1) × (Fin M → (Fin (slotsTree M d) → Fin (M + 1)))) :
    Fin (slotsTree M (d + 1)) → Fin (M + 1) :=
  fun i =>
    if h0 : i.val = 0 then p.1
    else
      let q := (finMulEquiv M (slotsTree M d)).symm ⟨i.val - 1, by
        have hi := i.isLt; simp [slotsTree] at hi; omega⟩
      p.2 q.1 q.2

def splitTreeEquiv (M d : ℕ) :
    (Fin (slotsTree M (d + 1)) → Fin (M + 1)) ≃
      Fin (M + 1) × (Fin M → (Fin (slotsTree M d) → Fin (M + 1))) where
  toFun := splitTreeVec M d
  invFun := joinTreeVec M d
  left_inv x := by
    funext i
    dsimp [joinTreeVec, splitTreeVec]
    split_ifs with h0
    · congr 1; exact Fin.ext h0.symm
    · have hback := congrArg Fin.val ((finMulEquiv M (slotsTree M d)).apply_symm_apply
        ⟨i.val - 1, by have hi := i.isLt; simp [slotsTree] at hi; omega⟩)
      dsimp only at hback
      congr 1; apply Fin.ext; dsimp only; rw [Prod.mk.eta, hback]; omega
  right_inv := fun ⟨c, ys⟩ => by
    apply Prod.ext
    · simp [splitTreeVec, joinTreeVec]
    · funext r k
      dsimp [splitTreeVec, joinTreeVec]
      have hne : ¬ (1 + (finMulEquiv M (slotsTree M d) (r, k)).val = 0) := by omega
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨1 + (finMulEquiv M (slotsTree M d) (r, k)).val - 1, by
          have h := (finMulEquiv M (slotsTree M d) (r, k)).isLt; omega⟩ : Fin (M * slotsTree M d)) =
          finMulEquiv M (slotsTree M d) (r, k) := by ext; simp
      simp only [hsub, Equiv.symm_apply_apply]

lemma prodWeight_joinTreeVec {M : ℕ} (w : Fin (M + 1) → ℝ) (d : ℕ)
    (c : Fin (M + 1)) (ys : Fin M → (Fin (slotsTree M d) → Fin (M + 1))) :
    prodWeight (fun _ => w) (joinTreeVec M d (c, ys)) =
      w c * ∏ r : Fin M, prodWeight (fun _ => w) (ys r) := by
  unfold prodWeight
  have h1 : ∏ i : Fin (slotsTree M (d + 1)), w (joinTreeVec M d (c, ys) i) =
      w (joinTreeVec M d (c, ys) ⟨0, by simp [slotsTree]⟩) *
        ∏ j : Fin (M * slotsTree M d), w (joinTreeVec M d (c, ys) ⟨1 + j.val, by simp [slotsTree]⟩) := by
    let e : Fin (M * slotsTree M d + 1) ≃ Fin (slotsTree M (d + 1)) :=
      finCongr (by simp [slotsTree, Nat.add_comm])
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · congr 2
    · apply Finset.prod_congr rfl; intro j _; congr 2; ext; simp [e, Nat.add_comm]
  rw [h1]
  have h0 : joinTreeVec M d (c, ys) ⟨0, by simp [slotsTree]⟩ = c := by simp [joinTreeVec]
  rw [h0]; congr 1
  rw [← Equiv.prod_comp (finMulEquiv M (slotsTree M d)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro r _
  apply Finset.prod_congr rfl; intro k _
  dsimp [joinTreeVec]
  have hne : ¬ (1 + (finMulEquiv M (slotsTree M d) (r, k)).val = 0) := by omega
  simp only [hne, ↓reduceDIte]
  have hsub : (⟨1 + (finMulEquiv M (slotsTree M d) (r, k)).val - 1, by
      have h := (finMulEquiv M (slotsTree M d) (r, k)).isLt; omega⟩ : Fin (M * slotsTree M d)) =
      finMulEquiv M (slotsTree M d) (r, k) := by ext; simp
  simp only [hsub, Equiv.symm_apply_apply]

def buildTree (M : ℕ) : (d : ℕ) → (Fin (slotsTree M d) → Fin (M + 1)) → PNode
  | 0, _ => PNode.node []
  | d + 1, x =>
    let p := splitTreeVec M d x
    PNode.node ((List.finRange p.1.val).map fun r =>
      buildTree M d (p.2 ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp p.1.isLt)⟩))

lemma buildTree_mono (M : ℕ) : ∀ d (x y : Fin (slotsTree M d) → Fin (M + 1)),
    (∀ i, x i ≤ y i) → IsLeafAddStar [buildTree M d x] [buildTree M d y]
  | 0, _, _, _ => Relation.ReflTransGen.refl
  | d + 1, x, y, hxy => by
    dsimp [buildTree]
    set px := splitTreeVec M d x
    set py := splitTreeVec M d y
    have hc : px.1.val ≤ py.1.val := hxy ⟨0, by simp [slotsTree]⟩
    have hys : ∀ r : Fin M, ∀ k : Fin (slotsTree M d), px.2 r k ≤ py.2 r k :=
      fun r k => hxy ⟨1 + (finMulEquiv M (slotsTree M d) (r, k)).val, by
        have h := (finMulEquiv M (slotsTree M d) (r, k)).isLt; simp [slotsTree]⟩
    have hpref : ∀ n (hnx : n ≤ px.1.val) (hny : n ≤ py.1.val),
        IsLeafAddStar
          ((List.finRange n).map fun r => buildTree M d (px.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hnx (Nat.lt_succ_iff.mp px.1.isLt))⟩))
          ((List.finRange n).map fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hny (Nat.lt_succ_iff.mp py.1.isLt))⟩)) := by
      intro n
      induction n with
      | zero => intro _ _; exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro hnx hny
        rw [List.finRange_succ_last, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
        have hleft : IsLeafAddStar
            ((List.finRange n).map fun r => buildTree M d (px.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans (by omega) (Nat.lt_succ_iff.mp px.1.isLt))⟩))
            ((List.finRange n).map fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans (by omega) (Nat.lt_succ_iff.mp py.1.isLt))⟩)) :=
          ih (by omega) (by omega)
        have hright := buildTree_mono M d (px.2 ⟨n, by have := px.1.isLt; omega⟩)
          (py.2 ⟨n, by have := py.1.isLt; omega⟩) (hys ⟨n, by have := px.1.isLt; omega⟩)
        simpa [List.map_map, Function.comp_def] using hleft.append_both hright
    have hsplit_y : (List.finRange py.1.val).map (fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp py.1.isLt)⟩)) =
        ((List.finRange px.1.val).map fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hc (Nat.lt_succ_iff.mp py.1.isLt))⟩)) ++
        ((List.finRange py.1.val).map (fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp py.1.isLt)⟩))).drop px.1.val := by
      set L := (List.finRange py.1.val).map (fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp py.1.isLt)⟩))
      have htake : L.take px.1.val = (List.finRange px.1.val).map fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (le_trans hc (Nat.lt_succ_iff.mp py.1.isLt))⟩) := by
        apply List.ext_getElem
        · simp [L, Nat.min_eq_left hc]
        · intro i h1 h2; simp [L]
      rw [← htake, List.take_append_drop]
    rw [hsplit_y]
    have htail : IsLeafAddStar [] (((List.finRange py.1.val).map (fun r => buildTree M d (py.2 ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp py.1.isLt)⟩))).drop px.1.val) :=
      isLeafAddStar_nil _
    simpa [px, List.append_nil] using ((hpref px.1.val (le_refl _) hc).append_both htail).inside

private lemma nuWeight_one_node {qhat : ℝ} (hq0 : 0 < qhat) (C : PlaneForest) :
    nuWeight qhat 1 [PNode.node C] = (1 - qhat) * (qhat * (1 - qhat)) ^ C.size := by
  unfold nuWeight
  simp only [PlaneForest.size_cons, PlaneForest.size_nil, Nat.add_zero, PNode.size_node, pow_one]
  rw [pow_add, pow_one]
  have hq : qhat ≠ 0 := ne_of_gt hq0
  calc
    qhat * (1 - qhat) * (qhat * (1 - qhat)) ^ C.size / qhat
      = (qhat / qhat) * ((1 - qhat) * (qhat * (1 - qhat)) ^ C.size) := by ring
    _ = (1 - qhat) * (qhat * (1 - qhat)) ^ C.size := by rw [div_self hq, one_mul]

private lemma prod_nuWeight_one {qhat : ℝ} (hq0 : 0 < qhat) (C : PlaneForest) :
    (1 - qhat) * qhat ^ C.length * (∏ r : Fin C.length, nuWeight qhat 1 [C[r.val]]) =
      nuWeight qhat 1 [PNode.node C] := by
  rw [nuWeight_one_node hq0]
  have hprod : ∏ r : Fin C.length, nuWeight qhat 1 [C[r.val]] =
      (qhat * (1 - qhat)) ^ C.size / qhat ^ C.length := by
    induction C with
    | nil => simp
    | cons t rest ih =>
      change (∏ r : Fin (rest.length + 1), nuWeight qhat 1 [(t :: rest)[r.val]]) =
          (qhat * (1 - qhat)) ^ PlaneForest.size (t :: rest) / qhat ^ (rest.length + 1)
      rw [Fin.prod_univ_succ, PlaneForest.size_cons, pow_add, pow_succ']
      have h0 : nuWeight qhat 1 [(t :: rest)[0]] = (qhat * (1 - qhat)) ^ t.size / qhat := by
        unfold nuWeight; simp
      have hrest : (∏ i : Fin rest.length, nuWeight qhat 1 [(t :: rest)[i.succ.val]]) =
          ∏ i : Fin rest.length, nuWeight qhat 1 [rest[i.val]] := by rfl
      simp only [Fin.val_zero]
      rw [h0, hrest, ih, div_mul_div_comm]
  rw [hprod]
  have hqn : qhat ^ C.length ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
  rw [mul_assoc, mul_div_cancel₀ _ hqn]

private lemma ennreal_tsum_pi_fin : ∀ {k : ℕ} {α : Fin k → Type} (f : (r : Fin k) → α r → ENNReal),
    (∑' g : (r : Fin k) → α r, ∏ r : Fin k, f r (g r)) =
      ∏ r : Fin k, ∑' a : α r, f r a
  | 0, α, _ => by
    have hU : Unique ((r : Fin 0) → α r) := inferInstance
    rw [@harris_tsum_unique _ hU]; simp
  | k + 1, α, f => by
    let e : ((r : Fin (k + 1)) → α r) ≃ α 0 × ((r : Fin k) → α r.succ) :=
      { toFun := fun g => (g 0, fun r => g r.succ)
        invFun := fun ⟨a, gs⟩ r => Fin.cases a (fun j => gs j) r
        left_inv := fun g => by funext r; refine Fin.cases rfl (fun _ => rfl) r
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.tsum_eq e.symm, tsum_prod', Fin.prod_univ_succ]
    have hstep : ∀ a : α 0,
        (∑' gs : (r : Fin k) → α r.succ, ∏ r : Fin (k + 1), f r (e.symm (a, gs) r)) =
        f 0 a * ∏ r : Fin k, ∑' b : α r.succ, f r.succ b := by
      intro a
      have hfn : (fun gs : (r : Fin k) → α r.succ => ∏ r : Fin (k + 1), f r (e.symm (a, gs) r)) =
          fun gs => f 0 a * ∏ r : Fin k, f r.succ (gs r) := by
        funext gs; rw [Fin.prod_univ_succ]; rfl
      rw [hfn, ENNReal.tsum_mul_left, ennreal_tsum_pi_fin (fun r => f r.succ)]
    simp_rw [hstep, ENNReal.tsum_mul_right]

private lemma getElem_finRange_eq {n i : ℕ} (h : i < (List.finRange n).length) :
    (List.finRange n)[i] = ⟨i, List.length_finRange (n := n) ▸ h⟩ :=
  Fin.ext (by simp)

private lemma getElem_finRange_val_eq {n : ℕ} (r : Fin n) (h : r.val < (List.finRange n).length) :
    (List.finRange n)[r.val] = r :=
  Fin.ext (by simp)

private lemma dep_subtype_val_congr {α β : Type} {P : α → β → Prop}
    (g : (a : α) → { b : β // P a b }) {a₁ a₂ : α} (h : a₁ = a₂) :
    (g a₁).1 = (g a₂).1 := by
  subst h; rfl

lemma pushforward_truncTree {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (M : ℕ) :
    ∀ d (t0 : PNode),
      ENNReal.ofReal (∑ x : Fin (slotsTree M d) → Fin (M + 1),
          if buildTree M d x = t0 then prodWeight (fun _ => wTrunc qhat M) x else 0) =
        ∑' t : { t : PNode // truncTree M d t = t0 }, ENNReal.ofReal (nuWeight qhat 1 [t.1])
  | 0, t0 => by
    by_cases ht0 : t0 = PNode.node []
    · subst ht0
      have hLHS0 : ENNReal.ofReal (∑ x : Fin (slotsTree M 0) → Fin (M + 1),
          if buildTree M 0 x = PNode.node [] then prodWeight (fun _ => wTrunc qhat M) x else 0) = 1 := by
        let hU : Unique (Fin (slotsTree M 0) → Fin (M + 1)) :=
          { default := fun i => Fin.elim0 (by simpa [slotsTree] using i)
            uniq := fun f => by funext i; exact Fin.elim0 (by simpa [slotsTree] using i) }
        rw [@Fintype.sum_unique _ _ _ _ hU]
        simp only [buildTree, ↓reduceIte, prodWeight]
        have hemp : (Finset.univ : Finset (Fin (slotsTree M 0))) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i _ => Fin.elim0 (by simpa [slotsTree] using i)
        rw [hemp, Finset.prod_empty, ENNReal.ofReal_one]
      rw [hLHS0]
      let e : { t : PNode // truncTree M 0 t = PNode.node [] } ≃ { S : PlaneForest // S.length = 1 } :=
        { toFun := fun ⟨t, _⟩ => ⟨[t], rfl⟩
          invFun := fun ⟨S, hS⟩ =>
            match S, hS with
            | [t], _ => ⟨t, rfl⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨S, hS⟩ => by
            cases S with | nil => simp at hS | cons t rest => cases rest with | nil => rfl | cons _ _ => simp at hS }
      have h1 := tsum_nuWeight_eq_one hq0 hq1 1
      rw [← Equiv.tsum_eq e] at h1
      exact h1.symm
    · have hne : PNode.node [] ≠ t0 := Ne.symm ht0
      have hsum0 : (∑ x : Fin (slotsTree M 0) → Fin (M + 1),
          if buildTree M 0 x = t0 then prodWeight (fun _ => wTrunc qhat M) x else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [buildTree, hne]
      rw [hsum0, ENNReal.ofReal_zero]
      have hemp : IsEmpty { t : PNode // truncTree M 0 t = t0 } := ⟨fun ⟨_, h⟩ => hne h⟩
      rw [tsum_empty]
  | d + 1, PNode.node C0 => by
    have hw_nn := wTrunc_nonneg hq0 hq1 M
    have hw_one := sum_wTrunc_eq_one qhat M
    rw [← Equiv.sum_comp (splitTreeEquiv M d).symm, Fintype.sum_prod_type]
    have hLHS : ∑ c : Fin (M + 1), ∑ ys : Fin M → (Fin (slotsTree M d) → Fin (M + 1)),
        (if buildTree M (d + 1) (joinTreeVec M d (c, ys)) = PNode.node C0
         then prodWeight (fun _ => wTrunc qhat M) (joinTreeVec M d (c, ys)) else 0) =
        if hlen : C0.length ≤ M then
          wTrunc qhat M ⟨C0.length, Nat.lt_succ_of_le hlen⟩ *
            ∏ r : Fin C0.length, ∑ y : Fin (slotsTree M d) → Fin (M + 1),
              if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0
        else 0 := by
      have hterm : ∀ c : Fin (M + 1),
          (∑ ys : Fin M → (Fin (slotsTree M d) → Fin (M + 1)),
            if buildTree M (d + 1) (joinTreeVec M d (c, ys)) = PNode.node C0
            then prodWeight (fun _ => wTrunc qhat M) (joinTreeVec M d (c, ys)) else 0) =
          if hc : c.val = C0.length then
            wTrunc qhat M c *
              ∏ r : Fin C0.length, ∑ y : Fin (slotsTree M d) → Fin (M + 1),
                if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0
          else 0 := by
        intro c
        have hbt : ∀ ys, buildTree M (d + 1) (joinTreeVec M d (c, ys)) =
            PNode.node ((List.finRange c.val).map fun r =>
              buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp c.isLt)⟩)) := by
          intro ys; dsimp [buildTree]
          have hs : splitTreeVec M d (joinTreeVec M d (c, ys)) = (c, ys) :=
            (splitTreeEquiv M d).right_inv (c, ys)
          have hs1 : (splitTreeVec M d (joinTreeVec M d (c, ys))).1 = c := congrArg Prod.fst hs
          have hs2 : (splitTreeVec M d (joinTreeVec M d (c, ys))).2 = ys := congrArg Prod.snd hs
          congr 1
          apply List.ext_getElem (by simp [hs1])
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          congr 1
          exact congrArg₂ (fun f idx => f idx) hs2 (Fin.ext rfl)
        by_cases hc : c.val = C0.length
        · simp only [hc, ↓reduceDIte]
          have hcond : ∀ ys : Fin M → (Fin (slotsTree M d) → Fin (M + 1)),
              (if buildTree M (d + 1) (joinTreeVec M d (c, ys)) = PNode.node C0
               then prodWeight (fun _ => wTrunc qhat M) (joinTreeVec M d (c, ys)) else 0) =
              wTrunc qhat M c * ∏ r : Fin M,
                (if hr : r.val < C0.length then
                  (if buildTree M d (ys r) = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) (ys r) else 0)
                 else prodWeight (fun _ => wTrunc qhat M) (ys r)) := by
            intro ys
            rw [hbt ys, prodWeight_joinTreeVec]
            by_cases hall : ∀ r : Fin M, ∀ hr : r.val < C0.length, buildTree M d (ys r) = C0[r.val]
            · have heq : PNode.node ((List.finRange c.val).map fun r =>
                  buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp c.isLt)⟩)) = PNode.node C0 := by
                congr 1; apply List.ext_getElem (by simp [hc])
                intro i h1 h2; simp only [List.getElem_map, List.getElem_finRange]
                exact hall ⟨i, by omega⟩ h2
              simp only [heq, ↓reduceIte]; congr 1
              apply Finset.prod_congr rfl; intro r _
              by_cases hr : r.val < C0.length
              · simp only [hr, ↓reduceDIte, hall r hr, ↓reduceIte]
              · simp only [hr, ↓reduceDIte]
            · push Not at hall
              rcases hall with ⟨r0, hr0, hne0⟩
              have hne : PNode.node ((List.finRange c.val).map fun r =>
                  buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp c.isLt)⟩)) ≠ PNode.node C0 := by
                intro heq
                have hL := congrArg (fun t => match t with | PNode.node L => L) heq
                have hget := congrArg (fun L : List PNode => L[r0.val]?) hL
                have hlen : (List.finRange c.val).length = c.val := List.length_finRange
                rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : r0.val < (List.finRange c.val).length),
                    Option.map_some, List.getElem_finRange, List.getElem?_eq_getElem hr0] at hget
                exact hne0 (Option.some.inj hget)
              simp only [hne, ↓reduceIte]
              have hprod0 : (∏ r : Fin M,
                  if hr : r.val < C0.length then
                    (if buildTree M d (ys r) = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) (ys r) else 0)
                  else prodWeight (fun _ => wTrunc qhat M) (ys r)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ r0) (by simp only [hr0, ↓reduceDIte, hne0, ↓reduceIte])
              rw [hprod0, mul_zero]
          simp_rw [hcond]
          rw [← Finset.mul_sum]
          congr 1
          have hps := Fintype.prod_sum (fun (r : Fin M) (y : Fin (slotsTree M d) → Fin (M + 1)) =>
            if hr : r.val < C0.length then
              (if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0)
            else prodWeight (fun _ => wTrunc qhat M) y)
          rw [← hps]
          have hsplit_prod : (∏ r : Fin M,
              ∑ y : Fin (slotsTree M d) → Fin (M + 1),
                if hr : r.val < C0.length then
                  (if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0)
                else prodWeight (fun _ => wTrunc qhat M) y) =
              (∏ r ∈ Finset.univ.filter (fun r : Fin M => r.val < C0.length),
                ∑ y : Fin (slotsTree M d) → Fin (M + 1),
                  if hr : r.val < C0.length then
                    (if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0)
                  else prodWeight (fun _ => wTrunc qhat M) y) := by
            symm
            apply Finset.prod_subset (Finset.filter_subset _ _)
            intro r _ hnot
            rw [Finset.mem_filter] at hnot
            have hr : ¬ (r.val < C0.length) := fun h => hnot ⟨Finset.mem_univ r, h⟩
            simp only [hr, ↓reduceDIte]
            exact sum_prodWeight_eq_one (fun _ => wTrunc qhat M) (fun _ => hw_one)
          rw [hsplit_prod]
          refine Finset.prod_bij (fun r _ => (⟨r.val, by have := Finset.mem_filter.mp ‹_›; exact this.2⟩ : Fin C0.length))
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨⟨j.val, by have := c.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun r hr => by simp only [(Finset.mem_filter.mp hr).2, ↓reduceDIte])
        · simp only [hc, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro ys _
          rw [hbt ys]
          have hne : PNode.node ((List.finRange c.val).map fun r =>
              buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp c.isLt)⟩)) ≠ PNode.node C0 := by
            intro heq
            have hL := congrArg (fun t => match t with | PNode.node L => L.length) heq
            simp only [List.length_map, List.length_finRange] at hL
            exact hc hL
          simp only [hne, ↓reduceIte]
      simp_rw [hterm]
      by_cases hlen : C0.length ≤ M
      · simp only [hlen, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨C0.length, Nat.lt_succ_of_le hlen⟩ : Fin (M + 1))]
        · simp
        · intro c _ hne; have hne' : c.val ≠ C0.length := fun h => hne (Fin.ext h); simp only [hne', ↓reduceDIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hlen, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro c _
        have hne' : c.val ≠ C0.length := by have := c.isLt; omega
        simp only [hne', ↓reduceDIte]
    change ENNReal.ofReal (∑ c : Fin (M + 1), ∑ ys : Fin M → (Fin (slotsTree M d) → Fin (M + 1)),
        if buildTree M (d + 1) (joinTreeVec M d (c, ys)) = PNode.node C0
        then prodWeight (fun _ => wTrunc qhat M) (joinTreeVec M d (c, ys)) else 0) = _
    rw [hLHS]
    by_cases hlen : C0.length ≤ M
    · simp only [hlen, ↓reduceDIte]
      rw [ENNReal.ofReal_mul (hw_nn _), ENNReal.ofReal_prod_of_nonneg (fun r _ =>
        Finset.sum_nonneg fun y _ => by split_ifs; exact prodWeight_nonneg (fun _ => hw_nn) y; exact le_refl 0)]
      have hih : ∀ r : Fin C0.length,
          ENNReal.ofReal (∑ y : Fin (slotsTree M d) → Fin (M + 1),
            if buildTree M d y = C0[r.val] then prodWeight (fun _ => wTrunc qhat M) y else 0) =
          ∑' t : { t : PNode // truncTree M d t = C0[r.val] }, ENNReal.ofReal (nuWeight qhat 1 [t.1]) :=
        fun r => pushforward_truncTree hq0 hq1 M d C0[r.val]
      simp_rw [hih]
      by_cases hlt : C0.length < M
      ·
        have hw_val : wTrunc qhat M ⟨C0.length, Nat.lt_succ_of_le hlen⟩ = (1 - qhat) * qhat ^ C0.length := by
          simp [wTrunc, hlt]
        rw [hw_val, ← ennreal_tsum_pi_fin (fun (r : Fin C0.length) (t : { t : PNode // truncTree M d t = C0[r.val] }) =>
            ENNReal.ofReal (nuWeight qhat 1 [t.1]))]
        rw [← ENNReal.tsum_mul_left]
        let e : ((r : Fin C0.length) → { t : PNode // truncTree M d t = C0[r.val] }) ≃
            { t : PNode // truncTree M (d + 1) t = PNode.node C0 } :=
          { toFun := fun g =>
              ⟨PNode.node ((List.finRange C0.length).map fun r => (g r).1), by
                have htake : ((List.finRange C0.length).map fun r => (g r).1).take M =
                    (List.finRange C0.length).map fun r => (g r).1 :=
                  List.take_of_length_le (by simp; exact hlen)
                simp only [truncTree, htake]
                congr 1; apply List.ext_getElem (by simp)
                intro i h1 h2; simp only [List.getElem_map]
                rw [dep_subtype_val_congr g (getElem_finRange_eq _)]
                exact (g ⟨i, h2⟩).2⟩
            invFun := fun ⟨t, ht⟩ =>
              match t, ht with
              | PNode.node C, hC =>
                have hClen : C.length = C0.length := by
                  have := congrArg (fun u => match u with | PNode.node L => L.length) hC
                  simp only [truncTree, List.length_map, List.length_take] at this
                  omega
                fun r => ⟨C[r.val]'(by omega), by
                  have hL := congrArg (fun u => match u with | PNode.node L => L) hC
                  have hget := congrArg (fun L : List PNode => L[r.val]?) hL
                  simp only [truncTree, List.take_of_length_le (by omega : C.length ≤ M),
                    List.getElem?_map, List.getElem?_eq_getElem (by omega : r.val < C.length),
                    Option.map_some, List.getElem?_eq_getElem r.isLt, Option.some.injEq] at hget
                  exact hget⟩
            left_inv := fun g => by
              funext r; apply Subtype.ext
              simp only [List.getElem_map]
              exact dep_subtype_val_congr g (getElem_finRange_val_eq r _)
            right_inv := fun ⟨t, ht⟩ => by
              cases t with
              | node C =>
                have hClen : C.length = C0.length := by
                  have := congrArg (fun u => match u with | PNode.node L => L.length) ht
                  simp only [truncTree, List.length_map, List.length_take] at this
                  omega
                dsimp only
                apply Subtype.ext; dsimp only; congr 1
                apply List.ext_getElem (by rw [List.length_map, List.length_finRange, hClen])
                intro i h1 h2; simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] }
        rw [← Equiv.tsum_eq e]
        apply tsum_congr; intro g
        set C : PlaneForest := (List.finRange C0.length).map fun r => (g r).1
        have hClen : C.length = C0.length := by simp [C]
        have hpt := prod_nuWeight_one hq0 C
        rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => nuWeight_nonneg hq0 hq1 1 _),
            ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))]
        congr 1
        dsimp [e]
        have hpowC : qhat ^ C0.length = qhat ^ C.length := by rw [hClen]
        rw [← hpt, hpowC]
        congr 1
        refine Finset.prod_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun r _ => by
            simp only [C, List.getElem_map]
            rw [dep_subtype_val_congr g (getElem_finRange_val_eq r _)])
      ·
        have heqM : C0.length = M := by omega
        have hw_val : wTrunc qhat M ⟨C0.length, Nat.lt_succ_of_le hlen⟩ = qhat ^ M := by
          simp [wTrunc, heqM]
        rw [hw_val, ← ennreal_tsum_pi_fin (fun (r : Fin C0.length) (t : { t : PNode // truncTree M d t = C0[r.val] }) =>
            ENNReal.ofReal (nuWeight qhat 1 [t.1]))]
        have hqM_eq : ENNReal.ofReal (qhat ^ M) =
            ENNReal.ofReal ((1 - qhat) * qhat ^ M) * forestSum (ENNReal.ofReal (qhat * (1 - qhat))) := by
          rw [forestSum_eq_of_quad hq0 hq1, ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))]
          congr 1; field_simp [show 1 - qhat ≠ 0 by linarith]
        rw [hqM_eq, mul_assoc, mul_comm (forestSum _), ← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        unfold forestSum
        have hpair : (∑' g : (r : Fin C0.length) → { t : PNode // truncTree M d t = C0[r.val] },
            ENNReal.ofReal ((1 - qhat) * qhat ^ M) * (∏ r : Fin C0.length, ENNReal.ofReal (nuWeight qhat 1 [(g r).1])) *
              ∑' R : PlaneForest, ENNReal.ofReal (qhat * (1 - qhat)) ^ R.size) =
            ∑' p : ((r : Fin C0.length) → { t : PNode // truncTree M d t = C0[r.val] }) × PlaneForest,
              ENNReal.ofReal ((1 - qhat) * qhat ^ M) * (∏ r : Fin C0.length, ENNReal.ofReal (nuWeight qhat 1 [(p.1 r).1])) *
                ENNReal.ofReal (qhat * (1 - qhat)) ^ p.2.size := by
          rw [tsum_prod']; apply tsum_congr; intro g; exact ENNReal.tsum_mul_left.symm
        rw [hpair]
        let e : (((r : Fin C0.length) → { t : PNode // truncTree M d t = C0[r.val] }) × PlaneForest) ≃
            { t : PNode // truncTree M (d + 1) t = PNode.node C0 } :=
          { toFun := fun ⟨g, R⟩ =>
              ⟨PNode.node (((List.finRange C0.length).map fun r => (g r).1) ++ R), by
                simp only [truncTree]
                have htake : (((List.finRange C0.length).map fun r => (g r).1) ++ R).take M =
                    (List.finRange C0.length).map fun r => (g r).1 := by
                  rw [List.take_append_of_le_length (by simp [heqM]),
                      List.take_of_length_le (by simp [heqM])]
                rw [htake]; congr 1
                apply List.ext_getElem (by simp)
                intro i h1 h2; simp only [List.getElem_map]
                rw [dep_subtype_val_congr g (getElem_finRange_eq _)]
                exact (g ⟨i, h2⟩).2⟩
            invFun := fun ⟨t, ht⟩ =>
              match t, ht with
              | PNode.node C, hC =>
                have hMle : M ≤ C.length := by
                  have := congrArg (fun u => match u with | PNode.node L => L.length) hC
                  simp only [truncTree, List.length_map, List.length_take] at this
                  omega
                (fun r => ⟨C[r.val]'(by omega), by
                  have hL := congrArg (fun u => match u with | PNode.node L => L) hC
                  have hget := congrArg (fun L : List PNode => L[r.val]?) hL
                  simp only [truncTree, List.getElem?_map,
                    List.getElem?_take_of_lt (by omega : r.val < M),
                    List.getElem?_eq_getElem (by omega : r.val < C.length),
                    Option.map_some, List.getElem?_eq_getElem r.isLt, Option.some.injEq] at hget
                  exact hget⟩, C.drop M)
            left_inv := fun ⟨g, R⟩ => by
              apply Prod.ext
              · funext r; apply Subtype.ext
                simp only [List.getElem_append_left (by simp : r.val < ((List.finRange C0.length).map fun r => (g r).1).length),
                  List.getElem_map]
                exact dep_subtype_val_congr g (getElem_finRange_val_eq r _)
              · simp [heqM]
            right_inv := fun ⟨t, ht⟩ => by
              cases t with
              | node C =>
                have hMle : M ≤ C.length := by
                  have := congrArg (fun u => match u with | PNode.node L => L.length) ht
                  simp only [truncTree, List.length_map, List.length_take] at this
                  omega
                dsimp only
                apply Subtype.ext; dsimp only; congr 1
                have hhead : (List.finRange C0.length).map (fun r => C[r.val]'(by omega)) = C.take M := by
                  apply List.ext_getElem (by simp [heqM, Nat.min_eq_left hMle])
                  intro i h1 h2; simp
                rw [hhead, List.take_append_drop] }
        rw [← Equiv.tsum_eq e]
        apply tsum_congr; rintro ⟨g, R⟩
        set H : PlaneForest := (List.finRange C0.length).map fun r => (g r).1
        have hHlen : H.length = M := by simp [H, heqM]
        have hpt := prod_nuWeight_one hq0 H
        rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => nuWeight_nonneg hq0 hq1 1 _),
            ← ENNReal.ofReal_pow (mul_nonneg (le_of_lt hq0) (by linarith)),
            ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _)),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))
              (Finset.prod_nonneg fun _ _ => nuWeight_nonneg hq0 hq1 1 _))]
        congr 1
        dsimp [e]
        rw [nuWeight_one_node hq0, PlaneForest.size_append, pow_add]
        have hprod_eq : (∏ r : Fin C0.length, nuWeight qhat 1 [(g r).1]) =
            ∏ r : Fin H.length, nuWeight qhat 1 [H[r.val]] := by
          refine Finset.prod_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (fun r _ => by
              simp only [H, List.getElem_map]
              rw [dep_subtype_val_congr g (getElem_finRange_val_eq r _)])
        have hpowM : qhat ^ M = qhat ^ H.length := by rw [hHlen]
        rw [hprod_eq, hpowM, hpt, nuWeight_one_node hq0]; ring
    · simp only [hlen, ↓reduceDIte, ENNReal.ofReal_zero]
      have hemp : IsEmpty { t : PNode // truncTree M (d + 1) t = PNode.node C0 } := by
        refine ⟨fun ⟨t, ht⟩ => ?_⟩
        cases t with
        | node C =>
          have := congrArg (fun u => match u with | PNode.node L => L.length) ht
          simp only [truncTree, List.length_map, List.length_take] at this
          omega
      rw [tsum_empty]

def buildForestPad (M d L i : ℕ) (hi : i ≤ L)
    (y : Fin (L * slotsTree M d) → Fin (M + 1)) : PlaneForest :=
  (List.finRange i).map fun r =>
    buildTree M d (fun k => y (finMulEquiv L (slotsTree M d) (⟨r.val, lt_of_lt_of_le r.isLt hi⟩, k)))

lemma buildForestPad_length (M d L i : ℕ) (hi : i ≤ L)
    (y : Fin (L * slotsTree M d) → Fin (M + 1)) :
    (buildForestPad M d L i hi y).length = i := by
  simp [buildForestPad]

lemma buildForestPad_mono (M d L : ℕ) : ∀ (i : ℕ) (hi : i ≤ L)
    (x y : Fin (L * slotsTree M d) → Fin (M + 1)),
    (∀ a, x a ≤ y a) → IsLeafAddStar (buildForestPad M d L i hi x) (buildForestPad M d L i hi y)
  | 0, _, _, _, _ => Relation.ReflTransGen.refl
  | i + 1, hi, x, y, hxy => by
    unfold buildForestPad
    rw [List.finRange_succ_last, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    have hleft := buildForestPad_mono M d L i (by omega) x y hxy
    have hright := buildTree_mono M d
      (fun k => x (finMulEquiv L (slotsTree M d) (⟨i, by omega⟩, k)))
      (fun k => y (finMulEquiv L (slotsTree M d) (⟨i, by omega⟩, k)))
      (fun k => hxy _)
    simpa [buildForestPad, List.map_map, Function.comp_def] using hleft.append_both hright

private lemma nuWeight_eq_prod_one {qhat : ℝ} (_hq0 : 0 < qhat) (S : PlaneForest) :
    nuWeight qhat S.length S = ∏ r : Fin S.length, nuWeight qhat 1 [S[r.val]] := by
  induction S with
  | nil => simp [nuWeight]
  | cons t rest ih =>
    change nuWeight qhat (rest.length + 1) (t :: rest) =
      ∏ r : Fin (rest.length + 1), nuWeight qhat 1 [(t :: rest)[r.val]]
    rw [Fin.prod_univ_succ]
    have h0 : nuWeight qhat 1 [(t :: rest)[0]] = (qhat * (1 - qhat)) ^ t.size / qhat := by
      unfold nuWeight; simp
    have hrest : (∏ i : Fin rest.length, nuWeight qhat 1 [(t :: rest)[i.succ.val]]) =
        nuWeight qhat rest.length rest := ih.symm
    simp only [Fin.val_zero]
    rw [h0, hrest]
    unfold nuWeight
    rw [PlaneForest.size_cons, pow_add, pow_succ', div_mul_div_comm]

lemma pushforward_truncForestPad {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2)
    (M d L i : ℕ) (hi : i ≤ L) (S0 : PlaneForest) (hS0 : S0.length = i) :
    ENNReal.ofReal (∑ y : Fin (L * slotsTree M d) → Fin (M + 1),
        if buildForestPad M d L i hi y = S0 then prodWeight (fun _ => wTrunc qhat M) y else 0) =
      ∑' S : { S : PlaneForest // S.length = i ∧ truncForest M d S = S0 }, ENNReal.ofReal (nuWeight qhat i S.1) := by
  have hw_nn := wTrunc_nonneg hq0 hq1 M
  have hw_one := sum_wTrunc_eq_one qhat M
  let eY : (Fin L → (Fin (slotsTree M d) → Fin (M + 1))) ≃ (Fin (L * slotsTree M d) → Fin (M + 1)) :=
    { toFun := fun ys a => let q := (finMulEquiv L (slotsTree M d)).symm a; ys q.1 q.2
      invFun := fun y r k => y (finMulEquiv L (slotsTree M d) (r, k))
      left_inv := fun ys => by funext r k; simp
      right_inv := fun y => by funext a; simp }
  rw [← Equiv.sum_comp eY]
  have hpw : ∀ ys : Fin L → (Fin (slotsTree M d) → Fin (M + 1)),
      prodWeight (fun _ => wTrunc qhat M) (eY ys) =
        ∏ r : Fin L, prodWeight (fun _ => wTrunc qhat M) (ys r) := by
    intro ys; unfold prodWeight
    rw [← Equiv.prod_comp (finMulEquiv L (slotsTree M d)), Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro r _
    apply Finset.prod_congr rfl; intro k _
    simp [eY]
  have hbt : ∀ ys : Fin L → (Fin (slotsTree M d) → Fin (M + 1)),
      buildForestPad M d L i hi (eY ys) =
        (List.finRange i).map fun r => buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt hi⟩) := by
    intro ys; unfold buildForestPad; simp [eY]
  have hcond : ∀ ys : Fin L → (Fin (slotsTree M d) → Fin (M + 1)),
      (if buildForestPad M d L i hi (eY ys) = S0 then prodWeight (fun _ => wTrunc qhat M) (eY ys) else 0) =
      ∏ r : Fin L,
        if hr : r.val < i then
          (if buildTree M d (ys r) = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) (ys r) else 0)
        else prodWeight (fun _ => wTrunc qhat M) (ys r) := by
    intro ys
    rw [hbt ys, hpw ys]
    by_cases hall : ∀ r : Fin L, ∀ hr : r.val < i, buildTree M d (ys r) = S0[r.val]'(by omega)
    · have heq : ((List.finRange i).map fun r => buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt hi⟩)) = S0 := by
        apply List.ext_getElem (by simp [hS0])
        intro k h1 h2; simp only [List.getElem_map, List.getElem_finRange]
        have hk : k < i := by omega
        exact hall ⟨k, by omega⟩ hk
      simp only [heq, ↓reduceIte]
      apply Finset.prod_congr rfl; intro r _
      by_cases hr : r.val < i
      · simp only [hr, ↓reduceDIte, hall r hr, ↓reduceIte]
      · simp only [hr, ↓reduceDIte]
    · push Not at hall
      rcases hall with ⟨r0, hr0, hne0⟩
      have hne : ((List.finRange i).map fun r => buildTree M d (ys ⟨r.val, lt_of_lt_of_le r.isLt hi⟩)) ≠ S0 := by
        intro heq
        have hget := congrArg (fun L : List PNode => L[r0.val]?) heq
        have hlen : (List.finRange i).length = i := List.length_finRange
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : r0.val < (List.finRange i).length),
            Option.map_some, List.getElem_finRange,
            List.getElem?_eq_getElem (by omega : r0.val < S0.length)] at hget
        exact hne0 (Option.some.inj hget)
      simp only [hne, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp only [hr0, ↓reduceDIte, hne0, ↓reduceIte])
  simp_rw [hcond]
  have hps := Fintype.prod_sum (fun (r : Fin L) (y : Fin (slotsTree M d) → Fin (M + 1)) =>
    if hr : r.val < i then
      (if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0)
    else prodWeight (fun _ => wTrunc qhat M) y)
  rw [← hps]
  have hdrop : (∏ r : Fin L, ∑ y : Fin (slotsTree M d) → Fin (M + 1),
      if hr : r.val < i then
        (if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0)
      else prodWeight (fun _ => wTrunc qhat M) y) =
      ∏ r : Fin i, ∑ y : Fin (slotsTree M d) → Fin (M + 1),
        if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0 := by
    have hsub : (∏ r : Fin L, ∑ y : Fin (slotsTree M d) → Fin (M + 1),
        if hr : r.val < i then
          (if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0)
        else prodWeight (fun _ => wTrunc qhat M) y) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin L => r.val < i),
          ∑ y : Fin (slotsTree M d) → Fin (M + 1),
            if hr : r.val < i then
              (if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0)
            else prodWeight (fun _ => wTrunc qhat M) y := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro r _ hnot
      rw [Finset.mem_filter] at hnot
      have hr : ¬ (r.val < i) := fun h => hnot ⟨Finset.mem_univ r, h⟩
      simp only [hr, ↓reduceDIte]
      exact sum_prodWeight_eq_one (fun _ => wTrunc qhat M) (fun _ => hw_one)
    rw [hsub]
    refine Finset.prod_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin i))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun r hr => by simp only [(Finset.mem_filter.mp hr).2, ↓reduceDIte])
  rw [hdrop, ENNReal.ofReal_prod_of_nonneg (fun r _ =>
    Finset.sum_nonneg fun y _ => by split_ifs; exact prodWeight_nonneg (fun _ => hw_nn) y; exact le_refl 0)]
  have hpt : ∀ r : Fin i,
      ENNReal.ofReal (∑ y : Fin (slotsTree M d) → Fin (M + 1),
        if buildTree M d y = S0[r.val]'(by omega) then prodWeight (fun _ => wTrunc qhat M) y else 0) =
      ∑' t : { t : PNode // truncTree M d t = S0[r.val]'(by omega) }, ENNReal.ofReal (nuWeight qhat 1 [t.1]) :=
    fun r => pushforward_truncTree hq0 hq1 M d (S0[r.val]'(by omega))
  simp_rw [hpt]
  rw [← ennreal_tsum_pi_fin (fun (r : Fin i) (t : { t : PNode // truncTree M d t = S0[r.val]'(by omega) }) =>
      ENNReal.ofReal (nuWeight qhat 1 [t.1]))]
  let eS : ((r : Fin i) → { t : PNode // truncTree M d t = S0[r.val]'(by omega) }) ≃
      { S : PlaneForest // S.length = i ∧ truncForest M d S = S0 } :=
    { toFun := fun g =>
        ⟨(List.finRange i).map fun r => (g r).1, by
          refine ⟨by simp, ?_⟩
          unfold truncForest
          apply List.ext_getElem (by simp [hS0])
          intro k h1 h2; simp only [List.getElem_map]
          rw [dep_subtype_val_congr g (getElem_finRange_eq _)]
          exact (g ⟨k, by omega⟩).2⟩
      invFun := fun ⟨S, hlen, htr⟩ => fun r =>
        ⟨S[r.val]'(by omega), by
          have hget := congrArg (fun L : List PNode => L[r.val]?) htr
          simp only [truncForest, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : r.val < S.length),
            Option.map_some, List.getElem?_eq_getElem (by omega : r.val < S0.length),
            Option.some.injEq] at hget
          exact hget⟩
      left_inv := fun g => by
        funext r; apply Subtype.ext
        simp only [List.getElem_map]
        exact dep_subtype_val_congr g (getElem_finRange_val_eq r _)
      right_inv := fun ⟨S, hlen, htr⟩ => by
        apply Subtype.ext
        apply List.ext_getElem (by simp [hlen])
        intro k h1 h2; simp }
  rw [← Equiv.tsum_eq eS]
  apply tsum_congr; intro g
  rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => nuWeight_nonneg hq0 hq1 1 _)]
  congr 1
  dsimp [eS]
  set S : PlaneForest := (List.finRange i).map fun r => (g r).1
  have hSlen : S.length = i := by simp [S]
  have hnw : nuWeight qhat i S = nuWeight qhat S.length S := by rw [hSlen]
  rw [hnw, nuWeight_eq_prod_one hq0 S]
  refine Finset.prod_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ => by
      simp only [S, List.getElem_map]
      rw [dep_subtype_val_congr g (getElem_finRange_val_eq r _)])

private lemma subtype_heq {α : Type} {P Q : α → Prop} {a : { x // P x }} {b : { x // Q x }}
    (hPQ : ∀ x, P x ↔ Q x) (hval : a.1 = b.1) : HEq a b := by
  have hEq : P = Q := funext fun x => propext (hPQ x)
  subst hEq; exact heq_of_eq (Subtype.ext hval)

lemma pushforward_truncForest_tuple {qhat : ℝ} (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2)
    (M d h L : ℕ) (idx : Fin (h + 1) → ℕ) (hidx : ∀ j, idx j ≤ L)
    (G : ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) → ℝ)
    (hG_nn : ∀ S, 0 ≤ G S) :
    ENNReal.ofReal (∑ x : Fin ((h + 1) * (L * slotsTree M d)) → Fin (M + 1),
        prodWeight (fun _ => wTrunc qhat M) x *
          G (fun j => ⟨buildForestPad M d L (idx j) (hidx j)
              (fun k => x (finMulEquiv (h + 1) (L * slotsTree M d) (j, k))),
            buildForestPad_length _ _ _ _ _ _⟩)) =
      ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
        (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (S j).1)) *
          ENNReal.ofReal (G (fun j => ⟨truncForest M d (S j).1, by rw [truncForest_length]; exact (S j).2⟩)) := by
  have hw_nn := wTrunc_nonneg hq0 hq1 M
  set N1 := L * slotsTree M d
  let buildTup : (Fin ((h + 1) * N1) → Fin (M + 1)) →
      ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) :=
    fun x j => ⟨buildForestPad M d L (idx j) (hidx j) (fun k => x (finMulEquiv (h + 1) N1 (j, k))),
      buildForestPad_length _ _ _ _ _ _⟩
  let truncTup : ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) →
      ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) :=
    fun S j => ⟨truncForest M d (S j).1, by rw [truncForest_length]; exact (S j).2⟩
  let eFib : (Σ T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
      (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 }) ≃
      ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) :=
    { toFun := fun ⟨_, fS⟩ j => ⟨(fS j).1, (fS j).2.1⟩
      invFun := fun S => ⟨truncTup S, fun j => ⟨(S j).1, ⟨(S j).2, rfl⟩⟩⟩
      left_inv := fun ⟨T, fS⟩ => by
        have hT : truncTup (fun j => ⟨(fS j).1, (fS j).2.1⟩) = T := by
          funext j; apply Subtype.ext; exact (fS j).2.2
        refine Sigma.ext hT ?_
        refine Function.hfunext rfl fun j₁ j₂ hj => ?_
        cases hj
        exact subtype_heq (fun S => by dsimp only; rw [hT]) rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq eFib, tsum_sigma']
  have hfib : ∀ T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
      (∑' fS : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 },
        (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (eFib ⟨T, fS⟩ j).1)) *
          ENNReal.ofReal (G (fun j => ⟨truncForest M d (eFib ⟨T, fS⟩ j).1, by rw [truncForest_length]; exact (eFib ⟨T, fS⟩ j).2⟩))) =
      ENNReal.ofReal (∑ x : Fin ((h + 1) * N1) → Fin (M + 1),
        if buildTup x = T then prodWeight (fun _ => wTrunc qhat M) x * G T else 0) := by
    intro T
    have htr : ∀ fS : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 },
        (fun j => (⟨truncForest M d (eFib ⟨T, fS⟩ j).1, by rw [truncForest_length]; exact (eFib ⟨T, fS⟩ j).2⟩ :
          { S : PlaneForest // S.length = idx j })) = T := fun fS => by
      funext j; apply Subtype.ext; exact (fS j).2.2
    simp_rw [htr, ENNReal.tsum_mul_right]
    change (∑' fS : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 },
        ∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (fS j).1)) * ENNReal.ofReal (G T) = _
    rw [ennreal_tsum_pi_fin (fun (j : Fin (h + 1)) (S : { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 }) =>
        ENNReal.ofReal (nuWeight qhat (idx j) S.1))]
    have hpf : ∀ j : Fin (h + 1),
        (∑' S : { S : PlaneForest // S.length = idx j ∧ truncForest M d S = (T j).1 },
          ENNReal.ofReal (nuWeight qhat (idx j) S.1)) =
        ENNReal.ofReal (∑ y : Fin N1 → Fin (M + 1),
          if buildForestPad M d L (idx j) (hidx j) y = (T j).1
          then prodWeight (fun _ => wTrunc qhat M) y else 0) :=
      fun j => (pushforward_truncForestPad hq0 hq1 M d L (idx j) (hidx j) (T j).1 (T j).2).symm
    simp_rw [hpf]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
        Finset.sum_nonneg fun y _ => by split_ifs; exact prodWeight_nonneg (fun _ => hw_nn) y; exact le_refl 0),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ =>
          Finset.sum_nonneg fun y _ => by split_ifs; exact prodWeight_nonneg (fun _ => hw_nn) y; exact le_refl 0)]
    congr 1
    let eX : (Fin (h + 1) → (Fin N1 → Fin (M + 1))) ≃ (Fin ((h + 1) * N1) → Fin (M + 1)) :=
      { toFun := fun ys a => let q := (finMulEquiv (h + 1) N1).symm a; ys q.1 q.2
        invFun := fun x j k => x (finMulEquiv (h + 1) N1 (j, k))
        left_inv := fun ys => by funext j k; simp
        right_inv := fun x => by funext a; simp }
    rw [← Equiv.sum_comp eX, Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ys _
    have hpw : prodWeight (fun _ => wTrunc qhat M) (eX ys) =
        ∏ j : Fin (h + 1), prodWeight (fun _ => wTrunc qhat M) (ys j) := by
      unfold prodWeight
      rw [← Equiv.prod_comp (finMulEquiv (h + 1) N1), Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro j _
      apply Finset.prod_congr rfl; intro k _
      simp [eX]
    have hbt : buildTup (eX ys) = fun j => ⟨buildForestPad M d L (idx j) (hidx j) (ys j), buildForestPad_length _ _ _ _ _ _⟩ := by
      funext j; apply Subtype.ext; simp [buildTup, eX]
    rw [hbt, hpw]
    by_cases hall : ∀ j : Fin (h + 1), buildForestPad M d L (idx j) (hidx j) (ys j) = (T j).1
    · have heq : (fun j : Fin (h + 1) => (⟨buildForestPad M d L (idx j) (hidx j) (ys j), buildForestPad_length _ _ _ _ _ _⟩ :
          { S : PlaneForest // S.length = idx j })) = T := by
        funext j; apply Subtype.ext; exact hall j
      simp only [heq, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl; intro j _; simp only [hall j, ↓reduceIte]
    · push Not at hall
      rcases hall with ⟨j0, hj0⟩
      have hne : (fun j : Fin (h + 1) => (⟨buildForestPad M d L (idx j) (hidx j) (ys j), buildForestPad_length _ _ _ _ _ _⟩ :
          { S : PlaneForest // S.length = idx j })) ≠ T := fun heq =>
        hj0 (congrArg (fun f => (f j0).1) heq)
      simp only [hne, ↓reduceIte]
      have h0 : (∏ j : Fin (h + 1),
          if buildForestPad M d L (idx j) (hidx j) (ys j) = (T j).1
          then prodWeight (fun _ => wTrunc qhat M) (ys j) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j0) (by simp only [hj0, ↓reduceIte])
      rw [h0, zero_mul]
  simp_rw [hfib]
  have hofsum : ∀ T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
      ENNReal.ofReal (∑ x : Fin ((h + 1) * N1) → Fin (M + 1),
        if buildTup x = T then prodWeight (fun _ => wTrunc qhat M) x * G T else 0) =
      ∑ x : Fin ((h + 1) * N1) → Fin (M + 1),
        if buildTup x = T then ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)) else 0 := by
    intro T
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      split_ifs
      · exact mul_nonneg (prodWeight_nonneg (fun _ => hw_nn) x) (hG_nn T)
      · exact le_refl 0)]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : buildTup x = T
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
  simp_rw [hofsum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg (prodWeight_nonneg (fun _ => hw_nn) x) (hG_nn _)),
    ← tsum_fintype (L := SummationFilter.unconditional _)]
  have hswap : (∑' T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
      ∑ x : Fin ((h + 1) * N1) → Fin (M + 1),
        if buildTup x = T then ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)) else 0) =
      ∑' x : Fin ((h + 1) * N1) → Fin (M + 1),
        ∑' T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
          if buildTup x = T then ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)) else 0 := by
    have hsum_eq : ∀ T : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
        (∑ x : Fin ((h + 1) * N1) → Fin (M + 1),
          if buildTup x = T then ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)) else 0) =
        ∑' x : Fin ((h + 1) * N1) → Fin (M + 1),
          if buildTup x = T then ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)) else 0 :=
      fun _ => (tsum_fintype (L := SummationFilter.unconditional _) _).symm
    simp_rw [hsum_eq]; exact tsum_comm
  rw [hswap]
  apply tsum_congr; intro x
  exact (tsum_ite_eq' (buildTup x) (fun _ => ENNReal.ofReal (prodWeight (fun _ => wTrunc qhat M) x * G (buildTup x)))).symm

private lemma ennreal_prod_iSup_le {h : ℕ} (F : Fin h → ℕ → ENNReal) (hmono : ∀ r, Monotone (F r)) :
    (∏ r : Fin h, ⨆ K : ℕ, F r K) ≤ ⨆ K : ℕ, ∏ r : Fin h, F r K := by
  induction h with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact le_iSup (fun _ : ℕ => (1 : ENNReal)) 0
  | succ h ih =>
    rw [Fin.prod_univ_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (fun r => F r.succ) (fun r => hmono r.succ)) zero_le) ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun K₁ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun K₂ => ?_
    refine le_trans ?_ (le_iSup (fun K => ∏ r : Fin (h + 1), F r K) (max K₁ K₂))
    rw [Fin.prod_univ_succ]
    refine mul_le_mul' (hmono 0 (le_max_left K₁ K₂)) ?_
    exact Finset.prod_le_prod fun r _ => hmono r.succ (le_max_right K₁ K₂)

theorem lem_gw_harris {z θ qhat : ℝ} (hθ0 : 0 < θ) (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2)
    (hR : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp)
    (hL : ∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂)
    (h : ℕ) (idx : Fin (h + 1) → ℕ) :
    (∏ r : Fin h,
      ∑' p : { S : PlaneForest // S.length = idx ⟨r.val, by omega⟩ } ×
              { S : PlaneForest // S.length = idx ⟨r.val + 1, by omega⟩ },
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val, by omega⟩) p.1.1) *
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val + 1, by omega⟩) p.2.1) *
        ENNReal.ofReal (H_star z θ p.1.1 p.2.1)) ≤
    ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
      (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (S j).1)) *
      (∏ r : Fin h, ENNReal.ofReal (H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) := by
  set L := Finset.univ.sup idx
  have hidx : ∀ j : Fin (h + 1), idx j ≤ L := fun j => Finset.le_sup (Finset.mem_univ j)
  let LHS_K : Fin h → ℕ → ENNReal := fun r K =>
    ∑' p : { S : PlaneForest // S.length = idx ⟨r.val, by omega⟩ } ×
            { S : PlaneForest // S.length = idx ⟨r.val + 1, by omega⟩ },
      if p.1.1.size ≤ K ∧ p.2.1.size ≤ K then
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val, by omega⟩) p.1.1) *
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val + 1, by omega⟩) p.2.1) *
        ENNReal.ofReal (H_star z θ p.1.1 p.2.1)
      else 0
  have hmono_K : ∀ r : Fin h, Monotone (LHS_K r) := by
    intro r K₁ K₂ hK
    apply tsum_le_tsum; intro p; dsimp only
    split_ifs with h1 h2
    · exact le_refl _
    · exact absurd ⟨le_trans h1.1 hK, le_trans h1.2 hK⟩ h2
    · exact zero_le
    · exact le_refl _
  have hsup_eq : ∀ r : Fin h,
      (⨆ K : ℕ, LHS_K r K) =
      ∑' p : { S : PlaneForest // S.length = idx ⟨r.val, by omega⟩ } ×
              { S : PlaneForest // S.length = idx ⟨r.val + 1, by omega⟩ },
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val, by omega⟩) p.1.1) *
        ENNReal.ofReal (nuWeight qhat (idx ⟨r.val + 1, by omega⟩) p.2.1) *
        ENNReal.ofReal (H_star z θ p.1.1 p.2.1) := by
    intro r
    apply le_antisymm
    · refine iSup_le fun K => tsum_le_tsum fun p => ?_
      dsimp only; split_ifs; exact le_refl _; exact zero_le
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      set K := s.sup (fun p => max p.1.1.size p.2.1.size)
      refine le_trans ?_ (le_iSup (LHS_K r) K)
      refine le_trans ?_ (sum_le_tsum s)
      apply Finset.sum_le_sum; intro p hp
      have hleK : max p.1.1.size p.2.1.size ≤ K := Finset.le_sup (f := fun p => max p.1.1.size p.2.1.size) hp
      have h1 : p.1.1.size ≤ K := le_trans (le_max_left _ _) hleK
      have h2 : p.2.1.size ≤ K := le_trans (le_max_right _ _) hleK
      simp only [h1, h2, and_self, ↓reduceIte]
      exact le_refl _
  have hbound_K : ∀ K : ℕ,
      (∏ r : Fin h, LHS_K r K) ≤
      ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
        (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (S j).1)) *
        (∏ r : Fin h, ENNReal.ofReal (H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) := by
    intro K
    set N1 := L * slotsTree K K
    set Ntot := (h + 1) * N1
    let g : Fin h → (Fin Ntot → Fin (K + 1)) → ℝ := fun r x =>
      H_star z θ
        (buildForestPad K K L (idx ⟨r.val, by omega⟩) (hidx _)
          (fun k => x (finMulEquiv (h + 1) N1 (⟨r.val, by omega⟩, k))))
        (buildForestPad K K L (idx ⟨r.val + 1, by omega⟩) (hidx _)
          (fun k => x (finMulEquiv (h + 1) N1 (⟨r.val + 1, by omega⟩, k))))
    have hhar := harris_prod_fin (w := fun _ : Fin Ntot => wTrunc qhat K) g
      (fun _ => wTrunc_nonneg hq0 hq1 K) (fun _ => sum_wTrunc_eq_one qhat K)
      (fun _ _ => H_star_nonneg hθ0 _ _)
      (fun r x y hxy => H_star_mono hθ0 hR hL
        (buildForestPad_mono K K L _ _ _ _ (fun k => hxy _))
        (buildForestPad_mono K K L _ _ _ _ (fun k => hxy _)))
    have hharE := ENNReal.ofReal_le_ofReal hhar
    rw [ENNReal.ofReal_prod_of_nonneg (fun r _ =>
      Finset.sum_nonneg fun x _ => mul_nonneg (prodWeight_nonneg (fun _ => wTrunc_nonneg hq0 hq1 K) x)
        (H_star_nonneg hθ0 _ _))] at hharE
    have hLHS_le : ∀ r : Fin h,
        LHS_K r K ≤
        ENNReal.ofReal (∑ x : Fin Ntot → Fin (K + 1), prodWeight (fun _ => wTrunc qhat K) x * g r x) := by
      intro r
      have hpf := pushforward_truncForest_tuple hq0 hq1 K K h L idx hidx
        (fun S => H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)
        (fun _ => H_star_nonneg hθ0 _ _)
      rw [hpf]
      let j0 : Fin (h + 1) := ⟨r.val, by omega⟩
      let j1 : Fin (h + 1) := ⟨r.val + 1, by omega⟩
      have hj01 : j0 ≠ j1 := by intro heq; have := congrArg Fin.val heq; simp [j0, j1] at this
      let Rest := (j : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }) → { S : PlaneForest // S.length = idx j.1 }
      let eSplit : ({ S : PlaneForest // S.length = idx j0 } × { S : PlaneForest // S.length = idx j1 }) × Rest ≃
          ((j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j }) :=
        { toFun := fun ⟨⟨s0, s1⟩, rest⟩ j =>
            if h0 : j = j0 then h0 ▸ s0
            else if h1 : j = j1 then h1 ▸ s1
            else rest ⟨j, ⟨h0, h1⟩⟩
          invFun := fun S => ((S j0, S j1), fun j => S j.1)
          left_inv := fun ⟨⟨s0, s1⟩, rest⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp
              · simp [hj01.symm]
            · funext ⟨j, hj0, hj1⟩; simp [hj0, hj1]
          right_inv := fun S => by
            funext j
            by_cases h0 : j = j0
            · subst h0; simp
            · by_cases h1 : j = j1
              · subst h1; simp [h0]
              · simp [h0, h1] }
      rw [← Equiv.tsum_eq eSplit, tsum_prod']
      dsimp only
      have hmarg : ∀ p : { S : PlaneForest // S.length = idx j0 } × { S : PlaneForest // S.length = idx j1 },
          (∑' rest : Rest,
            (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (eSplit (p, rest) j).1)) *
              ENNReal.ofReal (H_star z θ (truncForest K K (eSplit (p, rest) j0).1) (truncForest K K (eSplit (p, rest) j1).1))) =
          ENNReal.ofReal (nuWeight qhat (idx j0) p.1.1) *
            ENNReal.ofReal (nuWeight qhat (idx j1) p.2.1) *
            ENNReal.ofReal (H_star z θ (truncForest K K p.1.1) (truncForest K K p.2.1)) := by
        intro p
        have hstep : ∀ rest : Rest,
            (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (eSplit (p, rest) j).1)) *
              ENNReal.ofReal (H_star z θ (truncForest K K (eSplit (p, rest) j0).1) (truncForest K K (eSplit (p, rest) j1).1)) =
            (ENNReal.ofReal (nuWeight qhat (idx j0) p.1.1) * ENNReal.ofReal (nuWeight qhat (idx j1) p.2.1) *
              ENNReal.ofReal (H_star z θ (truncForest K K p.1.1) (truncForest K K p.2.1))) *
            (∏ j : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }, ENNReal.ofReal (nuWeight qhat (idx j.1) (rest j).1)) := by
          intro rest
          have he0 : eSplit (p, rest) j0 = p.1 := by simp [eSplit]
          have he1 : eSplit (p, rest) j1 = p.2 := by simp [eSplit, hj01.symm]
          rw [he0, he1]
          have hprod_split : (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (eSplit (p, rest) j).1)) =
              ENNReal.ofReal (nuWeight qhat (idx j0) p.1.1) * ENNReal.ofReal (nuWeight qhat (idx j1) p.2.1) *
              ∏ j : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }, ENNReal.ofReal (nuWeight qhat (idx j.1) (rest j).1) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), he0]
            rw [← Finset.mul_prod_erase (Finset.univ.erase j0) _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩), he1, ← mul_assoc]
            congr 1
            refine Finset.prod_bij (fun j hj => (⟨j, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1⟩⟩ : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨j, h0, h1⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ j⟩⟩, rfl⟩)
              (fun j hj => by
                have h1 := (Finset.mem_erase.mp hj).1
                have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [eSplit, h0, h1])
          rw [hprod_split]; ring
        simp_rw [hstep, ENNReal.tsum_mul_left]
        have hrest_one : (∑' rest : Rest, ∏ j : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 },
            ENNReal.ofReal (nuWeight qhat (idx j.1) (rest j).1)) = 1 := by
          let eF := Fintype.equivFin { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }
          let eR : ((k : Fin (Fintype.card { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 })) →
              { S : PlaneForest // S.length = idx (eF.symm k).1 }) ≃ Rest :=
            { toFun := fun g j =>
                ⟨(g (eF j)).1, (g (eF j)).2.trans (congrArg (fun x => idx x.1) (eF.symm_apply_apply j))⟩
              invFun := fun rest k => rest (eF.symm k)
              left_inv := fun g => by funext k; apply Subtype.ext; dsimp only; rw [eF.apply_symm_apply]
              right_inv := fun rest => by funext j; apply Subtype.ext; dsimp only; rw [eF.symm_apply_apply] }
          rw [← Equiv.tsum_eq eR]
          have hfn : ∀ g : (k : Fin (Fintype.card { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 })) →
              { S : PlaneForest // S.length = idx (eF.symm k).1 },
              (∏ j : { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }, ENNReal.ofReal (nuWeight qhat (idx j.1) (eR g j).1)) =
              ∏ k : Fin (Fintype.card { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }),
                ENNReal.ofReal (nuWeight qhat (idx (eF.symm k).1) (g k).1) := by
            intro g
            rw [← Equiv.prod_comp eF.symm]
            apply Finset.prod_congr rfl; intro k _
            dsimp [eR]; rw [eF.apply_symm_apply]
          simp_rw [hfn]
          rw [ennreal_tsum_pi_fin (fun (k : Fin (Fintype.card { j : Fin (h + 1) // j ≠ j0 ∧ j ≠ j1 }))
              (S : { S : PlaneForest // S.length = idx (eF.symm k).1 }) =>
              ENNReal.ofReal (nuWeight qhat (idx (eF.symm k).1) S.1))]
          exact Finset.prod_eq_one fun k _ => tsum_nuWeight_eq_one hq0 hq1 _
        rw [hrest_one, mul_one]
      have hmarg' : ∀ p : { S : PlaneForest // S.length = idx j0 } × { S : PlaneForest // S.length = idx j1 },
          (∑' b : Rest,
            (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (eSplit (p, b) j).1)) *
              ENNReal.ofReal (H_star z θ (truncForest K K (eSplit (p, b) ⟨r.val, by omega⟩).1)
                (truncForest K K (eSplit (p, b) ⟨r.val + 1, by omega⟩).1))) =
          ENNReal.ofReal (nuWeight qhat (idx j0) p.1.1) *
            ENNReal.ofReal (nuWeight qhat (idx j1) p.2.1) *
            ENNReal.ofReal (H_star z θ (truncForest K K p.1.1) (truncForest K K p.2.1)) := hmarg
      simp_rw [hmarg']
      apply tsum_le_tsum; intro p; dsimp only
      split_ifs with hp
      · rw [truncForest_eq_self hp.1 hp.1, truncForest_eq_self hp.2 hp.2]
      · exact zero_le
    have hRHS_le : ENNReal.ofReal (∑ x : Fin Ntot → Fin (K + 1),
        prodWeight (fun _ => wTrunc qhat K) x * ∏ r : Fin h, g r x) ≤
        ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idx j },
          (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idx j) (S j).1)) *
          (∏ r : Fin h, ENNReal.ofReal (H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) := by
      have hpf := pushforward_truncForest_tuple hq0 hq1 K K h L idx hidx
        (fun S => ∏ r : Fin h, H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)
        (fun _ => Finset.prod_nonneg fun _ _ => H_star_nonneg hθ0 _ _)
      rw [hpf]
      apply tsum_le_tsum; intro S; dsimp only
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => H_star_nonneg hθ0 _ _)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact Finset.prod_le_prod fun r _ => ENNReal.ofReal_le_ofReal
        (H_star_mono hθ0 hR hL (isLeafAddStar_truncForest K K _) (isLeafAddStar_truncForest K K _))
    exact le_trans (Finset.prod_le_prod fun r _ => hLHS_le r) (le_trans hharE hRHS_le)
  calc
    ∏ r : Fin h, _ = ∏ r : Fin h, ⨆ K : ℕ, LHS_K r K := by
      apply Finset.prod_congr rfl; intro r _; exact (hsup_eq r).symm
    _ ≤ ⨆ K : ℕ, ∏ r : Fin h, LHS_K r K := ennreal_prod_iSup_le LHS_K hmono_K
    _ ≤ _ := iSup_le hbound_K


noncomputable def L_enn (t0 : ℝ) (i : ℕ) (T : PlaneForest) : ENNReal :=
  ∑' S : { S : PlaneForest // S.length = i }, ENNReal.ofReal t0 ^ S.1.size * (f T S.1 : ENNReal)

noncomputable def M_enn (t0 v : ℝ) (T : PlaneForest) : ENNReal :=
  ∑' i : ℕ, ENNReal.ofReal v ^ i * L_enn t0 i T

noncomputable def Gamma_enn (z t0 qhat : ℝ) (i j : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.sqrt qhat)⁻¹ ^ (i + j) *
    ∑' p : PlaneForest × PlaneForest,
      ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
        L_enn t0 i p.1.mirror * L_enn t0 j p.2

noncomputable def Z_enn (z t0 v : ℝ) : ENNReal :=
  ∑' p : PlaneForest × PlaneForest,
    ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
      M_enn t0 v p.1.mirror * M_enn t0 v p.2

lemma PlaneForest.length_mirror (S : PlaneForest) : S.mirror.length = S.length :=
  PlaneForest.numRoots_mirror S

lemma L_enn_mirror_eq (t0 : ℝ) (i : ℕ) (T : PlaneForest) :
    L_enn t0 i T.mirror =
      ∑' S : { S : PlaneForest // S.length = i }, ENNReal.ofReal t0 ^ S.1.size * (f S.1 T : ENNReal) := by
  unfold L_enn
  let e : { S : PlaneForest // S.length = i } ≃ { S : PlaneForest // S.length = i } :=
    { toFun := fun ⟨S, hS⟩ => ⟨S.mirror, by rw [PlaneForest.length_mirror]; exact hS⟩
      invFun := fun ⟨S, hS⟩ => ⟨S.mirror, by rw [PlaneForest.length_mirror]; exact hS⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (PlaneForest.mirror_mirror S)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (PlaneForest.mirror_mirror S) }
  rw [← Equiv.tsum_eq e]
  apply tsum_congr; rintro ⟨S, hS⟩
  dsimp [e]; rw [PlaneForest.size_mirror, ← f_mirror_swap S T]

theorem lem_matrix {z θ t0 qhat : ℝ} (hz0 : 0 < z) (hθ0 : 0 < θ)
    (ht0_eq : t0 = z * θ) (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2)
    (hq_eq : qhat * (1 - qhat) = z * θ ^ 2)
    (hH_fin : ∀ S₁ S₂, H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤) (i j : ℕ) :
    Gamma_enn z t0 qhat i j =
      ENNReal.ofReal (Real.sqrt qhat) ^ (i + j) *
        ∑' p : { S : PlaneForest // S.length = i } × { S : PlaneForest // S.length = j },
          ENNReal.ofReal (nuWeight qhat i p.1.1) * ENNReal.ofReal (nuWeight qhat j p.2.1) *
            ENNReal.ofReal (H_star z θ p.1.1 p.2.1) := by
  have hsq : Real.sqrt qhat ^ 2 = qhat := Real.sq_sqrt (le_of_lt hq0)
  have hsq_pos : 0 < Real.sqrt qhat := Real.sqrt_pos.mpr hq0
  have hterm : ∀ p : { S : PlaneForest // S.length = i } × { S : PlaneForest // S.length = j },
      ENNReal.ofReal (nuWeight qhat i p.1.1) * ENNReal.ofReal (nuWeight qhat j p.2.1) *
        ENNReal.ofReal (H_star z θ p.1.1 p.2.1) =
      ENNReal.ofReal (qhat ^ (i + j))⁻¹ *
        (ENNReal.ofReal t0 ^ p.1.1.size * ENNReal.ofReal t0 ^ p.2.1.size *
          H_enn (ENNReal.ofReal z) p.1.1 p.2.1) := by
    rintro ⟨⟨S₁, _⟩, ⟨S₂, _⟩⟩
    have hH : ENNReal.ofReal (H_star z θ S₁ S₂) =
        ENNReal.ofReal (θ ^ S₁.size * θ ^ S₂.size)⁻¹ * H_enn (ENNReal.ofReal z) S₁ S₂ := by
      unfold H_star H
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
          ENNReal.ofReal_toReal (hH_fin S₁ S₂)]
    rw [hH]
    have hnu : ENNReal.ofReal (nuWeight qhat i S₁) * ENNReal.ofReal (nuWeight qhat j S₂) *
        ENNReal.ofReal (θ ^ S₁.size * θ ^ S₂.size)⁻¹ =
        ENNReal.ofReal (qhat ^ (i + j))⁻¹ * (ENNReal.ofReal t0 ^ S₁.size * ENNReal.ofReal t0 ^ S₂.size) := by
      rw [← ENNReal.ofReal_mul (nuWeight_nonneg hq0 hq1 i S₁),
          ← ENNReal.ofReal_mul (mul_nonneg (nuWeight_nonneg hq0 hq1 i S₁) (nuWeight_nonneg hq0 hq1 j S₂)),
          ← ENNReal.ofReal_pow (by rw [ht0_eq]; positivity),
          ← ENNReal.ofReal_pow (by rw [ht0_eq]; positivity),
          ← ENNReal.ofReal_mul (pow_nonneg (by rw [ht0_eq]; positivity) _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (le_of_lt hq0) _))]
      congr 1
      unfold nuWeight
      rw [hq_eq, ht0_eq, pow_add]
      have hθ1 : θ ^ S₁.size ≠ 0 := pow_ne_zero _ (ne_of_gt hθ0)
      have hθ2 : θ ^ S₂.size ≠ 0 := pow_ne_zero _ (ne_of_gt hθ0)
      have hqi : qhat ^ i ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
      have hqj : qhat ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      have hpow1 : (θ ^ 2) ^ S₁.size = θ ^ S₁.size * θ ^ S₁.size := by rw [← pow_mul, mul_comm 2, pow_mul, sq]
      have hpow2 : (θ ^ 2) ^ S₂.size = θ ^ S₂.size * θ ^ S₂.size := by rw [← pow_mul, mul_comm 2, pow_mul, sq]
      rw [hpow1, hpow2]
      field_simp [hθ1, hθ2, hqi, hqj]
    rw [← mul_assoc, hnu, mul_assoc]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [← mul_assoc]
  have hpre : ENNReal.ofReal (Real.sqrt qhat) ^ (i + j) * ENNReal.ofReal (qhat ^ (i + j))⁻¹ =
      ENNReal.ofReal (Real.sqrt qhat)⁻¹ ^ (i + j) := by
    rw [← ENNReal.ofReal_pow (le_of_lt hsq_pos),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt hsq_pos)),
        ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hsq_pos) _)]
    congr 1
    have hne : Real.sqrt qhat ^ (i + j) ≠ 0 := pow_ne_zero _ (ne_of_gt hsq_pos)
    have hqpow : qhat ^ (i + j) = Real.sqrt qhat ^ (i + j) * Real.sqrt qhat ^ (i + j) := by
      conv_lhs => rw [← hsq]
      rw [sq, mul_pow]
    rw [hqpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, inv_pow]
  rw [hpre]
  unfold Gamma_enn
  congr 1
  have hexp : ∀ p : { S : PlaneForest // S.length = i } × { S : PlaneForest // S.length = j },
      ENNReal.ofReal t0 ^ p.1.1.size * ENNReal.ofReal t0 ^ p.2.1.size *
        H_enn (ENNReal.ofReal z) p.1.1 p.2.1 =
      ∑' q : PlaneForest × PlaneForest,
        ENNReal.ofReal z ^ (q.1.size + q.2.size) * (f q.1 q.2 : ENNReal) *
          (ENNReal.ofReal t0 ^ p.1.1.size * (f p.1.1 q.1 : ENNReal)) *
          (ENNReal.ofReal t0 ^ p.2.1.size * (f q.2 p.2.1 : ENNReal)) := by
    intro p
    rw [H_enn_eq_double_tsum, tsum_prod', ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro T
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro U; ring
  simp_rw [hexp]
  rw [tsum_comm]
  apply tsum_congr; rintro ⟨T, U⟩
  rw [tsum_prod', L_enn_mirror_eq t0 i T]
  unfold L_enn
  have hinner : ∀ S₁ : { S : PlaneForest // S.length = i },
      (∑' S₂ : { S : PlaneForest // S.length = j },
        ENNReal.ofReal z ^ (T.size + U.size) * (f T U : ENNReal) *
          (ENNReal.ofReal t0 ^ S₁.1.size * (f S₁.1 T : ENNReal)) *
          (ENNReal.ofReal t0 ^ S₂.1.size * (f U S₂.1 : ENNReal))) =
      ENNReal.ofReal z ^ (T.size + U.size) * (f T U : ENNReal) *
        (ENNReal.ofReal t0 ^ S₁.1.size * (f S₁.1 T : ENNReal)) *
        (∑' S₂ : { S : PlaneForest // S.length = j }, ENNReal.ofReal t0 ^ S₂.1.size * (f U S₂.1 : ENNReal)) :=
    fun S₁ => ENNReal.tsum_mul_left
  simp_rw [hinner, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

lemma Gamma_enn_symm {z θ t0 qhat : ℝ} (hz0 : 0 < z) (hθ0 : 0 < θ)
    (ht0_eq : t0 = z * θ) (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2)
    (hq_eq : qhat * (1 - qhat) = z * θ ^ 2)
    (hH_fin : ∀ S₁ S₂, H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤) (i j : ℕ) :
    Gamma_enn z t0 qhat i j = Gamma_enn z t0 qhat j i := by
  rw [lem_matrix hz0 hθ0 ht0_eq hq0 hq1 hq_eq hH_fin i j,
      lem_matrix hz0 hθ0 ht0_eq hq0 hq1 hq_eq hH_fin j i, add_comm i j]
  congr 1
  let e : ({ S : PlaneForest // S.length = i } × { S : PlaneForest // S.length = j }) ≃
      ({ S : PlaneForest // S.length = j } × { S : PlaneForest // S.length = i }) :=
    { toFun := fun ⟨⟨S₁, h1⟩, ⟨S₂, h2⟩⟩ =>
        (⟨S₂.mirror, by rw [PlaneForest.length_mirror]; exact h2⟩,
         ⟨S₁.mirror, by rw [PlaneForest.length_mirror]; exact h1⟩)
      invFun := fun ⟨⟨S₂, h2⟩, ⟨S₁, h1⟩⟩ =>
        (⟨S₁.mirror, by rw [PlaneForest.length_mirror]; exact h1⟩,
         ⟨S₂.mirror, by rw [PlaneForest.length_mirror]; exact h2⟩)
      left_inv := fun ⟨⟨S₁, _⟩, ⟨S₂, _⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext <;> exact PlaneForest.mirror_mirror _
      right_inv := fun ⟨⟨S₂, _⟩, ⟨S₁, _⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext <;> exact PlaneForest.mirror_mirror _ }
  rw [← Equiv.tsum_eq e]
  apply tsum_congr; rintro ⟨⟨S₁, _⟩, ⟨S₂, _⟩⟩
  dsimp [e]
  rw [nuWeight_mirror, nuWeight_mirror, ← H_star_mirror_symm, mul_comm (ENNReal.ofReal (nuWeight qhat j S₂))]

private lemma sigma_triple_ext {k : ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {s₁ : { s : Fin (k + 1) → Fin (n₁ + 1) // (∑ r : Fin (k + 1), (s r).val) = n₁ }}
    {s₂ : { s : Fin (k + 1) → Fin (n₂ + 1) // (∑ r : Fin (k + 1), (s r).val) = n₂ }}
    {F₁ : (r : Fin (k + 1)) → ForestOfSize (s₁.1 r).val}
    {F₂ : (r : Fin (k + 1)) → ForestOfSize (s₂.1 r).val}
    (hs : ∀ r, (s₁.1 r).val = (s₂.1 r).val)
    (hF : ∀ r, (F₁ r).1 = (F₂ r).1) :
    (⟨n₁, ⟨s₁, F₁⟩⟩ : Σ n : ℕ, Σ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
      (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val) = ⟨n₂, ⟨s₂, F₂⟩⟩ := by
  subst hn
  have hs_eq : s₁ = s₂ := Subtype.ext (funext fun r => Fin.ext (hs r))
  subst hs_eq
  have hF_eq : F₁ = F₂ := funext fun r => Subtype.ext (hF r)
  subst hF_eq; rfl

lemma staircase_tsum_le {z z₁ : ℝ} (hz : 0 < z) (hzz₁ : z < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) (k : ℕ) :
    (∑' Fs : Fin (k + 1) → PlaneForest,
      (∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩) (Fs ⟨r.val + 1, by omega⟩) : ENNReal)) *
        ENNReal.ofReal z ^ (∑ r : Fin (k + 1), (Fs r).size)) ≤
      ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ (k + 1) * ∑' n : ℕ, (avCount n : ℝ) * z₁ ^ n) := by
  let e : (Σ n : ℕ, Σ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
      (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val) ≃ (Fin (k + 1) → PlaneForest) :=
    { toFun := fun ⟨_, ⟨_, Fs⟩⟩ r => (Fs r).1
      invFun := fun Fs =>
        let n := ∑ r : Fin (k + 1), (Fs r).size
        ⟨n, ⟨⟨fun r => ⟨(Fs r).size, Nat.lt_succ_of_le (Finset.single_le_sum (f := fun r => (Fs r).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))⟩, rfl⟩,
          fun r => ⟨Fs r, rfl⟩⟩⟩
      left_inv := fun ⟨n, ⟨⟨s, hs⟩, Fs⟩⟩ => by
        have hn : (∑ r : Fin (k + 1), (Fs r).1.size) = n := by
          have hpt : ∀ r, (Fs r).1.size = (s r).val := fun r => (Fs r).2
          simpa [hpt] using hs
        exact sigma_triple_ext hn (fun r => (Fs r).2) (fun _ => rfl)
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq e, tsum_sigma', ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  cases N with
  | zero => simp
  | succ N =>
    have hfin := staircase_weight_finite_le hz hzz₁ hsum k N
    have hcast : (∑ n ∈ Finset.range (N + 1),
        ∑' p : Σ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
          (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
          (∏ r : Fin k, (f (p.2 ⟨r.val, by omega⟩).1 (p.2 ⟨r.val + 1, by omega⟩).1 : ENNReal)) *
            ENNReal.ofReal z ^ (∑ r : Fin (k + 1), (p.2 r).1.size)) =
        ENNReal.ofReal (∑ n ∈ Finset.range (N + 1),
          ∑ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
            ∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
              (∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℝ)) * z ^ n) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
      apply Finset.sum_congr rfl; intro n _
      rw [tsum_sigma', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
      apply Finset.sum_congr rfl; intro sizes _
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply Finset.sum_congr rfl; intro Fs _
      have hsum_sz : (∑ r : Fin (k + 1), (Fs r).1.size) = n := by
        have hpt : ∀ r, (Fs r).1.size = (sizes.1 r).val := fun r => (Fs r).2
        simpa [hpt] using sizes.2
      rw [hsum_sz, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
          ENNReal.ofReal_pow (le_of_lt hz),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal hfin

noncomputable def matPowENN {n : ℕ} (A : Fin n → Fin n → ENNReal) : ℕ → Fin n → Fin n → ENNReal
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑ r : Fin n, A i r * matPowENN A k r j

lemma matPowENN_eq_sum_paths {n : ℕ} (A : Fin n → Fin n → ENNReal) :
    ∀ (h : ℕ) (i₀ iₕ : Fin n), 1 ≤ h →
      matPowENN A h i₀ iₕ =
        ∑ p : Fin (h - 1) → Fin n,
          ∏ r : Fin h,
            A (if hr0 : r.val = 0 then i₀ else p ⟨r.val - 1, by omega⟩)
              (if hr1 : r.val + 1 = h then iₕ else p ⟨r.val, by omega⟩)
  | 0, _, _, h => by omega
  | 1, i₀, iₕ, _ => by
    simp only [Fin.prod_univ_one, Fin.val_zero, ↓reduceDIte, zero_add, matPowENN]
    simp [Finset.sum_ite_eq']
  | h + 2, i₀, iₕ, _ => by
    have ih := matPowENN_eq_sum_paths A (h + 1)
    rw [matPowENN]
    simp_rw [ih _ iₕ (by omega : 1 ≤ h + 1), Finset.mul_sum]
    let e : (Fin n × (Fin h → Fin n)) ≃ (Fin (h + 1) → Fin n) :=
      { toFun := fun ⟨x, p⟩ => Fin.cons x p
        invFun := fun q => (q 0, fun j => q j.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun q => by funext j; refine Fin.cases rfl (fun _ => rfl) j }
    rw [← Fintype.sum_prod_type']
    change _ = ∑ p : Fin (h + 1) → Fin n,
      ∏ r : Fin (h + 2),
        A (if hr0 : r.val = 0 then i₀ else p ⟨r.val - 1, by omega⟩)
          (if hr1 : r.val + 1 = h + 2 then iₕ else p ⟨r.val, by omega⟩)
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; rintro ⟨x, p⟩ _
    dsimp [e]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, show ¬ (0 + 1 = h + 2) by omega]
    congr 1
    apply Finset.prod_congr rfl; intro r _
    simp only [Fin.val_succ]
    refine congrArg₂ A ?_ ?_
    · by_cases hr : r.val = 0
      · simp only [hr, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
        exact (Fin.cons_zero (α := fun _ => Fin n) x p).symm
      · have hne : r.val + 1 ≠ 0 := Nat.succ_ne_zero r.val
        simp only [hr, hne, ↓reduceDIte, ↓reduceIte]
        have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin (h + 1)) = (⟨r.val - 1, by omega⟩ : Fin h).succ := by ext; simp; omega
        rw [hidx, Fin.cons_succ]
    · by_cases hr1 : r.val + 1 = h + 1
      · simp only [hr1, ↓reduceDIte]
      · have hr1' : r.val + 1 + 1 ≠ h + 2 := by omega
        simp only [hr1, hr1', ↓reduceDIte]
        have hidx : (⟨r.val + 1, by omega⟩ : Fin (h + 1)) = (⟨r.val, by omega⟩ : Fin h).succ := by ext; simp
        rw [hidx, Fin.cons_succ]

private lemma prop_Zfinite_hGpow {z z₁ θ t0 qhat : ℝ}
    (hz0 : 0 < z) (hzz₁ : z < z₁) (hθ0 : 0 < θ) (ht0_eq : t0 = z * θ)
    (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (hq_eq : qhat * (1 - qhat) = z * θ ^ 2)
    (hR : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp)
    (hL : ∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂)
    (hH_fin : ∀ S₁ S₂, H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n))
    (b h : ℕ) (hh : 1 ≤ h) :
    matPowENN (fun i j : Fin (b + 1) => Gamma_enn z t0 qhat i.val j.val) h 0 0 ≤
      ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ (3 * h + 1) * ∑' n : ℕ, (avCount n : ℝ) * z₁ ^ n) := by
  rw [matPowENN_eq_sum_paths _ h 0 0 hh]
  let idxOf : (Fin (h - 1) → Fin (b + 1)) → (Fin (h + 1) → ℕ) := fun p j =>
    if h0 : j.val = 0 then 0
    else if hh' : j.val = h then 0
    else (p ⟨j.val - 1, by omega⟩).val
  have hpath_le : ∀ p : Fin (h - 1) → Fin (b + 1),
      (∏ r : Fin h,
        Gamma_enn z t0 qhat
          (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val
          (if hr1 : r.val + 1 = h then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val) ≤
      ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idxOf p j },
        (∏ j : Fin (h + 1), ENNReal.ofReal z ^ (S j).1.size) *
        (∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1) := by
    intro p
    have hidx_eq : ∀ r : Fin h,
        (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val = idxOf p ⟨r.val, by omega⟩ ∧
        (if hr1 : r.val + 1 = h then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val = idxOf p ⟨r.val + 1, by omega⟩ := by
      intro r
      constructor
      · dsimp [idxOf]; split_ifs <;> first | rfl | omega
      · dsimp [idxOf]; split_ifs <;> rfl
    have hmat : (∏ r : Fin h,
          Gamma_enn z t0 qhat
            (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val
            (if hr1 : r.val + 1 = h then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val) =
        (∏ j : Fin (h + 1), ENNReal.ofReal qhat ^ idxOf p j) *
        (∏ r : Fin h,
          ∑' q : { S : PlaneForest // S.length = idxOf p ⟨r.val, by omega⟩ } ×
                  { S : PlaneForest // S.length = idxOf p ⟨r.val + 1, by omega⟩ },
            ENNReal.ofReal (nuWeight qhat (idxOf p ⟨r.val, by omega⟩) q.1.1) *
            ENNReal.ofReal (nuWeight qhat (idxOf p ⟨r.val + 1, by omega⟩) q.2.1) *
            ENNReal.ofReal (H_star z θ q.1.1 q.2.1)) := by
      have hrew : ∀ r : Fin h,
          Gamma_enn z t0 qhat
            (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val
            (if hr1 : r.val + 1 = h then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val =
          ENNReal.ofReal (Real.sqrt qhat) ^ (idxOf p ⟨r.val, by omega⟩ + idxOf p ⟨r.val + 1, by omega⟩) *
            ∑' q : { S : PlaneForest // S.length = idxOf p ⟨r.val, by omega⟩ } ×
                    { S : PlaneForest // S.length = idxOf p ⟨r.val + 1, by omega⟩ },
              ENNReal.ofReal (nuWeight qhat (idxOf p ⟨r.val, by omega⟩) q.1.1) *
              ENNReal.ofReal (nuWeight qhat (idxOf p ⟨r.val + 1, by omega⟩) q.2.1) *
              ENNReal.ofReal (H_star z θ q.1.1 q.2.1) := fun r => by
        rw [(hidx_eq r).1, (hidx_eq r).2]
        exact lem_matrix hz0 hθ0 ht0_eq hq0 hq1 hq_eq hH_fin _ _
      simp_rw [hrew, Finset.prod_mul_distrib]
      congr 1
      have hsum_idx : (∑ r : Fin h, (idxOf p ⟨r.val, by omega⟩ + idxOf p ⟨r.val + 1, by omega⟩)) =
          2 * ∑ j : Fin (h + 1), idxOf p j := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ r : Fin h, idxOf p ⟨r.val, by omega⟩ = ∑ j : Fin (h + 1), idxOf p j := by
          rw [Fin.sum_univ_castSucc]
          have hlast : idxOf p (Fin.last h) = 0 := by simp [idxOf, Fin.last]
          rw [hlast, add_zero]; rfl
        have h2 : ∑ r : Fin h, idxOf p ⟨r.val + 1, by omega⟩ = ∑ j : Fin (h + 1), idxOf p j := by
          rw [Fin.sum_univ_succ]
          have h0 : idxOf p 0 = 0 := by simp [idxOf]
          rw [h0, zero_add]; rfl
        rw [h1, h2]; ring
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_idx, pow_mul,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg qhat), Real.sq_sqrt (le_of_lt hq0)]
    rw [hmat]
    refine le_trans (mul_le_mul_of_nonneg_left (lem_gw_harris hθ0 hq0 hq1 hR hL h (idxOf p)) zero_le) ?_
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum; intro S; dsimp only
    have hS0 : (S 0).1 = [] := List.eq_nil_of_length_eq_zero (by simpa [idxOf] using (S 0).2)
    have hSh : (S (Fin.last h)).1 = [] := List.eq_nil_of_length_eq_zero (by simpa [idxOf, Fin.last] using (S (Fin.last h)).2)
    have hH_rew : (∏ r : Fin h, ENNReal.ofReal (H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) =
        ENNReal.ofReal ((∏ j : Fin (h + 1), (θ ^ 2) ^ (S j).1.size)⁻¹) *
          ∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1 := by
      have hpt : ∀ r : Fin h,
          ENNReal.ofReal (H_star z θ (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1) =
          ENNReal.ofReal ((θ ^ (S ⟨r.val, by omega⟩).1.size * θ ^ (S ⟨r.val + 1, by omega⟩).1.size)⁻¹) *
            H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1 := fun r => by
        unfold H_star H
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
            ENNReal.ofReal_toReal (hH_fin _ _)]
      simp_rw [hpt, Finset.prod_mul_distrib]
      congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => inv_nonneg.mpr (by positivity))]
      congr 1
      rw [Finset.prod_inv_distrib]
      congr 1
      rw [Finset.prod_mul_distrib]
      have h1 : ∏ r : Fin h, θ ^ (S ⟨r.val, by omega⟩).1.size = ∏ j : Fin (h + 1), θ ^ (S j).1.size := by
        rw [Fin.prod_univ_castSucc, hSh, PlaneForest.size_nil, pow_zero, mul_one]
        apply Finset.prod_congr rfl; intro r _; rfl
      have h2 : ∏ r : Fin h, θ ^ (S ⟨r.val + 1, by omega⟩).1.size = ∏ j : Fin (h + 1), θ ^ (S j).1.size := by
        rw [Fin.prod_univ_succ, hS0, PlaneForest.size_nil, pow_zero, one_mul]
        apply Finset.prod_congr rfl; intro r _; rfl
      rw [h1, h2, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm 2, pow_mul, sq]
    rw [hH_rew, ← mul_assoc, ← mul_assoc]
    have hcoeff_eq : (∏ j : Fin (h + 1), ENNReal.ofReal qhat ^ idxOf p j) *
        (∏ j : Fin (h + 1), ENNReal.ofReal (nuWeight qhat (idxOf p j) (S j).1)) *
        ENNReal.ofReal ((∏ j : Fin (h + 1), (θ ^ 2) ^ (S j).1.size)⁻¹) =
        ∏ j : Fin (h + 1), ENNReal.ofReal z ^ (S j).1.size := by
      simp_rw [← ENNReal.ofReal_pow (le_of_lt hq0), ← ENNReal.ofReal_pow (le_of_lt hz0)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (le_of_lt hq0) _),
          ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => nuWeight_nonneg hq0 hq1 _ _),
          ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (le_of_lt hz0) _),
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => pow_nonneg (le_of_lt hq0) _),
          ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (le_of_lt hq0) _)
            (Finset.prod_nonneg fun _ _ => nuWeight_nonneg hq0 hq1 _ _))]
      congr 1
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      unfold nuWeight; rw [hq_eq, mul_pow]
      have hqj : qhat ^ idxOf p j ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
      have hθj : (θ ^ 2) ^ (S j).1.size ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ne_of_gt hθ0))
      field_simp [hqj, hθj]
    rw [hcoeff_eq]
  refine le_trans (Finset.sum_le_sum fun p _ => hpath_le p) ?_
  let Dom := Σ p : Fin (h - 1) → Fin (b + 1),
    Σ S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idxOf p j },
      (r : Fin h) → PlaneForest × PlaneForest
  let φ : Dom → (Fin (3 * h + 1) → PlaneForest) := fun ⟨_, S, TU⟩ a =>
    if h0 : a.val % 3 = 0 then (S ⟨a.val / 3, by omega⟩).1
    else if h1 : a.val % 3 = 1 then (TU ⟨a.val / 3, by omega⟩).1
    else (TU ⟨a.val / 3, by omega⟩).2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p₁, S₁, TU₁⟩ ⟨p₂, S₂, TU₂⟩ heq
    have hS_val : ∀ j : Fin (h + 1), (S₁ j).1 = (S₂ j).1 := fun j => by
      have := congrFun heq ⟨3 * j.val, by omega⟩
      simp only [φ, Nat.mul_mod_right, ↓reduceDIte] at this
      have hdiv : (⟨3 * j.val / 3, by omega⟩ : Fin (h + 1)) = j := by ext; simp
      rwa [hdiv] at this
    have hp : p₁ = p₂ := by
      funext r
      apply Fin.ext
      have h1 := (S₁ ⟨r.val + 1, by omega⟩).2
      have h2 := (S₂ ⟨r.val + 1, by omega⟩).2
      rw [hS_val ⟨r.val + 1, by omega⟩] at h1
      have h3 := h1.symm.trans h2
      simp only [idxOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        show ¬ (r.val + 1 = h) by omega, Nat.add_sub_cancel] at h3
      exact h3
    subst hp
    have hS : S₁ = S₂ := by funext j; exact Subtype.ext (hS_val j)
    subst hS
    have hTU : TU₁ = TU₂ := by
      funext r
      apply Prod.ext
      · have := congrFun heq ⟨3 * r.val + 1, by omega⟩
        simp only [φ, show (3 * r.val + 1) % 3 = 1 by omega,
          ↓reduceDIte, show (3 * r.val + 1) / 3 = r.val by omega] at this
        exact this
      · have := congrFun heq ⟨3 * r.val + 2, by omega⟩
        simp only [φ, show ¬ ((3 * r.val + 2) % 3 = 0) by omega, show ¬ ((3 * r.val + 2) % 3 = 1) by omega,
          ↓reduceDIte, show (3 * r.val + 2) / 3 = r.val by omega] at this
        exact this
    subst hTU; rfl
  have hLHS_dom : (∑ p : Fin (h - 1) → Fin (b + 1),
      ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idxOf p j },
        (∏ j : Fin (h + 1), ENNReal.ofReal z ^ (S j).1.size) *
        (∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) =
      ∑' d : Dom,
        (∏ r : Fin (3 * h), (f (φ d ⟨r.val, by omega⟩) (φ d ⟨r.val + 1, by omega⟩) : ENNReal)) *
          ENNReal.ofReal z ^ (∑ r : Fin (3 * h + 1), (φ d r).size) := by
    have hsum_p : (∑ p : Fin (h - 1) → Fin (b + 1),
        ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idxOf p j },
          (∏ j : Fin (h + 1), ENNReal.ofReal z ^ (S j).1.size) *
          (∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1)) =
        ∑' p : Fin (h - 1) → Fin (b + 1),
          ∑' S : (j : Fin (h + 1)) → { S : PlaneForest // S.length = idxOf p j },
            (∏ j : Fin (h + 1), ENNReal.ofReal z ^ (S j).1.size) *
            (∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1) :=
      (tsum_eq_sum (s := Finset.univ) (fun x hx => absurd (Finset.mem_univ x) hx)).symm
    rw [hsum_p]
    symm
    rw [tsum_sigma']
    symm
    apply tsum_congr; intro p
    rw [tsum_sigma']
    apply tsum_congr; intro S
    have hH_prod : (∏ r : Fin h, H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1) =
        ∑' TU : (r : Fin h) → PlaneForest × PlaneForest,
          ∏ r : Fin h,
            ENNReal.ofReal z ^ ((TU r).1.size + (TU r).2.size) *
              (f (S ⟨r.val, by omega⟩).1 (TU r).1 : ENNReal) *
              (f (TU r).1 (TU r).2 : ENNReal) *
              (f (TU r).2 (S ⟨r.val + 1, by omega⟩).1 : ENNReal) := by
      have h1 : ∀ r : Fin h,
          H_enn (ENNReal.ofReal z) (S ⟨r.val, by omega⟩).1 (S ⟨r.val + 1, by omega⟩).1 =
          ∑' q : PlaneForest × PlaneForest,
            ENNReal.ofReal z ^ (q.1.size + q.2.size) *
              (f (S ⟨r.val, by omega⟩).1 q.1 : ENNReal) *
              (f q.1 q.2 : ENNReal) *
              (f q.2 (S ⟨r.val + 1, by omega⟩).1 : ENNReal) := fun r => by
        rw [H_enn_eq_double_tsum, tsum_prod']
      simp_rw [h1]
      rw [← ennreal_tsum_pi_fin (fun (r : Fin h) (q : PlaneForest × PlaneForest) =>
          ENNReal.ofReal z ^ (q.1.size + q.2.size) *
            (f (S ⟨r.val, by omega⟩).1 q.1 : ENNReal) *
            (f q.1 q.2 : ENNReal) *
            (f q.2 (S ⟨r.val + 1, by omega⟩).1 : ENNReal))]
    rw [hH_prod, ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro TU
    have hsz_sum : (∑ r : Fin (3 * h + 1), (φ ⟨p, S, TU⟩ r).size) =
        (∑ j : Fin (h + 1), (S j).1.size) + ∑ r : Fin h, ((TU r).1.size + (TU r).2.size) := by
      let eIdx : Fin (h + 1) ⊕ (Fin h × Fin 2) ≃ Fin (3 * h + 1) :=
        { toFun := Sum.elim (fun j => ⟨3 * j.val, by omega⟩) (fun ⟨r, c⟩ => ⟨3 * r.val + c.val + 1, by omega⟩)
          invFun := fun a =>
            if h0 : a.val % 3 = 0 then Sum.inl ⟨a.val / 3, by omega⟩
            else if h1 : a.val % 3 = 1 then Sum.inr (⟨a.val / 3, by omega⟩, ⟨0, by omega⟩)
            else Sum.inr (⟨a.val / 3, by omega⟩, ⟨1, by omega⟩)
          left_inv := by
            rintro (j | ⟨r, c⟩)
            · simp [Nat.mul_mod_right]
            · fin_cases c
              · simp [show (3 * r.val + 0 + 1) % 3 = 1 by omega, show (3 * r.val + 0 + 1) / 3 = r.val by omega]
              · simp [show (3 * r.val + 1 + 1) % 3 = 2 by omega, show (3 * r.val + 1 + 1) / 3 = r.val by omega]
          right_inv := fun a => by
            dsimp only; split_ifs with h0 h1 <;> (apply Fin.ext; simp only [Sum.elim_inl, Sum.elim_inr]; omega) }
      rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        simp only [eIdx, Equiv.coe_fn_mk, Sum.elim_inl, φ, Nat.mul_mod_right, ↓reduceDIte]
        congr 1
        exact dep_subtype_val_congr S (Fin.ext (by simp))
      · apply Finset.sum_congr rfl; intro r _
        rw [Fin.sum_univ_two]
        simp [eIdx, φ, show (3 * r.val + 0 + 1) % 3 = 1 by omega,
          show (3 * r.val + 0 + 1) / 3 = r.val by omega,
          show (3 * r.val + 1 + 1) % 3 = 2 by omega,
          show (3 * r.val + 1 + 1) / 3 = r.val by omega]
    have hf_prod : (∏ r : Fin (3 * h), (f (φ ⟨p, S, TU⟩ ⟨r.val, by omega⟩) (φ ⟨p, S, TU⟩ ⟨r.val + 1, by omega⟩) : ENNReal)) =
        ∏ r : Fin h,
          (f (S ⟨r.val, by omega⟩).1 (TU r).1 : ENNReal) *
          (f (TU r).1 (TU r).2 : ENNReal) *
          (f (TU r).2 (S ⟨r.val + 1, by omega⟩).1 : ENNReal) := by
      let e3 : Fin h × Fin 3 ≃ Fin (3 * h) := (finMulEquiv h 3).trans (finCongr (Nat.mul_comm h 3))
      rw [← Equiv.prod_comp e3, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro r _
      rw [Fin.prod_univ_three]
      simp only [e3, Equiv.trans_apply, finMulEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, φ,
        show (r.val * 3) % 3 = 0 by omega,
        show (r.val * 3 + 1) % 3 = 1 by omega,
        show (r.val * 3 + 2) % 3 = 2 by omega,
        show (r.val * 3 + 2 + 1) % 3 = 0 by omega,
        ↓reduceDIte, mul_assoc]
      have hdiv0 : (⟨r.val * 3 / 3, by omega⟩ : Fin (h + 1)) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hdiv3 : (⟨(r.val * 3 + 2 + 1) / 3, by omega⟩ : Fin (h + 1)) = ⟨r.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [dep_subtype_val_congr S hdiv0, dep_subtype_val_congr S hdiv3]
      have h10 : ¬ (1 = 0) := by decide
      have h20 : ¬ (2 = 0) := by decide
      have h21 : ¬ (2 = 1) := by decide
      simp only [h10, h20, h21, ↓reduceDIte,
        show (r.val * 3 + 1) / 3 = r.val by omega, show (r.val * 3 + 2) / 3 = r.val by omega]
    rw [hsz_sum, hf_prod, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [Finset.prod_mul_distrib]
    ring
  rw [hLHS_dom]
  exact le_trans (tsum_comp_le_tsum_of_injective hφ_inj (fun Fs : Fin (3 * h + 1) → PlaneForest =>
      (∏ r : Fin (3 * h), (f (Fs ⟨r.val, by omega⟩) (Fs ⟨r.val + 1, by omega⟩) : ENNReal)) *
        ENNReal.ofReal z ^ (∑ r : Fin (3 * h + 1), (Fs r).size)))
    (staircase_tsum_le hz0 hzz₁ hsum (3 * h))

private lemma prop_Zfinite_hblock {z z₁ θ t0 qhat v : ℝ}
    (hz0 : 0 < z) (hzz₁ : z < z₁) (hθ0 : 0 < θ) (ht0_eq : t0 = z * θ)
    (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (hq_eq : qhat * (1 - qhat) = z * θ ^ 2)
    (hv0 : 0 < v) (hvq : v ^ 2 * qhat < 1)
    (hH_fin : ∀ S₁ S₂, H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤)
    (κ₁ : ℝ) (hκ₁_pos : 0 < κ₁)
    (hG_pos : ∀ i j : ℕ, 0 < Gamma_enn z t0 qhat i j)
    (hG_ne_top : ∀ i j : ℕ, Gamma_enn z t0 qhat i j ≠ ⊤)
    (hGpow : ∀ (b h : ℕ), 1 ≤ h →
      matPowENN (fun i j : Fin (b + 1) => Gamma_enn z t0 qhat i.val j.val) h 0 0 ≤
        ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ (3 * h + 1) * κ₁))
    (b : ℕ) :
    (∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b + 1),
      ENNReal.ofReal v ^ (i + j) *
        ∑' p : PlaneForest × PlaneForest,
          ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
            L_enn t0 i p.1.mirror * L_enn t0 j p.2) ≤
    ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ 3 / (1 - v ^ 2 * qhat)) := by
  have hz₁ : 0 < z₁ := lt_trans hz0 hzz₁
  have h1mzz : 0 < 1 - z / z₁ := sub_pos.mpr ((div_lt_one hz₁).mpr hzz₁)
  let A : Fin (b + 1) → Fin (b + 1) → ℝ := fun i j => (Gamma_enn z t0 qhat i.val j.val).toReal
  have hA_pos : ∀ i j, 0 < A i j := fun i j => ENNReal.toReal_pos (ne_of_gt (hG_pos i.val j.val)) (hG_ne_top i.val j.val)
  have hA_sym : ∀ i j, A i j = A j i := fun i j => by
    dsimp [A]; rw [Gamma_enn_symm hz0 hθ0 ht0_eq hq0 hq1 hq_eq hH_fin]
  have hA_pow_eq : ∀ (h : ℕ) (i j : Fin (b + 1)),
      ENNReal.ofReal (matPow A h i j) =
        matPowENN (fun u v : Fin (b + 1) => Gamma_enn z t0 qhat u.val v.val) h i j := by
    intro h
    induction h with
    | zero =>
      intro i j; simp only [matPow, matPowENN]; split_ifs <;> simp
    | succ h ih =>
      intro i j
      simp only [matPow, matPowENN]
      rw [ENNReal.ofReal_sum_of_nonneg (fun r _ =>
        mul_nonneg (le_of_lt (hA_pos i r)) (matPow_nonneg (fun u v => le_of_lt (hA_pos u v)) h r j))]
      apply Finset.sum_congr rfl; intro r _
      rw [ENNReal.ofReal_mul (le_of_lt (hA_pos i r)), ENNReal.ofReal_toReal (hG_ne_top i.val r.val), ih r j]
  have hA_pow_le : ∀ h : ℕ, 1 ≤ h →
      matPow A h 0 0 ≤ ((1 - z / z₁)⁻¹ * κ₁) * ((1 - z / z₁)⁻¹ ^ 3) ^ h := by
    intro h hh
    have h1 := hGpow b h hh
    rw [← hA_pow_eq h 0 0] at h1
    have hnn : 0 ≤ (1 - z / z₁)⁻¹ ^ (3 * h + 1) * κ₁ :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt h1mzz)) _) (le_of_lt hκ₁_pos)
    have h2 := (ENNReal.ofReal_le_ofReal_iff hnn).mp h1
    have halg : (1 - z / z₁)⁻¹ ^ (3 * h + 1) * κ₁ = ((1 - z / z₁)⁻¹ * κ₁) * ((1 - z / z₁)⁻¹ ^ 3) ^ h := by
      rw [pow_succ, pow_mul]; ring
    rwa [← halg]
  let x : Fin (b + 1) → ℝ := fun i => (v * Real.sqrt qhat) ^ i.val
  have hquad := symm_pos_quad_le A hA_pos hA_sym
    (mul_pos (inv_pos.mpr h1mzz) hκ₁_pos) (pow_pos (inv_pos.mpr h1mzz) 3) hA_pow_le x
  have hnorm_le : ∑ i : Fin (b + 1), x i ^ 2 ≤ 1 / (1 - v ^ 2 * qhat) := by
    have hpt : ∀ i : Fin (b + 1), x i ^ 2 = (v ^ 2 * qhat) ^ i.val := fun i => by
      dsimp [x]; rw [← pow_mul, mul_comm i.val 2, pow_mul, mul_pow, Real.sq_sqrt (le_of_lt hq0)]
    simp_rw [hpt]
    have hgeom : (1 - v ^ 2 * qhat) * ∑ i : Fin (b + 1), (v ^ 2 * qhat) ^ i.val = 1 - (v ^ 2 * qhat) ^ (b + 1) := by
      clear hquad hpt x A hA_pos hA_sym hA_pow_eq hA_pow_le
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        have hcs : ∀ i : Fin (b + 1), (i.castSucc : Fin (b + 2)).val = i.val := fun _ => rfl
        simp_rw [hcs]
        rw [ih]; simp [pow_succ]; ring
    rw [le_div_iff₀ (sub_pos.mpr hvq), mul_comm, hgeom]
    have hpow_nn : 0 ≤ (v ^ 2 * qhat) ^ (b + 1) := pow_nonneg (mul_nonneg (sq_nonneg v) (le_of_lt hq0)) _
    linarith only [hpow_nn]
  have hquad_le : (∑ i : Fin (b + 1), ∑ j : Fin (b + 1), x i * x j * A i j) ≤
      (1 - z / z₁)⁻¹ ^ 3 / (1 - v ^ 2 * qhat) := by
    have hrew : ∑ i : Fin (b + 1), x i * matMulVec A x i =
        ∑ i : Fin (b + 1), ∑ j : Fin (b + 1), x i * x j * A i j := by
      apply Finset.sum_congr rfl; intro i _
      unfold matMulVec; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [← hrew]
    calc
      ∑ i : Fin (b + 1), x i * matMulVec A x i
        ≤ (1 - z / z₁)⁻¹ ^ 3 * ∑ i : Fin (b + 1), x i ^ 2 := hquad
      _ ≤ (1 - z / z₁)⁻¹ ^ 3 * (1 / (1 - v ^ 2 * qhat)) :=
          mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg (inv_nonneg.mpr (le_of_lt h1mzz)) 3)
      _ = (1 - z / z₁)⁻¹ ^ 3 / (1 - v ^ 2 * qhat) := by ring
  have hquad_enn : (∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b + 1),
      ENNReal.ofReal v ^ (i + j) *
        ∑' p : PlaneForest × PlaneForest,
          ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
            L_enn t0 i p.1.mirror * L_enn t0 j p.2) =
      ENNReal.ofReal (∑ i : Fin (b + 1), ∑ j : Fin (b + 1), x i * x j * A i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)
        (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)) (le_of_lt (hA_pos i j)))]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)
        (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)) (le_of_lt (hA_pos i j)))]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)
          (pow_nonneg (mul_nonneg (le_of_lt hv0) (Real.sqrt_nonneg qhat)) _)),
        ENNReal.ofReal_toReal (hG_ne_top i.val j.val)]
    unfold Gamma_enn
    rw [← mul_assoc]
    congr 1
    rw [← pow_add, mul_pow, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hv0) _),
        ENNReal.ofReal_pow (le_of_lt hv0), mul_assoc,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg qhat)),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg qhat) _),
        ← mul_pow, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hq0)), one_pow,
        ENNReal.ofReal_one, mul_one]
  rw [hquad_enn]
  exact ENNReal.ofReal_le_ofReal hquad_le

private lemma Z_enn_eq_double_tsum (z t0 v : ℝ) :
    Z_enn z t0 v =
      ∑' i : ℕ, ∑' j : ℕ,
        ENNReal.ofReal v ^ (i + j) *
          ∑' p : PlaneForest × PlaneForest,
            ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
              L_enn t0 i p.1.mirror * L_enn t0 j p.2 := by
  unfold Z_enn M_enn
  have hexp : ∀ p : PlaneForest × PlaneForest,
      ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
        (∑' i : ℕ, ENNReal.ofReal v ^ i * L_enn t0 i p.1.mirror) *
        (∑' j : ℕ, ENNReal.ofReal v ^ j * L_enn t0 j p.2) =
      ∑' i : ℕ, ∑' j : ℕ,
        ENNReal.ofReal v ^ (i + j) *
          (ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
            L_enn t0 i p.1.mirror * L_enn t0 j p.2) := by
    intro p
    rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro i
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro j
    rw [pow_add]; ring
  simp_rw [hexp]
  rw [tsum_comm]
  apply tsum_congr; intro i
  rw [tsum_comm]
  apply tsum_congr; intro j
  rw [ENNReal.tsum_mul_left]

private lemma prop_Zfinite_G_pos {z θ t0 qhat : ℝ}
    (hz0 : 0 < z) (hθ0 : 0 < θ) (ht0_eq : t0 = z * θ) (hq0 : 0 < qhat) (i j : ℕ) :
    0 < Gamma_enn z t0 qhat i j := by
  unfold Gamma_enn
  have hL_pos : ∀ m : ℕ, 0 < L_enn t0 m [] := fun m => by
    unfold L_enn
    have hterm := le_tsum (fun S : { S : PlaneForest // S.length = m } =>
      ENNReal.ofReal t0 ^ S.1.size * (f [] S.1 : ENNReal))
      ⟨List.replicate m (PNode.node []), List.length_replicate⟩
    refine lt_of_lt_of_le ?_ hterm
    have hf1 : 1 ≤ f [] (List.replicate m (PNode.node [])) := f_pos _ _
    have ht0_pos : 0 < t0 := by rw [ht0_eq]; exact mul_pos hz0 hθ0
    have h1 : 0 < ENNReal.ofReal t0 ^ PlaneForest.size (List.replicate m (PNode.node [])) :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr ht0_pos)))
    have h2 : (0 : ENNReal) < (f [] (List.replicate m (PNode.node [])) : ENNReal) := by
      exact_mod_cast (show 0 < f [] (List.replicate m (PNode.node [])) by omega)
    exact ENNReal.mul_pos (ne_of_gt h1) (ne_of_gt h2)
  have hsum_pos : 0 < ∑' p : PlaneForest × PlaneForest,
      ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
        L_enn t0 i p.1.mirror * L_enn t0 j p.2 := by
    have hterm := le_tsum (fun p : PlaneForest × PlaneForest =>
      ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
        L_enn t0 i p.1.mirror * L_enn t0 j p.2) ([], [])
    refine lt_of_lt_of_le ?_ hterm
    simp only [PlaneForest.size_nil, add_zero, pow_zero, one_mul, PlaneForest.mirror]
    have hf1 : (0 : ENNReal) < (f [] [] : ENNReal) := by
      exact_mod_cast (show 0 < f [] [] by have := f_pos [] []; omega)
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.mul_pos (ne_of_gt hf1) (ne_of_gt (hL_pos i)))) (ne_of_gt (hL_pos j))
  have hpre_pos : 0 < ENNReal.ofReal (Real.sqrt qhat)⁻¹ ^ (i + j) :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hq0)))))
  exact ENNReal.mul_pos (ne_of_gt hpre_pos) (ne_of_gt hsum_pos)

private lemma prop_Zfinite_G_ne_top {z z₁ t0 qhat κ₁ : ℝ}
    (hG_pos : ∀ i j : ℕ, 0 < Gamma_enn z t0 qhat i j)
    (hGpow : ∀ (b h : ℕ), 1 ≤ h →
      matPowENN (fun i j : Fin (b + 1) => Gamma_enn z t0 qhat i.val j.val) h 0 0 ≤
        ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ (3 * h + 1) * κ₁))
    (i j : ℕ) : Gamma_enn z t0 qhat i j ≠ ⊤ := by
  intro htop
  set b := max i j
  have h3 := hGpow b 3 (by omega)
  rw [matPowENN_eq_sum_paths _ 3 0 0 (by omega)] at h3
  let p : Fin 2 → Fin (b + 1) := fun r => if r.val = 0 then ⟨i, by omega⟩ else ⟨j, by omega⟩
  have hle := Finset.single_le_sum (f := fun p : Fin 2 → Fin (b + 1) =>
    ∏ r : Fin 3,
      Gamma_enn z t0 qhat
        (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val
        (if hr1 : r.val + 1 = 3 then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val)
    (fun _ _ => zero_le) (Finset.mem_univ p)
  have hprod_eval : (∏ r : Fin 3,
      Gamma_enn z t0 qhat
        (if hr0 : r.val = 0 then (0 : Fin (b + 1)) else p ⟨r.val - 1, by omega⟩).val
        (if hr1 : r.val + 1 = 3 then (0 : Fin (b + 1)) else p ⟨r.val, by omega⟩).val) =
      Gamma_enn z t0 qhat 0 i * Gamma_enn z t0 qhat i j * Gamma_enn z t0 qhat j 0 := by
    rw [Fin.prod_univ_three]
    have h10 : ¬ (1 = 0) := by decide
    have h20 : ¬ (2 = 0) := by decide
    have h03 : ¬ (0 + 1 = 3) := by decide
    have h13 : ¬ (1 + 1 = 3) := by decide
    have h23 : 2 + 1 = 3 := by decide
    simp only [p, Fin.val_zero, Fin.val_one, Fin.val_two, h10, h20, h03, h13, h23,
      ↓reduceDIte, ↓reduceIte, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide, mul_assoc]
  rw [hprod_eval, htop, ENNReal.mul_top (ne_of_gt (hG_pos 0 i)),
      ENNReal.top_mul (ne_of_gt (hG_pos j 0))] at hle
  exact ENNReal.ofReal_ne_top (top_unique (le_trans hle h3))

theorem prop_Zfinite {z z₁ θ t0 qhat v : ℝ}
    (hz0 : 0 < z) (hzz₁ : z < z₁) (hθ0 : 0 < θ) (ht0_eq : t0 = z * θ)
    (hq0 : 0 < qhat) (hq1 : qhat < 1 / 2) (hq_eq : qhat * (1 - qhat) = z * θ ^ 2)
    (hv0 : 0 < v) (hvq : v ^ 2 * qhat < 1)
    (hR : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp)
    (hL : ∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂)
    (hH_fin : ∀ S₁ S₂, H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    Z_enn z t0 v ≤ ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ 3 / (1 - v ^ 2 * qhat)) := by
  let κ₁ : ℝ := ∑' n : ℕ, (avCount n : ℝ) * z₁ ^ n
  have hκ₁_pos : 0 < κ₁ := by
    have h0 : (avCount 0 : ℝ) * z₁ ^ 0 ≤ κ₁ :=
      hsum.le_tsum 0 (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt (lt_trans hz0 hzz₁)) _))
    have hav0 : 0 < avCount 0 := Nat.lt_of_lt_of_le Nat.zero_lt_one (avCount_pos 0)
    have h0pos : (0 : ℝ) < (avCount 0 : ℝ) * z₁ ^ 0 := by rw [pow_zero, mul_one]; exact_mod_cast hav0
    exact lt_of_lt_of_le h0pos h0
  have hGpow : ∀ (b h : ℕ), 1 ≤ h →
      matPowENN (fun i j : Fin (b + 1) => Gamma_enn z t0 qhat i.val j.val) h 0 0 ≤
        ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ (3 * h + 1) * κ₁) :=
    fun b h hh => prop_Zfinite_hGpow hz0 hzz₁ hθ0 ht0_eq hq0 hq1 hq_eq hR hL hH_fin hsum b h hh
  have hG_pos : ∀ i j : ℕ, 0 < Gamma_enn z t0 qhat i j :=
    prop_Zfinite_G_pos hz0 hθ0 ht0_eq hq0
  have hG_ne_top : ∀ i j : ℕ, Gamma_enn z t0 qhat i j ≠ ⊤ :=
    prop_Zfinite_G_ne_top hG_pos hGpow
  have hblock := prop_Zfinite_hblock hz0 hzz₁ hθ0 ht0_eq hq0 hq1 hq_eq hv0 hvq hH_fin κ₁ hκ₁_pos hG_pos hG_ne_top hGpow
  let term : ℕ → ℕ → ENNReal := fun i j =>
    ENNReal.ofReal v ^ (i + j) *
      ∑' p : PlaneForest × PlaneForest,
        ENNReal.ofReal z ^ (p.1.size + p.2.size) * (f p.1 p.2 : ENNReal) *
          L_enn t0 i p.1.mirror * L_enn t0 j p.2
  have hprod : (∑' q : ℕ × ℕ, term q.1 q.2) = Z_enn z t0 v := by
    rw [tsum_prod', Z_enn_eq_double_tsum]
  rw [← hprod, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  set b := s.sup (fun q : ℕ × ℕ => max q.1 q.2)
  have hsub : s ⊆ Finset.range (b + 1) ×ˢ Finset.range (b + 1) := by
    intro q hq
    have hle : max q.1 q.2 ≤ b := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  calc
    ∑ q ∈ s, term q.1 q.2
      ≤ ∑ q ∈ Finset.range (b + 1) ×ˢ Finset.range (b + 1), term q.1 q.2 :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b + 1), term i j :=
        Finset.sum_product (Finset.range (b + 1)) (Finset.range (b + 1)) (fun q => term q.1 q.2)
    _ ≤ ENNReal.ofReal ((1 - z / z₁)⁻¹ ^ 3 / (1 - v ^ 2 * qhat)) := hblock b

end Av1324C30aLB

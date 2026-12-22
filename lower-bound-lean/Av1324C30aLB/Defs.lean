module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Av1324C30aLB


def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    ¬ (σ i < σ k ∧ σ k < σ j ∧ σ j < σ l)

instance instDecidableAvoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  @Fintype.decidableForallFintype _ _ (fun _ =>
    @Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableForallFintype _ _ (fun _ =>
        @Fintype.decidableForallFintype _ _ (fun _ =>
          inferInstance) _) _) _) _

def TargetStatement : Prop :=
  ∀ r : ℝ, 0 < r → r < (10753 : ℝ) / 1000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      r ^ n ≤ (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ)

def avCount (n : ℕ) : ℕ :=
  Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ }


def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

lemma revPerm_avoids1324 (n : ℕ) : Avoids1324 (revPerm n) := by
  intro i j k l hij hjk hkl ⟨h1, _, _⟩
  simp only [revPerm, Equiv.coe_fn_mk, Fin.lt_def] at h1
  have : i.val < k.val := lt_trans hij hjk
  omega

lemma avCount_pos (n : ℕ) : 1 ≤ avCount n := by
  unfold avCount
  have : Nonempty { σ : Equiv.Perm (Fin n) // Avoids1324 σ } := ⟨⟨revPerm n, revPerm_avoids1324 n⟩⟩
  exact Fintype.card_pos

def skewSum {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) where
  toFun i :=
    if h : i.val < a then
      ⟨b + (σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; omega⟩
    else
      ⟨(τ ⟨i.val - a, by omega⟩).val, by have := (τ ⟨i.val - a, by omega⟩).isLt; omega⟩
  invFun j :=
    if h : j.val < b then
      ⟨a + (τ.symm ⟨j.val, h⟩).val, by have := (τ.symm ⟨j.val, h⟩).isLt; omega⟩
    else
      ⟨(σ.symm ⟨j.val - b, by omega⟩).val, by have := (σ.symm ⟨j.val - b, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < a
    · have hlt := (σ ⟨i.val, h⟩).isLt
      have hnb : ¬ (b + (σ ⟨i.val, h⟩).val < b) := by omega
      have hsub : b + (σ ⟨i.val, h⟩).val - b = (σ ⟨i.val, h⟩).val := by omega
      have heq : (⟨b + (σ ⟨i.val, h⟩).val - b, by omega⟩ : Fin a) = σ ⟨i.val, h⟩ := by
        ext; exact hsub
      simp only [h, hnb, ↓reduceDIte, heq, Equiv.symm_apply_apply]
    · have hlt := (τ ⟨i.val - a, by omega⟩).isLt
      have heq : (⟨(τ ⟨i.val - a, by omega⟩).val, hlt⟩ : Fin b) = τ ⟨i.val - a, by omega⟩ := rfl
      simp only [h, ↓reduceDIte, hlt, heq, Equiv.symm_apply_apply]
      omega
  right_inv j := by
    ext
    by_cases h : j.val < b
    · have hlt := (τ.symm ⟨j.val, h⟩).isLt
      have hna : ¬ (a + (τ.symm ⟨j.val, h⟩).val < a) := by omega
      have hsub : a + (τ.symm ⟨j.val, h⟩).val - a = (τ.symm ⟨j.val, h⟩).val := by omega
      have heq : (⟨a + (τ.symm ⟨j.val, h⟩).val - a, by omega⟩ : Fin b) = τ.symm ⟨j.val, h⟩ := by
        ext; exact hsub
      simp only [h, ↓reduceDIte, hna, heq, Equiv.apply_symm_apply]
    · have hlt := (σ.symm ⟨j.val - b, by omega⟩).isLt
      have heq : (⟨(σ.symm ⟨j.val - b, by omega⟩).val, hlt⟩ : Fin a) = σ.symm ⟨j.val - b, by omega⟩ := rfl
      simp only [h, ↓reduceDIte, hlt, heq, Equiv.apply_symm_apply]
      omega

lemma skewSum_avoids1324 {a b : ℕ} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin b)}
    (hσ : Avoids1324 σ) (hτ : Avoids1324 τ) : Avoids1324 (skewSum σ τ) := by
  intro i j k l hij hjk hkl ⟨h1, h2, h3⟩
  have hlt1 : (skewSum σ τ i).val < (skewSum σ τ k).val := h1
  have hlt2 : (skewSum σ τ k).val < (skewSum σ τ j).val := h2
  have hlt3 : (skewSum σ τ j).val < (skewSum σ τ l).val := h3
  by_cases hi : i.val < a
  · by_cases hl : l.val < a
    · have hj : j.val < a := lt_trans hjk (lt_trans hkl hl)
      have hk : k.val < a := lt_trans hkl hl
      simp only [skewSum, Equiv.coe_fn_mk, hi, hj, hk, hl, ↓reduceDIte] at hlt1 hlt2 hlt3
      exact hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ ⟨l.val, hl⟩ hij hjk hkl ⟨by omega, by omega, by omega⟩
    · simp only [skewSum, Equiv.coe_fn_mk, hi, hl, ↓reduceDIte] at hlt1 hlt2 hlt3
      have := (τ ⟨l.val - a, by omega⟩).isLt
      omega
  · have hj : ¬ j.val < a := by omega
    have hk : ¬ k.val < a := by omega
    have hl : ¬ l.val < a := by omega
    simp only [skewSum, Equiv.coe_fn_mk, hi, hj, hk, hl, ↓reduceDIte] at hlt1 hlt2 hlt3
    exact hτ ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩ ⟨k.val - a, by omega⟩ ⟨l.val - a, by omega⟩
      (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
      ⟨hlt1, hlt2, hlt3⟩

lemma skewSum_injective {a b : ℕ} :
    Function.Injective (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => skewSum p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have hσ : σ₁ = σ₂ := by
    ext i
    have hi := congrArg (fun f => (f ⟨i.val, by omega⟩).val) h
    have hi_eta : (⟨i.val, i.isLt⟩ : Fin a) = i := rfl
    simp only [skewSum, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte, hi_eta] at hi
    omega
  have hτ : τ₁ = τ₂ := by
    ext j
    have hj := congrArg (fun f => (f ⟨a + j.val, by omega⟩).val) h
    have hna : ¬ (a + j.val < a) := by omega
    simp only [skewSum, Equiv.coe_fn_mk, hna, ↓reduceDIte] at hj
    have heq : (⟨a + j.val - a, by omega⟩ : Fin b) = j := by ext; simp
    simpa [heq] using hj
  exact Prod.ext hσ hτ

lemma avCount_mul_le (a b : ℕ) : avCount a * avCount b ≤ avCount (a + b) := by
  unfold avCount
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun p => ⟨skewSum p.1.1 p.2.1, skewSum_avoids1324 p.1.2 p.2.2⟩) ?_
  rintro ⟨⟨σ₁, _⟩, ⟨τ₁, _⟩⟩ ⟨⟨σ₂, _⟩, ⟨τ₂, _⟩⟩ h
  have hEq : (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => skewSum p.1 p.2) (σ₁, τ₁) =
      (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => skewSum p.1 p.2) (σ₂, τ₂) :=
    congrArg Subtype.val h
  have hp := skewSum_injective hEq
  cases hp
  rfl

lemma avCount_pow_le (n₀ q : ℕ) : (avCount n₀) ^ q ≤ avCount (q * n₀) := by
  induction q with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact avCount_pos 0
  | succ q ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right _ ih) (avCount_mul_le (q * n₀) n₀)

lemma avCount_pow_mul_le (n₀ q rem : ℕ) : (avCount n₀) ^ q ≤ avCount (q * n₀ + rem) := by
  calc
    (avCount n₀) ^ q = (avCount n₀) ^ q * 1 := (Nat.mul_one _).symm
    _ ≤ avCount (q * n₀) * avCount rem := Nat.mul_le_mul (avCount_pow_le n₀ q) (avCount_pos rem)
    _ ≤ avCount (q * n₀ + rem) := avCount_mul_le (q * n₀) rem

lemma bernoulli_ge {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
    nlinarith

theorem targetStatement_of_not_summable
    (hns : ∀ z₁ : ℝ, (1000 : ℝ) / 10753 < z₁ → ¬ Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) :
    TargetStatement := by
  intro r hr hlt
  set C : ℝ := (10753 : ℝ) / 1000
  set r₁ : ℝ := (r + C) / 2
  have h2r₁ : 2 * r₁ = r + C := by dsimp only [r₁]; ring
  have hr_lt_r₁ : r < r₁ := by linarith
  have hr₁_lt_C : r₁ < C := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  set z : ℝ := (1000 : ℝ) / 10753
  have hCz : C * z = 1 := by norm_num [C, z]
  have hz_lt_inv : z < 1 / r₁ := by
    rw [lt_div_iff₀ hr₁_pos]
    have : r₁ * z < C * z := by nlinarith
    linarith
  set z₁ : ℝ := (z + 1 / r₁) / 2
  have hz_lt_z₁ : z < z₁ := by
    have hdiff : z₁ - z = (1 / r₁ - z) / 2 := by dsimp only [z₁]; ring
    exact sub_pos.mp (hdiff.symm ▸ div_pos (sub_pos.mpr hz_lt_inv) (by norm_num))
  have hz₁_lt_inv : z₁ < 1 / r₁ := by
    have hdiff : 1 / r₁ - z₁ = (1 / r₁ - z) / 2 := by dsimp only [z₁]; ring
    exact sub_pos.mp (hdiff.symm ▸ div_pos (sub_pos.mpr hz_lt_inv) (by norm_num))
  have hz₁_pos : 0 < z₁ := by
    have : 0 < z := by norm_num [z]
    linarith
  have hr₁z₁_lt : r₁ * z₁ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hz₁_lt_inv hr₁_pos
    rwa [mul_one_div_cancel (ne_of_gt hr₁_pos)] at h1
  have hex : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ r₁ ^ n₀ ≤ (avCount n₀ : ℝ) := by
    by_contra hno
    push Not at hno
    have hle : ∀ n : ℕ, (avCount n : ℝ) * z₁ ^ n ≤ (r₁ * z₁) ^ n := by
      intro n
      cases n with
      | zero =>
        simp only [pow_zero, mul_one]
        have hcard : avCount 0 = 1 := by
          unfold avCount
          have hsub : Subsingleton { σ : Equiv.Perm (Fin 0) // Avoids1324 σ } :=
            ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
          let _ : Unique { σ : Equiv.Perm (Fin 0) // Avoids1324 σ } :=
            uniqueOfSubsingleton ⟨revPerm 0, revPerm_avoids1324 0⟩
          exact Fintype.card_unique
        rw [hcard]; norm_num
      | succ k =>
        rw [mul_pow]
        have hlt_k : (avCount (k + 1) : ℝ) < r₁ ^ (k + 1) := hno (k + 1) (Nat.succ_pos k)
        exact mul_le_mul_of_nonneg_right (le_of_lt hlt_k) (pow_nonneg (le_of_lt hz₁_pos) _)
    have hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle
        (summable_geometric_of_lt_one (by positivity) hr₁z₁_lt)
    exact hns z₁ hz_lt_z₁ hsum
  rcases hex with ⟨n₀, hn₀_pos, hn₀_ge⟩
  set eps : ℝ := r₁ / r - 1
  have heps_pos : 0 < eps := by
    have : 1 < r₁ / r := (one_lt_div hr).mpr hr_lt_r₁
    dsimp only [eps]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (r₁ ^ n₀ / eps)
  refine ⟨max N0 n₀, fun n hn => ?_⟩
  have hN0_le : N0 ≤ n := le_trans (le_max_left _ _) hn
  set q : ℕ := n / n₀
  set rem : ℕ := n % n₀
  have hdiv : q * n₀ + rem = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n n₀
  have hrem_lt : rem < n₀ := Nat.mod_lt n hn₀_pos
  have hstep1 : (r₁ ^ n₀) ^ q ≤ (avCount n : ℝ) := by
    have hnat : (avCount n₀) ^ q ≤ avCount n := by
      rw [← hdiv]
      exact avCount_pow_mul_le n₀ q rem
    calc
      (r₁ ^ n₀) ^ q ≤ ((avCount n₀ : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) hn₀_ge q
      _ = (((avCount n₀) ^ q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (avCount n : ℝ) := by exact_mod_cast hnat
  have hr₁_ge_one : 1 ≤ r₁ := by
    have hC5 : (5 : ℝ) < C := by norm_num [C]
    linarith
  have hrem_pow : r₁ ^ rem ≤ r₁ ^ n₀ := pow_le_pow_right₀ hr₁_ge_one (le_of_lt hrem_lt)
  have hbern : r₁ ^ n₀ ≤ (r₁ / r) ^ n := by
    have h1 : 1 + (n : ℝ) * eps ≤ (1 + eps) ^ n := bernoulli_ge (le_of_lt heps_pos) n
    have h2 : 1 + eps = r₁ / r := by dsimp only [eps]; ring
    rw [h2] at h1
    have h3 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN0_le
    have h4 : r₁ ^ n₀ < (N0 : ℝ) * eps := (div_lt_iff₀ heps_pos).mp hN0
    nlinarith
  have hpow_n : r ^ n * r₁ ^ n₀ ≤ r₁ ^ n := by
    have hmul : r ^ n * r₁ ^ n₀ ≤ r ^ n * (r₁ / r) ^ n :=
      mul_le_mul_of_nonneg_left hbern (pow_nonneg (le_of_lt hr) n)
    have hsimp : r ^ n * (r₁ / r) ^ n = r₁ ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr)]
    linarith
  have hsplit : r₁ ^ n = (r₁ ^ n₀) ^ q * r₁ ^ rem := by
    rw [← pow_mul, mul_comm n₀ q, ← pow_add, hdiv]
  have hcomp : r ^ n * r₁ ^ n₀ ≤ (r₁ ^ n₀) ^ q * r₁ ^ n₀ := by
    calc
      r ^ n * r₁ ^ n₀ ≤ r₁ ^ n := hpow_n
      _ = (r₁ ^ n₀) ^ q * r₁ ^ rem := hsplit
      _ ≤ (r₁ ^ n₀) ^ q * r₁ ^ n₀ := mul_le_mul_of_nonneg_left hrem_pow (by positivity)
  have hrn_le : r ^ n ≤ (r₁ ^ n₀) ^ q :=
    le_of_mul_le_mul_right hcomp (pow_pos hr₁_pos n₀)
  exact le_trans hrn_le hstep1


inductive PNode where
  | node (children : List PNode)
  deriving Repr

abbrev PlaneForest := List PNode

mutual
  def PNode.beq : PNode → PNode → Bool
    | .node cs₁, .node cs₂ => PlaneForest.beq cs₁ cs₂

  def PlaneForest.beq : PlaneForest → PlaneForest → Bool
    | [], [] => true
    | t₁ :: ts₁, t₂ :: ts₂ => PNode.beq t₁ t₂ && PlaneForest.beq ts₁ ts₂
    | _, _ => false
end

mutual
  lemma PNode.beq_iff : ∀ a b : PNode, PNode.beq a b = true ↔ a = b
    | .node cs₁, .node cs₂ => by
      simp [PNode.beq, PlaneForest.beq_iff cs₁ cs₂]

  lemma PlaneForest.beq_iff : ∀ a b : PlaneForest, PlaneForest.beq a b = true ↔ a = b
    | [], [] => by simp [PlaneForest.beq]
    | [], _ :: _ => by simp [PlaneForest.beq]
    | _ :: _, [] => by simp [PlaneForest.beq]
    | t₁ :: ts₁, t₂ :: ts₂ => by
      simp [PlaneForest.beq, PNode.beq_iff t₁ t₂, PlaneForest.beq_iff ts₁ ts₂]
end

instance instDecidableEqPNode : DecidableEq PNode := fun a b =>
  if h : PNode.beq a b = true then
    isTrue ((PNode.beq_iff a b).mp h)
  else
    isFalse (fun hab => h ((PNode.beq_iff a b).mpr hab))

mutual
  def PNode.size : PNode → ℕ
    | .node cs => 1 + PlaneForest.size cs

  def PlaneForest.size : PlaneForest → ℕ
    | [] => 0
    | t :: ts => t.size + PlaneForest.size ts
end

@[simp] lemma PNode.size_node (cs : PlaneForest) : (PNode.node cs).size = 1 + cs.size := rfl
@[simp] lemma PlaneForest.size_nil : PlaneForest.size [] = 0 := rfl
@[simp] lemma PlaneForest.size_cons (t : PNode) (ts : PlaneForest) :
    PlaneForest.size (t :: ts) = t.size + ts.size := rfl

lemma PlaneForest.size_append (A B : PlaneForest) :
    (A ++ B).size = A.size + B.size := by
  induction A with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.add_assoc]

def PlaneForest.numRoots (F : PlaneForest) : ℕ := F.length

def PlaneForest.appendNode (L C : PlaneForest) : PlaneForest := L ++ [.node C]

lemma PlaneForest.size_appendNode (L C : PlaneForest) :
    (L.appendNode C).size = L.size + 1 + C.size := by
  simp [PlaneForest.appendNode, PlaneForest.size_append, Nat.add_assoc]

lemma PlaneForest.numRoots_appendNode (L C : PlaneForest) :
    (L.appendNode C).numRoots = L.numRoots + 1 := by
  simp [PlaneForest.appendNode, PlaneForest.numRoots]

lemma PlaneForest.eq_nil_or_appendNode (F : PlaneForest) :
    F = [] ∨ ∃ L C : PlaneForest, F = L.appendNode C := by
  cases h : F.reverse with
  | nil =>
    left
    exact List.reverse_eq_nil_iff.mp h
  | cons last revL =>
    right
    cases last with
    | node C =>
      refine ⟨revL.reverse, C, ?_⟩
      have := congrArg List.reverse h
      simpa [PlaneForest.appendNode] using this

lemma PlaneForest.appendNode_inj {L₁ C₁ L₂ C₂ : PlaneForest}
    (h : L₁.appendNode C₁ = L₂.appendNode C₂) : L₁ = L₂ ∧ C₁ = C₂ := by
  unfold PlaneForest.appendNode at h
  have h2 := List.append_inj_right' h rfl
  have h1 := List.append_inj_left' h rfl
  cases h2
  exact ⟨h1, rfl⟩

mutual
  def PNode.mirror : PNode → PNode
    | .node cs => .node (PlaneForest.mirror cs)

  def PlaneForest.mirror : PlaneForest → PlaneForest
    | [] => []
    | t :: ts => PlaneForest.mirror ts ++ [PNode.mirror t]
end

lemma PlaneForest.mirror_append (A B : PlaneForest) :
    (A ++ B).mirror = B.mirror ++ A.mirror := by
  induction A with
  | nil => simp [PlaneForest.mirror]
  | cons t ts ih => simp [PlaneForest.mirror, ih, List.append_assoc]

mutual
  lemma PNode.mirror_mirror : ∀ t : PNode, t.mirror.mirror = t
    | .node cs => by simp [PNode.mirror, PlaneForest.mirror_mirror cs]

  lemma PlaneForest.mirror_mirror : ∀ F : PlaneForest, F.mirror.mirror = F
    | [] => rfl
    | t :: ts => by
      simp [PlaneForest.mirror, PlaneForest.mirror_append, PlaneForest.mirror_mirror ts,
        PNode.mirror_mirror t]
end

mutual
  lemma PNode.size_mirror : ∀ t : PNode, t.mirror.size = t.size
    | .node cs => by simp [PNode.mirror, PlaneForest.size_mirror cs]

  lemma PlaneForest.size_mirror : ∀ F : PlaneForest, F.mirror.size = F.size
    | [] => rfl
    | t :: ts => by
      simp [PlaneForest.mirror, PlaneForest.size_append, PlaneForest.size_mirror ts,
        PNode.size_mirror t, Nat.add_comm]
end

lemma PlaneForest.numRoots_mirror (F : PlaneForest) : F.mirror.numRoots = F.numRoots := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
    simp [PlaneForest.mirror, PlaneForest.numRoots] at ih ⊢
    omega

def forestsOfSize : ℕ → List PlaneForest
  | 0 => [[]]
  | n + 1 =>
    (List.range (n + 1)).attach.flatMap fun ⟨mL, hmL⟩ =>
      have : mL < n + 1 := List.mem_range.mp hmL
      let mC := n - mL
      (forestsOfSize mL).flatMap fun L =>
        (forestsOfSize mC).map fun C => L.appendNode C

lemma flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [List.attach_cons, List.flatMap_map, ih]

lemma forestsOfSize_succ (n : ℕ) :
    forestsOfSize (n + 1) =
      (List.range (n + 1)).flatMap fun mL =>
        (forestsOfSize mL).flatMap fun L =>
          (forestsOfSize (n - mL)).map fun C => L.appendNode C := by
  conv_lhs => rw [forestsOfSize]
  exact flatMap_attach_eq (List.range (n + 1)) (fun mL =>
    (forestsOfSize mL).flatMap fun L =>
      (forestsOfSize (n - mL)).map fun C => L.appendNode C)

lemma mem_forestsOfSize : ∀ (n : ℕ) (F : PlaneForest), F ∈ forestsOfSize n ↔ F.size = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F
    cases n with
    | zero =>
      simp only [forestsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; rfl
      · intro hs
        cases F with
        | nil => rfl
        | cons t ts =>
          cases t with
          | node cs => simp at hs
    | succ m =>
      rw [forestsOfSize_succ]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨mL, hmL, L, hL, C, hC, rfl⟩
        have hsL := (ih mL (by omega) L).mp hL
        have hsC := (ih (m - mL) (by omega) C).mp hC
        rw [PlaneForest.size_appendNode, hsL, hsC]
        omega
      · intro hsz
        rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
        · simp at hsz
        · rw [PlaneForest.size_appendNode] at hsz
          refine ⟨L.size, by omega, L, (ih L.size (by omega) L).mpr rfl, C, ?_, rfl⟩
          exact (ih (m - L.size) (by omega) C).mpr (by omega)

lemma nodup_forestsOfSize : ∀ n : ℕ, (forestsOfSize n).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [forestsOfSize]
    | succ m =>
      rw [forestsOfSize_succ, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro mL hmL
        rw [List.mem_range] at hmL
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro L _
          exact (ih (m - mL) (by omega)).map fun _ _ h => (PlaneForest.appendNode_inj h).2
        · refine (ih mL (by omega)).pairwise_of_forall_ne ?_
          intro L₁ _ L₂ _ hne F h1 h2
          rcases List.mem_map.mp h1 with ⟨C₁, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨C₂, _, hEq⟩
          exact hne (PlaneForest.appendNode_inj hEq).1.symm
      · refine List.nodup_range.pairwise_of_forall_ne ?_
        intro mL₁ hmL₁ mL₂ hmL₂ hne F h1 h2
        rw [List.mem_range] at hmL₁ hmL₂
        rcases List.mem_flatMap.mp h1 with ⟨L₁, hL₁, hC₁⟩
        rcases List.mem_map.mp hC₁ with ⟨C₁, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨L₂, hL₂, hC₂⟩
        rcases List.mem_map.mp hC₂ with ⟨C₂, _, hEq⟩
        have hLeq := (PlaneForest.appendNode_inj hEq).1
        have hs1 := (mem_forestsOfSize mL₁ L₁).mp hL₁
        have hs2 := (mem_forestsOfSize mL₂ L₂).mp hL₂
        rw [hLeq] at hs2
        exact hne (hs1.symm.trans hs2)


mutual
  def encodeNode : PNode → List Bool
    | .node cs => true :: encodeForest cs ++ [false]

  def encodeForest : PlaneForest → List Bool
    | [] => []
    | t :: ts => encodeNode t ++ encodeForest ts
end

mutual
  lemma length_encodeNode : ∀ t : PNode, (encodeNode t).length = 2 * t.size
    | .node cs => by
      simp [encodeNode, length_encodeForest cs]
      omega

  lemma length_encodeForest : ∀ F : PlaneForest, (encodeForest F).length = 2 * F.size
    | [] => rfl
    | t :: ts => by
      simp [encodeForest, length_encodeNode t, length_encodeForest ts]
      omega
end

def parseForest : ℕ → List Bool → PlaneForest × List Bool
  | 0, bs => ([], bs)
  | fuel + 1, true :: bs =>
    let p1 := parseForest fuel bs
    match p1.2 with
    | false :: bs2 =>
      let p2 := parseForest fuel bs2
      (.node p1.1 :: p2.1, p2.2)
    | _ => ([], p1.2)
  | _ + 1, bs => ([], bs)

lemma parseForest_encodeForest :
    ∀ (F : PlaneForest) (rest : List Bool) (fuel : ℕ),
      rest.head? ≠ some true →
      2 * F.size ≤ fuel →
      parseForest fuel (encodeForest F ++ rest) = (F, rest) := by
  intro F
  induction hsz : F.size using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    intro rest fuel hrest hfuel
    cases F with
    | nil =>
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        cases rest with
        | nil => rfl
        | cons b bs =>
          cases b
          · rfl
          · exfalso; exact hrest rfl
    | cons t ts =>
      cases t with
      | node cs =>
        cases fuel with
        | zero =>
          simp at hsz hfuel
          omega
        | succ fuel' =>
          have hsz_eq : 1 + PlaneForest.size cs + PlaneForest.size ts = n := by
            simpa [Nat.add_assoc] using hsz
          have h1 : parseForest fuel' (encodeForest cs ++ (false :: (encodeForest ts ++ rest))) =
              (cs, false :: (encodeForest ts ++ rest)) :=
            ih (PlaneForest.size cs) (by omega) cs rfl (false :: (encodeForest ts ++ rest)) fuel'
              (by simp) (by simp at hsz hfuel; omega)
          have h2 : parseForest fuel' (encodeForest ts ++ rest) = (ts, rest) :=
            ih (PlaneForest.size ts) (by omega) ts rfl rest fuel' hrest
              (by simp at hsz hfuel; omega)
          have hcat : encodeForest (.node cs :: ts) ++ rest =
              true :: (encodeForest cs ++ (false :: (encodeForest ts ++ rest))) := by
            simp [encodeForest, encodeNode, List.append_assoc]
          rw [hcat, parseForest, h1]
          dsimp
          rw [h2]

lemma encodeForest_injective : Function.Injective encodeForest := by
  intro F₁ F₂ h
  have hlen : 2 * F₁.size = 2 * F₂.size := by
    rw [← length_encodeForest F₁, ← length_encodeForest F₂, h]
  have h1 := parseForest_encodeForest F₁ [] (2 * F₁.size) (by simp) (le_refl _)
  have h2 := parseForest_encodeForest F₂ [] (2 * F₁.size) (by simp) (by omega)
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  have := h1.symm.trans h2
  exact (Prod.mk.inj this).1

def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

lemma length_allBoolLists (k : ℕ) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [allBoolLists, ih, pow_succ, Nat.mul_two]

lemma mem_allBoolLists (k : ℕ) (bs : List Bool) (h : bs.length = k) : bs ∈ allBoolLists k := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [allBoolLists]
    | cons _ _ => simp at h
  | succ k ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [allBoolLists, List.mem_append, List.mem_map]
      cases b
      · left; exact ⟨bs, ih bs h, rfl⟩
      · right; exact ⟨bs, ih bs h, rfl⟩

lemma length_forestsOfSize_le (n : ℕ) : (forestsOfSize n).length ≤ 4 ^ n := by
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [pow_mul]
    norm_num
  rw [h4, ← length_allBoolLists (2 * n)]
  have hsub : ((forestsOfSize n).map encodeForest) ⊆ allBoolLists (2 * n) := by
    intro bs hbs
    rcases List.mem_map.mp hbs with ⟨F, hF, rfl⟩
    apply mem_allBoolLists
    rw [length_encodeForest, (mem_forestsOfSize n F).mp hF]
  have hnd : ((forestsOfSize n).map encodeForest).Nodup :=
    (nodup_forestsOfSize n).map encodeForest_injective
  have hcard : ((forestsOfSize n).map encodeForest).length ≤ (allBoolLists (2 * n)).length := by
    have := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
    exact this
  simpa using hcard

end Av1324C30aLB

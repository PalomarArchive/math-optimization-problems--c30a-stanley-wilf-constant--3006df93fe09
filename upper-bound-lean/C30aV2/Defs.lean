module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Av1324C30aUB

def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    ¬ (σ i < σ k ∧ σ k < σ j ∧ σ j < σ l)

instance instDecidableAvoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  @Fintype.decidableForallFintype _ _ (fun _ =>
    @Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableForallFintype _ _ (fun _ =>
        @Fintype.decidableForallFintype _ _ (fun _ =>
          inferInstance) _) _) _) _

def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ i < σ k ∧ σ k < σ j)

def Avoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ j < σ i ∧ σ i < σ k)

instance instDecidableAvoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids132 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

instance instDecidableAvoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids213 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

abbrev Av1324 (n : ℕ) : Type :=
  { σ : Equiv.Perm (Fin n) // Avoids1324 σ }

abbrev Av213 (k : ℕ) : Type :=
  { σ : Equiv.Perm (Fin k) // Avoids213 σ (fun _ => True) }

abbrev Av132 (m : ℕ) : Type :=
  { τ : Equiv.Perm (Fin m) // Avoids132 τ (fun _ => True) }

instance instFintypeAv1324 (n : ℕ) : Fintype (Av1324 n) := Subtype.fintype _
instance instFintypeAv213 (k : ℕ) : Fintype (Av213 k) := Subtype.fintype _
instance instFintypeAv132 (m : ℕ) : Fintype (Av132 m) := Subtype.fintype _

def Domino (n : ℕ) : Type :=
  { pk : Equiv.Perm (Fin n) × Fin (n + 1) //
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val) }

instance instFintypeDomino (n : ℕ) : Fintype (Domino n) :=
  Subtype.fintype (fun pk : Equiv.Perm (Fin n) × Fin (n + 1) =>
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val))

instance instDecidableEqDomino (n : ℕ) : DecidableEq (Domino n) :=
  Subtype.instDecidableEq

def TargetBound (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤ C * B ^ n

def ascBot {k : ℕ} (σ : Equiv.Perm (Fin k)) : List Bool :=
  (List.range k).map (fun j =>
    if hj : j + 1 < k then
      decide (σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩)
    else false)

def ascTop {m : ℕ} (τ : Equiv.Perm (Fin m)) : List Bool :=
  (List.range m).map (fun j =>
    if hj : 0 < j ∧ j < m then
      decide (τ ⟨j - 1, by omega⟩ < τ ⟨j, hj.2⟩)
    else false)

theorem ascBot_length {k : ℕ} (σ : Equiv.Perm (Fin k)) : (ascBot σ).length = k := by
  simp [ascBot]

theorem ascTop_length {m : ℕ} (τ : Equiv.Perm (Fin m)) : (ascTop τ).length = m := by
  simp [ascTop]

def wordOnes : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wordOnes bs

def wordRunsAux (prev : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b && !prev then 1 else 0) + wordRunsAux b bs

def wordRuns (w : List Bool) : ℕ :=
  wordRunsAux false w

theorem wordOnes_nil : wordOnes [] = 0 := rfl
theorem wordOnes_cons (b : Bool) (bs : List Bool) :
    wordOnes (b :: bs) = (if b then 1 else 0) + wordOnes bs := rfl

theorem wordRuns_nil : wordRuns [] = 0 := rfl
theorem wordRuns_cons_false (bs : List Bool) : wordRuns (false :: bs) = wordRuns bs := by
  simp [wordRuns, wordRunsAux]
theorem wordRuns_cons_true_nil : wordRuns [true] = 1 := rfl
theorem wordRuns_cons_true_false (bs : List Bool) :
    wordRuns (true :: false :: bs) = 1 + wordRuns (false :: bs) := by
  simp [wordRuns, wordRunsAux]
theorem wordRuns_cons_true_true (bs : List Bool) :
    wordRuns (true :: true :: bs) = wordRuns (true :: bs) := by
  simp [wordRuns, wordRunsAux]

theorem wordRuns_cons (b : Bool) (bs : List Bool) :
    wordRuns (b :: bs) =
      (if b && !(bs.headD false) then 1 else 0) + wordRuns bs := by
  cases b with
  | false => simp [wordRuns_cons_false]
  | true =>
    cases bs with
    | nil => rfl
    | cons b1 bs1 =>
      cases b1 with
      | false => simp [wordRuns_cons_true_false]
      | true => simp [wordRuns_cons_true_true]

def s0 : Bool → List Bool → List Bool → ℕ
  | _, [], [] => 1
  | _, _ :: _, [] => 1
  | lb1, [], v0 :: _ => if lb1 && v0 then 0 else 1
  | lb1, u0 :: us, v0 :: vs =>
      s0 u0 us (v0 :: vs) + (if lb1 && v0 then 0 else s0 false (u0 :: us) vs)

def isValidS0 : Bool → List Bool → List Bool → List Bool → Bool
  | _, [], [], [] => true
  | _, u0 :: us, vs, true :: bs => isValidS0 u0 us vs bs
  | lb1, us, v0 :: vs, false :: bs => !(lb1 && v0) && isValidS0 false us vs bs
  | _, _, _, _ => false

theorem s0_nil_right (lb1 : Bool) (u : List Bool) : s0 lb1 u [] = 1 := by
  cases u <;> simp [s0]

theorem s0_false_nil_left (v : List Bool) : s0 false [] v = 1 := by
  cases v <;> simp [s0]

theorem s0_true_cons_false (u : List Bool) (vs : List Bool) :
    s0 true u (false :: vs) = s0 false u (false :: vs) := by
  cases u <;> simp [s0]

theorem s0_eq_of_head_false (u v : List Bool) (hv : v.headD false = false) :
    s0 true u v = s0 false u v := by
  cases v with
  | nil => simp [s0_nil_right]
  | cons v0 vs =>
    simp only [List.headD_cons] at hv
    subst hv
    exact s0_true_cons_false u vs

theorem s0_true_le_false (u v : List Bool) : s0 true u v ≤ s0 false u v := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [s0]
    | cons v0 vs => cases v0 <;> simp [s0]
  | cons u0 us =>
    cases v with
    | nil => simp [s0]
    | cons v0 vs =>
      cases v0 <;> simp [s0]

end Av1324C30aUB

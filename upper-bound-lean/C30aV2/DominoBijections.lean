module

public import C30aV2.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Av1324C30aUB

open Polynomial


def isValidBlueHeight {n : ℕ} (D : Domino n) (u : ℕ) : Prop :=
  D.1.2.val ≤ u ∧ u ≤ n ∧
  ∀ i j : Fin n, i < j → D.1.2.val ≤ (D.1.1 i).val →
    (D.1.1 i).val < u → u ≤ (D.1.1 j).val → False

instance {n : ℕ} (D : Domino n) (u : ℕ) : Decidable (isValidBlueHeight D u) := by
  unfold isValidBlueHeight; infer_instance

def validBlueSet {n : ℕ} (D : Domino n) : Finset ℕ :=
  (Finset.range (n + 1)).filter (isValidBlueHeight D)

def extraBlueSet {n : ℕ} (D : Domino n) : Finset ℕ :=
  (Finset.range n).filter (isValidBlueHeight D)

def extraSlots {n : ℕ} (D : Domino n) : ℕ :=
  (extraBlueSet D).card

lemma top_mem_validBlueSet {n : ℕ} (D : Domino n) : n ∈ validBlueSet D := by
  simp only [validBlueSet, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_self, true_and,
    isValidBlueHeight]
  refine ⟨Nat.le_of_lt_succ D.1.2.isLt, le_refl n, fun i j _ _ _ hle => ?_⟩
  have := (D.1.1 j).isLt; omega

lemma validBlueSet_eq_insert {n : ℕ} (D : Domino n) :
    validBlueSet D = insert n (extraBlueSet D) := by
  ext u
  simp only [validBlueSet, extraBlueSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hu, hv⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | rfl
    · right; exact ⟨hlt, hv⟩
    · left; rfl
  · rintro (rfl | ⟨hlt, hv⟩)
    · exact ⟨Nat.lt_succ_self u, (Finset.mem_filter.mp (top_mem_validBlueSet D)).2⟩
    · exact ⟨Nat.lt_succ_of_lt hlt, hv⟩

lemma card_validBlueSet {n : ℕ} (D : Domino n) :
    (validBlueSet D).card = extraSlots D + 1 := by
  rw [validBlueSet_eq_insert, Finset.card_insert_of_notMem]
  · rfl
  · simp [extraBlueSet]

lemma avoids1324_of_no_interleaved_ascents {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (h132 : Avoids132 σ (fun i => (σ i).val < k.val))
    (h213 : Avoids213 σ (fun i => k.val ≤ (σ i).val))
    (hinter : ∀ i j l m : Fin n, i < j → j < l → l < m →
      (σ i).val < k.val → (σ l).val < k.val → (σ i).val < (σ l).val →
      k.val ≤ (σ j).val → k.val ≤ (σ m).val → (σ j).val < (σ m).val → False) :
    Avoids1324 σ := by
  intro i j l m hij hjl hlm ⟨h1, h2, h3⟩
  by_cases hi : (σ i).val < k.val
  · by_cases hl : (σ l).val < k.val
    · by_cases hj : (σ j).val < k.val
      · exact h132 i j l hij hjl hi hj hl ⟨h1, h2⟩
      · have hj' : k.val ≤ (σ j).val := Nat.le_of_not_lt hj
        have hm' : k.val ≤ (σ m).val := le_trans hj' (le_of_lt h3)
        exact hinter i j l m hij hjl hlm hi hl h1 hj' hm' h3
    · have hl' : k.val ≤ (σ l).val := Nat.le_of_not_lt hl
      have hj' : k.val ≤ (σ j).val := le_trans hl' (le_of_lt h2)
      have hm' : k.val ≤ (σ m).val := le_trans hj' (le_of_lt h3)
      exact h213 j l m hjl hlm hj' hl' hm' ⟨h2, h3⟩
  · have hi' : k.val ≤ (σ i).val := Nat.le_of_not_lt hi
    have hl' : k.val ≤ (σ l).val := le_trans hi' (le_of_lt h1)
    have hj' : k.val ≤ (σ j).val := le_trans hl' (le_of_lt h2)
    have hm' : k.val ≤ (σ m).val := le_trans hj' (le_of_lt h3)
    exact h213 j l m hjl hlm hj' hl' hm' ⟨h2, h3⟩


def DominoBlue (n : ℕ) : Type :=
  { D : Domino (n + 1) // D.1.2.val ≤ (D.1.1 ⟨0, Nat.zero_lt_succ n⟩).val }

instance (n : ℕ) : Fintype (DominoBlue n) :=
  Subtype.fintype _

def DominoG (n : ℕ) : Type :=
  { D : Domino n // ∀ h0 : 0 < n, (D.1.1 ⟨0, h0⟩).val < D.1.2.val }

instance (n : ℕ) : Fintype (DominoG n) :=
  Subtype.fintype _

def insertBlueLeft {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D') : DominoBlue n := by
  have huv : isValidBlueHeight D' u := (Finset.mem_filter.mp hu).2
  have hu_le : u ≤ n := huv.2.1
  have hk_le : D'.1.2.val ≤ u := huv.1
  let toF : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h0 : i.val = 0 then ⟨u, Nat.lt_succ_of_le hu_le⟩
    else
      let v := (D'.1.1 ⟨i.val - 1, by have := i.isLt; omega⟩).val
      ⟨if v < u then v else v + 1, by
        have := (D'.1.1 ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; split_ifs <;> omega⟩
  let invF : Fin (n + 1) → Fin (n + 1) := fun y =>
    if hy : y.val = u then ⟨0, Nat.zero_lt_succ n⟩
    else
      let v' : Fin n := ⟨if y.val < u then y.val else y.val - 1, by have := y.isLt; split_ifs <;> omega⟩
      ⟨(D'.1.1.symm v').val + 1, Nat.succ_lt_succ (D'.1.1.symm v').isLt⟩
  have hleft : Function.LeftInverse invF toF := by
    intro i
    by_cases h0 : i.val = 0
    · have hto : toF i = ⟨u, Nat.lt_succ_of_le hu_le⟩ := by simp only [toF, h0, ↓reduceDIte]
      rw [hto]; simp only [invF, ↓reduceDIte]; exact Fin.ext h0.symm
    · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      let v := (D'.1.1 j).val
      have hv_lt : v < n := (D'.1.1 j).isLt
      have hto : toF i = ⟨if v < u then v else v + 1, by split_ifs <;> omega⟩ := by
        simp only [toF, h0, ↓reduceDIte, j, v]
      rw [hto]
      have hne : (if v < u then v else v + 1) ≠ u := by split_ifs <;> omega
      simp only [invF, hne, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hfin : (⟨if (if v < u then v else v + 1) < u then (if v < u then v else v + 1)
          else (if v < u then v else v + 1) - 1, by split_ifs <;> omega⟩ : Fin n) = D'.1.1 j :=
        Fin.ext (by dsimp only [v]; split_ifs <;> omega)
      rw [hfin, Equiv.symm_apply_apply]; dsimp only [j]; omega
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy : y.val = u
    · have hinv : invF y = ⟨0, Nat.zero_lt_succ n⟩ := by simp only [invF, hy, ↓reduceDIte]
      rw [hinv]; simp only [toF, ↓reduceDIte]; exact Fin.ext hy.symm
    · let v' : Fin n := ⟨if y.val < u then y.val else y.val - 1, by have := y.isLt; split_ifs <;> omega⟩
      have hinv : invF y = ⟨(D'.1.1.symm v').val + 1, Nat.succ_lt_succ (D'.1.1.symm v').isLt⟩ := by
        simp only [invF, hy, ↓reduceDIte, v']
      rw [hinv]
      have hne0 : (D'.1.1.symm v').val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [toF, hne0, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hsub : (⟨(D'.1.1.symm v').val + 1 - 1, by have := (D'.1.1.symm v').isLt; omega⟩ : Fin n) = D'.1.1.symm v' :=
        Fin.ext (by dsimp only; omega)
      rw [hsub, Equiv.apply_symm_apply]; dsimp only [v']; split_ifs <;> omega
  let q : Equiv.Perm (Fin (n + 1)) := ⟨toF, invF, hleft, hright⟩
  let k' : Fin (n + 2) := ⟨D'.1.2.val, by have := D'.1.2.isLt; omega⟩
  have hq0 : (q ⟨0, Nat.zero_lt_succ n⟩).val = u := by simp [q, toF]
  have hq_succ : ∀ i : Fin n,
      (q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val =
        if (D'.1.1 i).val < u then (D'.1.1 i).val else (D'.1.1 i).val + 1 := by
    intro i; simp [q, toF]
  have hq_ord : ∀ a b : Fin n, (D'.1.1 a).val < (D'.1.1 b).val ↔
      (q ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩).val < (q ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩).val := by
    intro a b; rw [hq_succ, hq_succ]; split_ifs <;> omega
  have h132 : Avoids132 q (fun i => (q i).val < k'.val) := by
    intro i j l hij hjl hi hj hl ⟨h1, h2⟩
    have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this, hq0] at hi; dsimp only [k'] at hi; omega
    have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
    have hl0 : l.val ≠ 0 := by have : j.val < l.val := hjl; omega
    let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    let l' : Fin n := ⟨l.val - 1, by have := l.isLt; omega⟩
    have hi_eq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp [i']; omega)
    have hj_eq : j = ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := Fin.ext (by dsimp [j']; omega)
    have hl_eq : l = ⟨l'.val + 1, Nat.succ_lt_succ l'.isLt⟩ := Fin.ext (by dsimp [l']; omega)
    rw [hi_eq] at hi h1; rw [hj_eq] at hj h2; rw [hl_eq] at hl h1 h2
    rw [hq_succ] at hi hj hl
    have hi' : (D'.1.1 i').val < D'.1.2.val := by dsimp [k'] at hi; split_ifs at hi <;> omega
    have hj' : (D'.1.1 j').val < D'.1.2.val := by dsimp [k'] at hj; split_ifs at hj <;> omega
    have hl' : (D'.1.1 l').val < D'.1.2.val := by dsimp [k'] at hl; split_ifs at hl <;> omega
    exact D'.2.2.1 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
      (Fin.lt_def.mpr (by dsimp [j', l']; have : j.val < l.val := hjl; omega)) hi' hj' hl'
      ⟨(hq_ord i' l').mpr h1, (hq_ord l' j').mpr h2⟩
  have h213 : Avoids213 q (fun i => k'.val ≤ (q i).val) := by
    intro i j l hij hjl hi hj hl ⟨h1, h2⟩
    have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
    have hl0 : l.val ≠ 0 := by have : j.val < l.val := hjl; omega
    let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    let l' : Fin n := ⟨l.val - 1, by have := l.isLt; omega⟩
    have hj_eq : j = ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := Fin.ext (by dsimp [j']; omega)
    have hl_eq : l = ⟨l'.val + 1, Nat.succ_lt_succ l'.isLt⟩ := Fin.ext (by dsimp [l']; omega)
    have hj'_lt_l' : j' < l' := Fin.lt_def.mpr (by dsimp [j', l']; have : j.val < l.val := hjl; omega)
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
      rw [Fin.lt_def] at h1 h2
      rw [hi_eq, hj_eq] at h1; rw [hi_eq, hl_eq] at h2; rw [hj_eq] at hj
      rw [hq0, hq_succ] at h1; rw [hq0, hq_succ] at h2; rw [hq_succ] at hj
      dsimp only [k'] at hj
      have hj_b : D'.1.2.val ≤ (D'.1.1 j').val := by split_ifs at hj <;> omega
      have hj_lt_u : (D'.1.1 j').val < u := by split_ifs at h1 <;> omega
      have hu_le_l : u ≤ (D'.1.1 l').val := by split_ifs at h2 <;> omega
      exact huv.2.2 j' l' hj'_lt_l' hj_b hj_lt_u hu_le_l
    · let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp [i']; omega)
      rw [hi_eq] at hi h1 h2; rw [hj_eq] at hj h1; rw [hl_eq] at hl h2
      rw [hq_succ] at hi hj hl
      have hi' : D'.1.2.val ≤ (D'.1.1 i').val := by dsimp [k'] at hi; split_ifs at hi <;> omega
      have hj' : D'.1.2.val ≤ (D'.1.1 j').val := by dsimp [k'] at hj; split_ifs at hj <;> omega
      have hl' : D'.1.2.val ≤ (D'.1.1 l').val := by dsimp [k'] at hl; split_ifs at hl <;> omega
      exact D'.2.2.2 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
        hj'_lt_l' hi' hj' hl' ⟨(hq_ord j' i').mpr h1, (hq_ord i' l').mpr h2⟩
  have h1324 : Avoids1324 q := by
    refine avoids1324_of_no_interleaved_ascents q k' h132 h213 ?_
    intro i j l m hij hjl hlm hi hl hil hj hm hjm
    have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this, hq0] at hi; dsimp only [k'] at hi; omega
    let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    let l' : Fin n := ⟨l.val - 1, by have := l.isLt; omega⟩
    let m' : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
    have hij' : i.val < j.val := hij; have hjl' : j.val < l.val := hjl; have hlm' : l.val < m.val := hlm
    have hi_eq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp [i']; omega)
    have hj_eq : j = ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := Fin.ext (by dsimp [j']; omega)
    have hl_eq : l = ⟨l'.val + 1, Nat.succ_lt_succ l'.isLt⟩ := Fin.ext (by dsimp [l']; omega)
    have hm_eq : m = ⟨m'.val + 1, Nat.succ_lt_succ m'.isLt⟩ := Fin.ext (by dsimp [m']; omega)
    rw [hi_eq] at hi hil; rw [hj_eq] at hj hjm; rw [hl_eq] at hl hil; rw [hm_eq] at hm hjm
    rw [hq_succ] at hi hj hl hm
    have hi1 : (D'.1.1 i').val < D'.1.2.val := by dsimp [k'] at hi; split_ifs at hi <;> omega
    have hl1 : (D'.1.1 l').val < D'.1.2.val := by dsimp [k'] at hl; split_ifs at hl <;> omega
    have hj1 : D'.1.2.val ≤ (D'.1.1 j').val := by dsimp [k'] at hj; split_ifs at hj <;> omega
    have hil' : (D'.1.1 i').val < (D'.1.1 l').val := (hq_ord i' l').mpr hil
    have hjm' : (D'.1.1 j').val < (D'.1.1 m').val := (hq_ord j' m').mpr hjm
    exact D'.2.1 i' j' l' m'
      (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega)) (Fin.lt_def.mpr (by dsimp [l', m']; omega))
      ⟨Fin.lt_def.mpr hil', Fin.lt_def.mpr (lt_of_lt_of_le hl1 hj1), Fin.lt_def.mpr hjm'⟩
  exact ⟨⟨(q, k'), h1324, h132, h213⟩, by rw [hq0]; exact hk_le⟩

lemma extraBlueSet_insertBlueLeft {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D') :
    extraBlueSet (insertBlueLeft D' u hu).1 = (validBlueSet D').filter (fun v => v ≤ u) := by
  have huv : isValidBlueHeight D' u := (Finset.mem_filter.mp hu).2
  ext v
  simp only [extraBlueSet, validBlueSet, Finset.mem_filter, Finset.mem_range, isValidBlueHeight]
  set q := (insertBlueLeft D' u hu).1.1.1
  have hq0 : (q ⟨0, Nat.zero_lt_succ n⟩).val = u := by simp [q, insertBlueLeft]
  have hq_succ : ∀ i : Fin n,
      (q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val =
        if (D'.1.1 i).val < u then (D'.1.1 i).val else (D'.1.1 i).val + 1 := by
    intro i; simp [q, insertBlueLeft]
  have hk_eq : (insertBlueLeft D' u hu).1.1.2.val = D'.1.2.val := rfl
  rw [hk_eq]
  constructor
  · rintro ⟨hv_lt, hkv, _, hall⟩
    have hv_le_u : v ≤ u := by
      by_contra hgt; push Not at hgt
      have hu_lt_n : u < n := by omega
      have hpos : 0 < n := by omega
      let j_top : Fin n := D'.1.1.symm ⟨n - 1, by omega⟩
      have hj_val : (D'.1.1 j_top).val = n - 1 := by simp [j_top]
      have hj_q : (q ⟨j_top.val + 1, Nat.succ_lt_succ j_top.isLt⟩).val = n := by
        rw [hq_succ, hj_val]; split_ifs <;> omega
      exact hall ⟨0, Nat.zero_lt_succ n⟩ ⟨j_top.val + 1, Nat.succ_lt_succ j_top.isLt⟩
        (Fin.lt_def.mpr (Nat.zero_lt_succ _)) (by rw [hq0]; exact huv.1) (by rw [hq0]; exact hgt) (by rw [hj_q]; omega)
    refine ⟨⟨by omega, hkv, by omega, fun i j hij hi_b hi_v hv_j => ?_⟩, hv_le_u⟩
    have hi_q : (q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val = (D'.1.1 i).val := by
      rw [hq_succ]; split_ifs <;> omega
    have hj_q : v ≤ (q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by
      rw [hq_succ]; split_ifs <;> omega
    exact hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (by rw [hi_q]; exact hi_b) (by rw [hi_q]; exact hi_v) hj_q
  · rintro ⟨⟨_, hkv, _, hall'⟩, hv_le_u⟩
    refine ⟨by omega, hkv, by omega, fun i j hij hi_b hi_v hv_j => ?_⟩
    have hi0 : i.val ≠ 0 := by
      intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
      rw [this, hq0] at hi_v; omega
    have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
    let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hi_eq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp [i']; omega)
    have hj_eq : j = ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := Fin.ext (by dsimp [j']; omega)
    rw [hi_eq, hq_succ] at hi_b hi_v
    rw [hj_eq, hq_succ] at hv_j
    have hi'_lt_v : (D'.1.1 i').val < v := by split_ifs at hi_v <;> omega
    have hi'_b : D'.1.2.val ≤ (D'.1.1 i').val := by split_ifs at hi_b <;> omega
    by_cases hv_eq_u : v = u
    · subst hv_eq_u
      have hj'_ge : v ≤ (D'.1.1 j').val := by split_ifs at hv_j <;> omega
      exact hall' i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega)) hi'_b hi'_lt_v hj'_ge
    · have hj'_ge : v ≤ (D'.1.1 j').val := by split_ifs at hv_j <;> omega
      exact hall' i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega)) hi'_b hi'_lt_v hj'_ge

def deleteBlueLeft {n : ℕ} (D : DominoBlue n) : Domino n × ℕ := by
  let u := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val
  have hu_lt : u < n + 1 := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).isLt
  have hk_le_u : D.1.1.2.val ≤ u := D.2
  let toF : Fin n → Fin n := fun i =>
    let v := (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
    have hne : v ≠ u := fun h => by
      have := D.1.1.1.injective (Fin.ext h)
      have := congrArg Fin.val this; simp at this
    ⟨if v < u then v else v - 1, by have := (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt; split_ifs <;> omega⟩
  let invF : Fin n → Fin n := fun y =>
    let y' : Fin (n + 1) := ⟨if y.val < u then y.val else y.val + 1, by have := y.isLt; split_ifs <;> omega⟩
    have hne0 : (D.1.1.1.symm y').val ≠ 0 := fun h => by
      have h0 : D.1.1.1.symm y' = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
      have := congrArg (fun x => (D.1.1.1 x).val) h0
      simp only [Equiv.apply_symm_apply] at this
      dsimp only [y', u] at this; split_ifs at this <;> omega
    ⟨(D.1.1.1.symm y').val - 1, by have := (D.1.1.1.symm y').isLt; omega⟩
  have hleft : Function.LeftInverse invF toF := by
    intro i
    let v := (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
    have hv_lt : v < n + 1 := (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt
    have hne : v ≠ u := fun h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
    have hto : toF i = ⟨if v < u then v else v - 1, by split_ifs <;> omega⟩ := rfl
    rw [hto]; dsimp only [invF]
    apply Fin.ext; dsimp only
    have hy' : (⟨if (if v < u then v else v - 1) < u then (if v < u then v else v - 1)
        else (if v < u then v else v - 1) + 1, by split_ifs <;> omega⟩ : Fin (n + 1)) =
        D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := Fin.ext (by dsimp only [v]; split_ifs <;> omega)
    have h1 := congrArg (fun x => (D.1.1.1.symm x).val - 1) hy'
    rw [Equiv.symm_apply_apply] at h1
    exact h1.trans (by dsimp only; omega)
  have hright : Function.RightInverse invF toF := by
    intro y
    let y' : Fin (n + 1) := ⟨if y.val < u then y.val else y.val + 1, by have := y.isLt; split_ifs <;> omega⟩
    have hne0 : (D.1.1.1.symm y').val ≠ 0 := fun h => by
      have h0 : D.1.1.1.symm y' = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
      have := congrArg (fun x => (D.1.1.1 x).val) h0
      simp only [Equiv.apply_symm_apply] at this
      dsimp only [y', u] at this; split_ifs at this <;> omega
    have h1 : (D.1.1.1 ⟨(invF y).val + 1, Nat.succ_lt_succ (invF y).isLt⟩).val =
        if y.val < u then y.val else y.val + 1 := by
      have hsub : (⟨(invF y).val + 1, Nat.succ_lt_succ (invF y).isLt⟩ : Fin (n + 1)) = D.1.1.1.symm y' := by
        apply Fin.ext; dsimp only [invF, y'] at hne0 ⊢; omega
      rw [hsub, Equiv.apply_symm_apply]
    apply Fin.ext; dsimp only [toF]
    split_ifs at h1 ⊢ <;> omega
  let p : Equiv.Perm (Fin n) := ⟨toF, invF, hleft, hright⟩
  let k' : Fin (n + 1) := ⟨D.1.1.2.val, by omega⟩
  have hp_ord : ∀ a b : Fin n, (p a).val < (p b).val ↔
      (D.1.1.1 ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩).val < (D.1.1.1 ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩).val := by
    intro a b; dsimp only [p, Equiv.coe_fn_mk, toF]
    have ha : (D.1.1.1 ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩).val ≠ u := fun h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
    have hb : (D.1.1.1 ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩).val ≠ u := fun h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
    split_ifs <;> omega
  have hp_red : ∀ a : Fin n, (p a).val < k'.val ↔ (D.1.1.1 ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩).val < D.1.1.2.val := by
    intro a; dsimp only [p, Equiv.coe_fn_mk, toF, k']
    have ha : (D.1.1.1 ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩).val ≠ u := fun h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
    split_ifs <;> omega
  have h1324 : Avoids1324 p := fun i j l m hij hjl hlm ⟨h1, h2, h3⟩ =>
    D.1.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl)) (Fin.lt_def.mpr (Nat.succ_lt_succ hlm))
      ⟨(hp_ord i l).mp h1, (hp_ord l j).mp h2, (hp_ord j m).mp h3⟩
  have h132 : Avoids132 p (fun i => (p i).val < k'.val) := fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
    D.1.2.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl))
      ((hp_red i).mp hi) ((hp_red j).mp hj) ((hp_red l).mp hl)
      ⟨(hp_ord i l).mp h1, (hp_ord l j).mp h2⟩
  have h213 : Avoids213 p (fun i => k'.val ≤ (p i).val) := fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
    D.1.2.2.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl))
      (Nat.le_of_not_lt (mt (hp_red i).mpr (Nat.not_lt.mpr hi))) (Nat.le_of_not_lt (mt (hp_red j).mpr (Nat.not_lt.mpr hj))) (Nat.le_of_not_lt (mt (hp_red l).mpr (Nat.not_lt.mpr hl)))
      ⟨(hp_ord j i).mp h1, (hp_ord i l).mp h2⟩
  exact (⟨(p, k'), h1324, h132, h213⟩, u)

lemma deleteBlueLeft_mem {n : ℕ} (D : DominoBlue n) :
    (deleteBlueLeft D).2 ∈ validBlueSet (deleteBlueLeft D).1 := by
  simp only [validBlueSet, Finset.mem_filter, Finset.mem_range, isValidBlueHeight]
  have hu_lt : (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < n + 1 := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).isLt
  refine ⟨hu_lt, D.2, Nat.le_of_lt_succ hu_lt, fun i j hij hi_b hi_u hu_j => ?_⟩
  set u := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val
  have hpi : ((deleteBlueLeft D).1.1.1 i).val =
      if (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < u
      then (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
      else (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 := rfl
  have hpj : ((deleteBlueLeft D).1.1.1 j).val =
      if (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val < u
      then (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val
      else (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val - 1 := rfl
  have hi_ne : (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ u := fun h => by
    have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
  have hj_ne : (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ u := fun h => by
    have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
  rw [hpi] at hi_b hi_u; rw [hpj] at hu_j
  have hu_eq : (deleteBlueLeft D).2 = u := rfl
  rw [hu_eq] at hi_u hu_j
  have h1 : (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < u := by split_ifs at hi_u <;> omega
  have h2 : u < (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by split_ifs at hu_j <;> omega
  have hi_b' : D.1.1.2.val ≤ (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val := by
    have hk : (deleteBlueLeft D).1.1.2.val = D.1.1.2.val := rfl
    rw [hk] at hi_b; by_cases hc : (D.1.1.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < u <;> simp only [hc, ↓reduceIte] at hi_b <;> omega
  exact D.1.2.2.2 ⟨0, Nat.zero_lt_succ n⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.lt_def.mpr (Nat.zero_lt_succ _)) (Fin.lt_def.mpr (Nat.succ_lt_succ hij))
    D.2 hi_b' (by omega) ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩

lemma insertBlueLeft_deleteBlueLeft {n : ℕ} (D : DominoBlue n) :
    insertBlueLeft (deleteBlueLeft D).1 (deleteBlueLeft D).2 (deleteBlueLeft_mem D) = D := by
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · ext i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [hi]; simp [insertBlueLeft, deleteBlueLeft]
    · set j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi : i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi]; simp only [insertBlueLeft, deleteBlueLeft, Equiv.coe_fn_mk, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      set u := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val
      set v := (D.1.1.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val
      have hne : v ≠ u := fun h => by
        have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); simp at this
      split_ifs <;> omega
  · apply Fin.ext; rfl

lemma deleteBlueLeft_insertBlueLeft {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D') :
    deleteBlueLeft (insertBlueLeft D' u hu) = (D', u) := by
  have huv : isValidBlueHeight D' u := (Finset.mem_filter.mp hu).2
  apply Prod.ext
  · apply Subtype.ext; apply Prod.ext
    · ext i
      simp only [deleteBlueLeft, insertBlueLeft, Equiv.coe_fn_mk, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      simp only [Fin.eta]; split_ifs <;> omega
    · apply Fin.ext; rfl
  · simp [deleteBlueLeft, insertBlueLeft]

lemma sum_X_pow_rank (S : Finset ℕ) :
    (∑ u ∈ S, (X : Polynomial ℚ) ^ (S.filter (· ≤ u)).card) =
      ∑ j ∈ Finset.range S.card, (X : Polynomial ℚ) ^ (j + 1) := by
  let f : ℕ → ℕ := fun u => (S.filter (· ≤ u)).card - 1
  have hf_rank : ∀ u ∈ S, (S.filter (· ≤ u)).card = f u + 1 := fun u hu => by
    have hpos : 0 < (S.filter (· ≤ u)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_refl u⟩⟩
    dsimp only [f]; omega
  have hbij : ∀ u ∈ S, f u ∈ Finset.range S.card := fun u hu => by
    rw [Finset.mem_range]
    have hle := Finset.card_le_card (Finset.filter_subset (· ≤ u) S)
    have hpos : 0 < (S.filter (· ≤ u)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_refl u⟩⟩
    dsimp only [f]; omega
  have hinj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hc1 := hf_rank u₁ hu₁; have hc2 := hf_rank u₂ hu₂
    have hcard : (S.filter (· ≤ u₁)).card = (S.filter (· ≤ u₂)).card := by omega
    rcases lt_trichotomy u₁ u₂ with hlt | heq' | hgt
    · have hsub : S.filter (· ≤ u₁) ⊂ S.filter (· ≤ u₂) := by
        rw [Finset.ssubset_iff_of_subset (fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 hlt.le⟩)]
        exact ⟨u₂, Finset.mem_filter.mpr ⟨hu₂, le_refl u₂⟩, fun h => by
          have := (Finset.mem_filter.mp h).2; omega⟩
      have := Finset.card_lt_card hsub; omega
    · exact heq'
    · have hsub : S.filter (· ≤ u₂) ⊂ S.filter (· ≤ u₁) := by
        rw [Finset.ssubset_iff_of_subset (fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 hgt.le⟩)]
        exact ⟨u₁, Finset.mem_filter.mpr ⟨hu₁, le_refl u₁⟩, fun h => by
          have := (Finset.mem_filter.mp h).2; omega⟩
      have := Finset.card_lt_card hsub; omega
  have hsurj : Finset.image f S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩; exact hbij u hu
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← hsurj, Finset.sum_image hinj]
  apply Finset.sum_congr rfl; intro u hu
  rw [hf_rank u hu]


def mergeRed {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2) :
    DominoG (n + 1) := by
  let r1 := D1.1.2.val
  let r2 := D2.1.1.2.val
  let b1 := n1 - r1
  let b2 := n2 - r2
  let k := 1 + r1 + r2
  let v2 : ℕ := if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0
  have hv2_le_r2 : v2 ≤ r2 := by
    dsimp only [v2]
    split_ifs with h2
    · exact le_of_lt (D2.2 h2)
    · exact Nat.zero_le _
  have hr1_le : r1 ≤ n1 := Nat.le_of_lt_succ D1.1.2.isLt
  have hr2_le : r2 ≤ n2 := Nat.le_of_lt_succ D2.1.1.2.isLt
  have hk_le : k ≤ n + 1 := by omega
  let toF : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h0 : i.val = 0 then ⟨v2 + r1, by omega⟩
    else if h1 : i.val ≤ n1 then
      let v := (D1.1.1 ⟨i.val - 1, by omega⟩).val
      ⟨if v < r1 then v2 + v else k + b2 + (v - r1), by
        have := (D1.1.1 ⟨i.val - 1, by omega⟩).isLt; split_ifs <;> omega⟩
    else
      let v := (D2.1.1.1 ⟨i.val - 1 - n1, by have := i.isLt; omega⟩).val
      ⟨if v < v2 then v else if v < r2 then r1 + 1 + v else k + (v - r2), by
        have := (D2.1.1.1 ⟨i.val - 1 - n1, by have := i.isLt; omega⟩).isLt; split_ifs <;> omega⟩
  let invF : Fin (n + 1) → Fin (n + 1) := fun y =>
    if hy0 : y.val = v2 + r1 then ⟨0, Nat.zero_lt_succ n⟩
    else if hy1 : y.val < v2 then
      let j := D2.1.1.1.symm ⟨y.val, by omega⟩
      ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
    else if hy2 : y.val < v2 + r1 then
      let j := D1.1.1.symm ⟨y.val - v2, by omega⟩
      ⟨1 + j.val, by have := j.isLt; omega⟩
    else if hy3 : y.val < k then
      let j := D2.1.1.1.symm ⟨y.val - r1 - 1, by omega⟩
      ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
    else if hy4 : y.val < k + b2 then
      let j := D2.1.1.1.symm ⟨r2 + (y.val - k), by omega⟩
      ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
    else
      let j := D1.1.1.symm ⟨r1 + (y.val - (k + b2)), by have := y.isLt; omega⟩
      ⟨1 + j.val, by have := j.isLt; omega⟩
  have hleft : Function.LeftInverse invF toF := by
    intro i
    by_cases h0 : i.val = 0
    · have hto : toF i = ⟨v2 + r1, by omega⟩ := by simp only [toF, h0, ↓reduceDIte]
      rw [hto]; simp only [invF, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases h1 : i.val ≤ n1
      · let a : Fin n1 := ⟨i.val - 1, by omega⟩
        let v := (D1.1.1 a).val
        have hv_lt : v < n1 := (D1.1.1 a).isLt
        by_cases hvr : v < r1
        · have hto : toF i = ⟨v2 + v, by omega⟩ := by
            apply Fin.ext; simp only [toF, h0, h1, ↓reduceDIte, a, v, hvr, ↓reduceIte]
          rw [hto]
          have c0 : ¬ (v2 + v = v2 + r1) := by omega
          have c1 : ¬ (v2 + v < v2) := by omega
          have c2 : v2 + v < v2 + r1 := by omega
          simp only [invF, c0, c1, c2, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hfin : (⟨v2 + v - v2, by omega⟩ : Fin n1) = D1.1.1 a := Fin.ext (by dsimp only [v]; omega)
          rw [hfin, Equiv.symm_apply_apply]; dsimp only [a]; omega
        · have hto : toF i = ⟨k + b2 + (v - r1), by omega⟩ := by
            apply Fin.ext; simp only [toF, h0, h1, ↓reduceDIte, a, v, hvr, ↓reduceIte]
          rw [hto]
          have c0 : ¬ (k + b2 + (v - r1) = v2 + r1) := by omega
          have c1 : ¬ (k + b2 + (v - r1) < v2) := by omega
          have c2 : ¬ (k + b2 + (v - r1) < v2 + r1) := by omega
          have c3 : ¬ (k + b2 + (v - r1) < k) := by omega
          have c4 : ¬ (k + b2 + (v - r1) < k + b2) := by omega
          simp only [invF, c0, c1, c2, c3, c4, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hfin : (⟨r1 + (k + b2 + (v - r1) - (k + b2)), by omega⟩ : Fin n1) = D1.1.1 a := Fin.ext (by dsimp only [v]; omega)
          rw [hfin, Equiv.symm_apply_apply]; dsimp only [a]; omega
      · let a : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
        let v := (D2.1.1.1 a).val
        have hv_lt : v < n2 := (D2.1.1.1 a).isLt
        by_cases hv2 : v < v2
        · have hto : toF i = ⟨v, by omega⟩ := by
            apply Fin.ext; simp only [toF, h0, h1, ↓reduceDIte, a, v, hv2, ↓reduceIte]
          rw [hto]
          have c0 : ¬ (v = v2 + r1) := by omega
          simp only [invF, c0, hv2, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hfin : (⟨v, by omega⟩ : Fin n2) = D2.1.1.1 a := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply]; dsimp only [a]; omega
        · by_cases hvr : v < r2
          · have hto : toF i = ⟨r1 + 1 + v, by omega⟩ := by
              apply Fin.ext; simp only [toF, h0, h1, ↓reduceDIte, a, v, hv2, hvr, ↓reduceIte]
            rw [hto]
            have c0 : ¬ (r1 + 1 + v = v2 + r1) := by omega
            have c1 : ¬ (r1 + 1 + v < v2) := by omega
            have c2 : ¬ (r1 + 1 + v < v2 + r1) := by omega
            have c3 : r1 + 1 + v < k := by omega
            simp only [invF, c0, c1, c2, c3, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hfin : (⟨r1 + 1 + v - r1 - 1, by omega⟩ : Fin n2) = D2.1.1.1 a := Fin.ext (by dsimp only [v]; omega)
            rw [hfin, Equiv.symm_apply_apply]; dsimp only [a]; omega
          · have hto : toF i = ⟨k + (v - r2), by omega⟩ := by
              apply Fin.ext; simp only [toF, h0, h1, ↓reduceDIte, a, v, hv2, hvr, ↓reduceIte]
            rw [hto]
            have c0 : ¬ (k + (v - r2) = v2 + r1) := by omega
            have c1 : ¬ (k + (v - r2) < v2) := by omega
            have c2 : ¬ (k + (v - r2) < v2 + r1) := by omega
            have c3 : ¬ (k + (v - r2) < k) := by omega
            have c4 : k + (v - r2) < k + b2 := by omega
            simp only [invF, c0, c1, c2, c3, c4, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hfin : (⟨r2 + (k + (v - r2) - k), by omega⟩ : Fin n2) = D2.1.1.1 a := Fin.ext (by dsimp only [v]; omega)
            rw [hfin, Equiv.symm_apply_apply]; dsimp only [a]; omega
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy0 : y.val = v2 + r1
    · have hinv : invF y = ⟨0, Nat.zero_lt_succ n⟩ := by simp only [invF, hy0, ↓reduceDIte]
      rw [hinv]; simp only [toF, ↓reduceDIte]; exact Fin.ext hy0.symm
    · by_cases hy1 : y.val < v2
      · let j := D2.1.1.1.symm ⟨y.val, by omega⟩
        have hinv : invF y = ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩ := by
          simp only [invF, hy0, hy1, ↓reduceDIte, j]
        rw [hinv]
        have c0 : ¬ (n1 + 1 + j.val = 0) := by omega
        have c1 : ¬ (n1 + 1 + j.val ≤ n1) := by omega
        simp only [toF, c0, c1, ↓reduceDIte]
        apply Fin.ext; dsimp only
        have hsub : (⟨n1 + 1 + j.val - 1 - n1, by have := j.isLt; omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
        rw [hsub, Equiv.apply_symm_apply]; dsimp only [j]; simp [hy1]
      · by_cases hy2 : y.val < v2 + r1
        · let j := D1.1.1.symm ⟨y.val - v2, by omega⟩
          have hinv : invF y = ⟨1 + j.val, by have := j.isLt; omega⟩ := by
            simp only [invF, hy0, hy1, hy2, ↓reduceDIte, j]
          rw [hinv]
          have c0 : ¬ (1 + j.val = 0) := by omega
          have c1 : 1 + j.val ≤ n1 := by have := j.isLt; omega
          simp only [toF, c0, c1, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hsub : (⟨1 + j.val - 1, by have := j.isLt; omega⟩ : Fin n1) = j := Fin.ext (by dsimp only; omega)
          rw [hsub, Equiv.apply_symm_apply]; dsimp only [j]; split_ifs <;> omega
        · by_cases hy3 : y.val < k
          · let j := D2.1.1.1.symm ⟨y.val - r1 - 1, by omega⟩
            have hinv : invF y = ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩ := by
              simp only [invF, hy0, hy1, hy2, hy3, ↓reduceDIte, j]
            rw [hinv]
            have c0 : ¬ (n1 + 1 + j.val = 0) := by omega
            have c1 : ¬ (n1 + 1 + j.val ≤ n1) := by omega
            simp only [toF, c0, c1, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hsub : (⟨n1 + 1 + j.val - 1 - n1, by have := j.isLt; omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
            rw [hsub, Equiv.apply_symm_apply]; dsimp only [j]; split_ifs <;> omega
          · by_cases hy4 : y.val < k + b2
            · let j := D2.1.1.1.symm ⟨r2 + (y.val - k), by omega⟩
              have hinv : invF y = ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩ := by
                simp only [invF, hy0, hy1, hy2, hy3, hy4, ↓reduceDIte, j]
              rw [hinv]
              have c0 : ¬ (n1 + 1 + j.val = 0) := by omega
              have c1 : ¬ (n1 + 1 + j.val ≤ n1) := by omega
              simp only [toF, c0, c1, ↓reduceDIte]
              apply Fin.ext; dsimp only
              have hsub : (⟨n1 + 1 + j.val - 1 - n1, by have := j.isLt; omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
              rw [hsub, Equiv.apply_symm_apply]; dsimp only [j]; split_ifs <;> omega
            · let j := D1.1.1.symm ⟨r1 + (y.val - (k + b2)), by have := y.isLt; omega⟩
              have hinv : invF y = ⟨1 + j.val, by have := j.isLt; omega⟩ := by
                simp only [invF, hy0, hy1, hy2, hy3, hy4, ↓reduceDIte, j]
              rw [hinv]
              have c0 : ¬ (1 + j.val = 0) := by omega
              have c1 : 1 + j.val ≤ n1 := by have := j.isLt; omega
              simp only [toF, c0, c1, ↓reduceDIte]
              apply Fin.ext; dsimp only
              have hsub : (⟨1 + j.val - 1, by have := j.isLt; omega⟩ : Fin n1) = j := Fin.ext (by dsimp only; omega)
              rw [hsub, Equiv.apply_symm_apply]; dsimp only [j]; split_ifs <;> omega
  let q : Equiv.Perm (Fin (n + 1)) := ⟨toF, invF, hleft, hright⟩
  let kf : Fin (n + 2) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  have hq0 : (q ⟨0, Nat.zero_lt_succ n⟩).val = v2 + r1 := by simp [q, toF]
  have hq1 : ∀ a : Fin n1,
      (q ⟨a.val + 1, by have := a.isLt; omega⟩).val =
        if (D1.1.1 a).val < r1 then v2 + (D1.1.1 a).val else k + b2 + ((D1.1.1 a).val - r1) := by
    intro a; simp [q, toF, show a.val + 1 ≤ n1 by have := a.isLt; omega]
  have hq2 : ∀ a : Fin n2,
      (q ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val =
        if (D2.1.1.1 a).val < v2 then (D2.1.1.1 a).val
        else if (D2.1.1.1 a).val < r2 then r1 + 1 + (D2.1.1.1 a).val
        else k + ((D2.1.1.1 a).val - r2) := by
    intro a
    have hne : n1 + 1 + a.val ≠ 0 := by omega
    have hgt : ¬ (n1 + 1 + a.val ≤ n1) := by omega
    simp only [q, Equiv.coe_fn_mk, toF, hne, hgt, ↓reduceDIte]
    have hsub : (⟨n1 + 1 + a.val - 1 - n1, by have := a.isLt; omega⟩ : Fin n2) = a := Fin.ext (by dsimp only; omega)
    rw [hsub]
  have hD2_inc : ∀ a b : Fin n2, a < b → v2 ≤ (D2.1.1.1 a).val → (D2.1.1.1 a).val < r2 →
      v2 ≤ (D2.1.1.1 b).val → (D2.1.1.1 b).val < r2 → (D2.1.1.1 a).val < (D2.1.1.1 b).val := by
    intro a b hab ha1 ha2 hb1 hb2
    have h2 : 0 < n2 := Nat.pos_of_ne_zero (by have := a.isLt; omega)
    have hv2_eq : v2 = (D2.1.1.1 ⟨0, h2⟩).val := by simp [v2, h2]
    by_contra hge; push Not at hge
    have hlt : (D2.1.1.1 b).val < (D2.1.1.1 a).val :=
      lt_of_le_of_ne hge (fun h => ne_of_lt hab (D2.1.1.1.injective (Fin.ext h.symm)))
    have ha0 : ⟨0, h2⟩ < a := by
      by_contra h0; push Not at h0
      have ha_eq : a = ⟨0, h2⟩ := Fin.ext (by have : a.val ≤ 0 := h0; dsimp only; omega)
      rw [ha_eq, ← hv2_eq] at hlt; omega
    have h0_lt_b : (D2.1.1.1 ⟨0, h2⟩).val < (D2.1.1.1 b).val :=
      lt_of_le_of_ne (hv2_eq ▸ hb1) (fun h => by
        have hinj := congrArg Fin.val (D2.1.1.1.injective (Fin.ext h))
        have h0b : (0 : ℕ) < b.val := lt_trans ha0 hab
        dsimp only at hinj; omega)
    exact D2.1.2.2.1 ⟨0, h2⟩ a b ha0 hab (D2.2 h2) ha2 hb2 ⟨Fin.lt_def.mpr h0_lt_b, Fin.lt_def.mpr hlt⟩
  have h132 : Avoids132 q (fun i => (q i).val < kf.val) := by
    intro i j l hij hjl hi hj hl ⟨h1, h2⟩
    rw [Fin.lt_def] at h1 h2
    have h_i_lt_j : i.val < j.val := hij; have h_j_lt_l : j.val < l.val := hjl
    by_cases hl1 : l.val ≤ n1
    ·
      have hj1 : j.val ≤ n1 := by omega
      let j' : Fin n1 := ⟨j.val - 1, by omega⟩
      let l' : Fin n1 := ⟨l.val - 1, by omega⟩
      have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      have hl_eq : l = ⟨l'.val + 1, by omega⟩ := Fin.ext (by dsimp [l']; omega)
      rw [hj_eq, hq1] at hj h2; rw [hl_eq, hq1] at hl h1 h2
      dsimp only [kf] at hj hl
      have hjr : (D1.1.1 j').val < r1 := by split_ifs at hj <;> omega
      have hlr : (D1.1.1 l').val < r1 := by split_ifs at hl <;> omega
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        rw [hi_eq, hq0] at h1; simp only [hlr, ↓reduceIte] at h1; omega
      · let i' : Fin n1 := ⟨i.val - 1, by omega⟩
        have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
        rw [hi_eq, hq1] at hi h1; dsimp only [kf] at hi
        have hir : (D1.1.1 i').val < r1 := by split_ifs at hi <;> omega
        simp only [hir, hjr, hlr, ↓reduceIte] at h1 h2
        exact D1.2.2.1 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega))
          hir hjr hlr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    ·
      let l' : Fin n2 := ⟨l.val - 1 - n1, by have := l.isLt; omega⟩
      have hl_eq : l = ⟨n1 + 1 + l'.val, by have := l'.isLt; omega⟩ := Fin.ext (by dsimp [l']; omega)
      rw [hl_eq, hq2] at hl h1 h2; dsimp only [kf] at hl
      have hlr : (D2.1.1.1 l').val < r2 := by split_ifs at hl <;> omega
      by_cases hj1 : j.val ≤ n1
      ·
        let j' : Fin n1 := ⟨j.val - 1, by omega⟩
        have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
        rw [hj_eq, hq1] at hj h2; dsimp only [kf] at hj
        have hjr : (D1.1.1 j').val < r1 := by split_ifs at hj <;> omega
        simp only [hjr, ↓reduceIte] at h2
        have hl_lt_v2 : (D2.1.1.1 l').val < v2 := by split_ifs at h2 <;> omega
        simp only [hl_lt_v2, ↓reduceIte] at h1
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
          rw [hi_eq, hq0] at h1; omega
        · let i' : Fin n1 := ⟨i.val - 1, by omega⟩
          have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
          rw [hi_eq, hq1] at hi h1; dsimp only [kf] at hi
          have hir : (D1.1.1 i').val < r1 := by split_ifs at hi <;> omega
          simp only [hir, ↓reduceIte] at h1; omega
      ·
        let j' : Fin n2 := ⟨j.val - 1 - n1, by have := j.isLt; omega⟩
        have hj_eq : j = ⟨n1 + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
        rw [hj_eq, hq2] at hj h2; dsimp only [kf] at hj
        have hjr : (D2.1.1.1 j').val < r2 := by split_ifs at hj <;> omega
        have hj'_lt_l' : j' < l' := Fin.lt_def.mpr (by dsimp [j', l']; omega)
        by_cases hi1 : i.val ≤ n1
        ·
          have hi_ge_v2 : v2 ≤ (q i).val := by
            by_cases hi0 : i.val = 0
            · have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0; rw [this, hq0]; omega
            · let i' : Fin n1 := ⟨i.val - 1, by omega⟩
              have : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
              rw [this, hq1] at hi ⊢; dsimp only [kf] at hi; split_ifs at hi ⊢ <;> omega
          have hl_ge_v2 : v2 ≤ (D2.1.1.1 l').val := by split_ifs at h1 <;> omega
          have hj_ge_v2 : v2 ≤ (D2.1.1.1 j').val := by
            have hlt_l : v2 ≤ (q l).val := by rw [hl_eq, hq2]; split_ifs <;> omega
            split_ifs at h2 <;> omega
          have hinc := hD2_inc j' l' hj'_lt_l' hj_ge_v2 hjr hl_ge_v2 hlr
          have hn1 : ¬ (D2.1.1.1 j').val < v2 := by omega
          have hn2 : ¬ (D2.1.1.1 l').val < v2 := by omega
          simp only [hn1, hn2, hjr, hlr, ↓reduceIte] at h2; omega
        ·
          let i' : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
          have hi_eq : i = ⟨n1 + 1 + i'.val, by have := i'.isLt; omega⟩ := Fin.ext (by dsimp [i']; omega)
          rw [hi_eq, hq2] at hi h1; dsimp only [kf] at hi
          have hir : (D2.1.1.1 i').val < r2 := by split_ifs at hi <;> omega
          have h1' : (D2.1.1.1 i').val < (D2.1.1.1 l').val := by
            split_ifs at h1 <;> omega
          have h2' : (D2.1.1.1 l').val < (D2.1.1.1 j').val := by
            split_ifs at h2 <;> omega
          exact D2.1.2.2.1 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; omega)) hj'_lt_l' hir hjr hlr ⟨Fin.lt_def.mpr h1', Fin.lt_def.mpr h2'⟩
  have h213 : Avoids213 q (fun i => kf.val ≤ (q i).val) := by
    intro i j l hij hjl hi hj hl ⟨h1, h2⟩
    rw [Fin.lt_def] at h1 h2
    have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this, hq0] at hi; dsimp [kf] at hi; omega
    have h_i_lt_j : i.val < j.val := hij; have h_j_lt_l : j.val < l.val := hjl
    by_cases hi1 : i.val ≤ n1
    · let i' : Fin n1 := ⟨i.val - 1, by omega⟩
      have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
      rw [hi_eq, hq1] at hi h1 h2; dsimp only [kf] at hi
      have hib : r1 ≤ (D1.1.1 i').val := by split_ifs at hi <;> omega
      have hni : ¬ (D1.1.1 i').val < r1 := by omega
      simp only [hni, ↓reduceIte] at h1 h2
      have hl1 : l.val ≤ n1 := by
        by_contra hgt
        let l' : Fin n2 := ⟨l.val - 1 - n1, by have := l.isLt; omega⟩
        have hl_eq : l = ⟨n1 + 1 + l'.val, by have := l'.isLt; omega⟩ := Fin.ext (by dsimp [l']; omega)
        rw [hl_eq, hq2] at hl h2; dsimp only [kf] at hl
        have := (D2.1.1.1 l').isLt; split_ifs at hl h2 <;> omega
      let j' : Fin n1 := ⟨j.val - 1, by omega⟩
      let l' : Fin n1 := ⟨l.val - 1, by omega⟩
      have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      have hl_eq : l = ⟨l'.val + 1, by omega⟩ := Fin.ext (by dsimp [l']; omega)
      rw [hj_eq, hq1] at hj h1; rw [hl_eq, hq1] at hl h2; dsimp only [kf] at hj hl
      have hjb : r1 ≤ (D1.1.1 j').val := by split_ifs at hj <;> omega
      have hlb : r1 ≤ (D1.1.1 l').val := by split_ifs at hl <;> omega
      have hnj : ¬ (D1.1.1 j').val < r1 := by omega
      have hnl : ¬ (D1.1.1 l').val < r1 := by omega
      simp only [hnj, hnl, ↓reduceIte] at h1 h2
      exact D1.2.2.2 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega))
        hib hjb hlb ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · let i' : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
      let j' : Fin n2 := ⟨j.val - 1 - n1, by have := j.isLt; omega⟩
      let l' : Fin n2 := ⟨l.val - 1 - n1, by have := l.isLt; omega⟩
      have hi_eq : i = ⟨n1 + 1 + i'.val, by have := i'.isLt; omega⟩ := Fin.ext (by dsimp [i']; omega)
      have hj_eq : j = ⟨n1 + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
      have hl_eq : l = ⟨n1 + 1 + l'.val, by have := l'.isLt; omega⟩ := Fin.ext (by dsimp [l']; omega)
      rw [hi_eq, hq2] at hi h1 h2; rw [hj_eq, hq2] at hj h1; rw [hl_eq, hq2] at hl h2
      dsimp only [kf] at hi hj hl
      have hib : r2 ≤ (D2.1.1.1 i').val := by split_ifs at hi <;> omega
      have hjb : r2 ≤ (D2.1.1.1 j').val := by split_ifs at hj <;> omega
      have hlb : r2 ≤ (D2.1.1.1 l').val := by split_ifs at hl <;> omega
      have h1' : (D2.1.1.1 j').val < (D2.1.1.1 i').val := by split_ifs at h1 <;> omega
      have h2' : (D2.1.1.1 i').val < (D2.1.1.1 l').val := by split_ifs at h2 <;> omega
      exact D2.1.2.2.2 i' j' l' (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega))
        hib hjb hlb ⟨Fin.lt_def.mpr h1', Fin.lt_def.mpr h2'⟩
  have h1324 : Avoids1324 q := by
    refine avoids1324_of_no_interleaved_ascents q kf h132 h213 ?_
    intro i j l m hij hjl hlm hi hl hil hj hm hjm
    have h_ij : i.val < j.val := hij; have h_jl : j.val < l.val := hjl; have h_lm : l.val < m.val := hlm
    have hj0 : j.val ≠ 0 := by omega
    by_cases hj1 : j.val ≤ n1
    ·
      let j' : Fin n1 := ⟨j.val - 1, by omega⟩
      have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hj_eq, hq1] at hj hjm; dsimp only [kf] at hj
      have hjb : r1 ≤ (D1.1.1 j').val := by split_ifs at hj <;> omega
      have hnj : ¬ (D1.1.1 j').val < r1 := by omega
      simp only [hnj, ↓reduceIte] at hjm
      have hm1 : m.val ≤ n1 := by
        by_contra hgt
        let m' : Fin n2 := ⟨m.val - 1 - n1, by have := m.isLt; omega⟩
        have hm_eq : m = ⟨n1 + 1 + m'.val, by have := m'.isLt; omega⟩ := Fin.ext (by dsimp [m']; omega)
        rw [hm_eq, hq2] at hm hjm; dsimp only [kf] at hm
        have := (D2.1.1.1 m').isLt; split_ifs at hm hjm <;> omega
      let l' : Fin n1 := ⟨l.val - 1, by omega⟩
      let m' : Fin n1 := ⟨m.val - 1, by omega⟩
      have hl_eq : l = ⟨l'.val + 1, by omega⟩ := Fin.ext (by dsimp [l']; omega)
      have hm_eq : m = ⟨m'.val + 1, by omega⟩ := Fin.ext (by dsimp [m']; omega)
      rw [hl_eq, hq1] at hl hil; rw [hm_eq, hq1] at hm hjm; dsimp only [kf] at hl hm
      have hlr : (D1.1.1 l').val < r1 := by split_ifs at hl <;> omega
      have hmb : r1 ≤ (D1.1.1 m').val := by split_ifs at hm <;> omega
      have hnm : ¬ (D1.1.1 m').val < r1 := by omega
      simp only [hlr, ↓reduceIte] at hil; simp only [hnm, ↓reduceIte] at hjm
      have hi0 : i.val ≠ 0 := by
        intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this, hq0] at hil; omega
      let i' : Fin n1 := ⟨i.val - 1, by omega⟩
      have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
      rw [hi_eq, hq1] at hi hil; dsimp only [kf] at hi
      have hir : (D1.1.1 i').val < r1 := by split_ifs at hi <;> omega
      simp only [hir, ↓reduceIte] at hil
      exact D1.2.1 i' j' l' m'
        (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega)) (Fin.lt_def.mpr (by dsimp [l', m']; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (lt_of_lt_of_le hlr hjb), Fin.lt_def.mpr (by omega)⟩
    ·
      let j' : Fin n2 := ⟨j.val - 1 - n1, by have := j.isLt; omega⟩
      let l' : Fin n2 := ⟨l.val - 1 - n1, by have := l.isLt; omega⟩
      let m' : Fin n2 := ⟨m.val - 1 - n1, by have := m.isLt; omega⟩
      have hj_eq : j = ⟨n1 + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
      have hl_eq : l = ⟨n1 + 1 + l'.val, by have := l'.isLt; omega⟩ := Fin.ext (by dsimp [l']; omega)
      have hm_eq : m = ⟨n1 + 1 + m'.val, by have := m'.isLt; omega⟩ := Fin.ext (by dsimp [m']; omega)
      rw [hj_eq, hq2] at hj hjm; rw [hl_eq, hq2] at hl hil; rw [hm_eq, hq2] at hm hjm
      dsimp only [kf] at hj hl hm
      have hjb : r2 ≤ (D2.1.1.1 j').val := by split_ifs at hj <;> omega
      have hlr : (D2.1.1.1 l').val < r2 := by split_ifs at hl <;> omega
      have hmb : r2 ≤ (D2.1.1.1 m').val := by split_ifs at hm <;> omega
      have hjm' : (D2.1.1.1 j').val < (D2.1.1.1 m').val := by split_ifs at hjm <;> omega
      by_cases hi1 : i.val ≤ n1
      ·
        have hi_ge_v2 : v2 ≤ (q i).val := by
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0; rw [this, hq0]; omega
          · let i' : Fin n1 := ⟨i.val - 1, by omega⟩
            have : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
            rw [this, hq1] at hi ⊢; dsimp only [kf] at hi; split_ifs at hi ⊢ <;> omega
        have hl_ge_v2 : v2 ≤ (D2.1.1.1 l').val := by split_ifs at hil <;> omega
        have h2 : 0 < n2 := Nat.pos_of_ne_zero (by have := j'.isLt; omega)
        have hv2_eq : v2 = (D2.1.1.1 ⟨0, h2⟩).val := by simp [v2, h2]
        have hj'_pos : (⟨0, h2⟩ : Fin n2) < j' := by
          by_contra h0; push Not at h0
          have hj0' : j' = ⟨0, h2⟩ := Fin.ext (by have : j'.val ≤ 0 := h0; dsimp only; omega)
          have := D2.2 h2; rw [← hj0'] at this; omega
        have hl'_ne0 : (⟨0, h2⟩ : Fin n2) ≠ l' := fun h => by
          have h0l : 0 < l'.val := lt_trans hj'_pos (Fin.lt_def.mpr (by dsimp [j', l']; omega))
          have hval := congrArg Fin.val h; dsimp only at hval; omega
        have hv2_lt_l' : (D2.1.1.1 ⟨0, h2⟩).val < (D2.1.1.1 l').val :=
          lt_of_le_of_ne (hv2_eq ▸ hl_ge_v2) (fun h => hl'_ne0 (D2.1.1.1.injective (Fin.ext h)))
        exact D2.1.2.1 ⟨0, h2⟩ j' l' m' hj'_pos
          (Fin.lt_def.mpr (by dsimp [j', l']; omega)) (Fin.lt_def.mpr (by dsimp [l', m']; omega))
          ⟨Fin.lt_def.mpr hv2_lt_l', Fin.lt_def.mpr (lt_of_lt_of_le hlr hjb), Fin.lt_def.mpr hjm'⟩
      · let i' : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
        have hi_eq : i = ⟨n1 + 1 + i'.val, by have := i'.isLt; omega⟩ := Fin.ext (by dsimp [i']; omega)
        rw [hi_eq, hq2] at hi hil; dsimp only [kf] at hi
        have hir : (D2.1.1.1 i').val < r2 := by split_ifs at hi <;> omega
        have hil' : (D2.1.1.1 i').val < (D2.1.1.1 l').val := by split_ifs at hil <;> omega
        exact D2.1.2.1 i' j' l' m'
          (Fin.lt_def.mpr (by dsimp [i', j']; omega)) (Fin.lt_def.mpr (by dsimp [j', l']; omega)) (Fin.lt_def.mpr (by dsimp [l', m']; omega))
          ⟨Fin.lt_def.mpr hil', Fin.lt_def.mpr (lt_of_lt_of_le hlr hjb), Fin.lt_def.mpr hjm'⟩
  exact ⟨⟨(q, kf), h1324, h132, h213⟩, fun _ => by rw [hq0]; dsimp [kf]; omega⟩

lemma extraSlots_mergeRed {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2) :
    extraSlots (mergeRed hsum D1 D2).1 = extraSlots D1 + extraSlots D2.1 := by
  let r1 := D1.1.2.val; let r2 := D2.1.1.2.val
  let b1 := n1 - r1; let b2 := n2 - r2; let k := 1 + r1 + r2
  have hr1 : r1 ≤ n1 := Nat.le_of_lt_succ D1.1.2.isLt
  have hr2 : r2 ≤ n2 := Nat.le_of_lt_succ D2.1.1.2.isLt
  set D := (mergeRed hsum D1 D2).1
  have hkD : D.1.2.val = k := rfl
  have hq0 : (D.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < k := (mergeRed hsum D1 D2).2 (Nat.zero_lt_succ n)
  have hq1 : ∀ a : Fin n1,
      (D.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val =
        if (D1.1.1 a).val < r1 then (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + (D1.1.1 a).val
        else k + b2 + ((D1.1.1 a).val - r1) := by
    intro a
    simp only [D, mergeRed, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, show a.val + 1 ≤ n1 by have := a.isLt; omega]
    have hsub : (⟨a.val + 1 - 1, by have := a.isLt; omega⟩ : Fin n1) = a := Fin.ext (by dsimp only; omega)
    rw [hsub]
  have hq2 : ∀ a : Fin n2,
      (D.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val =
        let v2 := if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0
        if (D2.1.1.1 a).val < v2 then (D2.1.1.1 a).val
        else if (D2.1.1.1 a).val < r2 then r1 + 1 + (D2.1.1.1 a).val
        else k + ((D2.1.1.1 a).val - r2) := by
    intro a
    have hne : n1 + 1 + a.val ≠ 0 := by omega
    have hgt : ¬ (n1 + 1 + a.val ≤ n1) := by omega
    simp only [D, mergeRed, Equiv.coe_fn_mk, hne, hgt, ↓reduceDIte]
    have hsub : (⟨n1 + 1 + a.val - 1 - n1, by have := a.isLt; omega⟩ : Fin n2) = a := Fin.ext (by dsimp only; omega)
    rw [hsub]
  let S2 := (extraBlueSet D).filter (fun u => u < k + b2)
  let S1 := (extraBlueSet D).filter (fun u => k + b2 ≤ u)
  have hdisj : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hunion : S2 ∪ S1 = extraBlueSet D := by
    ext u; simp only [S2, S1, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge u (k + b2) with hlt | hge
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, hge⟩
  have hS1_card : S1.card = extraSlots D1 := by
    unfold extraSlots
    apply Finset.card_bij (fun u _ => r1 + (u - (k + b2)))
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_ge⟩
      rcases Finset.mem_filter.mp huE with ⟨hu_lt, hku, _, hall⟩
      rw [Finset.mem_range] at hu_lt
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
        fun i j hij hi_b hi_u hu_j => ?_⟩
      have hqi := hq1 i; have hqj := hq1 j
      have hni : ¬ (D1.1.1 i).val < r1 := by omega
      have hnj : ¬ (D1.1.1 j).val < r1 := by omega
      simp only [hni, hnj, ↓reduceIte] at hqi hqj
      exact hall ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (by rw [hkD, hqi]; omega) (by rw [hqi]; omega) (by rw [hqj]; omega)
    · intro u₁ hu₁ u₂ hu₂ h
      have g1 := (Finset.mem_filter.mp hu₁).2; have g2 := (Finset.mem_filter.mp hu₂).2; omega
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_lt, hrv, _, hall1⟩
      rw [Finset.mem_range] at hv_lt
      refine ⟨k + b2 + (v - r1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [hkD]; omega, by omega, fun i j hij hi_b hi_u hu_j => ?_⟩,
        by omega⟩, by omega⟩
      have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this] at hi_b; rw [hkD] at hi_b; omega
      have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
      have hj1 : j.val ≤ n1 := by
        by_contra hgt
        let j' : Fin n2 := ⟨j.val - 1 - n1, by have := j.isLt; omega⟩
        have hj_eq : j = ⟨n1 + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
        rw [hj_eq, hq2] at hu_j
        have := (D2.1.1.1 j').isLt; dsimp only at hu_j; split_ifs at hu_j <;> omega
      have hi1 : i.val ≤ n1 := by have : i.val < j.val := hij; omega
      let i' : Fin n1 := ⟨i.val - 1, by omega⟩
      let j' : Fin n1 := ⟨j.val - 1, by omega⟩
      have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
      have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hi_eq, hq1] at hi_b hi_u; rw [hj_eq, hq1] at hu_j; rw [hkD] at hi_b
      have hi_b' : r1 ≤ (D1.1.1 i').val := by
        have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
          split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
        by_cases hc : (D1.1.1 i').val < r1
        · simp only [hc, ↓reduceIte] at hi_b; omega
        · omega
      have hni : ¬ (D1.1.1 i').val < r1 := by omega
      simp only [hni, ↓reduceIte] at hi_u
      have hj_b' : r1 ≤ (D1.1.1 j').val := by
        have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
          split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
        by_cases hc : (D1.1.1 j').val < r1
        · simp only [hc, ↓reduceIte] at hu_j; omega
        · omega
      have hnj : ¬ (D1.1.1 j').val < r1 := by omega
      simp only [hnj, ↓reduceIte] at hu_j
      exact hall1 i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
        hi_b' (by omega) (by omega)
  have hS2_card : S2.card = extraSlots D2.1 := by
    unfold extraSlots
    apply Finset.card_bij (fun u _ => r2 + (u - k))
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_lt_kb⟩
      rcases Finset.mem_filter.mp huE with ⟨hu_lt, hku, _, hall⟩
      rw [hkD] at hku
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
        fun i j hij hi_b hi_u hu_j => ?_⟩
      have hqi := hq2 i; have hqj := hq2 j
      have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
        split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
      have hni1 : ¬ (D2.1.1.1 i).val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hni2 : ¬ (D2.1.1.1 i).val < r2 := by omega
      have hnj1 : ¬ (D2.1.1.1 j).val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hnj2 : ¬ (D2.1.1.1 j).val < r2 := by omega
      dsimp only at hqi hqj; simp only [hni1, hni2, hnj1, hnj2, ↓reduceIte] at hqi hqj
      exact hall ⟨n1 + 1 + i.val, by have := i.isLt; omega⟩ ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
        (by rw [hkD, hqi]; omega) (by rw [hqi]; omega) (by rw [hqj]; omega)
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2.1
      rw [hkD] at h1 h2; omega
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_lt, hrv, _, hall2⟩
      rw [Finset.mem_range] at hv_lt
      refine ⟨k + (v - r2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [hkD]; omega, by omega, fun i j hij hi_b hi_u hu_j => ?_⟩,
        by omega⟩, by omega⟩
      have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this] at hi_b; rw [hkD] at hi_b; omega
      have hi2 : ¬ (i.val ≤ n1) := by
        intro hle
        let i' : Fin n1 := ⟨i.val - 1, by omega⟩
        have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
        rw [hi_eq, hq1] at hi_b hi_u; rw [hkD] at hi_b
        have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
          split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
        by_cases hc : (D1.1.1 i').val < r1
        · simp only [hc, ↓reduceIte] at hi_b; omega
        · simp only [hc, ↓reduceIte] at hi_u; omega
      have hj2 : ¬ (j.val ≤ n1) := by have : i.val < j.val := hij; omega
      let i' : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
      let j' : Fin n2 := ⟨j.val - 1 - n1, by have := j.isLt; omega⟩
      have hi_eq : i = ⟨n1 + 1 + i'.val, by have := i'.isLt; omega⟩ := Fin.ext (by dsimp [i']; omega)
      have hj_eq : j = ⟨n1 + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hi_eq, hq2] at hi_b hi_u; rw [hj_eq, hq2] at hu_j; rw [hkD] at hi_b
      dsimp only at hi_b hi_u hu_j
      have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
        split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
      have hi_b' : r2 ≤ (D2.1.1.1 i').val := by split_ifs at hi_b <;> omega
      have hj_b' : r2 ≤ (D2.1.1.1 j').val := by split_ifs at hu_j <;> omega
      have hni1 : ¬ (D2.1.1.1 i').val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hni2 : ¬ (D2.1.1.1 i').val < r2 := by omega
      have hnj1 : ¬ (D2.1.1.1 j').val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hnj2 : ¬ (D2.1.1.1 j').val < r2 := by omega
      simp only [hni1, hni2, ↓reduceIte] at hi_u; simp only [hnj1, hnj2, ↓reduceIte] at hu_j
      exact hall2 i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
        hi_b' (by omega) (by omega)
  unfold extraSlots
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hS2_card, hS1_card, add_comm]
  rfl

def redSplitIdx {n : ℕ} (D : DominoG (n + 1)) : ℕ :=
  let v0 := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val
  let k := D.1.1.2.val
  let S := (Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧ v0 < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < k)
  if h : S.Nonempty then (S.min' h).val else n + 1

lemma redSplitIdx_mergeRed {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2) :
    redSplitIdx (mergeRed hsum D1 D2) = n1 + 1 := by
  unfold redSplitIdx
  set D := mergeRed hsum D1 D2
  have hq0 : (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val =
      (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val := by simp [D, mergeRed]
  have hkD : D.1.1.2.val = 1 + D1.1.2.val + D2.1.1.2.val := rfl
  by_cases h2 : 0 < n2
  · have hmem : (⟨n1 + 1, by omega⟩ : Fin (n + 1)) ∈
        (Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧
          (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < D.1.1.2.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq0, hkD, h2, ↓reduceDIte]
      have hv : (D.1.1.1 ⟨n1 + 1, by omega⟩).val = D1.1.2.val + 1 + (D2.1.1.1 ⟨0, h2⟩).val := by
        have hne : n1 + 1 ≠ 0 := by omega
        have hgt : ¬ (n1 + 1 ≤ n1) := by omega
        simp only [D, mergeRed, Equiv.coe_fn_mk, hne, hgt, ↓reduceDIte, h2]
        have hsub : (⟨n1 + 1 - 1 - n1, by omega⟩ : Fin n2) = ⟨0, h2⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub]
        have hlt := D2.2 h2
        simp [hlt]
      have hlt := D2.2 h2
      rw [hv]; omega
    have hne : ((Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧
        (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < D.1.1.2.val)).Nonempty :=
      ⟨_, hmem⟩
    simp only [hne, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.min'_le _ _ hmem
    · change (⟨n1 + 1, by omega⟩ : Fin (n + 1)) ≤ _; apply Finset.le_min'; intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hj0, hj_gt, hj_lt⟩
      rw [hq0] at hj_gt; rw [hkD] at hj_lt; simp only [h2, ↓reduceDIte] at hj_gt
      by_contra hlt_n1; push Not at hlt_n1
      have hj1 : j.val ≤ n1 := by have : j.val < n1 + 1 := hlt_n1; omega
      have hne0 : j.val ≠ 0 := by omega
      have hjv : (D.1.1.1 j).val =
          if (D1.1.1 ⟨j.val - 1, by omega⟩).val < D1.1.2.val
          then (D2.1.1.1 ⟨0, h2⟩).val + (D1.1.1 ⟨j.val - 1, by omega⟩).val
          else 1 + D1.1.2.val + D2.1.1.2.val + (n2 - D2.1.1.2.val) +
            ((D1.1.1 ⟨j.val - 1, by omega⟩).val - D1.1.2.val) := by
        simp only [D, mergeRed, Equiv.coe_fn_mk, hne0, hj1, h2, ↓reduceDIte]
      rw [hjv] at hj_gt hj_lt; split_ifs at hj_gt hj_lt <;> omega
  · have hn2 : n2 = 0 := by omega
    have hemp : ¬ ((Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧
        (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < D.1.1.2.val)).Nonempty := by
      rintro ⟨j, hj⟩
      rcases Finset.mem_filter.mp hj with ⟨_, hj0, hj_gt, hj_lt⟩
      rw [hq0] at hj_gt; rw [hkD] at hj_lt; simp only [h2, ↓reduceDIte, zero_add] at hj_gt
      have hj1 : j.val ≤ n1 := by have := j.isLt; omega
      have hne0 : j.val ≠ 0 := by omega
      have hr2 : D2.1.1.2.val = 0 := by have := D2.1.1.2.isLt; omega
      have hjv : (D.1.1.1 j).val =
          if (D1.1.1 ⟨j.val - 1, by omega⟩).val < D1.1.2.val
          then (D1.1.1 ⟨j.val - 1, by omega⟩).val
          else 1 + D1.1.2.val + ((D1.1.1 ⟨j.val - 1, by omega⟩).val - D1.1.2.val) := by
        simp only [D, mergeRed, Equiv.coe_fn_mk, hne0, hj1, ↓reduceDIte]
        split_ifs <;> omega
      rw [hjv] at hj_gt hj_lt; split_ifs at hj_gt hj_lt <;> omega
    simp only [hemp, ↓reduceDIte]; omega

lemma mergeRed_injective {n : ℕ} :
    ∀ {n1a n2a n1b n2b : ℕ} (ha : n1a + n2a = n) (hb : n1b + n2b = n)
      (D1a : Domino n1a) (D2a : DominoG n2a) (D1b : Domino n1b) (D2b : DominoG n2b),
      mergeRed ha D1a D2a = mergeRed hb D1b D2b →
      ∃ hn1 : n1a = n1b, ∃ hn2 : n2a = n2b,
        (hn1 ▸ D1a = D1b) ∧ (hn2 ▸ D2a = D2b) := by
  intro n1a n2a n1b n2b ha hb D1a D2a D1b D2b heq
  have hsp := congrArg redSplitIdx heq
  rw [redSplitIdx_mergeRed, redSplitIdx_mergeRed] at hsp
  have hn1 : n1a = n1b := by omega
  have hn2 : n2a = n2b := by omega
  subst hn1; subst hn2
  refine ⟨rfl, rfl, ?_, ?_⟩
  ·
    dsimp only
    have hq : (mergeRed ha D1a D2a).1.1.1 = (mergeRed hb D1b D2b).1.1.1 :=
      congrArg (fun d => d.1.1.1) heq
    have hk : (mergeRed ha D1a D2a).1.1.2.val = (mergeRed hb D1b D2b).1.1.2.val :=
      congrArg (fun d => d.1.1.2.val) heq
    have hr1_eq : D1a.1.2.val = D1b.1.2.val := by
      have hcnt : ∀ (D1 : Domino n1a) (D2 : DominoG n2a) (h : n1a + n2a = n),
          ((Finset.univ : Finset (Fin n1a)).filter (fun a =>
            ((mergeRed h D1 D2).1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < (mergeRed h D1 D2).1.1.2.val)).card =
          D1.1.2.val := by
        intro D1 D2 h
        have hpred : ∀ a : Fin n1a,
            ((mergeRed h D1 D2).1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < (mergeRed h D1 D2).1.1.2.val ↔
            (D1.1.1 a).val < D1.1.2.val := by
          intro a
          have hv2 : (if h2 : 0 < n2a then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ D2.1.1.2.val := by
            split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
          simp only [mergeRed, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, show a.val + 1 ≤ n1a by have := a.isLt; omega]
          have hsub : (⟨a.val + 1 - 1, by have := a.isLt; omega⟩ : Fin n1a) = a := Fin.ext (by dsimp only; omega)
          rw [hsub]
          by_cases hc : (D1.1.1 a).val < D1.1.2.val
          · simp only [hc, ↓reduceIte, iff_true]; omega
          · simp only [hc, ↓reduceIte, iff_false]; omega
        simp_rw [hpred]
        trans (Finset.range D1.1.2.val).card
        swap
        · exact Finset.card_range D1.1.2.val
        apply Finset.card_bij (fun a _ => (D1.1.1 a).val)
        · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h1; exact D1.1.1.injective (Fin.ext h1)
        · intro y hy
          have hylt : y < n1a := lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.le_of_lt_succ D1.1.2.isLt)
          refine ⟨D1.1.1.symm ⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hy]⟩, by simp⟩
      have c1 := hcnt D1a D2a ha; have c2 := hcnt D1b D2b hb
      rw [hq, hk] at c1; omega
    have hq0 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => (f ⟨0, Nat.zero_lt_succ n⟩).val) hq
    simp only [mergeRed, Equiv.coe_fn_mk, ↓reduceDIte] at hq0
    have hv2_eq : (if h2 : 0 < n2a then (D2a.1.1.1 ⟨0, h2⟩).val else 0) =
        (if h2 : 0 < n2a then (D2b.1.1.1 ⟨0, h2⟩).val else 0) := by omega
    have hr2_eq : D2a.1.1.2.val = D2b.1.1.2.val := by dsimp [mergeRed] at hk; omega
    apply Subtype.ext; apply Prod.ext
    · ext a
      have hqa := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => (f ⟨a.val + 1, by have := a.isLt; omega⟩).val) hq
      simp only [mergeRed, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, show a.val + 1 ≤ n1a by have := a.isLt; omega] at hqa
      have hsub : (⟨a.val + 1 - 1, by have := a.isLt; omega⟩ : Fin n1a) = a := Fin.ext (by dsimp only; omega)
      rw [hsub, hr1_eq, hr2_eq, hv2_eq] at hqa
      have hv2_le : (if h2 : 0 < n2a then (D2b.1.1.1 ⟨0, h2⟩).val else 0) ≤ D2b.1.1.2.val := by
        split_ifs with h2; exact le_of_lt (D2b.2 h2); exact Nat.zero_le _
      have hr1b := D1b.1.2.isLt; have hr2b := D2b.1.1.2.isLt
      have ha1 := (D1a.1.1 a).isLt; have hb1 := (D1b.1.1 a).isLt
      by_cases c1 : (D1a.1.1 a).val < D1b.1.2.val <;> by_cases c2 : (D1b.1.1 a).val < D1b.1.2.val <;>
        simp only [c1, c2, ↓reduceIte] at hqa <;> omega
    · exact Fin.ext hr1_eq
  ·
    dsimp only
    have hq : (mergeRed ha D1a D2a).1.1.1 = (mergeRed hb D1b D2b).1.1.1 :=
      congrArg (fun d => d.1.1.1) heq
    have hk : (mergeRed ha D1a D2a).1.1.2.val = (mergeRed hb D1b D2b).1.1.2.val :=
      congrArg (fun d => d.1.1.2.val) heq
    have hr1_eq : D1a.1.2.val = D1b.1.2.val := by
      have hcnt : ∀ (D1 : Domino n1a) (D2 : DominoG n2a) (h : n1a + n2a = n),
          ((Finset.univ : Finset (Fin n1a)).filter (fun a =>
            ((mergeRed h D1 D2).1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < (mergeRed h D1 D2).1.1.2.val)).card =
          D1.1.2.val := by
        intro D1 D2 h
        have hpred : ∀ a : Fin n1a,
            ((mergeRed h D1 D2).1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < (mergeRed h D1 D2).1.1.2.val ↔
            (D1.1.1 a).val < D1.1.2.val := by
          intro a
          have hv2 : (if h2 : 0 < n2a then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ D2.1.1.2.val := by
            split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
          simp only [mergeRed, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, show a.val + 1 ≤ n1a by have := a.isLt; omega]
          have hsub : (⟨a.val + 1 - 1, by have := a.isLt; omega⟩ : Fin n1a) = a := Fin.ext (by dsimp only; omega)
          rw [hsub]
          by_cases hc : (D1.1.1 a).val < D1.1.2.val
          · simp only [hc, ↓reduceIte, iff_true]; omega
          · simp only [hc, ↓reduceIte, iff_false]; omega
        simp_rw [hpred]
        trans (Finset.range D1.1.2.val).card
        swap
        · exact Finset.card_range D1.1.2.val
        apply Finset.card_bij (fun a _ => (D1.1.1 a).val)
        · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h1; exact D1.1.1.injective (Fin.ext h1)
        · intro y hy
          have hylt : y < n1a := lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.le_of_lt_succ D1.1.2.isLt)
          refine ⟨D1.1.1.symm ⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hy]⟩, by simp⟩
      have c1 := hcnt D1a D2a ha; have c2 := hcnt D1b D2b hb
      rw [hq, hk] at c1; omega
    have hq0 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => (f ⟨0, Nat.zero_lt_succ n⟩).val) hq
    simp only [mergeRed, Equiv.coe_fn_mk, ↓reduceDIte] at hq0
    have hv2_eq : (if h2 : 0 < n2a then (D2a.1.1.1 ⟨0, h2⟩).val else 0) =
        (if h2 : 0 < n2a then (D2b.1.1.1 ⟨0, h2⟩).val else 0) := by omega
    have hr2_eq : D2a.1.1.2.val = D2b.1.1.2.val := by dsimp [mergeRed] at hk; omega
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · ext a
      have hqa := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => (f ⟨n1a + 1 + a.val, by have := a.isLt; omega⟩).val) hq
      have hne : n1a + 1 + a.val ≠ 0 := by omega
      have hgt : ¬ (n1a + 1 + a.val ≤ n1a) := by omega
      simp only [mergeRed, Equiv.coe_fn_mk, hne, hgt, ↓reduceDIte] at hqa
      have hsub : (⟨n1a + 1 + a.val - 1 - n1a, by have := a.isLt; omega⟩ : Fin n2a) = a := Fin.ext (by dsimp only; omega)
      rw [hsub, hr1_eq, hr2_eq, hv2_eq] at hqa
      set v2b := if h2 : 0 < n2a then (D2b.1.1.1 ⟨0, h2⟩).val else 0
      have hv2_le : v2b ≤ D2b.1.1.2.val := by
        dsimp only [v2b]; split_ifs with h2; exact le_of_lt (D2b.2 h2); exact Nat.zero_le _
      have hr2b := D2b.1.1.2.isLt
      have ha2 := (D2a.1.1.1 a).isLt; have hb2 := (D2b.1.1.1 a).isLt
      by_cases c1 : (D2a.1.1.1 a).val < v2b <;> by_cases c2 : (D2b.1.1.1 a).val < v2b
      · simp only [c1, c2, ↓reduceIte] at hqa; exact hqa
      · by_cases d2 : (D2b.1.1.1 a).val < D2b.1.1.2.val <;> simp only [c1, c2, d2, ↓reduceIte] at hqa <;> omega
      · by_cases d1 : (D2a.1.1.1 a).val < D2b.1.1.2.val <;> simp only [c1, c2, d1, ↓reduceIte] at hqa <;> omega
      · by_cases d1 : (D2a.1.1.1 a).val < D2b.1.1.2.val <;> by_cases d2 : (D2b.1.1.1 a).val < D2b.1.1.2.val <;>
          simp only [c1, c2, d1, d2, ↓reduceIte] at hqa <;> omega
    · exact Fin.ext hr2_eq

lemma mergeRed_surjective {n : ℕ} (D : DominoG (n + 1)) :
    ∃ (n1 : Fin (n + 1)) (D1 : Domino n1.val) (D2 : DominoG (n - n1.val)),
      mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ n1.isLt)) D1 D2 = D := by
  set x1 := redSplitIdx D
  set v0 := (D.1.1.1 ⟨0, Nat.zero_lt_succ n⟩).val
  set k := D.1.1.2.val
  have hv0_lt_k : v0 < k := D.2 (Nat.zero_lt_succ n)
  have hx1_pos : 1 ≤ x1 := by
    dsimp only [x1, redSplitIdx]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
    · omega
  have hx1_le : x1 ≤ n + 1 := by
    dsimp only [x1, redSplitIdx]
    split_ifs with h
    · exact le_of_lt (Finset.min'_mem _ h |> fun _ => (Finset.min' _ h).isLt)
    · exact le_refl _
  let n1 : ℕ := x1 - 1
  let n2 : ℕ := n - n1
  have hn1_lt : n1 < n + 1 := by omega
  have hsum : n1 + n2 = n := by omega
  have hB1_red_lt : ∀ i : Fin (n + 1), 0 < i.val → i.val < x1 → (D.1.1.1 i).val < k → (D.1.1.1 i).val < v0 := by
    intro i hi0 hix hik
    have hne : (D.1.1.1 i).val ≠ v0 := fun h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; omega
    by_contra hge; push Not at hge
    have hgt : v0 < (D.1.1.1 i).val := lt_of_le_of_ne hge hne.symm
    have hmem : i ∈ (Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => 0 < j.val ∧ v0 < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hgt, hik⟩
    have hneS : ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => 0 < j.val ∧ v0 < (D.1.1.1 j).val ∧ (D.1.1.1 j).val < k)).Nonempty := ⟨i, hmem⟩
    have hmin_le : (Finset.min' _ hneS).val ≤ i.val := Finset.min'_le _ i hmem
    have hx1_eq : x1 = (Finset.min' _ hneS).val := by
      dsimp only [x1, redSplitIdx]; split_ifs with h
      · rfl
      · exact absurd hneS h
    omega
  have hx1_prop : ∀ hx : x1 < n + 1, v0 < (D.1.1.1 ⟨x1, hx⟩).val ∧ (D.1.1.1 ⟨x1, hx⟩).val < k := by
    intro hx
    dsimp only [x1, redSplitIdx, v0, k] at hx ⊢
    split_ifs at hx ⊢ with hne
    · have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      exact ⟨hm.2.1, hm.2.2⟩
    · omega
  have hred_sep : ∀ (i j : Fin (n + 1)), 0 < i.val → i.val < x1 → x1 ≤ j.val →
      (D.1.1.1 i).val < k → (D.1.1.1 j).val < v0 → (D.1.1.1 j).val < (D.1.1.1 i).val := by
    intro i j hi0 hix hxj hik hjv0
    have hxlt : x1 < n + 1 := lt_of_le_of_lt hxj j.isLt
    have hxp := hx1_prop hxlt
    have hj_gt : x1 < j.val := by
      rcases eq_or_lt_of_le hxj with heq | hlt
      · exfalso; have hjx : j = ⟨x1, hxlt⟩ := Fin.ext heq.symm; rw [hjx] at hjv0; omega
      · exact hlt
    have hiv0 := hB1_red_lt i hi0 hix hik
    by_contra hle; push Not at hle
    have hlt : (D.1.1.1 i).val < (D.1.1.1 j).val :=
      lt_of_le_of_ne hle (fun h => by have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); omega)
    exact D.1.2.2.1 i ⟨x1, hxlt⟩ j (Fin.lt_def.mpr hix) (Fin.lt_def.mpr hj_gt) hik hxp.2 (lt_trans hjv0 hv0_lt_k) ⟨Fin.lt_def.mpr hlt, Fin.lt_def.mpr (lt_trans hjv0 hxp.1)⟩
  have hblue_sep : ∀ (i j : Fin (n + 1)), 0 < i.val → i.val < x1 → x1 ≤ j.val →
      k ≤ (D.1.1.1 i).val → k ≤ (D.1.1.1 j).val → (D.1.1.1 j).val < (D.1.1.1 i).val := by
    intro i j hi0 hix hxj hik hjk
    have hxlt : x1 < n + 1 := lt_of_le_of_lt hxj j.isLt
    have hxp := hx1_prop hxlt
    have hj_gt : x1 < j.val := by
      rcases eq_or_lt_of_le hxj with heq | hlt
      · exfalso; have hjx : j = ⟨x1, hxlt⟩ := Fin.ext heq.symm; rw [hjx] at hjk; omega
      · exact hlt
    by_contra hle; push Not at hle
    have hlt : (D.1.1.1 i).val < (D.1.1.1 j).val :=
      lt_of_le_of_ne hle (fun h => by have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); omega)
    exact D.1.2.1 ⟨0, Nat.zero_lt_succ n⟩ i ⟨x1, hxlt⟩ j (Fin.lt_def.mpr hi0) (Fin.lt_def.mpr hix) (Fin.lt_def.mpr hj_gt)
      ⟨Fin.lt_def.mpr hxp.1, Fin.lt_def.mpr (lt_of_lt_of_le hxp.2 hik), Fin.lt_def.mpr hlt⟩
  let r1 := ((Finset.univ : Finset (Fin n1)).filter (fun a => (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k)).card
  let r2 := ((Finset.univ : Finset (Fin n2)).filter (fun a => (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k)).card
  let b2 := n2 - r2
  have hr_sum : 1 + r1 + r2 = k := by
    let S0 : Finset (Fin (n + 1)) := {⟨0, Nat.zero_lt_succ n⟩}
    let S1 := (Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧ j.val < x1 ∧ (D.1.1.1 j).val < k)
    let S2 := (Finset.univ : Finset (Fin (n + 1))).filter (fun j => x1 ≤ j.val ∧ (D.1.1.1 j).val < k)
    have htot : ((Finset.univ : Finset (Fin (n + 1))).filter (fun j => (D.1.1.1 j).val < k)).card = k := by
      trans (Finset.range k).card
      swap
      · exact Finset.card_range k
      apply Finset.card_bij (fun j _ => (D.1.1.1 j).val)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact D.1.1.1.injective (Fin.ext h)
      · intro y hy
        have hylt : y < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.le_of_lt_succ D.1.1.2.isLt)
        refine ⟨D.1.1.1.symm ⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hy]⟩, by simp⟩
    have hunion : (Finset.univ : Finset (Fin (n + 1))).filter (fun j => (D.1.1.1 j).val < k) = S0 ∪ (S1 ∪ S2) := by
      ext j; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        by_cases h0 : j.val = 0
        · left; exact Fin.ext h0
        · right; rcases lt_or_ge j.val x1 with hlt | hge
          · left; exact ⟨by omega, hlt, hj⟩
          · right; exact ⟨hge, hj⟩
      · rintro (rfl | ⟨_, _, hj⟩ | ⟨_, hj⟩)
        · exact hv0_lt_k
        · exact hj
        · exact hj
    have hd1 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2.2.1; have b := (Finset.mem_filter.mp h2).2.1; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro j h0 h12
      rw [Finset.mem_singleton] at h0; subst h0
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2.1; simp at this
      · have := (Finset.mem_filter.mp h2).2.1; simp at this; omega
    have hS1 : S1.card = r1 := by
      apply Finset.card_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2.1; have := (Finset.mem_filter.mp hj).2.2.1; omega⟩)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hj0, hjx, hjk⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hjk using 3; apply Fin.ext; dsimp only; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have a := (Finset.mem_filter.mp hj₁).2.1; have b := (Finset.mem_filter.mp hj₂).2.1
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro a ha
        refine ⟨⟨a.val + 1, by have := a.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by have := a.isLt; dsimp only; omega, (Finset.mem_filter.mp ha).2⟩,
          by apply Fin.ext; dsimp only; omega⟩
    have hS2 : S2.card = r2 := by
      apply Finset.card_bij (fun j hj => ⟨j.val - x1, by have := j.isLt; have := (Finset.mem_filter.mp hj).2.1; omega⟩)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hjx, hjk⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hjk using 3; apply Fin.ext; dsimp only; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have a := (Finset.mem_filter.mp hj₁).2.1; have b := (Finset.mem_filter.mp hj₂).2.1
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro a ha
        refine ⟨⟨n1 + 1 + a.val, by have := a.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, (Finset.mem_filter.mp ha).2⟩,
          by apply Fin.ext; dsimp only; omega⟩
    rw [hunion, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hS1, hS2] at htot
    omega
  have hv0_ge_r1 : r1 ≤ v0 := by
    have hsub : ((Finset.univ : Finset (Fin n1)).filter (fun a =>
        (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k)).image
        (fun a => (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val) ⊆ Finset.range v0 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (hB1_red_lt ⟨a.val + 1, by have := a.isLt; omega⟩ (by dsimp only; omega) (by have := a.isLt; dsimp only; omega) (Finset.mem_filter.mp ha).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun a₁ _ a₂ _ h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; exact Fin.ext (by omega)),
      Finset.card_range] at hcard
    exact hcard
  let v2 := v0 - r1
  have hR2_lt_count : ((Finset.univ : Finset (Fin n2)).filter (fun a =>
      (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0)).card = v2 := by
    let T1 := (Finset.univ : Finset (Fin (n + 1))).filter (fun j => 0 < j.val ∧ j.val < x1 ∧ (D.1.1.1 j).val < v0)
    let T2 := (Finset.univ : Finset (Fin (n + 1))).filter (fun j => x1 ≤ j.val ∧ (D.1.1.1 j).val < v0)
    have htot : ((Finset.univ : Finset (Fin (n + 1))).filter (fun j => (D.1.1.1 j).val < v0)).card = v0 := by
      trans (Finset.range v0).card
      swap
      · exact Finset.card_range v0
      apply Finset.card_bij (fun j _ => (D.1.1.1 j).val)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact D.1.1.1.injective (Fin.ext h)
      · intro y hy
        have hylt : y < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hy) (by omega)
        refine ⟨D.1.1.1.symm ⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hy]⟩, by simp⟩
    have hunion : (Finset.univ : Finset (Fin (n + 1))).filter (fun j => (D.1.1.1 j).val < v0) = T1 ∪ T2 := by
      ext j; simp only [T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        have hj0 : j.val ≠ 0 := fun h => by have : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this] at hj; omega
        rcases lt_or_ge j.val x1 with hlt | hge
        · left; exact ⟨by omega, hlt, hj⟩
        · right; exact ⟨hge, hj⟩
      · rintro (⟨_, _, hj⟩ | ⟨_, hj⟩) <;> exact hj
    have hd : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2.2.1; have b := (Finset.mem_filter.mp h2).2.1; omega
    have hT1 : T1.card = r1 := by
      apply Finset.card_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2.1; have := (Finset.mem_filter.mp hj).2.2.1; omega⟩)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hj0, hjx, hjv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hjk : (D.1.1.1 j).val < k := lt_trans hjv hv0_lt_k
        convert hjk using 3; apply Fin.ext; dsimp only; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have a := (Finset.mem_filter.mp hj₁).2.1; have b := (Finset.mem_filter.mp hj₂).2.1
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro a ha
        have hlt := hB1_red_lt ⟨a.val + 1, by have := a.isLt; omega⟩ (by dsimp only; omega) (by have := a.isLt; dsimp only; omega) (Finset.mem_filter.mp ha).2
        refine ⟨⟨a.val + 1, by have := a.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by have := a.isLt; dsimp only; omega, hlt⟩,
          by apply Fin.ext; dsimp only; omega⟩
    have hT2 : T2.card = ((Finset.univ : Finset (Fin n2)).filter (fun a =>
        (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0)).card := by
      apply Finset.card_bij (fun j hj => ⟨j.val - x1, by have := j.isLt; have := (Finset.mem_filter.mp hj).2.1; omega⟩)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hjx, hjv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hjv using 3; apply Fin.ext; dsimp only; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have a := (Finset.mem_filter.mp hj₁).2.1; have b := (Finset.mem_filter.mp hj₂).2.1
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro a ha
        refine ⟨⟨n1 + 1 + a.val, by have := a.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, (Finset.mem_filter.mp ha).2⟩,
          by apply Fin.ext; dsimp only; omega⟩
    rw [hunion, Finset.card_union_of_disjoint hd, hT1, hT2] at htot
    omega
  have hR1_in : ∀ a : Fin n1, (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k →
      v2 ≤ (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val ∧
      (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < v0 := by
    intro a ha
    have hlt := hB1_red_lt ⟨a.val + 1, by have := a.isLt; omega⟩ (by dsimp only; omega) (by have := a.isLt; dsimp only; omega) ha
    refine ⟨?_, hlt⟩
    have hsub : ((Finset.univ : Finset (Fin n2)).filter (fun b =>
        (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val < v0)).image
        (fun b => (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val) ⊆
        Finset.range (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact Finset.mem_range.mpr (hred_sep ⟨a.val + 1, by have := a.isLt; omega⟩ ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩
        (by dsimp only; omega) (by have := a.isLt; dsimp only; omega) (by dsimp only; omega) ha (Finset.mem_filter.mp hb).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun b₁ _ b₂ _ h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; exact Fin.ext (by omega)),
      hR2_lt_count, Finset.card_range] at hcard
    exact hcard
  have hR2_lt_v2 : ∀ a : Fin n2, (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0 →
      (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v2 := by
    intro a ha
    by_contra hge; push Not at hge
    let img1 := ((Finset.univ : Finset (Fin n1)).filter (fun b =>
        (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val < k)).image
        (fun b => (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val)
    have himg1_card : img1.card = r1 := by
      rw [Finset.card_image_of_injOn (fun b₁ _ b₂ _ h => by
        have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; exact Fin.ext (by omega))]
    have hnotmem : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val ∉ img1 := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨b, _, h⟩
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; have := b.isLt; omega
    have hsub : insert (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val img1 ⊆ Finset.Ico v2 v0 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hm
      · exact Finset.mem_Ico.mpr ⟨hge, ha⟩
      · rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
        exact Finset.mem_Ico.mpr (hR1_in b (Finset.mem_filter.mp hb).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, himg1_card, Nat.card_Ico] at hcard
    omega
  have hB2_in : ∀ a : Fin n2, k ≤ (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val →
      (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k + b2 := by
    intro a ha
    have hB1_card : ((Finset.univ : Finset (Fin n1)).filter (fun b =>
        k ≤ (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val)).card = n1 - r1 := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n1)).filter (fun b => (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val < k))
          ((Finset.univ : Finset (Fin n1)).filter (fun b => k ≤ (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val)) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have x := (Finset.mem_filter.mp h1).2; have y := (Finset.mem_filter.mp h2).2; omega
      have hun : ((Finset.univ : Finset (Fin n1)).filter (fun b => (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val < k)) ∪
          ((Finset.univ : Finset (Fin n1)).filter (fun b => k ≤ (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val)) = Finset.univ := by
        ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hs := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hsub : ((Finset.univ : Finset (Fin n1)).filter (fun b =>
        k ≤ (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val)).image
        (fun b => (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val) ⊆
        Finset.Ioo (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val (n + 1) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact Finset.mem_Ioo.mpr ⟨hblue_sep ⟨b.val + 1, by have := b.isLt; omega⟩ ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩
        (by dsimp only; omega) (by have := b.isLt; dsimp only; omega) (by dsimp only; omega) (Finset.mem_filter.mp hb).2 ha,
        (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).isLt⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun b₁ _ b₂ _ h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; exact Fin.ext (by omega)),
      hB1_card, Nat.card_Ioo] at hcard
    have hr1_le : r1 ≤ n1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n1)
    have hr2_le : r2 ≤ n2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n2)
    omega
  have hB1_ge : ∀ a : Fin n1, k ≤ (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val →
      k + b2 ≤ (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val := by
    intro a ha
    have hB2_card : ((Finset.univ : Finset (Fin n2)).filter (fun b =>
        k ≤ (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val)).card = b2 := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n2)).filter (fun b => (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val < k))
          ((Finset.univ : Finset (Fin n2)).filter (fun b => k ≤ (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val)) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have x := (Finset.mem_filter.mp h1).2; have y := (Finset.mem_filter.mp h2).2; omega
      have hun : ((Finset.univ : Finset (Fin n2)).filter (fun b => (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val < k)) ∪
          ((Finset.univ : Finset (Fin n2)).filter (fun b => k ≤ (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val)) = Finset.univ := by
        ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hs := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hsub : ((Finset.univ : Finset (Fin n2)).filter (fun b =>
        k ≤ (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val)).image
        (fun b => (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val) ⊆
        Finset.Ico k (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2,
        hblue_sep ⟨a.val + 1, by have := a.isLt; omega⟩ ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩
          (by dsimp only; omega) (by have := a.isLt; dsimp only; omega) (by dsimp only; omega) ha (Finset.mem_filter.mp hb).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun b₁ _ b₂ _ h => by
      have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; exact Fin.ext (by omega)),
      hB2_card, Nat.card_Ico] at hcard
    omega
  have hr1_le : r1 ≤ n1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n1)
  have hr2_le : r2 ≤ n2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n2)
  let to1 : Fin n1 → Fin n1 := fun a =>
    let v := (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val
    ⟨if v < k then v - v2 else r1 + (v - (k + b2)), by
      have := (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).isLt
      split_ifs with h
      · have := hR1_in a h; omega
      · have := hB1_ge a (Nat.le_of_not_lt h); omega⟩
  have h1_inj : Function.Injective to1 := by
    intro a₁ a₂ h
    have hv := congrArg Fin.val h; dsimp only [to1] at hv
    have h1 := fun hlt => hR1_in a₁ hlt; have h2 := fun hlt => hR1_in a₂ hlt
    have hb1 := fun hge => hB1_ge a₁ hge; have hb2 := fun hge => hB1_ge a₂ hge
    have heq : (D.1.1.1 ⟨a₁.val + 1, by have := a₁.isLt; omega⟩).val =
        (D.1.1.1 ⟨a₂.val + 1, by have := a₂.isLt; omega⟩).val := by
      by_cases c1 : (D.1.1.1 ⟨a₁.val + 1, by have := a₁.isLt; omega⟩).val < k <;>
      by_cases c2 : (D.1.1.1 ⟨a₂.val + 1, by have := a₂.isLt; omega⟩).val < k
      · simp only [c1, c2, ↓reduceIte] at hv; have := h1 c1; have := h2 c2; omega
      · simp only [c1, c2, ↓reduceIte] at hv; have := h1 c1; have := hb2 (Nat.le_of_not_lt c2); omega
      · simp only [c1, c2, ↓reduceIte] at hv; have := hb1 (Nat.le_of_not_lt c1); have := h2 c2; omega
      · simp only [c1, c2, ↓reduceIte] at hv; have := hb1 (Nat.le_of_not_lt c1); have := hb2 (Nat.le_of_not_lt c2); omega
    have := congrArg Fin.val (D.1.1.1.injective (Fin.ext heq)); dsimp at this; exact Fin.ext (by omega)
  let p1 : Equiv.Perm (Fin n1) := Equiv.ofBijective to1 ((Finite.injective_iff_bijective).mp h1_inj)
  have hp1_ord : ∀ a b : Fin n1, (p1 a).val < (p1 b).val ↔
      (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val := by
    intro a b; dsimp only [p1, Equiv.ofBijective_apply, to1]
    by_cases c1 : (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k <;>
    by_cases c2 : (D.1.1.1 ⟨b.val + 1, by have := b.isLt; omega⟩).val < k
    · simp only [c1, c2, ↓reduceIte]; have := hR1_in a c1; have := hR1_in b c2; omega
    · simp only [c1, c2, ↓reduceIte]; have := hR1_in a c1; have := hB1_ge b (Nat.le_of_not_lt c2); omega
    · simp only [c1, c2, ↓reduceIte]; have := hB1_ge a (Nat.le_of_not_lt c1); have := hR1_in b c2; omega
    · simp only [c1, c2, ↓reduceIte]; have := hB1_ge a (Nat.le_of_not_lt c1); have := hB1_ge b (Nat.le_of_not_lt c2); omega
  have hp1_red : ∀ a : Fin n1, (p1 a).val < r1 ↔ (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k := by
    intro a; dsimp only [p1, Equiv.ofBijective_apply, to1]
    by_cases c : (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val < k
    · simp only [c, ↓reduceIte, iff_true]; have := hR1_in a c; omega
    · simp only [c, ↓reduceIte, iff_false]; omega
  let D1 : Domino n1 := ⟨(p1, ⟨r1, Nat.lt_succ_of_le hr1_le⟩),
    fun i j l m hij hjl hlm ⟨h1, h2, h3⟩ =>
      D.1.2.1 ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨l.val + 1, by have := l.isLt; omega⟩ ⟨m.val + 1, by have := m.isLt; omega⟩
        (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl)) (Fin.lt_def.mpr (Nat.succ_lt_succ hlm))
        ⟨(hp1_ord i l).mp h1, (hp1_ord l j).mp h2, (hp1_ord j m).mp h3⟩,
    fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
      D.1.2.2.1 ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨l.val + 1, by have := l.isLt; omega⟩
        (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl))
        ((hp1_red i).mp hi) ((hp1_red j).mp hj) ((hp1_red l).mp hl)
        ⟨(hp1_ord i l).mp h1, (hp1_ord l j).mp h2⟩,
    fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
      D.1.2.2.2 ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨l.val + 1, by have := l.isLt; omega⟩
        (Fin.lt_def.mpr (Nat.succ_lt_succ hij)) (Fin.lt_def.mpr (Nat.succ_lt_succ hjl))
        (Nat.le_of_not_lt (mt (hp1_red i).mpr (Nat.not_lt.mpr hi))) (Nat.le_of_not_lt (mt (hp1_red j).mpr (Nat.not_lt.mpr hj))) (Nat.le_of_not_lt (mt (hp1_red l).mpr (Nat.not_lt.mpr hl)))
        ⟨(hp1_ord j i).mp h1, (hp1_ord i l).mp h2⟩⟩
  let to2 : Fin n2 → Fin n2 := fun a =>
    let v := (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val
    ⟨if v < v0 then v else if v < k then v - r1 - 1 else r2 + (v - k), by
      split_ifs with h1 h2
      · have := hR2_lt_v2 a h1; omega
      · have := a.isLt; omega
      · have := hB2_in a (Nat.le_of_not_lt h2); omega⟩
  have h2_ne_v0 : ∀ a : Fin n2, (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val ≠ v0 := fun a h => by
    have := congrArg Fin.val (D.1.1.1.injective (Fin.ext h)); dsimp at this; omega
  have h2_inj : Function.Injective to2 := by
    intro a₁ a₂ h
    have hv := congrArg Fin.val h; dsimp only [to2] at hv
    have hne1 := h2_ne_v0 a₁; have hne2 := h2_ne_v0 a₂
    have heq : (D.1.1.1 ⟨n1 + 1 + a₁.val, by have := a₁.isLt; omega⟩).val =
        (D.1.1.1 ⟨n1 + 1 + a₂.val, by have := a₂.isLt; omega⟩).val := by
      by_cases c1a : (D.1.1.1 ⟨n1 + 1 + a₁.val, by have := a₁.isLt; omega⟩).val < v0 <;>
      by_cases c2a : (D.1.1.1 ⟨n1 + 1 + a₂.val, by have := a₂.isLt; omega⟩).val < v0
      · simp only [c1a, c2a, ↓reduceIte] at hv; exact hv
      · simp only [c1a, c2a, ↓reduceIte] at hv; have := hR2_lt_v2 a₁ c1a; split_ifs at hv <;> omega
      · simp only [c1a, c2a, ↓reduceIte] at hv; have := hR2_lt_v2 a₂ c2a; split_ifs at hv <;> omega
      · simp only [c1a, c2a, ↓reduceIte] at hv
        by_cases c1b : (D.1.1.1 ⟨n1 + 1 + a₁.val, by have := a₁.isLt; omega⟩).val < k <;>
        by_cases c2b : (D.1.1.1 ⟨n1 + 1 + a₂.val, by have := a₂.isLt; omega⟩).val < k
        · simp only [c1b, c2b, ↓reduceIte] at hv; omega
        · simp only [c1b, c2b, ↓reduceIte] at hv; omega
        · simp only [c1b, c2b, ↓reduceIte] at hv; omega
        · simp only [c1b, c2b, ↓reduceIte] at hv; omega
    have := congrArg Fin.val (D.1.1.1.injective (Fin.ext heq)); dsimp at this; exact Fin.ext (by omega)
  let p2 : Equiv.Perm (Fin n2) := Equiv.ofBijective to2 ((Finite.injective_iff_bijective).mp h2_inj)
  have hp2_ord : ∀ a b : Fin n2, (p2 a).val < (p2 b).val ↔
      (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val := by
    intro a b; dsimp only [p2, Equiv.ofBijective_apply, to2]
    have hne1 := h2_ne_v0 a; have hne2 := h2_ne_v0 b
    by_cases c1a : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0 <;>
    by_cases c2a : (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val < v0
    · simp only [c1a, c2a, ↓reduceIte]
    · simp only [c1a, c2a, ↓reduceIte]; have := hR2_lt_v2 a c1a; split_ifs <;> omega
    · simp only [c1a, c2a, ↓reduceIte]; have := hR2_lt_v2 b c2a; split_ifs <;> omega
    · simp only [c1a, c2a, ↓reduceIte]
      by_cases c1b : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k <;>
      by_cases c2b : (D.1.1.1 ⟨n1 + 1 + b.val, by have := b.isLt; omega⟩).val < k
      · simp only [c1b, c2b, ↓reduceIte]; omega
      · simp only [c1b, c2b, ↓reduceIte]; omega
      · simp only [c1b, c2b, ↓reduceIte]; omega
      · simp only [c1b, c2b, ↓reduceIte]; omega
  have hp2_red : ∀ a : Fin n2, (p2 a).val < r2 ↔ (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k := by
    intro a; dsimp only [p2, Equiv.ofBijective_apply, to2]
    by_cases ca : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0
    · simp only [ca, ↓reduceIte]; have := hR2_lt_v2 a ca; omega
    · by_cases cb : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k
      · have hne := h2_ne_v0 a; simp only [ca, cb, ↓reduceIte, iff_true]; omega
      · simp only [ca, cb, ↓reduceIte, iff_false]; omega
  have hp2_zero_val : ∀ h2 : 0 < n2, (p2 ⟨0, h2⟩).val = v2 := by
    intro h2
    have hxlt : x1 < n + 1 := by omega
    have hxp := hx1_prop hxlt
    have hmin_gt : ∀ a : Fin n2, v0 < (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val →
        (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < k →
        (D.1.1.1 ⟨x1, hxlt⟩).val ≤ (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val := by
      intro a ha1 ha2
      by_cases ha0 : a.val = 0
      · have heq : (⟨n1 + 1 + a.val, by have := a.isLt; omega⟩ : Fin (n + 1)) = ⟨x1, hxlt⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
      · by_contra hlt; push Not at hlt
        exact D.1.2.2.1 ⟨0, Nat.zero_lt_succ n⟩ ⟨x1, hxlt⟩ ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩
          (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega)) hv0_lt_k hxp.2 ha2 ⟨Fin.lt_def.mpr ha1, Fin.lt_def.mpr hlt⟩
    have hx1_eq_v01 : (D.1.1.1 ⟨x1, hxlt⟩).val = v0 + 1 := by
      have hge : v0 + 1 ≤ (D.1.1.1 ⟨x1, hxlt⟩).val := hxp.1
      by_contra hne
      have hgt : v0 + 1 < (D.1.1.1 ⟨x1, hxlt⟩).val := lt_of_le_of_ne hge (Ne.symm hne)
      let j := D.1.1.1.symm ⟨v0 + 1, by omega⟩
      have hjv : (D.1.1.1 j).val = v0 + 1 := by simp [j]
      have hj0 : j.val ≠ 0 := fun h => by have : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h; rw [this] at hjv; omega
      have hjk : (D.1.1.1 j).val < k := by omega
      have hjx : x1 ≤ j.val := by
        by_contra hlt; push Not at hlt
        have := hB1_red_lt j (by omega) hlt hjk; omega
      let a : Fin n2 := ⟨j.val - x1, by have := j.isLt; omega⟩
      have ha_eq : (⟨n1 + 1 + a.val, by have := a.isLt; omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp [a]; omega)
      have hmin := hmin_gt a (by rw [ha_eq, hjv]; omega) (by rw [ha_eq, hjv]; omega)
      rw [ha_eq, hjv] at hmin; omega
    dsimp only [p2, Equiv.ofBijective_apply, to2]
    have h0_eq : (⟨n1 + 1 + 0, by omega⟩ : Fin (n + 1)) = ⟨x1, hxlt⟩ := Fin.ext (by dsimp only; omega)
    rw [h0_eq, hx1_eq_v01]
    have c1 : ¬ (v0 + 1 < v0) := by omega
    have c2 : v0 + 1 < k := by omega
    simp only [c1, c2, ↓reduceIte]; omega
  let D2 : DominoG n2 := ⟨⟨(p2, ⟨r2, Nat.lt_succ_of_le hr2_le⟩),
    fun i j l m hij hjl hlm ⟨h1, h2, h3⟩ =>
      D.1.2.1 ⟨n1 + 1 + i.val, by have := i.isLt; omega⟩ ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
        ⟨n1 + 1 + l.val, by have := l.isLt; omega⟩ ⟨n1 + 1 + m.val, by have := m.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
        (Fin.lt_def.mpr (by dsimp only; have : j.val < l.val := hjl; omega))
        (Fin.lt_def.mpr (by dsimp only; have : l.val < m.val := hlm; omega))
        ⟨(hp2_ord i l).mp h1, (hp2_ord l j).mp h2, (hp2_ord j m).mp h3⟩,
    fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
      D.1.2.2.1 ⟨n1 + 1 + i.val, by have := i.isLt; omega⟩ ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
        ⟨n1 + 1 + l.val, by have := l.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
        (Fin.lt_def.mpr (by dsimp only; have : j.val < l.val := hjl; omega))
        ((hp2_red i).mp hi) ((hp2_red j).mp hj) ((hp2_red l).mp hl)
        ⟨(hp2_ord i l).mp h1, (hp2_ord l j).mp h2⟩,
    fun i j l hij hjl hi hj hl ⟨h1, h2⟩ =>
      D.1.2.2.2 ⟨n1 + 1 + i.val, by have := i.isLt; omega⟩ ⟨n1 + 1 + j.val, by have := j.isLt; omega⟩
        ⟨n1 + 1 + l.val, by have := l.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
        (Fin.lt_def.mpr (by dsimp only; have : j.val < l.val := hjl; omega))
        (Nat.le_of_not_lt (mt (hp2_red i).mpr (Nat.not_lt.mpr hi))) (Nat.le_of_not_lt (mt (hp2_red j).mpr (Nat.not_lt.mpr hj))) (Nat.le_of_not_lt (mt (hp2_red l).mpr (Nat.not_lt.mpr hl)))
        ⟨(hp2_ord j i).mp h1, (hp2_ord i l).mp h2⟩⟩,
    fun h2 => by
      have hxlt : x1 < n + 1 := by omega
      have h0_eq : (⟨n1 + 1 + 0, by omega⟩ : Fin (n + 1)) = ⟨x1, hxlt⟩ := Fin.ext (by dsimp only; omega)
      exact (hp2_red ⟨0, h2⟩).mpr (by rw [h0_eq]; exact (hx1_prop hxlt).2)⟩
  have hv2_if : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) = v2 := by
    by_cases h2 : 0 < n2
    · simp only [h2, ↓reduceDIte]; exact hp2_zero_val h2
    · simp only [h2, ↓reduceDIte]
      have hn20 : n2 = 0 := by omega
      have hR2 := hR2_lt_count
      have hemp : ((Finset.univ : Finset (Fin n2)).filter (fun a =>
          (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val < v0)).card = 0 := by
        rw [Finset.card_eq_zero]; ext a; exact absurd a.isLt (by omega)
      omega
  refine ⟨⟨n1, hn1_lt⟩, D1, D2, ?_⟩
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · ext i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [hi]; simp only [mergeRed, Equiv.coe_fn_mk, ↓reduceDIte]
      rw [hv2_if]; dsimp only [D1, v2]; omega
    · by_cases h1 : i.val ≤ n1
      · simp only [mergeRed, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
        rw [hv2_if]
        set a : Fin n1 := ⟨i.val - 1, by omega⟩
        have ha_eq : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp [a]; omega)
        have hv_eq : (D.1.1.1 ⟨a.val + 1, by have := a.isLt; omega⟩).val = (D.1.1.1 i).val :=
          congrArg (fun x => (D.1.1.1 x).val) ha_eq
        dsimp only [D1, D2, p1, Equiv.ofBijective_apply, to1]
        simp only [hv_eq]
        by_cases hlt : (D.1.1.1 i).val < k
        · have h_in := hR1_in a (by rw [ha_eq]; exact hlt)
          rw [ha_eq] at h_in
          simp only [hlt, ↓reduceIte, show (D.1.1.1 i).val - v2 < r1 by omega]; omega
        · have h_ge := hB1_ge a (by rw [ha_eq]; omega)
          rw [ha_eq] at h_ge
          have hnot : ¬ (r1 + ((D.1.1.1 i).val - (k + b2)) < r1) := by omega
          simp only [hlt, ↓reduceIte, hnot]; dsimp only [b2]; omega
      · simp only [mergeRed, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
        rw [hv2_if]
        set a : Fin n2 := ⟨i.val - 1 - n1, by have := i.isLt; omega⟩
        have ha_eq : (⟨n1 + 1 + a.val, by have := a.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp [a]; omega)
        have hv_eq : (D.1.1.1 ⟨n1 + 1 + a.val, by have := a.isLt; omega⟩).val = (D.1.1.1 i).val :=
          congrArg (fun x => (D.1.1.1 x).val) ha_eq
        dsimp only [D1, D2, p2, Equiv.ofBijective_apply, to2]
        simp only [hv_eq]
        have hne_v0 := h2_ne_v0 a; rw [ha_eq] at hne_v0
        by_cases hv : (D.1.1.1 i).val < v0
        · have hv2' := hR2_lt_v2 a (by rw [ha_eq]; exact hv); rw [ha_eq] at hv2'
          simp only [hv, ↓reduceIte, hv2']
        · by_cases hk' : (D.1.1.1 i).val < k
          · have c1 : ¬ ((D.1.1.1 i).val - r1 - 1 < v2) := by omega
            have c2 : (D.1.1.1 i).val - r1 - 1 < r2 := by omega
            simp only [hv, hk', ↓reduceIte, c1, c2]; omega
          · have c1 : ¬ (r2 + ((D.1.1.1 i).val - k) < v2) := by omega
            have c2 : ¬ (r2 + ((D.1.1.1 i).val - k) < r2) := by omega
            simp only [hv, hk', ↓reduceIte, c1, c2]; omega
  · apply Fin.ext; dsimp [mergeRed, D1, D2]; exact hr_sum


end Av1324C30aUB

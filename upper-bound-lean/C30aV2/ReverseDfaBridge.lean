module

public import C30aV2.HolderMinkowski
public import C30aV2.ReverseDfaCore
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Av1324C30aUB


theorem s0_false_cons_true (u vs : List Bool) :
    s0 false u (true :: vs) = s0 true u (true :: vs) + s0 false u vs := by
  cases u with
  | nil => simp [s0, s0_false_nil_left]
  | cons u0 us => simp [s0]

theorem s0_false_symm (u v : List Bool) : s0 false u v = s0 false v u := by
  suffices h : ∀ n u v, u.length + v.length = n → s0 false u v = s0 false v u from
    h _ u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen
    cases u with
    | nil => rw [s0_false_nil_left, s0_nil_right]
    | cons u0 us =>
      cases v with
      | nil => rw [s0_nil_right, s0_false_nil_left]
      | cons v0 vs =>
        have h1 : s0 false us (v0 :: vs) = s0 false (v0 :: vs) us :=
          ih (us.length + (v0 :: vs).length) (by simp at hlen ⊢; omega) us (v0 :: vs) rfl
        have h2 : s0 false (u0 :: us) vs = s0 false vs (u0 :: us) :=
          ih ((u0 :: us).length + vs.length) (by simp at hlen ⊢; omega) (u0 :: us) vs rfl
        have h3 : s0 false us vs = s0 false vs us :=
          ih (us.length + vs.length) (by simp at hlen ⊢; omega) us vs rfl
        cases u0 <;> cases v0
        · simp only [s0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [s0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, s0_true_cons_false]; omega
        · simp only [s0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, s0_true_cons_false]; omega
        · have hA := s0_false_cons_true us vs
          have hB := s0_false_cons_true vs us
          simp only [s0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          omega


theorem natPow8_eq (a : ℕ) : natPow8 a = a ^ 8 := by
  dsimp [natPow8]; ring

namespace RevDfaCert

theorem Rlookup_false_symm (cfg : RevDfaCert) (p q : ℕ) :
    cfg.Rlookup false p q = cfg.Rlookup false q p := by
  unfold Rlookup
  simp only [Bool.false_and]
  by_cases h : p ≤ q
  · by_cases h' : q ≤ p
    · have heq : p = q := le_antisymm h h'
      subst heq; rfl
    · have hb1 : Nat.ble p q = true := Nat.ble_eq.mpr h
      have hb2 : Nat.ble q p = false := by cases hb : Nat.ble q p; rfl; exact absurd (Nat.ble_eq.mp hb) h'
      simp [hb1, hb2]
  · have h' : q ≤ p := by omega
    have hb1 : Nat.ble p q = false := by cases hb : Nat.ble p q; rfl; exact absurd (Nat.ble_eq.mp hb) h
    have hb2 : Nat.ble q p = true := Nat.ble_eq.mpr h'
    simp [hb1, hb2]

theorem Rlookup_true_of_headBit_false (cfg : RevDfaCert) (p q : ℕ)
    (hq : cfg.headBit q = false) :
    cfg.Rlookup true p q = cfg.Rlookup false p q := by
  unfold Rlookup
  simp [hq]

theorem listMemNat_eq_true_iff (x : ℕ) (l : List ℕ) :
    listMemNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [listMemNat]
  | cons y ys ih =>
    simp only [listMemNat, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr_left eq_comm

theorem listAllLt_eq_true_iff (Q : ℕ) (l : List ℕ) :
    listAllLt Q l = true ↔ ∀ y ∈ l, y < Q := by
  induction l with
  | nil => simp [listAllLt]
  | cons y ys ih =>
    simp [listAllLt, ih]

theorem checkDfaLoop_sound (cfg : RevDfaCert) (fuel q0 : ℕ)
    (h : cfg.checkDfaLoop fuel q0 = true) :
    ∀ q, q0 ≤ q → q < q0 + fuel →
      (∀ b : Bool, cfg.delta b q < cfg.Q ∧ cfg.headBit (cfg.delta b q) = b ∧
        q ∈ cfg.preds b (cfg.delta b q) ∧ ∀ r ∈ cfg.preds b q, r < cfg.Q) := by
  induction fuel generalizing q0 with
  | zero => intro q h1 h2; omega
  | succ fuel ih =>
    simp only [checkDfaLoop, Bool.and_eq_true, decide_eq_true_eq,
      listMemNat_eq_true_iff, listAllLt_eq_true_iff] at h
    intro q h1 h2 b
    by_cases heq : q = q0
    · subst heq
      cases b with
      | false => exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2⟩
      | true => exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.2, h.1.2⟩
    · exact ih (q0 + 1) h.2 q (by omega) (by omega) b

theorem checkWeightParams_sound {xNum xDen yNum yDen wDen wTT wTF : ℕ}
    (h : checkWeightParams xNum xDen yNum yDen wDen wTT wTF = true) :
    let x : ℝ := (xNum : ℝ) / (xDen : ℝ)
    let y : ℝ := (yNum : ℝ) / (yDen : ℝ)
    0 < x ∧ 0 < y ∧
    x⁻¹ ^ 7 ≤ (wTT : ℝ) / (wDen : ℝ) ∧
    (x * y)⁻¹ ^ 7 ≤ (wTF : ℝ) / (wDen : ℝ) := by
  simp only [checkWeightParams, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hxN, hxD⟩, hyN⟩, hyD⟩, hwD⟩, hTT⟩, hTF⟩
  have hxN' : (0 : ℝ) < xNum := Nat.cast_pos.mpr hxN
  have hxD' : (0 : ℝ) < xDen := Nat.cast_pos.mpr hxD
  have hyN' : (0 : ℝ) < yNum := Nat.cast_pos.mpr hyN
  have hyD' : (0 : ℝ) < yDen := Nat.cast_pos.mpr hyD
  have hwD' : (0 : ℝ) < wDen := Nat.cast_pos.mpr hwD
  refine ⟨div_pos hxN' hxD', div_pos hyN' hyD', ?_, ?_⟩
  · have hTT' : (wDen : ℝ) * (xDen : ℝ) ^ 7 ≤ (wTT : ℝ) * (xNum : ℝ) ^ 7 := by exact_mod_cast hTT
    rw [inv_div, div_pow, div_le_div_iff₀ (pow_pos hxN' 7) hwD']
    linarith
  · have hTF' : (wDen : ℝ) * ((xDen : ℝ) * (yDen : ℝ)) ^ 7 ≤
        (wTF : ℝ) * ((xNum : ℝ) * (yNum : ℝ)) ^ 7 := by exact_mod_cast hTF
    have hxy : ((xNum : ℝ) / (xDen : ℝ) * ((yNum : ℝ) / (yDen : ℝ)))⁻¹ ^ 7 =
        ((xDen : ℝ) * (yDen : ℝ)) ^ 7 / ((xNum : ℝ) * (yNum : ℝ)) ^ 7 := by
      rw [div_mul_div_comm, inv_div, div_pow]
    rw [hxy, div_le_div_iff₀ (pow_pos (mul_pos hxN' hyN') 7) hwD']
    linarith


def revState (cfg : RevDfaCert) : List Bool → ℕ
  | [] => cfg.q0
  | b :: bs => cfg.delta b (cfg.revState bs)

theorem revState_lt (cfg : RevDfaCert)
    (hq0 : cfg.q0 < cfg.Q)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q) :
    ∀ w : List Bool, cfg.revState w < cfg.Q
  | [] => hq0
  | b :: bs => hdelta b (cfg.revState bs) (cfg.revState_lt hq0 hdelta bs)

theorem headBit_revState (cfg : RevDfaCert)
    (hq0 : cfg.q0 < cfg.Q) (hh0 : cfg.headBit cfg.q0 = false)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q)
    (hhd : ∀ b q, q < cfg.Q → cfg.headBit (cfg.delta b q) = b) :
    ∀ w : List Bool, cfg.headBit (cfg.revState w) = w.headD false
  | [] => hh0
  | b :: bs => hhd b (cfg.revState bs) (cfg.revState_lt hq0 hdelta bs)

noncomputable section

def revStateSum8 (cfg : RevDfaCert) (x y : ℝ) (c : Bool) (p q : ℕ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
    if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
      pairTerm8 x y c (List.ofFn u) (List.ofFn v)
    else 0

theorem revStateSum8_nonneg (cfg : RevDfaCert) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (c : Bool) (p q n : ℕ) : 0 ≤ cfg.revStateSum8 x y c p q n := by
  unfold revStateSum8
  refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
  split_ifs
  · exact pairTerm8_nonneg hx hy _ _ _
  · exact le_refl 0

theorem revStateSum8_false_symm (cfg : RevDfaCert) (x y : ℝ) (p q n : ℕ) :
    cfg.revStateSum8 x y false p q n = cfg.revStateSum8 x y false q p n := by
  unfold revStateSum8
  let ek : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun k => ⟨n - k.val, by omega⟩
      invFun := fun k => ⟨n - k.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp; omega)
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv ek _ _ (fun k => ?_)
  have hk1 : n - (ek k).val = k.val := by dsimp [ek]; omega
  have hk2 : (ek k).val = n - k.val := rfl
  let eu : (Fin (n - k.val) → Bool) ≃ (Fin (ek k).val → Bool) :=
    Equiv.arrowCongr (finCongr hk2.symm) (Equiv.refl Bool)
  let ev : (Fin k.val → Bool) ≃ (Fin (n - (ek k).val) → Bool) :=
    Equiv.arrowCongr (finCongr hk1.symm) (Equiv.refl Bool)
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv ev _ _ (fun v => ?_)
  refine Fintype.sum_equiv eu _ _ (fun u => ?_)
  have hLu : List.ofFn (eu u) = List.ofFn u := by
    apply List.ext_getElem
    · simp [eu, hk2]
    · intro i hi1 hi2
      simp [eu, Equiv.arrowCongr]; rfl
  have hLv : List.ofFn (ev v) = List.ofFn v := by
    apply List.ext_getElem
    · simp [ev, hk1]
    · intro i hi1 hi2
      simp [ev, Equiv.arrowCongr]
  rw [hLu, hLv]
  split_ifs with h1 h2 h3
  · unfold pairTerm8
    rw [mul_comm (wordWeight x y (List.ofFn u)), s0_false_symm]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h3.2, h3.1⟩ h1
  · rfl

theorem revStateSum8_true_eq_false_of_headBit_false (cfg : RevDfaCert)
    (hq0 : cfg.q0 < cfg.Q) (hh0 : cfg.headBit cfg.q0 = false)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q)
    (hhd : ∀ b q, q < cfg.Q → cfg.headBit (cfg.delta b q) = b)
    (x y : ℝ) (p q n : ℕ) (hq : cfg.headBit q = false) :
    cfg.revStateSum8 x y true p q n = cfg.revStateSum8 x y false p q n := by
  unfold revStateSum8
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  split_ifs with h
  · unfold pairTerm8
    have hv : (List.ofFn v).headD false = false := by
      rw [← cfg.headBit_revState hq0 hh0 hdelta hhd (List.ofFn v), h.2, hq]
    rw [s0_eq_of_head_false _ _ hv]
  · rfl

theorem sum_revStateSum8_eq_shuffleMoment8 (cfg : RevDfaCert)
    (hq0 : cfg.q0 < cfg.Q)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q)
    (x y : ℝ) (n : ℕ) :
    ∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, cfg.revStateSum8 x y false p.val q.val n =
      shuffleMoment8 x y n := by
  unfold revStateSum8 shuffleMoment8
  trans ∑ p : Fin cfg.Q, ∑ k : Fin (n + 1), ∑ q : Fin cfg.Q,
      ∑ u : Fin (n - k.val) → Bool, ∑ v : Fin k.val → Bool,
        if cfg.revState (List.ofFn u) = p.val ∧ cfg.revState (List.ofFn v) = q.val then
          pairTerm8 x y false (List.ofFn u) (List.ofFn v)
        else 0
  · apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  trans ∑ p : Fin cfg.Q, ∑ u : Fin (n - k.val) → Bool, ∑ q : Fin cfg.Q,
      ∑ v : Fin k.val → Bool,
        if cfg.revState (List.ofFn u) = p.val ∧ cfg.revState (List.ofFn v) = q.val then
          pairTerm8 x y false (List.ofFn u) (List.ofFn v)
        else 0
  · apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  trans ∑ p : Fin cfg.Q, ∑ v : Fin k.val → Bool, ∑ q : Fin cfg.Q,
      if cfg.revState (List.ofFn u) = p.val ∧ cfg.revState (List.ofFn v) = q.val then
        pairTerm8 x y false (List.ofFn u) (List.ofFn v)
      else 0
  · apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  let p0 : Fin cfg.Q := ⟨cfg.revState (List.ofFn u), cfg.revState_lt hq0 hdelta _⟩
  let q0 : Fin cfg.Q := ⟨cfg.revState (List.ofFn v), cfg.revState_lt hq0 hdelta _⟩
  rw [Finset.sum_eq_single p0]
  · rw [Finset.sum_eq_single q0]
    · simp [p0, q0]
    · intro q _ hq
      have hne : cfg.revState (List.ofFn v) ≠ q.val := fun h => hq (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ q0) h
  · intro p _ hp
    apply Finset.sum_eq_zero; intro q _
    have hne : cfg.revState (List.ofFn u) ≠ p.val := fun h => hp (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ p0) h

private lemma finset_sum_le_list_sum_aux {Q : ℕ} (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∀ (l : List ℕ) (s : Finset (Fin Q)), (∀ i ∈ s, i.val ∈ l) →
      ∑ i ∈ s, f i.val ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro s hs
    have hempty : s = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      exact absurd (hs i hi) (by simp)
    subst hempty; simp
  | cons a t ih =>
    intro s hs
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : ∃ i ∈ s, i.val = a
    · rcases ha with ⟨i0, hi0, hval⟩
      rw [← Finset.add_sum_erase s (fun i : Fin Q => f i.val) hi0]
      have hsub : ∀ i ∈ s.erase i0, i.val ∈ t := by
        intro i hi
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        have hmem := hs i (Finset.mem_of_mem_erase hi)
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | ht
        · exact absurd (Fin.ext (heq.trans hval.symm)) hne
        · exact ht
      have htail := ih (s.erase i0) hsub
      rw [hval]
      linarith
    · have hsub : ∀ i ∈ s, i.val ∈ t := by
        intro i hi
        have hmem := hs i hi
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | ht
        · exact absurd ⟨i, hi, heq⟩ ha
        · exact ht
      have htail := ih s hsub
      linarith [hf a]

private lemma sumPredsAux_cast (f : ℕ → ℕ) (l : List ℕ) :
    (sumPredsAux f l : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  induction l with
  | nil => simp [sumPredsAux]
  | cons x xs ih => simp [sumPredsAux, ih]

theorem revStateSum8_zero (cfg : RevDfaCert) (x y : ℝ) (c : Bool) (p q : ℕ) :
    cfg.revStateSum8 x y c p q 0 = if cfg.q0 = p ∧ cfg.q0 = q then 1 else 0 := by
  unfold revStateSum8
  simp [revState, pairTerm8, wordWeight, wordOnes, wordRuns, wordRunsAux, s0]

private lemma revStateSum8_A_branch_le (cfg : RevDfaCert) {x y cBase K : ℝ}
    (hx : 0 < x) (hy : 0 < y) (_hcBase : 0 ≤ cBase) (_hK : 0 ≤ K)
    (hq0 : cfg.q0 < cfg.Q) (hh0 : cfg.headBit cfg.q0 = false)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q)
    (hhd : ∀ b q, q < cfg.Q → cfg.headBit (cfg.delta b q) = b)
    (hpreds : ∀ b q, q < cfg.Q → q ∈ cfg.preds b (cfg.delta b q))
    (hwDen : 0 < cfg.wDen)
    (hwTT : x⁻¹ ^ 7 ≤ (cfg.wTT : ℝ) / (cfg.wDen : ℝ))
    (hwTF : (x * y)⁻¹ ^ 7 ≤ (cfg.wTF : ℝ) / (cfg.wDen : ℝ))
    (p q n : ℕ) (_hp : p < cfg.Q) (hq : q < cfg.Q)
    (hIH : ∀ c' p' q', p' < cfg.Q → q' < cfg.Q →
      cfg.revStateSum8 x y c' p' q' n ≤ (cBase * (cfg.Rlookup c' p' q' : ℝ) * K ^ n) ^ 8) :
    ∑ k : Fin (n + 2), ∑ u : Fin (n + 1 - k.val) → Bool, ∑ v : Fin k.val → Bool,
      (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
        (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
       else 0) *
      (match List.ofFn u with
       | [] => (0 : ℝ)
       | u0 :: us => (s0 u0 us (List.ofFn v) : ℝ)) ^ 8 ≤
    ((cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := by
  have hwDen_pos : (0 : ℝ) < cfg.wDen := Nat.cast_pos.mpr hwDen
  have hStepW : ∀ b0 b1 : Bool, stepInvWeight7 x y b0 b1 ≤ (cfg.stepW b0 b1 : ℝ) / (cfg.wDen : ℝ) := by
    intro b0 b1
    dsimp only [stepInvWeight7, stepW]
    cases b0 <;> cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, div_self (ne_of_gt hwDen_pos)]; exact le_refl _
    · simp only [Bool.false_eq_true, ↓reduceIte, div_self (ne_of_gt hwDen_pos)]; exact le_refl _
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwTF
    · simp only [↓reduceIte]; exact hwTT
  rw [Fin.sum_univ_castSucc]
  have hLast : ∑ u : Fin (n + 1 - (Fin.last (n + 1)).val) → Bool,
      ∑ v : Fin (Fin.last (n + 1)).val → Bool,
        (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
          (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
         else 0) *
        (match List.ofFn u with
         | [] => (0 : ℝ)
         | u0 :: us => (s0 u0 us (List.ofFn v) : ℝ)) ^ 8 = 0 := by
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    have hu0 : (List.ofFn u).length = 0 := by simp
    cases hLu : List.ofFn u with
    | nil => simp
    | cons _ _ => rw [hLu] at hu0; simp at hu0
  rw [hLast, add_zero]
  have hReidx : ∀ j : Fin (n + 1),
      ∑ u : Fin (n + 1 - j.castSucc.val) → Bool, ∑ v : Fin j.castSucc.val → Bool,
        (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
          (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
         else 0) *
        (match List.ofFn u with
         | [] => (0 : ℝ)
         | u0 :: us => (s0 u0 us (List.ofFn v) : ℝ)) ^ 8 =
      ∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p),
        stepInvWeight7 x y (cfg.headBit p) (cfg.headBit p'.val) *
        ∑ us : Fin (n - j.val) → Bool, ∑ v : Fin j.val → Bool,
          if cfg.revState (List.ofFn us) = p'.val ∧ cfg.revState (List.ofFn v) = q then
            pairTerm8 x y (cfg.headBit p) (List.ofFn us) (List.ofFn v)
          else 0 := by
    intro j
    have hlen : n + 1 - j.castSucc.val = (n - j.val) + 1 := by simp only [Fin.val_castSucc]; omega
    let eu : (Bool × (Fin (n - j.val) → Bool)) ≃ (Fin (n + 1 - j.castSucc.val) → Bool) :=
      { toFun := fun ⟨b, f⟩ i => Fin.cases b f (finCongr hlen i)
        invFun := fun g => (g (finCongr hlen.symm 0), fun i => g (finCongr hlen.symm i.succ))
        left_inv := fun ⟨b, f⟩ => by
          ext <;> simp
        right_inv := fun g => by
          funext i
          have h := Fin.cases (motive := fun m =>
            Fin.cases (g (finCongr hlen.symm 0)) (fun k => g (finCongr hlen.symm k.succ)) m =
            g (finCongr hlen.symm m)) (by simp) (fun k => by simp) (finCongr hlen i)
          simpa using h }
    rw [← Fintype.sum_equiv eu (fun bu => ∑ v : Fin j.val → Bool,
      (if cfg.revState (bu.1 :: List.ofFn bu.2) = p ∧ cfg.revState (List.ofFn v) = q then
        (wordWeight x y (bu.1 :: List.ofFn bu.2) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
       else 0) * (s0 bu.1 (List.ofFn bu.2) (List.ofFn v) : ℝ) ^ 8) _]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (cfg.headBit p)]
      ·
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro us _
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        let p0 : Fin cfg.Q := ⟨cfg.revState (List.ofFn us), cfg.revState_lt hq0 hdelta _⟩
        by_cases hcond : cfg.delta (cfg.headBit p) p0.val = p ∧ cfg.revState (List.ofFn v) = q
        · have hp0_mem : p0 ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p) := by
            simp [hcond.1]
          rw [Finset.sum_eq_single p0]
          · have hst : cfg.revState (cfg.headBit p :: List.ofFn us) = p := hcond.1
            have hhead : (List.ofFn us).headD false = cfg.headBit p0.val :=
              (cfg.headBit_revState hq0 hh0 hdelta hhd (List.ofFn us)).symm
            simp only [hst, hcond.2, and_self, ↓reduceIte, p0, pairTerm8]
            rw [mul_inv, mul_pow, inv_wordWeight_pow7_cons hx hy, hhead]
            rw [mul_inv, mul_pow]
            ring
          · intro p' _ hp'
            have hne : cfg.revState (List.ofFn us) ≠ p'.val := fun h => hp' (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd hp0_mem h
        · have hnot : ¬ (cfg.revState (cfg.headBit p :: List.ofFn us) = p ∧ cfg.revState (List.ofFn v) = q) :=
            hcond
          simp only [hnot, ↓reduceIte, zero_mul]
          symm
          apply Finset.sum_eq_zero; intro p' hp'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          by_cases hmatch : cfg.revState (List.ofFn us) = p'.val ∧ cfg.revState (List.ofFn v) = q
          · exfalso
            apply hcond
            refine ⟨?_, hmatch.2⟩
            simpa [p0, hmatch.1] using hp'
          · simp [hmatch]
      · intro b _ hb
        apply Finset.sum_eq_zero; intro us _
        apply Finset.sum_eq_zero; intro v _
        have hne : cfg.revState (b :: List.ofFn us) ≠ p := by
          intro heq
          have h1 : cfg.headBit (cfg.revState (b :: List.ofFn us)) = b :=
            hhd b (cfg.revState (List.ofFn us)) (cfg.revState_lt hq0 hdelta _)
          rw [heq] at h1
          exact hb h1.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨b, us⟩
      have hLu : List.ofFn (eu (b, us)) = b :: List.ofFn us := by
        apply List.ext_getElem
        · simp [eu]; omega
        · intro i hi1 hi2
          cases i with
          | zero =>
            simp [eu, finCongr]
          | succ m =>
            simp [eu, finCongr]
      apply Finset.sum_congr rfl; intro v _
      rw [hLu]
  simp_rw [hReidx]
  rw [Finset.sum_comm]
  have hFactor :
      (∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p),
        ∑ j : Fin (n + 1),
          stepInvWeight7 x y (cfg.headBit p) (cfg.headBit p'.val) *
          ∑ us : Fin (n - j.val) → Bool, ∑ v : Fin j.val → Bool,
            if cfg.revState (List.ofFn us) = p'.val ∧ cfg.revState (List.ofFn v) = q then
              pairTerm8 x y (cfg.headBit p) (List.ofFn us) (List.ofFn v)
            else 0) =
      ∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p),
        stepInvWeight7 x y (cfg.headBit p) (cfg.headBit p'.val) *
        cfg.revStateSum8 x y (cfg.headBit p) p'.val q n := by
    apply Finset.sum_congr rfl; intro p' _
    rw [← Finset.mul_sum]; rfl
  rw [hFactor]
  let g : ℕ → ℝ := fun p' =>
    ((cfg.stepW (cfg.headBit p) (cfg.headBit p') * natPow8 (cfg.Rlookup (cfg.headBit p) p' q) : ℕ) : ℝ)
  have hEach :
      ∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p),
        stepInvWeight7 x y (cfg.headBit p) (cfg.headBit p'.val) *
        cfg.revStateSum8 x y (cfg.headBit p) p'.val q n ≤
      (∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p), g p'.val) *
        ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro p' _
    have hsw_nn : 0 ≤ stepInvWeight7 x y (cfg.headBit p) (cfg.headBit p'.val) := by
      unfold stepInvWeight7; split_ifs <;> positivity
    have hsum_nn := cfg.revStateSum8_nonneg hx hy (cfg.headBit p) p'.val q n
    have h1 := mul_le_mul (hStepW (cfg.headBit p) (cfg.headBit p'.val))
      (hIH (cfg.headBit p) p'.val q p'.isLt hq) hsum_nn (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    dsimp only [g]
    rw [Nat.cast_mul, natPow8_eq, Nat.cast_pow, mul_pow, mul_pow]
    ring
  have hList :
      ∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p), g p'.val ≤
      ((cfg.preds (cfg.headBit p) p).map g).sum := by
    apply finset_sum_le_list_sum_aux g (fun a => Nat.cast_nonneg _)
    intro p' hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    have := hpreds (cfg.headBit p) p'.val p'.isLt
    rwa [hp'] at this
  have hListEq : ((cfg.preds (cfg.headBit p) p).map g).sum = (cfg.sumPredsA p q : ℝ) := by
    dsimp only [sumPredsA, g]
    rw [sumPredsAux_cast]
  calc _ ≤ (∑ p' ∈ Finset.univ.filter (fun p' : Fin cfg.Q => cfg.delta (cfg.headBit p) p'.val = p), g p'.val) *
            ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := hEach
    _ ≤ (cfg.sumPredsA p q : ℝ) * ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := by
          rw [← hListEq]
          exact mul_le_mul_of_nonneg_right hList (by positivity)
    _ = ((cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := by ring

private lemma revStateSum8_B_branch_le (cfg : RevDfaCert) {x y cBase K : ℝ}
    (hx : 0 < x) (hy : 0 < y) (_hcBase : 0 ≤ cBase) (_hK : 0 ≤ K)
    (hq0 : cfg.q0 < cfg.Q) (hh0 : cfg.headBit cfg.q0 = false)
    (hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q)
    (hhd : ∀ b q, q < cfg.Q → cfg.headBit (cfg.delta b q) = b)
    (hpreds : ∀ b q, q < cfg.Q → q ∈ cfg.preds b (cfg.delta b q))
    (hwDen : 0 < cfg.wDen)
    (hwTT : x⁻¹ ^ 7 ≤ (cfg.wTT : ℝ) / (cfg.wDen : ℝ))
    (hwTF : (x * y)⁻¹ ^ 7 ≤ (cfg.wTF : ℝ) / (cfg.wDen : ℝ))
    (c : Bool) (p q n : ℕ) (hp : p < cfg.Q) (_hq : q < cfg.Q)
    (hIH : ∀ c' p' q', p' < cfg.Q → q' < cfg.Q →
      cfg.revStateSum8 x y c' p' q' n ≤ (cBase * (cfg.Rlookup c' p' q' : ℝ) * K ^ n) ^ 8) :
    ∑ k : Fin (n + 2), ∑ u : Fin (n + 1 - k.val) → Bool, ∑ v : Fin k.val → Bool,
      (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
        (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
       else 0) *
      (match List.ofFn v with
       | [] => (0 : ℝ)
       | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) ^ 8 ≤
    (if c && cfg.headBit q then 0 else ((cfg.sumPredsB p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8) := by
  have hwDen_pos : (0 : ℝ) < cfg.wDen := Nat.cast_pos.mpr hwDen
  have hStepW : ∀ b0 b1 : Bool, stepInvWeight7 x y b0 b1 ≤ (cfg.stepW b0 b1 : ℝ) / (cfg.wDen : ℝ) := by
    intro b0 b1
    dsimp only [stepInvWeight7, stepW]
    cases b0 <;> cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, div_self (ne_of_gt hwDen_pos)]; exact le_refl _
    · simp only [Bool.false_eq_true, ↓reduceIte, div_self (ne_of_gt hwDen_pos)]; exact le_refl _
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwTF
    · simp only [↓reduceIte]; exact hwTT
  cases hcb : (c && cfg.headBit q) with
  | true =>
    simp only [↓reduceIte]
    apply le_of_eq
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    by_cases hst : cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q
    · cases hLv : List.ofFn v with
      | nil => simp
      | cons v0 vs =>
        have hv0 : v0 = cfg.headBit q := by
          have := cfg.headBit_revState hq0 hh0 hdelta hhd (List.ofFn v)
          rw [hst.2, hLv, List.headD_cons] at this
          exact this.symm
        simp [hv0, hcb]
    · simp [hst]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Fin.sum_univ_succ]
    have hZero : ∑ u : Fin (n + 1 - (0 : Fin (n + 2)).val) → Bool,
        ∑ v : Fin (0 : Fin (n + 2)).val → Bool,
          (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
            (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
           else 0) *
          (match List.ofFn v with
           | [] => (0 : ℝ)
           | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) ^ 8 = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      have hv0 : List.ofFn v = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)
      rw [hv0]; simp
    rw [hZero, zero_add]
    have hReidx : ∀ j : Fin (n + 1),
        ∑ u : Fin (n + 1 - j.succ.val) → Bool, ∑ v : Fin j.succ.val → Bool,
          (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
            (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
           else 0) *
          (match List.ofFn v with
           | [] => (0 : ℝ)
           | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) ^ 8 =
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q),
          stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) *
          ∑ u : Fin (n - j.val) → Bool, ∑ vs : Fin j.val → Bool,
            if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn vs) = q'.val then
              pairTerm8 x y false (List.ofFn u) (List.ofFn vs)
            else 0 := by
      intro j
      have hsub : n + 1 - j.succ.val = n - j.val := by simp only [Fin.val_succ]; omega
      let eu : (Fin (n - j.val) → Bool) ≃ (Fin (n + 1 - j.succ.val) → Bool) :=
        Equiv.arrowCongr (finCongr hsub.symm) (Equiv.refl Bool)
      let ev : (Bool × (Fin j.val → Bool)) ≃ (Fin j.succ.val → Bool) :=
        { toFun := fun ⟨b, f⟩ i => Fin.cases b f (finCongr (Fin.val_succ j) i)
          invFun := fun g => (g (finCongr (Fin.val_succ j).symm 0), fun i => g (finCongr (Fin.val_succ j).symm i.succ))
          left_inv := fun ⟨b, f⟩ => by ext <;> simp
          right_inv := fun g => by
            funext i
            have h := Fin.cases (motive := fun m =>
              Fin.cases (g (finCongr (Fin.val_succ j).symm 0))
                (fun k => g (finCongr (Fin.val_succ j).symm k.succ)) m =
              g (finCongr (Fin.val_succ j).symm m)) (by simp) (fun k => by simp)
              (finCongr (Fin.val_succ j) i)
            simpa using h }
      rw [← Fintype.sum_equiv eu (fun u => ∑ v : Fin j.succ.val → Bool,
        (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
          (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
         else 0) *
        (match List.ofFn v with
         | [] => (0 : ℝ)
         | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) ^ 8) _]
      · have hInner : ∀ u : Fin (n - j.val) → Bool,
            ∑ v : Fin j.succ.val → Bool,
              (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn v) = q then
                (wordWeight x y (List.ofFn u) * wordWeight x y (List.ofFn v))⁻¹ ^ 7
               else 0) *
              (match List.ofFn v with
               | [] => (0 : ℝ)
               | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) ^ 8 =
            ∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q),
              stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) *
              ∑ vs : Fin j.val → Bool,
                if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn vs) = q'.val then
                  pairTerm8 x y false (List.ofFn u) (List.ofFn vs)
                else 0 := by
          intro u
          rw [← Fintype.sum_equiv ev (fun bv =>
            (if cfg.revState (List.ofFn u) = p ∧ cfg.revState (bv.1 :: List.ofFn bv.2) = q then
              (wordWeight x y (List.ofFn u) * wordWeight x y (bv.1 :: List.ofFn bv.2))⁻¹ ^ 7
             else 0) * (if c && bv.1 then 0 else (s0 false (List.ofFn u) (List.ofFn bv.2) : ℝ)) ^ 8) _]
          · rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (cfg.headBit q)]
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro vs _
              let q0' : Fin cfg.Q := ⟨cfg.revState (List.ofFn vs), cfg.revState_lt hq0 hdelta _⟩
              by_cases hcond : cfg.revState (List.ofFn u) = p ∧ cfg.delta (cfg.headBit q) q0'.val = q
              · have hq0_mem : q0' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q) := by
                  simp [hcond.2]
                rw [Finset.sum_eq_single q0']
                · have hst : cfg.revState (cfg.headBit q :: List.ofFn vs) = q := hcond.2
                  have hhead : (List.ofFn vs).headD false = cfg.headBit q0'.val :=
                    (cfg.headBit_revState hq0 hh0 hdelta hhd (List.ofFn vs)).symm
                  simp only [hcond.1, hst, and_self, hcb, Bool.false_eq_true, ↓reduceIte, q0', pairTerm8]
                  rw [mul_inv, mul_pow, inv_wordWeight_pow7_cons hx hy, hhead]
                  rw [mul_inv, mul_pow]
                  ring
                · intro q' _ hq'
                  have hne : cfg.revState (List.ofFn vs) ≠ q'.val := fun h => hq' (Fin.ext h.symm)
                  simp [hne]
                · intro h; exact absurd hq0_mem h
              · have hnot : ¬ (cfg.revState (List.ofFn u) = p ∧ cfg.revState (cfg.headBit q :: List.ofFn vs) = q) :=
                  hcond
                simp only [hnot, ↓reduceIte, zero_mul]
                symm
                apply Finset.sum_eq_zero; intro q' hq'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
                by_cases hmatch : cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn vs) = q'.val
                · exfalso
                  apply hcond
                  refine ⟨hmatch.1, ?_⟩
                  simpa [q0', hmatch.2] using hq'
                · simp [hmatch]
            · intro b _ hb
              apply Finset.sum_eq_zero; intro vs _
              have hne : cfg.revState (b :: List.ofFn vs) ≠ q := by
                intro heq
                have h1 : cfg.headBit (cfg.revState (b :: List.ofFn vs)) = b :=
                  hhd b (cfg.revState (List.ofFn vs)) (cfg.revState_lt hq0 hdelta _)
                rw [heq] at h1
                exact hb h1.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rintro ⟨b, vs⟩
            have hLv : List.ofFn (ev (b, vs)) = b :: List.ofFn vs := by
              apply List.ext_getElem
              · simp [ev]
              · intro i hi1 hi2
                cases i with
                | zero => simp [ev, finCongr]
                | succ m => simp [ev, finCongr]
            rw [hLv]
        simp_rw [hInner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q' _
        rw [← Finset.mul_sum]
      · intro u
        have hLu : List.ofFn (eu u) = List.ofFn u := by
          apply List.ext_getElem
          · simp [eu]
          · intro i hi1 hi2
            simp [eu, Equiv.arrowCongr]
        apply Finset.sum_congr rfl; intro v _
        rw [hLu]
    simp_rw [hReidx]
    rw [Finset.sum_comm]
    have hFactor :
        (∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q),
          ∑ j : Fin (n + 1),
            stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) *
            ∑ u : Fin (n - j.val) → Bool, ∑ vs : Fin j.val → Bool,
              if cfg.revState (List.ofFn u) = p ∧ cfg.revState (List.ofFn vs) = q'.val then
                pairTerm8 x y false (List.ofFn u) (List.ofFn vs)
              else 0) =
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q),
          stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) *
          cfg.revStateSum8 x y false p q'.val n := by
      apply Finset.sum_congr rfl; intro q' _
      rw [← Finset.mul_sum]; rfl
    rw [hFactor]
    let g : ℕ → ℝ := fun q' =>
      ((cfg.stepW (cfg.headBit q) (cfg.headBit q') * natPow8 (cfg.Rlookup false p q') : ℕ) : ℝ)
    have hEach :
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q),
          stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) *
          cfg.revStateSum8 x y false p q'.val n ≤
        (∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q), g q'.val) *
          ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro q' _
      have hsw_nn : 0 ≤ stepInvWeight7 x y (cfg.headBit q) (cfg.headBit q'.val) := by
        unfold stepInvWeight7; split_ifs <;> positivity
      have hsum_nn := cfg.revStateSum8_nonneg hx hy false p q'.val n
      have h1 := mul_le_mul (hStepW (cfg.headBit q) (cfg.headBit q'.val))
        (hIH false p q'.val hp q'.isLt) hsum_nn (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      dsimp only [g]
      rw [Nat.cast_mul, natPow8_eq, Nat.cast_pow, mul_pow, mul_pow]
      ring
    have hList :
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q), g q'.val ≤
        ((cfg.preds (cfg.headBit q) q).map g).sum := by
      apply finset_sum_le_list_sum_aux g (fun a => Nat.cast_nonneg _)
      intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      have := hpreds (cfg.headBit q) q'.val q'.isLt
      rwa [hq'] at this
    have hListEq : ((cfg.preds (cfg.headBit q) q).map g).sum = (cfg.sumPredsB p q : ℝ) := by
      dsimp only [sumPredsB, g]
      rw [sumPredsAux_cast]
    calc _ ≤ (∑ q' ∈ Finset.univ.filter (fun q' : Fin cfg.Q => cfg.delta (cfg.headBit q) q'.val = q), g q'.val) *
              ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := hEach
      _ ≤ (cfg.sumPredsB p q : ℝ) * ((cBase * K ^ n) ^ 8 / (cfg.wDen : ℝ)) := by
            rw [← hListEq]
            exact mul_le_mul_of_nonneg_right hList (by positivity)
      _ = ((cfg.sumPredsB p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := by ring

theorem shuffleMoment8_bound_of_revDfa (cfg : RevDfaCert) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hwTT : x⁻¹ ^ 7 ≤ (cfg.wTT : ℝ) / (cfg.wDen : ℝ))
    (hwTF : (x * y)⁻¹ ^ 7 ≤ (cfg.wTF : ℝ) / (cfg.wDen : ℝ))
    (hDfa : cfg.checkDfaSound = true)
    (hStates : ∀ p, p < cfg.Q →
      (∀ q, p ≤ q → q < cfg.Q → cfg.checkStateFalse p q = true) ∧
      (∀ q, q < cfg.Q → cfg.headBit q = true → cfg.checkStateTrue p q = true)) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ,
      shuffleMoment8 x y n ≤ C_T * ((cfg.kNum : ℝ) / (cfg.kDen : ℝ)) ^ (8 * n) := by
  simp only [checkDfaSound, Bool.and_eq_true, decide_eq_true_eq] at hDfa
  rcases hDfa with ⟨⟨⟨⟨⟨⟨⟨⟨hQ_pos, hq0_lt⟩, hh0⟩, hR0_pos⟩, hwDenBase_pos⟩, hwDen_def⟩, hkNum_pos⟩, hkDen_pos⟩, hLoop⟩
  have hwDen_eq : cfg.wDen = cfg.wDenBase ^ 8 := hwDen_def.trans (natPow8_eq cfg.wDenBase)
  have hwDen_pos : 0 < cfg.wDen := by rw [hwDen_eq]; exact pow_pos hwDenBase_pos 8
  have hwDenBase_r : (0 : ℝ) < cfg.wDenBase := Nat.cast_pos.mpr hwDenBase_pos
  have hwDen_cast : (cfg.wDen : ℝ) = (cfg.wDenBase : ℝ) ^ 8 := by exact_mod_cast hwDen_eq
  have hLoopS := cfg.checkDfaLoop_sound cfg.Q 0 hLoop
  have hdelta : ∀ b q, q < cfg.Q → cfg.delta b q < cfg.Q :=
    fun b q hq => (hLoopS q (Nat.zero_le _) (by omega) b).1
  have hhd : ∀ b q, q < cfg.Q → cfg.headBit (cfg.delta b q) = b :=
    fun b q hq => (hLoopS q (Nat.zero_le _) (by omega) b).2.1
  have hpreds : ∀ b q, q < cfg.Q → q ∈ cfg.preds b (cfg.delta b q) :=
    fun b q hq => (hLoopS q (Nat.zero_le _) (by omega) b).2.2.1
  let K : ℝ := (cfg.kNum : ℝ) / (cfg.kDen : ℝ)
  have hkDen_r : (0 : ℝ) < cfg.kDen := Nat.cast_pos.mpr hkDen_pos
  have hK_pos : 0 < K := div_pos (Nat.cast_pos.mpr hkNum_pos) hkDen_r
  let cBase : ℝ := 1
  have hcBase_pos : 0 < cBase := zero_lt_one
  have hInd : ∀ n c p q, p < cfg.Q → q < cfg.Q →
      cfg.revStateSum8 x y c p q n ≤ (cBase * (cfg.Rlookup c p q : ℝ) * K ^ n) ^ 8 := by
    intro n
    induction n with
    | zero =>
      intro c p q _ _
      rw [cfg.revStateSum8_zero]
      split_ifs with h
      · rcases h with ⟨hp0, hq0⟩
        subst hp0; subst hq0
        have hRge1 : (1 : ℝ) ≤ (cfg.Rlookup c cfg.q0 cfg.q0 : ℝ) := by
          have h1 : 1 ≤ cfg.Rlookup c cfg.q0 cfg.q0 := by
            unfold Rlookup; simp [hh0, Nat.ble_self_eq_true]; exact hR0_pos
          exact_mod_cast h1
        have hbase : (1 : ℝ) ≤ cBase * (cfg.Rlookup c cfg.q0 cfg.q0 : ℝ) * K ^ 0 := by
          dsimp only [cBase]; linarith [pow_zero K]
        calc (1 : ℝ) = 1 ^ 8 := by norm_num
          _ ≤ (cBase * (cfg.Rlookup c cfg.q0 cfg.q0 : ℝ) * K ^ 0) ^ 8 :=
              pow_le_pow_left₀ zero_le_one hbase 8
      · positivity
    | succ n ih =>
      have hStepCanon : ∀ c p q, p < cfg.Q → q < cfg.Q →
          (if c && cfg.headBit q then
            cfg.checkStateTrue p q = true ∧ cfg.Rlookup c p q = cfg.Rtrue p q
           else
            ∃ ru : ℕ,
              cfg.kDen * ru ≤ cfg.kNum * cfg.wDenBase * cfg.Rlookup c p q ∧
              cfg.sumPredsA p q ≤ natPow8 ru ∧
              cfg.sumPredsB p q ≤ natPow8 ((cfg.kNum * cfg.wDenBase * cfg.Rlookup c p q - cfg.kDen * ru) / cfg.kDen)) →
          cfg.revStateSum8 x y c p q (n + 1) ≤ (cBase * (cfg.Rlookup c p q : ℝ) * K ^ (n + 1)) ^ 8 := by
        intro c p q hp hq hCheck
        let Idx := Σ k : Fin (n + 2), (Fin (n + 1 - k.val) → Bool) × (Fin k.val → Bool)
        let w : Idx → ℝ := fun t =>
          if cfg.revState (List.ofFn t.2.1) = p ∧ cfg.revState (List.ofFn t.2.2) = q then
            (wordWeight x y (List.ofFn t.2.1) * wordWeight x y (List.ofFn t.2.2))⁻¹ ^ 7
          else 0
        let f1 : Idx → ℝ := fun t =>
          match List.ofFn t.2.1 with
          | [] => 0
          | u0 :: us => (s0 u0 us (List.ofFn t.2.2) : ℝ)
        let f2 : Idx → ℝ := fun t =>
          match List.ofFn t.2.2 with
          | [] => 0
          | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn t.2.1) vs : ℝ)
        have hw_nn : ∀ t ∈ (Finset.univ : Finset Idx), 0 ≤ w t := by
          intro t _; dsimp only [w]; split_ifs
          · have := mul_pos (wordWeight_pos hx hy (List.ofFn t.2.1))
              (wordWeight_pos hx hy (List.ofFn t.2.2))
            positivity
          · exact le_refl 0
        have hf1_nn : ∀ t ∈ (Finset.univ : Finset Idx), 0 ≤ f1 t := by
          intro t _; dsimp only [f1]; cases List.ofFn t.2.1 <;> positivity
        have hf2_nn : ∀ t ∈ (Finset.univ : Finset Idx), 0 ≤ f2 t := by
          intro t _; dsimp only [f2]
          cases List.ofFn t.2.2 with
          | nil => exact le_refl 0
          | cons v0 vs => dsimp only; split_ifs <;> positivity
        have hEqSum : cfg.revStateSum8 x y c p q (n + 1) =
            ∑ t : Idx, w t * (f1 t + f2 t) ^ 8 := by
          unfold revStateSum8
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl; intro k _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          dsimp only [w, f1, f2, pairTerm8]
          have hlen_sum : (List.ofFn u).length + (List.ofFn v).length = n + 1 := by
            simp only [List.length_ofFn]; omega
          have hs0_eq : (s0 c (List.ofFn u) (List.ofFn v) : ℝ) =
              (match List.ofFn u with
               | [] => (0 : ℝ)
               | u0 :: us => (s0 u0 us (List.ofFn v) : ℝ)) +
              (match List.ofFn v with
               | [] => (0 : ℝ)
               | v0 :: vs => if c && v0 then 0 else (s0 false (List.ofFn u) vs : ℝ)) := by
            cases hLu : List.ofFn u with
            | nil =>
              cases hLv : List.ofFn v with
              | nil => rw [hLu, hLv] at hlen_sum; simp at hlen_sum
              | cons v0 vs =>
                simp only [s0, s0_false_nil_left, zero_add]
                split_ifs <;> simp
            | cons u0 us =>
              cases hLv : List.ofFn v with
              | nil => simp [s0_nil_right]
              | cons v0 vs =>
                simp only [s0, Nat.cast_add]
                congr 1; split_ifs <;> simp
          split_ifs
          · rw [hs0_eq]
          · ring
        have hSumA : ∑ t : Idx, w t * f1 t ^ 8 ≤
            ((cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := by
          rw [Fintype.sum_sigma]
          simp_rw [Fintype.sum_prod_type]
          exact cfg.revStateSum8_A_branch_le hx hy (le_of_lt hcBase_pos) (le_of_lt hK_pos)
            hq0_lt hh0 hdelta hhd hpreds hwDen_pos hwTT hwTF p q n hp hq ih
        have hSumB : ∑ t : Idx, w t * f2 t ^ 8 ≤
            (if c && cfg.headBit q then 0
             else ((cfg.sumPredsB p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8) := by
          rw [Fintype.sum_sigma]
          simp_rw [Fintype.sum_prod_type]
          exact cfg.revStateSum8_B_branch_le hx hy (le_of_lt hcBase_pos) (le_of_lt hK_pos)
            hq0_lt hh0 hdelta hhd hpreds hwDen_pos hwTT hwTF c p q n hp hq ih
        rw [hEqSum]
        cases hcb : (c && cfg.headBit q) with
        | true =>
          simp only [hcb, ↓reduceIte] at hCheck hSumB
          rcases hCheck with ⟨hTrue, hR_eq⟩
          simp only [checkStateTrue, Nat.ble_eq] at hTrue
          let rvNat : ℕ := (cfg.kNum * cfg.wDenBase * cfg.Rtrue p q) / cfg.kDen
          have hrv_mul : cfg.kDen * rvNat ≤ cfg.kNum * cfg.wDenBase * cfg.Rtrue p q :=
            Nat.mul_div_le _ _
          have hrv_le : (rvNat : ℝ) / (cfg.wDenBase : ℝ) ≤ K * (cfg.Rtrue p q : ℝ) := by
            have hmulR : (cfg.kDen : ℝ) * (rvNat : ℝ) ≤
                (cfg.kNum : ℝ) * (cfg.wDenBase : ℝ) * (cfg.Rtrue p q : ℝ) := by
              exact_mod_cast hrv_mul
            dsimp only [K]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hwDenBase_r hkDen_r]
            linarith
          have hTrueR : (cfg.sumPredsA p q : ℝ) ≤ (rvNat : ℝ) ^ 8 := by
            have := hTrue
            rw [natPow8_eq] at this
            exact_mod_cast this
          have hA_bound : ∑ t : Idx, w t * f1 t ^ 8 ≤
              (cBase * (cfg.Rlookup c p q : ℝ) * K ^ (n + 1)) ^ 8 := by
            refine le_trans hSumA ?_
            rw [hR_eq]
            have hdiv : (cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ) ≤
                (K * (cfg.Rtrue p q : ℝ)) ^ 8 := by
              rw [hwDen_cast]
              have h1 : (cfg.sumPredsA p q : ℝ) / (cfg.wDenBase : ℝ) ^ 8 ≤
                  ((rvNat : ℝ) / (cfg.wDenBase : ℝ)) ^ 8 := by
                rw [div_pow]
                exact div_le_div_of_nonneg_right hTrueR (by positivity)
              exact le_trans h1 (pow_le_pow_left₀ (by positivity) hrv_le 8)
            calc ((cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8
                ≤ (K * (cfg.Rtrue p q : ℝ)) ^ 8 * (cBase * K ^ n) ^ 8 :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (cBase * (cfg.Rtrue p q : ℝ) * K ^ (n + 1)) ^ 8 := by
                  rw [pow_succ]; ring
          have hB_bound : ∑ t : Idx, w t * f2 t ^ 8 ≤ (0 : ℝ) ^ 8 := by
            simpa using hSumB
          have hM := minkowski_8_weighted_two Finset.univ w f1 f2 hw_nn hf1_nn hf2_nn
            (by positivity) (le_refl 0) hA_bound hB_bound
          simpa using hM
        | false =>
          simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hCheck hSumB
          rcases hCheck with ⟨ruNat, hu_le, hA_nat, hB_nat⟩
          let rvNat : ℕ := (cfg.kNum * cfg.wDenBase * cfg.Rlookup c p q - cfg.kDen * ruNat) / cfg.kDen
          let uR : ℝ := (ruNat : ℝ) / (cfg.wDenBase : ℝ)
          let vR : ℝ := (rvNat : ℝ) / (cfg.wDenBase : ℝ)
          have huv_le : uR + vR ≤ K * (cfg.Rlookup c p q : ℝ) := by
            have hnat : cfg.kDen * (ruNat + rvNat) ≤ cfg.kNum * cfg.wDenBase * cfg.Rlookup c p q := by
              have hdiv_le : cfg.kDen * rvNat ≤ cfg.kNum * cfg.wDenBase * cfg.Rlookup c p q - cfg.kDen * ruNat :=
                Nat.mul_div_le _ _
              rw [mul_add]; omega
            have hR : (cfg.kDen : ℝ) * ((ruNat : ℝ) + (rvNat : ℝ)) ≤
                (cfg.kNum : ℝ) * (cfg.wDenBase : ℝ) * (cfg.Rlookup c p q : ℝ) := by
              exact_mod_cast hnat
            dsimp only [uR, vR, K]
            rw [← add_div, div_mul_eq_mul_div, div_le_div_iff₀ hwDenBase_r hkDen_r]
            linarith
          have hA_real : (cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ) ≤ uR ^ 8 := by
            have h1 : (cfg.sumPredsA p q : ℝ) ≤ (ruNat : ℝ) ^ 8 := by
              rw [natPow8_eq] at hA_nat; exact_mod_cast hA_nat
            rw [hwDen_cast]; dsimp only [uR]; rw [div_pow]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          have hB_real : (cfg.sumPredsB p q : ℝ) / (cfg.wDen : ℝ) ≤ vR ^ 8 := by
            have h1 : (cfg.sumPredsB p q : ℝ) ≤ (rvNat : ℝ) ^ 8 := by
              rw [natPow8_eq] at hB_nat; exact_mod_cast hB_nat
            rw [hwDen_cast]; dsimp only [vR]; rw [div_pow]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          have hA_bound : ∑ t : Idx, w t * f1 t ^ 8 ≤ (uR * (cBase * K ^ n)) ^ 8 := by
            calc ∑ t : Idx, w t * f1 t ^ 8
                ≤ ((cfg.sumPredsA p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := hSumA
              _ ≤ uR ^ 8 * (cBase * K ^ n) ^ 8 := mul_le_mul_of_nonneg_right hA_real (by positivity)
              _ = (uR * (cBase * K ^ n)) ^ 8 := by ring
          have hB_bound : ∑ t : Idx, w t * f2 t ^ 8 ≤ (vR * (cBase * K ^ n)) ^ 8 := by
            calc ∑ t : Idx, w t * f2 t ^ 8
                ≤ ((cfg.sumPredsB p q : ℝ) / (cfg.wDen : ℝ)) * (cBase * K ^ n) ^ 8 := hSumB
              _ ≤ vR ^ 8 * (cBase * K ^ n) ^ 8 := mul_le_mul_of_nonneg_right hB_real (by positivity)
              _ = (vR * (cBase * K ^ n)) ^ 8 := by ring
          have hM := minkowski_8_weighted_two Finset.univ w f1 f2 hw_nn hf1_nn hf2_nn
            (by dsimp only [uR]; positivity) (by dsimp only [vR]; positivity) hA_bound hB_bound
          have hpow_le : ((uR + vR) * (cBase * K ^ n)) ^ 8 ≤
              (cBase * (cfg.Rlookup c p q : ℝ) * K ^ (n + 1)) ^ 8 := by
            have hinner : (uR + vR) * (cBase * K ^ n) ≤ cBase * (cfg.Rlookup c p q : ℝ) * K ^ (n + 1) := by
              calc (uR + vR) * (cBase * K ^ n)
                  ≤ (K * (cfg.Rlookup c p q : ℝ)) * (cBase * K ^ n) :=
                    mul_le_mul_of_nonneg_right huv_le (by positivity)
                _ = cBase * (cfg.Rlookup c p q : ℝ) * K ^ (n + 1) := by rw [pow_succ]; ring
            exact pow_le_pow_left₀ (by dsimp only [uR, vR]; positivity) hinner 8
          exact le_trans (by simpa only [← add_mul] using hM) hpow_le
      have hStepFalseCanon : ∀ p q, p ≤ q → p < cfg.Q → q < cfg.Q →
          cfg.revStateSum8 x y false p q (n + 1) ≤ (cBase * (cfg.Rlookup false p q : ℝ) * K ^ (n + 1)) ^ 8 := by
        intro p q hpq hp hq
        have hFalse := (hStates p hp).1 q hpq hq
        unfold checkStateFalse at hFalse
        dsimp only at hFalse
        have hRpq : cfg.Rlookup false p q = cfg.Rfalse p q := by
          unfold Rlookup; simp [Nat.ble_eq.mpr hpq]
        have hRqp : cfg.Rlookup false q p = cfg.Rfalse p q := by rw [cfg.Rlookup_false_symm, hRpq]
        cases hfl : cfg.symFlip p q with
        | false =>
          simp only [hfl] at hFalse
          cases hle : Nat.ble (cfg.kDen * cfg.uWit p q) (cfg.kNum * cfg.wDenBase * cfg.Rfalse p q) with
          | false => simp [hle] at hFalse
          | true =>
            simp only [hle, Bool.and_eq_true, Nat.ble_eq] at hFalse
            apply hStepCanon false p q hp hq
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRpq]
            exact ⟨cfg.uWit p q, Nat.ble_eq.mp hle, hFalse.1, hFalse.2⟩
        | true =>
          simp only [hfl] at hFalse
          cases hle : Nat.ble (cfg.kDen * cfg.uWit p q) (cfg.kNum * cfg.wDenBase * cfg.Rfalse p q) with
          | false => simp [hle] at hFalse
          | true =>
            simp only [hle, Bool.and_eq_true, Nat.ble_eq] at hFalse
            rw [cfg.revStateSum8_false_symm x y p q (n + 1), cfg.Rlookup_false_symm p q]
            apply hStepCanon false q p hq hp
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRqp]
            exact ⟨cfg.uWit p q, Nat.ble_eq.mp hle, hFalse.1, hFalse.2⟩
      intro c p q hp hq
      cases c with
      | false =>
        by_cases hpq : p ≤ q
        · exact hStepFalseCanon p q hpq hp hq
        · rw [cfg.revStateSum8_false_symm x y p q (n + 1), cfg.Rlookup_false_symm p q]
          exact hStepFalseCanon q p (by omega) hq hp
      | true =>
        cases hbq : cfg.headBit q with
        | true =>
          apply hStepCanon true p q hp hq
          simp only [Bool.true_and, hbq, ↓reduceIte]
          exact ⟨(hStates p hp).2 q hq hbq, by unfold Rlookup; simp [hbq]⟩
        | false =>
          rw [cfg.revStateSum8_true_eq_false_of_headBit_false hq0_lt hh0 hdelta hhd x y p q (n + 1) hbq,
              cfg.Rlookup_true_of_headBit_false p q hbq]
          by_cases hpq : p ≤ q
          · exact hStepFalseCanon p q hpq hp hq
          · rw [cfg.revStateSum8_false_symm x y p q (n + 1), cfg.Rlookup_false_symm p q]
            exact hStepFalseCanon q p (by omega) hq hp
  let C_T : ℝ := 1 + ∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, (cBase * (cfg.Rlookup false p.val q.val : ℝ)) ^ 8
  have hCT_pos : 0 < C_T := by
    have hnn : 0 ≤ ∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, (cBase * (cfg.Rlookup false p.val q.val : ℝ)) ^ 8 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    linarith
  refine ⟨C_T, hCT_pos, fun n => ?_⟩
  rw [← cfg.sum_revStateSum8_eq_shuffleMoment8 hq0_lt hdelta x y n]
  calc ∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, cfg.revStateSum8 x y false p.val q.val n
      ≤ ∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, (cBase * (cfg.Rlookup false p.val q.val : ℝ) * K ^ n) ^ 8 :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hInd n false p.val q.val p.isLt q.isLt))
    _ = (∑ p : Fin cfg.Q, ∑ q : Fin cfg.Q, (cBase * (cfg.Rlookup false p.val q.val : ℝ)) ^ 8) * K ^ (8 * n) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro q _
        rw [mul_pow, ← pow_mul, mul_comm n 8]
    _ ≤ C_T * K ^ (8 * n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [C_T]; linarith

theorem shuffleMoment8_bound_of_revDfa_all (cfg : RevDfaCert) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hwTT : x⁻¹ ^ 7 ≤ (cfg.wTT : ℝ) / (cfg.wDen : ℝ))
    (hwTF : (x * y)⁻¹ ^ 7 ≤ (cfg.wTF : ℝ) / (cfg.wDen : ℝ))
    (hDfa : cfg.checkDfaSound = true)
    (hAll : cfg.checkPRange cfg.Q 0 = true) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ,
      shuffleMoment8 x y n ≤ C_T * ((cfg.kNum : ℝ) / (cfg.kDen : ℝ)) ^ (8 * n) :=
  cfg.shuffleMoment8_bound_of_revDfa hx hy hwTT hwTF hDfa (fun p hp =>
    cfg.checkPRange_sound cfg.Q 0 hAll p (Nat.zero_le _) (by omega))

end

end RevDfaCert


private def microRevDfaCert : RevDfaCert where
  Q := 2
  q0 := 0
  headBit := fun q => q == 1
  delta := fun b _ => if b then 1 else 0
  preds := fun b q => if b == (q == 1) then [0, 1] else []
  Rfalse := fun _ _ => 1
  Rtrue := fun _ _ => 1
  uWit := fun _ _ => 2
  symFlip := fun _ _ => false
  wDenBase := 1
  wDen := 1
  wTT := 1
  wTF := 1
  kNum := 4
  kDen := 1

private theorem microRevDfaCert_dfa : microRevDfaCert.checkDfaSound = true := by
  decide +kernel

private theorem microRevDfaCert_all : microRevDfaCert.checkPRange 2 0 = true := by
  decide +kernel

private theorem microRevDfaCert_smoke :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ n : ℕ, shuffleMoment8 1 1 n ≤ C_T * (4 : ℝ) ^ (8 * n) := by
  have h := microRevDfaCert.shuffleMoment8_bound_of_revDfa_all
    zero_lt_one zero_lt_one (by norm_num [microRevDfaCert])
    (by norm_num [microRevDfaCert])
    microRevDfaCert_dfa microRevDfaCert_all
  simpa [microRevDfaCert] using h

end Av1324C30aUB

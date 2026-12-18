module

public import C30aV2.Defs
public import C30aV2.DominoBijections
public import C30aV2.HolderMinkowski
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Av1324C30aUB

open Polynomial


lemma wordOnes_append (u v : List Bool) :
    wordOnes (u ++ v) = wordOnes u + wordOnes v := by
  induction u with
  | nil => simp [wordOnes]
  | cons b bs ih => simp [wordOnes, ih, Nat.add_assoc]

lemma wordRunsAux_append (prev : Bool) (u v : List Bool) :
    wordRunsAux prev (u ++ v) = wordRunsAux prev u + wordRunsAux (u.getLastD prev) v := by
  induction u generalizing prev with
  | nil => simp [wordRunsAux]
  | cons b bs ih =>
    simp only [List.cons_append, wordRunsAux, List.getLastD_cons, ih b, Nat.add_assoc]

lemma wordRunsAux_of_head_false (prev : Bool) (v : List Bool) (hv : v.headD false = false) :
    wordRunsAux prev v = wordRuns v := by
  cases v with
  | nil => rfl
  | cons b bs =>
    simp only [List.headD_cons] at hv
    subst hv
    simp [wordRuns, wordRunsAux]

lemma wordRuns_append_of_last_false (u v : List Bool) (hu : u.getLastD false = false) :
    wordRuns (u ++ v) = wordRuns u + wordRuns v := by
  unfold wordRuns
  rw [wordRunsAux_append, hu]

lemma wordRuns_append_of_head_false (u v : List Bool) (hv : v.headD false = false) :
    wordRuns (u ++ v) = wordRuns u + wordRuns v := by
  unfold wordRuns
  rw [wordRunsAux_append, wordRunsAux_of_head_false _ v hv]
  rfl

lemma wordWeight_append_of_last_false (x y : ℝ) (u v : List Bool) (hu : u.getLastD false = false) :
    wordWeight x y (u ++ v) = wordWeight x y u * wordWeight x y v := by
  unfold wordWeight
  rw [wordOnes_append, wordRuns_append_of_last_false u v hu, pow_add, pow_add]
  ring

lemma wordWeight_append_of_head_false (x y : ℝ) (u v : List Bool) (hv : v.headD false = false) :
    wordWeight x y (u ++ v) = wordWeight x y u * wordWeight x y v := by
  unfold wordWeight
  rw [wordOnes_append, wordRuns_append_of_head_false u v hv, pow_add, pow_add]
  ring

lemma wordWeight_append_false (x y : ℝ) (u : List Bool) :
    wordWeight x y (u ++ [false]) = wordWeight x y u := by
  rw [wordWeight_append_of_head_false x y u [false] rfl]
  simp [wordWeight, wordOnes, wordRuns, wordRunsAux]

lemma wordWeight_insert_true_after_false (x y : ℝ) (u v : List Bool)
    (hu : u.getLastD false = false) :
    wordWeight x y (u ++ (true :: v)) =
      (if v.headD false then x else x * y) * wordWeight x y (u ++ v) := by
  rw [wordWeight_append_of_last_false x y u (true :: v) hu,
      wordWeight_append_of_last_false x y u v hu,
      wordWeight_cons_eq true v]
  simp only [↓reduceIte]
  ring

private lemma list_getLastD_append_singleton {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [List.getLastD]

private lemma list_headD_eq_getElem {α : Type*} (l : List α) (d : α) (hl : 0 < l.length) :
    l.headD d = l[0] := by
  cases l with
  | nil => simp at hl
  | cons a as => rfl

lemma list_getLastD_map_range_false (f : ℕ → Bool) (m : ℕ)
    (hlast : 0 < m → f (m - 1) = false) :
    ((List.range m).map f).getLastD false = false := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [List.range_succ, List.map_append, List.map_singleton, list_getLastD_append_singleton]
    exact hlast (Nat.zero_lt_succ k)

lemma list_headD_map_range_false (f : ℕ → Bool) (m : ℕ)
    (hfirst : 0 < m → f 0 = false) :
    ((List.range m).map f).headD false = false := by
  cases m with
  | zero => rfl
  | succ k =>
    have h0 : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [h0, List.map_cons, List.headD_cons]
    exact hfirst (Nat.zero_lt_succ k)


def dominoYBlueBit {n : ℕ} (D : Domino n) (b : ℕ) : Bool :=
  if h : D.1.2.val + b + 1 < n then
    decide (D.1.1.symm ⟨D.1.2.val + b, by omega⟩ < D.1.1.symm ⟨D.1.2.val + b + 1, h⟩)
  else false

def dominoYBlueWord {n : ℕ} (D : Domino n) : List Bool :=
  (List.range (n - D.1.2.val)).map (dominoYBlueBit D)

def dominoYRedBit {n : ℕ} (D : Domino n) (r : ℕ) : Bool :=
  if h : 0 < r ∧ r < D.1.2.val then
    decide (D.1.1.symm ⟨r - 1, by have := D.1.2.isLt; omega⟩ <
            D.1.1.symm ⟨r, by have := D.1.2.isLt; omega⟩)
  else false

def dominoYRedWord {n : ℕ} (D : Domino n) : List Bool :=
  (List.range D.1.2.val).map (dominoYRedBit D)

lemma dominoYBlueWord_last_false {n : ℕ} (D : Domino n) :
    (dominoYBlueWord D).getLastD false = false := by
  unfold dominoYBlueWord
  apply list_getLastD_map_range_false
  intro hm
  unfold dominoYBlueBit
  have hnot : ¬ (D.1.2.val + (n - D.1.2.val - 1) + 1 < n) := by omega
  simp [hnot]

lemma dominoYRedWord_head_false {n : ℕ} (D : Domino n) :
    (dominoYRedWord D).headD false = false := by
  unfold dominoYRedWord
  apply list_headD_map_range_false
  intro _
  simp [dominoYRedBit]

private lemma orderIso_fin_id {c : ℕ} (h : Fin c ≃o Fin c) (i : Fin c) : h i = i := by
  have hge : ∀ (e : Fin c ≃o Fin c) (k : ℕ) (hk : k < c), k ≤ (e ⟨k, hk⟩).val := by
    intro e k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))
      have hlt' : (e ⟨m, by omega⟩).val < (e ⟨m + 1, hm⟩).val := hlt
      omega
  have h1 : i.val ≤ (h i).val := hge h i.val i.isLt
  have h2 : (h i).val ≤ (h.symm (h i)).val := hge h.symm (h i).val (h i).isLt
  rw [OrderIso.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)

private lemma orderIso_fin_eq {c : ℕ} {α : Type*} [LinearOrder α]
    (f g : Fin c ≃o α) (i : Fin c) : f i = g i := by
  have hid := orderIso_fin_id (g.trans f.symm) i
  have h1 := congrArg f hid
  simpa using h1.symm

lemma dominoYBlueWord_eq {n : ℕ} (D : Domino n) :
    dominoYBlueWord D = ascBot (domBluePerm D).1.symm := by
  unfold dominoYBlueWord ascBot
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hk_le : D.1.2.val ≤ n := Nat.le_of_lt_succ D.1.2.isLt
  unfold dominoYBlueBit
  by_cases hlt : j + 1 < n - D.1.2.val
  · have hlt' : D.1.2.val + j + 1 < n := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    have hcard : (domBlueSet D).card = n - D.1.2.val := domBlueSet_card D
    have hcardY : ((domBlueSet D).image D.1.1).card = n - D.1.2.val := by
      rw [Finset.card_image_of_injective _ D.1.1.injective]; exact hcard
    let eX : Fin (n - D.1.2.val) ≃o domBlueSet D := (domBlueSet D).orderIsoOfFin hcard
    let eY : Fin (n - D.1.2.val) ≃o ((domBlueSet D).image D.1.1) :=
      ((domBlueSet D).image D.1.1).orderIsoOfFin hcardY
    have hmem_img : ∀ y : Fin n, y ∈ (domBlueSet D).image D.1.1 ↔ D.1.2.val ≤ y.val := by
      intro y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        exact Finset.mem_image.mpr ⟨D.1.1.symm y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩
    have hfY_surj : Function.Surjective (fun idx : Fin (n - D.1.2.val) =>
        (⟨⟨D.1.2.val + idx.val, by have := idx.isLt; omega⟩,
          (hmem_img _).mpr (by dsimp only; omega)⟩ : (domBlueSet D).image D.1.1)) := by
      rintro ⟨y, hy⟩
      have hky := (hmem_img y).mp hy
      refine ⟨⟨y.val - D.1.2.val, by have := y.isLt; omega⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext; dsimp only; omega
    let fY_iso : Fin (n - D.1.2.val) ≃o ((domBlueSet D).image D.1.1) :=
      { toEquiv := Equiv.ofBijective _ ⟨fun a b h => by
            have hv := congrArg (fun z : (domBlueSet D).image D.1.1 => z.1.val) h
            dsimp only at hv; exact Fin.ext (by omega), hfY_surj⟩
        map_rel_iff' := by
          intro a b; change D.1.2.val + a.val ≤ D.1.2.val + b.val ↔ a.val ≤ b.val; omega }
    have heY_eq : ∀ idx : Fin (n - D.1.2.val), (eY idx).1 = ⟨D.1.2.val + idx.val, by have := idx.isLt; omega⟩ := by
      intro idx
      exact congrArg Subtype.val (orderIso_fin_eq eY fY_iso idx)
    have hiff : (domBluePerm D).1.symm ⟨j, hj⟩ < (domBluePerm D).1.symm ⟨j + 1, hlt⟩ ↔
        D.1.1.symm ⟨D.1.2.val + j, by omega⟩ < D.1.1.symm ⟨D.1.2.val + j + 1, hlt'⟩ := by
      change eX.symm ⟨D.1.1.symm (eY ⟨j, hj⟩).1, _⟩ < eX.symm ⟨D.1.1.symm (eY ⟨j + 1, hlt⟩).1, _⟩ ↔ _
      rw [OrderIso.lt_iff_lt]
      change D.1.1.symm (eY ⟨j, hj⟩).1 < D.1.1.symm (eY ⟨j + 1, hlt⟩).1 ↔ _
      rw [heY_eq ⟨j, hj⟩, heY_eq ⟨j + 1, hlt⟩]
      have h1 : (⟨D.1.2.val + (j + 1), by omega⟩ : Fin n) = ⟨D.1.2.val + j + 1, hlt'⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1]
    simp [hiff]
  · have hlt' : ¬ (D.1.2.val + j + 1 < n) := by omega
    simp [hlt, hlt']

lemma dominoYRedWord_eq {n : ℕ} (D : Domino n) :
    dominoYRedWord D = ascTop (domRedPerm D).1.symm := by
  unfold dominoYRedWord ascTop
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hk_le : D.1.2.val ≤ n := Nat.le_of_lt_succ D.1.2.isLt
  unfold dominoYRedBit
  by_cases hpos : 0 < j
  · have hcond : 0 < j ∧ j < D.1.2.val := ⟨hpos, hj⟩
    simp only [hcond]
    have hcard : (domRedSet D).card = D.1.2.val := domRedSet_card D
    have hcardY : ((domRedSet D).image D.1.1).card = D.1.2.val := by
      rw [Finset.card_image_of_injective _ D.1.1.injective]; exact hcard
    let eX : Fin D.1.2.val ≃o domRedSet D := (domRedSet D).orderIsoOfFin hcard
    let eY : Fin D.1.2.val ≃o ((domRedSet D).image D.1.1) :=
      ((domRedSet D).image D.1.1).orderIsoOfFin hcardY
    have hmem_img : ∀ y : Fin n, y ∈ (domRedSet D).image D.1.1 ↔ y.val < D.1.2.val := by
      intro y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        exact Finset.mem_image.mpr ⟨D.1.1.symm y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩
    have hfY_surj : Function.Surjective (fun idx : Fin D.1.2.val =>
        (⟨⟨idx.val, by have := idx.isLt; omega⟩,
          (hmem_img _).mpr idx.isLt⟩ : (domRedSet D).image D.1.1)) := by
      rintro ⟨y, hy⟩
      refine ⟨⟨y.val, (hmem_img y).mp hy⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext; rfl
    let fY_iso : Fin D.1.2.val ≃o ((domRedSet D).image D.1.1) :=
      { toEquiv := Equiv.ofBijective _ ⟨fun a b h => by
            have hv := congrArg (fun z : (domRedSet D).image D.1.1 => z.1.val) h
            dsimp only at hv; exact Fin.ext hv, hfY_surj⟩
        map_rel_iff' := by
          intro a b; change a.val ≤ b.val ↔ a.val ≤ b.val; rfl }
    have heY_eq : ∀ idx : Fin D.1.2.val, (eY idx).1 = ⟨idx.val, by have := idx.isLt; omega⟩ := by
      intro idx
      exact congrArg Subtype.val (orderIso_fin_eq eY fY_iso idx)
    have hiff : (domRedPerm D).1.symm ⟨j - 1, by omega⟩ < (domRedPerm D).1.symm ⟨j, hj⟩ ↔
        D.1.1.symm ⟨j - 1, by omega⟩ < D.1.1.symm ⟨j, by omega⟩ := by
      change eX.symm ⟨D.1.1.symm (eY ⟨j - 1, by omega⟩).1, _⟩ <
             eX.symm ⟨D.1.1.symm (eY ⟨j, hj⟩).1, _⟩ ↔ _
      rw [OrderIso.lt_iff_lt]
      change D.1.1.symm (eY ⟨j - 1, by omega⟩).1 < D.1.1.symm (eY ⟨j, hj⟩).1 ↔ _
      rw [heY_eq ⟨j - 1, by omega⟩, heY_eq ⟨j, hj⟩]
    simp [hiff]
  · have hnot : ¬ (0 < j ∧ j < D.1.2.val) := by omega
    simp [hnot]


def domWeight (x y : ℝ) {n : ℕ} (D : Domino n) : ℝ :=
  wordWeight x y (dominoYBlueWord D) * wordWeight x y (dominoYRedWord D)

lemma sum_domWeight_eq_weightedDominoSum (x y : ℝ) (n : ℕ) :
    ∑ D : Domino n, domWeight x y D = weightedDominoSum x y n := by
  unfold domWeight weightedDominoSum
  apply Finset.sum_congr rfl
  intro D _
  rw [dominoYBlueWord_eq, dominoYRedWord_eq]

def extraSlotBit {n : ℕ} (D : Domino n) (u : ℕ) : Bool :=
  dominoYBlueBit D (u - D.1.2.val)

noncomputable def slotFactor (y : ℝ) (b : Bool) : Polynomial ℝ :=
  if b then X else 1 + C y * (X - 1)

lemma slotFactor_eval_one (y : ℝ) (b : Bool) : (slotFactor y b).eval 1 = 1 := by
  cases b <;> simp [slotFactor]

noncomputable def phiPoly (y : ℝ) {n : ℕ} (D : Domino n) : Polynomial ℝ :=
  ∏ u ∈ extraBlueSet D, slotFactor y (extraSlotBit D u)

lemma phiPoly_eval_one (y : ℝ) {n : ℕ} (D : Domino n) : (phiPoly y D).eval 1 = 1 := by
  unfold phiPoly
  rw [← Polynomial.coe_evalRingHom, map_prod]
  apply Finset.prod_eq_one
  intro u _
  exact slotFactor_eval_one y (extraSlotBit D u)

noncomputable def dominoPolyXY (x y : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ D : Domino n, C (domWeight x y D) * phiPoly y D

noncomputable def dominoGPolyXY (x y : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ D : DominoG n, C (domWeight x y D.1) * phiPoly y D.1

lemma dominoPolyXY_eval_one (x y : ℝ) (n : ℕ) :
    (dominoPolyXY x y n).eval 1 = weightedDominoSum x y n := by
  unfold dominoPolyXY
  rw [← Polynomial.coe_evalRingHom, map_sum, ← sum_domWeight_eq_weightedDominoSum]
  apply Finset.sum_congr rfl
  intro D _
  simp [Polynomial.coe_evalRingHom, phiPoly_eval_one]

lemma dominoPolyXY_zero (x y : ℝ) : dominoPolyXY x y 0 = 1 := by
  have hcard : Fintype.card (Domino 0) = 1 := by decide
  have huniq : ∀ D : Domino 0, C (domWeight x y D) * phiPoly y D = 1 := by
    intro D
    have hbw : dominoYBlueWord D = [] := by simp [dominoYBlueWord]
    have hrw : dominoYRedWord D = [] := by simp [dominoYRedWord]
    have hw : domWeight x y D = 1 := by simp [domWeight, hbw, hrw, wordWeight, wordOnes, wordRuns, wordRunsAux]
    have hphi : phiPoly y D = 1 := by simp [phiPoly, extraBlueSet]
    rw [hw, hphi, map_one, mul_one]
  unfold dominoPolyXY
  rw [Finset.sum_congr rfl (fun D _ => huniq D), Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

lemma dominoGPolyXY_zero (x y : ℝ) : dominoGPolyXY x y 0 = 1 := by
  have hcard : Fintype.card (DominoG 0) = 1 := by decide
  have huniq : ∀ D : DominoG 0, C (domWeight x y D.1) * phiPoly y D.1 = 1 := by
    intro D
    have hbw : dominoYBlueWord D.1 = [] := by simp [dominoYBlueWord]
    have hrw : dominoYRedWord D.1 = [] := by simp [dominoYRedWord]
    have hw : domWeight x y D.1 = 1 := by simp [domWeight, hbw, hrw, wordWeight, wordOnes, wordRuns, wordRunsAux]
    have hphi : phiPoly y D.1 = 1 := by simp [phiPoly, extraBlueSet]
    rw [hw, hphi, map_one, mul_one]
  unfold dominoGPolyXY
  rw [Finset.sum_congr rfl (fun D _ => huniq D), Finset.sum_const, Finset.card_univ, hcard, one_nsmul]


private lemma insertBlueLeft_symm_val {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D')
    (y : Fin (n + 1)) :
    ((insertBlueLeft D' u hu).1.1.1.symm y).val =
      if hy : y.val = u then 0
      else (D'.1.1.symm ⟨if y.val < u then y.val else y.val - 1, by
        have huv := (Finset.mem_filter.mp hu).2
        have hu_le : u ≤ n := huv.2.1
        have := y.isLt; split_ifs <;> omega⟩).val + 1 := by
  simp only [insertBlueLeft, Equiv.symm_mk, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private lemma insertBlueLeft_symm_eq {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D')
    (y : ℕ) (hy : y < n + 1) (h : y = u) :
    ((insertBlueLeft D' u hu).1.1.1.symm ⟨y, hy⟩).val = 0 := by
  have h0 := insertBlueLeft_symm_val D' u hu ⟨y, hy⟩
  dsimp only at h0
  rw [h0]; simp only [h, ↓reduceDIte]

private lemma insertBlueLeft_symm_lt {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D')
    (y : ℕ) (hy : y < n + 1) (h : y < u) :
    ((insertBlueLeft D' u hu).1.1.1.symm ⟨y, hy⟩).val =
      (D'.1.1.symm ⟨y, by have := (Finset.mem_filter.mp hu).2.2.1; omega⟩).val + 1 := by
  have h0 := insertBlueLeft_symm_val D' u hu ⟨y, hy⟩
  dsimp only at h0
  have hne : y ≠ u := by omega
  simp only [hne, h, ↓reduceDIte, ↓reduceIte] at h0
  exact h0

private lemma insertBlueLeft_symm_gt {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D')
    (y : ℕ) (hy : y < n + 1) (h : u < y) :
    ((insertBlueLeft D' u hu).1.1.1.symm ⟨y, hy⟩).val =
      (D'.1.1.symm ⟨y - 1, by omega⟩).val + 1 := by
  have h0 := insertBlueLeft_symm_val D' u hu ⟨y, hy⟩
  dsimp only at h0
  have hne : y ≠ u := by omega
  have hnl : ¬ (y < u) := by omega
  simp only [hne, hnl, ↓reduceDIte, ↓reduceIte] at h0
  exact h0

private lemma dominoYBlueBit_pred_false_of_valid {n : ℕ} (D' : Domino n) (u : ℕ)
    (hu : u ∈ validBlueSet D') (hgt : D'.1.2.val < u) :
    dominoYBlueBit D' (u - D'.1.2.val - 1) = false := by
  have huv := (Finset.mem_filter.mp hu).2
  unfold dominoYBlueBit
  by_cases hlt : D'.1.2.val + (u - D'.1.2.val - 1) + 1 < n
  · simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not, not_lt]
    by_contra hlt_inv
    push Not at hlt_inv
    let i : Fin n := D'.1.1.symm ⟨D'.1.2.val + (u - D'.1.2.val - 1), by omega⟩
    let j : Fin n := D'.1.1.symm ⟨D'.1.2.val + (u - D'.1.2.val - 1) + 1, hlt⟩
    have hi_val : (D'.1.1 i).val = u - 1 := by simp only [i, Equiv.apply_symm_apply]; omega
    have hj_val : (D'.1.1 j).val = u := by simp only [j, Equiv.apply_symm_apply]; omega
    exact huv.2.2 i j hlt_inv (by omega) (by omega) (by omega)
  · simp [hlt]

private lemma dominoYRedWord_insertBlueLeft {n : ℕ} (D' : Domino n) (u : ℕ) (hu : u ∈ validBlueSet D') :
    dominoYRedWord (insertBlueLeft D' u hu).1 = dominoYRedWord D' := by
  have huv := (Finset.mem_filter.mp hu).2
  have hu_ge : D'.1.2.val ≤ u := huv.1
  have hk : (insertBlueLeft D' u hu).1.1.2.val = D'.1.2.val := rfl
  unfold dominoYRedWord
  rw [hk]
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  simp only [dominoYRedBit, hk]
  by_cases hc : 0 < r ∧ r < D'.1.2.val
  · simp only [hc]
    have h1 := insertBlueLeft_symm_lt D' u hu (r - 1) (by have := D'.1.2.isLt; omega) (by omega)
    have h2 := insertBlueLeft_symm_lt D' u hu r (by have := D'.1.2.isLt; omega) (by omega)
    have hiff : (insertBlueLeft D' u hu).1.1.1.symm ⟨r - 1, by have := D'.1.2.isLt; omega⟩ <
        (insertBlueLeft D' u hu).1.1.1.symm ⟨r, by have := D'.1.2.isLt; omega⟩ ↔
        D'.1.1.symm ⟨r - 1, by have := D'.1.2.isLt; omega⟩ < D'.1.1.symm ⟨r, by have := D'.1.2.isLt; omega⟩ := by
      rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
    simp [hiff]
  · simp [hc]

private lemma dominoYBlueBit_insertBlueLeft_lt {n : ℕ} (D' : Domino n) (u : ℕ)
    (hu : u ∈ validBlueSet D') (b : ℕ) (hb : b < u - D'.1.2.val) :
    dominoYBlueBit (insertBlueLeft D' u hu).1 b = dominoYBlueBit D' b := by
  have huv := (Finset.mem_filter.mp hu).2
  have hu_le : u ≤ n := huv.2.1
  have hk : (insertBlueLeft D' u hu).1.1.2.val = D'.1.2.val := rfl
  by_cases hlast : b + 1 = u - D'.1.2.val
  · have hpred : dominoYBlueBit D' b = false := by
      have hb_eq : b = u - D'.1.2.val - 1 := by omega
      rw [hb_eq]
      exact dominoYBlueBit_pred_false_of_valid D' u hu (by omega)
    rw [hpred]
    simp only [dominoYBlueBit, hk]
    have hlt : D'.1.2.val + b + 1 < n + 1 := by omega
    simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not, not_lt]
    have h1 := insertBlueLeft_symm_lt D' u hu (D'.1.2.val + b) (by omega) (by omega)
    have h2 := insertBlueLeft_symm_eq D' u hu (D'.1.2.val + b + 1) hlt (by omega)
    rw [Fin.le_def, h1, h2]; omega
  · have hltD : D'.1.2.val + b + 1 < n := by omega
    have hltD1 : D'.1.2.val + b + 1 < n + 1 := by omega
    simp only [dominoYBlueBit, hk, hltD, hltD1, ↓reduceDIte]
    have h1 := insertBlueLeft_symm_lt D' u hu (D'.1.2.val + b) (by omega) (by omega)
    have h2 := insertBlueLeft_symm_lt D' u hu (D'.1.2.val + b + 1) hltD1 (by omega)
    have hiff : (insertBlueLeft D' u hu).1.1.1.symm ⟨D'.1.2.val + b, by omega⟩ <
        (insertBlueLeft D' u hu).1.1.1.symm ⟨D'.1.2.val + b + 1, hltD1⟩ ↔
        D'.1.1.symm ⟨D'.1.2.val + b, by omega⟩ < D'.1.1.symm ⟨D'.1.2.val + b + 1, hltD⟩ := by
      rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
    simp [hiff]

private lemma dominoYBlueBit_insertBlueLeft_gt {n : ℕ} (D' : Domino n) (u : ℕ)
    (hu : u ∈ validBlueSet D') (b : ℕ) (hb : u - D'.1.2.val < b) :
    dominoYBlueBit (insertBlueLeft D' u hu).1 b = dominoYBlueBit D' (b - 1) := by
  have huv := (Finset.mem_filter.mp hu).2
  have hk : (insertBlueLeft D' u hu).1.1.2.val = D'.1.2.val := rfl
  simp only [dominoYBlueBit, hk]
  by_cases hlt : D'.1.2.val + b + 1 < n + 1
  · have hlt' : D'.1.2.val + (b - 1) + 1 < n := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    have h1 := insertBlueLeft_symm_gt D' u hu (D'.1.2.val + b) (by omega) (by omega)
    have h2 := insertBlueLeft_symm_gt D' u hu (D'.1.2.val + b + 1) hlt (by omega)
    have hfin1 : (⟨D'.1.2.val + b - 1, by omega⟩ : Fin n) = ⟨D'.1.2.val + (b - 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨D'.1.2.val + b + 1 - 1, by omega⟩ : Fin n) = ⟨D'.1.2.val + (b - 1) + 1, hlt'⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin1] at h1; rw [hfin2] at h2
    have hiff : (insertBlueLeft D' u hu).1.1.1.symm ⟨D'.1.2.val + b, by omega⟩ <
        (insertBlueLeft D' u hu).1.1.1.symm ⟨D'.1.2.val + b + 1, hlt⟩ ↔
        D'.1.1.symm ⟨D'.1.2.val + (b - 1), by omega⟩ < D'.1.1.symm ⟨D'.1.2.val + (b - 1) + 1, hlt'⟩ := by
      rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
    simp [hiff]
  · have hlt' : ¬ (D'.1.2.val + (b - 1) + 1 < n) := by omega
    simp [hlt, hlt']

private lemma dominoYBlueBit_insertBlueLeft_eq_top {n : ℕ} (D' : Domino n)
    (hu : n ∈ validBlueSet D') :
    dominoYBlueBit (insertBlueLeft D' n hu).1 (n - D'.1.2.val) = false := by
  have hk : (insertBlueLeft D' n hu).1.1.2.val = D'.1.2.val := rfl
  have hk_le : D'.1.2.val ≤ n := Nat.le_of_lt_succ D'.1.2.isLt
  simp only [dominoYBlueBit, hk]
  have hnot : ¬ (D'.1.2.val + (n - D'.1.2.val) + 1 < n + 1) := by omega
  simp [hnot]

private lemma dominoYBlueBit_insertBlueLeft_eq_extra {n : ℕ} (D' : Domino n) (u : ℕ)
    (hu : u ∈ validBlueSet D') (hu_lt : u < n) :
    dominoYBlueBit (insertBlueLeft D' u hu).1 (u - D'.1.2.val) = true := by
  have huv := (Finset.mem_filter.mp hu).2
  have hu_ge : D'.1.2.val ≤ u := huv.1
  have hk : (insertBlueLeft D' u hu).1.1.2.val = D'.1.2.val := rfl
  simp only [dominoYBlueBit, hk]
  have hlt : D'.1.2.val + (u - D'.1.2.val) + 1 < n + 1 := by omega
  simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
  have h1 := insertBlueLeft_symm_eq D' u hu (D'.1.2.val + (u - D'.1.2.val)) (by omega) (by omega)
  have h2 := insertBlueLeft_symm_gt D' u hu (D'.1.2.val + (u - D'.1.2.val) + 1) hlt (by omega)
  rw [Fin.lt_def, h1, h2]; omega

private lemma insertBlueLeft_top_contrib (x y : ℝ) {n : ℕ} (D' : Domino n) :
    C (domWeight x y (insertBlueLeft D' n (top_mem_validBlueSet D')).1) *
      phiPoly y (insertBlueLeft D' n (top_mem_validBlueSet D')).1 =
    (1 + C y * (X - 1)) * (C (domWeight x y D') * phiPoly y D') := by
  set hu := top_mem_validBlueSet D'
  set D := (insertBlueLeft D' n hu).1
  have hk_le : D'.1.2.val ≤ n := Nat.le_of_lt_succ D'.1.2.isLt
  have hk : D.1.2.val = D'.1.2.val := rfl
  have hbw : dominoYBlueWord D = dominoYBlueWord D' ++ [false] := by
    unfold dominoYBlueWord
    rw [hk, show n + 1 - D'.1.2.val = (n - D'.1.2.val) + 1 by omega, List.range_succ, List.map_append,
        List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro b hb
      rw [List.mem_range] at hb
      exact dominoYBlueBit_insertBlueLeft_lt D' n hu b hb
    · simp only [List.cons.injEq, and_true]
      exact dominoYBlueBit_insertBlueLeft_eq_top D' hu
  have hw : domWeight x y D = domWeight x y D' := by
    unfold domWeight
    rw [hbw, dominoYRedWord_insertBlueLeft, wordWeight_append_false]
  have hset : extraBlueSet D = insert n (extraBlueSet D') := by
    rw [extraBlueSet_insertBlueLeft, validBlueSet_eq_insert]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, extraBlueSet, Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨hlt, hv⟩, _⟩
      · left; rfl
      · right; exact ⟨hlt, hv⟩
    · rintro (rfl | ⟨hlt, hv⟩)
      · exact ⟨Or.inl rfl, le_refl _⟩
      · exact ⟨Or.inr ⟨hlt, hv⟩, le_of_lt hlt⟩
  have hn_not : n ∉ extraBlueSet D' := by simp [extraBlueSet]
  have hphi : phiPoly y D = (1 + C y * (X - 1)) * phiPoly y D' := by
    unfold phiPoly
    rw [hset, Finset.prod_insert hn_not]
    congr 1
    · unfold extraSlotBit
      rw [hk, dominoYBlueBit_insertBlueLeft_eq_top D' hu]
      rfl
    · apply Finset.prod_congr rfl
      intro v hv
      have hv_lt : v < n := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hv_ge : D'.1.2.val ≤ v := (Finset.mem_filter.mp hv).2.1
      unfold extraSlotBit
      rw [hk, dominoYBlueBit_insertBlueLeft_lt D' n hu (v - D'.1.2.val) (by omega)]
  rw [hw, hphi]; ring

private lemma insertBlueLeft_extra_contrib (x y : ℝ) {n : ℕ} (D' : Domino n) (u : ℕ)
    (hu_ex : u ∈ extraBlueSet D') :
    let hu : u ∈ validBlueSet D' := by
      rw [validBlueSet_eq_insert]; exact Finset.mem_insert_of_mem hu_ex
    C (domWeight x y (insertBlueLeft D' u hu).1) * phiPoly y (insertBlueLeft D' u hu).1 =
    C (if extraSlotBit D' u then x else x * y) * X *
      (∏ v ∈ (extraBlueSet D').filter (· < u), slotFactor y (extraSlotBit D' v)) *
      C (domWeight x y D') := by
  intro hu
  set D := (insertBlueLeft D' u hu).1
  have hu_lt : u < n := Finset.mem_range.mp (Finset.mem_filter.mp hu_ex).1
  have hu_ge : D'.1.2.val ≤ u := (Finset.mem_filter.mp hu_ex).2.1
  have hk : D.1.2.val = D'.1.2.val := rfl
  let idx := u - D'.1.2.val
  have hidx_lt : idx < n - D'.1.2.val := by omega
  let wL := (dominoYBlueWord D').take idx
  let wR := (dominoYBlueWord D').drop idx
  have hbw'_split : dominoYBlueWord D' = wL ++ wR := (List.take_append_drop idx _).symm
  have hbw_split : dominoYBlueWord D = wL ++ (true :: wR) := by
    apply List.ext_getElem
    · simp only [dominoYBlueWord, wL, wR, hk, List.length_map, List.length_range,
        List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    · intro i hi1 hi2
      have hlenL : wL.length = idx := by
        simp only [wL, dominoYBlueWord, List.length_take, List.length_map, List.length_range]
        omega
      rw [show (dominoYBlueWord D)[i] = dominoYBlueBit D i by simp [dominoYBlueWord]]
      rcases lt_trichotomy i idx with hlt | rfl | hgt
      · rw [List.getElem_append_left (by omega)]
        simp only [wL, List.getElem_take, dominoYBlueWord, List.getElem_map, List.getElem_range]
        exact dominoYBlueBit_insertBlueLeft_lt D' u hu i hlt
      · rw [List.getElem_append_right (by omega)]
        simp only [hlenL, Nat.sub_self, List.getElem_cons_zero]
        exact dominoYBlueBit_insertBlueLeft_eq_extra D' u hu hu_lt
      · rw [List.getElem_append_right (by omega)]
        have heq_sub : i - wL.length = (i - idx - 1) + 1 := by omega
        simp only [heq_sub, List.getElem_cons_succ, wR, List.getElem_drop,
          dominoYBlueWord, List.getElem_map, List.getElem_range]
        have hidx_add : idx + (i - idx - 1) = i - 1 := by omega
        rw [hidx_add]
        exact dominoYBlueBit_insertBlueLeft_gt D' u hu i hgt
  have hwL_last : wL.getLastD false = false := by
    have htake : wL = (List.range idx).map (dominoYBlueBit D') := by
      apply List.ext_getElem
      · simp only [wL, dominoYBlueWord, List.length_take, List.length_map, List.length_range]; omega
      · intro i hi1 hi2
        simp only [wL, dominoYBlueWord, List.getElem_take, List.getElem_map, List.getElem_range]
    rw [htake]
    apply list_getLastD_map_range_false
    intro hidx_pos
    exact dominoYBlueBit_pred_false_of_valid D' u hu (by omega)
  have hwR_head : wR.headD false = extraSlotBit D' u := by
    have hlenR : 0 < wR.length := by
      simp only [wR, dominoYBlueWord, List.length_drop, List.length_map, List.length_range]; omega
    rw [list_headD_eq_getElem wR false hlenR]
    simp only [wR, List.getElem_drop, dominoYBlueWord, List.getElem_map,
      List.getElem_range, Nat.add_zero, extraSlotBit, idx]
  have hw : domWeight x y D = (if extraSlotBit D' u then x else x * y) * domWeight x y D' := by
    unfold domWeight
    rw [hbw_split, dominoYRedWord_insertBlueLeft, wordWeight_insert_true_after_false x y wL wR hwL_last,
        hwR_head, ← hbw'_split]
    ring
  have hset : extraBlueSet D = insert u ((extraBlueSet D').filter (· < u)) := by
    rw [extraBlueSet_insertBlueLeft, validBlueSet_eq_insert]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hv, hle⟩
      · omega
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · left; rfl
        · right; exact ⟨hv, hlt⟩
    · rintro (rfl | ⟨hv, hlt⟩)
      · exact ⟨Or.inr hu_ex, le_refl _⟩
      · exact ⟨Or.inr hv, le_of_lt hlt⟩
  have hu_not : u ∉ (extraBlueSet D').filter (· < u) := by simp
  have hphi : phiPoly y D = X * ∏ v ∈ (extraBlueSet D').filter (· < u), slotFactor y (extraSlotBit D' v) := by
    unfold phiPoly
    rw [hset, Finset.prod_insert hu_not]
    congr 1
    · unfold extraSlotBit
      rw [hk, dominoYBlueBit_insertBlueLeft_eq_extra D' u hu hu_lt]
      rfl
    · apply Finset.prod_congr rfl
      intro v hv
      have hv_ex := (Finset.mem_filter.mp hv).1
      have hv_lt : v < u := (Finset.mem_filter.mp hv).2
      have hv_ge : D'.1.2.val ≤ v := (Finset.mem_filter.mp hv_ex).2.1
      unfold extraSlotBit
      rw [hk, dominoYBlueBit_insertBlueLeft_lt D' u hu (v - D'.1.2.val) (by omega)]
  rw [hw, hphi, map_mul]; ring

private lemma telescoping_extraSlots (x y : ℝ) (f : ℕ → Bool) (S : Finset ℕ) :
    (X - 1 : Polynomial ℝ) *
      (∑ u ∈ S, C (if f u then x else x * y) * X * ∏ v ∈ S.filter (· < u), slotFactor y (f v)) =
    C x * X * ((∏ v ∈ S, slotFactor y (f v)) - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hmax ih =>
    have hm_not : m ∉ S := fun hm => lt_irrefl m (hmax m hm)
    rw [Finset.sum_insert hm_not, Finset.prod_insert hm_not, mul_add]
    have hfilt_m : (insert m S).filter (· < m) = S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hv
      · intro hv; exact ⟨Or.inr hv, hmax v hv⟩
    have hfilt_s : ∀ u ∈ S, (insert m S).filter (· < u) = S.filter (· < u) := by
      intro u hu
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hlt⟩
        · exact absurd (lt_trans hlt (hmax u hu)) (lt_irrefl _)
        · exact ⟨hv, hlt⟩
      · rintro ⟨hv, hlt⟩; exact ⟨Or.inr hv, hlt⟩
    rw [hfilt_m, Finset.sum_congr rfl (fun u hu => by rw [hfilt_s u hu]), ih]
    have hstep : (X - 1 : Polynomial ℝ) * (C (if f m then x else x * y) * X) =
        C x * X * (slotFactor y (f m) - 1) := by
      cases f m <;> simp only [slotFactor, Bool.false_eq_true, ↓reduceIte, map_mul] <;> ring
    calc (X - 1) * (C (if f m then x else x * y) * X * ∏ v ∈ S, slotFactor y (f v)) +
          C x * X * ((∏ v ∈ S, slotFactor y (f v)) - 1)
        = ((X - 1) * (C (if f m then x else x * y) * X)) * (∏ v ∈ S, slotFactor y (f v)) +
          C x * X * ((∏ v ∈ S, slotFactor y (f v)) - 1) := by ring
      _ = C x * X * (slotFactor y (f m) - 1) * (∏ v ∈ S, slotFactor y (f v)) +
          C x * X * ((∏ v ∈ S, slotFactor y (f v)) - 1) := by rw [hstep]
      _ = C x * X * (slotFactor y (f m) * (∏ v ∈ S, slotFactor y (f v)) - 1) := by ring

theorem dominoPolyXY_succ_eq (x y : ℝ) (n : ℕ) :
    (X - 1 : Polynomial ℝ) * (dominoPolyXY x y (n + 1) - dominoGPolyXY x y (n + 1)) =
      (X - 1) * (1 + C y * (X - 1)) * dominoPolyXY x y n +
      C x * X * (dominoPolyXY x y n - C (weightedDominoSum x y n)) := by
  have hpart : dominoPolyXY x y (n + 1) =
      dominoGPolyXY x y (n + 1) +
      ∑ D : DominoBlue n, C (domWeight x y D.1) * phiPoly y D.1 := by
    unfold dominoPolyXY dominoGPolyXY
    let SR := (Finset.univ : Finset (Domino (n + 1))).filter
      (fun D => (D.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < D.1.2.val)
    let SB := (Finset.univ : Finset (Domino (n + 1))).filter
      (fun D => D.1.2.val ≤ (D.1.1 ⟨0, Nat.zero_lt_succ n⟩).val)
    have hdisj : Disjoint SR SB := by
      rw [Finset.disjoint_left]; intro D h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hun : SR ∪ SB = Finset.univ := by
      ext D; simp only [SR, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [← hun, Finset.sum_union hdisj]
    congr 1
    · symm
      apply Finset.sum_bij (fun D _ => D.1)
      · intro D _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2 (Nat.zero_lt_succ n)⟩
      · intro D₁ _ D₂ _ h; exact Subtype.ext h
      · intro D hD; exact ⟨⟨D, fun _ => (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · symm
      apply Finset.sum_bij (fun D _ => D.1)
      · intro D _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩
      · intro D₁ _ D₂ _ h; exact Subtype.ext h
      · intro D hD; exact ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  have hblue : (X - 1 : Polynomial ℝ) *
      (∑ D : DominoBlue n, C (domWeight x y D.1) * phiPoly y D.1) =
      ∑ D' : Domino n,
        ((X - 1) * (1 + C y * (X - 1)) * (C (domWeight x y D') * phiPoly y D') +
         C x * X * (C (domWeight x y D') * phiPoly y D' - C (domWeight x y D'))) := by
    have hsig : ∑ D : DominoBlue n, C (domWeight x y D.1) * phiPoly y D.1 =
        ∑ D' : Domino n,
          (C (domWeight x y (insertBlueLeft D' n (top_mem_validBlueSet D')).1) *
             phiPoly y (insertBlueLeft D' n (top_mem_validBlueSet D')).1 +
           ∑ u ∈ extraBlueSet D',
             C (if extraSlotBit D' u then x else x * y) * X *
               (∏ v ∈ (extraBlueSet D').filter (· < u), slotFactor y (extraSlotBit D' v)) *
               C (domWeight x y D')) := by
      have h1 : ∑ D : DominoBlue n, C (domWeight x y D.1) * phiPoly y D.1 =
          ∑ p ∈ (Finset.univ : Finset (Domino n)).sigma (fun D' => validBlueSet D'),
            if hp : p.2 ∈ validBlueSet p.1 then
              C (domWeight x y (insertBlueLeft p.1 p.2 hp).1) * phiPoly y (insertBlueLeft p.1 p.2 hp).1
            else 0 := by
        symm
        apply Finset.sum_bij (fun p hp => insertBlueLeft p.1 p.2 (Finset.mem_sigma.mp hp).2)
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have hdel := congrArg deleteBlueLeft heq
          rw [deleteBlueLeft_insertBlueLeft, deleteBlueLeft_insertBlueLeft] at hdel
          exact Sigma.ext (congrArg Prod.fst hdel) (heq_of_eq (congrArg Prod.snd hdel))
        · intro D _
          exact ⟨⟨(deleteBlueLeft D).1, (deleteBlueLeft D).2⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, deleteBlueLeft_mem D⟩,
            insertBlueLeft_deleteBlueLeft D⟩
        · intro p hp
          have hmem := (Finset.mem_sigma.mp hp).2
          simp only [hmem, ↓reduceDIte]
      rw [h1, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro D' _
      rw [validBlueSet_eq_insert, Finset.sum_insert (by simp [extraBlueSet])]
      congr 1
      · simp only [top_mem_validBlueSet D', ↓reduceDIte]
      · apply Finset.sum_congr rfl
        intro u hu_ex
        have hu_v : u ∈ validBlueSet D' := by
          rw [validBlueSet_eq_insert]; exact Finset.mem_insert_of_mem hu_ex
        simp only [hu_v, ↓reduceDIte]
        exact insertBlueLeft_extra_contrib x y D' u hu_ex
    rw [hsig, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D' _
    rw [insertBlueLeft_top_contrib, mul_add]
    congr 1
    · ring
    · rw [← Finset.sum_mul, ← mul_assoc,
          telescoping_extraSlots x y (extraSlotBit D') (extraBlueSet D')]
      change C x * X * (phiPoly y D' - 1) * C (domWeight x y D') = _
      ring
  rw [hpart, add_sub_cancel_left, hblue, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum]; rfl
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← map_sum, sum_domWeight_eq_weightedDominoSum]
    rfl


private lemma mergeRed_symm_val {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : Fin (n + 1)) :
    let r1 := D1.1.2.val
    let r2 := D2.1.1.2.val
    let b2 := n2 - r2
    let k := 1 + r1 + r2
    let v2 := if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0
    ((mergeRed hsum D1 D2).1.1.1.symm y).val =
      if h_eq : y.val = v2 + r1 then 0
      else if h_lt1 : y.val < v2 then n1 + 1 + (D2.1.1.1.symm ⟨y.val, by
          have hv2_le : v2 ≤ r2 := by dsimp only [v2]; split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
          have := D2.1.1.2.isLt; omega⟩).val
      else if h_lt2 : y.val < v2 + r1 then 1 + (D1.1.1.symm ⟨y.val - v2, by have := D1.1.2.isLt; omega⟩).val
      else if h_lt3 : y.val < k then n1 + 1 + (D2.1.1.1.symm ⟨y.val - r1 - 1, by have := D2.1.1.2.isLt; omega⟩).val
      else if h_lt4 : y.val < k + b2 then n1 + 1 + (D2.1.1.1.symm ⟨r2 + (y.val - k), by have := D2.1.1.2.isLt; omega⟩).val
      else 1 + (D1.1.1.symm ⟨r1 + (y.val - (k + b2)), by have := y.isLt; have := D1.1.2.isLt; have := D2.1.1.2.isLt; omega⟩).val := by
  simp only [mergeRed, Equiv.symm_mk, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private lemma mergeRed_v2_le {n2 : ℕ} (D2 : DominoG n2) :
    (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ D2.1.1.2.val := by
  split_ifs with h2
  · exact le_of_lt (D2.2 h2)
  · exact Nat.zero_le _

private lemma mergeRed_symm_eq {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (h : y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val = 0 := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  rw [h0]; simp only [h, ↓reduceDIte]

private lemma mergeRed_symm_lt_v2 {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (h : y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0)) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val =
      n1 + 1 + (D2.1.1.1.symm ⟨y, by have := mergeRed_v2_le D2; have := D2.1.1.2.isLt; omega⟩).val := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  have h1 : ¬ (y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  rw [h0]; simp only [h1, h, ↓reduceDIte]

private lemma mergeRed_symm_mid1 {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (hge : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ y)
    (hlt : y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val =
      1 + (D1.1.1.symm ⟨y - (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0),
        by have := D1.1.2.isLt; omega⟩).val := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  have h1 : ¬ (y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h2 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0)) := by omega
  rw [h0]; simp only [h1, h2, hlt, ↓reduceDIte]

private lemma mergeRed_symm_mid2 {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (hgt : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val < y)
    (hlt : y < 1 + D1.1.2.val + D2.1.1.2.val) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val =
      n1 + 1 + (D2.1.1.1.symm ⟨y - D1.1.2.val - 1, by have := D2.1.1.2.isLt; omega⟩).val := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  have h1 : ¬ (y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h2 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0)) := by omega
  have h3 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  rw [h0]; simp only [h1, h2, h3, hlt, ↓reduceDIte]

private lemma mergeRed_symm_blue2 {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (hge : 1 + D1.1.2.val + D2.1.1.2.val ≤ y)
    (hlt : y < 1 + D1.1.2.val + D2.1.1.2.val + (n2 - D2.1.1.2.val)) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val =
      n1 + 1 + (D2.1.1.1.symm ⟨D2.1.1.2.val + (y - (1 + D1.1.2.val + D2.1.1.2.val)),
        by have := D2.1.1.2.isLt; omega⟩).val := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  have hv := mergeRed_v2_le D2
  have h1 : ¬ (y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h2 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0)) := by omega
  have h3 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h4 : ¬ (y < 1 + D1.1.2.val + D2.1.1.2.val) := by omega
  rw [h0]; simp only [h1, h2, h3, h4, hlt, ↓reduceDIte]

private lemma mergeRed_symm_blue1 {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2)
    (y : ℕ) (hy : y < n + 1)
    (hge : 1 + D1.1.2.val + D2.1.1.2.val + (n2 - D2.1.1.2.val) ≤ y) :
    ((mergeRed hsum D1 D2).1.1.1.symm ⟨y, hy⟩).val =
      1 + (D1.1.1.symm ⟨D1.1.2.val + (y - (1 + D1.1.2.val + D2.1.1.2.val + (n2 - D2.1.1.2.val))),
        by have := D1.1.2.isLt; have := D2.1.1.2.isLt; omega⟩).val := by
  have h0 := mergeRed_symm_val hsum D1 D2 ⟨y, hy⟩
  dsimp only at h0
  have hv := mergeRed_v2_le D2
  have h1 : ¬ (y = (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h2 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0)) := by omega
  have h3 : ¬ (y < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) + D1.1.2.val) := by omega
  have h4 : ¬ (y < 1 + D1.1.2.val + D2.1.1.2.val) := by omega
  have h5 : ¬ (y < 1 + D1.1.2.val + D2.1.1.2.val + (n2 - D2.1.1.2.val)) := by omega
  rw [h0]; simp only [h1, h2, h3, h4, h5, ↓reduceDIte]

private lemma dominoYBlueWord_mergeRed {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2) :
    dominoYBlueWord (mergeRed hsum D1 D2).1 = dominoYBlueWord D2.1 ++ dominoYBlueWord D1 := by
  set D := (mergeRed hsum D1 D2).1
  let r1 := D1.1.2.val; let r2 := D2.1.1.2.val
  let b1 := n1 - r1; let b2 := n2 - r2; let k := 1 + r1 + r2
  have hr1 : r1 ≤ n1 := Nat.le_of_lt_succ D1.1.2.isLt
  have hr2 : r2 ≤ n2 := Nat.le_of_lt_succ D2.1.1.2.isLt
  have hkD : D.1.2.val = k := rfl
  have hlen : n + 1 - k = b2 + b1 := by omega
  apply List.ext_getElem
  · simp only [dominoYBlueWord, hkD, List.length_map, List.length_range, List.length_append]; omega
  · intro i hi1 hi2
    rw [show (dominoYBlueWord D)[i] = dominoYBlueBit D i by simp [dominoYBlueWord]]
    have hi_lt : i < b2 + b1 := by
      simp only [dominoYBlueWord, hkD, List.length_map, List.length_range] at hi1; omega
    by_cases hlt : i < b2
    · rw [List.getElem_append_left (by simp only [dominoYBlueWord, List.length_map, List.length_range]; exact hlt)]
      simp only [dominoYBlueWord, List.getElem_map, List.getElem_range]
      by_cases hlt1 : i + 1 < b2
      · simp only [dominoYBlueBit, hkD]
        have hcD : k + i + 1 < n + 1 := by omega
        have hc2 : D2.1.1.2.val + i + 1 < n2 := by omega
        simp only [hcD, hc2, ↓reduceDIte]
        have h1 := mergeRed_symm_blue2 hsum D1 D2 (k + i) (by omega) (by omega) (by omega)
        have h2 := mergeRed_symm_blue2 hsum D1 D2 (k + i + 1) hcD (by omega) (by omega)
        have f1 : (⟨D2.1.1.2.val + (k + i - k), by omega⟩ : Fin n2) = ⟨D2.1.1.2.val + i, by omega⟩ := Fin.ext (by dsimp only; omega)
        have f2 : (⟨D2.1.1.2.val + (k + i + 1 - k), by omega⟩ : Fin n2) = ⟨D2.1.1.2.val + i + 1, hc2⟩ := Fin.ext (by dsimp only; omega)
        rw [f1] at h1; rw [f2] at h2
        have hiff : D.1.1.symm ⟨k + i, by omega⟩ < D.1.1.symm ⟨k + i + 1, hcD⟩ ↔
            D2.1.1.1.symm ⟨D2.1.1.2.val + i, by omega⟩ < D2.1.1.1.symm ⟨D2.1.1.2.val + i + 1, hc2⟩ := by
          rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
        simp [hiff]
      · have h2f : dominoYBlueBit D2.1 i = false := by
          unfold dominoYBlueBit
          have hnot : ¬ (D2.1.1.2.val + i + 1 < n2) := by omega
          simp [hnot]
        rw [h2f]
        simp only [dominoYBlueBit, hkD]
        by_cases hcD : k + i + 1 < n + 1
        · simp only [hcD, ↓reduceDIte, decide_eq_false_iff_not, not_lt]
          have h1 := mergeRed_symm_blue2 hsum D1 D2 (k + i) (by omega) (by omega) (by omega)
          have h2 := mergeRed_symm_blue1 hsum D1 D2 (k + i + 1) hcD (by omega)
          rw [Fin.le_def, h1, h2]
          have := (D1.1.1.symm ⟨r1 + (k + i + 1 - (k + b2)), by omega⟩).isLt
          omega
        · simp [hcD]
    · rw [List.getElem_append_right (by simp only [dominoYBlueWord, List.length_map, List.length_range]; omega)]
      simp only [dominoYBlueWord, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      simp only [dominoYBlueBit, hkD]
      by_cases hcD : k + i + 1 < n + 1
      · have hc1 : D1.1.2.val + (i - (n2 - D2.1.1.2.val)) + 1 < n1 := by omega
        simp only [hcD, hc1, ↓reduceDIte]
        have h1 := mergeRed_symm_blue1 hsum D1 D2 (k + i) (by omega) (by omega)
        have h2 := mergeRed_symm_blue1 hsum D1 D2 (k + i + 1) hcD (by omega)
        have f1 : (⟨D1.1.2.val + (k + i - (k + b2)), by omega⟩ : Fin n1) =
            ⟨D1.1.2.val + (i - (n2 - D2.1.1.2.val)), by omega⟩ := Fin.ext (by dsimp only; omega)
        have f2 : (⟨D1.1.2.val + (k + i + 1 - (k + b2)), by omega⟩ : Fin n1) =
            ⟨D1.1.2.val + (i - (n2 - D2.1.1.2.val)) + 1, hc1⟩ := Fin.ext (by dsimp only; omega)
        rw [f1] at h1; rw [f2] at h2
        have hiff : D.1.1.symm ⟨k + i, by omega⟩ < D.1.1.symm ⟨k + i + 1, hcD⟩ ↔
            D1.1.1.symm ⟨D1.1.2.val + (i - (n2 - D2.1.1.2.val)), by omega⟩ <
            D1.1.1.symm ⟨D1.1.2.val + (i - (n2 - D2.1.1.2.val)) + 1, hc1⟩ := by
          rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
        simp [hiff]
      · have hc1 : ¬ (D1.1.2.val + (i - (n2 - D2.1.1.2.val)) + 1 < n1) := by omega
        simp [hcD, hc1]

private lemma phiPoly_mergeRed (y : ℝ) {n n1 n2 : ℕ} (hsum : n1 + n2 = n) (D1 : Domino n1) (D2 : DominoG n2) :
    phiPoly y (mergeRed hsum D1 D2).1 = phiPoly y D1 * phiPoly y D2.1 := by
  let r1 := D1.1.2.val; let r2 := D2.1.1.2.val
  let b1 := n1 - r1; let b2 := n2 - r2; let k := 1 + r1 + r2
  have hr1 : r1 ≤ n1 := Nat.le_of_lt_succ D1.1.2.isLt
  have hr2 : r2 ≤ n2 := Nat.le_of_lt_succ D2.1.1.2.isLt
  set D := (mergeRed hsum D1 D2).1
  have hkD : D.1.2.val = k := rfl
  have hbw := dominoYBlueWord_mergeRed hsum D1 D2
  have hbit2 : ∀ u, k ≤ u → u < k + b2 → extraSlotBit D u = extraSlotBit D2.1 (r2 + (u - k)) := by
    intro u hku hukb
    have hget := congrArg (fun l : List Bool => l[u - k]?) hbw
    have hlt2 : u - k < b2 := by omega
    have hltD : u - k < (dominoYBlueWord D).length := by
      simp only [dominoYBlueWord, hkD, List.length_map, List.length_range]; omega
    have hlt2' : u - k < (dominoYBlueWord D2.1).length := by
      simp only [dominoYBlueWord, List.length_map, List.length_range]; omega
    rw [List.getElem?_eq_getElem hltD, List.getElem?_append_left hlt2', List.getElem?_eq_getElem hlt2'] at hget
    have hval := Option.some.inj hget
    simp only [dominoYBlueWord, List.getElem_map, List.getElem_range] at hval
    unfold extraSlotBit
    rw [hkD, show r2 + (u - k) - r2 = u - k by omega]
    exact hval
  have hbit1 : ∀ u, k + b2 ≤ u → u < n + 1 → extraSlotBit D u = extraSlotBit D1 (r1 + (u - (k + b2))) := by
    intro u hukb hun
    have hget := congrArg (fun l : List Bool => l[u - k]?) hbw
    have hltD : u - k < (dominoYBlueWord D).length := by
      simp only [dominoYBlueWord, hkD, List.length_map, List.length_range]; omega
    have hlen2 : (dominoYBlueWord D2.1).length = b2 := by
      simp [dominoYBlueWord, b2, r2]
    have hge2 : (dominoYBlueWord D2.1).length ≤ u - k := by rw [hlen2]; omega
    have hlt1' : u - k - (dominoYBlueWord D2.1).length < (dominoYBlueWord D1).length := by
      rw [hlen2]; simp only [dominoYBlueWord, List.length_map, List.length_range]; omega
    rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right hge2, List.getElem?_eq_getElem hlt1'] at hget
    have hval := Option.some.inj hget
    simp only [dominoYBlueWord, List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hval
    unfold extraSlotBit
    rw [hkD, show r1 + (u - (k + b2)) - r1 = u - k - b2 by omega]
    exact hval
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
  have hq0 : (D.1.1 ⟨0, Nat.zero_lt_succ n⟩).val < k := (mergeRed hsum D1 D2).2 (Nat.zero_lt_succ n)
  have hS1_prod : ∏ u ∈ S1, slotFactor y (extraSlotBit D u) = phiPoly y D1 := by
    unfold phiPoly
    apply Finset.prod_bij (fun u _ => r1 + (u - (k + b2)))
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_ge⟩
      rcases Finset.mem_filter.mp huE with ⟨hu_lt, _, _, hall⟩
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
      have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
        split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
      have hi_b' : r1 ≤ (D1.1.1 i').val := by by_cases hc : (D1.1.1 i').val < r1; simp only [hc, ↓reduceIte] at hi_b; omega; omega
      have hj_b' : r1 ≤ (D1.1.1 j').val := by by_cases hc : (D1.1.1 j').val < r1; simp only [hc, ↓reduceIte] at hu_j; omega; omega
      have hni : ¬ (D1.1.1 i').val < r1 := by omega
      have hnj : ¬ (D1.1.1 j').val < r1 := by omega
      simp only [hni, ↓reduceIte] at hi_u; simp only [hnj, ↓reduceIte] at hu_j
      exact hall1 i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
        hi_b' (by omega) (by omega)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_ge⟩
      have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp huE).1
      rw [hbit1 u hu_ge hu_lt]
  have hS2_prod : ∏ u ∈ S2, slotFactor y (extraSlotBit D u) = phiPoly y D2.1 := by
    unfold phiPoly
    apply Finset.prod_bij (fun u _ => r2 + (u - k))
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_lt_kb⟩
      rcases Finset.mem_filter.mp huE with ⟨_, hku, _, hall⟩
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
      have hv2_le : (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) ≤ r2 := by
        split_ifs with h2; exact le_of_lt (D2.2 h2); exact Nat.zero_le _
      have hi2 : ¬ (i.val ≤ n1) := by
        intro hle
        let i' : Fin n1 := ⟨i.val - 1, by omega⟩
        have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
        rw [hi_eq, hq1] at hi_b hi_u; rw [hkD] at hi_b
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
      have hi_b' : r2 ≤ (D2.1.1.1 i').val := by split_ifs at hi_b <;> omega
      have hj_b' : r2 ≤ (D2.1.1.1 j').val := by split_ifs at hu_j <;> omega
      have hni1 : ¬ (D2.1.1.1 i').val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hni2 : ¬ (D2.1.1.1 i').val < r2 := by omega
      have hnj1 : ¬ (D2.1.1.1 j').val < (if h2 : 0 < n2 then (D2.1.1.1 ⟨0, h2⟩).val else 0) := by omega
      have hnj2 : ¬ (D2.1.1.1 j').val < r2 := by omega
      simp only [hni1, hni2, ↓reduceIte] at hi_u; simp only [hnj1, hnj2, ↓reduceIte] at hu_j
      exact hall2 i' j' (Fin.lt_def.mpr (by dsimp [i', j']; have : i.val < j.val := hij; omega))
        hi_b' (by omega) (by omega)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huE, hu_lt_kb⟩
      have hku := (Finset.mem_filter.mp huE).2.1
      rw [hkD] at hku
      rw [hbit2 u hku hu_lt_kb]
  change ∏ u ∈ extraBlueSet D, slotFactor y (extraSlotBit D u) = phiPoly y D1 * phiPoly y D2.1
  rw [← hunion, Finset.prod_union hdisj, hS2_prod, hS1_prod, mul_comm]

private lemma domWeight_mergeRed_zero (x y : ℝ) {n : ℕ} (D1 : Domino n) (D2 : DominoG 0) :
    domWeight x y (mergeRed (add_zero n) D1 D2).1 = domWeight x y D1 * domWeight x y D2.1 := by
  set D := (mergeRed (add_zero n) D1 D2).1
  have hbw : dominoYBlueWord D = dominoYBlueWord D1 := by
    rw [dominoYBlueWord_mergeRed]
    have : dominoYBlueWord D2.1 = [] := by simp [dominoYBlueWord]
    rw [this, List.nil_append]
  have hrw2 : dominoYRedWord D2.1 = [] := by simp [dominoYRedWord]
  have hbw2 : dominoYBlueWord D2.1 = [] := by simp [dominoYBlueWord]
  have hw2 : domWeight x y D2.1 = 1 := by
    simp [domWeight, hbw2, hrw2, wordWeight, wordOnes, wordRuns, wordRunsAux]
  have hrw : dominoYRedWord D = dominoYRedWord D1 ++ [false] := by
    have hr2 : D2.1.1.2.val = 0 := by have := D2.1.1.2.isLt; omega
    have hkD : D.1.2.val = D1.1.2.val + 1 := by
      change 1 + D1.1.2.val + D2.1.1.2.val = D1.1.2.val + 1; omega
    unfold dominoYRedWord
    rw [hkD, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro r hr
      rw [List.mem_range] at hr
      simp only [dominoYRedBit, hkD]
      split_ifs with hD h1
      · have h1m := mergeRed_symm_mid1 (add_zero n) D1 D2 (r - 1) (by have := D1.1.2.isLt; omega) (by simp) (by simp only [lt_irrefl, ↓reduceDIte, zero_add]; omega)
        have h2m := mergeRed_symm_mid1 (add_zero n) D1 D2 r (by have := D1.1.2.isLt; omega) (by simp) (by simp only [lt_irrefl, ↓reduceDIte, zero_add]; omega)
        simp only [lt_irrefl, ↓reduceDIte, Nat.sub_zero] at h1m h2m
        have hiff : D.1.1.symm ⟨r - 1, by have := D1.1.2.isLt; omega⟩ <
            D.1.1.symm ⟨r, by have := D1.1.2.isLt; omega⟩ ↔
            D1.1.1.symm ⟨r - 1, by have := D1.1.2.isLt; omega⟩ <
            D1.1.1.symm ⟨r, by have := D1.1.2.isLt; omega⟩ := by
          rw [Fin.lt_def, Fin.lt_def, h1m, h2m]; omega
        simp [hiff]
      · omega
      · omega
      · rfl
    · simp only [List.cons.injEq, and_true]
      simp only [dominoYRedBit, hkD]
      split_ifs with hD
      · simp only [decide_eq_false_iff_not, not_lt]
        have h1m := mergeRed_symm_mid1 (add_zero n) D1 D2 (D1.1.2.val - 1) (by have := D1.1.2.isLt; omega) (by simp) (by simp only [lt_irrefl, ↓reduceDIte, zero_add]; omega)
        have h2m := mergeRed_symm_eq (add_zero n) D1 D2 D1.1.2.val (by have := D1.1.2.isLt; omega) (by simp)
        rw [Fin.le_def, h1m, h2m]; omega
      · rfl
  rw [hw2, mul_one]
  unfold domWeight
  rw [hbw, hrw, wordWeight_append_false]

def isTopRedHead {m : ℕ} (D2 : DominoG (m + 1)) : Prop :=
  (D2.1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val + 1 = D2.1.1.2.val

instance {m : ℕ} (D2 : DominoG (m + 1)) : Decidable (isTopRedHead D2) := by
  unfold isTopRedHead; infer_instance

private lemma isTopRedHead_iff_mergeRed_empty {m : ℕ} (D2 : DominoG (m + 1)) :
    isTopRedHead D2 ↔ ∃ (D1' : Domino m) (D0 : DominoG 0), mergeRed (add_zero m) D1' D0 = D2 := by
  constructor
  · intro htop
    obtain ⟨n1, D1', D2', hD⟩ := mergeRed_surjective D2
    have hsum : n1.val + (m - n1.val) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ n1.isLt)
    have h0 : (D2.1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val =
        (if h2 : 0 < m - n1.val then (D2'.1.1.1 ⟨0, h2⟩).val else 0) + D1'.1.2.val := by
      rw [← hD]; simp [mergeRed]
    have hk : D2.1.1.2.val = 1 + D1'.1.2.val + D2'.1.1.2.val := by
      rw [← hD]; rfl
    have hn2_zero : m - n1.val = 0 := by
      by_contra hne
      have hpos : 0 < m - n1.val := Nat.pos_of_ne_zero hne
      simp only [hpos, ↓reduceDIte] at h0
      have hv_lt := D2'.2 hpos
      unfold isTopRedHead at htop
      omega
    have hn1_fin : n1 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := n1.isLt; omega)
    subst hn1_fin
    have hsub0 : m - m = 0 := Nat.sub_self m
    refine ⟨D1', hsub0 ▸ D2', ?_⟩
    have htr : ∀ (k : ℕ) (hk0 : k = 0) (D2'' : DominoG k) (hs : m + k = m),
        mergeRed hs D1' D2'' = mergeRed (add_zero m) D1' (hk0 ▸ D2'') := by
      rintro _ rfl _ _; rfl
    rw [← htr (m - m) hsub0 D2' hsum]
    exact hD
  · rintro ⟨D1', D0, rfl⟩
    unfold isTopRedHead
    have hr0 : D0.1.1.2.val = 0 := by have := D0.1.1.2.isLt; omega
    have h0 : ((mergeRed (add_zero m) D1' D0).1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val = D1'.1.2.val := by
      simp [mergeRed]
    have hk : (mergeRed (add_zero m) D1' D0).1.1.2.val = 1 + D1'.1.2.val + D0.1.1.2.val := rfl
    omega

private lemma domWeight_mergeRed_succ (x y : ℝ) {n n1 m : ℕ} (hsum : n1 + (m + 1) = n)
    (D1 : Domino n1) (D2 : DominoG (m + 1)) :
    domWeight x y (mergeRed hsum D1 D2).1 =
      (if isTopRedHead D2 then x * y else x) * domWeight x y D1 * domWeight x y D2.1 := by
  set D := (mergeRed hsum D1 D2).1
  let r1 := D1.1.2.val; let r2 := D2.1.1.2.val
  let k := 1 + r1 + r2
  let v2 := (D2.1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val
  have hv2_lt : v2 < r2 := D2.2 (Nat.zero_lt_succ m)
  have hr1 : r1 ≤ n1 := Nat.le_of_lt_succ D1.1.2.isLt
  have hr2 : r2 ≤ m + 1 := Nat.le_of_lt_succ D2.1.1.2.isLt
  have hkD : D.1.2.val = k := rfl
  have hv2_symm : (D2.1.1.1.symm ⟨v2, by omega⟩).val = 0 := by
    have : D2.1.1.1.symm ⟨v2, by omega⟩ = ⟨0, Nat.zero_lt_succ m⟩ := by
      apply D2.1.1.1.injective; simp [v2]
    exact congrArg Fin.val this
  have hbw_w : wordWeight x y (dominoYBlueWord D) =
      wordWeight x y (dominoYBlueWord D2.1) * wordWeight x y (dominoYBlueWord D1) := by
    rw [dominoYBlueWord_mergeRed, wordWeight_append_of_last_false _ _ _ _ (dominoYBlueWord_last_false D2.1)]
  let wL := (dominoYRedWord D2.1).take v2
  let wR := (dominoYRedWord D2.1).drop (v2 + 1)
  have hv2_bit_false : dominoYRedBit D2.1 v2 = false := by
    dsimp only [dominoYRedBit]
    split_ifs with hc
    · simp only [decide_eq_false_iff_not, not_lt, Fin.le_def]
      have hsym : (D2.1.1.1.symm ⟨v2, by omega⟩).val = 0 := hv2_symm
      rw [hsym]; exact Nat.zero_le _
    · rfl
  have hrw2_split : dominoYRedWord D2.1 = wL ++ (false :: wR) := by
    apply List.ext_getElem
    · simp only [dominoYRedWord, wL, wR, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      have hlenL : wL.length = v2 := by
        simp only [wL, dominoYRedWord, List.length_take, List.length_map, List.length_range]; omega
      rcases lt_trichotomy i v2 with hlt | rfl | hgt
      · rw [List.getElem_append_left (by omega)]
        simp [wL]
      · rw [List.getElem_append_right (by omega)]
        simp only [hlenL, Nat.sub_self, List.getElem_cons_zero]
        simp only [dominoYRedWord, List.getElem_map, List.getElem_range]
        exact hv2_bit_false
      · rw [List.getElem_append_right (by omega)]
        have heq : i - wL.length = (i - v2 - 1) + 1 := by omega
        simp only [heq, List.getElem_cons_succ, wR, List.getElem_drop]
        congr 1; omega
  have hrwD_split : dominoYRedWord D = wL ++ (dominoYRedWord D1 ++ (false :: true :: wR)) := by
    have hlenL : wL.length = v2 := by
      simp only [wL, dominoYRedWord, List.length_take, List.length_map, List.length_range]; omega
    have hlen1 : (dominoYRedWord D1).length = r1 := by simp [dominoYRedWord, r1]
    apply List.ext_getElem
    · simp only [dominoYRedWord, wL, wR, hkD, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      have hi_k : i < k := by simp only [dominoYRedWord, hkD, List.length_map, List.length_range] at hi1; exact hi1
      rw [show (dominoYRedWord D)[i] = dominoYRedBit D i by simp [dominoYRedWord]]
      by_cases hi_lt_v2 : i < v2
      · rw [List.getElem_append_left (by omega)]
        simp only [wL, List.getElem_take, dominoYRedWord, List.getElem_map, List.getElem_range]
        simp only [dominoYRedBit, hkD]
        by_cases hp : 0 < i
        · have cD : 0 < i ∧ i < k := ⟨hp, hi_k⟩
          have c2 : 0 < i ∧ i < D2.1.1.2.val := ⟨hp, by omega⟩
          simp only [cD, c2]
          have h1 := mergeRed_symm_lt_v2 hsum D1 D2 (i - 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
          have h2 := mergeRed_symm_lt_v2 hsum D1 D2 i (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
          have hiff : D.1.1.symm ⟨i - 1, by omega⟩ < D.1.1.symm ⟨i, by omega⟩ ↔
              D2.1.1.1.symm ⟨i - 1, by omega⟩ < D2.1.1.1.symm ⟨i, by omega⟩ := by
            rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
          simp [hiff]
        · have cD : ¬ (0 < i ∧ i < k) := by omega
          have c2 : ¬ (0 < i ∧ i < D2.1.1.2.val) := by omega
          simp [cD, c2]
      · simp only [List.getElem_append_right (by omega : wL.length ≤ i), hlenL]
        by_cases hi_in1 : i - v2 < r1
        · rw [List.getElem_append_left (by omega)]
          simp only [dominoYRedWord, List.getElem_map, List.getElem_range]
          by_cases heq_v2 : i = v2
          · subst heq_v2
            simp only [Nat.sub_self]
            have h1f : dominoYRedBit D1 0 = false := by simp [dominoYRedBit]
            rw [h1f]
            simp only [dominoYRedBit, hkD]
            split_ifs with hc
            · simp only [decide_eq_false_iff_not, not_lt]
              have h1 := mergeRed_symm_lt_v2 hsum D1 D2 (v2 - 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
              have h2 := mergeRed_symm_mid1 hsum D1 D2 v2 (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
              rw [Fin.le_def, h1, h2]
              have := (D1.1.1.symm ⟨v2 - (if h2 : 0 < m + 1 then (D2.1.1.1 ⟨0, h2⟩).val else 0), by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega⟩).isLt
              omega
            · rfl
          · simp only [dominoYRedBit, hkD]
            have cD : 0 < i ∧ i < k := ⟨by omega, hi_k⟩
            have c1 : 0 < i - v2 ∧ i - v2 < D1.1.2.val := ⟨by omega, hi_in1⟩
            simp only [cD, c1]
            have h1 := mergeRed_symm_mid1 hsum D1 D2 (i - 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
            have h2 := mergeRed_symm_mid1 hsum D1 D2 i (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
            simp only [Nat.zero_lt_succ, ↓reduceDIte] at h1 h2
            have f1 : (⟨i - 1 - (D2.1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val, by omega⟩ : Fin n1) = ⟨i - v2 - 1, by omega⟩ := Fin.ext (by dsimp only [v2]; omega)
            have f2 : (⟨i - (D2.1.1.1 ⟨0, Nat.zero_lt_succ m⟩).val, by omega⟩ : Fin n1) = ⟨i - v2, by omega⟩ := Fin.ext rfl
            rw [f1] at h1
            rw [f2] at h2
            have hiff : D.1.1.symm ⟨i - 1, by omega⟩ < D.1.1.symm ⟨i, by omega⟩ ↔
                D1.1.1.symm ⟨i - v2 - 1, by omega⟩ < D1.1.1.symm ⟨i - v2, by omega⟩ := by
              rw [Fin.lt_def, Fin.lt_def, h1, h2]; omega
            simp [hiff]
        · simp only [List.getElem_append_right (by omega : (dominoYRedWord D1).length ≤ i - v2), hlen1]
          by_cases h0 : i = v2 + r1
          · subst h0
            have hsub : v2 + r1 - v2 - r1 = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            simp only [dominoYRedBit, hkD]
            split_ifs with hc
            · simp only [decide_eq_false_iff_not, not_lt]
              have h2 := mergeRed_symm_eq hsum D1 D2 (v2 + r1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; rfl)
              rw [Fin.le_def, h2]; exact Nat.zero_le _
            · rfl
          · by_cases h1 : i = v2 + r1 + 1
            · subst h1
              have hsub : v2 + r1 + 1 - v2 - r1 = 1 := by omega
              simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
              simp only [dominoYRedBit, hkD]
              split_ifs with hc
              · simp only [decide_eq_true_eq]
                have h_a := mergeRed_symm_eq hsum D1 D2 (v2 + r1 + 1 - 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega)
                have h_b := mergeRed_symm_mid2 hsum D1 D2 (v2 + r1 + 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) hi_k
                rw [Fin.lt_def, h_a, h_b]; omega
              · exfalso; apply hc; exact ⟨by omega, hi_k⟩
            · have hgt : v2 + r1 + 1 < i := by omega
              have hget_c : (false :: true :: wR)[i - v2 - r1]'(by simp only [wR, dominoYRedWord, List.length_cons, List.length_drop, List.length_map, List.length_range]; omega) =
                  wR[i - v2 - r1 - 2]'(by simp only [wR, dominoYRedWord, List.length_drop, List.length_map, List.length_range]; omega) := by
                have haux : ∀ (L : List Bool) (a b : ℕ) (ha : a < (false :: true :: L).length) (hb : b < L.length),
                    a = b + 2 → (false :: true :: L)[a]'ha = L[b]'hb := by
                  intro L a b ha hb hab; subst hab; rfl
                exact haux wR (i - v2 - r1) (i - v2 - r1 - 2) _ _ (by omega)
              rw [hget_c]
              simp only [wR, List.getElem_drop, dominoYRedWord, List.getElem_map, List.getElem_range]
              have hidx_eq : v2 + 1 + (i - v2 - r1 - 2) = i - r1 - 1 := by omega
              rw [hidx_eq]
              simp only [dominoYRedBit, hkD]
              have cD : 0 < i ∧ i < k := ⟨by omega, hi_k⟩
              have c2 : 0 < i - r1 - 1 ∧ i - r1 - 1 < D2.1.1.2.val := ⟨by omega, by omega⟩
              simp only [cD, c2]
              have ha := mergeRed_symm_mid2 hsum D1 D2 (i - 1) (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) (by omega)
              have hb := mergeRed_symm_mid2 hsum D1 D2 i (by omega) (by simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega) hi_k
              have f1 : (⟨i - 1 - D1.1.2.val - 1, by omega⟩ : Fin (m + 1)) = ⟨i - r1 - 1 - 1, by omega⟩ :=
                Fin.ext (by dsimp only [r1]; omega)
              have f2 : (⟨i - D1.1.2.val - 1, by omega⟩ : Fin (m + 1)) = ⟨i - r1 - 1, by omega⟩ :=
                Fin.ext rfl
              rw [f1] at ha
              rw [f2] at hb
              have hiff : D.1.1.symm ⟨i - 1, by omega⟩ < D.1.1.symm ⟨i, by omega⟩ ↔
                  D2.1.1.1.symm ⟨i - r1 - 1 - 1, by omega⟩ < D2.1.1.1.symm ⟨i - r1 - 1, by omega⟩ := by
                rw [Fin.lt_def, Fin.lt_def, ha, hb]; omega
              simp [hiff]
  have hwR_head : wR.headD false = !decide (isTopRedHead D2) := by
    by_cases htop : isTopRedHead D2
    · have htop_eq : v2 + 1 = r2 := htop
      have hemp : wR = [] := by
        simp only [wR, dominoYRedWord, List.drop_eq_nil_iff, List.length_map, List.length_range]
        dsimp only [v2, r2] at htop_eq; omega
      simp [hemp, htop]
    · have htop_ne : v2 + 1 ≠ r2 := htop
      have hv2_lt2 : v2 + 1 < r2 := by omega
      have hlenR : 0 < wR.length := by
        simp only [wR, dominoYRedWord, List.length_drop, List.length_map, List.length_range]; omega
      rw [list_headD_eq_getElem wR false hlenR]
      simp only [wR, List.getElem_drop, dominoYRedWord, List.getElem_map,
        List.getElem_range, Nat.add_zero]
      have htop_f : decide (isTopRedHead D2) = false := decide_eq_false htop
      rw [htop_f, Bool.not_false]
      dsimp only [dominoYRedBit]
      split_ifs with hc
      · simp only [decide_eq_true_eq, Nat.add_sub_cancel, Fin.lt_def]
        have hsym : (D2.1.1.1.symm ⟨v2, by omega⟩).val = 0 := hv2_symm
        rw [hsym]
        by_contra h0
        have hz : (D2.1.1.1.symm ⟨v2 + 1, by omega⟩).val = 0 := by omega
        have hfin : D2.1.1.1.symm ⟨v2 + 1, by omega⟩ = D2.1.1.1.symm ⟨v2, by omega⟩ :=
          Fin.ext (by rw [hz, hv2_symm])
        have := congrArg Fin.val (D2.1.1.1.symm.injective hfin)
        dsimp only at this; omega
      · exfalso; apply hc; exact ⟨by omega, hv2_lt2⟩
  have hrw_w : wordWeight x y (dominoYRedWord D) =
      (if isTopRedHead D2 then x * y else x) *
      wordWeight x y (dominoYRedWord D1) * wordWeight x y (dominoYRedWord D2.1) := by
    have hhead_mid : (dominoYRedWord D1 ++ (false :: true :: wR)).headD false = false := by
      cases h1 : dominoYRedWord D1 with
      | nil => rfl
      | cons b bs =>
        have hh := dominoYRedWord_head_false D1
        rw [h1, List.headD_cons] at hh
        simp [hh]
    rw [hrwD_split, hrw2_split,
        wordWeight_append_of_head_false x y wL _ hhead_mid,
        wordWeight_append_of_head_false x y (dominoYRedWord D1) (false :: true :: wR) rfl,
        wordWeight_append_of_head_false x y wL (false :: wR) rfl,
        wordWeight_cons_eq false (true :: wR), wordWeight_cons_eq false wR,
        wordWeight_cons_eq true wR, hwR_head]
    by_cases htop : isTopRedHead D2 <;> simp [htop] <;> ring
  unfold domWeight
  rw [hbw_w, hrw_w]
  ring

theorem dominoGPolyXY_one (x y : ℝ) : dominoGPolyXY x y 1 = dominoPolyXY x y 0 := by
  unfold dominoGPolyXY dominoPolyXY
  symm
  have hcard0 : Fintype.card (DominoG 0) = 1 := by decide
  obtain ⟨D0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (DominoG 0))
  have hD0_uniq : ∀ D' : DominoG 0, D' = D0 := by
    intro D'
    have : Subsingleton (DominoG 0) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard0)
    exact Subsingleton.elim D' D0
  apply Finset.sum_bij (fun D1 _ => mergeRed (add_zero 0) D1 D0)
  · intro _ _; exact Finset.mem_univ _
  · intro D1a _ D1b _ heq
    obtain ⟨_, _, hD1, _⟩ := mergeRed_injective (add_zero 0) (add_zero 0) D1a D0 D1b D0 heq
    exact hD1
  · intro D _
    obtain ⟨n1, D1, D2, hD⟩ := mergeRed_surjective D
    have hn1_fin : n1 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := n1.isLt; omega)
    subst hn1_fin
    have hD2 : D2 = D0 := hD0_uniq D2
    subst hD2
    exact ⟨D1, Finset.mem_univ _, hD⟩
  · intro D1 _
    rw [domWeight_mergeRed_zero, phiPoly_mergeRed]
    have hw0 : domWeight x y D0.1 = 1 := by
      simp [domWeight, dominoYBlueWord, dominoYRedWord, wordWeight, wordOnes, wordRuns, wordRunsAux]
    have hp0 : phiPoly y D0.1 = 1 := by simp [phiPoly, extraBlueSet]
    rw [hw0, hp0, mul_one, mul_one]

private lemma sum_dominoG_topRedHead (x y : ℝ) (m : ℕ) :
    ∑ D2 ∈ (Finset.univ : Finset (DominoG (m + 1))).filter isTopRedHead,
      C (domWeight x y D2.1) * phiPoly y D2.1 =
    dominoPolyXY x y m := by
  have hcard0 : Fintype.card (DominoG 0) = 1 := by decide
  obtain ⟨D0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (DominoG 0))
  have hD0_uniq : ∀ D' : DominoG 0, D' = D0 := by
    intro D'
    have : Subsingleton (DominoG 0) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard0)
    exact Subsingleton.elim D' D0
  unfold dominoPolyXY
  symm
  apply Finset.sum_bij (fun D1 _ => mergeRed (add_zero m) D1 D0)
  · intro D1 _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isTopRedHead_iff_mergeRed_empty _).mpr ⟨D1, D0, rfl⟩⟩
  · intro D1a _ D1b _ heq
    obtain ⟨_, _, hD1, _⟩ := mergeRed_injective (add_zero m) (add_zero m) D1a D0 D1b D0 heq
    exact hD1
  · intro D2 hD2
    obtain ⟨D1', D0', hEq⟩ := (isTopRedHead_iff_mergeRed_empty D2).mp (Finset.mem_filter.mp hD2).2
    have hD0' : D0' = D0 := hD0_uniq D0'
    subst hD0'
    exact ⟨D1', Finset.mem_univ _, hEq⟩
  · intro D1 _
    rw [domWeight_mergeRed_zero, phiPoly_mergeRed]
    have hw0 : domWeight x y D0.1 = 1 := by
      simp [domWeight, dominoYBlueWord, dominoYRedWord, wordWeight, wordOnes, wordRuns, wordRunsAux]
    have hp0 : phiPoly y D0.1 = 1 := by simp [phiPoly, extraBlueSet]
    rw [hw0, hp0, mul_one, mul_one]

theorem dominoGPolyXY_succ_succ (x y : ℝ) (n : ℕ) :
    dominoGPolyXY x y (n + 2) =
      C (1 - x) * dominoPolyXY x y (n + 1) +
      C x * (∑ i ∈ Finset.range (n + 2), dominoPolyXY x y i * dominoGPolyXY x y (n + 1 - i)) +
      C (x * (y - 1)) * (∑ i ∈ Finset.range (n + 1), dominoPolyXY x y i * dominoPolyXY x y (n - i)) := by
  let term : ℕ → Polynomial ℝ := fun i =>
    if hi : i < n + 2 then
      ∑ D1 : Domino i, ∑ D2 : DominoG (n + 1 - i),
        C (domWeight x y (mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ hi)) D1 D2).1) *
        phiPoly y (mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ hi)) D1 D2).1
    else 0
  have hbij : dominoGPolyXY x y (n + 2) = ∑ i ∈ Finset.range (n + 2), term i := by
    unfold dominoGPolyXY
    have hfin : ∑ D : DominoG (n + 2), C (domWeight x y D.1) * phiPoly y D.1 =
        ∑ i : Fin (n + 2), term i.val := by
      have h1 : ∑ i : Fin (n + 2), term i.val =
          ∑ p : Σ i : Fin (n + 2), Domino i.val × DominoG (n + 1 - i.val),
            C (domWeight x y (mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.isLt)) p.2.1 p.2.2).1) *
            phiPoly y (mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.isLt)) p.2.1 p.2.2).1 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl; intro i _
        dsimp only [term]
        simp only [i.isLt, ↓reduceDIte]
        rw [Fintype.sum_prod_type]
      rw [h1]
      symm
      apply Finset.sum_bij (fun p _ => mergeRed (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.isLt)) p.2.1 p.2.2)
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨i₁, D1a, D2a⟩
        rcases p₂ with ⟨i₂, D1b, D2b⟩
        obtain ⟨hi, _, hD1, hD2⟩ := mergeRed_injective
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i₁.isLt))
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i₂.isLt)) D1a D2a D1b D2b heq
        have hi_fin : i₁ = i₂ := Fin.ext hi
        subst hi_fin; dsimp only at hD1 hD2; subst hD1; subst hD2; rfl
      · intro D _
        obtain ⟨n1, D1, D2, hD⟩ := mergeRed_surjective D
        exact ⟨⟨n1, (D1, D2)⟩, Finset.mem_univ _, hD⟩
      · intro _ _; rfl
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range term (n + 2)
  rw [hbij, Finset.sum_range_succ]
  have hterm_top : term (n + 1) = dominoPolyXY x y (n + 1) := by
    dsimp only [term]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    have hcard0 : Fintype.card (DominoG 0) = 1 := by decide
    obtain ⟨D0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (DominoG 0))
    have hD0_uniq : ∀ D' : DominoG 0, D' = D0 := by
      intro D'
      have : Subsingleton (DominoG 0) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard0)
      exact Subsingleton.elim D' D0
    have htr0 : ∀ (k : ℕ) (hk0 : k = 0) (hs : (n + 1) + k = n + 1) (D1 : Domino (n + 1)),
        ∑ D2 : DominoG k, C (domWeight x y (mergeRed hs D1 D2).1) * phiPoly y (mergeRed hs D1 D2).1 =
        C (domWeight x y D1) * phiPoly y D1 := by
      rintro _ rfl hs D1
      rw [Finset.sum_eq_single D0]
      · rw [domWeight_mergeRed_zero, phiPoly_mergeRed]
        have hw0 : domWeight x y D0.1 = 1 := by
          simp [domWeight, dominoYBlueWord, dominoYRedWord, wordWeight, wordOnes, wordRuns, wordRunsAux]
        have hp0 : phiPoly y D0.1 = 1 := by simp [phiPoly, extraBlueSet]
        rw [hw0, hp0, mul_one, mul_one]
      · intro D' _ hne; exact absurd (hD0_uniq D') hne
      · intro h; exact absurd (Finset.mem_univ D0) h
    unfold dominoPolyXY
    apply Finset.sum_congr rfl; intro D1 _
    exact htr0 (n + 1 - (n + 1)) (Nat.sub_self _) _ D1
  have hterm_lt : ∀ i ∈ Finset.range (n + 1),
      term i =
      C x * (dominoPolyXY x y i * dominoGPolyXY x y (n + 1 - i)) +
      C (x * (y - 1)) * (dominoPolyXY x y i * dominoPolyXY x y (n - i)) := by
    intro i hi
    have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hi_lt2 : i < n + 2 := by omega
    dsimp only [term]
    simp only [hi_lt2, ↓reduceDIte]
    have hsub_eq : n + 1 - i = (n - i) + 1 := by omega
    have htr : ∀ (k : ℕ) (hk : k = (n - i) + 1) (hsum : i + k = n + 1),
        ∑ D1 : Domino i, ∑ D2 : DominoG k,
          C (domWeight x y (mergeRed hsum D1 D2).1) * phiPoly y (mergeRed hsum D1 D2).1 =
        C x * (dominoPolyXY x y i * dominoGPolyXY x y k) +
        C (x * (y - 1)) * (dominoPolyXY x y i * dominoPolyXY x y (n - i)) := by
      rintro _ rfl hsum
      have h1 : ∀ D1 : Domino i,
          ∑ D2 : DominoG ((n - i) + 1),
            C (domWeight x y (mergeRed hsum D1 D2).1) * phiPoly y (mergeRed hsum D1 D2).1 =
          C (domWeight x y D1) * phiPoly y D1 *
            (C x * dominoGPolyXY x y ((n - i) + 1) + C (x * (y - 1)) * dominoPolyXY x y (n - i)) := by
        intro D1
        have h2 : ∑ D2 : DominoG ((n - i) + 1),
            C (domWeight x y (mergeRed hsum D1 D2).1) * phiPoly y (mergeRed hsum D1 D2).1 =
            ∑ D2 : DominoG ((n - i) + 1),
              (C (domWeight x y D1) * phiPoly y D1) *
              (C x * (C (domWeight x y D2.1) * phiPoly y D2.1) +
               if isTopRedHead D2 then C (x * (y - 1)) * (C (domWeight x y D2.1) * phiPoly y D2.1) else 0) := by
          apply Finset.sum_congr rfl
          intro D2 _
          rw [domWeight_mergeRed_succ x y hsum D1 D2, phiPoly_mergeRed y hsum D1 D2]
          by_cases htop : isTopRedHead D2
          · simp only [htop, ↓reduceIte, map_mul, map_sub, map_one]; ring
          · simp only [htop, ↓reduceIte, map_mul, add_zero]; ring
        rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
            sum_dominoG_topRedHead]
        rfl
      rw [Finset.sum_congr rfl (fun D1 _ => h1 D1), ← Finset.sum_mul]
      change dominoPolyXY x y i * (C x * dominoGPolyXY x y ((n - i) + 1) + C (x * (y - 1)) * dominoPolyXY x y (n - i)) = _
      ring
    exact htr (n + 1 - i) hsub_eq _
  rw [hterm_top, Finset.sum_congr rfl hterm_lt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_range_succ (fun i => dominoPolyXY x y i * dominoGPolyXY x y (n + 1 - i)) (n + 1)]
  have hg0 : dominoGPolyXY x y (n + 1 - (n + 1)) = 1 := by
    rw [Nat.sub_self, dominoGPolyXY_zero]
  rw [hg0, mul_one, map_sub, map_one]
  ring

end Av1324C30aUB

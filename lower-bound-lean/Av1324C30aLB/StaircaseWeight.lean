module

public import Av1324C30aLB.Staircase

@[expose] public section

namespace Av1324C30aLB


lemma posEquiv_eq_of_words_eq {m : ℕ} {sizes : Fin m → ℕ} {S₁ S₂ : Staircase m sizes}
    (hw : S₁.words = S₂.words) : posEquiv S₁ = posEquiv S₂ := by
  have hcw : colWord S₁ = colWord S₂ := by
    funext j; unfold colWord; rw [hw]
  have hsp : (fun j => splitByWord (colWord S₁ j) (colWord_count_true S₁ j) (colWord_count_false S₁ j)) =
      (fun j => splitByWord (colWord S₂ j) (colWord_count_true S₂ j) (colWord_count_false S₂ j)) := by
    funext j; apply Equiv.ext; intro k; simp [hcw]
  unfold posEquiv
  rw [hsp]

lemma valEquiv_eq_of_words_eq {m : ℕ} {sizes : Fin m → ℕ} {S₁ S₂ : Staircase m sizes}
    (hw : S₁.words = S₂.words) : valEquiv S₁ = valEquiv S₂ := by
  have hrw : rowWordTop S₁ = rowWordTop S₂ := by
    funext r; unfold rowWordTop; rw [hw]
  have hrse : (fun q => rowSplitEquiv S₁ q) = (fun q => rowSplitEquiv S₂ q) := by
    funext q
    unfold rowSplitEquiv
    by_cases hr : m / 2 - q.val = 0
    · simp [hr]
    · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr)]
      apply Equiv.ext; intro k; simp [hrw]
  unfold valEquiv
  rw [hrse]

lemma staircasePerm_injective {m : ℕ} {sizes : Fin m → ℕ} :
    Function.Injective (staircasePerm (m := m) (sizes := sizes)) := by
  intro S₁ S₂ hπ
  have hw : S₁.words = S₂.words := by
    funext r
    by_cases hev : r.val % 2 = 0
    ·
      let j : Fin ((m + 1) / 2) := ⟨r.val / 2, by omega⟩
      have h2j : 2 * j.val = r.val := by simp [j]; omega
      have h2j1 : 2 * j.val + 1 < m := by omega
      have hcw1 : colWord S₁ j = S₁.words r := by
        unfold colWord; simp only [h2j1, ↓reduceDIte]
        congr 1; ext; exact h2j
      have hcw2 : colWord S₂ j = S₂.words r := by
        unfold colWord; simp only [h2j1, ↓reduceDIte]
        congr 1; ext; exact h2j
      have hlen1 : (colWord S₁ j).length = colWidth sizes j := by
        rw [length_eq_count_true_add_false, colWord_count_true, colWord_count_false]
      have hlen2 : (colWord S₂ j).length = colWidth sizes j := by
        rw [length_eq_count_true_add_false, colWord_count_true, colWord_count_false]
      rw [← hcw1, ← hcw2]
      apply List.ext_getElem (by omega)
      intro k hk1 hk2
      let p : Fin (∑ i : Fin m, sizes i) :=
        ((finSigmaEquiv (colWidth sizes)).symm ⟨j, ⟨k, by omega⟩⟩).cast (sum_colWidth_eq sizes)
      have hrow_of : ∀ (S : Staircase m sizes) (hk : k < (colWord S j).length),
          (finSigmaEquiv (rowWidthRev sizes) ((staircasePerm S p).cast (sum_rowWidthRev_eq sizes).symm)).1.val =
            if (colWord S j)[k]'hk = true then m / 2 - j.val else m / 2 - (j.val + 1) := by
        intro S hk
        have h1 := valEquiv_symm_fst S (valEquiv S (staircasePerm S p))
        rw [Equiv.symm_apply_apply, staircasePerm_cell] at h1
        rw [h1]
        have hlenS : (colWord S j).length = colWidth sizes j := by
          rw [length_eq_count_true_add_false, colWord_count_true, colWord_count_false]
        have hp_eval : posEquiv S p =
            colCellEquiv sizes ⟨j, splitByWord (colWord S j) (colWord_count_true S j) (colWord_count_false S j)
              ⟨k, by change k < colWidth sizes j; rw [← hlenS]; exact hk⟩⟩ := by
          simp only [posEquiv, p, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
            Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
        rw [hp_eval]
        unfold splitByWord colCellEquiv
        dsimp only [Equiv.coe_fn_mk, colCellToFun]
        by_cases hbt : (colWord S j)[k]'hk = true
        · simp only [hbt, ↓reduceDIte, ↓reduceIte]
          have : (2 * j.val + 1) / 2 = j.val := by omega
          rw [this]
        · have hbf : (colWord S j)[k]'hk = false := by cases hw : (colWord S j)[k]'hk <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          have : (2 * j.val + 1 + 1) / 2 = j.val + 1 := by omega
          rw [this]
      have h1 := hrow_of S₁ hk1
      have h2 := hrow_of S₂ hk2
      rw [hπ] at h1
      have heq_row := h1.symm.trans h2
      have hne_row : m / 2 - j.val ≠ m / 2 - (j.val + 1) := by omega
      cases hb1 : (colWord S₁ j)[k]'hk1 <;> cases hb2 : (colWord S₂ j)[k]'hk2
      · rfl
      · simp [hb1, hb2] at heq_row; exact absurd heq_row.symm hne_row
      · simp [hb1, hb2] at heq_row; exact absurd heq_row hne_row
      · rfl
    ·
      set r₀ : ℕ := (r.val + 1) / 2
      have hr₀_pos : 0 < r₀ := by omega
      have h2r1 : 2 * r₀ - 1 = r.val := by omega
      have h2r : 2 * r₀ < m := by omega
      let q : Fin (m / 2 + 1) := ⟨m / 2 - r₀, by omega⟩
      have hr_back : m / 2 - q.val = r₀ := by simp [q, r₀]; omega
      have hrw1 : rowWordTop S₁ r₀ = S₁.words r := by
        unfold rowWordTop; simp only [show r₀ ≠ 0 by omega, h2r, ↓reduceDIte]
        congr 1; ext; exact h2r1
      have hrw2 : rowWordTop S₂ r₀ = S₂.words r := by
        unfold rowWordTop; simp only [show r₀ ≠ 0 by omega, h2r, ↓reduceDIte]
        congr 1; ext; exact h2r1
      have hlen1 : (rowWordTop S₁ r₀).length = rowWidthRev sizes q := by
        rw [length_eq_count_true_add_false, rowWordTop_count_true S₁ r₀ hr₀_pos, rowWordTop_count_false S₁ r₀ hr₀_pos]
        simp [rowWidthRev, hr_back, rowWidthTop, show r₀ ≠ 0 by omega, add_comm]
      have hlen2 : (rowWordTop S₂ r₀).length = rowWidthRev sizes q := by
        rw [length_eq_count_true_add_false, rowWordTop_count_true S₂ r₀ hr₀_pos, rowWordTop_count_false S₂ r₀ hr₀_pos]
        simp [rowWidthRev, hr_back, rowWidthTop, show r₀ ≠ 0 by omega, add_comm]
      rw [← hrw1, ← hrw2]
      apply List.ext_getElem (by omega)
      intro k hk1 hk2
      let v : Fin (∑ i : Fin m, sizes i) :=
        ((finSigmaEquiv (rowWidthRev sizes)).symm ⟨q, ⟨k, by omega⟩⟩).cast (sum_rowWidthRev_eq sizes)
      have hcol_of : ∀ (S : Staircase m sizes) (hk : k < (rowWordTop S r₀).length),
          (finSigmaEquiv (colWidth sizes) (((staircasePerm S).symm v).cast (sum_colWidth_eq sizes).symm)).1.val =
            if (rowWordTop S r₀)[k]'hk = true then r₀ else r₀ - 1 := by
        intro S hk
        have h1 := posEquiv_symm_fst S (posEquiv S ((staircasePerm S).symm v))
        rw [Equiv.symm_apply_apply] at h1
        have hcell : (posEquiv S ((staircasePerm S).symm v)).1 = (valEquiv S v).1 := by
          have := staircasePerm_cell S ((staircasePerm S).symm v)
          simpa using this.symm
        rw [h1, hcell]
        have hr' : m / 2 - q.val ≠ 0 := by omega
        have hv_eval : (valEquiv S v).1.val = if (rowWordTop S r₀)[k]'hk = true then 2 * r₀ else 2 * r₀ - 1 := by
          simp only [valEquiv, v, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
            Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
          unfold rowSplitEquiv rowCellEquiv rowCellToFun
          simp only [Equiv.coe_fn_mk, hr', ↓reduceDIte, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq,
            finCongr_apply]
          unfold splitByWord
          dsimp only [Equiv.coe_fn_mk, Fin.val_cast]
          by_cases hbt : (rowWordTop S r₀)[k]'hk = true
          · simp only [hbt, ↓reduceDIte, ↓reduceIte, hr_back]
          · have hbf : (rowWordTop S r₀)[k]'hk = false := by cases hw : (rowWordTop S r₀)[k]'hk <;> simp_all
            simp only [hbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, hr_back]
        rw [hv_eval]
        by_cases hbt : (rowWordTop S r₀)[k]'hk = true
        · simp only [hbt, ↓reduceIte]; omega
        · have hbf : (rowWordTop S r₀)[k]'hk = false := by cases hw : (rowWordTop S r₀)[k]'hk <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      have h1 := hcol_of S₁ hk1
      have h2 := hcol_of S₂ hk2
      rw [hπ] at h1
      have heq_col := h1.symm.trans h2
      have hne_col : r₀ ≠ r₀ - 1 := by omega
      cases hb1 : (rowWordTop S₁ r₀)[k]'hk1 <;> cases hb2 : (rowWordTop S₂ r₀)[k]'hk2
      · rfl
      · simp [hb1, hb2] at heq_col; exact absurd heq_col.symm hne_col
      · simp [hb1, hb2] at heq_col; exact absurd heq_col hne_col
      · rfl
  have hpos := posEquiv_eq_of_words_eq hw
  have hval := valEquiv_eq_of_words_eq hw
  have hcell : cellPermEquiv S₁ = cellPermEquiv S₂ := by
    apply Equiv.ext
    rintro ⟨c, idx⟩
    have h1 := congrArg (fun π => valEquiv S₁ (π ((posEquiv S₁).symm ⟨c, idx⟩))) hπ
    simpa [staircasePerm, hpos, hval] using h1
  have hfor : S₁.forests = S₂.forests := by
    funext c
    apply Subtype.ext
    have hpt : ∀ i : Fin (sizes c),
        (cellPermEquiv S₁ ⟨c, i⟩).2 = (cellPermEquiv S₂ ⟨c, i⟩).2 := by
      intro i
      have h1 : cellPermEquiv S₁ ⟨c, i⟩ = cellPermEquiv S₂ ⟨c, i⟩ := congrArg (fun e => e ⟨c, i⟩) hcell
      exact eq_of_heq (Sigma.ext_iff.mp h1).2
    by_cases hev : c.val % 2 = 0
    · apply sigmaF_injective (sizes c) (S₁.forests c).1 (S₂.forests c).1 (S₁.forests c).2 (S₂.forests c).2
      intro i j
      have hi : ((if c.val % 2 = 0 then sigmaF (S₁.forests c).1 else tauF (S₁.forests c).1)
          ⟨i.val, by rw [(S₁.forests c).2]; exact i.isLt⟩).val =
          ((if c.val % 2 = 0 then sigmaF (S₂.forests c).1 else tauF (S₂.forests c).1)
          ⟨i.val, by rw [(S₂.forests c).2]; exact i.isLt⟩).val := congrArg Fin.val (hpt i)
      have hj : ((if c.val % 2 = 0 then sigmaF (S₁.forests c).1 else tauF (S₁.forests c).1)
          ⟨j.val, by rw [(S₁.forests c).2]; exact j.isLt⟩).val =
          ((if c.val % 2 = 0 then sigmaF (S₂.forests c).1 else tauF (S₂.forests c).1)
          ⟨j.val, by rw [(S₂.forests c).2]; exact j.isLt⟩).val := congrArg Fin.val (hpt j)
      simp only [hev, ↓reduceIte] at hi hj
      change (sigmaF (S₁.forests c).1 ⟨i.val, _⟩).val < (sigmaF (S₁.forests c).1 ⟨j.val, _⟩).val ↔
             (sigmaF (S₂.forests c).1 ⟨i.val, _⟩).val < (sigmaF (S₂.forests c).1 ⟨j.val, _⟩).val
      rw [hi, hj]
    · apply tauF_injective (sizes c) (S₁.forests c).1 (S₂.forests c).1 (S₁.forests c).2 (S₂.forests c).2
      intro i j
      have hi : ((if c.val % 2 = 0 then sigmaF (S₁.forests c).1 else tauF (S₁.forests c).1)
          ⟨i.val, by rw [(S₁.forests c).2]; exact i.isLt⟩).val =
          ((if c.val % 2 = 0 then sigmaF (S₂.forests c).1 else tauF (S₂.forests c).1)
          ⟨i.val, by rw [(S₂.forests c).2]; exact i.isLt⟩).val := congrArg Fin.val (hpt i)
      have hj : ((if c.val % 2 = 0 then sigmaF (S₁.forests c).1 else tauF (S₁.forests c).1)
          ⟨j.val, by rw [(S₁.forests c).2]; exact j.isLt⟩).val =
          ((if c.val % 2 = 0 then sigmaF (S₂.forests c).1 else tauF (S₂.forests c).1)
          ⟨j.val, by rw [(S₂.forests c).2]; exact j.isLt⟩).val := congrArg Fin.val (hpt j)
      simp only [hev, ↓reduceIte] at hi hj
      change (tauF (S₁.forests c).1 ⟨i.val, _⟩).val < (tauF (S₁.forests c).1 ⟨j.val, _⟩).val ↔
             (tauF (S₂.forests c).1 ⟨i.val, _⟩).val < (tauF (S₂.forests c).1 ⟨j.val, _⟩).val
      rw [hi, hj]
  cases S₁; cases S₂
  simp only at hfor hw
  subst hfor; subst hw; rfl


def chainWeight : List PlaneForest → ℕ
  | [] => 1
  | [_] => 1
  | F₁ :: F₂ :: rest => f F₁ F₂ * chainWeight (F₂ :: rest)

abbrev AdmWord (T U : PlaneForest) : Type :=
  { w : List Bool // Admissible T U w }

instance instFintypeAdmWord (T U : PlaneForest) : Fintype (AdmWord T U) :=
  Fintype.ofList
    (((allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))).attach.map
      fun ⟨w, hw⟩ => ⟨w, of_decide_eq_true (List.mem_filter.mp hw).2⟩) (by
      rintro ⟨w, hw⟩
      rw [List.mem_map]
      have hmem : w ∈ (allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w)) := by
        rw [List.mem_filter, mem_allInterleavings]
        exact ⟨⟨hw.1, hw.2.1⟩, decide_eq_true hw⟩
      exact ⟨⟨w, hmem⟩, List.mem_attach _ _, rfl⟩)

lemma card_admWord (T U : PlaneForest) : Fintype.card (AdmWord T U) = f T U := by
  set L := (allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))
  have hnd : L.Nodup := (nodup_allInterleavings T.size U.size).filter _
  let M : List (AdmWord T U) := L.attach.map fun ⟨w, hw⟩ => ⟨w, of_decide_eq_true (List.mem_filter.mp hw).2⟩
  have hndM : M.Nodup := by
    refine (List.nodup_attach.mpr hnd).map ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (congrArg (fun x : AdmWord T U => x.1) h)
  have hmem : ∀ x : AdmWord T U, x ∈ M := by
    rintro ⟨w, hw⟩
    rw [List.mem_map]
    have hm : w ∈ L := by
      rw [List.mem_filter, mem_allInterleavings]
      exact ⟨⟨hw.1, hw.2.1⟩, decide_eq_true hw⟩
    exact ⟨⟨w, hm⟩, List.mem_attach _ _, rfl⟩
  have hcard : Fintype.card (AdmWord T U) = M.length := by
    rw [← List.toFinset_card_of_nodup hndM]
    rfl
  rw [hcard]
  simp only [M, List.length_map, List.length_attach, L, f]

abbrev ForestOfSize (n : ℕ) := { F : PlaneForest // F.size = n }

instance instFintypeForestOfSize (n : ℕ) : Fintype (ForestOfSize n) :=
  Fintype.ofList
    ((forestsOfSize n).attach.map fun ⟨F, hF⟩ => ⟨F, (mem_forestsOfSize n F).mp hF⟩) (by
      rintro ⟨F, hF⟩
      rw [List.mem_map]
      exact ⟨⟨F, (mem_forestsOfSize n F).mpr hF⟩, List.mem_attach _ _, rfl⟩)

def edgePair {m : ℕ} {sizes : Fin m → ℕ} (Fs : (r : Fin m) → ForestOfSize (sizes r)) (r : Fin (m - 1)) :
    PlaneForest × PlaneForest :=
  if r.val % 2 = 0 then ((Fs ⟨r.val, by omega⟩).1, (Fs ⟨r.val + 1, by omega⟩).1)
  else ((Fs ⟨r.val + 1, by omega⟩).1.mirror, (Fs ⟨r.val, by omega⟩).1.mirror)

abbrev EdgeWord {m : ℕ} {sizes : Fin m → ℕ} (Fs : (r : Fin m) → ForestOfSize (sizes r)) (r : Fin (m - 1)) : Type :=
  AdmWord (edgePair Fs r).1 (edgePair Fs r).2

lemma card_edgeWord {m : ℕ} {sizes : Fin m → ℕ}
    (Fs : (r : Fin m) → ForestOfSize (sizes r)) (r : Fin (m - 1)) :
    Fintype.card (EdgeWord Fs r) = f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 := by
  rw [card_admWord]
  unfold edgePair
  split_ifs
  · rfl
  · exact (f_mirror_swap _ _).symm

theorem sum_staircase_fixed_sizes_le (m : ℕ) (sizes : Fin m → ℕ) :
    ∑ Fs : (r : Fin m) → ForestOfSize (sizes r),
      (∏ r : Fin (m - 1), f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1) ≤
    avCount (∑ r : Fin m, sizes r) := by
  let SType := (Fs : (r : Fin m) → ForestOfSize (sizes r)) × ((r : Fin (m - 1)) → EdgeWord Fs r)
  have hcard_S : Fintype.card SType =
      ∑ Fs : (r : Fin m) → ForestOfSize (sizes r),
        (∏ r : Fin (m - 1), f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro Fs _
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro r _
    exact card_edgeWord Fs r
  rw [← hcard_S]
  unfold avCount
  let toStair : SType → Staircase m sizes := fun ⟨Fs, ws⟩ =>
    { forests := Fs
      words := fun r => (ws r).1
      words_adm := fun r => by
        have h := (ws r).2
        unfold edgePair at h
        split_ifs at h ⊢ <;> exact h }
  refine Fintype.card_le_of_injective
    (fun s => (⟨staircasePerm (toStair s), staircasePerm_avoids1324 (toStair s)⟩ :
      { σ : Equiv.Perm (Fin (∑ r : Fin m, sizes r)) // Avoids1324 σ })) ?_
  intro s₁ s₂ hEq
  have hS : toStair s₁ = toStair s₂ := staircasePerm_injective (congrArg Subtype.val hEq)
  rcases s₁ with ⟨Fs₁, ws₁⟩
  rcases s₂ with ⟨Fs₂, ws₂⟩
  have hF : Fs₁ = Fs₂ := congrArg Staircase.forests hS
  subst hF
  congr 1
  funext r
  exact Subtype.ext (congrArg (fun S => S.words r) hS)


lemma card_compositions : ∀ (k n : ℕ),
    Fintype.card { sizes : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (sizes r).val) = n } =
      (n + k).choose k
  | 0, n => by
    have hsub : Subsingleton { sizes : Fin 1 → Fin (n + 1) // (∑ r : Fin 1, (sizes r).val) = n } := by
      constructor
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext; funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Fin.sum_univ_one] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    rw [Nat.choose_zero_right]
    exact @Fintype.card_unique _ (uniqueOfSubsingleton ⟨fun _ => ⟨n, Nat.lt_succ_self n⟩, by simp⟩) _
  | k + 1, n => by
    let e : { sizes : Fin (k + 2) → Fin (n + 1) // (∑ r : Fin (k + 2), (sizes r).val) = n } ≃
        (a : Fin (n + 1)) × { rest : Fin (k + 1) → Fin (n - a.val + 1) // (∑ r : Fin (k + 1), (rest r).val) = n - a.val } :=
      { toFun := fun ⟨s, hs⟩ =>
          ⟨s 0, ⟨fun r => ⟨(s r.succ).val, by
            have hsum := Fin.sum_univ_succ (fun i : Fin (k + 2) => (s i).val)
            rw [hsum] at hs
            have hle : (s r.succ).val ≤ ∑ i : Fin (k + 1), (s i.succ).val :=
              Finset.single_le_sum (f := fun i : Fin (k + 1) => (s i.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega⟩, by
            have hsum := Fin.sum_univ_succ (fun i : Fin (k + 2) => (s i).val)
            rw [hsum] at hs
            dsimp only
            omega⟩⟩
        invFun := fun ⟨a, ⟨rest, hrest⟩⟩ =>
          ⟨Fin.cons a (fun r => ⟨(rest r).val, by have := (rest r).isLt; omega⟩), by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have ha := a.isLt
            omega⟩
        left_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro r; simp
        right_inv := fun ⟨a, ⟨rest, hrest⟩⟩ => by
          refine Sigma.ext (by simp) (heq_of_eq ?_)
          apply Subtype.ext; funext r; ext; simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hih : ∀ a : Fin (n + 1),
        Fintype.card { rest : Fin (k + 1) → Fin (n - a.val + 1) // (∑ r : Fin (k + 1), (rest r).val) = n - a.val } =
          (n - a.val + k).choose k := fun a => card_compositions k (n - a.val)
    simp only [hih]
    let rev : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := fun a => ⟨n - a.val, by omega⟩
        invFun := fun a => ⟨n - a.val, by omega⟩
        left_inv := fun a => by ext; dsimp; omega
        right_inv := fun a => by ext; dsimp; omega }
    have hrev : ∑ a : Fin (n + 1), (n - a.val + k).choose k = ∑ j ∈ Finset.range (n + 1), (j + k).choose k := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (j + k).choose k)]
      exact Equiv.sum_comp rev (fun j : Fin (n + 1) => (j.val + k).choose k)
    rw [hrev]
    clear hih rev hrev e
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      have h2 : m + (k + 1) = m + 1 + k := by omega
      rw [h1, h2, Nat.choose_succ_succ, add_comm]

lemma sum_choose_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n + k).choose k : ℝ) * x ^ n ≤ (1 - x)⁻¹ ^ (k + 1) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  induction k generalizing N with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    have hgeom : (1 - x) * ∑ n ∈ Finset.range (N + 1), x ^ n = 1 - x ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hle1 : (1 - x) * ∑ n ∈ Finset.range (N + 1), x ^ n ≤ 1 := by
      rw [hgeom]
      have : 0 ≤ x ^ (N + 1) := pow_nonneg hx0 _
      linarith
    rw [← one_div, le_div_iff₀ h1x]
    linarith
  | succ k ih =>
    have hstick : ∀ n : ℕ, ((n + (k + 1)).choose (k + 1) : ℝ) =
        ∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm]
        have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
        have h2 : m + (k + 1) = m + 1 + k := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        push_cast; ring
    have hswap : ∑ n ∈ Finset.range (N + 1), ((n + (k + 1)).choose (k + 1) : ℝ) * x ^ n =
        ∑ j ∈ Finset.range (N + 1), ((j + k).choose k : ℝ) * x ^ j *
          ∑ d ∈ Finset.range (N - j + 1), x ^ d := by
      have hL : ∀ n ∈ Finset.range (N + 1),
          ((n + (k + 1)).choose (k + 1) : ℝ) * x ^ n =
            ∑ j ∈ Finset.range (N + 1), if j ≤ n then ((j + k).choose k : ℝ) * x ^ n else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [hstick n, Finset.sum_mul]
        symm
        rw [← Finset.sum_filter]
        have hflt : Finset.filter (fun j => j ≤ n) (Finset.range (N + 1)) = Finset.range (n + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hflt : Finset.filter (fun n => j ≤ n) (Finset.range (N + 1)) =
          (Finset.range (N - j + 1)).image (fun d => j + d) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · intro ⟨hn, hjn⟩; exact ⟨n - j, by omega, by omega⟩
        · rintro ⟨d, hd, rfl⟩; omega
      rw [hflt, Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl
      intro d _
      rw [pow_add]; ring
    rw [hswap]
    have hgeom_le : ∀ M : ℕ, ∑ d ∈ Finset.range (M + 1), x ^ d ≤ (1 - x)⁻¹ := by
      intro M
      have hg : (1 - x) * ∑ d ∈ Finset.range (M + 1), x ^ d = 1 - x ^ (M + 1) := by
        induction M with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
      have hle1 : (1 - x) * ∑ d ∈ Finset.range (M + 1), x ^ d ≤ 1 := by
        rw [hg]; have := pow_nonneg hx0 (M + 1); linarith
      rw [← one_div, le_div_iff₀ h1x]
      linarith
    calc
      ∑ j ∈ Finset.range (N + 1), ((j + k).choose k : ℝ) * x ^ j * ∑ d ∈ Finset.range (N - j + 1), x ^ d
          ≤ ∑ j ∈ Finset.range (N + 1), ((j + k).choose k : ℝ) * x ^ j * (1 - x)⁻¹ := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hgeom_le (N - j)) (by positivity)
      _ = (∑ j ∈ Finset.range (N + 1), ((j + k).choose k : ℝ) * x ^ j) * (1 - x)⁻¹ := by
            rw [Finset.sum_mul]
      _ ≤ (1 - x)⁻¹ ^ (k + 1) * (1 - x)⁻¹ :=
            mul_le_mul_of_nonneg_right (ih N) (by positivity)
      _ = (1 - x)⁻¹ ^ (k + 2) := by ring

lemma choose_mul_pow_le_inv_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k n : ℕ) :
    ((n + k).choose k : ℝ) * x ^ n ≤ (1 - x)⁻¹ ^ (k + 1) := by
  have hle := Finset.single_le_sum (f := fun j => ((j + k).choose k : ℝ) * x ^ j)
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact le_trans hle (sum_choose_mul_pow_le hx0 hx1 k n)

theorem staircase_weight_finite_le {z z₁ : ℝ} (hz : 0 < z) (hzz₁ : z < z₁)
    (hsum : Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n)) (k N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      ∑ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
        ∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
          (∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℝ)) * z ^ n ≤
    (1 - z / z₁)⁻¹ ^ (k + 1) * ∑' n : ℕ, (avCount n : ℝ) * z₁ ^ n := by
  have hz₁ : 0 < z₁ := lt_trans hz hzz₁
  have hx0 : 0 ≤ z / z₁ := le_of_lt (div_pos hz hz₁)
  have hx1 : z / z₁ < 1 := (div_lt_one hz₁).mpr hzz₁
  have hterm : ∀ n ∈ Finset.range (N + 1),
      (∑ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
        ∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
          (∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℝ)) * z ^ n) ≤
      (1 - z / z₁)⁻¹ ^ (k + 1) * ((avCount n : ℝ) * z₁ ^ n) := by
    intro n _
    have hinner : ∀ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
        (∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
          (∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℝ)) * z ^ n) ≤
        (avCount n : ℝ) * z ^ n := by
      intro sizes
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hz) n)
      have hnat := sum_staircase_fixed_sizes_le (k + 1) (fun r => (sizes.1 r).val)
      rw [sizes.2] at hnat
      have hcast : (∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
          ∏ r : Fin k, (f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℝ)) =
          ((∑ Fs : (r : Fin (k + 1)) → ForestOfSize (sizes.1 r).val,
            ∏ r : Fin k, f (Fs ⟨r.val, by omega⟩).1 (Fs ⟨r.val + 1, by omega⟩).1 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      exact_mod_cast hnat
    calc
      ∑ sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n }, _
          ≤ ∑ _sizes : { s : Fin (k + 1) → Fin (n + 1) // (∑ r : Fin (k + 1), (s r).val) = n },
              ((avCount n : ℝ) * z ^ n) := Finset.sum_le_sum (fun s _ => hinner s)
      _ = ((n + k).choose k : ℝ) * ((avCount n : ℝ) * z ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, card_compositions k n, nsmul_eq_mul]
      _ = (((n + k).choose k : ℝ) * (z / z₁) ^ n) * ((avCount n : ℝ) * z₁ ^ n) := by
            rw [div_pow]
            have hz1n : z₁ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hz₁)
            field_simp [hz1n]
      _ ≤ (1 - z / z₁)⁻¹ ^ (k + 1) * ((avCount n : ℝ) * z₁ ^ n) :=
            mul_le_mul_of_nonneg_right (choose_mul_pow_le_inv_pow hx0 hx1 k n) (by positivity)
  calc
    ∑ n ∈ Finset.range (N + 1), _ ≤
        ∑ n ∈ Finset.range (N + 1), (1 - z / z₁)⁻¹ ^ (k + 1) * ((avCount n : ℝ) * z₁ ^ n) :=
      Finset.sum_le_sum hterm
    _ = (1 - z / z₁)⁻¹ ^ (k + 1) * ∑ n ∈ Finset.range (N + 1), (avCount n : ℝ) * z₁ ^ n := by
      rw [← Finset.mul_sum]
    _ ≤ (1 - z / z₁)⁻¹ ^ (k + 1) * ∑' n : ℕ, (avCount n : ℝ) * z₁ ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsum.sum_le_tsum (Finset.range (N + 1)) (fun n _ => by positivity)

end Av1324C30aLB

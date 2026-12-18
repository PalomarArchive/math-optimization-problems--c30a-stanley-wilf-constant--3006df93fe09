module

public import C30aV2.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Av1324C30aUB


theorem avoids213_symm {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (h : Avoids213 σ (fun _ => True)) : Avoids213 σ.symm (fun _ => True) := by
  intro a b c hab hbc _ _ _ ⟨hba, hac⟩
  exact h (σ.symm b) (σ.symm a) (σ.symm c) hba hac trivial trivial trivial
    ⟨by simpa using hab, by simpa using hbc⟩

theorem avoids132_symm {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (h : Avoids132 τ (fun _ => True)) : Avoids132 τ.symm (fun _ => True) := by
  intro a b c hab hbc _ _ _ ⟨hac, hcb⟩
  exact h (τ.symm a) (τ.symm c) (τ.symm b) hac hcb trivial trivial trivial
    ⟨by simpa using hab, by simpa using hbc⟩

lemma ascBot_getD_eq {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (ascBot σ).getD i.val false =
      if hi : i.val + 1 < k then decide (σ i < σ ⟨i.val + 1, hi⟩) else false := by
  unfold ascBot
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  simp only [Option.map_some, Option.getD_some]

lemma ascTop_getD_eq {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (ascTop τ).getD i.val false =
      if hi : 0 < i.val then decide (τ ⟨i.val - 1, by omega⟩ < τ i) else false := by
  unfold ascTop
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  simp only [Option.map_some, Option.getD_some]
  by_cases h0 : 0 < i.val
  · simp [h0, i.isLt]
  · simp [h0]

lemma ascBot_false_iff_rtlMax {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (h213 : Avoids213 σ (fun _ => True)) (i : Fin k) :
    (ascBot σ).getD i.val false = false ↔ ∀ j : Fin k, i < j → σ j < σ i := by
  rw [ascBot_getD_eq]
  constructor
  · intro hf j hij
    by_contra hge
    have hlt : σ i < σ j := lt_of_le_of_ne (not_lt.mp hge)
      (fun heq => ne_of_lt hij (σ.injective heq))
    have hi1 : i.val + 1 < k := by have := Fin.lt_def.mp hij; have := j.isLt; omega
    simp only [hi1, ↓reduceDIte, decide_eq_false_iff_not] at hf
    let i1 : Fin k := ⟨i.val + 1, hi1⟩
    have hi_lt_i1 : i < i1 := Fin.lt_def.mpr (by dsimp [i1]; omega)
    have hsi1_lt_si : σ i1 < σ i := lt_of_le_of_ne (not_lt.mp hf)
      (fun heq => ne_of_lt hi_lt_i1 (σ.injective heq.symm))
    have hi1_ne_j : i1 ≠ j := fun heq => by
      rw [heq] at hsi1_lt_si; exact lt_asymm hlt hsi1_lt_si
    have hi1_lt_j : i1 < j := lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [i1]; have := Fin.lt_def.mp hij; omega)) hi1_ne_j
    exact h213 i i1 j hi_lt_i1 hi1_lt_j trivial trivial trivial ⟨hsi1_lt_si, hlt⟩
  · intro hmax
    split_ifs with hi1
    · rw [decide_eq_false_iff_not]
      exact not_lt.mpr (le_of_lt (hmax ⟨i.val + 1, hi1⟩ (Fin.lt_def.mpr (by simp))))
    · rfl

lemma rtlMax_symm_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (∀ j : Fin k, i < j → σ j < σ i) ↔ (∀ y : Fin k, σ i < y → σ.symm y < i) := by
  constructor
  · intro h y hy
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have := congrArg σ heq; simp at this; exact ne_of_lt hy this
    · have := h (σ.symm y) hlt; simp at this; exact lt_asymm hy this
  · intro h j hij
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · exact ne_of_lt hij (σ.injective heq)
    · have := h (σ j) hlt; simp at this; exact lt_asymm hij this

lemma ascTop_false_iff_ltrMin {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (h132 : Avoids132 τ (fun _ => True)) (i : Fin m) :
    (ascTop τ).getD i.val false = false ↔ ∀ j : Fin m, j < i → τ i < τ j := by
  rw [ascTop_getD_eq]
  constructor
  · intro hf j hji
    by_contra hge
    have hlt : τ j < τ i := lt_of_le_of_ne (not_lt.mp hge)
      (fun heq => ne_of_lt hji (τ.injective heq))
    have hi0 : 0 < i.val := by have := Fin.lt_def.mp hji; omega
    simp only [hi0, ↓reduceDIte, decide_eq_false_iff_not] at hf
    let i0 : Fin m := ⟨i.val - 1, by omega⟩
    have hi0_lt_i : i0 < i := Fin.lt_def.mpr (by dsimp [i0]; omega)
    have hti_lt_ti0 : τ i < τ i0 := lt_of_le_of_ne (not_lt.mp hf)
      (fun heq => ne_of_lt hi0_lt_i (τ.injective heq.symm))
    have hj_ne_i0 : j ≠ i0 := fun heq => by
      rw [heq] at hlt; exact lt_asymm hlt hti_lt_ti0
    have hj_lt_i0 : j < i0 := lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [i0]; have := Fin.lt_def.mp hji; omega)) hj_ne_i0
    exact h132 j i0 i hj_lt_i0 hi0_lt_i trivial trivial trivial ⟨hlt, hti_lt_ti0⟩
  · intro hmin
    split_ifs with hi0
    · rw [decide_eq_false_iff_not]
      exact not_lt.mpr (le_of_lt (hmin ⟨i.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))))
    · rfl

lemma ltrMin_symm_iff {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (∀ j : Fin m, j < i → τ i < τ j) ↔ (∀ y : Fin m, y < τ i → i < τ.symm y) := by
  constructor
  · intro h y hy
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have := congrArg τ heq; simp at this; exact ne_of_lt hy this
    · have := h (τ.symm y) hlt; simp at this; exact lt_asymm hy this
  · intro h j hji
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · exact ne_of_lt hji (τ.injective heq)
    · have := h (τ j) hlt; simp at this; exact lt_asymm hji this

private lemma eq_of_antitone_bij {k : ℕ} {X Y : Finset (Fin k)}
    {f₁ f₂ : Equiv.Perm (Fin k)}
    (hmap₁ : ∀ i, i ∈ X ↔ f₁ i ∈ Y)
    (hmap₂ : ∀ i, i ∈ X ↔ f₂ i ∈ Y)
    (hanti₁ : ∀ i ∈ X, ∀ j ∈ X, i < j → f₁ j < f₁ i)
    (hanti₂ : ∀ i ∈ X, ∀ j ∈ X, i < j → f₂ j < f₂ i)
    {i : Fin k} (hi : i ∈ X) : f₁ i = f₂ i := by
  have hcnt : ∀ (f : Equiv.Perm (Fin k)),
      (∀ x, x ∈ X ↔ f x ∈ Y) → (∀ a ∈ X, ∀ b ∈ X, a < b → f b < f a) →
      (Y.filter (fun y => f i < y)).card = (X.filter (fun j => j < i)).card := by
    intro f hmap hanti
    symm
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjX, hji⟩
      exact Finset.mem_filter.mpr ⟨(hmap j).mp hjX, hanti j hjX i hi hji⟩
    · intro j₁ _ j₂ _ heq; exact f.injective heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyY, hlt⟩
      have hfx : f.symm y ∈ X := (hmap (f.symm y)).mpr (by simpa using hyY)
      have hj_lt : f.symm y < i := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · have := congrArg f heq; simp at this; exact ne_of_lt hlt this
        · have := hanti i hi (f.symm y) hfx hgt; simp at this; exact lt_asymm hlt this
      exact ⟨f.symm y, Finset.mem_filter.mpr ⟨hfx, hj_lt⟩, by simp⟩
  have hc1 := hcnt f₁ hmap₁ hanti₁
  have hc2 := hcnt f₂ hmap₂ hanti₂
  have heq_card : (Y.filter (fun y => f₁ i < y)).card = (Y.filter (fun y => f₂ i < y)).card := by
    rw [hc1, hc2]
  have hy1 : f₁ i ∈ Y := (hmap₁ i).mp hi
  have hy2 : f₂ i ∈ Y := (hmap₂ i).mp hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Y.filter (fun y => f₂ i < y) ⊂ Y.filter (fun y => f₁ i < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨f₂ i, Finset.mem_filter.mpr ⟨hy2, hlt⟩, by simp⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyY, h2⟩
        exact Finset.mem_filter.mpr ⟨hyY, lt_trans hlt h2⟩
    have := Finset.card_lt_card hsub; omega
  · have hsub : Y.filter (fun y => f₁ i < y) ⊂ Y.filter (fun y => f₂ i < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨f₁ i, Finset.mem_filter.mpr ⟨hy1, hgt⟩, by simp⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyY, h1⟩
        exact Finset.mem_filter.mpr ⟨hyY, lt_trans hgt h1⟩
    have := Finset.card_lt_card hsub; omega

private lemma av213_no_lt_at_max_diff {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin k)}
    (h₁ : Avoids213 σ₁ (fun _ => True)) (h₂ : Avoids213 σ₂ (fun _ => True))
    (hu : ascBot σ₁ = ascBot σ₂) (hu' : ascBot σ₁.symm = ascBot σ₂.symm)
    {i : Fin k} (hmax : ∀ m : Fin k, i < m → σ₁ m = σ₂ m) (hlt : σ₁ i < σ₂ i) : False := by
  let X : Finset (Fin k) := Finset.univ.filter (fun x => (ascBot σ₁).getD x.val false = false)
  let Y : Finset (Fin k) := Finset.univ.filter (fun y => (ascBot σ₁.symm).getD y.val false = false)
  have hmap₁ : ∀ x, x ∈ X ↔ σ₁ x ∈ Y := fun x => by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ascBot_false_iff_rtlMax h₁, ascBot_false_iff_rtlMax (avoids213_symm h₁), rtlMax_symm_iff]
    simp only [Equiv.symm_apply_apply]
  have hmap₂ : ∀ x, x ∈ X ↔ σ₂ x ∈ Y := fun x => by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and, hu, hu']
    rw [ascBot_false_iff_rtlMax h₂, ascBot_false_iff_rtlMax (avoids213_symm h₂), rtlMax_symm_iff]
    simp only [Equiv.symm_apply_apply]
  have hanti₁ : ∀ a ∈ X, ∀ b ∈ X, a < b → σ₁ b < σ₁ a := fun a ha b _ hab =>
    (ascBot_false_iff_rtlMax h₁ a).mp (Finset.mem_filter.mp ha).2 b hab
  have hanti₂ : ∀ a ∈ X, ∀ b ∈ X, a < b → σ₂ b < σ₂ a := fun a ha b _ hab => by
    have ha2 : (ascBot σ₂).getD a.val false = false := hu ▸ (Finset.mem_filter.mp ha).2
    exact (ascBot_false_iff_rtlMax h₂ a).mp ha2 b hab
  have hi_not_X : i ∉ X := fun hiX =>
    ne_of_lt hlt (eq_of_antitone_bij hmap₁ hmap₂ hanti₁ hanti₂ hiX)
  have hnot_rtl₂ : ¬ (∀ m : Fin k, i < m → σ₂ m < σ₂ i) := by
    intro hall
    have h2f := (ascBot_false_iff_rtlMax h₂ i).mpr hall
    rw [← hu] at h2f
    exact hi_not_X (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2f⟩)
  push Not at hnot_rtl₂
  rcases hnot_rtl₂ with ⟨m, him, hle_m⟩
  have hlt_m : σ₂ i < σ₂ m := lt_of_le_of_ne hle_m (fun heq => ne_of_lt him (σ₂.injective heq))
  have hm_eq : σ₁ m = σ₂ m := hmax m him
  let l : Fin k := σ₁.symm (σ₂ i)
  have hl_val : σ₁ l = σ₂ i := by simp [l]
  have hl_lt_i : l < i := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hil
    · rw [← heq] at hl_val; exact ne_of_lt hlt hl_val
    · have hl_eq := hmax l hil
      rw [hl_val] at hl_eq
      exact ne_of_lt hil (σ₂.injective hl_eq)
  exact h₁ l i m hl_lt_i him trivial trivial trivial ⟨by rw [hl_val]; exact hlt, by rw [hl_val, hm_eq]; exact hlt_m⟩

theorem ascBot_pair_injective_av213 (k : ℕ) :
    Function.Injective (fun σ : Av213 k => (ascBot σ.1, ascBot σ.1.symm)) := by
  intro σ₁ σ₂ heq
  rcases Prod.mk.inj heq with ⟨hu, hu'⟩
  apply Subtype.ext
  by_contra hne
  let D : Finset (Fin k) := Finset.univ.filter (fun i => σ₁.1 i ≠ σ₂.1 i)
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext i
    by_contra hi
    have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hi (congrArg Fin.val h)⟩
    rw [hemp] at hmem; exact Finset.notMem_empty i hmem
  let i := D.max' hD_ne
  have hi_ne : σ₁.1 i ≠ σ₂.1 i := (Finset.mem_filter.mp (Finset.max'_mem D hD_ne)).2
  have hmax : ∀ m : Fin k, i < m → σ₁.1 m = σ₂.1 m := by
    intro m him
    by_contra hne_m
    have hm_le : m ≤ i := Finset.le_max' D m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩)
    exact not_lt.mpr hm_le him
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact av213_no_lt_at_max_diff σ₁.2 σ₂.2 hu hu' hmax hlt
  · exact av213_no_lt_at_max_diff σ₂.2 σ₁.2 hu.symm hu'.symm (fun m hm => (hmax m hm).symm) hgt

private lemma av132_no_lt_at_min_diff {m : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin m)}
    (h₁ : Avoids132 τ₁ (fun _ => True)) (h₂ : Avoids132 τ₂ (fun _ => True))
    (hv : ascTop τ₁ = ascTop τ₂) (hv' : ascTop τ₁.symm = ascTop τ₂.symm)
    {i : Fin m} (hmin : ∀ j : Fin m, j < i → τ₁ j = τ₂ j) (hlt : τ₂ i < τ₁ i) : False := by
  let X : Finset (Fin m) := Finset.univ.filter (fun x => (ascTop τ₁).getD x.val false = false)
  let Y : Finset (Fin m) := Finset.univ.filter (fun y => (ascTop τ₁.symm).getD y.val false = false)
  have hmap₁ : ∀ x, x ∈ X ↔ τ₁ x ∈ Y := fun x => by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ascTop_false_iff_ltrMin h₁, ascTop_false_iff_ltrMin (avoids132_symm h₁), ltrMin_symm_iff]
    simp only [Equiv.symm_apply_apply]
  have hmap₂ : ∀ x, x ∈ X ↔ τ₂ x ∈ Y := fun x => by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and, hv, hv']
    rw [ascTop_false_iff_ltrMin h₂, ascTop_false_iff_ltrMin (avoids132_symm h₂), ltrMin_symm_iff]
    simp only [Equiv.symm_apply_apply]
  have hanti₁ : ∀ a ∈ X, ∀ b ∈ X, a < b → τ₁ b < τ₁ a := fun a _ b hb hab =>
    (ascTop_false_iff_ltrMin h₁ b).mp (Finset.mem_filter.mp hb).2 a hab
  have hanti₂ : ∀ a ∈ X, ∀ b ∈ X, a < b → τ₂ b < τ₂ a := fun a _ b hb hab => by
    have hb2 : (ascTop τ₂).getD b.val false = false := hv ▸ (Finset.mem_filter.mp hb).2
    exact (ascTop_false_iff_ltrMin h₂ b).mp hb2 a hab
  have hi_not_X : i ∉ X := fun hiX =>
    ne_of_gt hlt (eq_of_antitone_bij hmap₁ hmap₂ hanti₁ hanti₂ hiX)
  have hnot_ltr₂ : ¬ (∀ j : Fin m, j < i → τ₂ i < τ₂ j) := by
    intro hall
    have h2f := (ascTop_false_iff_ltrMin h₂ i).mpr hall
    rw [← hv] at h2f
    exact hi_not_X (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2f⟩)
  push Not at hnot_ltr₂
  rcases hnot_ltr₂ with ⟨j, hji, hle_j⟩
  have hlt_j : τ₂ j < τ₂ i := lt_of_le_of_ne hle_j (fun heq => ne_of_lt hji (τ₂.injective heq))
  have hj_eq : τ₁ j = τ₂ j := hmin j hji
  let r : Fin m := τ₁.symm (τ₂ i)
  have hr_val : τ₁ r = τ₂ i := by simp [r]
  have hi_lt_r : i < r := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hri
    · rw [heq] at hr_val; exact ne_of_gt hlt hr_val
    · have hr_eq := hmin r hri
      rw [hr_val] at hr_eq
      exact ne_of_lt hri (τ₂.injective hr_eq.symm)
  exact h₁ j i r hji hi_lt_r trivial trivial trivial ⟨by rw [hj_eq, hr_val]; exact hlt_j, by rw [hr_val]; exact hlt⟩

theorem ascTop_pair_injective_av132 (m : ℕ) :
    Function.Injective (fun τ : Av132 m => (ascTop τ.1, ascTop τ.1.symm)) := by
  intro τ₁ τ₂ heq
  rcases Prod.mk.inj heq with ⟨hv, hv'⟩
  apply Subtype.ext
  by_contra hne
  let D : Finset (Fin m) := Finset.univ.filter (fun i => τ₁.1 i ≠ τ₂.1 i)
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext i
    by_contra hi
    have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hi (congrArg Fin.val h)⟩
    rw [hemp] at hmem; exact Finset.notMem_empty i hmem
  let i := D.min' hD_ne
  have hi_ne : τ₁.1 i ≠ τ₂.1 i := (Finset.mem_filter.mp (Finset.min'_mem D hD_ne)).2
  have hmin : ∀ j : Fin m, j < i → τ₁.1 j = τ₂.1 j := by
    intro j hji
    by_contra hne_j
    have hi_le : i ≤ j := Finset.min'_le D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
    exact not_lt.mpr hi_le hji
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact av132_no_lt_at_min_diff τ₂.2 τ₁.2 hv.symm hv'.symm (fun j hj => (hmin j hj).symm) hlt
  · exact av132_no_lt_at_min_diff τ₁.2 τ₂.2 hv hv' hmin hgt

end Av1324C30aUB

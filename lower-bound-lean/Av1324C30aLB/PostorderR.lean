module

public import Av1324C30aLB.Harris
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Av1324C30aLB


def extendAt (U : PlaneForest) (k : ℕ) : PlaneForest :=
  U.take (U.length - k) ++ [PNode.node (U.drop (U.length - k))]

def ExtendsStep (U U' : PlaneForest) : Prop :=
  ∃ k ≤ U.length, U' = extendAt U k

inductive ExtendsN : ℕ → PlaneForest → PlaneForest → Prop
  | zero (U : PlaneForest) : ExtendsN 0 U U
  | succ {s : ℕ} {U U'' U' : PlaneForest} :
      ExtendsN s U U'' → ExtendsStep U'' U' → ExtendsN (s + 1) U U'

def Extends (U U' : PlaneForest) : Prop :=
  ∃ s : ℕ, ExtendsN s U U'

lemma extendAt_size (U : PlaneForest) (k : ℕ) :
    (extendAt U k).size = U.size + 1 := by
  unfold extendAt
  rw [PlaneForest.size_append, PlaneForest.size_cons, PlaneForest.size_nil, Nat.add_zero, PNode.size_node]
  have h := congrArg PlaneForest.size (List.take_append_drop (U.length - k) U)
  rw [PlaneForest.size_append] at h
  omega

lemma extendAt_length (U : PlaneForest) {k : ℕ} (hk : k ≤ U.length) :
    (extendAt U k).length = U.length - k + 1 := by
  unfold extendAt
  simp only [List.length_append, List.length_take, List.length_singleton]
  omega

lemma extendsN_size {s : ℕ} {U U' : PlaneForest} (h : ExtendsN s U U') :
    U'.size = U.size + s := by
  induction h with
  | zero => simp
  | succ _ hstep ih =>
    rcases hstep with ⟨k, _, rfl⟩
    rw [extendAt_size, ih]; omega

lemma extendsN_length_le {s : ℕ} {U U' : PlaneForest} (h : ExtendsN s U U') :
    U'.length ≤ U.length + s := by
  induction h with
  | zero => simp
  | succ _ hstep ih =>
    rcases hstep with ⟨k, hk, rfl⟩
    rw [extendAt_length _ hk]; omega

def stripLast (U : PlaneForest) : PlaneForest :=
  match U.reverse with
  | [] => []
  | PNode.node C :: revA => revA.reverse ++ C

lemma stripLast_extendAt (U : PlaneForest) (k : ℕ) :
    stripLast (extendAt U k) = U := by
  unfold stripLast extendAt
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  dsimp only
  rw [List.reverse_reverse]
  exact List.take_append_drop (U.length - k) U

lemma stripLast_size {U' : PlaneForest} (hne : U' ≠ []) :
    (stripLast U').size + 1 = U'.size := by
  rcases PlaneForest.eq_nil_or_appendNode U' with rfl | ⟨A, C, rfl⟩
  · exact absurd rfl hne
  · have hstrip : stripLast (A.appendNode C) = A ++ C := by
      unfold stripLast PlaneForest.appendNode
      simp [List.reverse_append]
    rw [hstrip, PlaneForest.size_append, PlaneForest.size_appendNode]; omega

lemma extendAt_stripLast_of_ne_nil {U' : PlaneForest} (hne : U' ≠ []) :
    ∃ k ≤ (stripLast U').length, U' = extendAt (stripLast U') k := by
  rcases PlaneForest.eq_nil_or_appendNode U' with rfl | ⟨A, C, rfl⟩
  · exact absurd rfl hne
  · have hstrip : stripLast (A.appendNode C) = A ++ C := by
      unfold stripLast PlaneForest.appendNode
      simp [List.reverse_append]
    rw [hstrip]
    refine ⟨C.length, by simp, ?_⟩
    unfold extendAt PlaneForest.appendNode
    have hsub : (A ++ C).length - C.length = A.length := by simp
    rw [hsub, List.take_left, List.drop_left]

lemma extendsStep_stripLast {U' : PlaneForest} (hne : U' ≠ []) :
    ExtendsStep (stripLast U') U' :=
  extendAt_stripLast_of_ne_nil hne

lemma extendAt_inj {U₁ U₂ : PlaneForest} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ U₁.length) (hk₂ : k₂ ≤ U₂.length)
    (heq : extendAt U₁ k₁ = extendAt U₂ k₂) : U₁ = U₂ ∧ k₁ = k₂ := by
  have hU : U₁ = U₂ := by
    have := congrArg stripLast heq
    rwa [stripLast_extendAt, stripLast_extendAt] at this
  subst hU
  have hlen := congrArg List.length heq
  rw [extendAt_length U₁ hk₁, extendAt_length U₁ hk₂] at hlen
  exact ⟨rfl, by omega⟩

lemma extendsStep_unique {U₁ U₂ U' : PlaneForest}
    (h1 : ExtendsStep U₁ U') (h2 : ExtendsStep U₂ U') : U₁ = U₂ := by
  rcases h1 with ⟨k₁, hk₁, rfl⟩
  rcases h2 with ⟨k₂, hk₂, heq⟩
  exact (extendAt_inj hk₁ hk₂ heq).1

lemma extendsN_stripLast_iterate : ∀ (s : ℕ) (U' : PlaneForest),
    s ≤ U'.size → ExtendsN s (stripLast^[s] U') U'
  | 0, U', _ => ExtendsN.zero U'
  | s + 1, U', hs => by
    have hne : U' ≠ [] := by
      intro h; subst h; simp at hs
    have hsz : (stripLast U').size + 1 = U'.size := stripLast_size hne
    have hih := extendsN_stripLast_iterate s (stripLast U') (by omega)
    rw [Function.iterate_succ_apply]
    exact ExtendsN.succ hih (extendsStep_stripLast hne)

lemma extendsN_eq_stripLast_iterate : ∀ {s : ℕ} {U U' : PlaneForest},
    ExtendsN s U U' → U = stripLast^[s] U'
  | 0, _, _, ExtendsN.zero _ => rfl
  | s + 1, U, U', ExtendsN.succ hprev hstep => by
    rcases hstep with ⟨k, _, rfl⟩
    rw [Function.iterate_succ_apply, stripLast_extendAt]
    exact extendsN_eq_stripLast_iterate hprev

def extendsList : ℕ → PlaneForest → List PlaneForest
  | 0, U => [U]
  | s + 1, U =>
    (extendsList s U).flatMap fun U'' =>
      (List.range (U''.length + 1)).map fun k => extendAt U'' k

lemma mem_extendsList : ∀ (s : ℕ) (U U' : PlaneForest),
    U' ∈ extendsList s U ↔ ExtendsN s U U'
  | 0, U, U' => by
    simp only [extendsList, List.mem_singleton]
    constructor
    · intro h; subst h; exact ExtendsN.zero _
    · intro h; cases h; rfl
  | s + 1, U, U' => by
    simp only [extendsList, List.mem_flatMap, List.mem_map, List.mem_range, mem_extendsList s]
    constructor
    · rintro ⟨U'', hU'', k, hk, rfl⟩
      exact ExtendsN.succ hU'' ⟨k, by omega, rfl⟩
    · intro h
      cases h with
      | succ hU'' hstep =>
        rcases hstep with ⟨k, hk, rfl⟩
        exact ⟨_, hU'', k, by omega, rfl⟩

lemma nodup_extendsList : ∀ (s : ℕ) (U : PlaneForest), (extendsList s U).Nodup
  | 0, U => List.nodup_singleton U
  | s + 1, U => by
    rw [extendsList, List.nodup_flatMap]
    refine ⟨?_, (nodup_extendsList s U).imp ?_⟩
    · intro U'' _
      refine List.nodup_range.map_on ?_
      intro k₁ hk₁ k₂ hk₂ heq
      rw [List.mem_range] at hk₁ hk₂
      exact (extendAt_inj (by omega) (by omega) heq).2
    · intro U₁ U₂ hne U' h1 h2
      rcases List.mem_map.mp h1 with ⟨k₁, hk₁, rfl⟩
      rcases List.mem_map.mp h2 with ⟨k₂, hk₂, heq⟩
      rw [List.mem_range] at hk₁ hk₂
      exact hne (extendAt_inj (by omega) (by omega) heq.symm).1

def extPathCount : ℕ → ℕ → ℕ → ℕ
  | 0, j, l => if j = l then 1 else 0
  | s + 1, j, l =>
    if l = 0 then 0
    else ∑ m ∈ Finset.range (j + s + 1), if l ≤ m + 1 then extPathCount s j m else 0

lemma extPathCount_eq_zero_of_gt : ∀ (s j l : ℕ), j + s < l → extPathCount s j l = 0
  | 0, j, l, h => by simp [extPathCount, show j ≠ l by omega]
  | s + 1, j, l, h => by
    unfold extPathCount
    split_ifs with hl
    · rfl
    · apply Finset.sum_eq_zero; intro m hm
      rw [Finset.mem_range] at hm
      split_ifs with hlm
      · omega
      · rfl

lemma count_length_extendsList : ∀ (s : ℕ) (U : PlaneForest) (l : ℕ),
    ((extendsList s U).filter (fun U' => U'.length == l)).length = extPathCount s U.length l
  | 0, U, l => by
    simp only [extendsList, extPathCount, List.filter_cons, List.filter_nil]
    by_cases h : U.length = l <;> simp [h]
  | s + 1, U, l => by
    rw [extendsList, List.filter_flatMap, List.length_flatMap]
    have hinner : ∀ U'' : PlaneForest,
        (((List.range (U''.length + 1)).map fun k => extendAt U'' k).filter (fun U' => U'.length == l)).length =
          if l ≠ 0 ∧ l ≤ U''.length + 1 then 1 else 0 := by
      intro U''
      rw [List.filter_map, List.length_map]
      by_cases hl : l ≠ 0 ∧ l ≤ U''.length + 1
      · split_ifs
        have hsub : (List.range (U''.length + 1)).filter (fun k => (extendAt U'' k).length == l) =
            [U''.length + 1 - l] := by
          have hmem : ∀ k, k ∈ (List.range (U''.length + 1)).filter (fun k => (extendAt U'' k).length == l) ↔
              k = U''.length + 1 - l := by
            intro k
            simp only [List.mem_filter, List.mem_range, beq_iff_eq]
            constructor
            · rintro ⟨hk, hlen⟩
              rw [extendAt_length U'' (by omega)] at hlen; omega
            · rintro rfl
              refine ⟨by omega, ?_⟩
              rw [extendAt_length U'' (by omega)]; omega
          have hnd : ((List.range (U''.length + 1)).filter (fun k => (extendAt U'' k).length == l)).Nodup :=
            List.nodup_range.filter _
          cases hL : (List.range (U''.length + 1)).filter (fun k => (extendAt U'' k).length == l) with
          | nil =>
            have := (hmem (U''.length + 1 - l)).mpr rfl
            rw [hL] at this; cases this
          | cons a as =>
            have ha : a = U''.length + 1 - l := (hmem a).mp (by rw [hL]; simp)
            subst ha
            cases as with
            | nil => rfl
            | cons b bs =>
              have hb : b = U''.length + 1 - l := (hmem b).mp (by rw [hL]; simp)
              subst hb; rw [hL] at hnd; simp at hnd
        change ((List.range (U''.length + 1)).filter (fun k => (extendAt U'' k).length == l)).length = 1
        rw [hsub]; rfl
      · split_ifs
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_apply, beq_iff_eq]
        rw [extendAt_length U'' (by omega)]; omega
    simp_rw [hinner]
    unfold extPathCount
    by_cases hl0 : l = 0
    · simp only [hl0, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      have : ∀ x ∈ extendsList s U, (0 : ℕ) = 0 := fun _ _ => rfl
      simp
    · simp only [hl0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hpart : ∀ (L : List PlaneForest), (∀ U'' ∈ L, U''.length ≤ U.length + s) →
          (L.map (fun U'' => if l ≤ U''.length + 1 then 1 else 0)).sum =
            ∑ m ∈ Finset.range (U.length + s + 1),
              if l ≤ m + 1 then (L.filter (fun U'' => U''.length == m)).length else 0 := by
        intro L hL
        induction L with
        | nil => simp
        | cons a as ih =>
          have ha : a.length ≤ U.length + s := hL a (by simp)
          have has : ∀ U'' ∈ as, U''.length ≤ U.length + s := fun x hx => hL x (by simp [hx])
          simp only [List.map_cons, List.sum_cons, ih has]
          have hstep : ∑ m ∈ Finset.range (U.length + s + 1),
              (if l ≤ m + 1 then ((a :: as).filter (fun U'' => U''.length == m)).length else 0) =
              (if l ≤ a.length + 1 then 1 else 0) +
                ∑ m ∈ Finset.range (U.length + s + 1),
                  if l ≤ m + 1 then (as.filter (fun U'' => U''.length == m)).length else 0 := by
            have hterm : ∀ m ∈ Finset.range (U.length + s + 1),
                (if l ≤ m + 1 then ((a :: as).filter (fun U'' => U''.length == m)).length else 0) =
                (if m = a.length then (if l ≤ a.length + 1 then 1 else 0) else 0) +
                  (if l ≤ m + 1 then (as.filter (fun U'' => U''.length == m)).length else 0) := by
              intro m _
              by_cases hm : m = a.length
              · subst hm; simp only [↓reduceIte, List.filter_cons, beq_self_eq_true, List.length_cons]
                split_ifs <;> omega
              · have hne : (a.length == m) = false := beq_false_of_ne (Ne.symm hm)
                simp only [hm, ↓reduceIte, List.filter_cons, hne, Bool.false_eq_true, zero_add]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_ite_eq' (Finset.range (U.length + s + 1)) a.length]
            simp [Finset.mem_range, show a.length < U.length + s + 1 by omega]
          exact hstep.symm
      rw [hpart (extendsList s U) (fun U'' hU'' => extendsN_length_le ((mem_extendsList s U U'').mp hU''))]
      apply Finset.sum_congr rfl; intro m _
      split_ifs
      · exact count_length_extendsList s U m
      · rfl


def extPoly (s j : ℕ) (v : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (j + s + 1), (extPathCount s j l : ℝ) * v ^ l

lemma extPoly_zero (j : ℕ) (v : ℝ) : extPoly 0 j v = v ^ j := by
  unfold extPoly extPathCount
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma extPoly_nonneg (s j : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ extPoly s j v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)

lemma extPoly_mono (s j : ℕ) {v₁ v₂ : ℝ} (hv1 : 0 ≤ v₁) (h12 : v₁ ≤ v₂) :
    extPoly s j v₁ ≤ extPoly s j v₂ :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv1 h12 _) (Nat.cast_nonneg _)

lemma extPoly_succ (s j : ℕ) (v : ℝ) :
    extPoly (s + 1) j v =
      ∑ m ∈ Finset.range (j + s + 1),
        (extPathCount s j m : ℝ) * (∑ c ∈ Finset.range (m + 1), v ^ (c + 1)) := by
  unfold extPoly
  have hrew : ∀ l ∈ Finset.range (j + (s + 1) + 1),
      (extPathCount (s + 1) j l : ℝ) * v ^ l =
        ∑ m ∈ Finset.range (j + s + 1),
          if l ≠ 0 ∧ l ≤ m + 1 then (extPathCount s j m : ℝ) * v ^ l else 0 := by
    intro l _
    rw [extPathCount]
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte, Nat.cast_zero, zero_mul, ne_eq, not_true_eq_false, false_and]
      exact (Finset.sum_const_zero).symm
    · simp only [hl, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  rw [Finset.mem_range] at hm
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun c _ => c + 1) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_range] at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

lemma extPoly_mul_sub_one (s j : ℕ) (v : ℝ) :
    (v - 1) * extPoly (s + 1) j v = v ^ 2 * extPoly s j v - v * extPoly s j 1 := by
  rw [extPoly_succ, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (j + s + 1),
      (v - 1) * ((extPathCount s j m : ℝ) * ∑ c ∈ Finset.range (m + 1), v ^ (c + 1)) =
      v ^ 2 * ((extPathCount s j m : ℝ) * v ^ m) - v * ((extPathCount s j m : ℝ) * 1 ^ m) := by
    intro m _
    have hgeom : (∑ c ∈ Finset.range (m + 1), v ^ (c + 1)) * (v - 1) = v ^ (m + 2) - v := by
      have h1 : ∑ c ∈ Finset.range (m + 1), v ^ (c + 1) = v * ∑ c ∈ Finset.range (m + 1), v ^ c := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; rw [pow_succ']
      rw [h1, mul_assoc, geom_sum_mul v (m + 1)]
      rw [mul_sub, ← pow_succ', mul_one]
    have h2 : (v - 1) * ∑ c ∈ Finset.range (m + 1), v ^ (c + 1) = v ^ 2 * v ^ m - v := by
      rw [mul_comm, hgeom, pow_add]; ring
    calc
      (v - 1) * ((extPathCount s j m : ℝ) * ∑ c ∈ Finset.range (m + 1), v ^ (c + 1))
        = (extPathCount s j m : ℝ) * ((v - 1) * ∑ c ∈ Finset.range (m + 1), v ^ (c + 1)) := by ring
      _ = (extPathCount s j m : ℝ) * (v ^ 2 * v ^ m - v) := by rw [h2]
      _ = v ^ 2 * ((extPathCount s j m : ℝ) * v ^ m) - v * ((extPathCount s j m : ℝ) * 1 ^ m) := by simp; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

noncomputable def K_kern (q : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  let r := (1 - q)⁻¹
  (1 - q * v)⁻¹ * (v ^ j + (r - 1) * v * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m))

lemma K_kern_nonneg {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hv0 : 0 ≤ v) (hqv : q * v < 1) (j : ℕ) :
    0 ≤ K_kern q j v := by
  unfold K_kern
  have hr1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hr0 : 0 ≤ (1 - q)⁻¹ := by linarith
  have hB : 0 ≤ (1 - q * v)⁻¹ := inv_nonneg.mpr (by linarith)
  refine mul_nonneg hB (add_nonneg (pow_nonneg hv0 _) (mul_nonneg (mul_nonneg (by linarith) hv0) ?_))
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hv0 _) (pow_nonneg hr0 _)

lemma geom_sum2_mul_sub (v r : ℝ) (j : ℕ) :
    (v - r) * (∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m)) = v ^ j - r ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsub : ∑ m ∈ Finset.range j, v ^ m * r ^ (j + 1 - 1 - m) =
        r * ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mem_range] at hm
      have hexp : j + 1 - 1 - m = (j - 1 - m) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsub, ← mul_assoc, mul_comm (v - r) r, mul_assoc, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [pow_succ, pow_succ]; ring

lemma K_kern_eq_at_r {q : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1 / 2) (j : ℕ) :
    let r := (1 - q)⁻¹
    K_kern q j r = (1 - q * r)⁻¹ * r ^ j * (1 + (j : ℝ) * (r - 1)) := by
  intro r
  unfold K_kern
  dsimp only
  have hsum : ∑ m ∈ Finset.range j, r ^ m * r ^ (j - 1 - m) = (j : ℝ) * r ^ (j - 1) := by
    have hpt : ∀ m ∈ Finset.range j, r ^ m * r ^ (j - 1 - m) = r ^ (j - 1) := by
      intro m hm; rw [Finset.mem_range] at hm; rw [← pow_add, show m + (j - 1 - m) = j - 1 by omega]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, pow_succ]; ring

lemma K_kern_eq_of_ne_r {q v : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1 / 2) (_hqv : q * v < 1)
    (hne : v ≠ (1 - q)⁻¹) (j : ℕ) :
    let r := (1 - q)⁻¹
    K_kern q j v = (1 - q * v)⁻¹ * (v ^ j + (r - 1) * v * (v ^ j - r ^ j) / (v - r)) := by
  intro r
  unfold K_kern
  dsimp only
  congr 1; congr 1
  have hvr : v - r ≠ 0 := sub_ne_zero.mpr hne
  have h1 : (v ^ j - r ^ j) / (v - r) = ∑ m ∈ Finset.range j, v ^ m * r ^ (j - 1 - m) := by
    rw [← geom_sum2_mul_sub v r j, mul_div_cancel_left₀ _ hvr]
  rw [mul_div_assoc, h1]

lemma K_kern_at_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (j : ℕ) :
    K_kern q j 1 = ((1 - q)⁻¹) ^ (j + 1) := by
  have hne : (1 : ℝ) ≠ (1 - q)⁻¹ := by
    intro h
    have h1 : 1 - q = 1 := by
      have := congrArg (fun x => (1 - q) * x) h
      rw [mul_one, mul_inv_cancel₀ (by linarith)] at this
      exact this
    linarith
  rw [K_kern_eq_of_ne_r hq0 hq1 (by linarith) hne j]
  set r := (1 - q)⁻¹
  have hr : (1 - q) * r = 1 := mul_inv_cancel₀ (by linarith)
  have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hne
  have h1 : (r - 1) * 1 * (1 ^ j - r ^ j) / (1 - r) = r ^ j - 1 := by
    rw [one_pow, mul_one]
    have hnum : (r - 1) * (1 - r ^ j) = (1 - r) * (r ^ j - 1) := by ring
    rw [hnum, mul_div_cancel_left₀ _ h1mr]
  rw [h1, one_pow, add_sub_cancel, mul_one, pow_succ']

noncomputable def extWeight (q : ℝ) (j l : ℕ) : ENNReal :=
  ∑' s : ℕ, ENNReal.ofReal (q * (1 - q)) ^ s * (extPathCount s j l : ENNReal)

noncomputable def evalS (a : ℕ → ENNReal) (v : ℝ) : ENNReal :=
  ∑' j : ℕ, a j * ENNReal.ofReal v ^ j

noncomputable def R_coeff (q : ℝ) (a : ℕ → ENNReal) (l : ℕ) : ENNReal :=
  ∑' j : ℕ, a j * extWeight q j l

noncomputable def convENN (a b : ℕ → ENNReal) (k : ℕ) : ENNReal :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

lemma evalS_convENN (a b : ℕ → ENNReal) (v : ℝ) :
    evalS (convENN a b) v = evalS a v * evalS b v := by
  unfold evalS convENN
  have hprod : (∑' i : ℕ, a i * ENNReal.ofReal v ^ i) * (∑' j : ℕ, b j * ENNReal.ofReal v ^ j) =
      ∑' p : ℕ × ℕ, a p.1 * b p.2 * ENNReal.ofReal v ^ (p.1 + p.2) := by
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    apply tsum_congr; intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro j
    rw [pow_add]; ring
  rw [hprod]
  let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨k, i⟩ => (i.val, k - i.val)
      invFun := fun ⟨i, j⟩ => ⟨i + j, ⟨i, by omega⟩⟩
      left_inv := fun ⟨k, i⟩ => by
        refine Sigma.ext (by dsimp only; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
      right_inv := fun ⟨i, j⟩ => by ext <;> simp }
  rw [← Equiv.tsum_eq e, tsum_sigma']
  apply tsum_congr; intro k
  rw [tsum_fintype]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun i => a i * b (k - i) * ENNReal.ofReal v ^ (i + (k - i))) (k + 1),
      Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.mem_range] at hi
  rw [show i + (k - i) = k by omega]

theorem evalS_extWeight_eq_K_kern {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (j : ℕ) :
    evalS (extWeight q j) v = ENNReal.ofReal (K_kern q j v) := by
  set t : ℝ := q * (1 - q)
  set r : ℝ := (1 - q)⁻¹
  have ht0 : 0 < t := mul_pos hq0 (by linarith)
  have hr1 : 1 < r := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have h1mq_pos : 0 < 1 - q := by linarith
  have htr : t * r = q := by
    dsimp only [t, r]; rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
  have htr2 : t * r ^ 2 = r - 1 := by
    have h1 : t * r ^ 2 = q * r := by rw [sq, ← mul_assoc, htr]
    rw [h1]
    have h2 : (1 - q) * (q * r) = q := by
      rw [mul_comm (1 - q), mul_assoc, mul_comm r, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
    have h3 : (1 - q) * (r - 1) = q := by
      rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]; ring
    exact mul_left_cancel₀ (ne_of_gt h1mq_pos) (h2.trans h3.symm)
  let S : ℕ → ℝ → ℝ := fun N x => ∑ s ∈ Finset.range (N + 1), t ^ s * extPoly s j x
  have hS_rec : ∀ (N : ℕ) (x : ℝ),
      (x - 1) * (S (N + 1) x - x ^ j) = t * x ^ 2 * S N x - t * x * S N 1 := by
    intro N x
    have hsplit : S (N + 1) x - x ^ j = ∑ s ∈ Finset.range (N + 1), t ^ (s + 1) * extPoly (s + 1) j x := by
      dsimp only [S]
      rw [Finset.sum_range_succ', pow_zero, one_mul, extPoly_zero]; ring
    rw [hsplit, Finset.mul_sum]
    have hpt : ∀ s ∈ Finset.range (N + 1),
        (x - 1) * (t ^ (s + 1) * extPoly (s + 1) j x) =
        t * x ^ 2 * (t ^ s * extPoly s j x) - t * x * (t ^ s * extPoly s j 1) := by
      intro s _
      calc
        (x - 1) * (t ^ (s + 1) * extPoly (s + 1) j x)
          = t ^ (s + 1) * ((x - 1) * extPoly (s + 1) j x) := by ring
        _ = t ^ (s + 1) * (x ^ 2 * extPoly s j x - x * extPoly s j 1) := by rw [extPoly_mul_sub_one]
        _ = t * x ^ 2 * (t ^ s * extPoly s j x) - t * x * (t ^ s * extPoly s j 1) := by rw [pow_succ']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_bdd_gt_r : ∀ (x : ℝ), r < x → q * x < 1 →
      ∃ C : ℝ, ∀ N : ℕ, S N x ≤ C := by
    intro x hrx hqx
    have hfac : x - 1 - t * x ^ 2 = (1 - q) * (x - r) * (1 - q * x) := by
      have h1 : (1 - q) * (x - r) = (1 - q) * x - 1 := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mq_pos)]
      rw [h1]; dsimp only [t]; ring
    have hfac_pos : 0 < x - 1 - t * x ^ 2 := by
      rw [hfac]; exact mul_pos (mul_pos h1mq_pos (by linarith)) (by linarith)
    refine ⟨max (x ^ j) ((x - 1) * x ^ j / (x - 1 - t * x ^ 2)), fun N => ?_⟩
    cases N with
    | zero =>
      have h0 : S 0 x = x ^ j := by dsimp only [S]; simp [extPoly_zero]
      rw [h0]; exact le_max_left _ _
    | succ N =>
      have hrec := hS_rec N x
      have hmono : S N x ≤ S (N + 1) x := by
        have hstep : S (N + 1) x = S N x + t ^ (N + 1) * extPoly (N + 1) j x := by
          dsimp only [S]; exact Finset.sum_range_succ _ (N + 1)
        have : 0 ≤ t ^ (N + 1) * extPoly (N + 1) j x :=
          mul_nonneg (pow_nonneg (le_of_lt ht0) _) (extPoly_nonneg _ _ (by linarith))
        linarith
      have hS1_nn : 0 ≤ S N 1 :=
        Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg (le_of_lt ht0) _) (extPoly_nonneg _ _ zero_le_one)
      have htx_nn : 0 ≤ t * x := mul_nonneg (le_of_lt ht0) (by linarith)
      have htx2_nn : 0 ≤ t * x ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg x)
      have hineq : (x - 1 - t * x ^ 2) * S (N + 1) x ≤ (x - 1) * x ^ j := by
        have h1 : t * x ^ 2 * S N x ≤ t * x ^ 2 * S (N + 1) x := mul_le_mul_of_nonneg_left hmono htx2_nn
        have h2 : 0 ≤ t * x * S N 1 := mul_nonneg htx_nn hS1_nn
        linarith
      exact le_trans ((le_div_iff₀ hfac_pos).mpr (by linarith)) (le_max_right _ _)
  have hsum : ∀ x : ℝ, 0 ≤ x → q * x < 1 → Summable (fun s : ℕ => t ^ s * extPoly s j x) := by
    intro x hx0 hqx
    have hrq : r < q⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hq0]
      have : q * r < 1 := by
        have h1 : (1 - q) * (q * r) = q := by
          rw [mul_comm (1 - q), mul_assoc, mul_comm r, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
        have h2 : (1 - q) * 1 = 1 - q := mul_one _
        nlinarith
      linarith
    set x' : ℝ := max x ((r + q⁻¹) / 2)
    have hrx' : r < x' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hqx' : q * x' < 1 := by
      have hmid : q * ((r + q⁻¹) / 2) < 1 := by
        have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
        have h2 : q * r < q * q⁻¹ := mul_lt_mul_of_pos_left hrq hq0
        linarith
      dsimp only [x']
      rcases max_cases x ((r + q⁻¹) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
    rcases hS_bdd_gt_r x' hrx' hqx' with ⟨C, hC⟩
    refine summable_of_sum_range_le (fun s => mul_nonneg (pow_nonneg (le_of_lt ht0) _) (extPoly_nonneg s j hx0))
      (c := max C 0) (fun n => ?_)
    cases n with
    | zero => simp
    | succ n =>
      calc
        ∑ s ∈ Finset.range (n + 1), t ^ s * extPoly s j x
          ≤ S n x' := Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (extPoly_mono s j hx0 (le_max_left _ _)) (pow_nonneg (le_of_lt ht0) _)
        _ ≤ C := hC n
        _ ≤ max C 0 := le_max_left _ _
  let G : ℝ → ℝ := fun x => ∑' s : ℕ, t ^ s * extPoly s j x
  have hG_tendsto : ∀ x : ℝ, 0 ≤ x → q * x < 1 →
      Filter.Tendsto (fun N => S N x) Filter.atTop (nhds (G x)) := by
    intro x hx0 hqx
    have hhas := (hsum x hx0 hqx).hasSum
    have ht1 : Filter.Tendsto (fun N => ∑ s ∈ Finset.range N, t ^ s * extPoly s j x) Filter.atTop (nhds (G x)) :=
      hhas.tendsto_sum_nat
    exact ht1.comp (Filter.tendsto_add_atTop_nat 1)
  have hG_eq_all : ∀ x : ℝ, 0 ≤ x → q * x < 1 →
      (x - 1 - t * x ^ 2) * G x = (x - 1) * x ^ j - t * x * G 1 := by
    intro x hx0 hqx
    have hT1 := hG_tendsto x hx0 hqx
    have hT1_succ : Filter.Tendsto (fun N => S (N + 1) x) Filter.atTop (nhds (G x)) :=
      hT1.comp (Filter.tendsto_add_atTop_nat 1)
    have hT_one := hG_tendsto 1 zero_le_one (by linarith)
    have hLHS : Filter.Tendsto (fun N => (x - 1) * (S (N + 1) x - x ^ j)) Filter.atTop
        (nhds ((x - 1) * (G x - x ^ j))) :=
      (hT1_succ.sub tendsto_const_nhds).const_mul (x - 1)
    have hRHS : Filter.Tendsto (fun N => t * x ^ 2 * S N x - t * x * S N 1) Filter.atTop
        (nhds (t * x ^ 2 * G x - t * x * G 1)) :=
      (hT1.const_mul (t * x ^ 2)).sub (hT_one.const_mul (t * x))
    have heq := tendsto_nhds_unique hLHS (by simpa only [← hS_rec] using hRHS)
    linarith
  have hG1 : G 1 = r ^ (j + 1) := by
    have hqr : q * r < 1 := by
      have : (1 - q) * (q * r) = q := by
        rw [mul_comm (1 - q), mul_assoc, mul_comm r, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
      nlinarith
    have heq := hG_eq_all r (by linarith) hqr
    rw [htr2, sub_self, zero_mul, htr] at heq
    have h1 : q * G 1 = (r - 1) * r ^ j := by linarith
    have h2 : (r - 1) = q * r := by rw [← htr2, sq, ← mul_assoc, htr]
    rw [h2, mul_assoc, ← pow_succ'] at h1
    exact mul_left_cancel₀ (ne_of_gt hq0) h1
  have hG_ne_r : ∀ x : ℝ, 0 ≤ x → q * x < 1 → x ≠ r → G x = K_kern q j x := by
    intro x hx0 hqx hne
    have heq := hG_eq_all x hx0 hqx
    rw [hG1] at heq
    rw [K_kern_eq_of_ne_r hq0 hq1 hqx hne j]
    have hfac : x - 1 - t * x ^ 2 = (1 - q) * (x - r) * (1 - q * x) := by
      have h1 : (1 - q) * (x - r) = (1 - q) * x - 1 := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mq_pos)]
      rw [h1]; dsimp only [t]; ring
    have hvr : x - r ≠ 0 := sub_ne_zero.mpr hne
    have h1mqx : 1 - q * x ≠ 0 := by linarith
    have hden_ne : (1 - q) * (x - r) * (1 - q * x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt h1mq_pos) hvr) h1mqx
    have hnum_eq : (x - 1) * x ^ j - t * x * r ^ (j + 1) =
        (1 - q) * (x - r) * (x ^ j + (r - 1) * x * (x ^ j - r ^ j) / (x - r)) := by
      have htr_j : t * x * r ^ (j + 1) = q * x * r ^ j := by
        rw [pow_succ']; calc
          t * x * (r * r ^ j) = (t * r) * x * r ^ j := by ring
          _ = q * x * r ^ j := by rw [htr]
      have h1qr1 : (1 - q) * (r - 1) = q := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]; ring
      have h1qxr : (1 - q) * (x - r) = (1 - q) * x - 1 := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mq_pos)]
      rw [htr_j, mul_add]
      have hterm2 : (1 - q) * (x - r) * ((r - 1) * x * (x ^ j - r ^ j) / (x - r)) =
          q * x * (x ^ j - r ^ j) := by
        calc
          (1 - q) * (x - r) * ((r - 1) * x * (x ^ j - r ^ j) / (x - r))
            = (1 - q) * (r - 1) * x * (x ^ j - r ^ j) * ((x - r) / (x - r)) := by ring
          _ = q * x * (x ^ j - r ^ j) * 1 := by rw [h1qr1, div_self hvr]
          _ = q * x * (x ^ j - r ^ j) := by ring
      rw [hterm2, h1qxr]; ring
    rw [hfac, hnum_eq] at heq
    have hgoal : (1 - q) * (x - r) * (1 - q * x) * G x =
        (1 - q) * (x - r) * (1 - q * x) *
          ((1 - q * x)⁻¹ * (x ^ j + (r - 1) * x * (x ^ j - r ^ j) / (x - r))) := by
      rw [heq]
      calc
        (1 - q) * (x - r) * (x ^ j + (r - 1) * x * (x ^ j - r ^ j) / (x - r))
          = (1 - q) * (x - r) * ((1 - q * x) * (1 - q * x)⁻¹) *
              (x ^ j + (r - 1) * x * (x ^ j - r ^ j) / (x - r)) := by rw [mul_inv_cancel₀ h1mqx, mul_one]
        _ = (1 - q) * (x - r) * (1 - q * x) *
              ((1 - q * x)⁻¹ * (x ^ j + (r - 1) * x * (x ^ j - r ^ j) / (x - r))) := by ring
    exact mul_left_cancel₀ hden_ne hgoal
  have hG_eq : G v = K_kern q j v := by
    by_cases hvr : v = r
    · subst hvr
      have hqr : q * r < 1 := by
        have : (1 - q) * (q * r) = q := by
          rw [mul_comm (1 - q), mul_assoc, mul_comm r, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
        nlinarith
      have hrq : r < q⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hq0]; linarith
      set x₀ : ℝ := (r + q⁻¹) / 2
      have hrx0 : r < x₀ := by dsimp only [x₀]; linarith
      have hqx0 : q * x₀ < 1 := by
        have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
        have h2 : q * r < q * q⁻¹ := mul_lt_mul_of_pos_left hrq hq0
        dsimp only [x₀]; linarith
      let δ : ℕ → ℝ := fun n => (x₀ - r) / ((n : ℝ) + 2)
      have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
      have hδ_le : ∀ n, δ n ≤ x₀ - r := fun n => by
        dsimp only [δ]
        exact div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa [δ, div_eq_mul_inv] using h1.const_mul (x₀ - r)
      have hx_tend : Filter.Tendsto (fun n => r + δ n) Filter.atTop (nhds r) := by
        simpa using tendsto_const_nhds.add hδ_tend
      have hG_seq : Filter.Tendsto (fun n => G (r + δ n)) Filter.atTop (nhds (G r)) := by
        have hle_diff : ∀ n : ℕ, 0 ≤ G (r + δ n) - G r ∧ G (r + δ n) - G r ≤ (δ n / (x₀ - r)) * G x₀ := by
          intro n
          have hsum_r := hsum r (by linarith) hqr
          have hsum_d := hsum (r + δ n) (by linarith [hδ_pos n]) (by
            have : r + δ n ≤ x₀ := by linarith [hδ_le n]
            have : q * (r + δ n) ≤ q * x₀ := mul_le_mul_of_nonneg_left this (le_of_lt hq0)
            linarith)
          have hsum_x0 := hsum x₀ (by linarith) hqx0
          have hpt_le : ∀ s : ℕ, 0 ≤ t ^ s * extPoly s j (r + δ n) - t ^ s * extPoly s j r ∧
              t ^ s * extPoly s j (r + δ n) - t ^ s * extPoly s j r ≤
                (δ n / (x₀ - r)) * (t ^ s * extPoly s j x₀) := by
            intro s
            have h1 : extPoly s j r ≤ extPoly s j (r + δ n) :=
              extPoly_mono s j (by linarith) (by linarith [hδ_pos n])
            constructor
            · have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt ht0) s); linarith
            · have hpoly : extPoly s j (r + δ n) - extPoly s j r ≤ (δ n / (x₀ - r)) * extPoly s j x₀ := by
                unfold extPoly
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                apply Finset.sum_le_sum; intro l _
                have hpow : (r + δ n) ^ l - r ^ l ≤ (δ n / (x₀ - r)) * x₀ ^ l := by
                  have hsub1 := geom_sum2_mul_sub (r + δ n) r l
                  have hsub2 := geom_sum2_mul_sub x₀ r l
                  have hsum_le : (∑ m ∈ Finset.range l, (r + δ n) ^ m * r ^ (l - 1 - m)) ≤
                      ∑ m ∈ Finset.range l, x₀ ^ m * r ^ (l - 1 - m) := by
                    apply Finset.sum_le_sum; intro m _
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (by linarith [hδ_pos n]) (by linarith [hδ_le n]) m)
                      (pow_nonneg (by linarith) _)
                  have hmul : (r + δ n) ^ l - r ^ l ≤ δ n * ∑ m ∈ Finset.range l, x₀ ^ m * r ^ (l - 1 - m) := by
                    rw [← hsub1, add_sub_cancel_left]
                    exact mul_le_mul_of_nonneg_left hsum_le (le_of_lt (hδ_pos n))
                  have hx0_sub : ∑ m ∈ Finset.range l, x₀ ^ m * r ^ (l - 1 - m) = (x₀ ^ l - r ^ l) / (x₀ - r) := by
                    rw [← hsub2, mul_div_cancel_left₀ _ (by linarith)]
                  rw [hx0_sub] at hmul
                  have hr_nn : 0 ≤ r ^ l := pow_nonneg (by linarith) l
                  have hle2 : (x₀ ^ l - r ^ l) / (x₀ - r) ≤ x₀ ^ l / (x₀ - r) :=
                    div_le_div_of_nonneg_right (by linarith) (by linarith)
                  have hmul2 := mul_le_mul_of_nonneg_left hle2 (le_of_lt (hδ_pos n))
                  have halg : δ n * (x₀ ^ l / (x₀ - r)) = (δ n / (x₀ - r)) * x₀ ^ l := by ring
                  linarith
                calc
                  (extPathCount s j l : ℝ) * (r + δ n) ^ l - (extPathCount s j l : ℝ) * r ^ l
                    = (extPathCount s j l : ℝ) * ((r + δ n) ^ l - r ^ l) := by ring
                  _ ≤ (extPathCount s j l : ℝ) * ((δ n / (x₀ - r)) * x₀ ^ l) :=
                      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
                  _ = (δ n / (x₀ - r)) * ((extPathCount s j l : ℝ) * x₀ ^ l) := by ring
              calc
                t ^ s * extPoly s j (r + δ n) - t ^ s * extPoly s j r
                  = t ^ s * (extPoly s j (r + δ n) - extPoly s j r) := by ring
                _ ≤ t ^ s * ((δ n / (x₀ - r)) * extPoly s j x₀) :=
                    mul_le_mul_of_nonneg_left hpoly (pow_nonneg (le_of_lt ht0) s)
                _ = (δ n / (x₀ - r)) * (t ^ s * extPoly s j x₀) := by ring
          have hsub_tsum : G (r + δ n) - G r = ∑' s : ℕ, (t ^ s * extPoly s j (r + δ n) - t ^ s * extPoly s j r) :=
            (hsum_d.tsum_sub hsum_r).symm
          rw [hsub_tsum]
          constructor
          · exact tsum_nonneg fun s => (hpt_le s).1
          · rw [← tsum_mul_left]
            exact (hsum_d.sub hsum_r).tsum_le_tsum (fun s => (hpt_le s).2) (hsum_x0.mul_left _)
        have hzero : Filter.Tendsto (fun n => G (r + δ n) - G r) Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun n => (hle_diff n).1) (fun n => (hle_diff n).2)
          simpa using (hδ_tend.div_const (x₀ - r)).mul_const (G x₀)
        simpa using hzero.add_const (G r)
      have hK_seq : Filter.Tendsto (fun n => K_kern q j (r + δ n)) Filter.atTop (nhds (K_kern q j r)) := by
        unfold K_kern
        dsimp only
        refine Filter.Tendsto.mul ?_ ?_
        · exact ((tendsto_const_nhds.sub (hx_tend.const_mul q)).inv₀ (by linarith))
        · refine (hx_tend.pow j).add ((hx_tend.const_mul (r - 1)).mul ?_)
          have hfin_tend : ∀ (S : Finset ℕ), Filter.Tendsto (fun n => ∑ m ∈ S, (r + δ n) ^ m * r ^ (j - 1 - m))
              Filter.atTop (nhds (∑ m ∈ S, r ^ m * r ^ (j - 1 - m))) := by
            intro S
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              simp only [Finset.sum_cons]
              exact ((hx_tend.pow a).mul_const _).add ih
          exact hfin_tend (Finset.range j)
      have hEq_seq : (fun n => G (r + δ n)) = fun n => K_kern q j (r + δ n) := by
        funext n
        exact hG_ne_r (r + δ n) (by linarith [hδ_pos n]) (by
          have : r + δ n ≤ x₀ := by linarith [hδ_le n]
          have : q * (r + δ n) ≤ q * x₀ := mul_le_mul_of_nonneg_left this (le_of_lt hq0)
          linarith) (by linarith [hδ_pos n])
      rw [hEq_seq] at hG_seq
      exact tendsto_nhds_unique hG_seq hK_seq
    · exact hG_ne_r v hv0 hqv hvr
  rw [← hG_eq]
  unfold evalS extWeight
  have h1 : (∑' l : ℕ, (∑' s : ℕ, ENNReal.ofReal t ^ s * (extPathCount s j l : ENNReal)) * ENNReal.ofReal v ^ l) =
      ∑' s : ℕ, ∑' l : ℕ, ENNReal.ofReal t ^ s * (extPathCount s j l : ENNReal) * ENNReal.ofReal v ^ l := by
    simp_rw [← ENNReal.tsum_mul_right]
    exact tsum_comm
  rw [h1]
  have hinner : ∀ s : ℕ,
      (∑' l : ℕ, ENNReal.ofReal t ^ s * (extPathCount s j l : ENNReal) * ENNReal.ofReal v ^ l) =
      ENNReal.ofReal (t ^ s * extPoly s j v) := by
    intro s
    rw [tsum_eq_sum (s := Finset.range (j + s + 1)) (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [extPathCount_eq_zero_of_gt s j l (by omega)]; simp)]
    unfold extPoly
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ =>
      mul_nonneg (pow_nonneg (le_of_lt ht0) s) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0 l)))]
    apply Finset.sum_congr rfl; intro l _
    rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt ht0) s),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow (le_of_lt ht0), ENNReal.ofReal_pow hv0, ENNReal.ofReal_natCast, mul_assoc]
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => mul_nonneg (pow_nonneg (le_of_lt ht0) s) (extPoly_nonneg s j hv0))
      (hsum v hv0 hqv)]

theorem evalS_R_coeff_eq {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (a : ℕ → ENNReal) :
    evalS (R_coeff q a) v = ∑' j : ℕ, a j * ENNReal.ofReal (K_kern q j v) := by
  unfold evalS R_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr; intro j
  rw [show (∑' l : ℕ, a j * extWeight q j l * ENNReal.ofReal v ^ l) =
      a j * evalS (extWeight q j) v by
    unfold evalS; rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro l; ring]
  rw [evalS_extWeight_eq_K_kern hq0 hq1 hv0 hqv j]

theorem evalS_R_coeff_formula {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (a : ℕ → ENNReal) (hfin : evalS a v ≠ ⊤) :
    let r := (1 - q)⁻¹
    let Bv := (1 - q * v)⁻¹
    let c := (r - 1) * v / (v - r)
    (evalS (R_coeff q a) v).toReal =
      Bv * ((1 + c) * (evalS a v).toReal - c * (evalS a r).toReal) := by
  intro r Bv c
  have h1mq_pos : 0 < 1 - q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1mq_pos
  have hr1 : 1 < r := (one_lt_inv₀ h1mq_pos).mpr (by linarith)
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hne : v ≠ r := ne_of_gt hrv
  have hle_r : evalS a r ≤ evalS a v := by
    unfold evalS
    exact tsum_le_tsum fun j => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (le_of_lt hrv)) j) zero_le
  have hfin_r : evalS a r ≠ ⊤ := ne_top_of_le_ne_top hfin hle_r
  have hsum_v : Summable (fun j => (a j).toReal * v ^ j) := by
    have hnn : ∀ j, 0 ≤ (a j).toReal * v ^ j := fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j)
    refine summable_of_sum_range_le hnn (c := (evalS a v).toReal) (fun N => ?_)
    have hle : ∑ j ∈ Finset.range N, a j * ENNReal.ofReal v ^ j ≤ evalS a v := sum_le_tsum _
    have hfin_j : ∀ j, a j * ENNReal.ofReal v ^ j ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top hfin (le_tsum (fun k => a k * ENNReal.ofReal v ^ k) j)
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum (fun j _ => hfin_j j)] at hto
    have hpt : ∀ j ∈ Finset.range N, (a j * ENNReal.ofReal v ^ j).toReal = (a j).toReal * v ^ j := fun j _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hv0]
    rwa [Finset.sum_congr rfl hpt] at hto
  have hsum_r : Summable (fun j => (a j).toReal * r ^ j) :=
    hsum_v.of_nonneg_of_le (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hr_pos) j))
      (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hrv) j) ENNReal.toReal_nonneg)
  have ha_ne_top : ∀ j, a j ≠ ⊤ := by
    intro j htop
    have hle := le_tsum (fun k => a k * ENNReal.ofReal v ^ k) j
    have hv_pos : 0 < v := lt_trans hr_pos hrv
    have hpow_ne : ENNReal.ofReal v ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hv_pos))
    rw [htop, ENNReal.top_mul hpow_ne] at hle
    exact hfin (top_unique hle)
  have heval_v : (evalS a v).toReal = ∑' j : ℕ, (a j).toReal * v ^ j := by
    unfold evalS
    have hpt : ∀ j : ℕ, a j * ENNReal.ofReal v ^ j = ENNReal.ofReal ((a j).toReal * v ^ j) := fun j => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j), ENNReal.ofReal_pow hv0]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j)) hsum_v,
        ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hv0 j))]
  have heval_r : (evalS a r).toReal = ∑' j : ℕ, (a j).toReal * r ^ j := by
    unfold evalS
    have hpt : ∀ j : ℕ, a j * ENNReal.ofReal r ^ j = ENNReal.ofReal ((a j).toReal * r ^ j) := fun j => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j), ENNReal.ofReal_pow (le_of_lt hr_pos)]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hr_pos) j)) hsum_r,
        ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hr_pos) j))]
  rw [evalS_R_coeff_eq hq0 hq1 hv0 hqv a]
  have hK_eq : ∀ j : ℕ, K_kern q j v = Bv * ((1 + c) * v ^ j - c * r ^ j) := fun j => by
    rw [K_kern_eq_of_ne_r hq0 hq1 hqv hne j]
    dsimp only [r, Bv, c]
    ring
  have hsum_R : Summable (fun j => (a j).toReal * K_kern q j v) := by
    have hrew : (fun j => (a j).toReal * K_kern q j v) =
        fun j => (Bv * (1 + c)) * ((a j).toReal * v ^ j) - (Bv * c) * ((a j).toReal * r ^ j) := by
      funext j; rw [hK_eq j]; ring
    rw [hrew]
    exact (hsum_v.mul_left _).sub (hsum_r.mul_left _)
  have hptR : ∀ j : ℕ, a j * ENNReal.ofReal (K_kern q j v) = ENNReal.ofReal ((a j).toReal * K_kern q j v) := fun j => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
  simp_rw [hptR]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 hv0 hqv j)) hsum_R,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (K_kern_nonneg hq0 hq1 hv0 hqv j))]
  have hrew : (fun j => (a j).toReal * K_kern q j v) =
      fun j => (Bv * (1 + c)) * ((a j).toReal * v ^ j) - (Bv * c) * ((a j).toReal * r ^ j) := by
    funext j; rw [hK_eq j]; ring
  rw [hrew, (hsum_v.mul_left _).tsum_sub (hsum_r.mul_left _), tsum_mul_left, tsum_mul_left, heval_v, heval_r]
  ring

lemma evalS_R_coeff_ne_top {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hv0 : 0 ≤ v) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (a : ℕ → ENNReal) (hfin : evalS a v ≠ ⊤) :
    evalS (R_coeff q a) v ≠ ⊤ := by
  set r := (1 - q)⁻¹
  set Bv := (1 - q * v)⁻¹
  set c := (r - 1) * v / (v - r)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hr1 : 1 < r := (one_lt_inv₀ h1mq_pos).mpr (by linarith)
  have hBv_pos : 0 < Bv := inv_pos.mpr (by linarith)
  have hc_pos : 0 < c := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [evalS_R_coeff_eq hq0 hq1 hv0 hqv a]
  have hle : (∑' j : ℕ, a j * ENNReal.ofReal (K_kern q j v)) ≤
      ENNReal.ofReal (Bv * (1 + c)) * evalS a v := by
    unfold evalS; rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum; intro j
    dsimp only
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (Bv * (1 + c))) (a j), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← ENNReal.ofReal_pow hv0, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [K_kern_eq_of_ne_r hq0 hq1 hqv (ne_of_gt hrv) j]
    have hK_eq : (1 - q * v)⁻¹ * (v ^ j + (r - 1) * v * (v ^ j - r ^ j) / (v - r)) =
        Bv * ((1 + c) * v ^ j - c * r ^ j) := by dsimp only [r, Bv, c]; ring
    rw [hK_eq]
    have : 0 ≤ c * r ^ j := mul_nonneg (le_of_lt hc_pos) (pow_nonneg (by linarith) j)
    nlinarith
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle

lemma tsum_extends_eq_extWeight {q : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1 / 2)
    (U : PlaneForest) (l : ℕ) :
    (∑' U' : { U' : PlaneForest // Extends U U' ∧ U'.length = l },
      ENNReal.ofReal (q * (1 - q)) ^ (U'.1.size - U.size)) = extWeight q U.length l := by
  set t : ℝ := q * (1 - q)
  let e : (Σ s : ℕ, { U' : PlaneForest // ExtendsN s U U' ∧ U'.length = l }) ≃
      { U' : PlaneForest // Extends U U' ∧ U'.length = l } :=
    { toFun := fun ⟨s, ⟨U', hs, hl⟩⟩ => ⟨U', ⟨⟨s, hs⟩, hl⟩⟩
      invFun := fun ⟨U', ⟨hE, hl⟩⟩ =>
        ⟨U'.size - U.size, ⟨U', by
          rcases hE with ⟨s, hs⟩
          have hsz := extendsN_size hs
          have hseq : U'.size - U.size = s := by omega
          rwa [hseq], hl⟩⟩
      left_inv := fun ⟨s, ⟨U', hs, hl⟩⟩ => by
        have hsz := extendsN_size hs
        have hseq : U'.size - U.size = s := by omega
        refine Sigma.ext hseq ?_
        subst hseq; exact heq_of_eq (Subtype.ext rfl)
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.tsum_eq e, tsum_sigma']
  unfold extWeight
  apply tsum_congr; intro s
  let L := (extendsList s U).filter (fun U' => U'.length == l)
  have hnd : L.Nodup := (nodup_extendsList s U).filter _
  have hmem : ∀ U', U' ∈ L ↔ ExtendsN s U U' ∧ U'.length = l := fun U' => by
    simp only [L, List.mem_filter, mem_extendsList, beq_iff_eq]
  let eL : Fin L.length ≃ { U' : PlaneForest // ExtendsN s U U' ∧ U'.length = l } :=
    { toFun := fun i => ⟨L[i.val], (hmem _).mp (List.getElem_mem i.isLt)⟩
      invFun := fun ⟨U', h⟩ => ⟨L.idxOf U', List.idxOf_lt_length_iff.mpr ((hmem U').mpr h)⟩
      left_inv := fun i => by ext; exact List.Nodup.idxOf_getElem hnd i.val i.isLt
      right_inv := fun ⟨U', h⟩ => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem U').mpr h))) }
  rw [← Equiv.tsum_eq eL, tsum_fintype]
  have hpt : ∀ i : Fin L.length,
      ENNReal.ofReal t ^ ((e ⟨s, eL i⟩).1.size - U.size) = ENNReal.ofReal t ^ s := fun i => by
    dsimp only [e, eL, Equiv.coe_fn_mk]
    have hsz := extendsN_size ((hmem _).mp (List.getElem_mem i.isLt)).1
    rw [show L[i.val].size - U.size = s by omega]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, count_length_extendsList]


noncomputable def taylorCoeff (a : ℕ → ENNReal) (r : ℝ) (d : ℕ) : ENNReal :=
  ∑' j : ℕ, a j * ENNReal.ofReal ((j.choose d : ℝ) * r ^ (j - d))

lemma taylorCoeff_zero (a : ℕ → ENNReal) {r : ℝ} (hr : 0 ≤ r) :
    taylorCoeff a r 0 = evalS a r := by
  unfold taylorCoeff evalS
  apply tsum_congr; intro j
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, ENNReal.ofReal_pow hr]

lemma taylorCoeff_convENN (a b : ℕ → ENNReal) {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    taylorCoeff (convENN a b) r d =
      ∑ p ∈ Finset.range (d + 1), taylorCoeff a r p * taylorCoeff b r (d - p) := by
  unfold taylorCoeff convENN
  have hLHS : (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) *
        ENNReal.ofReal ((k.choose d : ℝ) * r ^ (k - d))) =
      ∑' p : ℕ × ℕ, a p.1 * b p.2 * ENNReal.ofReal (((p.1 + p.2).choose d : ℝ) * r ^ (p.1 + p.2 - d)) := by
    let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨k, i⟩ => (i.val, k - i.val)
        invFun := fun ⟨i, j⟩ => ⟨i + j, ⟨i, by omega⟩⟩
        left_inv := fun ⟨k, i⟩ => by
          refine Sigma.ext (by dsimp only; omega) ?_
          exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
        right_inv := fun ⟨i, j⟩ => by ext <;> simp }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    rw [tsum_fintype]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun i => a i * b (k - i) * ENNReal.ofReal (((i + (k - i)).choose d : ℝ) * r ^ (i + (k - i) - d))) (k + 1),
        Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    rw [show i + (k - i) = k by omega]
  rw [hLHS]
  have hRHS : (∑ p ∈ Finset.range (d + 1),
        (∑' i : ℕ, a i * ENNReal.ofReal ((i.choose p : ℝ) * r ^ (i - p))) *
        (∑' j : ℕ, b j * ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p))))) =
      ∑' q : ℕ × ℕ, a q.1 * b q.2 *
        ∑ p ∈ Finset.range (d + 1),
          ENNReal.ofReal ((q.1.choose p : ℝ) * r ^ (q.1 - p)) *
          ENNReal.ofReal ((q.2.choose (d - p) : ℝ) * r ^ (q.2 - (d - p))) := by
    have hprod : ∀ p ∈ Finset.range (d + 1),
        (∑' i : ℕ, a i * ENNReal.ofReal ((i.choose p : ℝ) * r ^ (i - p))) *
        (∑' j : ℕ, b j * ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p)))) =
        ∑' q : ℕ × ℕ, a q.1 * b q.2 *
          (ENNReal.ofReal ((q.1.choose p : ℝ) * r ^ (q.1 - p)) *
           ENNReal.ofReal ((q.2.choose (d - p) : ℝ) * r ^ (q.2 - (d - p)))) := fun p _ => by
      rw [tsum_prod', ← ENNReal.tsum_mul_right]
      apply tsum_congr; intro i
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr; intro j; ring
    rw [Finset.sum_congr rfl hprod]
    have hcomm : ∀ (S : Finset ℕ) (F : ℕ → ℕ × ℕ → ENNReal),
        (∑ p ∈ S, ∑' q : ℕ × ℕ, F p q) = ∑' q : ℕ × ℕ, ∑ p ∈ S, F p q := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, ih, ← tsum_add]
        apply tsum_congr; intro q; rw [Finset.sum_cons]
    rw [hcomm]
    apply tsum_congr; intro q; rw [Finset.mul_sum]
  rw [hRHS]
  apply tsum_congr; rintro ⟨i, j⟩
  congr 1
  have hof : ∀ p ∈ Finset.range (d + 1),
      ENNReal.ofReal ((i.choose p : ℝ) * r ^ (i - p)) *
        ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p))) =
      ENNReal.ofReal (((i.choose p : ℝ) * r ^ (i - p)) * ((j.choose (d - p) : ℝ) * r ^ (j - (d - p)))) := fun p _ =>
    (ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))).symm
  rw [Finset.sum_congr rfl hof,
      ← ENNReal.ofReal_sum_of_nonneg (fun p _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
                   (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)))]
  congr 1
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => i.choose p * j.choose q)]
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p hp
  rw [Finset.mem_range] at hp
  by_cases hi : p ≤ i
  · by_cases hj : d - p ≤ j
    · have hexp : i + j - d = (i - p) + (j - (d - p)) := by omega
      rw [hexp, pow_add]; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : j < d - p)]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < p)]; simp

lemma nonneg_power_series_tail_bound {A : ℕ → ℝ} {δ2 x : ℝ} (hδ2 : 0 < δ2)
    (hx0 : 0 < x) (hxle : x ≤ δ2) (hA : ∀ k, 0 ≤ A k)
    (hsumA2 : Summable (fun k => A k * δ2 ^ k)) (d : ℕ) :
    let CA := (∑' k : ℕ, A k * δ2 ^ k) / δ2 ^ (d + 1)
    0 ≤ ∑' m : ℕ, A (m + (d + 1)) * x ^ (m + (d + 1)) ∧
      (∑' m : ℕ, A (m + (d + 1)) * x ^ (m + (d + 1))) ≤ x ^ (d + 1) * CA := by
  intro CA
  have hsumAx : Summable (fun k => A k * x ^ k) :=
    hsumA2.of_nonneg_of_le (fun k => mul_nonneg (hA k) (pow_nonneg (le_of_lt hx0) k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx0) hxle k) (hA k))
  constructor
  · exact tsum_nonneg fun m => mul_nonneg (hA _) (pow_nonneg (le_of_lt hx0) _)
  · have hle_term : ∀ m : ℕ, A (m + (d + 1)) * x ^ (m + (d + 1)) ≤
        (x / δ2) ^ (d + 1) * (A (m + (d + 1)) * δ2 ^ (m + (d + 1))) := fun m => by
      have hxpow : x ^ (m + (d + 1)) = x ^ m * x ^ (d + 1) := pow_add x m (d + 1)
      have hδpow : δ2 ^ (m + (d + 1)) = δ2 ^ m * δ2 ^ (d + 1) := pow_add δ2 m (d + 1)
      rw [hxpow, hδpow, div_pow]
      have hmle : x ^ m ≤ δ2 ^ m := pow_le_pow_left₀ (le_of_lt hx0) hxle m
      have hne : δ2 ^ (d + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hδ2)
      have hcancel : (x ^ (d + 1) / δ2 ^ (d + 1)) * (A (m + (d + 1)) * (δ2 ^ m * δ2 ^ (d + 1))) =
          A (m + (d + 1)) * (δ2 ^ m * x ^ (d + 1)) := by field_simp [hne]
      rw [hcancel]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmle (pow_nonneg (le_of_lt hx0) _)) (hA _)
    have hsA_sh : Summable (fun m => A (m + (d + 1)) * x ^ (m + (d + 1))) :=
      (summable_nat_add_iff (d + 1)).mpr hsumAx
    have hsA2_sh : Summable (fun m => A (m + (d + 1)) * δ2 ^ (m + (d + 1))) :=
      (summable_nat_add_iff (d + 1)).mpr hsumA2
    have h1 := hsA_sh.tsum_le_tsum hle_term (hsA2_sh.mul_left _)
    rw [tsum_mul_left] at h1
    have h2 : (∑' m : ℕ, A (m + (d + 1)) * δ2 ^ (m + (d + 1))) ≤ ∑' k : ℕ, A k * δ2 ^ k := by
      have hsp := hsumA2.sum_add_tsum_nat_add (d + 1)
      have hnn : 0 ≤ ∑ k ∈ Finset.range (d + 1), A k * δ2 ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hA k) (pow_nonneg (le_of_lt hδ2) k)
      linarith only [hsp, hnn]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg (le_of_lt hx0) (le_of_lt hδ2)) (d + 1))
    have halg : (x / δ2) ^ (d + 1) * ∑' k : ℕ, A k * δ2 ^ k = x ^ (d + 1) * CA := by
      dsimp only [CA]; rw [div_pow]; ring
    linarith only [h1, h3, halg]

lemma nonneg_power_series_coeff_eq {A B : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ d, 0 ≤ A d) (hB : ∀ d, 0 ≤ B d)
    (hsumA : Summable (fun d => A d * δ ^ d)) (hsumB : Summable (fun d => B d * δ ^ d))
    (heq : ∀ x : ℝ, 0 ≤ x → x < δ → (∑' d : ℕ, A d * x ^ d) = ∑' d : ℕ, B d * x ^ d) :
    ∀ d : ℕ, A d = B d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    set δ2 : ℝ := δ / 2
    have hδ2 : 0 < δ2 := by positivity
    have hδ2_lt : δ2 < δ := by dsimp only [δ2]; linarith
    have hsumA2 : Summable (fun k => A k * δ2 ^ k) :=
      hsumA.of_nonneg_of_le (fun k => mul_nonneg (hA k) (pow_nonneg (le_of_lt hδ2) k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hδ2) (le_of_lt hδ2_lt) k) (hA k))
    have hsumB2 : Summable (fun k => B k * δ2 ^ k) :=
      hsumB.of_nonneg_of_le (fun k => mul_nonneg (hB k) (pow_nonneg (le_of_lt hδ2) k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hδ2) (le_of_lt hδ2_lt) k) (hB k))
    set CA : ℝ := (∑' k : ℕ, A k * δ2 ^ k) / δ2 ^ (d + 1)
    set CB : ℝ := (∑' k : ℕ, B k * δ2 ^ k) / δ2 ^ (d + 1)
    have hCA : 0 ≤ CA := div_nonneg (tsum_nonneg fun k => mul_nonneg (hA k) (pow_nonneg (le_of_lt hδ2) k)) (pow_nonneg (le_of_lt hδ2) _)
    have hCB : 0 ≤ CB := div_nonneg (tsum_nonneg fun k => mul_nonneg (hB k) (pow_nonneg (le_of_lt hδ2) k)) (pow_nonneg (le_of_lt hδ2) _)
    have hdiff_le : ∀ x : ℝ, 0 < x → x ≤ δ2 → |A d - B d| ≤ x * (CA + CB) := by
      intro x hx0 hxle
      have hxlt : x < δ := lt_of_le_of_lt hxle hδ2_lt
      have hsumAx : Summable (fun k => A k * x ^ k) :=
        hsumA2.of_nonneg_of_le (fun k => mul_nonneg (hA k) (pow_nonneg (le_of_lt hx0) k))
          (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx0) hxle k) (hA k))
      have hsumBx : Summable (fun k => B k * x ^ k) :=
        hsumB2.of_nonneg_of_le (fun k => mul_nonneg (hB k) (pow_nonneg (le_of_lt hx0) k))
          (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx0) hxle k) (hB k))
      have hEqx := heq x (le_of_lt hx0) hxlt
      rw [← hsumAx.sum_add_tsum_nat_add (d + 1), ← hsumBx.sum_add_tsum_nat_add (d + 1),
          Finset.sum_range_succ, Finset.sum_range_succ] at hEqx
      have hpref : ∑ k ∈ Finset.range d, A k * x ^ k = ∑ k ∈ Finset.range d, B k * x ^ k :=
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
      rw [hpref] at hEqx
      have htailA := nonneg_power_series_tail_bound hδ2 hx0 hxle hA hsumA2 d
      have htailB := nonneg_power_series_tail_bound hδ2 hx0 hxle hB hsumB2 d
      set TA := ∑' m : ℕ, A (m + (d + 1)) * x ^ (m + (d + 1))
      set TB := ∑' m : ℕ, B (m + (d + 1)) * x ^ (m + (d + 1))
      have hlin : (A d - B d) * x ^ d = TB - TA := by linarith only [hEqx]
      have hpow_succ : x ^ (d + 1) = x * x ^ d := pow_succ' x d
      have hmul_abs : |A d - B d| * x ^ d ≤ x * (CA + CB) * x ^ d := by
        have hxd_nn : 0 ≤ x ^ d := pow_nonneg (le_of_lt hx0) d
        have habs_eq : |A d - B d| * x ^ d = |(A d - B d) * x ^ d| := by
          rw [abs_mul, abs_of_nonneg hxd_nn]
        rw [habs_eq, hlin, abs_le]
        dsimp only at htailA htailB
        have hA1 : 0 ≤ TA := htailA.1
        have hA2 : TA ≤ x * x ^ d * CA := by rw [← hpow_succ]; exact htailA.2
        have hB1 : 0 ≤ TB := htailB.1
        have hB2 : TB ≤ x * x ^ d * CB := by rw [← hpow_succ]; exact htailB.2
        have hsum_eq : x * x ^ d * CA + x * x ^ d * CB = x * (CA + CB) * x ^ d := by ring
        constructor <;> linarith only [hA1, hA2, hB1, hB2, hsum_eq]
      exact le_of_mul_le_mul_right hmul_abs (pow_pos hx0 d)
    by_contra hne
    have hpos : 0 < |A d - B d| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set x : ℝ := min δ2 (|A d - B d| / (2 * (CA + CB + 1)))
    have hx0 : 0 < x := lt_min hδ2 (div_pos hpos (by linarith only [hCA, hCB]))
    have hxle : x ≤ δ2 := min_le_left _ _
    have hx2 : x ≤ |A d - B d| / (2 * (CA + CB + 1)) := min_le_right _ _
    have h1 := hdiff_le x hx0 hxle
    have h2 : x * (CA + CB) < |A d - B d| := by
      have h2a : x * (CA + CB) ≤ (|A d - B d| / (2 * (CA + CB + 1))) * (CA + CB) :=
        mul_le_mul_of_nonneg_right hx2 (by linarith only [hCA, hCB])
      have h2b : (|A d - B d| / (2 * (CA + CB + 1))) * (CA + CB) < |A d - B d| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hCA, hCB])]
        nlinarith only [hpos, hCA, hCB]
      linarith only [h2a, h2b]
    linarith only [h1, h2]

noncomputable def innerTaylor (r : ℝ) (a : ℕ → ENNReal) (m : ℕ) : ENNReal :=
  taylorCoeff a r m + ENNReal.ofReal ((r - 1) * r) * taylorCoeff a r (m + 1) +
    (if 1 ≤ m then ENNReal.ofReal (r - 1) * taylorCoeff a r m else 0)

def innerPoly (r : ℝ) (j m : ℕ) : ℝ :=
  (j.choose m : ℝ) * r ^ (j - m) +
    (r - 1) * r * ((j.choose (m + 1) : ℝ) * r ^ (j - (m + 1))) +
    (if 1 ≤ m then (r - 1) * ((j.choose m : ℝ) * r ^ (j - m)) else 0)

lemma innerPoly_nonneg {r : ℝ} (hr1 : 1 ≤ r) (j m : ℕ) : 0 ≤ innerPoly r j m := by
  unfold innerPoly
  have hr0 : 0 ≤ r := by linarith
  have h1 : 0 ≤ (j.choose m : ℝ) * r ^ (j - m) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  have h2 : 0 ≤ (r - 1) * r * ((j.choose (m + 1) : ℝ) * r ^ (j - (m + 1))) :=
    mul_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
  split_ifs
  · exact add_nonneg (add_nonneg h1 h2) (mul_nonneg (by linarith) h1)
  · linarith

lemma innerPoly_eq_zero_of_gt (r : ℝ) {j m : ℕ} (h : j < m) : innerPoly r j m = 0 := by
  unfold innerPoly
  rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j < m + 1)]
  simp

lemma innerPoly_sum_eq (r : ℝ) (j : ℕ) (x : ℝ) :
    (r + x) ^ j + (r - 1) * (r + x) * ∑ a ∈ Finset.range j, (r + x) ^ a * r ^ (j - 1 - a) =
      ∑ m ∈ Finset.range (j + 1), innerPoly r j m * x ^ m := by
  have hpow : (r + x) ^ j = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * r ^ (j - m) * x ^ m := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro m _; ring
  by_cases hx : x = 0
  · subst hx
    symm
    rw [Finset.sum_eq_single 0]
    · have h0 : ¬ (1 ≤ 0) := by omega
      simp only [add_zero, pow_zero, mul_one, innerPoly, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, h0, ↓reduceIte]
      have hsum : ∑ a ∈ Finset.range j, r ^ a * r ^ (j - 1 - a) = (j : ℝ) * r ^ (j - 1) := by
        have hpt : ∀ a ∈ Finset.range j, r ^ a * r ^ (j - 1 - a) = r ^ (j - 1) := fun a ha => by
          rw [Finset.mem_range] at ha; rw [← pow_add, show a + (j - 1 - a) = j - 1 by omega]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum, Nat.choose_one_right]
      cases j with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    · intro m _ hm; rw [zero_pow hm, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
  ·
    apply mul_left_cancel₀ hx
    have hgeom : x * ∑ a ∈ Finset.range j, (r + x) ^ a * r ^ (j - 1 - a) = (r + x) ^ j - r ^ j := by
      simpa [add_sub_cancel_left] using geom_sum2_mul_sub (r + x) r j
    have hLHS : x * ((r + x) ^ j + (r - 1) * (r + x) * ∑ a ∈ Finset.range j, (r + x) ^ a * r ^ (j - 1 - a)) =
        x * (r + x) ^ j + (r - 1) * (r + x) * ((r + x) ^ j - r ^ j) := by
      calc
        x * ((r + x) ^ j + (r - 1) * (r + x) * ∑ a ∈ Finset.range j, (r + x) ^ a * r ^ (j - 1 - a))
          = x * (r + x) ^ j + (r - 1) * (r + x) * (x * ∑ a ∈ Finset.range j, (r + x) ^ a * r ^ (j - 1 - a)) := by ring
        _ = x * (r + x) ^ j + (r - 1) * (r + x) * ((r + x) ^ j - r ^ j) := by rw [hgeom]
    rw [hLHS]
    have hdiff : (r + x) ^ j - r ^ j =
        ∑ m ∈ Finset.range j, (j.choose (m + 1) : ℝ) * r ^ (j - (m + 1)) * x ^ (m + 1) := by
      rw [hpow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul, add_sub_cancel_right]
    have hshift : (r - 1) * x * ((r + x) ^ j - r ^ j) =
        x * ∑ m ∈ Finset.range (j + 1), (if 1 ≤ m then (r - 1) * ((j.choose m : ℝ) * r ^ (j - m)) else 0) * x ^ m := by
      have h0 : ¬ (1 ≤ 0) := by omega
      rw [hdiff, Finset.sum_range_succ']
      simp only [h0, ↓reduceIte, zero_mul, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      simp only [show 1 ≤ m + 1 by omega, ↓reduceIte]; ring
    have hrterm : (r - 1) * r * ((r + x) ^ j - r ^ j) =
        x * ∑ m ∈ Finset.range (j + 1), (r - 1) * r * ((j.choose (m + 1) : ℝ) * r ^ (j - (m + 1))) * x ^ m := by
      rw [hdiff, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [pow_succ']; ring
    have hsplit : (r - 1) * (r + x) * ((r + x) ^ j - r ^ j) =
        (r - 1) * r * ((r + x) ^ j - r ^ j) + (r - 1) * x * ((r + x) ^ j - r ^ j) := by ring
    rw [hsplit, hrterm, hshift, hpow, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro m _
    unfold innerPoly; ring

lemma taylorCoeff_extWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (j d : ℕ) :
    let r := (1 - q)⁻¹
    let Br := (1 - q * r)⁻¹
    taylorCoeff (extWeight q j) r d =
      ∑ p ∈ Finset.range (d + 1),
        ENNReal.ofReal (Br * (q * Br) ^ p) * ENNReal.ofReal (innerPoly r j (d - p)) := by
  intro r Br
  have h1mq_pos : 0 < 1 - q := by linarith
  have hr1 : 1 < r := (one_lt_inv₀ h1mq_pos).mpr (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hqr : q * r < 1 := by
    have : (1 - q) * (q * r) = q := by
      rw [mul_comm (1 - q), mul_assoc, mul_comm r, mul_inv_cancel₀ (ne_of_gt h1mq_pos), mul_one]
    nlinarith
  have hBr_pos : 0 < Br := inv_pos.mpr (by linarith)
  set δ : ℝ := (q⁻¹ - r) / 2
  have hrq : r < q⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hq0]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hqδ : q * (r + δ) < 1 := by
    have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
    have h2 : r + δ = (r + q⁻¹) / 2 := by dsimp only [δ]; ring
    rw [h2]; nlinarith
  let A : ℕ → ℝ := fun k => (taylorCoeff (extWeight q j) r k).toReal
  let B : ℕ → ℝ := fun k => ∑ p ∈ Finset.range (k + 1), Br * (q * Br) ^ p * innerPoly r j (k - p)
  have hB_nn : ∀ k, 0 ≤ B k := fun k =>
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (le_of_lt hBr_pos) (pow_nonneg (mul_nonneg (le_of_lt hq0) (le_of_lt hBr_pos)) p))
      (innerPoly_nonneg (le_of_lt hr1) j (k - p))
  have hbin_enn : ∀ x : ℝ, 0 ≤ x →
      evalS (extWeight q j) (r + x) = ∑' k : ℕ, taylorCoeff (extWeight q j) r k * ENNReal.ofReal x ^ k := by
    intro x hx0
    unfold evalS taylorCoeff
    have hLHS : (∑' l : ℕ, extWeight q j l * ENNReal.ofReal (r + x) ^ l) =
        ∑' l : ℕ, ∑' k : ℕ, extWeight q j l * ENNReal.ofReal ((l.choose k : ℝ) * r ^ (l - k)) * ENNReal.ofReal x ^ k := by
      apply tsum_congr; intro l
      rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun k hk => by
        rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega : l < k)]; simp)]
      rw [← ENNReal.ofReal_pow (by linarith), add_comm r x, add_pow,
          ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hx0 k) (pow_nonneg hr0 _)) (Nat.cast_nonneg _)),
          Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [← ENNReal.ofReal_pow hx0, mul_assoc (extWeight q j l),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))]
      congr 2; ring
    rw [hLHS, tsum_comm]
    apply tsum_congr; intro k
    rw [ENNReal.tsum_mul_right]
  have htaylor_ne_top : ∀ k : ℕ, taylorCoeff (extWeight q j) r k ≠ ⊤ := by
    intro k htop
    have hfin := evalS_extWeight_eq_K_kern hq0 hq1 (by linarith : 0 ≤ r + δ) hqδ j
    rw [hbin_enn δ (le_of_lt hδ)] at hfin
    have hle := le_tsum (fun m => taylorCoeff (extWeight q j) r m * ENNReal.ofReal δ ^ m) k
    have hpow_ne : ENNReal.ofReal δ ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    rw [htop, ENNReal.top_mul hpow_ne] at hle
    exact ENNReal.ofReal_ne_top (top_unique (le_trans hle (le_of_eq hfin)))
  have hsumA : Summable (fun k => A k * δ ^ k) := by
    refine summable_of_sum_range_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt hδ) k))
      (c := K_kern q j (r + δ)) (fun N => ?_)
    have hle : ∑ k ∈ Finset.range N, taylorCoeff (extWeight q j) r k * ENNReal.ofReal δ ^ k ≤
        ENNReal.ofReal (K_kern q j (r + δ)) := by
      rw [← evalS_extWeight_eq_K_kern hq0 hq1 (by linarith : 0 ≤ r + δ) hqδ j, hbin_enn δ (le_of_lt hδ)]
      exact sum_le_tsum _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (K_kern_nonneg hq0 hq1 (by linarith) hqδ j),
        ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (htaylor_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hto
    have hpt : ∀ k ∈ Finset.range N, (taylorCoeff (extWeight q j) r k * ENNReal.ofReal δ ^ k).toReal = A k * δ ^ k := fun k _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hδ)]
    rwa [Finset.sum_congr rfl hpt] at hto
  have hqB_lt : ∀ x : ℝ, 0 ≤ x → x ≤ δ → q * Br * x < 1 := fun x hx0 hxle => by
    have h1 : q * (r + x) < 1 := by nlinarith
    have h2 : q * x < 1 - q * r := by linarith
    have h3 : (1 - q * r) * (q * Br * x) = q * x := by
      dsimp only [Br]
      calc
        (1 - q * r) * (q * (1 - q * r)⁻¹ * x) = ((1 - q * r) * (1 - q * r)⁻¹) * (q * x) := by ring
        _ = 1 * (q * x) := by rw [mul_inv_cancel₀ (by linarith)]
        _ = q * x := one_mul _
    nlinarith
  have hB_eval : ∀ x : ℝ, 0 ≤ x → x ≤ δ →
      Summable (fun k => B k * x ^ k) ∧ (∑' k : ℕ, B k * x ^ k) = K_kern q j (r + x) := by
    intro x hx0 hxle
    have hqBx_nn : 0 ≤ q * Br * x := mul_nonneg (mul_nonneg (le_of_lt hq0) (le_of_lt hBr_pos)) hx0
    have hqBx_lt : q * Br * x < 1 := hqB_lt x hx0 hxle
    have hgeom_sum : Summable (fun p : ℕ => Br * (q * Br * x) ^ p) :=
      (summable_geometric_of_lt_one hqBx_nn hqBx_lt).mul_left Br
    have hgeom_val : (∑' p : ℕ, Br * (q * Br * x) ^ p) = (1 - q * (r + x))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hqBx_nn hqBx_lt]
      have h1 : (1 - q * r) * (1 - q * Br * x) = 1 - q * (r + x) := by
        dsimp only [Br]
        have : (1 - q * r) * (q * (1 - q * r)⁻¹ * x) = q * x := by
          calc
            (1 - q * r) * (q * (1 - q * r)⁻¹ * x) = ((1 - q * r) * (1 - q * r)⁻¹) * (q * x) := by ring
            _ = 1 * (q * x) := by rw [mul_inv_cancel₀ (by linarith)]
            _ = q * x := one_mul _
        linarith
      rw [← h1, mul_inv, mul_comm]
    have hrew_B : ∀ k : ℕ, B k * x ^ k =
        ∑ m ∈ Finset.range (j + 1),
          if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0 := by
      intro k
      dsimp only [B]
      rw [Finset.sum_mul]
      have hflip : ∑ p ∈ Finset.range (k + 1), Br * (q * Br) ^ p * innerPoly r j (k - p) * x ^ k =
          ∑ m ∈ Finset.range (k + 1), (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) := by
        refine Finset.sum_bij (fun p _ => k - p) ?_ ?_ ?_ ?_
        · intro p hp; rw [Finset.mem_range] at hp; exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_range] at hp₁ hp₂; omega
        · intro m hm; rw [Finset.mem_range] at hm; exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro p hp
          rw [Finset.mem_range] at hp
          have hxk : x ^ k = x ^ (k - p) * x ^ p := by rw [← pow_add, show k - p + p = k by omega]
          have hp_eq : k - (k - p) = p := by omega
          rw [hp_eq, mul_pow, hxk]
          ring
      rw [hflip]
      rw [← Finset.sum_filter]
      have hsub1 : (Finset.range (j + 1)).filter (fun m => m ≤ k) = Finset.range (min k j + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsub1]
      symm
      apply Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
      intro m hm hnot
      rw [Finset.mem_range] at hm hnot
      rw [innerPoly_eq_zero_of_gt r (by omega : j < m)]; ring
    have hsum_m : ∀ m ∈ Finset.range (j + 1),
        Summable (fun k : ℕ => if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0) := by
      intro m _
      rw [← summable_nat_add_iff m]
      have hsh : (fun k : ℕ => if m ≤ k + m then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k + m - m)) else 0) =
          fun k => (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ k) := by
        funext k; simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [hsh]
      exact hgeom_sum.mul_left _
    have hsum_B : Summable (fun k => B k * x ^ k) := by
      have : (fun k => B k * x ^ k) = fun k => ∑ m ∈ Finset.range (j + 1),
          if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0 := funext hrew_B
      rw [this]
      have hfin_sum : ∀ (S : Finset ℕ), (∀ m ∈ S, Summable (fun k : ℕ => if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0)) →
          Summable (fun k => ∑ m ∈ S, if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp [summable_zero]
        | cons u s hu ih =>
          intro hS
          have hrewS : (fun k => ∑ m ∈ Finset.cons u s hu, if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0) =
              fun k => (if u ≤ k then (innerPoly r j u * x ^ u) * (Br * (q * Br * x) ^ (k - u)) else 0) +
                ∑ m ∈ s, if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0 := by
            funext k; exact Finset.sum_cons hu
          rw [hrewS]
          exact (hS u (Finset.mem_cons_self u s)).add (ih fun m hm => hS m (Finset.mem_cons_of_mem hm))
      exact hfin_sum (Finset.range (j + 1)) hsum_m
    refine ⟨hsum_B, ?_⟩
    have htsum_eq : (∑' k : ℕ, B k * x ^ k) =
        ∑ m ∈ Finset.range (j + 1),
          ∑' k : ℕ, if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0 := by
      have : (fun k => B k * x ^ k) = fun k => ∑ m ∈ Finset.range (j + 1),
          if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0 := funext hrew_B
      rw [this, Summable.tsum_finsetSum hsum_m]
    rw [htsum_eq]
    have heval_m : ∀ m ∈ Finset.range (j + 1),
        (∑' k : ℕ, if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0) =
        (1 - q * (r + x))⁻¹ * (innerPoly r j m * x ^ m) := by
      intro m hm
      rw [← (hsum_m m hm).sum_add_tsum_nat_add m]
      have hzero : ∑ k ∈ Finset.range m, (if m ≤ k then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k - m)) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [Finset.mem_range] at hk; simp [show ¬ (m ≤ k) by omega]
      rw [hzero, zero_add]
      have hsh : (fun k : ℕ => if m ≤ k + m then (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ (k + m - m)) else 0) =
          fun k => (innerPoly r j m * x ^ m) * (Br * (q * Br * x) ^ k) := by
        funext k; simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [hsh, tsum_mul_left, hgeom_val, mul_comm]
    rw [Finset.sum_congr rfl heval_m, ← Finset.mul_sum, ← innerPoly_sum_eq r j x]
    rfl
  have hEq_AB : ∀ x : ℝ, 0 ≤ x → x < δ → (∑' k : ℕ, A k * x ^ k) = ∑' k : ℕ, B k * x ^ k := by
    intro x hx0 hxlt
    rw [(hB_eval x hx0 (le_of_lt hxlt)).2]
    have hqx : q * (r + x) < 1 := by nlinarith
    have h1 := evalS_extWeight_eq_K_kern hq0 hq1 (by linarith : 0 ≤ r + x) hqx j
    rw [hbin_enn x hx0] at h1
    have hsumAx : Summable (fun k => A k * x ^ k) :=
      hsumA.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hxlt) k) ENNReal.toReal_nonneg)
    have hpt : ∀ k : ℕ, taylorCoeff (extWeight q j) r k * ENNReal.ofReal x ^ k = ENNReal.ofReal (A k * x ^ k) := fun k => by
      dsimp only [A]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htaylor_ne_top k), ENNReal.ofReal_pow hx0]
    simp_rw [hpt] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)) hsumAx] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k)),
        ENNReal.toReal_ofReal (K_kern_nonneg hq0 hq1 (by linarith) hqx j)] at h2
    exact h2
  have hAd_eq : A d = B d :=
    nonneg_power_series_coeff_eq hδ (fun _ => ENNReal.toReal_nonneg) hB_nn hsumA (hB_eval δ (le_of_lt hδ) (le_refl _)).1 hEq_AB d
  rw [← ENNReal.ofReal_toReal (htaylor_ne_top d)]
  change ENNReal.ofReal (A d) = _
  rw [hAd_eq]
  dsimp only [B]
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
    mul_nonneg (mul_nonneg (le_of_lt hBr_pos) (pow_nonneg (mul_nonneg (le_of_lt hq0) (le_of_lt hBr_pos)) p))
      (innerPoly_nonneg (le_of_lt hr1) j (d - p)))]
  apply Finset.sum_congr rfl; intro p _
  rw [ENNReal.ofReal_mul (mul_nonneg (le_of_lt hBr_pos) (pow_nonneg (mul_nonneg (le_of_lt hq0) (le_of_lt hBr_pos)) p))]

theorem taylorCoeff_R_coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (a : ℕ → ENNReal) (d : ℕ) :
    let r := (1 - q)⁻¹
    let Br := (1 - q * r)⁻¹
    taylorCoeff (R_coeff q a) r d =
      ∑ p ∈ Finset.range (d + 1),
        ENNReal.ofReal (Br * (q * Br) ^ p) * innerTaylor r a (d - p) := by
  intro r Br
  have h1mq_pos : 0 < 1 - q := by linarith
  have hr1 : 1 < r := (one_lt_inv₀ h1mq_pos).mpr (by linarith)
  have hr0 : 0 ≤ r := by linarith
  unfold taylorCoeff R_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  have hstep : ∀ j : ℕ,
      (∑' l : ℕ, a j * extWeight q j l * ENNReal.ofReal ((l.choose d : ℝ) * r ^ (l - d))) =
      ∑ p ∈ Finset.range (d + 1),
        ENNReal.ofReal (Br * (q * Br) ^ p) * (a j * ENNReal.ofReal (innerPoly r j (d - p))) := by
    intro j
    have h1 : (∑' l : ℕ, a j * extWeight q j l * ENNReal.ofReal ((l.choose d : ℝ) * r ^ (l - d))) =
        a j * taylorCoeff (extWeight q j) r d := by
      unfold taylorCoeff; rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro l; ring
    rw [h1, taylorCoeff_extWeight hq0 hq1 j d, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  simp_rw [hstep]
  have hcomm : ∀ (S : Finset ℕ) (F : ℕ → ℕ → ENNReal),
      (∑' j : ℕ, ∑ p ∈ S, F p j) = ∑ p ∈ S, ∑' j : ℕ, F p j := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons u s hu ih =>
      simp_rw [Finset.sum_cons]
      rw [tsum_add, ih]
  rw [hcomm]
  apply Finset.sum_congr rfl; intro p _
  rw [ENNReal.tsum_mul_left]
  congr 1
  unfold innerTaylor taylorCoeff
  have hinner_pt : ∀ j : ℕ,
      a j * ENNReal.ofReal (innerPoly r j (d - p)) =
        a j * ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p))) +
        ENNReal.ofReal ((r - 1) * r) * (a j * ENNReal.ofReal ((j.choose (d - p + 1) : ℝ) * r ^ (j - (d - p + 1)))) +
        (if 1 ≤ d - p then ENNReal.ofReal (r - 1) * (a j * ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p)))) else 0) := by
    intro j
    unfold innerPoly
    have h1 : 0 ≤ (j.choose (d - p) : ℝ) * r ^ (j - (d - p)) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
    have h2 : 0 ≤ (r - 1) * r * ((j.choose (d - p + 1) : ℝ) * r ^ (j - (d - p + 1))) :=
      mul_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
    have h2eq : ENNReal.ofReal ((r - 1) * r * ((j.choose (d - p + 1) : ℝ) * r ^ (j - (d - p + 1)))) =
        ENNReal.ofReal ((r - 1) * r) * ENNReal.ofReal ((j.choose (d - p + 1) : ℝ) * r ^ (j - (d - p + 1))) :=
      ENNReal.ofReal_mul (mul_nonneg (by linarith) hr0)
    have h3eq : ENNReal.ofReal ((r - 1) * ((j.choose (d - p) : ℝ) * r ^ (j - (d - p)))) =
        ENNReal.ofReal (r - 1) * ENNReal.ofReal ((j.choose (d - p) : ℝ) * r ^ (j - (d - p))) :=
      ENNReal.ofReal_mul (by linarith)
    split_ifs with hm
    · rw [ENNReal.ofReal_add (add_nonneg h1 h2) (mul_nonneg (by linarith) h1),
          ENNReal.ofReal_add h1 h2, h2eq, h3eq]; ring
    · rw [add_zero, ENNReal.ofReal_add h1 h2, h2eq]; ring
  simp_rw [hinner_pt, tsum_add, ENNReal.tsum_mul_left]
  split_ifs
  · rw [ENNReal.tsum_mul_left]
  · simp

end Av1324C30aLB

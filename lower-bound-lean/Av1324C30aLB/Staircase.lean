module

public import Av1324C30aLB.ForestPerm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Av1324C30aLB


def nthPos (b : Bool) : List Bool → ℕ → ℕ
  | [], _ => 0
  | x :: xs, k => if x = b then (if k = 0 then 0 else 1 + nthPos b xs (k - 1)) else 1 + nthPos b xs k

lemma count_cons_of_ne_bool {b x : Bool} (h : x ≠ b) (xs : List Bool) :
    (x :: xs).count b = xs.count b := by
  cases b <;> cases x <;> simp_all

lemma nthPos_lt (b : Bool) : ∀ (w : List Bool) (k : ℕ), k < w.count b → nthPos b w k < w.length
  | [], _, hk => by simp at hk
  | x :: xs, k, hk => by
    simp only [nthPos, List.length_cons]
    by_cases hxb : x = b
    · subst hxb
      simp only [↓reduceIte]
      rw [List.count_cons_self] at hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hrec := nthPos_lt x xs (k - 1) (by omega)
        omega
    · simp only [hxb, ↓reduceIte]
      rw [count_cons_of_ne_bool hxb] at hk
      have hrec := nthPos_lt b xs k hk
      omega

lemma getElem_nthPos (b : Bool) : ∀ (w : List Bool) (k : ℕ) (hk : k < w.count b),
    w[nthPos b w k]'(nthPos_lt b w k hk) = b
  | [], _, hk => by simp at hk
  | x :: xs, k, hk => by
    by_cases hxb : x = b
    · subst hxb
      rw [List.count_cons_self] at hk
      by_cases hk0 : k = 0
      · simp [nthPos, hk0]
      · have hpos : nthPos x (x :: xs) k = nthPos x xs (k - 1) + 1 := by simp [nthPos, hk0]; omega
        have hrec := getElem_nthPos x xs (k - 1) (by omega)
        simpa [hpos] using hrec
    · rw [count_cons_of_ne_bool hxb] at hk
      have hpos : nthPos b (x :: xs) k = nthPos b xs k + 1 := by simp [nthPos, hxb]; omega
      have hrec := getElem_nthPos b xs k hk
      simpa [hpos] using hrec

lemma count_take_nthPos (b : Bool) : ∀ (w : List Bool) (k : ℕ), k < w.count b →
    (w.take (nthPos b w k)).count b = k
  | [], _, hk => by simp at hk
  | x :: xs, k, hk => by
    by_cases hxb : x = b
    · subst hxb
      rw [List.count_cons_self] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp [nthPos]
      · have hpos : nthPos x (x :: xs) k = nthPos x xs (k - 1) + 1 := by simp [nthPos, hk0]; omega
        rw [hpos, List.take_succ_cons, List.count_cons_self, count_take_nthPos x xs (k - 1) (by omega)]
        omega
    · rw [count_cons_of_ne_bool hxb] at hk
      have hpos : nthPos b (x :: xs) k = nthPos b xs k + 1 := by simp [nthPos, hxb]; omega
      rw [hpos, List.take_succ_cons, count_cons_of_ne_bool hxb]
      exact count_take_nthPos b xs k hk

lemma nthPos_count_take (b : Bool) : ∀ (w : List Bool) (i : ℕ) (hi : i < w.length),
    w[i] = b → nthPos b w ((w.take i).count b) = i
  | [], _, hi, _ => by simp at hi
  | x :: xs, i, hi, hwb => by
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hwb
      subst hwb; simp [nthPos]
    | succ i' =>
      simp only [List.getElem_cons_succ] at hwb
      simp only [List.take_succ_cons]
      have hi' : i' < xs.length := by simpa using hi
      by_cases hxb : x = b
      · subst hxb
        rw [List.count_cons_self]
        have hne : (xs.take i').count x + 1 ≠ 0 := by omega
        simp only [nthPos, ↓reduceIte, hne, Nat.add_sub_cancel]
        rw [nthPos_count_take x xs i' hi' hwb]; omega
      · rw [count_cons_of_ne_bool hxb]
        simp only [nthPos, hxb, ↓reduceIte]
        rw [nthPos_count_take b xs i' hi' hwb]; omega

lemma count_take_lt_of_getElem (b : Bool) (w : List Bool) (i : ℕ) (hi : i < w.length) (hwb : w[i] = b) :
    (w.take i).count b < w.count b := by
  have h1 := count_take_add_drop b w i
  have h2 : w.drop i = b :: w.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, hwb]
  rw [h2, List.count_cons_self] at h1
  omega

lemma count_take_lt_of_lt (b : Bool) (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (hwi : w[i] = b) : (w.take i).count b < (w.take j).count b := by
  have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    have h1 := List.take_append_drop i (w.take j)
    rw [List.take_take, Nat.min_eq_left (le_of_lt hij)] at h1
    rw [← h1]
    congr 1
    rw [List.drop_take]
  rw [htake, List.count_append]
  have hdrop : (w.drop i).take (j - i) = b :: (w.drop (i + 1)).take (j - i - 1) := by
    have h1 : w.drop i = b :: w.drop (i + 1) := by rw [List.drop_eq_getElem_cons (lt_trans hij hj), hwi]
    rw [h1]
    have hj_sub : j - i = (j - i - 1) + 1 := by omega
    conv_lhs => rw [hj_sub]
    rw [List.take_succ_cons]
  rw [hdrop, List.count_cons_self]
  omega

lemma nthPos_strictMono (b : Bool) (w : List Bool) {u v : ℕ} (huv : u < v) (hv : v < w.count b) :
    nthPos b w u < nthPos b w v := by
  have hu : u < w.count b := lt_trans huv hv
  rcases lt_trichotomy (nthPos b w u) (nthPos b w v) with hlt | heq | hgt
  · exact hlt
  · have h1 := count_take_nthPos b w u hu
    have h2 := count_take_nthPos b w v hv
    rw [heq] at h1; omega
  · have hlt_c := count_take_lt_of_lt b w hgt (nthPos_lt b w u hu) (getElem_nthPos b w v hv)
    rw [count_take_nthPos b w v hv, count_take_nthPos b w u hu] at hlt_c
    omega

lemma length_eq_count_true_add_false (w : List Bool) :
    w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

def splitByWord (w : List Bool) {a b : ℕ} (ha : w.count true = a) (hb : w.count false = b) :
    Fin (a + b) ≃ Fin a ⊕ Fin b where
  toFun k :=
    have hk : k.val < w.length := by rw [length_eq_count_true_add_false, ha, hb]; exact k.isLt
    if h : w[k.val]'hk = true then
      Sum.inl ⟨(w.take k.val).count true, by
        have hlt := count_take_lt_of_getElem true w k.val hk h; omega⟩
    else
      have hf : w[k.val]'hk = false := by cases hw : w[k.val]'hk <;> simp_all
      Sum.inr ⟨(w.take k.val).count false, by
        have hlt := count_take_lt_of_getElem false w k.val hk hf; omega⟩
  invFun s :=
    match s with
    | Sum.inl i =>
      ⟨nthPos true w i.val, by
        have hlt := nthPos_lt true w i.val (by rw [ha]; exact i.isLt)
        rw [length_eq_count_true_add_false, ha, hb] at hlt; exact hlt⟩
    | Sum.inr j =>
      ⟨nthPos false w j.val, by
        have hlt := nthPos_lt false w j.val (by rw [hb]; exact j.isLt)
        rw [length_eq_count_true_add_false, ha, hb] at hlt; exact hlt⟩
  left_inv k := by
    ext
    dsimp only
    have hk : k.val < w.length := by rw [length_eq_count_true_add_false, ha, hb]; exact k.isLt
    by_cases h : w[k.val]'hk = true
    · simp only [h, ↓reduceDIte]; exact nthPos_count_take true w k.val hk h
    · have hf : w[k.val]'hk = false := by cases hw : w[k.val]'hk <;> simp_all
      simp only [h]; exact nthPos_count_take false w k.val hk hf
  right_inv s := by
    cases s with
    | inl i =>
      dsimp only
      have hi : i.val < w.count true := by rw [ha]; exact i.isLt
      have hgt := getElem_nthPos true w i.val hi
      simp only [hgt, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (count_take_nthPos true w i.val hi))
    | inr j =>
      dsimp only
      have hj : j.val < w.count false := by rw [hb]; exact j.isLt
      have hgf := getElem_nthPos false w j.val hj
      have hnt : ¬ w[nthPos false w j.val]'(nthPos_lt false w j.val hj) = true := by rw [hgf]; decide
      simp only [hnt]
      exact congrArg Sum.inr (Fin.ext (count_take_nthPos false w j.val hj))


lemma domino_avoids1324 {N : ℕ} (T U : PlaneForest) (w : List Bool) (hadm : Admissible T U w)
    (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (posIdx : Fin w.length → Fin N)
    (hpos_mono : ∀ a b : Fin w.length, a < b → posIdx a < posIdx b)
    (hpos_mem : ∀ p ∈ S, ∃ a : Fin w.length, posIdx a = p)
    (hupper_gt : ∀ a b : Fin w.length, w[a] = true → w[b] = false → π (posIdx b) < π (posIdx a))
    (hblue_ord : ∀ (a b : Fin w.length) (ha : w[a] = true) (hb : w[b] = true),
      (π (posIdx a) < π (posIdx b) ↔
       sigmaF T ⟨(w.take a.val).count true, by
         rw [← hadm.1]; exact count_take_lt_of_getElem true w a.val a.isLt ha⟩ <
       sigmaF T ⟨(w.take b.val).count true, by
         rw [← hadm.1]; exact count_take_lt_of_getElem true w b.val b.isLt hb⟩))
    (hred_ord : ∀ (a b : Fin w.length) (ha : w[a] = false) (hb : w[b] = false),
      (π (posIdx a) < π (posIdx b) ↔
       tauF U ⟨(w.take a.val).count false, by
         rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a.val a.isLt ha⟩ <
       tauF U ⟨(w.take b.val).count false, by
         rw [← hadm.2.1]; exact count_take_lt_of_getElem false w b.val b.isLt hb⟩)) :
    ∀ p₁ p₂ p₃ p₄ : Fin N, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S → p₄ ∈ S →
      p₁ < p₂ → p₂ < p₃ → p₃ < p₄ →
      ¬ (π p₁ < π p₃ ∧ π p₃ < π p₂ ∧ π p₂ < π p₄) := by
  intro p₁ p₂ p₃ p₄ hp1 hp2 hp3 hp4 h12 h23 h34 ⟨hv13, hv32, hv24⟩
  rcases hpos_mem p₁ hp1 with ⟨a₁, rfl⟩
  rcases hpos_mem p₂ hp2 with ⟨a₂, rfl⟩
  rcases hpos_mem p₃ hp3 with ⟨a₃, rfl⟩
  rcases hpos_mem p₄ hp4 with ⟨a₄, rfl⟩
  have ha_lt : ∀ x y : Fin w.length, posIdx x < posIdx y → x < y := by
    intro x y hxy
    rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · exact absurd hxy (lt_irrefl _)
    · exact absurd (lt_trans hxy (hpos_mono y x h)) (lt_irrefl _)
  have ha12 : a₁ < a₂ := ha_lt a₁ a₂ h12
  have ha23 : a₂ < a₃ := ha_lt a₂ a₃ h23
  have ha34 : a₃ < a₄ := ha_lt a₃ a₄ h34
  have hnot_blue_below_red : ∀ x y : Fin w.length, π (posIdx x) < π (posIdx y) → w[x] = true → w[y] = true := by
    intro x y hxy hx
    cases hy : w[y]
    · exact absurd (lt_trans hxy (hupper_gt x y hx hy)) (lt_irrefl _)
    · rfl
  have hnot_red_above_blue : ∀ x y : Fin w.length, π (posIdx x) < π (posIdx y) → w[y] = false → w[x] = false := by
    intro x y hxy hy
    cases hx : w[x]
    · rfl
    · exact absurd (lt_trans hxy (hupper_gt x y hx hy)) (lt_irrefl _)
  cases hw2 : w[a₂]
  · have hw3 : w[a₃] = false := hnot_red_above_blue a₃ a₂ hv32 hw2
    have hw1 : w[a₁] = false := hnot_red_above_blue a₁ a₃ hv13 hw3
    have hlt12 : (⟨(w.take a₁.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₁.val a₁.isLt hw1⟩ : Fin U.size) <
        ⟨(w.take a₂.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₂.val a₂.isLt hw2⟩ :=
      Fin.mk_lt_mk.mpr (count_take_lt_of_lt false w ha12 a₂.isLt hw1)
    have hlt23 : (⟨(w.take a₂.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₂.val a₂.isLt hw2⟩ : Fin U.size) <
        ⟨(w.take a₃.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₃.val a₃.isLt hw3⟩ :=
      Fin.mk_lt_mk.mpr (count_take_lt_of_lt false w ha23 a₃.isLt hw2)
    exact tauF_avoids132 U _ _ _ hlt12 hlt23
      ⟨(hred_ord a₁ a₃ hw1 hw3).mp hv13, (hred_ord a₃ a₂ hw3 hw2).mp hv32⟩
  · have hw4 : w[a₄] = true := hnot_blue_below_red a₂ a₄ hv24 hw2
    cases hw3 : w[a₃]
    · have hw1 : w[a₁] = false := hnot_red_above_blue a₁ a₃ hv13 hw3
      have hlt13 : (⟨(w.take a₁.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₁.val a₁.isLt hw1⟩ : Fin U.size) <
          ⟨(w.take a₃.val).count false, by rw [← hadm.2.1]; exact count_take_lt_of_getElem false w a₃.val a₃.isLt hw3⟩ :=
        Fin.mk_lt_mk.mpr (count_take_lt_of_lt false w (lt_trans ha12 ha23) a₃.isLt hw1)
      have hlt24 : (⟨(w.take a₂.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₂.val a₂.isLt hw2⟩ : Fin T.size) <
          ⟨(w.take a₄.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₄.val a₄.isLt hw4⟩ :=
        Fin.mk_lt_mk.mpr (count_take_lt_of_lt true w (lt_trans ha23 ha34) a₄.isLt hw2)
      have hancU := (tauF_lt_iff U hlt13).mp ((hred_ord a₁ a₃ hw1 hw3).mp hv13)
      have hancT := (sigmaF_lt_iff T hlt24).mp ((hblue_ord a₂ a₄ hw2 hw4).mp hv24)
      exact hadm.2.2 a₁ a₂ a₃ a₄ ha12 ha23 ha34 hw1 hw2 hw3 hw4 ⟨hancU, hancT⟩
    · have hlt23 : (⟨(w.take a₂.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₂.val a₂.isLt hw2⟩ : Fin T.size) <
          ⟨(w.take a₃.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₃.val a₃.isLt hw3⟩ :=
        Fin.mk_lt_mk.mpr (count_take_lt_of_lt true w ha23 a₃.isLt hw2)
      have hlt34 : (⟨(w.take a₃.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₃.val a₃.isLt hw3⟩ : Fin T.size) <
          ⟨(w.take a₄.val).count true, by rw [← hadm.1]; exact count_take_lt_of_getElem true w a₄.val a₄.isLt hw4⟩ :=
        Fin.mk_lt_mk.mpr (count_take_lt_of_lt true w ha34 a₄.isLt hw3)
      exact sigmaF_avoids213 T _ _ _ hlt23 hlt34
        ⟨(hblue_ord a₃ a₂ hw3 hw2).mp hv32, (hblue_ord a₂ a₄ hw2 hw4).mp hv24⟩


def prefSum {k : ℕ} (f : Fin k → ℕ) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => i.val < r)).sum f

lemma prefSum_zero {k : ℕ} (f : Fin k → ℕ) : prefSum f 0 = 0 := by
  simp [prefSum]

lemma prefSum_succ {k : ℕ} (f : Fin k → ℕ) (r : ℕ) (hr : r < k) :
    prefSum f (r + 1) = prefSum f r + f ⟨r, hr⟩ := by
  unfold prefSum
  have hsub : Finset.univ.filter (fun i : Fin k => i.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin k => i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsub, Finset.sum_insert (by simp), add_comm]

lemma prefSum_eq_total {k : ℕ} (f : Fin k → ℕ) : prefSum f k = ∑ i : Fin k, f i := by
  unfold prefSum
  congr 1
  ext i
  simp

lemma prefSum_mono {k : ℕ} (f : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefSum f a ≤ prefSum f b := by
  unfold prefSum
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

def findBlockAux {k : ℕ} (f : Fin k → ℕ) (x : ℕ) : ∀ r : ℕ, r ≤ k → x < prefSum f r →
    { i : Fin k // prefSum f i.val ≤ x ∧ x < prefSum f (i.val + 1) }
  | 0, _, hx => by simp [prefSum_zero] at hx
  | r + 1, hr, hx =>
    if hlt : x < prefSum f r then
      findBlockAux f x r (by omega) hlt
    else
      ⟨⟨r, by omega⟩, by dsimp only; omega, by dsimp only; exact hx⟩

def finSigmaEquiv {k : ℕ} (f : Fin k → ℕ) :
    Fin (∑ i : Fin k, f i) ≃ (i : Fin k) × Fin (f i) where
  toFun x :=
    let b := findBlockAux f x.val k (le_refl _) (by rw [prefSum_eq_total]; exact x.isLt)
    ⟨b.1, ⟨x.val - prefSum f b.1.val, by
      have h2 := b.2.2
      rw [prefSum_succ f b.1.val b.1.isLt] at h2
      have heq : (⟨b.1.val, b.1.isLt⟩ : Fin k) = b.1 := rfl
      rw [heq] at h2
      omega⟩⟩
  invFun p :=
    ⟨prefSum f p.1.val + p.2.val, by
      have h1 : prefSum f p.1.val + p.2.val < prefSum f (p.1.val + 1) := by
        rw [prefSum_succ f p.1.val p.1.isLt]; exact Nat.add_lt_add_left p.2.isLt _
      have h2 : prefSum f (p.1.val + 1) ≤ prefSum f k := prefSum_mono f p.1.isLt
      rw [prefSum_eq_total] at h2; omega⟩
  left_inv x := by
    ext
    dsimp only
    set b := findBlockAux f x.val k (le_refl _) (by rw [prefSum_eq_total]; exact x.isLt)
    have hle := b.2.1
    omega
  right_inv p := by
    dsimp only
    set x : ℕ := prefSum f p.1.val + p.2.val
    have hlt_x : x < prefSum f k := by
      have h1 : x < prefSum f (p.1.val + 1) := by
        rw [prefSum_succ f p.1.val p.1.isLt]; exact Nat.add_lt_add_left p.2.isLt _
      exact lt_of_lt_of_le h1 (prefSum_mono f p.1.isLt)
    set b := findBlockAux f x k (le_refl _) hlt_x
    have hb_eq : b.1 = p.1 := by
      rcases lt_trichotomy b.1.val p.1.val with hlt | heq | hgt
      · have hle : prefSum f (b.1.val + 1) ≤ prefSum f p.1.val := prefSum_mono f hlt
        have := b.2.2; omega
      · exact Fin.ext heq
      · have hle : prefSum f (p.1.val + 1) ≤ prefSum f b.1.val := prefSum_mono f hgt
        have h1 : x < prefSum f (p.1.val + 1) := by
          rw [prefSum_succ f p.1.val p.1.isLt]; exact Nat.add_lt_add_left p.2.isLt _
        have := b.2.1; omega
    refine Sigma.ext hb_eq ?_
    refine (Fin.heq_ext_iff (congrArg f hb_eq)).mpr ?_
    dsimp only
    rw [hb_eq]
    simp

lemma finSigmaEquiv_symm_val {k : ℕ} (f : Fin k → ℕ) (p : (i : Fin k) × Fin (f i)) :
    ((finSigmaEquiv f).symm p).val = prefSum f p.1.val + p.2.val := rfl

lemma finSigmaEquiv_symm_lt_of_fst_lt {k : ℕ} (f : Fin k → ℕ)
    {p q : (i : Fin k) × Fin (f i)} (h : p.1 < q.1) :
    (finSigmaEquiv f).symm p < (finSigmaEquiv f).symm q := by
  change ((finSigmaEquiv f).symm p).val < ((finSigmaEquiv f).symm q).val
  rw [finSigmaEquiv_symm_val, finSigmaEquiv_symm_val]
  have h1 : prefSum f p.1.val + p.2.val < prefSum f (p.1.val + 1) := by
    rw [prefSum_succ f p.1.val p.1.isLt]; exact Nat.add_lt_add_left p.2.isLt _
  have h2 : prefSum f (p.1.val + 1) ≤ prefSum f q.1.val := prefSum_mono f h
  omega

lemma finSigmaEquiv_symm_lt_same {k : ℕ} (f : Fin k → ℕ) (i : Fin k)
    {a b : Fin (f i)} (h : a < b) :
    (finSigmaEquiv f).symm ⟨i, a⟩ < (finSigmaEquiv f).symm ⟨i, b⟩ := by
  change ((finSigmaEquiv f).symm ⟨i, a⟩).val < ((finSigmaEquiv f).symm ⟨i, b⟩).val
  rw [finSigmaEquiv_symm_val, finSigmaEquiv_symm_val]
  exact Nat.add_lt_add_left h _


structure Staircase (m : ℕ) (sizes : Fin m → ℕ) where
  forests : (r : Fin m) → { F : PlaneForest // F.size = sizes r }
  words : (r : Fin (m - 1)) → List Bool
  words_adm : ∀ r : Fin (m - 1),
    if r.val % 2 = 0 then
      Admissible (forests ⟨r.val, by omega⟩).1 (forests ⟨r.val + 1, by omega⟩).1 (words r)
    else
      Admissible (forests ⟨r.val + 1, by omega⟩).1.mirror (forests ⟨r.val, by omega⟩).1.mirror (words r)

def sizeOpt {m : ℕ} (sizes : Fin m → ℕ) (r : ℕ) : ℕ :=
  if h : r < m then sizes ⟨r, h⟩ else 0

abbrev colWidth {m : ℕ} (sizes : Fin m → ℕ) (j : Fin ((m + 1) / 2)) : ℕ :=
  sizeOpt sizes (2 * j.val) + sizeOpt sizes (2 * j.val + 1)

def rowWidthTop {m : ℕ} (sizes : Fin m → ℕ) (r : ℕ) : ℕ :=
  if r = 0 then sizeOpt sizes 0
  else sizeOpt sizes (2 * r - 1) + sizeOpt sizes (2 * r)

abbrev rowWidthRev {m : ℕ} (sizes : Fin m → ℕ) (q : Fin (m / 2 + 1)) : ℕ :=
  rowWidthTop sizes (m / 2 - q.val)

lemma sum_sizes_eq_range_sizeOpt {m : ℕ} (sizes : Fin m → ℕ) :
    ∑ r : Fin m, sizes r = ∑ r ∈ Finset.range m, sizeOpt sizes r := by
  rw [← Fin.sum_univ_eq_sum_range (sizeOpt sizes)]
  apply Finset.sum_congr rfl
  intro r _
  simp [sizeOpt, r.isLt]

lemma sum_colWidth_eq {m : ℕ} (sizes : Fin m → ℕ) :
    ∑ j : Fin ((m + 1) / 2), colWidth sizes j = ∑ r : Fin m, sizes r := by
  have haux : ∀ k : ℕ, ∑ j ∈ Finset.range k, (sizeOpt sizes (2 * j) + sizeOpt sizes (2 * j + 1)) =
      ∑ r ∈ Finset.range (2 * k), sizeOpt sizes r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  unfold colWidth
  rw [Fin.sum_univ_eq_sum_range (fun j => sizeOpt sizes (2 * j) + sizeOpt sizes (2 * j + 1)),
      haux ((m + 1) / 2), sum_sizes_eq_range_sizeOpt]
  have hge : m ≤ 2 * ((m + 1) / 2) := by omega
  symm
  apply Finset.sum_subset (Finset.range_mono hge)
  intro r _ hr
  simp only [Finset.mem_range, not_lt] at hr
  simp [sizeOpt, show ¬ r < m by omega]

lemma sum_rowWidthRev_eq {m : ℕ} (sizes : Fin m → ℕ) :
    ∑ q : Fin (m / 2 + 1), rowWidthRev sizes q = ∑ r : Fin m, sizes r := by
  let rev : Fin (m / 2 + 1) ≃ Fin (m / 2 + 1) :=
    { toFun := fun q => ⟨m / 2 - q.val, by omega⟩
      invFun := fun q => ⟨m / 2 - q.val, by omega⟩
      left_inv := fun q => by ext; dsimp; omega
      right_inv := fun q => by ext; dsimp; omega }
  have hrev : ∑ q : Fin (m / 2 + 1), rowWidthRev sizes q =
      ∑ r : Fin (m / 2 + 1), rowWidthTop sizes r.val := by
    rw [← Equiv.sum_comp rev (fun r : Fin (m / 2 + 1) => rowWidthTop sizes r.val)]
    rfl
  rw [hrev]
  have haux : ∀ k : ℕ, ∑ r ∈ Finset.range (k + 1), rowWidthTop sizes r =
      ∑ i ∈ Finset.range (2 * k + 1), sizeOpt sizes i := by
    intro k
    induction k with
    | zero => simp [rowWidthTop]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hrw : rowWidthTop sizes (k + 1) = sizeOpt sizes (2 * k + 1) + sizeOpt sizes (2 * k + 2) := by
        simp only [rowWidthTop, Nat.succ_ne_zero, ↓reduceIte]
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h1, h2]
      rw [hrw]
      have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      conv_rhs => rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  rw [Fin.sum_univ_eq_sum_range (fun r => rowWidthTop sizes r), haux (m / 2), sum_sizes_eq_range_sizeOpt]
  have hge : m ≤ 2 * (m / 2) + 1 := by omega
  symm
  apply Finset.sum_subset (Finset.range_mono hge)
  intro r _ hr
  simp only [Finset.mem_range, not_lt] at hr
  simp [sizeOpt, show ¬ r < m by omega]

def colWord {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (j : Fin ((m + 1) / 2)) : List Bool :=
  if h : 2 * j.val + 1 < m then
    S.words ⟨2 * j.val, by omega⟩
  else
    List.replicate (sizeOpt sizes (2 * j.val)) true

lemma colWord_count_true {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (j : Fin ((m + 1) / 2)) :
    (colWord S j).count true = sizeOpt sizes (2 * j.val) := by
  unfold colWord
  by_cases h : 2 * j.val + 1 < m
  · simp only [h, ↓reduceDIte]
    have hadm := S.words_adm ⟨2 * j.val, by omega⟩
    have hev : (2 * j.val) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at hadm
    have hlt : 2 * j.val < m := by omega
    simp only [sizeOpt, hlt, ↓reduceDIte]
    exact hadm.1.trans (S.forests ⟨2 * j.val, hlt⟩).2
  · simp [h]

lemma colWord_count_false {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (j : Fin ((m + 1) / 2)) :
    (colWord S j).count false = sizeOpt sizes (2 * j.val + 1) := by
  unfold colWord
  by_cases h : 2 * j.val + 1 < m
  · simp only [h, ↓reduceDIte]
    have hadm := S.words_adm ⟨2 * j.val, by omega⟩
    have hev : (2 * j.val) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at hadm
    simp only [sizeOpt, h, ↓reduceDIte]
    exact hadm.2.1.trans (S.forests ⟨2 * j.val + 1, h⟩).2
  · simp [h, sizeOpt, List.count_replicate]

def rowWordTop {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (r : ℕ) : List Bool :=
  if hr : r = 0 then
    List.replicate (sizeOpt sizes 0) true
  else if h : 2 * r < m then
    S.words ⟨2 * r - 1, by omega⟩
  else
    List.replicate (sizeOpt sizes (2 * r - 1)) false

lemma rowWordTop_count_true {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (r : ℕ) (hr : 0 < r) :
    (rowWordTop S r).count true = sizeOpt sizes (2 * r) := by
  have hne : r ≠ 0 := by omega
  unfold rowWordTop
  simp only [hne, ↓reduceDIte]
  by_cases h : 2 * r < m
  · simp only [h, ↓reduceDIte]
    have hadm := S.words_adm ⟨2 * r - 1, by omega⟩
    have hodd : ¬ (2 * r - 1) % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte] at hadm
    have hidx : 2 * r - 1 + 1 = 2 * r := by omega
    simp only [sizeOpt, h, ↓reduceDIte]
    have h1 := hadm.1
    rw [PlaneForest.size_mirror] at h1
    have heq : (⟨2 * r - 1 + 1, by omega⟩ : Fin m) = ⟨2 * r, h⟩ := by ext; exact hidx
    rw [heq] at h1
    exact h1.trans (S.forests ⟨2 * r, h⟩).2
  · simp [h, sizeOpt, List.count_replicate]

lemma rowWordTop_count_false {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (r : ℕ) (hr : 0 < r) :
    (rowWordTop S r).count false = sizeOpt sizes (2 * r - 1) := by
  have hne : r ≠ 0 := by omega
  unfold rowWordTop
  simp only [hne, ↓reduceDIte]
  by_cases h : 2 * r < m
  · simp only [h, ↓reduceDIte]
    have hadm := S.words_adm ⟨2 * r - 1, by omega⟩
    have hodd : ¬ (2 * r - 1) % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte] at hadm
    have hlt : 2 * r - 1 < m := by omega
    simp only [sizeOpt, hlt, ↓reduceDIte]
    have h1 := hadm.2.1
    rw [PlaneForest.size_mirror] at h1
    exact h1.trans (S.forests ⟨2 * r - 1, hlt⟩).2
  · simp [h]


lemma sigma_fin_eq {α : Type*} {f : α → ℕ} {x y : α} (h : x = y) {a : Fin (f x)} {b : Fin (f y)}
    (hv : a.val = b.val) : (⟨x, a⟩ : (i : α) × Fin (f i)) = ⟨y, b⟩ := by
  subst h
  exact congrArg (Sigma.mk x) (Fin.ext hv)

lemma sigma_sum_inl_eq {α : Type*} {f g : α → ℕ} {x y : α} (h : x = y)
    {a : Fin (f x)} {b : Fin (f y)} (hv : a.val = b.val) :
    (⟨x, Sum.inl a⟩ : (i : α) × (Fin (f i) ⊕ Fin (g i))) = ⟨y, Sum.inl b⟩ := by
  subst h
  exact congrArg (fun t => (⟨x, Sum.inl t⟩ : (i : α) × (Fin (f i) ⊕ Fin (g i)))) (Fin.ext hv)

lemma sigma_sum_inr_eq {α : Type*} {f g : α → ℕ} {x y : α} (h : x = y)
    {a : Fin (g x)} {b : Fin (g y)} (hv : a.val = b.val) :
    (⟨x, Sum.inr a⟩ : (i : α) × (Fin (f i) ⊕ Fin (g i))) = ⟨y, Sum.inr b⟩ := by
  subst h
  exact congrArg (fun t => (⟨x, Sum.inr t⟩ : (i : α) × (Fin (f i) ⊕ Fin (g i)))) (Fin.ext hv)

def colCellToFun {m : ℕ} (sizes : Fin m → ℕ)
    (p : (j : Fin ((m + 1) / 2)) × (Fin (sizeOpt sizes (2 * j.val)) ⊕ Fin (sizeOpt sizes (2 * j.val + 1)))) :
    (c : Fin m) × Fin (sizes c) :=
  match p.2 with
  | Sum.inl a =>
    have hlt : 2 * p.1.val < m := by
      by_contra hge; have := a.isLt; simp [sizeOpt, hge] at this
    ⟨⟨2 * p.1.val, hlt⟩, ⟨a.val, by have := a.isLt; simp only [sizeOpt, hlt, ↓reduceDIte] at this; exact this⟩⟩
  | Sum.inr b =>
    have hlt : 2 * p.1.val + 1 < m := by
      by_contra hge; have := b.isLt; simp [sizeOpt, hge] at this
    ⟨⟨2 * p.1.val + 1, hlt⟩, ⟨b.val, by have := b.isLt; simp only [sizeOpt, hlt, ↓reduceDIte] at this; exact this⟩⟩

def colCellEquiv {m : ℕ} (sizes : Fin m → ℕ) :
    ((j : Fin ((m + 1) / 2)) × (Fin (sizeOpt sizes (2 * j.val)) ⊕ Fin (sizeOpt sizes (2 * j.val + 1)))) ≃
      ((c : Fin m) × Fin (sizes c)) where
  toFun := colCellToFun sizes
  invFun cp :=
    if hev : cp.1.val % 2 = 0 then
      ⟨⟨cp.1.val / 2, by omega⟩, Sum.inl ⟨cp.2.val, by
        have hlt : 2 * (cp.1.val / 2) < m := by omega
        simp only [sizeOpt, hlt, ↓reduceDIte]
        have heq : (⟨2 * (cp.1.val / 2), hlt⟩ : Fin m) = cp.1 := by ext; dsimp; omega
        rw [heq]; exact cp.2.isLt⟩⟩
    else
      ⟨⟨cp.1.val / 2, by omega⟩, Sum.inr ⟨cp.2.val, by
        have hlt : 2 * (cp.1.val / 2) + 1 < m := by omega
        simp only [sizeOpt, hlt, ↓reduceDIte]
        have heq : (⟨2 * (cp.1.val / 2) + 1, hlt⟩ : Fin m) = cp.1 := by ext; dsimp; omega
        rw [heq]; exact cp.2.isLt⟩⟩
  left_inv p := by
    rcases p with ⟨j, s⟩
    cases s with
    | inl a =>
      dsimp only [colCellToFun]
      have hev : (2 * j.val) % 2 = 0 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hev)]
      exact sigma_sum_inl_eq (f := fun i : Fin ((m + 1) / 2) => sizeOpt sizes (2 * i.val))
        (g := fun i : Fin ((m + 1) / 2) => sizeOpt sizes (2 * i.val + 1)) (by ext; dsimp; omega) rfl
    | inr b =>
      dsimp only [colCellToFun]
      have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hodd)]
      exact sigma_sum_inr_eq (f := fun i : Fin ((m + 1) / 2) => sizeOpt sizes (2 * i.val))
        (g := fun i : Fin ((m + 1) / 2) => sizeOpt sizes (2 * i.val + 1)) (by ext; dsimp; omega) rfl
  right_inv cp := by
    rcases cp with ⟨c, idx⟩
    dsimp only
    by_cases hev : c.val % 2 = 0
    · rw [dite_eq_left_of_eq_true (eq_true hev)]
      dsimp only [colCellToFun]
      exact sigma_fin_eq (by ext; dsimp; omega) rfl
    · rw [dite_eq_right_of_eq_false (eq_false hev)]
      dsimp only [colCellToFun]
      exact sigma_fin_eq (by ext; dsimp; omega) rfl

def posEquiv {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) :
    Fin (∑ r : Fin m, sizes r) ≃ (c : Fin m) × Fin (sizes c) :=
  (finCongr (sum_colWidth_eq sizes).symm).trans
    ((finSigmaEquiv (colWidth sizes)).trans
      ((Equiv.sigmaCongrRight fun j =>
        splitByWord (colWord S j) (colWord_count_true S j) (colWord_count_false S j)).trans
        (colCellEquiv sizes)))

def RowSlot {m : ℕ} (sizes : Fin m → ℕ) (q : Fin (m / 2 + 1)) : Type :=
  if m / 2 - q.val = 0 then Fin (sizeOpt sizes 0)
  else Fin (sizeOpt sizes (2 * (m / 2 - q.val))) ⊕ Fin (sizeOpt sizes (2 * (m / 2 - q.val) - 1))

def rowSplitEquiv {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) (q : Fin (m / 2 + 1)) :
    Fin (rowWidthRev sizes q) ≃ RowSlot sizes q :=
  if hr : m / 2 - q.val = 0 then
    have hkw : rowWidthRev sizes q = sizeOpt sizes 0 := by simp [rowWidthRev, rowWidthTop, hr]
    (finCongr hkw).trans (Equiv.cast (by simp [RowSlot, hr]))
  else
    have hrpos : 0 < m / 2 - q.val := by omega
    have hkw : rowWidthRev sizes q = sizeOpt sizes (2 * (m / 2 - q.val)) + sizeOpt sizes (2 * (m / 2 - q.val) - 1) := by
      simp [rowWidthRev, rowWidthTop, hr, add_comm]
    (finCongr hkw).trans
      ((splitByWord (rowWordTop S (m / 2 - q.val))
          (rowWordTop_count_true S _ hrpos) (rowWordTop_count_false S _ hrpos)).trans
        (Equiv.cast (by simp [RowSlot, hr])))

def rowCellToFun {m : ℕ} (sizes : Fin m → ℕ)
    (p : (q : Fin (m / 2 + 1)) × RowSlot sizes q) : (c : Fin m) × Fin (sizes c) :=
  if hr : m / 2 - p.1.val = 0 then
    let a : Fin (sizeOpt sizes 0) := cast (by simp [RowSlot, hr]) p.2
    have h0 : 0 < m := by by_contra hge; have := a.isLt; simp [sizeOpt, hge] at this
    ⟨⟨0, h0⟩, ⟨a.val, by have := a.isLt; simp only [sizeOpt, h0, ↓reduceDIte] at this; exact this⟩⟩
  else
    let s : Fin (sizeOpt sizes (2 * (m / 2 - p.1.val))) ⊕ Fin (sizeOpt sizes (2 * (m / 2 - p.1.val) - 1)) :=
      cast (by simp [RowSlot, hr]) p.2
    match s with
    | Sum.inl a =>
      have hlt : 2 * (m / 2 - p.1.val) < m := by by_contra hge; have := a.isLt; simp [sizeOpt, hge] at this
      ⟨⟨2 * (m / 2 - p.1.val), hlt⟩, ⟨a.val, by have := a.isLt; simp only [sizeOpt, hlt, ↓reduceDIte] at this; exact this⟩⟩
    | Sum.inr b =>
      have hlt : 2 * (m / 2 - p.1.val) - 1 < m := by by_contra hge; have := b.isLt; simp [sizeOpt, hge] at this
      ⟨⟨2 * (m / 2 - p.1.val) - 1, hlt⟩, ⟨b.val, by have := b.isLt; simp only [sizeOpt, hlt, ↓reduceDIte] at this; exact this⟩⟩

def rowCellEquiv {m : ℕ} (sizes : Fin m → ℕ) :
    ((q : Fin (m / 2 + 1)) × RowSlot sizes q) ≃ ((c : Fin m) × Fin (sizes c)) where
  toFun := rowCellToFun sizes
  invFun cp :=
    if hr : (cp.1.val + 1) / 2 = 0 then
      have hr' : m / 2 - (m / 2 - (cp.1.val + 1) / 2) = 0 := by omega
      have hc0 : cp.1.val = 0 := by omega
      ⟨⟨m / 2 - (cp.1.val + 1) / 2, by omega⟩,
        cast (by simp [RowSlot, hr']) (⟨cp.2.val, by
          have hm0 : 0 < m := by omega
          simp only [sizeOpt, hm0, ↓reduceDIte]
          have heq : (⟨0, hm0⟩ : Fin m) = cp.1 := by ext; exact hc0.symm
          rw [heq]; exact cp.2.isLt⟩ : Fin (sizeOpt sizes 0))⟩
    else
      have hr' : m / 2 - (m / 2 - (cp.1.val + 1) / 2) ≠ 0 := by omega
      ⟨⟨m / 2 - (cp.1.val + 1) / 2, by omega⟩,
        cast (by simp [RowSlot, hr'])
          (if hev : cp.1.val % 2 = 0 then
            (Sum.inl ⟨cp.2.val, by
              have hlt : 2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)) < m := by omega
              simp only [sizeOpt, hlt, ↓reduceDIte]
              have heq : (⟨2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)), hlt⟩ : Fin m) = cp.1 := by ext; dsimp; omega
              rw [heq]; exact cp.2.isLt⟩ :
              Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)))) ⊕
              Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)) - 1)))
          else
            Sum.inr ⟨cp.2.val, by
              have hlt : 2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)) - 1 < m := by omega
              simp only [sizeOpt, hlt, ↓reduceDIte]
              have heq : (⟨2 * (m / 2 - (m / 2 - (cp.1.val + 1) / 2)) - 1, hlt⟩ : Fin m) = cp.1 := by ext; dsimp; omega
              rw [heq]; exact cp.2.isLt⟩)⟩
  left_inv p := by
    rcases p with ⟨q, slot⟩
    dsimp only [rowCellToFun]
    have hsigma_cast : ∀ (q₁ q₂ : Fin (m / 2 + 1)) (hq : q₁ = q₂) (x₁ : RowSlot sizes q₁) (x₂ : RowSlot sizes q₂),
        HEq x₁ x₂ → (⟨q₁, x₁⟩ : (i : Fin (m / 2 + 1)) × RowSlot sizes i) = ⟨q₂, x₂⟩ := by
      intro _ _ h _ _ hh; subst h; exact congrArg (Sigma.mk _) (eq_of_heq hh)
    by_cases hr : m / 2 - q.val = 0
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      have hr0 : (0 + 1) / 2 = 0 := rfl
      rw [dite_eq_left_of_eq_true (eq_true hr0)]
      have hq : (⟨m / 2 - (0 + 1) / 2, by omega⟩ : Fin (m / 2 + 1)) = q := by ext; dsimp; omega
      refine hsigma_cast _ _ hq _ _ ?_
      refine HEq.trans (cast_heq _ _) ?_
      exact HEq.trans (by rfl) (cast_heq _ _)
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      set s : Fin (sizeOpt sizes (2 * (m / 2 - q.val))) ⊕ Fin (sizeOpt sizes (2 * (m / 2 - q.val) - 1)) :=
        cast (by simp [RowSlot, hr]) slot
      have hs_heq : HEq s slot := cast_heq _ _
      cases hs : s with
      | inl a =>
        have hr_ne : ¬ (2 * (m / 2 - q.val) + 1) / 2 = 0 := by omega
        have hev : (2 * (m / 2 - q.val)) % 2 = 0 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hr_ne), dite_eq_left_of_eq_true (eq_true hev)]
        have hq : (⟨m / 2 - (2 * (m / 2 - q.val) + 1) / 2, by omega⟩ : Fin (m / 2 + 1)) = q := by
          ext; dsimp; omega
        refine hsigma_cast _ _ hq _ _ ?_
        refine HEq.trans (cast_heq _ _) ?_
        have hsum_heq : HEq (Sum.inl ⟨a.val, by
              have hlt : 2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) + 1) / 2)) < m := by
                have := a.isLt; by_contra hge; simp [sizeOpt, show ¬ 2 * (m / 2 - q.val) < m by omega] at this
              simp only [sizeOpt, hlt, ↓reduceDIte]
              have heq : (⟨2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) + 1) / 2)), hlt⟩ : Fin m) =
                  ⟨2 * (m / 2 - q.val), by omega⟩ := by ext; dsimp; omega
              rw [heq]; have := a.isLt; simp only [sizeOpt, show 2 * (m / 2 - q.val) < m by omega, ↓reduceDIte] at this; exact this⟩ :
            Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) + 1) / 2)))) ⊕
            Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) + 1) / 2)) - 1)))
            (Sum.inl a : Fin (sizeOpt sizes (2 * (m / 2 - q.val))) ⊕ Fin (sizeOpt sizes (2 * (m / 2 - q.val) - 1))) := by
          have h1 : m / 2 - (m / 2 - (2 * (m / 2 - q.val) + 1) / 2) = m / 2 - q.val := by omega
          have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (u₁ : Fin (sizeOpt sizes (2 * k₁))) (u₂ : Fin (sizeOpt sizes (2 * k₂))),
              u₁.val = u₂.val → HEq (Sum.inl u₁ : Fin (sizeOpt sizes (2 * k₁)) ⊕ Fin (sizeOpt sizes (2 * k₁ - 1)))
                (Sum.inl u₂ : Fin (sizeOpt sizes (2 * k₂)) ⊕ Fin (sizeOpt sizes (2 * k₂ - 1))) := by
            intro _ _ hk _ _ hv; subst hk; congr 1; exact Fin.ext hv
          exact hgen _ _ h1 _ _ rfl
        exact hsum_heq.trans (hs ▸ hs_heq)
      | inr b =>
        have hr_ne : ¬ (2 * (m / 2 - q.val) - 1 + 1) / 2 = 0 := by omega
        have hodd : ¬ (2 * (m / 2 - q.val) - 1) % 2 = 0 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hr_ne), dite_eq_right_of_eq_false (eq_false hodd)]
        have hq : (⟨m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2, by omega⟩ : Fin (m / 2 + 1)) = q := by
          ext; dsimp; omega
        refine hsigma_cast _ _ hq _ _ ?_
        refine HEq.trans (cast_heq _ _) ?_
        have hsum_heq : HEq (Sum.inr ⟨b.val, by
              have hlt : 2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2)) - 1 < m := by
                have := b.isLt; by_contra hge; simp [sizeOpt, show ¬ 2 * (m / 2 - q.val) - 1 < m by omega] at this
              simp only [sizeOpt, hlt, ↓reduceDIte]
              have heq : (⟨2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2)) - 1, hlt⟩ : Fin m) =
                  ⟨2 * (m / 2 - q.val) - 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]; have := b.isLt; simp only [sizeOpt, show 2 * (m / 2 - q.val) - 1 < m by omega, ↓reduceDIte] at this; exact this⟩ :
            Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2)))) ⊕
            Fin (sizeOpt sizes (2 * (m / 2 - (m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2)) - 1)))
            (Sum.inr b : Fin (sizeOpt sizes (2 * (m / 2 - q.val))) ⊕ Fin (sizeOpt sizes (2 * (m / 2 - q.val) - 1))) := by
          have h1 : m / 2 - (m / 2 - (2 * (m / 2 - q.val) - 1 + 1) / 2) = m / 2 - q.val := by omega
          have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (u₁ : Fin (sizeOpt sizes (2 * k₁ - 1))) (u₂ : Fin (sizeOpt sizes (2 * k₂ - 1))),
              u₁.val = u₂.val → HEq (Sum.inr u₁ : Fin (sizeOpt sizes (2 * k₁)) ⊕ Fin (sizeOpt sizes (2 * k₁ - 1)))
                (Sum.inr u₂ : Fin (sizeOpt sizes (2 * k₂)) ⊕ Fin (sizeOpt sizes (2 * k₂ - 1))) := by
            intro _ _ hk _ _ hv; subst hk; congr 1; exact Fin.ext hv
          exact hgen _ _ h1 _ _ rfl
        exact hsum_heq.trans (hs ▸ hs_heq)
  right_inv cp := by
    rcases cp with ⟨c, idx⟩
    dsimp only
    by_cases hr : (c.val + 1) / 2 = 0
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [rowCellToFun]
      have hr' : m / 2 - (m / 2 - (c.val + 1) / 2) = 0 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hr')]
      simp only [cast_cast, cast_eq]
      exact sigma_fin_eq (by ext; dsimp; omega) rfl
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      dsimp only [rowCellToFun]
      have hr' : ¬ m / 2 - (m / 2 - (c.val + 1) / 2) = 0 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hr')]
      simp only [cast_cast, cast_eq]
      by_cases hev : c.val % 2 = 0
      · rw [dite_eq_left_of_eq_true (eq_true hev)]
        exact sigma_fin_eq (by ext; dsimp; omega) rfl
      · rw [dite_eq_right_of_eq_false (eq_false hev)]
        exact sigma_fin_eq (by ext; dsimp; omega) rfl

def valEquiv {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) :
    Fin (∑ r : Fin m, sizes r) ≃ (c : Fin m) × Fin (sizes c) :=
  (finCongr (sum_rowWidthRev_eq sizes).symm).trans
    ((finSigmaEquiv (rowWidthRev sizes)).trans
      ((Equiv.sigmaCongrRight fun q => rowSplitEquiv S q).trans
        (rowCellEquiv sizes)))

def cellPermEquiv {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) :
    ((c : Fin m) × Fin (sizes c)) ≃ ((c : Fin m) × Fin (sizes c)) :=
  Equiv.sigmaCongrRight fun c =>
    let perm : Equiv.Perm (Fin (S.forests c).1.size) :=
      if c.val % 2 = 0 then sigmaF (S.forests c).1 else tauF (S.forests c).1
    (finCongr (S.forests c).2).symm.trans (perm.trans (finCongr (S.forests c).2))

def staircasePerm {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) :
    Equiv.Perm (Fin (∑ r : Fin m, sizes r)) :=
  (posEquiv S).trans ((cellPermEquiv S).trans (valEquiv S).symm)


lemma posEquiv_symm_fst {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (cp : (c : Fin m) × Fin (sizes c)) :
    (finSigmaEquiv (colWidth sizes) (((posEquiv S).symm cp).cast (sum_colWidth_eq sizes).symm)).1.val = cp.1.val / 2 := by
  simp only [posEquiv, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.apply_symm_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  unfold colCellEquiv
  dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
  by_cases hev : cp.1.val % 2 = 0 <;> simp [hev]

lemma valEquiv_symm_fst {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (cp : (c : Fin m) × Fin (sizes c)) :
    (finSigmaEquiv (rowWidthRev sizes) (((valEquiv S).symm cp).cast (sum_rowWidthRev_eq sizes).symm)).1.val =
      m / 2 - (cp.1.val + 1) / 2 := by
  simp only [valEquiv, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.apply_symm_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  unfold rowCellEquiv
  dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
  by_cases hr : (cp.1.val + 1) / 2 = 0 <;> simp [hr]

lemma posEquiv_col_lt {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    {p₁ p₂ : Fin (∑ r : Fin m, sizes r)}
    (hcol : (posEquiv S p₁).1.val / 2 < (posEquiv S p₂).1.val / 2) :
    p₁ < p₂ := by
  have h1 := posEquiv_symm_fst S (posEquiv S p₁)
  have h2 := posEquiv_symm_fst S (posEquiv S p₂)
  rw [Equiv.symm_apply_apply] at h1 h2
  have hlt_blk : (finSigmaEquiv (colWidth sizes) (p₁.cast (sum_colWidth_eq sizes).symm)).1 <
      (finSigmaEquiv (colWidth sizes) (p₂.cast (sum_colWidth_eq sizes).symm)).1 := by
    refine Fin.lt_def.mpr ?_
    rw [h1, h2]; exact hcol
  have hsym := finSigmaEquiv_symm_lt_of_fst_lt (colWidth sizes) hlt_blk
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hsym
  exact hsym

lemma valEquiv_row_lt {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    {v₁ v₂ : Fin (∑ r : Fin m, sizes r)}
    (hrow : ((valEquiv S v₁).1.val + 1) / 2 < ((valEquiv S v₂).1.val + 1) / 2) :
    v₂ < v₁ := by
  have h1 := valEquiv_symm_fst S (valEquiv S v₁)
  have h2 := valEquiv_symm_fst S (valEquiv S v₂)
  rw [Equiv.symm_apply_apply] at h1 h2
  have hlt2 := (valEquiv S v₂).1.isLt
  have hlt_blk : (finSigmaEquiv (rowWidthRev sizes) (v₂.cast (sum_rowWidthRev_eq sizes).symm)).1 <
      (finSigmaEquiv (rowWidthRev sizes) (v₁.cast (sum_rowWidthRev_eq sizes).symm)).1 := by
    refine Fin.lt_def.mpr ?_
    rw [h1, h2]; omega
  have hsym := finSigmaEquiv_symm_lt_of_fst_lt (rowWidthRev sizes) hlt_blk
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hsym
  exact hsym

lemma posEquiv_symm_mono_same_cell {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (c : Fin m) {u v : Fin (sizes c)} (huv : u < v) :
    (posEquiv S).symm ⟨c, u⟩ < (posEquiv S).symm ⟨c, v⟩ := by
  simp only [posEquiv, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_lt_cast]
  unfold colCellEquiv
  dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  set j : Fin ((m + 1) / 2) := ⟨c.val / 2, by omega⟩
  by_cases hev : c.val % 2 = 0
  · simp only [hev, ↓reduceDIte]
    apply finSigmaEquiv_symm_lt_same
    change nthPos true (colWord S j) u.val < nthPos true (colWord S j) v.val
    apply nthPos_strictMono true (colWord S j) huv
    rw [colWord_count_true]
    have hlt : 2 * j.val < m := by simp [j]; omega
    simp only [sizeOpt, hlt, ↓reduceDIte]
    have heq : (⟨2 * j.val, hlt⟩ : Fin m) = c := by ext; simp [j]; omega
    rw [heq]; exact v.isLt
  · simp only [hev, ↓reduceDIte]
    apply finSigmaEquiv_symm_lt_same
    change nthPos false (colWord S j) u.val < nthPos false (colWord S j) v.val
    apply nthPos_strictMono false (colWord S j) huv
    rw [colWord_count_false]
    have hlt : 2 * j.val + 1 < m := by simp [j]; omega
    simp only [sizeOpt, hlt, ↓reduceDIte]
    have heq : (⟨2 * j.val + 1, hlt⟩ : Fin m) = c := by ext; simp [j]; omega
    rw [heq]; exact v.isLt

lemma valEquiv_symm_mono_same_cell {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (c : Fin m) {u v : Fin (sizes c)} (huv : u < v) :
    (valEquiv S).symm ⟨c, u⟩ < (valEquiv S).symm ⟨c, v⟩ := by
  simp only [valEquiv, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_lt_cast]
  unfold rowCellEquiv
  dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.sigmaCongrRight_symm]
  by_cases hr : (c.val + 1) / 2 = 0
  · rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)]
    simp only [Equiv.sigmaCongrRight_apply]
    apply finSigmaEquiv_symm_lt_same
    unfold rowSplitEquiv
    have hr' : m / 2 - (m / 2 - (c.val + 1) / 2) = 0 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hr')]
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_lt_cast,
      Equiv.cast, Equiv.symm_mk, Equiv.coe_fn_mk, cast_cast, cast_eq]
    exact huv
  · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr)]
    simp only [Equiv.sigmaCongrRight_apply]
    apply finSigmaEquiv_symm_lt_same
    unfold rowSplitEquiv
    have hr' : ¬ m / 2 - (m / 2 - (c.val + 1) / 2) = 0 := by omega
    have hrpos : 0 < m / 2 - (m / 2 - (c.val + 1) / 2) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hr')]
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_lt_cast,
      Equiv.cast, Equiv.symm_mk, Equiv.coe_fn_mk, cast_cast, cast_eq]
    by_cases hev : c.val % 2 = 0
    · rw [dite_eq_left_of_eq_true (eq_true hev), dite_eq_left_of_eq_true (eq_true hev)]
      change nthPos true (rowWordTop S (m / 2 - (m / 2 - (c.val + 1) / 2))) u.val <
        nthPos true (rowWordTop S (m / 2 - (m / 2 - (c.val + 1) / 2))) v.val
      apply nthPos_strictMono true _ huv
      rw [rowWordTop_count_true S _ hrpos]
      have hlt : 2 * (m / 2 - (m / 2 - (c.val + 1) / 2)) < m := by omega
      simp only [sizeOpt, hlt, ↓reduceDIte]
      have heq : (⟨2 * (m / 2 - (m / 2 - (c.val + 1) / 2)), hlt⟩ : Fin m) = c := by ext; dsimp; omega
      rw [heq]; exact v.isLt
    · rw [dite_eq_right_of_eq_false (eq_false hev), dite_eq_right_of_eq_false (eq_false hev)]
      change nthPos false (rowWordTop S (m / 2 - (m / 2 - (c.val + 1) / 2))) u.val <
        nthPos false (rowWordTop S (m / 2 - (m / 2 - (c.val + 1) / 2))) v.val
      apply nthPos_strictMono false _ huv
      rw [rowWordTop_count_false S _ hrpos]
      have hlt : 2 * (m / 2 - (m / 2 - (c.val + 1) / 2)) - 1 < m := by omega
      simp only [sizeOpt, hlt, ↓reduceDIte]
      have heq : (⟨2 * (m / 2 - (m / 2 - (c.val + 1) / 2)) - 1, hlt⟩ : Fin m) = c := by ext; dsimp; omega
      rw [heq]; exact v.isLt

lemma posEquiv_symm_lt_iff_same_cell {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (c : Fin m) (u v : Fin (sizes c)) :
    (posEquiv S).symm ⟨c, u⟩ < (posEquiv S).symm ⟨c, v⟩ ↔ u < v := by
  constructor
  · intro hlt
    rcases lt_trichotomy u v with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (posEquiv_symm_mono_same_cell S c h)) (lt_irrefl _)
  · exact posEquiv_symm_mono_same_cell S c

lemma valEquiv_symm_lt_iff_same_cell {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (c : Fin m) (u v : Fin (sizes c)) :
    (valEquiv S).symm ⟨c, u⟩ < (valEquiv S).symm ⟨c, v⟩ ↔ u < v := by
  constructor
  · intro hlt
    rcases lt_trichotomy u v with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (valEquiv_symm_mono_same_cell S c h)) (lt_irrefl _)
  · exact valEquiv_symm_mono_same_cell S c

lemma staircasePerm_cell {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes)
    (p : Fin (∑ r : Fin m, sizes r)) :
    (valEquiv S (staircasePerm S p)).1 = (posEquiv S p).1 := by
  simp [staircasePerm, cellPermEquiv]

theorem staircasePerm_avoids1324 {m : ℕ} {sizes : Fin m → ℕ} (S : Staircase m sizes) :
    Avoids1324 (staircasePerm S) := by
  intro p₁ p₂ p₃ p₄ h12 h23 h34 ⟨hv13, hv32, hv24⟩
  set π := staircasePerm S
  set c₁ := (posEquiv S p₁).1.val
  set c₂ := (posEquiv S p₂).1.val
  set c₃ := (posEquiv S p₃).1.val
  set c₄ := (posEquiv S p₄).1.val
  have hinv_pair : ∀ x y : Fin (∑ r : Fin m, sizes r),
      (posEquiv S x).1.val + 2 ≤ (posEquiv S y).1.val → x < y ∧ π y < π x := by
    intro x y hxy
    have hcol : (posEquiv S x).1.val / 2 < (posEquiv S y).1.val / 2 := by omega
    have hrow : ((valEquiv S (π x)).1.val + 1) / 2 < ((valEquiv S (π y)).1.val + 1) / 2 := by
      rw [staircasePerm_cell, staircasePerm_cell]; omega
    exact ⟨posEquiv_col_lt S hcol, valEquiv_row_lt S hrow⟩
  have hclose : ∀ x y : Fin (∑ r : Fin m, sizes r), x < y → π x < π y →
      (posEquiv S x).1.val ≤ (posEquiv S y).1.val + 1 ∧ (posEquiv S y).1.val ≤ (posEquiv S x).1.val + 1 := by
    intro x y hxy hvxy
    constructor
    · by_contra hgt
      have ⟨hyx, _⟩ := hinv_pair y x (by omega)
      exact absurd (lt_trans hxy hyx) (lt_irrefl _)
    · by_contra hgt
      have ⟨_, hvyx⟩ := hinv_pair x y (by omega)
      exact absurd (lt_trans hvxy hvyx) (lt_irrefl _)
  have hc12 := hclose p₁ p₂ h12 (lt_trans hv13 hv32)
  have hc13 := hclose p₁ p₃ (lt_trans h12 h23) hv13
  have hc14 := hclose p₁ p₄ (lt_trans h12 (lt_trans h23 h34)) (lt_trans hv13 (lt_trans hv32 hv24))
  have hc24 := hclose p₂ p₄ (lt_trans h23 h34) hv24
  have hc34 := hclose p₃ p₄ h34 (lt_trans hv32 hv24)
  have h23_close : c₂ ≤ c₃ + 1 ∧ c₃ ≤ c₂ + 1 := by
    constructor
    · by_contra hgt
      have ⟨h32, _⟩ := hinv_pair p₃ p₂ (by omega)
      exact absurd (lt_trans h23 h32) (lt_irrefl _)
    · by_contra hgt
      have hc3_eq : c₃ = c₂ + 2 := by omega
      have hc1_eq : c₁ = c₂ + 1 := by omega
      have hc4_eq : c₄ = c₂ + 1 := by omega
      by_cases hev : c₂ % 2 = 0
      · have hrow : ((valEquiv S (π p₂)).1.val + 1) / 2 < ((valEquiv S (π p₄)).1.val + 1) / 2 := by
          rw [staircasePerm_cell, staircasePerm_cell]; change (c₂ + 1) / 2 < (c₄ + 1) / 2; omega
        exact absurd (lt_trans hv24 (valEquiv_row_lt S hrow)) (lt_irrefl _)
      · have hcol : (posEquiv S p₂).1.val / 2 < (posEquiv S p₁).1.val / 2 := by
          change c₂ / 2 < c₁ / 2; omega
        exact absurd (lt_trans h12 (posEquiv_col_lt S hcol)) (lt_irrefl _)
  set c₀ : ℕ := min c₁ (min c₂ (min c₃ c₄))
  have hc0_lt : c₀ < m := by
    have := (posEquiv S p₁).1.isLt; have := (posEquiv S p₂).1.isLt
    have := (posEquiv S p₃).1.isLt; have := (posEquiv S p₄).1.isLt; omega
  have h_in_pair : ∀ x ∈ ({p₁, p₂, p₃, p₄} : Finset (Fin (∑ r : Fin m, sizes r))),
      (posEquiv S x).1.val = c₀ ∨ (posEquiv S x).1.val = c₀ + 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  by_cases hc0_ev : c₀ % 2 = 0
  ·
    let j : Fin ((m + 1) / 2) := ⟨c₀ / 2, by omega⟩
    have h2j : 2 * j.val = c₀ := by simp [j]; omega
    let T := (S.forests ⟨2 * j.val, by omega⟩).1
    let U := if h : 2 * j.val + 1 < m then (S.forests ⟨2 * j.val + 1, h⟩).1 else []
    have hadm : Admissible T U (colWord S j) := by
      unfold colWord
      by_cases h : 2 * j.val + 1 < m
      · simp only [h, ↓reduceDIte, U]
        have ha := S.words_adm ⟨2 * j.val, by omega⟩
        have : (2 * j.val) % 2 = 0 := by omega
        simpa [this, T] using ha
      · simp only [h, ↓reduceDIte, U]
        have hszT : sizeOpt sizes (2 * j.val) = T.size := by
          simp only [sizeOpt, show 2 * j.val < m by omega, ↓reduceDIte, T]
          exact (S.forests ⟨2 * j.val, by omega⟩).2.symm
        refine ⟨by simp [hszT], by simp [List.count_replicate], ?_⟩
        intro a₁ _ _ _ _ _ _ ha1 _ _ _ _
        simp [List.getElem_replicate] at ha1
    let w := colWord S j
    have hlenw : w.length = colWidth sizes j := by
      rw [length_eq_count_true_add_false, colWord_count_true, colWord_count_false]
    let posIdx : Fin w.length → Fin (∑ r : Fin m, sizes r) := fun a =>
      ((finSigmaEquiv (colWidth sizes)).symm ⟨j, a.cast hlenw⟩).cast (sum_colWidth_eq sizes)
    let Dom : Finset (Fin (∑ r : Fin m, sizes r)) :=
      Finset.univ.filter fun p => (posEquiv S p).1.val = c₀ ∨ (posEquiv S p).1.val = c₀ + 1
    have hmem_Dom : ∀ p ∈ Dom, ∃ a : Fin w.length, posIdx a = p := by
      intro p hp
      simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hj_eq : (finSigmaEquiv (colWidth sizes) (p.cast (sum_colWidth_eq sizes).symm)).1 = j := by
        have h1 := posEquiv_symm_fst S (posEquiv S p)
        rw [Equiv.symm_apply_apply] at h1
        ext; dsimp [j]; omega
      set jk := finSigmaEquiv (colWidth sizes) (p.cast (sum_colWidth_eq sizes).symm)
      refine ⟨jk.2.cast (by rw [hj_eq, hlenw]), ?_⟩
      ext; dsimp only [posIdx]
      have hpair : (⟨j, (jk.2.cast (by rw [hj_eq, hlenw])).cast hlenw⟩ :
          (i : Fin ((m + 1) / 2)) × Fin (colWidth sizes i)) = jk :=
        sigma_fin_eq hj_eq.symm rfl
      rw [hpair]
      have hinv := (finSigmaEquiv (colWidth sizes)).left_inv (p.cast (sum_colWidth_eq sizes).symm)
      exact (congrArg Fin.val hinv).trans (Fin.val_cast _ _)
    have hpos_eval : ∀ a : Fin w.length,
        posEquiv S (posIdx a) =
          colCellEquiv sizes ⟨j, splitByWord w (colWord_count_true S j) (colWord_count_false S j) (a.cast hlenw)⟩ := by
      intro a
      simp only [posEquiv, posIdx, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
      rfl
    have hpos_eval_true : ∀ (a : Fin w.length) (ha : w[a.val] = true),
        posEquiv S (posIdx a) = ⟨⟨2 * j.val, by omega⟩, ⟨(w.take a.val).count true, by
          have hl := count_take_lt_of_getElem true w a.val a.isLt ha
          rw [colWord_count_true] at hl; simp only [sizeOpt, show 2 * j.val < m by omega, ↓reduceDIte] at hl; exact hl⟩⟩ := by
      intro a ha
      rw [hpos_eval a]
      unfold splitByWord colCellEquiv colCellToFun
      simp only [Equiv.coe_fn_mk, Fin.val_cast, ha, ↓reduceDIte]
    have hpos_eval_false : ∀ (a : Fin w.length) (ha : w[a.val] = false),
        ∃ hlt1 : 2 * j.val + 1 < m,
          posEquiv S (posIdx a) = ⟨⟨2 * j.val + 1, hlt1⟩, ⟨(w.take a.val).count false, by
            have hl := count_take_lt_of_getElem false w a.val a.isLt ha
            rw [colWord_count_false] at hl; simp only [sizeOpt, hlt1, ↓reduceDIte] at hl; exact hl⟩⟩ := by
      intro a ha
      have hl := count_take_lt_of_getElem false w a.val a.isLt ha
      have hlt1 : 2 * j.val + 1 < m := by
        rw [colWord_count_false] at hl; by_contra hge; simp [sizeOpt, hge] at hl
      refine ⟨hlt1, ?_⟩
      rw [hpos_eval a]
      unfold splitByWord colCellEquiv colCellToFun
      simp only [Equiv.coe_fn_mk, Fin.val_cast, ha, Bool.false_eq_true, ↓reduceDIte]
    refine domino_avoids1324 T U w hadm π Dom posIdx
      (fun a b hab => finSigmaEquiv_symm_lt_same (colWidth sizes) j (Fin.mk_lt_mk.mpr hab))
      hmem_Dom ?_ ?_ ?_ p₁ p₂ p₃ p₄
      (by simp [Dom]; exact h_in_pair p₁ (by simp))
      (by simp [Dom]; exact h_in_pair p₂ (by simp))
      (by simp [Dom]; exact h_in_pair p₃ (by simp))
      (by simp [Dom]; exact h_in_pair p₄ (by simp))
      h12 h23 h34 ⟨hv13, hv32, hv24⟩
    · intro a b ha hb
      rcases hpos_eval_false b hb with ⟨_, hpb⟩
      have hrow : ((valEquiv S (π (posIdx a))).1.val + 1) / 2 < ((valEquiv S (π (posIdx b))).1.val + 1) / 2 := by
        rw [staircasePerm_cell, staircasePerm_cell, hpos_eval_true a ha, hpb]; dsimp; omega
      exact valEquiv_row_lt S hrow
    · intro a b ha hb
      simp only [π, staircasePerm, Equiv.trans_apply, hpos_eval_true a ha, hpos_eval_true b hb,
        cellPermEquiv, Equiv.sigmaCongrRight_apply, valEquiv_symm_lt_iff_same_cell,
        show (2 * j.val) % 2 = 0 by omega, ↓reduceIte, finCongr_apply, Fin.cast_lt_cast]
      rfl
    · intro a b ha hb
      rcases hpos_eval_false a ha with ⟨hlt1, hpa⟩
      rcases hpos_eval_false b hb with ⟨_, hpb⟩
      simp only [π, staircasePerm, Equiv.trans_apply, hpa, hpb,
        cellPermEquiv, Equiv.sigmaCongrRight_apply, valEquiv_symm_lt_iff_same_cell,
        show ¬ (2 * j.val + 1) % 2 = 0 by omega, ↓reduceIte, finCongr_apply, Fin.cast_lt_cast]
      have htau_congr : ∀ {F₁ F₂ : PlaneForest} (hF : F₁ = F₂) {x₁ y₁ : Fin F₁.size} {x₂ y₂ : Fin F₂.size},
          x₁.val = x₂.val → y₁.val = y₂.val → (tauF F₁ x₁ < tauF F₁ y₁ ↔ tauF F₂ x₂ < tauF F₂ y₂) := by
        intro _ _ hF _ _ _ _ hx hy; subst hF; rw [Fin.ext hx, Fin.ext hy]
      have hU : (S.forests ⟨2 * j.val + 1, hlt1⟩).1 = U := by simp only [U, hlt1, ↓reduceDIte]
      exact htau_congr hU rfl rfl
  ·
    set r : ℕ := (c₀ + 1) / 2
    have hrpos : 0 < r := by omega
    let q : Fin (m / 2 + 1) := ⟨m / 2 - r, by omega⟩
    have hr_back : m / 2 - q.val = r := by simp [q, r]; omega
    let T := if h : 2 * r < m then (S.forests ⟨2 * r, h⟩).1.mirror else []
    let U := (S.forests ⟨2 * r - 1, by omega⟩).1.mirror
    have hadm : Admissible T U (rowWordTop S r) := by
      unfold rowWordTop
      have hrne : r ≠ 0 := by omega
      simp only [hrne, ↓reduceDIte]
      by_cases h : 2 * r < m
      · simp only [h, ↓reduceDIte]
        have ha := S.words_adm ⟨2 * r - 1, by omega⟩
        have hodd : ¬ (2 * r - 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte] at ha
        have h2r_eq : 2 * r - 1 + 1 = 2 * r := by omega
        have heq : (⟨2 * r - 1 + 1, by omega⟩ : Fin m) = ⟨2 * r, h⟩ := by ext; exact h2r_eq
        have hT : T = (S.forests ⟨2 * r, h⟩).1.mirror := dite_eq_left_of_eq_true (eq_true h)
        rw [hT, ← heq]; exact ha
      · simp only [h, ↓reduceDIte]
        have hszU : sizeOpt sizes (2 * r - 1) = U.size := by
          simp only [sizeOpt, show 2 * r - 1 < m by omega, ↓reduceDIte, U, PlaneForest.size_mirror]
          exact (S.forests ⟨2 * r - 1, by omega⟩).2.symm
        refine ⟨by simp [T, h, List.count_replicate], by simp [hszU], ?_⟩
        intro _ a₂ _ _ _ _ _ _ ha2 _ _ _
        simp [List.getElem_replicate] at ha2
    let w := rowWordTop S r
    have hlenw : w.length = rowWidthRev sizes q := by
      rw [length_eq_count_true_add_false, rowWordTop_count_true S r hrpos, rowWordTop_count_false S r hrpos]
      simp [rowWidthRev, hr_back, rowWidthTop, show r ≠ 0 by omega, add_comm]
    let valIdx : Fin w.length → Fin (∑ r : Fin m, sizes r) := fun a =>
      ((finSigmaEquiv (rowWidthRev sizes)).symm ⟨q, a.cast hlenw⟩).cast (sum_rowWidthRev_eq sizes)
    let DomV : Finset (Fin (∑ r : Fin m, sizes r)) :=
      Finset.univ.filter fun v => (valEquiv S v).1.val = c₀ ∨ (valEquiv S v).1.val = c₀ + 1
    have hmem_DomV : ∀ v ∈ DomV, ∃ a : Fin w.length, valIdx a = v := by
      intro v hv
      simp only [DomV, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hq_eq : (finSigmaEquiv (rowWidthRev sizes) (v.cast (sum_rowWidthRev_eq sizes).symm)).1 = q := by
        have h1 := valEquiv_symm_fst S (valEquiv S v)
        rw [Equiv.symm_apply_apply] at h1
        ext; dsimp [q, r]; omega
      set qk := finSigmaEquiv (rowWidthRev sizes) (v.cast (sum_rowWidthRev_eq sizes).symm)
      refine ⟨qk.2.cast (by rw [hq_eq, hlenw]), ?_⟩
      ext; dsimp only [valIdx]
      have hpair : (⟨q, (qk.2.cast (by rw [hq_eq, hlenw])).cast hlenw⟩ :
          (i : Fin (m / 2 + 1)) × Fin (rowWidthRev sizes i)) = qk :=
        sigma_fin_eq hq_eq.symm rfl
      rw [hpair]
      have hinv := (finSigmaEquiv (rowWidthRev sizes)).left_inv (v.cast (sum_rowWidthRev_eq sizes).symm)
      exact (congrArg Fin.val hinv).trans (Fin.val_cast _ _)
    have hval_eval_true : ∀ (a : Fin w.length) (ha : w[a.val] = true),
        ∃ hlt2r : 2 * r < m,
          valEquiv S (valIdx a) = ⟨⟨2 * r, hlt2r⟩, ⟨(w.take a.val).count true, by
            have hl := count_take_lt_of_getElem true w a.val a.isLt ha
            rw [rowWordTop_count_true S r hrpos] at hl; simp only [sizeOpt, hlt2r, ↓reduceDIte] at hl; exact hl⟩⟩ := by
      intro a ha
      have hl := count_take_lt_of_getElem true w a.val a.isLt ha
      have hlt2r : 2 * r < m := by
        rw [rowWordTop_count_true S r hrpos] at hl; by_contra hge; simp [sizeOpt, hge] at hl
      refine ⟨hlt2r, ?_⟩
      simp only [valEquiv, valIdx, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
      unfold rowSplitEquiv rowCellEquiv rowCellToFun
      have hr' : m / 2 - q.val ≠ 0 := by omega
      simp only [Equiv.coe_fn_mk, hr', ↓reduceDIte, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq,
        finCongr_apply, Fin.cast_cast]
      have hsplit : splitByWord (rowWordTop S (m / 2 - q.val)) (rowWordTop_count_true S _ (by omega))
          (rowWordTop_count_false S _ (by omega)) (a.cast (by rw [hr_back, hlenw]; simp [rowWidthRev, rowWidthTop, hr_back, show r ≠ 0 by omega, add_comm])) =
          Sum.inl ⟨(w.take a.val).count true, by
            rw [hr_back, rowWordTop_count_true S r hrpos] at *; exact hl⟩ := by
        unfold splitByWord; dsimp only [Equiv.coe_fn_mk]
        have ha_q : (rowWordTop S (m / 2 - q.val))[a.val]'(by rw [hr_back]; exact a.isLt) = true := by
          simpa [hr_back, w] using ha
        simp only [Fin.val_cast, ha_q, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by simp [hr_back, w]))
      rw [hsplit]
      exact sigma_fin_eq (by ext; dsimp; rw [hr_back]) rfl
    have hval_eval_false : ∀ (a : Fin w.length) (ha : w[a.val] = false),
        ∃ hlt1 : 2 * r - 1 < m,
          valEquiv S (valIdx a) = ⟨⟨2 * r - 1, hlt1⟩, ⟨(w.take a.val).count false, by
            have hl := count_take_lt_of_getElem false w a.val a.isLt ha
            rw [rowWordTop_count_false S r hrpos] at hl; simp only [sizeOpt, hlt1, ↓reduceDIte] at hl; exact hl⟩⟩ := by
      intro a ha
      have hl := count_take_lt_of_getElem false w a.val a.isLt ha
      have hlt1 : 2 * r - 1 < m := by omega
      refine ⟨hlt1, ?_⟩
      simp only [valEquiv, valIdx, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
      unfold rowSplitEquiv rowCellEquiv rowCellToFun
      have hr' : m / 2 - q.val ≠ 0 := by omega
      simp only [Equiv.coe_fn_mk, hr', ↓reduceDIte, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq,
        finCongr_apply, Fin.cast_cast]
      have hsplit : splitByWord (rowWordTop S (m / 2 - q.val)) (rowWordTop_count_true S _ (by omega))
          (rowWordTop_count_false S _ (by omega)) (a.cast (by rw [hr_back, hlenw]; simp [rowWidthRev, rowWidthTop, hr_back, show r ≠ 0 by omega, add_comm])) =
          Sum.inr ⟨(w.take a.val).count false, by
            rw [hr_back, rowWordTop_count_false S r hrpos] at *; exact hl⟩ := by
        unfold splitByWord; dsimp only [Equiv.coe_fn_mk]
        have ha_q : (rowWordTop S (m / 2 - q.val))[a.val]'(by rw [hr_back]; exact a.isLt) = false := by
          simpa [hr_back, w] using ha
        simp only [Fin.val_cast, ha_q, Bool.false_eq_true, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by simp [hr_back, w]))
      rw [hsplit]
      exact sigma_fin_eq (by ext; dsimp; rw [hr_back]) rfl
    refine domino_avoids1324 T U w hadm π.symm DomV valIdx
      (fun a b hab => finSigmaEquiv_symm_lt_same (rowWidthRev sizes) q (Fin.mk_lt_mk.mpr hab))
      hmem_DomV ?_ ?_ ?_ (π p₁) (π p₃) (π p₂) (π p₄)
      (by simp only [DomV, Finset.mem_filter, Finset.mem_univ, true_and, π, staircasePerm_cell]; exact h_in_pair p₁ (by simp))
      (by simp only [DomV, Finset.mem_filter, Finset.mem_univ, true_and, π, staircasePerm_cell]; exact h_in_pair p₃ (by simp))
      (by simp only [DomV, Finset.mem_filter, Finset.mem_univ, true_and, π, staircasePerm_cell]; exact h_in_pair p₂ (by simp))
      (by simp only [DomV, Finset.mem_filter, Finset.mem_univ, true_and, π, staircasePerm_cell]; exact h_in_pair p₄ (by simp))
      hv13 hv32 hv24
      ⟨by simpa using h12, by simpa using h23, by simpa using h34⟩
    · intro a b ha hb
      rcases hval_eval_true a ha with ⟨_, hva⟩
      rcases hval_eval_false b hb with ⟨_, hvb⟩
      have hcol : (posEquiv S (π.symm (valIdx b))).1.val / 2 < (posEquiv S (π.symm (valIdx a))).1.val / 2 := by
        have hc_eq : ∀ v, (posEquiv S (π.symm v)).1 = (valEquiv S v).1 := by
          intro v; have := staircasePerm_cell S (π.symm v); simpa [π] using this.symm
        rw [hc_eq, hc_eq, hva, hvb]; dsimp; omega
      exact posEquiv_col_lt S hcol
    · intro a b ha hb
      rcases hval_eval_true a ha with ⟨hlt2r, hva⟩
      rcases hval_eval_true b hb with ⟨_, hvb⟩
      simp only [π, staircasePerm, Equiv.symm_trans_apply, Equiv.symm_symm, hva, hvb,
        cellPermEquiv, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
        posEquiv_symm_lt_iff_same_cell, show (2 * r) % 2 = 0 by omega, ↓reduceIte,
        finCongr_apply, finCongr_symm, Fin.cast_lt_cast]
      change ((sigmaF (S.forests ⟨2 * r, hlt2r⟩).1).symm _).val < ((sigmaF (S.forests ⟨2 * r, hlt2r⟩).1).symm _).val ↔ _
      rw [sigmaF_symm_val, sigmaF_symm_val]
      have hsig_congr : ∀ {F₁ F₂ : PlaneForest} (hF : F₁ = F₂) {x₁ y₁ : Fin F₁.size} {x₂ y₂ : Fin F₂.size},
          x₁.val = x₂.val → y₁.val = y₂.val → (sigmaF F₁ x₁ < sigmaF F₁ y₁ ↔ sigmaF F₂ x₂ < sigmaF F₂ y₂) := by
        intro _ _ hF _ _ _ _ hx hy; subst hF; rw [Fin.ext hx, Fin.ext hy]
      have hT : (S.forests ⟨2 * r, hlt2r⟩).1.mirror = T := by simp only [T, hlt2r, ↓reduceDIte]
      exact hsig_congr hT rfl rfl
    · intro a b ha hb
      rcases hval_eval_false a ha with ⟨hlt1, hva⟩
      rcases hval_eval_false b hb with ⟨_, hvb⟩
      simp only [π, staircasePerm, Equiv.symm_trans_apply, Equiv.symm_symm, hva, hvb,
        cellPermEquiv, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
        posEquiv_symm_lt_iff_same_cell, show ¬ (2 * r - 1) % 2 = 0 by omega, ↓reduceIte,
        finCongr_apply, finCongr_symm, Fin.cast_lt_cast]
      change ((tauF (S.forests ⟨2 * r - 1, hlt1⟩).1).symm _).val < ((tauF (S.forests ⟨2 * r - 1, hlt1⟩).1).symm _).val ↔ _
      rw [tauF_symm_val, tauF_symm_val]; rfl

end Av1324C30aLB

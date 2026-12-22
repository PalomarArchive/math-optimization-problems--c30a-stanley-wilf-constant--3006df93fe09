module

public import Av1324C30aLB.StaircaseWeight

@[expose] public section

namespace Av1324C30aLB


inductive IsLeafAdd : PlaneForest → PlaneForest → Prop
  | root (A B : PlaneForest) :
      IsLeafAdd (A ++ B) (A ++ [PNode.node []] ++ B)
  | inside (A B C Cp : PlaneForest) :
      IsLeafAdd C Cp →
      IsLeafAdd (A ++ [PNode.node C] ++ B) (A ++ [PNode.node Cp] ++ B)

inductive IsLeafSiblingAdd : PlaneForest → PlaneForest → Prop
  | sib (A B : PlaneForest) :
      IsLeafSiblingAdd (A ++ [PNode.node []] ++ B) (A ++ [PNode.node [], PNode.node []] ++ B)
  | inside (A B C Cp : PlaneForest) :
      IsLeafSiblingAdd C Cp →
      IsLeafSiblingAdd (A ++ [PNode.node C] ++ B) (A ++ [PNode.node Cp] ++ B)

lemma IsLeafAdd.of_sibling {S Sp : PlaneForest} (h : IsLeafSiblingAdd S Sp) :
    IsLeafAdd S Sp := by
  induction h with
  | sib A B =>
    have h1 : (A ++ [PNode.node []]) ++ [PNode.node []] ++ B = A ++ [PNode.node [], PNode.node []] ++ B := by
      simp [List.append_assoc]
    rw [← h1]
    exact IsLeafAdd.root (A ++ [PNode.node []]) B
  | inside A B C Cp _ ih =>
    exact IsLeafAdd.inside A B C Cp ih

lemma IsLeafAdd.size {S Sp : PlaneForest} (h : IsLeafAdd S Sp) :
    Sp.size = S.size + 1 := by
  induction h with
  | root A B =>
    simp [PlaneForest.size_append]; omega
  | inside A B C Cp _ ih =>
    simp [PlaneForest.size_append, ih]; omega

lemma IsLeafAdd.mirror {S Sp : PlaneForest} (h : IsLeafAdd S Sp) :
    IsLeafAdd S.mirror Sp.mirror := by
  induction h with
  | root A B =>
    have h1 : (A ++ B).mirror = B.mirror ++ A.mirror := PlaneForest.mirror_append A B
    have h2 : (A ++ [PNode.node []] ++ B).mirror = B.mirror ++ [PNode.node []] ++ A.mirror := by
      simp [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc]
    rw [h1, h2]
    exact IsLeafAdd.root B.mirror A.mirror
  | inside A B C Cp _ ih =>
    have h1 : (A ++ [PNode.node C] ++ B).mirror = B.mirror ++ [PNode.node C.mirror] ++ A.mirror := by
      simp [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc]
    have h2 : (A ++ [PNode.node Cp] ++ B).mirror = B.mirror ++ [PNode.node Cp.mirror] ++ A.mirror := by
      simp [PlaneForest.mirror_append, PlaneForest.mirror, PNode.mirror, List.append_assoc]
    rw [h1, h2]
    exact IsLeafAdd.inside B.mirror A.mirror C.mirror Cp.mirror ih

lemma IsLeafAdd.append_left (L : PlaneForest) {S Sp : PlaneForest} (h : IsLeafAdd S Sp) :
    IsLeafAdd (L ++ S) (L ++ Sp) := by
  cases h with
  | root A B => simpa [List.append_assoc] using IsLeafAdd.root (L ++ A) B
  | inside A B C Cp hC => simpa [List.append_assoc] using IsLeafAdd.inside (L ++ A) B C Cp hC

lemma IsLeafAdd.append_right (R : PlaneForest) {S Sp : PlaneForest} (h : IsLeafAdd S Sp) :
    IsLeafAdd (S ++ R) (Sp ++ R) := by
  cases h with
  | root A B => simpa [List.append_assoc] using IsLeafAdd.root A (B ++ R)
  | inside A B C Cp hC => simpa [List.append_assoc] using IsLeafAdd.inside A (B ++ R) C Cp hC

lemma IsLeafSiblingAdd.append_left (L : PlaneForest) {S Sp : PlaneForest} (h : IsLeafSiblingAdd S Sp) :
    IsLeafSiblingAdd (L ++ S) (L ++ Sp) := by
  cases h with
  | sib A B => simpa [List.append_assoc] using IsLeafSiblingAdd.sib (L ++ A) B
  | inside A B C Cp hC => simpa [List.append_assoc] using IsLeafSiblingAdd.inside (L ++ A) B C Cp hC

lemma IsLeafSiblingAdd.append_right (R : PlaneForest) {S Sp : PlaneForest} (h : IsLeafSiblingAdd S Sp) :
    IsLeafSiblingAdd (S ++ R) (Sp ++ R) := by
  cases h with
  | sib A B => simpa [List.append_assoc] using IsLeafSiblingAdd.sib A (B ++ R)
  | inside A B C Cp hC => simpa [List.append_assoc] using IsLeafSiblingAdd.inside A (B ++ R) C Cp hC

mutual
  noncomputable def bfsTreeWeight (t0 γ : ENNReal) : PNode → ENNReal
    | PNode.node C => t0 * bfsForestWeight t0 γ C

  noncomputable def bfsForestTailWeight (t0 γ : ENNReal) : PlaneForest → ENNReal
    | [] => 1
    | t :: ts => γ * bfsTreeWeight t0 γ t * bfsForestTailWeight t0 γ ts

  noncomputable def bfsForestWeight (t0 γ : ENNReal) : PlaneForest → ENNReal
    | [] => 1
    | t :: ts => bfsTreeWeight t0 γ t * bfsForestTailWeight t0 γ ts
end

lemma bfs_one_eq_pow (t0 : ENNReal) :
    (∀ t : PNode, bfsTreeWeight t0 1 t = t0 ^ t.size) ∧
    (∀ F : PlaneForest, bfsForestTailWeight t0 1 F = t0 ^ F.size) ∧
    (∀ F : PlaneForest, bfsForestWeight t0 1 F = t0 ^ F.size) := by
  have h1 : ∀ n : ℕ,
      (∀ t : PNode, t.size ≤ n → bfsTreeWeight t0 1 t = t0 ^ t.size) ∧
      (∀ F : PlaneForest, F.size ≤ n →
        bfsForestTailWeight t0 1 F = t0 ^ F.size ∧ bfsForestWeight t0 1 F = t0 ^ F.size) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by cases t; simp at ht, fun F hF => ?_⟩
      cases F with
      | nil => simp [bfsForestTailWeight, bfsForestWeight]
      | cons t ts => cases t; simp at hF
    | succ m ih =>
      have hT : ∀ t : PNode, t.size ≤ m + 1 → bfsTreeWeight t0 1 t = t0 ^ t.size := by
        rintro ⟨C⟩ ht
        simp only [PNode.size_node] at ht
        rw [bfsTreeWeight, (ih.2 C (by omega)).2, PNode.size_node, Nat.add_comm, pow_succ']
      refine ⟨hT, ?_⟩
      intro F hF
      induction F with
      | nil => simp [bfsForestTailWeight, bfsForestWeight]
      | cons t ts ihF =>
        simp only [PlaneForest.size_cons] at hF
        have ht1 : 1 ≤ t.size := by cases t; simp
        have hts : PlaneForest.size ts ≤ m := by omega
        have ht_eq := hT t (by omega)
        have htail_eq := (ih.2 ts hts).1
        constructor
        · rw [bfsForestTailWeight, one_mul, ht_eq, htail_eq, PlaneForest.size_cons, pow_add]
        · rw [bfsForestWeight, ht_eq, htail_eq, PlaneForest.size_cons, pow_add]
  exact ⟨fun t => (h1 t.size).1 t (le_refl _),
         fun F => ((h1 F.size).2 F (le_refl _)).1,
         fun F => ((h1 F.size).2 F (le_refl _)).2⟩

lemma G_insert_forest_ge {μ₀ γ : ENNReal} :
    ∀ (n : ℕ) (G : PlaneForest → ENNReal),
      (∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up) →
      (∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) →
      ∀ (A L R : PlaneForest), A.size ≤ n →
        bfsForestWeight μ₀ γ A * G (L ++ R) ≤ G (L ++ A ++ R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G h0 h1 A L R hA
    have hpop : ∀ (C L₁ R₁ : PlaneForest), PlaneForest.size C < n →
        bfsForestWeight μ₀ γ C * G (L₁ ++ [PNode.node []] ++ R₁) ≤ G (L₁ ++ [PNode.node C] ++ R₁) := by
      intro C L₁ R₁ hC
      let G' : PlaneForest → ENNReal := fun X => G (L₁ ++ [PNode.node X] ++ R₁)
      have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
        fun U Up h => h0 _ _ (IsLeafAdd.inside L₁ R₁ U Up h)
      have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
        fun U Up h => h1 _ _ (IsLeafSiblingAdd.inside L₁ R₁ U Up h)
      simpa [G'] using ih (PlaneForest.size C) hC G' h0' h1' C [] [] (le_refl _)
    have htail : ∀ (ts : PlaneForest) (L₁ R₁ : PlaneForest), PlaneForest.size ts < n →
        bfsForestTailWeight μ₀ γ ts * G (L₁ ++ [PNode.node []] ++ R₁) ≤
          G (L₁ ++ [PNode.node []] ++ ts ++ R₁) := by
      intro ts
      induction ts with
      | nil => intro L₁ R₁ _; simp [bfsForestTailWeight]
      | cons t ts ih_ts =>
        intro L₁ R₁ hsz
        cases t with
        | node C =>
          simp only [PlaneForest.size_cons, PNode.size_node] at hsz
          have hstep1 : γ * μ₀ * G (L₁ ++ [PNode.node []] ++ R₁) ≤
              G (L₁ ++ [PNode.node [], PNode.node []] ++ R₁) :=
            h1 _ _ (IsLeafSiblingAdd.sib L₁ R₁)
          have hstep2 : bfsForestTailWeight μ₀ γ ts * G (L₁ ++ [PNode.node [], PNode.node []] ++ R₁) ≤
              G (L₁ ++ [PNode.node [], PNode.node []] ++ ts ++ R₁) := by
            have := ih_ts (L₁ ++ [PNode.node []]) R₁ (by omega)
            simpa [List.append_assoc] using this
          have hstep3 : bfsForestWeight μ₀ γ C * G (L₁ ++ [PNode.node [], PNode.node []] ++ ts ++ R₁) ≤
              G (L₁ ++ [PNode.node [], PNode.node C] ++ ts ++ R₁) := by
            have := hpop C (L₁ ++ [PNode.node []]) (ts ++ R₁) (by omega)
            simpa [List.append_assoc] using this
          rw [bfsForestTailWeight, bfsTreeWeight]
          calc
            γ * (μ₀ * bfsForestWeight μ₀ γ C) * bfsForestTailWeight μ₀ γ ts *
                G (L₁ ++ [PNode.node []] ++ R₁)
              = bfsForestWeight μ₀ γ C *
                  (bfsForestTailWeight μ₀ γ ts * (γ * μ₀ * G (L₁ ++ [PNode.node []] ++ R₁))) := by ring
            _ ≤ bfsForestWeight μ₀ γ C *
                  (bfsForestTailWeight μ₀ γ ts * G (L₁ ++ [PNode.node [], PNode.node []] ++ R₁)) :=
                by gcongr
            _ ≤ bfsForestWeight μ₀ γ C * G (L₁ ++ [PNode.node [], PNode.node []] ++ ts ++ R₁) :=
                by gcongr
            _ ≤ G (L₁ ++ [PNode.node [], PNode.node C] ++ ts ++ R₁) := hstep3
            _ = G (L₁ ++ [PNode.node []] ++ (PNode.node C :: ts) ++ R₁) := by simp [List.append_assoc]
    cases A with
    | nil => simp [bfsForestWeight]
    | cons t ts =>
      cases t with
      | node C =>
        simp only [PlaneForest.size_cons, PNode.size_node] at hA
        have hstep1 : μ₀ * G (L ++ R) ≤ G (L ++ [PNode.node []] ++ R) :=
          h0 _ _ (IsLeafAdd.root L R)
        have hstep2 : bfsForestTailWeight μ₀ γ ts * G (L ++ [PNode.node []] ++ R) ≤
            G (L ++ [PNode.node []] ++ ts ++ R) :=
          htail ts L R (by omega)
        have hstep3 : bfsForestWeight μ₀ γ C * G (L ++ [PNode.node []] ++ ts ++ R) ≤
            G (L ++ [PNode.node C] ++ ts ++ R) := by
          have := hpop C L (ts ++ R) (by omega)
          simpa [List.append_assoc] using this
        rw [bfsForestWeight, bfsTreeWeight]
        calc
          μ₀ * bfsForestWeight μ₀ γ C * bfsForestTailWeight μ₀ γ ts * G (L ++ R)
            = bfsForestWeight μ₀ γ C * (bfsForestTailWeight μ₀ γ ts * (μ₀ * G (L ++ R))) := by ring
          _ ≤ bfsForestWeight μ₀ γ C * (bfsForestTailWeight μ₀ γ ts * G (L ++ [PNode.node []] ++ R)) :=
              by gcongr
          _ ≤ bfsForestWeight μ₀ γ C * G (L ++ [PNode.node []] ++ ts ++ R) :=
              by gcongr
          _ ≤ G (L ++ [PNode.node C] ++ ts ++ R) := hstep3
          _ = G (L ++ (PNode.node C :: ts) ++ R) := by simp [List.append_assoc]


def shiftHead (δ : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + δ) :: as

lemma isProperAnc_shiftHead (δ : ℕ) (p q : List ℕ) :
    isProperAnc (shiftHead δ p) (shiftHead δ q) = isProperAnc p q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => rfl
  | cons a as =>
    cases q with
    | nil => rfl
    | cons b bs =>
      apply Bool.eq_iff_iff.mpr
      simp only [shiftHead, isProperAnc_cons_iff, Nat.add_right_cancel_iff]

lemma getElem!_map_of_lt {α β : Type*} [Inhabited α] [Inhabited β] (f : α → β) (l : List α)
    (k : ℕ) (hk : k < l.length) : (l.map f)[k]! = f (l[k]!) := by
  have hk' : k < (l.map f).length := by simpa using hk
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

lemma getElem!_append_left_of_lt {α : Type*} [Inhabited α] (l₁ l₂ : List α) (k : ℕ)
    (hk : k < l₁.length) : (l₁ ++ l₂)[k]! = l₁[k]! := by
  have hk' : k < (l₁ ++ l₂).length := by simp; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem_append_left hk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

lemma getElem!_append_right_of_le {α : Type*} [Inhabited α] (l₁ l₂ : List α) (k : ℕ)
    (h1 : l₁.length ≤ k) (h2 : k < l₁.length + l₂.length) :
    (l₁ ++ l₂)[k]! = l₂[k - l₁.length]! := by
  have hk' : k < (l₁ ++ l₂).length := by simp; omega
  have hk2 : k - l₁.length < l₂.length := by omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem_append_right h1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]

lemma prePathsForest_head_lt (i : ℕ) (F : PlaneForest) (p : List ℕ)
    (hp : p ∈ prePathsForest i F) : ∃ j r, p = j :: r ∧ i ≤ j ∧ j < i + F.length := by
  induction F generalizing i with
  | nil => simp [prePathsForest] at hp
  | cons t ts ih =>
    simp only [prePathsForest, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩ | h2
    · exact ⟨i, r, rfl, le_refl _, by simp⟩
    · rcases ih (i + 1) h2 with ⟨j, r, rfl, h1, h2⟩
      exact ⟨j, r, rfl, by omega, by simp; omega⟩

lemma postPathsForest_head_lt (i : ℕ) (F : PlaneForest) (p : List ℕ)
    (hp : p ∈ postPathsForest i F) : ∃ j r, p = j :: r ∧ i ≤ j ∧ j < i + F.length := by
  induction F generalizing i with
  | nil => simp [postPathsForest] at hp
  | cons t ts ih =>
    simp only [postPathsForest, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩ | h2
    · exact ⟨i, r, rfl, le_refl _, by simp⟩
    · rcases ih (i + 1) h2 with ⟨j, r, rfl, h1, h2⟩
      exact ⟨j, r, rfl, by omega, by simp; omega⟩

lemma isProperAnc_false_of_head_ne {a b : ℕ} {as bs : List ℕ} (h : a ≠ b) :
    isProperAnc (a :: as) (b :: bs) = false := by
  cases hc : isProperAnc (a :: as) (b :: bs)
  · rfl
  · exfalso; exact h ((isProperAnc_cons_iff a b as bs).mp hc).1

lemma prePathsForest_anc_eq (i : ℕ) (F : PlaneForest) {a b : ℕ} (ha : a < F.size) (hb : b < F.size) :
    isProperAnc ((prePathsForest i F)[a]!) ((prePathsForest i F)[b]!) =
      isProperAnc ((prePaths F)[a]!) ((prePaths F)[b]!) := by
  have hsh : prePathsForest i F = (prePaths F).map (shiftHead i) := by
    have h := prePathsForest_shift 0 i F
    rw [Nat.zero_add] at h
    rw [h]
    apply List.map_congr_left
    intro p _; cases p <;> rfl
  rw [hsh, getElem!_map_of_lt _ _ _ (by rw [length_prePaths]; exact ha),
      getElem!_map_of_lt _ _ _ (by rw [length_prePaths]; exact hb), isProperAnc_shiftHead]

lemma postPathsForest_anc_eq (i : ℕ) (F : PlaneForest) {a b : ℕ} (ha : a < F.size) (hb : b < F.size) :
    isProperAnc ((postPathsForest i F)[a]!) ((postPathsForest i F)[b]!) =
      isProperAnc ((postPaths F)[a]!) ((postPaths F)[b]!) := by
  have hsh : postPathsForest i F = (postPaths F).map (shiftHead i) := by
    have h := postPathsForest_shift 0 i F
    rw [Nat.zero_add] at h
    rw [h]
    apply List.map_congr_left
    intro p _; cases p <;> rfl
  rw [hsh, getElem!_map_of_lt _ _ _ (by rw [length_postPaths]; exact ha),
      getElem!_map_of_lt _ _ _ (by rw [length_postPaths]; exact hb), isProperAnc_shiftHead]


def skipIdx (k i : ℕ) : ℕ := if i < k then i else i + 1

def shiftIdx (k M i : ℕ) : ℕ := if i < k then i else i + M

lemma skipIdx_eq_shiftIdx (k i : ℕ) : skipIdx k i = shiftIdx k 1 i := rfl

lemma skipIdx_lt {k i n : ℕ} (_hk : k ≤ n) (hi : i < n) : skipIdx k i < n + 1 := by
  unfold skipIdx; split_ifs <;> omega

lemma skipIdx_ne {k i : ℕ} : skipIdx k i ≠ k := by
  unfold skipIdx; split_ifs <;> omega

lemma skipIdx_strictMono (k : ℕ) {i j : ℕ} (h : i < j) : skipIdx k i < skipIdx k j := by
  unfold skipIdx; split_ifs <;> omega

structure PostLeafEmbed (S Sp : PlaneForest) (k : ℕ) : Prop where
  hk : k ≤ S.size
  hsize : Sp.size = S.size + 1
  anc_iff : ∀ i j : ℕ, i < S.size → j < S.size →
    isProperAnc ((postPaths Sp)[skipIdx k i]!) ((postPaths Sp)[skipIdx k j]!) =
      isProperAnc ((postPaths S)[i]!) ((postPaths S)[j]!)
  leaf_no_desc : ∀ j : ℕ, j < Sp.size →
    isProperAnc ((postPaths Sp)[k]!) ((postPaths Sp)[j]!) = false
  leaf_anc_imp : ∀ i : ℕ, i < S.size →
    isProperAnc ((postPaths Sp)[skipIdx k i]!) ((postPaths Sp)[k]!) = true →
    k < S.size ∧ (i = k ∨ isProperAnc ((postPaths S)[i]!) ((postPaths S)[k]!) = true)

structure PostLeafSibEmbed (S Sp : PlaneForest) (k : ℕ) : Prop extends PostLeafEmbed S Sp k where
  hk_pos : 0 < k
  sib_no_desc : ∀ j : ℕ, j < S.size →
    isProperAnc ((postPaths S)[k - 1]!) ((postPaths S)[j]!) = false
  leaf_anc_eq_sib : ∀ i : ℕ, i < S.size →
    isProperAnc ((postPaths Sp)[skipIdx k i]!) ((postPaths Sp)[k]!) =
      isProperAnc ((postPaths S)[i]!) ((postPaths S)[k - 1]!)

private lemma mem_getElem!_of_lt {α : Type*} [Inhabited α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l[i]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private lemma postPathsForest_getElem!_head_lt (i : ℕ) (F : PlaneForest) {j : ℕ}
    (hj : j < F.size) :
    ∃ a r, (postPathsForest i F)[j]! = a :: r ∧ i ≤ a ∧ a < i + F.length := by
  have hm : (postPathsForest i F)[j]! ∈ postPathsForest i F :=
    mem_getElem!_of_lt _ (by rw [length_postPathsForest]; exact hj)
  exact postPathsForest_head_lt i F _ hm

private lemma postPaths_getElem!_head_lt (F : PlaneForest) {j : ℕ}
    (hj : j < F.size) :
    ∃ a r, (postPaths F)[j]! = a :: r ∧ a < F.length := by
  rcases postPathsForest_getElem!_head_lt 0 F hj with ⟨a, r, h, _, h2⟩
  exact ⟨a, r, h, by simpa using h2⟩

lemma postLeafEmbed_root (A B : PlaneForest) :
    PostLeafEmbed (A ++ B) (A ++ [PNode.node []] ++ B) A.size := by
  have hS : postPaths (A ++ B) = postPathsForest 0 A ++ postPathsForest A.length B := by
    simpa [postPaths] using postPathsForest_append 0 A B
  have hSp : postPaths (A ++ [PNode.node []] ++ B) =
      postPathsForest 0 A ++ [[A.length]] ++ postPathsForest (A.length + 1) B := by
    unfold postPaths
    rw [postPathsForest_append, postPathsForest_append]
    simp [postPathsForest, postPathsNode, List.append_assoc]
  have hlenA : (postPathsForest 0 A).length = A.size := length_postPathsForest 0 A
  have hlenB : (postPathsForest A.length B).length = B.size := length_postPathsForest A.length B
  have hlenB' : (postPathsForest (A.length + 1) B).length = B.size := length_postPathsForest _ B
  have hszS : (A ++ B).size = A.size + B.size := PlaneForest.size_append A B
  have hszSp : (A ++ [PNode.node []] ++ B).size = A.size + B.size + 1 := by
    simp [PlaneForest.size_append]; omega
  have hgetS : ∀ i, i < (A ++ B).size →
      (postPaths (A ++ B))[i]! =
        if i < A.size then (postPathsForest 0 A)[i]!
        else (postPathsForest A.length B)[i - A.size]! := by
    intro i hi; rw [hS]
    split_ifs with h
    · exact getElem!_append_left_of_lt (postPathsForest 0 A) _ i (by omega)
    · rw [getElem!_append_right_of_le (postPathsForest 0 A) _ i (by omega) (by omega), hlenA]
  have hgetSp_skip : ∀ i, i < (A ++ B).size →
      (postPaths (A ++ [PNode.node []] ++ B))[skipIdx A.size i]! =
        if i < A.size then (postPathsForest 0 A)[i]!
        else (postPathsForest (A.length + 1) B)[i - A.size]! := by
    intro i hi; rw [hSp, List.append_assoc]
    unfold skipIdx
    split_ifs with h
    · exact getElem!_append_left_of_lt (postPathsForest 0 A) _ i (by omega)
    · rw [getElem!_append_right_of_le (postPathsForest 0 A) _ (i + 1) (by omega) (by simp [hlenA, hlenB']; omega), hlenA]
      have hsub : i + 1 - A.size = (i - A.size) + 1 := by omega
      rw [hsub, getElem!_append_right_of_le [[A.length]] _ _ (by simp) (by simp [hlenB']; omega)]
      simp
  have hgetSp_leaf : (postPaths (A ++ [PNode.node []] ++ B))[A.size]! = [A.length] := by
    rw [hSp, List.append_assoc, getElem!_append_right_of_le (postPathsForest 0 A) _ A.size (by omega) (by simp [hlenA, hlenB'])]
    simp [hlenA]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hgetS i hi, hgetS j hj, hgetSp_skip i hi, hgetSp_skip j hj]
    by_cases h1 : i < A.size <;> by_cases h2 : j < A.size
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
      rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - A.size) (by omega) with ⟨b1, rb1, hb1, hb1', _⟩
      rcases postPathsForest_getElem!_head_lt A.length B (j := j - A.size) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
      rw [ha, hb1, hb2, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
    · simp only [h1, h2, ↓reduceIte]
      rcases postPathsForest_getElem!_head_lt 0 A h2 with ⟨a, ra, ha, _, ha2⟩
      rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := i - A.size) (by omega) with ⟨b1, rb1, hb1, hb1', _⟩
      rcases postPathsForest_getElem!_head_lt A.length B (j := i - A.size) (by omega) with ⟨b2, rb2, hb2, hb2', _⟩
      rw [ha, hb1, hb2, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
    · simp only [h1, h2, ↓reduceIte]
      rw [postPathsForest_anc_eq (A.length + 1) B (by omega) (by omega),
          postPathsForest_anc_eq A.length B (by omega) (by omega)]
  · intro j hj
    rw [hgetSp_leaf]
    by_cases hja : j < A.size
    · have h1 : (postPaths (A ++ [PNode.node []] ++ B))[j]! = (postPathsForest 0 A)[j]! := by
        rw [hSp, List.append_assoc]; exact getElem!_append_left_of_lt (postPathsForest 0 A) _ j (by omega)
      rw [h1]
      rcases postPathsForest_getElem!_head_lt 0 A hja with ⟨a, ra, ha, _, ha2⟩
      rw [ha]; exact isProperAnc_false_of_head_ne (by omega)
    · by_cases hje : j = A.size
      · subst hje; rw [hgetSp_leaf]; exact isProperAnc_irrefl _
      · have h1 : (postPaths (A ++ [PNode.node []] ++ B))[j]! = (postPathsForest (A.length + 1) B)[j - A.size - 1]! := by
          rw [hSp, List.append_assoc, getElem!_append_right_of_le (postPathsForest 0 A) _ j (by omega) (by simp [hlenA, hlenB']; omega), hlenA]
          have hsub : j - A.size = (j - A.size - 1) + 1 := by omega
          rw [hsub, getElem!_append_right_of_le [[A.length]] _ _ (by simp) (by simp [hlenB']; omega)]
          simp
        rw [h1]
        rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - A.size - 1) (by omega) with ⟨b, rb, hb, hb1, _⟩
        rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
  · intro i hi hanc
    rw [hgetSp_skip i hi, hgetSp_leaf] at hanc
    exfalso
    split_ifs at hanc with h1
    · rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
      rw [ha, isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
    · rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := i - A.size) (by omega) with ⟨b, rb, hb, hb1, _⟩
      rw [hb, isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc

private lemma postPaths_inside_eq (A B X : PlaneForest) :
    postPaths (A ++ [PNode.node X] ++ B) =
      postPathsForest 0 A ++ (postPaths X ++ [[]]).map (A.length :: ·) ++ postPathsForest (A.length + 1) B := by
  unfold postPaths
  rw [postPathsForest_append, postPathsForest_append]
  simp [postPathsForest, postPathsNode, List.append_assoc]

private lemma postPaths_inside_getElem! (A B X : PlaneForest) {j : ℕ}
    (hj : j < A.size + X.size + 1 + B.size) :
    (postPaths (A ++ [PNode.node X] ++ B))[j]! =
      if j < A.size then (postPathsForest 0 A)[j]!
      else if j < A.size + X.size then A.length :: (postPaths X)[j - A.size]!
      else if j = A.size + X.size then [A.length]
      else (postPathsForest (A.length + 1) B)[j - (A.size + X.size + 1)]! := by
  rw [postPaths_inside_eq]
  have hlenA : (postPathsForest 0 A).length = A.size := length_postPathsForest 0 A
  have hlenB : (postPathsForest (A.length + 1) B).length = B.size := length_postPathsForest _ B
  have hlenX : ((postPaths X ++ [[]]).map (A.length :: ·)).length = X.size + 1 := by
    simp [length_postPaths]
  by_cases h1 : j < A.size
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, getElem!_append_left_of_lt _ _ _ (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j < A.size + X.size + 1
    · rw [getElem!_append_left_of_lt _ _ _ (by rw [List.length_append, hlenA, hlenX]; omega),
          getElem!_append_right_of_le _ _ _ (by omega) (by omega),
          getElem!_map_of_lt _ _ _ (by simp [length_postPaths]; omega)]
      by_cases h3 : j < A.size + X.size
      · simp only [h3, ↓reduceIte]
        rw [getElem!_append_left_of_lt _ _ _ (by rw [length_postPaths]; omega)]
        simp only [hlenA]
      · have heq : j = A.size + X.size := by omega
        simp only [h3, ↓reduceIte]
        rw [heq, hlenA]
        simp only [↓reduceIte, Nat.add_sub_cancel_left]
        rw [getElem!_append_right_of_le (postPaths X) [[]] _ (by rw [length_postPaths]) (by rw [length_postPaths]; simp)]
        simp [length_postPaths]
    · have h3 : ¬ j < A.size + X.size := by omega
      have h4 : ¬ j = A.size + X.size := by omega
      simp only [h3, h4, ↓reduceIte]
      rw [getElem!_append_right_of_le _ _ _ (by rw [List.length_append, hlenA, hlenX]; omega)
            (by rw [List.length_append, hlenA, hlenX, hlenB]; omega)]
      rw [List.length_append, hlenA, hlenX]
      congr 1

lemma postLeafEmbed_inside (A B C Cp : PlaneForest) (k : ℕ)
    (hC : PostLeafEmbed C Cp k) :
    PostLeafEmbed (A ++ [PNode.node C] ++ B) (A ++ [PNode.node Cp] ++ B) (A.size + k) := by
  have hszS : (A ++ [PNode.node C] ++ B).size = A.size + PlaneForest.size C + 1 + B.size := by
    simp [PlaneForest.size_append]; omega
  have hszSp : (A ++ [PNode.node Cp] ++ B).size = A.size + PlaneForest.size C + 2 + B.size := by
    simp [PlaneForest.size_append]; have := hC.hsize; omega
  have hleaf : (postPaths (A ++ [PNode.node Cp] ++ B))[A.size + k]! =
      A.length :: (postPaths Cp)[k]! := by
    rw [postPaths_inside_getElem! A B Cp (by have := hC.hk; have := hC.hsize; omega)]
    have hk1 : ¬ A.size + k < A.size := by omega
    have hk2 : A.size + k < A.size + Cp.size := by have := hC.hk; have := hC.hsize; omega
    simp only [hk1, hk2, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨by have := hC.hk; omega, by omega, ?_, ?_, ?_⟩
  · intro i j hi hj
    have hsi : skipIdx (A.size + k) i < A.size + Cp.size + 1 + B.size := by
      have := hC.hk; have := hC.hsize
      have := skipIdx_lt (k := A.size + k) (i := i) (n := (A ++ [PNode.node C] ++ B).size)
      omega
    have hsj : skipIdx (A.size + k) j < A.size + Cp.size + 1 + B.size := by
      have := hC.hk; have := hC.hsize
      have := skipIdx_lt (k := A.size + k) (i := j) (n := (A ++ [PNode.node C] ++ B).size)
      omega
    rw [postPaths_inside_getElem! A B C (by omega), postPaths_inside_getElem! A B C (by omega),
        postPaths_inside_getElem! A B Cp hsi, postPaths_inside_getElem! A B Cp hsj]
    have hskip_sub : ∀ u, A.size ≤ u → u < A.size + PlaneForest.size C →
        skipIdx (A.size + k) u - A.size = skipIdx k (u - A.size) := by
      intro u h1 h2; unfold skipIdx; split_ifs <;> omega
    have hskip_ltA : ∀ u, u < A.size → skipIdx (A.size + k) u = u := by
      intro u hu; unfold skipIdx; split_ifs <;> omega
    have hskip_gtC : ∀ u, A.size + PlaneForest.size C ≤ u → skipIdx (A.size + k) u = u + 1 := by
      intro u hu; unfold skipIdx; have := hC.hk; split_ifs <;> omega
    by_cases hiA : i < A.size
    · simp only [hskip_ltA i hiA, hiA, ↓reduceIte]
      rcases postPathsForest_getElem!_head_lt 0 A hiA with ⟨a, ra, ha, _, ha2⟩
      by_cases hjA : j < A.size
      · simp only [hskip_ltA j hjA, hjA, ↓reduceIte]
      · have hjA' : ¬ skipIdx (A.size + k) j < A.size := by unfold skipIdx; split_ifs <;> omega
        simp only [hjA, hjA', ↓reduceIte]
        by_cases hjC : j < A.size + PlaneForest.size C
        · have hjC' : skipIdx (A.size + k) j < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
          simp only [hjC, hjC', ↓reduceIte]
          rw [ha, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
        · have hjC' : ¬ skipIdx (A.size + k) j < A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
          simp only [hjC, hjC', ↓reduceIte]
          by_cases hjR : j = A.size + PlaneForest.size C
          · have hjR' : skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
            simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
          · have hjR' : ¬ skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
            simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
            have hsub : skipIdx (A.size + k) j - (A.size + Cp.size + 1) = j - (A.size + PlaneForest.size C + 1) := by
              rw [hskip_gtC j (by omega), hC.hsize]; omega
            rw [hsub]
    · have hiA' : ¬ skipIdx (A.size + k) i < A.size := by unfold skipIdx; split_ifs <;> omega
      simp only [hiA, hiA', ↓reduceIte]
      by_cases hiC : i < A.size + PlaneForest.size C
      · have hiC' : skipIdx (A.size + k) i < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
        simp only [hiC, hiC', ↓reduceIte, hskip_sub i (by omega) hiC]
        by_cases hjA : j < A.size
        · simp only [hskip_ltA j hjA, hjA, ↓reduceIte]
          rcases postPathsForest_getElem!_head_lt 0 A hjA with ⟨a, ra, ha, _, ha2⟩
          rw [ha, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
        · have hjA' : ¬ skipIdx (A.size + k) j < A.size := by unfold skipIdx; split_ifs <;> omega
          simp only [hjA, hjA', ↓reduceIte]
          by_cases hjC : j < A.size + PlaneForest.size C
          · have hjC' : skipIdx (A.size + k) j < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
            simp only [hjC, hjC', ↓reduceIte, hskip_sub j (by omega) hjC]
            apply Bool.eq_iff_iff.mpr
            simp only [isProperAnc_cons_iff, true_and, hC.anc_iff (i - A.size) (j - A.size) (by omega) (by omega)]
          · have hjC' : ¬ skipIdx (A.size + k) j < A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
            simp only [hjC, hjC', ↓reduceIte]
            by_cases hjR : j = A.size + PlaneForest.size C
            · have hjR' : skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
              simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
              rcases postPaths_getElem!_head_lt C (j := i - A.size) (by omega) with ⟨c1, rc1, hc1, _⟩
              rcases postPaths_getElem!_head_lt Cp (j := skipIdx k (i - A.size)) (by rw [hC.hsize]; exact skipIdx_lt hC.hk (by omega)) with ⟨c2, rc2, hc2, _⟩
              rw [hc1, hc2]; simp [isProperAnc]
            · have hjR' : ¬ skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
              simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
              have hsub : skipIdx (A.size + k) j - (A.size + Cp.size + 1) = j - (A.size + PlaneForest.size C + 1) := by
                rw [hskip_gtC j (by omega), hC.hsize]; omega
              rw [hsub]
              rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - (A.size + PlaneForest.size C + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
              rw [hb, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
      · have hiC' : ¬ skipIdx (A.size + k) i < A.size + Cp.size := by rw [hskip_gtC i (by omega), hC.hsize]; omega
        simp only [hiC, hiC', ↓reduceIte]
        by_cases hiR : i = A.size + PlaneForest.size C
        · have hiR' : skipIdx (A.size + k) i = A.size + Cp.size := by rw [hskip_gtC i (by omega), hC.hsize]; omega
          simp only [hiR', ↓reduceIte]; simp only [hiR, ↓reduceIte]
          by_cases hjA : j < A.size
          · simp only [hskip_ltA j hjA, hjA, ↓reduceIte]
          · have hjA' : ¬ skipIdx (A.size + k) j < A.size := by unfold skipIdx; split_ifs <;> omega
            simp only [hjA, hjA', ↓reduceIte]
            by_cases hjC : j < A.size + PlaneForest.size C
            · have hjC' : skipIdx (A.size + k) j < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
              simp only [hjC, hjC', ↓reduceIte, hskip_sub j (by omega) hjC]
              rcases postPaths_getElem!_head_lt C (j := j - A.size) (by omega) with ⟨c1, rc1, hc1, _⟩
              rcases postPaths_getElem!_head_lt Cp (j := skipIdx k (j - A.size)) (by rw [hC.hsize]; exact skipIdx_lt hC.hk (by omega)) with ⟨c2, rc2, hc2, _⟩
              rw [hc1, hc2]; rfl
            · have hjC' : ¬ skipIdx (A.size + k) j < A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
              simp only [hjC, hjC', ↓reduceIte]
              by_cases hjR : j = A.size + PlaneForest.size C
              · have hjR' : skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
                simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
              · have hjR' : ¬ skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
                simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
                have hsub : skipIdx (A.size + k) j - (A.size + Cp.size + 1) = j - (A.size + PlaneForest.size C + 1) := by
                  rw [hskip_gtC j (by omega), hC.hsize]; omega
                rw [hsub]
        · have hiR' : ¬ skipIdx (A.size + k) i = A.size + Cp.size := by rw [hskip_gtC i (by omega), hC.hsize]; omega
          simp only [hiR', ↓reduceIte]; simp only [hiR, ↓reduceIte]
          have hsubi : skipIdx (A.size + k) i - (A.size + Cp.size + 1) = i - (A.size + PlaneForest.size C + 1) := by
            rw [hskip_gtC i (by omega), hC.hsize]; omega
          rw [hsubi]
          rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := i - (A.size + PlaneForest.size C + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
          by_cases hjA : j < A.size
          · simp only [hskip_ltA j hjA, hjA, ↓reduceIte]
          · have hjA' : ¬ skipIdx (A.size + k) j < A.size := by unfold skipIdx; split_ifs <;> omega
            simp only [hjA, hjA', ↓reduceIte]
            by_cases hjC : j < A.size + PlaneForest.size C
            · have hjC' : skipIdx (A.size + k) j < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
              simp only [hjC, hjC', ↓reduceIte]
              rw [hb, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
            · have hjC' : ¬ skipIdx (A.size + k) j < A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
              simp only [hjC, hjC', ↓reduceIte]
              by_cases hjR : j = A.size + PlaneForest.size C
              · have hjR' : skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
                simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
              · have hjR' : ¬ skipIdx (A.size + k) j = A.size + Cp.size := by rw [hskip_gtC j (by omega), hC.hsize]; omega
                simp only [hjR', ↓reduceIte]; simp only [hjR, ↓reduceIte]
                have hsubj : skipIdx (A.size + k) j - (A.size + Cp.size + 1) = j - (A.size + PlaneForest.size C + 1) := by
                  rw [hskip_gtC j (by omega), hC.hsize]; omega
                rw [hsubj]
  · intro j hj
    rw [hleaf, postPaths_inside_getElem! A B Cp (by have := hC.hsize; omega)]
    by_cases h1 : j < A.size
    · simp only [h1, ↓reduceIte]
      rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
      rw [ha]; exact isProperAnc_false_of_head_ne (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j < A.size + Cp.size
      · simp only [h2, ↓reduceIte]
        cases hc : isProperAnc (A.length :: (postPaths Cp)[k]!) (A.length :: (postPaths Cp)[j - A.size]!)
        · rfl
        · exfalso
          have h' := ((isProperAnc_cons_iff _ _ _ _).mp hc).2
          rw [hC.leaf_no_desc (j - A.size) (by omega)] at h'; cases h'
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j = A.size + Cp.size
        · simp only [h3, ↓reduceIte]
          rcases postPaths_getElem!_head_lt Cp (j := k) (by have := hC.hk; have := hC.hsize; omega) with ⟨c, rc, hc, _⟩
          rw [hc]; simp [isProperAnc]
        · simp only [h3, ↓reduceIte]
          rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - (A.size + Cp.size + 1)) (by have := hC.hsize; omega) with ⟨b, rb, hb, hb1, _⟩
          rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
  · intro i hi hanc
    have hltS : A.size + k < (A ++ [PNode.node C] ++ B).size := by have := hC.hk; omega
    refine ⟨hltS, ?_⟩
    have hsi : skipIdx (A.size + k) i < A.size + Cp.size + 1 + B.size := by
      have := hC.hk; have := hC.hsize
      have := skipIdx_lt (k := A.size + k) (i := i) (n := (A ++ [PNode.node C] ++ B).size)
      omega
    rw [hleaf, postPaths_inside_getElem! A B Cp hsi] at hanc
    by_cases hiA : i < A.size
    · have hiEq : skipIdx (A.size + k) i = i := by unfold skipIdx; split_ifs <;> omega
      simp only [hiEq, hiA, ↓reduceIte] at hanc
      rcases postPathsForest_getElem!_head_lt 0 A hiA with ⟨a, ra, ha, _, ha2⟩
      rw [ha, isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc
    · have hiA' : ¬ skipIdx (A.size + k) i < A.size := by unfold skipIdx; split_ifs <;> omega
      simp only [hiA', ↓reduceIte] at hanc
      by_cases hiC : i < A.size + PlaneForest.size C
      · have hiC' : skipIdx (A.size + k) i < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
        simp only [hiC', ↓reduceIte] at hanc
        have hsub : skipIdx (A.size + k) i - A.size = skipIdx k (i - A.size) := by unfold skipIdx; split_ifs <;> omega
        rw [hsub, isProperAnc_cons_iff] at hanc
        rcases hC.leaf_anc_imp (i - A.size) (by omega) hanc.2 with ⟨hkC, hEq | hAnc⟩
        · left; omega
        · right
          rw [postPaths_inside_getElem! A B C (by omega), postPaths_inside_getElem! A B C (by omega)]
          simp only [hiA, hiC, show ¬ A.size + k < A.size by omega, show A.size + k < A.size + PlaneForest.size C by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, isProperAnc_cons_iff, true_and]
          exact hAnc
      · have hiC' : ¬ skipIdx (A.size + k) i < A.size + Cp.size := by
          unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
        simp only [hiC', ↓reduceIte] at hanc
        by_cases hiR : i = A.size + PlaneForest.size C
        · by_cases hkC : k < PlaneForest.size C
          · right
            rw [postPaths_inside_getElem! A B C (by omega), postPaths_inside_getElem! A B C (by omega)]
            simp only [hiA, hiC, ↓reduceIte]
            simp only [hiR, show ¬ A.size + k < A.size by omega,
              show A.size + k < A.size + PlaneForest.size C by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            rcases postPaths_getElem!_head_lt C (j := k) hkC with ⟨c, rc, hc, _⟩
            rw [hc]; simp [isProperAnc]
          · left; have := hC.hk; omega
        · have hiR' : ¬ skipIdx (A.size + k) i = A.size + Cp.size := by
            unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
          simp only [hiR', ↓reduceIte] at hanc
          have hsubB : skipIdx (A.size + k) i - (A.size + Cp.size + 1) < B.size := by
            unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
          rcases postPathsForest_getElem!_head_lt (A.length + 1) B hsubB with ⟨b, rb, hb, hb1, _⟩
          rw [hb, isProperAnc_false_of_head_ne (by omega)] at hanc; cases hanc

lemma exists_postLeafEmbed {S Sp : PlaneForest} (h : IsLeafAdd S Sp) :
    ∃ k : ℕ, PostLeafEmbed S Sp k := by
  induction h with
  | root A B => exact ⟨A.size, postLeafEmbed_root A B⟩
  | inside A B C Cp _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨A.size + k, postLeafEmbed_inside A B C Cp k hk⟩

lemma exists_postLeafSibEmbed {S Sp : PlaneForest} (h : IsLeafSiblingAdd S Sp) :
    ∃ k : ℕ, PostLeafSibEmbed S Sp k := by
  induction h with
  | sib A B =>
    have hbase : PostLeafEmbed ((A ++ [PNode.node []]) ++ B) ((A ++ [PNode.node []]) ++ [PNode.node []] ++ B) (A ++ [PNode.node []]).size :=
      postLeafEmbed_root (A ++ [PNode.node []]) B
    have h1 : (A ++ [PNode.node []]).size = A.size + 1 := by simp [PlaneForest.size_append]
    rw [h1, List.append_assoc] at hbase
    have hEq1 : A ++ ([PNode.node []] ++ B) = A ++ [PNode.node []] ++ B := by simp [List.append_assoc]
    have hEq2 : A ++ [PNode.node []] ++ [PNode.node []] ++ B = A ++ [PNode.node [], PNode.node []] ++ B := by simp [List.append_assoc]
    rw [hEq1, hEq2] at hbase
    refine ⟨A.size + 1, hbase, by omega, ?_, ?_⟩
    · intro j hj
      have hszS : (A ++ [PNode.node []] ++ B).size = A.size + 1 + B.size := by simp [PlaneForest.size_append]; omega
      have hget : ∀ u, u < A.size + 1 + B.size →
          (postPaths (A ++ [PNode.node []] ++ B))[u]! =
            if u < A.size then (postPathsForest 0 A)[u]!
            else if u = A.size then [A.length]
            else (postPathsForest (A.length + 1) B)[u - (A.size + 1)]! := by
        intro u hu
        have h := postPaths_inside_getElem! A B [] (j := u) (by simpa using hu)
        simp only [PlaneForest.size_nil, Nat.add_zero] at h
        rw [h]
        by_cases hlt : u < A.size <;> simp [hlt]
      simp only [Nat.add_sub_cancel]
      rw [hget A.size (by omega), hget j (by omega)]
      simp only [lt_irrefl, ↓reduceIte]
      by_cases h1 : j < A.size
      · simp only [h1, ↓reduceIte]
        rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
        rw [ha]; exact isProperAnc_false_of_head_ne (by omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j = A.size
        · simp only [h2, ↓reduceIte]; exact isProperAnc_irrefl _
        · simp only [h2, ↓reduceIte]
          rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - (A.size + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
          rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
    · intro i hi
      have hszS : (A ++ [PNode.node []] ++ B).size = A.size + 1 + B.size := by simp [PlaneForest.size_append]; omega
      have hL : isProperAnc ((postPaths (A ++ [PNode.node [], PNode.node []] ++ B))[skipIdx (A.size + 1) i]!)
          ((postPaths (A ++ [PNode.node [], PNode.node []] ++ B))[A.size + 1]!) = false := by
        cases hc : isProperAnc ((postPaths (A ++ [PNode.node [], PNode.node []] ++ B))[skipIdx (A.size + 1) i]!)
            ((postPaths (A ++ [PNode.node [], PNode.node []] ++ B))[A.size + 1]!)
        · rfl
        · exfalso
          have hcat : A ++ [PNode.node [], PNode.node []] ++ B = (A ++ [PNode.node []]) ++ [PNode.node []] ++ B := by
            simp [List.append_assoc]
          rw [hcat] at hc
          have hszA1 : (A ++ [PNode.node []]).size = A.size + 1 := by simp [PlaneForest.size_append]
          have hsi : skipIdx (A.size + 1) i < (A ++ [PNode.node []]).size + 0 + 1 + B.size := by
            unfold skipIdx; split_ifs <;> omega
          rw [postPaths_inside_getElem! (A ++ [PNode.node []]) B [] hsi,
              postPaths_inside_getElem! (A ++ [PNode.node []]) B [] (by omega)] at hc
          simp only [PlaneForest.size_nil, Nat.add_zero, hszA1, lt_irrefl, ↓reduceIte,
            List.length_append, List.length_singleton] at hc
          by_cases hlt : skipIdx (A.size + 1) i < A.size + 1
          · simp only [hlt, ↓reduceIte] at hc
            rcases postPathsForest_getElem!_head_lt 0 (A ++ [PNode.node []]) (j := skipIdx (A.size + 1) i) (by omega) with ⟨a, ra, ha, _, ha2⟩
            simp only [List.length_append, List.length_singleton, Nat.zero_add] at ha2
            rw [ha, isProperAnc_false_of_head_ne (by omega)] at hc; cases hc
          · have hne : skipIdx (A.size + 1) i ≠ A.size + 1 := skipIdx_ne
            simp only [hlt, hne, ↓reduceIte] at hc
            rcases postPathsForest_getElem!_head_lt (A.length + 1 + 1) B (j := skipIdx (A.size + 1) i - (A.size + 1 + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
            rw [hb, isProperAnc_false_of_head_ne (by omega)] at hc; cases hc
      have hR : isProperAnc ((postPaths (A ++ [PNode.node []] ++ B))[i]!)
          ((postPaths (A ++ [PNode.node []] ++ B))[A.size]!) = false := by
        rw [postPaths_inside_getElem! A B [] (by simp; omega),
            postPaths_inside_getElem! A B [] (by simp; omega)]
        simp only [PlaneForest.size_nil, Nat.add_zero, lt_irrefl, ↓reduceIte]
        by_cases h1 : i < A.size
        · simp only [h1, ↓reduceIte]
          rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
          rw [ha]; exact isProperAnc_false_of_head_ne (by omega)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : i = A.size
          · simp only [h2, ↓reduceIte]; exact isProperAnc_irrefl _
          · simp only [h2, ↓reduceIte]
            rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := i - (A.size + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
            rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
      simp only [Nat.add_sub_cancel]
      rw [hL, hR]
  | inside A B C Cp _ ih =>
    rcases ih with ⟨k, hC⟩
    have hbase := postLeafEmbed_inside A B C Cp k hC.toPostLeafEmbed
    have hszS : (A ++ [PNode.node C] ++ B).size = A.size + PlaneForest.size C + 1 + B.size := by
      simp [PlaneForest.size_append]; omega
    refine ⟨A.size + k, hbase, by have := hC.hk_pos; omega, ?_, ?_⟩
    · intro j hj
      have hsib : (postPaths (A ++ [PNode.node C] ++ B))[A.size + k - 1]! =
          A.length :: (postPaths C)[k - 1]! := by
        rw [postPaths_inside_getElem! A B C (by have := hC.hk; have := hC.hk_pos; omega)]
        have h1 : ¬ A.size + k - 1 < A.size := by have := hC.hk_pos; omega
        have h2 : A.size + k - 1 < A.size + PlaneForest.size C := by have := hC.hk; have := hC.hk_pos; omega
        simp only [h1, h2, ↓reduceIte, show A.size + k - 1 - A.size = k - 1 by have := hC.hk_pos; omega]
      rw [hsib, postPaths_inside_getElem! A B C (by omega)]
      by_cases h1 : j < A.size
      · simp only [h1, ↓reduceIte]
        rcases postPathsForest_getElem!_head_lt 0 A h1 with ⟨a, ra, ha, _, ha2⟩
        rw [ha]; exact isProperAnc_false_of_head_ne (by omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j < A.size + PlaneForest.size C
        · simp only [h2, ↓reduceIte]
          cases hc : isProperAnc (A.length :: (postPaths C)[k - 1]!) (A.length :: (postPaths C)[j - A.size]!)
          · rfl
          · exfalso
            have h' := ((isProperAnc_cons_iff _ _ _ _).mp hc).2
            rw [hC.sib_no_desc (j - A.size) (by omega)] at h'; cases h'
        · simp only [h2, ↓reduceIte]
          by_cases h3 : j = A.size + PlaneForest.size C
          · simp only [h3, ↓reduceIte]
            rcases postPaths_getElem!_head_lt C (j := k - 1) (by have := hC.hk; have := hC.hk_pos; omega) with ⟨c, rc, hc, _⟩
            rw [hc]; simp [isProperAnc]
          · simp only [h3, ↓reduceIte]
            rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := j - (A.size + PlaneForest.size C + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
            rw [hb]; exact isProperAnc_false_of_head_ne (by omega)
    · intro i hi
      have hsi : skipIdx (A.size + k) i < A.size + Cp.size + 1 + B.size := by
        have := hC.hk; have := hC.hsize
        have := skipIdx_lt (k := A.size + k) (i := i) (n := (A ++ [PNode.node C] ++ B).size)
        omega
      rw [postPaths_inside_getElem! A B Cp hsi,
          postPaths_inside_getElem! A B Cp (by have := hC.hk; have := hC.hsize; omega),
          postPaths_inside_getElem! A B C (by omega),
          postPaths_inside_getElem! A B C (by have := hC.hk; have := hC.hk_pos; omega)]
      have hlt_k : A.size + k < A.size + Cp.size := by have := hC.hk; have := hC.hsize; omega
      have hlt_k1 : A.size + k - 1 < A.size + PlaneForest.size C := by have := hC.hk; have := hC.hk_pos; omega
      have hge_k1 : ¬ A.size + k - 1 < A.size := by have := hC.hk_pos; omega
      simp only [show ¬ A.size + k < A.size by omega, hlt_k, hge_k1, hlt_k1, ↓reduceIte,
        Nat.add_sub_cancel_left, show A.size + k - 1 - A.size = k - 1 by have := hC.hk_pos; omega]
      by_cases hiA : i < A.size
      · have hiEq : skipIdx (A.size + k) i = i := by unfold skipIdx; split_ifs <;> omega
        simp only [hiEq, hiA, ↓reduceIte]
        rcases postPathsForest_getElem!_head_lt 0 A hiA with ⟨a, ra, ha, _, ha2⟩
        rw [ha, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]
      · have hiA' : ¬ skipIdx (A.size + k) i < A.size := by unfold skipIdx; split_ifs <;> omega
        simp only [hiA, hiA', ↓reduceIte]
        by_cases hiC : i < A.size + PlaneForest.size C
        · have hiC' : skipIdx (A.size + k) i < A.size + Cp.size := by unfold skipIdx; have := hC.hsize; split_ifs <;> omega
          have hsub : skipIdx (A.size + k) i - A.size = skipIdx k (i - A.size) := by unfold skipIdx; split_ifs <;> omega
          simp only [hiC, hiC', hsub, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [isProperAnc_cons_iff, true_and, hC.leaf_anc_eq_sib (i - A.size) (by omega)]
        · have hiC' : ¬ skipIdx (A.size + k) i < A.size + Cp.size := by
            unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
          simp only [hiC, hiC', ↓reduceIte]
          by_cases hiR : i = A.size + PlaneForest.size C
          · have hiR' : skipIdx (A.size + k) i = A.size + Cp.size := by
              unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
            simp only [hiR', ↓reduceIte]; simp only [hiR, ↓reduceIte]
            rcases postPaths_getElem!_head_lt C (j := k - 1) (by have := hC.hk; have := hC.hk_pos; omega) with ⟨c1, rc1, hc1, _⟩
            rcases postPaths_getElem!_head_lt Cp (j := k) (by have := hC.hk; have := hC.hsize; omega) with ⟨c2, rc2, hc2, _⟩
            rw [hc1, hc2]; rfl
          · have hiR' : ¬ skipIdx (A.size + k) i = A.size + Cp.size := by
              unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
            simp only [hiR', ↓reduceIte]; simp only [hiR, ↓reduceIte]
            have hsub1 : skipIdx (A.size + k) i - (A.size + Cp.size + 1) = i - (A.size + PlaneForest.size C + 1) := by
              unfold skipIdx; have := hC.hk; have := hC.hsize; split_ifs <;> omega
            rw [hsub1]
            rcases postPathsForest_getElem!_head_lt (A.length + 1) B (j := i - (A.size + PlaneForest.size C + 1)) (by omega) with ⟨b, rb, hb, hb1, _⟩
            rw [hb, isProperAnc_false_of_head_ne (by omega), isProperAnc_false_of_head_ne (by omega)]


def totalSize : List PlaneForest → ℕ
  | [] => 0
  | A :: As => A.size + totalSize As

@[simp] lemma totalSize_nil : totalSize [] = 0 := rfl
@[simp] lemma totalSize_cons (A : PlaneForest) (As : List PlaneForest) :
    totalSize (A :: As) = A.size + totalSize As := rfl

lemma totalSize_append (As Bs : List PlaneForest) :
    totalSize (As ++ Bs) = totalSize As + totalSize Bs := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih, Nat.add_assoc]

lemma totalSize_replicate_nil (n : ℕ) : totalSize (List.replicate n ([] : PlaneForest)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

noncomputable def listBfsWeight (t0 γ : ENNReal) : List PlaneForest → ENNReal
  | [] => 1
  | A :: As => bfsForestWeight t0 γ A * listBfsWeight t0 γ As

mutual
  def rightSpineNode : PNode → ℕ
    | PNode.node C => 1 + rightSpineEnd C

  def rightSpineEnd : PlaneForest → ℕ
    | [] => 0
    | [t] => rightSpineNode t
    | _ :: t :: ts => rightSpineEnd (t :: ts)
end

mutual
  def rightSpineNodePreIdxs (offset : ℕ) : PNode → List ℕ
    | PNode.node C => offset :: rightSpineEndPreIdxs (offset + 1) C

  def rightSpineEndPreIdxs (offset : ℕ) : PlaneForest → List ℕ
    | [] => []
    | [t] => rightSpineNodePreIdxs offset t
    | t :: t2 :: ts => rightSpineEndPreIdxs (offset + t.size) (t2 :: ts)
end

def cutSpinePreIdxs (offset : ℕ) : PlaneForest → ℕ → List ℕ
  | _, 0 => []
  | [], _ + 1 => []
  | PNode.node C :: ts, k + 1 =>
    if k < PlaneForest.size C then
      cutSpinePreIdxs (offset + 1) C k
    else if k = PlaneForest.size C then
      offset :: rightSpineEndPreIdxs (offset + 1) C
    else
      cutSpinePreIdxs (offset + 1 + PlaneForest.size C) ts (k - PlaneForest.size C)

def cutSpineLen (U : PlaneForest) (k : ℕ) : ℕ := (cutSpinePreIdxs 0 U k).length

lemma length_rightSpineEndPreIdxs :
    ∀ (F : PlaneForest) (off : ℕ), (rightSpineEndPreIdxs off F).length = rightSpineEnd F := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (off : ℕ), (rightSpineEndPreIdxs off F).length = rightSpineEnd F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz off
      match F with
      | [] => rfl
      | [PNode.node C] =>
        simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs, rightSpineEnd, rightSpineNode, List.length_cons]
        have hC : PlaneForest.size C < n := by simp at hsz; omega
        have := ih (PlaneForest.size C) hC C (le_refl _) (off + 1)
        omega
      | t :: t2 :: ts =>
        simp only [rightSpineEndPreIdxs, rightSpineEnd]
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz
        exact ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) (off + t.size)
  exact fun F off => hmain F.size F (le_refl _) off

lemma rightSpineEndPreIdxs_shift (F : PlaneForest) (off : ℕ) :
    rightSpineEndPreIdxs off F = (rightSpineEndPreIdxs 0 F).map (· + off) := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (off : ℕ), rightSpineEndPreIdxs off F = (rightSpineEndPreIdxs 0 F).map (· + off) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz off
      match F with
      | [] => rfl
      | [PNode.node C] =>
        simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs, List.map_cons, Nat.zero_add]
        congr 1
        have hC : PlaneForest.size C < n := by simp at hsz; omega
        have h1 := ih (PlaneForest.size C) hC C (le_refl _) (off + 1)
        have h2 := ih (PlaneForest.size C) hC C (le_refl _) 1
        rw [h1, h2, List.map_map]
        apply List.map_congr_left; intro x _; simp; omega
      | t :: t2 :: ts =>
        simp only [rightSpineEndPreIdxs]
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz
        have h1 := ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) (off + t.size)
        have h2 := ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) t.size
        rw [Nat.zero_add, h1, h2, List.map_map]
        apply List.map_congr_left; intro x _; simp; omega
  exact hmain F.size F (le_refl _) off

lemma cutSpinePreIdxs_shift (U : PlaneForest) (k off : ℕ) :
    cutSpinePreIdxs off U k = (cutSpinePreIdxs 0 U k).map (· + off) := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k off : ℕ), cutSpinePreIdxs off U k = (cutSpinePreIdxs 0 U k).map (· + off) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k off
      match U, k with
      | _, 0 => simp [cutSpinePreIdxs]
      | [], _ + 1 => simp [cutSpinePreIdxs]
      | PNode.node C :: ts, k + 1 =>
        simp only [cutSpinePreIdxs]
        split_ifs with h1 h2
        · have hC : PlaneForest.size C < n := by simp at hsz; omega
          have ha := ih (PlaneForest.size C) hC C (le_refl _) k (off + 1)
          have hb := ih (PlaneForest.size C) hC C (le_refl _) k 1
          rw [ha, hb, List.map_map]
          apply List.map_congr_left; intro x _; simp; omega
        · simp only [List.map_cons, Nat.zero_add]
          congr 1
          rw [rightSpineEndPreIdxs_shift C (off + 1), rightSpineEndPreIdxs_shift C 1, List.map_map]
          apply List.map_congr_left; intro x _; simp; omega
        · have hts : PlaneForest.size ts < n := by simp at hsz; omega
          have ha := ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) (off + 1 + PlaneForest.size C)
          have hb := ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) (0 + 1 + PlaneForest.size C)
          rw [ha, hb, List.map_map]
          apply List.map_congr_left; intro x _; simp; omega
  exact hmain U.size U (le_refl _) k off

lemma cutSpineLen_cons_lt (C ts : PlaneForest) {k : ℕ} (h : k < C.size) :
    cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k := by
  unfold cutSpineLen; rw [cutSpinePreIdxs]; simp only [h, ↓reduceIte]
  rw [cutSpinePreIdxs_shift C k 1, List.length_map]

lemma cutSpineLen_cons_eq (C ts : PlaneForest) {k : ℕ} (h : k = C.size) :
    cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C := by
  subst h
  unfold cutSpineLen; rw [cutSpinePreIdxs]
  simp only [lt_irrefl, ↓reduceIte, List.length_cons, length_rightSpineEndPreIdxs]
  omega

lemma cutSpineLen_cons_gt (C ts : PlaneForest) {k : ℕ} (h : C.size < k) :
    cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - C.size) := by
  unfold cutSpineLen; rw [cutSpinePreIdxs]
  simp only [show ¬ k < C.size by omega, show ¬ k = C.size by omega, ↓reduceIte]
  rw [cutSpinePreIdxs_shift ts (k - C.size) (0 + 1 + C.size), List.length_map]

lemma cutSpinePreIdxs_mem_lt (U : PlaneForest) (k : ℕ) (hk : k ≤ U.size)
    {x : ℕ} (hx : x ∈ cutSpinePreIdxs 0 U k) : x < k := by
  have hgen : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      (∀ (off x : ℕ), x ∈ rightSpineEndPreIdxs off F → off ≤ x ∧ x < off + F.size) ∧
      (∀ (k off x : ℕ), k ≤ F.size → x ∈ cutSpinePreIdxs off F k → off ≤ x ∧ x < off + k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hF
      constructor
      · intro off x hx
        match F with
        | [] => simp [rightSpineEndPreIdxs] at hx
        | [PNode.node C] =>
          simp only [rightSpineEndPreIdxs, rightSpineNodePreIdxs, List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · have hC : PlaneForest.size C < n := by simp at hF; omega
            have := (ih (PlaneForest.size C) hC C (le_refl _)).1 (off + 1) x hx
            simp; omega
        | t :: t2 :: ts =>
          simp only [rightSpineEndPreIdxs] at hx
          have ht1 : 1 ≤ t.size := by cases t; simp
          rw [PlaneForest.size_cons] at hF ⊢
          have := (ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _)).1 (off + t.size) x hx
          omega
      · intro k off x hk hx
        match F, k with
        | _, 0 => simp [cutSpinePreIdxs] at hx
        | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
        | PNode.node C :: ts, k + 1 =>
          simp only [cutSpinePreIdxs] at hx
          split_ifs at hx with h1 h2
          · have hC : PlaneForest.size C < n := by simp at hF; omega
            have := (ih (PlaneForest.size C) hC C (le_refl _)).2 k (off + 1) x (by omega) hx
            omega
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have hC : PlaneForest.size C < n := by simp at hF; omega
              have := (ih (PlaneForest.size C) hC C (le_refl _)).1 (off + 1) x hx
              omega
          · have hts : PlaneForest.size ts < n := by simp at hF; omega
            have := (ih (PlaneForest.size ts) hts ts (le_refl _)).2 (k - PlaneForest.size C) (off + 1 + PlaneForest.size C) x
              (by simp at hk; omega) hx
            omega
  have := (hgen U.size U (le_refl _)).2 k 0 x hk hx
  omega

mutual
  def attachRightNode : PNode → List PlaneForest → PNode
    | PNode.node C, [] => PNode.node C
    | PNode.node C, As => PNode.node (attachRightEnd C As)

  def attachRightEnd : PlaneForest → List PlaneForest → PlaneForest
    | F, [] => F
    | [], A0 :: _ => A0
    | [t], A0 :: As' => attachRightNode t As' :: A0
    | t :: t2 :: ts, As => t :: attachRightEnd (t2 :: ts) As
end

def attachAtCut : PlaneForest → ℕ → List PlaneForest → PlaneForest
  | U, 0, [] => U
  | U, 0, A0 :: _ => A0 ++ U
  | [], _ + 1, _ => []
  | PNode.node C :: ts, k + 1, As =>
    if k < PlaneForest.size C then
      PNode.node (attachAtCut C k As) :: ts
    else if k = PlaneForest.size C then
      match As with
      | [] => PNode.node C :: ts
      | A0 :: As' => PNode.node (attachRightEnd C As') :: (A0 ++ ts)
    else
      PNode.node C :: attachAtCut ts (k - PlaneForest.size C) As

lemma attachRightEnd_nil_pad :
    ∀ (m : ℕ) (F : PlaneForest), attachRightEnd F (List.replicate m []) = F := by
  intro m
  induction m with
  | zero => intro F; simp [attachRightEnd]
  | succ m ihm =>
    have hstep : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
        attachRightEnd F ([] :: List.replicate m []) = F := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro F hsz
        match F with
        | [] => rfl
        | [PNode.node C] =>
          change attachRightNode (PNode.node C) (List.replicate m []) :: [] = [PNode.node C]
          cases m with
          | zero => rfl
          | succ m' =>
            change [PNode.node (attachRightEnd C (List.replicate (m' + 1) []))] = [PNode.node C]
            rw [ihm C]
        | t :: t2 :: ts =>
          change t :: attachRightEnd (t2 :: ts) ([] :: List.replicate m []) = t :: t2 :: ts
          have ht1 : 1 ≤ t.size := by cases t; simp
          rw [PlaneForest.size_cons] at hsz
          rw [ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _)]
    intro F
    rw [List.replicate_succ]
    exact hstep F.size F (le_refl _)

lemma attachRightEnd_append_nil_pad :
    ∀ (F : PlaneForest) (As : List PlaneForest) (m : ℕ),
      attachRightEnd F (As ++ List.replicate m []) = attachRightEnd F As := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (As : List PlaneForest) (m : ℕ),
        attachRightEnd F (As ++ List.replicate m []) = attachRightEnd F As := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz As m
      cases As with
      | nil =>
        simpa [attachRightEnd] using attachRightEnd_nil_pad m F
      | cons A0 As' =>
        match F with
        | [] => simp [attachRightEnd]
        | [PNode.node C] =>
          simp only [List.cons_append, attachRightEnd]
          congr 1
          cases As' with
          | nil =>
            change attachRightNode (PNode.node C) (List.replicate m []) = PNode.node C
            cases m with
            | zero => rfl
            | succ m' =>
              change PNode.node (attachRightEnd C (List.replicate (m' + 1) [])) = PNode.node C
              rw [attachRightEnd_nil_pad]
          | cons A1 As'' =>
            change PNode.node (attachRightEnd C ((A1 :: As'') ++ List.replicate m [])) =
              PNode.node (attachRightEnd C (A1 :: As''))
            have hC : PlaneForest.size C < n := by simp at hsz; omega
            rw [ih (PlaneForest.size C) hC C (le_refl _) (A1 :: As'') m]
        | t :: t2 :: ts =>
          simp only [List.cons_append, attachRightEnd]
          have ht1 : 1 ≤ t.size := by cases t; simp
          rw [PlaneForest.size_cons] at hsz
          congr 1
          exact ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) (A0 :: As') m
  exact fun F As m => hmain F.size F (le_refl _) As m

lemma attachAtCut_replicate_nil :
    ∀ (U : PlaneForest) (k m : ℕ), attachAtCut U k (List.replicate m []) = U := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k m : ℕ), attachAtCut U k (List.replicate m []) = U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k m
      match U, k with
      | U, 0 =>
        cases m with
        | zero => simp [attachAtCut]
        | succ m' => simp [List.replicate_succ, attachAtCut]
      | [], _ + 1 => simp [attachAtCut]
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hC : PlaneForest.size C < n := by simp at hsz; omega
          rw [ih (PlaneForest.size C) hC C (le_refl _) k m]
        · cases m with
          | zero => rfl
          | succ m' => simp [List.replicate_succ, attachRightEnd_nil_pad]
        · have hts : PlaneForest.size ts < n := by simp at hsz; omega
          rw [ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) m]
  exact fun U k m => hmain U.size U (le_refl _) k m

lemma size_attachRightEnd :
    ∀ (F : PlaneForest) (As : List PlaneForest),
      As.length ≤ 1 + rightSpineEnd F →
      (attachRightEnd F As).size = F.size + totalSize As := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (As : List PlaneForest), As.length ≤ 1 + rightSpineEnd F →
        (attachRightEnd F As).size = F.size + totalSize As := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz As hlen
      cases As with
      | nil => simp [attachRightEnd]
      | cons A0 As' =>
        match F with
        | [] =>
          simp only [rightSpineEnd, List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'; simp [attachRightEnd]
        | [PNode.node C] =>
          simp only [rightSpineEnd, rightSpineNode, List.length_cons] at hlen
          simp only [attachRightEnd, PlaneForest.size_cons, totalSize_cons, PlaneForest.size_nil, Nat.add_zero]
          cases As' with
          | nil =>
            change (PNode.node C).size + A0.size = (PNode.node C).size + (A0.size + 0)
            omega
          | cons A1 As'' =>
            change (PNode.node (attachRightEnd C (A1 :: As''))).size + A0.size =
              (PNode.node C).size + (A0.size + totalSize (A1 :: As''))
            have hC : PlaneForest.size C < n := by simp at hsz; omega
            simp only [PNode.size_node]
            rw [ih (PlaneForest.size C) hC C (le_refl _) (A1 :: As'') (by simp at hlen ⊢; omega)]
            omega
        | t :: t2 :: ts =>
          simp only [rightSpineEnd] at hlen
          simp only [attachRightEnd]
          rw [PlaneForest.size_cons, PlaneForest.size_cons]
          have ht1 : 1 ≤ t.size := by cases t; simp
          rw [PlaneForest.size_cons] at hsz
          rw [ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) (A0 :: As') hlen]
          omega
  exact fun F As hlen => hmain F.size F (le_refl _) As hlen

lemma size_attachAtCut :
    ∀ (U : PlaneForest) (k : ℕ) (As : List PlaneForest),
      k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
      (attachAtCut U k As).size = U.size + totalSize As := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k : ℕ) (As : List PlaneForest),
        k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
        (attachAtCut U k As).size = U.size + totalSize As := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k As hk hlen
      match U, k with
      | U, 0 =>
        cases As with
        | nil => simp [attachAtCut]
        | cons A0 As' =>
          simp only [cutSpineLen, cutSpinePreIdxs, List.length_nil, Nat.add_zero, List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'
          simp [attachAtCut, PlaneForest.size_append]; omega
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hlen
          have hC : PlaneForest.size C < n := by simp at hsz; omega
          simp only [PlaneForest.size_cons, PNode.size_node]
          rw [ih (PlaneForest.size C) hC C (le_refl _) k As (by omega) hlen]
          omega
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hlen
          cases As with
          | nil => simp
          | cons A0 As' =>
            simp only [PlaneForest.size_cons, PNode.size_node, PlaneForest.size_append, totalSize_cons]
            rw [size_attachRightEnd C As' (by simp at hlen; omega)]
            omega
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hlen
          have hts : PlaneForest.size ts < n := by simp at hsz; omega
          simp only [PlaneForest.size_cons]
          rw [ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) As (by simp at hk; omega) hlen]
          omega
  exact fun U k As hk hlen => hmain U.size U (le_refl _) k As hk hlen

def splitPrefixBySize : PlaneForest → ℕ → PlaneForest × PlaneForest
  | F, 0 => ([], F)
  | [], _ + 1 => ([], [])
  | t :: ts, M =>
    if t.size ≤ M then
      let p := splitPrefixBySize ts (M - t.size)
      (t :: p.1, p.2)
    else
      ([], t :: ts)

lemma splitPrefixBySize_append (A R : PlaneForest) :
    splitPrefixBySize (A ++ R) A.size = (A, R) := by
  induction A with
  | nil => simp [splitPrefixBySize]
  | cons t ts ih =>
    simp only [List.cons_append, PlaneForest.size_cons]
    have ht1 : 1 ≤ t.size := by cases t; simp
    have hpos : ∃ m, t.size + PlaneForest.size ts = m + 1 := ⟨t.size + PlaneForest.size ts - 1, by omega⟩
    rcases hpos with ⟨m, hm⟩
    rw [hm]
    have hle : t.size ≤ m + 1 := by omega
    have hsub : m + 1 - t.size = PlaneForest.size ts := by omega
    simp only [splitPrefixBySize, hle, ↓reduceIte, hsub, ih]

def detachRightEnd : PlaneForest → ℕ → PlaneForest × List PlaneForest
  | U', 0 => ([], [U'])
  | [], _ + 1 => ([], [])
  | PNode.node C' :: ts, keep + 1 =>
    if PlaneForest.size C' < keep then
      let p := detachRightEnd ts (keep - PlaneForest.size C')
      (PNode.node C' :: p.1, p.2)
    else
      let p := detachRightEnd C' keep
      ([PNode.node p.1], ts :: p.2)

lemma detachRightEnd_attachRightEnd :
    ∀ (F : PlaneForest) (As : List PlaneForest),
      As.length ≤ 1 + rightSpineEnd F →
      detachRightEnd (attachRightEnd F As) F.size =
        (F, As ++ List.replicate (1 + rightSpineEnd F - As.length) []) := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (As : List PlaneForest), As.length ≤ 1 + rightSpineEnd F →
        detachRightEnd (attachRightEnd F As) F.size =
          (F, As ++ List.replicate (1 + rightSpineEnd F - As.length) []) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz As hlen
      match F with
      | [] =>
        simp only [rightSpineEnd, PlaneForest.size_nil] at hlen ⊢
        cases As with
        | nil => simp [attachRightEnd, detachRightEnd]
        | cons A0 As' =>
          simp only [List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'; simp [attachRightEnd, detachRightEnd]
      | [PNode.node C] =>
        simp only [rightSpineEnd, rightSpineNode, PlaneForest.size_cons, PNode.size_node,
          PlaneForest.size_nil, Nat.add_zero] at hlen ⊢
        have h1 : 1 + PlaneForest.size C = PlaneForest.size C + 1 := by omega
        have hC : PlaneForest.size C < n := by simp at hsz; omega
        rw [h1]
        cases As with
        | nil =>
          simp only [attachRightEnd, detachRightEnd, lt_irrefl, ↓reduceIte, List.length_nil,
            Nat.sub_zero, List.nil_append]
          have hrec := ih (PlaneForest.size C) hC C (le_refl _) [] (by simp)
          simp only [attachRightEnd, List.length_nil, Nat.sub_zero, List.nil_append] at hrec
          rw [hrec, show 1 + (1 + rightSpineEnd C) = (1 + rightSpineEnd C) + 1 by omega, List.replicate_succ]
        | cons A0 As' =>
          simp only [attachRightEnd, List.length_cons] at hlen ⊢
          cases As' with
          | nil =>
            change detachRightEnd (PNode.node C :: A0) (PlaneForest.size C + 1) =
              ([PNode.node C], [A0] ++ List.replicate (1 + (1 + rightSpineEnd C) - 1) [])
            simp only [detachRightEnd, lt_irrefl, ↓reduceIte]
            have hrec := ih (PlaneForest.size C) hC C (le_refl _) [] (by simp)
            simp only [attachRightEnd, List.length_nil, Nat.sub_zero, List.nil_append] at hrec
            rw [hrec]
            simp [show 1 + (1 + rightSpineEnd C) - 1 = 1 + rightSpineEnd C by omega]
          | cons A1 As'' =>
            change detachRightEnd (PNode.node (attachRightEnd C (A1 :: As'')) :: A0) (PlaneForest.size C + 1) =
              ([PNode.node C], (A0 :: A1 :: As'') ++ List.replicate (1 + (1 + rightSpineEnd C) - ((A1 :: As'').length + 1)) [])
            simp only [detachRightEnd]
            have hsz' : (attachRightEnd C (A1 :: As'')).size = PlaneForest.size C + totalSize (A1 :: As'') :=
              size_attachRightEnd C (A1 :: As'') (by omega)
            have hnotlt : ¬ (attachRightEnd C (A1 :: As'')).size < PlaneForest.size C := by omega
            simp only [hnotlt, ↓reduceIte]
            have hrec := ih (PlaneForest.size C) hC C (le_refl _) (A1 :: As'') (by omega)
            rw [hrec]
            simp only [Prod.mk.injEq, true_and, List.cons_append, List.cons.injEq, List.append_cancel_left_eq]
            congr 1; simp only [List.length_cons]; omega
      | PNode.node C :: t2 :: ts =>
        simp only [rightSpineEnd] at hlen ⊢
        have hsz_eq : PlaneForest.size (PNode.node C :: t2 :: ts) =
            (PlaneForest.size C + PlaneForest.size (t2 :: ts)) + 1 := by
          rw [PlaneForest.size_cons, PNode.size_node]; omega
        have hpos_t2 : 1 ≤ PlaneForest.size (t2 :: ts) := by cases t2; simp; omega
        have htail_lt : PlaneForest.size (t2 :: ts) < n := by
          rw [PlaneForest.size_cons, PNode.size_node] at hsz; omega
        cases As with
        | nil =>
          simp only [attachRightEnd, hsz_eq, detachRightEnd]
          have hlt : PlaneForest.size C < PlaneForest.size C + PlaneForest.size (t2 :: ts) := by omega
          simp only [hlt, ↓reduceIte, show PlaneForest.size C + PlaneForest.size (t2 :: ts) - PlaneForest.size C = PlaneForest.size (t2 :: ts) by omega]
          have hrec := ih (PlaneForest.size (t2 :: ts)) htail_lt (t2 :: ts) (le_refl _) [] (by omega)
          simp only [attachRightEnd] at hrec
          rw [hrec]
        | cons A0 As' =>
          simp only [attachRightEnd, hsz_eq, detachRightEnd]
          have hlt : PlaneForest.size C < PlaneForest.size C + PlaneForest.size (t2 :: ts) := by omega
          simp only [hlt, ↓reduceIte, show PlaneForest.size C + PlaneForest.size (t2 :: ts) - PlaneForest.size C = PlaneForest.size (t2 :: ts) by omega]
          have hrec := ih (PlaneForest.size (t2 :: ts)) htail_lt (t2 :: ts) (le_refl _) (A0 :: As') hlen
          rw [hrec]
  exact fun F As hlen => hmain F.size F (le_refl _) As hlen

def detachAtCut : PlaneForest → ℕ → ℕ → PlaneForest × List PlaneForest
  | U', 0, M =>
    let p := splitPrefixBySize U' M
    (p.2, [p.1])
  | [], _ + 1, _ => ([], [])
  | PNode.node C' :: ts, k + 1, M =>
    if k + M < PlaneForest.size C' then
      let p := detachAtCut C' k M
      (PNode.node p.1 :: ts, p.2)
    else if k ≤ PlaneForest.size C' then
      let m_inner := PlaneForest.size C' - k
      let m_A0 := M - m_inner
      let pC := detachRightEnd C' k
      let pR := splitPrefixBySize ts m_A0
      (PNode.node pC.1 :: pR.2, pR.1 :: pC.2)
    else
      let p := detachAtCut ts (k - PlaneForest.size C') M
      (PNode.node C' :: p.1, p.2)

lemma detachAtCut_attachAtCut :
    ∀ (U : PlaneForest) (k : ℕ) (As : List PlaneForest),
      k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
      detachAtCut (attachAtCut U k As) k (totalSize As) =
        (U, As ++ List.replicate (1 + cutSpineLen U k - As.length) []) := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k : ℕ) (As : List PlaneForest),
        k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
        detachAtCut (attachAtCut U k As) k (totalSize As) =
          (U, As ++ List.replicate (1 + cutSpineLen U k - As.length) []) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k As hk hlen
      match U, k with
      | U, 0 =>
        simp only [cutSpineLen, cutSpinePreIdxs, List.length_nil, Nat.add_zero] at hlen ⊢
        cases As with
        | nil => simp [attachAtCut, detachAtCut, splitPrefixBySize]
        | cons A0 As' =>
          simp only [List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'
          simp [attachAtCut, detachAtCut, splitPrefixBySize_append]
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hlen ⊢
          have hC : PlaneForest.size C < n := by simp at hsz; omega
          simp only [detachAtCut]
          have hszC : (attachAtCut C k As).size = PlaneForest.size C + totalSize As :=
            size_attachAtCut C k As (by omega) hlen
          have hlt : k + totalSize As < (attachAtCut C k As).size := by omega
          simp only [hlt, ↓reduceIte]
          rw [ih (PlaneForest.size C) hC C (le_refl _) k As (by omega) hlen]
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hlen ⊢
          cases As with
          | nil =>
            simp only [totalSize_nil, detachAtCut, show ¬ k + 0 < PlaneForest.size C by omega,
              show k ≤ PlaneForest.size C by omega, ↓reduceIte, show PlaneForest.size C - k = 0 by omega, Nat.sub_zero,
              splitPrefixBySize, List.length_nil, List.nil_append]
            rw [h2]
            have hrec := detachRightEnd_attachRightEnd C [] (by simp)
            simp only [attachRightEnd, List.length_nil, Nat.sub_zero, List.nil_append] at hrec
            rw [hrec, show 1 + (1 + rightSpineEnd C) = (1 + rightSpineEnd C) + 1 by omega, List.replicate_succ]
          | cons A0 As' =>
            simp only [totalSize_cons, detachAtCut]
            have hszC : (attachRightEnd C As').size = PlaneForest.size C + totalSize As' :=
              size_attachRightEnd C As' (by simp at hlen; omega)
            have hnotlt : ¬ k + (A0.size + totalSize As') < (attachRightEnd C As').size := by omega
            have hle : k ≤ (attachRightEnd C As').size := by omega
            simp only [hnotlt, hle, ↓reduceIte, show (attachRightEnd C As').size - k = totalSize As' by omega,
              show A0.size + totalSize As' - totalSize As' = A0.size by omega, splitPrefixBySize_append]
            rw [h2, detachRightEnd_attachRightEnd C As' (by simp at hlen; omega)]
            simp only [Prod.mk.injEq, true_and, List.cons_append, List.cons.injEq, List.append_cancel_left_eq]
            congr 1; simp only [List.length_cons]; omega
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hlen ⊢
          have hts : PlaneForest.size ts < n := by simp at hsz; omega
          simp only [detachAtCut, show ¬ k + totalSize As < PlaneForest.size C by omega,
            show ¬ k ≤ PlaneForest.size C by omega, ↓reduceIte]
          rw [ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) As (by simp at hk; omega) hlen]
  exact fun U k As hk hlen => hmain U.size U (le_refl _) k As hk hlen

lemma G_attachRightEnd_ge {G : PlaneForest → ENNReal} {μ₀ γ : ENNReal}
    (h0 : ∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) :
    ∀ (F : PlaneForest) (As : List PlaneForest),
      As.length ≤ 1 + rightSpineEnd F →
      listBfsWeight μ₀ γ As * G F ≤ G (attachRightEnd F As) := by
  have hmain : ∀ (n : ℕ) (G : PlaneForest → ENNReal),
      (∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up) →
      (∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) →
      ∀ (F : PlaneForest) (As : List PlaneForest),
        F.size ≤ n → As.length ≤ 1 + rightSpineEnd F →
        listBfsWeight μ₀ γ As * G F ≤ G (attachRightEnd F As) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G h0 h1 F As hF hlen
      cases As with
      | nil => simp [listBfsWeight, attachRightEnd]
      | cons A0 As' =>
        match F with
        | [] =>
          simp only [rightSpineEnd, List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'
          simpa [listBfsWeight, attachRightEnd] using
            G_insert_forest_ge A0.size G h0 h1 A0 [] [] (le_refl _)
        | [PNode.node C] =>
          simp only [rightSpineEnd, rightSpineNode, List.length_cons] at hlen
          simp only [listBfsWeight, attachRightEnd]
          have hC : PlaneForest.size C < n := by simp at hF; omega
          have hstep1 : listBfsWeight μ₀ γ As' * G [PNode.node C] ≤ G [attachRightNode (PNode.node C) As'] := by
            cases As' with
            | nil => simp [listBfsWeight, attachRightNode]
            | cons A1 As'' =>
              change listBfsWeight μ₀ γ (A1 :: As'') * G [PNode.node C] ≤ G [PNode.node (attachRightEnd C (A1 :: As''))]
              let G' : PlaneForest → ENNReal := fun X => G [PNode.node X]
              have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
                fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] [] U Up h)
              have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
                fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] [] U Up h)
              exact ih (PlaneForest.size C) hC G' h0' h1' C (A1 :: As'') (le_refl _) (by simp at hlen ⊢; omega)
          have hstep2 : bfsForestWeight μ₀ γ A0 * G [attachRightNode (PNode.node C) As'] ≤
              G (attachRightNode (PNode.node C) As' :: A0) := by
            simpa using G_insert_forest_ge A0.size G h0 h1 A0 [attachRightNode (PNode.node C) As'] [] (le_refl _)
          calc
            bfsForestWeight μ₀ γ A0 * listBfsWeight μ₀ γ As' * G [PNode.node C]
              = bfsForestWeight μ₀ γ A0 * (listBfsWeight μ₀ γ As' * G [PNode.node C]) := by ring
            _ ≤ bfsForestWeight μ₀ γ A0 * G [attachRightNode (PNode.node C) As'] := by gcongr
            _ ≤ G (attachRightNode (PNode.node C) As' :: A0) := hstep2
        | t :: t2 :: ts =>
          simp only [rightSpineEnd] at hlen
          simp only [attachRightEnd]
          have ht1 : 1 ≤ t.size := by cases t; simp
          rw [PlaneForest.size_cons] at hF
          let G' : PlaneForest → ENNReal := fun X => G (t :: X)
          have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
            fun U Up h => h0 _ _ (by simpa using IsLeafAdd.append_left [t] h)
          have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
            fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.append_left [t] h)
          exact ih (PlaneForest.size (t2 :: ts)) (by omega) G' h0' h1' (t2 :: ts) (A0 :: As') (le_refl _) hlen
  exact fun F As hlen => hmain F.size G h0 h1 F As (le_refl _) hlen

lemma G_attachAtCut_ge {G : PlaneForest → ENNReal} {μ₀ γ : ENNReal}
    (h0 : ∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) :
    ∀ (U : PlaneForest) (k : ℕ) (As : List PlaneForest),
      k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
      listBfsWeight μ₀ γ As * G U ≤ G (attachAtCut U k As) := by
  have hmain : ∀ (n : ℕ) (G : PlaneForest → ENNReal),
      (∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up) →
      (∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) →
      ∀ (U : PlaneForest) (k : ℕ) (As : List PlaneForest),
        U.size ≤ n → k ≤ U.size → As.length ≤ 1 + cutSpineLen U k →
        listBfsWeight μ₀ γ As * G U ≤ G (attachAtCut U k As) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G h0 h1 U k As hU hk hlen
      match U, k with
      | U, 0 =>
        cases As with
        | nil => simp [listBfsWeight, attachAtCut]
        | cons A0 As' =>
          simp only [cutSpineLen, cutSpinePreIdxs, List.length_nil, Nat.add_zero, List.length_cons] at hlen
          have hAs' : As' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hAs'
          simpa [listBfsWeight, attachAtCut] using
            G_insert_forest_ge A0.size G h0 h1 A0 [] U (le_refl _)
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1c h2c
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1c
          rw [hcl] at hlen
          have hC : PlaneForest.size C < n := by simp at hU; omega
          let G' : PlaneForest → ENNReal := fun X => G (PNode.node X :: ts)
          have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
            fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] ts U Up h)
          have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
            fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] ts U Up h)
          exact ih (PlaneForest.size C) hC G' h0' h1' C k As (le_refl _) (by omega) hlen
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2c
          rw [hcl] at hlen
          cases As with
          | nil => simp [listBfsWeight]
          | cons A0 As' =>
            simp only [listBfsWeight]
            let G' : PlaneForest → ENNReal := fun X => G (PNode.node X :: ts)
            have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
              fun U Up h => h0 _ _ (by simpa using IsLeafAdd.inside [] ts U Up h)
            have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
              fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.inside [] ts U Up h)
            have hstep1 : listBfsWeight μ₀ γ As' * G (PNode.node C :: ts) ≤
                G (PNode.node (attachRightEnd C As') :: ts) :=
              G_attachRightEnd_ge h0' h1' C As' (by simp at hlen; omega)
            have hstep2 : bfsForestWeight μ₀ γ A0 * G (PNode.node (attachRightEnd C As') :: ts) ≤
                G (PNode.node (attachRightEnd C As') :: (A0 ++ ts)) := by
              simpa using G_insert_forest_ge A0.size G h0 h1 A0 [PNode.node (attachRightEnd C As')] ts (le_refl _)
            calc
              bfsForestWeight μ₀ γ A0 * listBfsWeight μ₀ γ As' * G (PNode.node C :: ts)
                = bfsForestWeight μ₀ γ A0 * (listBfsWeight μ₀ γ As' * G (PNode.node C :: ts)) := by ring
              _ ≤ bfsForestWeight μ₀ γ A0 * G (PNode.node (attachRightEnd C As') :: ts) := by gcongr
              _ ≤ G (PNode.node (attachRightEnd C As') :: (A0 ++ ts)) := hstep2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hlen
          have hts : PlaneForest.size ts < n := by simp at hU; omega
          let G' : PlaneForest → ENNReal := fun X => G (PNode.node C :: X)
          have h0' : ∀ U Up, IsLeafAdd U Up → μ₀ * G' U ≤ G' Up :=
            fun U Up h => h0 _ _ (by simpa using IsLeafAdd.append_left [PNode.node C] h)
          have h1' : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G' U ≤ G' Up :=
            fun U Up h => h1 _ _ (by simpa using IsLeafSiblingAdd.append_left [PNode.node C] h)
          exact ih (PlaneForest.size ts) hts G' h0' h1' ts (k - PlaneForest.size C) As (le_refl _)
            (by simp at hk; omega) hlen
  exact fun U k As hk hlen => hmain U.size G h0 h1 U k As (le_refl _) hk hlen


def leafStepAs (r : ℕ) : List PlaneForest :=
  List.replicate (r - 1) [] ++ [[PNode.node []]]

lemma leafStepAs_length {r : ℕ} (hr : 1 ≤ r) : (leafStepAs r).length = r := by
  simp [leafStepAs]; omega

lemma totalSize_leafStepAs (r : ℕ) : totalSize (leafStepAs r) = 1 := by
  simp [leafStepAs, totalSize_append, totalSize_replicate_nil]

lemma rightSpineEnd_attachRightEnd_leafStep :
    ∀ (F : PlaneForest) (r : ℕ), 1 ≤ r → r ≤ 1 + rightSpineEnd F →
      rightSpineEnd (attachRightEnd F (leafStepAs r)) = r := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (r : ℕ), 1 ≤ r → r ≤ 1 + rightSpineEnd F →
        rightSpineEnd (attachRightEnd F (leafStepAs r)) = r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz r hr hle
      match F with
      | [] =>
        simp [rightSpineEnd] at hle
        have hr1 : r = 1 := by omega
        subst hr1; rfl
      | [PNode.node C] =>
        simp only [rightSpineEnd, rightSpineNode] at hle
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero =>
            change rightSpineEnd [PNode.node C, PNode.node []] = 1
            rfl
          | succ r'' =>
            have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
              simp [leafStepAs, List.replicate_succ]
            rw [hls]
            have hne : leafStepAs (r'' + 1) ≠ [] := by simp [leafStepAs]
            cases hAs : leafStepAs (r'' + 1) with
            | nil => exact absurd hAs hne
            | cons A1 As'' =>
              change rightSpineEnd [PNode.node (attachRightEnd C (A1 :: As''))] = r'' + 2
              simp only [rightSpineEnd, rightSpineNode]
              have hC : PlaneForest.size C < n := by simp at hsz; omega
              rw [← hAs, ih (PlaneForest.size C) hC C (le_refl _) (r'' + 1) (by omega) (by omega)]
              omega
      | t :: t2 :: ts =>
        simp only [rightSpineEnd] at hle
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz
        have hne : leafStepAs r ≠ [] := by simp [leafStepAs]
        cases hAs : leafStepAs r with
        | nil => exact absurd hAs hne
        | cons A0 As' =>
          simp only [attachRightEnd]
          rw [← hAs]
          have hrec := ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) r hr hle
          have hsz_pos : 0 < (attachRightEnd (t2 :: ts) (leafStepAs r)).size := by
            rw [size_attachRightEnd (t2 :: ts) (leafStepAs r) (by rw [leafStepAs_length hr]; exact hle),
                totalSize_leafStepAs]
            omega
          cases hres : attachRightEnd (t2 :: ts) (leafStepAs r) with
          | nil => simp [hres] at hsz_pos
          | cons u us =>
            rw [hres] at hrec; exact hrec
  exact fun F r hr hle => hmain F.size F (le_refl _) r hr hle

lemma cutSpineLen_attachAtCut_leafStep :
    ∀ (U : PlaneForest) (k r : ℕ),
      k ≤ U.size → 1 ≤ r → r ≤ 1 + cutSpineLen U k →
      cutSpineLen (attachAtCut U k (leafStepAs r)) (k + 1) = r := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k r : ℕ), k ≤ U.size → 1 ≤ r → r ≤ 1 + cutSpineLen U k →
        cutSpineLen (attachAtCut U k (leafStepAs r)) (k + 1) = r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k r hk hr hle
      match U, k with
      | U, 0 =>
        simp [cutSpineLen, cutSpinePreIdxs] at hle
        have hr1 : r = 1 := by omega
        subst hr1
        simp [leafStepAs, attachAtCut, cutSpineLen, cutSpinePreIdxs, rightSpineEndPreIdxs]
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hle
          have hC : PlaneForest.size C < n := by simp at hsz; omega
          have hszC : (attachAtCut C k (leafStepAs r)).size = PlaneForest.size C + 1 := by
            rw [size_attachAtCut C k (leafStepAs r) (by omega) (by rw [leafStepAs_length hr]; exact hle),
                totalSize_leafStepAs]
          have hcl' : cutSpineLen (PNode.node (attachAtCut C k (leafStepAs r)) :: ts) (k + 2) =
              cutSpineLen (attachAtCut C k (leafStepAs r)) (k + 1) :=
            cutSpineLen_cons_lt _ ts (by omega)
          rw [hcl']
          exact ih (PlaneForest.size C) hC C (le_refl _) k r (by omega) hr hle
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hle
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero =>
              have hls1 : leafStepAs 1 = [[PNode.node []]] := rfl
              rw [hls1]
              change cutSpineLen (PNode.node (attachRightEnd C []) :: ([PNode.node []] ++ ts)) (k + 2) = 1
              simp only [attachRightEnd, List.singleton_append]
              unfold cutSpineLen
              rw [cutSpinePreIdxs]
              simp only [show ¬ k + 1 < PlaneForest.size C by omega,
                show ¬ k + 1 = PlaneForest.size C by omega, ↓reduceIte,
                show k + 1 - PlaneForest.size C = 1 by omega]
              simp [cutSpinePreIdxs, rightSpineEndPreIdxs]
            | succ r'' =>
              have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
                simp [leafStepAs, List.replicate_succ]
              rw [hls]
              simp only [List.nil_append]
              have hszC : (attachRightEnd C (leafStepAs (r'' + 1))).size = PlaneForest.size C + 1 := by
                rw [size_attachRightEnd C (leafStepAs (r'' + 1)) (by rw [leafStepAs_length (by omega)]; omega),
                    totalSize_leafStepAs]
              rw [cutSpineLen_cons_eq _ ts (by omega),
                  rightSpineEnd_attachRightEnd_leafStep C (r'' + 1) (by omega) (by omega)]
              omega
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hle
          have hts : PlaneForest.size ts < n := by simp at hsz; omega
          have hcl' : cutSpineLen (PNode.node C :: attachAtCut ts (k - PlaneForest.size C) (leafStepAs r)) (k + 2) =
              cutSpineLen (attachAtCut ts (k - PlaneForest.size C) (leafStepAs r)) (k - PlaneForest.size C + 1) := by
            unfold cutSpineLen
            rw [cutSpinePreIdxs]
            simp only [show ¬ k + 1 < PlaneForest.size C by omega, show ¬ k + 1 = PlaneForest.size C by omega,
              ↓reduceIte, show k + 1 - PlaneForest.size C = k - PlaneForest.size C + 1 by omega]
            rw [cutSpinePreIdxs_shift, List.length_map]
          rw [hcl']
          exact ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) r (by simp at hk; omega) hr hle
  exact fun U k r hk hr hle => hmain U.size U (le_refl _) k r hk hr hle

lemma isLeafAdd_attachRightEnd_leafStep :
    ∀ (F : PlaneForest) (r : ℕ), 1 ≤ r → r ≤ 1 + rightSpineEnd F →
      IsLeafAdd F (attachRightEnd F (leafStepAs r)) := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (r : ℕ), 1 ≤ r → r ≤ 1 + rightSpineEnd F →
        IsLeafAdd F (attachRightEnd F (leafStepAs r)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz r hr hle
      match F with
      | [] =>
        simp [rightSpineEnd] at hle
        have hr1 : r = 1 := by omega
        subst hr1; simpa [leafStepAs, attachRightEnd] using IsLeafAdd.root [] []
      | [PNode.node C] =>
        simp only [rightSpineEnd, rightSpineNode] at hle
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero =>
            simpa [leafStepAs, attachRightEnd, attachRightNode] using IsLeafAdd.root [PNode.node C] []
          | succ r'' =>
            have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
              simp [leafStepAs, List.replicate_succ]
            rw [hls]
            cases hAs : leafStepAs (r'' + 1) with
            | nil => simp [leafStepAs] at hAs
            | cons A1 As'' =>
              change IsLeafAdd [PNode.node C] [PNode.node (attachRightEnd C (A1 :: As''))]
              have hC : PlaneForest.size C < n := by simp at hsz; omega
              rw [← hAs]
              simpa using IsLeafAdd.inside [] [] C _
                (ih (PlaneForest.size C) hC C (le_refl _) (r'' + 1) (by omega) (by omega))
      | t :: t2 :: ts =>
        simp only [rightSpineEnd] at hle
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz
        cases hAs : leafStepAs r with
        | nil => simp [leafStepAs] at hAs
        | cons A0 As' =>
          simp only [attachRightEnd]
          rw [← hAs]
          simpa using IsLeafAdd.append_left [t]
            (ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) r hr hle)
  exact fun F r hr hle => hmain F.size F (le_refl _) r hr hle

lemma isLeafAdd_attachAtCut_leafStep :
    ∀ (U : PlaneForest) (k r : ℕ),
      k ≤ U.size → 1 ≤ r → r ≤ 1 + cutSpineLen U k →
      IsLeafAdd U (attachAtCut U k (leafStepAs r)) := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k r : ℕ), k ≤ U.size → 1 ≤ r → r ≤ 1 + cutSpineLen U k →
        IsLeafAdd U (attachAtCut U k (leafStepAs r)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k r hk hr hle
      match U, k with
      | U, 0 =>
        simp [cutSpineLen, cutSpinePreIdxs] at hle
        have hr1 : r = 1 := by omega
        subst hr1; simpa [leafStepAs, attachAtCut] using IsLeafAdd.root [] U
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hle
          have hC : PlaneForest.size C < n := by simp at hsz; omega
          simpa using IsLeafAdd.inside [] ts C _
            (ih (PlaneForest.size C) hC C (le_refl _) k r (by omega) hr hle)
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hle
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero =>
              simpa [leafStepAs, attachRightEnd] using IsLeafAdd.root [PNode.node C] ts
            | succ r'' =>
              have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
                simp [leafStepAs, List.replicate_succ]
              rw [hls]; simp only [List.nil_append]
              simpa using IsLeafAdd.inside [] ts C _ (isLeafAdd_attachRightEnd_leafStep C (r'' + 1) (by omega) (by omega))
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hle
          have hts : PlaneForest.size ts < n := by simp at hsz; omega
          simpa using IsLeafAdd.append_left [PNode.node C]
            (ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) r (by simp at hk; omega) hr hle)
  exact fun U k r hk hr hle => hmain U.size U (le_refl _) k r hk hr hle

private lemma rightSpineEnd_eq_zero_iff (F : PlaneForest) : rightSpineEnd F = 0 ↔ F = [] := by
  induction F with
  | nil => simp [rightSpineEnd]
  | cons u us ih =>
    cases us with
    | nil => cases u; simp [rightSpineEnd, rightSpineNode]
    | cons u2 us2 =>
      simp only [rightSpineEnd, ih]
      simp

lemma isLeafSiblingAdd_attachRightEnd_leafStep :
    ∀ (F : PlaneForest) (r : ℕ), 1 ≤ r → rightSpineEnd F = r →
      IsLeafSiblingAdd F (attachRightEnd F (leafStepAs r)) := by
  have hmain : ∀ (n : ℕ) (F : PlaneForest), F.size ≤ n →
      ∀ (r : ℕ), 1 ≤ r → rightSpineEnd F = r →
        IsLeafSiblingAdd F (attachRightEnd F (leafStepAs r)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hsz r hr hlen
      match F with
      | [] => simp [rightSpineEnd] at hlen; omega
      | [PNode.node C] =>
        simp only [rightSpineEnd, rightSpineNode] at hlen
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero =>
            have hC0 : rightSpineEnd C = 0 := by omega
            have hCnil : C = [] := (rightSpineEnd_eq_zero_iff C).mp hC0
            subst hCnil
            simpa [leafStepAs, attachRightEnd, attachRightNode] using IsLeafSiblingAdd.sib [] []
          | succ r'' =>
            have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
              simp [leafStepAs, List.replicate_succ]
            rw [hls]
            cases hAs : leafStepAs (r'' + 1) with
            | nil => simp [leafStepAs] at hAs
            | cons A1 As'' =>
              change IsLeafSiblingAdd [PNode.node C] [PNode.node (attachRightEnd C (A1 :: As''))]
              have hC : PlaneForest.size C < n := by simp at hsz; omega
              rw [← hAs]
              simpa using IsLeafSiblingAdd.inside [] [] C _
                (ih (PlaneForest.size C) hC C (le_refl _) (r'' + 1) (by omega) (by omega))
      | t :: t2 :: ts =>
        simp only [rightSpineEnd] at hlen
        have ht1 : 1 ≤ t.size := by cases t; simp
        rw [PlaneForest.size_cons] at hsz
        cases hAs : leafStepAs r with
        | nil => simp [leafStepAs] at hAs
        | cons A0 As' =>
          simp only [attachRightEnd]
          rw [← hAs]
          simpa using IsLeafSiblingAdd.append_left [t]
            (ih (PlaneForest.size (t2 :: ts)) (by omega) (t2 :: ts) (le_refl _) r hr hlen)
  exact fun F r hr hlen => hmain F.size F (le_refl _) r hr hlen

lemma isLeafSiblingAdd_attachAtCut_leafStep :
    ∀ (U : PlaneForest) (k r : ℕ),
      k ≤ U.size → 2 ≤ r → cutSpineLen U k = r →
      IsLeafSiblingAdd U (attachAtCut U k (leafStepAs r)) := by
  have hmain : ∀ (n : ℕ) (U : PlaneForest), U.size ≤ n →
      ∀ (k r : ℕ), k ≤ U.size → 2 ≤ r → cutSpineLen U k = r →
        IsLeafSiblingAdd U (attachAtCut U k (leafStepAs r)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hsz k r hk hr hlen
      match U, k with
      | U, 0 => simp [cutSpineLen, cutSpinePreIdxs] at hlen; omega
      | [], _ + 1 => rw [PlaneForest.size_nil] at hk; omega
      | PNode.node C :: ts, k + 1 =>
        rw [attachAtCut.eq_def]; dsimp only
        split_ifs with h1 h2
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen C k :=
            cutSpineLen_cons_lt C ts h1
          rw [hcl] at hlen
          have hC : PlaneForest.size C < n := by simp at hsz; omega
          simpa using IsLeafSiblingAdd.inside [] ts C _
            (ih (PlaneForest.size C) hC C (le_refl _) k r (by omega) hr hlen)
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = 1 + rightSpineEnd C :=
            cutSpineLen_cons_eq C ts h2
          rw [hcl] at hlen
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero => omega
            | succ r'' =>
              have hls : leafStepAs (r'' + 2) = [] :: leafStepAs (r'' + 1) := by
                simp [leafStepAs, List.replicate_succ]
              rw [hls]; simp only [List.nil_append]
              simpa using IsLeafSiblingAdd.inside [] ts C _
                (isLeafSiblingAdd_attachRightEnd_leafStep C (r'' + 1) (by omega) (by omega))
        · have hcl : cutSpineLen (PNode.node C :: ts) (k + 1) = cutSpineLen ts (k - PlaneForest.size C) :=
            cutSpineLen_cons_gt C ts (by omega)
          rw [hcl] at hlen
          have hts : PlaneForest.size ts < n := by simp at hsz; omega
          simpa using IsLeafSiblingAdd.append_left [PNode.node C]
            (ih (PlaneForest.size ts) hts ts (le_refl _) (k - PlaneForest.size C) r (by simp at hk; omega) hr hlen)
  exact fun U k r hk hr hlen => hmain U.size U (le_refl _) k r hk hr hlen

end Av1324C30aLB

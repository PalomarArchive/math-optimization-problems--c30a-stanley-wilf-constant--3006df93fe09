module

public import Av1324C30aLB.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Av1324C30aLB


def validPath (F : PlaneForest) : List ℕ → Bool
  | [] => false
  | i :: rest =>
    match F[i]? with
    | none => false
    | some (.node cs) => if rest.isEmpty then true else validPath cs rest

def isProperAnc (anc desc : List ℕ) : Bool :=
  anc.isPrefixOf desc && anc != desc

lemma isProperAnc_iff (a d : List ℕ) : isProperAnc a d = true ↔ a <+: d ∧ a ≠ d := by
  simp [isProperAnc, List.isPrefixOf_iff_prefix]

lemma isProperAnc_cons_iff (i j : ℕ) (a d : List ℕ) :
    isProperAnc (i :: a) (j :: d) = true ↔ i = j ∧ isProperAnc a d = true := by
  simp only [isProperAnc_iff, List.cons_prefix_cons, ne_eq, List.cons.injEq]
  constructor
  · rintro ⟨⟨rfl, hpre⟩, hne⟩
    refine ⟨rfl, hpre, fun h => hne ⟨rfl, h⟩⟩
  · rintro ⟨rfl, hpre, hne⟩
    exact ⟨⟨rfl, hpre⟩, fun ⟨_, h⟩ => hne h⟩

lemma isProperAnc_irrefl (a : List ℕ) : isProperAnc a a = false := by
  simp [isProperAnc]

lemma isProperAnc_trans {a b c : List ℕ}
    (hab : isProperAnc a b = true) (hbc : isProperAnc b c = true) :
    isProperAnc a c = true := by
  rw [isProperAnc_iff] at hab hbc ⊢
  refine ⟨hab.1.trans hbc.1, fun h => ?_⟩
  subst h
  have hlen1 : a.length ≤ b.length := hab.1.length_le
  have hlen2 : b.length ≤ a.length := hbc.1.length_le
  exact hab.2 (hab.1.eq_of_length (le_antisymm hlen1 hlen2))

lemma isProperAnc_linear {a b c : List ℕ}
    (hac : isProperAnc a c = true) (hbc : isProperAnc b c = true) :
    a = b ∨ isProperAnc a b = true ∨ isProperAnc b a = true := by
  rw [isProperAnc_iff] at hac hbc
  rcases hac.1 with ⟨ta, hta⟩
  rcases hbc.1 with ⟨tb, htb⟩
  have hEq : a ++ ta = b ++ tb := hta.trans htb.symm
  rcases List.append_eq_append_iff.mp hEq with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
  · cases s with
    | nil => left; simp
    | cons x xs =>
      right; left
      rw [isProperAnc_iff]
      exact ⟨⟨x :: xs, rfl⟩, by simp⟩
  · cases s with
    | nil => left; simp
    | cons x xs =>
      right; right
      rw [isProperAnc_iff]
      exact ⟨⟨x :: xs, rfl⟩, by simp⟩

def preLt : List ℕ → List ℕ → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then preLt as bs else false

def postLt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a < b then true else if a == b then postLt as bs else false

lemma preLt_irrefl : ∀ x : List ℕ, preLt x x = false
  | [] => rfl
  | a :: as => by simp [preLt, preLt_irrefl as]

lemma postLt_irrefl : ∀ x : List ℕ, postLt x x = false
  | [] => rfl
  | a :: as => by simp [postLt, postLt_irrefl as]

lemma preLt_trans : ∀ {x y z : List ℕ}, preLt x y = true → preLt y z = true → preLt x z = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [preLt] at h
  | _, _ :: _, [], _, h => by simp [preLt] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [preLt] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have : a < c := lt_trans hab hbc; simp [this]
      · simp only [hbc, ↓reduceIte] at h2
        by_cases hbeq : b == c
        · have heq : b = c := beq_iff_eq.mp hbeq
          subst heq; simp [hab]
        · simp [hbeq] at h2
    · simp only [hab, ↓reduceIte] at h1
      by_cases haeq : a == b
      · have heq : a = b := beq_iff_eq.mp haeq
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at h1
        by_cases hbc : a < c
        · simp [hbc]
        · simp only [hbc, ↓reduceIte] at h2 ⊢
          by_cases hceq : a == c
          · simp only [hceq, ↓reduceIte] at h2 ⊢
            exact preLt_trans h1 h2
          · simp [hceq] at h2
      · simp [haeq] at h1

lemma postLt_trans : ∀ {x y z : List ℕ}, postLt x y = true → postLt y z = true → postLt x z = true
  | [], _, _, h, _ => by simp [postLt] at h
  | _ :: _, [], _, _, h => by simp [postLt] at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [postLt] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have : a < c := lt_trans hab hbc; simp [this]
      · simp only [hbc, ↓reduceIte] at h2
        by_cases hbeq : b == c
        · have heq : b = c := beq_iff_eq.mp hbeq
          subst heq; simp [hab]
        · simp [hbeq] at h2
    · simp only [hab, ↓reduceIte] at h1
      by_cases haeq : a == b
      · have heq : a = b := beq_iff_eq.mp haeq
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at h1
        by_cases hbc : a < c
        · simp [hbc]
        · simp only [hbc, ↓reduceIte] at h2 ⊢
          by_cases hceq : a == c
          · simp only [hceq, ↓reduceIte] at h2 ⊢
            exact postLt_trans h1 h2
          · simp [hceq] at h2
      · simp [haeq] at h1

lemma preLt_of_isProperAnc : ∀ {x y : List ℕ}, isProperAnc x y = true → preLt x y = true
  | [], _ :: _, _ => rfl
  | [], [], h => by simp [isProperAnc] at h
  | _ :: _, [], h => by simp [isProperAnc_iff] at h
  | a :: as, b :: bs, h => by
    rw [isProperAnc_cons_iff] at h
    rcases h with ⟨rfl, h'⟩
    simp [preLt, preLt_of_isProperAnc h']

lemma postLt_of_isProperAnc : ∀ {x y : List ℕ}, isProperAnc x y = true → postLt y x = true
  | [], _ :: _, _ => rfl
  | [], [], h => by simp [isProperAnc] at h
  | _ :: _, [], h => by simp [isProperAnc_iff] at h
  | a :: as, b :: bs, h => by
    rw [isProperAnc_cons_iff] at h
    rcases h with ⟨rfl, h'⟩
    simp [postLt, postLt_of_isProperAnc h']

lemma preLt_eq_postLt_of_incomp : ∀ {x y : List ℕ},
    isProperAnc x y = false → isProperAnc y x = false → preLt x y = postLt x y
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp [isProperAnc] at h1
  | _ :: _, [], _, h2 => by simp [isProperAnc] at h2
  | a :: as, b :: bs, h1, h2 => by
    simp only [preLt, postLt]
    by_cases hab : a < b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      by_cases heq : a == b
      · have hEq : a = b := beq_iff_eq.mp heq
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        have h1' : isProperAnc as bs = false := by
          by_contra hc
          have ht : isProperAnc as bs = true := by revert hc; cases isProperAnc as bs <;> simp
          have := (isProperAnc_cons_iff a a as bs).mpr ⟨rfl, ht⟩
          rw [this] at h1; cases h1
        have h2' : isProperAnc bs as = false := by
          by_contra hc
          have ht : isProperAnc bs as = true := by revert hc; cases isProperAnc bs as <;> simp
          have := (isProperAnc_cons_iff a a bs as).mpr ⟨rfl, ht⟩
          rw [this] at h2; cases h2
        exact preLt_eq_postLt_of_incomp h1' h2'
      · simp [heq]


mutual
  def prePathsNode : PNode → List (List ℕ)
    | .node cs => [] :: prePathsForest 0 cs

  def prePathsForest (i : ℕ) : PlaneForest → List (List ℕ)
    | [] => []
    | t :: ts => (prePathsNode t).map (i :: ·) ++ prePathsForest (i + 1) ts
end

def prePaths (F : PlaneForest) : List (List ℕ) := prePathsForest 0 F

mutual
  def postPathsNode : PNode → List (List ℕ)
    | .node cs => postPathsForest 0 cs ++ [[]]

  def postPathsForest (i : ℕ) : PlaneForest → List (List ℕ)
    | [] => []
    | t :: ts => (postPathsNode t).map (i :: ·) ++ postPathsForest (i + 1) ts
end

def postPaths (F : PlaneForest) : List (List ℕ) := postPathsForest 0 F

mutual
  lemma length_prePathsNode : ∀ t : PNode, (prePathsNode t).length = t.size
    | .node cs => by
      simp [prePathsNode, length_prePathsForest 0 cs]
      omega

  lemma length_prePathsForest (i : ℕ) : ∀ F : PlaneForest, (prePathsForest i F).length = F.size
    | [] => rfl
    | t :: ts => by simp [prePathsForest, length_prePathsNode t, length_prePathsForest (i + 1) ts]
end

lemma length_prePaths (F : PlaneForest) : (prePaths F).length = F.size :=
  length_prePathsForest 0 F

mutual
  lemma length_postPathsNode : ∀ t : PNode, (postPathsNode t).length = t.size
    | .node cs => by
      simp [postPathsNode, length_postPathsForest 0 cs]
      omega

  lemma length_postPathsForest (i : ℕ) : ∀ F : PlaneForest, (postPathsForest i F).length = F.size
    | [] => rfl
    | t :: ts => by simp [postPathsForest, length_postPathsNode t, length_postPathsForest (i + 1) ts]
end

lemma length_postPaths (F : PlaneForest) : (postPaths F).length = F.size :=
  length_postPathsForest 0 F

lemma prePathsForest_head_ge (i : ℕ) (F : PlaneForest) (p : List ℕ)
    (hp : p ∈ prePathsForest i F) : ∃ j r, p = j :: r ∧ i ≤ j := by
  induction F generalizing i with
  | nil => simp [prePathsForest] at hp
  | cons t ts ih =>
    simp only [prePathsForest, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩ | h2
    · exact ⟨i, r, rfl, le_refl _⟩
    · rcases ih (i + 1) h2 with ⟨j, r, rfl, hj⟩
      exact ⟨j, r, rfl, by omega⟩

lemma postPathsForest_head_ge (i : ℕ) (F : PlaneForest) (p : List ℕ)
    (hp : p ∈ postPathsForest i F) : ∃ j r, p = j :: r ∧ i ≤ j := by
  induction F generalizing i with
  | nil => simp [postPathsForest] at hp
  | cons t ts ih =>
    simp only [postPathsForest, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩ | h2
    · exact ⟨i, r, rfl, le_refl _⟩
    · rcases ih (i + 1) h2 with ⟨j, r, rfl, hj⟩
      exact ⟨j, r, rfl, by omega⟩

mutual
  lemma pairwise_prePathsNode : ∀ t : PNode, (prePathsNode t).Pairwise (fun x y => preLt x y = true)
    | .node cs => by
      rw [prePathsNode, List.pairwise_cons]
      refine ⟨?_, pairwise_prePathsForest 0 cs⟩
      intro p hp
      rcases prePathsForest_head_ge 0 cs p hp with ⟨j, r, rfl, _⟩
      rfl

  lemma pairwise_prePathsForest (i : ℕ) :
      ∀ F : PlaneForest, (prePathsForest i F).Pairwise (fun x y => preLt x y = true)
    | [] => List.Pairwise.nil
    | t :: ts => by
      rw [prePathsForest, List.pairwise_append]
      refine ⟨?_, pairwise_prePathsForest (i + 1) ts, ?_⟩
      · exact (pairwise_prePathsNode t).map (i :: ·) (fun a b hab => by simp [preLt, hab])
      · intro x hx y hy
        rcases List.mem_map.mp hx with ⟨rx, _, rfl⟩
        rcases prePathsForest_head_ge (i + 1) ts y hy with ⟨j, ry, rfl, hj⟩
        have hlt : i < j := by omega
        simp [preLt, hlt]
end

lemma pairwise_prePaths (F : PlaneForest) : (prePaths F).Pairwise (fun x y => preLt x y = true) :=
  pairwise_prePathsForest 0 F

mutual
  lemma pairwise_postPathsNode : ∀ t : PNode, (postPathsNode t).Pairwise (fun x y => postLt x y = true)
    | .node cs => by
      rw [postPathsNode, List.pairwise_append]
      refine ⟨pairwise_postPathsForest 0 cs, List.pairwise_singleton _ _, ?_⟩
      intro p hp q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rcases postPathsForest_head_ge 0 cs p hp with ⟨j, r, rfl, _⟩
      rfl

  lemma pairwise_postPathsForest (i : ℕ) :
      ∀ F : PlaneForest, (postPathsForest i F).Pairwise (fun x y => postLt x y = true)
    | [] => List.Pairwise.nil
    | t :: ts => by
      rw [postPathsForest, List.pairwise_append]
      refine ⟨?_, pairwise_postPathsForest (i + 1) ts, ?_⟩
      · exact (pairwise_postPathsNode t).map (i :: ·) (fun a b hab => by simp [postLt, hab])
      · intro x hx y hy
        rcases List.mem_map.mp hx with ⟨rx, _, rfl⟩
        rcases postPathsForest_head_ge (i + 1) ts y hy with ⟨j, ry, rfl, hj⟩
        have hlt : i < j := by omega
        simp [postLt, hlt]
end

lemma pairwise_postPaths (F : PlaneForest) : (postPaths F).Pairwise (fun x y => postLt x y = true) :=
  pairwise_postPathsForest 0 F

lemma nodup_prePaths (F : PlaneForest) : (prePaths F).Nodup :=
  (pairwise_prePaths F).imp fun h heq => by subst heq; rw [preLt_irrefl] at h; cases h

lemma nodup_postPaths (F : PlaneForest) : (postPaths F).Nodup :=
  (pairwise_postPaths F).imp fun h heq => by subst heq; rw [postLt_irrefl] at h; cases h


def mirrorPath (F : PlaneForest) : List ℕ → List ℕ
  | [] => []
  | i :: rest =>
    match F[i]? with
    | none => []
    | some (.node cs) => (F.length - 1 - i) :: mirrorPath cs rest

def mirrorPathNode : PNode → List ℕ → List ℕ
  | .node cs, p => mirrorPath cs p

lemma prePathsForest_shift (i k : ℕ) (F : PlaneForest) :
    prePathsForest (i + k) F = (prePathsForest i F).map (fun p => match p with | [] => [] | j :: r => (j + k) :: r) := by
  induction F generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [prePathsForest, List.map_append, List.map_map]
    congr 1
    have h1 : i + 1 + k = i + k + 1 := by omega
    rw [← h1, ih (i + 1)]

lemma postPathsForest_shift (i k : ℕ) (F : PlaneForest) :
    postPathsForest (i + k) F = (postPathsForest i F).map (fun p => match p with | [] => [] | j :: r => (j + k) :: r) := by
  induction F generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [postPathsForest, List.map_append, List.map_map]
    congr 1
    have h1 : i + 1 + k = i + k + 1 := by omega
    rw [← h1, ih (i + 1)]

lemma prePathsForest_append (i : ℕ) (A B : PlaneForest) :
    prePathsForest i (A ++ B) = prePathsForest i A ++ prePathsForest (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [prePathsForest]
  | cons t ts ih =>
    simp only [List.cons_append, prePathsForest, List.length_cons, List.append_assoc]
    congr 1
    have : i + 1 + ts.length = i + (ts.length + 1) := by omega
    rw [← this, ih (i + 1)]

lemma postPathsForest_append (i : ℕ) (A B : PlaneForest) :
    postPathsForest i (A ++ B) = postPathsForest i A ++ postPathsForest (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [postPathsForest]
  | cons t ts ih =>
    simp only [List.cons_append, postPathsForest, List.length_cons, List.append_assoc]
    congr 1
    have : i + 1 + ts.length = i + (ts.length + 1) := by omega
    rw [← this, ih (i + 1)]

lemma mirrorPath_cons_lt (F : PlaneForest) (i : ℕ) (cs : PlaneForest) (rest : List ℕ)
    (hi : F[i]? = some (.node cs)) :
    mirrorPath F (i :: rest) = (F.length - 1 - i) :: mirrorPath cs rest := by
  simp [mirrorPath, hi]

lemma mirrorPath_append_left (A B : PlaneForest) (i : ℕ) (hi : i < A.length) (rest : List ℕ) :
    mirrorPath (A ++ B) (i :: rest) =
      match mirrorPath A (i :: rest) with
      | [] => []
      | j :: r => (j + B.length) :: r := by
  have hget : (A ++ B)[i]? = A[i]? := List.getElem?_append_left hi
  cases hA : A[i]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hA
    omega
  | some t =>
    cases t with
    | node cs =>
      simp only [mirrorPath, hget, hA, List.length_append]
      congr 1
      omega

lemma mirrorPath_append_right (A B : PlaneForest) (j : ℕ) (rest : List ℕ) :
    mirrorPath (A ++ B) ((A.length + j) :: rest) = mirrorPath B (j :: rest) := by
  have hget : (A ++ B)[A.length + j]? = B[j]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simp
  cases hB : B[j]? with
  | none => simp [mirrorPath, hget, hB]
  | some t =>
    cases t with
    | node cs =>
      simp only [mirrorPath, hget, hB, List.length_append]
      congr 1
      omega

mutual
  lemma prePathsNode_mirror : ∀ t : PNode,
      prePathsNode t.mirror = (postPathsNode t).reverse.map (mirrorPathNode t)
    | .node cs => by
      simp only [PNode.mirror, prePathsNode, postPathsNode, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, mirrorPathNode, mirrorPath]
      congr 1
      exact prePaths_mirror cs

  lemma prePaths_mirror : ∀ F : PlaneForest,
      prePaths F.mirror = (postPaths F).reverse.map (mirrorPath F)
    | [] => rfl
    | t :: ts => by
      unfold prePaths postPaths
      simp only [PlaneForest.mirror, prePathsForest_append, postPathsForest,
        List.reverse_append, List.map_append]
      have hts_len : (PlaneForest.mirror ts).length = ts.length := PlaneForest.numRoots_mirror ts
      have h1 : prePathsForest 0 (PlaneForest.mirror ts) = (postPathsForest 1 ts).reverse.map (mirrorPath (t :: ts)) := by
        have hih := prePaths_mirror ts
        unfold prePaths postPaths at hih
        rw [hih]
        have hshift := postPathsForest_shift 0 1 ts
        simp only [zero_add] at hshift
        rw [hshift, ← List.map_reverse, List.map_map]
        apply List.map_congr_left
        intro p hp
        rw [List.mem_reverse] at hp
        rcases postPathsForest_head_ge 0 ts p hp with ⟨j, r, rfl, _⟩
        dsimp
        have hcat : t :: ts = [t] ++ ts := rfl
        rw [hcat]
        have := mirrorPath_append_right [t] ts j r
        simpa [Nat.add_comm] using this.symm
      have h2 : prePathsForest (0 + (PlaneForest.mirror ts).length) [t.mirror] =
          ((postPathsNode t).map (0 :: ·)).reverse.map (mirrorPath (t :: ts)) := by
        simp only [zero_add, hts_len, prePathsForest, List.append_nil]
        rw [← List.map_reverse, List.map_map, prePathsNode_mirror t, List.map_map]
        apply List.map_congr_left
        intro p _
        cases t with
        | node cs =>
          simp [mirrorPath, mirrorPathNode]
      rw [h1, h2]
end

lemma validPath_of_mem_prePathsForest : ∀ (i : ℕ) (F : PlaneForest) (p : List ℕ),
    p ∈ prePathsForest i F →
      ∃ j r cs, p = (i + j) :: r ∧ F[j]? = some (.node cs) ∧ (r = [] ∨ validPath cs r = true) := by
  intro i F
  induction hsz : PlaneForest.size F using Nat.strong_induction_on generalizing i F with
  | ind n ih =>
    cases F with
    | nil => intro p hp; simp [prePathsForest] at hp
    | cons t ts =>
      intro p hp
      simp only [prePathsForest, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩ | h2
      · cases t with
        | node cs =>
          refine ⟨0, r, cs, by simp, by simp, ?_⟩
          simp only [prePathsNode, List.mem_cons] at hr
          rcases hr with rfl | hr'
          · left; rfl
          · right
            have hlt : PlaneForest.size cs < n := by simp at hsz; omega
            rcases ih (PlaneForest.size cs) hlt 0 cs rfl r hr' with ⟨j', r', cs', rfl, hj', hrest⟩
            simp only [zero_add] at hj' ⊢
            simp only [validPath, hj']
            rcases hrest with rfl | hv
            · simp
            · cases r' with
              | nil => simp
              | cons a as => simpa using hv
      · have hlt : PlaneForest.size ts < n := by
          cases t with | node cs => simp at hsz; omega
        rcases ih (PlaneForest.size ts) hlt (i + 1) ts rfl p h2 with ⟨j, r, cs, rfl, hj, hrest⟩
        refine ⟨j + 1, r, cs, ?_, ?_, hrest⟩
        · congr 1; omega
        · simpa using hj

lemma validPath_of_mem_prePaths (F : PlaneForest) (p : List ℕ) (hp : p ∈ prePaths F) :
    validPath F p = true := by
  rcases validPath_of_mem_prePathsForest 0 F p hp with ⟨j, r, cs, rfl, hj, hrest⟩
  simp only [zero_add, validPath, hj]
  rcases hrest with rfl | hv
  · simp
  · cases r with
    | nil => simp
    | cons a as => simpa using hv

lemma validPath_of_mem_postPathsForest : ∀ (i : ℕ) (F : PlaneForest) (p : List ℕ),
    p ∈ postPathsForest i F →
      ∃ j r cs, p = (i + j) :: r ∧ F[j]? = some (.node cs) ∧ (r = [] ∨ validPath cs r = true) := by
  intro i F
  induction hsz : PlaneForest.size F using Nat.strong_induction_on generalizing i F with
  | ind n ih =>
    cases F with
    | nil => intro p hp; simp [postPathsForest] at hp
    | cons t ts =>
      intro p hp
      simp only [postPathsForest, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩ | h2
      · cases t with
        | node cs =>
          refine ⟨0, r, cs, by simp, by simp, ?_⟩
          simp only [postPathsNode, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr' | rfl
          · right
            have hlt : PlaneForest.size cs < n := by simp at hsz; omega
            rcases ih (PlaneForest.size cs) hlt 0 cs rfl r hr' with ⟨j', r', cs', rfl, hj', hrest⟩
            simp only [zero_add] at hj' ⊢
            simp only [validPath, hj']
            rcases hrest with rfl | hv
            · simp
            · cases r' with
              | nil => simp
              | cons a as => simpa using hv
          · left; rfl
      · have hlt : PlaneForest.size ts < n := by
          cases t with | node cs => simp at hsz; omega
        rcases ih (PlaneForest.size ts) hlt (i + 1) ts rfl p h2 with ⟨j, r, cs, rfl, hj, hrest⟩
        refine ⟨j + 1, r, cs, ?_, ?_, hrest⟩
        · congr 1; omega
        · simpa using hj

lemma validPath_of_mem_postPaths (F : PlaneForest) (p : List ℕ) (hp : p ∈ postPaths F) :
    validPath F p = true := by
  rcases validPath_of_mem_postPathsForest 0 F p hp with ⟨j, r, cs, rfl, hj, hrest⟩
  simp only [zero_add, validPath, hj]
  rcases hrest with rfl | hv
  · simp
  · cases r with
    | nil => simp
    | cons a as => simpa using hv

lemma mirror_getElem? (F : PlaneForest) (i : ℕ) (t : PNode) (hi : F[i]? = some t) :
    F.mirror[F.length - 1 - i]? = some t.mirror := by
  induction F generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [PlaneForest.mirror, List.length_cons]
      have hlen : (PlaneForest.mirror as).length = as.length := PlaneForest.numRoots_mirror as
      have hidx : as.length + 1 - 1 - 0 = (PlaneForest.mirror as).length := by omega
      rw [hidx, List.getElem?_append_right (le_refl _)]
      simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      have hlt : i' < as.length := by
        by_contra hge
        have : as[i']? = none := List.getElem?_eq_none (by omega)
        rw [this] at hi; cases hi
      have hlen : (PlaneForest.mirror as).length = as.length := PlaneForest.numRoots_mirror as
      have hidx : (a :: as).length - 1 - (i' + 1) = as.length - 1 - i' := by simp; omega
      simp only [PlaneForest.mirror, hidx]
      rw [List.getElem?_append_left (by omega)]
      exact ih i' hi

lemma mirrorPath_involutive : ∀ (p : List ℕ) (F : PlaneForest),
    validPath F p = true → mirrorPath F.mirror (mirrorPath F p) = p
  | [], _, h => by simp [validPath] at h
  | i :: rest, F, h => by
    simp only [validPath] at h
    cases hget : F[i]? with
    | none => rw [hget] at h; cases h
    | some t =>
      cases t with
      | node cs =>
        rw [hget] at h
        have hlt : i < F.length := by
          by_contra hge
          have : F[i]? = none := List.getElem?_eq_none (by omega)
          rw [this] at hget; cases hget
        have hmir := mirror_getElem? F i (.node cs) hget
        have hlen : F.mirror.length = F.length := PlaneForest.numRoots_mirror F
        simp only [mirrorPath, hget, PNode.mirror] at hmir ⊢
        rw [hmir, hlen]
        have hidx : F.length - 1 - (F.length - 1 - i) = i := by omega
        rw [hidx]
        dsimp only
        congr 1
        cases rest with
        | nil => rfl
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          exact mirrorPath_involutive (b :: bs) cs h

lemma mirrorPath_validPath : ∀ (p : List ℕ) (F : PlaneForest),
    validPath F p = true → validPath F.mirror (mirrorPath F p) = true
  | [], _, h => by simp [validPath] at h
  | i :: rest, F, h => by
    simp only [validPath] at h
    cases hget : F[i]? with
    | none => rw [hget] at h; cases h
    | some t =>
      cases t with
      | node cs =>
        rw [hget] at h
        have hmir := mirror_getElem? F i (.node cs) hget
        simp only [mirrorPath, hget, validPath, PNode.mirror] at hmir ⊢
        rw [hmir]
        cases rest with
        | nil => rfl
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          have hsub := mirrorPath_validPath (b :: bs) cs h
          cases hm : mirrorPath cs (b :: bs) with
          | nil => rw [hm] at hsub; simp [validPath] at hsub
          | cons c cs' => simpa [hm] using hsub

lemma isProperAnc_mirrorPath : ∀ (p q : List ℕ) (F : PlaneForest),
    validPath F p = true → validPath F q = true →
    isProperAnc (mirrorPath F p) (mirrorPath F q) = isProperAnc p q
  | [], _, _, hp, _ => by simp [validPath] at hp
  | _, [], _, _, hq => by simp [validPath] at hq
  | i :: rp, j :: rq, F, hp, hq => by
    simp only [validPath] at hp hq
    cases hgi : F[i]? with
    | none => rw [hgi] at hp; cases hp
    | some ti =>
      cases hgj : F[j]? with
      | none => rw [hgj] at hq; cases hq
      | some tj =>
        cases ti with | node csi =>
        cases tj with | node csj =>
        rw [hgi] at hp; rw [hgj] at hq
        have hlti : i < F.length := by
          by_contra hge; have := List.getElem?_eq_none (by omega : F.length ≤ i); rw [this] at hgi; cases hgi
        have hltj : j < F.length := by
          by_contra hge; have := List.getElem?_eq_none (by omega : F.length ≤ j); rw [this] at hgj; cases hgj
        simp only [mirrorPath, hgi, hgj]
        apply Bool.eq_iff_iff.mpr
        rw [isProperAnc_cons_iff, isProperAnc_cons_iff]
        have heq_idx : F.length - 1 - i = F.length - 1 - j ↔ i = j := by omega
        rw [heq_idx]
        constructor
        · rintro ⟨rfl, hrest⟩
          rw [hgi] at hgj
          have hcs : csi = csj := by cases hgj; rfl
          subst hcs
          refine ⟨rfl, ?_⟩
          cases rp with
          | nil =>
            cases rq with
            | nil => simp [mirrorPath, isProperAnc] at hrest
            | cons b bs => simp [isProperAnc]
          | cons a as =>
            cases rq with
            | nil =>
              simp only [mirrorPath] at hrest
              simp [isProperAnc_iff] at hrest
            | cons b bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp hq
              rwa [isProperAnc_mirrorPath (a :: as) (b :: bs) csi hp hq] at hrest
        · rintro ⟨rfl, hrest⟩
          rw [hgi] at hgj
          have hcs : csi = csj := by cases hgj; rfl
          subst hcs
          refine ⟨rfl, ?_⟩
          cases rp with
          | nil =>
            cases rq with
            | nil => simp [isProperAnc] at hrest
            | cons b bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hq
              have hv := mirrorPath_validPath (b :: bs) csi hq
              cases hm : mirrorPath csi (b :: bs) with
              | nil => rw [hm] at hv; simp [validPath] at hv
              | cons c cs' => simp [mirrorPath, isProperAnc]
          | cons a as =>
            cases rq with
            | nil => simp [isProperAnc_iff] at hrest
            | cons b bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp hq
              rwa [isProperAnc_mirrorPath (a :: as) (b :: bs) csi hp hq]

lemma postPaths_mirror (F : PlaneForest) :
    postPaths F.mirror = (prePaths F).reverse.map (mirrorPath F) := by
  have h := prePaths_mirror F.mirror
  rw [PlaneForest.mirror_mirror] at h
  have hrev := congrArg List.reverse h
  rw [← List.map_reverse, List.reverse_reverse] at hrev
  have hmap := congrArg (List.map (mirrorPath F)) hrev
  rw [List.map_map] at hmap
  symm
  rw [hmap]
  have hEq : (postPaths F.mirror).map (mirrorPath F ∘ mirrorPath F.mirror) = postPaths F.mirror := by
    have : ∀ p ∈ postPaths F.mirror, (mirrorPath F ∘ mirrorPath F.mirror) p = p := by
      intro p hp
      have hv := validPath_of_mem_postPaths F.mirror p hp
      have hinv := mirrorPath_involutive p F.mirror hv
      simpa [PlaneForest.mirror_mirror] using hinv
    rw [List.map_congr_left this, List.map_id']
  exact hEq


def allInterleavings : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | m + 1, 0 => (allInterleavings m 0).map (true :: ·)
  | 0, n + 1 => (allInterleavings 0 n).map (false :: ·)
  | m + 1, n + 1 =>
    (allInterleavings m (n + 1)).map (true :: ·) ++
    (allInterleavings (m + 1) n).map (false :: ·)

lemma length_allInterleavings : ∀ m n : ℕ, (allInterleavings m n).length = (m + n).choose m
  | 0, 0 => by simp [allInterleavings]
  | m + 1, 0 => by simp [allInterleavings, length_allInterleavings m 0]
  | 0, n + 1 => by simp [allInterleavings, length_allInterleavings 0 n]
  | m + 1, n + 1 => by
    rw [allInterleavings, List.length_append, List.length_map, List.length_map,
      length_allInterleavings m (n + 1), length_allInterleavings (m + 1) n]
    have h1 : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
    have h2 : m + (n + 1) = m + n + 1 := by omega
    have h3 : m + 1 + n = m + n + 1 := by omega
    rw [h2, h3]
    conv_rhs => rw [h1, Nat.choose_succ_succ]

lemma mem_allInterleavings : ∀ (m n : ℕ) (w : List Bool),
    w ∈ allInterleavings m n ↔ w.count true = m ∧ w.count false = n
  | 0, 0, w => by
    simp only [allInterleavings, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro ⟨ht, hf⟩
      cases w with
      | nil => rfl
      | cons b bs => cases b <;> simp at ht hf
  | m + 1, 0, w => by
    simp only [allInterleavings, List.mem_map, mem_allInterleavings m 0]
    constructor
    · rintro ⟨w', ⟨ht, hf⟩, rfl⟩; simp [ht, hf]
    · intro ⟨ht, hf⟩
      cases w with
      | nil => simp at ht
      | cons b bs =>
        cases b
        · simp at hf
        · simp at ht hf
          exact ⟨bs, ⟨ht, hf⟩, rfl⟩
  | 0, n + 1, w => by
    simp only [allInterleavings, List.mem_map, mem_allInterleavings 0 n]
    constructor
    · rintro ⟨w', ⟨ht, hf⟩, rfl⟩; simp [ht, hf]
    · intro ⟨ht, hf⟩
      cases w with
      | nil => simp at hf
      | cons b bs =>
        cases b
        · simp at ht hf
          exact ⟨bs, ⟨ht, hf⟩, rfl⟩
        · simp at ht
  | m + 1, n + 1, w => by
    simp only [allInterleavings, List.mem_append, List.mem_map,
      mem_allInterleavings m (n + 1), mem_allInterleavings (m + 1) n]
    constructor
    · rintro (⟨w', ⟨ht, hf⟩, rfl⟩ | ⟨w', ⟨ht, hf⟩, rfl⟩)
      · simp [ht, hf]
      · simp [ht, hf]
    · intro ⟨ht, hf⟩
      cases w with
      | nil => simp at ht
      | cons b bs =>
        cases b
        · right; simp at ht hf; exact ⟨bs, ⟨ht, hf⟩, rfl⟩
        · left; simp at ht hf; exact ⟨bs, ⟨ht, hf⟩, rfl⟩

lemma nodup_allInterleavings : ∀ m n : ℕ, (allInterleavings m n).Nodup
  | 0, 0 => by simp [allInterleavings]
  | m + 1, 0 => by
    rw [allInterleavings]
    exact (nodup_allInterleavings m 0).map fun _ _ h => (List.cons.inj h).2
  | 0, n + 1 => by
    rw [allInterleavings]
    exact (nodup_allInterleavings 0 n).map fun _ _ h => (List.cons.inj h).2
  | m + 1, n + 1 => by
    rw [allInterleavings, List.nodup_append]
    refine ⟨(nodup_allInterleavings m (n + 1)).map fun _ _ h => (List.cons.inj h).2,
            (nodup_allInterleavings (m + 1) n).map fun _ _ h => (List.cons.inj h).2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, hEq⟩
    cases hEq

def Admissible (T U : PlaneForest) (w : List Bool) : Prop :=
  w.count true = T.size ∧ w.count false = U.size ∧
  ∀ p₁ p₂ p₃ p₄ : Fin w.length, p₁ < p₂ → p₂ < p₃ → p₃ < p₄ →
    w[p₁] = false → w[p₂] = true → w[p₃] = false → w[p₄] = true →
    ¬ (isProperAnc ((postPaths U)[(w.take p₃.val).count false]!)
                   ((postPaths U)[(w.take p₁.val).count false]!) = true ∧
       isProperAnc ((prePaths T)[(w.take p₂.val).count true]!)
                   ((prePaths T)[(w.take p₄.val).count true]!) = true)

instance instDecidableAdmissible (T U : PlaneForest) (w : List Bool) :
    Decidable (Admissible T U w) := by
  unfold Admissible
  infer_instance

def f (T U : PlaneForest) : ℕ :=
  ((allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))).length

lemma f_le_choose (T U : PlaneForest) : f T U ≤ (T.size + U.size).choose T.size := by
  unfold f
  calc
    ((allInterleavings T.size U.size).filter _).length ≤ (allInterleavings T.size U.size).length :=
      List.length_filter_le _ _
    _ = (T.size + U.size).choose T.size := length_allInterleavings T.size U.size

lemma f_pos (T U : PlaneForest) : 1 ≤ f T U := by
  unfold f
  set w0 : List Bool := List.replicate T.size true ++ List.replicate U.size false
  have hmem : w0 ∈ (allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w)) := by
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_allInterleavings]
      simp [w0, List.count_append, List.count_replicate]
    · rw [decide_eq_true_iff]
      refine ⟨by simp [w0, List.count_append, List.count_replicate],
              by simp [w0, List.count_append, List.count_replicate], ?_⟩
      intro p₁ p₂ p₃ p₄ h12 h23 h34 hw1 hw2 _ _ _
      by_cases hlt1 : p₁.val < T.size
      · have hval : w0[p₁.val] = true := by
          have hlt' : p₁.val < (List.replicate T.size true).length := by simp [hlt1]
          simp only [w0, List.getElem_append_left hlt', List.getElem_replicate]
        exact absurd (hw1.symm.trans hval) (by decide)
      · have hge2 : (List.replicate T.size true).length ≤ p₂.val := by simp; omega
        have hval : w0[p₂.val] = false := by
          simp only [w0, List.getElem_append_right hge2, List.getElem_replicate]
        exact absurd (hw2.symm.trans hval) (by decide)
  exact List.length_pos_of_mem hmem

lemma choose_le_pow (m n : ℕ) : (m + n).choose m ≤ (n + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1 + n).choose (m + 1) ≤ (m + 1 + n) * (m + n).choose m := by
      have h := Nat.add_one_mul_choose_eq (m + n) m
      have h2 : (m + n + 1).choose (m + 1) * (m + 1) = (m + n + 1) * (m + n).choose m := by
        linarith
      have h3 : (m + n + 1).choose (m + 1) ≤ (m + n + 1).choose (m + 1) * (m + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      have h4 : m + 1 + n = m + n + 1 := by omega
      rw [h4]; omega
    have hstep : (m + 1 + n).choose (m + 1) * (m + 1) = (m + 1 + n) * (m + n).choose m := by
      have h := Nat.add_one_mul_choose_eq (m + n) m
      have h4 : m + 1 + n = m + n + 1 := by omega
      rw [h4]; linarith
    have hmul : (m + 1 + n) ≤ (n + 1) * (m + 1) := by nlinarith
    have hle : (m + 1 + n).choose (m + 1) * (m + 1) ≤ ((n + 1) * (m + n).choose m) * (m + 1) := by
      calc
        (m + 1 + n).choose (m + 1) * (m + 1) = (m + 1 + n) * (m + n).choose m := hstep
        _ ≤ ((n + 1) * (m + 1)) * (m + n).choose m := Nat.mul_le_mul_right _ hmul
        _ = ((n + 1) * (m + n).choose m) * (m + 1) := by ring
    have hdiv : (m + 1 + n).choose (m + 1) ≤ (n + 1) * (m + n).choose m :=
      Nat.le_of_mul_le_mul_right hle (Nat.succ_pos m)
    calc
      (m + 1 + n).choose (m + 1) ≤ (n + 1) * (m + n).choose m := hdiv
      _ ≤ (n + 1) * (n + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (m + 1) := by rw [pow_succ']

lemma f_le_pow (T U : PlaneForest) : f T U ≤ (U.size + 1) ^ T.size :=
  le_trans (f_le_choose T U) (choose_le_pow T.size U.size)

def flipWord (w : List Bool) : List Bool :=
  w.reverse.map (! ·)

lemma flipWord_involutive (w : List Bool) : flipWord (flipWord w) = w := by
  unfold flipWord
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have : ((! ·) ∘ (! ·)) = id := by funext b; cases b <;> rfl
  rw [this, List.map_id]

lemma flipWord_length (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord]

lemma count_map_not (w : List Bool) : (w.map (! ·)).count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

lemma flipWord_count_true (w : List Bool) : (flipWord w).count true = w.count false := by
  unfold flipWord
  rw [count_map_not, List.count_reverse]

lemma flipWord_count_false (w : List Bool) : (flipWord w).count false = w.count true := by
  have := flipWord_count_true (flipWord w)
  rw [flipWord_involutive] at this
  exact this.symm

lemma flipWord_getElem (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (flipWord w)[w.length - 1 - i]'(by rw [flipWord_length]; omega) = !w[i] := by
  simp only [flipWord, List.getElem_map, List.getElem_reverse]
  congr 2
  omega

lemma count_take_add_drop (b : Bool) (w : List Bool) (i : ℕ) :
    (w.take i).count b + (w.drop i).count b = w.count b := by
  rw [← List.count_append, List.take_append_drop]

lemma flipWord_take_count (w : List Bool) (i : ℕ) (hi : i < w.length) (b : Bool) (hb : w[i] = b) :
    ((flipWord w).take (w.length - 1 - i)).count (!b) = w.count b - 1 - (w.take i).count b := by
  have hsplit : w = w.take i ++ [b] ++ w.drop (i + 1) := by
    have h1 := List.take_append_drop i w
    have h2 : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2, hb] at h1
    simpa [List.append_assoc] using h1.symm
  have hlen_take : (w.take i).length = i := List.length_take_of_le (le_of_lt hi)
  have hlen_drop : (w.drop (i + 1)).length = w.length - 1 - i := by simp; omega
  have hrev : flipWord w = flipWord (w.drop (i + 1)) ++ [!b] ++ flipWord (w.take i) := by
    conv_lhs => rw [hsplit]
    simp [flipWord, List.reverse_append, List.map_append, List.append_assoc]
  have htake : (flipWord w).take (w.length - 1 - i) = flipWord (w.drop (i + 1)) := by
    rw [hrev, List.append_assoc, List.take_left' (by rw [flipWord_length, hlen_drop])]
  rw [htake]
  have hcnt : (flipWord (w.drop (i + 1))).count (!b) = (w.drop (i + 1)).count b := by
    cases b
    · exact flipWord_count_true _
    · exact flipWord_count_false _
  rw [hcnt]
  have htot : w.count b = (w.take i).count b + 1 + (w.drop (i + 1)).count b := by
    conv_lhs => rw [hsplit]
    simp [List.count_append]
    omega
  omega

lemma admissible_flipWord {T U : PlaneForest} {w : List Bool} (hw : Admissible T U w) :
    Admissible U.mirror T.mirror (flipWord w) := by
  rcases hw with ⟨ht, hf, hquad⟩
  refine ⟨by rw [flipWord_count_true, hf, PlaneForest.size_mirror],
          by rw [flipWord_count_false, ht, PlaneForest.size_mirror], ?_⟩
  intro q₁ q₂ q₃ q₄ h12 h23 h34 hq1 hq2 hq3 hq4 ⟨hancT, hancU⟩
  have hlen : (flipWord w).length = w.length := flipWord_length w
  let p₄ : Fin w.length := ⟨w.length - 1 - q₁.val, by omega⟩
  let p₃ : Fin w.length := ⟨w.length - 1 - q₂.val, by omega⟩
  let p₂ : Fin w.length := ⟨w.length - 1 - q₃.val, by omega⟩
  let p₁ : Fin w.length := ⟨w.length - 1 - q₄.val, by omega⟩
  have hp12 : p₁ < p₂ := by simp [p₁, p₂, Fin.lt_def]; omega
  have hp23 : p₂ < p₃ := by simp [p₂, p₃, Fin.lt_def]; omega
  have hp34 : p₃ < p₄ := by simp [p₃, p₄, Fin.lt_def]; omega
  have hw_eq : ∀ q : Fin (flipWord w).length,
      w[w.length - 1 - q.val]'(by omega) = !(flipWord w)[q] := by
    intro q
    have h := flipWord_getElem w (w.length - 1 - q.val) (by omega)
    have hidx : w.length - 1 - (w.length - 1 - q.val) = q.val := by omega
    have h' : (flipWord w)[q] = !w[w.length - 1 - q.val]'(by omega) := by
      simpa [hidx] using h
    rw [h', Bool.not_not]
  have hp1 : w[p₁] = false := by simpa [p₁, hq4] using hw_eq q₄
  have hp2 : w[p₂] = true := by simpa [p₂, hq3] using hw_eq q₃
  have hp3 : w[p₃] = false := by simpa [p₃, hq2] using hw_eq q₂
  have hp4 : w[p₄] = true := by simpa [p₄, hq1] using hw_eq q₁
  have hcnt_lt : ∀ (p : Fin w.length) (b : Bool), w[p] = b → (w.take p.val).count b < w.count b := by
    intro p b hwb
    have h1 := count_take_add_drop b w p.val
    have hwb' : w[p.val] = b := hwb
    have h2 : w.drop p.val = b :: w.drop (p.val + 1) := by rw [List.drop_eq_getElem_cons p.isLt, hwb']
    rw [h2, List.count_cons_self] at h1
    omega
  have hc1 := hcnt_lt p₁ false hp1
  have hc2 := hcnt_lt p₂ true hp2
  have hc3 := hcnt_lt p₃ false hp3
  have hc4 := hcnt_lt p₄ true hp4
  have hq1_idx : q₁.val = w.length - 1 - p₄.val := by simp [p₄]; omega
  have hq2_idx : q₂.val = w.length - 1 - p₃.val := by simp [p₃]; omega
  have hq3_idx : q₃.val = w.length - 1 - p₂.val := by simp [p₂]; omega
  have hq4_idx : q₄.val = w.length - 1 - p₁.val := by simp [p₁]; omega
  have hrf_q1 : ((flipWord w).take q₁.val).count false = T.size - 1 - (w.take p₄.val).count true := by
    rw [hq1_idx]; simpa [ht] using flipWord_take_count w p₄.val p₄.isLt true hp4
  have hrf_q3 : ((flipWord w).take q₃.val).count false = T.size - 1 - (w.take p₂.val).count true := by
    rw [hq3_idx]; simpa [ht] using flipWord_take_count w p₂.val p₂.isLt true hp2
  have hrt_q2 : ((flipWord w).take q₂.val).count true = U.size - 1 - (w.take p₃.val).count false := by
    rw [hq2_idx]; simpa [hf] using flipWord_take_count w p₃.val p₃.isLt false hp3
  have hrt_q4 : ((flipWord w).take q₄.val).count true = U.size - 1 - (w.take p₁.val).count false := by
    rw [hq4_idx]; simpa [hf] using flipWord_take_count w p₁.val p₁.isLt false hp1
  have hget_post_mir : ∀ k : ℕ, k < T.size →
      (postPaths T.mirror)[T.size - 1 - k]! = mirrorPath T ((prePaths T)[k]!) := by
    intro k hk
    rw [postPaths_mirror]
    have hlenT : (prePaths T).length = T.size := length_prePaths T
    have hlt1 : T.size - 1 - k < ((prePaths T).reverse.map (mirrorPath T)).length := by simp [hlenT]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
        List.getElem_map, List.getElem_reverse]
    have hlt2 : k < (prePaths T).length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    congr 2; omega
  have hget_pre_mir : ∀ k : ℕ, k < U.size →
      (prePaths U.mirror)[U.size - 1 - k]! = mirrorPath U ((postPaths U)[k]!) := by
    intro k hk
    rw [prePaths_mirror]
    have hlenU : (postPaths U).length = U.size := length_postPaths U
    have hlt1 : U.size - 1 - k < ((postPaths U).reverse.map (mirrorPath U)).length := by simp [hlenU]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
        List.getElem_map, List.getElem_reverse]
    have hlt2 : k < (postPaths U).length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    congr 2; omega
  rw [hrf_q1, hrf_q3, hget_post_mir _ (by omega), hget_post_mir _ (by omega)] at hancT
  rw [hrt_q2, hrt_q4, hget_pre_mir _ (by omega), hget_pre_mir _ (by omega)] at hancU
  have hvT2 : validPath T ((prePaths T)[(w.take p₂.val).count true]!) = true := by
    apply validPath_of_mem_prePaths
    have hlt : (w.take p₂.val).count true < (prePaths T).length := by rw [length_prePaths]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hvT4 : validPath T ((prePaths T)[(w.take p₄.val).count true]!) = true := by
    apply validPath_of_mem_prePaths
    have hlt : (w.take p₄.val).count true < (prePaths T).length := by rw [length_prePaths]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hvU1 : validPath U ((postPaths U)[(w.take p₁.val).count false]!) = true := by
    apply validPath_of_mem_postPaths
    have hlt : (w.take p₁.val).count false < (postPaths U).length := by rw [length_postPaths]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hvU3 : validPath U ((postPaths U)[(w.take p₃.val).count false]!) = true := by
    apply validPath_of_mem_postPaths
    have hlt : (w.take p₃.val).count false < (postPaths U).length := by rw [length_postPaths]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [isProperAnc_mirrorPath _ _ T hvT2 hvT4] at hancT
  rw [isProperAnc_mirrorPath _ _ U hvU3 hvU1] at hancU
  exact hquad p₁ p₂ p₃ p₄ hp12 hp23 hp34 hp1 hp2 hp3 hp4 ⟨hancU, hancT⟩

lemma f_le_f_mirror (T U : PlaneForest) : f T U ≤ f U.mirror T.mirror := by
  unfold f
  set L1 := (allInterleavings T.size U.size).filter (fun w => decide (Admissible T U w))
  set L2 := (allInterleavings U.mirror.size T.mirror.size).filter (fun w => decide (Admissible U.mirror T.mirror w))
  have hsub : L1.map flipWord ⊆ L2 := by
    intro w' hw'
    rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
    rw [List.mem_filter] at hw ⊢
    have hadm : Admissible T U w := of_decide_eq_true hw.2
    have hadm' := admissible_flipWord hadm
    refine ⟨?_, decide_eq_true hadm'⟩
    rw [mem_allInterleavings]
    exact ⟨hadm'.1, hadm'.2.1⟩
  have hnd : (L1.map flipWord).Nodup := by
    refine ((nodup_allInterleavings T.size U.size).filter _).map ?_
    intro a b h
    have := congrArg flipWord h
    rwa [flipWord_involutive, flipWord_involutive] at this
  have hle := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
  simpa using hle

lemma f_mirror_swap (T U : PlaneForest) : f T U = f U.mirror T.mirror := by
  apply le_antisymm (f_le_f_mirror T U)
  have := f_le_f_mirror U.mirror T.mirror
  simpa [PlaneForest.mirror_mirror] using this

end Av1324C30aLB

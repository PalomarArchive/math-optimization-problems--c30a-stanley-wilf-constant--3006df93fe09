module

public import Av1324C30aLB.Interleaving

@[expose] public section

namespace Av1324C30aLB


lemma getElem_idxOf_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {L : List α} (hnd : L.Nodup)
    (i : ℕ) (hi : i < L.length) : L.idxOf L[i] = i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < as.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hne : a ≠ as[i']'hi' := fun heq => hnd.1 (heq ▸ List.getElem_mem hi')
      have hbeq : (a == as[i']'hi') = false := beq_eq_false_iff_ne.mpr hne
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (· + 1) (ih hnd.2 i' hi')

lemma pairwise_getElem_lt_iff {α : Type*} {L : List α} {R : α → α → Bool}
    (hpw : L.Pairwise (fun x y => R x y = true))
    (hirr : ∀ x, R x x = false)
    (hasym : ∀ x y, R x y = true → R y x = false)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    i < j ↔ R L[i] L[j] = true := by
  constructor
  · intro hij
    exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  · intro hR
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · rw [hirr] at hR; cases hR
    · have hji : R L[j] L[i] = true := List.pairwise_iff_getElem.mp hpw j i hj hi hgt
      rw [hasym _ _ hji] at hR; cases hR

lemma preLt_asym : ∀ x y : List ℕ, preLt x y = true → preLt y x = false
  | [], [], h => by simp [preLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [preLt] at h
  | a :: as, b :: bs, h => by
    simp only [preLt] at h ⊢
    by_cases hab : a < b
    · have hba : ¬ b < a := by omega
      have hne : (b == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hba, hne]
    · simp only [hab, ↓reduceIte] at h
      by_cases heq : a == b
      · have hEq : a = b := beq_iff_eq.mp heq
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte] at h
        simp [preLt_asym as bs h]
      · simp [heq] at h

lemma postLt_asym : ∀ x y : List ℕ, postLt x y = true → postLt y x = false
  | [], _, h => by simp [postLt] at h
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [postLt] at h ⊢
    by_cases hab : a < b
    · have hba : ¬ b < a := by omega
      have hne : (b == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hba, hne]
    · simp only [hab, ↓reduceIte] at h
      by_cases heq : a == b
      · have hEq : a = b := beq_iff_eq.mp heq
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte] at h
        simp [postLt_asym as bs h]
      · simp [heq] at h

lemma mem_prePaths_iff_validPath : ∀ (F : PlaneForest) (p : List ℕ),
    p ∈ prePaths F ↔ validPath F p = true := by
  intro F
  induction hsz : PlaneForest.size F using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    intro p
    constructor
    · exact validPath_of_mem_prePaths F p
    · intro hv
      cases p with
      | nil => simp [validPath] at hv
      | cons i rest =>
        simp only [validPath] at hv
        cases hget : F[i]? with
        | none => rw [hget] at hv; cases hv
        | some t =>
          cases t with
          | node cs =>
            rw [hget] at hv
            have hlt : i < F.length := by
              by_contra hge
              have := List.getElem?_eq_none (by omega : F.length ≤ i)
              rw [this] at hget; cases hget
            have hsplit : F = F.take i ++ [.node cs] ++ F.drop (i + 1) := by
              have h1 := List.take_append_drop i F
              have h2 : F.drop i = F[i] :: F.drop (i + 1) := List.drop_eq_getElem_cons hlt
              have hfi : F[i] = .node cs := by
                have := List.getElem?_eq_getElem hlt
                rw [hget] at this; exact Option.some.inj this.symm
              rw [h2, hfi] at h1
              simpa [List.append_assoc] using h1.symm
            have hlen_take : (F.take i).length = i := List.length_take_of_le (le_of_lt hlt)
            unfold prePaths
            rw [hsplit, prePathsForest_append, prePathsForest_append]
            simp only [zero_add, hlen_take, List.mem_append]
            left; right
            simp only [prePathsForest, List.append_nil, List.mem_map]
            refine ⟨rest, ?_, rfl⟩
            simp only [prePathsNode, List.mem_cons]
            cases rest with
            | nil => left; rfl
            | cons a as =>
              right
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hv
              have hcs_lt : PlaneForest.size cs < n := by
                have hsz2 := congrArg PlaneForest.size hsplit
                simp [PlaneForest.size_append] at hsz2
                omega
              exact (ih (PlaneForest.size cs) hcs_lt cs rfl (a :: as)).mpr hv

lemma mem_postPaths_iff_validPath (F : PlaneForest) (p : List ℕ) :
    p ∈ postPaths F ↔ validPath F p = true := by
  constructor
  · exact validPath_of_mem_postPaths F p
  · intro hv
    have hm := mirrorPath_validPath p F hv
    have hpre : mirrorPath F p ∈ prePaths F.mirror := (mem_prePaths_iff_validPath F.mirror _).mpr hm
    rw [prePaths_mirror] at hpre
    rcases List.mem_map.mp hpre with ⟨q, hq, hEq⟩
    rw [List.mem_reverse] at hq
    have hvq := validPath_of_mem_postPaths F q hq
    have hpq : p = q := by
      have h1 := congrArg (mirrorPath F.mirror) hEq
      rw [mirrorPath_involutive q F hvq, mirrorPath_involutive p F hv] at h1
      exact h1.symm
    rwa [hpq]

lemma mirrorPath_mem_prePaths_mirror {F : PlaneForest} {p : List ℕ} (hp : p ∈ prePaths F) :
    mirrorPath F p ∈ prePaths F.mirror :=
  (mem_prePaths_iff_validPath F.mirror _).mpr (mirrorPath_validPath p F ((mem_prePaths_iff_validPath F p).mp hp))

lemma mirrorPath_mem_postPaths_mirror {F : PlaneForest} {p : List ℕ} (hp : p ∈ postPaths F) :
    mirrorPath F p ∈ postPaths F.mirror :=
  (mem_postPaths_iff_validPath F.mirror _).mpr (mirrorPath_validPath p F ((mem_postPaths_iff_validPath F p).mp hp))

def sigmaF (F : PlaneForest) : Equiv.Perm (Fin F.size) where
  toFun i :=
    ⟨(prePaths F.mirror).idxOf (mirrorPath F ((prePaths F)[i.val]'(by rw [length_prePaths]; exact i.isLt))), by
      have hm := mirrorPath_mem_prePaths_mirror (List.getElem_mem (by rw [length_prePaths]; exact i.isLt))
      have hlt := List.idxOf_lt_length_of_mem hm
      have hl1 := length_prePaths F.mirror
      have hl2 := PlaneForest.size_mirror F
      omega⟩
  invFun j :=
    ⟨(prePaths F).idxOf (mirrorPath F.mirror ((prePaths F.mirror)[j.val]'(by
        have hj := j.isLt; have hl1 := length_prePaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega))), by
      have hj : j.val < (prePaths F.mirror).length := by
        have hj0 := j.isLt; have hl1 := length_prePaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega
      have hq : (prePaths F.mirror)[j.val]'hj ∈ prePaths F.mirror := List.getElem_mem hj
      have hm := mirrorPath_mem_prePaths_mirror hq
      rw [PlaneForest.mirror_mirror] at hm
      have hlt := List.idxOf_lt_length_of_mem hm
      have hl1 := length_prePaths F
      omega⟩
  left_inv i := by
    ext
    dsimp only
    have hi : i.val < (prePaths F).length := by rw [length_prePaths]; exact i.isLt
    set p := (prePaths F)[i.val]'hi
    have hp : p ∈ prePaths F := List.getElem_mem hi
    have hm : mirrorPath F p ∈ prePaths F.mirror := mirrorPath_mem_prePaths_mirror hp
    have hidx : (prePaths F.mirror).idxOf (mirrorPath F p) < (prePaths F.mirror).length :=
      List.idxOf_lt_length_of_mem hm
    have hget : (prePaths F.mirror)[(prePaths F.mirror).idxOf (mirrorPath F p)]'hidx = mirrorPath F p :=
      List.getElem_idxOf hidx
    rw [hget, mirrorPath_involutive p F (validPath_of_mem_prePaths F p hp)]
    exact getElem_idxOf_of_nodup (nodup_prePaths F) i.val hi
  right_inv j := by
    ext
    dsimp only
    have hj : j.val < (prePaths F.mirror).length := by
      have hj0 := j.isLt; have hl1 := length_prePaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega
    set q := (prePaths F.mirror)[j.val]'hj
    have hq : q ∈ prePaths F.mirror := List.getElem_mem hj
    have hm : mirrorPath F.mirror q ∈ prePaths F := by
      have := mirrorPath_mem_prePaths_mirror hq
      rwa [PlaneForest.mirror_mirror] at this
    have hidx : (prePaths F).idxOf (mirrorPath F.mirror q) < (prePaths F).length :=
      List.idxOf_lt_length_of_mem hm
    have hget : (prePaths F)[(prePaths F).idxOf (mirrorPath F.mirror q)]'hidx = mirrorPath F.mirror q :=
      List.getElem_idxOf hidx
    rw [hget]
    have hinv := mirrorPath_involutive q F.mirror (validPath_of_mem_prePaths F.mirror q hq)
    rw [PlaneForest.mirror_mirror] at hinv
    rw [hinv]
    exact getElem_idxOf_of_nodup (nodup_prePaths F.mirror) j.val hj

def tauF (F : PlaneForest) : Equiv.Perm (Fin F.size) where
  toFun i :=
    ⟨(postPaths F.mirror).idxOf (mirrorPath F ((postPaths F)[i.val]'(by rw [length_postPaths]; exact i.isLt))), by
      have hm := mirrorPath_mem_postPaths_mirror (List.getElem_mem (by rw [length_postPaths]; exact i.isLt))
      have hlt := List.idxOf_lt_length_of_mem hm
      have hl1 := length_postPaths F.mirror
      have hl2 := PlaneForest.size_mirror F
      omega⟩
  invFun j :=
    ⟨(postPaths F).idxOf (mirrorPath F.mirror ((postPaths F.mirror)[j.val]'(by
        have hj := j.isLt; have hl1 := length_postPaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega))), by
      have hj : j.val < (postPaths F.mirror).length := by
        have hj0 := j.isLt; have hl1 := length_postPaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega
      have hq : (postPaths F.mirror)[j.val]'hj ∈ postPaths F.mirror := List.getElem_mem hj
      have hm := mirrorPath_mem_postPaths_mirror hq
      rw [PlaneForest.mirror_mirror] at hm
      have hlt := List.idxOf_lt_length_of_mem hm
      have hl1 := length_postPaths F
      omega⟩
  left_inv i := by
    ext
    dsimp only
    have hi : i.val < (postPaths F).length := by rw [length_postPaths]; exact i.isLt
    set p := (postPaths F)[i.val]'hi
    have hp : p ∈ postPaths F := List.getElem_mem hi
    have hm : mirrorPath F p ∈ postPaths F.mirror := mirrorPath_mem_postPaths_mirror hp
    have hidx : (postPaths F.mirror).idxOf (mirrorPath F p) < (postPaths F.mirror).length :=
      List.idxOf_lt_length_of_mem hm
    have hget : (postPaths F.mirror)[(postPaths F.mirror).idxOf (mirrorPath F p)]'hidx = mirrorPath F p :=
      List.getElem_idxOf hidx
    rw [hget, mirrorPath_involutive p F (validPath_of_mem_postPaths F p hp)]
    exact getElem_idxOf_of_nodup (nodup_postPaths F) i.val hi
  right_inv j := by
    ext
    dsimp only
    have hj : j.val < (postPaths F.mirror).length := by
      have hj0 := j.isLt; have hl1 := length_postPaths F.mirror; have hl2 := PlaneForest.size_mirror F; omega
    set q := (postPaths F.mirror)[j.val]'hj
    have hq : q ∈ postPaths F.mirror := List.getElem_mem hj
    have hm : mirrorPath F.mirror q ∈ postPaths F := by
      have := mirrorPath_mem_postPaths_mirror hq
      rwa [PlaneForest.mirror_mirror] at this
    have hidx : (postPaths F).idxOf (mirrorPath F.mirror q) < (postPaths F).length :=
      List.idxOf_lt_length_of_mem hm
    have hget : (postPaths F)[(postPaths F).idxOf (mirrorPath F.mirror q)]'hidx = mirrorPath F.mirror q :=
      List.getElem_idxOf hidx
    rw [hget]
    have hinv := mirrorPath_involutive q F.mirror (validPath_of_mem_postPaths F.mirror q hq)
    rw [PlaneForest.mirror_mirror] at hinv
    rw [hinv]
    exact getElem_idxOf_of_nodup (nodup_postPaths F.mirror) j.val hj

lemma sigmaF_symm_val (F : PlaneForest) (i : Fin F.size) :
    ((sigmaF F).symm i).val = (sigmaF F.mirror ⟨i.val, by rw [PlaneForest.size_mirror]; exact i.isLt⟩).val := by
  simp [sigmaF, PlaneForest.mirror_mirror]

lemma tauF_symm_val (F : PlaneForest) (i : Fin F.size) :
    ((tauF F).symm i).val = (tauF F.mirror ⟨i.val, by rw [PlaneForest.size_mirror]; exact i.isLt⟩).val := by
  simp [tauF, PlaneForest.mirror_mirror]

lemma preLt_mirrorPath_of_preLt : ∀ (p q : List ℕ) (F : PlaneForest),
    validPath F p = true → validPath F q = true → preLt p q = true →
    (preLt (mirrorPath F p) (mirrorPath F q) = true ↔ isProperAnc p q = true)
  | [], _, _, hp, _, _ => by simp [validPath] at hp
  | _, [], _, _, hq, _ => by simp [validPath] at hq
  | i :: rp, j :: rq, F, hp, hq, hpre => by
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
        simp only [preLt] at hpre
        simp only [mirrorPath, hgi, hgj, preLt, isProperAnc_cons_iff]
        by_cases hij : i < j
        · have hrev_lt : ¬ (F.length - 1 - i < F.length - 1 - j) := by omega
          have hrev_eq : ((F.length - 1 - i) == (F.length - 1 - j)) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hne : i ≠ j := by omega
          simp [hrev_lt, hrev_eq, hne]
        · simp only [hij, ↓reduceIte] at hpre
          by_cases heq : i == j
          · have hEq : i = j := beq_iff_eq.mp heq
            subst hEq
            rw [hgi] at hgj
            have hcs : csi = csj := by cases hgj; rfl
            subst hcs
            simp only [beq_self_eq_true, ↓reduceIte] at hpre
            have hnlt : ¬ (F.length - 1 - i < F.length - 1 - i) := by omega
            simp only [hnlt, ↓reduceIte, beq_self_eq_true, true_and]
            cases rp with
            | nil =>
              cases rq with
              | nil => simp [preLt] at hpre
              | cons b bs =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hq
                have hv := mirrorPath_validPath (b :: bs) csi hq
                cases hm : mirrorPath csi (b :: bs) with
                | nil => rw [hm] at hv; simp [validPath] at hv
                | cons c cs' => simp [mirrorPath, preLt, isProperAnc]
            | cons a as =>
              cases rq with
              | nil => simp [preLt] at hpre
              | cons b bs =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp hq
                exact preLt_mirrorPath_of_preLt (a :: as) (b :: bs) csi hp hq hpre
          · simp [heq] at hpre

lemma postLt_mirrorPath_of_postLt : ∀ (p q : List ℕ) (F : PlaneForest),
    validPath F p = true → validPath F q = true → postLt p q = true →
    (postLt (mirrorPath F p) (mirrorPath F q) = true ↔ isProperAnc q p = true)
  | [], _, _, hp, _, _ => by simp [validPath] at hp
  | _, [], _, _, hq, _ => by simp [validPath] at hq
  | i :: rp, j :: rq, F, hp, hq, hpost => by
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
        simp only [postLt] at hpost
        simp only [mirrorPath, hgi, hgj, postLt, isProperAnc_cons_iff]
        by_cases hij : i < j
        · have hrev_lt : ¬ (F.length - 1 - i < F.length - 1 - j) := by omega
          have hrev_eq : ((F.length - 1 - i) == (F.length - 1 - j)) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hne : j ≠ i := by omega
          simp [hrev_lt, hrev_eq, hne]
        · simp only [hij, ↓reduceIte] at hpost
          by_cases heq : i == j
          · have hEq : i = j := beq_iff_eq.mp heq
            subst hEq
            rw [hgi] at hgj
            have hcs : csi = csj := by cases hgj; rfl
            subst hcs
            simp only [beq_self_eq_true, ↓reduceIte] at hpost
            have hnlt : ¬ (F.length - 1 - i < F.length - 1 - i) := by omega
            simp only [hnlt, ↓reduceIte, beq_self_eq_true, true_and]
            cases rp with
            | nil => simp [postLt] at hpost
            | cons a as =>
              cases rq with
              | nil =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp
                have hv := mirrorPath_validPath (a :: as) csi hp
                cases hm : mirrorPath csi (a :: as) with
                | nil => rw [hm] at hv; simp [validPath] at hv
                | cons c cs' => simp [mirrorPath, postLt, isProperAnc]
              | cons b bs =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp hq
                exact postLt_mirrorPath_of_postLt (a :: as) (b :: bs) csi hp hq hpost
          · simp [heq] at hpost

lemma sigmaF_lt_iff (F : PlaneForest) {i j : Fin F.size} (hij : i < j) :
    sigmaF F i < sigmaF F j ↔
      isProperAnc ((prePaths F)[i.val]!) ((prePaths F)[j.val]!) = true := by
  have hi : i.val < (prePaths F).length := by rw [length_prePaths]; exact i.isLt
  have hj : j.val < (prePaths F).length := by rw [length_prePaths]; exact j.isLt
  set x := (prePaths F)[i.val]
  set y := (prePaths F)[j.val]
  have hx : x ∈ prePaths F := List.getElem_mem hi
  have hy : y ∈ prePaths F := List.getElem_mem hj
  have hxm : mirrorPath F x ∈ prePaths F.mirror := mirrorPath_mem_prePaths_mirror hx
  have hym : mirrorPath F y ∈ prePaths F.mirror := mirrorPath_mem_prePaths_mirror hy
  have hpre : preLt x y = true :=
    (pairwise_getElem_lt_iff (pairwise_prePaths F) preLt_irrefl preLt_asym hi hj).mp hij
  have hidx_i : (sigmaF F i).val < (prePaths F.mirror).length := List.idxOf_lt_length_of_mem hxm
  have hidx_j : (sigmaF F j).val < (prePaths F.mirror).length := List.idxOf_lt_length_of_mem hym
  have hget_i : (prePaths F.mirror)[(sigmaF F i).val]'hidx_i = mirrorPath F x := List.getElem_idxOf hidx_i
  have hget_j : (prePaths F.mirror)[(sigmaF F j).val]'hidx_j = mirrorPath F y := List.getElem_idxOf hidx_j
  have h1 : (sigmaF F i).val < (sigmaF F j).val ↔ preLt (mirrorPath F x) (mirrorPath F y) = true := by
    have := pairwise_getElem_lt_iff (pairwise_prePaths F.mirror) preLt_irrefl preLt_asym hidx_i hidx_j
    rwa [hget_i, hget_j] at this
  have h2 := preLt_mirrorPath_of_preLt x y F (validPath_of_mem_prePaths F x hx)
    (validPath_of_mem_prePaths F y hy) hpre
  have hx' : (prePaths F)[i.val]! = x := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hy' : (prePaths F)[j.val]! = y := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hx', hy']
  exact h1.trans h2

lemma tauF_lt_iff (F : PlaneForest) {i j : Fin F.size} (hij : i < j) :
    tauF F i < tauF F j ↔
      isProperAnc ((postPaths F)[j.val]!) ((postPaths F)[i.val]!) = true := by
  have hi : i.val < (postPaths F).length := by rw [length_postPaths]; exact i.isLt
  have hj : j.val < (postPaths F).length := by rw [length_postPaths]; exact j.isLt
  set x := (postPaths F)[i.val]
  set y := (postPaths F)[j.val]
  have hx : x ∈ postPaths F := List.getElem_mem hi
  have hy : y ∈ postPaths F := List.getElem_mem hj
  have hxm : mirrorPath F x ∈ postPaths F.mirror := mirrorPath_mem_postPaths_mirror hx
  have hym : mirrorPath F y ∈ postPaths F.mirror := mirrorPath_mem_postPaths_mirror hy
  have hpost : postLt x y = true :=
    (pairwise_getElem_lt_iff (pairwise_postPaths F) postLt_irrefl postLt_asym hi hj).mp hij
  have hidx_i : (tauF F i).val < (postPaths F.mirror).length := List.idxOf_lt_length_of_mem hxm
  have hidx_j : (tauF F j).val < (postPaths F.mirror).length := List.idxOf_lt_length_of_mem hym
  have hget_i : (postPaths F.mirror)[(tauF F i).val]'hidx_i = mirrorPath F x := List.getElem_idxOf hidx_i
  have hget_j : (postPaths F.mirror)[(tauF F j).val]'hidx_j = mirrorPath F y := List.getElem_idxOf hidx_j
  have h1 : (tauF F i).val < (tauF F j).val ↔ postLt (mirrorPath F x) (mirrorPath F y) = true := by
    have := pairwise_getElem_lt_iff (pairwise_postPaths F.mirror) postLt_irrefl postLt_asym hidx_i hidx_j
    rwa [hget_i, hget_j] at this
  have h2 := postLt_mirrorPath_of_postLt x y F (validPath_of_mem_postPaths F x hx)
    (validPath_of_mem_postPaths F y hy) hpost
  have hx' : (postPaths F)[i.val]! = x := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hy' : (postPaths F)[j.val]! = y := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hx', hy']
  exact h1.trans h2

lemma sigmaF_avoids213 (F : PlaneForest) (i₁ i₂ i₃ : Fin F.size)
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    ¬ (sigmaF F i₂ < sigmaF F i₁ ∧ sigmaF F i₁ < sigmaF F i₃) := by
  rintro ⟨h21, h13⟩
  have h13_anc := (sigmaF_lt_iff F (lt_trans h12 h23)).mp h13
  have h23_anc := (sigmaF_lt_iff F h23).mp (lt_trans h21 h13)
  rcases isProperAnc_linear h13_anc h23_anc with heq | h12_anc | h21_anc
  · have hlt1 : i₁.val < (prePaths F).length := by rw [length_prePaths]; exact i₁.isLt
    have hlt2 : i₂.val < (prePaths F).length := by rw [length_prePaths]; exact i₂.isLt
    have h1 : (prePaths F)[i₁.val]! = (prePaths F)[i₁.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
    have h2 : (prePaths F)[i₂.val]! = (prePaths F)[i₂.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    rw [h1, h2] at heq
    have := (List.Nodup.getElem_inj_iff (nodup_prePaths F)).mp heq
    exact absurd this (ne_of_lt h12)
  · have h12_lt := (sigmaF_lt_iff F h12).mpr h12_anc
    exact absurd (lt_trans h21 h12_lt) (lt_irrefl _)
  · have hpre21 := preLt_of_isProperAnc h21_anc
    have hlt1 : i₁.val < (prePaths F).length := by rw [length_prePaths]; exact i₁.isLt
    have hlt2 : i₂.val < (prePaths F).length := by rw [length_prePaths]; exact i₂.isLt
    have hpre12 := (pairwise_getElem_lt_iff (pairwise_prePaths F) preLt_irrefl preLt_asym hlt1 hlt2).mp h12
    have h1 : (prePaths F)[i₁.val]! = (prePaths F)[i₁.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
    have h2 : (prePaths F)[i₂.val]! = (prePaths F)[i₂.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    rw [h1, h2] at hpre21
    rw [preLt_asym _ _ hpre12] at hpre21; cases hpre21

lemma tauF_avoids132 (F : PlaneForest) (i₁ i₂ i₃ : Fin F.size)
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    ¬ (tauF F i₁ < tauF F i₃ ∧ tauF F i₃ < tauF F i₂) := by
  rintro ⟨h13, h32⟩
  have h13_anc := (tauF_lt_iff F (lt_trans h12 h23)).mp h13
  have h12_anc := (tauF_lt_iff F h12).mp (lt_trans h13 h32)
  rcases isProperAnc_linear h13_anc h12_anc with heq | h32_anc | h23_anc
  · have hlt2 : i₂.val < (postPaths F).length := by rw [length_postPaths]; exact i₂.isLt
    have hlt3 : i₃.val < (postPaths F).length := by rw [length_postPaths]; exact i₃.isLt
    have h2 : (postPaths F)[i₂.val]! = (postPaths F)[i₂.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    have h3 : (postPaths F)[i₃.val]! = (postPaths F)[i₃.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt3, Option.getD_some]
    rw [h2, h3] at heq
    have := (List.Nodup.getElem_inj_iff (nodup_postPaths F)).mp heq
    exact absurd this.symm (ne_of_lt h23)
  · have h23_lt := (tauF_lt_iff F h23).mpr h32_anc
    exact absurd (lt_trans h32 h23_lt) (lt_irrefl _)
  · have hpost32 := postLt_of_isProperAnc h23_anc
    have hlt2 : i₂.val < (postPaths F).length := by rw [length_postPaths]; exact i₂.isLt
    have hlt3 : i₃.val < (postPaths F).length := by rw [length_postPaths]; exact i₃.isLt
    have hpost23 := (pairwise_getElem_lt_iff (pairwise_postPaths F) postLt_irrefl postLt_asym hlt2 hlt3).mp h23
    have h2 : (postPaths F)[i₂.val]! = (postPaths F)[i₂.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    have h3 : (postPaths F)[i₃.val]! = (postPaths F)[i₃.val] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt3, Option.getD_some]
    rw [h2, h3] at hpost32
    rw [postLt_asym _ _ hpost23] at hpost32; cases hpost32

lemma tauF_eq_rot_sigmaF_mirror (F : PlaneForest) (i : Fin F.size) :
    (tauF F i).val = F.size - 1 - (sigmaF F.mirror ⟨F.size - 1 - i.val, by rw [PlaneForest.size_mirror]; omega⟩).val := by
  have hlen : (postPaths F).length = F.size := length_postPaths F
  have hi : i.val < F.size := i.isLt
  set x := (postPaths F)[i.val]'(by omega)
  have hx : x ∈ postPaths F := List.getElem_mem _
  have hpre_m : prePaths F.mirror = (postPaths F).reverse.map (mirrorPath F) := prePaths_mirror F
  have hrev_idx : F.size - 1 - i.val < (prePaths F.mirror).length := by
    rw [length_prePaths, PlaneForest.size_mirror]; omega
  have hget_pre_m : (prePaths F.mirror)[F.size - 1 - i.val]'hrev_idx = mirrorPath F x := by
    have h1 : ((postPaths F).reverse.map (mirrorPath F))[F.size - 1 - i.val]'(by simp [hlen]; omega) =
        mirrorPath F x := by
      simp only [List.getElem_map, List.getElem_reverse]
      congr 2; omega
    simpa [hpre_m] using h1
  have hmir_x : mirrorPath F.mirror (mirrorPath F x) = x :=
    mirrorPath_involutive x F (validPath_of_mem_postPaths F x hx)
  have hsig : (sigmaF F.mirror ⟨F.size - 1 - i.val, by rw [PlaneForest.size_mirror]; omega⟩).val =
      (prePaths F).idxOf x := by
    simp only [sigmaF, Equiv.coe_fn_mk, PlaneForest.mirror_mirror]
    rw [hget_pre_m, hmir_x]
  rw [hsig]
  set k := (prePaths F).idxOf x
  have hx_pre : x ∈ prePaths F := (mem_prePaths_iff_validPath F x).mpr (validPath_of_mem_postPaths F x hx)
  have hk_lt : k < F.size := by
    have := List.idxOf_lt_length_of_mem hx_pre; rwa [length_prePaths] at this
  have hget_pre : (prePaths F)[k]'(by rw [length_prePaths]; exact hk_lt) = x :=
    List.getElem_idxOf (by rw [length_prePaths]; exact hk_lt)
  have hpost_m : postPaths F.mirror = (prePaths F).reverse.map (mirrorPath F) := postPaths_mirror F
  have hget_post_m : (postPaths F.mirror)[F.size - 1 - k]'(by rw [length_postPaths, PlaneForest.size_mirror]; omega) =
      mirrorPath F x := by
    have h1 : ((prePaths F).reverse.map (mirrorPath F))[F.size - 1 - k]'(by simp [length_prePaths]; omega) =
        mirrorPath F x := by
      simp only [List.getElem_map, List.getElem_reverse]
      congr 1
      have : (prePaths F).length - 1 - (F.size - 1 - k) = k := by rw [length_prePaths]; omega
      simpa [this] using hget_pre
    simpa [hpost_m] using h1
  have hidx_eq : (postPaths F.mirror).idxOf (mirrorPath F x) = F.size - 1 - k := by
    rw [← hget_post_m]
    exact getElem_idxOf_of_nodup (nodup_postPaths F.mirror) (F.size - 1 - k)
      (by rw [length_postPaths, PlaneForest.size_mirror]; omega)
  exact hidx_eq

lemma sigmaF_injective : ∀ (n : ℕ) (F₁ F₂ : PlaneForest) (h₁ : F₁.size = n) (h₂ : F₂.size = n),
    (∀ i j : Fin n,
      (sigmaF F₁ ⟨i.val, by omega⟩ < sigmaF F₁ ⟨j.val, by omega⟩) ↔
      (sigmaF F₂ ⟨i.val, by omega⟩ < sigmaF F₂ ⟨j.val, by omega⟩)) →
    F₁ = F₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F₁ F₂ h₁ h₂ hcmp
    cases F₁ with
    | nil =>
      cases F₂ with
      | nil => rfl
      | cons t₂ ts₂ =>
        cases t₂ with | node cs₂ => simp at h₁ h₂; omega
    | cons t₁ ts₁ =>
      cases F₂ with
      | nil =>
        cases t₁ with | node cs₁ => simp at h₁ h₂; omega
      | cons t₂ ts₂ =>
        cases t₁ with | node cs₁ =>
        cases t₂ with | node cs₂ =>
        have hpre_split : ∀ (cs ts : PlaneForest),
            prePaths (.node cs :: ts) =
              [0] :: (prePaths cs).map (0 :: ·) ++ prePathsForest 1 ts := by
          intro cs ts
          simp [prePaths, prePathsForest, prePathsNode]
        have hanc0 : ∀ (cs ts : PlaneForest) (j : ℕ) (hj : j < PlaneForest.size (.node cs :: ts)) (hj0 : 0 < j),
            isProperAnc ((prePaths (.node cs :: ts))[0]!) ((prePaths (.node cs :: ts))[j]!) = true ↔
              j ≤ cs.size := by
          intro cs ts j hj hj0
          have hlen_cs : ((prePaths cs).map (0 :: ·)).length = cs.size := by simp [length_prePaths]
          have h0 : (prePaths (.node cs :: ts))[0]! = [0] := by
            rw [hpre_split]; simp
          rw [h0]
          have hj_len : j < (prePaths (.node cs :: ts)).length := by rw [length_prePaths]; exact hj
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some]
          by_cases hle : j ≤ cs.size
          · have hj1 : j - 1 < ((prePaths cs).map (0 :: ·)).length := by omega
            have hget : (prePaths (.node cs :: ts))[j]'hj_len =
                0 :: (prePaths cs)[j - 1]'(by rw [length_prePaths]; omega) := by
              have hcat : prePaths (.node cs :: ts) =
                  ([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts := hpre_split cs ts
              have hj_left : j < ([0] :: (prePaths cs).map (0 :: ·)).length := by simp [hlen_cs]; omega
              have hA : (([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts)[j]'(by rw [← hcat]; exact hj_len) =
                  ([0] :: (prePaths cs).map (0 :: ·))[j]'hj_left := List.getElem_append_left hj_left
              have hB : ([0] :: (prePaths cs).map (0 :: ·))[j]'hj_left =
                  ((prePaths cs).map (0 :: ·))[j - 1]'hj1 := by
                cases j with | zero => omega | succ j' => simp
              have hC : ((prePaths cs).map (0 :: ·))[j - 1]'hj1 =
                  0 :: (prePaths cs)[j - 1]'(by rw [length_prePaths]; omega) := List.getElem_map _
              simpa [hcat] using hA.trans (hB.trans hC)
            rw [hget]
            have hj1' : j - 1 < (prePaths cs).length := by rw [length_prePaths]; omega
            have hne_nil : (prePaths cs)[j - 1]'hj1' ≠ [] := by
              have hv := validPath_of_mem_prePaths cs _ (List.getElem_mem hj1')
              intro heq; rw [heq] at hv; simp [validPath] at hv
            constructor
            · intro _; exact hle
            · intro _
              rw [isProperAnc_cons_iff]
              refine ⟨rfl, ?_⟩
              rw [isProperAnc_iff]
              exact ⟨List.nil_prefix, hne_nil.symm⟩
          · have hcat : prePaths (.node cs :: ts) =
                ([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts := hpre_split cs ts
            have hj_ge : ([0] :: (prePaths cs).map (0 :: ·)).length ≤ j := by simp [hlen_cs]; omega
            have hsub_lt : j - ([0] :: (prePaths cs).map (0 :: ·)).length < (prePathsForest 1 ts).length := by
              have hl := congrArg List.length hcat; rw [List.length_append] at hl; omega
            have hmem : (prePaths (.node cs :: ts))[j]'hj_len ∈ prePathsForest 1 ts := by
              have hA : (([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts)[j]'(by rw [← hcat]; exact hj_len) =
                  (prePathsForest 1 ts)[j - ([0] :: (prePaths cs).map (0 :: ·)).length]'hsub_lt :=
                List.getElem_append_right hj_ge
              have hB : (prePaths (.node cs :: ts))[j]'hj_len =
                  (prePathsForest 1 ts)[j - ([0] :: (prePaths cs).map (0 :: ·)).length]'hsub_lt := by
                simpa [hcat] using hA
              rw [hB]
              exact List.getElem_mem hsub_lt
            rcases prePathsForest_head_ge 1 ts _ hmem with ⟨k, r, heq_p, hk⟩
            rw [heq_p]
            constructor
            · intro hanc
              rw [isProperAnc_cons_iff] at hanc
              omega
            · intro hbad; omega
        have hsz1 : PlaneForest.size (.node cs₁ :: ts₁) = 1 + PlaneForest.size cs₁ + PlaneForest.size ts₁ := by
          simp [Nat.add_assoc]
        have hsz2 : PlaneForest.size (.node cs₂ :: ts₂) = 1 + PlaneForest.size cs₂ + PlaneForest.size ts₂ := by
          simp [Nat.add_assoc]
        have hcs_eq : PlaneForest.size cs₁ = PlaneForest.size cs₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hj_lt : PlaneForest.size cs₁ + 1 < n := by omega
            have h0lt1 : (⟨0, by omega⟩ : Fin (PlaneForest.size (.node cs₁ :: ts₁))) <
                ⟨PlaneForest.size cs₁ + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos _)
            have h0lt2 : (⟨0, by omega⟩ : Fin (PlaneForest.size (.node cs₂ :: ts₂))) <
                ⟨PlaneForest.size cs₁ + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos _)
            have hcmp0 := hcmp ⟨0, by omega⟩ ⟨PlaneForest.size cs₁ + 1, hj_lt⟩
            rw [sigmaF_lt_iff (.node cs₁ :: ts₁) h0lt1, sigmaF_lt_iff (.node cs₂ :: ts₂) h0lt2] at hcmp0
            rw [hanc0 cs₁ ts₁ (PlaneForest.size cs₁ + 1) (by omega) (by omega),
                hanc0 cs₂ ts₂ (PlaneForest.size cs₁ + 1) (by omega) (by omega)] at hcmp0
            omega
          · have hj_lt : PlaneForest.size cs₂ + 1 < n := by omega
            have h0lt1 : (⟨0, by omega⟩ : Fin (PlaneForest.size (.node cs₁ :: ts₁))) <
                ⟨PlaneForest.size cs₂ + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos _)
            have h0lt2 : (⟨0, by omega⟩ : Fin (PlaneForest.size (.node cs₂ :: ts₂))) <
                ⟨PlaneForest.size cs₂ + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos _)
            have hcmp0 := hcmp ⟨0, by omega⟩ ⟨PlaneForest.size cs₂ + 1, hj_lt⟩
            rw [sigmaF_lt_iff (.node cs₁ :: ts₁) h0lt1, sigmaF_lt_iff (.node cs₂ :: ts₂) h0lt2] at hcmp0
            rw [hanc0 cs₁ ts₁ (PlaneForest.size cs₂ + 1) (by omega) (by omega),
                hanc0 cs₂ ts₂ (PlaneForest.size cs₂ + 1) (by omega) (by omega)] at hcmp0
            omega
        have hget_cs : ∀ (cs ts : PlaneForest) (a : ℕ) (ha : a < PlaneForest.size cs),
            (prePaths (.node cs :: ts))[a + 1]! = 0 :: (prePaths cs)[a]! := by
          intro cs ts a ha
          have hcat : prePaths (.node cs :: ts) =
              ([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts := hpre_split cs ts
          have ha_len : a < (prePaths cs).length := by rw [length_prePaths]; exact ha
          have ha1_len : a + 1 < (prePaths (.node cs :: ts)).length := by
            rw [length_prePaths]; simp; omega
          have ha1_left : a + 1 < ([0] :: (prePaths cs).map (0 :: ·)).length := by
            simp [length_prePaths]; omega
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha1_len, Option.getD_some,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha_len, Option.getD_some]
          have hA : (([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts)[a + 1]'(by rw [← hcat]; exact ha1_len) =
              ([0] :: (prePaths cs).map (0 :: ·))[a + 1]'ha1_left := List.getElem_append_left ha1_left
          have hB : ([0] :: (prePaths cs).map (0 :: ·))[a + 1]'ha1_left = 0 :: (prePaths cs)[a]'ha_len := by simp
          simpa [hcat] using hA.trans hB
        have hget_ts : ∀ (cs ts : PlaneForest) (a : ℕ) (ha : a < PlaneForest.size ts),
            (prePaths (.node cs :: ts))[a + 1 + PlaneForest.size cs]! =
              match (prePaths ts)[a]! with | [] => [] | j :: r => (j + 1) :: r := by
          intro cs ts a ha
          have hcat : prePaths (.node cs :: ts) =
              ([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts := hpre_split cs ts
          have ha_len : a < (prePaths ts).length := by rw [length_prePaths]; exact ha
          have hidx_len : a + 1 + PlaneForest.size cs < (prePaths (.node cs :: ts)).length := by
            rw [length_prePaths]; simp; omega
          have hleft_len : ([0] :: (prePaths cs).map (0 :: ·)).length = PlaneForest.size cs + 1 := by
            simp [length_prePaths]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_len, Option.getD_some,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha_len, Option.getD_some]
          have hA : (([0] :: (prePaths cs).map (0 :: ·)) ++ prePathsForest 1 ts)[a + 1 + PlaneForest.size cs]'(by rw [← hcat]; exact hidx_len) =
              (prePathsForest 1 ts)[a]'(by rw [length_prePathsForest]; exact ha) := by
            have hge : ([0] :: (prePaths cs).map (0 :: ·)).length ≤ a + 1 + PlaneForest.size cs := by omega
            have hstep := List.getElem_append_right (as := [0] :: (prePaths cs).map (0 :: ·)) (bs := prePathsForest 1 ts)
              (i := a + 1 + PlaneForest.size cs) hge (h₂ := by rw [← hcat]; exact hidx_len)
            have hsub : a + 1 + PlaneForest.size cs - ((prePaths cs).length + 1) = a := by
              rw [length_prePaths]; omega
            simpa [hsub] using hstep
          have hshift := prePathsForest_shift 0 1 ts
          simp only [zero_add] at hshift
          have hB : (prePathsForest 1 ts)[a]'(by rw [length_prePathsForest]; exact ha) =
              match (prePaths ts)[a]'ha_len with | [] => [] | j :: r => (j + 1) :: r := by
            simp only [hshift, prePaths, List.getElem_map]
            rfl
          simpa [hcat] using hA.trans hB
        have hcs : cs₁ = cs₂ := by
          apply ih (PlaneForest.size cs₁) (by simp at h₁; omega) cs₁ cs₂ rfl hcs_eq.symm
          intro a b
          have hlt_cs : ∀ (u v : Fin (PlaneForest.size cs₁)), u < v →
              (sigmaF cs₁ u < sigmaF cs₁ v ↔ sigmaF cs₂ ⟨u.val, by omega⟩ < sigmaF cs₂ ⟨v.val, by omega⟩) := by
            intro u v huv
            have huv_cs2 : (⟨u.val, by omega⟩ : Fin (PlaneForest.size cs₂)) < ⟨v.val, by omega⟩ :=
              Fin.mk_lt_mk.mpr huv
            rw [sigmaF_lt_iff cs₁ huv, sigmaF_lt_iff cs₂ huv_cs2]
            have hu1 : u.val + 1 < n := by simp at h₁; omega
            have hv1 : v.val + 1 < n := by simp at h₁; omega
            have huv1 : (⟨u.val + 1, by omega⟩ : Fin (PlaneForest.size (.node cs₁ :: ts₁))) < ⟨v.val + 1, by omega⟩ :=
              Fin.mk_lt_mk.mpr (Nat.add_lt_add_right huv 1)
            have huv2 : (⟨u.val + 1, by omega⟩ : Fin (PlaneForest.size (.node cs₂ :: ts₂))) < ⟨v.val + 1, by omega⟩ :=
              Fin.mk_lt_mk.mpr (Nat.add_lt_add_right huv 1)
            have hcmp' := hcmp ⟨u.val + 1, hu1⟩ ⟨v.val + 1, hv1⟩
            rw [sigmaF_lt_iff (.node cs₁ :: ts₁) huv1, sigmaF_lt_iff (.node cs₂ :: ts₂) huv2] at hcmp'
            dsimp only at hcmp' ⊢
            rw [hget_cs cs₁ ts₁ u.val u.isLt, hget_cs cs₁ ts₁ v.val v.isLt,
                hget_cs cs₂ ts₂ u.val (by omega), hget_cs cs₂ ts₂ v.val (by omega),
                isProperAnc_cons_iff, isProperAnc_cons_iff] at hcmp'
            simpa using hcmp'
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact hlt_cs a b hab
          · simp
          · have hba_iff := hlt_cs b a hba
            have hne1 : sigmaF cs₁ a ≠ sigmaF cs₁ b := fun h => absurd ((sigmaF cs₁).injective h) (ne_of_gt hba)
            have hne2 : sigmaF cs₂ ⟨a.val, by omega⟩ ≠ sigmaF cs₂ ⟨b.val, by omega⟩ :=
              fun h => absurd (congrArg Fin.val ((sigmaF cs₂).injective h)) (ne_of_gt hba)
            constructor
            · intro hlt1
              by_contra hnot
              have hlt2 := lt_of_le_of_ne (not_lt.mp hnot) hne2.symm
              exact absurd (lt_trans hlt1 (hba_iff.mpr hlt2)) (lt_irrefl _)
            · intro hlt2
              by_contra hnot
              have hlt1 := lt_of_le_of_ne (not_lt.mp hnot) hne1.symm
              exact absurd (lt_trans hlt2 (hba_iff.mp hlt1)) (lt_irrefl _)
        have hts_sz : PlaneForest.size ts₁ = PlaneForest.size ts₂ := by simp at h₁ h₂; omega
        have hshift_anc : ∀ (ts : PlaneForest) (p q : List ℕ), validPath ts p = true → validPath ts q = true →
            isProperAnc (match p with | [] => [] | j :: r => (j + 1) :: r)
                        (match q with | [] => [] | j :: r => (j + 1) :: r) = isProperAnc p q := by
          intro ts p q hp hq
          cases p with
          | nil => simp [validPath] at hp
          | cons a as =>
            cases q with
            | nil => simp [validPath] at hq
            | cons b bs =>
              apply Bool.eq_iff_iff.mpr
              rw [isProperAnc_cons_iff, isProperAnc_cons_iff]
              constructor
              · rintro ⟨hab, hr⟩; exact ⟨by omega, hr⟩
              · rintro ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
        have hts : ts₁ = ts₂ := by
          apply ih (PlaneForest.size ts₁) (by simp at h₁; omega) ts₁ ts₂ rfl hts_sz.symm
          intro a b
          have hlt_iff : ∀ (u v : Fin (PlaneForest.size ts₁)), u < v →
              (sigmaF ts₁ u < sigmaF ts₁ v ↔ sigmaF ts₂ ⟨u.val, by omega⟩ < sigmaF ts₂ ⟨v.val, by omega⟩) := by
            intro u v huv
            have huv_ts2 : (⟨u.val, by omega⟩ : Fin (PlaneForest.size ts₂)) < ⟨v.val, by omega⟩ :=
              Fin.mk_lt_mk.mpr huv
            rw [sigmaF_lt_iff ts₁ huv, sigmaF_lt_iff ts₂ huv_ts2]
            have hu1 : u.val + 1 + PlaneForest.size cs₁ < n := by simp at h₁; omega
            have hv1 : v.val + 1 + PlaneForest.size cs₁ < n := by simp at h₁; omega
            have huv1 : (⟨u.val + 1 + PlaneForest.size cs₁, by omega⟩ : Fin (PlaneForest.size (.node cs₁ :: ts₁))) <
                ⟨v.val + 1 + PlaneForest.size cs₁, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
            have huv2 : (⟨u.val + 1 + PlaneForest.size cs₁, by omega⟩ : Fin (PlaneForest.size (.node cs₂ :: ts₂))) <
                ⟨v.val + 1 + PlaneForest.size cs₁, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
            have hcmp' := hcmp ⟨u.val + 1 + PlaneForest.size cs₁, hu1⟩ ⟨v.val + 1 + PlaneForest.size cs₁, hv1⟩
            rw [sigmaF_lt_iff (.node cs₁ :: ts₁) huv1, sigmaF_lt_iff (.node cs₂ :: ts₂) huv2] at hcmp'
            dsimp only at hcmp' ⊢
            rw [hget_ts cs₁ ts₁ u.val u.isLt, hget_ts cs₁ ts₁ v.val v.isLt,
                hcs_eq, hget_ts cs₂ ts₂ u.val (by omega), hget_ts cs₂ ts₂ v.val (by omega)] at hcmp'
            have hvp1 : validPath ts₁ (prePaths ts₁)[u.val]! = true := by
              have hl : u.val < (prePaths ts₁).length := by rw [length_prePaths]; exact u.isLt
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
              exact validPath_of_mem_prePaths ts₁ _ (List.getElem_mem hl)
            have hvq1 : validPath ts₁ (prePaths ts₁)[v.val]! = true := by
              have hl : v.val < (prePaths ts₁).length := by rw [length_prePaths]; exact v.isLt
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
              exact validPath_of_mem_prePaths ts₁ _ (List.getElem_mem hl)
            have hvp2 : validPath ts₂ (prePaths ts₂)[u.val]! = true := by
              have hl : u.val < (prePaths ts₂).length := by rw [length_prePaths]; omega
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
              exact validPath_of_mem_prePaths ts₂ _ (List.getElem_mem hl)
            have hvq2 : validPath ts₂ (prePaths ts₂)[v.val]! = true := by
              have hl : v.val < (prePaths ts₂).length := by rw [length_prePaths]; omega
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
              exact validPath_of_mem_prePaths ts₂ _ (List.getElem_mem hl)
            rw [hshift_anc ts₁ _ _ hvp1 hvq1, hshift_anc ts₂ _ _ hvp2 hvq2] at hcmp'
            exact hcmp'
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact hlt_iff a b hab
          · simp
          · have hba_iff := hlt_iff b a hba
            have hne1 : sigmaF ts₁ a ≠ sigmaF ts₁ b := fun h => absurd ((sigmaF ts₁).injective h) (ne_of_gt hba)
            have hne2 : sigmaF ts₂ ⟨a.val, by omega⟩ ≠ sigmaF ts₂ ⟨b.val, by omega⟩ :=
              fun h => absurd (congrArg Fin.val ((sigmaF ts₂).injective h)) (ne_of_gt hba)
            constructor
            · intro hlt1
              by_contra hnot
              have hlt2 := lt_of_le_of_ne (not_lt.mp hnot) hne2.symm
              exact absurd (lt_trans hlt1 (hba_iff.mpr hlt2)) (lt_irrefl _)
            · intro hlt2
              by_contra hnot
              have hlt1 := lt_of_le_of_ne (not_lt.mp hnot) hne1.symm
              exact absurd (lt_trans hlt2 (hba_iff.mp hlt1)) (lt_irrefl _)
        rw [hcs, hts]

lemma tauF_injective (n : ℕ) (F₁ F₂ : PlaneForest) (h₁ : F₁.size = n) (h₂ : F₂.size = n)
    (hcmp : ∀ i j : Fin n,
      (tauF F₁ ⟨i.val, by omega⟩ < tauF F₁ ⟨j.val, by omega⟩) ↔
      (tauF F₂ ⟨i.val, by omega⟩ < tauF F₂ ⟨j.val, by omega⟩)) :
    F₁ = F₂ := by
  have hm : F₁.mirror = F₂.mirror := by
    apply sigmaF_injective n F₁.mirror F₂.mirror
      (by rw [PlaneForest.size_mirror]; exact h₁)
      (by rw [PlaneForest.size_mirror]; exact h₂)
    intro a b
    let i : Fin n := ⟨n - 1 - a.val, by omega⟩
    let j : Fin n := ⟨n - 1 - b.val, by omega⟩
    have h1 := tauF_eq_rot_sigmaF_mirror F₁ ⟨i.val, by omega⟩
    have h2 := tauF_eq_rot_sigmaF_mirror F₂ ⟨i.val, by omega⟩
    have h3 := tauF_eq_rot_sigmaF_mirror F₁ ⟨j.val, by omega⟩
    have h4 := tauF_eq_rot_sigmaF_mirror F₂ ⟨j.val, by omega⟩
    have ha1 : F₁.size - 1 - i.val = a.val := by simp [i]; omega
    have ha2 : F₂.size - 1 - i.val = a.val := by simp [i]; omega
    have hb1 : F₁.size - 1 - j.val = b.val := by simp [j]; omega
    have hb2 : F₂.size - 1 - j.val = b.val := by simp [j]; omega
    have hlt1 := (sigmaF F₁.mirror ⟨a.val, by rw [PlaneForest.size_mirror]; omega⟩).isLt
    have hlt2 := (sigmaF F₂.mirror ⟨a.val, by rw [PlaneForest.size_mirror]; omega⟩).isLt
    have hlt3 := (sigmaF F₁.mirror ⟨b.val, by rw [PlaneForest.size_mirror]; omega⟩).isLt
    have hlt4 := (sigmaF F₂.mirror ⟨b.val, by rw [PlaneForest.size_mirror]; omega⟩).isLt
    have hs1 := PlaneForest.size_mirror F₁
    have hs2 := PlaneForest.size_mirror F₂
    have heq1 : (⟨F₁.size - 1 - i.val, by rw [PlaneForest.size_mirror]; omega⟩ : Fin F₁.mirror.size) =
        ⟨a.val, by rw [PlaneForest.size_mirror]; omega⟩ := by ext; exact ha1
    have heq2 : (⟨F₂.size - 1 - i.val, by rw [PlaneForest.size_mirror]; omega⟩ : Fin F₂.mirror.size) =
        ⟨a.val, by rw [PlaneForest.size_mirror]; omega⟩ := by ext; exact ha2
    have heq3 : (⟨F₁.size - 1 - j.val, by rw [PlaneForest.size_mirror]; omega⟩ : Fin F₁.mirror.size) =
        ⟨b.val, by rw [PlaneForest.size_mirror]; omega⟩ := by ext; exact hb1
    have heq4 : (⟨F₂.size - 1 - j.val, by rw [PlaneForest.size_mirror]; omega⟩ : Fin F₂.mirror.size) =
        ⟨b.val, by rw [PlaneForest.size_mirror]; omega⟩ := by ext; exact hb2
    rw [heq1] at h1; rw [heq2] at h2; rw [heq3] at h3; rw [heq4] at h4
    have hcm := hcmp j i
    change (tauF F₁ ⟨j.val, by omega⟩).val < (tauF F₁ ⟨i.val, by omega⟩).val ↔
           (tauF F₂ ⟨j.val, by omega⟩).val < (tauF F₂ ⟨i.val, by omega⟩).val at hcm
    rw [h1, h2, h3, h4] at hcm
    change (sigmaF F₁.mirror ⟨a.val, by omega⟩).val < (sigmaF F₁.mirror ⟨b.val, by omega⟩).val ↔
           (sigmaF F₂.mirror ⟨a.val, by omega⟩).val < (sigmaF F₂.mirror ⟨b.val, by omega⟩).val
    omega
  have := congrArg PlaneForest.mirror hm
  rwa [PlaneForest.mirror_mirror, PlaneForest.mirror_mirror] at this

end Av1324C30aLB

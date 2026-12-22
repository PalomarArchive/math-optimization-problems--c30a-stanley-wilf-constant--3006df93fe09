module

public import Av1324C30aLB.IntervalCore

@[expose] public section

namespace Av1324C30aLB


def canonForests : Nat → List PlaneForest
  | 0 => [[]]
  | m + 1 =>
    (List.range (m + 1)).flatMap fun mL =>
      if _ : mL ≤ m then
        (canonForests mL).flatMap fun L =>
          (canonForests (m - mL)).map fun C => L.appendNode C
      else []

lemma canonForests_succ (m : Nat) :
    canonForests (m + 1) =
      (List.range (m + 1)).flatMap fun mL =>
        (canonForests mL).flatMap fun L =>
          (canonForests (m - mL)).map fun C => L.appendNode C := by
  rw [canonForests]
  apply List.flatMap_congr
  intro mL hmL
  rw [List.mem_range] at hmL
  simp only [show mL ≤ m by omega, ↓reduceDIte]

lemma appendNode_inj {L₁ C₁ L₂ C₂ : PlaneForest}
    (h : L₁.appendNode C₁ = L₂.appendNode C₂) : L₁ = L₂ ∧ C₁ = C₂ := by
  unfold PlaneForest.appendNode at h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, PNode.node.injEq] at hrev
  exact ⟨List.reverse_injective hrev.2, hrev.1⟩

lemma size_of_mem_canonForests : ∀ m : Nat, ∀ F ∈ canonForests m, F.size = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      intro F hF
      simp only [canonForests, List.mem_singleton] at hF
      subst hF; rfl
    | succ k =>
      intro F hF
      rw [canonForests_succ] at hF
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hF
      rcases hF with ⟨mL, hmL, L, hL, C, hC, rfl⟩
      rw [PlaneForest.size_appendNode, ih mL (by omega) L hL, ih (k - mL) (by omega) C hC]
      omega

lemma mem_canonForests (F : PlaneForest) : F ∈ canonForests F.size := by
  suffices h : ∀ n : Nat, ∀ F : PlaneForest, F.size = n → F ∈ canonForests n from h F.size F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hsz
    rcases PlaneForest.eq_nil_or_appendNode F with rfl | ⟨L, C, rfl⟩
    · simp only [PlaneForest.size_nil] at hsz; subst hsz; simp [canonForests]
    · rw [PlaneForest.size_appendNode] at hsz
      have hn : n = (L.size + C.size) + 1 := by omega
      subst hn
      rw [canonForests_succ]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨L.size, by omega, L, ih L.size (by omega) L rfl, C, ?_, rfl⟩
      have hsub : L.size + C.size - L.size = C.size := by omega
      rw [hsub]; exact ih C.size (by omega) C rfl

lemma nodup_canonForests : ∀ m : Nat, (canonForests m).Nodup := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [canonForests]
    | succ k =>
      rw [canonForests_succ, List.nodup_flatMap]
      refine ⟨fun mL hmL => ?_, ?_⟩
      · rw [List.mem_range] at hmL
        rw [List.nodup_flatMap]
        refine ⟨fun L _ => ?_, ?_⟩
        · exact (ih (k - mL) (by omega)).map (fun C₁ C₂ h => (appendNode_inj h).2)
        · exact (ih mL (by omega)).imp fun {L₁ L₂} hne F h1 h2 => by
            simp only [List.mem_map] at h1 h2
            rcases h1 with ⟨C₁, _, rfl⟩
            rcases h2 with ⟨C₂, _, heq⟩
            exact hne (appendNode_inj heq).1.symm
      · exact List.nodup_range.imp fun {m₁ m₂} hne F h1 h2 => by
          simp only [List.mem_flatMap, List.mem_map] at h1 h2
          rcases h1 with ⟨L₁, hL₁, C₁, _, rfl⟩
          rcases h2 with ⟨L₂, hL₂, C₂, _, heq⟩
          have hL := (appendNode_inj heq).1
          have hsz1 := size_of_mem_canonForests m₁ L₁ hL₁
          have hsz2 := size_of_mem_canonForests m₂ L₂ hL₂
          rw [hL] at hsz2
          exact hne (by omega)

def smallForestsList (M : Nat) : List PlaneForest :=
  (List.range (M + 1)).flatMap canonForests

def smallForestsFinset (M : Nat) : Finset PlaneForest :=
  (smallForestsList M).toFinset

lemma mem_smallForestsList {M : Nat} {F : PlaneForest} :
    F ∈ smallForestsList M ↔ F.size ≤ M := by
  simp only [smallForestsList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨m, hm, hF⟩
    have := size_of_mem_canonForests m F hF; omega
  · intro hsz
    exact ⟨F.size, by omega, mem_canonForests F⟩

lemma mem_smallForestsFinset {M : Nat} {F : PlaneForest} :
    F ∈ smallForestsFinset M ↔ F.size ≤ M := by
  rw [smallForestsFinset, List.mem_toFinset, mem_smallForestsList]

lemma nodup_smallForestsList (M : Nat) : (smallForestsList M).Nodup := by
  unfold smallForestsList
  rw [List.nodup_flatMap]
  refine ⟨fun m _ => nodup_canonForests m, List.nodup_range.imp fun {m₁ m₂} hne F h1 h2 => ?_⟩
  have s1 := size_of_mem_canonForests m₁ F h1
  have s2 := size_of_mem_canonForests m₂ F h2
  exact hne (by omega)


lemma list_getD_eq_getElem {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

lemma forall₂_iff_get {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} :
    List.Forall₂ R l₁ l₂ ↔
      l₁.length = l₂.length ∧ ∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length), R l₁[i] l₂[i] := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp
  | cons a t ih =>
    cases l₂ with
    | nil => simp
    | cons b u =>
      simp only [List.forall₂_cons, List.length_cons, Nat.succ.injEq, ih]
      constructor
      · rintro ⟨hab, hlen, hget⟩
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hab
        | succ k => exact hget k (by omega) (by omega)
      · rintro ⟨hlen, hget⟩
        exact ⟨hget 0 (by omega) (by omega), hlen, fun k h1 h2 => hget (k + 1) (by omega) (by omega)⟩

lemma forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) :
    List.Forall₂ S (l₁.flatMap f) (l₂.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact forall₂_append (hfg _ _ hab) ih

lemma forall₂_flatMap_mem {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, a ∈ l₁ → R a b → List.Forall₂ S (f a) (g b)) :
    List.Forall₂ S (l₁.flatMap f) (l₂.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact forall₂_append (hfg _ _ List.mem_cons_self hab)
      (ih fun a b ha hR => hfg a b (List.mem_cons_of_mem _ ha) hR)

lemma forall₂_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hfg _ _ hab) ih

lemma forall₂_map_right {α β δ : Type} {R : α → β → Prop} {S : α → δ → Prop}
    {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hg : ∀ a b, R a b → S a (g b)) :
    List.Forall₂ S l₁ (l₂.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hg _ _ hab) ih

lemma forall₂_map_mem {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, a ∈ l₁ → R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (hfg _ _ List.mem_cons_self hab)
      (ih fun a b ha hR => hfg a b (List.mem_cons_of_mem _ ha) hR)

lemma forall₂_refl_of_forall {α : Type} {R : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, R x x) : List.Forall₂ R l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a t ih =>
    exact List.Forall₂.cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma forall₂_flatMap_range {γ δ : Type} {S : γ → δ → Prop} {n : Nat}
    {f : Nat → List γ} {g : Nat → List δ}
    (hfg : ∀ i < n, List.Forall₂ S (f i) (g i)) :
    List.Forall₂ S ((List.range n).flatMap f) ((List.range n).flatMap g) :=
  forall₂_flatMap (forall₂_refl_of_forall (R := fun x y => x = y ∧ x < n)
    fun x hx => ⟨rfl, List.mem_range.mp hx⟩)
    (fun a _ ⟨hab, ha⟩ => by subst hab; exact hfg a ha)

lemma exists_of_forall₂_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · rcases ih ha' with ⟨b, hb, hR⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

lemma taylorCoeff_ne_top_of_evalS_lt {a : ℕ → ENNReal} {r v : ℝ}
    (hr : 0 ≤ r) (hrv : r < v) (hfin : evalS a v ≠ ⊤) (k : ℕ) :
    taylorCoeff a r k ≠ ⊤ := by
  have hδ : 0 < v - r := by linarith
  have heq := evalS_add_eq_tsum_taylorCoeff a (r := r) hr (le_of_lt hδ)
  rw [show r + (v - r) = v by ring] at heq
  intro htop
  have hle := le_tsum (fun m => taylorCoeff a r m * ENNReal.ofReal (v - r) ^ m) k
  rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)))] at hle
  exact hfin (top_unique (le_trans hle (le_of_eq heq.symm)))

def serMulTermNN (sa sb : List Iv) (d : Nat) : Iv :=
  (List.range (d + 1)).foldl (fun acc i =>
    let ai := sa.getD i ivZero
    let bj := sb.getD (d - i) ivZero
    if ai.2 == 0 || bj.2 == 0 then acc
    else ivAdd acc (ivMulNonneg ai bj)) ivZero

def mulSerNN (sa sb : List Iv) (deg : Nat) : List Iv :=
  (List.range (deg + 1)).map (serMulTermNN sa sb)

lemma serMulTermNN_sound {a b : ℕ → ℝ} {sa sb : List Iv} {d : Nat}
    (ha : ∀ i ≤ d, ivMem (a i) (sa.getD i ivZero) ∧ 0 ≤ (sa.getD i ivZero).1)
    (hb : ∀ j ≤ d, ivMem (b j) (sb.getD j ivZero) ∧ 0 ≤ (sb.getD j ivZero).1) :
    ivMem (∑ i ∈ Finset.range (d + 1), a i * b (d - i)) (serMulTermNN sa sb d) ∧
    0 ≤ (serMulTermNN sa sb d).1 := by
  unfold serMulTermNN
  suffices h : ∀ n ≤ d + 1,
      ivMem (∑ i ∈ Finset.range n, a i * b (d - i))
        ((List.range n).foldl (fun acc i =>
          let ai := sa.getD i ivZero
          let bj := sb.getD (d - i) ivZero
          if ai.2 == 0 || bj.2 == 0 then acc
          else ivAdd acc (ivMulNonneg ai bj)) ivZero) ∧
      0 ≤ ((List.range n).foldl (fun acc i =>
          let ai := sa.getD i ivZero
          let bj := sb.getD (d - i) ivZero
          if ai.2 == 0 || bj.2 == 0 then acc
          else ivAdd acc (ivMulNonneg ai bj)) ivZero).1 from h (d + 1) (le_refl _)
  intro n
  induction n with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, List.range_zero, List.foldl_nil]; exact ⟨ivMem_zero, le_refl 0⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    dsimp only
    have hak := ha k (by omega)
    have hbk := hb (d - k) (by omega)
    by_cases hcond : ((sa.getD k ivZero).2 == 0 || (sb.getD (d - k) ivZero).2 == 0) = true
    · simp only [hcond, ↓reduceIte]
      have hzero : a k * b (d - k) = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond
        rcases hcond with ha2 | hb2
        · have ha_nn : 0 ≤ a k := le_trans (div_nonneg (by exact_mod_cast hak.2) (le_of_lt S_REAL_pos)) hak.1.1
          have ha_le : a k ≤ 0 := by have := hak.1.2; rw [ha2] at this; simpa using this
          rw [le_antisymm ha_le ha_nn, zero_mul]
        · have hb_nn : 0 ≤ b (d - k) := le_trans (div_nonneg (by exact_mod_cast hbk.2) (le_of_lt S_REAL_pos)) hbk.1.1
          have hb_le : b (d - k) ≤ 0 := by have := hbk.1.2; rw [hb2] at this; simpa using this
          rw [le_antisymm hb_le hb_nn, mul_zero]
      rw [hzero, add_zero]; exact hprev
    · simp only [hcond]
      exact ⟨ivMem_add hprev.1 (ivMem_mulNonneg hak.1 hbk.1 hak.2 hbk.2),
        ivAdd_lo_nonneg hprev.2 (ivMulNonneg_lo_nonneg hak.2 hbk.2)⟩

def serMulTerm (sa sb : List Iv) (d : Nat) : Iv :=
  (List.range (d + 1)).foldl (fun acc i =>
    let ai := sa.getD i ivZero
    let bj := sb.getD (d - i) ivZero
    if ai == ivZero || bj == ivZero then acc
    else ivAdd acc (ivMul ai bj)) ivZero

def mulSer (sa sb : List Iv) (deg : Nat) : List Iv :=
  (List.range (deg + 1)).map (serMulTerm sa sb)

lemma serMulTerm_sound {a b : ℕ → ℝ} {sa sb : List Iv} {d : Nat}
    (ha : ∀ i ≤ d, ivMem (a i) (sa.getD i ivZero))
    (hb : ∀ j ≤ d, ivMem (b j) (sb.getD j ivZero)) :
    ivMem (∑ i ∈ Finset.range (d + 1), a i * b (d - i)) (serMulTerm sa sb d) := by
  unfold serMulTerm
  suffices h : ∀ n ≤ d + 1,
      ivMem (∑ i ∈ Finset.range n, a i * b (d - i))
        ((List.range n).foldl (fun acc i =>
          let ai := sa.getD i ivZero
          let bj := sb.getD (d - i) ivZero
          if ai == ivZero || bj == ivZero then acc
          else ivAdd acc (ivMul ai bj)) ivZero) from h (d + 1) (le_refl _)
  intro n
  induction n with
  | zero => intro _; simp [ivMem_zero]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    dsimp only
    have hak := ha k (by omega)
    have hbk := hb (d - k) (by omega)
    by_cases hcond : ((sa.getD k ivZero == ivZero) || (sb.getD (d - k) ivZero == ivZero)) = true
    · simp only [hcond, ↓reduceIte]
      have hzero : a k * b (d - k) = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond
        rcases hcond with h1 | h2
        · rw [h1] at hak; unfold ivMem ivZero at hak; simp only [Int.cast_zero, zero_div] at hak
          rw [le_antisymm hak.2 hak.1, zero_mul]
        · rw [h2] at hbk; unfold ivMem ivZero at hbk; simp only [Int.cast_zero, zero_div] at hbk
          rw [le_antisymm hbk.2 hbk.1, mul_zero]
      rw [hzero, add_zero]; exact hprev
    · simp only [hcond]
      exact ivMem_add hprev (ivMem_mul hak hbk)


structure WLParams where
  Bv : Iv
  Bs : List Iv
  c : Iv
  cs : List Iv
  rm1 : Iv
  rm1r : Iv
  Bser : List Iv

structure WLNode where
  fv : Iv
  fpts : List Iv
  ser : List Iv
  deriving DecidableEq

def applyRWL (P : WLParams) (nd : WLNode) (deg : Nat) : WLNode :=
  let f0 := nd.ser.getD 0 ivZero
  let gv := ivMulNonneg P.Bv (ivAdd nd.fv (ivMulNonneg P.c (ivSubNonneg nd.fv f0)))
  let inner := (List.range (deg + 1)).map fun d =>
    let v0 := nd.ser.getD d ivZero
    let v1 := ivAdd v0 (ivMulNonneg P.rm1r (nd.ser.getD (d + 1) ivZero))
    if 1 ≤ d then ivAdd v1 (ivMulNonneg P.rm1 v0) else v1
  let gser := mulSerNN P.Bser inner deg
  let gpts := gser.getD 0 ivZero :: (List.range 7).map fun k0 =>
    let k := k0 + 1
    let fk := nd.fpts.getD k ivZero
    ivMulNonneg (P.Bs.getD k ivZero) (ivAdd fk (ivMulNonneg (P.cs.getD k ivZero) (ivSubNonneg fk f0)))
  ⟨gv, gpts, gser⟩

def mulWLNode (n1 n2 : WLNode) (deg : Nat) : WLNode :=
  ⟨ivMulNonneg n1.fv n2.fv,
   (List.range 8).map fun k => ivMulNonneg (n1.fpts.getD k ivZero) (n2.fpts.getD k ivZero),
   mulSerNN n1.ser n2.ser deg⟩

def WLParamsOk (q v : ℝ) (pts : Fin 8 → ℝ) (P : WLParams) : Prop :=
  let r := (1 - q)⁻¹
  let Bv := (1 - q * v)⁻¹
  let Br := (1 - q * r)⁻¹
  let c := (r - 1) * v / (v - r)
  ivMem Bv P.Bv ∧ 0 ≤ P.Bv.1 ∧
  ivMem c P.c ∧ 0 ≤ P.c.1 ∧
  ivMem (r - 1) P.rm1 ∧ 0 ≤ P.rm1.1 ∧
  ivMem ((r - 1) * r) P.rm1r ∧ 0 ≤ P.rm1r.1 ∧
  (∀ k : Fin 8, k.val ≠ 0 →
    ivMem ((1 - q * pts k)⁻¹) (P.Bs.getD k.val ivZero) ∧ 0 ≤ (P.Bs.getD k.val ivZero).1 ∧
    ivMem ((r - 1) * pts k / (pts k - r)) (P.cs.getD k.val ivZero) ∧ 0 ≤ (P.cs.getD k.val ivZero).1) ∧
  (∀ d ≤ 7, ivMem (Br * (q * Br) ^ d) (P.Bser.getD d ivZero) ∧ 0 ≤ (P.Bser.getD d ivZero).1)

def WLNodeOk (q v : ℝ) (pts : Fin 8 → ℝ) (deg : Nat) (a : ℕ → ENNReal) (nd : WLNode) : Prop :=
  evalS a v ≠ ⊤ ∧
  ivMem (evalS a v).toReal nd.fv ∧ 0 ≤ nd.fv.1 ∧
  (∀ k : Fin 8, ivMem (evalS a (pts k)).toReal (nd.fpts.getD k.val ivZero) ∧ 0 ≤ (nd.fpts.getD k.val ivZero).1) ∧
  (∀ d ≤ deg, ivMem (taylorCoeff a (1 - q)⁻¹ d).toReal (nd.ser.getD d ivZero) ∧ 0 ≤ (nd.ser.getD d ivZero).1)

lemma applyRWL_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : WLParams} {deg : Nat}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hP : WLParamsOk q v pts P) (hdeg : deg ≤ 7)
    {a : ℕ → ENNReal} {nd : WLNode} (hnd : WLNodeOk q v pts (deg + 1) a nd) :
    WLNodeOk q v pts deg (R_coeff q a) (applyRWL P nd deg) := by
  set r := (1 - q)⁻¹
  have h1mq : 0 < 1 - q := by linarith
  have hr1 : 1 < r := (one_lt_inv₀ h1mq).mpr (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hv0 : 0 < v := by linarith
  have hqr : q * r < 1 := by nlinarith
  have hR_v := evalS_R_coeff_toReal_of_gt_r hq0 hq1 hrv hqv hnd.1
  have hf0_eq : (taylorCoeff a r 0).toReal = (evalS a r).toReal := by rw [taylorCoeff_zero a hr0]
  have hf0_mem : ivMem (evalS a r).toReal (nd.ser.getD 0 ivZero) := by
    rw [← hf0_eq]; exact (hnd.2.2.2.2 0 (by omega)).1
  have hsub_v_nn : 0 ≤ (evalS a v).toReal - (evalS a r).toReal := by
    have hle := ENNReal.toReal_mono hnd.1 (evalS_mono hr0 (le_of_lt hrv))
    linarith
  have hgv_mem : ivMem (evalS (R_coeff q a) v).toReal (applyRWL P nd deg).fv := by
    rw [hR_v.2]
    unfold applyRWL; dsimp only
    exact ivMem_mulNonneg hP.1 (ivMem_add hnd.2.1
      (ivMem_mulNonneg hP.2.2.1 (ivMem_subNonneg hnd.2.1 hf0_mem hsub_v_nn) hP.2.2.2.1 (by unfold ivSubNonneg; exact le_max_left _ _)))
      hP.2.1 (ivAdd_lo_nonneg hnd.2.2.1 (ivMulNonneg_lo_nonneg hP.2.2.2.1 (by unfold ivSubNonneg; exact le_max_left _ _)))
  have hgv_nn : 0 ≤ (applyRWL P nd deg).fv.1 := by
    unfold applyRWL; dsimp only
    exact ivMulNonneg_lo_nonneg hP.2.1 (ivAdd_lo_nonneg hnd.2.2.1
      (ivMulNonneg_lo_nonneg hP.2.2.2.1 (by unfold ivSubNonneg; exact le_max_left _ _)))
  have htc_ne : ∀ k : ℕ, taylorCoeff a r k ≠ ⊤ := taylorCoeff_ne_top_of_evalS_lt hr0 hrv hnd.1
  have hinner_ne : ∀ m : ℕ, innerTaylor r a m ≠ ⊤ := fun m => by
    unfold innerTaylor
    have h1 : ENNReal.ofReal ((r - 1) * r) * taylorCoeff a r (m + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne (m + 1))
    have h2 : (if 1 ≤ m then ENNReal.ofReal (r - 1) * taylorCoeff a r m else 0) ≠ ⊤ := by
      split_ifs
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne m)
      · exact ENNReal.zero_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨htc_ne m, h1⟩, h2⟩
  let innerList : List Iv := (List.range (deg + 1)).map fun d =>
    let v0 := nd.ser.getD d ivZero
    let v1 := ivAdd v0 (ivMulNonneg P.rm1r (nd.ser.getD (d + 1) ivZero))
    if 1 ≤ d then ivAdd v1 (ivMulNonneg P.rm1 v0) else v1
  have hinner_ok : ∀ m ≤ deg, ivMem (innerTaylor r a m).toReal (innerList.getD m ivZero) ∧
      0 ≤ (innerList.getD m ivZero).1 := by
    intro m hm
    have hlen : m < innerList.length := by simp [innerList]; omega
    rw [list_getD_eq_getElem _ _ hlen]
    simp only [innerList, List.getElem_map, List.getElem_range]
    have h0 := hnd.2.2.2.2 m (by omega)
    have h1 := hnd.2.2.2.2 (m + 1) (by omega)
    have hto : (innerTaylor r a m).toReal = (taylorCoeff a r m).toReal +
        ((r - 1) * r) * (taylorCoeff a r (m + 1)).toReal +
        (if 1 ≤ m then (r - 1) * (taylorCoeff a r m).toReal else 0) := by
      unfold innerTaylor
      have hne1 : ENNReal.ofReal ((r - 1) * r) * taylorCoeff a r (m + 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne (m + 1))
      have hne2 : (if 1 ≤ m then ENNReal.ofReal (r - 1) * taylorCoeff a r m else 0) ≠ ⊤ := by
        split_ifs
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne m)
        · exact ENNReal.zero_ne_top
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htc_ne m, hne1⟩) hne2,
          ENNReal.toReal_add (htc_ne m) hne1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith)]
      congr 1; split_ifs
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      · simp
    rw [hto]
    have hv1 := ivMem_add h0.1 (ivMem_mulNonneg hP.2.2.2.2.2.2.1 h1.1 hP.2.2.2.2.2.2.2.1 h1.2)
    have hv1_nn := ivAdd_lo_nonneg h0.2 (ivMulNonneg_lo_nonneg hP.2.2.2.2.2.2.2.1 h1.2)
    split_ifs
    · exact ⟨ivMem_add hv1 (ivMem_mulNonneg hP.2.2.2.2.1 h0.1 hP.2.2.2.2.2.1 h0.2),
        ivAdd_lo_nonneg hv1_nn (ivMulNonneg_lo_nonneg hP.2.2.2.2.2.1 h0.2)⟩
    · rw [add_zero]; exact ⟨hv1, hv1_nn⟩
  have hgser_ok : ∀ d ≤ deg, ivMem (taylorCoeff (R_coeff q a) r d).toReal ((applyRWL P nd deg).ser.getD d ivZero) ∧
      0 ≤ ((applyRWL P nd deg).ser.getD d ivZero).1 := by
    intro d hd
    have hlen : d < (applyRWL P nd deg).ser.length := by simp [applyRWL, mulSerNN]; omega
    rw [list_getD_eq_getElem _ _ hlen]
    simp only [applyRWL, mulSerNN, List.getElem_map, List.getElem_range]
    have htr := taylorCoeff_R_coeff hq0 hq1 a d
    dsimp only at htr
    have hto : (taylorCoeff (R_coeff q a) r d).toReal =
        ∑ p ∈ Finset.range (d + 1), ((1 - q * r)⁻¹ * (q * (1 - q * r)⁻¹) ^ p) * (innerTaylor r a (d - p)).toReal := by
      rw [htr, ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hinner_ne (d - p)))]
      apply Finset.sum_congr rfl; intro p _
      have hBr : 0 < (1 - q * r)⁻¹ := inv_pos.mpr (by linarith)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [hto]
    exact serMulTermNN_sound (fun i hi => hP.2.2.2.2.2.2.2.2.2 i (by omega)) (fun j hj => hinner_ok j (by omega))
  refine ⟨hR_v.1, hgv_mem, hgv_nn, fun k => ?_, hgser_ok⟩
  by_cases hk0 : k.val = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq, hpts0]
    have h0 := hgser_ok 0 (Nat.zero_le _)
    rw [taylorCoeff_zero _ hr0] at h0
    simpa [applyRWL] using h0
  · have hkpos : 1 ≤ k.val := by omega
    have hlt7 : k.val - 1 < 7 := by omega
    have hget : (applyRWL P nd deg).fpts.getD k.val ivZero =
        ivMulNonneg (P.Bs.getD k.val ivZero)
          (ivAdd (nd.fpts.getD k.val ivZero)
            (ivMulNonneg (P.cs.getD k.val ivZero) (ivSubNonneg (nd.fpts.getD k.val ivZero) (nd.ser.getD 0 ivZero)))) := by
      unfold applyRWL; dsimp only
      have hk_s : k.val = (k.val - 1) + 1 := by omega
      conv_lhs => rw [hk_s]
      rw [List.getD_cons_succ, list_getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [← hk_s]
    rw [hget]
    have hkrng := hpts_rng k hk0
    have hqk : q * pts k < 1 := by nlinarith
    have hfk_ne : evalS a (pts k) ≠ ⊤ := ne_top_of_le_ne_top hnd.1 (evalS_mono (by linarith) (le_of_lt hkrng.2))
    have hRk := (evalS_R_coeff_toReal_of_gt_r hq0 hq1 hkrng.1 hqk hfk_ne).2
    have hsub_nn : 0 ≤ (evalS a (pts k)).toReal - (evalS a r).toReal := by
      have := ENNReal.toReal_mono hfk_ne (evalS_mono hr0 (le_of_lt hkrng.1)); linarith
    have hPk := hP.2.2.2.2.2.2.2.2.1 k hk0
    have hndk := hnd.2.2.2.1 k
    rw [hRk]
    exact ⟨ivMem_mulNonneg hPk.1 (ivMem_add hndk.1
        (ivMem_mulNonneg hPk.2.2.1 (ivMem_subNonneg hndk.1 hf0_mem hsub_nn) hPk.2.2.2 (by unfold ivSubNonneg; exact le_max_left _ _)))
        hPk.2.1 (ivAdd_lo_nonneg hndk.2 (ivMulNonneg_lo_nonneg hPk.2.2.2 (by unfold ivSubNonneg; exact le_max_left _ _))),
      ivMulNonneg_lo_nonneg hPk.2.1 (ivAdd_lo_nonneg hndk.2 (ivMulNonneg_lo_nonneg hPk.2.2.2 (by unfold ivSubNonneg; exact le_max_left _ _)))⟩

lemma mulWLNode_sound {q v : ℝ} {pts : Fin 8 → ℝ} {deg : Nat}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hrv : (1 - q)⁻¹ < v)
    (_hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (_hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    {a b : ℕ → ENNReal} {n1 n2 : WLNode}
    (h1 : WLNodeOk q v pts deg a n1) (h2 : WLNodeOk q v pts deg b n2) :
    WLNodeOk q v pts deg (convENN a b) (mulWLNode n1 n2 deg) := by
  set r := (1 - q)⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
  have hfin : evalS (convENN a b) v ≠ ⊤ := by rw [evalS_convENN]; exact ENNReal.mul_ne_top h1.1 h2.1
  have htc1 := taylorCoeff_ne_top_of_evalS_lt hr0 hrv h1.1
  have htc2 := taylorCoeff_ne_top_of_evalS_lt hr0 hrv h2.1
  refine ⟨hfin, ?_, ivMulNonneg_lo_nonneg h1.2.2.1 h2.2.2.1, fun k => ?_, fun d hd => ?_⟩
  · rw [evalS_convENN, ENNReal.toReal_mul]; exact ivMem_mulNonneg h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
  · have hget : (mulWLNode n1 n2 deg).fpts.getD k.val ivZero =
        ivMulNonneg (n1.fpts.getD k.val ivZero) (n2.fpts.getD k.val ivZero) := by
      unfold mulWLNode; dsimp only
      rw [list_getD_eq_getElem _ _ (by simp)]
      simp only [List.getElem_map, List.getElem_range]
    rw [hget, evalS_convENN, ENNReal.toReal_mul]
    have hk1 := h1.2.2.2.1 k; have hk2 := h2.2.2.2.1 k
    exact ⟨ivMem_mulNonneg hk1.1 hk2.1 hk1.2 hk2.2, ivMulNonneg_lo_nonneg hk1.2 hk2.2⟩
  · have hget : (mulWLNode n1 n2 deg).ser.getD d ivZero = serMulTermNN n1.ser n2.ser d := by
      unfold mulWLNode mulSerNN; dsimp only
      rw [list_getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
    rw [hget, taylorCoeff_convENN a b hr0 d,
        ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top (htc1 p) (htc2 (d - p)))]
    have hpt : ∀ p ∈ Finset.range (d + 1), (taylorCoeff a r p * taylorCoeff b r (d - p)).toReal =
        (taylorCoeff a r p).toReal * (taylorCoeff b r (d - p)).toReal := fun p _ => ENNReal.toReal_mul
    rw [Finset.sum_congr rfl hpt]
    exact serMulTermNN_sound (fun i hi => h1.2.2.2.2 i (by omega)) (fun j hj => h2.2.2.2.2 j (by omega))

def wlNilNode : WLNode := ⟨ivOne, List.replicate 8 ivOne, ivOne :: List.replicate 7 ivZero⟩

lemma wlNilNode_sound {q v : ℝ} {pts : Fin 8 → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    WLNodeOk q v pts 7 (wCoeff q []) wlNilNode := by
  have hr0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hw0 : wCoeff q [] 0 = 1 := by
    have h1 := W_enn_nil q 0; unfold W_enn evalS at h1
    rw [tsum_eq_single 0 (fun k hk => by rw [ENNReal.ofReal_zero, zero_pow hk, mul_zero])] at h1
    simpa using h1
  have hwk : ∀ k : ℕ, k ≠ 0 → wCoeff q [] k = 0 := by
    intro k hk
    have h1 : wCoeff q [] 0 + wCoeff q [] k ≤ evalS (wCoeff q []) 1 := by
      have hsub : ({0, k} : Finset ℕ).sum (fun m => wCoeff q [] m * ENNReal.ofReal 1 ^ m) ≤
          evalS (wCoeff q []) 1 := sum_le_tsum ({0, k} : Finset ℕ)
      rw [Finset.sum_pair hk.symm] at hsub; simpa using hsub
    rw [hw0, show evalS (wCoeff q []) 1 = 1 from W_enn_nil q 1] at h1
    by_contra hne; exact not_lt_of_ge h1 (ENNReal.lt_add_right ENNReal.one_ne_top hne)
  have hev : ∀ x : ℝ, evalS (wCoeff q []) x = 1 := fun x => W_enn_nil q x
  refine ⟨by rw [hev]; exact ENNReal.one_ne_top,
    by rw [hev, ENNReal.toReal_one]; exact ivMem_one, le_of_lt S_INT_pos,
    fun k => ?_, fun d hd => ?_⟩
  · rw [hev, ENNReal.toReal_one]; unfold wlNilNode; dsimp only
    rw [list_getD_eq_getElem _ _ (by simp), List.getElem_replicate]
    exact ⟨ivMem_one, le_of_lt S_INT_pos⟩
  · cases d with
    | zero =>
      rw [taylorCoeff_zero _ hr0, hev, ENNReal.toReal_one]
      exact ⟨ivMem_one, le_of_lt S_INT_pos⟩
    | succ d' =>
      have htc0 : taylorCoeff (wCoeff q []) (1 - q)⁻¹ (d' + 1) = 0 := by
        unfold taylorCoeff
        rw [tsum_eq_single 0 (fun k hk => by rw [hwk k hk, zero_mul]),
            Nat.choose_eq_zero_of_lt (Nat.succ_pos d')]; simp
      rw [htc0, ENNReal.toReal_zero]
      unfold wlNilNode; dsimp only
      rw [List.getD_cons_succ, list_getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      exact ⟨ivMem_zero, le_refl 0⟩

def checkWLTableStep (wlTable rlTable : List (List WLNode)) (m : Nat) : Bool :=
  (wlTable.getD m []) ==
    (List.range m).flatMap fun mL =>
      (rlTable.getD mL []).flatMap fun ndL =>
        (wlTable.getD (m - 1 - mL) []).map fun ndC => mulWLNode ndL ndC (7 - m)

def checkRLTableStep (P : WLParams) (wlTable rlTable : List (List WLNode)) (m : Nat) : Bool :=
  (rlTable.getD m []) == (wlTable.getD m []).map (fun nd => applyRWL P nd (6 - m))

def checkNodesYBound (DEN_Y : Int) (nodes : List WLNode) (Yrow : List Int) : Bool :=
  nodes.all fun nd =>
    0 < nd.fv.1 &&
    (List.range 8).all fun k => (nd.fpts.getD k ivZero).2 * DEN_Y ≤ (Yrow.getD k 0) * nd.fv.1

def checkY0TableSmall (wlTable : List (List WLNode)) (y0Table : List (List Int)) (m : Nat) : Bool :=
  (y0Table.getD m []) ==
    (wlTable.getD m []).map fun nd => cdiv ((nd.fpts.getD 0 ivZero).2 * S_INT) nd.fv.1

def checkWLSize7 (DEN_Y : Int) (wlTable rlTable : List (List WLNode))
    (Y7 : List Int) (y0_7 : List Int) : Bool :=
  let nodes7 := (List.range 7).flatMap fun mL =>
    (rlTable.getD mL []).flatMap fun ndL =>
      (wlTable.getD (6 - mL) []).map fun ndC =>
        (ivMulNonneg ndL.fv ndC.fv,
         (List.range 8).map fun k => ivMulNonneg (ndL.fpts.getD k ivZero) (ndC.fpts.getD k ivZero))
  nodes7.all (fun p =>
    0 < p.1.1 &&
    (List.range 8).all fun k => (p.2.getD k ivZero).2 * DEN_Y ≤ (Y7.getD k 0) * p.1.1) &&
  (y0_7 == nodes7.map fun p => cdiv ((p.2.getD 0 ivZero).2 * S_INT) p.1.1)

lemma ypt_le_of_iv_check {x y : ℝ} {ix iy : Iv} {DEN_Y Yk : Int}
    (hD : 0 < DEN_Y) (hx : ivMem x ix) (hx_nn : 0 ≤ x) (hy : ivMem y iy) (hpos : 0 < iy.1)
    (hchk : ix.2 * DEN_Y ≤ Yk * iy.1) :
    x / y ≤ (Yk : ℝ) / (DEN_Y : ℝ) := by
  have hS := S_REAL_pos
  have hDR : (0 : ℝ) < (DEN_Y : ℝ) := by exact_mod_cast hD
  have hiy1 : (0 : ℝ) < (iy.1 : ℝ) := by exact_mod_cast hpos
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hiy1 hS) hy.1
  have hle_R : (ix.2 : ℝ) * (DEN_Y : ℝ) ≤ (Yk : ℝ) * (iy.1 : ℝ) := by exact_mod_cast hchk
  rw [div_le_div_iff₀ hy_pos hDR]
  have h1 : x * (DEN_Y : ℝ) ≤ ((ix.2 : ℝ) / S_REAL) * (DEN_Y : ℝ) :=
    mul_le_mul_of_nonneg_right hx.2 (le_of_lt hDR)
  have h2 : ((ix.2 : ℝ) / S_REAL) * (DEN_Y : ℝ) ≤ (Yk : ℝ) * ((iy.1 : ℝ) / S_REAL) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hle_R (le_of_lt hS)
  have hix2_nn : (0 : ℝ) ≤ (ix.2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right (le_trans hx_nn hx.2) (le_of_lt hS)
    rwa [zero_mul, div_mul_cancel₀ _ (ne_of_gt hS)] at this
  have hYk_nn : (0 : ℝ) ≤ (Yk : ℝ) := by nlinarith only [hle_R, hix2_nn, hDR, hiy1]
  have h3 : (Yk : ℝ) * ((iy.1 : ℝ) / S_REAL) ≤ (Yk : ℝ) * y := mul_le_mul_of_nonneg_left hy.1 hYk_nn
  linarith only [h1, h2, h3]

lemma ypt_le_cdiv_S {x y : ℝ} {ix iy : Iv}
    (hx : ivMem x ix) (hy : ivMem y iy) (hpos : 0 < iy.1) (hx_nn : 0 ≤ x) :
    x / y ≤ ((cdiv (ix.2 * S_INT) iy.1 : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hiy1 : (0 : ℝ) < (iy.1 : ℝ) := by exact_mod_cast hpos
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hiy1 hS) hy.1
  have hc := div_le_cdiv (a := ix.2 * S_INT) hpos
  calc x / y ≤ ((ix.2 : ℝ) / S_REAL) / ((iy.1 : ℝ) / S_REAL) :=
        div_le_div₀ (le_trans hx_nn hx.2) hx.2 (div_pos hiy1 hS) hy.1
    _ = ((ix.2 * S_INT : Int) : ℝ) / (iy.1 : ℝ) / S_REAL := by push_cast; unfold S_REAL; field_simp [ne_of_gt hS, ne_of_gt hiy1]
    _ ≤ ((cdiv (ix.2 * S_INT) iy.1 : Int) : ℝ) / S_REAL := div_le_div_of_nonneg_right hc (le_of_lt hS)

theorem smallWL_tables_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : WLParams} {DEN_Y : Int}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hD : 0 < DEN_Y) (hP : WLParamsOk q v pts P)
    (wlTable rlTable : List (List WLNode)) (Ysmall YRsmall y0Table : List (List Int))
    (hwl0 : wlTable.getD 0 [] = [wlNilNode])
    (hrl : ∀ m ≤ 6, checkRLTableStep P wlTable rlTable m = true)
    (hwl : ∀ m, 1 ≤ m → m ≤ 6 → checkWLTableStep wlTable rlTable m = true)
    (hY : ∀ m ≤ 6, checkNodesYBound DEN_Y (wlTable.getD m []) (Ysmall.getD m []) = true)
    (hYR : ∀ m ≤ 6, checkNodesYBound DEN_Y (rlTable.getD m []) (YRsmall.getD m []) = true)
    (hy0 : ∀ m ≤ 6, checkY0TableSmall wlTable y0Table m = true)
    (hm7 : checkWLSize7 DEN_Y wlTable rlTable (Ysmall.getD 7 []) (y0Table.getD 7 []) = true) :
    (∀ F : PlaneForest, F.size ≤ 7 → ∀ k : Fin 8,
      Y_pt (wCoeff q F) (pts k) v ≤ ((Ysmall.getD F.size []).getD k.val 0 : ℝ) / (DEN_Y : ℝ)) ∧
    (∀ F : PlaneForest, F.size ≤ 6 → ∀ k : Fin 8,
      Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRsmall.getD F.size []).getD k.val 0 : ℝ) / (DEN_Y : ℝ)) ∧
    (∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) => Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ (y0 : ℝ) / S_REAL)
      (canonForests m) (y0Table.getD m [])) := by
  have hmain : ∀ m ≤ 6,
      List.Forall₂ (WLNodeOk q v pts (7 - m) ∘ wCoeff q) (canonForests m) (wlTable.getD m []) ∧
      List.Forall₂ (WLNodeOk q v pts (6 - m) ∘ fun F => R_coeff q (wCoeff q F)) (canonForests m) (rlTable.getD m []) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hwl_m : List.Forall₂ (WLNodeOk q v pts (7 - m) ∘ wCoeff q) (canonForests m) (wlTable.getD m []) := by
        cases m with
        | zero =>
          rw [hwl0, canonForests]
          exact List.Forall₂.cons (R := WLNodeOk q v pts 7 ∘ wCoeff q) (wlNilNode_sound hq0 hq1) List.Forall₂.nil
        | succ m' =>
          have hstep : wlTable.getD (m' + 1) [] = (List.range (m' + 1)).flatMap fun mL =>
              (rlTable.getD mL []).flatMap fun ndL =>
                (wlTable.getD (m' - mL) []).map fun ndC => mulWLNode ndL ndC (6 - m') := by
            have h := hwl (m' + 1) (by omega) hm
            unfold checkWLTableStep at h
            simpa only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega] using beq_iff_eq.mp h
          rw [hstep, canonForests_succ]
          refine forall₂_flatMap_range fun mL hmL => ?_
          have hL := (ih mL (by omega) (by omega)).2
          have hC := (ih (m' - mL) (by omega) (by omega)).1
          refine forall₂_flatMap hL fun L ndL hRL => ?_
          refine forall₂_map hC fun C ndC hWC => ?_
          have hRL' : WLNodeOk q v pts (7 - (m' + 1)) (R_coeff q (wCoeff q L)) ndL :=
            ⟨hRL.1, hRL.2.1, hRL.2.2.1, hRL.2.2.2.1, fun d hd => hRL.2.2.2.2 d (by omega)⟩
          have hWC' : WLNodeOk q v pts (7 - (m' + 1)) (wCoeff q C) ndC :=
            ⟨hWC.1, hWC.2.1, hWC.2.2.1, hWC.2.2.2.1, fun d hd => hWC.2.2.2.2 d (by omega)⟩
          have hmul := mulWLNode_sound hq0 hq1 hrv hpts0 hpts_rng hRL' hWC'
          have heq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
            funext fun l => wCoeff_appendNode hq0 hq1 L C l
          simpa [Function.comp_def, heq] using hmul
      refine ⟨hwl_m, ?_⟩
      have hrl_m : rlTable.getD m [] = (wlTable.getD m []).map (fun nd => applyRWL P nd (6 - m)) := by
        have h := hrl m hm
        unfold checkRLTableStep at h
        exact beq_iff_eq.mp h
      rw [hrl_m]
      refine forall₂_map_right hwl_m fun F nd hnd => ?_
      have hnd' : WLNodeOk q v pts ((6 - m) + 1) (wCoeff q F) nd := by
        rwa [show (6 - m) + 1 = 7 - m by omega]
      exact applyRWL_sound hq0 hq1 hqv hrv hpts0 hpts_rng hP (by omega) hnd'
  let nodes7 := (List.range 7).flatMap fun mL =>
    (rlTable.getD mL []).flatMap fun ndL =>
      (wlTable.getD (6 - mL) []).map fun ndC =>
        (ivMulNonneg ndL.fv ndC.fv,
         (List.range 8).map fun k => ivMulNonneg (ndL.fpts.getD k ivZero) (ndC.fpts.getD k ivZero))
  have hm7_ok : List.Forall₂ (fun F p =>
      ivMem (evalS (wCoeff q F) v).toReal p.1 ∧
      ∀ k : Fin 8, ivMem (evalS (wCoeff q F) (pts k)).toReal (p.2.getD k.val ivZero))
      (canonForests 7) nodes7 := by
    dsimp only [nodes7]; rw [canonForests_succ 6]
    refine forall₂_flatMap_range fun mL hmL => ?_
    refine forall₂_flatMap (hmain mL (by omega)).2 fun L ndL hRL => ?_
    refine forall₂_map (hmain (6 - mL) (by omega)).1 fun C ndC hWC => ?_
    have heq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
      funext fun l => wCoeff_appendNode hq0 hq1 L C l
    refine ⟨by rw [heq, evalS_convENN, ENNReal.toReal_mul]; exact ivMem_mulNonneg hRL.2.1 hWC.2.1 hRL.2.2.1 hWC.2.2.1,
      fun k => ?_⟩
    rw [heq, evalS_convENN, ENNReal.toReal_mul]
    rw [list_getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    exact ivMem_mulNonneg (hRL.2.2.2.1 k).1 (hWC.2.2.2.1 k).1 (hRL.2.2.2.1 k).2 (hWC.2.2.2.1 k).2
  have hm7_split : nodes7.all (fun p => 0 < p.1.1 &&
      (List.range 8).all fun k => (p.2.getD k ivZero).2 * DEN_Y ≤ ((Ysmall.getD 7 []).getD k 0) * p.1.1) = true ∧
      y0Table.getD 7 [] = nodes7.map (fun p => cdiv ((p.2.getD 0 ivZero).2 * S_INT) p.1.1) := by
    unfold checkWLSize7 at hm7
    simp only [Bool.and_eq_true, beq_iff_eq] at hm7
    exact hm7
  refine ⟨fun F hF k => ?_, fun F hF k => ?_, fun m hm => ?_⟩
  · by_cases hle6 : F.size ≤ 6
    · rcases exists_of_forall₂_left (hmain F.size hle6).1 (mem_canonForests F) with ⟨nd, hmem, hnd⟩
      have hall := List.all_eq_true.mp (hY F.size hle6) nd hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
      exact ypt_le_of_iv_check hD (hnd.2.2.2.1 k).1 ENNReal.toReal_nonneg hnd.2.1 hall.1 (hall.2 k.val k.isLt)
    · have hsz7 : F.size = 7 := by omega
      rw [hsz7]
      rcases exists_of_forall₂_left hm7_ok (by rw [← hsz7]; exact mem_canonForests F) with ⟨p, hmem, hp⟩
      have hall := List.all_eq_true.mp hm7_split.1 p hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
      exact ypt_le_of_iv_check hD (hp.2 k) ENNReal.toReal_nonneg hp.1 hall.1 (hall.2 k.val k.isLt)
  · rcases exists_of_forall₂_left (hmain F.size hF).2 (mem_canonForests F) with ⟨nd, hmem, hnd⟩
    have hall := List.all_eq_true.mp (hYR F.size hF) nd hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
    exact ypt_le_of_iv_check hD (hnd.2.2.2.1 k).1 ENNReal.toReal_nonneg hnd.2.1 hall.1 (hall.2 k.val k.isLt)
  · by_cases hle6 : m ≤ 6
    · have heq : y0Table.getD m [] =
          (wlTable.getD m []).map (fun nd => cdiv ((nd.fpts.getD 0 ivZero).2 * S_INT) nd.fv.1) := by
        have h := hy0 m hle6
        unfold checkY0TableSmall at h
        exact beq_iff_eq.mp h
      rw [heq]
      have hnodes_pos : ∀ nd ∈ wlTable.getD m [], 0 < nd.fv.1 := fun nd hmem => by
        have hall := List.all_eq_true.mp (hY m hle6) nd hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall; exact hall.1
      have hmem_f := (hmain m hle6).1
      clear heq hrl hwl hYR hy0 hm7 hm7_ok hm7_split
      generalize canonForests m = cf at hmem_f ⊢
      generalize wlTable.getD m [] = wl_l at hmem_f hnodes_pos ⊢
      induction hmem_f with
      | nil => exact List.Forall₂.nil
      | cons hnd _ ih =>
        refine List.Forall₂.cons ?_ (ih fun nd h => hnodes_pos nd (List.mem_cons_of_mem _ h))
        have hpos := hnodes_pos _ List.mem_cons_self
        have h0 := (hnd.2.2.2.1 ⟨0, by omega⟩).1
        rw [hpts0] at h0
        exact ypt_le_cdiv_S h0 hnd.2.1 hpos ENNReal.toReal_nonneg
    · have hm7eq : m = 7 := by omega
      subst hm7eq; rw [hm7_split.2]
      have hnodes_pos : ∀ p ∈ nodes7, 0 < p.1.1 := fun p hmem => by
        have hall := List.all_eq_true.mp hm7_split.1 p hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall; exact hall.1
      clear hrl hwl hY hYR hy0 hm7
      generalize canonForests 7 = cf at hm7_ok ⊢
      generalize nodes7 = nd_l at hm7_ok hnodes_pos ⊢
      induction hm7_ok with
      | nil => exact List.Forall₂.nil
      | cons hp _ ih =>
        refine List.Forall₂.cons ?_ (ih fun p h => hnodes_pos p (List.mem_cons_of_mem _ h))
        have hpos := hnodes_pos _ List.mem_cons_self
        have h0 := hp.2 ⟨0, by omega⟩
        rw [hpts0] at h0
        exact ypt_le_cdiv_S h0 hp.1 hpos ENNReal.toReal_nonneg


structure DualParams where
  q : Iv
  r : Iv
  sr : Iv
  Br : Iv
  Bw : Iv
  dBw : Iv
  rm1 : Iv
  rm1r : Iv
  cw : Iv
  dcw : Iv
  Bser : List Iv

structure DualNode where
  v0 : Iv
  v1 : Iv
  ser : List Iv
  deriving DecidableEq

def dMulIv (a b : Iv × Iv) : Iv × Iv :=
  (ivMul a.1 b.1, ivAdd (ivMul a.1 b.2) (ivMul a.2 b.1))

def applyRDual (P : DualParams) (nd : DualNode) (deg : Nat) : DualNode :=
  let f0 := nd.ser.getD 0 ivZero
  let diff0 := ivSub nd.v0 f0
  let iw0 := ivAdd nd.v0 (ivMul P.cw diff0)
  let iw1 := ivAdd (ivAdd nd.v1 (ivMul P.dcw diff0)) (ivMul P.cw nd.v1)
  let gw := dMulIv (P.Bw, P.dBw) (iw0, iw1)
  let inner := (List.range (deg + 1)).map fun d =>
    let u0 := nd.ser.getD d ivZero
    let u1 := ivAdd u0 (ivMul P.rm1r (nd.ser.getD (d + 1) ivZero))
    if 1 ≤ d then ivAdd u1 (ivMul P.rm1 u0) else u1
  ⟨gw.1, gw.2, mulSer P.Bser inner deg⟩

def mulDualNode (n1 n2 : DualNode) (deg : Nat) : DualNode :=
  let gw := dMulIv (n1.v0, n1.v1) (n2.v0, n2.v1)
  ⟨gw.1, gw.2, mulSer n1.ser n2.ser deg⟩

def buildDualParams (q_iv : Iv) : DualParams :=
  let r_iv := ivDivPos ivOne (ivSub ivOne q_iv)
  let sr_iv := ivSub r_iv ivOne
  let Br_iv := ivDivPos ivOne (ivSub ivOne (ivMul q_iv r_iv))
  let qb_iv := ivMul q_iv Br_iv
  let Bser := (List.range 8).foldl (fun acc k => acc ++ [ivMul (acc.getD k ivZero) qb_iv]) [Br_iv]
  let vw_iv := ivOfFrac 3 2
  let Bw_iv := ivDivPos ivOne (ivSub ivOne (ivMul q_iv vw_iv))
  let dBw_iv := ivMul q_iv (ivMul Bw_iv Bw_iv)
  let rm1_iv := ivSub r_iv ivOne
  let rm1r_iv := ivMul rm1_iv r_iv
  let vw_m_r := ivSub vw_iv r_iv
  let cw_iv := ivDivPos (ivMul rm1_iv vw_iv) vw_m_r
  let dcw_iv := ivNeg (ivDivPos rm1r_iv (ivMul vw_m_r vw_m_r))
  ⟨q_iv, r_iv, sr_iv, Br_iv, Bw_iv, dBw_iv, rm1_iv, rm1r_iv, cw_iv, dcw_iv, Bser⟩

def DualParamsOk (P : DualParams) : Prop :=
  let Br := (1 - qRho * rRho)⁻¹
  let Bw := (1 - qRho * (3 / 2 : ℝ))⁻¹
  let dBw := qRho * Bw ^ 2
  let cw := (rRho - 1) * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - rRho)
  let dcw := -((rRho - 1) * rRho / ((3 / 2 : ℝ) - rRho) ^ 2)
  ivMem qRho P.q ∧
  ivMem rRho P.r ∧
  ivMem (rRho - 1) P.sr ∧ 0 < P.sr.1 ∧
  ivMem Br P.Br ∧
  ivMem Bw P.Bw ∧
  ivMem dBw P.dBw ∧
  ivMem (rRho - 1) P.rm1 ∧
  ivMem ((rRho - 1) * rRho) P.rm1r ∧
  ivMem cw P.cw ∧
  ivMem dcw P.dcw ∧
  (∀ d ≤ 7, ivMem (Br * (qRho * Br) ^ d) (P.Bser.getD d ivZero))

def DualNodeOk (deg : Nat) (a : ℕ → ENNReal) (nd : DualNode) : Prop :=
  DerivSummable a (3 / 2) ∧
  ivMem (evalS a (3 / 2)).toReal nd.v0 ∧
  ivMem (evalDerivRe a (3 / 2)) nd.v1 ∧
  ∀ d ≤ deg, ivMem (taylorCoeff a rRho d).toReal (nd.ser.getD d ivZero)

lemma dMulIv_sound {a0 a1 b0 b1 : ℝ} {ia0 ia1 ib0 ib1 : Iv}
    (ha0 : ivMem a0 ia0) (ha1 : ivMem a1 ia1) (hb0 : ivMem b0 ib0) (hb1 : ivMem b1 ib1) :
    ivMem (a0 * b0) (dMulIv (ia0, ia1) (ib0, ib1)).1 ∧
    ivMem (a0 * b1 + a1 * b0) (dMulIv (ia0, ia1) (ib0, ib1)).2 :=
  ⟨ivMem_mul ha0 hb0, ivMem_add (ivMem_mul ha0 hb1) (ivMem_mul ha1 hb0)⟩

lemma buildDualParams_sound {q_iv : Iv} (hq : ivMem qRho q_iv)
    (h1mq : 0 < (ivSub ivOne q_iv).1)
    (hsr : 0 < (ivSub (ivDivPos ivOne (ivSub ivOne q_iv)) ivOne).1)
    (h1mqr : 0 < (ivSub ivOne (ivMul q_iv (ivDivPos ivOne (ivSub ivOne q_iv)))).1)
    (h1mqw : 0 < (ivSub ivOne (ivMul q_iv (ivOfFrac 3 2))).1)
    (hvmr : 0 < (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv))).1)
    (hvmr2 : 0 < (ivMul (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv)))
                        (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv)))).1) :
    DualParamsOk (buildDualParams q_iv) := by
  have hr_mem : ivMem rRho (ivDivPos ivOne (ivSub ivOne q_iv)) := by
    unfold rRho; rw [← one_div]
    exact ivMem_divPos ivMem_one (ivMem_sub ivMem_one hq) h1mq
  have hsr_mem : ivMem (rRho - 1) (ivSub (ivDivPos ivOne (ivSub ivOne q_iv)) ivOne) :=
    ivMem_sub hr_mem ivMem_one
  have hBr_mem : ivMem (1 - qRho * rRho)⁻¹ (ivDivPos ivOne (ivSub ivOne (ivMul q_iv (ivDivPos ivOne (ivSub ivOne q_iv))))) := by
    rw [← one_div]
    exact ivMem_divPos ivMem_one (ivMem_sub ivMem_one (ivMem_mul hq hr_mem)) h1mqr
  have hvw_mem : ivMem ((3 / 2 : ℝ)) (ivOfFrac 3 2) := by
    simpa using ivMem_ofFrac (p := 3) (q := 2) (by decide)
  have hBw_mem : ivMem (1 - qRho * (3 / 2 : ℝ))⁻¹ (ivDivPos ivOne (ivSub ivOne (ivMul q_iv (ivOfFrac 3 2)))) := by
    rw [← one_div]
    exact ivMem_divPos ivMem_one (ivMem_sub ivMem_one (ivMem_mul hq hvw_mem)) h1mqw
  have hdBw_mem : ivMem (qRho * (1 - qRho * (3 / 2 : ℝ))⁻¹ ^ 2)
      (ivMul q_iv (ivMul (ivDivPos ivOne (ivSub ivOne (ivMul q_iv (ivOfFrac 3 2))))
                         (ivDivPos ivOne (ivSub ivOne (ivMul q_iv (ivOfFrac 3 2)))))) := by
    rw [sq]; exact ivMem_mul hq (ivMem_mul hBw_mem hBw_mem)
  have hrm1r_mem : ivMem ((rRho - 1) * rRho) (ivMul (ivSub (ivDivPos ivOne (ivSub ivOne q_iv)) ivOne) (ivDivPos ivOne (ivSub ivOne q_iv))) :=
    ivMem_mul hsr_mem hr_mem
  have hvmr_mem : ivMem ((3 / 2 : ℝ) - rRho) (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv))) :=
    ivMem_sub hvw_mem hr_mem
  have hcw_mem : ivMem ((rRho - 1) * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - rRho))
      (ivDivPos (ivMul (ivSub (ivDivPos ivOne (ivSub ivOne q_iv)) ivOne) (ivOfFrac 3 2))
                (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv)))) :=
    ivMem_divPos (ivMem_mul hsr_mem hvw_mem) hvmr_mem hvmr
  have hdcw_mem : ivMem (-((rRho - 1) * rRho / ((3 / 2 : ℝ) - rRho) ^ 2))
      (ivNeg (ivDivPos (ivMul (ivSub (ivDivPos ivOne (ivSub ivOne q_iv)) ivOne) (ivDivPos ivOne (ivSub ivOne q_iv)))
                       (ivMul (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv)))
                              (ivSub (ivOfFrac 3 2) (ivDivPos ivOne (ivSub ivOne q_iv)))))) := by
    rw [sq]; exact ivMem_neg (ivMem_divPos hrm1r_mem (ivMem_mul hvmr_mem hvmr_mem) hvmr2)
  refine ⟨hq, hr_mem, hsr_mem, hsr, hBr_mem, hBw_mem, hdBw_mem, hsr_mem, hrm1r_mem, hcw_mem, hdcw_mem, ?_⟩
  set Br_iv := ivDivPos ivOne (ivSub ivOne (ivMul q_iv (ivDivPos ivOne (ivSub ivOne q_iv))))
  set qb_iv := ivMul q_iv Br_iv
  have hqb_mem : ivMem (qRho * (1 - qRho * rRho)⁻¹) qb_iv := ivMem_mul hq hBr_mem
  have hfold : ∀ n : Nat,
      let L := (List.range n).foldl (fun acc k => acc ++ [ivMul (acc.getD k ivZero) qb_iv]) [Br_iv]
      L.length = n + 1 ∧
      ∀ d ≤ n, ivMem ((1 - qRho * rRho)⁻¹ * (qRho * (1 - qRho * rRho)⁻¹) ^ d) (L.getD d ivZero) := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl, fun d hd => ?_⟩
      have : d = 0 := by omega
      subst this; simpa using hBr_mem
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set L := (List.range k).foldl (fun acc i => acc ++ [ivMul (acc.getD i ivZero) qb_iv]) [Br_iv]
      have hLlen : L.length = k + 1 := ih.1
      have hlen : (L ++ [ivMul (L.getD k ivZero) qb_iv]).length = k + 2 := by rw [List.length_append, hLlen]; rfl
      refine ⟨hlen, fun d hd => ?_⟩
      by_cases hdk : d ≤ k
      · rw [list_getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
        have := ih.2 d hdk
        rwa [list_getD_eq_getElem _ _ (by omega)] at this
      · have hdeq : d = k + 1 := by omega
        subst hdeq
        rw [list_getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
        simp only [hLlen, Nat.sub_self, List.getElem_singleton]
        rw [pow_succ, ← mul_assoc]
        exact ivMem_mul (ih.2 k (le_refl _)) hqb_mem
  intro d hd
  exact (hfold 8).2 d (by omega)

lemma applyRDual_sound {P : DualParams} {deg : Nat} (hP : DualParamsOk P) (hdeg : deg ≤ 7)
    {a : ℕ → ENNReal} {nd : DualNode} (hnd : DualNodeOk (deg + 1) a nd) :
    DualNodeOk deg (R_coeff qRho a) (applyRDual P nd deg) := by
  have hq0 := qRho_pos
  have hq1 : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)
  have hr := rRho_bounds
  have hr0 : 0 ≤ rRho := by linarith [hr.1]
  have hR := derivSummable_R_coeff_rho hnd.1
  dsimp only at hR
  have hf0_eq : (taylorCoeff a rRho 0).toReal = (evalS a rRho).toReal := by rw [taylorCoeff_zero a hr0]
  have hf0_mem : ivMem (evalS a rRho).toReal (nd.ser.getD 0 ivZero) := by
    rw [← hf0_eq]; exact hnd.2.2.2 0 (by omega)
  have hdiff_mem := ivMem_sub hnd.2.1 hf0_mem
  have hiw0_mem := ivMem_add hnd.2.1 (ivMem_mul hP.2.2.2.2.2.2.2.2.2.1 hdiff_mem)
  have hiw1_mem := ivMem_add (ivMem_add hnd.2.2.1 (ivMem_mul hP.2.2.2.2.2.2.2.2.2.2.1 hdiff_mem))
      (ivMem_mul hP.2.2.2.2.2.2.2.2.2.1 hnd.2.2.1)
  have hgw := dMulIv_sound hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hiw0_mem hiw1_mem
  have htc_ne : ∀ k : ℕ, taylorCoeff a rRho k ≠ ⊤ := taylorCoeff_ne_top_of_evalS_lt hr0 hr.2.1 hnd.1.2.1
  have hinner_ne : ∀ m : ℕ, innerTaylor rRho a m ≠ ⊤ := fun m => by
    unfold innerTaylor
    have h1 : ENNReal.ofReal ((rRho - 1) * rRho) * taylorCoeff a rRho (m + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne (m + 1))
    have h2 : (if 1 ≤ m then ENNReal.ofReal (rRho - 1) * taylorCoeff a rRho m else 0) ≠ ⊤ := by
      split_ifs
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne m)
      · exact ENNReal.zero_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨htc_ne m, h1⟩, h2⟩
  let innerList : List Iv := (List.range (deg + 1)).map fun d =>
    let u0 := nd.ser.getD d ivZero
    let u1 := ivAdd u0 (ivMul P.rm1r (nd.ser.getD (d + 1) ivZero))
    if 1 ≤ d then ivAdd u1 (ivMul P.rm1 u0) else u1
  have hinner_ok : ∀ m ≤ deg, ivMem (innerTaylor rRho a m).toReal (innerList.getD m ivZero) := by
    intro m hm
    rw [list_getD_eq_getElem _ _ (by simp [innerList]; omega)]
    simp only [innerList, List.getElem_map, List.getElem_range]
    have h0 := hnd.2.2.2 m (by omega)
    have h1 := hnd.2.2.2 (m + 1) (by omega)
    have hto : (innerTaylor rRho a m).toReal = (taylorCoeff a rRho m).toReal +
        ((rRho - 1) * rRho) * (taylorCoeff a rRho (m + 1)).toReal +
        (if 1 ≤ m then (rRho - 1) * (taylorCoeff a rRho m).toReal else 0) := by
      unfold innerTaylor
      have hne1 : ENNReal.ofReal ((rRho - 1) * rRho) * taylorCoeff a rRho (m + 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne (m + 1))
      have hne2 : (if 1 ≤ m then ENNReal.ofReal (rRho - 1) * taylorCoeff a rRho m else 0) ≠ ⊤ := by
        split_ifs
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htc_ne m)
        · exact ENNReal.zero_ne_top
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htc_ne m, hne1⟩) hne2,
          ENNReal.toReal_add (htc_ne m) hne1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith [hr.1])]
      congr 1; split_ifs
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hr.1])]
      · simp
    rw [hto]
    have hv1 := ivMem_add h0 (ivMem_mul hP.2.2.2.2.2.2.2.2.1 h1)
    split_ifs
    · exact ivMem_add hv1 (ivMem_mul hP.2.2.2.2.2.2.2.1 h0)
    · rw [add_zero]; exact hv1
  refine ⟨hR.1, ?_, ?_, fun d hd => ?_⟩
  · rw [hR.2.1]; exact hgw.1
  · rw [hR.2.2]; exact hgw.2
  · rw [list_getD_eq_getElem _ _ (by simp [applyRDual, mulSer]; omega)]
    simp only [applyRDual, mulSer, List.getElem_map, List.getElem_range]
    have htr := taylorCoeff_R_coeff hq0 hq1 a d
    dsimp only at htr
    have hto : (taylorCoeff (R_coeff qRho a) rRho d).toReal =
        ∑ p ∈ Finset.range (d + 1), ((1 - qRho * rRho)⁻¹ * (qRho * (1 - qRho * rRho)⁻¹) ^ p) * (innerTaylor rRho a (d - p)).toReal := by
      change (taylorCoeff (R_coeff qRho a) (1 - qRho)⁻¹ d).toReal = _
      have hinner_ne' : ∀ m : ℕ, innerTaylor (1 - qRho)⁻¹ a m ≠ ⊤ := hinner_ne
      rw [htr, ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hinner_ne' (d - p)))]
      apply Finset.sum_congr rfl; intro p _
      have hBr : 0 < (1 - qRho * rRho)⁻¹ := inv_pos.mpr (by linarith [hr.2.2.1])
      change (ENNReal.ofReal ((1 - qRho * rRho)⁻¹ * (qRho * (1 - qRho * rRho)⁻¹) ^ p) * innerTaylor rRho a (d - p)).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [hto]
    exact serMulTerm_sound (fun i hi => hP.2.2.2.2.2.2.2.2.2.2.2 i (by omega)) (fun j hj => hinner_ok j (by omega))

lemma mulDualNode_sound {deg : Nat} {a b : ℕ → ENNReal} {n1 n2 : DualNode}
    (h1 : DualNodeOk deg a n1) (h2 : DualNodeOk deg b n2) :
    DualNodeOk deg (convENN a b) (mulDualNode n1 n2 deg) := by
  have hr := rRho_bounds
  have hr0 : 0 ≤ rRho := by linarith [hr.1]
  have hconv := derivSummable_convENN (by norm_num) h1.1 h2.1
  have hgm := dMulIv_sound h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1
  have htc1 := taylorCoeff_ne_top_of_evalS_lt hr0 hr.2.1 h1.1.2.1
  have htc2 := taylorCoeff_ne_top_of_evalS_lt hr0 hr.2.1 h2.1.2.1
  refine ⟨hconv.1, ?_, ?_, fun d hd => ?_⟩
  · rw [hconv.2.1]; exact hgm.1
  · rw [hconv.2.2]; exact hgm.2
  · rw [list_getD_eq_getElem _ _ (by simp [mulDualNode, mulSer]; omega)]
    simp only [mulDualNode, mulSer, List.getElem_map, List.getElem_range]
    rw [taylorCoeff_convENN a b hr0 d,
        ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top (htc1 p) (htc2 (d - p)))]
    have hpt : ∀ p ∈ Finset.range (d + 1), (taylorCoeff a rRho p * taylorCoeff b rRho (d - p)).toReal =
        (taylorCoeff a rRho p).toReal * (taylorCoeff b rRho (d - p)).toReal := fun p _ => ENNReal.toReal_mul
    rw [Finset.sum_congr rfl hpt]
    exact serMulTerm_sound (fun i hi => h1.2.2.2 i (by omega)) (fun j hj => h2.2.2.2 j (by omega))

def dualInvSr (P : DualParams) : List Iv :=
  let inv0 := ivDivPos ivOne P.sr
  let negInv := ivNeg inv0
  (List.range 7).foldl (fun acc k => acc ++ [ivMul (acc.getD k ivZero) negInv]) [inv0]

def dualBSer (P : DualParams) : List Iv :=
  let t_iv := ivOfFrac 4 27
  let invSr := dualInvSr P
  (List.range 8).map fun k =>
    ivMul t_iv (ivAdd (ivMul P.r (invSr.getD k ivZero)) (if 1 ≤ k then invSr.getD (k - 1) ivZero else ivZero))

def dualHSer (P : DualParams) : List Iv :=
  let t_iv := ivOfFrac 4 27
  let invSr := dualInvSr P
  (List.range 8).map fun k =>
    if k = 0 then ivZero
    else ivNeg (ivMul t_iv (ivAdd (ivAdd (ivMul (ivMul P.r P.r) (invSr.getD k ivZero))
      (if 1 ≤ k then ivMul (ivAdd P.r P.r) (invSr.getD (k - 1) ivZero) else ivZero))
      (if 2 ≤ k then invSr.getD (k - 2) ivZero else ivZero)))

def dualPSer (P : DualParams) : List Iv :=
  let tD := ivMul (ivOfFrac 4 27) (ivOfFrac 27 16)
  let hSer := dualHSer P
  let bSer := dualBSer P
  (List.range 8).map fun k => ivAdd (hSer.getD k ivZero) (ivMul tD (bSer.getD k ivZero))

def checkWRhoSer (P : DualParams) (wSer : List Iv) : Bool :=
  let t_iv := ivOfFrac 4 27
  let D_iv := ivOfFrac 27 16
  let hSer := dualHSer P
  let pSer := dualPSer P
  let w0 := ivDivPos D_iv P.r
  let denomW := ivSub (ivMul (ivAdd t_iv t_iv) w0) (pSer.getD 0 ivZero)
  0 < P.r.1 && 0 < denomW.1 &&
  (wSer.getD 0 ivZero == w0) &&
  (List.range 7).all fun k0 =>
    let k := k0 + 1
    let rhs0 := ivNeg (hSer.getD k ivZero)
    let rhs1 := (List.range (k - 1)).foldl (fun acc i0 =>
      let i := i0 + 1
      ivSub acc (ivMul t_iv (ivMul (wSer.getD i ivZero) (wSer.getD (k - i) ivZero)))) rhs0
    let rhs2 := (List.range k).foldl (fun acc i0 =>
      let i := i0 + 1
      ivAdd acc (ivMul (pSer.getD i ivZero) (wSer.getD (k - i) ivZero))) rhs1
    wSer.getD k ivZero == ivDivPos rhs2 denomW

lemma checkWRhoSer_sound {P : DualParams} {wSer : List Iv}
    (hP : DualParamsOk P) (hchk : checkWRhoSer P wSer = true) :
    ∀ k ≤ 7, ivMem (taylorCoeff (W_coeff 1 qRho) rRho k).toReal (wSer.getD k ivZero) := by
  unfold checkWRhoSer at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hr_pos, hden_pos⟩, hw0_eq⟩, hrec_chk⟩
  set t_iv := ivOfFrac 4 27
  set D_iv := ivOfFrac 27 16
  set inv0 := ivDivPos ivOne P.sr
  set negInv := ivNeg inv0
  set invSr := dualInvSr P
  set bSer := dualBSer P
  set hSer := dualHSer P
  set pSer := dualPSer P
  set w0 := ivDivPos D_iv P.r
  set denomW := ivSub (ivMul (ivAdd t_iv t_iv) w0) (pSer.getD 0 ivZero)
  have ht_mem : ivMem rhoDom t_iv := by unfold rhoDom; simpa [t_iv] using ivMem_ofFrac (p := 4) (q := 27) (by decide)
  have hD_mem : ivMem (27 / 16 : ℝ) D_iv := by simpa [D_iv] using ivMem_ofFrac (p := 27) (q := 16) (by decide)
  have hinv0_mem : ivMem (rRho - 1)⁻¹ inv0 := by
    rw [← one_div]; exact ivMem_divPos ivMem_one hP.2.2.1 hP.2.2.2.1
  have hinvSr_mem : ∀ k ≤ 7, ivMem (invSrCoeff k) (invSr.getD k ivZero) := by
    have hfold : ∀ n : Nat,
        let L := (List.range n).foldl (fun acc j => acc ++ [ivMul (acc.getD j ivZero) negInv]) [inv0]
        L.length = n + 1 ∧ ∀ d ≤ n, ivMem (invSrCoeff d) (L.getD d ivZero) := by
      intro n
      induction n with
      | zero =>
        refine ⟨rfl, fun d hd => ?_⟩
        have : d = 0 := by omega
        subst this; simpa [invSrCoeff] using hinv0_mem
      | succ j ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set L := (List.range j).foldl (fun acc i => acc ++ [ivMul (acc.getD i ivZero) negInv]) [inv0]
        have hLlen : L.length = j + 1 := ih.1
        have hlen : (L ++ [ivMul (L.getD j ivZero) negInv]).length = j + 2 := by rw [List.length_append, hLlen]; rfl
        refine ⟨hlen, fun d hd => ?_⟩
        by_cases hdj : d ≤ j
        · rw [list_getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
          have := ih.2 d hdj; rwa [list_getD_eq_getElem _ _ (by omega)] at this
        · have hdeq : d = j + 1 := by omega
          subst hdeq
          rw [list_getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
          simp only [hLlen, Nat.sub_self, List.getElem_singleton]
          have hstep : invSrCoeff (j + 1) = invSrCoeff j * -(rRho - 1)⁻¹ := by
            unfold invSrCoeff; rw [pow_succ, pow_succ]; ring
          rw [hstep]
          exact ivMem_mul (ih.2 j (le_refl _)) (ivMem_neg hinv0_mem)
    exact (hfold 7).2
  have hb_mem : ∀ k ≤ 7, ivMem (bRhoCoeff k) (bSer.getD k ivZero) := fun k hk => by
    rw [list_getD_eq_getElem _ _ (by simp [bSer, dualBSer]; omega)]
    simp only [bSer, dualBSer, List.getElem_map, List.getElem_range]
    unfold bRhoCoeff
    refine ivMem_mul ht_mem (ivMem_add (ivMem_mul hP.2.1 (hinvSr_mem k hk)) ?_)
    split_ifs with h1
    · exact hinvSr_mem (k - 1) (by omega)
    · exact ivMem_zero
  have hh_mem : ∀ k ≤ 7, ivMem (hRhoCoeff k) (hSer.getD k ivZero) := fun k hk => by
    rw [list_getD_eq_getElem _ _ (by simp [hSer, dualHSer]; omega)]
    simp only [hSer, dualHSer, List.getElem_map, List.getElem_range]
    unfold hRhoCoeff
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]; exact ivMem_zero
    · simp only [hk0, ↓reduceIte]
      have h1 : ivMem (rRho ^ 2 * invSrCoeff k) (ivMul (ivMul P.r P.r) (invSr.getD k ivZero)) := by
        rw [sq]; exact ivMem_mul (ivMem_mul hP.2.1 hP.2.1) (hinvSr_mem k hk)
      have h2 : ivMem (if 1 ≤ k then 2 * rRho * invSrCoeff (k - 1) else 0)
          (if 1 ≤ k then ivMul (ivAdd P.r P.r) (invSr.getD (k - 1) ivZero) else ivZero) := by
        split_ifs with h1k
        · rw [two_mul]; exact ivMem_mul (ivMem_add hP.2.1 hP.2.1) (hinvSr_mem (k - 1) (by omega))
        · exact ivMem_zero
      have h3 : ivMem (if 2 ≤ k then invSrCoeff (k - 2) else 0)
          (if 2 ≤ k then invSr.getD (k - 2) ivZero else ivZero) := by
        split_ifs with h2k
        · exact hinvSr_mem (k - 2) (by omega)
        · exact ivMem_zero
      rw [neg_mul]; exact ivMem_neg (ivMem_mul ht_mem (ivMem_add (ivMem_add h1 h2) h3))
  have hp_mem : ∀ k ≤ 7, ivMem (pRhoCoeff k) (pSer.getD k ivZero) := fun k hk => by
    rw [list_getD_eq_getElem _ _ (by simp [pSer, dualPSer]; omega)]
    simp only [pSer, dualPSer, List.getElem_map, List.getElem_range]
    unfold pRhoCoeff
    exact ivMem_add (hh_mem k hk) (ivMem_mul (ivMem_mul ht_mem hD_mem) (hb_mem k hk))
  have hWrec := W_rho_taylor_rec
  dsimp only at hWrec
  have hw0_mem : ivMem (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal w0 := by
    rw [hWrec.1]; exact ivMem_divPos hD_mem hP.2.1 hr_pos
  have hden_mem : ivMem (2 * rhoDom * (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal - pRhoCoeff 0) denomW := by
    rw [two_mul]; exact ivMem_sub (ivMem_mul (ivMem_add ht_mem ht_mem) hw0_mem) (hp_mem 0 (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => rw [hw0_eq]; exact hw0_mem
    | succ k0 =>
      have hk1 : 1 ≤ k0 + 1 := by omega
      have hstep := hrec_chk k0 (by omega)
      rw [hstep]
      have hreq := hWrec.2.2 (k0 + 1) hk1
      have hne : 2 * rhoDom * (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal - pRhoCoeff 0 ≠ 0 := ne_of_gt hWrec.2.1
      have hweq : (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1)).toReal =
          (-hRhoCoeff (k0 + 1) - rhoDom * (∑ i ∈ Finset.Ico 1 (k0 + 1),
            (taylorCoeff (W_coeff 1 qRho) rRho i).toReal * (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - i)).toReal) +
            ∑ i ∈ Finset.Icc 1 (k0 + 1), pRhoCoeff i * (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - i)).toReal) /
          (2 * rhoDom * (taylorCoeff (W_coeff 1 qRho) rRho 0).toReal - pRhoCoeff 0) :=
        (eq_div_iff hne).mpr (by rw [mul_comm]; exact hreq)
      rw [hweq]
      refine ivMem_divPos ?_ hden_mem hden_pos
      have hrhs1 : ∀ n ≤ k0,
          ivMem (-hRhoCoeff (k0 + 1) - ∑ i ∈ Finset.Ico 1 (n + 1),
            rhoDom * ((taylorCoeff (W_coeff 1 qRho) rRho i).toReal * (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - i)).toReal))
            ((List.range n).foldl (fun acc i0 =>
              let i := i0 + 1
              ivSub acc (ivMul t_iv (ivMul (wSer.getD i ivZero) (wSer.getD (k0 + 1 - i) ivZero)))) (ivNeg (hSer.getD (k0 + 1) ivZero))) := by
        intro n
        induction n with
        | zero =>
          intro _
          rw [List.range_zero, List.foldl_nil]
          simp only [Finset.Ico_self, Finset.sum_empty, sub_zero]
          exact ivMem_neg (hh_mem (k0 + 1) hk)
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ihm (by omega)
          have hIco : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have halg : -hRhoCoeff (k0 + 1) - (rhoDom * ((taylorCoeff (W_coeff 1 qRho) rRho (m + 1)).toReal *
              (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - (m + 1))).toReal) +
              ∑ x ∈ Finset.Ico 1 (m + 1), rhoDom * ((taylorCoeff (W_coeff 1 qRho) rRho x).toReal *
                (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - x)).toReal)) =
              (-hRhoCoeff (k0 + 1) - ∑ x ∈ Finset.Ico 1 (m + 1), rhoDom * ((taylorCoeff (W_coeff 1 qRho) rRho x).toReal *
                (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - x)).toReal)) -
              rhoDom * ((taylorCoeff (W_coeff 1 qRho) rRho (m + 1)).toReal *
                (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - (m + 1))).toReal) := by ring
          rw [halg]
          exact ivMem_sub hprev (ivMem_mul ht_mem (ivMem_mul (ih (m + 1) (by omega) (by omega)) (ih (k0 + 1 - (m + 1)) (by omega) (by omega))))
      have h1_fin := hrhs1 k0 (le_refl _)
      rw [← Finset.mul_sum] at h1_fin
      set r1_iv := (List.range k0).foldl (fun acc i0 =>
        let i := i0 + 1
        ivSub acc (ivMul t_iv (ivMul (wSer.getD i ivZero) (wSer.getD (k0 + 1 - i) ivZero)))) (ivNeg (hSer.getD (k0 + 1) ivZero))
      have hrhs2 : ∀ n ≤ k0 + 1,
          ivMem ((-hRhoCoeff (k0 + 1) - rhoDom * ∑ i ∈ Finset.Ico 1 (k0 + 1),
            (taylorCoeff (W_coeff 1 qRho) rRho i).toReal * (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - i)).toReal) +
            ∑ i ∈ Finset.Icc 1 n, pRhoCoeff i * (taylorCoeff (W_coeff 1 qRho) rRho (k0 + 1 - i)).toReal)
            ((List.range n).foldl (fun acc i0 =>
              let i := i0 + 1
              ivAdd acc (ivMul (pSer.getD i ivZero) (wSer.getD (k0 + 1 - i) ivZero))) r1_iv) := by
        intro n
        induction n with
        | zero =>
          intro _
          rw [List.range_zero, List.foldl_nil]
          simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, add_zero]
          exact h1_fin
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ihm (by omega)
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have halg : ∀ A B C : ℝ, A + (B + C) = (A + C) + B := fun _ _ _ => by ring
          rw [halg]
          exact ivMem_add hprev (ivMem_mul (hp_mem (m + 1) (by omega)) (ih (k0 + 1 - (m + 1)) (by omega) (by omega)))
      exact hrhs2 (k0 + 1) (le_refl _)

def wcNilNode : DualNode := ⟨ivOne, ivZero, ivOne :: List.replicate 7 ivZero⟩

def ofNilNode (wSer : List Iv) : DualNode :=
  ⟨ivOfFrac 1 2, ivOne, ivSub (wSer.getD 0 ivZero) ivOne :: (List.range 7).map (fun i => wSer.getD (i + 1) ivZero)⟩

lemma wcNilNode_sound : DualNodeOk 7 (wCoeff qRho []) wcNilNode := by
  have h := derivSummable_wCoeff_nil
  refine ⟨h.1, by rw [h.2.1]; exact ivMem_one, by rw [h.2.2.1]; exact ivMem_zero, fun d hd => ?_⟩
  cases d with
  | zero => rw [h.2.2.2.1]; exact ivMem_one
  | succ d' =>
    rw [h.2.2.2.2 (d' + 1) (Nat.succ_pos _)]
    unfold wcNilNode; dsimp only
    rw [List.getD_cons_succ, list_getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    exact ivMem_zero

lemma ofNilNode_sound {wSer : List Iv}
    (hw : ∀ k ≤ 7, ivMem (taylorCoeff (W_coeff 1 qRho) rRho k).toReal (wSer.getD k ivZero)) :
    DualNodeOk 7 (OF_coeff qRho []) (ofNilNode wSer) := by
  have h := derivSummable_OF_nil
  refine ⟨h.1, by rw [h.2.1]; unfold ofNilNode; dsimp only; simpa using ivMem_ofFrac (p := 1) (q := 2) (by decide),
    by rw [h.2.2.1]; exact ivMem_one, fun d hd => ?_⟩
  cases d with
  | zero =>
    rw [h.2.2.2.1]; exact ivMem_sub (hw 0 (by omega)) ivMem_one
  | succ d' =>
    rw [h.2.2.2.2 (d' + 1) (Nat.succ_pos _)]
    unfold ofNilNode; dsimp only
    rw [List.getD_cons_succ, list_getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    exact hw (d' + 1) hd

def rhoLoOfDual (m : Nat) (v0 v1 : Iv) : Int :=
  let tm := ivOfFrac (4 ^ m) (27 ^ m)
  let comb := ivMul tm (ivAdd (ivMul (ivOfFrac 5 9) v0) (ivMul (ivOfFrac 1 6) v1))
  max 0 comb.1

lemma rhoLoOfDual_sound {m : Nat} {a0 a1 : ℝ} {v0 v1 : Iv}
    (h0 : ivMem a0 v0) (h1 : ivMem a1 v1) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) :
    (rhoLoOfDual m v0 v1 : ℝ) / S_REAL ≤ rhoDom ^ m * ((5 / 9 : ℝ) * a0 + (1 / 6 : ℝ) * a1) := by
  have htm : ivMem (rhoDom ^ m) (ivOfFrac (4 ^ m) (27 ^ m)) := by
    have hq : (0 : Int) < 27 ^ m := by positivity
    have h := ivMem_ofFrac (p := 4 ^ m) (q := 27 ^ m) hq
    unfold rhoDom; rw [div_pow]; simpa using h
  have hc59 : ivMem ((5 / 9 : ℝ)) (ivOfFrac 5 9) := by simpa using ivMem_ofFrac (p := 5) (q := 9) (by decide)
  have hc16 : ivMem ((1 / 6 : ℝ)) (ivOfFrac 1 6) := by simpa using ivMem_ofFrac (p := 1) (q := 6) (by decide)
  have hcomb := ivMem_mul htm (ivMem_add (ivMem_mul hc59 h0) (ivMem_mul hc16 h1))
  have hrhs_nn : 0 ≤ rhoDom ^ m * ((5 / 9 : ℝ) * a0 + (1 / 6 : ℝ) * a1) := by
    have : 0 ≤ rhoDom := by unfold rhoDom; norm_num
    positivity
  unfold rhoLoOfDual; dsimp only
  rw [div_le_iff₀ S_REAL_pos, Int.cast_max, Int.cast_zero]
  exact max_le (mul_nonneg hrhs_nn (le_of_lt S_REAL_pos)) ((div_le_iff₀ S_REAL_pos).mp hcomb.1)

def checkDualStep (resTable leftRTable rightTable : List (List DualNode)) (m : Nat) : Bool :=
  (resTable.getD m []) ==
    (List.range m).flatMap fun mL =>
      (leftRTable.getD mL []).flatMap fun ndL =>
        (rightTable.getD (m - 1 - mL) []).map fun ndC => mulDualNode ndL ndC (7 - m)

def checkDualRStep (P : DualParams) (srcTable rTable : List (List DualNode)) (m : Nat) : Bool :=
  (rTable.getD m []) == (srcTable.getD m []).map (fun nd => applyRDual P nd (6 - m))

def checkRhoSmall (ofTable : List (List DualNode)) (rhoTable : List (List Int)) (m : Nat) : Bool :=
  (rhoTable.getD m []) == (ofTable.getD m []).map (fun nd => rhoLoOfDual m nd.v0 nd.v1)

def checkRhoSize7 (ofRTable wcTable : List (List DualNode)) (rho7 : List Int) : Bool :=
  rho7 ==
    (List.range 7).flatMap fun mL =>
      (ofRTable.getD mL []).flatMap fun ndL =>
        (wcTable.getD (6 - mL) []).map fun ndC =>
          let gw := dMulIv (ndL.v0, ndL.v1) (ndC.v0, ndC.v1)
          rhoLoOfDual 7 gw.1 gw.2

theorem smallRhoDom_tables_sound {P : DualParams} (hP : DualParamsOk P)
    (wSer : List Iv) (hwSer : checkWRhoSer P wSer = true)
    (wcTable wcRTable ofTable ofRTable : List (List DualNode)) (rhoTable : List (List Int))
    (hwc0 : wcTable.getD 0 [] = [wcNilNode])
    (hof0 : ofTable.getD 0 [] = [ofNilNode wSer])
    (hwcR : ∀ m ≤ 6, checkDualRStep P wcTable wcRTable m = true)
    (hofR : ∀ m ≤ 6, checkDualRStep P ofTable ofRTable m = true)
    (hwcS : ∀ m, 1 ≤ m → m ≤ 6 → checkDualStep wcTable wcRTable wcTable m = true)
    (hofS : ∀ m, 1 ≤ m → m ≤ 6 → checkDualStep ofTable ofRTable wcTable m = true)
    (hrhoS : ∀ m ≤ 6, checkRhoSmall ofTable rhoTable m = true)
    (hrho7 : checkRhoSize7 ofRTable wcTable (rhoTable.getD 7 []) = true) :
    ∀ m ≤ 7, List.Forall₂ (fun (F : PlaneForest) (rlo : Int) =>
      DerivSummable (OF_coeff qRho F) (3 / 2) ∧
      (rlo : ℝ) / S_REAL ≤ rhoDom ^ F.size *
        ((5 / 9 : ℝ) * (evalS (OF_coeff qRho F) (3 / 2)).toReal + (1 / 6 : ℝ) * evalDerivRe (OF_coeff qRho F) (3 / 2)))
      (canonForests m) (rhoTable.getD m []) := by
  have hq0 := qRho_pos
  have hq1 : qRho < 1 / 2 := qOfW_lt_half (by norm_num) (le_refl _)
  have hwSer_ok := checkWRhoSer_sound hP hwSer
  have hmain : ∀ m ≤ 6,
      List.Forall₂ (DualNodeOk (7 - m) ∘ wCoeff qRho) (canonForests m) (wcTable.getD m []) ∧
      List.Forall₂ (DualNodeOk (6 - m) ∘ fun F => R_coeff qRho (wCoeff qRho F)) (canonForests m) (wcRTable.getD m []) ∧
      List.Forall₂ (DualNodeOk (7 - m) ∘ OF_coeff qRho) (canonForests m) (ofTable.getD m []) ∧
      List.Forall₂ (DualNodeOk (6 - m) ∘ fun F => R_coeff qRho (OF_coeff qRho F)) (canonForests m) (ofRTable.getD m []) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hwc_m : List.Forall₂ (DualNodeOk (7 - m) ∘ wCoeff qRho) (canonForests m) (wcTable.getD m []) := by
        cases m with
        | zero =>
          rw [hwc0, canonForests]
          exact List.Forall₂.cons (R := DualNodeOk 7 ∘ wCoeff qRho) wcNilNode_sound List.Forall₂.nil
        | succ m' =>
          have hstep : wcTable.getD (m' + 1) [] = (List.range (m' + 1)).flatMap fun mL =>
              (wcRTable.getD mL []).flatMap fun ndL =>
                (wcTable.getD (m' - mL) []).map fun ndC => mulDualNode ndL ndC (6 - m') := by
            have h := hwcS (m' + 1) (by omega) hm
            unfold checkDualStep at h
            simpa only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega] using beq_iff_eq.mp h
          rw [hstep, canonForests_succ]
          refine forall₂_flatMap_range fun mL hmL => ?_
          refine forall₂_flatMap (ih mL (by omega) (by omega)).2.1 fun L ndL hRL => ?_
          refine forall₂_map (ih (m' - mL) (by omega) (by omega)).1 fun C ndC hWC => ?_
          have hRL' : DualNodeOk (7 - (m' + 1)) (R_coeff qRho (wCoeff qRho L)) ndL :=
            ⟨hRL.1, hRL.2.1, hRL.2.2.1, fun d hd => hRL.2.2.2 d (by omega)⟩
          have hWC' : DualNodeOk (7 - (m' + 1)) (wCoeff qRho C) ndC :=
            ⟨hWC.1, hWC.2.1, hWC.2.2.1, fun d hd => hWC.2.2.2 d (by omega)⟩
          have heq : wCoeff qRho (L.appendNode C) = convENN (R_coeff qRho (wCoeff qRho L)) (wCoeff qRho C) :=
            funext fun l => wCoeff_appendNode hq0 hq1 L C l
          simpa [Function.comp_def, heq] using mulDualNode_sound hRL' hWC'
      have hwcR_m : List.Forall₂ (DualNodeOk (6 - m) ∘ fun F => R_coeff qRho (wCoeff qRho F)) (canonForests m) (wcRTable.getD m []) := by
        have hstep : wcRTable.getD m [] = (wcTable.getD m []).map (fun nd => applyRDual P nd (6 - m)) := by
          have h := hwcR m hm
          unfold checkDualRStep at h
          exact beq_iff_eq.mp h
        rw [hstep]
        refine forall₂_map_right hwc_m fun F nd hnd => ?_
        have hnd' : DualNodeOk ((6 - m) + 1) (wCoeff qRho F) nd := by rwa [show (6 - m) + 1 = 7 - m by omega]
        exact applyRDual_sound hP (by omega) hnd'
      have hof_m : List.Forall₂ (DualNodeOk (7 - m) ∘ OF_coeff qRho) (canonForests m) (ofTable.getD m []) := by
        cases m with
        | zero =>
          rw [hof0, canonForests]
          exact List.Forall₂.cons (R := DualNodeOk 7 ∘ OF_coeff qRho) (ofNilNode_sound hwSer_ok) List.Forall₂.nil
        | succ m' =>
          have hstep : ofTable.getD (m' + 1) [] = (List.range (m' + 1)).flatMap fun mL =>
              (ofRTable.getD mL []).flatMap fun ndL =>
                (wcTable.getD (m' - mL) []).map fun ndC => mulDualNode ndL ndC (6 - m') := by
            have h := hofS (m' + 1) (by omega) hm
            unfold checkDualStep at h
            simpa only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega] using beq_iff_eq.mp h
          rw [hstep, canonForests_succ]
          refine forall₂_flatMap_range fun mL hmL => ?_
          refine forall₂_flatMap (ih mL (by omega) (by omega)).2.2.2 fun L ndL hRL => ?_
          refine forall₂_map (ih (m' - mL) (by omega) (by omega)).1 fun C ndC hWC => ?_
          have hRL' : DualNodeOk (7 - (m' + 1)) (R_coeff qRho (OF_coeff qRho L)) ndL :=
            ⟨hRL.1, hRL.2.1, hRL.2.2.1, fun d hd => hRL.2.2.2 d (by omega)⟩
          have hWC' : DualNodeOk (7 - (m' + 1)) (wCoeff qRho C) ndC :=
            ⟨hWC.1, hWC.2.1, hWC.2.2.1, fun d hd => hWC.2.2.2 d (by omega)⟩
          have heq : OF_coeff qRho (L.appendNode C) = convENN (R_coeff qRho (OF_coeff qRho L)) (wCoeff qRho C) :=
            funext fun l => OF_coeff_appendNode hq0 hq1 L C l
          simpa [Function.comp_def, heq] using mulDualNode_sound hRL' hWC'
      have hofR_m : List.Forall₂ (DualNodeOk (6 - m) ∘ fun F => R_coeff qRho (OF_coeff qRho F)) (canonForests m) (ofRTable.getD m []) := by
        have hstep : ofRTable.getD m [] = (ofTable.getD m []).map (fun nd => applyRDual P nd (6 - m)) := by
          have h := hofR m hm
          unfold checkDualRStep at h
          exact beq_iff_eq.mp h
        rw [hstep]
        refine forall₂_map_right hof_m fun F nd hnd => ?_
        have hnd' : DualNodeOk ((6 - m) + 1) (OF_coeff qRho F) nd := by rwa [show (6 - m) + 1 = 7 - m by omega]
        exact applyRDual_sound hP (by omega) hnd'
      exact ⟨hwc_m, hwcR_m, hof_m, hofR_m⟩
  intro m hm
  by_cases hle6 : m ≤ 6
  · have heq : rhoTable.getD m [] = (ofTable.getD m []).map (fun nd => rhoLoOfDual m nd.v0 nd.v1) := by
      have h := hrhoS m hle6
      unfold checkRhoSmall at h
      exact beq_iff_eq.mp h
    rw [heq]
    have hof := (hmain m hle6).2.2.1
    have hsz : ∀ F ∈ canonForests m, F.size = m := size_of_mem_canonForests m
    clear heq hwcR hofR hwcS hofS hrhoS hrho7 hmain
    generalize canonForests m = cf at hof hsz ⊢
    generalize ofTable.getD m [] = ofl at hof ⊢
    induction hof with
    | nil => exact List.Forall₂.nil
    | @cons F _ _ _ hnd _ ih =>
      refine List.Forall₂.cons ?_ (ih fun F' hF => hsz F' (List.mem_cons_of_mem _ hF))
      refine ⟨hnd.1, ?_⟩
      rw [hsz F List.mem_cons_self]
      have hder_nn : 0 ≤ evalDerivRe (OF_coeff qRho F) (3 / 2) :=
        tsum_nonneg fun k => by positivity
      exact rhoLoOfDual_sound hnd.2.1 hnd.2.2.1 ENNReal.toReal_nonneg hder_nn
  · have hm7 : m = 7 := by omega
    subst hm7
    have heq : rhoTable.getD 7 [] = (List.range 7).flatMap fun mL =>
        (ofRTable.getD mL []).flatMap fun ndL =>
          (wcTable.getD (6 - mL) []).map fun ndC =>
            let gw := dMulIv (ndL.v0, ndL.v1) (ndC.v0, ndC.v1)
            rhoLoOfDual 7 gw.1 gw.2 := by
      have h := hrho7
      unfold checkRhoSize7 at h
      exact beq_iff_eq.mp h
    rw [heq, canonForests_succ 6]
    refine forall₂_flatMap_range fun mL hmL => ?_
    refine forall₂_flatMap_mem (hmain mL (by omega)).2.2.2 fun L ndL hLmem hRL => ?_
    refine forall₂_map_mem (hmain (6 - mL) (by omega)).1 fun C ndC hCmem hWC => ?_
    have heqF : OF_coeff qRho (L.appendNode C) = convENN (R_coeff qRho (OF_coeff qRho L)) (wCoeff qRho C) :=
      funext fun l => OF_coeff_appendNode hq0 hq1 L C l
    have hconv := derivSummable_convENN (by norm_num) hRL.1 hWC.1
    have hgm := dMulIv_sound hRL.2.1 hRL.2.2.1 hWC.2.1 hWC.2.2.1
    have hsz7 : (L.appendNode C).size = 7 := by
      rw [PlaneForest.size_appendNode, size_of_mem_canonForests mL L hLmem, size_of_mem_canonForests (6 - mL) C hCmem]
      omega
    rw [heqF, hsz7]
    refine ⟨hconv.1, ?_⟩
    rw [hconv.2.1, hconv.2.2]
    have h0_nn : 0 ≤ (evalS (R_coeff qRho (OF_coeff qRho L)) (3 / 2)).toReal * (evalS (wCoeff qRho C) (3 / 2)).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h1_nn : 0 ≤ (evalS (R_coeff qRho (OF_coeff qRho L)) (3 / 2)).toReal * evalDerivRe (wCoeff qRho C) (3 / 2) +
        evalDerivRe (R_coeff qRho (OF_coeff qRho L)) (3 / 2) * (evalS (wCoeff qRho C) (3 / 2)).toReal := by
      have hd1 : 0 ≤ evalDerivRe (wCoeff qRho C) (3 / 2) := tsum_nonneg fun k => by positivity
      have hd2 : 0 ≤ evalDerivRe (R_coeff qRho (OF_coeff qRho L)) (3 / 2) := tsum_nonneg fun k => by positivity
      exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg hd1) (mul_nonneg hd2 ENNReal.toReal_nonneg)
    exact rhoLoOfDual_sound hgm.1 hgm.2 h0_nn h1_nn


def chunk32 {α : Type} : List α → List (List α)
  | [] => []
  | a :: t => (a :: t).take 32 :: chunk32 ((a :: t).drop 32)
termination_by l => l.length
decreasing_by
  simp_wf

lemma mem_of_mem_chunk32 {α : Type} {l : List α} {p : List α} {x : α}
    (hp : p ∈ chunk32 l) (hx : x ∈ p) : x ∈ l := by
  suffices h : ∀ n : Nat, ∀ l : List α, l.length = n → ∀ p, p ∈ chunk32 l → x ∈ p → x ∈ l from
    h l.length l rfl p hp hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen p hp hx
    cases l with
    | nil => simp [chunk32] at hp
    | cons a t =>
      rw [chunk32] at hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_of_mem_take hx
      · have hlt : ((a :: t).drop 32).length < n := by simp [← hlen]
        exact List.mem_of_mem_drop (ih _ hlt _ rfl p hp' hx)

def checkMirrorPairing (m : Nat) (rhoTable : List Int) (rhoMirTable : List Int)
    (mirLocs : List (Nat × Nat)) : Bool :=
  let pairs := (canonForests m).zip rhoTable
  let paged := chunk32 pairs
  let zipped := ((canonForests m).zip rhoMirTable).zip mirLocs
  (canonForests m).length == rhoMirTable.length &&
  (canonForests m).length == mirLocs.length &&
  zipped.all fun ((F, rm), (p, o)) =>
    p < paged.length && o < (paged.getD p []).length &&
    match (paged.getD p []).getD o ([], -1) with
    | (F', r') => (F.mirror == F') && (rm == r')

lemma checkMirrorPairing_sound {m : Nat} {P : PlaneForest → Int → Prop}
    {rhoTable rhoMirTable : List Int} {mirLocs : List (Nat × Nat)}
    (hsrc : List.Forall₂ P (canonForests m) rhoTable)
    (hchk : checkMirrorPairing m rhoTable rhoMirTable mirLocs = true) :
    List.Forall₂ (fun F rm => P F.mirror rm) (canonForests m) rhoMirTable := by
  unfold checkMirrorPairing at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen1, hlen2⟩, hall⟩
  have hmem_P : ∀ F' r', (F', r') ∈ (canonForests m).zip rhoTable → P F' r' := by
    intro F' r' hmem
    have hsrc_len := hsrc.length_eq
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    simp only [List.length_zip, hsrc_len, min_self] at hi
    rw [List.getElem_zip] at heq
    have h1 := forall₂_iff_get.mp hsrc
    have hp := h1.2 i (by omega) hi
    cases heq; exact hp
  rw [forall₂_iff_get]
  refine ⟨hlen1, fun i hi1 hi2 => ?_⟩
  let z1 := ((canonForests m).zip rhoMirTable).zip mirLocs
  have hzi : i < z1.length := by simp [z1, hlen1]; omega
  have hmem_z : z1[i] ∈ z1 := List.getElem_mem hzi
  have hi_ok := hall z1[i] hmem_z
  simp only [z1, List.getElem_zip] at hi_ok
  set paged := chunk32 ((canonForests m).zip rhoTable)
  set loc := mirLocs[i]'(by omega)
  simp only [decide_eq_true_eq] at hi_ok
  rcases hi_ok with ⟨⟨hp, ho⟩, hmatch⟩
  have hpg : paged.getD loc.1 [] = paged[loc.1] := list_getD_eq_getElem _ _ hp
  rw [hpg] at ho hmatch
  rw [list_getD_eq_getElem _ _ ho] at hmatch
  cases hget : paged[loc.1][loc.2] with
  | mk F' r' =>
    rw [hget] at hmatch
    dsimp only at hmatch
    rcases hmatch with ⟨hFm, hrm⟩
    have hin : (F', r') ∈ paged[loc.1] := by rw [← hget]; exact List.getElem_mem ho
    have hpage_mem : (F', r') ∈ (canonForests m).zip rhoTable :=
      mem_of_mem_chunk32 (List.getElem_mem hp) hin
    rw [hFm, hrm]; exact hmem_P F' r' hpage_mem

end Av1324C30aLB

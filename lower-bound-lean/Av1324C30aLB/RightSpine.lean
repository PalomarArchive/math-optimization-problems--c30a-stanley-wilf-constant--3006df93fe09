module

public import Av1324C30aLB.SpineMaps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace Av1324C30aLB

private lemma ennreal_tsum_sum {α β : Type*} (f : α ⊕ β → ENNReal) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) :=
  CompleteLattice.summable.tsum_sum CompleteLattice.summable

private lemma ennreal_tsum_add_sum {α β : Type*} (f : α → ENNReal) (g : β → ENNReal) :
    (∑' a : α, f a) + (∑' b : β, g b) = ∑' x : α ⊕ β, Sum.elim f g x :=
  (ennreal_tsum_sum (Sum.elim f g)).symm

private lemma ennreal_tsum_unique {α : Type*} [Unique α] (f : α → ENNReal) :
    (∑' a : α, f a) = f default := by
  rw [tsum_fintype, Fintype.sum_unique]


noncomputable def forestSum (t : ENNReal) : ENNReal :=
  ∑' F : PlaneForest, t ^ F.size

noncomputable def bfsTreeSum (t0 γ : ENNReal) : ENNReal :=
  ∑' t : PNode, bfsTreeWeight t0 γ t

noncomputable def bfsTailSum (t0 γ : ENNReal) : ENNReal :=
  ∑' F : PlaneForest, bfsForestTailWeight t0 γ F

noncomputable def bfsForestSum (t0 γ : ENNReal) : ENNReal :=
  ∑' F : PlaneForest, bfsForestWeight t0 γ F

def pnodeEquivForest : PNode ≃ PlaneForest where
  toFun | PNode.node C => C
  invFun C := PNode.node C
  left_inv | PNode.node _ => rfl
  right_inv _ := rfl

def forestEquivSum : PlaneForest ≃ Unit ⊕ (PNode × PlaneForest) where
  toFun
    | [] => Sum.inl ()
    | t :: ts => Sum.inr (t, ts)
  invFun
    | Sum.inl () => []
    | Sum.inr (t, ts) => t :: ts
  left_inv
    | [] => rfl
    | _ :: _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (_, _) => rfl

lemma bfsTreeSum_eq (t0 γ : ENNReal) :
    bfsTreeSum t0 γ = t0 * bfsForestSum t0 γ := by
  unfold bfsTreeSum bfsForestSum
  rw [← Equiv.tsum_eq pnodeEquivForest.symm, ← ENNReal.tsum_mul_left]
  congr 1

lemma bfsTailSum_eq (t0 γ : ENNReal) :
    bfsTailSum t0 γ = 1 + γ * bfsTreeSum t0 γ * bfsTailSum t0 γ := by
  unfold bfsTailSum bfsTreeSum
  conv_lhs => rw [← Equiv.tsum_eq forestEquivSum.symm, ennreal_tsum_sum, ennreal_tsum_unique]
  change 1 + ∑' p : PNode × PlaneForest, bfsForestTailWeight t0 γ (p.1 :: p.2) = _
  simp only [bfsForestTailWeight]
  rw [tsum_prod']
  congr 1
  conv_rhs => rw [← ENNReal.tsum_mul_left (a := γ)]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr; intro t
  dsimp only
  rw [← ENNReal.tsum_mul_left]

lemma bfsForestSum_eq (t0 γ : ENNReal) :
    bfsForestSum t0 γ = 1 + bfsTreeSum t0 γ * bfsTailSum t0 γ := by
  unfold bfsForestSum bfsTreeSum bfsTailSum
  conv_lhs => rw [← Equiv.tsum_eq forestEquivSum.symm, ennreal_tsum_sum, ennreal_tsum_unique]
  change 1 + ∑' p : PNode × PlaneForest, bfsForestWeight t0 γ (p.1 :: p.2) = _
  simp only [bfsForestWeight]
  rw [tsum_prod', ← ENNReal.tsum_mul_right]
  congr 1
  apply tsum_congr; intro t
  dsimp only
  rw [ENNReal.tsum_mul_left]

lemma bfsForestSum_one_eq_forestSum (t : ENNReal) :
    bfsForestSum t 1 = forestSum t := by
  unfold bfsForestSum forestSum
  apply tsum_congr; intro F
  exact (bfs_one_eq_pow t).2.2 F

lemma bfsTailSum_one_eq_forestSum (t : ENNReal) :
    bfsTailSum t 1 = forestSum t := by
  unfold bfsTailSum forestSum
  apply tsum_congr; intro F
  exact (bfs_one_eq_pow t).2.1 F

lemma forestSum_eq (t : ENNReal) :
    forestSum t = 1 + t * forestSum t * forestSum t := by
  have h1 := bfsForestSum_eq t 1
  rw [bfsForestSum_one_eq_forestSum, bfsTailSum_one_eq_forestSum, bfsTreeSum_eq,
      bfsForestSum_one_eq_forestSum] at h1
  exact h1

lemma one_le_bfsForestSum (t0 γ : ENNReal) : 1 ≤ bfsForestSum t0 γ := by
  rw [bfsForestSum_eq]; exact le_self_add

lemma one_le_bfsTailSum (t0 γ : ENNReal) : 1 ≤ bfsTailSum t0 γ := by
  rw [bfsTailSum_eq]; exact le_self_add

lemma one_le_forestSum (t : ENNReal) : 1 ≤ forestSum t := by
  rw [forestSum_eq]; exact le_self_add

lemma forestSum_mono {t₁ t₂ : ENNReal} (h : t₁ ≤ t₂) : forestSum t₁ ≤ forestSum t₂ := by
  unfold forestSum
  exact tsum_le_tsum fun F => pow_le_pow_left' h F.size

lemma forestSum_ge_of_quad {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hqt : q * (1 - q) ≤ t) :
    ENNReal.ofReal (1 / (1 - q)) ≤ forestSum (ENNReal.ofReal t) := by
  have hle : forestSum (ENNReal.ofReal (q * (1 - q))) ≤ forestSum (ENNReal.ofReal t) :=
    forestSum_mono (ENNReal.ofReal_le_ofReal hqt)
  refine le_trans ?_ hle
  set t0 := ENNReal.ofReal (q * (1 - q))
  by_cases htop : forestSum t0 = ⊤
  · rw [htop]; exact le_top
  · have hEq := forestSum_eq t0
    have hfin_t0 : t0 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul_ne : t0 * forestSum t0 * forestSum t0 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin_t0 htop) htop
    have hr := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_add ENNReal.one_ne_top hmul_ne, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by nlinarith)] at hr
    set f := (forestSum t0).toReal
    have hf_ge : 1 ≤ f := by
      have := ENNReal.toReal_mono htop (one_le_forestSum t0)
      simpa using this
    have hfac : (1 - q * f) * (1 - (1 - q) * f) = 0 := by nlinarith
    have hle_f : 1 / (1 - q) ≤ f := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rw [div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : ENNReal.ofReal (1 / (1 - q)) ≤ ENNReal.ofReal f := ENNReal.ofReal_le_ofReal hle_f
    rwa [ENNReal.ofReal_toReal htop] at h1

lemma bfsForestSum_ge_of_cert {t0 γ T2_lo : ℝ}
    (ht0 : 0 < t0) (hγ : 1 ≤ γ) (hT0 : 0 < T2_lo) (hgT : γ * T2_lo < 1)
    (hmid : 2 * γ * T2_lo < 1 + (γ - 1) * t0)
    (hquad : γ * T2_lo * T2_lo - (1 + (γ - 1) * t0) * T2_lo + t0 > 0) :
    ENNReal.ofReal (1 + T2_lo / (1 - γ * T2_lo)) ≤
      bfsForestSum (ENNReal.ofReal t0) (ENNReal.ofReal γ) := by
  set t0E := ENNReal.ofReal t0
  set γE := ENNReal.ofReal γ
  by_cases hFtop : bfsForestSum t0E γE = ⊤
  · rw [hFtop]; exact le_top
  · have hT_ne : bfsTreeSum t0E γE ≠ ⊤ := by
      rw [bfsTreeSum_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFtop
    have hT_pos : 0 < bfsTreeSum t0E γE := by
      rw [bfsTreeSum_eq]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht0)
        (by simpa using mul_le_mul_of_nonneg_left (one_le_bfsForestSum t0E γE) zero_le)
    have hTail_ne : bfsTailSum t0E γE ≠ ⊤ := by
      intro htop
      have hEq := bfsForestSum_eq t0E γE
      rw [htop, ENNReal.mul_top (ne_of_gt hT_pos), add_top] at hEq
      exact hFtop hEq
    have hEqT := congrArg ENNReal.toReal (bfsTreeSum_eq t0E γE)
    have hEqTail := congrArg ENNReal.toReal (bfsTailSum_eq t0E γE)
    have hEqF := congrArg ENNReal.toReal (bfsForestSum_eq t0E γE)
    have hmul_tail : γE * bfsTreeSum t0E γE * bfsTailSum t0E γE ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_ne) hTail_ne
    have hmul_F : bfsTreeSum t0E γE * bfsTailSum t0E γE ≠ ⊤ :=
      ENNReal.mul_ne_top hT_ne hTail_ne
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt ht0)] at hEqT
    rw [ENNReal.toReal_add ENNReal.one_ne_top hmul_tail, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hEqTail
    rw [ENNReal.toReal_add ENNReal.one_ne_top hmul_F, ENNReal.toReal_one, ENNReal.toReal_mul] at hEqF
    set x := (bfsTreeSum t0E γE).toReal
    set y := (bfsTailSum t0E γE).toReal
    set f := (bfsForestSum t0E γE).toReal
    have hx_nn : 0 ≤ x := ENNReal.toReal_nonneg
    have hy_ge : 1 ≤ y := by
      simpa using ENNReal.toReal_mono hTail_ne (one_le_bfsTailSum t0E γE)
    have hgx_lt : γ * x < 1 := by nlinarith
    have hpoly : γ * x * x - (1 + (γ - 1) * t0) * x + t0 = 0 := by
      have h1 : (1 - γ * x) * y = 1 := by linarith
      have h2 : (1 - γ * x) * f = 1 - γ * x + x := by
        have := congrArg ((1 - γ * x) * ·) hEqF
        nlinarith
      nlinarith
    have hT2_le_x : T2_lo ≤ x := by
      by_contra hlt
      push Not at hlt
      have hdiff : (γ * x * x - (1 + (γ - 1) * t0) * x + t0) -
          (γ * T2_lo * T2_lo - (1 + (γ - 1) * t0) * T2_lo + t0) =
          (T2_lo - x) * (1 + (γ - 1) * t0 - γ * (T2_lo + x)) := by ring
      have hpos : 0 < (T2_lo - x) * (1 + (γ - 1) * t0 - γ * (T2_lo + x)) :=
        mul_pos (by linarith) (by nlinarith)
      linarith
    have hf_eq : f = 1 + x / (1 - γ * x) := by
      have h1 : (1 - γ * x) * y = 1 := by linarith
      have hy_eq : y = 1 / (1 - γ * x) := by
        rw [eq_div_iff (by linarith)]; linarith
      rw [hEqF, hy_eq]; ring
    have hf_ge : 1 + T2_lo / (1 - γ * T2_lo) ≤ f := by
      rw [hf_eq]
      have hfrac : T2_lo / (1 - γ * T2_lo) ≤ x / (1 - γ * x) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith
    have h1 := ENNReal.ofReal_le_ofReal hf_ge
    rwa [ENNReal.ofReal_toReal hFtop] at h1

noncomputable def listBfsSum (t0 γ : ENNReal) : ℕ → ENNReal
  | 0 => 1
  | k + 1 => ∑' p : PlaneForest × { l : List PlaneForest // l.length = k },
      bfsForestWeight t0 γ p.1 * listBfsWeight t0 γ p.2.1

lemma tsum_listBfsWeight (t0 γ : ENNReal) (k : ℕ) :
    (∑' As : { l : List PlaneForest // l.length = k }, listBfsWeight t0 γ As.1) =
      (bfsForestSum t0 γ) ^ k := by
  induction k with
  | zero =>
    have hU : Unique { l : List PlaneForest // l.length = 0 } :=
      ⟨⟨⟨[], rfl⟩⟩, fun ⟨l, hl⟩ => Subtype.ext (List.eq_nil_of_length_eq_zero hl)⟩
    rw [@ennreal_tsum_unique _ hU]
    have hnil : (@default _ hU.toInhabited).1 = [] := List.eq_nil_of_length_eq_zero (@default _ hU.toInhabited).2
    rw [hnil]; simp [listBfsWeight]
  | succ k ih =>
    let e : { l : List PlaneForest // l.length = k + 1 } ≃
        PlaneForest × { l : List PlaneForest // l.length = k } :=
      { toFun := fun ⟨l, hl⟩ =>
          match l, hl with
          | A :: As, h => (A, ⟨As, by simp at h; exact h⟩)
        invFun := fun ⟨A, ⟨As, h⟩⟩ => ⟨A :: As, by simp [h]⟩
        left_inv := fun ⟨l, hl⟩ => by
          cases l with
          | nil => simp at hl
          | cons A As => rfl
        right_inv := fun ⟨A, ⟨As, h⟩⟩ => rfl }
    rw [← Equiv.tsum_eq e.symm, tsum_prod']
    have hstep : ∀ A : PlaneForest,
        (∑' b : { l : List PlaneForest // l.length = k }, listBfsWeight t0 γ (e.symm (A, b)).1) =
          bfsForestWeight t0 γ A * ∑' As : { l : List PlaneForest // l.length = k }, listBfsWeight t0 γ As.1 := by
      intro A
      change (∑' b : { l : List PlaneForest // l.length = k }, bfsForestWeight t0 γ A * listBfsWeight t0 γ b.1) = _
      rw [ENNReal.tsum_mul_left]
    simp_rw [hstep, ENNReal.tsum_mul_right, ih, pow_succ']; rfl


noncomputable def T_op (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest) : ENNReal :=
  ∑' p : Σ U : PlaneForest, { w : List Bool // Admissible U S w }, z ^ p.1.size * G p.1

lemma tsum_le_tsum_of_inj {α β : Type*} (φ : α → β) (hφ : Function.Injective φ)
    (g : α → ENNReal) (h : β → ENNReal) (hle : ∀ a, g a ≤ h (φ a)) :
    (∑' a, g a) ≤ ∑' b, h b :=
  le_trans (tsum_le_tsum hle) (tsum_comp_le_tsum_of_injective hφ h)

lemma tsum_add_tsum_le_of_disjoint {α₁ α₂ β : Type*}
    (φ₁ : α₁ → β) (φ₂ : α₂ → β)
    (h1 : Function.Injective φ₁) (h2 : Function.Injective φ₂)
    (hdisj : ∀ a₁ a₂, φ₁ a₁ ≠ φ₂ a₂)
    (g₁ : α₁ → ENNReal) (g₂ : α₂ → ENNReal) (h : β → ENNReal)
    (hle1 : ∀ a₁, g₁ a₁ ≤ h (φ₁ a₁)) (hle2 : ∀ a₂, g₂ a₂ ≤ h (φ₂ a₂)) :
    (∑' a₁, g₁ a₁) + (∑' a₂, g₂ a₂) ≤ ∑' b, h b := by
  have hinj : Function.Injective (Sum.elim φ₁ φ₂) := by
    intro x y hxy
    cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl (h1 hxy)
    · exact absurd hxy (hdisj _ _)
    · exact absurd hxy.symm (hdisj _ _)
    · exact congrArg Sum.inr (h2 hxy)
  have hle : ∀ x : α₁ ⊕ α₂, Sum.elim g₁ g₂ x ≤ h (Sum.elim φ₁ φ₂ x) := by
    rintro (a₁ | a₂)
    · exact hle1 a₁
    · exact hle2 a₂
  rw [ennreal_tsum_add_sum]
  exact tsum_le_tsum_of_inj (Sum.elim φ₁ φ₂) hinj (Sum.elim g₁ g₂) h hle

lemma T_op_eq_tsum_f (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest) :
    T_op z G S = ∑' U : PlaneForest, z ^ U.size * (f U S : ENNReal) * G U := by
  unfold T_op
  rw [tsum_sigma']
  apply tsum_congr; intro U
  set L := (allInterleavings U.size S.size).filter (fun w => decide (Admissible U S w))
  have hnd : L.Nodup := (nodup_allInterleavings U.size S.size).filter _
  have hmem : ∀ w, w ∈ L ↔ Admissible U S w := by
    intro w
    simp only [L, List.mem_filter, mem_allInterleavings, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
  let e : Fin L.length ≃ { w : List Bool // Admissible U S w } :=
    { toFun := fun i => ⟨L[i.val], (hmem _).mp (List.getElem_mem i.isLt)⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨L.idxOf w, List.idxOf_lt_length_iff.mpr ((hmem w).mpr hw)⟩
      left_inv := fun i => by
        ext; exact List.Nodup.idxOf_getElem hnd i.val i.isLt
      right_inv := fun ⟨w, hw⟩ =>
        Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem w).mpr hw))) }
  rw [← Equiv.tsum_eq e (fun _ => z ^ U.size * G U), tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (f U S : ENNReal) * (z ^ U.size * G U) = z ^ U.size * (f U S : ENNReal) * G U
  ring

lemma T_op_le_of_isLeafAdd {z : ENNReal} {G : PlaneForest → ENNReal} {S Sp : PlaneForest}
    (hadd : IsLeafAdd S Sp) : T_op z G S ≤ T_op z G Sp := by
  rcases exists_postLeafEmbed hadd with ⟨kS, hS⟩
  let φ : (Σ U : PlaneForest, { w : List Bool // Admissible U S w }) →
      (Σ U : PlaneForest, { w : List Bool // Admissible U Sp w }) := fun ⟨U, ⟨w, hw⟩⟩ =>
    let As := List.replicate (1 + safeSpineLen U S w (posFalse w kS)) ([] : PlaneForest)
    ⟨(mapAttach kS U w As).1, ⟨(mapAttach kS U w As).2,
      mapAttach_admissible hS hw (by simp [As])⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨U₁, ⟨w₁, hw₁⟩⟩ ⟨U₂, ⟨w₂, hw₂⟩⟩ heq
    have hprod : mapAttach kS U₁ w₁ (List.replicate (1 + safeSpineLen U₁ S w₁ (posFalse w₁ kS)) []) =
        mapAttach kS U₂ w₂ (List.replicate (1 + safeSpineLen U₂ S w₂ (posFalse w₂ kS)) []) := by
      have h1 : (φ ⟨U₁, ⟨w₁, hw₁⟩⟩).1 = (φ ⟨U₂, ⟨w₂, hw₂⟩⟩).1 := congrArg Sigma.fst heq
      have h2 : (φ ⟨U₁, ⟨w₁, hw₁⟩⟩).2.1 = (φ ⟨U₂, ⟨w₂, hw₂⟩⟩).2.1 :=
        congrArg (fun p : Σ U : PlaneForest, { w : List Bool // Admissible U Sp w } => p.2.1) heq
      exact Prod.ext h1 h2
    rcases mapAttach_injective hS.hk hw₁ hw₂ (by simp) (by simp) hprod with ⟨rfl, rfl, _⟩
    rfl
  refine tsum_le_tsum_of_inj φ hφ_inj _ _ ?_
  rintro ⟨U, ⟨w, hw⟩⟩
  have hU_eq : (φ ⟨U, ⟨w, hw⟩⟩).1 = U :=
    attachAtCut_replicate_nil U _ _
  rw [hU_eq]


lemma listBfsWeight_mul_pow (z μ₀ γ : ENNReal) (As : List PlaneForest) :
    z ^ totalSize As * listBfsWeight μ₀ γ As = listBfsWeight (z * μ₀) γ As := by
  have hbfs : ∀ n : ℕ,
      (∀ t : PNode, t.size ≤ n → z ^ t.size * bfsTreeWeight μ₀ γ t = bfsTreeWeight (z * μ₀) γ t) ∧
      (∀ F : PlaneForest, F.size ≤ n →
        z ^ F.size * bfsForestTailWeight μ₀ γ F = bfsForestTailWeight (z * μ₀) γ F ∧
        z ^ F.size * bfsForestWeight μ₀ γ F = bfsForestWeight (z * μ₀) γ F) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by cases t; simp at ht, fun F hF => ?_⟩
      cases F with
      | nil => simp [bfsForestTailWeight, bfsForestWeight]
      | cons t ts => cases t; simp at hF
    | succ m ih =>
      have hT : ∀ t : PNode, t.size ≤ m + 1 →
          z ^ t.size * bfsTreeWeight μ₀ γ t = bfsTreeWeight (z * μ₀) γ t := by
        rintro ⟨C⟩ ht
        simp only [PNode.size_node] at ht
        rw [PNode.size_node, pow_add, pow_one, bfsTreeWeight, bfsTreeWeight]
        have hC := (ih.2 C (by omega)).2
        calc
          z * z ^ PlaneForest.size C * (μ₀ * bfsForestWeight μ₀ γ C)
            = z * μ₀ * (z ^ PlaneForest.size C * bfsForestWeight μ₀ γ C) := by ring
          _ = z * μ₀ * bfsForestWeight (z * μ₀) γ C := by rw [hC]
      refine ⟨hT, ?_⟩
      intro F hF
      induction F with
      | nil => simp [bfsForestTailWeight, bfsForestWeight]
      | cons t ts _ =>
        rw [PlaneForest.size_cons] at hF ⊢
        have ht1 : 1 ≤ t.size := by cases t; simp
        have ht_eq := hT t (by omega)
        have hts_eq := (ih.2 ts (by omega)).1
        constructor
        · rw [bfsForestTailWeight, bfsForestTailWeight, pow_add]
          calc
            z ^ t.size * z ^ PlaneForest.size ts * (γ * bfsTreeWeight μ₀ γ t * bfsForestTailWeight μ₀ γ ts)
              = γ * (z ^ t.size * bfsTreeWeight μ₀ γ t) * (z ^ PlaneForest.size ts * bfsForestTailWeight μ₀ γ ts) := by ring
            _ = γ * bfsTreeWeight (z * μ₀) γ t * bfsForestTailWeight (z * μ₀) γ ts := by rw [ht_eq, hts_eq]
        · rw [bfsForestWeight, bfsForestWeight, pow_add]
          calc
            z ^ t.size * z ^ PlaneForest.size ts * (bfsTreeWeight μ₀ γ t * bfsForestTailWeight μ₀ γ ts)
              = (z ^ t.size * bfsTreeWeight μ₀ γ t) * (z ^ PlaneForest.size ts * bfsForestTailWeight μ₀ γ ts) := by ring
            _ = bfsTreeWeight (z * μ₀) γ t * bfsForestTailWeight (z * μ₀) γ ts := by rw [ht_eq, hts_eq]
  induction As with
  | nil => simp [listBfsWeight]
  | cons A As ih =>
    simp only [totalSize_cons, pow_add, listBfsWeight]
    calc
      z ^ A.size * z ^ totalSize As * (bfsForestWeight μ₀ γ A * listBfsWeight μ₀ γ As)
        = (z ^ A.size * bfsForestWeight μ₀ γ A) * (z ^ totalSize As * listBfsWeight μ₀ γ As) := by ring
      _ = bfsForestWeight (z * μ₀) γ A * listBfsWeight (z * μ₀) γ As := by
        rw [(hbfs A.size).2 A (le_refl _) |>.2, ih]

noncomputable def tailSum (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑' j : ℕ, a (k + j)

lemma summable_shift {a : ℕ → ℝ} (h : Summable a) (k : ℕ) : Summable (fun j => a (k + j)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k).mpr h

lemma tailSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) : 0 ≤ tailSum a k :=
  tsum_nonneg fun j => ha (k + j)

lemma tailSum_zero (a : ℕ → ℝ) : tailSum a 0 = ∑' j, a j := by
  simp [tailSum]

lemma tailSum_eq_add {a : ℕ → ℝ} (h : Summable a) (k : ℕ) :
    tailSum a k = a k + tailSum a (k + 1) := by
  unfold tailSum
  rw [(summable_shift h k).tsum_eq_zero_add]
  simp [Nat.add_assoc, Nat.add_comm 1]

lemma tailSum_ge_of_rec {a : ℕ → ℝ} {t q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a)
    (ht0 : 0 < t) (ht4 : t < 1 / 4) (_hq0 : 0 ≤ q) (hq1 : q < 1 / 2) (hqt : q * (1 - q) ≤ t)
    {k0 : ℕ} (hrec : ∀ k, k0 ≤ k → t * tailSum a k ≤ a (k + 1)) :
    ∀ k, k0 ≤ k → q * tailSum a k ≤ tailSum a (k + 1) := by
  set q_star : ℝ := (1 - Real.sqrt (1 - 4 * t)) / 2
  have hdisc : 0 < 1 - 4 * t := by linarith
  have hsq : Real.sqrt (1 - 4 * t) ^ 2 = 1 - 4 * t := Real.sq_sqrt (le_of_lt hdisc)
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * t) := Real.sqrt_pos.mpr hdisc
  have hsqrt_lt1 : Real.sqrt (1 - 4 * t) < 1 := by nlinarith
  have hqstar_pos : 0 < q_star := by dsimp [q_star]; linarith
  have hqstar_lt : q_star < 1 / 2 := by dsimp [q_star]; linarith
  have hqstar_eq : q_star * (1 - q_star) = t := by dsimp [q_star]; nlinarith
  have hq_le_qstar : q ≤ q_star := by nlinarith
  let r : ℕ → ℝ := Nat.rec 0 (fun _ prev => t / (1 - prev))
  have hr_bnd : ∀ n, 0 ≤ r n ∧ r n ≤ q_star := by
    intro n
    induction n with
    | zero => exact ⟨le_refl 0, le_of_lt hqstar_pos⟩
    | succ n ih =>
      show 0 ≤ t / (1 - r n) ∧ t / (1 - r n) ≤ q_star
      refine ⟨div_nonneg (le_of_lt ht0) (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  have hr_mono : Monotone r := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact (hr_bnd 1).1
    | succ n ih =>
      show t / (1 - r n) ≤ t / (1 - r (n + 1))
      rw [div_le_div_iff₀ (by have := (hr_bnd n).2; linarith) (by have := (hr_bnd (n + 1)).2; linarith)]
      have := (hr_bnd n).2; have := (hr_bnd (n + 1)).2
      nlinarith
  have hr_tail : ∀ n k, k0 ≤ k → r n * tailSum a k ≤ tailSum a (k + 1) := by
    intro n
    induction n with
    | zero => intro k _; simp [r]; exact tailSum_nonneg ha (k + 1)
    | succ n ih =>
      intro k hk
      show t / (1 - r n) * tailSum a k ≤ tailSum a (k + 1)
      have h1 : tailSum a (k + 1) = a (k + 1) + tailSum a (k + 2) := tailSum_eq_add hsum (k + 1)
      have h2 := hrec k hk
      have h3 := ih (k + 1) (by omega)
      have hden : 0 < 1 - r n := by have := (hr_bnd n).2; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
  have hbdd : BddAbove (Set.range r) := ⟨q_star, by rintro _ ⟨n, rfl⟩; exact (hr_bnd n).2⟩
  set L : ℝ := ⨆ n, r n
  have hL_tend : Filter.Tendsto r Filter.atTop (nhds L) := tendsto_atTop_ciSup hr_mono hbdd
  have hL_le : L ≤ q_star := ciSup_le fun n => (hr_bnd n).2
  have hL_nn : 0 ≤ L := le_ciSup_of_le hbdd 0 (le_refl 0)
  have hL_eq : L * (1 - L) = t := by
    have hsucc : Filter.Tendsto (fun n => r (n + 1)) Filter.atTop (nhds L) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hL_tend
    have hprod : Filter.Tendsto (fun n => r (n + 1) * (1 - r n)) Filter.atTop (nhds (L * (1 - L))) :=
      hsucc.mul (tendsto_const_nhds.sub hL_tend)
    have hconst : (fun n => r (n + 1) * (1 - r n)) = fun _ => t := by
      funext n
      show t / (1 - r n) * (1 - r n) = t
      have hne : 1 - r n ≠ 0 := by have := (hr_bnd n).2; linarith
      exact div_mul_cancel₀ t hne
    rw [hconst] at hprod
    exact tendsto_nhds_unique hprod tendsto_const_nhds
  have hL_ge_qstar : q_star ≤ L := by nlinarith
  intro k hk
  have hlim : L * tailSum a k ≤ tailSum a (k + 1) := by
    have h1 : Filter.Tendsto (fun n => r n * tailSum a k) Filter.atTop (nhds (L * tailSum a k)) :=
      hL_tend.mul_const _
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n => hr_tail n k hk)
  have hnn := tailSum_nonneg ha k
  nlinarith

lemma tailSum_pow_ge {a : ℕ → ℝ} {q : ℝ} {k0 : ℕ}
    (_ha : ∀ k, 0 ≤ a k) (hq0 : 0 ≤ q)
    (hstep : ∀ k, k0 ≤ k → q * tailSum a k ≤ tailSum a (k + 1)) :
    ∀ m : ℕ, q ^ m * tailSum a k0 ≤ tailSum a (k0 + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    calc
      q * (q ^ m * tailSum a k0) ≤ q * tailSum a (k0 + m) := mul_le_mul_of_nonneg_left ih hq0
      _ ≤ tailSum a (k0 + m + 1) := hstep (k0 + m) (by omega)

lemma weighted_sum_ge_abel {a : ℕ → ℝ} {Φ : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hΦ_gt : 1 < Φ)
    (hsumΦ : Summable (fun k => Φ ^ (k + 1) * a k)) :
    Summable a ∧ Summable (fun k => Φ ^ k * tailSum a (k + 1)) ∧
    ∑' k, Φ ^ (k + 1) * a k = Φ * (∑' k, a k) + (Φ - 1) * Φ * (∑' k, Φ ^ k * tailSum a (k + 1)) := by
  have hΦ : 1 ≤ Φ := le_of_lt hΦ_gt
  have hsum_a : Summable a := by
    refine Summable.of_nonneg_of_le ha (fun k => ?_) hsumΦ
    have h1 : 1 ≤ Φ ^ (k + 1) := one_le_pow₀ hΦ
    nlinarith [ha k]
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, Φ ^ (k + 1) * a k) + Φ ^ (N + 1) * tailSum a N =
        Φ * tailSum a 0 + (Φ - 1) * Φ * (∑ k ∈ Finset.range N, Φ ^ k * tailSum a (k + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep := tailSum_eq_add hsum_a N
      have hpow1 : Φ ^ (N + 1 + 1) = Φ * Φ ^ (N + 1) := by rw [pow_succ']
      have hpow2 : Φ ^ (N + 1) = Φ * Φ ^ N := by rw [pow_succ']
      have hdiff : Φ ^ (N + 1) * a N + Φ ^ (N + 1 + 1) * tailSum a (N + 1) - Φ ^ (N + 1) * tailSum a N =
          (Φ - 1) * Φ * (Φ ^ N * tailSum a (N + 1)) := by
        rw [hstep, hpow1, hpow2]; ring
      linarith only [ih, hdiff]
  have htail_bound : ∀ N : ℕ, Φ ^ (N + 1) * tailSum a N ≤ ∑' j, Φ ^ (N + j + 1) * a (N + j) := by
    intro N
    unfold tailSum
    rw [← tsum_mul_left]
    have hs1 : Summable (fun j => Φ ^ (N + 1) * a (N + j)) := (summable_shift hsum_a N).mul_left _
    have hs2 : Summable (fun j => Φ ^ (N + j + 1) * a (N + j)) := summable_shift hsumΦ N
    exact hs1.tsum_le_tsum (fun j => by
      have hp : Φ ^ (N + 1) ≤ Φ ^ (N + j + 1) := pow_le_pow_right₀ hΦ (by omega)
      exact mul_le_mul_of_nonneg_right hp (ha (N + j))) hs2
  have htail_lim : Filter.Tendsto (fun N => Φ ^ (N + 1) * tailSum a N) Filter.atTop (nhds 0) := by
    have hrem : Filter.Tendsto (fun N => ∑' j, Φ ^ (N + j + 1) * a (N + j)) Filter.atTop (nhds 0) := by
      have h1 : ∀ N, (∑' j, Φ ^ (N + j + 1) * a (N + j)) =
          (∑' k, Φ ^ (k + 1) * a k) - (∑ k ∈ Finset.range N, Φ ^ (k + 1) * a k) := by
        intro N
        have hs := hsumΦ.sum_add_tsum_nat_add N
        have hEq : (∑' j, Φ ^ (j + N + 1) * a (j + N)) = ∑' j, Φ ^ (N + j + 1) * a (N + j) := by
          apply tsum_congr; intro j; simp [Nat.add_comm]
        linarith
      simp_rw [h1]
      have hlim := hsumΦ.hasSum.tendsto_sum_nat
      have hsub := (tendsto_const_nhds (x := ∑' k, Φ ^ (k + 1) * a k)).sub hlim
      rw [sub_self] at hsub
      exact hsub
    exact squeeze_zero (fun N => mul_nonneg (pow_nonneg (by linarith) _) (tailSum_nonneg ha N)) htail_bound hrem
  have hsum_tail : Summable (fun k => Φ ^ k * tailSum a (k + 1)) := by
    refine summable_of_sum_range_le (fun k => mul_nonneg (pow_nonneg (by linarith) _) (tailSum_nonneg ha _))
      (c := (∑' k, Φ ^ (k + 1) * a k) / ((Φ - 1) * Φ)) fun N => ?_
    have h1 := htele N
    have hnn2 : 0 ≤ Φ * tailSum a 0 := mul_nonneg (by linarith) (tailSum_nonneg ha 0)
    have hle2 : (∑ k ∈ Finset.range N, Φ ^ (k + 1) * a k) + Φ ^ (N + 1) * tailSum a N ≤
        ∑' k, Φ ^ (k + 1) * a k := by
      have hrem_eq : (∑ k ∈ Finset.range N, Φ ^ (k + 1) * a k) + (∑' j, Φ ^ (N + j + 1) * a (N + j)) =
          ∑' k, Φ ^ (k + 1) * a k := by
        have hs := hsumΦ.sum_add_tsum_nat_add N
        have hEq : (∑' j, Φ ^ (j + N + 1) * a (j + N)) = ∑' j, Φ ^ (N + j + 1) * a (N + j) := by
          apply tsum_congr; intro j; simp [Nat.add_comm]
        linarith
      linarith [htail_bound N]
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  refine ⟨hsum_a, hsum_tail, ?_⟩
  have hL : Filter.Tendsto (fun N => (∑ k ∈ Finset.range N, Φ ^ (k + 1) * a k) + Φ ^ (N + 1) * tailSum a N)
      Filter.atTop (nhds ((∑' k, Φ ^ (k + 1) * a k) + 0)) :=
    hsumΦ.hasSum.tendsto_sum_nat.add htail_lim
  have hR : Filter.Tendsto (fun N => Φ * tailSum a 0 + (Φ - 1) * Φ * (∑ k ∈ Finset.range N, Φ ^ k * tailSum a (k + 1)))
      Filter.atTop (nhds (Φ * tailSum a 0 + (Φ - 1) * Φ * (∑' k, Φ ^ k * tailSum a (k + 1)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_tail.hasSum.tendsto_sum_nat)
  have hEq := tendsto_nhds_unique (by simpa only [htele] using hL) hR
  simpa [tailSum_zero] using hEq

lemma sum_range_succ_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) ^ 2 * (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * r ^ j) =
      1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma tendsto_sum_range_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun N => ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * r ^ j)
      Filter.atTop (nhds (1 / (1 - r) ^ 2)) := by
  have hden : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h_eq : ∀ N, (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * r ^ j) =
      (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2 := by
    intro N; rw [eq_div_iff hden, mul_comm]; exact sum_range_succ_mul_pow r N
  simp_rw [h_eq]
  have hlim1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) Filter.atTop (nhds 0) := by
    simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have hlim0 : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim_a : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) Filter.atTop (nhds 0) := by
    have : (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) = fun N : ℕ => (N : ℝ) * r ^ N + r ^ N := by
      funext N; push_cast; ring
    rw [this]; simpa using hlim1.add hlim0
  have hlim_b : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) Filter.atTop (nhds 0) := by
    have : (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) = fun N : ℕ => ((N : ℝ) * r ^ N) * r := by
      funext N; rw [pow_succ]; ring
    rw [this]; simpa using hlim1.mul_const r
  have hnum : Filter.Tendsto (fun N : ℕ => 1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1))
      Filter.atTop (nhds (1 - 0 + 0)) :=
    (tendsto_const_nhds.sub hlim_a).add hlim_b
  simpa using hnum.div_const ((1 - r) ^ 2)

lemma psi0_real_bound {a : ℕ → ℝ} {t q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (ht0 : 0 < t) (ht4 : t < 1 / 4)
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqt : q * (1 - q) ≤ t)
    (hsumΦ : Summable (fun k => (1 / (1 - q)) ^ (k + 1) * a k))
    (hrec : ∀ k, t * tailSum a k ≤ a (k + 1)) :
    ((1 - q) / (1 - 2 * q)) * (∑' k, a k) ≤ ∑' k, (1 / (1 - q)) ^ (k + 1) * a k := by
  set Φ : ℝ := 1 / (1 - q)
  have hΦ_gt : 1 < Φ := by dsimp [Φ]; rw [one_lt_div (by linarith)]; linarith
  rcases weighted_sum_ge_abel ha hΦ_gt hsumΦ with ⟨hsum_a, hsum_tail, habel⟩
  have hstep := tailSum_ge_of_rec ha hsum_a ht0 ht4 (le_of_lt hq0) hq1 hqt (k0 := 0) (fun k _ => hrec k)
  have hpow : ∀ k, q ^ (k + 1) * (∑' j, a j) ≤ tailSum a (k + 1) := by
    intro k
    simpa [tailSum_zero, Nat.zero_add] using tailSum_pow_ge ha (le_of_lt hq0) hstep (k + 1)
  have hqΦ_lt : q * Φ < 1 := by
    dsimp [Φ]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hqΦ_nn : 0 ≤ q * Φ := mul_nonneg (le_of_lt hq0) (by linarith)
  have hgeom : Summable (fun k : ℕ => (q * Φ) ^ k * (q * ∑' j, a j)) :=
    (summable_geometric_of_lt_one hqΦ_nn hqΦ_lt).mul_right _
  have hS_ge : (q / (1 - q * Φ)) * (∑' j, a j) ≤ ∑' k, Φ ^ k * tailSum a (k + 1) := by
    have hle : ∀ k, (q * Φ) ^ k * (q * ∑' j, a j) ≤ Φ ^ k * tailSum a (k + 1) := by
      intro k
      calc
        (q * Φ) ^ k * (q * ∑' j, a j) = Φ ^ k * (q ^ (k + 1) * ∑' j, a j) := by rw [mul_pow, pow_succ]; ring
        _ ≤ Φ ^ k * tailSum a (k + 1) := mul_le_mul_of_nonneg_left (hpow k) (pow_nonneg (by linarith) _)
    have h1 := hgeom.tsum_le_tsum hle hsum_tail
    rw [tsum_mul_right, tsum_geometric_of_lt_one hqΦ_nn hqΦ_lt] at h1
    have hEq : (1 - q * Φ)⁻¹ * (q * ∑' j, a j) = (q / (1 - q * Φ)) * (∑' j, a j) := by ring
    linarith
  rw [habel]
  have h1mq_ne : 1 - q ≠ 0 := by linarith
  have h1m2q_ne : 1 - 2 * q ≠ 0 := by linarith
  have hdiv_ne : (1 - 2 * q) / (1 - q) ≠ 0 := div_ne_zero h1m2q_ne h1mq_ne
  have hΦ_m1 : Φ - 1 = q / (1 - q) := by dsimp [Φ]; field_simp; ring
  have h1mqΦ : 1 - q * Φ = (1 - 2 * q) / (1 - q) := by dsimp [Φ]; field_simp; ring
  have hqdiv : q / (1 - q * Φ) = q * (1 - q) / (1 - 2 * q) := by
    rw [h1mqΦ, div_div_eq_mul_div]
  have hcoeff : Φ + (Φ - 1) * Φ * (q / (1 - q * Φ)) = (1 - q) / (1 - 2 * q) := by
    rw [hΦ_m1, hqdiv]; dsimp [Φ]
    apply mul_right_cancel₀ (mul_ne_zero h1mq_ne h1m2q_ne)
    have ha : 1 / (1 - q) * ((1 - q) * (1 - 2 * q)) = 1 - 2 * q := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ h1mq_ne, one_mul]
    have hb : q / (1 - q) * (1 / (1 - q)) * (q * (1 - q) / (1 - 2 * q)) * ((1 - q) * (1 - 2 * q)) = q ^ 2 := by
      rw [div_eq_mul_inv, one_div, div_eq_mul_inv]
      have hre : q * (1 - q)⁻¹ * (1 - q)⁻¹ * (q * (1 - q) * (1 - 2 * q)⁻¹) * ((1 - q) * (1 - 2 * q)) =
          q ^ 2 * ((1 - q)⁻¹ * (1 - q)) * ((1 - q)⁻¹ * (1 - q)) * ((1 - 2 * q)⁻¹ * (1 - 2 * q)) := by ring
      rw [hre, inv_mul_cancel₀ h1mq_ne, inv_mul_cancel₀ h1m2q_ne]; ring
    have hc : (1 - q) / (1 - 2 * q) * ((1 - q) * (1 - 2 * q)) = (1 - q) ^ 2 := by
      rw [div_eq_mul_inv]
      have hre : (1 - q) * (1 - 2 * q)⁻¹ * ((1 - q) * (1 - 2 * q)) =
          (1 - q) ^ 2 * ((1 - 2 * q)⁻¹ * (1 - 2 * q)) := by ring
      rw [hre, inv_mul_cancel₀ h1m2q_ne, mul_one]
    rw [add_mul, ha, hb, hc]; ring
  have hΦ_fac_nn : 0 ≤ (Φ - 1) * Φ := mul_nonneg (by linarith only [hΦ_gt]) (by linarith only [hΦ_gt])
  have hmul := mul_le_mul_of_nonneg_left hS_ge hΦ_fac_nn
  have hexp : (Φ + (Φ - 1) * Φ * (q / (1 - q * Φ))) * ∑' j, a j =
      Φ * ∑' k, a k + (Φ - 1) * Φ * (q / (1 - q * Φ) * ∑' j, a j) := by ring
  rw [← hcoeff, hexp]
  linarith only [hmul]

private lemma psi1_S2_bound {a b : ℕ → ℝ} {q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hq0 : 0 < q) (hq4 : q < 1 / 4)
    (hsum_b : Summable b)
    (hsum_tA : Summable (fun k => (1 / (1 - q)) ^ k * tailSum a (k + 1)))
    (hsum_tB : Summable (fun k => (1 / (1 - q)) ^ k * tailSum b (k + 1)))
    (hsum_tB2 : Summable (fun k => (1 / (1 - q)) ^ k * tailSum b (k + 2)))
    (hsum_b1 : Summable (fun k => (1 / (1 - q)) ^ k * b (k + 1)))
    (hpowA : ∀ k, q ^ (k + 1) * tailSum a 0 ≤ tailSum a (k + 1))
    (hrecB : ∀ k, q * (1 - q) * (tailSum a (k + 1) + tailSum b (k + 1)) ≤ b (k + 2)) :
    q * (1 - q) * tailSum b 1 +
      q * (1 - q) * q * tailSum a 0 * (1 / (1 - q * (1 / (1 - q))) ^ 2) ≤
      (1 - 2 * q) * ∑' k, (1 / (1 - q)) ^ k * tailSum b (k + 2) := by
  set z : ℝ := q * (1 - q)
  set Φ : ℝ := 1 / (1 - q)
  set W_A : ℝ := tailSum a 0
  set B_ge1 : ℝ := tailSum b 1
  set S_2 : ℝ := ∑' k, Φ ^ k * tailSum b (k + 2)
  have hz0 : 0 < z := mul_pos hq0 (by linarith)
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1m2q_pos : 0 < 1 - 2 * q := by linarith
  have hΦ_gt : 1 < Φ := by dsimp [Φ]; rw [one_lt_div h1mq_pos]; linarith
  have hqΦ_lt : q * Φ < 1 := by dsimp [Φ]; rw [mul_one_div, div_lt_one h1mq_pos]; linarith
  have hqΦ_nn : 0 ≤ q * Φ := mul_nonneg (le_of_lt hq0) (by linarith)
  have hS2_bound_N : ∀ N : ℕ, 1 ≤ N →
      q * (1 - q) * B_ge1 + z * q * W_A * (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (q * Φ) ^ j) ≤
        (1 - 2 * q) * S_2 + q * (Φ ^ (N - 1) * tailSum b (N - 1 + 2)) := by
    intro N hN
    let cN : ℕ → ℝ := fun j => ((min (j + 1) N : ℕ) : ℝ) * Φ ^ j
    have hcN_nn : ∀ j, 0 ≤ cN j := fun j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    have hcN_le : ∀ j, cN j ≤ (N : ℝ) * Φ ^ j := fun j =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_right (j + 1) N) (pow_nonneg (by linarith) _)
    have hsum_cb : Summable (fun j => cN j * b (j + 2)) := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hcN_nn j) (hb (j + 2))) (fun j => ?_)
        (((summable_nat_add_iff 1).mpr hsum_b1).mul_left ((N : ℝ) / Φ))
      have h1 := mul_le_mul_of_nonneg_right (hcN_le j) (hb (j + 2))
      have h2 : (N : ℝ) / Φ * (Φ ^ (j + 1) * b (j + 1 + 1)) = (N : ℝ) * Φ ^ j * b (j + 2) := by
        rw [pow_succ']; field_simp [show Φ ≠ 0 by linarith]
      linarith
    have hsum_ctB2 : Summable (fun j => cN j * tailSum b (j + 2)) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (hcN_nn j) (tailSum_nonneg hb _))
        (fun j => by
          have := mul_le_mul_of_nonneg_right (hcN_le j) (tailSum_nonneg hb (j + 2))
          simpa [mul_assoc] using this) (hsum_tB2.mul_left (N : ℝ))
    have htele_c : ∀ M : ℕ, N ≤ M →
        (∑ j ∈ Finset.range M, cN j * b (j + 2)) + cN (M - 1) * tailSum b (M + 2) =
          (1 - q) * (∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2)) +
          q * (∑ j ∈ Finset.range M, cN j * tailSum b (j + 2)) := by
      intro M hNM
      have hall : ∀ M : ℕ, 1 ≤ M →
          (∑ j ∈ Finset.range M, cN j * b (j + 2)) + cN (M - 1) * tailSum b (M + 2) =
            (1 - q) * (∑ j ∈ Finset.range (min M N), Φ ^ j * tailSum b (j + 2)) +
            q * (∑ j ∈ Finset.range M, cN j * tailSum b (j + 2)) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          cases M with
          | zero =>
            simp only [Nat.min_eq_left hN, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul,
              cN, zero_add, Nat.cast_one]
            have := tailSum_eq_add hsum_b 2
            linarith only [this]
          | succ M' =>
            have hih := ih (by omega)
            rw [Finset.sum_range_succ (n := M' + 1), Finset.sum_range_succ (n := M' + 1)]
            have hstep : tailSum b (M' + 1 + 2) = b (M' + 1 + 2) + tailSum b (M' + 1 + 1 + 2) := by
              simpa [Nat.add_assoc] using tailSum_eq_add hsum_b (M' + 3)
            have hΦ_eq : Φ * (1 - q) = 1 := by dsimp [Φ]; field_simp [ne_of_gt h1mq_pos]
            have hpow : Φ ^ (M' + 1) = Φ * Φ ^ M' := by rw [pow_succ']
            by_cases hlt : M' + 1 < N
            · have hmin1 : min (M' + 1) N = M' + 1 := Nat.min_eq_left (by omega)
              have hmin2 : min (M' + 1 + 1) N = M' + 2 := Nat.min_eq_left (by omega)
              rw [hmin1] at hih; rw [hmin2]
              have hc1 : cN M' = ((M' + 1 : ℕ) : ℝ) * Φ ^ M' := by
                dsimp [cN]; rw [Nat.min_eq_left (by omega)]
              have hc2 : cN (M' + 1) = ((M' + 2 : ℕ) : ℝ) * Φ ^ (M' + 1) := by
                dsimp [cN]; rw [Nat.min_eq_left (by omega)]
              have hdiff : cN (M' + 1) - cN M' = (1 - q) * Φ ^ (M' + 1) + q * cN (M' + 1) := by
                rw [hc1, hc2, hpow]; push_cast
                have hzero : ((M' : ℝ) + 2) * (Φ * Φ ^ M') - ((M' : ℝ) + 1) * Φ ^ M' -
                    ((1 - q) * (Φ * Φ ^ M') + q * (((M' : ℝ) + 2) * (Φ * Φ ^ M'))) =
                    ((M' : ℝ) + 1) * Φ ^ M' * (Φ * (1 - q) - 1) := by ring
                rw [hΦ_eq, sub_self, mul_zero] at hzero
                linarith only [hzero]
              simp only [Nat.add_sub_cancel] at hih ⊢
              have halg : (∑ j ∈ Finset.range (M' + 1), cN j * b (j + 2)) + cN (M' + 1) * b (M' + 1 + 2) +
                  cN (M' + 1) * tailSum b (M' + 1 + 1 + 2) =
                  ((∑ j ∈ Finset.range (M' + 1), cN j * b (j + 2)) + cN M' * tailSum b (M' + 1 + 2)) +
                  (cN (M' + 1) - cN M') * tailSum b (M' + 1 + 2) := by rw [hstep]; ring
              rw [halg, hih, hdiff, Finset.sum_range_succ (fun j => Φ ^ j * tailSum b (j + 2)) (M' + 1)]; ring
            · have hmin1 : min (M' + 1) N = N := Nat.min_eq_right (by omega)
              have hmin2 : min (M' + 1 + 1) N = N := Nat.min_eq_right (by omega)
              rw [hmin1] at hih; rw [hmin2]
              have hc1 : cN M' = (N : ℝ) * Φ ^ M' := by
                dsimp [cN]; rw [Nat.min_eq_right (by omega)]
              have hc2 : cN (M' + 1) = (N : ℝ) * Φ ^ (M' + 1) := by
                dsimp [cN]; rw [Nat.min_eq_right (by omega)]
              have hdiff : cN (M' + 1) - cN M' = q * cN (M' + 1) := by
                rw [hc1, hc2, hpow]
                have hzero : (N : ℝ) * (Φ * Φ ^ M') - (N : ℝ) * Φ ^ M' - q * ((N : ℝ) * (Φ * Φ ^ M')) =
                    (N : ℝ) * Φ ^ M' * (Φ * (1 - q) - 1) := by ring
                rw [hΦ_eq, sub_self, mul_zero] at hzero
                linarith only [hzero]
              simp only [Nat.add_sub_cancel] at hih ⊢
              have halg : (∑ j ∈ Finset.range (M' + 1), cN j * b (j + 2)) + cN (M' + 1) * b (M' + 1 + 2) +
                  cN (M' + 1) * tailSum b (M' + 1 + 1 + 2) =
                  ((∑ j ∈ Finset.range (M' + 1), cN j * b (j + 2)) + cN M' * tailSum b (M' + 1 + 2)) +
                  (cN (M' + 1) - cN M') * tailSum b (M' + 1 + 2) := by rw [hstep]; ring
              rw [halg, hih, hdiff]; ring
      simpa [Nat.min_eq_right hNM] using hall M (by omega)
    have hrem_zero : Filter.Tendsto (fun M => cN (M - 1) * tailSum b (M + 2)) Filter.atTop (nhds 0) := by
      have hterm0 : Filter.Tendsto (fun M => Φ ^ M * tailSum b (M + 2)) Filter.atTop (nhds 0) :=
        hsum_tB2.tendsto_atTop_zero
      have hle_rem : ∀ M, cN (M - 1) * tailSum b (M + 2) ≤ (N : ℝ) * (Φ ^ M * tailSum b (M + 2)) := by
        intro M
        have h1 := hcN_le (M - 1)
        have hp : Φ ^ (M - 1) ≤ Φ ^ M := pow_le_pow_right₀ (le_of_lt hΦ_gt) (Nat.sub_le M 1)
        have hnn := tailSum_nonneg hb (M + 2)
        calc
          cN (M - 1) * tailSum b (M + 2)
            ≤ ((N : ℝ) * Φ ^ (M - 1)) * tailSum b (M + 2) := mul_le_mul_of_nonneg_right h1 hnn
          _ ≤ ((N : ℝ) * Φ ^ M) * tailSum b (M + 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)) hnn
          _ = (N : ℝ) * (Φ ^ M * tailSum b (M + 2)) := mul_assoc _ _ _
      exact squeeze_zero (fun M => mul_nonneg (hcN_nn _) (tailSum_nonneg hb _)) hle_rem
        (by simpa using hterm0.const_mul (N : ℝ))
    have hLHS_c : ∑' j, cN j * b (j + 2) =
        (1 - q) * (∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2)) +
        q * (∑' j, cN j * tailSum b (j + 2)) := by
      have hL : Filter.Tendsto (fun M => (∑ j ∈ Finset.range M, cN j * b (j + 2)) + cN (M - 1) * tailSum b (M + 2))
          Filter.atTop (nhds ((∑' j, cN j * b (j + 2)) + 0)) :=
        hsum_cb.hasSum.tendsto_sum_nat.add hrem_zero
      have hR : Filter.Tendsto (fun M => (1 - q) * (∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2)) +
            q * (∑ j ∈ Finset.range M, cN j * tailSum b (j + 2)))
          Filter.atTop (nhds ((1 - q) * (∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2)) +
            q * (∑' j, cN j * tailSum b (j + 2)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_ctB2.hasSum.tendsto_sum_nat)
      have hEv : (fun M => (∑ j ∈ Finset.range M, cN j * b (j + 2)) + cN (M - 1) * tailSum b (M + 2)) =ᶠ[Filter.atTop]
          (fun M => (1 - q) * (∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2)) +
            q * (∑ j ∈ Finset.range M, cN j * tailSum b (j + 2))) :=
        Filter.eventually_atTop.mpr ⟨N, fun M hNM => htele_c M hNM⟩
      simpa using tendsto_nhds_unique (hL.congr' hEv) hR
    have hsum_cA : Summable (fun j => z * (cN j * tailSum a (j + 1))) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (le_of_lt hz0) (mul_nonneg (hcN_nn j) (tailSum_nonneg ha _)))
        (fun j => by
          have := mul_le_mul_of_nonneg_right (hcN_le j) (tailSum_nonneg ha (j + 1))
          have := mul_le_mul_of_nonneg_left this (le_of_lt hz0)
          linarith) ((hsum_tA.mul_left (N : ℝ)).mul_left z)
    have hsum_cB : Summable (fun j => z * (cN j * tailSum b (j + 1))) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (le_of_lt hz0) (mul_nonneg (hcN_nn j) (tailSum_nonneg hb _)))
        (fun j => by
          have := mul_le_mul_of_nonneg_right (hcN_le j) (tailSum_nonneg hb (j + 1))
          have := mul_le_mul_of_nonneg_left this (le_of_lt hz0)
          linarith) ((hsum_tB.mul_left (N : ℝ)).mul_left z)
    have hge_cb : (∑' j, z * (cN j * tailSum a (j + 1))) + (∑' j, z * (cN j * tailSum b (j + 1))) ≤
        ∑' j, cN j * b (j + 2) := by
      rw [← hsum_cA.tsum_add hsum_cB]
      refine (hsum_cA.add hsum_cB).tsum_le_tsum (fun j => ?_) hsum_cb
      have := mul_le_mul_of_nonneg_left (hrecB j) (hcN_nn j)
      linarith
    have hsum_cB_eq : q * (1 - q) * B_ge1 + q * (∑ k ∈ Finset.range (N - 1), Φ ^ k * tailSum b (k + 2)) +
        q * (∑' k, cN k * tailSum b (k + 2)) ≤ ∑' j, z * (cN j * tailSum b (j + 1)) := by
      rw [hsum_cB.tsum_eq_zero_add]
      have h0 : z * (cN 0 * tailSum b (0 + 1)) = q * (1 - q) * B_ge1 := by
        dsimp [cN, z, B_ge1]; rw [Nat.min_eq_left hN]; simp
      rw [h0]
      have hsum_shift : Summable (fun k => z * (cN (k + 1) * tailSum b (k + 1 + 1))) :=
        (summable_nat_add_iff 1).mpr hsum_cB
      have hsum_ind : Summable (fun k => (if k < N - 1 then q * (Φ ^ k * tailSum b (k + 2)) else 0) +
          q * (cN k * tailSum b (k + 2))) := by
        refine Summable.add ?_ (hsum_ctB2.mul_left q)
        exact summable_of_ne_finset_zero (s := Finset.range (N - 1)) fun k hk => by
          rw [Finset.mem_range] at hk; simp [hk]
      have hpt : ∀ k, (if k < N - 1 then q * (Φ ^ k * tailSum b (k + 2)) else 0) +
          q * (cN k * tailSum b (k + 2)) ≤ z * (cN (k + 1) * tailSum b (k + 1 + 1)) := by
        intro k
        have h1 : z * Φ ^ (k + 1) = q * Φ ^ k := by rw [pow_succ']; dsimp [z, Φ]; field_simp [ne_of_gt h1mq_pos]
        have h2 : z * (cN (k + 1) * tailSum b (k + 1 + 1)) =
            q * (((min (k + 2) N : ℕ) : ℝ) * Φ ^ k * tailSum b (k + 2)) := by
          dsimp [cN]
          have : z * (((min (k + 1 + 1) N : ℕ) : ℝ) * Φ ^ (k + 1) * tailSum b (k + 1 + 1)) =
              ((min (k + 2) N : ℕ) : ℝ) * (z * Φ ^ (k + 1)) * tailSum b (k + 2) := by ring
          rw [this, h1]; ring
        rw [h2]
        by_cases hk : k < N - 1
        · simp only [hk, ↓reduceIte]
          have hm1 : min (k + 2) N = k + 2 := Nat.min_eq_left (by omega)
          have hm0 : min (k + 1) N = k + 1 := Nat.min_eq_left (by omega)
          dsimp [cN]; rw [hm1, hm0]; push_cast; exact le_of_eq (by ring)
        · simp only [hk, ↓reduceIte, zero_add]
          have hm1 : min (k + 2) N = N := Nat.min_eq_right (by omega)
          have hm0 : min (k + 1) N = N := Nat.min_eq_right (by omega)
          dsimp [cN]; rw [hm1, hm0]
      have hle := hsum_ind.tsum_le_tsum hpt hsum_shift
      have hsum_fin : ∑' k, (if k < N - 1 then q * (Φ ^ k * tailSum b (k + 2)) else 0) =
          q * ∑ k ∈ Finset.range (N - 1), Φ ^ k * tailSum b (k + 2) := by
        rw [tsum_eq_sum (s := Finset.range (N - 1)) (fun k hk => by rw [Finset.mem_range] at hk; simp [hk])]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_range] at hk; simp [hk]
      rw [Summable.tsum_add (summable_of_ne_finset_zero (s := Finset.range (N - 1)) fun k hk => by rw [Finset.mem_range] at hk; simp [hk]) (hsum_ctB2.mul_left q),
          hsum_fin, tsum_mul_left] at hle
      linarith
    have hsum_cA_ge : z * q * W_A * (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (q * Φ) ^ j) ≤
        ∑' j, z * (cN j * tailSum a (j + 1)) := by
      have hfin := hsum_cA.sum_le_tsum (Finset.range N) (fun j _ =>
        mul_nonneg (le_of_lt hz0) (mul_nonneg (hcN_nn j) (tailSum_nonneg ha _)))
      refine le_trans ?_ hfin
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      rw [Finset.mem_range] at hj
      have hm : min (j + 1) N = j + 1 := Nat.min_eq_left (by omega)
      dsimp [cN]; rw [hm]
      have h1 := hpowA j
      have hcoeff : z * q * W_A * (((j + 1 : ℕ) : ℝ) * (q * Φ) ^ j) =
          z * (((j + 1 : ℕ) : ℝ) * Φ ^ j * (q ^ (j + 1) * W_A)) := by
        rw [mul_pow, pow_succ]; ring
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)))
        (le_of_lt hz0)
    have hsplit_N : ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) =
        (∑ k ∈ Finset.range (N - 1), Φ ^ k * tailSum b (k + 2)) + Φ ^ (N - 1) * tailSum b (N - 1 + 2) := by
      have hN_eq : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN_eq]
      exact Finset.sum_range_succ (fun j => Φ ^ j * tailSum b (j + 2)) (N - 1)
    have hle_S2 : ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) ≤ S_2 :=
      hsum_tB2.sum_le_tsum (Finset.range N) (fun j _ => mul_nonneg (pow_nonneg (by linarith only [hΦ_gt]) _) (tailSum_nonneg hb _))
    have h12_S2 := mul_le_mul_of_nonneg_left hle_S2 (le_of_lt h1m2q_pos)
    have hq_split : q * ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) =
        q * ∑ k ∈ Finset.range (N - 1), Φ ^ k * tailSum b (k + 2) + q * (Φ ^ (N - 1) * tailSum b (N - 1 + 2)) := by
      rw [hsplit_N, mul_add]
    have halg_N : (1 - q) * ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) -
        q * ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) =
        (1 - 2 * q) * ∑ j ∈ Finset.range N, Φ ^ j * tailSum b (j + 2) := by ring
    linarith only [hLHS_c, hge_cb, hsum_cB_eq, hsum_cA_ge, hq_split, halg_N, h12_S2]
  have hlimL := (tendsto_sum_range_succ_mul_pow hqΦ_nn hqΦ_lt).const_mul (z * q * W_A) |>.const_add (q * (1 - q) * B_ge1)
  have hrem : Filter.Tendsto (fun N : ℕ => q * (Φ ^ (N - 1) * tailSum b (N - 1 + 2))) Filter.atTop (nhds 0) := by
    have h0 := (hsum_tB2.tendsto_atTop_zero.comp (Filter.tendsto_sub_atTop_nat 1)).const_mul q
    simpa using h0
  have hlimR : Filter.Tendsto (fun N : ℕ => (1 - 2 * q) * S_2 + q * (Φ ^ (N - 1) * tailSum b (N - 1 + 2)))
      Filter.atTop (nhds ((1 - 2 * q) * S_2 + 0)) := tendsto_const_nhds.add hrem
  simpa only [add_zero] using le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_atTop.mpr ⟨1, fun N hN => hS2_bound_N N hN⟩)

lemma psi1_real_bound {a b : ℕ → ℝ} {q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hq0 : 0 < q) (hq4 : q < 1 / 4)
    (hsumΦ : Summable (fun k => (1 / (1 - q)) ^ (k + 1) * (a k + b k)))
    (hrecA : ∀ k, q * (1 - q) * tailSum a k ≤ a (k + 1))
    (hrecB1 : q * (1 - q) * (tailSum a 0 + tailSum b 1) ≤ b 1)
    (hrecB : ∀ k, q * (1 - q) * (tailSum a (k + 1) + tailSum b (k + 1)) ≤ b (k + 2)) :
    ((1 - 3 * (q * (1 - q))) / (1 - 4 * (q * (1 - q)))) * (tailSum a 0 + tailSum b 1 + b 0) ≤
      (∑' k, (1 / (1 - q)) ^ (k + 1) * (a k + b k)) + (1 / (1 - q)) * b 0 := by
  set z : ℝ := q * (1 - q)
  set Φ : ℝ := 1 / (1 - q)
  have hz0 : 0 < z := mul_pos hq0 (by linarith)
  have hz4 : z < 1 / 4 := by dsimp [z]; nlinarith
  have hΦ_gt : 1 < Φ := by dsimp [Φ]; rw [one_lt_div (by linarith)]; linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1m2q_pos : 0 < 1 - 2 * q := by linarith
  have h1m4z_pos : 0 < 1 - 4 * z := by dsimp [z]; nlinarith
  have hzΦ : z * Φ = q := by dsimp [z, Φ]; field_simp
  have hqΦ_lt : q * Φ < 1 := by dsimp [Φ]; rw [mul_one_div, div_lt_one h1mq_pos]; linarith
  have hqΦ_nn : 0 ≤ q * Φ := mul_nonneg (le_of_lt hq0) (by linarith)
  have hsumΦa : Summable (fun k => Φ ^ (k + 1) * a k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (by linarith) _) (ha k))
      (fun k => by have := hb k; have := pow_nonneg (by linarith : 0 ≤ Φ) (k + 1); nlinarith) hsumΦ
  have hsumΦb : Summable (fun k => Φ ^ (k + 1) * b k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (by linarith) _) (hb k))
      (fun k => by have := ha k; have := pow_nonneg (by linarith : 0 ≤ Φ) (k + 1); nlinarith) hsumΦ
  rcases weighted_sum_ge_abel ha hΦ_gt hsumΦa with ⟨hsum_a, hsum_tA, habelA⟩
  rcases weighted_sum_ge_abel hb hΦ_gt hsumΦb with ⟨hsum_b, hsum_tB, habelB⟩
  set W_A : ℝ := tailSum a 0
  set B_ge1 : ℝ := tailSum b 1
  set B_0 : ℝ := b 0
  set W' : ℝ := W_A + B_ge1
  set S_A : ℝ := ∑' k, Φ ^ k * tailSum a (k + 1)
  set S_1 : ℝ := ∑' k, Φ ^ k * tailSum b (k + 1)
  set S_2 : ℝ := ∑' k, Φ ^ k * tailSum b (k + 2)
  have hWA_nn : 0 ≤ W_A := tailSum_nonneg ha 0
  have hB1_nn : 0 ≤ B_ge1 := tailSum_nonneg hb 1
  have hB0_nn : 0 ≤ B_0 := hb 0
  have hsum_tB2 : Summable (fun k => Φ ^ k * tailSum b (k + 2)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum_tB
    have h2 := h1.mul_left (1 / Φ)
    refine h2.congr fun k => ?_
    rw [pow_succ']; field_simp [show Φ ≠ 0 by linarith]
  have hS1_eq : S_1 = B_ge1 + Φ * S_2 := by
    dsimp [S_1, S_2]
    rw [hsum_tB.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, zero_add]
    rw [← tsum_mul_left]
    congr 1; apply tsum_congr; intro k; rw [pow_succ']; ring
  have hstepA := tailSum_ge_of_rec ha hsum_a hz0 hz4 (le_of_lt hq0) (by linarith) (le_refl _) (k0 := 0) (fun k _ => hrecA k)
  have hpowA : ∀ k, q ^ (k + 1) * W_A ≤ tailSum a (k + 1) := by
    intro k; simpa [Nat.zero_add] using tailSum_pow_ge ha (le_of_lt hq0) hstepA (k + 1)
  have hSA_ge : (q * (1 - q) / (1 - 2 * q)) * W_A ≤ S_A := by
    have hgeom : Summable (fun k : ℕ => (q * Φ) ^ k * (q * W_A)) :=
      (summable_geometric_of_lt_one hqΦ_nn hqΦ_lt).mul_right _
    have hle : ∀ k, (q * Φ) ^ k * (q * W_A) ≤ Φ ^ k * tailSum a (k + 1) := by
      intro k
      calc
        (q * Φ) ^ k * (q * W_A) = Φ ^ k * (q ^ (k + 1) * W_A) := by rw [mul_pow, pow_succ]; ring
        _ ≤ Φ ^ k * tailSum a (k + 1) := mul_le_mul_of_nonneg_left (hpowA k) (pow_nonneg (by linarith) _)
    have h1 := hgeom.tsum_le_tsum hle hsum_tA
    rw [tsum_mul_right, tsum_geometric_of_lt_one hqΦ_nn hqΦ_lt] at h1
    have hEq : (1 - q * Φ)⁻¹ * (q * W_A) = (q * (1 - q) / (1 - 2 * q)) * W_A := by
      dsimp [Φ]; field_simp; ring
    linarith
  have hsum_b1 : Summable (fun k => Φ ^ k * b (k + 1)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsumΦb
    have h2 := h1.mul_left (1 / Φ ^ 2)
    refine h2.congr fun k => ?_
    have hp : Φ ^ (k + 1 + 1) = Φ ^ 2 * Φ ^ k := by rw [pow_add]; ring
    rw [hp]; field_simp [show Φ ≠ 0 by linarith]
  have hLHS1 : ∑' k, Φ ^ k * b (k + 1) = (1 - q) * B_ge1 + q * S_1 := by
    have h1 := habelB
    rw [hsumΦb.tsum_eq_zero_add, ← tailSum_zero b, tailSum_eq_add hsum_b 0] at h1
    simp only [pow_one, zero_add] at h1
    have h2 : ∑' k, Φ ^ (k + 1 + 1) * b (k + 1) = Φ ^ 2 * ∑' k, Φ ^ k * b (k + 1) := by
      rw [← tsum_mul_left]; apply tsum_congr; intro k; rw [pow_add]; ring
    rw [h2] at h1
    have hΦ_ne : Φ ≠ 0 := by linarith
    have hcancel : Φ * (Φ * ∑' k, Φ ^ k * b (k + 1)) = Φ * (B_ge1 + (Φ - 1) * S_1) := by
      dsimp [B_0, B_ge1, S_1] at h1 ⊢; linarith only [h1]
    have hEq_b := mul_left_cancel₀ hΦ_ne hcancel
    have hdiv : ∑' k, Φ ^ k * b (k + 1) = (1 / Φ) * B_ge1 + ((Φ - 1) / Φ) * S_1 := by
      field_simp; linarith only [hEq_b]
    rw [hdiv]
    have h1oΦ : 1 / Φ = 1 - q := by dsimp [Φ]; field_simp
    have hΦm1oΦ : (Φ - 1) / Φ = q := by dsimp [Φ]; field_simp; ring
    rw [h1oΦ, hΦm1oΦ]
  have hRHS1 : z * W' + q * S_A + q * S_1 ≤ ∑' k, Φ ^ k * b (k + 1) := by
    rw [hsum_b1.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, zero_add]
    have hsum_ab : Summable (fun k => Φ ^ (k + 1) * (z * (tailSum a (k + 1) + tailSum b (k + 1)))) := by
      have : (fun k => Φ ^ (k + 1) * (z * (tailSum a (k + 1) + tailSum b (k + 1)))) =
          fun k => q * (Φ ^ k * tailSum a (k + 1) + Φ ^ k * tailSum b (k + 1)) := by
        funext k; rw [pow_succ']; dsimp [z, Φ]; field_simp [ne_of_gt h1mq_pos]
      rw [this]; exact (hsum_tA.add hsum_tB).mul_left q
    have hsum_b2 : Summable (fun k => Φ ^ (k + 1) * b (k + 2)) :=
      (summable_nat_add_iff 1).mpr hsum_b1
    have htail_ge := hsum_ab.tsum_le_tsum (fun k =>
      mul_le_mul_of_nonneg_left (hrecB k) (pow_nonneg (by linarith) _)) hsum_b2
    have hEq_ab : ∑' k, Φ ^ (k + 1) * (z * (tailSum a (k + 1) + tailSum b (k + 1))) = q * S_A + q * S_1 := by
      have : (fun k => Φ ^ (k + 1) * (z * (tailSum a (k + 1) + tailSum b (k + 1)))) =
          fun k => q * (Φ ^ k * tailSum a (k + 1)) + q * (Φ ^ k * tailSum b (k + 1)) := by
        funext k; rw [pow_succ']; dsimp [z, Φ]; field_simp [ne_of_gt h1mq_pos]
      rw [this, (hsum_tA.mul_left q).tsum_add (hsum_tB.mul_left q), tsum_mul_left, tsum_mul_left]
    rw [hEq_ab] at htail_ge
    linarith [hrecB1]
  have hWA_le : (1 - q) * W_A ≤ (1 - 2 * q) * W' := by
    have h1 : (1 - q) * B_ge1 ≥ z * W' + q * S_A := by linarith
    have h2 : (1 - q) * (W' - W_A) ≥ q * (1 - q) * W' + q * ((q * (1 - q) / (1 - 2 * q)) * W_A) := by
      have : B_ge1 = W' - W_A := by dsimp [W']; ring
      rw [← this]; nlinarith [hSA_ge]
    have h3 : (1 - 2 * q) * (1 - q) * (W' - W_A) ≥
        (1 - 2 * q) * (q * (1 - q) * W') + q * q * (1 - q) * W_A := by
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt h1m2q_pos)
      have hsimp : (1 - 2 * q) * (q * (q * (1 - q) / (1 - 2 * q) * W_A)) = q * q * (1 - q) * W_A := by
        field_simp [ne_of_gt h1m2q_pos]
      nlinarith
    nlinarith
  have hS2_ge : q * (1 - q) * B_ge1 + z * q * W_A * (1 / (1 - q * Φ) ^ 2) ≤ (1 - 2 * q) * S_2 :=
    psi1_S2_bound ha hb hq0 hq4 hsum_b hsum_tA hsum_tB hsum_tB2 hsum_b1 hpowA hrecB
  have hS1_ge : (1 - q) * B_ge1 + (q ^ 2 * (1 - q) ^ 2 / (1 - 2 * q) ^ 2) * W_A ≤ (1 - 2 * q) * S_1 := by
    have h1 : (1 - 2 * q) * S_1 = (1 - 2 * q) * B_ge1 + Φ * ((1 - 2 * q) * S_2) := by
      rw [hS1_eq]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hS2_ge (by linarith only [hΦ_gt] : 0 ≤ Φ)
    have hsimp1 : Φ * (q * (1 - q) * B_ge1) = q * B_ge1 := by dsimp [Φ]; field_simp [ne_of_gt h1mq_pos]
    have h1mqΦ : 1 - q * Φ = (1 - 2 * q) / (1 - q) := by dsimp [Φ]; field_simp [ne_of_gt h1mq_pos]; ring
    have hsimp2 : Φ * (z * q * W_A * (1 / (1 - q * Φ) ^ 2)) =
        (q ^ 2 * (1 - q) ^ 2 / (1 - 2 * q) ^ 2) * W_A := by
      rw [h1mqΦ]; dsimp [z, Φ]; field_simp [ne_of_gt h1mq_pos, ne_of_gt h1m2q_pos]
    have hexp : Φ * (q * (1 - q) * B_ge1 + z * q * W_A * (1 / (1 - q * Φ) ^ 2)) =
        q * B_ge1 + (q ^ 2 * (1 - q) ^ 2 / (1 - 2 * q) ^ 2) * W_A := by rw [mul_add, hsimp1, hsimp2]
    have halg : (1 - 2 * q) * B_ge1 + q * B_ge1 = (1 - q) * B_ge1 := by ring
    linarith only [h2, hexp, halg]
  have hSAS1_ge : ((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2) * W' ≤ S_A + S_1 := by
    have h1 : (1 - 2 * q) ^ 3 * (S_A + S_1) ≥
        (1 - 2 * q) ^ 2 * (q * (1 - q) * W_A) +
        (1 - 2 * q) ^ 2 * ((1 - q) * (W' - W_A)) +
        q ^ 2 * (1 - q) ^ 2 * W_A := by
      have ha1 : q * (1 - q) * W_A ≤ (1 - 2 * q) * S_A := by
        have hmul := mul_le_mul_of_nonneg_left hSA_ge (le_of_lt h1m2q_pos)
        have hEq : (1 - 2 * q) * (q * (1 - q) / (1 - 2 * q) * W_A) = q * (1 - q) * W_A := by
          field_simp [ne_of_gt h1m2q_pos]
        linarith only [hmul, hEq]
      have ha2 : (1 - 2 * q) ^ 2 * (q * (1 - q) * W_A) ≤ (1 - 2 * q) ^ 3 * S_A := by
        have hmul := mul_le_mul_of_nonneg_left ha1 (sq_nonneg (1 - 2 * q))
        have hEq : (1 - 2 * q) ^ 2 * ((1 - 2 * q) * S_A) = (1 - 2 * q) ^ 3 * S_A := by ring
        linarith only [hmul, hEq]
      have hb1 : (1 - 2 * q) ^ 2 * ((1 - q) * B_ge1) + q ^ 2 * (1 - q) ^ 2 * W_A ≤
          (1 - 2 * q) ^ 3 * S_1 := by
        have hmul := mul_le_mul_of_nonneg_left hS1_ge (sq_nonneg (1 - 2 * q))
        have hEq1 : (1 - 2 * q) ^ 2 * ((1 - q) * B_ge1 + q ^ 2 * (1 - q) ^ 2 / (1 - 2 * q) ^ 2 * W_A) =
            (1 - 2 * q) ^ 2 * ((1 - q) * B_ge1) + q ^ 2 * (1 - q) ^ 2 * W_A := by
          field_simp [ne_of_gt h1m2q_pos]
        have hEq2 : (1 - 2 * q) ^ 2 * ((1 - 2 * q) * S_1) = (1 - 2 * q) ^ 3 * S_1 := by ring
        linarith only [hmul, hEq1, hEq2]
      have hB_eq : B_ge1 = W' - W_A := by dsimp [W']; ring
      rw [hB_eq] at hb1
      have hsum3 : (1 - 2 * q) ^ 3 * (S_A + S_1) = (1 - 2 * q) ^ 3 * S_A + (1 - 2 * q) ^ 3 * S_1 := by ring
      linarith only [ha2, hb1, hsum3]
    have h2 : (1 - 2 * q) ^ 2 * (q * (1 - q) * W_A) +
        (1 - 2 * q) ^ 2 * ((1 - q) * (W' - W_A)) + q ^ 2 * (1 - q) ^ 2 * W_A =
        (1 - 2 * q) ^ 2 * (1 - q) * W' - (1 - q) ^ 2 * (1 - 3 * q) * ((1 - q) * W_A) := by ring
    have h3 : (1 - q) ^ 2 * (1 - 3 * q) * ((1 - q) * W_A) ≤
        (1 - q) ^ 2 * (1 - 3 * q) * ((1 - 2 * q) * W') := by
      have hcoeff_pos : 0 ≤ (1 - q) ^ 2 * (1 - 3 * q) := mul_nonneg (sq_nonneg _) (by linarith only [hq4])
      exact mul_le_mul_of_nonneg_left hWA_le hcoeff_pos
    have h4 : (1 - 2 * q) ^ 2 * (1 - q) * W' - (1 - q) ^ 2 * (1 - 3 * q) * ((1 - 2 * q) * W') =
        (1 - 2 * q) * ((1 - q) * q * (2 - 3 * q) * W') := by ring
    have h5 : (1 - 2 * q) * ((1 - q) * q * (2 - 3 * q) * W') ≤ (1 - 2 * q) ^ 3 * (S_A + S_1) := by
      linarith only [h1, h2, h3, h4]
    have hdiv : ((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2) * W' ≤ S_A + S_1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1m2q_pos 2)]
      have hEq : (1 - 2 * q) * ((S_A + S_1) * (1 - 2 * q) ^ 2) = (1 - 2 * q) ^ 3 * (S_A + S_1) := by ring
      have h6 : (1 - 2 * q) * ((1 - q) * q * (2 - 3 * q) * W') ≤ (1 - 2 * q) * ((S_A + S_1) * (1 - 2 * q) ^ 2) := by
        rw [hEq]; exact h5
      exact le_of_mul_le_mul_left h6 h1m2q_pos
    exact hdiv
  have hRHS_eq : (∑' k, Φ ^ (k + 1) * (a k + b k)) + Φ * B_0 =
      Φ * W' + (Φ - 1) * Φ * (S_A + S_1) + 2 * Φ * B_0 := by
    have hsplit : ∑' k, Φ ^ (k + 1) * (a k + b k) =
        (∑' k, Φ ^ (k + 1) * a k) + (∑' k, Φ ^ (k + 1) * b k) := by
      rw [← hsumΦa.tsum_add hsumΦb]; apply tsum_congr; intro k; ring
    rw [hsplit, habelA, habelB, ← tailSum_zero a, ← tailSum_zero b, tailSum_eq_add hsum_b 0]
    dsimp [W', W_A, B_ge1, B_0, S_A, S_1]; ring
  rw [hRHS_eq]
  have hW'_coeff : Φ + (Φ - 1) * Φ * ((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2) =
      (1 - 3 * z) / (1 - 4 * z) := by
    dsimp [z, Φ]
    have h1m4 : 1 - 4 * (q * (1 - q)) = (1 - 2 * q) ^ 2 := by ring
    rw [h1m4]
    have h1mq_ne : 1 - q ≠ 0 := ne_of_gt h1mq_pos
    have h1m2q2_ne : (1 - 2 * q) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1m2q_pos)
    have hΦm1 : 1 / (1 - q) - 1 = q / (1 - q) := by
      rw [eq_div_iff h1mq_ne, sub_mul, one_div, inv_mul_cancel₀ h1mq_ne]; ring
    rw [hΦm1]
    apply mul_right_cancel₀ (mul_ne_zero h1mq_ne h1m2q2_ne)
    have ha : 1 / (1 - q) * ((1 - q) * (1 - 2 * q) ^ 2) = (1 - 2 * q) ^ 2 := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ h1mq_ne, one_mul]
    have hb : q / (1 - q) * (1 / (1 - q)) * ((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2) * ((1 - q) * (1 - 2 * q) ^ 2) =
        q ^ 2 * (2 - 3 * q) := by
      rw [div_eq_mul_inv, one_div, div_eq_mul_inv]
      have hre : q * (1 - q)⁻¹ * (1 - q)⁻¹ * ((1 - q) * q * (2 - 3 * q) * ((1 - 2 * q) ^ 2)⁻¹) * ((1 - q) * (1 - 2 * q) ^ 2) =
          q ^ 2 * (2 - 3 * q) * ((1 - q)⁻¹ * (1 - q)) * ((1 - q)⁻¹ * (1 - q)) * (((1 - 2 * q) ^ 2)⁻¹ * (1 - 2 * q) ^ 2) := by ring
      rw [hre, inv_mul_cancel₀ h1mq_ne, inv_mul_cancel₀ h1m2q2_ne]; ring
    have hc : (1 - 3 * (q * (1 - q))) / (1 - 2 * q) ^ 2 * ((1 - q) * (1 - 2 * q) ^ 2) =
        (1 - 3 * (q * (1 - q))) * (1 - q) := by
      rw [div_eq_mul_inv]
      have hre : (1 - 3 * (q * (1 - q))) * ((1 - 2 * q) ^ 2)⁻¹ * ((1 - q) * (1 - 2 * q) ^ 2) =
          (1 - 3 * (q * (1 - q))) * (1 - q) * (((1 - 2 * q) ^ 2)⁻¹ * (1 - 2 * q) ^ 2) := by ring
      rw [hre, inv_mul_cancel₀ h1m2q2_ne, mul_one]
    rw [add_mul, ha, hb, hc]; ring
  have hB0_coeff : (1 - 3 * z) / (1 - 4 * z) ≤ 2 * Φ := by
    dsimp [z, Φ]
    rw [div_le_iff₀ h1m4z_pos]
    have hmul : 2 * (1 / (1 - q)) * (1 - 4 * (q * (1 - q))) =
        2 * (1 - 4 * (q * (1 - q))) / (1 - q) := by ring
    rw [hmul, le_div_iff₀ h1mq_pos]
    have hdiff : 2 * (1 - 4 * (q * (1 - q))) - (1 - 3 * (q * (1 - q))) * (1 - q) =
        (1 - 4 * q) + 2 * q ^ 2 + 3 * q ^ 3 := by ring
    have hnn : 0 ≤ (1 - 4 * q) + 2 * q ^ 2 + 3 * q ^ 3 := by
      have ha' : 0 ≤ 1 - 4 * q := by linarith only [hq4]
      have hb' : 0 ≤ 2 * q ^ 2 := by positivity
      have hc' : 0 ≤ 3 * q ^ 3 := by positivity
      linarith only [ha', hb', hc']
    linarith only [hdiff, hnn]
  have hΦ_fac_nn : 0 ≤ (Φ - 1) * Φ := mul_nonneg (by linarith only [hΦ_gt]) (by linarith only [hΦ_gt])
  have h1 := mul_le_mul_of_nonneg_left hSAS1_ge hΦ_fac_nn
  have h2 := mul_le_mul_of_nonneg_right hB0_coeff hB0_nn
  have hW'_bound : ((1 - 3 * z) / (1 - 4 * z)) * W' ≤ Φ * W' + (Φ - 1) * Φ * (S_A + S_1) := by
    have hexp : (Φ + (Φ - 1) * Φ * ((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2)) * W' =
        Φ * W' + (Φ - 1) * Φ * (((1 - q) * q * (2 - 3 * q) / (1 - 2 * q) ^ 2) * W') := by ring
    rw [← hW'_coeff, hexp]; linarith only [h1]
  have hW_tot : tailSum a 0 + tailSum b 1 + b 0 = W' + B_0 := rfl
  rw [hW_tot, mul_add]
  linarith only [hW'_bound, h2]

lemma step2_real_bound {w p : ℕ → ℝ} {t0 t1 q_eff Φ2 : ℝ}
    (hw : ∀ k, 0 ≤ w k) (_hp0 : ∀ k, 0 ≤ p k) (hpw : ∀ k, p k ≤ w k)
    (ht0 : 0 < t0) (_ht1 : t0 ≤ t1) (hden : 0 < 1 - (t1 - t0))
    (hteff4 : t0 / (1 - (t1 - t0)) < 1 / 4)
    (hq0 : 0 < q_eff) (hq2 : q_eff < 1 / 2)
    (hqt : q_eff * (1 - q_eff) < t0 / (1 - (t1 - t0)))
    (hΦ2_gt : 1 < Φ2) (hqΦ : q_eff * Φ2 < 1)
    (hsumΦ : Summable (fun k => Φ2 ^ (k + 1) * w k))
    (hw1 : t0 * tailSum w 0 ≤ w 1)
    (hpk : ∀ k, 1 ≤ k → t0 * tailSum w k + (t1 - t0) * p (k + 1) ≤ p (k + 1)) :
    (Φ2 + (Φ2 - 1) * Φ2 * (t0 / (1 - q_eff)) / (1 - q_eff * Φ2)) * tailSum w 0 ≤
      ∑' k, Φ2 ^ (k + 1) * w k := by
  set t_eff : ℝ := t0 / (1 - (t1 - t0))
  have hteff_pos : 0 < t_eff := div_pos ht0 hden
  rcases weighted_sum_ge_abel hw hΦ2_gt hsumΦ with ⟨hsum_w, hsum_tW, habel⟩
  have hrec : ∀ k, 1 ≤ k → t_eff * tailSum w k ≤ w (k + 1) := by
    intro k hk
    have h1 := hpk k hk
    have h2 : t_eff * tailSum w k ≤ p (k + 1) := by
      dsimp [t_eff]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith
    exact le_trans h2 (hpw (k + 1))
  have hstep := tailSum_ge_of_rec hw hsum_w hteff_pos hteff4 (le_of_lt hq0) hq2 (le_of_lt hqt) (k0 := 1) hrec
  have htail1_ge : (t0 / (1 - q_eff)) * tailSum w 0 ≤ tailSum w 1 := by
    have h1 : tailSum w 1 = w 1 + tailSum w 2 := tailSum_eq_add hsum_w 1
    have h2 : q_eff * tailSum w 1 ≤ tailSum w 2 := hstep 1 (le_refl 1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have hpow : ∀ m, q_eff ^ m * ((t0 / (1 - q_eff)) * tailSum w 0) ≤ tailSum w (1 + m) := by
    intro m
    calc
      q_eff ^ m * ((t0 / (1 - q_eff)) * tailSum w 0)
        ≤ q_eff ^ m * tailSum w 1 := mul_le_mul_of_nonneg_left htail1_ge (pow_nonneg (le_of_lt hq0) m)
      _ ≤ tailSum w (1 + m) := tailSum_pow_ge hw (le_of_lt hq0) hstep m
  have hqΦ_nn : 0 ≤ q_eff * Φ2 := mul_nonneg (le_of_lt hq0) (by linarith)
  have hgeom : Summable (fun m : ℕ => (q_eff * Φ2) ^ m * ((t0 / (1 - q_eff)) * tailSum w 0)) :=
    (summable_geometric_of_lt_one hqΦ_nn hqΦ).mul_right _
  have hS_ge : ((t0 / (1 - q_eff)) / (1 - q_eff * Φ2)) * tailSum w 0 ≤ ∑' m, Φ2 ^ m * tailSum w (m + 1) := by
    have hle : ∀ m, (q_eff * Φ2) ^ m * ((t0 / (1 - q_eff)) * tailSum w 0) ≤ Φ2 ^ m * tailSum w (m + 1) := by
      intro m
      rw [Nat.add_comm m 1, mul_pow]
      calc
        q_eff ^ m * Φ2 ^ m * ((t0 / (1 - q_eff)) * tailSum w 0)
          = Φ2 ^ m * (q_eff ^ m * ((t0 / (1 - q_eff)) * tailSum w 0)) := by ring
        _ ≤ Φ2 ^ m * tailSum w (1 + m) := mul_le_mul_of_nonneg_left (hpow m) (pow_nonneg (by linarith) m)
    have h1 := hgeom.tsum_le_tsum hle hsum_tW
    rw [tsum_mul_right, tsum_geometric_of_lt_one hqΦ_nn hqΦ] at h1
    have hEq : (1 - q_eff * Φ2)⁻¹ * ((t0 / (1 - q_eff)) * tailSum w 0) =
        ((t0 / (1 - q_eff)) / (1 - q_eff * Φ2)) * tailSum w 0 := by ring
    linarith
  rw [habel, ← tailSum_zero w]
  have hfac_nn : 0 ≤ (Φ2 - 1) * Φ2 := mul_nonneg (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hS_ge hfac_nn
  have hEq : (Φ2 + (Φ2 - 1) * Φ2 * (t0 / (1 - q_eff)) / (1 - q_eff * Φ2)) * tailSum w 0 =
      Φ2 * tailSum w 0 + (Φ2 - 1) * Φ2 * (((t0 / (1 - q_eff)) / (1 - q_eff * Φ2)) * tailSum w 0) := by ring
  linarith


abbrev AdmPair (S : PlaneForest) := Σ U : PlaneForest, { w : List Bool // Admissible U S w }

noncomputable def subWeight (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (P : AdmPair S → Prop) : ENNReal :=
  ∑' p : { p : AdmPair S // P p }, z ^ p.1.1.size * G p.1.1

lemma tsum_subWeight_nat (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (f_idx : AdmPair S → ℕ) :
    (∑' k : ℕ, subWeight z G S (fun p => f_idx p = k)) = T_op z G S := by
  unfold subWeight T_op
  let e : (Σ k : ℕ, { p : AdmPair S // f_idx p = k }) ≃ AdmPair S :=
    { toFun := fun ⟨_, ⟨p, _⟩⟩ => p
      invFun := fun p => ⟨f_idx p, ⟨p, rfl⟩⟩
      left_inv := fun ⟨k, ⟨p, hk⟩⟩ => by subst hk; rfl
      right_inv := fun _ => rfl }
  exact (tsum_sigma' (α := ENNReal) (f := fun p : Σ k : ℕ, { p : AdmPair S // f_idx p = k } =>
    z ^ p.2.1.1.size * G p.2.1.1)).symm.trans (Equiv.tsum_eq e (fun p : AdmPair S => z ^ p.1.size * G p.1))

lemma tsum_subWeight_nat_pred (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (Q : AdmPair S → Prop) (f_idx : AdmPair S → ℕ) :
    (∑' k : ℕ, subWeight z G S (fun p => Q p ∧ f_idx p = k)) = subWeight z G S Q := by
  unfold subWeight
  let e : (Σ k : ℕ, { p : AdmPair S // Q p ∧ f_idx p = k }) ≃ { p : AdmPair S // Q p } :=
    { toFun := fun ⟨_, ⟨p, hp⟩⟩ => ⟨p, hp.1⟩
      invFun := fun ⟨p, hp⟩ => ⟨f_idx p, ⟨p, ⟨hp, rfl⟩⟩⟩
      left_inv := fun ⟨k, ⟨p, ⟨hp, hk⟩⟩⟩ => by subst hk; rfl
      right_inv := fun _ => rfl }
  exact (tsum_sigma' (α := ENNReal) (f := fun p : Σ k : ℕ, { p : AdmPair S // Q p ∧ f_idx p = k } =>
    z ^ p.2.1.1.size * G p.2.1.1)).symm.trans (Equiv.tsum_eq e (fun p : { p : AdmPair S // Q p } => z ^ p.1.1.size * G p.1.1))

lemma subWeight_tail_eq (z : ENNReal) (G : PlaneForest → ENNReal) (S : PlaneForest)
    (Q : AdmPair S → Prop) (f_idx : AdmPair S → ℕ) (k0 : ℕ) :
    (∑' j : ℕ, subWeight z G S (fun p => Q p ∧ f_idx p = k0 + j)) =
      subWeight z G S (fun p => Q p ∧ k0 ≤ f_idx p) := by
  unfold subWeight
  let e : (Σ j : ℕ, { p : AdmPair S // Q p ∧ f_idx p = k0 + j }) ≃
      { p : AdmPair S // Q p ∧ k0 ≤ f_idx p } :=
    { toFun := fun ⟨j, ⟨p, ⟨hQ, hEq⟩⟩⟩ => ⟨p, ⟨hQ, by omega⟩⟩
      invFun := fun ⟨p, ⟨hQ, hle⟩⟩ => ⟨f_idx p - k0, ⟨p, ⟨hQ, by omega⟩⟩⟩
      left_inv := fun ⟨j, ⟨p, ⟨hQ, hEq⟩⟩⟩ => by
        have hsub : f_idx p - k0 = j := by omega
        subst hsub; rfl
      right_inv := fun _ => rfl }
  exact (tsum_sigma' (α := ENNReal) (f := fun p : Σ j : ℕ, { p : AdmPair S // Q p ∧ f_idx p = k0 + j } =>
    z ^ p.2.1.1.size * G p.2.1.1)).symm.trans (Equiv.tsum_eq e (fun p : { p : AdmPair S // Q p ∧ k0 ≤ f_idx p } => z ^ p.1.1.size * G p.1.1))

lemma T_op_ge_tsum_safe {S Sp : PlaneForest} {kS : ℕ} (hS : PostLeafEmbed S Sp kS)
    {z μ₀ γ : ENNReal} {G : PlaneForest → ENNReal}
    (h0 : ∀ U Up, IsLeafAdd U Up → μ₀ * G U ≤ G Up)
    (h1 : ∀ U Up, IsLeafSiblingAdd U Up → γ * μ₀ * G U ≤ G Up) :
    (∑' k : ℕ, (bfsForestSum (z * μ₀) γ) ^ (k + 1) *
      subWeight z G S (fun p => safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS) = k)) ≤
    T_op z G Sp := by
  let s_of : AdmPair S → ℕ := fun p => safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS)
  let Dom := Σ p : AdmPair S, { As : List PlaneForest // As.length = 1 + s_of p }
  let φ : Dom → AdmPair Sp := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩ =>
    ⟨(mapAttach kS U w As).1, ⟨(mapAttach kS U w As).2,
      mapAttach_admissible hS hw (le_of_eq hAs)⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨As₁, hAs₁⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨As₂, hAs₂⟩⟩ heq
    have hprod : mapAttach kS U₁ w₁ As₁ = mapAttach kS U₂ w₂ As₂ := by
      have h1 := congrArg Sigma.fst heq
      have h2 : (φ ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨As₁, hAs₁⟩⟩).2.1 = (φ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨As₂, hAs₂⟩⟩).2.1 :=
        congrArg (fun p : AdmPair Sp => p.2.1) heq
      exact Prod.ext h1 h2
    rcases mapAttach_injective hS.hk hw₁ hw₂ hAs₁ hAs₂ hprod with ⟨rfl, rfl, rfl⟩
    rfl
  have hle : ∀ d : Dom,
      listBfsWeight (z * μ₀) γ d.2.1 * (z ^ d.1.1.size * G d.1.1) ≤
        z ^ (φ d).1.size * G (φ d).1 := by
    rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩
    set I := posFalse w kS
    set kU := (w.take I).count true
    have hkU : kU ≤ U.size := by
      have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
    have hAs_le : As.length ≤ 1 + cutSpineLen U kU := by
      have := safeSpineLen_le_cutSpineLen U S w I; dsimp only [kU, I, s_of] at *; omega
    have hsz : (attachAtCut U kU As).size = U.size + totalSize As := size_attachAtCut U kU As hkU hAs_le
    have hG := G_attachAtCut_ge h0 h1 U kU As hkU hAs_le
    change listBfsWeight (z * μ₀) γ As * (z ^ U.size * G U) ≤
      z ^ (attachAtCut U kU As).size * G (attachAtCut U kU As)
    rw [hsz, pow_add]
    calc
      listBfsWeight (z * μ₀) γ As * (z ^ U.size * G U)
        = z ^ U.size * (z ^ totalSize As * (listBfsWeight μ₀ γ As * G U)) := by
          rw [← listBfsWeight_mul_pow]; ring
      _ ≤ z ^ U.size * (z ^ totalSize As * G (attachAtCut U kU As)) := by gcongr
      _ = z ^ U.size * z ^ totalSize As * G (attachAtCut U kU As) := by ring
  have hstep1 : (∑' d : Dom, listBfsWeight (z * μ₀) γ d.2.1 * (z ^ d.1.1.size * G d.1.1)) ≤ T_op z G Sp :=
    tsum_le_tsum_of_inj φ hφ_inj _ _ hle
  have hLHS : (∑' d : Dom, listBfsWeight (z * μ₀) γ d.2.1 * (z ^ d.1.1.size * G d.1.1)) =
      ∑' k : ℕ, (bfsForestSum (z * μ₀) γ) ^ (k + 1) * subWeight z G S (fun p => s_of p = k) := by
    rw [tsum_sigma']
    have hinner : ∀ p : AdmPair S,
        (∑' As : { As : List PlaneForest // As.length = 1 + s_of p },
          listBfsWeight (z * μ₀) γ As.1 * (z ^ p.1.size * G p.1)) =
        (bfsForestSum (z * μ₀) γ) ^ (s_of p + 1) * (z ^ p.1.size * G p.1) := by
      intro p
      rw [ENNReal.tsum_mul_right, tsum_listBfsWeight, Nat.add_comm]
    simp_rw [hinner]
    let e : (Σ k : ℕ, { p : AdmPair S // s_of p = k }) ≃ AdmPair S :=
      { toFun := fun ⟨_, ⟨p, _⟩⟩ => p
        invFun := fun p => ⟨s_of p, ⟨p, rfl⟩⟩
        left_inv := fun ⟨k, ⟨p, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    unfold subWeight
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; rintro ⟨p, hp⟩
    dsimp only [e, Equiv.coe_fn_mk]; rw [hp]
  rwa [hLHS] at hstep1

theorem transfer_psi0 {z μ₀ : ℝ} {G : PlaneForest → ENNReal}
    (hz0 : 0 < z) (hz4 : z < 1 / 4) (hμ1 : 1 < μ₀)
    (hcond : μ₀ * (μ₀ - 1) / ((2 * μ₀ - 1) ^ 2) ≤ z)
    (hmono : ∀ U Up, IsLeafAdd U Up → G U ≤ G Up)
    {S Sp : PlaneForest} (hadd : IsLeafAdd S Sp) :
    ENNReal.ofReal μ₀ * T_op (ENNReal.ofReal z) G S ≤ T_op (ENNReal.ofReal z) G Sp := by
  set zE := ENNReal.ofReal z
  by_cases htop : T_op zE G Sp = ⊤
  · rw [htop]; exact le_top
  · rcases exists_postLeafEmbed hadd with ⟨kS, hS⟩
    set q : ℝ := (μ₀ - 1) / (2 * μ₀ - 1)
    have hq0 : 0 < q := div_pos (by linarith) (by linarith)
    have hq1 : q < 1 / 2 := by dsimp [q]; rw [div_lt_iff₀ (by linarith)]; linarith
    have h1mq_pos : 0 < 1 - q := by linarith
    have h1m2q_pos : 0 < 1 - 2 * q := by linarith
    have h2μ_ne : 2 * μ₀ - 1 ≠ 0 := by linarith
    have h1m2q_ne : 1 - 2 * q ≠ 0 := by linarith
    have h1mq_eq : 1 - q = μ₀ / (2 * μ₀ - 1) := by
      dsimp [q]; rw [eq_div_iff h2μ_ne, sub_mul, one_mul, div_mul_cancel₀ _ h2μ_ne]; ring
    have h1m2q_eq : 1 - 2 * q = 1 / (2 * μ₀ - 1) := by
      dsimp [q]; rw [eq_div_iff h2μ_ne, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2μ_ne]; ring
    have hqt : q * (1 - q) ≤ z := by
      have hEq : q * (1 - q) = μ₀ * (μ₀ - 1) / ((2 * μ₀ - 1) ^ 2) := by
        rw [h1mq_eq]; dsimp [q]; rw [div_mul_div_comm, sq]; ring
      linarith only [hcond, hEq]
    have hμ_eq : (1 - q) / (1 - 2 * q) = μ₀ := by
      rw [h1mq_eq, h1m2q_eq, div_div_div_cancel_right₀ h2μ_ne, div_one]
    have hΦ_ge : ENNReal.ofReal (1 / (1 - q)) ≤ bfsForestSum (zE * 1) 1 := by
      rw [mul_one, bfsForestSum_one_eq_forestSum]
      exact forestSum_ge_of_quad hq0 hq1 hqt
    have h0' : ∀ U Up, IsLeafAdd U Up → (1 : ENNReal) * G U ≤ G Up := fun U Up h => by simpa using hmono U Up h
    have h1' : ∀ U Up, IsLeafSiblingAdd U Up → (1 : ENNReal) * 1 * G U ≤ G Up := fun U Up h => by
      simpa using hmono U Up (IsLeafAdd.of_sibling h)
    have hmain := T_op_ge_tsum_safe hS (z := zE) h0' h1'
    let s_of : AdmPair S → ℕ := fun p => safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS)
    let wE : ℕ → ENNReal := fun k => subWeight zE G S (fun p => s_of p = k)
    have hsumΦ_le : (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * wE k) ≤ T_op zE G Sp := by
      refine le_trans ?_ hmain
      apply tsum_le_tsum; intro k; dsimp only
      rw [ENNReal.ofReal_pow (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hΦ_ge (k + 1)) zero_le
    have hsumΦ_ne : (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * wE k) ≠ ⊤ :=
      ne_top_of_le_ne_top htop hsumΦ_le
    have hwE_ne : ∀ k, wE k ≠ ⊤ := by
      intro k hk
      have hterm := le_tsum (fun k => ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * wE k) k
      have hpos : ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [hk, ENNReal.mul_top hpos] at hterm
      exact hsumΦ_ne (top_unique hterm)
    have hrecE : ∀ k : ℕ, zE * (∑' j : ℕ, wE (k + j)) ≤ wE (k + 1) := by
      intro k
      let Dom := { p : AdmPair S // k ≤ s_of p }
      let Cod := { p : AdmPair S // s_of p = k + 1 }
      let φ : Dom → Cod := fun ⟨⟨U, ⟨w, hw⟩⟩, hle⟩ =>
        ⟨⟨(mapStep1 kS (k + 1) U w).1, ⟨(mapStep1 kS (k + 1) U w).2,
          mapStep1_admissible hw (by omega) (by dsimp [s_of] at hle; omega)⟩⟩,
          (mapStep1_props hS.hk hw (by omega) (by dsimp [s_of] at hle; omega)).2.2.1⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, h1⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, h2⟩ heq
        have hprod : mapStep1 kS (k + 1) U₁ w₁ = mapStep1 kS (k + 1) U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk (by omega) hw₁ hw₂ (by dsimp [s_of] at h1; omega) (by dsimp [s_of] at h2; omega) hprod with ⟨rfl, rfl⟩
        rfl
      have hle_w : ∀ d : Dom, zE * (zE ^ d.1.1.size * G d.1.1) ≤ zE ^ (φ d).1.1.size * G (φ d).1.1 := by
        rintro ⟨⟨U, ⟨w, hw⟩⟩, hle⟩
        set I := posFalse w kS
        set kU := (w.take I).count true
        have hkU : kU ≤ U.size := by
          have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
        have hr2 : k + 1 ≤ 1 + cutSpineLen U kU := by
          have hsc := safeSpineLen_le_cutSpineLen U S w I
          change safeSpineLen U S w I ≤ cutSpineLen U kU at hsc
          change k ≤ safeSpineLen U S w I at hle; omega
        have hsz : (attachAtCut U kU (leafStepAs (k + 1))).size = U.size + 1 := by
          rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length (by omega)]; exact hr2), totalSize_leafStepAs]
        have hG := hmono U _ (isLeafAdd_attachAtCut_leafStep U kU (k + 1) hkU (by omega) hr2)
        change zE * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU (leafStepAs (k + 1))).size * G (attachAtCut U kU (leafStepAs (k + 1)))
        rw [hsz, pow_succ', ← mul_assoc]
        gcongr
      have htail_eq : (∑' j : ℕ, wE (k + j)) = ∑' d : Dom, zE ^ d.1.1.size * G d.1.1 := by
        have h1 := subWeight_tail_eq zE G S (fun _ => True) s_of k
        have h2 : (∑' j : ℕ, subWeight zE G S (fun p => True ∧ s_of p = k + j)) = ∑' j : ℕ, wE (k + j) := by
          apply tsum_congr; intro j; unfold wE subWeight
          let e : { p : AdmPair S // True ∧ s_of p = k + j } ≃ { p : AdmPair S // s_of p = k + j } :=
            ⟨fun ⟨p, hp⟩ => ⟨p, hp.2⟩, fun ⟨p, hp⟩ => ⟨p, ⟨trivial, hp⟩⟩, fun _ => rfl, fun _ => rfl⟩
          exact Equiv.tsum_eq e (fun p : { p : AdmPair S // s_of p = k + j } => zE ^ p.1.1.size * G p.1.1)
        rw [← h2, h1]; unfold subWeight
        let e : { p : AdmPair S // True ∧ k ≤ s_of p } ≃ Dom :=
          ⟨fun ⟨p, hp⟩ => ⟨p, hp.2⟩, fun ⟨p, hp⟩ => ⟨p, ⟨trivial, hp⟩⟩, fun _ => rfl, fun _ => rfl⟩
        exact Equiv.tsum_eq e (fun p : Dom => zE ^ p.1.1.size * G p.1.1)
      rw [htail_eq, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum_of_inj φ hφ_inj _ _ hle_w
    let a : ℕ → ℝ := fun k => (wE k).toReal
    have ha_nn : ∀ k, 0 ≤ a k := fun _ => ENNReal.toReal_nonneg
    have hsumΦ_r : Summable (fun k => (1 / (1 - q)) ^ (k + 1) * a k) := by
      have h1 := ENNReal.summable_toReal hsumΦ_ne
      refine h1.congr fun k => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hsum_a : Summable a := (weighted_sum_ge_abel ha_nn (by rw [one_lt_div (by linarith)]; linarith) hsumΦ_r).1
    have hS_ne : T_op zE G S ≠ ⊤ := ne_top_of_le_ne_top htop (T_op_le_of_isLeafAdd hadd)
    have hrec_r : ∀ k, z * tailSum a k ≤ a (k + 1) := by
      intro k
      have h1 := ENNReal.toReal_mono (hwE_ne (k + 1)) (hrecE k)
      have htail_ne : (∑' j : ℕ, wE (k + j)) ≠ ⊤ := by
        have hle : (∑' j : ℕ, wE (k + j)) ≤ T_op zE G S := by
          rw [← tsum_subWeight_nat zE G S s_of]
          exact tsum_comp_le_tsum_of_injective (fun j₁ j₂ (h : k + j₁ = k + j₂) => by omega) wE
        exact ne_top_of_le_ne_top hS_ne hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hz0),
          ENNReal.tsum_toReal_eq (fun j => hwE_ne (k + j))] at h1
      exact h1
    have hbound := psi0_real_bound ha_nn hz0 hz4 hq0 hq1 hqt hsumΦ_r hrec_r
    rw [hμ_eq] at hbound
    have hTS_eq : (T_op zE G S).toReal = ∑' k, a k := by
      rw [← tsum_subWeight_nat zE G S s_of, ENNReal.tsum_toReal_eq hwE_ne]
    have hΦ_eq : (∑' k, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * wE k).toReal =
        ∑' k, (1 / (1 - q)) ^ (k + 1) * a k := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hwE_ne k))]
      apply tsum_congr; intro k; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hle_real : μ₀ * (T_op zE G S).toReal ≤ (T_op zE G Sp).toReal := by
      calc
        μ₀ * (T_op zE G S).toReal = μ₀ * ∑' k, a k := by rw [hTS_eq]
        _ ≤ ∑' k, (1 / (1 - q)) ^ (k + 1) * a k := hbound
        _ = (∑' k, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * wE k).toReal := hΦ_eq.symm
        _ ≤ (T_op zE G Sp).toReal := ENNReal.toReal_mono htop hsumΦ_le
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hle_real

theorem transfer_psi1 {z : ℝ} {G : PlaneForest → ENNReal}
    (hz0 : 0 < z) (hz316 : z < 3 / 16)
    (hmono : ∀ U Up, IsLeafAdd U Up → G U ≤ G Up)
    {S Sp : PlaneForest} (hsib : IsLeafSiblingAdd S Sp) :
    ENNReal.ofReal ((1 - 3 * z) / (1 - 4 * z)) * T_op (ENNReal.ofReal z) G S ≤
      T_op (ENNReal.ofReal z) G Sp := by
  set zE := ENNReal.ofReal z
  by_cases htop : T_op zE G Sp = ⊤
  · rw [htop]; exact le_top
  · rcases exists_postLeafSibEmbed hsib with ⟨kS, hS⟩
    set q : ℝ := (1 - Real.sqrt (1 - 4 * z)) / 2
    have hdisc : 1 / 4 < 1 - 4 * z := by linarith
    have hsq : Real.sqrt (1 - 4 * z) ^ 2 = 1 - 4 * z := Real.sq_sqrt (by linarith)
    have hsqrt_gt : 1 / 2 < Real.sqrt (1 - 4 * z) := by
      have : (1 / 2 : ℝ) < Real.sqrt (1 - 4 * z) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact this
    have hsqrt_lt : Real.sqrt (1 - 4 * z) < 1 := by nlinarith
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq4 : q < 1 / 4 := by dsimp [q]; linarith
    have h1mq_pos : 0 < 1 - q := by linarith
    have hqz : q * (1 - q) = z := by dsimp [q]; nlinarith
    have hΦ_ge : ENNReal.ofReal (1 / (1 - q)) ≤ forestSum zE :=
      forestSum_ge_of_quad hq0 (by linarith) (le_of_eq hqz)
    let s_of : AdmPair S → ℕ := fun p => safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS)
    let isA : AdmPair S → Prop := fun p => posFalse p.2.1 kS = posFalse p.2.1 (kS - 1) + 1
    let isB : AdmPair S → Prop := fun p => posFalse p.2.1 (kS - 1) + 1 < posFalse p.2.1 kS
    have hAB_part : ∀ p : AdmPair S, isA p ∨ isB p := by
      intro p
      have hlt : posFalse p.2.1 (kS - 1) < posFalse p.2.1 kS :=
        posFalse_strictMono p.2.1 (by have := hS.hk_pos; omega) (by rw [p.2.2.2.1]; exact hS.hk)
      dsimp [isA, isB]; omega
    let aE : ℕ → ENNReal := fun k => subWeight zE G S (fun p => isA p ∧ s_of p = k)
    let bE : ℕ → ENNReal := fun k => subWeight zE G S (fun p => isB p ∧ s_of p = k)
    have hW_eq_ab : ∀ k, subWeight zE G S (fun p => s_of p = k) = aE k + bE k := by
      intro k
      unfold aE bE subWeight
      rw [ennreal_tsum_add_sum]
      let e : ({ p : AdmPair S // isA p ∧ s_of p = k } ⊕ { p : AdmPair S // isB p ∧ s_of p = k }) ≃
          { p : AdmPair S // s_of p = k } :=
        { toFun := Sum.elim (fun ⟨p, hp⟩ => ⟨p, hp.2⟩) (fun ⟨p, hp⟩ => ⟨p, hp.2⟩)
          invFun := fun ⟨p, hp⟩ =>
            if h : isA p then Sum.inl ⟨p, ⟨h, hp⟩⟩
            else Sum.inr ⟨p, ⟨(hAB_part p).resolve_left h, hp⟩⟩
          left_inv := by
            rintro (⟨p, ⟨hA, hk⟩⟩ | ⟨p, ⟨hB, hk⟩⟩)
            · simp [hA]
            · have hnA : ¬ isA p := by dsimp [isA, isB] at hB ⊢; omega
              simp [hnA]
          right_inv := fun ⟨p, hp⟩ => by by_cases h : isA p <;> simp [h] }
      rw [← Equiv.tsum_eq e (fun p : { p : AdmPair S // s_of p = k } => zE ^ p.1.1.size * G p.1.1)]
      apply tsum_congr; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
    let Dom1 := Σ p : AdmPair S, { As : List PlaneForest // As.length = 1 + s_of p }
    let Dom2 := { p : AdmPair S // isB p ∧ s_of p = 0 } × PlaneForest
    let φ1 : Dom1 → AdmPair Sp := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩ =>
      ⟨(mapAttach kS U w As).1, ⟨(mapAttach kS U w As).2,
        mapAttach_admissible hS.toPostLeafEmbed hw (le_of_eq hAs)⟩⟩
    let φ2 : Dom2 → AdmPair Sp := fun ⟨⟨⟨U, ⟨w, hw⟩⟩, ⟨hB, _⟩⟩, A1⟩ =>
      ⟨(mapB0 kS U w A1).1, ⟨(mapB0 kS U w A1).2, mapB0_admissible hS hw hB⟩⟩
    have hφ1_inj : Function.Injective φ1 := by
      rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨As₁, hAs₁⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨As₂, hAs₂⟩⟩ heq
      have hprod : mapAttach kS U₁ w₁ As₁ = mapAttach kS U₂ w₂ As₂ :=
        Prod.ext (congrArg Sigma.fst heq) (congrArg (fun p : AdmPair Sp => p.2.1) heq)
      rcases mapAttach_injective hS.hk hw₁ hw₂ hAs₁ hAs₂ hprod with ⟨rfl, rfl, rfl⟩; rfl
    have hφ2_inj : Function.Injective φ2 := by
      rintro ⟨⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨hB₁, _⟩⟩, A₁⟩ ⟨⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨hB₂, _⟩⟩, A₂⟩ heq
      have hprod : mapB0 kS U₁ w₁ A₁ = mapB0 kS U₂ w₂ A₂ :=
        Prod.ext (congrArg Sigma.fst heq) (congrArg (fun p : AdmPair Sp => p.2.1) heq)
      rcases mapB0_injective hS hw₁ hw₂ hB₁ hB₂ hprod with ⟨rfl, rfl, rfl⟩; rfl
    have hdisj : ∀ d1 d2, φ1 d1 ≠ φ2 d2 := by
      rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨As₁, hAs₁⟩⟩ ⟨⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨hB₂, h0₂⟩⟩, A₂⟩ heq
      have hprod : mapAttach kS U₁ w₁ As₁ = mapB0 kS U₂ w₂ A₂ :=
        Prod.ext (congrArg Sigma.fst heq) (congrArg (fun p : AdmPair Sp => p.2.1) heq)
      exact mapAttach_disjoint_mapB0 hS hw₁ hw₂ (le_of_eq hAs₁) hB₂ h0₂ hprod
    have h0' : ∀ U Up, IsLeafAdd U Up → (1 : ENNReal) * G U ≤ G Up := fun U Up h => by simpa using hmono U Up h
    have h1' : ∀ U Up, IsLeafSiblingAdd U Up → (1 : ENNReal) * 1 * G U ≤ G Up := fun U Up h => by
      simpa using hmono U Up (IsLeafAdd.of_sibling h)
    have hle1 : ∀ d : Dom1, listBfsWeight (zE * 1) 1 d.2.1 * (zE ^ d.1.1.size * G d.1.1) ≤
        zE ^ (φ1 d).1.size * G (φ1 d).1 := by
      rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨As, hAs⟩⟩
      set I := posFalse w kS; set kU := (w.take I).count true
      have hkU : kU ≤ U.size := by
        have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
      have hAs_le : As.length ≤ 1 + cutSpineLen U kU := by
        have hsc := safeSpineLen_le_cutSpineLen U S w I
        change safeSpineLen U S w I ≤ cutSpineLen U kU at hsc
        change As.length = 1 + safeSpineLen U S w I at hAs; omega
      have hsz := size_attachAtCut U kU As hkU hAs_le
      have hG := G_attachAtCut_ge h0' h1' U kU As hkU hAs_le
      change listBfsWeight (zE * 1) 1 As * (zE ^ U.size * G U) ≤
        zE ^ (attachAtCut U kU As).size * G (attachAtCut U kU As)
      rw [hsz, pow_add]
      calc
        listBfsWeight (zE * 1) 1 As * (zE ^ U.size * G U)
          = zE ^ U.size * (zE ^ totalSize As * (listBfsWeight 1 1 As * G U)) := by
            rw [← listBfsWeight_mul_pow]; ring
        _ ≤ zE ^ U.size * (zE ^ totalSize As * G (attachAtCut U kU As)) := by gcongr
        _ = zE ^ U.size * zE ^ totalSize As * G (attachAtCut U kU As) := by ring
    have hle2 : ∀ d : Dom2, zE ^ d.2.size * (zE ^ d.1.1.1.size * G d.1.1.1) ≤
        zE ^ (φ2 d).1.size * G (φ2 d).1 := by
      rintro ⟨⟨⟨U, ⟨w, hw⟩⟩, ⟨hB, _⟩⟩, A1⟩
      set J := posFalse w kS - 1; set kU' := (w.take J).count true
      have hkU' : kU' ≤ U.size := by
        have := count_take_mono true w (p₁ := J) (p₂ := w.length) (by have := posFalse_le_length w kS; omega)
        rw [List.take_length, hw.1] at this; exact this
      have hsz := size_attachAtCut U kU' [A1] hkU' (by simp)
      have hG := G_attachAtCut_ge h0' h1' U kU' [A1] hkU' (by simp)
      simp only [totalSize_cons, totalSize_nil, Nat.add_zero] at hsz
      simp only [listBfsWeight, (bfs_one_eq_pow (1 : ENNReal)).2.2, one_pow, mul_one, one_mul] at hG
      change zE ^ A1.size * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU' [A1]).size * G (attachAtCut U kU' [A1])
      rw [hsz, pow_add]
      calc
        zE ^ A1.size * (zE ^ U.size * G U) = zE ^ U.size * zE ^ A1.size * G U := by ring
        _ ≤ zE ^ U.size * zE ^ A1.size * G (attachAtCut U kU' [A1]) := by gcongr
    have hdisj_sum : (∑' d : Dom1, listBfsWeight (zE * 1) 1 d.2.1 * (zE ^ d.1.1.size * G d.1.1)) +
        (∑' d : Dom2, zE ^ d.2.size * (zE ^ d.1.1.1.size * G d.1.1.1)) ≤ T_op zE G Sp :=
      tsum_add_tsum_le_of_disjoint φ1 φ2 hφ1_inj hφ2_inj hdisj _ _ _ hle1 hle2
    have hsum1_eq : (∑' d : Dom1, listBfsWeight (zE * 1) 1 d.2.1 * (zE ^ d.1.1.size * G d.1.1)) =
        ∑' k : ℕ, (forestSum zE) ^ (k + 1) * (aE k + bE k) := by
      rw [tsum_sigma']
      have hinner : ∀ p : AdmPair S,
          (∑' As : { As : List PlaneForest // As.length = 1 + s_of p },
            listBfsWeight (zE * 1) 1 As.1 * (zE ^ p.1.size * G p.1)) =
          (forestSum zE) ^ (s_of p + 1) * (zE ^ p.1.size * G p.1) := by
        intro p
        rw [ENNReal.tsum_mul_right, tsum_listBfsWeight, mul_one, bfsForestSum_one_eq_forestSum, Nat.add_comm]
      simp_rw [hinner]
      let e : (Σ k : ℕ, { p : AdmPair S // s_of p = k }) ≃ AdmPair S :=
        ⟨fun ⟨_, ⟨p, _⟩⟩ => p, fun p => ⟨s_of p, ⟨p, rfl⟩⟩, fun ⟨_, ⟨_, hk⟩⟩ => by subst hk; rfl, fun _ => rfl⟩
      rw [← Equiv.tsum_eq e, tsum_sigma']
      apply tsum_congr; intro k
      rw [← hW_eq_ab k]; unfold subWeight; rw [← ENNReal.tsum_mul_left]
      apply tsum_congr; rintro ⟨p, hp⟩; dsimp only [e, Equiv.coe_fn_mk]; rw [hp]
    have hsum2_eq : (∑' d : Dom2, zE ^ d.2.size * (zE ^ d.1.1.1.size * G d.1.1.1)) =
        forestSum zE * bE 0 := by
      rw [tsum_prod']
      unfold bE subWeight forestSum
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr; intro p; dsimp only
      rw [ENNReal.tsum_mul_right, mul_comm]
    rw [hsum1_eq, hsum2_eq] at hdisj_sum
    have hmain_le : (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) +
        ENNReal.ofReal (1 / (1 - q)) * bE 0 ≤ T_op zE G Sp := by
      refine le_trans ?_ hdisj_sum
      gcongr
      rw [ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' hΦ_ge (k + 1)
    have hmain_ne : (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) +
        ENNReal.ofReal (1 / (1 - q)) * bE 0 ≠ ⊤ := ne_top_of_le_ne_top htop hmain_le
    have hsumΦ_ne : (∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) ≠ ⊤ :=
      (ENNReal.add_ne_top.mp hmain_ne).1
    have haE_ne : ∀ k, aE k ≠ ⊤ := by
      intro k hk
      have hterm := le_tsum (fun k => ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) k
      have hpos : ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [hk, top_add, ENNReal.mul_top hpos] at hterm
      exact hsumΦ_ne (top_unique hterm)
    have hbE_ne : ∀ k, bE k ≠ ⊤ := by
      intro k hk
      have hterm := le_tsum (fun k => ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) k
      have hpos : ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [hk, add_top, ENNReal.mul_top hpos] at hterm
      exact hsumΦ_ne (top_unique hterm)
    have hrecAE : ∀ k : ℕ, zE * (∑' j : ℕ, aE (k + j)) ≤ aE (k + 1) := by
      intro k
      rw [subWeight_tail_eq zE G S isA s_of k]
      let Dom := { p : AdmPair S // isA p ∧ k ≤ s_of p }
      let Cod := { p : AdmPair S // isA p ∧ s_of p = k + 1 }
      let φ : Dom → Cod := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨hA, hle⟩⟩ =>
        let pr := mapStep0_props hS hw hA (by omega : 1 ≤ k + 1) (by dsimp [s_of] at hle; omega)
        ⟨⟨(mapStep0 kS (k + 1) U w).1, ⟨(mapStep0 kS (k + 1) U w).2, pr.1⟩⟩, ⟨pr.2.1, pr.2.2⟩⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨hA₁, h1⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨hA₂, h2⟩⟩ heq
        have hprod : mapStep0 kS (k + 1) U₁ w₁ = mapStep0 kS (k + 1) U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep0_injective hS (by omega) hw₁ hw₂ hA₁ hA₂ (by dsimp [s_of] at h1; omega) (by dsimp [s_of] at h2; omega) hprod with ⟨rfl, rfl⟩
        rfl
      unfold aE subWeight; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum_of_inj φ hφ_inj _ _ ?_
      rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨hA, hle⟩⟩
      set I0 := posFalse w (kS - 1); set kU := (w.take I0).count true
      have hkU : kU ≤ U.size := by
        have := count_take_mono true w (posFalse_le_length w (kS - 1)); rw [List.take_length, hw.1] at this; exact this
      have hsafe01 := safeSpineLen_eq_at_leaf_sib hw hS.hk_pos hS.hk rfl hS.sib_no_desc
      have hr2 : k + 1 ≤ 1 + cutSpineLen U kU := by
        have hsc := safeSpineLen_le_cutSpineLen U S w I0
        change safeSpineLen U S w I0 ≤ cutSpineLen U kU at hsc
        change posFalse w kS = I0 + 1 at hA
        change k ≤ safeSpineLen U S w (posFalse w kS) at hle
        change safeSpineLen U S w I0 = safeSpineLen U S w (I0 + 1) at hsafe01
        rw [hA, ← hsafe01] at hle; omega
      have hsz : (attachAtCut U kU (leafStepAs (k + 1))).size = U.size + 1 := by
        rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length (by omega)]; exact hr2), totalSize_leafStepAs]
      have hG := hmono U _ (isLeafAdd_attachAtCut_leafStep U kU (k + 1) hkU (by omega) hr2)
      change zE * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU (leafStepAs (k + 1))).size * G (attachAtCut U kU (leafStepAs (k + 1)))
      rw [hsz, pow_succ', ← mul_assoc]; gcongr
    have hmapB : ∀ (r : ℕ) (Q : AdmPair S → Prop), 1 ≤ r →
        (∀ p, Q p → r ≤ 1 + s_of p) →
        zE * subWeight zE G S Q ≤ bE r := by
      intro r Q hr1 hQr
      let Dom := { p : AdmPair S // Q p }
      let Cod := { p : AdmPair S // isB p ∧ s_of p = r }
      have hmemB : ∀ (U : PlaneForest) (w : List Bool) (hw : Admissible U S w)
          (hr2 : r ≤ 1 + safeSpineLen U S w (posFalse w kS)),
          posFalse (mapStep1 kS r U w).2 (kS - 1) + 1 < posFalse (mapStep1 kS r U w).2 kS := by
        intro U w hw hr2
        have hpr := mapStep1_props hS.hk hw hr1 hr2
        set wp := (mapStep1 kS r U w).2
        have hprev := hpr.2.1
        have hlt : posFalse wp (kS - 1) < posFalse wp kS :=
          posFalse_strictMono wp (by have := hS.hk_pos; omega) (by rw [(mapStep1_admissible hw hr1 hr2).2.1]; exact hS.hk)
        by_contra hnot
        have heq : posFalse wp (kS - 1) = posFalse wp kS - 1 := by omega
        have hfl := getElem_posFalse wp (kS - 1) (by rw [(mapStep1_admissible hw hr1 hr2).2.1]; have := hS.hk_pos; have := hS.hk; omega)
        have hEq_get : wp[posFalse wp kS - 1]'(by
            have h1 : posFalse wp kS = posFalse w kS + 1 := hpr.1
            have h2 : wp.length = w.length + 1 := spliceT_length (posFalse_le_length w kS)
            have h3 := posFalse_le_length w kS; omega) = false := by
          simpa [heq] using hfl
        rw [hprev] at hEq_get; cases hEq_get
      let φ : Dom → Cod := fun ⟨⟨U, ⟨w, hw⟩⟩, hQ⟩ =>
        have hr2 := hQr ⟨U, ⟨w, hw⟩⟩ hQ
        ⟨⟨(mapStep1 kS r U w).1, ⟨(mapStep1 kS r U w).2, mapStep1_admissible hw hr1 hr2⟩⟩,
          ⟨hmemB U w hw hr2, (mapStep1_props hS.hk hw hr1 hr2).2.2.1⟩⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, h1⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, h2⟩ heq
        have hprod : mapStep1 kS r U₁ w₁ = mapStep1 kS r U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk hr1 hw₁ hw₂ (hQr _ h1) (hQr _ h2) hprod with ⟨rfl, rfl⟩
        rfl
      unfold bE subWeight; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum_of_inj φ hφ_inj _ _ ?_
      rintro ⟨⟨U, ⟨w, hw⟩⟩, hQ⟩
      set I := posFalse w kS; set kU := (w.take I).count true
      have hkU : kU ≤ U.size := by
        have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
      have hr2 : r ≤ 1 + cutSpineLen U kU := by
        have h1 := hQr ⟨U, ⟨w, hw⟩⟩ hQ; have hsc := safeSpineLen_le_cutSpineLen U S w I
        change safeSpineLen U S w I ≤ cutSpineLen U kU at hsc
        change r ≤ 1 + safeSpineLen U S w I at h1; omega
      have hsz : (attachAtCut U kU (leafStepAs r)).size = U.size + 1 := by
        rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length hr1]; exact hr2), totalSize_leafStepAs]
      have hG := hmono U _ (isLeafAdd_attachAtCut_leafStep U kU r hkU hr1 hr2)
      change zE * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU (leafStepAs r)).size * G (attachAtCut U kU (leafStepAs r))
      rw [hsz, pow_succ', ← mul_assoc]; gcongr
    have hrecB1E : zE * ((∑' j, aE j) + (∑' j, bE (1 + j))) ≤ bE 1 := by
      have h1 : (∑' j, aE j) + (∑' j, bE (1 + j)) =
          subWeight zE G S (fun p => isA p ∨ (isB p ∧ 1 ≤ s_of p)) := by
        have hA_eq : (∑' j, aE j) = subWeight zE G S isA := tsum_subWeight_nat_pred zE G S isA s_of
        have hB_eq : (∑' j, bE (1 + j)) = subWeight zE G S (fun p => isB p ∧ 1 ≤ s_of p) :=
          subWeight_tail_eq zE G S isB s_of 1
        rw [hA_eq, hB_eq]; unfold subWeight; rw [ennreal_tsum_add_sum]
        let e : ({ p : AdmPair S // isA p } ⊕ { p : AdmPair S // isB p ∧ 1 ≤ s_of p }) ≃
            { p : AdmPair S // isA p ∨ (isB p ∧ 1 ≤ s_of p) } :=
          { toFun := Sum.elim (fun ⟨p, h⟩ => ⟨p, Or.inl h⟩) (fun ⟨p, h⟩ => ⟨p, Or.inr h⟩)
            invFun := fun ⟨p, hp⟩ =>
              if h : isA p then Sum.inl ⟨p, h⟩ else Sum.inr ⟨p, hp.resolve_left h⟩
            left_inv := by
              rintro (⟨p, hA⟩ | ⟨p, ⟨hB, _⟩⟩)
              · simp [hA]
              · have hnA : ¬ isA p := by dsimp [isA, isB] at hB ⊢; omega
                simp [hnA]
            right_inv := fun ⟨p, hp⟩ => by by_cases h : isA p <;> simp [h] }
        rw [← Equiv.tsum_eq e (fun p : { p : AdmPair S // isA p ∨ (isB p ∧ 1 ≤ s_of p) } => zE ^ p.1.1.size * G p.1.1)]
        apply tsum_congr; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      rw [h1]
      exact hmapB 1 _ (le_refl 1) (fun _ _ => by omega)
    have hrecBE : ∀ k : ℕ, zE * ((∑' j, aE (k + 1 + j)) + (∑' j, bE (k + 1 + j))) ≤ bE (k + 2) := by
      intro k
      have h1 : (∑' j, aE (k + 1 + j)) + (∑' j, bE (k + 1 + j)) =
          subWeight zE G S (fun p => k + 1 ≤ s_of p) := by
        rw [subWeight_tail_eq zE G S isA s_of (k + 1), subWeight_tail_eq zE G S isB s_of (k + 1)]
        unfold subWeight; rw [ennreal_tsum_add_sum]
        let e : ({ p : AdmPair S // isA p ∧ k + 1 ≤ s_of p } ⊕ { p : AdmPair S // isB p ∧ k + 1 ≤ s_of p }) ≃
            { p : AdmPair S // k + 1 ≤ s_of p } :=
          { toFun := Sum.elim (fun ⟨p, h⟩ => ⟨p, h.2⟩) (fun ⟨p, h⟩ => ⟨p, h.2⟩)
            invFun := fun ⟨p, hp⟩ =>
              if h : isA p then Sum.inl ⟨p, ⟨h, hp⟩⟩ else Sum.inr ⟨p, ⟨(hAB_part p).resolve_left h, hp⟩⟩
            left_inv := by
              rintro (⟨p, ⟨hA, _⟩⟩ | ⟨p, ⟨hB, _⟩⟩)
              · simp [hA]
              · have hnA : ¬ isA p := by dsimp [isA, isB] at hB ⊢; omega
                simp [hnA]
            right_inv := fun ⟨p, hp⟩ => by by_cases h : isA p <;> simp [h] }
        rw [← Equiv.tsum_eq e (fun p : { p : AdmPair S // k + 1 ≤ s_of p } => zE ^ p.1.1.size * G p.1.1)]
        apply tsum_congr; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      rw [h1]
      exact hmapB (k + 2) _ (by omega) (fun _ hp => by omega)
    let a : ℕ → ℝ := fun k => (aE k).toReal
    let b : ℕ → ℝ := fun k => (bE k).toReal
    have ha_nn : ∀ k, 0 ≤ a k := fun _ => ENNReal.toReal_nonneg
    have hb_nn : ∀ k, 0 ≤ b k := fun _ => ENNReal.toReal_nonneg
    have hsumΦ_r : Summable (fun k => (1 / (1 - q)) ^ (k + 1) * (a k + b k)) := by
      have h1 := ENNReal.summable_toReal hsumΦ_ne
      refine h1.congr fun k => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (haE_ne k) (hbE_ne k)]
    have hS_ne : T_op zE G S ≠ ⊤ := ne_top_of_le_ne_top htop (T_op_le_of_isLeafAdd (IsLeafAdd.of_sibling hsib))
    have ha_sum_ne : ∀ k, (∑' j, aE (k + j)) ≠ ⊤ := by
      intro k
      refine ne_top_of_le_ne_top hS_ne ?_
      rw [← tsum_subWeight_nat zE G S s_of]
      refine le_trans (tsum_le_tsum (g := fun j => subWeight zE G S (fun p => s_of p = k + j))
        fun j => by dsimp only; rw [hW_eq_ab]; exact le_self_add) ?_
      exact tsum_comp_le_tsum_of_injective (fun j₁ j₂ (h : k + j₁ = k + j₂) => by omega)
        (fun n => subWeight zE G S (fun p => s_of p = n))
    have hb_sum_ne : ∀ k, (∑' j, bE (k + j)) ≠ ⊤ := by
      intro k
      refine ne_top_of_le_ne_top hS_ne ?_
      rw [← tsum_subWeight_nat zE G S s_of]
      refine le_trans (tsum_le_tsum (g := fun j => subWeight zE G S (fun p => s_of p = k + j))
        fun j => by dsimp only; rw [hW_eq_ab]; exact le_add_self) ?_
      exact tsum_comp_le_tsum_of_injective (fun j₁ j₂ (h : k + j₁ = k + j₂) => by omega)
        (fun n => subWeight zE G S (fun p => s_of p = n))
    have hrecA_r : ∀ k, q * (1 - q) * tailSum a k ≤ a (k + 1) := by
      intro k; rw [hqz]
      have h1 := ENNReal.toReal_mono (haE_ne (k + 1)) (hrecAE k)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hz0),
          ENNReal.tsum_toReal_eq (fun j => haE_ne (k + j))] at h1
      exact h1
    have hrecB1_r : q * (1 - q) * (tailSum a 0 + tailSum b 1) ≤ b 1 := by
      rw [hqz]
      have h1 := ENNReal.toReal_mono (hbE_ne 1) hrecB1E
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hz0),
          ENNReal.toReal_add (by simpa using ha_sum_ne 0) (hb_sum_ne 1),
          ENNReal.tsum_toReal_eq haE_ne, ENNReal.tsum_toReal_eq (fun j => hbE_ne (1 + j))] at h1
      simpa [tailSum] using h1
    have hrecB_r : ∀ k, q * (1 - q) * (tailSum a (k + 1) + tailSum b (k + 1)) ≤ b (k + 2) := by
      intro k; rw [hqz]
      have h1 := ENNReal.toReal_mono (hbE_ne (k + 2)) (hrecBE k)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hz0),
          ENNReal.toReal_add (ha_sum_ne (k + 1)) (hb_sum_ne (k + 1)),
          ENNReal.tsum_toReal_eq (fun j => haE_ne (k + 1 + j)),
          ENNReal.tsum_toReal_eq (fun j => hbE_ne (k + 1 + j))] at h1
      exact h1
    have hbound := psi1_real_bound ha_nn hb_nn hq0 hq4 hsumΦ_r hrecA_r hrecB1_r hrecB_r
    rw [hqz] at hbound
    have hTS_eq : (T_op zE G S).toReal = tailSum a 0 + tailSum b 1 + b 0 := by
      have hsum_ab : Summable (fun k => a k + b k) :=
        (weighted_sum_ge_abel (fun k => add_nonneg (ha_nn k) (hb_nn k))
          (by rw [one_lt_div (by linarith)]; linarith) hsumΦ_r).1
      have hsum_a : Summable a := Summable.of_nonneg_of_le ha_nn (fun k => by linarith [hb_nn k]) hsum_ab
      have hsum_b : Summable b := Summable.of_nonneg_of_le hb_nn (fun k => by linarith [ha_nn k]) hsum_ab
      rw [← tsum_subWeight_nat zE G S s_of, ENNReal.tsum_toReal_eq (fun k => by rw [hW_eq_ab]; exact ENNReal.add_ne_top.mpr ⟨haE_ne k, hbE_ne k⟩)]
      have h1 : (∑' k, (subWeight zE G S (fun p => s_of p = k)).toReal) = ∑' k, (a k + b k) := by
        apply tsum_congr; intro k; rw [hW_eq_ab k, ENNReal.toReal_add (haE_ne k) (hbE_ne k)]
      rw [h1, hsum_a.tsum_add hsum_b, ← tailSum_zero a, ← tailSum_zero b, tailSum_eq_add hsum_b 0]
      ring
    have hRHS_eq : ((∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) +
        ENNReal.ofReal (1 / (1 - q)) * bE 0).toReal =
        (∑' k, (1 / (1 - q)) ^ (k + 1) * (a k + b k)) + (1 / (1 - q)) * b 0 := by
      rw [ENNReal.toReal_add hsumΦ_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hbE_ne 0)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨haE_ne k, hbE_ne k⟩))]
      congr 1; apply tsum_congr; intro k
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (haE_ne k) (hbE_ne k)]
    have hle_real : ((1 - 3 * z) / (1 - 4 * z)) * (T_op zE G S).toReal ≤ (T_op zE G Sp).toReal := by
      calc
        ((1 - 3 * z) / (1 - 4 * z)) * (T_op zE G S).toReal
          = ((1 - 3 * z) / (1 - 4 * z)) * (tailSum a 0 + tailSum b 1 + b 0) := by rw [hTS_eq]
        _ ≤ (∑' k, (1 / (1 - q)) ^ (k + 1) * (a k + b k)) + (1 / (1 - q)) * b 0 := hbound
        _ = ((∑' k : ℕ, ENNReal.ofReal ((1 / (1 - q)) ^ (k + 1)) * (aE k + bE k)) +
            ENNReal.ofReal (1 / (1 - q)) * bE 0).toReal := hRHS_eq.symm
        _ ≤ (T_op zE G Sp).toReal := ENNReal.toReal_mono htop hmain_le
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    exact ENNReal.ofReal_le_ofReal hle_real

theorem transfer_bfs_step2 {z μ₀ μ₁ T2_lo q_eff_lo : ℝ} {G : PlaneForest → ENNReal}
    (hz0 : 0 < z) (hμ0 : 1 < μ₀) (hμ01 : μ₀ ≤ μ₁)
    (hT2_pos : 0 < T2_lo) (hgT : (μ₁ / μ₀) * T2_lo < 1)
    (hmid : 2 * (μ₁ / μ₀) * T2_lo < 1 + (μ₁ / μ₀ - 1) * (z * μ₀))
    (hquad : (μ₁ / μ₀) * T2_lo * T2_lo - (1 + (μ₁ / μ₀ - 1) * (z * μ₀)) * T2_lo + z * μ₀ > 0)
    (hden : 0 < 1 - (z * μ₁ - z * μ₀))
    (hteff4 : z * μ₀ / (1 - (z * μ₁ - z * μ₀)) < 1 / 4)
    (hq0 : 0 < q_eff_lo) (hq2 : q_eff_lo < 1 / 2)
    (hqt : q_eff_lo * (1 - q_eff_lo) < z * μ₀ / (1 - (z * μ₁ - z * μ₀)))
    (hqΦ : q_eff_lo * (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) < 1)
    (hG0 : ∀ U Up, IsLeafAdd U Up → ENNReal.ofReal μ₀ * G U ≤ G Up)
    (hG1 : ∀ U Up, IsLeafSiblingAdd U Up → ENNReal.ofReal μ₁ * G U ≤ G Up)
    {S Sp : PlaneForest} (hadd : IsLeafAdd S Sp) :
    let Φ2 := 1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)
    let w1 := z * μ₀ / (1 - q_eff_lo)
    ENNReal.ofReal (Φ2 + (Φ2 - 1) * Φ2 * w1 / (1 - q_eff_lo * Φ2)) *
      T_op (ENNReal.ofReal z) G S ≤ T_op (ENNReal.ofReal z) G Sp := by
  intro Φ2 w1
  set zE := ENNReal.ofReal z
  set μ0E := ENNReal.ofReal μ₀
  set γ : ℝ := μ₁ / μ₀
  set γE := ENNReal.ofReal γ
  by_cases htop : T_op zE G Sp = ⊤
  · rw [htop]; exact le_top
  · rcases exists_postLeafEmbed hadd with ⟨kS, hS⟩
    have hγ_ge : 1 ≤ γ := by dsimp [γ]; rw [one_le_div (by linarith)]; linarith
    have hγμ : γE * μ0E = ENNReal.ofReal μ₁ := by
      dsimp [γE, μ0E, γ]; rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
    have hG1' : ∀ U Up, IsLeafSiblingAdd U Up → γE * μ0E * G U ≤ G Up := by
      rw [hγμ]; exact hG1
    have hΦ2_ge : ENNReal.ofReal Φ2 ≤ bfsForestSum (zE * μ0E) γE := by
      have hzμ : zE * μ0E = ENNReal.ofReal (z * μ₀) := by
        dsimp [zE, μ0E]; rw [← ENNReal.ofReal_mul (le_of_lt hz0)]
      rw [hzμ]
      exact bfsForestSum_ge_of_cert (mul_pos hz0 (by linarith)) hγ_ge hT2_pos hgT hmid hquad
    have hΦ2_gt : 1 < Φ2 := by
      dsimp [Φ2]; have : 0 < T2_lo / (1 - γ * T2_lo) := div_pos hT2_pos (by linarith); linarith
    have hmain := T_op_ge_tsum_safe hS (z := zE) hG0 hG1'
    let s_of : AdmPair S → ℕ := fun p => safeSpineLen p.1 S p.2.1 (posFalse p.2.1 kS)
    let c_of : AdmPair S → ℕ := fun p => cutSpineLen p.1 ((p.2.1.take (posFalse p.2.1 kS)).count true)
    let wE : ℕ → ENNReal := fun k => subWeight zE G S (fun p => s_of p = k)
    let pE : ℕ → ENNReal := fun k => subWeight zE G S (fun p => s_of p = k ∧ c_of p = k)
    have hpE_le_wE : ∀ k, pE k ≤ wE k := by
      intro k; unfold pE wE subWeight
      exact tsum_le_tsum_of_inj (fun p : { p : AdmPair S // s_of p = k ∧ c_of p = k } => (⟨p.1, p.2.1⟩ : { p : AdmPair S // s_of p = k }))
        (fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (congrArg (fun x : { p : AdmPair S // s_of p = k } => x.1) h)) _ _ (fun _ => le_refl _)
    have hsumΦ_le : (∑' k : ℕ, ENNReal.ofReal (Φ2 ^ (k + 1)) * wE k) ≤ T_op zE G Sp := by
      refine le_trans ?_ hmain
      apply tsum_le_tsum; intro k; dsimp only
      rw [ENNReal.ofReal_pow (by linarith)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hΦ2_ge (k + 1)) zero_le
    have hsumΦ_ne : (∑' k : ℕ, ENNReal.ofReal (Φ2 ^ (k + 1)) * wE k) ≠ ⊤ :=
      ne_top_of_le_ne_top htop hsumΦ_le
    have hwE_ne : ∀ k, wE k ≠ ⊤ := by
      intro k hk
      have hterm := le_tsum (fun k => ENNReal.ofReal (Φ2 ^ (k + 1)) * wE k) k
      have hpos : ENNReal.ofReal (Φ2 ^ (k + 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [hk, ENNReal.mul_top hpos] at hterm
      exact hsumΦ_ne (top_unique hterm)
    have hpE_ne : ∀ k, pE k ≠ ⊤ := fun k => ne_top_of_le_ne_top (hwE_ne k) (hpE_le_wE k)
    have hw1E : zE * μ0E * T_op zE G S ≤ wE 1 := by
      let φ : AdmPair S → { p : AdmPair S // s_of p = 1 } := fun ⟨U, ⟨w, hw⟩⟩ =>
        ⟨⟨(mapStep1 kS 1 U w).1, ⟨(mapStep1 kS 1 U w).2, mapStep1_admissible hw (le_refl 1) (by omega)⟩⟩,
          (mapStep1_props hS.hk hw (le_refl 1) (by omega)).2.2.1⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨U₁, ⟨w₁, hw₁⟩⟩ ⟨U₂, ⟨w₂, hw₂⟩⟩ heq
        have hprod : mapStep1 kS 1 U₁ w₁ = mapStep1 kS 1 U₂ w₂ :=
          Prod.ext (congrArg (fun x => x.1.1) heq) (congrArg (fun x => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk (le_refl 1) hw₁ hw₂ (by omega) (by omega) hprod with ⟨rfl, rfl⟩; rfl
      unfold wE subWeight T_op; rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum_of_inj φ hφ_inj _ _ ?_
      rintro ⟨U, ⟨w, hw⟩⟩
      set I := posFalse w kS; set kU := (w.take I).count true
      have hkU : kU ≤ U.size := by
        have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
      have hsz : (attachAtCut U kU (leafStepAs 1)).size = U.size + 1 := by
        rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length (le_refl 1)]; omega), totalSize_leafStepAs]
      have hG := hG0 U _ (isLeafAdd_attachAtCut_leafStep U kU 1 hkU (le_refl 1) (by omega))
      change zE * μ0E * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU (leafStepAs 1)).size * G (attachAtCut U kU (leafStepAs 1))
      rw [hsz, pow_succ']
      calc
        zE * μ0E * (zE ^ U.size * G U) = zE * zE ^ U.size * (μ0E * G U) := by ring
        _ ≤ zE * zE ^ U.size * G (attachAtCut U kU (leafStepAs 1)) := by gcongr
    have hpkE : ∀ k : ℕ, 1 ≤ k →
        ENNReal.ofReal (z * μ₀) * subWeight zE G S (fun p => k ≤ s_of p ∧ ¬ (s_of p = k + 1 ∧ c_of p = k + 1)) +
        ENNReal.ofReal (z * μ₁) * pE (k + 1) ≤ pE (k + 1) := by
      intro k hk
      let Q1 : AdmPair S → Prop := fun p => k ≤ s_of p ∧ ¬ (s_of p = k + 1 ∧ c_of p = k + 1)
      let Q2 : AdmPair S → Prop := fun p => s_of p = k + 1 ∧ c_of p = k + 1
      let Cod := { p : AdmPair S // s_of p = k + 1 ∧ c_of p = k + 1 }
      let φ1 : { p : AdmPair S // Q1 p } → Cod := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨hle, _⟩⟩ =>
        let pr := mapStep1_props hS.hk hw (by omega : 1 ≤ k + 1) (by dsimp [s_of] at hle; omega)
        ⟨⟨(mapStep1 kS (k + 1) U w).1, ⟨(mapStep1 kS (k + 1) U w).2, mapStep1_admissible hw (by omega) (by dsimp [s_of] at hle; omega)⟩⟩,
          ⟨pr.2.2.1, pr.2.2.2⟩⟩
      let φ2 : { p : AdmPair S // Q2 p } → Cod := fun ⟨⟨U, ⟨w, hw⟩⟩, ⟨hs, _⟩⟩ =>
        let pr := mapStep1_props hS.hk hw (by omega : 1 ≤ k + 1) (by dsimp [s_of] at hs; omega)
        ⟨⟨(mapStep1 kS (k + 1) U w).1, ⟨(mapStep1 kS (k + 1) U w).2, mapStep1_admissible hw (by omega) (by dsimp [s_of] at hs; omega)⟩⟩,
          ⟨pr.2.2.1, pr.2.2.2⟩⟩
      have hφ1_inj : Function.Injective φ1 := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨h1, _⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨h2, _⟩⟩ heq
        have hprod : mapStep1 kS (k + 1) U₁ w₁ = mapStep1 kS (k + 1) U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk (by omega) hw₁ hw₂ (by dsimp [s_of] at h1; omega) (by dsimp [s_of] at h2; omega) hprod with ⟨rfl, rfl⟩; rfl
      have hφ2_inj : Function.Injective φ2 := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨h1, _⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨h2, _⟩⟩ heq
        have hprod : mapStep1 kS (k + 1) U₁ w₁ = mapStep1 kS (k + 1) U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk (by omega) hw₁ hw₂ (by dsimp [s_of] at h1; omega) (by dsimp [s_of] at h2; omega) hprod with ⟨rfl, rfl⟩; rfl
      have hdisj : ∀ d1 d2, φ1 d1 ≠ φ2 d2 := by
        rintro ⟨⟨U₁, ⟨w₁, hw₁⟩⟩, ⟨h1, hnot1⟩⟩ ⟨⟨U₂, ⟨w₂, hw₂⟩⟩, ⟨hs2, hc2⟩⟩ heq
        have hprod : mapStep1 kS (k + 1) U₁ w₁ = mapStep1 kS (k + 1) U₂ w₂ :=
          Prod.ext (congrArg (fun x : Cod => x.1.1) heq) (congrArg (fun x : Cod => x.1.2.1) heq)
        rcases mapStep1_injective hS.hk (by omega) hw₁ hw₂ (by dsimp [s_of] at h1; omega) (by dsimp [s_of] at hs2; omega) hprod with ⟨rfl, rfl⟩
        exact hnot1 ⟨hs2, hc2⟩
      unfold pE subWeight
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_add_tsum_le_of_disjoint φ1 φ2 hφ1_inj hφ2_inj hdisj _ _ _ ?_ ?_
      · rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨hle, _⟩⟩
        set I := posFalse w kS; set kU := (w.take I).count true
        have hkU : kU ≤ U.size := by
          have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
        have hr2 : k + 1 ≤ 1 + cutSpineLen U kU := by
          have hsc := safeSpineLen_le_cutSpineLen U S w I
          change safeSpineLen U S w I ≤ cutSpineLen U kU at hsc
          change k ≤ safeSpineLen U S w I at hle; omega
        have hsz : (attachAtCut U kU (leafStepAs (k + 1))).size = U.size + 1 := by
          rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length (by omega)]; exact hr2), totalSize_leafStepAs]
        have hG := hG0 U _ (isLeafAdd_attachAtCut_leafStep U kU (k + 1) hkU (by omega) hr2)
        rw [ENNReal.ofReal_mul (le_of_lt hz0)]
        change zE * μ0E * (zE ^ U.size * G U) ≤ zE ^ (attachAtCut U kU (leafStepAs (k + 1))).size * G (attachAtCut U kU (leafStepAs (k + 1)))
        rw [hsz, pow_succ']
        calc
          zE * μ0E * (zE ^ U.size * G U) = zE * zE ^ U.size * (μ0E * G U) := by ring
          _ ≤ zE * zE ^ U.size * G (attachAtCut U kU (leafStepAs (k + 1))) := by gcongr
      · rintro ⟨⟨U, ⟨w, hw⟩⟩, ⟨hs, hc⟩⟩
        set I := posFalse w kS; set kU := (w.take I).count true
        have hkU : kU ≤ U.size := by
          have := count_take_mono true w (posFalse_le_length w kS); rw [List.take_length, hw.1] at this; exact this
        have hcut : cutSpineLen U kU = k + 1 := hc
        have hsz : (attachAtCut U kU (leafStepAs (k + 1))).size = U.size + 1 := by
          rw [size_attachAtCut U kU _ hkU (by rw [leafStepAs_length (by omega)]; omega), totalSize_leafStepAs]
        have hG := hG1 U _ (isLeafSiblingAdd_attachAtCut_leafStep U kU (k + 1) hkU (by omega) hcut)
        rw [ENNReal.ofReal_mul (le_of_lt hz0)]
        change zE * ENNReal.ofReal μ₁ * (zE ^ U.size * G U) ≤
          zE ^ (attachAtCut U kU (leafStepAs (k + 1))).size * G (attachAtCut U kU (leafStepAs (k + 1)))
        rw [hsz, pow_succ']
        calc
          zE * ENNReal.ofReal μ₁ * (zE ^ U.size * G U) = zE * zE ^ U.size * (ENNReal.ofReal μ₁ * G U) := by ring
          _ ≤ zE * zE ^ U.size * G (attachAtCut U kU (leafStepAs (k + 1))) := by gcongr
    let wr : ℕ → ℝ := fun k => (wE k).toReal
    let pr : ℕ → ℝ := fun k => (pE k).toReal
    have hwr_nn : ∀ k, 0 ≤ wr k := fun _ => ENNReal.toReal_nonneg
    have hpr_nn : ∀ k, 0 ≤ pr k := fun _ => ENNReal.toReal_nonneg
    have hpr_le : ∀ k, pr k ≤ wr k := fun k => ENNReal.toReal_mono (hwE_ne k) (hpE_le_wE k)
    have hsumΦ_r : Summable (fun k => Φ2 ^ (k + 1) * wr k) := by
      have h1 := ENNReal.summable_toReal hsumΦ_ne
      refine h1.congr fun k => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hS_ne : T_op zE G S ≠ ⊤ := ne_top_of_le_ne_top htop (T_op_le_of_isLeafAdd hadd)
    have hTS_eq : (T_op zE G S).toReal = tailSum wr 0 := by
      rw [tailSum_zero, ← tsum_subWeight_nat zE G S s_of, ENNReal.tsum_toReal_eq hwE_ne]
    have hw1_r : z * μ₀ * tailSum wr 0 ≤ wr 1 := by
      have h1 := ENNReal.toReal_mono (hwE_ne 1) hw1E
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hz0),
          ENNReal.toReal_ofReal (by linarith), hTS_eq] at h1
      exact h1
    have hpk_r : ∀ k, 1 ≤ k → z * μ₀ * tailSum wr k + (z * μ₁ - z * μ₀) * pr (k + 1) ≤ pr (k + 1) := by
      intro k hk
      have hsplit : subWeight zE G S (fun p => k ≤ s_of p) =
          subWeight zE G S (fun p => k ≤ s_of p ∧ ¬ (s_of p = k + 1 ∧ c_of p = k + 1)) + pE (k + 1) := by
        unfold pE subWeight; rw [ennreal_tsum_add_sum]
        let e : ({ p : AdmPair S // k ≤ s_of p ∧ ¬ (s_of p = k + 1 ∧ c_of p = k + 1) } ⊕
            { p : AdmPair S // s_of p = k + 1 ∧ c_of p = k + 1 }) ≃ { p : AdmPair S // k ≤ s_of p } :=
          { toFun := Sum.elim (fun ⟨p, h⟩ => ⟨p, h.1⟩) (fun ⟨p, h⟩ => ⟨p, by omega⟩)
            invFun := fun ⟨p, hp⟩ =>
              if h : s_of p = k + 1 ∧ c_of p = k + 1 then Sum.inr ⟨p, h⟩
              else Sum.inl ⟨p, ⟨hp, h⟩⟩
            left_inv := by
              rintro (⟨p, ⟨_, hn⟩⟩ | ⟨p, h⟩)
              · simp [hn]
              · simp [h]
            right_inv := fun ⟨p, hp⟩ => by by_cases h : s_of p = k + 1 ∧ c_of p = k + 1 <;> simp [h] }
        rw [← Equiv.tsum_eq e (fun p : { p : AdmPair S // k ≤ s_of p } => zE ^ p.1.1.size * G p.1.1)]
        apply tsum_congr; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      have htail_eq : (∑' j : ℕ, wE (k + j)) = subWeight zE G S (fun p => k ≤ s_of p) := by
        have h1 := subWeight_tail_eq zE G S (fun _ => True) s_of k
        have h2 : (∑' j : ℕ, subWeight zE G S (fun p => True ∧ s_of p = k + j)) = ∑' j : ℕ, wE (k + j) := by
          apply tsum_congr; intro j; unfold wE subWeight
          let e : { p : AdmPair S // True ∧ s_of p = k + j } ≃ { p : AdmPair S // s_of p = k + j } :=
            ⟨fun ⟨p, hp⟩ => ⟨p, hp.2⟩, fun ⟨p, hp⟩ => ⟨p, ⟨trivial, hp⟩⟩, fun _ => rfl, fun _ => rfl⟩
          exact Equiv.tsum_eq e (fun p : { p : AdmPair S // s_of p = k + j } => zE ^ p.1.1.size * G p.1.1)
        rw [← h2, h1]; unfold subWeight
        let e : { p : AdmPair S // True ∧ k ≤ s_of p } ≃ { p : AdmPair S // k ≤ s_of p } :=
          ⟨fun ⟨p, hp⟩ => ⟨p, hp.2⟩, fun ⟨p, hp⟩ => ⟨p, ⟨trivial, hp⟩⟩, fun _ => rfl, fun _ => rfl⟩
        exact Equiv.tsum_eq e (fun p : { p : AdmPair S // k ≤ s_of p } => zE ^ p.1.1.size * G p.1.1)
      have htail_ne : subWeight zE G S (fun p => k ≤ s_of p) ≠ ⊤ := by
        rw [← htail_eq]
        refine ne_top_of_le_ne_top hS_ne ?_
        rw [← tsum_subWeight_nat zE G S s_of]
        exact tsum_comp_le_tsum_of_injective (fun j₁ j₂ (h : k + j₁ = k + j₂) => by omega) wE
      have hcomp_ne : subWeight zE G S (fun p => k ≤ s_of p ∧ ¬ (s_of p = k + 1 ∧ c_of p = k + 1)) ≠ ⊤ := by
        rw [hsplit] at htail_ne; exact (ENNReal.add_ne_top.mp htail_ne).1
      have hsplit_r := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add hcomp_ne (hpE_ne (k + 1)), ← htail_eq,
          ENNReal.tsum_toReal_eq (fun j => hwE_ne (k + j))] at hsplit_r
      have h1 := ENNReal.toReal_mono (hpE_ne (k + 1)) (hpkE k hk)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcomp_ne)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hpE_ne (k + 1))),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hz0) (by linarith)),
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hz0) (by linarith))] at h1
      dsimp [tailSum, wr, pr] at hsplit_r ⊢
      rw [hsplit_r]
      have halg : z * μ₀ * ((subWeight zE G S fun p => k ≤ s_of p ∧ ¬(s_of p = k + 1 ∧ c_of p = k + 1)).toReal + (pE (k + 1)).toReal) +
          (z * μ₁ - z * μ₀) * (pE (k + 1)).toReal =
          z * μ₀ * (subWeight zE G S fun p => k ≤ s_of p ∧ ¬(s_of p = k + 1 ∧ c_of p = k + 1)).toReal +
          z * μ₁ * (pE (k + 1)).toReal := by ring
      rw [halg]; exact h1
    have hbound := step2_real_bound hwr_nn hpr_nn hpr_le (mul_pos hz0 (by linarith))
      (by nlinarith) hden hteff4 hq0 hq2 hqt hΦ2_gt hqΦ hsumΦ_r hw1_r hpk_r
    have hΦ_eq : (∑' k : ℕ, ENNReal.ofReal (Φ2 ^ (k + 1)) * wE k).toReal = ∑' k, Φ2 ^ (k + 1) * wr k := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hwE_ne k))]
      apply tsum_congr; intro k; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hle_real : (Φ2 + (Φ2 - 1) * Φ2 * w1 / (1 - q_eff_lo * Φ2)) * (T_op zE G S).toReal ≤
        (T_op zE G Sp).toReal := by
      calc
        (Φ2 + (Φ2 - 1) * Φ2 * w1 / (1 - q_eff_lo * Φ2)) * (T_op zE G S).toReal
          = (Φ2 + (Φ2 - 1) * Φ2 * w1 / (1 - q_eff_lo * Φ2)) * tailSum wr 0 := by rw [hTS_eq]
        _ ≤ ∑' k, Φ2 ^ (k + 1) * wr k := hbound
        _ = (∑' k : ℕ, ENNReal.ofReal (Φ2 ^ (k + 1)) * wE k).toReal := hΦ_eq.symm
        _ ≤ (T_op zE G Sp).toReal := ENNReal.toReal_mono htop hsumΦ_le
    have hθ_nn : 0 ≤ Φ2 + (Φ2 - 1) * Φ2 * w1 / (1 - q_eff_lo * Φ2) := by
      have hw1_nn : 0 ≤ w1 := div_nonneg (by positivity) (by linarith)
      have := div_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ Φ2 - 1) (by linarith : 0 ≤ Φ2)) hw1_nn) (by linarith : 0 ≤ 1 - q_eff_lo * Φ2)
      linarith
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hθ_nn]
    exact ENNReal.ofReal_le_ofReal hle_real


noncomputable def H_enn (z : ENNReal) (S₁ S₂ : PlaneForest) : ENNReal :=
  T_op z (fun U => T_op z (fun T => (f S₁ T : ENNReal)) U) S₂

noncomputable def H (z : ℝ) (S₁ S₂ : PlaneForest) : ℝ :=
  (H_enn (ENNReal.ofReal z) S₁ S₂).toReal

lemma H_enn_eq_double_tsum (z : ENNReal) (S₁ S₂ : PlaneForest) :
    H_enn z S₁ S₂ = ∑' T : PlaneForest, ∑' U : PlaneForest,
      z ^ (T.size + U.size) * (f S₁ T : ENNReal) * (f T U : ENNReal) * (f U S₂ : ENNReal) := by
  unfold H_enn
  rw [T_op_eq_tsum_f]
  simp_rw [T_op_eq_tsum_f, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr; intro T
  apply tsum_congr; intro U
  rw [pow_add]; ring

lemma H_enn_mirror_symm (z : ENNReal) (S₁ S₂ : PlaneForest) :
    H_enn z S₁ S₂ = H_enn z S₂.mirror S₁.mirror := by
  rw [H_enn_eq_double_tsum, H_enn_eq_double_tsum, tsum_comm]
  let eMir : PlaneForest ≃ PlaneForest :=
    ⟨PlaneForest.mirror, PlaneForest.mirror, PlaneForest.mirror_mirror, PlaneForest.mirror_mirror⟩
  rw [← Equiv.tsum_eq eMir]
  apply tsum_congr; intro U
  rw [← Equiv.tsum_eq eMir]
  apply tsum_congr; intro T
  dsimp [eMir]
  rw [PlaneForest.size_mirror, PlaneForest.size_mirror, Nat.add_comm,
      f_mirror_swap S₁ T.mirror, f_mirror_swap T.mirror U.mirror, f_mirror_swap U.mirror S₂,
      PlaneForest.mirror_mirror, PlaneForest.mirror_mirror]
  ring

lemma H_enn_ne_top {z : ℝ} (hz0 : 0 < z) (hz8 : 8 * z < 1) (S₁ S₂ : PlaneForest) :
    H_enn (ENNReal.ofReal z) S₁ S₂ ≠ ⊤ := by
  set zE := ENNReal.ofReal z
  have h1 : ∀ (k : ℕ), (∑' F : PlaneForest, ENNReal.ofReal ((2 * z) ^ F.size * ((F.size + 1 : ℕ) : ℝ) ^ k)) ≠ ⊤ := by
    intro k
    let eSz : (Σ n : ℕ, { F : PlaneForest // F.size = n }) ≃ PlaneForest :=
      ⟨fun ⟨_, ⟨F, _⟩⟩ => F, fun F => ⟨F.size, ⟨F, rfl⟩⟩, fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl, fun _ => rfl⟩
    rw [← Equiv.tsum_eq eSz, tsum_sigma']
    have hinner : ∀ n : ℕ,
        (∑' F : { F : PlaneForest // F.size = n },
          ENNReal.ofReal ((2 * z) ^ F.1.size * ((F.1.size + 1 : ℕ) : ℝ) ^ k)) ≤
        ENNReal.ofReal ((8 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k) := by
      intro n
      let L := forestsOfSize n
      have hnd : L.Nodup := nodup_forestsOfSize n
      let eF : Fin L.length ≃ { F : PlaneForest // F.size = n } :=
        { toFun := fun i => ⟨L[i.val], (mem_forestsOfSize n _).mp (List.getElem_mem i.isLt)⟩
          invFun := fun ⟨F, hF⟩ => ⟨L.idxOf F, List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize n F).mpr hF)⟩
          left_inv := fun i => by ext; exact List.Nodup.idxOf_getElem hnd i.val i.isLt
          right_inv := fun ⟨F, hF⟩ => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_forestsOfSize n F).mpr hF))) }
      rw [← Equiv.tsum_eq eF, tsum_fintype]
      have hconst : ∀ i : Fin L.length,
          ENNReal.ofReal ((2 * z) ^ (eF i).1.size * (((eF i).1.size + 1 : ℕ) : ℝ) ^ k) =
          ENNReal.ofReal ((2 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k) := fun i => by rw [(eF i).2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcard : (L.length : ENNReal) ≤ ENNReal.ofReal ((4 : ℝ) ^ n) := by
        have hnat : L.length ≤ 4 ^ n := length_forestsOfSize_le n
        have : ((L.length : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hnat
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal this
      calc
        (L.length : ENNReal) * ENNReal.ofReal ((2 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k)
          ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal ((2 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k) := by gcongr
        _ = ENNReal.ofReal ((8 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [← mul_assoc, ← mul_pow]; congr 1; ring
    have hsum_r : Summable (fun n : ℕ => (8 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k) := by
      set r : ℝ := (1 + 8 * z) / 2
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hratio_lt : 8 * z / r < 1 := by rw [div_lt_one hr0]; dsimp [r]; linarith
      have hratio_nn : 0 ≤ 8 * z / r := div_nonneg (by linarith) (le_of_lt hr0)
      have hlim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * (8 * z / r) ^ n) Filter.atTop (nhds 0) := by
        have h0 := tendsto_pow_const_mul_const_pow_of_lt_one k hratio_nn hratio_lt
        have hsh : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * (8 * z / r) ^ (n + 1)) Filter.atTop (nhds 0) :=
          (Filter.tendsto_add_atTop_iff_nat 1).mpr h0
        by_cases hz_eq : 8 * z / r = 0
        · exfalso; linarith [div_pos (by linarith : 0 < 8 * z) hr0]
        · have hdiv := hsh.div_const (8 * z / r)
          simp only [zero_div] at hdiv
          refine hdiv.congr fun n => ?_
          rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz_eq]
      rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨N0, hN0⟩
      refine summable_of_isBigO_nat (summable_geometric_of_lt_one (le_of_lt hr0) hr1) ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩⟩
      have hbn := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      have heq : (8 * z) ^ n * ((n + 1 : ℕ) : ℝ) ^ k = (((n + 1 : ℕ) : ℝ) ^ k * (8 * z / r) ^ n) * r ^ n := by
        rw [div_pow]; field_simp [ne_of_gt hr0]
      rw [heq]
      nlinarith [pow_nonneg (le_of_lt hr0) n]
    have hle_tot := tsum_le_tsum hinner
    exact ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_r]; exact ENNReal.ofReal_ne_top) hle_tot
  rw [H_enn_eq_double_tsum]
  have hbound : (∑' T : PlaneForest, ∑' U : PlaneForest,
      zE ^ (T.size + U.size) * (f S₁ T : ENNReal) * (f T U : ENNReal) * (f U S₂ : ENNReal)) ≤
      (∑' T : PlaneForest, ENNReal.ofReal ((2 * z) ^ T.size * ((T.size + 1 : ℕ) : ℝ) ^ S₁.size)) *
      (∑' U : PlaneForest, ENNReal.ofReal ((2 * z) ^ U.size * ((U.size + 1 : ℕ) : ℝ) ^ S₂.size)) := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_le_tsum; intro T; dsimp only
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum; intro U; dsimp only
    have hf1 : (f S₁ T : ENNReal) ≤ ENNReal.ofReal (((T.size + 1 : ℕ) : ℝ) ^ S₁.size) := by
      have : (f S₁ T : ℝ) ≤ ((T.size + 1 : ℕ) : ℝ) ^ S₁.size := by exact_mod_cast f_le_pow S₁ T
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal this
    have hf2 : (f U S₂ : ENNReal) ≤ ENNReal.ofReal (((U.size + 1 : ℕ) : ℝ) ^ S₂.size) := by
      have hnat : f U S₂ ≤ (U.size + 1) ^ S₂.size := by
        rw [f_mirror_swap]; simpa [PlaneForest.size_mirror] using f_le_pow S₂.mirror U.mirror
      have : (f U S₂ : ℝ) ≤ ((U.size + 1 : ℕ) : ℝ) ^ S₂.size := by exact_mod_cast hnat
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal this
    have hfTU : (f T U : ENNReal) ≤ ENNReal.ofReal ((2 : ℝ) ^ (T.size + U.size)) := by
      have hch : f T U ≤ 2 ^ (T.size + U.size) :=
        le_trans (f_le_choose T U) (Nat.choose_le_two_pow _ _)
      have : (f T U : ℝ) ≤ (2 : ℝ) ^ (T.size + U.size) := by exact_mod_cast hch
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal this
    calc
      zE ^ (T.size + U.size) * (f S₁ T : ENNReal) * (f T U : ENNReal) * (f U S₂ : ENNReal)
        ≤ ENNReal.ofReal (z ^ (T.size + U.size)) * ENNReal.ofReal (((T.size + 1 : ℕ) : ℝ) ^ S₁.size) *
            ENNReal.ofReal ((2 : ℝ) ^ (T.size + U.size)) * ENNReal.ofReal (((U.size + 1 : ℕ) : ℝ) ^ S₂.size) := by
          rw [← ENNReal.ofReal_pow (le_of_lt hz0)]; gcongr
      _ = ENNReal.ofReal ((2 * z) ^ T.size * ((T.size + 1 : ℕ) : ℝ) ^ S₁.size) *
            ENNReal.ofReal ((2 * z) ^ U.size * ((U.size + 1 : ℕ) : ℝ) ^ S₂.size) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [pow_add, pow_add, mul_pow, mul_pow]; ring
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (h1 S₁.size) (h1 S₂.size)) hbound

lemma H_mirror_symm (z : ℝ) (S₁ S₂ : PlaneForest) : H z S₁ S₂ = H z S₂.mirror S₁.mirror := by
  unfold H; rw [H_enn_mirror_symm]

lemma H_nonneg (z : ℝ) (S₁ S₂ : PlaneForest) : 0 ≤ H z S₁ S₂ := ENNReal.toReal_nonneg

lemma f_mono_right {U S Sp : PlaneForest} (h : IsLeafAdd S Sp) : f U S ≤ f U Sp := by
  rcases exists_postLeafEmbed h with ⟨kS, hS⟩
  set L1 := (allInterleavings U.size S.size).filter (fun w => decide (Admissible U S w))
  set L2 := (allInterleavings U.size Sp.size).filter (fun w => decide (Admissible U Sp w))
  let φ : List Bool → List Bool := fun w => spliceFT w (posFalse w kS) 0
  have hsub : L1.map φ ⊆ L2 := by
    intro w' hw'
    rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
    rw [List.mem_filter] at hw ⊢
    have hadm := of_decide_eq_true hw.2
    have hma := mapAttach_admissible hS hadm (As := List.replicate (1 + safeSpineLen U S w (posFalse w kS)) []) (by simp)
    have hUeq : (mapAttach kS U w (List.replicate (1 + safeSpineLen U S w (posFalse w kS)) [])).1 = U :=
      attachAtCut_replicate_nil U _ _
    have hweq : (mapAttach kS U w (List.replicate (1 + safeSpineLen U S w (posFalse w kS)) [])).2 = φ w := by
      simp [mapAttach, φ, totalSize_replicate_nil]
    rw [hUeq, hweq] at hma
    exact ⟨(mem_allInterleavings _ _ _).mpr ⟨hma.1, hma.2.1⟩, decide_eq_true hma⟩
  have hinj : ∀ w₁ ∈ L1, ∀ w₂ ∈ L1, φ w₁ = φ w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := of_decide_eq_true (List.mem_filter.mp hw₁).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hw₂).2
    have hprod : mapAttach kS U w₁ (List.replicate (1 + safeSpineLen U S w₁ (posFalse w₁ kS)) []) =
        mapAttach kS U w₂ (List.replicate (1 + safeSpineLen U S w₂ (posFalse w₂ kS)) []) := by
      refine Prod.ext ?_ ?_
      · simp [mapAttach, attachAtCut_replicate_nil]
      · simpa [mapAttach, φ, totalSize_replicate_nil] using heq
    exact (mapAttach_injective hS.hk h1 h2 (by simp) (by simp) hprod).2.1
  have hnd : (L1.map φ).Nodup :=
    List.Nodup.map_on hinj ((nodup_allInterleavings U.size S.size).filter _)
  simpa [f, L1, L2] using List.Subperm.length_le (List.subperm_of_subset hnd hsub)

theorem prop_leaf {z μ₀ μ₁ T2_lo q_eff_lo θ : ℝ}
    (hz0 : 0 < z) (hz8 : 8 * z < 1)
    (hμ0 : 1 < μ₀) (hμ0_cond : μ₀ * (μ₀ - 1) / ((2 * μ₀ - 1) ^ 2) ≤ z)
    (hμ01 : μ₀ ≤ μ₁) (hμ1_cond : μ₁ ≤ (1 - 3 * z) / (1 - 4 * z))
    (hT2_pos : 0 < T2_lo) (hgT : (μ₁ / μ₀) * T2_lo < 1)
    (hmid : 2 * (μ₁ / μ₀) * T2_lo < 1 + (μ₁ / μ₀ - 1) * (z * μ₀))
    (hquad : (μ₁ / μ₀) * T2_lo * T2_lo - (1 + (μ₁ / μ₀ - 1) * (z * μ₀)) * T2_lo + z * μ₀ > 0)
    (hden : 0 < 1 - (z * μ₁ - z * μ₀))
    (hteff4 : z * μ₀ / (1 - (z * μ₁ - z * μ₀)) < 1 / 4)
    (hq0 : 0 < q_eff_lo) (hq2 : q_eff_lo < 1 / 2)
    (hqt : q_eff_lo * (1 - q_eff_lo) < z * μ₀ / (1 - (z * μ₁ - z * μ₀)))
    (hqΦ : q_eff_lo * (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) < 1)
    (hθ : θ ≤ (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) +
      ((1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) - 1) * (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)) *
        (z * μ₀ / (1 - q_eff_lo)) / (1 - q_eff_lo * (1 + T2_lo / (1 - (μ₁ / μ₀) * T2_lo)))) :
    (∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp) ∧
    (∀ S Sp S₂, IsLeafAdd S Sp → θ * H z S S₂ ≤ H z Sp S₂) := by
  have hright : ∀ S₁ S Sp, IsLeafAdd S Sp → θ * H z S₁ S ≤ H z S₁ Sp := by
    intro S₁ S Sp hadd
    let G0 : PlaneForest → ENNReal := fun T => (f S₁ T : ENNReal)
    have hG0_mono : ∀ U Up, IsLeafAdd U Up → G0 U ≤ G0 Up := fun U Up h => by
      dsimp [G0]; exact_mod_cast f_mono_right h
    let G1 : PlaneForest → ENNReal := T_op (ENNReal.ofReal z) G0
    have hG1_0 : ∀ U Up, IsLeafAdd U Up → ENNReal.ofReal μ₀ * G1 U ≤ G1 Up :=
      fun U Up h => transfer_psi0 hz0 (by linarith) hμ0 hμ0_cond hG0_mono h
    have hG1_1 : ∀ U Up, IsLeafSiblingAdd U Up → ENNReal.ofReal μ₁ * G1 U ≤ G1 Up := by
      intro U Up h
      refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hμ1_cond) zero_le) ?_
      exact transfer_psi1 hz0 (by linarith) hG0_mono h
    have hstep2 := transfer_bfs_step2 hz0 hμ0 hμ01 hT2_pos hgT hmid hquad hden hteff4 hq0 hq2 hqt hqΦ hG1_0 hG1_1 hadd
    have hθE : ENNReal.ofReal θ * H_enn (ENNReal.ofReal z) S₁ S ≤ H_enn (ENNReal.ofReal z) S₁ Sp :=
      le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ) zero_le) hstep2
    have hne1 := H_enn_ne_top hz0 hz8 S₁ S
    have hne2 := H_enn_ne_top hz0 hz8 S₁ Sp
    have hto := ENNReal.toReal_mono hne2 hθE
    by_cases hθ0 : 0 ≤ θ
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at hto; exact hto
    · have := H_nonneg z S₁ S; have := H_nonneg z S₁ Sp; nlinarith
  refine ⟨hright, fun S Sp S₂ hadd => ?_⟩
  rw [H_mirror_symm z S S₂, H_mirror_symm z Sp S₂]
  exact hright S₂.mirror S.mirror Sp.mirror hadd.mirror

end Av1324C30aLB

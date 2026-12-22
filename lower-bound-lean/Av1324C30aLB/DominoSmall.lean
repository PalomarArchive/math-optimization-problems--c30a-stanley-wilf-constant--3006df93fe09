module

public import Av1324C30aLB.DominoDensity

@[expose] public section

namespace Av1324C30aLB


noncomputable def OF_coeff (q : ℝ) (F' : PlaneForest) (k : ℕ) : ENNReal :=
  ∑' P : { P : PlaneForest // P ≠ [] },
    ENNReal.ofReal (q * (1 - q)) ^ P.1.size * wCoeff q (P.1 ++ F') k

private lemma tsum_option_enn'' {α : Type*} (f : Option α → ENNReal) :
    (∑' o : Option α, f o) = f none + ∑' a : α, f (some a) := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => some x.1) (fun _ _ h => Subtype.ext (Option.some.inj h)) ?_ ?_
  · rintro (_ | a) ha
    · simp at ha
    · exact ⟨⟨a, by simpa using ha⟩, rfl⟩
  · rintro ⟨a, _⟩; simp

lemma continuousAt_finset_sum' {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a : ℝ}
    (h : ∀ i ∈ S, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ S, f i x) a := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons u s hu ih =>
    have hrew : (fun x => ∑ i ∈ Finset.cons u s hu, f i x) = fun x => f u x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_cons hu
    rw [hrew]
    exact (h u (Finset.mem_cons_self u s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

lemma OF_coeff_nil_evalS (q v : ℝ) :
    1 + evalS (OF_coeff q []) v = W_ser 1 q v := by
  rw [W_ser_eq_tsum, ← Equiv.tsum_eq forestAppendEquiv, tsum_option_enn'']
  have hnil : ENNReal.ofReal (1 * (q * (1 - q))) ^ (forestAppendEquiv none).size * W_enn q (forestAppendEquiv none) v = 1 := by
    simp [forestAppendEquiv, W_enn_nil]
  rw [hnil]; congr 1
  unfold evalS OF_coeff
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  let e : (PlaneForest × PlaneForest) ≃ { P : PlaneForest // P ≠ [] } :=
    { toFun := fun ⟨L, C⟩ => ⟨L.appendNode C, by simp [PlaneForest.appendNode]⟩
      invFun := fun ⟨P, _⟩ => (forestAppendEquiv.symm P).getD ([], [])
      left_inv := fun ⟨L, C⟩ => by
        dsimp only
        rw [show L.appendNode C = forestAppendEquiv (some (L, C)) from rfl, Equiv.symm_apply_apply]; rfl
      right_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext; dsimp only
        cases h : forestAppendEquiv.symm P with
        | none =>
          exfalso; have := congrArg forestAppendEquiv h
          rw [Equiv.apply_symm_apply] at this; exact hP this
        | some LC =>
          have := congrArg forestAppendEquiv h
          rw [Equiv.apply_symm_apply] at this; exact this.symm }
  rw [← Equiv.tsum_eq e]
  apply tsum_congr; rintro ⟨L, C⟩
  change (∑' a : ℕ, ENNReal.ofReal (q * (1 - q)) ^ (L.appendNode C).size * wCoeff q (L.appendNode C ++ []) a * ENNReal.ofReal v ^ a) =
    ENNReal.ofReal (1 * (q * (1 - q))) ^ (L.appendNode C).size * W_enn q (L.appendNode C) v
  rw [List.append_nil, one_mul]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rfl

theorem OF_coeff_appendNode {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (fL fC : PlaneForest) (k : ℕ) :
    OF_coeff q (fL.appendNode fC) k = convENN (R_coeff q (OF_coeff q fL)) (wCoeff q fC) k := by
  unfold OF_coeff
  have hstep : ∀ P : { P : PlaneForest // P ≠ [] },
      ENNReal.ofReal (q * (1 - q)) ^ P.1.size * wCoeff q (P.1 ++ fL.appendNode fC) k =
      ∑ i ∈ Finset.range (k + 1),
        (ENNReal.ofReal (q * (1 - q)) ^ P.1.size * R_coeff q (wCoeff q (P.1 ++ fL)) i) * wCoeff q fC (k - i) := by
    rintro ⟨P, _⟩
    have happ : P ++ fL.appendNode fC = (P ++ fL).appendNode fC := by
      unfold PlaneForest.appendNode; rw [List.append_assoc]
    rw [happ, wCoeff_appendNode hq0 hq1, convENN, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  simp_rw [hstep]
  have hcomm : ∀ (S : Finset ℕ) (F : ℕ → { P : PlaneForest // P ≠ [] } → ENNReal),
      (∑' P, ∑ i ∈ S, F i P) = ∑ i ∈ S, ∑' P, F i P := by
    intro S F; induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp_rw [Finset.sum_cons]; rw [tsum_add, ih]
  rw [hcomm]; unfold convENN
  apply Finset.sum_congr rfl; intro i _
  rw [ENNReal.tsum_mul_right]; congr 1
  unfold R_coeff; simp_rw [← ENNReal.tsum_mul_right]; rw [tsum_comm]
  apply tsum_congr; intro P; rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j; ring

lemma Vg_coeff_count_eq_OF {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) (F' : PlaneForest) (k : ℕ) :
    Vg_coeff (fun F => if F = F' then 1 else 0) w k =
      ENNReal.ofReal (tOfW w) ^ F'.size * OF_coeff (qOfW w) F' k := by
  unfold Vg_coeff OF_coeff
  rw [← ENNReal.tsum_mul_left]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => x.1.1 ++ F')
    (fun ⟨⟨P₁, _⟩, _⟩ ⟨⟨P₂, _⟩, _⟩ h => Subtype.ext (Subtype.ext ((List.append_left_inj F').mp h))) ?_ ?_
  · intro T hT
    simp only [Function.mem_support, ne_eq] at hT
    have hex : ∃ P : PlaneForest, P ≠ [] ∧ P ++ F' = T := by
      by_contra hno; apply hT; rw [sumRightRoot_count_eq]; simp [hno]
    rcases hex with ⟨P, hne, rfl⟩
    have hne' : ENNReal.ofReal (tOfW w) ^ F'.size *
        (ENNReal.ofReal (qOfW w * (1 - qOfW w)) ^ P.size * wCoeff (qOfW w) (P ++ F') k) ≠ 0 := by
      intro hz; apply hT
      have h1 : ∃ Q : PlaneForest, Q ≠ [] ∧ Q ++ F' = P ++ F' := ⟨P, hne, rfl⟩
      rw [qOfW_mul_one_sub (le_of_lt hw0) hw] at hz
      rw [sumRightRoot_count_eq]; simp only [h1, ↓reduceIte, ENNReal.ofReal_one, mul_one, PlaneForest.size_append, pow_add]
      calc ENNReal.ofReal (tOfW w) ^ P.size * ENNReal.ofReal (tOfW w) ^ F'.size * wCoeff (qOfW w) (P ++ F') k
        _ = ENNReal.ofReal (tOfW w) ^ F'.size * (ENNReal.ofReal (tOfW w) ^ P.size * wCoeff (qOfW w) (P ++ F') k) := by ring
        _ = 0 := hz
    exact ⟨⟨⟨P, hne⟩, hne'⟩, rfl⟩
  · rintro ⟨⟨P, hne⟩, _⟩
    dsimp only
    have hex : ∃ Q : PlaneForest, Q ≠ [] ∧ Q ++ F' = P ++ F' := ⟨P, hne, rfl⟩
    rw [sumRightRoot_count_eq]; simp only [hex, ↓reduceIte, ENNReal.ofReal_one, mul_one,
        PlaneForest.size_append, pow_add, qOfW_mul_one_sub (le_of_lt hw0) hw]; ring

lemma OF_coeff_evalS_ne_top {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) (F' : PlaneForest) :
    evalS (OF_coeff (qOfW w) F') (3 / 2) ≠ ⊤ := by
  have ht0 := tOfW_pos hw0
  have h1 : ENNReal.ofReal (tOfW w) ^ F'.size * evalS (OF_coeff (qOfW w) F') (3 / 2) ≤
      W_ser 1 (qOfW w) (3 / 2) := by
    have hVg : ENNReal.ofReal (tOfW w) ^ F'.size * evalS (OF_coeff (qOfW w) F') (3 / 2) =
        evalS (Vg_coeff (fun F => if F = F' then 1 else 0) w) (3 / 2) := by
      unfold evalS; rw [← ENNReal.tsum_mul_left]
      apply tsum_congr; intro k; rw [Vg_coeff_count_eq_OF hw0 hw F' k, mul_assoc]
    rw [hVg, evalS_Vg_coeff_eq, W_ser_eq_tsum]
    refine tsum_le_tsum fun T => ?_
    rw [one_mul, qOfW_mul_one_sub (le_of_lt hw0) hw]
    have h1 := sumRightRoot_count_le F' T
    calc
      ENNReal.ofReal (tOfW w) ^ T.size * ENNReal.ofReal (sumRightRoot (fun F => if F = F' then 1 else 0) T) * W_enn (qOfW w) T (3 / 2)
        ≤ ENNReal.ofReal (tOfW w) ^ T.size * 1 * W_enn (qOfW w) T (3 / 2) := by
          gcongr; simpa using ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (tOfW w) ^ T.size * W_enn (qOfW w) T (3 / 2) := by ring
  have hfin := ne_top_of_le_ne_top (W_ser_ne_top hw0 hw zero_le_one (le_refl _) (by norm_num) (le_refl _)) h1
  intro htop
  rw [htop, ENNReal.mul_top (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr ht0)))] at hfin
  exact hfin rfl

theorem prop_small_density (F' : PlaneForest)
    (hsum_d : Summable (fun k : ℕ => (k : ℝ) * (OF_coeff qRho F' k).toReal * (3 / 2 : ℝ) ^ (k - 1))) :
    let of_val := (evalS (OF_coeff qRho F') (3 / 2)).toReal
    let of_der := ∑' k : ℕ, (k : ℝ) * (OF_coeff qRho F' k).toReal * (3 / 2 : ℝ) ^ (k - 1)
    let rho_val := rhoDom ^ F'.size * ((5 / 9 : ℝ) * of_val + (1 / 6 : ℝ) * of_der)
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      rho_val - ε ≤
        (∑' q : PlaneForest × PlaneForest, domWeight w q * (countRightSib F' q.1 + countRightSib F' q.2.mirror)) / S2_re w := by
  intro of_val of_der rho_val ε hε
  let gF : PlaneForest → ℝ := fun F => if F = F' then 1 else 0
  have hgF0 : ∀ F, 0 ≤ gF F := fun F => by dsimp only [gF]; split_ifs <;> norm_num
  have hgF1 : ∀ F, gF F ≤ 1 := fun F => by dsimp only [gF]; split_ifs <;> norm_num
  let ψI : PlaneForest × PlaneForest → ℝ := fun q => sumRightIn gF q.1
  have hψI0 : ∀ q, 0 ≤ ψI q := fun q => sumRightIn_nonneg hgF0 q.1
  have hψI_le : ∀ q, ψI q ≤ 1 * (((q.1.size + q.2.size : ℕ) : ℝ) + 1) := fun q => by
    have h1 := sumRightIn_le_size hgF0 hgF1 q.1
    have h2 : (q.1.size : ℝ) ≤ ((q.1.size + q.2.size : ℕ) : ℝ) + 1 := by push_cast; linarith
    linarith
  let Dom := { P : PlaneForest // P ≠ [] } × PlaneForest
  let φ : Dom → ℝ → ℝ := fun d w =>
    w * (1 + w) ^ 2 * (tOfW w) ^ (F'.size + d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ) * (1 + w) ^ d.2.length
  let dφ_lo : Dom → ℝ → ℝ := fun d w =>
    ((1 + w) * (1 + 3 * w) * (1 + w) ^ d.2.length +
      w * (1 + w) ^ 2 * (d.2.length : ℝ) * (1 + w) ^ (d.2.length - 1)) *
      ((tOfW w) ^ (F'.size + d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ))
  have hφ_nn : ∀ d w, 0 < w → 0 ≤ φ d w := fun d w hw0 => by
    dsimp only [φ]; have := tOfW_pos hw0; positivity
  have hφ_mono : ∀ d, MonotoneOn (φ d) (Set.Ioo 0 (1 / 2)) := by
    intro d w₁ hw₁ w₂ hw₂ hle
    dsimp only [φ]
    have ht1 := le_of_lt (tOfW_pos hw₁.1)
    have ht_le : tOfW w₁ ≤ tOfW w₂ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (tOfW_strictMono (le_of_lt hw₁.1) hlt (le_of_lt hw₂.2))
    have h1 : w₁ * (1 + w₁) ^ 2 ≤ w₂ * (1 + w₂) ^ 2 := by
      have ha : 0 ≤ w₁ := le_of_lt hw₁.1
      have ha2 : 0 ≤ w₂ := le_of_lt hw₂.1
      have hb : 0 ≤ 1 + w₁ := by linarith [hw₁.1]
      gcongr
    have h2 : (tOfW w₁) ^ (F'.size + d.1.1.size + d.2.size) ≤ (tOfW w₂) ^ (F'.size + d.1.1.size + d.2.size) :=
      pow_le_pow_left₀ ht1 ht_le _
    have h3 : (1 + w₁) ^ d.2.length ≤ (1 + w₂) ^ d.2.length :=
      pow_le_pow_left₀ (by linarith [hw₁.1]) (by linarith) _
    have h1_nn : 0 ≤ w₁ * (1 + w₁) ^ 2 := by have := hw₁.1; positivity
    have h2_nn : 0 ≤ (tOfW w₁) ^ (F'.size + d.1.1.size + d.2.size) := pow_nonneg ht1 _
    have h3_nn : 0 ≤ (1 + w₁) ^ d.2.length := pow_nonneg (by linarith [hw₁.1]) _
    have hf_nn : 0 ≤ (fBlue (d.1.1 ++ F') d.2 : ℝ) := Nat.cast_nonneg _
    have h12 : w₁ * (1 + w₁) ^ 2 * (tOfW w₁) ^ (F'.size + d.1.1.size + d.2.size) ≤
        w₂ * (1 + w₂) ^ 2 * (tOfW w₂) ^ (F'.size + d.1.1.size + d.2.size) :=
      mul_le_mul h1 h2 h2_nn (le_trans h1_nn h1)
    have h123 : w₁ * (1 + w₁) ^ 2 * (tOfW w₁) ^ (F'.size + d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ) ≤
        w₂ * (1 + w₂) ^ 2 * (tOfW w₂) ^ (F'.size + d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ) :=
      mul_le_mul_of_nonneg_right h12 hf_nn
    exact mul_le_mul h123 h3 h3_nn (mul_nonneg (le_trans (mul_nonneg h1_nn h2_nn) h12) hf_nn)
  have hφ_deriv_ge : ∀ d w, 0 < w → w < 1 / 2 →
      ∃ dv : ℝ, HasDerivAt (φ d) dv w ∧ dφ_lo d w ≤ dv := by
    intro d w hw0 hw
    have hA : HasDerivAt (fun x : ℝ => x * (1 + x) ^ 2 * (1 + x) ^ d.2.length)
        ((1 + w) * (1 + 3 * w) * (1 + w) ^ d.2.length +
          w * (1 + w) ^ 2 * ((d.2.length : ℝ) * (1 + w) ^ (d.2.length - 1))) w := by
      have h1 : HasDerivAt (fun x : ℝ => x * (1 + x) ^ 2) ((1 + w) * (1 + 3 * w)) w :=
        ((hasDerivAt_id w).mul (((hasDerivAt_id w).const_add 1).pow 2)).congr_deriv (by simp only [Pi.pow_apply, id]; ring)
      have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ d.2.length) ((d.2.length : ℝ) * (1 + w) ^ (d.2.length - 1)) w :=
        (((hasDerivAt_id w).const_add 1).pow d.2.length).congr_deriv (by simp only [id]; ring)
      exact h1.mul h2
    have hB : HasDerivAt (fun x : ℝ => (tOfW x) ^ (F'.size + d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ))
        (((F'.size + d.1.1.size + d.2.size : ℕ) : ℝ) * (tOfW w) ^ (F'.size + d.1.1.size + d.2.size - 1) *
          ((1 - 2 * w) / (1 + w) ^ 4) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) w := by
      have h1 := ((hasDerivAt_tOfW (by linarith : (-1 : ℝ) < w)).pow (F'.size + d.1.1.size + d.2.size)).mul_const (fBlue (d.1.1 ++ F') d.2 : ℝ)
      exact h1.congr_deriv (by ring)
    have hmul : HasDerivAt (φ d) _ w :=
      (hA.mul hB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply, φ]; ring)
    refine ⟨_, hmul, ?_⟩
    have hterm2_nn : 0 ≤ (w * (1 + w) ^ 2 * (1 + w) ^ d.2.length) *
        (((F'.size + d.1.1.size + d.2.size : ℕ) : ℝ) * (tOfW w) ^ (F'.size + d.1.1.size + d.2.size - 1) *
          ((1 - 2 * w) / (1 + w) ^ 4) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) := by
      have ht0 := le_of_lt (tOfW_pos hw0)
      have h1m2 : 0 ≤ 1 - 2 * w := by linarith
      positivity
    dsimp only [dφ_lo]; linarith only [hterm2_nn]
  have hOF_tsum_dom : (∑' d : Dom, ENNReal.ofReal ((rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ d.2.length)) =
      evalS (OF_coeff qRho F') (3 / 2) := by
    have hrho0 : 0 ≤ rhoDom := by unfold rhoDom; norm_num
    unfold evalS OF_coeff wCoeff
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm, tsum_prod']
    apply tsum_congr; rintro ⟨P, hne⟩
    let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
      { toFun := fun ⟨_, U⟩ => U.1
        invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
        left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    apply tsum_congr; rintro ⟨U, hU⟩
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hU, qRho_mul_one_sub, show rhoDom = 4 / 27 from rfl,
        ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 27) _) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 27) _), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4 / 27),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast, pow_add]; ring
  have hOF_deriv_dom : (∑' d : Dom, ENNReal.ofReal ((d.2.length : ℝ) * (rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ (d.2.length - 1))) =
      ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (OF_coeff qRho F' k).toReal * (3 / 2 : ℝ) ^ (k - 1)) := by
    have hrho0 : 0 ≤ rhoDom := by unfold rhoDom; norm_num
    have hOF_fin := OF_coeff_evalS_ne_top (w := 1 / 2) (by norm_num) (le_refl _) F'
    change evalS (OF_coeff qRho F') (3 / 2) ≠ ⊤ at hOF_fin
    have hOF_k_fin : ∀ k : ℕ, OF_coeff qRho F' k ≠ ⊤ := by
      intro k htop
      have hle := le_tsum (fun m => OF_coeff qRho F' m * ENNReal.ofReal (3 / 2 : ℝ) ^ m) k
      rw [htop, ENNReal.top_mul (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))))] at hle
      exact hOF_fin (top_unique hle)
    rw [tsum_prod']
    have hstep : ∀ k : ℕ, ENNReal.ofReal ((k : ℝ) * (OF_coeff qRho F' k).toReal * (3 / 2 : ℝ) ^ (k - 1)) =
        ∑' P : { P : PlaneForest // P ≠ [] }, ∑' U : { U : PlaneForest // U.length = k },
          ENNReal.ofReal ((k : ℝ) * (rhoDom ^ (P.1.size + U.1.size) * (fBlue (P.1 ++ F') U.1 : ℝ)) * (3 / 2 : ℝ) ^ (k - 1)) := by
      intro k
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_toReal (hOF_k_fin k)]
      unfold OF_coeff wCoeff
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      apply tsum_congr; rintro ⟨P, hne⟩
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      apply tsum_congr; rintro ⟨U, hU⟩
      rw [qRho_mul_one_sub, show rhoDom = 4 / 27 from rfl,
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 27) _) (Nat.cast_nonneg _))),
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 27) _),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4 / 27), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, pow_add]; ring
    simp_rw [hstep]
    conv_rhs => rw [tsum_comm]
    apply tsum_congr; rintro ⟨P, hne⟩
    let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
      { toFun := fun ⟨_, U⟩ => U.1
        invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
        left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_sigma']
    apply tsum_congr; intro k
    apply tsum_congr; rintro ⟨U, hU⟩
    dsimp only [e, Equiv.coe_fn_mk]; rw [hU]
  have hsum_dφ_half : Summable (fun d : Dom => dφ_lo d (1 / 2)) ∧
      (∑' d : Dom, dφ_lo d (1 / 2)) = (27 / 4 : ℝ) * rho_val := by
    have hrho0 : 0 ≤ rhoDom := by unfold rhoDom; norm_num
    have hOF_fin := OF_coeff_evalS_ne_top (w := 1 / 2) (by norm_num) (le_refl _) F'
    change evalS (OF_coeff qRho F') (3 / 2) ≠ ⊤ at hOF_fin
    have h1_enn : (∑' d : Dom, ENNReal.ofReal (dφ_lo d (1 / 2))) = ENNReal.ofReal ((27 / 4 : ℝ) * rho_val) := by
      have hpt : ∀ d : Dom, dφ_lo d (1 / 2) =
          (15 / 4 : ℝ) * rhoDom ^ F'.size * ((rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ d.2.length) +
          (9 / 8 : ℝ) * rhoDom ^ F'.size * ((d.2.length : ℝ) * (rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ (d.2.length - 1)) := by
        intro d; dsimp only [dφ_lo]; rw [tOfW_half, pow_add, pow_add]; ring
      have hnn1 : ∀ d : Dom, 0 ≤ (15 / 4 : ℝ) * rhoDom ^ F'.size * ((rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ d.2.length) :=
        fun d => by positivity
      have hnn2 : ∀ d : Dom, 0 ≤ (9 / 8 : ℝ) * rhoDom ^ F'.size * ((d.2.length : ℝ) * (rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ (d.2.length - 1)) :=
        fun d => by positivity
      have hrew : (∑' d : Dom, ENNReal.ofReal (dφ_lo d (1 / 2))) =
          ENNReal.ofReal ((15 / 4 : ℝ) * rhoDom ^ F'.size) * evalS (OF_coeff qRho F') (3 / 2) +
          ENNReal.ofReal ((9 / 8 : ℝ) * rhoDom ^ F'.size) * ENNReal.ofReal of_der := by
        simp_rw [hpt]
        calc
          (∑' d : Dom, ENNReal.ofReal _)
            = (∑' d : Dom, ENNReal.ofReal ((15 / 4 : ℝ) * rhoDom ^ F'.size * ((rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ d.2.length))) +
              (∑' d : Dom, ENNReal.ofReal ((9 / 8 : ℝ) * rhoDom ^ F'.size * ((d.2.length : ℝ) * (rhoDom ^ (d.1.1.size + d.2.size) * (fBlue (d.1.1 ++ F') d.2 : ℝ)) * (3 / 2 : ℝ) ^ (d.2.length - 1)))) := by
                rw [← tsum_add]; apply tsum_congr; intro d; exact ENNReal.ofReal_add (hnn1 d) (hnn2 d)
          _ = ENNReal.ofReal ((15 / 4 : ℝ) * rhoDom ^ F'.size) * evalS (OF_coeff qRho F') (3 / 2) +
              ENNReal.ofReal ((9 / 8 : ℝ) * rhoDom ^ F'.size) * ENNReal.ofReal of_der := by
                congr 1
                · rw [← hOF_tsum_dom, ← ENNReal.tsum_mul_left]
                  apply tsum_congr; intro d; rw [ENNReal.ofReal_mul (by positivity)]
                · rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_d, ← hOF_deriv_dom, ← ENNReal.tsum_mul_left]
                  apply tsum_congr; intro d; rw [ENNReal.ofReal_mul (by positivity)]
      rw [hrew, ← ENNReal.ofReal_toReal hOF_fin,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
            (mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity))]
      congr 1; dsimp only [rho_val, of_val, of_der]; ring
    have hdφ_nn : ∀ d : Dom, 0 ≤ dφ_lo d (1 / 2) := fun d => by
      dsimp only [dφ_lo]; rw [tOfW_half]
      have : 0 ≤ rhoDom := by unfold rhoDom; norm_num
      positivity
    have hrho_nn : 0 ≤ (27 / 4 : ℝ) * rho_val := by
      dsimp only [rho_val, of_val, of_der]
      have h1 : 0 ≤ (evalS (OF_coeff qRho F') (3 / 2)).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ ∑' k : ℕ, (k : ℝ) * (OF_coeff qRho F' k).toReal * (3 / 2 : ℝ) ^ (k - 1) :=
        tsum_nonneg fun k => by positivity
      positivity
    have hsum : Summable (fun d : Dom => dφ_lo d (1 / 2)) := by
      refine summable_of_sum_le hdφ_nn (c := (27 / 4 : ℝ) * rho_val) (fun s => ?_)
      have hle : ∑ d ∈ s, ENNReal.ofReal (dφ_lo d (1 / 2)) ≤ ENNReal.ofReal ((27 / 4 : ℝ) * rho_val) := by
        rw [← h1_enn]; exact sum_le_tsum _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hdφ_nn d)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hrho_nn).mp hle
    refine ⟨hsum, ?_⟩
    have h2 := ENNReal.ofReal_tsum_of_nonneg hdφ_nn hsum
    rw [h1_enn] at h2
    have h3 := congrArg ENNReal.toReal h2
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hdφ_nn), ENNReal.toReal_ofReal hrho_nn] at h3
  have hS_ex : ∃ S : Finset Dom, rho_val - ε / 2 < 2 * (∑ d ∈ S, dφ_lo d (1 / 2)) / (27 / 2) := by
    have htend := hsum_dφ_half.1.hasSum
    rw [hsum_dφ_half.2] at htend
    have hev := htend.eventually (Ioi_mem_nhds (show (27 / 4 : ℝ) * (rho_val - ε / 2) < (27 / 4 : ℝ) * rho_val by linarith))
    rcases hev.exists with ⟨S, hS⟩
    exact ⟨S, by linarith⟩
  rcases hS_ex with ⟨S, hS⟩
  let fin_lo : ℝ → ℝ := fun w => 2 * (∑ d ∈ S, dφ_lo d w) / (2 * (1 + w) ^ 2 * (1 + 4 * w))
  have hfin_cont : ContinuousAt fin_lo (1 / 2) := by
    dsimp only [fin_lo]
    have hsum_c : ContinuousAt (fun w => ∑ d ∈ S, dφ_lo d w) (1 / 2) := by
      refine continuousAt_finset_sum' S fun d _ => ?_
      dsimp only [dφ_lo]
      have ht_c : ContinuousAt tOfW (1 / 2) := (hasDerivAt_tOfW (w := 1 / 2) (by norm_num)).continuousAt
      have h1 : ContinuousAt (fun w : ℝ => (1 + w) * (1 + 3 * w) * (1 + w) ^ d.2.length +
          w * (1 + w) ^ 2 * (d.2.length : ℝ) * (1 + w) ^ (d.2.length - 1)) (1 / 2) := by fun_prop
      exact h1.mul ((ht_c.pow _).mul continuousAt_const)
    have hden_c : ContinuousAt (fun w : ℝ => 2 * (1 + w) ^ 2 * (1 + 4 * w)) (1 / 2) := by fun_prop
    exact (continuousAt_const.mul hsum_c).div hden_c (by norm_num)
  have hfin_half : rho_val - ε < fin_lo (1 / 2) := by
    have h1 : fin_lo (1 / 2) = 2 * (∑ d ∈ S, dφ_lo d (1 / 2)) / (27 / 2) := by
      dsimp only [fin_lo]; norm_num
    rw [h1]; linarith
  have hfin_ev : ∀ᶠ w in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), rho_val - ε < fin_lo w :=
    (hfin_cont.continuousWithinAt (s := Set.Iio (1 / 2))).eventually (Ioi_mem_nhds hfin_half)
  rcases Metric.mem_nhdsWithin_iff.mp hfin_ev with ⟨δ, hδ_pos, hδ⟩
  refine ⟨max (1 / 4) (1 / 2 - δ), by positivity, by rw [max_lt_iff]; exact ⟨by norm_num, by linarith⟩, fun w hw1 hw2 => ?_⟩
  have hw0 : 0 < w := lt_trans (by positivity) hw1
  have hdist : dist w (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ)]
  have hfin_w : rho_val - ε < fin_lo w := hδ ⟨hdist, hw2⟩
  let H_I : ℝ → ℝ := fun x => ∑' n : ℕ, domCoeff ψI n * (tOfW x) ^ n
  have hHI_dom : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      Summable (fun d : Dom => φ d x) ∧ H_I x = ∑' d : Dom, φ d x := by
    intro x hx0 hx
    have htx0 := le_of_lt (tOfW_pos hx0)
    have htx_lt : tOfW x < rhoDom := by
      rw [← tOfW_half]; exact tOfW_strictMono (le_of_lt hx0) hx (le_refl _)
    have hsum_n : Summable (fun n : ℕ => domCoeff ψI n * (tOfW x) ^ n) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n))
        (fun n => ?_) (summable_pow_mul_dDom htx0 htx_lt 1)
      have h1 := domCoeff_le_mul_size_dDom (ψ := ψI) (M := 1) (fun q => by
        have h2 := sumRightIn_le_size hgF0 hgF1 q.1
        have h3 : (q.1.size : ℝ) ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by push_cast; linarith
        linarith) n
      have hd := dDom_nonneg n; rw [pow_one]; exact mul_le_mul_of_nonneg_right (by nlinarith only [h1, hd]) (pow_nonneg htx0 n)
    have h1 := tNg0_eq_double_tsum hgF0 hx0 (le_of_lt hx)
    rw [domCoeff_tsum_enn hψI0 htx0,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n)) hsum_n] at h1
    have h2 := tNg0_eq_mul_Vg hgF0 hgF1 hx0 hx
    rw [h1, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n))] at h2
    have hVg_enn : ENNReal.ofReal (x * (1 + x) ^ 2) * evalS (Vg_coeff gF x) (1 + x) =
        ∑' d : Dom, ENNReal.ofReal (φ d x) := by
      have hVg_of : evalS (Vg_coeff gF x) (1 + x) = ENNReal.ofReal (tOfW x) ^ F'.size * evalS (OF_coeff (qOfW x) F') (1 + x) := by
        unfold evalS; rw [← ENNReal.tsum_mul_left]
        apply tsum_congr; intro k; rw [Vg_coeff_count_eq_OF hx0 (le_of_lt hx) F' k, mul_assoc]
      rw [hVg_of]; unfold evalS OF_coeff wCoeff
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm, tsum_prod', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr; rintro ⟨P, hne⟩
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      let e : (Σ k : ℕ, { U : PlaneForest // U.length = k }) ≃ PlaneForest :=
        { toFun := fun ⟨_, U⟩ => U.1
          invFun := fun U => ⟨U.length, ⟨U, rfl⟩⟩
          left_inv := fun ⟨k, ⟨U, hk⟩⟩ => by subst hk; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.tsum_eq e, tsum_sigma']
      apply tsum_congr; intro k
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr; rintro ⟨U, hU⟩
      dsimp only [e, Equiv.coe_fn_mk, φ]
      rw [hU, qOfW_mul_one_sub (le_of_lt hx0) (le_of_lt hx)]
      conv_rhs =>
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow htx0,
            ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_natCast, pow_add, pow_add]
      ring
    have hHI_enn : ENNReal.ofReal (H_I x) = ∑' d : Dom, ENNReal.ofReal (φ d x) := by
      have hVg_fin : evalS (Vg_coeff gF x) (1 + x) ≠ ⊤ := by
        have hVg_of : evalS (Vg_coeff gF x) (1 + x) = ENNReal.ofReal (tOfW x) ^ F'.size * evalS (OF_coeff (qOfW x) F') (1 + x) := by
          unfold evalS; rw [← ENNReal.tsum_mul_left]
          apply tsum_congr; intro k; rw [Vg_coeff_count_eq_OF hx0 (le_of_lt hx) F' k, mul_assoc]
        rw [hVg_of]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ne_top_of_le_ne_top (OF_coeff_evalS_ne_top hx0 (le_of_lt hx) F') (evalS_mono (by linarith) (by linarith)))
      dsimp only [H_I]; rw [h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVg_fin, hVg_enn]
    have hHI_nn : 0 ≤ H_I x := tsum_nonneg fun n => mul_nonneg (domCoeff_nonneg hψI0 n) (pow_nonneg htx0 n)
    have hsum_d' : Summable (fun d : Dom => φ d x) := by
      refine summable_of_sum_le (fun d => hφ_nn d x hx0) (c := H_I x) (fun s => ?_)
      have hle : ∑ d ∈ s, ENNReal.ofReal (φ d x) ≤ ENNReal.ofReal (H_I x) := by
        rw [hHI_enn]; exact sum_le_tsum _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hφ_nn d x hx0)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hHI_nn).mp hle
    refine ⟨hsum_d', ?_⟩
    have h3 := ENNReal.ofReal_tsum_of_nonneg (fun d => hφ_nn d x hx0) hsum_d'
    rw [← hHI_enn] at h3
    have h4 := congrArg ENNReal.toReal h3.symm
    rwa [ENNReal.toReal_ofReal hHI_nn, ENNReal.toReal_ofReal (tsum_nonneg fun d => hφ_nn d x hx0)] at h4
  let R_S : ℝ → ℝ := fun x => H_I x - ∑ d ∈ S, φ d x
  have hRS_mono : MonotoneOn R_S (Set.Ioo 0 (1 / 2)) := by
    intro x₁ hx₁ x₂ hx₂ hle
    dsimp only [R_S]
    have h1 := hHI_dom x₁ hx₁.1 hx₁.2
    have h2 := hHI_dom x₂ hx₂.1 hx₂.2
    rw [h1.2, h2.2]
    have hsplit : ∀ (x : ℝ), 0 < x → x < 1 / 2 →
        (∑' d : Dom, φ d x) - ∑ d ∈ S, φ d x = ∑' d : Dom, if d ∈ S then 0 else φ d x := by
      intro x hx0 hx
      have hsumx := (hHI_dom x hx0 hx).1
      have hsum_in : Summable (fun d : Dom => if d ∈ S then φ d x else 0) :=
        summable_of_ne_finset_zero (s := S) fun d hd => by simp [hd]
      have hsum_out : Summable (fun d : Dom => if d ∈ S then 0 else φ d x) := by
        have hrew : (fun d : Dom => if d ∈ S then 0 else φ d x) = fun d => φ d x - (if d ∈ S then φ d x else 0) := by
          funext d; split_ifs <;> ring
        rw [hrew]; exact hsumx.sub hsum_in
      have hadd := hsum_in.tsum_add hsum_out
      have htot : (∑' d : Dom, ((if d ∈ S then φ d x else 0) + (if d ∈ S then 0 else φ d x))) = ∑' d : Dom, φ d x := by
        apply tsum_congr; intro d; split_ifs <;> ring
      have hin_eq : (∑' d : Dom, if d ∈ S then φ d x else 0) = ∑ d ∈ S, φ d x := by
        rw [tsum_eq_sum (s := S) (fun d hd => by simp [hd])]
        exact Finset.sum_congr rfl fun d hd => by simp [hd]
      rw [htot, hin_eq] at hadd
      linarith
    rw [hsplit x₁ hx₁.1 hx₁.2, hsplit x₂ hx₂.1 hx₂.2]
    have hsum_out1 : Summable (fun d : Dom => if d ∈ S then 0 else φ d x₁) :=
      h1.1.of_nonneg_of_le (fun d => by split_ifs; exact le_refl 0; exact hφ_nn d x₁ hx₁.1)
        (fun d => by split_ifs; exact hφ_nn d x₁ hx₁.1; exact le_refl _)
    have hsum_out2 : Summable (fun d : Dom => if d ∈ S then 0 else φ d x₂) :=
      h2.1.of_nonneg_of_le (fun d => by split_ifs; exact le_refl 0; exact hφ_nn d x₂ hx₂.1)
        (fun d => by split_ifs; exact hφ_nn d x₂ hx₂.1; exact le_refl _)
    refine hsum_out1.tsum_le_tsum (fun d => ?_) hsum_out2
    split_ifs
    · exact le_refl 0
    · exact hφ_mono d hx₁ hx₂ hle
  have hHI_d := domWeight_ratio_eq_deriv hψI0 hψI_le hw0 hw2
  have hS_d : ∃ dS : ℝ, HasDerivAt (fun x => ∑ d ∈ S, φ d x) dS w ∧ ∑ d ∈ S, dφ_lo d w ≤ dS := by
    have hall : ∀ d ∈ S, ∃ dv : ℝ, HasDerivAt (φ d) dv w ∧ dφ_lo d w ≤ dv := fun d _ => hφ_deriv_ge d w hw0 hw2
    choose dv hdv_d hdv_le using hall
    refine ⟨∑ d ∈ S, if h : d ∈ S then dv d h else 0, ?_, ?_⟩
    · have hsum_d' : HasDerivAt (fun x => ∑ d ∈ S, φ d x) (∑ d ∈ S, if h : d ∈ S then dv d h else 0) w := by
        have := HasDerivAt.fun_sum (u := S) (A := fun d x => φ d x)
          (A' := fun d => if h : d ∈ S then dv d h else 0) (fun d hd => by simp only [hd, ↓reduceDIte]; exact hdv_d d hd)
        exact this
      exact hsum_d'
    · refine Finset.sum_le_sum fun d hd => ?_
      simp only [hd, ↓reduceDIte]; exact hdv_le d hd
  rcases hS_d with ⟨dS, hdS_d, hdS_ge⟩
  have hRS_d : HasDerivAt R_S ((∑' q, domWeight w q * ψI q) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w)) - dS) w :=
    hHI_d.2.sub hdS_d
  have hRS_deriv_nn : 0 ≤ (∑' q, domWeight w q * ψI q) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w)) - dS := by
    have htend := hRS_d.tendsto_slope_zero_right
    have hnn_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ t⁻¹ • (R_S (w + t) - R_S w) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 - w by linarith)] with t ht
      have hge := hRS_mono (a := w) (b := w + t) ⟨hw0, hw2⟩ ⟨by linarith [hw0, ht.1], by linarith [hw2, ht.2]⟩ (by linarith [ht.1])
      rw [smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht.1)) (by linarith)
    exact ge_of_tendsto htend hnn_ev
  have hS1'_pos : 0 < 2 * (1 + w) ^ 2 * (1 + 4 * w) := by positivity
  have hS2_pos : 0 < S2_re w := by
    rw [S2_re_eq hw0 hw2]
    have h1m2 : 0 < 1 - 2 * w := by linarith
    positivity
  have hI_ge_fin : fin_lo w ≤ 2 * (∑' q, domWeight w q * ψI q) / S2_re w := by
    dsimp only [fin_lo]
    rw [div_le_iff₀ hS1'_pos]
    have h1 : (∑ d ∈ S, dφ_lo d w) ≤ (∑' q, domWeight w q * ψI q) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w)) := by
      linarith only [hdS_ge, hRS_deriv_nn]
    have h2 : 2 * (∑' q, domWeight w q * ψI q) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w)) =
        2 * ((∑' q, domWeight w q * ψI q) / S2_re w * (2 * (1 + w) ^ 2 * (1 + 4 * w))) := by ring
    linarith only [h1, h2]
  have hsum_R : Summable (fun q => domWeight w q * sumRightRoot gF q.1) := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q) (sumRightRoot_nonneg hgF0 q.1))
      (fun q => by have := mul_le_mul_of_nonneg_left (sumRightRoot_count_le F' q.1) (domWeight_nonneg hw0 q); linarith)
      (domWeight_tsum hw0 hw2).1
  have hsum_C1 : Summable (fun q => domWeight w q * countRightSib F' q.1) := by
    have hrew : (fun q => domWeight w q * countRightSib F' q.1) =
        fun q => domWeight w q * sumRightRoot gF q.1 + domWeight w q * ψI q := by
      funext q; unfold countRightSib; rw [sumRightSib_eq_add]; ring
    rw [hrew]; exact hsum_R.add hHI_d.1
  have hsum_C2 : Summable (fun q => domWeight w q * countRightSib F' q.2.mirror) := by
    let e : (PlaneForest × PlaneForest) ≃ (PlaneForest × PlaneForest) :=
      { toFun := fun q => (q.2.mirror, q.1.mirror)
        invFun := fun q => (q.2.mirror, q.1.mirror)
        left_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror]
        right_inv := fun ⟨T, U⟩ => by simp [PlaneForest.mirror_mirror] }
    have hrew : (fun q => domWeight w q * countRightSib F' q.2.mirror) = (fun q => domWeight w q * countRightSib F' q.1) ∘ e := by
      funext ⟨T, U⟩; dsimp only [Function.comp_def, e, Equiv.coe_fn_mk]
      unfold domWeight
      rw [PlaneForest.size_mirror, PlaneForest.size_mirror, add_comm U.size T.size, ← f_mirror_swap T U]
    rw [hrew]; exact hsum_C1.comp_injective e.injective
  have htot_ge : 2 * (∑' q, domWeight w q * ψI q) ≤
      ∑' q, domWeight w q * (countRightSib F' q.1 + countRightSib F' q.2.mirror) := by
    have h1 : (∑' q, domWeight w q * (countRightSib F' q.1 + countRightSib F' q.2.mirror)) =
        2 * (∑' q, domWeight w q * countRightSib F' q.1) := by
      simp_rw [mul_add]; rw [hsum_C1.tsum_add hsum_C2, domWeight_tsum_mirror (countRightSib F')]; ring
    rw [h1]
    have h2 : (∑' q, domWeight w q * ψI q) ≤ ∑' q, domWeight w q * countRightSib F' q.1 := by
      refine hHI_d.1.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left ?_ (domWeight_nonneg hw0 q)) hsum_C1
      unfold countRightSib; rw [sumRightSib_eq_add]
      have := sumRightRoot_nonneg hgF0 q.1; dsimp only [ψI]; linarith
    linarith
  have hdiv_ge := div_le_div_of_nonneg_right htot_ge (le_of_lt hS2_pos)
  linarith only [hfin_w, hI_ge_fin, hdiv_ge]


theorem domino_jensen_contradiction
    {z t0 v Bv c : ℝ} (hz0 : 0 < z) (hBv0 : 0 < Bv) (hc0 : 0 < c)
    (hZ_fin : Z_enn z t0 v ≠ ⊤)
    {E : ℕ} (A_w lam mu_hi : Fin E → ℝ) (hA_nn : ∀ i, 0 ≤ A_w i)
    (hlam_rng : ∀ i, 0 ≤ lam i ∧ lam i < 1)
    (smallF : Finset PlaneForest) (deltaF rho_lo : PlaneForest → ℝ) (hdelta_nn : ∀ F ∈ smallF, 0 ≤ deltaF F)
    (hM_bound : ∀ T : PlaneForest,
      (M_enn t0 v T.mirror ≠ ⊤) ∧ 0 < (M_enn t0 v T.mirror).toReal ∧
      Real.log (M_enn t0 v T.mirror).toReal ≥
        (T.size : ℝ) * Real.log (Bv * (1 + c)) -
        (∑ i : Fin E, A_w i * Lambda (lam i) T) +
        ∑ F ∈ smallF, deltaF F * countRightSib F.mirror T)
    (hExp_dens : ∀ i : Fin E, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w ≤
          mu_hi i + ε)
    (hSmall_dens : ∀ F ∈ smallF, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        rho_lo F - ε ≤
          (∑' q : PlaneForest × PlaneForest, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w)
    (hmargin : (∑ i : Fin E, A_w i * mu_hi i) - (∑ F ∈ smallF, deltaF F * rho_lo F) <
      Real.log (z * Bv * (1 + c) / rhoDom)) :
    False := by
  set α : ℝ := Real.log (z * Bv * (1 + c) / rhoDom)
  set M_net : ℝ := (∑ i : Fin E, A_w i * mu_hi i) - (∑ F ∈ smallF, deltaF F * rho_lo F)
  set δ : ℝ := (α - M_net) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hrho_pos : 0 < rhoDom := by unfold rhoDom; norm_num
  set W_sum : ℝ := (∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F) + 1
  have hW_sum_pos : 0 < W_sum := by
    have h1 : 0 ≤ ∑ i : Fin E, A_w i := Finset.sum_nonneg fun i _ => hA_nn i
    have h2 : 0 ≤ ∑ F ∈ smallF, deltaF F := Finset.sum_nonneg hdelta_nn
    dsimp only [W_sum]; linarith
  set ε₀ : ℝ := δ / W_sum
  have hε₀_pos : 0 < ε₀ := div_pos hδ_pos hW_sum_pos
  have hw_exp : ∃ wE : ℝ, wE < 1 / 2 ∧ ∀ i : Fin E, ∀ w : ℝ, wE < w → w < 1 / 2 →
      (∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w ≤ mu_hi i + ε₀ := by
    choose w0 _ hw0_lt hw0_bd using fun i : Fin E => hExp_dens i ε₀ hε₀_pos
    let S := Finset.univ.image w0
    by_cases hE : S.Nonempty
    · refine ⟨S.max' hE, ?_, fun i w hw1 hw2 => hw0_bd i w (lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hw1) hw2⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hE) with ⟨i, _, hi⟩
      rw [← hi]; exact hw0_lt i
    · refine ⟨0, by norm_num, fun i => ?_⟩
      exact absurd ⟨w0 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ hE
  have hw_small : ∃ wS : ℝ, wS < 1 / 2 ∧ ∀ F ∈ smallF, ∀ w : ℝ, wS < w → w < 1 / 2 →
      rho_lo F - ε₀ ≤ (∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w := by
    choose w0 _ hw0_lt hw0_bd using fun F (hF : F ∈ smallF) => hSmall_dens F hF ε₀ hε₀_pos
    let S := smallF.attach.image (fun x => w0 x.1 x.2)
    by_cases hne : S.Nonempty
    · refine ⟨S.max' hne, ?_, fun F hF w hw1 hw2 =>
        hw0_bd F hF w (lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_attach smallF ⟨F, hF⟩))) hw1) hw2⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hne) with ⟨⟨F, hF⟩, _, hi⟩
      rw [← hi]; exact hw0_lt F hF
    · refine ⟨0, by norm_num, fun F hF => ?_⟩
      exact absurd ⟨w0 F hF, Finset.mem_image_of_mem _ (Finset.mem_attach smallF ⟨F, hF⟩)⟩ hne
  rcases hw_exp with ⟨wE, hwE_lt, hwE_bd⟩
  rcases hw_small with ⟨wS, hwS_lt, hwS_bd⟩
  set Z_re : ℝ := (Z_enn z t0 v).toReal
  have hZ_nn : 0 ≤ Z_re := ENNReal.toReal_nonneg
  set B_tar : ℝ := 2 * (Z_re / δ + 1)
  have hB_pos : 0 < B_tar := by positivity
  set w_cut : ℝ := max (max (1 / 4 : ℝ) (max wE wS)) (1 / 2 - δ / (2 * B_tar))
  have hw_cut_lt : w_cut < 1 / 2 := by
    dsimp only [w_cut]
    rw [max_lt_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨by norm_num, hwE_lt, hwS_lt⟩, by
      have : 0 < δ / (2 * B_tar) := by positivity
      linarith⟩
  set w : ℝ := (w_cut + 1 / 2) / 2
  have hw_gt_cut : w_cut < w := by dsimp only [w]; linarith
  have hw_lt : w < 1 / 2 := by dsimp only [w]; linarith
  have hw_gt_quarter : (1 / 4 : ℝ) < w := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw_gt_cut
  have hw0 : 0 < w := by linarith
  have hw_gt_E : wE < w := lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hw_gt_cut
  have hw_gt_S : wS < w := lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hw_gt_cut
  have h1m2w_lt : 1 - 2 * w < δ / B_tar := by
    have h1 : 1 / 2 - δ / (2 * B_tar) < w := lt_of_le_of_lt (le_max_right _ _) hw_gt_cut
    have h2 : 2 * (δ / (2 * B_tar)) = δ / B_tar := by ring
    linarith only [h1, h2]
  let G : PlaneForest × PlaneForest → ℝ := fun q =>
    (∑ i : Fin E, A_w i * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) -
    (∑ F ∈ smallF, deltaF F * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))
  have hterm_le_Z : ∀ q : PlaneForest × PlaneForest,
      ENNReal.ofReal (domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q)) ≤
        ENNReal.ofReal (1 / δ) *
          (ENNReal.ofReal z ^ (q.1.size + q.2.size) * (f q.1 q.2 : ENNReal) *
            M_enn t0 v q.1.mirror * M_enn t0 v q.2) := by
    intro q
    set n := q.1.size + q.2.size
    have hM1 := hM_bound q.1
    have hM2 := hM_bound q.2.mirror
    rw [PlaneForest.mirror_mirror, PlaneForest.size_mirror] at hM2
    have hprod_M : Real.exp ((n : ℝ) * Real.log (Bv * (1 + c)) - G q) ≤
        (M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal := by
      have hlog_add : Real.log ((M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal) =
          Real.log (M_enn t0 v q.1.mirror).toReal + Real.log (M_enn t0 v q.2).toReal :=
        Real.log_mul (ne_of_gt hM1.2.1) (ne_of_gt hM2.2.1)
      have hG_add : (n : ℝ) * Real.log (Bv * (1 + c)) - G q ≤
          Real.log ((M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal) := by
        rw [hlog_add]
        have hsum_G1 : (∑ i : Fin E, A_w i * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) =
            (∑ i : Fin E, A_w i * Lambda (lam i) q.1) + (∑ i : Fin E, A_w i * Lambda (lam i) q.2.mirror) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        have hsum_G2 : (∑ F ∈ smallF, deltaF F * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) =
            (∑ F ∈ smallF, deltaF F * countRightSib F.mirror q.1) +
            (∑ F ∈ smallF, deltaF F * countRightSib F.mirror q.2.mirror) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro F _; ring
        have hn_cast : (n : ℝ) = (q.1.size : ℝ) + (q.2.size : ℝ) := by dsimp only [n]; push_cast; rfl
        dsimp only [G]; rw [hsum_G1, hsum_G2, hn_cast]
        linarith only [hM1.2.2, hM2.2.2]
      calc
        Real.exp ((n : ℝ) * Real.log (Bv * (1 + c)) - G q)
          ≤ Real.exp (Real.log ((M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal)) := Real.exp_le_exp.mpr hG_add
        _ = (M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal :=
          Real.exp_log (mul_pos hM1.2.1 hM2.2.1)
    have hnt_le : (n : ℝ) * (tOfW w) ^ n * Real.exp ((α - δ) * (n : ℝ)) ≤
        (1 / δ) * (z * Bv * (1 + c)) ^ n := by
      have ht_le : tOfW w ≤ rhoDom := tOfW_le_rho (le_of_lt hw0) (le_of_lt hw_lt)
      have ht0 := le_of_lt (tOfW_pos hw0)
      have hpow_t : (tOfW w) ^ n ≤ rhoDom ^ n := pow_le_pow_left₀ ht0 ht_le n
      have hexp_δ : (n : ℝ) * δ ≤ Real.exp (δ * (n : ℝ)) := by
        have := Real.add_one_le_exp (δ * (n : ℝ)); linarith
      have hexp_α : Real.exp (α * (n : ℝ)) = (z * Bv * (1 + c) / rhoDom) ^ n := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      have hsplit : Real.exp ((α - δ) * (n : ℝ)) * Real.exp (δ * (n : ℝ)) = Real.exp (α * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : (n : ℝ) * δ * Real.exp ((α - δ) * (n : ℝ)) ≤ (z * Bv * (1 + c) / rhoDom) ^ n := by
        calc
          (n : ℝ) * δ * Real.exp ((α - δ) * (n : ℝ))
            ≤ Real.exp (δ * (n : ℝ)) * Real.exp ((α - δ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp_δ (le_of_lt (Real.exp_pos _))
          _ = Real.exp (α * (n : ℝ)) := by rw [mul_comm, hsplit]
          _ = (z * Bv * (1 + c) / rhoDom) ^ n := hexp_α
      have h2 : (n : ℝ) * Real.exp ((α - δ) * (n : ℝ)) ≤ (1 / δ) * (z * Bv * (1 + c) / rhoDom) ^ n := by
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / δ by positivity)
        have h4 : 1 / δ * ((n : ℝ) * δ * Real.exp ((α - δ) * (n : ℝ))) = (n : ℝ) * Real.exp ((α - δ) * (n : ℝ)) := by
          field_simp [ne_of_gt hδ_pos]
        linarith only [h3, h4]
      calc
        (n : ℝ) * (tOfW w) ^ n * Real.exp ((α - δ) * (n : ℝ))
          = (tOfW w) ^ n * ((n : ℝ) * Real.exp ((α - δ) * (n : ℝ))) := by ring
        _ ≤ rhoDom ^ n * ((1 / δ) * (z * Bv * (1 + c) / rhoDom) ^ n) :=
            mul_le_mul hpow_t h2 (by positivity) (pow_nonneg (le_of_lt hrho_pos) n)
        _ = (1 / δ) * (z * Bv * (1 + c)) ^ n := by
            rw [div_pow]; field_simp [pow_ne_zero n (ne_of_gt hrho_pos)]
    have hreal_le : domWeight w q * Real.exp ((α - δ) * (n : ℝ) - G q) ≤
        (1 / δ) * (z ^ n * (f q.1 q.2 : ℝ) * (M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal) := by
      have hexp_sub : Real.exp ((α - δ) * (n : ℝ) - G q) =
          Real.exp ((α - δ) * (n : ℝ)) * Real.exp (-G q) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have hBv_pow : (Bv * (1 + c)) ^ n * Real.exp (-G q) =
          Real.exp ((n : ℝ) * Real.log (Bv * (1 + c)) - G q) := by
        have h1 : Real.exp ((n : ℝ) * Real.log (Bv * (1 + c))) = (Bv * (1 + c)) ^ n := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        rw [← h1, ← Real.exp_add, sub_eq_add_neg]
      unfold domWeight
      calc
        (n : ℝ) * (tOfW w) ^ n * (f q.1 q.2 : ℝ) * Real.exp ((α - δ) * (n : ℝ) - G q)
          = ((n : ℝ) * (tOfW w) ^ n * Real.exp ((α - δ) * (n : ℝ))) * ((f q.1 q.2 : ℝ) * Real.exp (-G q)) := by
              rw [hexp_sub]; ring
        _ ≤ ((1 / δ) * (z * Bv * (1 + c)) ^ n) * ((f q.1 q.2 : ℝ) * Real.exp (-G q)) :=
            mul_le_mul_of_nonneg_right hnt_le (by positivity)
        _ = (1 / δ) * (z ^ n * (f q.1 q.2 : ℝ)) * ((Bv * (1 + c)) ^ n * Real.exp (-G q)) := by
            rw [mul_assoc z Bv (1 + c), mul_pow]; ring
        _ = (1 / δ) * (z ^ n * (f q.1 q.2 : ℝ)) * Real.exp ((n : ℝ) * Real.log (Bv * (1 + c)) - G q) := by rw [hBv_pow]
        _ ≤ (1 / δ) * (z ^ n * (f q.1 q.2 : ℝ)) * ((M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal) :=
            mul_le_mul_of_nonneg_left hprod_M (by positivity)
        _ = (1 / δ) * (z ^ n * (f q.1 q.2 : ℝ) * (M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal) := by ring
    calc
      ENNReal.ofReal (domWeight w q * Real.exp ((α - δ) * (n : ℝ) - G q))
        ≤ ENNReal.ofReal ((1 / δ) * (z ^ n * (f q.1 q.2 : ℝ) * (M_enn t0 v q.1.mirror).toReal * (M_enn t0 v q.2).toReal)) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (1 / δ) *
            (ENNReal.ofReal z ^ n * (f q.1 q.2 : ENNReal) * M_enn t0 v q.1.mirror * M_enn t0 v q.2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (le_of_lt hz0), ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal hM1.1, ENNReal.ofReal_toReal hM2.1]
  have hLHS_enn_le : (∑' q : PlaneForest × PlaneForest,
      ENNReal.ofReal (domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q))) ≤
      ENNReal.ofReal (1 / δ) * Z_enn z t0 v := by
    unfold Z_enn; rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hterm_le_Z
  have hLHS_sum : Summable (fun q : PlaneForest × PlaneForest =>
      domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q)) ∧
      (∑' q : PlaneForest × PlaneForest,
        domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q)) ≤ Z_re / δ := by
    have hnn : ∀ q, 0 ≤ domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q) :=
      fun q => mul_nonneg (domWeight_nonneg hw0 q) (le_of_lt (Real.exp_pos _))
    have hrhs_eq : ENNReal.ofReal (1 / δ) * Z_enn z t0 v = ENNReal.ofReal (Z_re / δ) := by
      rw [← ENNReal.ofReal_toReal hZ_fin, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [Z_re]; ring
    rw [hrhs_eq] at hLHS_enn_le
    have hsum : Summable (fun q => domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q)) := by
      refine summable_of_sum_le hnn (c := Z_re / δ) (fun s => ?_)
      have hle : ∑ q ∈ s, ENNReal.ofReal (domWeight w q * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q)) ≤
          ENNReal.ofReal (Z_re / δ) := le_trans (sum_le_tsum _) hLHS_enn_le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    refine ⟨hsum, ?_⟩
    have h2 := ENNReal.ofReal_tsum_of_nonneg hnn hsum
    rw [← h2] at hLHS_enn_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLHS_enn_le
  have hS1_pos : 0 < S1_re w := by rw [S1_re_eq hw0 hw_lt]; positivity
  have hS2_pos : 0 < S2_re w := by
    rw [S2_re_eq hw0 hw_lt]
    have h1m2 : 0 < 1 - 2 * w := by linarith
    positivity
  have hsum_L_pair : ∀ i : Fin E, Summable (fun q => domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) := by
    intro i
    have hsum_sz := (domWeight_mul_size_tsum hw0 hw_lt).1
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q)
      (add_nonneg (sumRightSib_nonneg (fun _ => pow_nonneg (hlam_rng i).1 _) q.1)
        (sumRightSib_nonneg (fun _ => pow_nonneg (hlam_rng i).1 _) q.2.mirror))) (fun q => ?_) hsum_sz
    have h1 := sumRightSib_le_size (g := fun F => lam i ^ F.size) (fun F => pow_le_one₀ (hlam_rng i).1 (le_of_lt (hlam_rng i).2)) q.1
    have h2 := sumRightSib_le_size (g := fun F => lam i ^ F.size) (fun F => pow_le_one₀ (hlam_rng i).1 (le_of_lt (hlam_rng i).2)) q.2.mirror
    rw [PlaneForest.size_mirror] at h2
    have hle : Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by
      unfold Lambda; push_cast; linarith
    exact mul_le_mul_of_nonneg_left hle (domWeight_nonneg hw0 q)
  have hsum_C_pair : ∀ F ∈ smallF, Summable (fun q => domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) := by
    intro F _
    have hsum_sz := (domWeight_mul_size_tsum hw0 hw_lt).1
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q)
      (add_nonneg (sumRightSib_nonneg (fun _ => by split_ifs <;> norm_num) q.1)
        (sumRightSib_nonneg (fun _ => by split_ifs <;> norm_num) q.2.mirror))) (fun q => ?_) hsum_sz
    have h1 := sumRightSib_le_size (g := fun F₀ => if F₀ = F.mirror then 1 else 0) (fun _ => by split_ifs <;> norm_num) q.1
    have h2 := sumRightSib_le_size (g := fun F₀ => if F₀ = F.mirror then 1 else 0) (fun _ => by split_ifs <;> norm_num) q.2.mirror
    rw [PlaneForest.size_mirror] at h2
    have hle : countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by
      unfold countRightSib; push_cast; linarith
    exact mul_le_mul_of_nonneg_left hle (domWeight_nonneg hw0 q)
  have hsum_G : Summable (fun q => domWeight w q * G q) := by
    have hrew : (fun q => domWeight w q * G q) =
        fun q => (∑ i : Fin E, A_w i * (domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror))) -
                 (∑ F ∈ smallF, deltaF F * (domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))) := by
      funext q; dsimp only [G]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
    rw [hrew]
    exact (summable_sum fun i _ => (hsum_L_pair i).mul_left (A_w i)).sub
      (summable_sum fun F hF => (hsum_C_pair F hF).mul_left (deltaF F))
  have hEG_div_S2 : (∑' q, domWeight w q * G q) / S2_re w ≤ M_net + δ := by
    have hG_eq : (∑' q, domWeight w q * G q) =
        (∑ i : Fin E, A_w i * ∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) -
        (∑ F ∈ smallF, deltaF F * ∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) := by
      have hrew : (fun q => domWeight w q * G q) =
          fun q => (∑ i : Fin E, A_w i * (domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror))) -
                   (∑ F ∈ smallF, deltaF F * (domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))) := by
        funext q; dsimp only [G]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
      rw [hrew, (summable_sum fun i _ => (hsum_L_pair i).mul_left (A_w i)).tsum_sub
          (summable_sum fun F hF => (hsum_C_pair F hF).mul_left (deltaF F)),
          Summable.tsum_finsetSum (fun i _ => (hsum_L_pair i).mul_left (A_w i)),
          Summable.tsum_finsetSum (fun F hF => (hsum_C_pair F hF).mul_left (deltaF F))]
      congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; rw [tsum_mul_left])
    rw [hG_eq, sub_div]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
    have h1 : (∑ i : Fin E, A_w i * (∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w) ≤
        (∑ i : Fin E, A_w i * mu_hi i) + (∑ i : Fin E, A_w i) * ε₀ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      have hbd := hwE_bd i w hw_gt_E hw_lt
      have := mul_le_mul_of_nonneg_left hbd (hA_nn i); linarith
    have h2 : (∑ F ∈ smallF, deltaF F * rho_lo F) - (∑ F ∈ smallF, deltaF F) * ε₀ ≤
        ∑ F ∈ smallF, deltaF F * (∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun F hF => ?_
      rw [mul_div_assoc]
      have hbd := hwS_bd F hF w hw_gt_S hw_lt
      have := mul_le_mul_of_nonneg_left hbd (hdelta_nn F hF); linarith
    have h3 : ((∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F)) * ε₀ ≤ δ := by
      have hle : (∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F) ≤ W_sum := by dsimp only [W_sum]; linarith
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hε₀_pos)
      dsimp only [ε₀] at this ⊢; rw [mul_div_cancel₀ _ (ne_of_gt hW_sum_pos)] at this; exact this
    dsimp only [M_net]; linarith
  set m : ℝ := ((α - δ) * S2_re w - ∑' q, domWeight w q * G q) / S1_re w
  have hm_ge : (S2_re w / S1_re w) * δ ≤ m := by
    dsimp only [m]
    have h1 : (α - δ) * S2_re w - ∑' q, domWeight w q * G q ≥ S2_re w * δ := by
      have h2 := (div_le_iff₀ hS2_pos).mp hEG_div_S2
      dsimp only [δ] at h2 ⊢; linarith
    calc
      S2_re w / S1_re w * δ = (S2_re w * δ) / S1_re w := by ring
      _ ≤ ((α - δ) * S2_re w - ∑' q, domWeight w q * G q) / S1_re w :=
        div_le_div_of_nonneg_right h1 (le_of_lt hS1_pos)
  have hsum_lin : Summable (fun q : PlaneForest × PlaneForest =>
      Real.exp m * (domWeight w q * (1 + ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m)))) := by
    have hbase : Summable (fun q : PlaneForest × PlaneForest =>
        domWeight w q * (1 + ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m))) := by
      have hrew : (fun q : PlaneForest × PlaneForest =>
          domWeight w q * (1 + ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m))) =
          fun q => (1 - m) * domWeight w q + (α - δ) * (domWeight w q * ((q.1.size + q.2.size : ℕ) : ℝ)) -
            domWeight w q * G q := by funext q; ring
      rw [hrew]
      exact (((domWeight_tsum hw0 hw_lt).1.mul_left (1 - m)).add
        ((domWeight_mul_size_tsum hw0 hw_lt).1.mul_left (α - δ))).sub hsum_G
    exact hbase.mul_left (Real.exp m)
  have hlin_val : (∑' q : PlaneForest × PlaneForest,
      Real.exp m * (domWeight w q * (1 + ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m)))) =
      Real.exp m * S1_re w := by
    rw [tsum_mul_left]; congr 1
    have hrew : (fun q : PlaneForest × PlaneForest =>
        domWeight w q * (1 + ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m))) =
        fun q => (1 - m) * domWeight w q + (α - δ) * (domWeight w q * ((q.1.size + q.2.size : ℕ) : ℝ)) -
          domWeight w q * G q := by funext q; ring
    rw [hrew, ((((domWeight_tsum hw0 hw_lt).1.mul_left (1 - m)).add
        ((domWeight_mul_size_tsum hw0 hw_lt).1.mul_left (α - δ))).tsum_sub hsum_G),
        ((domWeight_tsum hw0 hw_lt).1.mul_left (1 - m)).tsum_add
        ((domWeight_mul_size_tsum hw0 hw_lt).1.mul_left (α - δ)),
        tsum_mul_left, tsum_mul_left, (domWeight_tsum hw0 hw_lt).2, (domWeight_mul_size_tsum hw0 hw_lt).2]
    dsimp only [m]; field_simp [ne_of_gt hS1_pos]; ring
  have hjensen : Real.exp m * S1_re w ≤ Z_re / δ := by
    rw [← hlin_val]
    refine le_trans (hsum_lin.tsum_le_tsum (fun q => ?_) hLHS_sum.1) hLHS_sum.2
    have hexp_pt := Real.add_one_le_exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m)
    have hmul := mul_le_mul_of_nonneg_left hexp_pt (le_of_lt (Real.exp_pos m))
    have hcomb : Real.exp m * Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q - m) =
        Real.exp ((α - δ) * ((q.1.size + q.2.size : ℕ) : ℝ) - G q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcomb] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (domWeight_nonneg hw0 q)
    linarith only [hmul2]
  have hS1_gt : (1 / 2 : ℝ) < S1_re w := by
    rw [S1_re_eq hw0 hw_lt]
    have h1 : (1 : ℝ) < (1 + w) ^ 3 := one_lt_pow₀ (by linarith only [hw0]) (by norm_num)
    have h2 : (1 / 2 : ℝ) < 2 * w := by linarith only [hw_gt_quarter]
    nlinarith only [h1, h2]
  have hratio_gt : B_tar < m := by
    have hrat : S2_re w / S1_re w = (1 + 4 * w) / (1 - 2 * w) := by
      rw [S1_re_eq hw0 hw_lt, S2_re_eq hw0 hw_lt]
      have h1 : 2 * w * (1 + w) ^ 3 ≠ 0 := by positivity
      have h2 : 1 - 2 * w ≠ 0 := by linarith
      field_simp [h1, h2]
    have h14 : (1 : ℝ) < 1 + 4 * w := by linarith
    have h1m2_pos : 0 < 1 - 2 * w := by linarith
    have hdiv_gt : 1 / (1 - 2 * w) < (1 + 4 * w) / (1 - 2 * w) := div_lt_div_of_pos_right h14 h1m2_pos
    have hstep1 : B_tar < δ / (1 - 2 * w) := by
      rw [lt_div_iff₀ h1m2_pos]
      have h1 := (lt_div_iff₀ hB_pos).mp h1m2w_lt
      linarith only [h1]
    have hstep2 : δ / (1 - 2 * w) < (S2_re w / S1_re w) * δ := by
      rw [hrat]
      have h1 := mul_lt_mul_of_pos_right hdiv_gt hδ_pos
      have h2 : 1 / (1 - 2 * w) * δ = δ / (1 - 2 * w) := by ring
      linarith only [h1, h2]
    linarith only [hstep1, hstep2, hm_ge]
  have hexp_gt : B_tar < Real.exp m := by
    have := Real.add_one_le_exp m; linarith
  have hprod_gt : Z_re / δ < Real.exp m * S1_re w := by
    dsimp only [B_tar] at hexp_gt
    nlinarith only [hexp_gt, hS1_gt, hB_pos]
  linarith only [hjensen, hprod_gt]

end Av1324C30aLB

module

public import NLW.Angular.InwardTiltFourier
public import NLW.Angular.InwardSignMean
public import NLW.Angular.InwardGraphJetBudget
public import NLW.Angular.LayerGraphRealization
public import NLW.Angular.ProfileSeminorm

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import NLW.Angular.TiltStability
import NLW.Angular.InwardVaryTrace
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving tilt of the inward layer graph

The graph parameter is included among the variables of each Fréchet jet.
The radial Taylor estimates use the inward coordinate `x = (κ - 1) / ε`.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common pointwise majorant for the mixed jets through order `n`. -/
@[expose] def LayerMovingJetLE (n : ℕ) (p : E) (f : E → ℝ) (C : ℝ) : Prop :=
  ∀ j ≤ n, ‖iteratedFDeriv ℝ j f p‖ ≤ C

private theorem LayerMovingJetLE.mono_bound {n : ℕ} {p : E} {f : E → ℝ}
    {C D : ℝ} (h : LayerMovingJetLE n p f C) (hle : C ≤ D) :
    LayerMovingJetLE n p f D :=
  fun j hj ↦ (h j hj).trans hle

private theorem LayerMovingJetLE.nonneg {n : ℕ} {p : E} {f : E → ℝ}
    {C : ℝ} (h : LayerMovingJetLE n p f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

private theorem LayerMovingJetLE.add {n : ℕ} {p : E} {f g : E → ℝ}
    {C D : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LayerMovingJetLE n p f C) (h' : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun q ↦ f q + g q) (C + D) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h j hj) (h' j hj))

private theorem LayerMovingJetLE.sub {n : ℕ} {p : E} {f g : E → ℝ}
    {C D : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LayerMovingJetLE n p f C) (h' : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun q ↦ f q - g q) (C + D) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (f - g) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (h j hj) (h' j hj))

private theorem LayerMovingJetLE.scale {n : ℕ} {p : E} {f : E → ℝ} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (h : LayerMovingJetLE n p f C) (c : ℝ) :
    LayerMovingJetLE n p (fun q ↦ c * f q) (|c| * C) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (c • f) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hf.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)).contDiffAt),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

private theorem LayerMovingJetLE.mul {n : ℕ} {p : E} {f g : E → ℝ} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LayerMovingJetLE n p f C) (h' : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun q ↦ f q * g q) (2 ^ n * (C * D)) := by
  intro j hj
  have hchoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hf hg p (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hj))
          (h' _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) h.nonneg) (by positivity)
    _ = 2 ^ j * (C * D) := by rw [← Finset.sum_mul, hchoose]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg h.nonneg h'.nonneg)

private theorem layerMovingJetLE_direction {n : ℕ} {p : E} {f : E → ℝ} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (h : LayerMovingJetLE (n + 1) p f C) (v : E) :
    LayerMovingJetLE n p (inwardTraceDirectional v f) (C * ‖v‖) := by
  intro j hj
  have hD := ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_univ (𝕜 := ℝ) (E := E))).mp
    hf.contDiffOn).2
  have hv : ‖iteratedFDeriv ℝ j (inwardTraceDirectional v f) p‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) f p‖ * ‖v‖ := by
    unfold inwardTraceDirectional
    simp only [← iteratedFDerivWithin_univ, ← fderivWithin_univ]
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (mem_univ p)]
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro w
    rw [iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_univ hD (by simp) (mem_univ p)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)
  exact hv.trans (mul_le_mul_of_nonneg_right (h _ (Nat.succ_le_succ hj)) (norm_nonneg _))

private theorem layerMoving_direction_sub {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    inwardTraceDirectional v (fun q ↦ f q - g q) =
      fun q ↦ inwardTraceDirectional v f q - inwardTraceDirectional v g q := by
  funext q
  unfold inwardTraceDirectional
  rw [fderiv_fun_sub ((hf.differentiable (by simp)) q)
    ((hg.differentiable (by simp)) q)]
  rfl

private theorem layerMoving_direction_scale {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (v : E) :
    inwardTraceDirectional v (fun q ↦ c * f q) =
      fun q ↦ c * inwardTraceDirectional v f q := by
  funext q
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (((hf.differentiable (by simp) q).hasFDerivAt.const_smul c).fderiv)

/-- The quadratic contribution of the graph slope in the round tilt. -/
@[expose] noncomputable def layerMovingSlope (J : ℝ) (v₁ v₂ vᵣ : E)
    (A : E → ℝ) (p : E) : ℝ :=
  ((inwardTraceDirectional v₁ A p) ^ 2 + (inwardTraceDirectional v₂ A p) ^ 2 -
    (J ^ 2)⁻¹ * (inwardTraceDirectional vᵣ A p) ^ 2) / 4

private theorem contDiff_layerMovingSlope (J : ℝ) (v₁ v₂ vᵣ : E) {A : E → ℝ}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (layerMovingSlope J v₁ v₂ vᵣ A) := by
  have h (v : E) := (contDiff_inwardTraceDirectional hA v).pow 2
  exact (((h v₁).add (h v₂)).sub (contDiff_const.mul (h vᵣ))).div_const _

private theorem layerMovingJetLE_slope_sub {n : ℕ} {p : E} {A B : E → ℝ}
    {K D : ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAK : LayerMovingJetLE (n + 1) p A K) (hBK : LayerMovingJetLE (n + 1) p B K)
    (J : ℝ) (v₁ v₂ vᵣ : E)
    (hD₁ : LayerMovingJetLE n p (inwardTraceDirectional v₁ (fun q ↦ B q - A q)) (D * ‖v₁‖))
    (hD₂ : LayerMovingJetLE n p (inwardTraceDirectional v₂ (fun q ↦ B q - A q)) (D * ‖v₂‖))
    (hDᵣ : LayerMovingJetLE n p (inwardTraceDirectional vᵣ (fun q ↦ B q - A q)) (D * ‖vᵣ‖)) :
    LayerMovingJetLE n p (fun q ↦ layerMovingSlope J v₁ v₂ vᵣ B q -
      layerMovingSlope J v₁ v₂ vᵣ A q)
      (4⁻¹ * (2 ^ n * (D * (K + K))) *
        (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2)) := by
  have hsq (v : E)
      (hdiff : LayerMovingJetLE n p (inwardTraceDirectional v (fun q ↦ B q - A q)) (D * ‖v‖)) :
      LayerMovingJetLE n p (fun q ↦ (inwardTraceDirectional v B q) ^ 2 -
        (inwardTraceDirectional v A q) ^ 2)
        (2 ^ n * (D * (K + K)) * ‖v‖ ^ 2) := by
    rw [layerMoving_direction_sub hB hA] at hdiff
    have h₁ := contDiff_inwardTraceDirectional hB v
    have h₂ := contDiff_inwardTraceDirectional hA v
    convert hdiff.mul (h₁.sub h₂) (h₁.add h₂)
      ((layerMovingJetLE_direction hB hBK v).add h₁ h₂ (layerMovingJetLE_direction hA hAK v))
      using 1
    · ext q
      ring
    · ring
  have hs (v : E) := ((contDiff_inwardTraceDirectional hB v).pow 2).sub
    ((contDiff_inwardTraceDirectional hA v).pow 2)
  have h := ((hsq v₁ hD₁).add (hs v₁) (hs v₂) (hsq v₂ hD₂)).sub ((hs v₁).add (hs v₂))
    (contDiff_const.mul (hs vᵣ)) ((hsq vᵣ hDᵣ).scale (hs vᵣ) (J ^ 2)⁻¹)
  have h' := h.scale (((hs v₁).add (hs v₂)).sub (contDiff_const.mul (hs vᵣ))) (4⁻¹)
  convert h' using 1
  · ext q
    unfold layerMovingSlope
    ring
  · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹), abs_of_nonneg (by positivity : 0 ≤ (J ^ 2)⁻¹)]
    ring

/-- The negative normalized tilt for a height `1 + ε² A`. The scaled
reciprocal profile is `F(x,p) = (1 - 1/R(1 + ε*x,p))/ε`. -/
@[expose] noncomputable def layerMovingNegativeTilt (ε J : ℝ) (v₀ v₁ v₂ vᵣ : E)
    (F : ℝ × E → ℝ) (A : E → ℝ) (p : E) : ℝ :=
  inwardTraceDirectional v₀ A p / ε - A p - F (ε * A p, p) / ε -
    layerMovingSlope J v₁ v₂ vᵣ A p

/-- The scaled expression is exactly the negative of the round tilt divided by
epsilon squared, evaluated at the actual graph trace. -/
theorem layerMovingNegativeTilt_eq_roundTilt {ε : ℝ} (hε : ε ≠ 0) (J : ℝ)
    (v₀ v₁ v₂ vᵣ : E) (R : ℝ × E → ℝ) {A : E → ℝ} (hA : ContDiff ℝ ∞ A) (p : E) :
    layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ
      (fun z ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε) A p =
    -inwardRoundTilt J ε (R (1 + ε ^ 2 * A p, p)) (fun q ↦ 1 + ε ^ 2 * A q)
      p v₀ v₁ v₂ vᵣ / ε ^ 2 := by
  have h (v : E) :
      fderiv ℝ (fun q ↦ 1 + ε ^ 2 * A q) p v = ε ^ 2 * fderiv ℝ A p v := by
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (((hA.differentiable (by simp) p).hasFDerivAt.const_smul (ε ^ 2)).const_add 1).fderiv
  unfold layerMovingNegativeTilt layerMovingSlope inwardRoundTilt inwardTraceDirectional
  dsimp only
  rw [h v₀, h v₁, h v₂, h vᵣ, show ε * (ε * A p) = ε ^ 2 * A p by ring]
  field_simp [hε]
  ring

private theorem layerMoving_scale_taylor {ε K D M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) {A B : E → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {p : E} {n : ℕ}
    (hAK : LayerMovingJetLE n p A K) (hBK : LayerMovingJetLE n p B K)
    (hD : LayerMovingJetLE n p (fun q ↦ B q - A q) D) (hM : 0 ≤ M)
    (hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j
        (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F))
        (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (fun q ↦ (F (ε * B q, q) - F (ε * A q, q)) / ε -
      (B q - A q) * inwardTraceDirectional (1, 0) F (0, q))
      (ε * (2 ^ n * (D * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))))) := by
  let a : E → ℝ := fun q ↦ ε * A q
  let b : E → ℝ := fun q ↦ ε * B q
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul hA
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul hB
  have hKa : LayerMovingJetLE n p a (ε * K) := by
    simpa only [a, abs_of_pos hε] using hAK.scale hA ε
  have hKb : LayerMovingJetLE n p b (ε * K) := by
    simpa only [b, abs_of_pos hε] using hBK.scale hB ε
  have hd : LayerMovingJetLE n p (fun q ↦ b q - a q) (ε * D) := by
    simpa only [a, b, mul_sub, abs_of_pos hε] using hD.scale (hB.sub hA) ε
  have hjet : LayerMovingJetLE n p (fun q ↦ F (b q, q) - F (a q, q) -
      (b q - a q) * inwardTraceDirectional (1, 0) F (0, q))
      (2 ^ n * (ε * D * (2 ^ n * (ε * K * (n.factorial * M * max 1 K ^ n))))) := by
    intro j hj
    have h := norm_iteratedFDerivWithin_moving_trace_sub_slope_le convex_univ uniqueDiffOn_univ
      isOpen_univ convex_univ hF.contDiffOn ha.contDiffOn hb.contDiffOn
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) j (mem_univ p)
      (mul_nonneg hε.le hAK.nonneg) (mul_nonneg hε.le hD.nonneg) hM
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hKa k (hk.trans hj))
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hKb k (hk.trans hj))
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hd k (hk.trans hj))
      (fun t ht u hu k hk ↦ hF₂ t ht u hu k (hk.trans hj))
    rw [iteratedFDerivWithin_univ] at h
    refine h.trans ?_
    have hf : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    have hk : max 1 (ε * K) ≤ max 1 K :=
      max_le_max_left 1 (mul_le_of_le_one_left hAK.nonneg hε₁)
    have htwo : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
    have hp : max 1 (ε * K) ^ j ≤ max 1 K ^ n :=
      (pow_le_pow_left₀ (by positivity) hk _).trans (pow_le_pow_right₀ (le_max_left _ _) hj)
    have hD₀ := hD.nonneg
    have hK₀ := hAK.nonneg
    gcongr
  have hJ := (contDiff_inwardTraceDirectional hF (1, 0)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id : ContDiff ℝ ∞ (id : E → E)))
  have hs : ContDiff ℝ ∞ (fun q ↦ F (b q, q) - F (a q, q) -
      (b q - a q) * inwardTraceDirectional (1, 0) F (0, q)) :=
    ((hF.comp (hb.prodMk contDiff_id)).sub (hF.comp (ha.prodMk contDiff_id))).sub
      ((hb.sub ha).mul hJ)
  convert hjet.scale hs ε⁻¹ using 1
  · ext q
    dsimp only [a, b]
    field_simp [hε.ne']
  · rw [abs_of_pos (inv_pos.mpr hε)]
    field_simp [hε.ne']

/-- Mixed jets of the tilt difference from the cubic-corrected endpoint. Here `B = A - r + ε V` is
the moving height in units of `ε²`, with `A` the endpoint height. The radial slope of the reciprocal
profile is `-1 + Z + ε L`. The outgoing transport gives `∂_Ω (B - A) / ε = -r Z + ε W`. Only these
endpoint and outgoing trace quantities are used. The two terms in `r Z` cancel before estimating
derivatives. -/
theorem layerMovingNegativeTilt_sub_endpoint_jets
    {ε K D M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (J : ℝ) (v₀ v₁ v₂ vᵣ : E)
    {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) {A B r V Z L W : E → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hV : ContDiff ℝ ∞ V) (hZ : ContDiff ℝ ∞ Z)
    (hL : ContDiff ℝ ∞ L) (hW : ContDiff ℝ ∞ W)
    (hmove : ∀ q, B q - A q = -r q + ε * V q)
    (hin : ∀ q, inwardTraceDirectional (1, 0) F (0, q) = -1 + Z q + ε * L q)
    (hout : ∀ q, inwardTraceDirectional v₀ (fun z ↦ B z - A z) q / ε =
      -r q * Z q + ε * W q)
    {p : E} {n : ℕ} {KV KZ KL KW : ℝ}
    (hAK : LayerMovingJetLE (n + 1) p A K) (hBK : LayerMovingJetLE (n + 1) p B K)
    (hD : LayerMovingJetLE (n + 1) p (fun q ↦ B q - A q) D)
    (hVj : LayerMovingJetLE n p V KV) (hZj : LayerMovingJetLE n p Z KZ)
    (hLj : LayerMovingJetLE n p L KL) (hWj : LayerMovingJetLE n p W KW)
    (hM : 0 ≤ M)
    (hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j
        (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F))
        (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)‖ ≤ M)
    (hV₁ : ∀ k ≤ n, ‖iteratedFDeriv ℝ k
      (inwardTraceDirectional v₁ (fun q ↦ B q - A q)) p‖ ≤ ε * D * ‖v₁‖)
    (hV₂ : ∀ k ≤ n, ‖iteratedFDeriv ℝ k
      (inwardTraceDirectional v₂ (fun q ↦ B q - A q)) p‖ ≤ ε * D * ‖v₂‖)
    (hVᵣ : ∀ k ≤ n, ‖iteratedFDeriv ℝ k
      (inwardTraceDirectional vᵣ (fun q ↦ B q - A q)) p‖ ≤ ε * D * ‖vᵣ‖) :
    LayerMovingJetLE n p (fun q ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B q -
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q)
      (ε * (KW + 2 ^ n * (KV * KZ) + 2 ^ n * (D * KL) +
        2 ^ n * (D * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))) +
        4⁻¹ * (2 ^ n * (D * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  let T (q : E) := (F (ε * B q, q) - F (ε * A q, q)) / ε -
    (B q - A q) * inwardTraceDirectional (1, 0) F (0, q)
  let S (q : E) := layerMovingSlope J v₁ v₂ vᵣ B q - layerMovingSlope J v₁ v₂ vᵣ A q
  have hTj := layerMoving_scale_taylor hε hε₁ hF hA hB
    (fun k hk ↦ hAK k (hk.trans (Nat.le_succ _)))
    (fun k hk ↦ hBK k (hk.trans (Nat.le_succ _)))
    (fun k hk ↦ hD k (hk.trans (Nat.le_succ _))) hM hF₂
  have hT : ContDiff ℝ ∞ T :=
    (((hF.comp ((contDiff_const.mul hB).prodMk contDiff_id)).sub
      (hF.comp ((contDiff_const.mul hA).prodMk contDiff_id))).div_const _).sub
        ((hB.sub hA).mul ((contDiff_inwardTraceDirectional hF (1, 0)).comp
          (contDiff_const.prodMk contDiff_id)))
  have hS : ContDiff ℝ ∞ S :=
    (contDiff_layerMovingSlope J v₁ v₂ vᵣ hB).sub (contDiff_layerMovingSlope J v₁ v₂ vᵣ hA)
  have hd : LayerMovingJetLE n p (fun q ↦ B q - A q) D :=
    fun k hk ↦ hD k (hk.trans (Nat.le_succ _))
  let P₁ (q : E) := W q - V q * Z q
  let P₂ (q : E) := P₁ q - (B q - A q) * L q
  have hP₁ : ContDiff ℝ ∞ P₁ := hW.sub (hV.mul hZ)
  have hP₂ : ContDiff ℝ ∞ P₂ := hP₁.sub ((hB.sub hA).mul hL)
  have hP₁j := hWj.sub hW (hV.mul hZ) (hVj.mul hV hZ hZj)
  have hP₂j := hP₁j.sub hP₁ ((hB.sub hA).mul hL) (hd.mul (hB.sub hA) hL hLj)
  have hPj := hP₂j.scale hP₂ ε
  have heq (q : E) : layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B q -
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q = ε * P₂ q - T q - S q := by
    have ht := hout q
    rw [layerMoving_direction_sub hB hA] at ht
    unfold layerMovingNegativeTilt
    dsimp only [P₂, P₁, T, S]
    rw [hin]
    linear_combination ht - (Z q) * hmove q
  have hSjet : LayerMovingJetLE n p S
      (4⁻¹ * (2 ^ n * (ε * D * (K + K))) *
        (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2)) := by
    exact layerMovingJetLE_slope_sub hA hB hAK hBK J v₁ v₂ vᵣ hV₁ hV₂ hVᵣ
  simp_rw [heq]
  have h := (hPj.sub (contDiff_const.mul hP₂) hT hTj).sub
    ((contDiff_const.mul hP₂).sub hT) hS hSjet
  convert h using 1
  rw [abs_of_pos hε]
  ring

/-- The actual first defect of the cubic-corrected moving graph. -/
@[expose] noncomputable def layerMovingDefect (ε : ℝ) (N Γ : E → ℝ) (p : E) : ℝ :=
  (N p - Γ p) / ε

/-- Endpoint agreement and the moving-graph cancellation control the actual
defect in every jet through order `n`. The endpoint defect has order ε and
the displacement estimate retains the pointwise radial weight. -/
theorem layerMovingDefect_jet_le {n : ℕ} {p : E} {ε C D : ℝ} (hε : 0 < ε)
    {N N₀ Γ : E → ℝ} (hN : ContDiff ℝ ∞ N) (hN₀ : ContDiff ℝ ∞ N₀)
    (hΓ : ContDiff ℝ ∞ Γ)
    (he : LayerMovingJetLE n p (fun q ↦ N₀ q - Γ q) (ε * C))
    (hm : LayerMovingJetLE n p (fun q ↦ N q - N₀ q) (ε * D)) :
    LayerMovingJetLE n p (layerMovingDefect ε N Γ) (C + D) := by
  have ht := (hm.add (hN.sub hN₀) (hN₀.sub hΓ) he).scale
    ((hN.sub hN₀).add (hN₀.sub hΓ)) ε⁻¹
  convert ht using 1
  · ext q
    unfold layerMovingDefect
    rw [div_eq_inv_mul]
    congr 1
    ring
  · rw [abs_of_pos (inv_pos.mpr hε)]
    field_simp [hε.ne']
    ring

/-- A fourth-order height correction gives the indicated first-order change
of negative normalized tilt. The error uses ambient first radial jets of
the scaled reciprocal, and one extra tangential jet of the two heights
and the correction. -/
theorem layerMovingNegativeTilt_corrected_jets
    {ε K M C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (J : ℝ) (v₀ v₁ v₂ vᵣ : E)
    {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) {B g χ e m Γ : E → ℝ}
    (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g)
    (htransport : ∀ q, inwardTraceDirectional v₀ g q = χ q * (e q - m q))
    (he : e = layerMovingDefect ε (layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B) Γ)
    {n : ℕ} {p : E}
    (hBjet : LayerMovingJetLE (n + 1) p B K)
    (hcorjet : LayerMovingJetLE (n + 1) p (fun q ↦ B q - ε ^ 2 * g q) K)
    (hgjet : LayerMovingJetLE (n + 1) p g C) (hM : 0 ≤ M)
    (hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) F)
        ((1 - t) * (ε * B p) + t * (ε * (B p - ε ^ 2 * g p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (fun q ↦
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F (fun z ↦ B z - ε ^ 2 * g z) q -
        (Γ q + ε * ((1 - χ q) * e q + χ q * m q)))
      (ε ^ 2 * (C + 2 ^ n * (C * (n.factorial * M * max 1 K ^ n)) +
        4⁻¹ * (2 ^ n * (C * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  let A (q : E) := B q - ε ^ 2 * g q
  let a (q : E) := ε * B q
  let b (q : E) := ε * A q
  have hA : ContDiff ℝ ∞ A := hB.sub (contDiff_const.mul hg)
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul hB
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul hA
  have hAg : (fun q ↦ A q - B q) = fun q ↦ -(ε ^ 2) * g q := by
    ext q
    dsimp only [A]
    ring
  have hbag : (fun q ↦ b q - a q) = fun q ↦ -(ε ^ 3) * g q := by
    ext q
    dsimp only [a, b, A]
    ring
  have hDj (v : E) : LayerMovingJetLE n p (inwardTraceDirectional v (fun q ↦ A q - B q))
      (ε ^ 2 * C * ‖v‖) := by
    apply layerMovingJetLE_direction (hA.sub hB)
    rw [hAg]
    have hh := hgjet.scale hg (-(ε ^ 2))
    rwa [show |-(ε ^ 2)| = ε ^ 2 from (abs_neg _).trans (abs_of_nonneg (sq_nonneg ε))] at hh
  have hSj := layerMovingJetLE_slope_sub hB hA hBjet hcorjet J v₁ v₂ vᵣ (hDj v₁) (hDj v₂) (hDj vᵣ)
  have hS := (contDiff_layerMovingSlope J v₁ v₂ vᵣ hA).sub (contDiff_layerMovingSlope J v₁ v₂ vᵣ hB)
  let T (q : E) := F (b q, q) - F (a q, q)
  have hT : ContDiff ℝ ∞ T := (hF.comp (hb.prodMk contDiff_id)).sub (hF.comp (ha.prodMk contDiff_id))
  have haj : LayerMovingJetLE (n + 1) p a K := by
    simpa only [a, abs_of_pos hε] using
      (hBjet.scale hB ε).mono_bound (mul_le_of_le_one_left hBjet.nonneg (by rwa [abs_of_pos hε]))
  have hbj : LayerMovingJetLE (n + 1) p b K := by
    simpa only [b, abs_of_pos hε] using
      (hcorjet.scale hA ε).mono_bound (mul_le_of_le_one_left hcorjet.nonneg (by rwa [abs_of_pos hε]))
  have hbjsub : LayerMovingJetLE (n + 1) p (fun q ↦ b q - a q) (ε ^ 3 * C) := by
    rw [hbag]
    have hh := hgjet.scale hg (-(ε ^ 3))
    rwa [show |-(ε ^ 3)| = ε ^ 3 from
      (abs_neg _).trans (abs_of_nonneg (pow_nonneg hε.le 3))] at hh
  have hTj : LayerMovingJetLE n p T (2 ^ n * (ε ^ 3 * C * (n.factorial * M * max 1 K ^ n))) := by
    intro j hj
    have lift (k : ℕ) (hk : k ≤ j) : k ≤ n + 1 := hk.trans (hj.trans (Nat.le_succ _))
    have h := norm_iteratedFDerivWithin_moving_trace_sub_le convex_univ uniqueDiffOn_univ
      isOpen_univ hF.contDiffOn ha.contDiffOn hb.contDiffOn (fun _ _ _ _ ↦ mem_univ _)
      j (mem_univ p) (mul_nonneg (pow_nonneg hε.le _) hgjet.nonneg) hM
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using haj k (lift k hk))
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hbj k (lift k hk))
      (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hbjsub k (lift k hk))
      (fun t ht k hk ↦ hF₁ t ht k (hk.trans hj))
    rw [iteratedFDerivWithin_univ] at h
    refine h.trans ?_
    have hf : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    have hp : max 1 K ^ j ≤ max 1 K ^ n := pow_le_pow_right₀ (le_max_left _ _) hj
    have htwo : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
    have hC := hgjet.nonneg
    gcongr
  have hEq (q : E) : layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q -
      (Γ q + ε * ((1 - χ q) * e q + χ q * m q)) =
      ε ^ 2 * g q - ε⁻¹ * T q - (layerMovingSlope J v₁ v₂ vᵣ A q - layerMovingSlope J v₁ v₂ vᵣ B q) := by
    have hd := congrFun (layerMoving_direction_sub hA hB v₀) q
    rw [hAg, layerMoving_direction_scale hg] at hd
    dsimp only at hd
    rw [htransport] at hd
    have hh := congrFun he q
    unfold layerMovingDefect at hh
    unfold layerMovingNegativeTilt at hh ⊢
    dsimp only [T, a, b, A] at ⊢
    field_simp [hε.ne'] at hh ⊢
    linear_combination -hd - hh
  change LayerMovingJetLE n p (fun q ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q - _) _
  simp_rw [hEq]
  have hgj : LayerMovingJetLE n p g C := fun j hj ↦ hgjet j (hj.trans (Nat.le_succ _))
  have hh := (hgj.scale hg (ε ^ 2)).sub (contDiff_const.mul hg)
      (contDiff_const.mul hT) (hTj.scale hT ε⁻¹)
  convert hh.sub ((contDiff_const.mul hg).sub (contDiff_const.mul hT)) hS hSj using 1
  rw [abs_of_nonneg (pow_nonneg hε.le _), abs_of_pos (inv_pos.mpr hε)]
  field_simp [hε.ne']

/-- The inward coordinate conversion cancels the factor from the reciprocal
normalization. In particular the leading radial slope is the leading slope
of the actual velocity trace when that trace is close to one. -/
theorem layerMoving_scaled_reciprocal_slope {ε : ℝ} (hε : ε ≠ 0)
    {R : ℝ × E → ℝ} {x : ℝ} {p : E}
    (hR : DifferentiableAt ℝ R (1 + ε * x, p)) (hU : R (1 + ε * x, p) ≠ 0) :
    inwardTraceDirectional (1, 0) (fun z ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε) (x, p) =
      inwardTraceDirectional (1, 0) R (1 + ε * x, p) / R (1 + ε * x, p) ^ 2 := by
  let V : ℝ × E := (1, 0)
  let U : ℝ × E := (ε, 0)
  have hline (z v : ℝ × E) : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa only [one_smul, zero_add] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have h₁ := hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline (1 + ε * x, p) U) (by simp)
  have h₂ := ((h₁.inv (by simpa [Function.comp_def] using hU)).const_sub 1).div_const ε
  let S (z : ℝ × E) := (1 - 1 / R (1 + ε * z.1, z.2)) / ε
  have hS : DifferentiableAt ℝ S (x, p) := by
    have hP : DifferentiableAt ℝ (fun z : ℝ × E ↦ (1 + ε * z.1, z.2)) (x, p) := by fun_prop
    have hRR : DifferentiableAt ℝ (R ∘ fun z : ℝ × E ↦ (1 + ε * z.1, z.2)) (x, p) :=
      DifferentiableAt.comp (x, p) hR hP
    have hi := hRR.inv hU
    have hh := (differentiableAt_const (c := (1 : ℝ))).sub hi
    simp only [S, div_eq_inv_mul, mul_one]
    change DifferentiableAt ℝ ((fun _ : ℝ × E ↦ ε⁻¹) *
      ((fun _ ↦ 1) - (R ∘ fun z : ℝ × E ↦ (1 + ε * z.1, z.2))⁻¹)) (x, p)
    exact (differentiableAt_const (c := ε⁻¹)).mul hh
  have h₃ := hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline (x, p) V) (by simp)
  have hcomp : S ∘ (fun t : ℝ ↦ (x, p) + t • V) =
      fun t ↦ (1 - ((R ∘ (fun t : ℝ ↦ (1 + ε * x, p) + t • U)) t)⁻¹) / ε := by
    funext t
    have hh : 1 + ε * (x + t) = (1 + ε * x) + t * ε := by ring
    simp only [S, V, U, Function.comp_def, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_one, smul_zero, add_zero, one_div, hh]
  rw [hcomp] at h₃
  have hval := h₃.unique h₂
  unfold inwardTraceDirectional
  change fderiv ℝ S (x, p) V = _
  rw [hval]
  have huv : U = ε • V := by simp [U, V]
  rw [huv, map_smul, smul_eq_mul]
  simp only [Function.comp_def, zero_smul, add_zero]
  field_simp [hε, hU]
  ring

/-- The temporal primitive of the actual moving defect. The slow parameters
are ordered as the scaled radius followed by the two chart variables. -/
@[expose] noncomputable def layerMovingDefectPrimitive (P d : ℕ)
    (e : ProfilePoint × (ℝ × ℝ) → ℝ) (z : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  inwardTemporalCorrector P d
    (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ (e (y, θ) : ℂ))) z.1 z.2

/-- Temporal differentiation of the Fourier primitive recovers the centered
defect at the same scaled radius and slow location. -/
theorem layerMovingDefectPrimitive_spec {P : ℕ} (hP : 0 < P) (d : ℕ)
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (hp₁ : ∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi))
    (z : ProfilePoint) :
    angularMean (fun θ ↦ layerMovingDefectPrimitive P d e (z, θ)) = 0 ∧
    ∀ θ, HasDerivAt (fun t : ℝ ↦ layerMovingDefectPrimitive P d e
      (z, θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))))
      (e (z, θ) - angularMean (fun α ↦ e (z, α))) 0 := by
  exact inward_temporal_corrector_of_torusTilt (f := fun y θ ↦ e (y, θ))
    (Complex.ofRealCLM.contDiff.comp (he.comp (contDiff_const.prodMk contDiff_id)))
    (hp₁ z) (hp₂ z) hP d

/-- The cutoff depends on radius alone. Its temporal derivative vanishes, so
the signed fourth-order correction subtracts exactly the centered defect
times the cutoff in the leading expansion. -/
theorem layerMovingDefectPrimitive_cutoff_direction {P : ℕ} (hP : 0 < P) (d : ℕ)
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (hp₁ : ∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi))
    (χ : ℝ → ℝ) {q : ProfilePoint × (ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (fun p ↦ χ p.1.1 * layerMovingDefectPrimitive P d e p) q) :
    inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
      (fun p ↦ χ p.1.1 * layerMovingDefectPrimitive P d e p) q =
      χ q.1.1 * (e q - angularMean (fun θ ↦ e (q.1, θ))) := by
  let v : (ℝ × ℝ) := (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • (0, v)) (0, v) 0 := by
    simpa only [one_smul, zero_add] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (0, v)).const_add q
  have h₁ := (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv
  have h₂ := (((layerMovingDefectPrimitive_spec hP d he hp₁ hp₂ q.1).2 q.2).const_mul
    (χ q.1.1)).deriv
  unfold inwardTraceDirectional
  rw [← h₁, ← h₂]
  congr 1
  funext t
  rcases q with ⟨z, θ⟩
  simp only [Function.comp_def, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, v]

/-- Angular centering of the corrected expansion preserves the small
remainder. Only the part multiplied by `1 - χ` contributes to the
first-order nonconstant term. -/
theorem layerMoving_corrected_centered_le {N e : (ℝ × ℝ) → ℝ} {ε Γ χ C D : ℝ}
    (hε : 0 ≤ ε) (hN : Continuous N) (he : Continuous e)
    (hdefect : ∀ θ, |e θ| ≤ C)
    (herror : ∀ θ, |N θ - (Γ + ε * ((1 - χ) * e θ + χ * angularMean e))| ≤ ε ^ 2 * D)
    (θ : ℝ × ℝ) :
    |N θ - angularMean N| ≤ 2 * ε * |1 - χ| * C + 2 * ε ^ 2 * D := by
  let T (α : ℝ × ℝ) := N α - (Γ + ε * ((1 - χ) * e α + χ * angularMean e))
  have hT : Continuous T := hN.sub (continuous_const.add
    ((continuous_const.mul he).add continuous_const |>.const_mul ε))
  have meanBound {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {M : ℝ} (hb : ∀ α, |f α| ≤ M) :
      |angularMean f| ≤ M :=
    (abs_angularMean_le hf).trans ((angularMean_mono hf.abs continuous_const hb).trans_eq
      (angularMean_const M))
  have hG : Continuous (fun α ↦ Γ + ε * ((1 - χ) * e α + χ * angularMean e)) :=
    continuous_const.add (((continuous_const.mul he).add continuous_const).const_mul ε)
  have hGm : angularMean (fun α ↦ Γ + ε * ((1 - χ) * e α + χ * angularMean e)) =
      Γ + ε * angularMean e := by
    have hC : Continuous (fun α ↦ (1 - χ) * e α + χ * angularMean e) :=
      (continuous_const.mul he).add continuous_const
    rw [angularMean_add (continuous_const (y := Γ)) (hC.const_mul ε),
      angularMean_const, angularMean_const_mul,
      angularMean_add (he.const_mul (1 - χ)) (continuous_const (y := χ * angularMean e)),
      angularMean_const_mul, angularMean_const]
    ring
  have hm : angularMean T = angularMean N - (Γ + ε * angularMean e) := by
    unfold T
    rw [angularMean_sub hN hG, hGm]
  have heq : N θ - angularMean N =
      ε * (1 - χ) * (e θ - angularMean e) + (T θ - angularMean T) := by
    rw [hm]
    unfold T
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hε]
  have hb₁ := (abs_sub _ _).trans (add_le_add (hdefect θ) (meanBound he hdefect))
  have hb₂ := (abs_sub _ _).trans (add_le_add (herror θ) (meanBound hT herror))
  exact (add_le_add (mul_le_mul_of_nonneg_left hb₁ (by positivity)) hb₂).trans_eq (by ring)

/-- The normalized outgoing displacement in the moving height. The first
argument of `Q` is the outgoing coordinate `s/ε`. -/
@[expose] noncomputable def layerMovingOutgoingChange (ε : ℝ)
    (r : E →L[ℝ] ℝ) (Q : ℝ × E → ℝ) (p : E) : ℝ :=
  (Q (ε * r p, p) - Q (0, p)) / ε

/-- Tangential differentiation of the outgoing change is the corresponding
change of the tangential derivative of the outgoing profile. -/
theorem layerMovingOutgoingChange_direction (ε : ℝ) (r : E →L[ℝ] ℝ) {v : E}
    (hv : r v = 0) {Q : ℝ × E → ℝ} (hQ : ContDiff ℝ ∞ Q) (p : E) :
    inwardTraceDirectional v (layerMovingOutgoingChange ε r Q) p =
      layerMovingOutgoingChange ε r (inwardTraceDirectional (0, v) Q) p := by
  let L : E →L[ℝ] ℝ × E := (ε • r).prod (ContinuousLinearMap.id ℝ E)
  let L₀ : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hL : HasFDerivAt (fun q ↦ (ε * r q, q)) L p :=
    (r.hasFDerivAt.const_smul ε).prodMk (hasFDerivAt_id p)
  have hL₀ : HasFDerivAt (fun q : E ↦ ((0 : ℝ), q)) L₀ p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
  have h₁ := (hQ.differentiable (by simp) (ε * r p, p)).hasFDerivAt.comp
    (f := fun q ↦ (ε * r q, q)) p hL
  have h₂ := (hQ.differentiable (by simp) (0, p)).hasFDerivAt.comp
    (f := fun q ↦ ((0 : ℝ), q)) p hL₀
  have h := ((h₁.sub h₂).const_smul ε⁻¹).fderiv
  unfold layerMovingOutgoingChange inwardTraceDirectional
  simp only [div_eq_inv_mul]
  change (fderiv ℝ (ε⁻¹ • ((Q ∘ fun q ↦ (ε * r q, q)) - Q ∘ fun q ↦ (0, q))) p) v = _
  rw [h]
  change ε⁻¹ * (fderiv ℝ Q (ε * r p, p) (ε * r v, v) -
    fderiv ℝ Q (0, p) (0, v)) = _
  rw [hv, mul_zero]

/-- The outgoing displacement divided by `ε` is its zero-section slope
times `r`, with an order-`ε) mixed remainder. Applying this to the
tangential derivative of `Q` gives the outgoing transport requirement
in the moving-tilt cancellation. -/
theorem layerMovingOutgoingChange_sub_slope_jets {ε K M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (r : E →L[ℝ] ℝ) {Q : ℝ × E → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {n : ℕ} {p : E} (hr : LayerMovingJetLE n p r K) (hM : 0 ≤ M)
    (hQ₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j
        (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) Q))
        (u * (t * (ε * r p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (fun q ↦ layerMovingOutgoingChange ε r Q q -
      r q * inwardTraceDirectional (1, 0) Q (0, q))
      (ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))))) := by
  have h0 : LayerMovingJetLE n p (fun _ : E ↦ (0 : ℝ)) K := by
    intro j hj
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hr.nonneg
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hr.nonneg
  simpa only [layerMovingOutgoingChange, mul_zero, sub_zero, zero_add] using
    layerMoving_scale_taylor hε hε₁ hQ contDiff_const r.contDiff h0 hr
      (fun j hj ↦ by simpa only [sub_zero] using hr j hj) hM
      (fun t ht u hu j hj ↦ by simpa only [mul_zero, zero_add] using hQ₂ t ht u hu j hj)

/-- The radial speed in the paper is `-ε⁻² ∂r B`. Its change under an adjustment `-ε⁴ g` of the
graph is `ε² ∂r g`, with one additional jet of the cutoff primitive. -/
theorem layerMoving_corrected_speed_jets {ε C : ℝ} (hε : ε ≠ 0) {n : ℕ} {p v : E}
    {B g : E → ℝ} (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g)
    (hgjet : LayerMovingJetLE (n + 1) p g C) :
    LayerMovingJetLE n p (fun q ↦
      -inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * g z) q / ε ^ 2 -
        (-inwardTraceDirectional v B q / ε ^ 2))
      (ε ^ 2 * (C * ‖v‖)) := by
  have hd (q : E) :
      -inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * g z) q / ε ^ 2 -
        (-inwardTraceDirectional v B q / ε ^ 2) = ε ^ 2 * inwardTraceDirectional v g q := by
    rw [layerMoving_direction_sub hB (contDiff_const.mul hg), layerMoving_direction_scale hg]
    dsimp only
    field_simp [hε]
    ring
  simp_rw [hd]
  have h := (layerMovingJetLE_direction hg hgjet v).scale (contDiff_inwardTraceDirectional hg v) (ε ^ 2)
  rwa [show |ε ^ 2| = ε ^ 2 from abs_of_nonneg (sq_nonneg ε)] at h

/-- The outgoing contribution to the central cancellation, with its zero-section
slope supplied by the outgoing radial trace. The mixed ambient budget here
uses two scaled radial derivatives of the tangentially differentiated profile. -/
theorem layerMovingOutgoingChange_direction_add_jets {ε K M L : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (r : E →L[ℝ] ℝ) {v : E} (hv : r v = 0)
    {Q : ℝ × E → ℝ} (hQ : ContDiff ℝ ∞ Q) {Z l : E → ℝ}
    (hl : ContDiff ℝ ∞ l)
    (hslope : ∀ q, inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v) Q) (0, q)
      = -Z q + ε * l q)
    {n : ℕ} {p : E} (hr : LayerMovingJetLE n p r K) (hlj : LayerMovingJetLE n p l L)
    (hM : 0 ≤ M)
    (hQ₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v) Q)))
        (u * (t * (ε * r p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (fun q ↦
      inwardTraceDirectional v (layerMovingOutgoingChange ε r Q) q + r q * Z q)
      (ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))) +
        2 ^ n * (K * L))) := by
  let Qv := inwardTraceDirectional (0, v) Q
  let T (q : E) := layerMovingOutgoingChange ε r Qv q -
    r q * inwardTraceDirectional (1, 0) Qv (0, q)
  have hQv := contDiff_inwardTraceDirectional hQ (0, v)
  have hT : ContDiff ℝ ∞ T :=
    (((hQv.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQv.comp (contDiff_const.prodMk contDiff_id))).div_const _).sub
      (r.contDiff.mul ((contDiff_inwardTraceDirectional hQv (1, 0)).comp
        (contDiff_const.prodMk contDiff_id)))
  have hTj := layerMovingOutgoingChange_sub_slope_jets hε hε₁ r hQv hr hM hQ₂
  have heq (q : E) : inwardTraceDirectional v (layerMovingOutgoingChange ε r Q) q + r q * Z q =
      T q + ε * (r q * l q) := by
    rw [layerMovingOutgoingChange_direction ε r hv hQ]
    dsimp only [T, Qv]
    rw [hslope]
    ring
  simp_rw [heq]
  convert hTj.add hT (contDiff_const.mul (r.contDiff.mul hl))
    ((hr.mul r.contDiff hl hlj).scale (r.contDiff.mul hl) ε) using 1
  rw [abs_of_pos hε]
  ring

/-- The Fourier coefficients of the actual temporal primitive obey the
weighted absolute-sum estimate, with the radius among the parameters and
the zero mode removed by temporal inversion. -/
theorem exists_layerMovingDefectPrimitive_coeff_bound {ι : Type*}
    {e : ι → ProfilePoint × (ℝ × ℝ) → ℝ} (he : ∀ i, ContDiff ℝ ∞ (e i))
    (hp₁ : ∀ i z t, Function.Periodic (fun s ↦ e i (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ i z s, Function.Periodic (fun t ↦ e i (z, (s, t))) (2 * Real.pi))
    (U : ι → Set ProfilePoint) (W : ι → ProfilePoint → ℝ)
    (hW : ∀ i z, z ∈ U i → 0 ≤ W i z)
    (hjet : ∀ n a b : ℕ, ∃ C ≥ 0, ∀ i z, z ∈ U i →
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        ∀ v : Fin n → ProfilePoint, ‖torusTiltAngularJet a b
          (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ (e i (y, α) : ℂ)) z v) θ‖ ≤
            C * W i z * ∏ k, ‖v k‖) (P n j : ℕ) :
    ∃ C ≥ 0, ∀ i z, z ∈ U i →
      let b := fun q : WaveLattice ↦ latticeWeight q ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
          (torusTiltLatticeCoeff (fun θ ↦ (e i (y, θ) : ℂ))) q) z‖
      Summable b ∧ (∑' q, b q) ≤ C * W i z := by
  let F (i : ι) (p : ProfilePoint × (ℝ × ℝ)) : ℂ := e i p
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := Complex.ofRealCLM.contDiff.comp (he i)
  exact exists_weighted_torusTiltTemporalPrimitive_sum_le (F := F) hF
    (fun i z t s ↦ congrArg Complex.ofReal (hp₁ i z t s))
    (fun i z s t ↦ congrArg Complex.ofReal (hp₂ i z s t)) U W hW hjet P n j

private theorem layerMoving_norm_integral_jet_le {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (p : E) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun q ↦ G (q, t)) p‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun q ↦ ∫ t in (0 : ℝ)..1, G (q, t)) p‖ ≤ C := by
  have h := iteratedFDerivWithin_unit_intervalIntegral (F := fun q t ↦ G (q, t))
    convex_univ uniqueDiffOn_univ hG.contDiffOn n (mem_univ p)
  simp only [iteratedFDerivWithin_univ] at h
  rw [h]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ iteratedFDeriv ℝ n (fun q ↦ G (q, t)) p)
    (a := (0 : ℝ)) (b := 1) (fun t ht ↦ hC t (by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht))
  simpa only [sub_zero, abs_one, mul_one] using hnorm

/-- Centering a moving defect costs at most a factor of two in a joint jet
estimate that is uniform across the two angles at the same slow point. -/
theorem layerMoving_centered_jet_le {f : E × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (y : E) (θ : ℝ × ℝ) {C : ℝ}
    (hC : ∀ α, LayerMovingJetLE n (y, α) f C) :
    LayerMovingJetLE n (y, θ) (fun p ↦ f p - angularMean (fun α ↦ f (p.1, α))) (C + C) := by
  let P := E × (ℝ × ℝ)
  let V : ℝ := 2 * Real.pi
  have hV : 0 < V := Real.two_pi_pos
  let H (p : (P × ℝ) × ℝ) := f (p.1.1.1, (p.1.2 * V, p.2 * V))
  have hmap : ContDiff ℝ ∞ (fun p : (P × ℝ) × ℝ ↦
      (p.1.1.1, (p.1.2 * V, p.2 * V))) := by
    exact (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (((contDiff_snd.comp contDiff_fst).mul contDiff_const).prodMk
        (contDiff_snd.mul contDiff_const))
  have hH : ContDiff ℝ ∞ H := hf.comp hmap
  let G (p : P × ℝ) := ∫ t in (0 : ℝ)..1, H (p, t)
  have hG : ContDiff ℝ ∞ G := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun q t ↦ H (q, t))
      convex_univ uniqueDiffOn_univ hH.contDiffOn
  have hmean : (fun q : P ↦ angularMean (fun α ↦ f (q.1, α))) =
      fun q ↦ ∫ s in (0 : ℝ)..1, G (q, s) := by
    funext q
    have hinner (s : ℝ) :
        G (q, s) = (∫ t in (0 : ℝ)..V, f (q.1, (s * V, t))) / V := by
      simpa only [G, H, zero_mul, one_mul, div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (intervalIntegral.integral_comp_mul_right (fun t ↦ f (q.1, (s * V, t)))
          (a := 0) (b := 1) hV.ne')
    simp_rw [hinner, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    have houter := intervalIntegral.integral_comp_mul_right
      (fun s ↦ ∫ t in (0 : ℝ)..V, f (q.1, (s, t))) (a := 0) (b := 1) hV.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at houter
    rw [houter]
    change (∫ s in (0 : ℝ)..V, ∫ t in (0 : ℝ)..V, f (q.1, (s, t))) / V ^ 2 = _
    ring
  have hm : ContDiff ℝ ∞ (fun q : P ↦ angularMean (fun α ↦ f (q.1, α))) := by
    rw [hmean, ← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun q t ↦ G (q, t))
      convex_univ uniqueDiffOn_univ hG.contDiffOn
  have hmj : LayerMovingJetLE n (y, θ) (fun q : P ↦ angularMean (fun α ↦ f (q.1, α))) C := by
    intro j hj
    rw [hmean]
    refine layerMoving_norm_integral_jet_le hG j (y, θ) (fun s _ ↦ ?_)
    let Hs (p : P × ℝ) := H ((p.1, s), p.2)
    have hHs : ContDiff ℝ ∞ Hs := hH.comp (by fun_prop)
    refine layerMoving_norm_integral_jet_le hHs j (y, θ) (fun t _ ↦ ?_)
    let L : P →L[ℝ] P := (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ E (ℝ × ℝ))
    have hL (q : P) : L q = (q.1, 0) := rfl
    have hadd (x : E) : ((x, 0) : P) + (0, (s * V, t * V)) = (x, (s * V, t * V)) := by
      change (x + 0, 0 + (s * V, t * V)) = _
      rw [add_zero, zero_add]
    let g : P → ℝ := f ∘ (· + (0, (s * V, t * V)))
    have hg : ContDiff ℝ ∞ g := hf.comp (by fun_prop)
    have he : (fun q : P ↦ Hs (q, t)) = g ∘ L := by
      funext q
      rcases q with ⟨q, α⟩
      simp [hL, g, Hs, H, Function.comp_def, hadd]
    rw [he, L.iteratedFDeriv_comp_right hg (y, θ) (by simp)]
    let T := iteratedFDeriv ℝ j g (L (y, θ))
    have hT : ‖T‖ ≤ C := by
      simpa [T, hL, g, Function.comp_def, iteratedFDeriv_comp_add_right, hadd] using hC (s * V, t * V) j hj
    apply ContinuousMultilinearMap.opNorm_le_bound (hC θ).nonneg
    intro w
    change ‖T (fun i ↦ L (w i))‖ ≤ _
    have hw : (∏ i, ‖L (w i)‖) ≤ ∏ i, ‖w i‖ := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro i _
      rw [hL]
      change max ‖(w i).1‖ ‖(0 : ℝ × ℝ)‖ ≤ ‖w i‖
      rw [norm_zero, max_eq_left (norm_nonneg _)]
      exact norm_fst_le (w i)
    exact (T.le_opNorm (fun i ↦ L (w i))).trans
      (mul_le_mul hT hw (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hC θ).nonneg)
  exact (hC θ).sub hf hm hmj

/-- Rapid coefficient data reconstruct the actual temporal inverse jointly
in radius, slow position, and both angles. The derivative estimate uses the
slow seminorms of the inverse coefficients with exactly the remaining
angular orders as the frequency weight. -/
theorem layerMovingDefectPrimitive_reconstruct {a : ℝ} {S : Set (ℝ × ℝ)}
    {e : ProfilePoint × (ℝ × ℝ) → ℝ}
    (he : RapidProfile a S (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ (e (y, θ) : ℂ))))
    (P d : ℕ) :
    let U := profileDomain a ×ˢ (univ : Set (ℝ × ℝ))
    let c := fun y ↦ latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun θ ↦ (e (y, θ) : ℂ)))
    ContDiffOn ℝ ∞ (layerMovingDefectPrimitive P d e) U ∧
      ∀ n (p : ProfilePoint × (ℝ × ℝ)), p ∈ U →
        ‖iteratedFDerivWithin ℝ n (layerMovingDefectPrimitive P d e) U p‖ ≤
          ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 2 ^ (n - i)) *
            profileJetSeminorm a c i (n - i) p.1 := by
  intro U c
  let L := ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ)
  let Lθ := ContinuousLinearMap.snd ℝ ProfilePoint (ℝ × ℝ)
  let phase (q : WaveLattice) :=
    (q.1.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lθ) +
      (q.1.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp Lθ)
  have hphase (q : WaveLattice) : ‖phase q‖ ≤ 2 * latticeWeight q := by
    have hq := zero_le_one.trans (one_le_lattice_weight q)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hq)
    intro p
    have h := norm_lattice_char_derivative_multiplier_le d p.2 0 q
    simp only [latticeCharDerivativeMultiplier, zero_div, mul_zero, sub_zero, Complex.norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, abs_zero, add_zero] at h
    change |(q.1.1 : ℝ) * p.2.1 + (q.1.2 : ℝ) * p.2.2| ≤ _
    refine h.trans ?_
    have h₁ : |p.2.1| ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
    have h₂ : |p.2.2| ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    calc
      _ ≤ (‖p‖ + ‖p‖) * latticeWeight q :=
        mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hq
      _ = _ := by ring
  have hu : UniqueDiffOn ℝ U := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hpre : L ⁻¹' profileDomain a = U := by
    ext p
    change p.1 ∈ profileDomain a ↔ p.1 ∈ profileDomain a ∧ p.2 ∈ univ
    simp
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact norm_fst_le p
  obtain ⟨hs, hj⟩ := (he.temporal_primitive P).contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
    L phase (by norm_num) hL hphase (hpre.symm ▸ hu)
  rw [hpre] at hs hj
  let g (p : ProfilePoint × (ℝ × ℝ)) :=
    ∑' q, c (L p) q * Complex.exp ((phase q p : ℂ) * Complex.I)
  have hg : (layerMovingDefectPrimitive P d e) = Complex.reCLM ∘ g := by
    funext p
    unfold layerMovingDefectPrimitive inwardTemporalCorrector layerFastInverse latticeReconstruct latticeSeries
    dsimp only [g, Function.comp_def, Complex.reCLM_apply, c]
    congr 1
    apply tsum_congr
    intro q
    simp only [latticeChar, mul_zero, sub_zero]
    rfl
  rw [hg]
  refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hs, fun n p hp ↦ ?_⟩
  have hre : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  exact (Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hs p hp) hu hp (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hre).trans (hj n p hp))

/-- On the logarithmic radial interval, one power of epsilon absorbs every
fixed polynomial in the scaled radius. -/
theorem layerMoving_epsilon_radial_weight_le {ε r M R : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hr : |r| ≤ M * Real.log ε⁻¹ + R) (n : ℕ) :
    ε * (1 + |r|) ^ n ≤ (1 + M + R) ^ n * ((n.factorial : ℝ) * Real.exp 1) := by
  let t := Real.log ε⁻¹
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁)
  have hrad : 1 + |r| ≤ (1 + M + R) * (1 + t) := by
    have h := mul_nonneg (show 0 ≤ 1 + R by positivity) ht
    dsimp only [t] at h ⊢
    nlinarith only [hr, hM, hR, ht, h]
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1 + t) (by positivity) n)
  have hcancel : ε * Real.exp t = 1 := by
    change ε * Real.exp (Real.log ε⁻¹) = 1
    rw [Real.exp_log (inv_pos.mpr hε), mul_inv_cancel₀ hε.ne']
  calc
    _ ≤ ε * ((1 + M + R) * (1 + t)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad n) hε.le
    _ ≤ ε * ((1 + M + R) ^ n * (Real.exp (1 + t) * n.factorial)) := by
      rw [mul_pow]
      gcongr
    _ = _ := by
      rw [Real.exp_add]
      calc
        ε * ((1 + M + R) ^ n * (Real.exp 1 * Real.exp t * ↑n.factorial)) =
            (ε * Real.exp t) * ((1 + M + R) ^ n * (↑n.factorial * Real.exp 1)) := by ring
        _ = _ := by rw [hcancel, one_mul]

/-- The actual velocity and radial derivative traces give the zero-section
slope for the reciprocal profile. The two velocity trace errors can be
differentiated through the displayed product and reciprocal. -/
theorem layerMoving_scaled_reciprocal_endpoint {ε : ℝ} (hε : ε ≠ 0)
    {R : ℝ × E → ℝ} {p : E} (hR : DifferentiableAt ℝ R (1, p))
    (hU : R (1, p) ≠ 0) (q Z l : ℝ)
    (hU₀ : R (1, p) = 1 + ε * q)
    (hU₁ : inwardTraceDirectional (1, 0) R (1, p) = -1 + Z + ε * l) :
    inwardTraceDirectional (1, 0) (fun z ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε) (0, p) =
      -1 + Z + ε * ((l + (1 - Z) * (2 * q + ε * q ^ 2)) / R (1, p) ^ 2) := by
  have h := layerMoving_scaled_reciprocal_slope (R := R) (p := p) (x := 0) hε
    (by simpa only [mul_zero, add_zero] using hR) (by simpa only [mul_zero, add_zero] using hU)
  simp only [mul_zero, add_zero] at h
  rw [h, hU₁]
  field_simp [hU]
  rw [hU₀]
  ring

/-- One fast derivative removes the slow part of the corrected expansion.
An order-`n` mixed estimate after this derivative uses order `n+1`
bounds on the cutoff defect and on the second-order remainder. -/
theorem layerMoving_fast_jet_of_expansion {N f T : E × (ℝ × ℝ) → ℝ} {m : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T) (hm : ContDiff ℝ ∞ m)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hN : ∀ p, N p = m p.1 + ε * f p + T p)
    {n : ℕ} {p : E × (ℝ × ℝ)} (v : ℝ × ℝ) {C D : ℝ}
    (hfj : LayerMovingJetLE (n + 1) p f C) (hTj : LayerMovingJetLE (n + 1) p T (ε ^ 2 * D)) :
    LayerMovingJetLE n p (inwardTraceDirectional (0, v) N)
      (ε * (C + ε * D) * ‖v‖) := by
  have he : N = fun p ↦ m p.1 + (ε * f p + T p) := by
    funext q
    rw [hN, add_assoc]
  have hm' : ContDiff ℝ ∞ (fun p : E × (ℝ × ℝ) ↦ m p.1) := hm.comp contDiff_fst
  have hv (q : E × (ℝ × ℝ)) : inwardTraceDirectional (0, v) (fun p ↦ m p.1) q = 0 := by
    let L := ContinuousLinearMap.fst ℝ E (ℝ × ℝ)
    have h := (hm.differentiable (by simp) q.1).hasFDerivAt.comp (f := L) q L.hasFDerivAt
    change (fderiv ℝ (m ∘ L) q) (0, v) = 0
    rw [h.fderiv]
    change fderiv ℝ m q.1 0 = 0
    exact map_zero _
  have hG : ContDiff ℝ ∞ (fun p ↦ ε * f p + T p) := (contDiff_const.mul hf).add hT
  have hd (q : E × (ℝ × ℝ)) :
      inwardTraceDirectional (0, v) N q = inwardTraceDirectional (0, v) (fun p ↦ ε * f p + T p) q := by
    rw [he]
    have h := ((hm'.differentiable (by simp) q).hasFDerivAt.add
      ((hG.differentiable (by simp)) q).hasFDerivAt).fderiv
    unfold inwardTraceDirectional at hv ⊢
    change fderiv ℝ ((fun p : E × (ℝ × ℝ) ↦ m p.1) + (fun p ↦ ε * f p + T p)) q
      (0, v) = _
    rw [h]
    change fderiv ℝ (fun p : E × (ℝ × ℝ) ↦ m p.1) q (0, v) +
      fderiv ℝ (fun p ↦ ε * f p + T p) q (0, v) = _
    rw [hv, zero_add]
  rw [show inwardTraceDirectional (0, v) N = _ from funext hd]
  have hF := (hfj.scale hf ε).add (contDiff_const.mul hf) hT hTj
  have h := layerMovingJetLE_direction hG hF (0, v)
  have hvnorm : ‖((0, v) : E × (ℝ × ℝ))‖ = ‖v‖ := by
    change max ‖(0 : E)‖ ‖v‖ = _
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  rw [abs_of_nonneg hε, hvnorm] at h
  convert h using 1
  ring

/-- At fixed `r`, the linear displacement in the moving height has zero
tangential derivative. Thus the tangential change has an extra factor of
epsilon and costs one jet of the normalized outgoing displacement. -/
theorem layerMoving_displacement_direction {ε : ℝ} (r : E →L[ℝ] ℝ) {v : E}
    (hv : r v = 0) {A B V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hmove : ∀ p, B p - A p = -r p + ε * V p) (p : E) :
    inwardTraceDirectional v (fun q ↦ B q - A q) p =
      ε * inwardTraceDirectional v V p := by
  have hd : HasFDerivAt (fun q ↦ -r q + ε * V q) (-r + ε • fderiv ℝ V p) p :=
    r.hasFDerivAt.neg.add (((hV.differentiable (by simp)) p).hasFDerivAt.const_smul ε)
  unfold inwardTraceDirectional
  rw [funext hmove, hd.fderiv]
  change -r v + ε * fderiv ℝ V p v = _
  rw [hv, neg_zero, zero_add]

/-- The centered corrected tilt is uniformly order epsilon on the
logarithmic interval. The order-epsilon part has bounded radius wherever
the cutoff differs from one. -/
theorem layerMoving_corrected_centered_log_le {N e : (ℝ × ℝ) → ℝ}
    {ε Γ χ C D M R r : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hr₁ : -M * Real.log ε⁻¹ ≤ r) (hr₂ : r ≤ R)
    (hχ : |1 - χ| ≤ 1) (hχ₁ : r ≤ -1 → χ = 1)
    (hN : Continuous N) (he : Continuous e) (n : ℕ)
    (hdef : ∀ θ, |e θ| ≤ C * (1 + |r|) ^ n)
    (herr : ∀ θ, |N θ - (Γ + ε * ((1 - χ) * e θ + χ * angularMean e))| ≤
      ε ^ 2 * (D * (1 + |r|) ^ n)) (θ : ℝ × ℝ) :
    |N θ - angularMean N| ≤ ε * (2 * C * (2 + R) ^ n +
      2 * D * ((1 + M + R) ^ n * ((n.factorial : ℝ) * Real.exp 1))) := by
  have ht : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁)
  have hr : |r| ≤ M * Real.log ε⁻¹ + R := abs_le.mpr
    ⟨by linarith only [hr₁, hR], le_add_of_nonneg_left (mul_nonneg hM ht) |>.trans' hr₂⟩
  have hpoly := layerMoving_epsilon_radial_weight_le hε hε₁ hM hR hr n
  have hcut : |1 - χ| * (1 + |r|) ^ n ≤ (2 + R) ^ n := by
    by_cases hleft : r ≤ -1
    · rw [hχ₁ hleft, sub_self, abs_zero, zero_mul]
      positivity
    · have hrad : |r| ≤ 1 + R := abs_le.mpr
        ⟨by linarith only [lt_of_not_ge hleft, hR], by linarith only [hr₂]⟩
      exact (mul_le_of_le_one_left (by positivity) hχ).trans
        (pow_le_pow_left₀ (by positivity) (by linarith only [hrad]) n)
  refine (layerMoving_corrected_centered_le hε.le hN he hdef herr θ).trans ?_
  calc
    _ = ε * (2 * C * (|1 - χ| * (1 + |r|) ^ n) +
      2 * D * (ε * (1 + |r|) ^ n)) := by ring
    _ ≤ _ := by gcongr

end NLW

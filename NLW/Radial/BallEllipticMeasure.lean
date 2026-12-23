module

public import NLW.Radial.BallEllipticActual

import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square integrals of intrinsic derivatives of fields on the ball

Section 5.2, (5.20) and Section 5.5. For a smooth field on the ball the square integral of its
spatial derivatives of order at most `j` in local frames is taken over a hyperbolic ball with a
weight depending only on the position and over the torus variables with a given measure. For `j = 1`
and the weight `ρ` this is the integral of `|∇ f|² + |f|²` in (5.20).
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem ballIntrinsicJet_slice (u : Ball) (k : ℕ) (θ : ℝ × ℝ) (x : Space) :
    ballIntrinsicJet k (ballSlice u θ) x =
      (iteratedFDeriv ℝ k (fun p : Cell × Space =>
        (u : Cell → ℝ) (p.1.1, joinedHyperboloidBoost p.2 (-p.1.2))) ((θ, x), 0)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ Cell Space := by
  let F : Cell × Space → ℝ := fun p =>
    (u : Cell → ℝ) (p.1.1, joinedHyperboloidBoost p.2 (-p.1.2))
  have hF : ContDiff ℝ ∞ F := (joinedSmoothAlgebra_contDiff u).comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_joinedHyperboloidBoost.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst).neg)))
  have h₁ : ballBoost x (ballSlice u θ) =
      (fun p => F (((θ, x), 0) + p)) ∘ ContinuousLinearMap.inr ℝ Cell Space := by
    funext w
    simp [ballBoost, ballSlice, F]
  have hF' : ContDiff ℝ ∞ fun p => F (((θ, x), 0) + p) := hF.comp (contDiff_const.add contDiff_id)
  rw [ballIntrinsicJet, h₁, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' _ (by simp),
    iteratedFDeriv_comp_add_left]
  simp [F]

/-- The intrinsic derivatives of a smooth field are jointly continuous. -/
theorem continuous_ballJetSq_slice (u : Ball) (j : ℕ) :
    Continuous fun z : Cell => ballJetSq j (ballSlice u z.1) z.2 := by
  refine continuous_finsetSum _ fun k _ => (ENNReal.continuous_pow 2).comp ?_
  simp only [ballIntrinsicJet_slice]
  have hF : ContDiff ℝ ∞ fun p : Cell × Space =>
      (u : Cell → ℝ) (p.1.1, joinedHyperboloidBoost p.2 (-p.1.2)) :=
    (joinedSmoothAlgebra_contDiff u).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_joinedHyperboloidBoost.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst).neg)))
  have h₁ : Continuous fun z : Cell => iteratedFDeriv ℝ k (fun p : Cell × Space =>
      (u : Cell → ℝ) (p.1.1, joinedHyperboloidBoost p.2 (-p.1.2))) (z, 0) :=
    (hF.continuous_iteratedFDeriv (by simp)).comp (continuous_id.prodMk continuous_const)
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin k => ContinuousLinearMap.inr ℝ Cell Space).continuous.comp h₁).eNorm

/-- The square integral of the spatial derivatives of order at most `j` over the
hyperbolic ball of radius `R` with the weight `w` and the measure `σ` in the torus
variables. -/
@[expose] noncomputable def ballJetIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ) (j : ℕ)
    (u : Ball) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall 0 R,
    ENNReal.ofReal (w x) * ballJetSq j (ballSlice u θ) x ∂hyperbolicChartVolume ∂σ

variable {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R R' : ℝ}

instance BallEllipticMeasure.sFinite_hyperbolicChartVolume : SFinite hyperbolicChartVolume := by
  unfold hyperbolicChartVolume
  infer_instance

theorem ballJetIntegral_mono {i j : ℕ} (h : i ≤ j) (hR : R ≤ R') (u : Ball) :
    ballJetIntegral σ w R i u ≤ ballJetIntegral σ w R' j u := by
  refine lintegral_mono fun θ => (lintegral_mono fun x => mul_le_mul_right ?_ _).trans
    (lintegral_mono_set fun x hx => le_trans hx hR)
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem measurable_integrand (hw : Measurable w) (u : Ball) (j : ℕ) :
    Measurable fun z : Cell => ENNReal.ofReal (w z.2) * ballJetSq j (ballSlice u z.1) z.2 :=
  (hw.comp measurable_snd).ennreal_ofReal.mul (continuous_ballJetSq_slice u j).measurable

/-- The square integral of a finite family is the sum of the square integrals. -/
theorem ballJetIntegral_sum (hw : Measurable w) {ι : Type*} (s : Finset ι) (j : ι → ℕ) (u : ι → Ball) :
    ∑ i ∈ s, ballJetIntegral σ w R (j i) (u i) =
      ∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) *
        ∑ i ∈ s, ballJetSq (j i) (ballSlice (u i) θ) x ∂hyperbolicChartVolume ∂σ := by
  have h₁ (i : ι) := measurable_integrand hw (u i) (j i)
  unfold ballJetIntegral
  rw [← lintegral_finsetSum' s fun i _ => (h₁ i).lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have h₂ (i : ι) : Measurable fun x : Space =>
      ENNReal.ofReal (w x) * ballJetSq (j i) (ballSlice (u i) θ) x :=
    (h₁ i).comp measurable_prodMk_left
  refine (lintegral_finsetSum' s fun i _ => (h₂ i).aemeasurable).symm.trans ?_
  simp only [Finset.mul_sum]

private theorem ballIntrinsicJet_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → Ball) (k : ℕ)
    (θ : ℝ × ℝ) (x : Space) : ballIntrinsicJet k (ballSlice (∑ i ∈ s, c i • u i) θ) x =
      ∑ i ∈ s, c i • ballIntrinsicJet k (ballSlice (u i) θ) x := by
  have hs (i : ι) : ContDiff ℝ ∞ (ballBoost x (ballSlice (u i) θ)) :=
    contDiff_ballBoost x (contDiff_ballSlice (u i) θ)
  have h₁ : ballBoost x (ballSlice (∑ i ∈ s, c i • u i) θ) =
      ∑ i ∈ s, c i • ballBoost x (ballSlice (u i) θ) := by
    funext y
    simp only [ballBoost, ballSlice, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  have h₂ (i : ι) : ContDiffAt ℝ k (c i • ballBoost x (ballSlice (u i) θ)) 0 :=
    (((hs i).const_smul (c i)).of_le (by simp)).contDiffAt
  rw [ballIntrinsicJet, h₁, iteratedFDeriv_sum_apply fun i _ => h₂ i]
  exact Finset.sum_congr rfl fun i _ =>
    iteratedFDeriv_const_smul_apply ((hs i).of_le (by simp)).contDiffAt

private theorem enorm_sum_smul_sq_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) (c : ι → ℝ) (v : ι → V) : ‖∑ i ∈ s, c i • v i‖ₑ ^ 2 ≤
      ENNReal.ofReal (∑ i ∈ s, c i ^ 2) * ∑ i ∈ s, ‖v i‖ₑ ^ 2 := by
  have hcast (a : V) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hcast]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : ‖∑ i ∈ s, c i • v i‖ ≤ ∑ i ∈ s, |c i| * ‖v i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs])
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) fun i => ‖v i‖

/-- The square integral of a linear combination. -/
theorem ballJetIntegral_sum_smul_le (hw : Measurable w) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → Ball) (j : ℕ) : ballJetIntegral σ w R j (∑ i ∈ s, c i • u i) ≤
      ENNReal.ofReal (∑ i ∈ s, c i ^ 2) * ∑ i ∈ s, ballJetIntegral σ w R j (u i) := by
  rw [ballJetIntegral_sum hw s (fun _ => j) u, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  simp only [ballJetSq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ballIntrinsicJet_sum]
  exact enorm_sum_smul_sq_le s c _

end NLW

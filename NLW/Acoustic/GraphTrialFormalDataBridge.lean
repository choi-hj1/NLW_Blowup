module

public import NLW.Oscillator.TrialActualLowerJets
public import NLW.Acoustic.GraphTrialComponentAssembly

/-! # Pointwise comparison of the two graph trial data constructions

Both constructions use the same graph coefficients. On twice continuously
differentiable profile slices their shifted chart derivatives give the same
slow-wave evaluations.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "A" => ST → ℝ → ℝ
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private theorem trialShiftedChart_concrete_apply (δ : ℝ) (m : ℕ) (i : Fin 4)
    (a : ℝ → ST → ℝ) (θ : ℝ) (z : ST) (ha : DifferentiableAt ℝ (a θ) z) :
    trialShiftedChart δ trialChartLinear m i a θ z =
      trialDegreeField δ (rate i) (trialChartDirection i) m (a θ) z := by
  simp only [trialShiftedChart, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    Pi.sub_apply, Pi.mul_apply, trialChartLinear_apply i a θ z ha, trialDegreeField]

/-- The two slow-wave slots agree at a slow point and angle on a locally
twice continuously differentiable profile slice, for any graph prefix. -/
theorem graphTrialSlowWaveSTSlot_eq_phaseSlowWavePrefixSlot
    (α δ : ℝ) (base : ST → ℝ) (k m : ℕ) (b : Fin k → A)
    (a : A) (z : ST) (θ : ℝ) (ha : ContDiffAt ℝ 2 (fun x ↦ a x θ) z) :
    graphTrialSlowWaveSTSlot α δ base k m b a z θ =
      graphTrialPhaseSlowWavePrefixSlot α δ base k m b a z θ := by
  let v := graphTrialProfileFlip a
  let S := trialShiftedChart δ trialChartLinear m
  let D := fun i ↦ trialDegreeField δ (rate i) (trialChartDirection i) m
  have hFirst (i : Fin 4) : S i v θ =ᶠ[𝓝 z] D i (v θ) :=
    (ha.eventually (by simp)).mono fun x hx ↦
      trialShiftedChart_concrete_apply δ m i v θ x (hx.differentiableAt (by simp))
  have hSecond (i j : Fin 4) : S i (S j v) θ z = D i (D j (v θ)) z := by
    have hreg : DifferentiableAt ℝ (D j (v θ)) z :=
      ((ha.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const _)).sub ((ha.differentiableAt (by simp)).const_mul _)
    rw [trialShiftedChart_concrete_apply δ m i (S j v) θ z
      (hreg.congr_of_eventuallyEq (hFirst j))]
    change D i (S j v θ) z = _
    simp only [D, trialDegreeField, acousticFieldDeriv, (hFirst j).fderiv_eq (𝕜 := ℝ),
      (hFirst j).eq_of_nhds]
  have hValue (i : Fin 4) : S i v θ z = D i (v θ) z := (hFirst i).eq_of_nhds
  change _ = graphTrialSlowWavePrefixSlot α δ base trialChartLinear k m
    (fun i ↦ graphTrialProfileFlip (b i)) v θ z
  rw [graphTrialSlowWaveSTSlot_apply α δ base b ha]
  simp only [graphTrialSlowWavePrefixSlot, LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.mulLeft_apply, Pi.mul_apply]
  change _ =
    (∑ i, ∑ j, _ * S i (S j v) θ z) + (∑ i, _ * S i v θ z) + _
  simp only [hSecond, hValue]
  rfl

/-- The two slow-wave coefficient sums agree when each profile slice
entering the convolution is twice continuously differentiable. -/
theorem graphTrialAlphaFormalData_trialSlowCoeff_eq
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f V : ℕ → A) (m : ℕ)
    (z : ST) (θ : ℝ) (hV : ∀ j ≤ m, ContDiffAt ℝ 2 (fun x ↦ V j x θ) z) :
    TrialFormalData.trialSlowCoeff
        (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).slowWave f V m z θ =
      TrialFormalData.trialSlowCoeff
        (graphTrialActualFormalData p δ base).slowWave f V m z θ := by
  simp only [TrialFormalData.trialSlowCoeff, Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  exact graphTrialSlowWaveSTSlot_eq_phaseSlowWavePrefixSlot _ δ base k (m - k)
    (fun i ↦ f (i.val + 1)) (V (m - k)) z θ (hV _ (Nat.sub_le _ _))

/-- The evaluated residual coefficients agree. Only profile degrees that
reach the slow-wave term after the two-degree shift require regularity. -/
theorem graphTrialPhaseEval_residualCoeff_eq
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f V : ℕ → A) (n : ℕ)
    (z : ST) (θ : ℝ) (hV : ∀ j, j + 2 ≤ n → ContDiffAt ℝ 2 (fun x ↦ V j x θ) z) :
    graphTrialPhaseEval z θ
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).residualCoeff p f V n) =
      graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ base).residualCoeff p f V n) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have hWave := graphTrialAlphaFormalData_trialSlowCoeff_eq p δ base f V m z θ
      (fun j hj ↦ hV j (Nat.add_le_add_right hj 2))
    exact congrArg (fun w : ℝ ↦ _ + w) hWave

/-- The evaluated forcing from the earlier coefficients agrees, including
at degree two, where the slow-wave term only uses the leading profile. -/
theorem graphTrialPhaseEval_lowerResidualCoeff_eq
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f V : ℕ → A) (n : ℕ)
    (z : ST) (θ : ℝ) (hV : ∀ j, j + 2 ≤ n → ContDiffAt ℝ 2 (fun x ↦ V j x θ) z) :
    graphTrialPhaseEval z θ
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p f V n) =
      graphTrialPhaseEval z θ
        ((graphTrialActualFormalData p δ base).lowerResidualCoeff p f V n) := by
  unfold TrialFormalData.lowerResidualCoeff
  apply graphTrialPhaseEval_residualCoeff_eq
  intro j hj
  have hjn : j < n := by omega
  simpa only [ite_eq_left hjn] using hV j hj

end NLW

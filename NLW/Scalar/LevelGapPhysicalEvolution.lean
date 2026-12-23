module

public import NLW.Scalar.LevelPhysicalTests
public import NLW.Scalar.AdjointEnergy
public import NLW.Scalar.LevelGapEnergy
public import NLW.Scalar.PositiveMetricProduct

import NLW.Scalar.LevelTimeCutoff
import NLW.Scalar.WindowShiftBound
import NLW.Scalar.FourierField
import all NLW.Scalar.LevelStartBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Physical evolution at an annular gap

The two transport equations separate the principal Weyl action, the bounded
multiplication terms, and the physical scalar source.
-/

public section

noncomputable section

open MeasureTheory Set LineDeriv
open scoped ContDiff ENNReal SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "S" => 𝓢(Space, ℂ)

/-- The multiplication matrix in the two-component physical evolution.
The coefficient `q` is the quarter-divergence correction to the Weyl metric. -/
def annularPhysicalRemainder (δ b H W q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (δ * z.1, -2 * b * z.2 - H * (b ^ 2 + W + q) * z.1)

/-- In the product norm, bounds for the multiplication coefficients give a
uniform bound for the remainder on slices with `H ≤ 1`. -/
theorem norm_annularPhysicalRemainder_le {δ b H W q M Q : ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hW : |W| ≤ M) (hq : |q| ≤ Q) (z : ℝ × ℝ) :
    ‖annularPhysicalRemainder δ b H W q z‖ ≤
      max |δ| (2 * |b| + b ^ 2 + M + Q) * ‖z‖ := by
  have hc : |b ^ 2 + W + q| ≤ b ^ 2 + M + Q := by
    calc
      _ ≤ |b ^ 2 + W| + |q| := abs_add_le _ _
      _ ≤ (|b ^ 2| + |W|) + |q| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg b)]; gcongr
  have hb : 0 ≤ b ^ 2 + M + Q := (abs_nonneg _).trans hc
  have h₁ : |z.1| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ : |z.2| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  rw [annularPhysicalRemainder, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · calc
      _ ≤ |-2 * b * z.2| + |H * (b ^ 2 + W + q) * z.1| := abs_sub _ _
      _ ≤ (2 * |b|) * ‖z‖ + (b ^ 2 + M + Q) * ‖z‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hH]
        norm_num
        exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
          (mul_le_mul
            ((mul_le_mul_of_nonneg_left hc hH).trans (mul_le_of_le_one_left hb hH₁))
            h₁ (abs_nonneg _) hb)
      _ = (2 * |b| + b ^ 2 + M + Q) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem hasDerivAt_inv_sourceScheduleScale (h : ℝ) (δ a : ℝ) :
    HasDerivAt (fun t ↦ (sourceScheduleScale h δ t)⁻¹)
      (δ * (sourceScheduleScale h δ a)⁻¹) a := by
  have he (t : ℝ) : (sourceScheduleScale h δ t)⁻¹ = h⁻¹ * Real.exp (δ * t) := by
    rw [sourceScheduleScale, mul_inv, neg_mul, Real.exp_neg, inv_inv]
  simp_rw [he]
  simpa only [id_eq, mul_one, mul_comm (Real.exp (δ * a)) δ, mul_left_comm] using
    (((hasDerivAt_id a).const_mul δ).exp.const_mul h⁻¹)

private theorem contDiff_levelGap_transport
    {B : Fin 3 → CT → ℝ} {w : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (scalarTransport B w) := by
  have hd := hw.fderiv_right (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  have hBd (i : Fin 3) := (hB i).fderiv_right (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  have he : scalarTransport B w = fun x ↦
      fderiv ℝ w x (1, 0) +
      (∑ i, B i x • fderiv ℝ w x (scalarSpatialDirection i)) +
      ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) • w x := by
    funext x
    exact scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) x)
      (hw.differentiable (by simp) x)
  rw [he]
  exact ((hd.clm_apply contDiff_const).add
    (ContDiff.sum fun i _ ↦ (hB i).smul (hd.clm_apply contDiff_const))).add
      (((ContDiff.sum fun i _ ↦ (hBd i).clm_apply contDiff_const).div_const 2).smul hw)

/-- The exact transport equation for the rescaled displacement is the top
row of the Hill evolution plus the diagonal term `δ Z₁`. -/
theorem scalarTransport_rescaledDisplacement {B : Fin 3 → CT → ℝ}
    {w : CT → ℝ} {x : CT} {h δ : ℝ}
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (hw : DifferentiableAt ℝ w x) :
    let H := sourceScheduleScale h δ x.1
    scalarTransport B (fun y ↦ (sourceScheduleScale h δ y.1)⁻¹ * w y) x =
      H⁻¹ * scalarTransport B w x + δ * (H⁻¹ * w x) := by
  intro H
  have hs := hasDerivAt_inv_sourceScheduleScale h δ x.1
  simpa only [smul_eq_mul, hs.deriv, mul_assoc] using
    scalarTransport_time_smul hB hs.differentiableAt hw

/-- The two physical transport equations at a spacetime point. Here the
principal spatial action is the divergence operator with its multiplication
correction removed, and the principal potential is `H⁻² V₀`. -/
theorem physical_level_gap_evolution
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V w : ST → ℝ} {h δ b : ℝ} (hh : 0 < h)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (q : ST → ℝ) (x : CT) :
    let e := levelPhysicalCoordinates
    let D := scalarTransport (E := ℝ) (fun j ↦ B j ∘ e)
    let M := scalarDivergenceOperator (E := ℝ) (fun j k ↦ g j k ∘ e)
    let W := V (e x) - (sourceScheduleScale h δ x.1)⁻¹ ^ 2 * V₀ x.1
    let Z₁ := fun y : CT ↦ (sourceScheduleScale h δ y.1)⁻¹ * w (e y)
    let Z₂ := D (w ∘ e)
    let H := sourceScheduleScale h δ x.1
    (D Z₁ x, D Z₂ x) =
      (H⁻¹ * Z₂ x, -(M (w ∘ e) x - q (e x) * w (e x)) -
        H⁻¹ ^ 2 * V₀ x.1 * w (e x)) +
      annularPhysicalRemainder δ b H W (q (e x)) (Z₁ x, Z₂ x) +
      (0, physicalLevelOperator B g V b w (e x)) := by
  intro e D M W Z₁ Z₂ H
  have hBd (j : Fin 3) : ContDiff ℝ ∞ (B j ∘ e) := (hB j).comp e.contDiff
  have hwd : ContDiff ℝ ∞ (w ∘ e) := hw.comp e.contDiff
  have hv := hwd.differentiable (by simp) x
  have hd := (contDiff_levelGap_transport hBd hwd).differentiable (by simp) x
  have hb := hv.const_smul b
  have hL := hd.add hb
  have hdadd : D (Z₂ + b • (w ∘ e)) x = D Z₂ x + D (b • (w ∘ e)) x := by
    dsimp only [D] at ⊢
    rw [scalarTransport_apply (fun i ↦ (hBd i).differentiable (by simp) x) hL,
      scalarTransport_apply (fun i ↦ (hBd i).differentiable (by simp) x) hd,
      scalarTransport_apply (fun i ↦ (hBd i).differentiable (by simp) x) hb]
    simp only [fderiv_add hd hb, add_apply, smul_add, Finset.sum_add_distrib, Pi.add_apply]
    ring
  have hconst : D (b • (w ∘ e)) x = b * Z₂ x := by
    change scalarTransport (fun i ↦ B i ∘ e) (fun y ↦ b * (w ∘ e) y) x =
      b * scalarTransport (fun i ↦ B i ∘ e) (w ∘ e) x
    simpa only [smul_eq_mul, deriv_const, zero_mul, add_zero] using
      scalarTransport_time_smul (u := w ∘ e)
        (fun i ↦ (hBd i).differentiable (by simp) x)
        (differentiableAt_const (c := b)) hv
  have hP : physicalLevelOperator B g V b w (e x) =
      D (Z₂ + b • (w ∘ e)) x + b * (Z₂ x + b * w (e x)) +
      M (w ∘ e) x + V (e x) * w (e x) := by
    change scalarShiftedOperator (fun i ↦ B i ∘ e) (fun i j ↦ g i j ∘ e)
      (V ∘ e) b (w ∘ e) (e.symm (e x)) = _
    rw [e.symm_apply_apply]
    rfl
  have hH : H ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  apply Prod.ext
  · change D Z₁ x = H⁻¹ * Z₂ x + δ * Z₁ x + 0
    rw [add_zero]
    exact scalarTransport_rescaledDisplacement
      (fun i ↦ (hBd i).differentiable (by simp) x) hv
  · change D Z₂ x = (-(M (w ∘ e) x - q (e x) * w (e x)) -
        H⁻¹ ^ 2 * V₀ x.1 * w (e x)) +
      (-2 * b * Z₂ x - H * (b ^ 2 + W + q (e x)) * (H⁻¹ * w (e x))) +
        physicalLevelOperator B g V b w (e x)
    rw [hP, hdadd, hconst]
    have hc : H * (b ^ 2 + W + q (e x)) * (H⁻¹ * w (e x)) =
        (b ^ 2 + W + q (e x)) * w (e x) := by
      calc
        _ = (H * H⁻¹) * ((b ^ 2 + W + q (e x)) * w (e x)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hH, one_mul]
    rw [hc]
    dsimp only [W]
    ring


/-- The actual metric magnitude at the scaled spatial covector. -/
def annularPhysicalMagnitude (g : Fin 3 → Fin 3 → ℝ) (H : ℝ) (ξ : Space) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, g i j * (H * ξ i) * (H * ξ j))

/-- The lower-left generator entry uses the actual metric quadratic form. -/
theorem annularHillGenerator_physicalMagnitude (g : Fin 3 → Fin 3 → ℝ)
    (H V₀ : ℝ) (ξ : Space) (hg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      g i j * (H * ξ i) * (H * ξ j)) :
    annularHillGenerator (annularPhysicalMagnitude g H ξ) V₀ =
      !![0, 1; -(∑ i : Fin 3, ∑ j : Fin 3, g i j * (H * ξ i) * (H * ξ j) + V₀), 0] := by
  rw [annularHillGenerator, annularPhysicalMagnitude, Real.sq_sqrt hg]

/-- The quarter-divergence correction of the spatial metric perturbation. -/
def annularPhysicalMetricCorrection (g : Fin 3 → Fin 3 → S) : Space → ℂ :=
  fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
    (1 / 4 : ℂ) * metricCoordDeriv i (metricCoordDeriv j (g i j)) y

/-- The correction is uniformly bounded by the sum of the nine Schwartz
supremum seminorms of its second spatial derivatives. -/
theorem norm_annularPhysicalMetricCorrection_le (g : Fin 3 → Fin 3 → S) (y : Space) :
    ‖annularPhysicalMetricCorrection g y‖ ≤
      (1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        SchwartzMap.seminorm ℝ 0 0 (metricCoordDeriv i (metricCoordDeriv j (g i j))) := by
  unfold annularPhysicalMetricCorrection
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left
    ((metricCoordDeriv i (metricCoordDeriv j (g i j))).norm_le_seminorm ℝ y) (by norm_num)

/-- The principal Weyl metric action on a Schwartz slice, including the
constant background metric. -/
def annularPhysicalWeylMetric (g₀ : Fin 3 → Fin 3 → ℂ) (g : Fin 3 → Fin 3 → S) (w : S) : S :=
  positiveMetricDivergence g₀ g w - (positiveMetricCorrection g w + w)

/-- The part removed from the divergence operator is the quarter-divergence
coefficient multiplying the displacement. -/
theorem annularPhysicalWeylMetric_apply (g₀ : Fin 3 → Fin 3 → ℂ)
    (g : Fin 3 → Fin 3 → S) (w : S) (y : Space) :
    annularPhysicalWeylMetric g₀ g w y =
      positiveMetricDivergence g₀ g w y - annularPhysicalMetricCorrection g y * w y := by
  simp only [annularPhysicalWeylMetric, positiveMetricCorrection, sub_add_cancel,
    sub_apply, sum_apply, smul_apply, smul_eq_mul,
    schwartzMul_apply, annularPhysicalMetricCorrection, Finset.sum_mul, mul_assoc]

open scoped FourierTransform Matrix
local notation "𝓤" => unitaryAngularFourier
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

/-- The angular Fourier transform of the principal metric action has the
constant Fourier atom and the normalized midpoint integral. -/
theorem fourier_annularPhysicalWeylMetric (g₀ : Fin 3 → Fin 3 → ℂ)
    (g : Fin 3 → Fin 3 → S) (w : S) (ξ : Space) :
    𝓤 (annularPhysicalWeylMetric g₀ g w) ξ =
      (∑ i : Fin 3, ∑ j : Fin 3, g₀ i j * (ξ i : ℂ) * (ξ j : ℂ)) * 𝓤 w ξ +
      ∑ i : Fin 3, ∑ j : Fin 3, (c₃ : ℂ) * ∫ q : Space,
        (((ξ - (1 / 2 : ℝ) • q) i : ℝ) : ℂ) *
        (((ξ - (1 / 2 : ℝ) • q) j : ℝ) : ℂ) * 𝓤 (g i j) q * 𝓤 w (ξ - q) := by
  have hadd (f u : S) : 𝓤 (f + u) ξ = 𝓤 f ξ + 𝓤 u ξ := by
    simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_add, add_apply, mul_add]
  have hsplit : positiveMetricDivergence g₀ g w - positiveMetricCorrection g w =
      annularPhysicalWeylMetric g₀ g w + w := by
    unfold annularPhysicalWeylMetric
    abel
  have he := fourier_positiveMetricDivergence_sub_correction g₀ g w ξ
  rw [hsplit, hadd] at he
  rw [add_mul, one_mul] at he
  linear_combination he


local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "norm₂" => (fun f : Space → ℂ ↦ lpNorm f 2 volume)

private def transitionExterior (H K C : ℝ) : Set (Space × Space) :=
  {p | (1 / 2 : ℝ) • (p.1 + p.2) ∈ annularBand H K C ∧
    p.2 ∉ enlargedThresholdAnnulus C H K}

private theorem measurableSet_transitionExterior (H K C : ℝ) :
    MeasurableSet (transitionExterior H K C) := by
  have hm : Continuous (fun p : Space × Space ↦ (1 / 2 : ℝ) • (p.1 + p.2)) :=
    (continuous_fst.add continuous_snd).const_smul (1 / 2 : ℝ)
  exact ((measurableSet_annularBand H K C).preimage hm.measurable).inter
    ((measurableSet_enlargedThresholdAnnulus C H K).compl.preimage measurable_snd)

private def transitionExteriorCutoff (H K C : ℝ) (ξ η : Space) : ℂ :=
  (transitionExterior H K C).indicator (fun _ ↦ 1) (ξ, η)

/-- The exterior-input contribution to an annular Weyl action after inserting
the enlarged sharp projection. -/
def annularTransitionExterior (H K C : ℝ) (q : Space → Space → ℂ) (v : Space → ℂ) :
    Space → ℂ := fun ξ ↦ ∫ η, localizedWeylFourierKernel (transitionExteriorCutoff H K C) q ξ η * v η

/-- Inserting the enlarged projection into a transition-supported Weyl action
leaves exactly the midpoint-separated exterior-input contribution. -/
theorem weylFourierOp_eq_enlargedThresholdProjection_add_exterior
    (H K C : ℝ) {q : Space → Space → ℂ}
    (hs : ∀ y z, z ∉ annularBand H K C → q y z = 0) (v : L²) (ξ : Space)
    (hi : Integrable (fun η ↦ windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) * T v η)) :
    weylFourierOp volume (windowSpatialFourier q) (T v) ξ =
      weylFourierOp volume (windowSpatialFourier q) (T (enlargedThresholdProjection C H K v)) ξ +
        annularTransitionExterior H K C q (T v) ξ := by
  rw [weylFourierOp_eq_integral_midpoint, weylFourierOp_eq_integral_midpoint]
  classical
  let E := enlargedThresholdAnnulus C H K
  let f (η : Space) := windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) * T v η
  have hE := measurableSet_enlargedThresholdAnnulus C H K
  have hinner : (∫ η, windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) *
      T (enlargedThresholdProjection C H K v) η) = ∫ η, E.indicator f η := by
    apply integral_congr_ae
    filter_upwards [fourierTransform_enlargedThresholdProjection_ae C H K v] with η hη
    rw [hη]
    by_cases he : η ∈ E
    · simp [E, he, f]
    · simp [E, he, f]
  have houter : annularTransitionExterior H K C q (T v) ξ = ∫ η, Eᶜ.indicator f η := by
    unfold annularTransitionExterior
    apply integral_congr_ae
    filter_upwards [] with η
    by_cases hm : (1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C
    · by_cases he : η ∈ E
      · have hp : (ξ, η) ∉ transitionExterior H K C := fun hp ↦ hp.2 he
        rw [localizedWeylFourierKernel, transitionExteriorCutoff, indicator_of_notMem hp,
          zero_mul, zero_mul, indicator_of_notMem (show η ∉ Eᶜ from fun h ↦ h he)]
      · have hp : (ξ, η) ∈ transitionExterior H K C := ⟨hm, he⟩
        rw [localizedWeylFourierKernel, transitionExteriorCutoff, indicator_of_mem hp,
          one_mul, indicator_of_mem (show η ∈ Eᶜ from he)]

    · have hzero : windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) = 0 := by
        unfold windowSpatialFourier
        rw [show (fun y ↦ q y ((1 / 2 : ℝ) • (ξ + η))) = 0 from funext (fun y ↦ hs y _ hm)]
        simp [Real.fourier_eq]
      rw [localizedWeylFourierKernel, hzero, mul_zero, zero_mul]
      have hf : f η = 0 := by dsimp only [f]; rw [hzero, zero_mul]
      by_cases he : η ∈ E
      · rw [indicator_of_notMem (show η ∉ Eᶜ from fun h ↦ h he)]
      · rw [indicator_of_mem (show η ∈ Eᶜ from he), hf]
  rw [hinner, houter, integral_indicator hE, integral_indicator hE.compl]
  exact (integral_add_compl hE hi).symm

/-- Compact coefficient Fourier decay controls the exterior contribution
with arbitrarily many powers of the scale, including fixed differential
orders on either side of the kernel. -/
theorem memLp_annularTransitionExterior {S₀ : Set Space} (hS : IsCompact S₀)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) {s t m d : ℕ} (hd : s + t + m + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ j ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {v : Space → ℂ}, Measurable v →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • v η) 2 volume →
      MemLp (fun ξ ↦ japaneseBracket ξ ^ t • annularTransitionExterior H K C q v ξ) 2 volume ∧
      norm₂ (fun ξ ↦ japaneseBracket ξ ^ t • annularTransitionExterior H K C q v ξ) ≤
        D * B * H ^ m * norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • v η) := by
  obtain ⟨D, hD, htail⟩ := memLp_localizedWeylFourierKernel hS hK hC hd
  refine ⟨D, hD, ?_⟩
  intro H B hH hB q hq hqd hqs hb v hv hv₂
  have hmeas : Measurable (Function.uncurry (transitionExteriorCutoff H K C)) :=
    measurable_const.indicator (measurableSet_transitionExterior H K C)
  classical
  have hnorm (ξ η : Space) : ‖transitionExteriorCutoff H K C ξ η‖ ≤ 1 := by
    by_cases hp : (ξ, η) ∈ transitionExterior H K C
    · simp [transitionExteriorCutoff, hp]
    · simp [transitionExteriorCutoff, hp]
  have hsep (ξ η : Space) (hne : transitionExteriorCutoff H K C ξ η ≠ 0) :
      AnnularlySeparated H K C ξ η := by
    have hp : (ξ, η) ∈ transitionExterior H K C := by
      by_contra he
      exact hne (indicator_of_notMem he _)
    exact Or.inr (Or.inr ⟨hp.1, Or.inr hp.2⟩)
  exact (htail hH hB hmeas hnorm hsep hq hqd hqs hb hv hv₂).2


/-- The projected displacement scaled by `H⁻¹` is controlled by the
projected Japanese-bracket derivative, when the lower annular edge is at least one. -/
theorem invScale_mul_norm_enlargedThresholdProjection_le {C H K : ℝ}
    (hH : 0 < H) (hK : 1 ≤ K / (2 * C)) (w : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    H⁻¹ * ‖enlargedThresholdProjection C H K w‖ ≤
      ‖enlargedThresholdProjection C H K ((Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp _))‖ := by
  let P := enlargedThresholdProjection C H K
  let E := enlargedThresholdAnnulus C H K
  let v := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp _)
  rw [← (Lp.fourierTransformₗᵢ Space ℂ).norm_map (P w), ← (Lp.fourierTransformₗᵢ Space ℂ).norm_map (P v), ← one_mul ‖T (P v)‖]
  rw [← Real.norm_of_nonneg (inv_nonneg.mpr hH.le), ← norm_smul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hs := Lp.coeFn_smul (c := H⁻¹) (f := T (P w))
  have hv : T v = hΛ.toLp _ := (Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply _
  filter_upwards [hs, fourierTransform_enlargedThresholdProjection_ae C H K w,
    fourierTransform_enlargedThresholdProjection_ae C H K v, MemLp.coeFn_toLp hΛ]
    with ξ hc hw hvp hΛp
  rw [hv] at hvp
  rw [hc, Pi.smul_apply]
  dsimp only [P]
  rw [hw, hvp, hΛp]
  by_cases hξ : ξ ∈ E
  · rw [indicator_of_mem hξ, Complex.ofReal_one, one_smul, one_smul, norm_smul,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le),
      Real.norm_of_nonneg (japaneseBracket_pos ξ).le, one_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀' hH).2
      (hK.trans hξ.1)) (norm_nonneg _)
  · rw [indicator_of_notMem (show ξ ∉ E from hξ), Complex.ofReal_zero,
      zero_smul, zero_smul, smul_zero, norm_zero, mul_zero]

/-- At the smooth scheduled level, the three projected slices have the
annular cost with the displacement measured in the physical variable `H⁻¹w`. -/
theorem smooth_annular_physical_slice_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Filter.Tendsto (fun j ↦ A j - Real.sqrt (A j)) Filter.atTop Filter.atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let L := Real.log H⁻¹
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let P := enlargedThresholdProjection C H (K i)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) *
      (H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖) ≤
      2 * (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) *
        (annularTailX levels K Δ (γ * a) C H (T w) (T dw) +
         annularTailY levels K Δ (γ * a) C H (T U)) := by
  intro H L levels Δ P
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hr : 1 ≤ (10 : ℝ) ^ 5 * p * C ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hp)
      (one_le_pow₀ hC₁)
  have hK (j : ℕ) : 100 * C < K j := by
    induction j with
    | zero => exact hK₀
    | succ j hj =>
      have hKj : 0 ≤ K j := (mul_nonneg (by norm_num) (zero_le_one.trans hC₁)).trans hj.le
      exact hj.trans ((le_mul_of_one_le_left hKj hr).trans_lt (hgap j))
  have hKi : 1 ≤ K i / (2 * C) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (zero_lt_one.trans_le hC₁))).2
    have hi := hK i
    linarith only [hi, hC₁]
  have hproj := invScale_mul_norm_enlargedThresholdProjection_le hH hKi w hΛ
  have hc := smooth_annular_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ ha hL γ i w dw U hΛ
  dsimp only at hc
  have hlog : 0 ≤ L := zero_le_one.trans hL
  have hX : (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) *
      (thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ))⁻¹) •
        T ((Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp _)) ξ) =ᵐ[volume]
      (fun ξ ↦ annularTailPlus levels K Δ (γ * a) C H ξ • (japaneseBracket ξ • T w ξ)) := by
    rw [(Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply]
    filter_upwards [MemLp.coeFn_toLp hΛ] with ξ hξ
    rw [hξ]
    simp only [annularTailPlus, L, Real.rpow_neg hlog]
  have he := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hX)
  change norm₂ _ = norm₂ _ at he
  unfold annularTailX annularTailY
  rw [← he]
  unfold annularTailVelocity annularTailPlus annularTailMinus
  rw [← Real.rpow_neg hlog]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hproj (le_refl ‖P dw‖)) (le_refl ‖P U‖))
    (Real.exp_pos (-smoothLevel γ (δ / 32) A t i a)).le).trans hc


/-- The angular Fourier representation at the rescaled covector agrees with
the Mathlib Fourier profile up to the unitary volume normalization. -/
theorem unitaryAngularFourier_toLp_ae (w : S) :
    (fun ξ : Space ↦ 𝓤 w ((2 * Real.pi) • ξ)) =ᵐ[volume]
      fun ξ ↦ (c₃ : ℂ) * T (w.toLp 2) ξ := by
  change _ =ᵐ[volume] fun ξ ↦ (c₃ : ℂ) * (𝓕 (w.toLp 2) : L²) ξ
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 w : S).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hξ
  rw [unitaryAngularFourier_apply, angularFourier, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, hξ, SchwartzMap.fourier_coe]

/-- The stage-wide cost of the separated contributions for the displacement,
time derivative and source. The three exterior kernels may use the same
transition symbol, with the derivative budget chosen at the active stage. -/
theorem annularTransitionExterior_reweight {S₀ : Set Space} (hS : IsCompact S₀)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n d : ℕ} (hd : n + 10 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ},
      levels.card = n → 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ j ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w dw U : Space → ℂ}, Measurable w → Measurable dw → Measurable U →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      let E := annularTransitionExterior H K₀ C₀ q
      MemLp (E w) 2 volume ∧ MemLp (E dw) 2 volume ∧ MemLp (E U) 2 volume ∧
      Real.exp (-F) * (norm₂ (E w) + norm₂ (E dw) + norm₂ (E U)) ≤
        2 * D * B * H ^ (3 : ℕ) *
          (annularTailX levels K Δ F₀ C H w dw + annularTailY levels K Δ F₀ C H U) := by
  obtain ⟨D, hD, hE⟩ := memLp_annularTransitionExterior hS hK₀ hC₀
    (s := 0) (t := 0) (m := n + 5) (d := d) (by omega)
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F C levels K Δ hn hH hsmall hB hF hΔ q hq hqd hqs hder w dw U hw hdw hU hw₂ hdw₂ hU₂ E
  obtain ⟨hw₀, hdw₀, hU₀, htail⟩ := annular_tail_reweight 3 hH hsmall hF hΔ hw₂ hdw₂ hU₂
  have hpoint (ξ : Space) : ‖w ξ‖ ≤ ‖japaneseBracket ξ • w ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  have hwL : MemLp w 2 volume := hw₀.mono hw.aestronglyMeasurable (.of_forall hpoint)
  have hwN : norm₂ w ≤ norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) := by
    have hl := lpNorm_mono_real hw₀.norm hpoint (p := 2) (μ := volume)
    rwa [lpNorm_norm hw₀.aestronglyMeasurable] at hl
  have hbound {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
      MemLp (E v) 2 volume ∧ norm₂ (E v) ≤ D * B * H ^ (n + 5) * norm₂ v := by
    simpa only [E, Nat.cast_zero, neg_zero, zpow_zero, pow_zero, one_smul] using
      hE hH hB hq hqd hqs hder hv (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hv₂)
  obtain ⟨hwE, hwEN⟩ := hbound hw hwL
  obtain ⟨hdwE, hdwEN⟩ := hbound hdw hdw₀
  obtain ⟨hUE, hUEN⟩ := hbound hU hU₀
  have hscale : 0 ≤ D * B * H ^ (n + 5) := mul_nonneg (mul_nonneg hD hB) (pow_nonneg hH.le _)
  have hsum := add_le_add (add_le_add
    (hwEN.trans (mul_le_mul_of_nonneg_left hwN hscale)) hdwEN) hUEN
  rw [← mul_add, ← mul_add] at hsum
  rw [hn, show n + 2 + 3 = n + 5 by omega] at htail
  refine ⟨hwE, hdwE, hUE, ?_⟩
  calc
    _ ≤ Real.exp (-F) * (D * B * H ^ (n + 5) * annularTailMass w dw U) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (D * B) * (Real.exp (-F) * H ^ (n + 5) * annularTailMass w dw U) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left htail (mul_nonneg hD hB)).trans_eq (by ring)


private theorem levelGap_scalarSlice_deriv {f : CT → ℂ} (hf : Differentiable ℝ f)
    (a : ℝ) (y : Space) (i : Fin 3) :
    fderiv ℝ (f ∘ scalarSliceMap a) y (EuclideanSpace.single i 1) =
      fderiv ℝ f (scalarSliceMap a y) (scalarSpatialDirection i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let L := (0 : Space →L[ℝ] ℝ).prod e.toContinuousLinearMap
  have hs : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk e.hasFDerivAt
  have hd : L (EuclideanSpace.single i 1) = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  rw [((hf _).hasFDerivAt.comp y hs).fderiv, ContinuousLinearMap.comp_apply, hd]

private theorem levelPhysicalCoordinates_scalarSliceMap (a : ℝ) (y : Space) :
    levelPhysicalCoordinates (scalarSliceMap a y) = (a, y) := rfl

/-- The divergence of the physical metric equals the Schwartz divergence on
each smooth slice written as a constant background plus a symmetric perturbation. -/
theorem positiveMetricDivergence_eq_physical_slice
    {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (v : S)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ)) (y : Space) :
    positiveMetricDivergence g₀ g₁ v y =
      (scalarDivergenceOperator (E := ℝ) (fun i j ↦ g i j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℂ) := by
  let e := levelPhysicalCoordinates
  let f : CT → ℂ := fun x ↦ (w (e x) : ℂ)
  let G := fun i j ↦ g i j ∘ e
  let F (i : Fin 3) := ∑ j, G i j • fun x ↦ fderiv ℝ f x (scalarSpatialDirection j)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hw.comp e.contDiff)
  have hG i j : ContDiff ℝ ∞ (G i j) := (hg i j).comp e.contDiff
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hF i : Differentiable ℝ (F i) :=
    Differentiable.sum fun j _ ↦ ((hG i j).differentiable (by simp)).smul
      ((hdf.clm_apply (contDiff_const (c := scalarSpatialDirection j))).differentiable (by simp))
  have hvf : (v : Space → ℂ) = f ∘ scalarSliceMap a := by
    funext x
    exact hv x
  have hd (j : Fin 3) (x : Space) :
      metricCoordDeriv j v x = fderiv ℝ f (scalarSliceMap a x) (scalarSpatialDirection j) := by
    rw [metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, hvf]
    exact levelGap_scalarSlice_deriv (hf.differentiable (by simp)) a x j
  let W (i j : Fin 3) := g₀ i j • metricCoordDeriv j v +
    schwartzMul (g₁ i j) (metricCoordDeriv j v)
  have hWi (i : Fin 3) : ((∑ j, W i j : S) : Space → ℂ) = F i ∘ scalarSliceMap a := by
    funext x
    simp only [W, F, G, Function.comp_apply, Finset.sum_apply, sum_apply, add_apply,
      smul_apply, Pi.smul_apply', schwartzMul_apply, smul_eq_mul, e,
      levelPhysicalCoordinates_scalarSliceMap, ← add_mul, ← hg₁, Complex.real_smul, hd]
  have hwi (i : Fin 3) :
      (∑ j, metricCoordDeriv i (W i j)) y =
        fderiv ℝ (F i) (scalarSliceMap a y) (scalarSpatialDirection i) := by
    have hsum : ∑ j, metricCoordDeriv i (W i j) = metricCoordDeriv i (∑ j, W i j) := by
      unfold metricCoordDeriv
      exact (map_sum (lineDerivOpCLM ℂ S (EuclideanSpace.single i (1 : ℝ))) _ _).symm
    rw [hsum, metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, hWi]
    exact levelGap_scalarSlice_deriv (hF i) a y i
  have hm : positiveMetricDivergence g₀ g₁ v = -(∑ i, ∑ j, metricCoordDeriv i (W i j)) := by
    rw [positiveMetricDivergence_eq_sum_of_symmetric _ _ _ hsym]
    have hlin (i j : Fin 3) : metricCoordDeriv i (W i j) =
        g₀ i j • metricCoordDeriv i (metricCoordDeriv j v) +
          metricCoordDeriv i (schwartzMul (g₁ i j) (metricCoordDeriv j v)) := by
      let D := lineDerivOpCLM ℂ S (EuclideanSpace.single i (1 : ℝ))
      change D _ = _
      simp only [W, map_add, map_smul]
      rfl
    simp only [hlin, neg_smul, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_add]
  rw [hm]
  have hreal := congrFun (scalarDivergence_level_ofReal hG (hw.comp e.contDiff)) (scalarSliceMap a y)
  change scalarDivergenceOperator G f (scalarSliceMap a y) =
    ((scalarDivergenceOperator (E := ℝ) G (w ∘ e) (scalarSliceMap a y) : ℝ) : ℂ) at hreal
  change _ = ((scalarDivergenceOperator (E := ℝ) G (w ∘ e) (scalarSliceMap a y) : ℝ) : ℂ)
  rw [← hreal, neg_apply, sum_apply]
  simp only [hwi, scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, F]

/-- The actual spatial Weyl action and the quarter-divergence multiplication
term give the physical evolution with the prescribed source. -/
theorem physical_level_gap_evolution_weyl_slice
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (v : S)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ)) (y : Space) :
    let e := levelPhysicalCoordinates
    let x := scalarSliceMap a y
    let H := sourceScheduleScale h δ a
    let D := scalarTransport (E := ℝ) (fun j ↦ B j ∘ e)
    let Z₁ := fun x : CT ↦ (sourceScheduleScale h δ x.1)⁻¹ * w (e x)
    let Z₂ := D (w ∘ e)
    (D Z₁ x, D Z₂ x) =
      (H⁻¹ * Z₂ x, -(annularPhysicalWeylMetric g₀ g₁ v y).re - H⁻¹ ^ 2 * V₀ a * w (a, y)) +
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
      (0, physicalLevelOperator B g V b w (a, y)) := by
  intro e x H D Z₁ Z₂
  have he : e x = (a, y) := levelPhysicalCoordinates_scalarSliceMap a y
  have hM : (annularPhysicalWeylMetric g₀ g₁ v y).re =
      scalarDivergenceOperator (fun i j ↦ g i j ∘ e) (w ∘ e) x -
        (annularPhysicalMetricCorrection g₁ y).re * w (a, y) := by
    rw [annularPhysicalWeylMetric_apply, positiveMetricDivergence_eq_physical_slice hg hw a
      g₀ g₁ v hsym hg₁ hv, hv]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rfl
  rw [hM]
  have hp := physical_level_gap_evolution (g := g) (V := V) (b := b) (δ := δ)
    hh hB hw V₀ (fun z ↦ (annularPhysicalMetricCorrection g₁ z.2).re) x
  dsimp only at hp
  rw [show levelPhysicalCoordinates x = (a, y) from he] at hp
  exact hp


/-- The Weyl action of the annular Hill generator on Schwartz slices in
displacement and unscaled velocity variables. -/
def annularPhysicalHillAction (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → S) (z : S × S) : S × S :=
  (z.2, (-(H : ℂ) ^ 2) • annularPhysicalWeylMetric g₀ g₁ z.1 - (V₀ : ℂ) • z.1)

private theorem unitaryAngularFourier_smul_apply (c : ℂ) (v : S) (ξ : Space) :
    𝓤 (c • v) ξ = c * 𝓤 v ξ := by
  simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
  ring

private theorem unitaryAngularFourier_sub_apply (v w : S) (ξ : Space) :
    𝓤 (v - w) ξ = 𝓤 v ξ - 𝓤 w ξ := by
  simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_sub, sub_apply, mul_sub]

/-- The generator's lower row has the scaled metric at the actual midpoint
and the constant principal potential. The normalization belongs to the
continuous part of the metric kernel. -/
theorem fourier_annularPhysicalHillAction_snd (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → S) (z : S × S) (ξ : Space) :
    𝓤 (annularPhysicalHillAction H V₀ g₀ g₁ z).2 ξ =
      -(∑ i : Fin 3, ∑ j : Fin 3, g₀ i j * (H * ξ i : ℝ) * (H * ξ j : ℝ) + (V₀ : ℂ)) *
        𝓤 z.1 ξ -
      ∑ i : Fin 3, ∑ j : Fin 3, (c₃ : ℂ) * ∫ q : Space,
        (H * (ξ - (1 / 2 : ℝ) • q) i : ℝ) * (H * (ξ - (1 / 2 : ℝ) • q) j : ℝ) *
          𝓤 (g₁ i j) q * 𝓤 z.1 (ξ - q) := by
  simp only [annularPhysicalHillAction, unitaryAngularFourier_sub_apply,
    unitaryAngularFourier_smul_apply, fourier_annularPhysicalWeylMetric, Complex.ofReal_mul]
  have hc (c : ℂ) (f : Fin 3 → Fin 3 → ℂ) :
      (∑ i : Fin 3, ∑ j : Fin 3, c * f i j) = c * ∑ i : Fin 3, ∑ j : Fin 3, f i j := by
    simp only [Finset.mul_sum]
  have hm : (∑ i : Fin 3, ∑ j : Fin 3, g₀ i j * ((H : ℂ) * (ξ i : ℂ)) *
      ((H : ℂ) * (ξ j : ℂ))) = (H : ℂ) ^ 2 *
        ∑ i : Fin 3, ∑ j : Fin 3, g₀ i j * (ξ i : ℂ) * (ξ j : ℂ) := by
    rw [← hc]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hm]
  have hi (i j : Fin 3) : (c₃ : ℂ) * (∫ q : Space,
        ((H : ℂ) * ((ξ - (1 / 2 : ℝ) • q) i : ℂ)) *
        ((H : ℂ) * ((ξ - (1 / 2 : ℝ) • q) j : ℂ)) * 𝓤 (g₁ i j) q * 𝓤 z.1 (ξ - q)) =
      (H : ℂ) ^ 2 * ((c₃ : ℂ) * ∫ q : Space,
        ((ξ - (1 / 2 : ℝ) • q) i : ℂ) * ((ξ - (1 / 2 : ℝ) • q) j : ℂ) *
          𝓤 (g₁ i j) q * 𝓤 z.1 (ξ - q)) := by
    rw [mul_left_comm ((H : ℂ) ^ 2)]
    apply congrArg ((c₃ : ℂ) * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    ring
  simp_rw [hi]
  rw [hc ((H : ℂ) ^ 2)]
  ring


/-- An integrable shift envelope gives the exact projection insertion almost
everywhere and bounds the localized part by the projected spatial norm. -/
theorem annularTransition_projection_and_local_bound
    {H K C : ℝ} {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hqband : ∀ y z, z ∉ annularBand H K C → q y z = 0)
    (hA : ∀ᵐ ζ ∂(volume : Measure Space), ∀ z, ‖windowSpatialFourier q ζ z‖ ≤ A ζ)
    (hAi : Integrable A) (v : L²) :
    let Q := weylFourierOp volume (windowSpatialFourier q)
    let P := enlargedThresholdProjection C H K
    Q (T v) =ᵐ[volume] Q (T (P v)) + annularTransitionExterior H K C q (T v) ∧
      MemLp (Q (T (P v))) 2 volume ∧
      norm₂ (Q (T (P v))) ≤ (∫ ζ, A ζ) * ‖P v‖ := by
  intro Q P
  have hm := measurable_window_spatial_fourier hq
  obtain ⟨hi, _, _⟩ := memLp_weylFourierOp_of_norm_le hm hA hAi (Lp.memLp (T v))
  obtain ⟨_, hp, hpn⟩ := memLp_weylFourierOp_of_norm_le hm hA hAi (Lp.memLp (T (P v)))
  refine ⟨?_, hp, ?_⟩
  · filter_upwards [hi] with ξ hξ
    have hs := (volume : Measure Space).measurePreserving_sub_left ξ
    have hi' := hs.integrable_comp_of_integrable hξ
    have he (η : Space) : ξ - (1 / 2 : ℝ) • (ξ - η) = (1 / 2 : ℝ) • (ξ + η) := by
      module
    change Integrable (fun η ↦ windowSpatialFourier q (ξ - η) (ξ - (1 / 2 : ℝ) • (ξ - η)) *
      T v (ξ - (ξ - η))) at hi'
    simp only [sub_sub_cancel, he] at hi'
    exact weylFourierOp_eq_enlargedThresholdProjection_add_exterior H K C hqband v ξ hi'
  · have hn : norm₂ (T (P v)) = ‖P v‖ := by
      rw [← (Lp.fourierTransformₗᵢ Space ℂ).norm_map (P v)]
      exact (Lp.norm_def _).symm
    exact hpn.trans_eq (congrArg ((∫ ζ, A ζ) * ·) hn)


/-- The spatial half-density transport at fixed time, including its
half-divergence multiplier. -/
def annularPhysicalDrift (B : Fin 3 → CT → ℝ) (u : CT → ℝ) (x : CT) : ℝ :=
  (∑ i, B i x * fderiv ℝ u x (scalarSpatialDirection i)) +
    ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) * u x

private theorem hasDerivAt_slice_of_transport
    {B : Fin 3 → CT → ℝ} {u : CT → ℝ} {x : CT}
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun t ↦ u (t, x.2))
      (scalarTransport B u x - annularPhysicalDrift B u x) x.1 := by
  have hc : HasDerivAt (fun t ↦ (t, x.2)) (1, 0) x.1 := by
    simpa only [id_eq] using HasDerivAt.prodMk (hasDerivAt_id x.1) (hasDerivAt_const x.1 x.2)
  have hd := hu.hasFDerivAt.comp_hasDerivAt x.1 hc
  rw [scalarTransport_apply hB hu, annularPhysicalDrift]
  have he : fderiv ℝ u x (1, 0) + (∑ i, B i x • fderiv ℝ u x (scalarSpatialDirection i)) +
      ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) • u x -
      ((∑ i, B i x * fderiv ℝ u x (scalarSpatialDirection i)) +
        ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) * u x) =
      fderiv ℝ u x (1, 0) := by simp only [smul_eq_mul, add_assoc, add_sub_cancel_right]
  rw [he]
  exact hd

/-- At fixed spatial position the ordinary time derivative is the physical
transport evolution with the spatial half-density drift subtracted in both rows. -/
theorem hasDerivAt_physical_level_gap_evolution
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (V₀ : ℝ → ℝ) (q : ST → ℝ) (x : CT) :
    let e := levelPhysicalCoordinates
    let B' := fun j ↦ B j ∘ e
    let Z₁ := fun y : CT ↦ (sourceScheduleScale h δ y.1)⁻¹ * w (e y)
    let Z₂ := scalarTransport B' (w ∘ e)
    let H := sourceScheduleScale h δ x.1
    let W := V (e x) - H⁻¹ ^ 2 * V₀ x.1
    let M := scalarDivergenceOperator (E := ℝ) (fun j k ↦ g j k ∘ e)
    HasDerivAt (fun t ↦ (Z₁ (t, x.2), Z₂ (t, x.2)))
      ((H⁻¹ * Z₂ x, -(M (w ∘ e) x - q (e x) * w (e x)) -
        H⁻¹ ^ 2 * V₀ x.1 * w (e x)) +
        annularPhysicalRemainder δ b H W (q (e x)) (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (e x)) -
        (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)) x.1 := by
  intro e B' Z₁ Z₂ H W M
  have hBd (j : Fin 3) : ContDiff ℝ ∞ (B' j) := (hB j).comp e.contDiff
  have hwd : ContDiff ℝ ∞ (w ∘ e) := hw.comp e.contDiff
  have hZ₂ := (contDiff_levelGap_transport hBd hwd).differentiable (by simp) x
  have hs := (hasDerivAt_inv_sourceScheduleScale h δ x.1).differentiableAt
  have hZ₁ : DifferentiableAt ℝ Z₁ x :=
    (hs.comp x differentiableAt_fst).mul (hwd.differentiable (by simp) x)
  have hB' := fun i ↦ (hBd i).differentiable (by simp) x
  have hz₁ := hasDerivAt_slice_of_transport hB' hZ₁
  have hz₂ := hasDerivAt_slice_of_transport hB' hZ₂
  have hz := HasDerivAt.prodMk hz₁ hz₂
  have he := physical_level_gap_evolution (g := g) (V := V) (b := b) (δ := δ) hh hB hw V₀ q x
  change (scalarTransport B' Z₁ x, scalarTransport B' Z₂ x) = _ at he
  change HasDerivAt _ (((scalarTransport B' Z₁ x, scalarTransport B' Z₂ x) : ℝ × ℝ) -
    (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)) x.1 at hz
  rw [he] at hz
  exact hz


private theorem annularPhysicalWeylMetric_smul (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → S) (c : ℂ) (v : S) :
    annularPhysicalWeylMetric g₀ g₁ (c • v) = c • annularPhysicalWeylMetric g₀ g₁ v := by
  have hd (i : Fin 3) (u : S) : metricCoordDeriv i (c • u) = c • metricCoordDeriv i u :=
    map_smul (lineDerivOpCLM ℂ S (EuclideanSpace.single i (1 : ℝ))) c u
  have hm (u w : S) : schwartzMul u (c • w) = c • schwartzMul u w := by
    ext y
    simp only [schwartzMul_apply, smul_apply, smul_eq_mul]
    ring
  have hc (r : ℂ) (u : S) : r • (c • u) = c • (r • u) := smul_comm r c u
  simp only [annularPhysicalWeylMetric, positiveMetricDivergence, positiveMetricCorrection,
    metricDivergenceEntry, hd, hm, hc, ← smul_add, ← smul_sub, ← Finset.smul_sum]

/-- Dividing the generator action by the physical scale recovers the
principal metric and potential on the original displacement. -/
theorem invScale_smul_annularPhysicalHillAction (H V₀ : ℝ) (hH : H ≠ 0)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (v z₂ : S) :
    ((H⁻¹ : ℝ) : ℂ) •
        annularPhysicalHillAction H V₀ g₀ g₁ ((((H⁻¹ : ℝ) : ℂ) • v), z₂) =
      ((((H⁻¹ : ℝ) : ℂ) • z₂), -annularPhysicalWeylMetric g₀ g₁ v -
        (((H⁻¹ ^ 2 : ℝ) * V₀ : ℝ) : ℂ) • v) := by
  have hc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hs : (H : ℂ)⁻¹ * (-(H : ℂ) ^ 2 * (H : ℂ)⁻¹) = -1 := by
    field_simp
  apply Prod.ext
  · rfl
  · change ((H⁻¹ : ℝ) : ℂ) •
      ((-(H : ℂ) ^ 2) • annularPhysicalWeylMetric g₀ g₁ (((H⁻¹ : ℝ) : ℂ) • v) -
        (V₀ : ℂ) • (((H⁻¹ : ℝ) : ℂ) • v)) = _
    simp only [annularPhysicalWeylMetric_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_pow, smul_sub, smul_smul, hs, neg_one_smul]
    congr 1
    congr 1
    ring

/-- On a slice the physical transport system has the actual annular Hill
action divided by the scale, the bounded multiplication remainder, and the
unmodified physical scalar source. -/
theorem physical_level_gap_evolution_hill_slice
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (v z₂ : S)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ))
    (y : Space)
    (hz₂ : z₂ y = (scalarTransport
      (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates)
        (scalarSliceMap a y) : ℝ)) :
    let e := levelPhysicalCoordinates
    let x := scalarSliceMap a y
    let H := sourceScheduleScale h δ a
    let D := scalarTransport (E := ℝ) (fun j ↦ B j ∘ e)
    let Z₁ := fun x : CT ↦ (sourceScheduleScale h δ x.1)⁻¹ * w (e x)
    let Z₂ := D (w ∘ e)
    let P := ((H⁻¹ : ℝ) : ℂ) • annularPhysicalHillAction H (V₀ a) g₀ g₁
      ((((H⁻¹ : ℝ) : ℂ) • v), z₂)
    (D Z₁ x, D Z₂ x) =
      ((P.1 y).re, (P.2 y).re) +
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
      (0, physicalLevelOperator B g V b w (a, y)) := by
  intro e x H D Z₁ Z₂ P
  have hH : H ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hP := invScale_smul_annularPhysicalHillAction H (V₀ a) hH g₀ g₁ v z₂
  have he := physical_level_gap_evolution_weyl_slice (V := V) (b := b) (δ := δ)
    hh hB hg hw V₀ a g₀ g₁ v hsym hg₁ hv y
  dsimp only at he
  dsimp only [P]
  rw [hP]
  change _ = (((((H⁻¹ : ℝ) : ℂ) • z₂) y).re,
      ((-annularPhysicalWeylMetric g₀ g₁ v - (((H⁻¹ ^ 2 : ℝ) * V₀ a : ℝ) : ℂ) • v) y).re) + _ + _
  simp only [smul_apply, smul_eq_mul, sub_apply, neg_apply, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz₂, hv]
  exact he


/-- The physical remainder is bounded on spatial L² by the same coefficient
bound as on each fibre. -/
theorem memLp_annularPhysicalRemainder {δ b H M Q : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    {W q : Space → ℝ} (hW : Measurable W) (hq : Measurable q)
    (hWM : ∀ y, |W y| ≤ M) (hqQ : ∀ y, |q y| ≤ Q)
    {z : Space → ℝ × ℝ} (hz : MemLp z 2 volume) :
    let f := fun y ↦ annularPhysicalRemainder δ b H (W y) (q y) (z y)
    let B := max |δ| (2 * |b| + b ^ 2 + M + Q)
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ B * lpNorm z 2 volume := by
  intro f B
  have hf : AEStronglyMeasurable f volume := by
    have hz₁ := continuous_fst.comp_aestronglyMeasurable hz.aestronglyMeasurable
    have hz₂ := continuous_snd.comp_aestronglyMeasurable hz.aestronglyMeasurable
    have hcoef : AEStronglyMeasurable (fun y ↦ H * (b ^ 2 + W y + q y)) volume :=
      (measurable_const.mul ((measurable_const.add hW).add hq)).aestronglyMeasurable
    exact (aestronglyMeasurable_const.mul hz₁).prodMk
      ((aestronglyMeasurable_const.mul hz₂).sub (hcoef.mul hz₁))
  have hB : 0 ≤ B := (abs_nonneg δ).trans (le_max_left _ _)
  have hpt (y : Space) : ‖f y‖ ≤ B * ‖z y‖ :=
    norm_annularPhysicalRemainder_le hH hH₁ (hWM y) (hqQ y) (z y)
  have hg := hz.norm.const_smul B
  have hh : ∀ y, ‖f y‖ ≤ ‖(B • fun x ↦ ‖z x‖) y‖ := by
    intro y
    simpa only [Pi.smul_apply, norm_smul, norm_norm, Real.norm_of_nonneg hB] using hpt y
  refine ⟨hg.mono hf (.of_forall hh), ?_⟩
  have hn := lpNorm_mono_real hg hpt
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB,
    lpNorm_norm hz.aestronglyMeasurable] at hn
  exact hn


/-- A compact transition symbol with four bounded spatial derivatives has
the exact projection split and a uniform localized operator bound. -/
theorem annularTransition_projection_of_compact_support
    {S₀ : Set Space} (hS : IsCompact S₀) {H K C J : ℝ} {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q))
    (hband : ∀ y z, z ∉ annularBand H K C → q y z = 0)
    (hs : ∀ z, tsupport (fun y ↦ q y z) ⊆ S₀)
    (hqd : ∀ z, ContDiff ℝ (4 : ℕ) (fun y ↦ q y z))
    (hJ : ∀ j ≤ 4, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ J) (v : L²) :
    let Q := weylFourierOp volume (windowSpatialFourier q)
    let P := enlargedThresholdProjection C H K
    Q (T v) =ᵐ[volume] Q (T (P v)) + annularTransitionExterior H K C q (T v) ∧
      MemLp (Q (T (P v))) 2 volume ∧
      norm₂ (Q (T (P v))) ≤
        (compactFourierDecayConstant 2 S₀ * J *
          ∫ ζ : Space, japaneseBracket ζ ^ (-4 : ℤ)) * ‖P v‖ := by
  intro Q P
  let A (ζ : Space) := (compactFourierDecayConstant 2 S₀ * J) * japaneseBracket ζ ^ (-4 : ℤ)
  have hA : ∀ᵐ ζ ∂(volume : Measure Space), ∀ z, ‖windowSpatialFourier q ζ z‖ ≤ A ζ :=
    .of_forall fun ζ z ↦ norm_fourier_le_compact_derivative_bound (n := 2) hS
      (by simpa only [show 2 * 2 = (4 : ℕ) by decide] using hqd z) (hs z)
      (fun j hj x ↦ hJ j hj x z) ζ
  have hAi : Integrable A :=
    integrable_japaneseBracket_neg_four.const_mul (compactFourierDecayConstant 2 S₀ * J)
  obtain ⟨heq, hmem, hnorm⟩ := annularTransition_projection_and_local_bound hq hband hA hAi v
  refine ⟨heq, hmem, ?_⟩
  simpa only [A, integral_const_mul] using hnorm

end NLW

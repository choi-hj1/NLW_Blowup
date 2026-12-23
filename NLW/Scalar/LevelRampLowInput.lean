module

public import NLW.Scalar.LevelTimeCutoff
public import NLW.Scalar.LevelPhysicalCutoff
public import NLW.Scalar.LevelCutoffOperatorBounds

import NLW.Scalar.WeightedProduct
import NLW.Scalar.FourierField

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Low-frequency inputs to the level ramp commutator -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

/-- The low-frequency projection on a frozen time slice. -/
@[expose] def levelTimeLowInput (H : ℝ) (u : Space → ℂ) : Space → ℂ :=
  {η : Space | H * japaneseBracket η < 1}.indicator u

/-- The low and high slice projections sum to the input, including at the threshold. -/
theorem levelTimeLowInput_add_highInput (H : ℝ) (u : Space → ℂ) :
    levelTimeLowInput H u + levelTimeHighInput H u = u := by
  funext η
  by_cases h : H * japaneseBracket η < 1
  · simp [levelTimeLowInput, levelTimeHighInput, h, not_le_of_gt h]
  · simp [levelTimeLowInput, levelTimeHighInput, h, le_of_not_gt h]

/-- A multiplier which is flat below the transition cancels the identity on the low input. -/
theorem levelTimeLowInput_mul_flat {H : ℝ} {p : Space → ℂ}
    (hp : ∀ η, H * japaneseBracket η < 1 → p η = 1) (u : Space → ℂ) :
    (fun η ↦ levelTimeLowInput H u η - p η * levelTimeLowInput H u η) = 0 := by
  funext η
  by_cases h : H * japaneseBracket η < 1
  · simp [hp η h]
  · simp [levelTimeLowInput, h]

/-- The differentiated exterior multiplier has zero action on the same frozen low input. -/
theorem levelTimeLowInput_mul_zero {H : ℝ} {p : Space → ℂ}
    (hp : ∀ η, H * japaneseBracket η < 1 → p η = 0) (u : Space → ℂ) :
    (fun η ↦ p η * levelTimeLowInput H u η) = 0 := by
  funext η
  by_cases h : H * japaneseBracket η < 1
  · simp [hp η h]
  · simp [levelTimeLowInput, h]

/-- If the symbol is supported in the transition annulus, its low-input Weyl action gains
the prescribed power of the scale in spatial L². The output order can be one for the drift. -/
theorem memLp_low_input_level_weyl {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C))
    {t m d : ℕ} (hd : t + m + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ {b : Space → Space → ℂ}, Measurable (Function.uncurry b) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ b y z)) →
      (∀ z, tsupport (fun y ↦ b y z) ⊆ S) →
      (∀ y z, z ∉ annularBand H K C → b y z = 0) →
      (∀ l ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ l (fun x ↦ b x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {u : Space → ℂ}, Measurable u → MemLp u 2 volume →
      let v := fun ξ ↦ japaneseBracket ξ ^ t •
        weylFourierOp volume (windowSpatialFourier b) (levelTimeLowInput H u) ξ
      MemLp v 2 volume ∧ norm₂ v ≤ D * B * H ^ m * norm₂ u := by
  obtain ⟨D, hD, htail⟩ := memLp_localizedWeylFourierKernel (s := 0) (t := t)
    (m := m) hS hK hC (by simpa only [zero_add] using hd)
  refine ⟨D, hD, ?_⟩
  intro H B hH hB b hb hs hc ha hbnd u hu hu₂ v
  let E := {η : Space | H * japaneseBracket η < 1}
  let midpoint (ξ η : Space) := (1 / 2 : ℝ) • (ξ + η)
  let χ (ξ η : Space) := (E.indicator (fun _ ↦ (1 : ℂ)) η) *
    (annularBand H K C).indicator (fun _ ↦ (1 : ℂ)) (midpoint ξ η)
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  have hmid : Measurable (Function.uncurry midpoint) :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable.comp (measurable_fst.add measurable_snd)
  have hχ : Measurable (Function.uncurry χ) :=
    ((measurable_const.indicator hE).comp measurable_snd).mul
      ((measurable_const.indicator (measurableSet_annularBand H K C)).comp hmid)
  have hχ₁ (ξ η : Space) : ‖χ ξ η‖ ≤ 1 := by
    by_cases he : η ∈ E <;> by_cases hz : midpoint ξ η ∈ annularBand H K C <;>
      simp [χ, he, hz]
  have hsep (ξ η : Space) (h : χ ξ η ≠ 0) : AnnularlySeparated H K C ξ η := by
    have he : η ∈ E := by
      by_contra he
      exact h (by simp only [χ, indicator_of_notMem he, zero_mul])
    have hz : midpoint ξ η ∈ annularBand H K C := by
      by_contra hz
      exact h (by simp only [χ, indicator_of_notMem hz, mul_zero])
    exact Or.inr (Or.inr ⟨hz, Or.inr fun he' ↦ (not_lt_of_ge (hgap.trans he'.1)) he⟩)
  obtain ⟨_, hm, hn⟩ := htail hH hB hχ hχ₁ hsep hb hs hc hbnd hu
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hu₂)
  have hkernel (ξ η : Space) :
      localizedWeylFourierKernel χ b ξ η * u η =
        windowSpatialFourier b (ξ - η) (midpoint ξ η) * levelTimeLowInput H u η := by
    change _ = _ * E.indicator u η
    by_cases he : η ∈ E
    · by_cases hz : midpoint ξ η ∈ annularBand H K C
      · simp only [localizedWeylFourierKernel, χ, indicator_of_mem he, indicator_of_mem hz,
          mul_one, one_mul, midpoint]
      · have hz' : (fun y ↦ b y (midpoint ξ η)) = 0 := funext fun y ↦ ha y _ hz
        have hw : windowSpatialFourier b (ξ - η) (midpoint ξ η) = 0 := by
          rw [windowSpatialFourier, hz']
          simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
        simp only [localizedWeylFourierKernel, χ, indicator_of_notMem hz, mul_zero, zero_mul, hw]
    · simp only [localizedWeylFourierKernel, χ, indicator_of_notMem he, zero_mul, mul_zero]
  have heq : (fun ξ ↦ japaneseBracket ξ ^ t • ∫ η, localizedWeylFourierKernel χ b ξ η * u η) = v := by
    funext ξ
    change _ = japaneseBracket ξ ^ t •
      weylFourierOp volume (windowSpatialFourier b) (levelTimeLowInput H u) ξ
    rw [weylFourierOp_eq_integral_midpoint]
    exact congrArg (_ • ·) (integral_congr_ae (.of_forall (hkernel ξ)))
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul, heq] at hm hn
  exact ⟨hm, hn⟩

/-- The exact ramp commutator for the properly supported midpoint high cutoff, with its time
derivative expanded before selecting either slice input. -/
theorem scalarShiftedOperator_ramp_midpoint_commutator
    {r A R lo hi c e : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → CT → ℝ} {V : CT → ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (he : 0 < e)
    (hEll : ∀ (z : ST) (ξ : Space), e * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (x : CT) :
    let θ := levelRamp A R
    let u := levelMidpointHighCutoff r H g lo hi w ∘ levelPhysicalCoordinates
    let g' := fun i j ↦ g i j ∘ levelPhysicalCoordinates
    let pDot := levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)
    scalarShiftedOperator B g' V c (fun y ↦ θ y.1 • u y) x -
      θ x.1 • scalarShiftedOperator B g' V c u x =
      (2 * deriv θ x.1) •
        (levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
          (levelPhysicalCoordinates x) -
          physicalLevelKernelTest (physicalLevelWeylKernel (levelMidpointDiagonal r) pDot) w
            (levelPhysicalCoordinates x) +
          (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j) u x) + c • u x) +
        deriv (deriv θ) x.1 • u x := by
  intro θ u g' pDot
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg he hEll hlo hhi
  have hu : ContDiff ℝ ∞ u :=
    (hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)).comp levelPhysicalCoordinates.contDiff
  have hd := hasDerivAt_levelMidpointHighCutoff_time (r := r)
    hH hHp hg he hEll hlo hhi hw hwc x.1 (levelPhysicalCoordinates x).2
  have hslice : HasDerivAt (fun a : ℝ ↦ (a, x.2)) (1, 0) x.1 :=
    HasDerivAt.prodMk (hasDerivAt_id x.1) (hasDerivAt_const x.1 x.2)
  have hx := (hu.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.1 hslice
  have htime : fderiv ℝ u x (1, 0) = _ := hx.unique hd
  rw [scalarShiftedOperator_time_commutator c hB
    (fun i j ↦ (hg i j).comp levelPhysicalCoordinates.contDiff) hu (contDiff_levelRamp A R)]
  simp only [scalarTransport, Pi.add_apply, Finset.sum_apply, htime]
  rfl

/-- The exterior and variable midpoint symbols are both one below the lower quadratic
threshold. Their time derivatives at fixed physical frequency are both zero there. -/
theorem level_midpoint_flat_below {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi a : ℝ} {x ξ : Space}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (h : H a ^ 2 * (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) < lo ^ 2) :
    physicalLevelMetricComplement H g lo hi ((a, x), ξ) = 1 ∧
      levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi) ((a, x), ξ) = 0 := by
  have hq : Continuous (fun b ↦ H b ^ 2 * (∑ i, ∑ j, g i j (b, x) * ξ i * ξ j)) :=
    (hH.pow 2).mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((hg i j).comp (continuous_id.prodMk continuous_const)).mul_const _).mul_const _)
  have hflat : (fun b ↦ physicalLevelMetricComplement H g lo hi ((b, x), ξ)) =ᶠ[𝓝 a] fun _ ↦ 1 :=
    (hq.continuousAt.eventually_lt continuousAt_const h).mono fun b hb ↦
      physicalLevelMetricComplement_eq_one (z := (b, x)) (H := H) (g := g) hlo hhi hb.le
  exact ⟨physicalLevelMetricComplement_eq_one (z := (a, x)) (H := H) (g := g) hlo hhi h.le,
    hflat.deriv_eq.trans (deriv_const a 1)⟩

/-- Above the upper quadratic threshold the compact complement and its time derivative vanish. -/
theorem level_midpoint_flat_above {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi a : ℝ} {x ξ : Space}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (h : hi ^ 2 < H a ^ 2 * (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j)) :
    physicalLevelMetricComplement H g lo hi ((a, x), ξ) = 0 ∧
      levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi) ((a, x), ξ) = 0 := by
  have hq : Continuous (fun b ↦ H b ^ 2 * (∑ i, ∑ j, g i j (b, x) * ξ i * ξ j)) :=
    (hH.pow 2).mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((hg i j).comp (continuous_id.prodMk continuous_const)).mul_const _).mul_const _)
  have hflat : (fun b ↦ physicalLevelMetricComplement H g lo hi ((b, x), ξ)) =ᶠ[𝓝 a] fun _ ↦ 0 :=
    (continuousAt_const.eventually_lt hq.continuousAt h).mono fun b hb ↦
      physicalLevelMetricComplement_eq_zero (z := (b, x)) (H := H) (g := g) hlo hhi hb.le
  exact ⟨physicalLevelMetricComplement_eq_zero (z := (a, x)) (H := H) (g := g) hlo hhi h.le,
    hflat.deriv_eq.trans (deriv_const a 0)⟩

/-- Subtracting the exterior midpoint symbol, evaluated at a spatial point outside the
coefficient perturbation, confines both symbol differences to the transition annulus. -/
theorem level_midpoint_sub_exterior_eq_zero_off_annulus
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi a K C : ℝ} (x₀ : Space)
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hlow : ∀ x ξ : Space, H a * japaneseBracket ξ < K / C →
      H a ^ 2 * (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) < lo ^ 2)
    (hhigh : ∀ x ξ : Space, C * K < H a * japaneseBracket ξ →
      hi ^ 2 < H a ^ 2 * (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j))
    (x ξ : Space) (hξ : ξ ∉ annularBand (H a) K C) :
    let p := physicalLevelMetricComplement H g lo hi
    p ((a, x), ξ) - p ((a, x₀), ξ) = 0 ∧
      levelMidpointTimeDerivative p ((a, x), ξ) -
        levelMidpointTimeDerivative p ((a, x₀), ξ) = 0 := by
  change ¬ (K / C ≤ H a * japaneseBracket ξ ∧ H a * japaneseBracket ξ ≤ C * K) at hξ
  rcases not_and_or.mp hξ with hξ | hξ
  · obtain ⟨hx, hx'⟩ := level_midpoint_flat_below hH hg hlo hhi (hlow x ξ (lt_of_not_ge hξ))
    obtain ⟨hx₀, hx₀'⟩ := level_midpoint_flat_below hH hg hlo hhi (hlow x₀ ξ (lt_of_not_ge hξ))
    simp only [hx, hx', hx₀, hx₀', sub_self, and_self]
  · obtain ⟨hx, hx'⟩ := level_midpoint_flat_above hH hg hlo hhi (hhigh x ξ (lt_of_not_ge hξ))
    obtain ⟨hx₀, hx₀'⟩ := level_midpoint_flat_above hH hg hlo hhi (hhigh x₀ ξ (lt_of_not_ge hξ))
    simp only [hx, hx', hx₀, hx₀', sub_self, and_self]

private theorem memLp_of_japaneseBracket {w : Space → ℂ} (hw : Measurable w)
    (hw₂ : MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume) :
    MemLp w 2 volume ∧ norm₂ w ≤ norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) := by
  have h (ξ : Space) : ‖w ξ‖ ≤ ‖japaneseBracket ξ • w ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  exact ⟨hw₂.norm.mono' hw.aestronglyMeasurable (.of_forall h),
    (lpNorm_mono_real hw₂.norm h).trans_eq (lpNorm_norm hw₂.aestronglyMeasurable 2)⟩

/-- A fixed constant controls the two untruncated low-input Weyl actions and the action
of the differentiated cutoff, with one spatial order on the field output. The scalar time
weight may be either neighboring stage weight, or any level above the baseline. -/
theorem weighted_level_ramp_low_input_weyl {n : ℕ} {S : Set Space} (hS : IsCompact S)
    {K₀ C₀ : ℝ} (hK : 0 < K₀) (hC : 2 ≤ C₀) (hgap : 1 ≤ K₀ / C₀) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {K Δ : ℕ → ℝ} {H F₀ F B : ℝ}, 0 < H → H ≤ Real.exp (-1) →
      F₀ ≤ F → 0 ≤ B → (∀ i ∈ Finset.Icc 1 n, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {p pDot : Space → ℂ} {b bDot : Space → Space → ℂ},
      LevelWeylSymbolBounds S H K₀ C₀ B (n + 11) p b →
      LevelWeylSymbolBounds S H K₀ C₀ B (n + 11) pDot bDot →
      ∀ {w v U : Space → ℂ}, Measurable w → Measurable v →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C₀ H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C₀ H ξ • v ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C₀ H ξ • U ξ) 2 volume →
      let q := fun f : Space → ℂ ↦ weylFourierOp volume (windowSpatialFourier b) (levelTimeLowInput H f)
      let qDot := weylFourierOp volume (windowSpatialFourier bDot) (levelTimeLowInput H w)
      let qw := fun ξ ↦ japaneseBracket ξ • q w ξ
      MemLp qw 2 volume ∧ MemLp (q v) 2 volume ∧ MemLp qDot 2 volume ∧
        Real.exp (-F) * (norm₂ qw + norm₂ (q v) + norm₂ qDot) ≤ M * B * H ^ 3 *
          (annularTailX (Finset.Icc 1 n) K Δ F₀ C₀ H w v +
            annularTailY (Finset.Icc 1 n) K Δ F₀ C₀ H U) := by
  have hC' : 1 ≤ C₀ / 2 := by linarith only [hC]
  have hgap' : 1 ≤ K₀ / (2 * (C₀ / 2)) := by
    rwa [show 2 * (C₀ / 2) = C₀ by ring]
  obtain ⟨D₀, hD₀, h₀⟩ := memLp_low_input_level_weyl (t := 0) (m := n + 5)
    (d := n + 11) hS hK hC' hgap' (by omega)
  obtain ⟨D₁, hD₁, h₁⟩ := memLp_low_input_level_weyl (t := 1) (m := n + 5)
    (d := n + 11) hS hK hC' hgap' (by omega)
  refine ⟨2 * (D₀ + D₁ + D₀), by positivity, ?_⟩
  intro K Δ H F₀ F B hH hsmall hF hB hcap p pDot b bDot hb hbDot w v U hw hv hw₂ hv₂ hU₂ q qDot qw
  obtain ⟨hW, hV, _, ht⟩ := annular_tail_reweight 3 hH hsmall hF hcap hw₂ hv₂ hU₂
  obtain ⟨hw', hwN⟩ := memLp_of_japaneseBracket hw hW
  obtain ⟨hqW, hqWN⟩ := h₁ hH hB hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hw hw'
  obtain ⟨hqV, hqVN⟩ := h₀ hH hB hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hv hV
  obtain ⟨hqD, hqDN⟩ := h₀ hH hB hbDot.measurable hbDot.smooth hbDot.spatial_support
    hbDot.frequency_support hbDot.derivative_bound hw hw'
  simp only [pow_one] at hqW hqWN
  simp only [pow_zero, one_smul] at hqV hqVN hqD hqDN
  refine ⟨hqW, hqV, hqD, ?_⟩
  have hmassW : norm₂ w ≤ annularTailMass w v U :=
    (hwN.trans (le_add_of_nonneg_right lpNorm_nonneg)).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hmassV : norm₂ v ≤ annularTailMass w v U :=
    (le_add_of_nonneg_left lpNorm_nonneg).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have htotal : norm₂ qw + norm₂ (q v) + norm₂ qDot ≤
      (D₀ + D₁ + D₀) * B * H ^ (n + 5) * annularTailMass w v U := by
    calc
      _ ≤ D₁ * B * H ^ (n + 5) * annularTailMass w v U +
          D₀ * B * H ^ (n + 5) * annularTailMass w v U +
          D₀ * B * H ^ (n + 5) * annularTailMass w v U :=
        add_le_add (add_le_add
          (hqWN.trans (mul_le_mul_of_nonneg_left hmassW (by positivity)))
          (hqVN.trans (mul_le_mul_of_nonneg_left hmassV (by positivity))))
          (hqDN.trans (mul_le_mul_of_nonneg_left hmassW (by positivity)))
      _ = _ := by ring
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [hcard, show n + 2 + 3 = n + 5 by omega] at ht
  calc
    _ ≤ Real.exp (-F) * ((D₀ + D₁ + D₀) * B * H ^ (n + 5) * annularTailMass w v U) :=
      mul_le_mul_of_nonneg_left htotal (Real.exp_pos _).le
    _ = ((D₀ + D₁ + D₀) * B) * (Real.exp (-F) * H ^ (n + 5) * annularTailMass w v U) := by ring
    _ ≤ ((D₀ + D₁ + D₀) * B) * (2 * H ^ 3 * _) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- The physical truncation error for the differentiated metric complement, on an arbitrary
spatial L² representative. Sharp frequency projections need only this spatial version. -/
theorem level_midpoint_differentiated_truncation_memLp {S : Set Space} (hS : IsCompact S)
    {r B lo hi c : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (a : ℝ) (hH₁ : H a ≤ 1) {u : Space → ℂ}
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let pDot := levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)
    let bDot := fun z ξ ↦ (pDot ((a, z), (H a)⁻¹ • ξ) : ℂ)
    (∀ z, tsupport (bDot z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (bDot z) ξ‖ ≤ B) →
    let e := fun x ↦ ∫ y,
      ((physicalLevelWeylKernel (levelMidpointDiagonal r) pDot ((a, x), y) : ℂ) -
        (physicalLevelWeylKernel (fun _ ↦ 1) pDot ((a, x), y) : ℂ)) * u y
    MemLp e 2 volume ∧ norm₂ e ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        (H a) ^ m * norm₂ u := by
  intro pDot bDot hs hb
  have hpDot : ContDiff ℝ ∞ pDot :=
    contDiff_levelMidpointTimeDerivative (contDiff_physicalLevelMetricComplement hH hg lo hi)
  have hsupp (t : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → pDot ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, hFa⟩ :=
      physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi t
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFa⟩
  have hEven (z : ST) : Function.Even (fun ξ ↦ pDot (z, ξ)) := by
    intro ξ
    exact congrArg (fun f : ℝ → ℝ ↦ deriv f z.1)
      (funext fun a' ↦ physicalLevelMetricComplement_even H g lo hi (a', z.2) ξ)
  have hχ (x : Space) : levelMidpointDiagonal r x ∈ Icc (0 : ℝ) 1 := by
    unfold levelMidpointDiagonal
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  apply physical_level_kernel_truncation_memLp hS (hHp a) hH₁ (half_pos hr) hB
    (contDiff_levelMidpointDiagonal r).continuous.measurable hχ
    (fun x hx ↦ levelMidpointDiagonal_eq_one hr hx.le)
    (integrable_physicalLevelWeyl_slice hpDot.continuous hsupp) hEven hm a
    hpDot.continuous.measurable hu hu₂ _ hs hb
  intro z
  exact (Complex.ofRealCLM.contDiff.comp
    (hpDot.comp (contDiff_const.prodMk (contDiff_id.const_smul (H a)⁻¹)))).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤))

/-- A frozen low-frequency input has an integrable Fourier profile and an inverse Fourier
representative in spatial L² whose norm is bounded by the full input norm. -/
theorem levelTimeLowInput_inverse_memLp {H : ℝ} (hH : 0 < H)
    {w : Space → ℂ} (hw₂ : MemLp w 2 volume) :
    Integrable (levelTimeLowInput H w) ∧
      Continuous (𝓕⁻ (levelTimeLowInput H w)) ∧
      MemLp (𝓕⁻ (levelTimeLowInput H w)) 2 volume ∧
      norm₂ (𝓕⁻ (levelTimeLowInput H w)) ≤ norm₂ w := by
  let E := {ξ : Space | H * japaneseBracket ξ < 1}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  have hsub : E ⊆ Metric.closedBall 0 H⁻¹ := by
    intro ξ hξ
    change H * japaneseBracket ξ < 1 at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_japaneseBracket ξ).trans (by
      rw [← one_div]
      exact (lt_div_iff₀' hH).2 hξ |>.le)
  have : IsFiniteMeasure ((volume : Measure Space).restrict E) :=
    ⟨(Measure.restrict_apply_univ E).trans_lt
      ((measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top)⟩
  have h₁ : Integrable (levelTimeLowInput H w) := by
    rw [levelTimeLowInput, integrable_indicator_iff hE]
    exact (hw₂.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have h₂ : MemLp (levelTimeLowInput H w) 2 volume := hw₂.indicator hE.nullMeasurableSet
  let u : Lp ℂ 2 (volume : Measure Space) := 𝓕⁻ h₂.toLp
  have hu : u =ᵐ[volume] 𝓕⁻ (levelTimeLowInput H w) := fourierInv_toLp_ae_eq h₁ h₂
  refine ⟨h₁, ?_, (Lp.memLp u).ae_eq hu, ?_⟩
  · rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr h₁)]
    exact (Real.Lp.fourierTransformInv _).continuous
  · have heq : norm₂ (𝓕⁻ (levelTimeLowInput H w)) = norm₂ (levelTimeLowInput H w) := by
      calc
        _ = ‖u‖ := by
          change lpNorm (𝓕⁻ (levelTimeLowInput H w)) 2 volume = ‖u‖
          rw [Lp.norm_def, ← toReal_eLpNorm, ← eLpNorm_congr_ae hu]
        _ = _ := by
          change ‖(Lp.fourierTransformₗᵢ Space ℂ).symm h₂.toLp‖ = _
          rw [(Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map, Lp.norm_toLp, toReal_eLpNorm]
    rw [heq]
    have hnorm := lpNorm_mono_real hw₂.norm (f := levelTimeLowInput H w) ?_
    · simpa only [lpNorm_norm hw₂.aestronglyMeasurable] using hnorm
    · intro ξ
      change ‖E.indicator w ξ‖ ≤ ‖w ξ‖
      by_cases hξ : ξ ∈ E <;> simp [hξ, norm_nonneg]

private theorem hasDerivAt_inverse_midpoint {S : Set Space} (hS : IsCompact S)
    {b : Space → Space → ℂ} (hb : ContDiff ℝ 1 (Function.uncurry b))
    (hs : ∀ x, tsupport (b x) ⊆ S) (x v z : Space) :
    HasDerivAt (fun t : ℝ ↦ 𝓕⁻ (b (x + t • v)) z)
      (𝓕⁻ (fun ξ ↦ fderiv ℝ (fun y ↦ b y ξ) x v) z) 0 := by
  let phase (ξ : Space) := Real.fourierChar (inner ℝ ξ z)
  let f (t : ℝ) (ξ : Space) := phase ξ • b (x + t • v) ξ
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    have hp : ContDiff ℝ 1 (fun ξ : Space ↦ (phase ξ : ℂ)) := by
      change ContDiff ℝ 1 (fun ξ : Space ↦ (Real.fourierChar (inner ℝ ξ z) : ℂ))
      simp only [Real.fourierChar_apply]
      apply Complex.contDiff_exp.comp
      have hi : ContDiff ℝ 1 (fun ξ : Space ↦ 2 * Real.pi * inner ℝ ξ z) :=
        have hinner : ContDiff ℝ 1 (fun ξ : Space ↦ inner ℝ ξ z) := by
          have heq : (fun ξ : Space ↦ inner ℝ ξ z) = (innerSL ℝ z : Space → ℝ) :=
            funext fun ξ ↦ real_inner_comm z ξ
          rw [heq]
          exact (innerSL ℝ z).contDiff
        contDiff_const.mul hinner
      exact (Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const
    have ht : ContDiff ℝ 1 (fun p : ℝ × Space ↦ (x + p.1 • v, p.2)) := by fun_prop
    exact (hp.comp contDiff_snd).mul (hb.comp ht)
  have hdf (ξ : Space) : HasDerivAt (fun t ↦ f t ξ)
      (phase ξ • fderiv ℝ (fun y ↦ b y ξ) x v) 0 := by
    have hbd : DifferentiableAt ℝ (fun y : Space ↦ b y ξ) x :=
      (hb.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
    change HasDerivAt (phase ξ • ((fun y ↦ b y ξ) ∘ (fun t : ℝ ↦ x + t • v))) _ 0
    exact (hbd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath 0) (by simp)).const_smul (phase ξ)
  have hf0 (t : ℝ) (ξ : Space) (hξ : ξ ∉ S) : f t ξ = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport
      (fun hz ↦ hξ (hs (x + t • v) hz))
    exact smul_eq_zero_of_right _ hz
  have hderiv0 (ξ : Space) (hξ : ξ ∉ S) :
      phase ξ • fderiv ℝ (fun y ↦ b y ξ) x v = 0 := by
    exact (hdf ξ).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ hf0 t ξ hξ))
  have hInt := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f) (x₀ := 0)
    univ_mem hS hS.measure_ne_top Subset.rfl hf.contDiffOn).hasDerivAt
  have heq (t : ℝ) : (∫ ξ in S, f t ξ) = 𝓕⁻ (b (x + t • v)) z := by
    rw [Real.fourierInv_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hf0 t)
  have hderiv : (∫ ξ in S, fderiv ℝ (fun t ↦ f t ξ) 0) 1 =
      𝓕⁻ (fun ξ ↦ fderiv ℝ (fun y ↦ b y ξ) x v) z := by
    have hfm : Continuous (fun ξ ↦ fderiv ℝ (fun t ↦ f t ξ) 0) := by
      have hrep (ξ : Space) :
          fderiv ℝ (fun t ↦ f t ξ) 0 =
            (fderiv ℝ (Function.uncurry f) (0, ξ)).comp
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space)) := by
        have hline : HasFDerivAt (fun t : ℝ ↦ (t, ξ))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space)) 0 :=
          (hasFDerivAt_id 0).prodMk (hasFDerivAt_const ξ 0)
        exact ((hf.differentiable (by norm_num) (0, ξ)).hasFDerivAt.comp 0 hline).fderiv
      simp_rw [hrep]
      exact ((hf.continuous_fderiv (by norm_num)).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    change (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ))
      (∫ ξ in S, fderiv ℝ (fun t ↦ f t ξ) 0) = _
    rw [← (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).integral_comp_comm
      (hfm.continuousOn.integrableOn_compact hS), Real.fourierInv_eq]
    simp only [ContinuousLinearMap.apply_apply]
    change (∫ ξ in S, deriv (fun t ↦ f t ξ) 0) = _
    simp_rw [fun ξ ↦ (hdf ξ).deriv]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hderiv0
  rw [funext heq] at hInt
  exact hInt.congr_deriv hderiv

/-- The truncation error in relative spatial coordinates. Writing the error this way
keeps the diagonal factor fixed when the output and input translate together. -/
@[expose] def levelRampTruncation (H : ℝ) (χ : Space → ℝ) (b : Space → Space → ℂ)
    (u : Space → ℂ) (x : Space) : ℂ :=
  ∫ y, levelKernelTruncation H χ b x y * u y

/-- The output directional derivative of the spatial truncation error acts on the symbol
at the midpoint and on the input. Both contributions retain the same off-diagonal power. -/
theorem hasDerivAt_levelRampTruncation {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {χ : Space → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ x, ‖x‖ < ρ → χ x = 1)
    {b : Space → Space → ℂ} (hb : ContDiff ℝ 1 (Function.uncurry b)) (v : Space)
    {m d : ℕ} (hm : m + 8 ≤ 2 * d) :
    let b' := fun x ξ ↦ fderiv ℝ (fun y ↦ b y ξ) x v
    (∀ g ∈ ({b, b'} : Set (Space → Space → ℂ)), ∀ z, ContDiff ℝ (2 * d : ℕ) (g z)) →
    (∀ g ∈ ({b, b'} : Set (Space → Space → ℂ)), ∀ z, tsupport (g z) ⊆ S) →
    (∀ g ∈ ({b, b'} : Set (Space → Space → ℂ)), ∀ k ≤ 2 * d, ∀ z ξ,
      ‖iteratedFDeriv ℝ k (g z) ξ‖ ≤ B) →
    ∀ {u u' : Space → ℂ}, Measurable u → Measurable u' →
    (∀ x, HasDerivAt (fun t : ℝ ↦ u (x + t • v)) (u' x) 0) →
    ∀ {D : ℝ}, 0 ≤ D → (∀ x, ‖u x‖ ≤ D) → (∀ x, ‖u' x‖ ≤ D) →
    ∀ x, HasDerivAt (fun t : ℝ ↦ levelRampTruncation H χ b u (x + t • v))
      (levelRampTruncation H χ b' u x + levelRampTruncation H χ b u' x) 0 := by
  intro b' hbd hbs hbb u u' hu hu' hdu D hD huB hu'B x
  let M := fun z : Space ↦
    (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3)) *
      H ^ m * japaneseBracket z ^ (-5 : ℤ)
  have hM : Integrable M := integrable_weyl_moment_majorant.const_mul _
  have hbound (g : Space → Space → ℂ) (hg : g ∈ ({b, b'} : Set (Space → Space → ℂ)))
      (y z : Space) : ‖levelKernelTruncation H χ g y (y - z)‖ ≤ M z := by
    simpa only [sub_sub_cancel] using norm_levelKernelTruncation_le hS hH hH₁ hρ hB hχ hnear
      hm (hbd g hg) (hbs g hg) (hbb g hg) y (y - z)
  have hMnonneg (z : Space) : 0 ≤ M z :=
    (norm_nonneg _).trans (hbound b (by simp) x z)
  have hb'm : Measurable (Function.uncurry b') := by
    have heq (y ξ : Space) :
        b' y ξ = fderiv ℝ (Function.uncurry b) (y, ξ) (v, 0) := by
      have hline : HasFDerivAt (fun p : Space ↦ (p, ξ))
          ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] Space)) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const ξ y)
      have h := (hb.differentiable (by norm_num) (y, ξ)).hasFDerivAt.comp y hline
      have hh := congrArg (fun f : Space →L[ℝ] ℂ ↦ f v) h.fderiv
      change (fderiv ℝ (fun p : Space ↦ b p ξ) y) v = _ at hh
      change (fderiv ℝ (fun p : Space ↦ b p ξ) y) v = _
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] using hh
    have hcont : Continuous (fun p : Space × Space ↦
        fderiv ℝ (Function.uncurry b) p (v, 0)) :=
      (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
    rw [show Function.uncurry b' = _ from funext fun p ↦ heq p.1 p.2]
    exact hcont.measurable
  let f (t : ℝ) (z : Space) :=
    levelKernelTruncation H χ b (x + t • v) (x + t • v - z) * u (x + t • v - z)
  let f' (t : ℝ) (z : Space) :=
    levelKernelTruncation H χ b' (x + t • v) (x + t • v - z) * u (x + t • v - z) +
    levelKernelTruncation H χ b (x + t • v) (x + t • v - z) * u' (x + t • v - z)
  have hkmeas {g : Space → Space → ℂ} (hg : Measurable (Function.uncurry g)) (y : Space) :
      Measurable (fun z ↦ levelKernelTruncation H χ g y (y - z)) :=
    (measurable_levelKernelTruncation hχm hg).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))
  have hfm (t : ℝ) : Measurable (f t) :=
    (hkmeas hb.continuous.measurable _).mul (hu.comp (measurable_const.sub measurable_id))
  have hf'm (t : ℝ) : Measurable (f' t) :=
    ((hkmeas hb'm _).mul (hu.comp (measurable_const.sub measurable_id))).add
      ((hkmeas hb.continuous.measurable _).mul (hu'.comp (measurable_const.sub measurable_id)))
  have hfbound (t : ℝ) (z : Space) : ‖f t z‖ ≤ M z * D := by
    rw [show f t z = _ from rfl, norm_mul]
    exact mul_le_mul (hbound b (by simp) _ _) (huB _) (norm_nonneg _) (hMnonneg _)
  have hf'bound (t : ℝ) (z : Space) : ‖f' t z‖ ≤ (2 * D) * M z := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (hbound b' (by simp) _ _) (huB _) (norm_nonneg _) (hMnonneg _))
      (mul_le_mul (hbound b (by simp) _ _) (hu'B _) (norm_nonneg _) (hMnonneg _))).trans_eq (by ring)
  have hderiv (t : ℝ) (z : Space) : HasDerivAt (fun s ↦ f s z) (f' t z) t := by
    let y := x + t • v
    have hshift (s : ℝ) : x + s • v = y + (s - t) • v := by
      dsimp only [y]
      module
    have hmid (o : Space) : (1 / 2 : ℝ) • (o + (o - z)) = o - (1 / 2 : ℝ) • z := by module
    have hshift' (s : ℝ) (p : Space) : x + s • v - p = (y - p) + (s - t) • v := by
      rw [hshift, add_sub_right_comm]
    have ht : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hk := hasDerivAt_inverse_midpoint hS hb (hbs b (by simp))
      (y - (1 / 2 : ℝ) • z) v (H⁻¹ • z)
    have hku := (hk.scomp_of_eq t ht (sub_self t).symm).const_smul ((χ z - 1) * (H ^ 3)⁻¹)
    have hdu' := (hdu (y - z)).scomp_of_eq t ht (sub_self t).symm
    convert hku.mul hdu' using 1
    · funext s
      dsimp only [Function.comp_apply, f, levelKernelTruncation]
      rw [sub_sub_cancel, hmid, hshift' s ((1 / 2 : ℝ) • z), hshift' s z]
      rfl
    · dsimp only [f', levelKernelTruncation]
      simp only [sub_sub_cancel, hmid, one_smul, Function.comp_apply, Pi.smul_apply,
        sub_self, zero_smul, add_zero, y, b']
  have hIntM (t : ℝ) : Integrable (f t) :=
    (hM.mul_const D).mono' (hfm t).aestronglyMeasurable (.of_forall (hfbound t))
  have hIntM' (t : ℝ) (g : Space → Space → ℂ) (hg : g ∈ ({b, b'} : Set (Space → Space → ℂ)))
      (hgm : Measurable (Function.uncurry g)) (j : Space → ℂ)
      (hj : Measurable j) (hjD : ∀ z, ‖j z‖ ≤ D) :
      Integrable (fun z ↦ levelKernelTruncation H χ g (x + t • v) (x + t • v - z) * j (x + t • v - z)) := by
    apply (hM.mul_const D).mono' ((hkmeas hgm _).mul (hj.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    exact .of_forall fun z ↦ by
      change ‖levelKernelTruncation H χ g _ _ * j _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hbound g hg _ _) (hjD _) (norm_nonneg _) (hMnonneg _)
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f')
    (s := univ) univ_mem (.of_forall fun t ↦ (hfm t).aestronglyMeasurable)
    (hIntM 0) (hf'm 0).aestronglyMeasurable (.of_forall fun z t _ ↦ hf'bound t z)
    (hM.const_mul (2 * D)) (.of_forall fun z t _ ↦ hderiv t z)).2
  have htranslation (g : Space → Space → ℂ) (j : Space → ℂ) (o : Space) :
      (∫ z, levelKernelTruncation H χ g o (o - z) * j (o - z)) =
        levelRampTruncation H χ g j o :=
    integral_sub_left_eq_self (fun y ↦ levelKernelTruncation H χ g o y * j y) volume o
  have heq : (fun t ↦ ∫ z, f t z) = fun t ↦ levelRampTruncation H χ b u (x + t • v) :=
    funext fun t ↦ htranslation b u _
  rw [heq] at hInt
  refine hInt.congr_deriv ?_
  dsimp only [f']
  rw [integral_add (hIntM' 0 b' (by simp) hb'm u hu huB)
      (hIntM' 0 b (by simp) hb.continuous.measurable u' hu' hu'B),
    htranslation, htranslation, zero_smul, add_zero]

private theorem measurable_ramp_inner {X : Type*} [MeasurableSpace X]
    {f g : X → Space} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ inner ℝ (f x) (g x)) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hf.prodMk hg)

/-- The compact Weyl part on the inverse Fourier integral of an integrable profile.
This formulation applies when a sharp input projection produces a physical slice in L². -/
theorem fourier_level_midpoint_integral_inverse_input {b : Space → Space → ℂ} {f : Space → ℂ}
    (hb : ∀ m, Continuous (b m)) (hb₁ : ∀ m, Integrable (b m))
    (hbF : ∀ m, Integrable (𝓕 (b m)))
    (hk : Measurable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2))
    (hk₁ : Integrable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2)
      ((volume : Measure Space).prod volume))
    (hf : Integrable f) (ξ : Space) :
    let u := 𝓕⁻ f
    let w := fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y
    Integrable w ∧ 𝓕 w ξ = weylFourierOp volume (windowSpatialFourier b) f ξ := by
  intro u w
  have hu : Continuous u := by
    change Continuous (𝓕⁻ f)
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf)]
    exact (Real.Lp.fourierTransformInv _).continuous
  let M := ∫ η, ‖f η‖
  have huB (x : Space) : ‖u x‖ ≤ M := by
    change ‖𝓕⁻ f x‖ ≤ M
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun η ↦ Circle.norm_smul _ _))
  let μ : Measure Space := volume
  let c (r : ℝ) := (Real.fourierChar r : ℂ)
  have hc : Continuous c := continuous_subtypeVal.comp Real.continuous_fourierChar
  have hcNorm (r : ℝ) : ‖c r‖ = 1 := Circle.norm_coe _
  let P (m d : Space) := 𝓕⁻ (b m) d
  let ψ (d x : Space) :=
    c (-inner ℝ x ξ) * P (x - (1 / 2 : ℝ) • d) d * u (x - d)
  have hshift : Measurable (fun p : Space × Space ↦ (p.2 - (1 / 2 : ℝ) • p.1, p.1)) :=
    (measurable_snd.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp
      measurable_fst)).prodMk measurable_fst
  have hkShift : Integrable (fun p : Space × Space ↦ P (p.2 - (1 / 2 : ℝ) • p.1) p.1)
      (μ.prod μ) := by
    apply (integrable_prod_iff (hk.comp hshift).aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [hk₁.prod_left_ae] with d hd
      exact hd.comp_sub_right ((1 / 2 : ℝ) • d)
    · refine hk₁.integral_norm_prod_right.congr (.of_forall fun d ↦ ?_)
      exact (integral_sub_right_eq_self (fun x ↦ ‖P x d‖) ((1 / 2 : ℝ) • d)).symm
  have hψm : Measurable (Function.uncurry ψ) :=
    ((hc.measurable.comp ((measurable_ramp_inner measurable_snd (measurable_const (a := ξ))).neg)).mul
      (hk.comp hshift)).mul (hu.measurable.comp (measurable_snd.sub measurable_fst))
  have hψ : Integrable (Function.uncurry ψ) (μ.prod μ) :=
    (hkShift.norm.const_mul M).mono' hψm.aestronglyMeasurable (.of_forall fun p ↦ by
      simp only [Function.uncurry, ψ, norm_mul, hcNorm, one_mul]
      exact (mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let Φ (m d : Space) := c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) * P m d *
    u (m - (1 / 2 : ℝ) • d)
  have hΦm : Measurable (Function.uncurry Φ) :=
    ((hc.measurable.comp ((measurable_ramp_inner (measurable_fst.add
      ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd))
      (measurable_const (a := ξ))).neg)).mul hk).mul
        (hu.measurable.comp (measurable_fst.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp
          measurable_snd)))
  have hΦ : Integrable (Function.uncurry Φ) (μ.prod μ) :=
    (hk₁.norm.const_mul M).mono' hΦm.aestronglyMeasurable (.of_forall fun p ↦ by
      simp only [Function.uncurry, Φ, norm_mul, hcNorm, one_mul]
      exact (mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let Ψ (p : Space × Space) (η : Space) :=
    c (-inner ℝ (p.1 + (1 / 2 : ℝ) • p.2) ξ) * P p.1 p.2 *
      c (inner ℝ η (p.1 - (1 / 2 : ℝ) • p.2)) * f η
  have hcoords (f : Space × Space → Space) (hf : Measurable f) :
      Measurable (fun p : (Space × Space) × Space ↦ f p.1) := hf.comp measurable_fst
  have hadd : Measurable (fun p : Space × Space ↦ p.1 + (1 / 2 : ℝ) • p.2) :=
    measurable_fst.add ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd)
  have hsub : Measurable (fun p : Space × Space ↦ p.1 - (1 / 2 : ℝ) • p.2) :=
    measurable_fst.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd)
  have hΨm : AEStronglyMeasurable (Function.uncurry Ψ) ((μ.prod μ).prod μ) :=
    (((hc.measurable.comp ((measurable_ramp_inner (hcoords _ hadd) (measurable_const (a := ξ))).neg)).mul
      (hk.comp measurable_fst)).mul
      (hc.measurable.comp (measurable_ramp_inner measurable_snd (hcoords _ hsub)))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd
  have hΨ : Integrable (Function.uncurry Ψ) ((μ.prod μ).prod μ) :=
    (hk₁.norm.mul_prod hf.norm).mono' hΨm (.of_forall fun p ↦ by
      simp only [Function.uncurry, Ψ, norm_mul, hcNorm, one_mul, mul_one, P, le_refl])
  have hPhase (m d η : Space) :
      c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) *
          c (inner ℝ η (m - (1 / 2 : ℝ) • d)) =
        c (-inner ℝ m (ξ - η)) * c (-inner ℝ d ((1 / 2 : ℝ) • (ξ + η))) := by
    simp only [c, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [real_inner_comm (m - (1 / 2 : ℝ) • d) η]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hwInt : Integrable w := by
    have hm (x d : Space) : (1 / 2 : ℝ) • (x + (x - d)) = x - (1 / 2 : ℝ) • d := by module
    have hbase : Integrable (fun p : Space × Space ↦ P (p.2 - (1 / 2 : ℝ) • p.1) p.1 *
        u (p.2 - p.1)) (μ.prod μ) :=
      (hkShift.norm.const_mul M).mono'
        ((hk.comp hshift).mul (hu.measurable.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
        (.of_forall fun p ↦ (norm_mul _ _).trans_le
          ((mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    apply hbase.integral_prod_right.congr
    exact .of_forall fun x ↦ by
      change (∫ d, P (x - (1 / 2 : ℝ) • d) d * u (x - d)) = ∫ y, P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y ∂μ
      rw [← integral_sub_left_eq_self
        (fun y ↦ P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y) μ x]
      simp only [hm, sub_sub_cancel]
      rfl
  refine ⟨hwInt, ?_⟩
  change 𝓕 (fun x ↦ ∫ y, P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y) ξ =
    weylFourierOp volume (windowSpatialFourier b) f ξ
  rw [Real.fourier_eq, weylFourierOp_eq_integral_midpoint]
  calc
    _ = ∫ x, ∫ d, ψ d x := by
      apply integral_congr_ae
      filter_upwards [] with x
      change c (-inner ℝ x ξ) *
        (∫ y, P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y) = _
      rw [← integral_const_mul]
      rw [← integral_sub_left_eq_self
        (fun y ↦ c (-inner ℝ x ξ) * (P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y)) μ x]
      apply integral_congr_ae
      filter_upwards [] with d
      have hm : (1 / 2 : ℝ) • (x + (x - d)) = x - (1 / 2 : ℝ) • d := by module
      simp only [ψ, hm, sub_sub_cancel, mul_assoc]
    _ = ∫ d, ∫ x, ψ d x := integral_integral_swap hψ.swap
    _ = ∫ d, ∫ m, Φ m d := by
      apply integral_congr_ae
      filter_upwards [] with d
      rw [← integral_add_right_eq_self (fun x ↦ ψ d x) ((1 / 2 : ℝ) • d)]
      apply integral_congr_ae
      filter_upwards [] with m
      have hm : m + (1 / 2 : ℝ) • d - d = m - (1 / 2 : ℝ) • d := by module
      simp only [ψ, Φ, add_sub_cancel_right, hm]
    _ = ∫ p, Φ p.1 p.2 ∂μ.prod μ := integral_integral_symm hΦ.swap
    _ = ∫ p, ∫ η, Ψ p η ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      have h := Real.fourierInv_eq f (p.1 - (1 / 2 : ℝ) • p.2)
      change c (-inner ℝ (p.1 + (1 / 2 : ℝ) • p.2) ξ) * P p.1 p.2 *
        u (p.1 - (1 / 2 : ℝ) • p.2) = _
      rw [show u (p.1 - (1 / 2 : ℝ) • p.2) = _ from h, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with η
      change _ * (c (inner ℝ η (p.1 - (1 / 2 : ℝ) • p.2)) * f η) = Ψ p η
      simp only [Ψ, mul_assoc]
    _ = ∫ η, ∫ p, Ψ p η ∂μ.prod μ := integral_integral_swap hΨ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hΨ.prod_left_ae] with η hη
      rw [integral_prod (fun p ↦ Ψ p η) hη, windowSpatialFourier, Real.fourier_eq, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with m
      have hbInv := congrFun ((hb m).fourier_fourierInv_eq (hb₁ m) (hbF m))
        ((1 / 2 : ℝ) • (ξ + η))
      rw [← hbInv, Real.fourier_eq]
      change (∫ d, Ψ (m, d) η) = c (-inner ℝ m (ξ - η)) *
        (∫ d, c (-inner ℝ d ((1 / 2 : ℝ) • (ξ + η))) * P m d) * f η
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with d
      calc
        Ψ (m, d) η = (c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) *
            c (inner ℝ η (m - (1 / 2 : ℝ) • d))) * P m d * f η := by
          dsimp only [Ψ]
          ring
        _ = _ := by rw [hPhase, mul_assoc (c _) (c _) (P m d)]

private theorem hasDerivAt_inverse_fourier_line {f : Space → ℂ} (hf : Integrable f)
    (hm : Integrable (fun ξ ↦ ‖ξ‖ * ‖f ξ‖)) (x e : Space) :
    HasDerivAt (fun t : ℝ ↦ 𝓕⁻ f (x + t • e)) (𝓕⁻ (fun ξ ↦
      VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e) x) 0 := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  have h := VectorFourier.hasFDerivAt_fourierIntegral (L := L) hf hm x
  have ht : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hi : Integrable (VectorFourier.fourierSMulRight L f) :=
    (hm.const_mul (2 * Real.pi * ‖L‖)).mono' hf.aestronglyMeasurable.fourierSMulRight
      (.of_forall fun ξ ↦ (VectorFourier.norm_fourierSMulRight_le L f ξ).trans_eq (by ring))
  have hfourier (g : Space → ℂ) (y : Space) :
      VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ g y = 𝓕⁻ g y := by
    rw [VectorFourier.fourierIntegral, Real.fourierInv_eq]
    apply integral_congr_ae
    exact .of_forall fun ξ ↦ by
      change Real.fourierChar (-L ξ y) • g ξ = _
      simp only [L, neg_apply, neg_neg]
      rfl
  have heq : (VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
      (VectorFourier.fourierSMulRight L f) x) e =
      𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight L f ξ e) x :=
    (Real.fourierIntegral_continuousLinearMap_apply' hi).trans (hfourier _ _)
  rw [← heq]
  apply h.comp_hasDerivAt_of_eq 0 ht (by simp) |>.congr_of_eventuallyEq
  exact .of_forall fun t ↦ (hfourier f (x + t • e)).symm

/-- The Fourier factor of the directional derivative of the physical low projection
has order one and remains supported in the frozen low region. -/
theorem levelTimeLowInput_directional_memLp {H : ℝ} (hH : 0 < H) (e : Space)
    {w : Space → ℂ} (hw : Measurable w)
    (hw₂ : MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume) :
    let f := levelTimeLowInput H w
    let g := fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e
    Integrable g ∧ Continuous (𝓕⁻ g) ∧ MemLp (𝓕⁻ g) 2 volume ∧
      norm₂ (𝓕⁻ g) ≤ (2 * Real.pi * ‖e‖) * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) ∧
      ∀ x, HasDerivAt (fun t : ℝ ↦ 𝓕⁻ f (x + t • e)) (𝓕⁻ g x) 0 := by
  intro f g
  let weightedField := fun ξ ↦ japaneseBracket ξ • w ξ
  let E := {ξ : Space | H * japaneseBracket ξ < 1}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  let m := fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) w ξ e
  have hm : Measurable m := by
    simp only [m, VectorFourier.fourierSMulRight_apply, neg_apply]
    have hi : Measurable (fun ξ : Space ↦ inner ℝ ξ e) :=
      measurable_ramp_inner measurable_id measurable_const
    change Measurable (fun ξ ↦ (-(2 * ↑Real.pi * Complex.I) : ℂ) • (-inner ℝ ξ e) • w ξ)
    exact (measurable_const (a := (-(2 * ↑Real.pi * Complex.I) : ℂ))).smul (hi.neg.smul hw)
  have hpoint (ξ : Space) : ‖m ξ‖ ≤ (2 * Real.pi * ‖e‖) * ‖weightedField ξ‖ := by
    simp only [m, VectorFourier.fourierSMulRight_apply, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      neg_apply, weightedField, norm_smul,
      abs_of_pos (japaneseBracket_pos ξ), abs_of_pos Real.pi_pos]
    calc
      _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖e‖ * ‖w ξ‖) := by
        gcongr
        exact (abs_real_inner_le_norm ξ e : _)
      _ ≤ _ := by
        rw [show (2 * Real.pi * ‖e‖) * (japaneseBracket ξ * ‖w ξ‖) =
          (2 * Real.pi) * (japaneseBracket ξ * ‖e‖ * ‖w ξ‖) by ring]
        gcongr
        exact norm_le_japaneseBracket _
  let M := 2 * Real.pi * ‖e‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hmono : MemLp m 2 volume := (hw₂.norm.const_mul M).mono' hm.aestronglyMeasurable
    (.of_forall hpoint)
  have hnorm : norm₂ m ≤ M * norm₂ weightedField := by
    have h := lpNorm_mono_real (hw₂.norm.const_mul M) hpoint
    have heq : (fun ξ ↦ M * ‖weightedField ξ‖) = M • (fun ξ ↦ ‖weightedField ξ‖) := rfl
    rwa [heq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM,
      lpNorm_norm hw₂.aestronglyMeasurable] at h
  have hgeq : g = levelTimeLowInput H m := by
    funext ξ
    change VectorFourier.fourierSMulRight (-innerSL ℝ) (E.indicator w) ξ e = E.indicator m ξ
    by_cases hξ : ξ ∈ E
    · simp only [VectorFourier.fourierSMulRight_apply, indicator_of_mem hξ, m]
    · simp only [VectorFourier.fourierSMulRight_apply, indicator_of_notMem hξ, smul_zero]
  obtain ⟨hg₁, hgC, hg₂, hgN⟩ := levelTimeLowInput_inverse_memLp hH hmono
  obtain ⟨hw', _⟩ := memLp_of_japaneseBracket hw hw₂
  obtain ⟨hf₁, _, _, _⟩ := levelTimeLowInput_inverse_memLp hH hw'
  obtain ⟨hweighted₁, _, _, _⟩ := levelTimeLowInput_inverse_memLp hH (w := weightedField) hw₂
  have hfm : Integrable (fun ξ ↦ ‖ξ‖ * ‖f ξ‖) := by
    have hfM : Measurable f := hw.indicator hE
    refine hweighted₁.norm.mono' (measurable_norm.mul hfM.norm).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    change ‖‖ξ‖ * ‖E.indicator w ξ‖‖ ≤ ‖E.indicator weightedField ξ‖
    by_cases hξ : ξ ∈ E
    · simp only [indicator_of_mem hξ, weightedField, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket _) (norm_nonneg _)
    · simp only [indicator_of_notMem hξ, norm_zero, mul_zero, le_refl]
  refine ⟨hgeq ▸ hg₁, hgeq ▸ hgC, hgeq ▸ hg₂, ?_, ?_⟩
  · rw [hgeq]
    exact hgN.trans hnorm
  · exact fun x ↦ hasDerivAt_inverse_fourier_line hf₁ hfm x e

private theorem inverse_exterior_action {ext f : Space → ℂ}
    (he : Continuous ext) (he₁ : Integrable ext) (heF : Integrable (𝓕 ext))
    (hf : Integrable f) (x : Space) :
    (∫ y, 𝓕⁻ ext (x - y) * 𝓕⁻ f y) = 𝓕⁻ (fun ξ ↦ ext ξ * f ξ) x := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  let e : Space → ℂ := fun y ↦ 𝓕⁻ ext (x - y)
  have hflip : L.toLinearMap₁₂.flip = L.toLinearMap₁₂ := by
    ext ξ y
    exact congrArg Neg.neg (real_inner_comm ξ y)
  have hInt : Integrable e := by
    have hn : MeasurePreserving (fun y : Space ↦ -y) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
    have h₀ : Integrable (𝓕⁻ ext) :=
      (hn.integrable_comp_of_integrable heF).congr (.of_forall fun y ↦
        (Real.fourierInv_eq_fourier_neg ext y).symm)
    exact h₀.comp_sub_left x
  have hF (g : Space → ℂ) (z : Space) :
      VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ g z = 𝓕⁻ g z := by
    rw [VectorFourier.fourierIntegral, Real.fourierInv_eq]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      change Real.fourierChar (-L ξ z) • g ξ = _
      simp only [L, neg_apply, neg_neg]
      rfl)
  have heq (η : Space) : 𝓕⁻ e η = Real.fourierChar (inner ℝ η x) • ext η := by
    rw [Real.fourierInv_eq]
    rw [← integral_sub_left_eq_self
      (fun y ↦ Real.fourierChar (inner ℝ y η) • e y) volume x]
    rw [← congrFun (he.fourier_fourierInv_eq he₁ heF) η, Real.fourier_eq]
    change (∫ y, Real.fourierChar (inner ℝ (x - y) η) • e (x - y)) =
      (Real.fourierChar (inner ℝ η x) : ℂ) *
        (∫ y, Real.fourierChar (-inner ℝ y η) • 𝓕⁻ ext y)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      change Real.fourierChar (inner ℝ (x - y) η) • 𝓕⁻ ext (x - (x - y)) =
        Real.fourierChar (inner ℝ η x) • (Real.fourierChar (-inner ℝ y η) • 𝓕⁻ ext y)
      rw [sub_sub_cancel, smul_smul, ← AddChar.map_add_eq_mul, inner_sub_left, real_inner_comm x η, sub_eq_add_neg]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (e := Real.fourierChar) (L := L.toLinearMap₁₂) (ContinuousLinearMap.mul ℂ ℂ)
    Real.continuous_fourierChar (by
      change Continuous (fun p : Space × Space ↦ -inner ℝ p.1 p.2)
      exact continuous_inner.neg) hf hInt
  simp only [hflip, hF, ContinuousLinearMap.mul_apply'] at h
  rw [Real.fourierInv_eq]
  calc
    _ = ∫ y, 𝓕⁻ f y * e y := integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
    _ = ∫ y, f y * 𝓕⁻ e y := h
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        change f y * 𝓕⁻ e y = _
        rw [heq, mul_smul_comm, mul_comm (f y)]

private theorem midpoint_inverse_action_continuous {b : Space → Space → ℂ} {f : Space → ℂ}
    (hf : Integrable f) (hb : Measurable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2))
    {M : Space → ℝ} (hM : Integrable M) (hMB : ∀ z d, ‖𝓕⁻ (b z) d‖ ≤ M d)
    (hMc : ∀ d, Continuous (fun z ↦ 𝓕⁻ (b z) d)) :
    let u := 𝓕⁻ f
    let ψ := fun x y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y
    Continuous (fun x ↦ ∫ y, ψ x y) ∧ ∀ x, Integrable (ψ x) := by
  intro u w
  have hu : Continuous u := by
    change Continuous (𝓕⁻ f)
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf)]
    exact (Real.Lp.fourierTransformInv _).continuous
  let A := ∫ η, ‖f η‖
  have hA (x : Space) : ‖u x‖ ≤ A := by
    change ‖𝓕⁻ f x‖ ≤ A
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun _ ↦
      Circle.norm_smul _ _))
  let ψ (x d : Space) := 𝓕⁻ (b (x - (1 / 2 : ℝ) • d)) d * u (x - d)
  have hψm (x : Space) : Measurable (ψ x) :=
    (hb.comp ((measurable_const.sub
      ((continuous_const_smul (1 / 2 : ℝ)).measurable)).prodMk measurable_id)).mul
      (hu.measurable.comp (measurable_const.sub measurable_id))
  have hψB (x d : Space) : ‖ψ x d‖ ≤ M d * A := by
    rw [show ψ x d = _ from rfl, norm_mul]
    exact mul_le_mul (hMB _ _) (hA _) (norm_nonneg _) ((norm_nonneg _).trans (hMB x d))
  have hψC (d : Space) : Continuous (fun x ↦ ψ x d) :=
    ((hMc d).comp (continuous_id.sub continuous_const)).mul
      (hu.comp (continuous_id.sub continuous_const))
  have hψ₁ (x : Space) : Integrable (ψ x) :=
    (hM.mul_const A).mono' (hψm x).aestronglyMeasurable (.of_forall (hψB x))
  have hψeq (x : Space) : (∫ d, ψ x d) = ∫ y, w x y := by
    dsimp only [w]
    rw [← integral_sub_left_eq_self
      (fun y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y) volume x]
    have hmid (d : Space) : (1 / 2 : ℝ) • (x + (x - d)) = x - (1 / 2 : ℝ) • d := by module
    simp only [hmid, sub_sub_cancel, ψ]
  refine ⟨?_, ?_⟩
  ·
    rw [← funext hψeq]
    exact continuous_of_dominated (fun x ↦ (hψm x).aestronglyMeasurable)
      (fun x ↦ .of_forall (hψB x)) (hM.mul_const A) (.of_forall hψC)
  · intro x
    have hv (y : Space) : w x y = ψ x (x - y) := by
      have hm : (1 / 2 : ℝ) • (x + y) = x - (1 / 2 : ℝ) • (x - y) := by module
      change 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y = ψ x (x - y)
      dsimp only [ψ]
      rw [hm, sub_sub_cancel]
    exact ((hψ₁ x).comp_sub_left x).congr (.of_forall fun y ↦ (hv y).symm)

/-- At a fixed time, the properly supported physical operator on an inverse Fourier
input splits into its exterior multiplier, a spatially compact Weyl remainder,
and the truncation error. The cutoff level (1) and its time derivative (0)
are the two choices of the constant term. -/
theorem physical_level_low_slice_decomposition {a r κ : ℝ}
    {p : ST × Space → ℝ} {ext f : Space → ℂ}
    (hp : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hf : Integrable f) :
    let b := fun z ξ ↦ (p ((a, z), ξ) : ℂ) - ext ξ
    LevelMidpointFourierData ext b →
    ∀ {M : Space → ℝ}, Integrable M → (∀ z d, ‖𝓕⁻ (b z) d‖ ≤ M d) →
    (∀ d, Continuous (fun z ↦ 𝓕⁻ (b z) d)) →
    (∀ ξ, ext ξ * f ξ = κ • f ξ) →
    let u := 𝓕⁻ f
    let w := fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y
    let q := weylFourierOp volume (windowSpatialFourier b) f
    Continuous w ∧ Integrable w ∧ 𝓕 w = q ∧
    (fun x ↦ κ • u x - ∫ y,
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y) =
      fun x ↦ -w x - physicalLevelTruncationError r p a u x := by
  intro b hd M hM hMB hMc hflat u w q
  obtain ⟨hwC, hwSlice⟩ :=
    midpoint_inverse_action_continuous hf hd.inverse_kernel_measurable hM hMB hMc
  have hform (ξ : Space) := fourier_level_midpoint_integral_inverse_input
    hd.frequency_continuous (fun m ↦ (hp (a, m)).sub hd.exterior_integrable)
    hd.frequency_fourier_integrable hd.inverse_kernel_measurable hd.inverse_kernel_integrable hf ξ
  refine ⟨hwC, (hform 0).1, funext fun ξ ↦ (hform ξ).2, ?_⟩
  funext x
  have hext (y : Space) :
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) =
        𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) + 𝓕⁻ ext (x - y) := by
    rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hp _) hEven,
      Complex.ofReal_one, one_mul]
    have hξ (z : Space) : (fun ξ ↦ (p ((a, z), ξ) : ℂ)) = fun ξ ↦ b z ξ + ext ξ := by
      funext ξ
      exact (sub_add_cancel _ _).symm
    let z := (1 / 2 : ℝ) • (x + y)
    let d := -(x - y)
    have hbb : Integrable (b z) := (hp (a, z)).sub hd.exterior_integrable
    change 𝓕⁻ (fun ξ ↦ (p ((a, z), ξ) : ℂ)) (x - y) = _
    rw [hξ z]
    simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, smul_add]
    have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = z := (smul_add _ _ _).symm
    rw [hz]
    exact integral_add ((Real.fourierIntegral_convergent_iff d).2 hbb)
      ((Real.fourierIntegral_convergent_iff d).2 hd.exterior_integrable)
  have hv₁ : Integrable (fun y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y) :=
    hwSlice x
  have he₁ : Integrable (fun y ↦ 𝓕⁻ ext (x - y) * u y) := by
    have hn : MeasurePreserving (fun y : Space ↦ -y) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
    have h₀ : Integrable (𝓕⁻ ext) :=
      (hn.integrable_comp_of_integrable hd.exterior_fourier_integrable).congr
        (.of_forall fun y ↦ (Real.fourierInv_eq_fourier_neg ext y).symm)
    have huC : Continuous u := by
      change Continuous (𝓕⁻ f)
      rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf)]
      exact (Real.Lp.fourierTransformInv _).continuous
    exact (h₀.comp_sub_left x).mul_bdd
      (huC.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        change ‖𝓕⁻ f y‖ ≤ ∫ η, ‖f η‖
        rw [Real.fourierInv_eq]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _)))
  have hfree : Integrable (fun y ↦
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y) := by
    refine (hv₁.add he₁).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, hext, add_mul]
  have hcut : Integrable (fun y ↦
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y) := by
    have hχ (y : Space) : ‖(levelMidpointDiagonal r (x - y) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      · exact sub_le_self _ (Real.smoothTransition.nonneg _)
      · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have he (y : Space) :
        (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y =
          (levelMidpointDiagonal r (x - y) : ℂ) *
            ((physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y) := by
      rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hp _) hEven,
        physicalLevelWeylKernel_eq_inverse_fourier _ (hp _) hEven, Complex.ofReal_one, one_mul, mul_assoc]
    simp_rw [he]
    exact hfree.mono (((Complex.continuous_ofReal.comp
      ((contDiff_levelMidpointDiagonal r).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hfree.aestronglyMeasurable)
      (.of_forall fun y ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ y))
  have hpart :
      (∫ y, (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y) =
        w x + κ • u x := by
    simp_rw [hext, add_mul]
    rw [integral_add hv₁ he₁,
      inverse_exterior_action hd.exterior_continuous hd.exterior_integrable hd.exterior_fourier_integrable hf]
    congr 1
    simp only [Real.fourierInv_eq, hflat, u, smul_comm _ κ, integral_smul]
  simp only [physicalLevelTruncationError, sub_mul, integral_sub hcut hfree, hpart]
  abel


private theorem inverse_memLp_and_lpNorm_eq {f : Space → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) : MemLp (𝓕⁻ f) 2 volume ∧ norm₂ (𝓕⁻ f) = norm₂ f := by
  let u : Lp ℂ 2 (volume : Measure Space) := 𝓕⁻ hf₂.toLp
  have hu : u =ᵐ[volume] 𝓕⁻ f := fourierInv_toLp_ae_eq hf hf₂
  refine ⟨(Lp.memLp u).ae_eq hu, ?_⟩
  calc
    _ = ‖u‖ := by
      change lpNorm (𝓕⁻ f) 2 volume = ‖u‖
      rw [Lp.norm_def, ← toReal_eLpNorm, ← eLpNorm_congr_ae hu]
    _ = _ := by
      change ‖(Lp.fourierTransformₗᵢ Space ℂ).symm hf₂.toLp‖ = _
      rw [(Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map, Lp.norm_toLp, toReal_eLpNorm]

private theorem inverse_fourier_order_one {f : Space → ℂ} (hf : Measurable f)
    (hf₃ : MemLp (fun ξ ↦ japaneseBracket ξ ^ 3 • f ξ) 2 volume) (e : Space) :
    let u := 𝓕⁻ f
    let u' := 𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e)
    let N := norm₂ (fun ξ ↦ japaneseBracket ξ ^ 3 • f ξ)
    Integrable f ∧ MemLp u 2 volume ∧ norm₂ u ≤ N ∧
      MemLp u' 2 volume ∧ norm₂ u' ≤ (2 * Real.pi * ‖e‖) * N ∧
      (∀ x, HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (u' x) 0) := by
  intro u u' N
  let w := fun ξ ↦ japaneseBracket ξ • f ξ
  let g := fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e
  let M := 2 * Real.pi * ‖e‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hw : Measurable w := lipschitzWith_japaneseBracket.continuous.measurable.smul hf
  have hbound {k : ℕ} (hk : k ≤ 3) (ξ : Space) :
      ‖japaneseBracket ξ ^ k • f ξ‖ ≤ ‖japaneseBracket ξ ^ 3 • f ξ‖ := by
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hk)
      (norm_nonneg _)
  have hLp {k : ℕ} (hk : k ≤ 3) : MemLp (fun ξ ↦ japaneseBracket ξ ^ k • f ξ) 2 volume :=
    hf₃.norm.mono' ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).smul
      hf).aestronglyMeasurable (.of_forall (hbound hk))
  have hw₂ : MemLp w 2 volume := by simpa only [w, pow_one] using hLp (k := 1) (by omega)
  have hw₁ : Integrable w := by
    have heq : (fun ξ ↦ japaneseBracket ξ ^ 2 • w ξ) =
        fun ξ ↦ japaneseBracket ξ ^ 3 • f ξ := by
      funext ξ
      dsimp only [w]
      rw [smul_smul, show japaneseBracket ξ ^ 2 * japaneseBracket ξ =
        japaneseBracket ξ ^ 3 by ring]
    exact (integrable_fourier_of_memLp_japaneseBracket_sq_weighted (heq ▸ hf₃)).1
  have hf₁ := (integrable_fourier_of_memLp_japaneseBracket_sq_weighted (hLp (k := 2) (by omega))).1
  have hm : Integrable (fun ξ ↦ ‖ξ‖ * ‖f ξ‖) := by
    refine hw₁.norm.mono' (measurable_norm.mul hf.norm).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket _) (norm_nonneg _)
  have hg : Measurable g := by
    change Measurable (fun ξ ↦ (-(2 * ↑Real.pi * Complex.I) : ℂ) • (-inner ℝ ξ e) • f ξ)
    exact (measurable_const (a := (-(2 * ↑Real.pi * Complex.I) : ℂ))).smul
      (((measurable_ramp_inner measurable_id measurable_const).neg).smul hf)
  have hgB (ξ : Space) : ‖g ξ‖ ≤ M * ‖w ξ‖ := by
    simp only [g, VectorFourier.fourierSMulRight_apply, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      neg_apply, w, norm_smul, abs_of_pos (japaneseBracket_pos ξ), abs_of_pos Real.pi_pos]
    calc
      _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖e‖ * ‖f ξ‖) := by
        gcongr
        exact (abs_real_inner_le_norm ξ e : _)
      _ ≤ _ := by
        rw [show M * (japaneseBracket ξ * ‖f ξ‖) =
          (2 * Real.pi) * (japaneseBracket ξ * ‖e‖ * ‖f ξ‖) by unfold M; ring]
        gcongr
        exact norm_le_japaneseBracket _
  have hg₁ : Integrable g :=
    (hw₁.norm.const_mul M).mono' hg.aestronglyMeasurable (.of_forall hgB)
  have hg₂ : MemLp g 2 volume :=
    (hw₂.norm.const_mul M).mono' hg.aestronglyMeasurable (.of_forall hgB)
  have hf₂ : MemLp f 2 volume := by
    simpa only [pow_zero, one_smul] using hLp (k := 0) (by omega)
  obtain ⟨hu₂, huN⟩ := inverse_memLp_and_lpNorm_eq hf₁ hf₂
  obtain ⟨hu'₂, hu'N⟩ := inverse_memLp_and_lpNorm_eq hg₁ hg₂
  have hwN : norm₂ w ≤ N := by
    have h := lpNorm_mono_real hf₃.norm (hbound (k := 1) (by omega))
    simpa only [pow_one, lpNorm_norm hf₃.aestronglyMeasurable, w, N] using h
  have hfN : norm₂ f ≤ norm₂ w := (memLp_of_japaneseBracket hf hw₂).2
  have hgN : norm₂ g ≤ M * norm₂ w := by
    have h := lpNorm_mono_real (hw₂.norm.const_mul M) hgB
    have heq : (fun ξ ↦ M * ‖w ξ‖) = M • (fun ξ ↦ ‖w ξ‖) := rfl
    rwa [heq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM,
      lpNorm_norm hw₂.aestronglyMeasurable] at h
  exact ⟨hf₁, hu₂, huN.trans_le (hfN.trans hwN), hu'₂,
    hu'N.trans_le (hgN.trans (mul_le_mul_of_nonneg_left hwN hM)),
    fun x ↦ hasDerivAt_inverse_fourier_line hf₁ hm x e⟩


/-- For a low input the untruncated remainder has an output directional derivative
with the same stage-order gain as its spatial L² norm. The stronger spectral moment
is used to justify differentiating the inverse Fourier integral. -/
theorem physical_level_low_weyl_directional_bound {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C))
    {m d : ℕ} (hd : m + 8 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ {b : Space → Space → ℂ}, Measurable (Function.uncurry b) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ b y z)) →
      (∀ z, tsupport (fun y ↦ b y z) ⊆ S) →
      (∀ y z, z ∉ annularBand H K C → b y z = 0) →
      (∀ l ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ l (fun x ↦ b x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      (∀ z, Continuous (b z)) → (∀ z, Integrable (b z)) → (∀ z, Integrable (𝓕 (b z))) →
      Measurable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2) →
      Integrable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2) (volume.prod volume) →
      ∀ {M : Space → ℝ}, Integrable M → (∀ z y, ‖𝓕⁻ (b z) y‖ ≤ M y) →
      (∀ y, Continuous (fun z ↦ 𝓕⁻ (b z) y)) →
      ∀ {u : Space → ℂ}, Measurable u → MemLp u 2 volume →
      let f := levelTimeLowInput H u
      let w := fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * 𝓕⁻ f y
      MemLp w 2 volume ∧ norm₂ w ≤ D * B * H ^ m * norm₂ u ∧
      ∀ e : Space,
      let w' := fun x ↦ deriv (fun t : ℝ ↦ w (x + t • e)) 0
      MemLp w' 2 volume ∧ norm₂ w' ≤ (2 * Real.pi * ‖e‖) * (D * B * H ^ m * norm₂ u) ∧
      ∀ x, DifferentiableAt ℝ (fun t : ℝ ↦ w (x + t • e)) 0 := by
  obtain ⟨D, hD, hTail⟩ := memLp_low_input_level_weyl (t := 3) (m := m) (d := d)
    hS hK hC hgap (by omega)
  refine ⟨D, hD, ?_⟩
  intro H B hH hB b hb hbd hbs hbf hbj hCfreq hIfreq hIFreq hk hk₁ M hM hMB hMc u hu hu₂ f w
  obtain ⟨hf, _, _, _⟩ := levelTimeLowInput_inverse_memLp hH hu₂
  obtain ⟨hwC, _⟩ := midpoint_inverse_action_continuous hf hk hM hMB hMc
  have hform (ξ : Space) :=
    fourier_level_midpoint_integral_inverse_input hCfreq hIfreq hIFreq hk hk₁ hf ξ
  have hWeyl : 𝓕 w = weylFourierOp volume (windowSpatialFourier b) f :=
    funext fun ξ ↦ (hform ξ).2
  have hwInt : Integrable w := (hform 0).1
  have hWeylM : Measurable (𝓕 w) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hwInt).measurable
  obtain ⟨hWeyl₃, hWeylN⟩ := hTail hH hB hb hbd hbs hbf hbj hu hu₂
  rw [← hWeyl] at hWeyl₃ hWeylN
  obtain ⟨hf₁, hw₂, hwN, _, _, _⟩ := inverse_fourier_order_one hWeylM hWeyl₃ 0
  have heq := hwC.fourierInv_fourier_eq hwInt hf₁
  rw [heq] at hw₂ hwN
  refine ⟨hw₂, hwN.trans hWeylN, ?_⟩
  intro e w'
  obtain ⟨_, _, _, hw'₂, hN', hderiv⟩ := inverse_fourier_order_one hWeylM hWeyl₃ e
  have hdiff (x : Space) := (hderiv x).congr_of_eventuallyEq (.of_forall fun t ↦
    (congrFun heq (x + t • e)).symm)
  have hpoint : w' = 𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 w) ξ e) :=
    funext fun x ↦ (hdiff x).deriv
  rw [hpoint]
  exact ⟨hw'₂, hN'.trans (mul_le_mul_of_nonneg_left hWeylN (by positivity)),
    fun x ↦ (hdiff x).differentiableAt⟩


private theorem physical_truncation_eq_scaled {a r H : ℝ} (hH : 0 < H)
    {p : ST × Space → ℝ} (hp : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ))) (u : Space → ℂ) :
    physicalLevelTruncationError r p a u =
      levelRampTruncation H (levelMidpointDiagonal r)
        (fun z ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)) u := by
  funext x
  apply integral_congr_ae
  exact .of_forall fun y ↦ congrArg (fun v : ℂ ↦ v * u y)
    (physicalLevelWeylKernel_sub_untruncated_eq hH (levelMidpointDiagonal r) hp hEven a x y)

private theorem midpoint_diagonal_mem_Icc (r : ℝ) (d : Space) :
    levelMidpointDiagonal r d ∈ Icc (0 : ℝ) 1 := by
  unfold levelMidpointDiagonal
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem midpoint_scaled_derivative_measurable {b : Space → Space → ℂ}
    (hb : ContDiff ℝ 1 (Function.uncurry b)) (e : Space) :
    Measurable (fun p : Space × Space ↦ fderiv ℝ (fun y ↦ b y p.2) p.1 e) := by
  have heq (p : Space × Space) :
      fderiv ℝ (fun y ↦ b y p.2) p.1 e = fderiv ℝ (Function.uncurry b) p (e, 0) := by
    have hline : HasFDerivAt (fun y : Space ↦ (y, p.2))
        ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] Space)) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have h := (hb.differentiable (by norm_num) p).hasFDerivAt.comp p.1 hline
    have hh := congrArg (fun f : Space →L[ℝ] ℂ ↦ f e) h.fderiv
    change (fderiv ℝ (fun y : Space ↦ b y p.2) p.1) e = _ at hh
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using hh
  rw [funext heq]
  exact ((hb.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable

/-- One output directional derivative of the actual spatial truncation error is
bounded at the same stage order on the inverse Fourier integral of the low
profile. The two frequency jets are those of the symbol and its midpoint derivative. -/
theorem physical_level_low_truncation_directional_bound
    {S : Set Space} (hS : IsCompact S) {H r B a : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    {m d : ℕ} (hm : m + 8 ≤ 2 * d) {p : ST × Space → ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hpi : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (e : Space) {w : Space → ℂ} (hw : Measurable w)
    (hw₂ : MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume) :
    let b := fun z ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)
    let b' := fun x ξ ↦ fderiv ℝ (fun y ↦ b y ξ) x e
    (∀ z, tsupport (b z) ⊆ S) → (∀ z, tsupport (b' z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B) →
    (∀ z, ContDiff ℝ (2 * d : ℕ) (b' z)) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b' z) ξ‖ ≤ B) →
    let u := 𝓕⁻ (levelTimeLowInput H w)
    let err := physicalLevelTruncationError r p a u
    let err' := fun x ↦ deriv (fun t : ℝ ↦ err (x + t • e)) 0
    let D := compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant
    MemLp err' 2 volume ∧ norm₂ err' ≤
      (1 + 2 * Real.pi * ‖e‖) * D * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) ∧
      ∀ x, DifferentiableAt ℝ (fun t : ℝ ↦ err (x + t • e)) 0 := by
  intro b b' hs hs' hjet hb'd hjet' u err err' D
  have hb : ContDiff ℝ ∞ (Function.uncurry b) :=
    Complex.ofRealCLM.contDiff.comp
      (hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul H⁻¹)))
  have hb₁ : ContDiff ℝ 1 (Function.uncurry b) := hb.of_le (by simp)
  have hbd (z : Space) : ContDiff ℝ (2 * d : ℕ) (b z) :=
    (hb.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hw', hwN⟩ := memLp_of_japaneseBracket hw hw₂
  obtain ⟨hu₁, huC, hu₂, huN⟩ := levelTimeLowInput_inverse_memLp hH hw'
  obtain ⟨hu'₁, hu'C, hu'₂, hu'N, hdu⟩ := levelTimeLowInput_directional_memLp hH e hw hw₂
  let u' := 𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) (levelTimeLowInput H w) ξ e)
  let χ := levelMidpointDiagonal r
  have hχm := (contDiff_levelMidpointDiagonal r).continuous.measurable
  have hnear (x : Space) (hx : ‖x‖ < r / 2) : χ x = 1 :=
    levelMidpointDiagonal_eq_one hr hx.le
  have hb'm : Measurable (Function.uncurry b') := midpoint_scaled_derivative_measurable hb₁ e
  have hInvB (g : Space → ℂ) (x : Space) : ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _))
  let A := max 0 (max (∫ ξ, ‖levelTimeLowInput H w ξ‖)
    (∫ ξ, ‖VectorFourier.fourierSMulRight (-innerSL ℝ) (levelTimeLowInput H w) ξ e‖))
  have hderiv := hasDerivAt_levelRampTruncation hS hH hH₁ (half_pos hr) hB hχm
    (midpoint_diagonal_mem_Icc r) hnear hb₁ e hm
  have hboth {P : (Space → Space → ℂ) → Prop} (h₀ : P b) (h₁ : P b') :
      ∀ g ∈ ({b, b'} : Set (Space → Space → ℂ)), P g := by
    intro g hg
    rcases (mem_insert_iff.mp hg) with h | h
    · rwa [h]
    · rw [mem_singleton_iff.mp h]
      exact h₁
  have hDiff (x : Space) : HasDerivAt (fun t : ℝ ↦ err (x + t • e))
      ((levelRampTruncation H χ b' u + levelRampTruncation H χ b u') x) 0 := by
    change HasDerivAt (fun t : ℝ ↦ physicalLevelTruncationError r p a u (x + t • e)) _ 0
    rw [physical_truncation_eq_scaled hH hpi hEven]
    exact hderiv (hboth hbd hb'd) (hboth hs hs') (hboth hjet hjet') huC.measurable hu'C.measurable
      hdu (le_max_left _ _) (fun x ↦ (hInvB _ x).trans
        ((le_max_left _ _).trans (le_max_right _ _))) (fun x ↦ (hInvB _ x).trans
        ((le_max_right _ _).trans (le_max_right _ _))) x
  have hEq : err' = levelRampTruncation H χ b' u + levelRampTruncation H χ b u' :=
    funext fun x ↦ (hDiff x).deriv
  obtain ⟨h₁, hN₁⟩ := memLp_levelKernelTruncation hS hH hH₁ (half_pos hr) hB
    (midpoint_diagonal_mem_Icc r) hnear hm hb'd hs' hjet'
    (measurable_levelKernelTruncation hχm hb'm) huC.measurable hu₂
  obtain ⟨h₂, hN₂⟩ := memLp_levelKernelTruncation hS hH hH₁ (half_pos hr) hB
    (midpoint_diagonal_mem_Icc r) hnear hm hbd hs hjet
    (measurable_levelKernelTruncation hχm hb.continuous.measurable) hu'C.measurable hu'₂
  have hF : 0 ≤ compactFourierDecayConstant d S := by
    unfold compactFourierDecayConstant
    positivity
  have hRinv : 0 ≤ (min (r / 2) 1)⁻¹ := inv_nonneg.mpr (le_min (half_pos hr).le zero_le_one)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg hF hB) (pow_nonneg hRinv _))
    weylMomentConstant_nonneg
  rw [hEq]
  refine ⟨h₁.add h₂, (lpNorm_add_le h₁ (by norm_num)).trans ?_, fun x ↦ (hDiff x).differentiableAt⟩
  calc
    _ ≤ D * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) +
        D * H ^ m * ((2 * Real.pi * ‖e‖) * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) :=
      add_le_add (hN₁.trans (mul_le_mul_of_nonneg_left (huN.trans hwN) (by positivity)))
        (hN₂.trans (mul_le_mul_of_nonneg_left hu'N (by positivity)))
    _ = _ := by ring


/-- The actual truncated midpoint action on the frozen low input has the stage-order
spatial L² gain, including an output directional derivative when the input is measured
with one spatial order. Here the exterior symbol has constant value `κ` on the input,
and the coefficients and their finite symbol jets determine the constants. -/
theorem physical_level_low_slice_bound {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K C r : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C)) (hr : 0 < r)
    {m d : ℕ} (hd : m + 8 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {H B a κ : ℝ}, 0 < H → H ≤ 1 → 0 ≤ B →
    ∀ {p : ST × Space → ℝ}, ContDiff ℝ ∞ p →
    (∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ))) →
    (∀ z, Function.Even (fun ξ ↦ p (z, ξ))) →
    ∀ {ext : Space → ℂ},
    let b := fun z ξ ↦ (p ((a, z), ξ) : ℂ) - ext ξ
    LevelWeylSymbolBounds S H K (2 * C) B d (fun ξ ↦ (κ : ℂ) - ext ξ) b →
    LevelScaledFrequencyBounds Sξ H B a d p →
    LevelMidpointFourierData ext b →
    ∀ {M : Space → ℝ}, Integrable M → (∀ z y, ‖𝓕⁻ (b z) y‖ ≤ M y) →
    (∀ y, Continuous (fun z ↦ 𝓕⁻ (b z) y)) →
    ∀ {w : Space → ℂ}, Measurable w → MemLp w 2 volume →
    let u := 𝓕⁻ (levelTimeLowInput H w)
    let Q := fun x ↦ κ • u x - ∫ y,
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y
    MemLp Q 2 volume ∧ norm₂ Q ≤ D * B * H ^ m * norm₂ w ∧
    (MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume → ∀ e : Space,
      let b' := fun x ξ ↦ fderiv ℝ (fun y ↦ (p ((a, y), H⁻¹ • ξ) : ℂ)) x e
      (∀ z, ContDiff ℝ (2 * d : ℕ) (b' z)) → (∀ z, tsupport (b' z) ⊆ Sξ) →
      (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b' z) ξ‖ ≤ B) →
      let Q' := fun x ↦ deriv (fun t : ℝ ↦ Q (x + t • e)) 0
      MemLp Q' 2 volume ∧ norm₂ Q' ≤
        (1 + 2 * Real.pi * ‖e‖) * D * B * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) := by
  obtain ⟨D₀, hD₀, hmain⟩ := physical_level_low_weyl_directional_bound (m := m) (d := d) hS hK hC hgap hd
  let D₁ := compactFourierDecayConstant d Sξ * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant
  have hF : 0 ≤ compactFourierDecayConstant d Sξ := by unfold compactFourierDecayConstant; positivity
  have hRinv : 0 ≤ (min (r / 2) 1)⁻¹ := inv_nonneg.mpr (le_min (half_pos hr).le zero_le_one)
  have hD₁ : 0 ≤ D₁ := mul_nonneg (mul_nonneg hF (pow_nonneg hRinv _)) weylMomentConstant_nonneg
  refine ⟨D₀ + D₁, add_nonneg hD₀ hD₁, ?_⟩
  intro H B a κ hH hH₁ hB p hp hpi hEven ext b hSpace hFreq hData M hM hMB hMc w hw hw₂ u Q
  obtain ⟨hf, huC, hu₂, huN⟩ := levelTimeLowInput_inverse_memLp hH hw₂
  have hκ (ξ : Space) : ext ξ * levelTimeLowInput H w ξ = κ • levelTimeLowInput H w ξ := by
    by_cases hξ : H * japaneseBracket ξ < 1
    · have he := hSpace.profile_zero ξ (hξ.trans_le hgap)
      rw [← sub_eq_zero.mp he, Complex.real_smul]
    · simp [levelTimeLowInput, hξ]
  obtain ⟨_, _, _, hQ⟩ := physical_level_low_slice_decomposition (r := r) hpi hEven hf
    hData hM hMB hMc hκ
  let v := fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y
  let err := physicalLevelTruncationError r p a u
  have hQ' : Q = fun x ↦ - v x - err x := hQ
  have hCeq : 2 * C / 2 = C := by ring
  have hAfreq (z ξ : Space) (h : ξ ∉ annularBand H K C) : b z ξ = 0 :=
    hSpace.frequency_support z ξ (by rwa [hCeq])
  have hbi (x : Space) : Integrable (b x) := (hpi (a, x)).sub hData.exterior_integrable
  obtain ⟨hv₂, hvN, hvGrad⟩ :=
    hmain hH hB hSpace.measurable hSpace.smooth hSpace.spatial_support hAfreq
      hSpace.derivative_bound hData.frequency_continuous hbi hData.frequency_fourier_integrable
      hData.inverse_kernel_measurable hData.inverse_kernel_integrable hM hMB hMc hw hw₂
  have hm : m + 8 ≤ 2 * d := by omega
  obtain ⟨he₂, heN⟩ := physical_level_kernel_truncation_memLp hSξ hH hH₁ (half_pos hr) hB
    (contDiff_levelMidpointDiagonal r).continuous.measurable (midpoint_diagonal_mem_Icc r)
    (fun x hx ↦ levelMidpointDiagonal_eq_one hr hx.le) hpi hEven hm a hp.continuous.measurable
    huC.measurable hu₂
    (fun z ↦ (Complex.ofRealCLM.contDiff.comp
      (hp.comp (contDiff_const.prodMk (contDiff_id.const_smul H⁻¹)))).of_le
        (WithTop.coe_le_coe.mpr le_top)) hFreq.support hFreq.jet
  have heN' : norm₂ err ≤ D₁ * B * H ^ m * norm₂ w := by
    change norm₂ err ≤ _ at heN ⊢
    exact (heN.trans (mul_le_mul_of_nonneg_left huN
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF hB) (pow_nonneg hRinv _))
        weylMomentConstant_nonneg) (pow_nonneg hH.le _)))).trans_eq (by unfold D₁; ring)
  have hNorm {v₁ v₂ : Space → ℂ} (h₁ : MemLp v₁ 2 volume)
      (h₂ : MemLp v₂ 2 volume) :
      MemLp (fun x ↦ -v₁ x - v₂ x) 2 volume ∧
        norm₂ (fun x ↦ -v₁ x - v₂ x) ≤ norm₂ v₁ + norm₂ v₂ := by
    change MemLp (-v₁ - v₂) 2 volume ∧ norm₂ (-v₁ - v₂) ≤ _
    exact ⟨h₁.neg.sub h₂, (lpNorm_sub_le h₁.neg (by norm_num)).trans_eq (by rw [lpNorm_neg])⟩
  obtain ⟨hQ₂, hQN⟩ := hNorm hv₂ he₂
  refine ⟨hQ' ▸ hQ₂, ?_, ?_⟩
  · rw [hQ']
    exact (hQN.trans (add_le_add hvN heN')).trans_eq (by ring)
  · intro hwOrder e b' hb'd hs' hb' Q'
    obtain ⟨hv'₂, hv'N, hvDiff⟩ := hvGrad e
    obtain ⟨he'₂, he'N, heDiff⟩ :=
      physical_level_low_truncation_directional_bound hSξ hH hH₁ hr hB hm hp hpi hEven e hw hwOrder
        hFreq.support hs' hFreq.jet hb'd hb'
    have hQderiv : Q' = fun x ↦
        -deriv (fun t : ℝ ↦ v (x + t • e)) 0 -
          deriv (fun t : ℝ ↦ err (x + t • e)) 0 := by
      funext x
      change deriv (fun t : ℝ ↦ Q (x + t • e)) 0 = _
      rw [hQ']
      exact (((hvDiff x).hasDerivAt.neg).sub (heDiff x).hasDerivAt).deriv
    obtain ⟨hQ'₂, hQ'N⟩ := hNorm hv'₂ he'₂
    refine ⟨hQderiv ▸ hQ'₂, ?_⟩
    rw [hQderiv]
    have hwN := (memLp_of_japaneseBracket hw hwOrder).2
    calc
      _ ≤ (2 * Real.pi * ‖e‖) * (D₀ * B * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) +
          (1 + 2 * Real.pi * ‖e‖) * D₁ * B * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) :=
        hQ'N.trans (add_le_add (hv'N.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwN (by positivity)) (by positivity)))
          (he'N.trans_eq (by unfold D₁; ring)))
      _ ≤ _ := by
        rw [show (1 + 2 * Real.pi * ‖e‖) * (D₀ + D₁) * B * H ^ m *
          norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) =
          (D₀ * B * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) +
            ((2 * Real.pi * ‖e‖) * (D₀ * B * H ^ m * norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) +
              (1 + 2 * Real.pi * ‖e‖) * D₁ * B * H ^ m *
                norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) by ring]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg hD₀ hB) (pow_nonneg hH.le _)) lpNorm_nonneg)


/-- The spatial directions of the Cartesian drift in Euclidean Fourier coordinates. -/
@[expose] def levelRampSpatialDirection (i : Fin 3) : Space :=
  (levelPhysicalCoordinates (scalarSpatialDirection i)).2

/-- The spatial expression for a ramp commutator after expanding its time derivative. -/
@[expose] def levelRampSliceExpression (A R a : ℝ) (β : Fin 3 → Space → ℝ)
    (β₀ : Space → ℝ) (Q V T : Space → ℂ) : Space → ℂ :=
  let θ := levelRamp A R
  fun x ↦ (2 * deriv θ a) •
      (V x + T x + (∑ j, β j x • deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0)
        + β₀ x • Q x) + deriv (deriv θ) a • Q x

/-- The low-input part of the midpoint ramp commutator on a frozen time slice.
The zeroth-order coefficient includes the transport shift and half the spatial
divergence of the drift. -/
@[expose] def levelMidpointRampLowInput
    (r A R a : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ)
    (β : Fin 3 → Space → ℝ) (β₀ : Space → ℝ) (w v : Space → ℂ) : Space → ℂ :=
  let Q := levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) w))
  let Qv := levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) v))
  let Qt := levelMidpointHighCutoffTimeSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) w))
  levelRampSliceExpression A R a β β₀ Q Qv Qt

private theorem memLp_ramp_bounded_smul {β : Space → ℝ} (hβ : Measurable β)
    {f : Space → ℂ} (hf : MemLp f 2 volume) {D : ℝ}
    (hD : 0 ≤ D) (hbound : ∀ x, |β x| ≤ D) :
    MemLp (fun x ↦ β x • f x) 2 volume ∧ norm₂ (fun x ↦ β x • f x) ≤ D * norm₂ f := by
  have h (x : Space) : ‖β x • f x‖ ≤ D * ‖f x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  refine ⟨(hf.norm.const_mul D).mono'
    (hβ.aestronglyMeasurable.smul hf.aestronglyMeasurable) (.of_forall h), ?_⟩
  have hn := lpNorm_mono_real (hf.norm.const_mul D) h
  have heq : (fun x ↦ D * ‖f x‖) = D • (fun x ↦ ‖f x‖) := rfl
  rwa [heq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hD, lpNorm_norm hf.aestronglyMeasurable] at hn

private theorem levelRampSliceExpression_bound {Q V T : Space → ℂ}
    {A R a Dβ M : ℝ} (hR : 1 ≤ R) (hDβ : 0 ≤ Dβ)
    {β : Fin 3 → Space → ℝ} {β₀ : Space → ℝ} (hβ : ∀ j, Measurable (β j))
    (hβ₀ : Measurable β₀) (hB : ∀ j x, |β j x| ≤ Dβ) (hB₀ : ∀ x, |β₀ x| ≤ Dβ)
    (hQ : MemLp Q 2 volume) (hV : MemLp V 2 volume) (hT : MemLp T 2 volume)
    (hQN : norm₂ Q ≤ M) (hVN : norm₂ V ≤ M) (hTN : norm₂ T ≤ M)
    (hGrad : ∀ j : Fin 3,
      let q := fun x ↦ deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0
      MemLp q 2 volume ∧ norm₂ q ≤ (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * M)
    {N : ℝ} (hN : 0 ≤ N) (hθ₁ : |deriv (levelRamp A R) a| ≤ N / R)
    (hθ₂ : |deriv (deriv (levelRamp A R)) a| ≤ N / R ^ 2) :
    let SD := ∑ j : Fin 3, (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖)
    let err := levelRampSliceExpression A R a β β₀ Q V T
    MemLp err 2 volume ∧ norm₂ err ≤ (2 * N * (2 + Dβ * SD + Dβ) + N) * M := by
  intro SD err
  let drift := fun j x ↦ β j x • deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0
  have hd (j : Fin 3) : MemLp (drift j) 2 volume ∧
      norm₂ (drift j) ≤ Dβ * (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * M := by
    obtain ⟨hm, hn⟩ := hGrad j
    obtain ⟨hdm, hdn⟩ := memLp_ramp_bounded_smul (hβ j) hm hDβ (hB j)
    exact ⟨hdm, (hdn.trans (mul_le_mul_of_nonneg_left hn hDβ)).trans_eq (by ring)⟩
  have hdrift : MemLp (∑ j, drift j) 2 volume := memLp_finsetSum' _ (fun j _ ↦ (hd j).1)
  have hdriftN : norm₂ (∑ j, drift j) ≤ Dβ * SD * M := by
    refine (lpNorm_sum_le (fun j _ ↦ (hd j).1) (by norm_num)).trans ?_
    exact (Finset.sum_le_sum fun j _ ↦ (hd j).2).trans_eq (by dsimp only [SD]; rw [Finset.mul_sum, Finset.sum_mul])
  obtain ⟨h₀m, h₀n⟩ := memLp_ramp_bounded_smul hβ₀ hQ hDβ hB₀
  let Z := V + T + (∑ j, drift j) + (fun x ↦ β₀ x • Q x)
  have hZm : MemLp Z 2 volume := ((hV.add hT).add hdrift).add h₀m
  have hZN : norm₂ Z ≤ (2 + Dβ * SD + Dβ) * M := by
    have h := lpNorm_add_le (g := fun x ↦ β₀ x • Q x) ((hV.add hT).add hdrift) (by norm_num)
    have h' := lpNorm_add_le (g := ∑ j, drift j) (hV.add hT) (by norm_num)
    have h'' := lpNorm_add_le (g := T) hV (by norm_num)
    have h₀ := h₀n.trans (mul_le_mul_of_nonneg_left hQN hDβ)
    exact (h.trans (add_le_add (h'.trans (add_le_add (h''.trans (add_le_add hVN hTN))
      hdriftN)) h₀)).trans_eq (by ring)
  let θ := levelRamp A R
  have hθ₁' : |deriv θ a| ≤ N := hθ₁.trans (div_le_self hN hR)
  have hθ₂' : |deriv (deriv θ) a| ≤ N := hθ₂.trans (div_le_self hN (one_le_pow₀ hR))
  have herr : err = (2 * deriv θ a) • Z + deriv (deriv θ) a • Q := by
    funext x
    simp only [err, levelRampSliceExpression, θ, Z, drift, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply]
  rw [herr]
  have h1 := hZm.const_smul (2 * deriv θ a)
  have h2 := hQ.const_smul (deriv (deriv θ) a)
  refine ⟨h1.add h2, (lpNorm_add_le h1 (by norm_num)).trans ?_⟩
  simp only [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_two]
  have hSD : 0 ≤ SD := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hθ₁' (by norm_num)) hZN
    lpNorm_nonneg (by positivity))
    (mul_le_mul hθ₂' hQN lpNorm_nonneg hN)).trans_eq (by ring)

/-- The symbol inputs for the physical ramp tail. The spatial Fourier jets
concern the compact remainder after subtracting the exterior value. -/
structure LevelRampLowInputSymbolData (S Sξ : Set Space) (H K C B a κ : ℝ) (d : ℕ)
    (p : ST × Space → ℝ) (ext : Space → ℂ) : Prop where
  spatial : LevelWeylSymbolBounds S H K (2 * C) B d (fun ξ ↦ (κ : ℂ) - ext ξ)
    (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ)
  frequency : LevelScaledFrequencyBounds Sξ H B a d p
  fourier : LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ)
  inverse_majorant : ∃ M : Space → ℝ, Integrable M ∧
    ∀ z y, ‖𝓕⁻ (fun ξ ↦ (p ((a, z), ξ) : ℂ) - ext ξ) y‖ ≤ M y
  inverse_continuous : ∀ y, Continuous (fun z ↦ 𝓕⁻ (fun ξ ↦ (p ((a, z), ξ) : ℂ) - ext ξ) y)


/-- The low-input part of the actual midpoint ramp commutator has spatial L² cost
of order H³ times the sum of the weighted slice norms. Either neighboring level
may be used. The constant is chosen before the ramp location and width. -/
theorem weighted_level_midpoint_ramp_low_input
    {n : ℕ} {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K₀ C₀ r Dβ : ℝ} (hK : 0 < K₀) (hC : 1 ≤ C₀) (hgap : 1 ≤ K₀ / (2 * C₀))
    (hr : 0 < r) (hDβ : 0 ≤ Dβ) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧
    ∀ {A R a lo hi c B F F₀ C : ℝ} {H : ℝ → ℝ}
      {g : Fin 3 → Fin 3 → ST → ℝ} {K Δ : ℕ → ℝ},
      1 ≤ R → ContDiff ℝ ∞ H → (∀ t, 0 < H t) → H a ≤ Real.exp (-1) →
      (∀ i j, ContDiff ℝ ∞ (g i j)) → 0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      0 ≤ lo → lo < hi → 0 ≤ B → F₀ ≤ F →
      (∀ i ∈ Finset.Icc 1 n, Δ i ≤ Real.log (H a)⁻¹ / 32) →
      ∀ {ext extDot : Space → ℂ},
      let p := physicalLevelMetricComplement H g lo hi
      let pDot := levelMidpointTimeDerivative p
      LevelRampLowInputSymbolData S Sξ (H a) K₀ C₀ B a 1 (n + 13) p ext →
      LevelRampLowInputSymbolData S Sξ (H a) K₀ C₀ B a 0 (n + 13) pDot extDot →
      (∀ j : Fin 3,
        let b' := fun x ξ ↦ fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ))
          x (levelRampSpatialDirection j)
        (∀ z, ContDiff ℝ (2 * (n + 13) : ℕ) (b' z)) ∧
        (∀ z, tsupport (b' z) ⊆ Sξ) ∧
        (∀ k ≤ 2 * (n + 13), ∀ z ξ, ‖iteratedFDeriv ℝ k (b' z) ξ‖ ≤ B)) →
      ∀ {β : Fin 3 → Space → ℝ} {β₀ : Space → ℝ}, (∀ j, Measurable (β j)) → Measurable β₀ →
      (∀ j x, |β j x| ≤ Dβ) → (∀ x, |β₀ x| ≤ Dβ) →
      ∀ {w v U : Space → ℂ}, Measurable w → Measurable v →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C (H a) ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C (H a) ξ • v ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C (H a) ξ • U ξ) 2 volume →
      let err := levelMidpointRampLowInput r A R a H g lo hi β β₀ w v
      MemLp err 2 volume ∧ Real.exp (-F) * norm₂ err ≤ Cn * B * (H a) ^ 3 *
        (annularTailX (Finset.Icc 1 n) K Δ F₀ C (H a) w v +
          annularTailY (Finset.Icc 1 n) K Δ F₀ C (H a) U) := by
  obtain ⟨D, hD, hSlice⟩ := physical_level_low_slice_bound (m := n + 5) (d := n + 13)
    hS hSξ hK hC hgap hr (by omega)
  obtain ⟨N, hN, hθ⟩ := level_ramp_deriv_bounds
  let SD := ∑ j : Fin 3, (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖)
  have hSD : 0 ≤ SD := Finset.sum_nonneg fun _ _ ↦ by positivity
  let Cn := (2 * N * (2 + Dβ * SD + Dβ) + N) * D
  have hCn : 0 ≤ Cn := by unfold Cn; positivity
  refine ⟨2 * Cn, by positivity, ?_⟩
  intro A R a lo hi c B F F₀ C H g K Δ hR hH hHp hsmall hg hc hEll hlo hhi hB hF hcap
    ext extDot p pDot hp hpDot hGrad β β₀ hβ hβ₀ hBβ hB₀ w v U hw hv hw₂ hv₂ hU₂ err
  have hH₁ : H a ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hpS : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hpS' : ContDiff ℝ ∞ pDot := contDiff_levelMidpointTimeDerivative hpS
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi
  have hs' (t : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → pDot ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, hFa⟩ := hs t
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFa⟩
  have hI := integrable_physicalLevelWeyl_slice hpS.continuous hs
  have hI' := integrable_physicalLevelWeyl_slice hpS'.continuous hs'
  have hEven := physicalLevelMetricComplement_even H g lo hi
  have hEven' := levelMidpointTimeDerivative_metricComplement_even H g lo hi
  obtain ⟨hW, hV, _, hTail⟩ := annular_tail_reweight 3 (hHp a) hsmall hF hcap hw₂ hv₂ hU₂
  obtain ⟨hw', hwN⟩ := memLp_of_japaneseBracket hw hW
  obtain ⟨M, hM, hMB⟩ := hp.inverse_majorant
  obtain ⟨M', hM', hM'B⟩ := hpDot.inverse_majorant
  obtain ⟨hQW, hQWN, hQGrad⟩ := hSlice (hHp a) hH₁ hB hpS hI hEven hp.spatial
    hp.frequency hp.fourier hM hMB hp.inverse_continuous hw hw'
  obtain ⟨hQV, hQVN, _⟩ := hSlice (hHp a) hH₁ hB hpS hI hEven hp.spatial
    hp.frequency hp.fourier hM hMB hp.inverse_continuous hv hV
  obtain ⟨hQT, hQTN, _⟩ := hSlice (hHp a) hH₁ hB hpS' hI' hEven' hpDot.spatial
    hpDot.frequency hpDot.fourier hM' hM'B hpDot.inverse_continuous hw hw'
  let Q := levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) w))
  let V := levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) v))
  let T := levelMidpointHighCutoffTimeSlice r H g lo hi a (𝓕⁻ (levelTimeLowInput (H a) w))
  have hT : T = fun x ↦ (0 : ℝ) • 𝓕⁻ (levelTimeLowInput (H a) w) x -
      ∫ y, (physicalLevelWeylKernel (levelMidpointDiagonal r) pDot ((a, x), y) : ℂ) *
        (𝓕⁻ (levelTimeLowInput (H a) w)) y := by
    funext x
    simp only [T, levelMidpointHighCutoffTimeSlice, zero_smul, zero_sub,
      levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi, pDot, p]
  have hQeq (u : Space → ℂ) :
      (fun x ↦ (1 : ℝ) • u x - ∫ y,
        (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y) =
        levelMidpointHighCutoffSlice r H g lo hi a u := by
    funext x
    simp only [one_smul, levelMidpointHighCutoffSlice, levelMidpointLowKernel, p]
  rw [hQeq] at hQW hQWN hQGrad hQV hQVN
  have hscale : 0 ≤ D * B * (H a) ^ (n + 5) :=
    mul_nonneg (mul_nonneg hD hB) (pow_nonneg (hHp a).le _)
  let Bnd := D * B * (H a) ^ (n + 5) * annularTailMass w v U
  have hmassW : norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) ≤ annularTailMass w v U :=
    (le_add_of_nonneg_right lpNorm_nonneg).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hmassV : norm₂ v ≤ annularTailMass w v U :=
    (le_add_of_nonneg_left lpNorm_nonneg).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hVN : norm₂ V ≤ Bnd := hQVN.trans (mul_le_mul_of_nonneg_left hmassV hscale)
  have hQN : norm₂ Q ≤ Bnd := hQWN.trans (mul_le_mul_of_nonneg_left (hwN.trans hmassW) hscale)
  have hTN : norm₂ T ≤ Bnd := by
    rw [hT]
    exact hQTN.trans (mul_le_mul_of_nonneg_left (hwN.trans hmassW) hscale)
  have hTm : MemLp T 2 volume := hT ▸ hQT
  have hQm : MemLp Q 2 volume := hQW
  have hVm : MemLp V 2 volume := hQV
  have hG (j : Fin 3) :
      let f := fun x ↦ deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0
      MemLp f 2 volume ∧ norm₂ f ≤ (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * Bnd := by
    obtain ⟨hm, hn⟩ := hQGrad hW (levelRampSpatialDirection j) (hGrad j).1 (hGrad j).2.1 (hGrad j).2.2
    refine ⟨hm, hn.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hmassW (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD) hB)
      (pow_nonneg (hHp a).le _))).trans_eq (by unfold Bnd; ring)
  obtain ⟨hθ₁, hθ₂⟩ := hθ A R a (zero_lt_one.trans_le hR)
  obtain ⟨hm, hn⟩ := levelRampSliceExpression_bound hR hDβ hβ hβ₀ hBβ hB₀
    hQm hVm hTm hQN hVN hTN hG hN.le hθ₁ hθ₂
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [hcard, show n + 2 + 3 = n + 5 by omega] at hTail
  refine ⟨hm, ?_⟩
  calc
    _ ≤ Real.exp (-F) * ((2 * N * (2 + Dβ * SD + Dβ) + N) * Bnd) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = (Cn * B) * (Real.exp (-F) * (H a) ^ (n + 5) * annularTailMass w v U) := by
      unfold Cn Bnd
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hTail (by positivity)).trans_eq (by ring)


/-- If the inverse low profile is integrable in physical space as well as square
integrable, the differentiated physical truncation has the same gain in the
ordinary Fourier integral. The spatial L² version covers all sharp low inputs. -/
theorem physical_level_low_differentiated_truncation_fourier
    {S : Set Space} (hS : IsCompact S) {r B lo hi c : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (a : ℝ) (hH₁ : H a ≤ 1) {w : Space → ℂ} (hw₂ : MemLp w 2 volume)
    (hu₁ : Integrable (𝓕⁻ (levelTimeLowInput (H a) w))) :
    let pDot := levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)
    let u := 𝓕⁻ (levelTimeLowInput (H a) w)
    LevelScaledFrequencyBounds S (H a) B a d pDot →
    let e := physicalLevelTruncationError r pDot a u
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧ norm₂ (𝓕 e) ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        (H a) ^ m * norm₂ w := by
  intro pDot u hb
  obtain ⟨_, huC, hu₂, huN⟩ := levelTimeLowInput_inverse_memLp (hHp a) hw₂
  obtain ⟨he₁, he₂, heN⟩ := physical_level_differentiated_fourier_truncation_bound
    hS hr hB hH hHp hg hc hEll hlo hhi hm a hH₁ huC.measurable hu₁ hu₂ hb.support hb.jet
  have hF : 0 ≤ compactFourierDecayConstant d S := by unfold compactFourierDecayConstant; positivity
  have hr' : 0 ≤ (min (r / 2) 1)⁻¹ := inv_nonneg.mpr (le_min (half_pos hr).le zero_le_one)
  exact ⟨he₁, he₂, heN.trans (mul_le_mul_of_nonneg_left huN
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF hB) (pow_nonneg hr' _))
      weylMomentConstant_nonneg) (pow_nonneg (hHp a).le _)))⟩

/-- In Fourier coordinates the spatial part of the symmetric transport is the
drift times the output directional derivative, plus half the divergence times the output. -/
theorem scalarSkewDirection_levelPhysicalCoordinates {φ : ST → ℝ} {B : CT → ℝ}
    {x : CT} (hφ : DifferentiableAt ℝ φ (levelPhysicalCoordinates x))
    (hB : DifferentiableAt ℝ B x) (j : Fin 3) :
    scalarSkewDirection (scalarSpatialDirection j) B (φ ∘ levelPhysicalCoordinates) x =
      B x • deriv (fun t : ℝ ↦ φ (x.1, (levelPhysicalCoordinates x).2 +
        t • levelRampSpatialDirection j)) 0 +
        (fderiv ℝ B x (scalarSpatialDirection j) / 2) • φ (levelPhysicalCoordinates x) := by
  have hφ' := hφ.comp x levelPhysicalCoordinates.differentiableAt
  rw [scalarSkewDirection_apply hB hφ']
  congr 2
  let d := scalarSpatialDirection j
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have he (t : ℝ) : levelPhysicalCoordinates (x + t • d) =
      (x.1, (levelPhysicalCoordinates x).2 + t • levelRampSpatialDirection j) := by
    rw [map_add, map_smul]
    change (x.1 + t * 0, _) = _
    simp only [mul_zero, add_zero]
    rfl
  have h := hφ'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h' := h.congr_of_eventuallyEq
    (.of_forall fun t ↦ congrArg φ (he t).symm)
  exact h'.deriv.symm


/-- A low input and a transition-annulus midpoint force a frequency shift of size
at least the lower annular radius divided by the scale. -/
theorem norm_shift_ge_of_level_low_input {H K C : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C)) {ξ η : Space}
    (hη : H * japaneseBracket η < 1)
    (hm : (1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C) :
    (K / C) / H ≤ ‖ξ - η‖ := by
  have hout : η ∉ enlargedAnnularBand H K C :=
    fun h ↦ (not_lt_of_ge (hgap.trans h.1)) hη
  have hsep := annular_gap_le_norm_sub hH hK hC hm hout
  have heq : (1 / 2 : ℝ) • (ξ + η) - η = (1 / 2 : ℝ) • (ξ - η) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsep
  apply (div_le_iff₀ hH).2
  rw [show K / C = 2 * (K / (2 * C)) by ring]
  linarith only [hsep]

/-- The frozen frequency split is an exact decomposition of the inverse
Fourier integral of one profile. It introduces no time derivative of a sharp cutoff. -/
theorem inverse_fourier_levelTimeLowInput_add_highInput {H : ℝ} {f : Space → ℂ}
    (hf : Integrable f) :
    𝓕⁻ (levelTimeLowInput H f) + 𝓕⁻ (levelTimeHighInput H f) = 𝓕⁻ f := by
  let E := {η : Space | H * japaneseBracket η < 1}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  have hL : Integrable (levelTimeLowInput H f) := hf.indicator hE
  have hG : Integrable (levelTimeHighInput H f) :=
    hf.indicator (measurableSet_le measurable_const
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable))
  funext x
  simp only [Pi.add_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  have heq := congrFun (levelTimeLowInput_add_highInput H f)
  simp only [Pi.add_apply] at heq
  rw [← integral_add ((Real.fourierIntegral_convergent_iff (-x)).2 hL)
    ((Real.fourierIntegral_convergent_iff (-x)).2 hG)]
  apply integral_congr_ae
  exact .of_forall fun ξ ↦ by
    change _ + _ = Real.fourierChar (-inner ℝ ξ (-x)) • f ξ
    rw [← smul_add, heq ξ]

end NLW

module

public import NLW.Scalar.LiftedStationary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.Thickening

/-! # Compactly supported tests for weak stationarity

Convolution approximates a compactly supported `C¹` function and its Fréchet
derivative uniformly, with the approximants supported in a prescribed open region.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff Convolution Pointwise

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compactly supported `C¹` test in an open set has smooth approximations there,
uniformly in both value and derivative on the whole space. A single compact subset
of the open set contains the topological supports for every tolerance. -/
theorem exists_contDiff_approx_first_jet {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ U) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ K ∧
        ∀ x, dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd := hf.continuous_fderiv one_ne_zero
  obtain ⟨R, hR, hRU⟩ := hc.isCompact.exists_cthickening_subset_open hU hsub
  refine ⟨cthickening R (tsupport f), hc.isCompact.cthickening, hRU, ?_⟩
  intro ε hε
  obtain ⟨a, ha, hfa⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨b, hb, hfb⟩ := Metric.uniformContinuous_iff.mp
    ((hc.fderiv ℝ).uniformContinuous_of_continuous hd) ε hε
  let r := min R (min a b)
  have hr : 0 < r := lt_min hR (lt_min ha hb)
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hi : Integrable (φ : E → ℝ) μ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : 0 < ∫ x, φ x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg φ.nonneg' hi).mpr
    rw [φ.support_eq]
    exact measure_ball_pos μ 0 hr
  let ρ : E → ℝ := fun x ↦ φ x / (∫ y, φ y ∂μ)
  have hρ : ContDiff ℝ ∞ ρ := φ.contDiff.div_const _
  have hρn (x : E) : 0 ≤ ρ x := div_nonneg φ.nonneg hm.le
  have hρm : ∫ x, ρ x ∂μ = 1 := by
    simp only [ρ, integral_div, div_self hm.ne']
  have hρs : support ρ ⊆ ball 0 r := by
    rw [← φ.support_eq]
    intro x hx
    exact fun hz ↦ hx (by simp only [ρ, hz, zero_div])
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport.isCompact.of_isClosed_subset
    (isClosed_tsupport ρ) (closure_mono (hρs.trans φ.support_eq.symm.subset))
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let g := ρ ⋆[L, μ] f
  refine ⟨g, hρc.contDiff_convolution_left L hρ (hf.continuous.locallyIntegrable), ?_, ?_⟩
  · apply closure_minimal _ isClosed_cthickening
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset L hx
    apply mem_cthickening_of_dist_le _ z R _ (subset_tsupport f hz)
    change dist (y + z) z ≤ R
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp (hρs hy)).le.trans (min_le_left _ _)
  · intro x
    have ha' : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have hb' : r ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    have hderiv : fderiv ℝ g x =
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ), μ] fderiv ℝ f) x := by
      have hL : L.precompR E = ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ) := by
        ext c A
        rfl
      rw [← hL]
      exact (hc.hasFDerivAt_convolution_right L
        (integrable_of_integral_eq_one hρm).locallyIntegrable hf x).fderiv
    refine ⟨dist_convolution_le hε.le hρs hρn hρm hf.continuous.aestronglyMeasurable
      (fun y hy ↦ (hfa ((mem_ball.mp hy).trans_le ha')).le), ?_⟩
    rw [hderiv]
    exact dist_convolution_le hε.le hρs hρn hρm hd.aestronglyMeasurable
      (fun y hy ↦ (hfb ((mem_ball.mp hy).trans_le hb')).le)

section Stationarity

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {Z : E → E} {q : E → ℝ} {R : ℝ}

private theorem integrable_stationaryIntegrand_of_hasCompactSupport
    (hZ : Measurable Z) (hq : Measurable q)
    (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (stationaryIntegrand Z q f) μ := by
  have hd := hf.continuous_fderiv one_ne_zero
  have heval : Continuous (fun p : E × E ↦ fderiv ℝ f p.1 p.2) :=
    (hd.comp continuous_fst).clm_apply continuous_snd
  have hm : Measurable (stationaryIntegrand Z q f) :=
    (heval.measurable.comp (measurable_id.prodMk hZ)).add (hq.mul hf.continuous.measurable)
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨D, hD⟩ := hf.continuous.bounded_above_of_compact_support hc
  refine (integrable_const (C * R + D * R)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hR] with x hx
  have hz := (norm_fst_le (Z x, q x)).trans hx
  have hq' := (norm_snd_le (Z x, q x)).trans hx
  calc
    ‖stationaryIntegrand Z q f x‖
        ≤ ‖fderiv ℝ f x (Z x)‖ + ‖q x * f x‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ f x‖ * ‖Z x‖ + ‖f x‖ * ‖q x‖ := by
      rw [norm_mul, mul_comm ‖q x‖]
      exact add_le_add ((fderiv ℝ f x).le_opNorm (Z x)) le_rfl
    _ ≤ C * R + D * R := add_le_add
      (mul_le_mul (hC x) hz (norm_nonneg _) ((norm_nonneg _).trans (hC x)))
      (mul_le_mul (hD x) hq' (norm_nonneg _) ((norm_nonneg _).trans (hD x)))

/-- Weak stationarity for smooth compactly supported ambient tests with support in
`U` extends to every compactly supported `C¹` ambient test with support in `U`.
Taking `U = univ` gives the global identity. -/
theorem integral_stationaryIntegrand_eq_zero_of_contDiff_one
    {U : Set E} (hU : IsOpen U) (hZ : Measurable Z) (hq : Measurable q)
    (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ U) : (∫ x, stationaryIntegrand Z q f x ∂μ) = 0 := by
  obtain ⟨K, hK, hKU, happrox⟩ := exists_contDiff_approx_first_jet hU hf hc hsub
  have hfi := integrable_stationaryIntegrand_of_hasCompactSupport hZ hq hR hf hc
  let B := max R 0 + max R 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let A := B * μ.real univ
  have hA : 0 ≤ A := mul_nonneg hB measureReal_nonneg
  apply eq_of_forall_dist_le
  intro δ hδ
  let ε := δ / (A + 1)
  have hden : 0 < A + 1 := add_pos_of_nonneg_of_pos hA zero_lt_one
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨g, hg, hgK, hclose⟩ := happrox ε hε
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hgi := integrable_stationaryIntegrand_of_hasCompactSupport hZ hq hR
    (hg.of_le (by simp)) hgc
  rw [← hstationary g hg hgc (hgK.trans hKU), dist_eq_norm, ← integral_sub hfi hgi]
  have herror : ∀ᵐ x ∂μ,
      ‖stationaryIntegrand Z q f x - stationaryIntegrand Z q g x‖ ≤ ε * B := by
    filter_upwards [hR] with x hx
    have hz := (norm_fst_le (Z x, q x)).trans (hx.trans (le_max_left R 0))
    have hqx := (norm_snd_le (Z x, q x)).trans (hx.trans (le_max_left R 0))
    obtain ⟨hv, hd⟩ := hclose x
    rw [dist_comm, dist_eq_norm] at hv hd
    have heq : stationaryIntegrand Z q f x - stationaryIntegrand Z q g x =
        (fderiv ℝ f x - fderiv ℝ g x) (Z x) + q x * (f x - g x) := by
      simp only [stationaryIntegrand, _root_.sub_apply, mul_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖(fderiv ℝ f x - fderiv ℝ g x) (Z x)‖ + ‖q x * (f x - g x)‖ :=
        norm_add_le _ _
      _ ≤ ‖fderiv ℝ f x - fderiv ℝ g x‖ * ‖Z x‖ + ‖f x - g x‖ * ‖q x‖ := by
        rw [norm_mul, mul_comm ‖q x‖]
        exact add_le_add ((fderiv ℝ f x - fderiv ℝ g x).le_opNorm (Z x)) le_rfl
      _ ≤ ε * B := by
        rw [mul_add]
        exact add_le_add (mul_le_mul hd hz (norm_nonneg _) hε.le)
          (mul_le_mul hv hqx (norm_nonneg _) hε.le)
  calc
    _ ≤ ∫ _ : E, ε * B ∂μ := norm_integral_le_of_norm_le (integrable_const _) herror
    _ = ε * A := by rw [integral_const, smul_eq_mul, mul_comm (μ.real univ), mul_assoc]
    _ ≤ ε * (A + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    _ = δ := div_mul_cancel₀ δ hden.ne'

end Stationarity

end NLW

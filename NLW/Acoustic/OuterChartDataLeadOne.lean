module

public import NLW.Acoustic.OuterChartDataEdge
public import NLW.Angular.IncidentSeries
public import NLW.Angular.OutgoingAdjust
import NLW.Angular.CircleReconstruction
import NLW.Angular.Weights
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading primitives agree at `κ = 1`

Sections 4.1 and 4.3. At `κ = 1` the inward and the outgoing waves are the same cosines `a₀(y) cos
θ`, and the outgoing roots are the incoming radial frequencies `λ_i`. Both leading potentials are
the primitives of mean zero divided by `-2 λ_i`, so they agree at `κ = 1`.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

/-- The common value at `κ = 1` of the leading primitives. -/
@[expose] def outerChartLeadOne (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (y θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N, incidentAmplitude N Λ lam y *
    Real.sin (angularPhase (angularLabel N i) (angularOffset N i) θ) / (-2 * angularRadial N Λ i)

private theorem radial_ne_zero {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) :
    angularRadial N Λ i ≠ 0 := by
  have h₁ := (angular_radial_bounds hN (Λ : ℝ) i).1
  have h₂ : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32 := by positivity
  exact (h₂.trans_le h₁).ne'

/-- The sum of the leading outgoing primitives at `κ = 1`. -/
theorem outerChartPrimitiveSum_one (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (e : ℝ)
    (z : InwardTraceParameters) :
    outerChartPrimitiveSum N Λ lam e 1 z = outerChartLeadOne N Λ lam z.1 z.2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (outgoing_incident_primitive_trace N Λ lam e i z.1 z.2).trans ?_
  let c := incidentAmplitude N Λ lam z.1
  have hsin (s : ℝ) : (∫ t in (0 : ℝ)..s, c * Real.cos t) = c * Real.sin s := by
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]
  have hz : (∫ s in (0 : ℝ)..(2 * Real.pi), c * Real.sin s) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_two_pi,
      sub_self, mul_zero]
  unfold anglePrimitive
  dsimp only [c] at hsin hz
  simp only [hsin, hz, zero_div, sub_zero]

/-- The normalized radial primitive of a wave on one lattice line is the primitive of mean
zero of its profile divided by `-2 s`, where `s` is the radial frequency of the line. -/
private theorem reconstruct_line_primitive {q : WaveLattice} (hq : q.1 ≠ 0) {d : ℕ} {s : ℝ}
    (hs : quadValue q.2 / (d : ℝ) = s) (hs₀ : s ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g (2 * Real.pi))
    (hm : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0)
    (hd : ∀ t, HasDerivAt g (f t / (-2 * (s : ℂ))) t) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (latticeRadialPrimitive d (lineWaveCoefficients q f)) θ x =
      g (waveLatticePhase d θ x q) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀
  have hrad (k : ℤ) : quadValue (k • q).2 / (d : ℝ) = (k : ℝ) * s := by
    rw [← hs]
    change (((k • q.2.1 : ℤ) : ℝ) + Real.sqrt 2 * ((k • q.2.2 : ℤ) : ℝ)) / (d : ℝ) =
      (k : ℝ) * (((q.2.1 : ℝ) + Real.sqrt 2 * (q.2.2 : ℝ)) / (d : ℝ))
    simp only [smul_eq_mul, Int.cast_mul]
    ring
  have hc : latticeRadialPrimitive d (lineWaveCoefficients q f) = lineWaveCoefficients q g := by
    funext r
    by_cases hr : r ∈ Set.range (fun k : ℤ ↦ k • q)
    · obtain ⟨k, rfl⟩ := hr
      change latticeRadialPrimitive d (lineWaveCoefficients q f) (k • q) =
        lineWaveCoefficients q g (k • q)
      unfold latticeRadialPrimitive
      rw [line_wave_coefficients_apply_zsmul hq, line_wave_coefficients_apply_zsmul hq, hrad]
      rcases eq_or_ne k 0 with rfl | hk
      · have h₁ := (fourierCoeffOn_zero_eq_zero_iff Real.two_pi_pos g).2 hm
        rw [h₁]
        simp
      · have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have h₁ := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk (f := g)
          (f' := fun t ↦ (-2 * (s : ℂ))⁻¹ * f t)
          (fun t _ ↦ by
            have h₂ := hd t
            rwa [div_eq_inv_mul] at h₂)
          ((continuous_const.mul hf).intervalIntegrable _ _)
        have h₂ : g (2 * Real.pi) = g 0 := by
          have h₃ := hp 0
          rwa [zero_add] at h₃
        have h₃ : AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (-2 * (s : ℂ))⁻¹ * f t) k =
            (-2 * (s : ℂ))⁻¹ * AddCircle.fourierCoeffOn Real.two_pi_pos f k :=
          AddCircle.fourierCoeffOn_const_mul f (-2 * (s : ℂ))⁻¹ k Real.two_pi_pos
        have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI := Complex.I_ne_zero
        rw [h₁, h₂, h₃, sub_self, mul_zero, zero_sub, Complex.ofReal_mul, Complex.ofReal_intCast]
        push_cast
        field_simp
        ring
    · have h₁ (h : ℝ → ℂ) : lineWaveCoefficients q h r = 0 := by
        by_contra h₂
        exact hr (support_line_embedding_subset q _ h₂)
      unfold latticeRadialPrimitive
      rw [h₁, h₁, zero_div]
  rw [hc]
  exact lattice_reconstruct_line_wave_coefficients hq hg hp d θ x

/-- The leading inward potential at `κ = 1` and `x = 0` is the common value of the leading
primitives. -/
theorem incidentPrimitive_one_re {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) (lam : ℝ × ℝ → ℝ)
    (y θ : ℝ × ℝ) :
    (incidentPrimitive (incidentLabels hN hΛ) lam 1 y θ 0).re = outerChartLeadOne N Λ lam y θ := by
  let labels := incidentLabels hN hΛ
  let A := incidentAmplitude N Λ lam y
  let f (i : AngularIndex N) (t : ℝ) : ℂ :=
    (incidentWave N Λ lam i (1, y, t + angularOffset N i) : ℂ)
  let g (i : AngularIndex N) (t : ℝ) : ℂ :=
    ((A * Real.sin (t + angularOffset N i) / (-2 * angularRadial N Λ i) : ℝ) : ℂ)
  have hr (i : AngularIndex N) := radial_ne_zero hN (zero_lt_four.trans_le hΛ) i
  have hfe (i : AngularIndex N) (t : ℝ) :
      f i t = ((A * Real.cos (t + angularOffset N i) : ℝ) : ℂ) :=
    congrArg Complex.ofReal (burgWave_one _ _ _ _ _ _)
  have hf (i : AngularIndex N) : ContDiff ℝ ∞ (f i) := by
    have h₁ : f i = fun t ↦ ((A * Real.cos (t + angularOffset N i) : ℝ) : ℂ) := funext (hfe i)
    rw [h₁]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_id.add contDiff_const)))
  have hfp (i : AngularIndex N) : Function.Periodic (f i) (2 * Real.pi) := fun t ↦ by
    rw [hfe, hfe, add_right_comm, Real.cos_add_two_pi]
  have hg (i : AngularIndex N) : ContDiff ℝ ∞ (g i) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_id.add contDiff_const))).div_const _)
  have hgp (i : AngularIndex N) : Function.Periodic (g i) (2 * Real.pi) := fun t ↦ by
    change ((A * Real.sin (t + 2 * Real.pi + angularOffset N i) / _ : ℝ) : ℂ) = _
    rw [add_right_comm, Real.sin_add_two_pi]
  have hgm (i : AngularIndex N) : (∫ t in (0 : ℝ)..(2 * Real.pi), g i t) = 0 := by
    have h₁ : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin (t + angularOffset N i)) = 0 := by
      rw [intervalIntegral.integral_comp_add_right (fun t ↦ Real.sin t), integral_sin, zero_add,
        add_comm (2 * Real.pi), Real.cos_add_two_pi, sub_self]
    have h₂ : (∫ t in (0 : ℝ)..(2 * Real.pi), A * Real.sin (t + angularOffset N i) /
        (-2 * angularRadial N Λ i)) = 0 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, h₁, mul_zero,
        zero_div]
    change (∫ t in (0 : ℝ)..(2 * Real.pi), ((_ : ℝ) : ℂ)) = 0
    rw [intervalIntegral.integral_ofReal, h₂, Complex.ofReal_zero]
  have hgd (i : AngularIndex N) (t : ℝ) :
      HasDerivAt (g i) (f i t / (-2 * (angularRadial N Λ i : ℂ))) t := by
    have h₁ := ((((hasDerivAt_id t).add_const (angularOffset N i)).sin).const_mul A).div_const
      (-2 * angularRadial N Λ i)
    refine h₁.ofReal_comp.congr_deriv ?_
    rw [hfe, id, mul_one]
    push_cast
    rfl
  have h₁ := lattice_reconstruct_radial_primitive_finset_sum (s := Finset.univ)
    (c := fun i ↦ incidentLineCoefficients labels i (incidentWave N Λ lam i) 1 y
      (angularOffset N i)) (fun i _ ↦ rapid_lattice_line_wave_coefficients
        (labels.angular_ne_zero i) (hf i) (hfp i)) labels.d θ 0
  have h₂ (i : AngularIndex N) : latticeReconstruct labels.d (latticeRadialPrimitive labels.d
      (incidentLineCoefficients labels i (incidentWave N Λ lam i) 1 y (angularOffset N i))) θ 0 =
        ((A * Real.sin (angularPhase (angularLabel N i) (angularOffset N i) θ) /
          (-2 * angularRadial N Λ i) : ℝ) : ℂ) := by
    refine (reconstruct_line_primitive (labels.angular_ne_zero i) (labels.radial_eq i) (hr i)
      (hf i).continuous (hg i) (hgp i) (hgm i) (hgd i) θ 0).trans ?_
    change ((A * Real.sin (waveLatticePhase labels.d θ 0 (labels.q i) + angularOffset N i) / _ :
      ℝ) : ℂ) = _
    rw [labels.wave_lattice_phase_add_eq, mul_zero, sub_zero]
  change (latticeReconstruct labels.d (latticeRadialPrimitive labels.d
    (fun q ↦ ∑ i, incidentLineCoefficients labels i (incidentWave N Λ lam i) 1 y
      (angularOffset N i) q)) θ 0).re = _
  rw [h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i, ← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

end NLW

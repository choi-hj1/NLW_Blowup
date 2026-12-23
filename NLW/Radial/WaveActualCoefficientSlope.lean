module

public import NLW.Radial.WaveActualCoefficientFast
public import NLW.Radial.WavePacketActualIncident
public import NLW.Angular.InitialProfile

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading fast coefficient and the slope of the incident waves

Section 3.4, (3.27) and Section 6.1. The leading fast coefficient `G̃₀` satisfies `2 ∂ₓ G̃₀ = ∑
q_i`, where `q_i` are the incident waves. Hence twice its second axial derivative is the sum of the
derivatives of the incident waves in the phase, times `-λ_i`. In the coordinates of a chart the
slope of the incident waves used in the wave test is `χ κ²` times this quantity, where `χ` is its
cutoff. The profile of the incident waves is assumed rapidly decaying and the waves are assumed to
be incident waves.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

variable {a : ℝ}

private theorem hasDerivAt_axial {G : SphereTracePoint → ℝ} {κ x : ℝ}
    {v : (ℝ × ℝ) × (ℝ × ℝ)} (hG : DifferentiableAt ℝ G ((κ, x), v)) :
    HasDerivAt (fun t : ℝ => G ((κ, t), v)) (fderiv ℝ G ((κ, x), v) ((0, 1), 0)) x := by
  have h : HasDerivAt (fun t : ℝ => (((κ, t), v) : SphereTracePoint)) ((0, 1), 0) x :=
    ((hasDerivAt_const x κ).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x v)
  exact hG.hasFDerivAt.comp_hasDerivAt x h

/-- Section 3.4, (3.27): twice the second axial derivative of the leading coefficient is the axial
derivative of the sum of the incident waves. -/
theorem two_mul_waveActualAxial_F0 {N Λ : ℕ} {δ : ℝ} {labels : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam)
    (hF : RapidProfile a univ p.F0.representative)
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i)) {κ : ℝ} (hκa : a < κ)
    (hκ : 1 - δ < κ) (x : ℝ) (y θ : ℝ × ℝ) :
    2 * waveActualAxial p.F0 labels.d ((κ, x), (y, θ)) = ∑ i : AngularIndex N,
      -angularRadial N Λ i * deriv (fun w => incidentWave N Λ lam i (κ, y, w))
        (angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x) := by
  let G := waveActualTrace p.F0 labels.d
  let z : profileDomain a := ⟨(κ, y), hκa.le, mem_univ _⟩
  have hG (t : ℝ) : ContDiffAt ℝ ∞ G ((κ, t), (y, θ)) :=
    contDiffAt_waveActualTrace hF labels.d hκa
  have hfirst (t : ℝ) : fderiv ℝ G ((κ, t), (y, θ)) ((0, 1), 0) = qIn N Λ lam κ y θ t / 2 := by
    have h₂ := hasDerivAt_axial ((hG t).differentiableAt (by simp))
    have h₃ := hasDerivAt_lattice_series_along labels.d θ 0 0 1 t (p.F0 z).rapid_coe
    simp only [smul_zero, add_zero, mul_one, zero_add] at h₃
    change HasDerivAt (latticeReconstruct labels.d (p.F0 z) θ) _ t at h₃
    have h₄ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₃.differentiableAt.hasDerivAt
    have h₅ : (fun t : ℝ => G ((κ, t), (y, θ))) =
        Complex.reCLM ∘ latticeReconstruct labels.d (p.F0 z) θ := funext fun t => by
      change (latticeReconstruct labels.d (p.F0.representative z) θ t).re = _
      rw [funext (p.F0.representative_apply z)]
      rfl
    rw [h₅] at h₂
    have h₆ := congrArg Complex.re (p.two_mul_deriv_reconstruct_F0 z θ t)
    rw [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at h₆
    rw [h₂.unique h₄, ← h₆, mul_div_cancel_left₀ _ two_ne_zero]
    rfl
  have hsecond : DifferentiableAt ℝ (fun v => fderiv ℝ G v ((0, 1), 0)) ((κ, x), (y, θ)) :=
    (((hG x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have h₂ := hasDerivAt_axial hsecond
  rw [funext hfirst] at h₂
  have h₃ (i : AngularIndex N) : HasDerivAt (fun t => incidentWave N Λ lam i
      (κ, y, angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * t))
      (-angularRadial N Λ i * deriv (fun w => incidentWave N Λ lam i (κ, y, w))
        (angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x)) x := by
    have h₄ : ContDiffAt ℝ ∞ (incidentWave N Λ lam i) (κ, y, angularPhase (angularLabel N i)
        (angularOffset N i) θ - angularRadial N Λ i * x) := by
      have ho : IsOpen {w : ℝ × (ℝ × ℝ) × ℝ | 1 - δ < w.1} :=
        isOpen_lt continuous_const continuous_fst
      refine (hQ i).1.contDiffAt (mem_of_superset (ho.mem_nhds hκ) fun w hw => ?_)
      have hw' : 1 - δ < w.1 := hw
      exact hw'.le
    have h₅ : DifferentiableAt ℝ (fun w => incidentWave N Λ lam i (κ, y, w))
        (angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x) :=
      DifferentiableAt.comp (g := incidentWave N Λ lam i) (f := fun w : ℝ => (κ, y, w)) _
        (h₄.differentiableAt (by simp)) (by fun_prop)
    have h₆ := ((hasDerivAt_id' x).const_mul (angularRadial N Λ i)).const_sub
      (angularPhase (angularLabel N i) (angularOffset N i) θ)
    have h₇ := h₅.hasDerivAt.scomp x h₆
    refine h₇.congr_deriv ?_
    rw [mul_one, smul_eq_mul]
  have h₄ : HasDerivAt (fun t => qIn N Λ lam κ y θ t / 2) ((∑ i : AngularIndex N,
      -angularRadial N Λ i * deriv (fun w => incidentWave N Λ lam i (κ, y, w))
        (angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x)) / 2) x :=
    (HasDerivAt.fun_sum fun i _ => h₃ i).div_const 2
  rw [show waveActualAxial p.F0 labels.d ((κ, x), (y, θ)) = _ from h₂.unique h₄,
    mul_div_cancel₀ _ two_ne_zero]

/-- The slope of the incident waves in the coordinates of a chart is `χ κ²` times twice the second
axial derivative of the leading fast coefficient. -/
theorem wavePacketIncidentSlope_eq_waveActualAxial {N Λ : ℕ} {δ : ℝ}
    {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam)
    (hF : RapidProfile a univ p.F0.representative)
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i)) {ε x : ℝ}
    (hκa : a < 1 + ε * x) (hκ : 1 - δ < 1 + ε * x) (χ : Space → ℝ) (c : UnitSphere) (R : ℝ)
    (Θ : ℝ × ℝ) (y : UnitSphere) :
    wavePacketIncidentSlope N Λ ε lam χ Θ (wavePacketCoordinates c R (y, x)) =
      χ (wavePacketCoordinates c R (y, x)) * ((1 + ε * x) ^ 2 * (2 * waveActualAxial p.F0 labels.d
        ((1 + ε * x, x), (frameProjection c (ε • R • (y : Space)), (2 * Real.pi) • Θ +
          ((Λ : ℝ) / labels.P) • frameProjection c (R • (y : Space)))))) := by
  rw [two_mul_waveActualAxial_F0 p hF hQ hκa hκ, wavePacketIncidentSlope, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ : wavePacketCoordinates c R (y, x) 0 = x := rfl
  have h₁ : wavePacketCoordinates c R (y, x) 1 = (frameProjection c (R • (y : Space))).1 := rfl
  have h₂ : wavePacketCoordinates c R (y, x) 2 = (frameProjection c (R • (y : Space))).2 := rfl
  have h₃ : frameProjection c (ε • R • (y : Space)) =
      (ε * (frameProjection c (R • (y : Space))).1,
        ε * (frameProjection c (R • (y : Space))).2) := by
    rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]
    rfl
  have h₈ (u : ℝ) := deriv_comp_add_const (f := fun w => incidentWave N Λ lam i
    (1 + ε * x, (ε * (frameProjection c (R • (y : Space))).1,
      ε * (frameProjection c (R • (y : Space))).2), w)) (angularOffset N i) u
  rw [h₀, h₁, h₂, h₃, h₈]
  set b := frameProjection c (R • (y : Space))
  have h₄ : ((angularLabel N i).1 : ℝ) * (2 * Real.pi * Θ.1) + ((angularLabel N i).2 : ℝ) *
      (2 * Real.pi * Θ.2) + ⟪waveShiftVector (angularRadial N Λ i) (angularWaveVector N Λ i).1
        (angularWaveVector N Λ i).2, wavePacketCoordinates c R (y, x)⟫_ℝ + angularOffset N i =
      angularPhase (angularLabel N i) (angularOffset N i)
        ((2 * Real.pi) • Θ + ((Λ : ℝ) / labels.P) • b) - angularRadial N Λ i * x := by
    have h₅ : ⟪waveShiftVector (angularRadial N Λ i) (angularWaveVector N Λ i).1
        (angularWaveVector N Λ i).2, wavePacketCoordinates c R (y, x)⟫_ℝ =
        -angularRadial N Λ i * x + (angularWaveVector N Λ i).1 * b.1 +
          (angularWaveVector N Λ i).2 * b.2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x * -angularRadial N Λ i + b.1 * (angularWaveVector N Λ i).1 +
        b.2 * (angularWaveVector N Λ i).2 = _
      ring
    have h₆ : (Λ : ℝ) * (angularLabel N i).1 / labels.P = (angularWaveVector N Λ i).1 := by
      rw [← labels.angular_eq i]
      exact congrArg Prod.fst (labels.wave_vector_eq i)
    have h₇ : (Λ : ℝ) * (angularLabel N i).2 / labels.P = (angularWaveVector N Λ i).2 := by
      rw [← labels.angular_eq i]
      exact congrArg Prod.snd (labels.wave_vector_eq i)
    rw [h₅, ← h₆, ← h₇, angularPhase]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h₄]
  ring

end NLW

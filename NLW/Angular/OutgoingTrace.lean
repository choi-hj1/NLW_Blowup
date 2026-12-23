module

public import NLW.Angular.OutgoingIncident
public import NLW.Angular.IncidentTrace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching the finite outgoing field

The outgoing modes are evaluated at their transported phases. At the transition,
the time derivative splits into the fast incoming axial derivative and a sum of
fixed-angle Burgers derivatives.
-/

public section

open scoped BigOperators ContDiff Interval

namespace NLW

/-- The outgoing radial frequency of an incident angular mode. -/
@[expose] noncomputable def outgoingAngularRoot (N Λ : ℕ) (i : AngularIndex N) : ℝ → ℝ :=
  outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i))

/-- The outgoing phase with the original angular label and offset. -/
@[expose] noncomputable def outgoingAngularPhase (N Λ : ℕ) (ε : ℝ) (i : AngularIndex N)
    (κ : ℝ) (θ : ℝ × ℝ) : ℝ :=
  angularPhase (angularLabel N i) (angularOffset N i) θ -
    (∫ t in (1 : ℝ)..κ, outgoingAngularRoot N Λ i t) / ε

/-- The finite outgoing field at its transported phases. -/
@[expose] noncomputable def qOut (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (ε κ : ℝ)
    (y θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N,
    outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (κ, y, outgoingAngularPhase N Λ ε i κ θ)

/-- The lattice representation gives the same transported angular phase. -/
theorem IncidentLabels.outgoing_angular_phase_eq {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (ε : ℝ) (i : AngularIndex N) (κ : ℝ) (θ : ℝ × ℝ) :
    outgoingAngularPhase N Λ ε i κ θ =
      angularPhase (labels.q i).1 (angularOffset N i) θ -
        (∫ t in (1 : ℝ)..κ,
          outgoingRoot (quadValue (labels.q i).1 / (labels.P : ℝ))
            (planarNormSq ((Λ : ℝ) * (labels.q i).1.1 / labels.P,
              (Λ : ℝ) * (labels.q i).1.2 / labels.P)) t) / ε := by
  rw [labels.temporal_eq i, labels.wave_vector_eq i, labels.angular_eq i]
  rfl

/-- At the interface the outgoing root equals the incoming axial frequency. -/
@[simp] theorem outgoingAngularRoot_one (N Λ : ℕ) (i : AngularIndex N) :
    outgoingAngularRoot N Λ i 1 = angularRadial N Λ i :=
  outgoing_root_one _ _

/-- At the interface the transported phase is the original angular phase. -/
@[simp] theorem outgoingAngularPhase_one (N Λ : ℕ) (ε : ℝ)
    (i : AngularIndex N) (θ : ℝ × ℝ) :
    outgoingAngularPhase N Λ ε i 1 θ = angularPhase (angularLabel N i) (angularOffset N i) θ := by
  simp only [outgoingAngularPhase, intervalIntegral.integral_same, zero_div, sub_zero]

private theorem continuous_outgoing_root (n K : ℝ) : Continuous (outgoingRoot n K) := by
  by_cases hn : n = 0
  · subst n
    unfold outgoingRoot
    simp only [mul_zero, zero_mul, div_zero]
    exact continuous_const
  have hd : Continuous (outgoingDiscriminant n K) :=
    continuous_const.sub (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
  exact continuous_const.div
    (continuous_const.mul (continuous_const.add (Real.continuous_sqrt.comp hd)))
    (fun t => mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne')

private theorem contDiffAt_outgoing_root_integral {n K κ : ℝ} (hn : n ≠ 0)
    (hD : 0 < outgoingDiscriminant n K κ) :
    ContDiffAt ℝ ∞ (fun u => ∫ t in (1 : ℝ)..u, outgoingRoot n K t) κ := by
  have hd : Continuous (outgoingDiscriminant n K) :=
    continuous_const.sub (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
  let S := {u : ℝ | 0 < outgoingDiscriminant n K u}
  have ho : IsOpen S := isOpen_lt continuous_const hd
  have hi (u : ℝ) := ((continuous_outgoing_root n K).integral_hasStrictDerivAt 1 u).hasDerivAt
  have hderiv : deriv (fun u => ∫ t in (1 : ℝ)..u, outgoingRoot n K t) =
      outgoingRoot n K := funext fun u => (hi u).deriv
  have h : ContDiffOn ℝ ∞ (fun u => ∫ t in (1 : ℝ)..u, outgoingRoot n K t) S := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen ho).mpr
    refine ⟨fun u _ => (hi u).differentiableAt.differentiableWithinAt, ?_⟩
    rw [hderiv]
    exact fun _ hu => (contDiffAt_outgoing_root hn hu).contDiffWithinAt
  exact (h κ hD).contDiffAt (ho.mem_nhds hD)

/-- The phase rate is minus the current outgoing radial frequency divided by `ε`. -/
theorem hasDerivAt_outgoingAngularPhase (N Λ : ℕ) (ε κ : ℝ)
    (i : AngularIndex N) (θ : ℝ × ℝ) :
    HasDerivAt (fun t => outgoingAngularPhase N Λ ε i t θ)
      (-(outgoingAngularRoot N Λ i κ / ε)) κ :=
  (((continuous_outgoing_root _ _).integral_hasStrictDerivAt 1 κ).hasDerivAt.div_const ε).const_sub _

private theorem angular_temporal_pos {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    0 < angularTemporal N i :=
  zero_lt_one.trans_le (angular_temporal_bounds hN i).1

private theorem contDiff_incidentAmplitude {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
  (contDiff_const.mul hlam).div_const _

/-- The finite outgoing field matches the actual incoming field at zero axial phase. -/
theorem qOut_one_eq_qIn_one_zero (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (ε : ℝ)
    (y θ : ℝ × ℝ) : qOut N Λ lam ε 1 y θ = qIn N Λ lam 1 y θ 0 := by
  simp only [qOut, qIn, outgoingAngularPhase_one, outgoingIncidentWave_one,
    mul_zero, sub_zero, incidentWave, burgWave_one]

private theorem hasDerivAt_qIn_one_zero_sum (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (y θ : ℝ × ℝ) :
    HasDerivAt (qIn N Λ lam 1 y θ)
      (∑ i : AngularIndex N, incidentAmplitude N Λ lam y * angularRadial N Λ i *
        Real.sin (angularPhase (angularLabel N i) (angularOffset N i) θ)) 0 := by
  unfold qIn
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_const_mul (x := (0 : ℝ)) (angularRadial N Λ i)).const_sub
    (angularPhase (angularLabel N i) (angularOffset N i) θ)).cos.const_mul
      (incidentAmplitude N Λ lam y)
  simp only [incidentWave, burgWave_one]
  refine h.congr_deriv ?_
  simp only [mul_zero, sub_zero]
  ring


/-- The slow part of the time derivative at the interface, evaluated using
the Burgers equation and the prescribed cosine data. -/
@[expose] noncomputable def qOutSlowTrace (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (y θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N,
    let a := incidentAmplitude N Λ lam y
    let s := angularRadial N Λ i
    let n := angularTemporal N i
    let z := angularPhase (angularLabel N i) (angularOffset N i) θ
    (-fderiv ℝ (incidentAmplitude N Λ lam) y (incidentVelocity N Λ i) * Real.cos z +
      (s / n) * a * Real.cos z + (s ^ 2 / n) * a ^ 2 * Real.cos z * Real.sin z)

private theorem outgoing_coefficients_one {N Λ : ℕ} (i : AngularIndex N)
    (hn : angularTemporal N i ≠ 0) :
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    outgoingIncidentVelocity n k 1 = incidentVelocity N Λ i ∧
      outgoingIncidentLinear n (planarNormSq k) 1 = angularRadial N Λ i / n ∧
      outgoingIncidentNonlinear n (planarNormSq k) 1 = angularRadial N Λ i ^ 2 / n := by
  dsimp only
  have hs : outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) 1 =
      angularRadial N Λ i := outgoingAngularRoot_one N Λ i
  simp only [outgoingIncidentVelocity, outgoingIncidentLinear, outgoingIncidentNonlinear,
    outgoingGap, sub_self, mul_zero, zero_mul, sub_zero, hs, incidentVelocity, true_and]
  field_simp [hn]
  trivial

private theorem hasDerivAt_outgoing_mode_one {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hlam : ContDiff ℝ ∞ lam) (ε : ℝ)
    (i : AngularIndex N) (y θ : ℝ × ℝ)
    (hp : (1, y, angularPhase (angularLabel N i) (angularOffset N i) θ) ∈
      outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)) :
    let a := incidentAmplitude N Λ lam
    let s := angularRadial N Λ i
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let z := angularPhase (angularLabel N i) (angularOffset N i) θ
    HasDerivAt
      (fun t => outgoingIncidentWave n k a (t, y, outgoingAngularPhase N Λ ε i t θ))
      (-fderiv ℝ a y (incidentVelocity N Λ i) * Real.cos z +
        (s / n) * a y * Real.cos z + (s ^ 2 / n) * a y ^ 2 * Real.cos z * Real.sin z +
        (1 / ε) * (a y * s * Real.sin z)) 1 := by
  dsimp only
  let a := incidentAmplitude N Λ lam
  let s := angularRadial N Λ i
  let n := angularTemporal N i
  let k := angularWaveVector N Λ i
  let z := angularPhase (angularLabel N i) (angularOffset N i) θ
  let v := incidentVelocity N Λ i
  let Q := outgoingIncidentWave n k a
  have hn : n ≠ 0 := (angular_temporal_pos hN i).ne'
  have ha : ContDiff ℝ ∞ a := contDiff_incidentAmplitude hlam
  have hQ := (contDiffAt_outgoingIncidentWave hn ha hp).differentiableAt (by simp)
  have hpath : HasDerivAt (fun t => (t, y, outgoingAngularPhase N Λ ε i t θ))
      (1, 0, -(s / ε)) 1 :=
    (hasDerivAt_id' 1).prodMk ((hasDerivAt_const 1 y).prodMk
      (by simpa only [outgoingAngularRoot_one] using hasDerivAt_outgoingAngularPhase N Λ ε 1 i θ))
  have h := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 1 hpath
    (by simp only [outgoingAngularPhase_one, z] :
      ((1 : ℝ), y, z) = (1, y, outgoingAngularPhase N Λ ε i 1 θ))
  have htt : HasDerivAt (fun t : ℝ => (t, y, z)) (1, 0, 0) 1 :=
    (hasDerivAt_id' 1).prodMk (hasDerivAt_const 1 (y, z))
  have ht := (hQ.hasFDerivAt.comp_hasDerivAt 1 htt).deriv
  change deriv (fun t => Q (t, y, z)) 1 = fderiv ℝ Q (1, y, z) (1, 0, 0) at ht
  have hz := (hQ.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z (1 : ℝ)).prodMk ((hasDerivAt_const z y).prodMk
      (hasDerivAt_id' z)))).deriv
  change deriv (fun w => Q (1, y, w)) z = fderiv ℝ Q (1, y, z) (0, 0, 1) at hz
  have hangle : deriv (fun w => Q (1, y, w)) z = -(a y * Real.sin z) := by
    simp only [Q, outgoingIncidentWave_one]
    rw [((Real.hasDerivAt_cos z).const_mul (a y)).deriv, mul_neg]
  have hy : fderiv ℝ Q (1, y, z) (0, v, 0) = fderiv ℝ a y v * Real.cos z := by
    have hspace : HasDerivAt (fun u : ℝ => ((1 : ℝ), y + u • v, z)) (0, v, 0) 0 := by
      simpa only [one_smul] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
        ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y).prodMk (hasDerivAt_const 0 z))
    have h₁ := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hspace
      (by simp : ((1 : ℝ), y, z) = (1, y + (0 : ℝ) • v, z))
    have h₂ := ((ha.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y) (by simp)).mul_const (Real.cos z)
    change HasDerivAt (fun u : ℝ => Q (1, y + u • v, z)) _ 0 at h₁
    simp only [Q, outgoingIncidentWave_one] at h₁
    exact h₁.unique (by simpa only [Function.comp_apply, one_smul] using h₂)
  obtain ⟨hv, hlinear, hnonlinear⟩ := outgoing_coefficients_one (Λ := Λ) i hn
  have hpde := outgoingIncidentWave_pde hn ha hp
  change deriv (fun t => Q (t, y, z)) 1 +
    fderiv ℝ Q (1, y, z) (0, outgoingIncidentVelocity n k 1, 0) -
    outgoingIncidentLinear n (planarNormSq k) 1 * Q (1, y, z) +
    outgoingIncidentNonlinear n (planarNormSq k) 1 * Q (1, y, z) *
      deriv (fun w => Q (1, y, w)) z = 0 at hpde
  have hvalue : Q (1, y, z) = a y * Real.cos z := outgoingIncidentWave_one _ _ _ _ _
  change outgoingIncidentVelocity n k 1 = v at hv
  change outgoingIncidentLinear n (planarNormSq k) 1 = s / n at hlinear
  change outgoingIncidentNonlinear n (planarNormSq k) 1 = s ^ 2 / n at hnonlinear
  rw [hv, hlinear, hnonlinear, hy, hvalue, hangle] at hpde
  have hsplit : (1, 0, -(s / ε)) =
      ((1, 0, 0) : ℝ × (ℝ × ℝ) × ℝ) + (-(s / ε)) • (0, 0, 1) := by simp
  refine h.congr_deriv ?_
  rw [hsplit, map_add, map_smul, smul_eq_mul, ← ht, ← hz, hangle]
  linear_combination hpde

/-- The outgoing time derivative is the incoming axial derivative divided by
`ε`, plus the explicit slow trace. -/
theorem hasDerivAt_qOut_one {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (y θ : ℝ × ℝ) :
    HasDerivAt (fun t => qOut N Λ lam ε t y θ)
      ((1 / ε) * deriv (qIn N Λ lam 1 y θ) 0 + qOutSlowTrace N Λ lam y θ) 1 := by
  have hΛ' : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  obtain ⟨δ, hδ, hright⟩ := exists_outgoingAngular_right_extension hN hΛ'
  have hm : (1 : ℝ) ∈ Set.Icc 1 (1 + δ) := ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : AngularIndex N) _ =>
    hasDerivAt_outgoing_mode_one hN hlam ε i y θ (hright lam hrange i 1 hm y _)
  have hin := (hasDerivAt_qIn_one_zero_sum N Λ lam y θ).deriv
  rw [hin, Finset.mul_sum]
  unfold qOutSlowTrace
  rw [add_comm, ← Finset.sum_add_distrib]
  exact h

/-- The split for the outgoing time derivative expressed with `deriv`. -/
theorem deriv_qOut_one {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (y θ : ℝ × ℝ) :
    deriv (fun t => qOut N Λ lam ε t y θ) 1 =
      (1 / ε) * deriv (qIn N Λ lam 1 y θ) 0 + qOutSlowTrace N Λ lam y θ :=
  (hasDerivAt_qOut_one hN hΛ hlam hrange ε y θ).deriv

/-- In terms of the prescribed angular potential, the outgoing value is its time
derivative and the fast term is its planar angular Laplacian times `-1 / (4 * ε)`. -/
theorem qOut_potential_trace {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (y θ : ℝ × ℝ) :
    let Q := angularPotential N (incidentAmplitude N Λ lam y)
    qOut N Λ lam ε 1 y θ = fderiv ℝ Q θ (angularTime N) ∧
      HasDerivAt (fun t => qOut N Λ lam ε t y θ)
        ((1 / ε) * (-(angularSecond Q (angularX N Λ) θ +
          angularSecond Q (angularY N Λ) θ) / 4) + qOutSlowTrace N Λ lam y θ) 1 := by
  obtain ⟨_, _, htrace⟩ := exists_incident_trace hN hΛ
  obtain ⟨hvalue, haxial⟩ := (htrace lam hlam hrange).2 y θ
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  refine ⟨(qOut_one_eq_qIn_one_zero N Λ lam ε y θ).trans hvalue, ?_⟩
  simpa only [haxial.deriv] using hasDerivAt_qOut_one hN₁ hΛ₀ hlam hrange ε y θ


private theorem contDiffAt_outgoing_mode {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hlam : ContDiff ℝ ∞ lam) (ε κ : ℝ) (y θ : ℝ × ℝ)
    (i : AngularIndex N)
    (hd : 0 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ)
    (hp : (κ, y, outgoingAngularPhase N Λ ε i κ θ) ∈
      outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam) (p.1, p.2.1, outgoingAngularPhase N Λ ε i p.1 p.2.2))
      (κ, y, θ) := by
  have hn := (angular_temporal_pos hN i).ne'
  have hi := contDiffAt_outgoing_root_integral hn hd
  have hang : ContDiffAt ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        angularPhase (angularLabel N i) (angularOffset N i) p.2.2) (κ, y, θ) := by
    unfold angularPhase
    exact ((contDiffAt_const.mul contDiffAt_snd.snd.fst).add
      (contDiffAt_const.mul contDiffAt_snd.snd.snd)).add contDiffAt_const
  have hphase : ContDiffAt ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => outgoingAngularPhase N Λ ε i p.1 p.2.2)
      (κ, y, θ) :=
    hang.sub ((hi.comp (κ, y, θ) contDiffAt_fst).div_const ε)
  exact (contDiffAt_outgoingIncidentWave hn (contDiff_incidentAmplitude hlam) hp).comp
    (κ, y, θ) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hphase))

private theorem exists_common_outgoing_discriminant (N Λ : ℕ) :
    ∃ r > (0 : ℝ), ∀ (i : AngularIndex N) (κ : ℝ), κ ≤ 1 + r →
      0 < outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ := by
  let d (i : AngularIndex N) := outgoingDiscriminant (angularTemporal N i)
    (planarNormSq (angularWaveVector N Λ i))
  have hc (i : AngularIndex N) : Continuous (d i) :=
    continuous_const.sub (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
  let S := ⋂ i : AngularIndex N, {u : ℝ | 0 < d i u}
  have ho : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)
  have hm : (1 : ℝ) ∈ S := by
    refine Set.mem_iInter.mpr fun i => ?_
    change 0 < d i 1
    norm_num [d, outgoingDiscriminant]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 1 hm
  refine ⟨r / 2, by positivity, fun i κ hκ => ?_⟩
  rcases le_total κ 1 with ht | ht
  · have hk : 0 ≤ planarNormSq (angularWaveVector N Λ i) := by
      unfold planarNormSq
      positivity
    exact zero_lt_one.trans_le (one_le_outgoing_discriminant hk ht)
  · have hnear : κ ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
      linarith only [hκ, hr]
    exact Set.mem_iInter.mp (hball hnear) i

/-- One right extension, uniform over all admissible envelopes, supports every
mode and joint smoothness of the assembled field on the extended half-line. -/
theorem exists_qOut_right_extension {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ (i : AngularIndex N) (κ : ℝ), κ ≤ 1 + δ → ∀ y z,
        (κ, y, z) ∈ outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam)) ∧
      ∀ (ε κ : ℝ), κ ≤ 1 + δ → ∀ y θ : ℝ × ℝ,
        ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          qOut N Λ lam ε p.1 p.2.1 p.2.2) (κ, y, θ) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hΛ' : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  obtain ⟨δ, hδ, hext⟩ := exists_outgoingAngular_right_extension hN₁ hΛ'
  obtain ⟨r, hr, hdisc⟩ := exists_common_outgoing_discriminant N Λ
  refine ⟨min δ r, lt_min hδ hr, fun lam hlam hrange => ?_⟩
  have hmem (i : AngularIndex N) (κ : ℝ) (hκ : κ ≤ 1 + min δ r) (y : ℝ × ℝ) (z : ℝ) :
      (κ, y, z) ∈ outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam) := by
    rcases le_total κ 1 with h | h
    · exact (outgoingAngularWave_backward hN hΛ' hrange i h y z).1
    · exact hext lam hrange i κ ⟨h, hκ.trans (add_le_add le_rfl (min_le_left _ _))⟩ y z
  refine ⟨hmem, fun ε κ hκ y θ => ?_⟩
  unfold qOut
  exact ContDiffAt.sum fun i _ =>
    contDiffAt_outgoing_mode hN₁ hlam ε κ y θ i
      (hdisc i κ (hκ.trans (add_le_add le_rfl (min_le_right _ _)))) (hmem i κ hκ y _)

private theorem abs_mul_cos_le (u z : ℝ) : |u * Real.cos z| ≤ |u| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The slow trace is uniformly bounded in the angular variables by the envelope
derivative bound and explicit mode coefficients. The bound is independent of `ε`. -/
theorem abs_qOutSlowTrace_le {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {D : ℝ}
    (hlam : Differentiable ℝ lam) (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ y, ‖fderiv ℝ lam y‖ ≤ D) (y θ : ℝ × ℝ) :
    let M : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
    |qOutSlowTrace N Λ lam y θ| ≤
      ∑ i : AngularIndex N, M *
        (D * ‖incidentVelocity N Λ i‖ + |angularRadial N Λ i / angularTemporal N i| +
          |angularRadial N Λ i ^ 2 / angularTemporal N i| * M) := by
  let M : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  let a := incidentAmplitude N Λ lam
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have ha : a = fun y => M * lam y := by
    funext w
    unfold a M incidentAmplitude
    ring
  have ha₀ : |a y| ≤ M := by
    rw [ha, abs_mul, abs_of_nonneg hM, abs_of_nonneg (hrange y).1]
    exact mul_le_of_le_one_right hM (hrange y).2
  have hder (v : ℝ × ℝ) : |fderiv ℝ a y v| ≤ M * (D * ‖v‖) := by
    rw [ha, fderiv_const_mul (hlam y)]
    change |M * fderiv ℝ lam y v| ≤ _
    rw [abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ lam y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _))) hM
  have hsq : |a y| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha₀ 2
  dsimp only
  unfold qOutSlowTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  dsimp only
  let v := incidentVelocity N Λ i
  let b := angularRadial N Λ i / angularTemporal N i
  let c := angularRadial N Λ i ^ 2 / angularTemporal N i
  let z := angularPhase (angularLabel N i) (angularOffset N i) θ
  change |-fderiv ℝ a y v * Real.cos z + b * a y * Real.cos z +
    c * a y ^ 2 * Real.cos z * Real.sin z| ≤ M * (D * ‖v‖ + |b| + |c| * M)
  calc
    _ ≤ |-fderiv ℝ a y v * Real.cos z| + |b * a y * Real.cos z| +
        |c * a y ^ 2 * Real.cos z * Real.sin z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * (D * ‖v‖) + |b| * M + |c| * M ^ 2 := by
      gcongr
      · exact (abs_mul_cos_le _ _).trans (by rw [abs_neg]; exact hder v)
      · exact (abs_mul_cos_le _ _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha₀ (abs_nonneg _))
      · calc
          _ ≤ |c * a y ^ 2 * Real.cos z| := by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          _ ≤ |c * a y ^ 2| := abs_mul_cos_le _ _
          _ ≤ |c| * M ^ 2 := by
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = _ := by ring

end NLW

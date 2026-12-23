module

public import NLW.Angular.InitialProfile
public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.IncidentCoupling

import NLW.Angular.LabelDistinct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The first resonant inward equation

The incident Burgers equation gives the order-one inward transport equation
after Fourier extraction. The quadratic term on a line is the axial derivative
of the self-convolution, with its coefficient of one half.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

private theorem initial_residual_one_apply {a : ℝ} (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (u : SlowProfile a)
    (hu : 2 * fastAxialDerivation d (F 0) = u)
    (z : profileDomain a) {q : WaveLattice} (hq : latticeInwardSymbol P d Λ q = 0) :
    let D := inwardProfileOperators a P d Λ
    profileResidualCoeff D (kappa a) (ell a ℓ) 1 F H Gb z q =
      profileMixed D (F 0) z q - u z q +
        (z.val.1 : ℂ) ^ 2 / 2 * latticeAxialDerivative d (latticeConv (u z) (u z)) q := by
  intro D
  have hk : D.fast (kappa a) = 0 := by
    change fastAxialDerivation d (kappa a) = 0
    rw [kappa, fastAxialDerivation, fastDirectionalDerivation_zeroMode]
  have hleib (v w : SlowProfile a) : D.fast (v * w) = v * D.fast w + w * D.fast v :=
    (fastAxialDerivation d).leibniz v w
  have hu' : 2 * D.fast (F 0) = u := hu
  rw [profileResidualCoeff_one_eq_incident D _ _ F H Gb hk hleib, hu']
  simp only [sub_eq_add_neg, SlowProfile.add_apply, inward_profile_principal_apply, D, hq,
    Complex.ofReal_zero, zero_mul, zero_add]
  change _ + (kappa a ^ 2 * u * D.fast u) z q = _ + _
  congr 1
  have hprod : D.fast (u * u) = 2 * (u * D.fast u) := by rw [hleib, two_mul]
  have hκ (v : SlowProfile a) : (kappa a ^ 2 * v) z q = (z.val.1 : ℂ) ^ 2 * v z q := by
    rw [pow_two, mul_assoc]
    simp only [kappa, zeroMode_mul_apply, Function.comp_apply, Complex.ofRealCLM_apply, pow_two,
      mul_assoc]
  rw [mul_assoc, hκ]
  have h := congrArg (fun v : SlowProfile a ↦ v z q) hprod
  change fastAxialDerivation d (u * u) z q = _ at h
  simp only [fastAxialDerivation, fastDirectionalDerivation_apply, SlowProfile.mul_apply,
    two_mul, SlowProfile.add_apply] at h
  rw [latticeAxialDerivative, h]
  rw [SlowProfile.mul_apply]
  ring

private theorem mixed_zero_of_coefficient_zero {a : ℝ} (P d Λ : ℕ)
    (f : SlowProfile a) (z : profileDomain a) (q : WaveLattice)
    (h : ∀ w : profileDomain a, f w q = 0) :
    profileMixed (inwardProfileOperators a P d Λ) f z q = 0 := by
  have hd (v : ProfilePoint) : directionalDerivation v f z q = 0 := by
    rw [directionalDerivation_apply, fderivWithin_congr'
      (f := fun _ : ProfilePoint ↦ (0 : ℂ))
      (fun x hx ↦ (f.representative_apply ⟨x, hx⟩ q).trans (h ⟨x, hx⟩)) z.property]
    simp
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe, kappaDerivation,
    spatialDerivation₁, spatialDerivation₂, two_mul, SlowProfile.add_apply,
    fastTemporalDerivation_apply, fastSpatialDerivation₁_apply, fastSpatialDerivation₂_apply,
    hd, mul_zero, add_zero]

private theorem mixed_mul_damping {a : ℝ} {P d Λ : ℕ} (hP : 0 < P)
    (f u : SlowProfile a) (hu : 2 * fastAxialDerivation d f = u)
    (z : profileDomain a) (q : WaveLattice) (hq : q.1 ≠ 0) (b : ℝ)
    (hs : quadValue q.2 / (d : ℝ) = quadValue q.1 / (P : ℝ) * b) :
    (b : ℂ) * profileMixed (inwardProfileOperators a P d Λ) f z q +
      directionalDerivation (1, latticeVelocity Λ q.1) u z q = 0 := by
  let n : ℝ := quadValue q.1 / P
  let k₁ : ℝ := (Λ : ℝ) * q.1.1 / P
  let k₂ : ℝ := (Λ : ℝ) * q.1.2 / P
  let L := fderivWithin ℝ (fun y ↦ f.representative y q) (profileDomain a) z.val
  have hn : n ≠ 0 := by
    apply div_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')
    intro hz
    exact hq (quad_value_injective (hz.trans (by norm_num [quadValue] : quadValue (0 : ℤ × ℤ) = 0).symm))
  have hvel : latticeVelocity Λ q.1 = (2 * n)⁻¹ • (k₁, k₂) :=
    lattice_velocity_eq_frequency_ratio Λ hP hq
  have hdir (v : ProfilePoint) :
      directionalDerivation v u z q = 2 * (Complex.I * (-(n : ℂ) * (b : ℂ))) * L v := by
    rw [← hu, two_mul, map_add, SlowProfile.add_apply]
    have hcomm : directionalDerivation v (fastAxialDerivation d f) =
        fastAxialDerivation d (directionalDerivation v f) :=
      directionalDerivation_fastDirectionalDerivation v d 0 1 f
    simp only [hcomm,
      fastAxialDerivation_apply, directionalDerivation_apply, hs,
      Complex.ofReal_mul]
    change Complex.I * (-((n : ℂ) * (b : ℂ))) * L v +
      Complex.I * (-((n : ℂ) * (b : ℂ))) * L v = _
    ring
  have hv : ((1, latticeVelocity Λ q.1) : ProfilePoint) =
      (1, 0, 0) + (2 * n)⁻¹ • (k₁ • (0, 1, 0) + k₂ • (0, 0, 1)) := by
    rw [hvel]
    simp
  rw [hdir, hv, map_add, map_smul, map_add, map_smul, map_smul]
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe, kappaDerivation,
    spatialDerivation₁, spatialDerivation₂, two_mul, SlowProfile.add_apply,
    fastTemporalDerivation_apply, fastSpatialDerivation₁_apply, fastSpatialDerivation₂_apply,
    directionalDerivation_apply]
  change (b : ℂ) * (Complex.I * (n : ℂ) * L (1, 0, 0) +
    Complex.I * (n : ℂ) * L (1, 0, 0) + Complex.I * (k₁ : ℂ) * L (0, 1, 0) +
    Complex.I * (k₂ : ℂ) * L (0, 0, 1)) + _ = 0
  simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hn]
  push_cast
  ring

section Incident

variable {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
  {a δ : ℝ} {lam : ℝ × ℝ → ℝ}

local notation "labels" => incidentLabels hN hΛ
local notation "C" => fun z : ProfilePoint ↦ incidentCoefficients (labels) lam (Prod.fst z) (Prod.snd z)
local notation "line" => fun (i : AngularIndex N) (z : ProfilePoint) ↦
  incidentLineCoefficients (labels) i (incidentWave N Λ lam i) (Prod.fst z) (Prod.snd z) (angularOffset N i)

variable (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))

include hQ

private theorem support_initial_line {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    (i : AngularIndex N) :
    Function.support (line i z) ⊆ (labels).incidentResonances i := by
  intro q hq
  obtain ⟨hres, ha⟩ := ((hQ i).resonant_line hN hΛ hz z.2 (angularOffset N i)).2.2.1 hq
  refine ⟨⟨ha, hres⟩, ?_⟩
  have hr : q ∈ range (fun k : ℤ ↦ k • (labels).q i) := support_line_embedding_subset _ _ hq
  obtain ⟨k, rfl⟩ := hr
  let m := ((labels).q i).1
  change m.1 * (k * m.2) - m.2 * (k * m.1) = 0
  ring

/-- Restricting the total incident coefficient to one incident direction recovers
the prescribed wave on that line, including its phase and its zero mean. -/
theorem restrict_angular_line_incident_self {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    (i : AngularIndex N) :
    restrictAngularLine ((labels).q i).1 (C z) = line i z := by
  classical
  funext q
  by_cases hdet : angularLabelDet ((labels).q i).1 q.1 = 0
  · rw [restrictAngularLine, ite_eq_left hdet]
    change ∑ j, line j z q = line i z q
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    by_contra hne
    have hjq := support_initial_line hN hΛ hQ hz j hne
    exact hjq.1.1 (angular_label_eq_zero_of_det_eq_zero
      ((labels).angular_label_det_ne_zero hj.symm) hdet hjq.2)
  · rw [restrictAngularLine, ite_eq_right hdet]
    by_contra hne
    exact hdet (support_initial_line hN hΛ hQ hz i (Ne.symm hne)).2

private theorem incident_self_support {z : ProfilePoint} (hz : 1 - δ ≤ z.1) :
    Function.support (C z) ⊆ (labels).nonzeroAngularResonances := by
  intro q hq
  by_contra h
  apply hq
  change ∑ i, line i z q = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hi
  exact h (support_initial_line hN hΛ hQ hz i hi).1

/-- At a nonzero resonance on an incident line, the full incident square has
exactly the self-convolution of the prescribed shifted wave on that line. -/
theorem incident_self_conv_on_line {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    (i : AngularIndex N) {q : WaveLattice} (hq : q ∈ (labels).incidentResonances i) :
    latticeConv (C z) (C z) q = latticeConv (line i z) (line i z) q := by
  rw [lattice_conv_incident_coefficients_eq_on_incident hN hΛ hQ hz z.2
    (incident_self_support hN hΛ hQ hz) i hq,
    restrict_angular_line_incident_self hN hΛ hQ hz i]

/-- The full incident square has zero coefficient at each nonzero angular
resonance in a direction distinct from all incident directions. -/
theorem incident_self_conv_off_lines {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    latticeConv (C z) (C z) q = 0 :=
  lattice_conv_incident_coefficients_eq_zero_of_off_incident hN hΛ hQ hz z.2
    (incident_self_support hN hΛ hQ hz) hq

/-- The axial derivative of the incident self-convolution on any nonzero primitive
harmonic is the axial derivative of that incident line's self-convolution. -/
theorem incident_self_axial_conv_on_primitive {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    let q := k • (labels).primitiveGenerator i
    latticeAxialDerivative (labels).d (latticeConv (C z) (C z)) q =
      latticeAxialDerivative (labels).d (latticeConv (line i z) (line i z)) q := by
  intro q
  have hq : q ∈ (labels).incidentResonances i :=
    (labels).primitive_harmonic_mem_incident_resonances i hk
  exact congrArg (latticeCharDerivativeMultiplier (labels).d 0 1 q * ·)
    (incident_self_conv_on_line hN hΛ hQ hz i hq)

/-- The axial derivative of the incident self-convolution vanishes at nonzero
angular resonances in every direction distinct from the incident directions. -/
theorem incident_self_axial_conv_off_lines {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    latticeAxialDerivative (labels).d (latticeConv (C z) (C z)) q = 0 := by
  rw [latticeAxialDerivative, incident_self_conv_off_lines hN hΛ hQ hz hq, mul_zero]

private theorem incident_coeff_off_lines {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) : C z q = 0 := by
  change ∑ i, line i z q = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hne
  exact hq.2 i (support_initial_line hN hΛ hQ hz i hne).2

private theorem incident_coeff_on_line {z : ProfilePoint} (hz : 1 - δ ≤ z.1)
    (i : AngularIndex N) {q : WaveLattice} (hq : q ∈ (labels).incidentResonances i) :
    C z q = line i z q := by
  have h := congrFun (restrict_angular_line_incident_self hN hΛ hQ hz i) q
  rwa [restrictAngularLine, ite_eq_left hq.2] at h

/-- Fourier extraction of the conservative Burgers equation for one shifted
incident wave. It holds on all lattice modes, including fractional harmonics
of the original incident generator. -/
theorem incident_line_fourier_burgers {z : ProfilePoint} (hz : 1 - δ < z.1)
    (i : AngularIndex N) (q : WaveLattice) :
    let b := angularDamping N Λ i
    let v := incidentVelocity N Λ i
    fderiv ℝ (fun x ↦ line i x q) z (1, v) +
      ((b : ℂ) * line i z q + ((-b * z.1 ^ 2 / 2 : ℝ) : ℂ) *
        latticeAxialDerivative (labels).d (latticeConv (line i z) (line i z)) q) = 0 := by
  intro b v
  let Q := incidentWave N Λ lam i
  let n := angularTemporal N i
  let φ := angularOffset N i
  let U (x : ProfilePoint) (θ : ℝ) := (Q (x.1, x.2, θ + φ) : ℂ)
  let u : Set ProfilePoint := {x | 1 - δ < x.1}
  have hopen : IsOpen u := isOpen_lt continuous_const continuous_fst
  have hU : ContDiffOn ℝ 1 U.uncurry (u ×ˢ univ) := by
    have hm : ContDiff ℝ 1 (fun x : ProfilePoint × ℝ ↦ (x.1.1, x.1.2, x.2 + φ)) := by
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((hQ i).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp hm.contDiffOn
        (fun _ hx ↦ (show 1 - δ < _ from hx.1).le))
  have hUs : ContDiff ℝ ∞ (U z) :=
    Complex.ofRealCLM.contDiff.comp ((hQ i).contDiff_angle_shift hz.le z.2 φ)
  have hUp : Function.Periodic (U z) (2 * Real.pi) := by
    intro θ
    change (Q (z.1, z.2, θ + 2 * Real.pi + φ) : ℂ) = _
    rw [add_right_comm θ (2 * Real.pi) φ]
    exact congrArg Complex.ofReal (((hQ i).2.2.2.1 z.1 hz.le z.2).1 (θ + φ))
  have hn : n ≠ 0 := (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
  have hs : quadValue ((labels).q i).2 / ((labels).d : ℝ) = n * b := by
    rw [(labels).radial_eq i]
    change angularRadial N Λ i = n * (angularRadial N Λ i / n)
    rw [mul_div_left_comm, div_self hn, mul_one]
  have heq (θ : ℝ) :
      fderiv ℝ (fun x ↦ U x θ) z (1, v) +
        ((b : ℂ) * U z θ + ((-b * z.1 ^ 2 / 2 : ℝ) : ℂ) *
          ((↑(-(quadValue ((labels).q i).2 / ((labels).d : ℝ))) : ℂ) *
            deriv (fun t ↦ U z ((1 : ℝ) * t) * U z t) θ)) = 0 := by
    let X := (z.1, z.2, θ + φ)
    let L := fderiv ℝ Q X
    have ho : IsOpen {x : ℝ × (ℝ × ℝ) × ℝ | 1 - δ < x.1} :=
      isOpen_lt continuous_const continuous_fst
    have hd : HasFDerivAt Q L X := by
      apply DifferentiableAt.hasFDerivAt
      exact (((hQ i).1.mono (fun x hx ↦ (show 1 - δ < x.1 from hx).le)).differentiableOn
        (by simp) X hz).differentiableAt (ho.mem_nhds hz)
    have hplane : HasFDerivAt (fun x : ProfilePoint ↦ (x.1, x.2, θ + φ))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod (0 : ProfilePoint →L[ℝ] ℝ))) z :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (θ + φ) z))
    have hslow : fderiv ℝ (fun x ↦ U x θ) z (1, v) = (L (1, v, 0) : ℂ) := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hd.comp z hplane)).fderiv
      exact DFunLike.congr_fun h (1, v)
    have hangle : HasDerivAt (fun t : ℝ ↦ (z.1, z.2, t + φ)) (0, 0, 1) θ :=
      (hasDerivAt_const θ z.1).prodMk
        ((hasDerivAt_const θ z.2).prodMk ((hasDerivAt_id' θ).add_const φ))
    have hqangle := hd.comp_hasDerivAt θ hangle
    have hprod := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hqangle.mul hqangle)
    have hder : deriv (fun t ↦ U z t * U z t) θ =
        (↑(L (0, 0, 1) * Q X + Q X * L (0, 0, 1)) : ℂ) := by
      have hh : (fun t ↦ U z t * U z t) =
          (fun t ↦ ((Q (z.1, z.2, t + φ) * Q (z.1, z.2, t + φ) : ℝ) : ℂ)) :=
        funext fun t ↦ (Complex.ofReal_mul _ _).symm
      rw [hh]
      exact hprod.deriv
    let c := n * b ^ 2 * z.1 ^ 2 * Q X
    have hchar : L (1, v, c) = -b * Q X := (hQ i).2.1 X hz.le
    have hsplit : ((1, v, c) : ℝ × (ℝ × ℝ) × ℝ) = (1, v, 0) + c • (0, 0, 1) := by
      simp
    rw [hsplit, map_add, map_smul] at hchar
    simp only [one_mul, hslow, hder, hs]
    change (↑(L (1, v, 0)) : ℂ) + ((b : ℂ) * (Q X : ℂ) + _ ) = 0
    push_cast
    change L (1, v, 0) + c * L (0, 0, 1) = -b * Q X at hchar
    have hcast := congrArg Complex.ofReal hchar
    push_cast at hcast
    dsimp only [c] at hcast
    push_cast at hcast
    linear_combination hcast
  have h := line_wave_coefficients_transport hopen (show z ∈ u from hz) (1, v)
    ((labels).angular_ne_zero i) Nat.one_pos (labels).d hUs hUp hU hUs hUp (b : ℂ)
    ((-b * z.1 ^ 2 / 2 : ℝ) : ℂ) (S := fun _ ↦ 0)
    (by simpa only [Nat.cast_one] using heq) q
  have hzero : lineWaveCoefficients ((labels).q i) (fun _ : ℝ ↦ (0 : ℂ)) q = 0 := by
    by_cases hr : q ∈ range (fun k : ℤ ↦ k • (labels).q i)
    · obtain ⟨k, rfl⟩ := hr
      simp only [line_wave_coefficients_apply_zsmul ((labels).angular_ne_zero i),
        AddCircle.fourierCoeffOn_eq_integral, smul_zero, intervalIntegral.integral_zero]
    · exact line_embedding_apply_of_not_mem_range _ hr
  simpa only [one_nsmul, Nat.cast_one, hzero, incidentLineCoefficients, U, Q, φ] using h

variable (p : InitialProfile a (incidentLabels hN hΛ) lam) (ha : 1 - δ ≤ a)

include ha

/-- The order-one residual vanishes at every nonzero angular resonance off the
incident lines. Both the mixed term and the quadratic term vanish separately. -/
theorem initial_residual_one_off_incident (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) {q : WaveLattice}
    (hq : q ∈ (labels).offIncidentResonances) :
    profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z q = 0 := by
  have hu : 2 * fastAxialDerivation (labels).d (F 0) = p.qIn :=
    (congrArg (fun f : SlowProfile a ↦ 2 * fastAxialDerivation (labels).d f) hF).trans
      p.two_mul_fastAxialDerivation_F0
  have hzero (w : profileDomain a) : p.qIn w q = 0 :=
    (p.qIn_apply w q).trans
      (incident_coeff_off_lines hN hΛ hQ (z := w.val) (ha.trans w.property.1) hq)
  have hFzero (w : profileDomain a) : F 0 w q = 0 := by
    rw [hF, p.F0_apply, latticeRadialPrimitive, ← p.qIn_apply w q, hzero w, zero_div]
  have hs : (p.qIn z : WaveLattice → ℂ) = C z.val := funext (p.qIn_apply z)
  have hconv : latticeAxialDerivative (labels).d (latticeConv (p.qIn z) (p.qIn z)) q = 0 :=
    (congrArg (fun c : WaveLattice → ℂ ↦ latticeAxialDerivative (labels).d (latticeConv c c) q) hs).trans
      (incident_self_axial_conv_off_lines hN hΛ hQ (z := z.val) (ha.trans z.property.1) hq)
  calc
    _ = profileMixed (inwardProfileOperators a (labels).P (labels).d Λ) (F 0) z q -
        p.qIn z q + (z.val.1 : ℂ) ^ 2 / 2 *
          latticeAxialDerivative (labels).d (latticeConv (p.qIn z) (p.qIn z)) q :=
      initial_residual_one_apply (labels).P (labels).d Λ ℓ F H Gb p.qIn hu z hq.1.2
    _ = 0 := by
      rw [mixed_zero_of_coefficient_zero (labels).P (labels).d Λ (F 0) z q hFzero, hzero z, hconv]
      ring

private theorem initial_residual_one_on_primitive_interior (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) (hz : a < z.val.1)
    (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z (k • (labels).primitiveGenerator i) = 0 := by
  let q := k • (labels).primitiveGenerator i
  let b := angularDamping N Λ i
  let v := incidentVelocity N Λ i
  let A := latticeAxialDerivative (labels).d (latticeConv (line i z.val) (line i z.val)) q
  let D := inwardProfileOperators a (labels).P (labels).d Λ
  have hq : q ∈ (labels).incidentResonances i :=
    (labels).primitive_harmonic_mem_incident_resonances i hk
  have hu : 2 * fastAxialDerivation (labels).d (F 0) = p.qIn :=
    (congrArg (fun f : SlowProfile a ↦ 2 * fastAxialDerivation (labels).d f) hF).trans
      p.two_mul_fastAxialDerivation_F0
  have hval (w : profileDomain a) : p.qIn w q = line i w.val q :=
    (p.qIn_apply w q).trans (incident_coeff_on_line hN hΛ hQ (ha.trans w.property.1) i hq)
  have hop : IsOpen {x : ProfilePoint | a < x.1} := isOpen_lt continuous_const continuous_fst
  have hevent : ∀ᶠ x in nhds z.val, a < x.1 := hop.mem_nhds hz
  have hder : directionalDerivation (1, v) p.qIn z q =
      fderiv ℝ (fun x ↦ line i x q) z.val (1, v) := by
    rw [directionalDerivation_apply, fderivWithin_of_mem_nhds
      (show profileDomain a ∈ nhds z.val from hevent.mono fun x hx ↦ ⟨hx.le, mem_univ x.2⟩)]
    have he : Filter.EventuallyEq (nhds z.val) (fun x ↦ p.qIn.representative x q)
        (fun x ↦ line i x q) := hevent.mono fun x hx ↦
      (p.qIn.representative_apply ⟨x, hx.le, mem_univ _⟩ q).trans (hval ⟨x, hx.le, mem_univ _⟩)
    exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (1, v)
  have hpde := incident_line_fourier_burgers hN hΛ hQ (ha.trans_lt hz) i q
  change fderiv ℝ (fun x ↦ line i x q) z.val (1, v) +
    ((b : ℂ) * line i z.val q + ((-b * z.val.1 ^ 2 / 2 : ℝ) : ℂ) * A) = 0 at hpde
  rw [← hder, ← hval] at hpde
  push_cast at hpde
  have hmix := mixed_mul_damping (Λ := Λ) (labels).P_pos (F 0) p.qIn hu z q hq.1.1 b
    ((labels).primitive_harmonic_radial_eq_temporal_mul_damping hN i k)
  rw [(labels).primitive_harmonic_velocity_eq i hk] at hmix
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((div_pos (pow_pos (Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)) 2)
      (by norm_num)).trans_le (angular_damping_bounds hN (Λ : ℝ) i).1).ne'
  apply (mul_eq_zero.mp (show (b : ℂ) * profileResidualCoeff D (kappa a) (ell a ℓ)
    1 F H Gb z q = 0 from ?_)).resolve_left hb
  have hs : (p.qIn z : WaveLattice → ℂ) = C z.val := funext (p.qIn_apply z)
  have hconv : latticeAxialDerivative (labels).d (latticeConv (p.qIn z) (p.qIn z)) q = A :=
    (congrArg (fun c : WaveLattice → ℂ ↦ latticeAxialDerivative (labels).d (latticeConv c c) q) hs).trans
      (incident_self_axial_conv_on_primitive hN hΛ hQ (z := z.val) (ha.trans z.property.1) i hk)
  have hrewrite : profileResidualCoeff D (kappa a) (ell a ℓ) 1 F H Gb z q =
      profileMixed D (F 0) z q - p.qIn z q + (z.val.1 : ℂ) ^ 2 / 2 *
        latticeAxialDerivative (labels).d (latticeConv (p.qIn z) (p.qIn z)) q :=
    initial_residual_one_apply (labels).P (labels).d Λ ℓ F H Gb p.qIn hu z hq.1.2
  rw [hrewrite, hconv]
  change (b : ℂ) * profileMixed D (F 0) z q + directionalDerivation (1, v) p.qIn z q = 0 at hmix
  linear_combination hmix - hpde

/-- The order-one residual vanishes at every nonzero harmonic of an arbitrary
primitive incident line, including at the left endpoint of the slow slab. -/
theorem initial_residual_one_on_primitive (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z (k • (labels).primitiveGenerator i) = 0 := by
  let q := k • (labels).primitiveGenerator i
  let r := profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
    (kappa a) (ell a ℓ) 1 F H Gb
  let U : Set ProfilePoint := Ioi a ×ˢ univ
  have hsub : U ⊆ profileDomain a := fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  have hclosure : closure U = profileDomain a := by
    simp only [U, closure_prod_eq, closure_Ioi, closure_univ, profileDomain]
  rw [← r.representative_apply z q]
  have hc := (r.locallyRapid_representative.contDiffOn q).continuousOn z.val z.property
  apply (hc.mono hsub).eq_const_of_mem_closure (by rw [hclosure]; exact z.property)
  intro x hx
  rw [r.representative_apply (z := ⟨x, hsub hx⟩)]
  exact initial_residual_one_on_primitive_interior hN hΛ hQ p ha ℓ F H Gb hF
    ⟨x, hsub hx⟩ hx.1 i hk

/-- The prescribed incident primitive cancels the order-one residual at each
resonant mode with nonzero angular label. The higher profile coefficients and
the order-zero slow potentials may be chosen independently. -/
theorem initial_residual_one_eq_zero (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) {q : WaveLattice}
    (hq : q ∈ (labels).nonzeroAngularResonances) :
    profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z q = 0 := by
  classical
  by_cases h : ∃ i, angularLabelDet ((labels).q i).1 q.1 = 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk, rfl⟩ := ((labels).mem_incident_resonances_iff i).mp ⟨hq, hi⟩
    exact initial_residual_one_on_primitive hN hΛ hQ p ha ℓ F H Gb hF z i hk
  · exact initial_residual_one_off_incident hN hΛ hQ p ha ℓ F H Gb hF z
      ⟨hq, fun i hi ↦ h ⟨i, hi⟩⟩

/-- The nonzero-angular resonant projection of the order-one inward residual
is the zero slow profile. -/
theorem initial_residual_one_resonant_projection (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) :
    SlowProfile.mask (labels).nonzeroAngularResonances
      (profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
        (kappa a) (ell a ℓ) 1 F H Gb) = 0 := by
  apply SlowProfile.ext
  intro z q
  rw [SlowProfile.mask_apply, SlowProfile.zero_apply]
  by_cases hq : q ∈ (labels).nonzeroAngularResonances
  · rw [indicator_of_mem hq]
    exact initial_residual_one_eq_zero hN hΛ hQ p ha ℓ F H Gb hF z hq
  · exact indicator_of_notMem hq _

end Incident

/-- Restricting an initial profile to a later closed slab preserves the actual
incident coefficients and the normalized primitive. -/
noncomputable def InitialProfile.restrictSlab {N Λ : ℕ} {a b : ℝ}
    {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam)
    (hab : a ≤ b) : InitialProfile b labels lam := by
  let h := p.rapid_incident_coefficients.restrict_slab hab
  let u : SlowProfile b := SlowProfile.ofRapid _ h
  let liftPoint (z : profileDomain b) : profileDomain a :=
    ⟨z.val, hab.trans z.property.1, z.property.2⟩
  have hu (z : profileDomain b) (q : WaveLattice) :
      u z q = incidentCoefficients labels lam z.val.1 z.val.2 q :=
    SlowProfile.ofRapid_apply _ h z q
  have hs (z : profileDomain b) :
      (u z : WaveLattice → ℂ) = p.qIn (liftPoint z) :=
    funext fun q ↦ (hu z q).trans (p.qIn_apply (liftPoint z) q).symm
  refine ⟨u, SlowProfile.radialPrimitive labels.d u, hu, rfl, SlowProfile.rapid_ofRapid h,
    ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hs z]
    exact p.conj_qIn (liftPoint z)
  · intro z
    rw [hs z]
    exact p.support_qIn (liftPoint z)
  · intro z θ x
    rw [hs z]
    exact p.reconstruct_qIn (liftPoint z) θ x
  · intro i z q
    rw [SlowProfile.mask_apply, hs z, ← SlowProfile.mask_apply]
    exact p.mask_line_qIn i (liftPoint z) q

/-- There is one positive left extension, chosen before the envelope, on which
the actual initial profile has zero order-one residual at all nonzero angular
resonances. The envelope assumptions are smoothness, range in the unit interval,
and bounded jets of every order. -/
theorem exists_initial_profile_resonant_transport {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
      ∃ p : InitialProfile (1 - δ) labels lam,
        ∀ (ℓ : ℝ) (F H Gb : ℕ → SlowProfile (1 - δ)), F 0 = p.F0 →
          SlowProfile.mask labels.nonzeroAngularResonances
            (profileResidualCoeff (inwardProfileOperators (1 - δ) labels.P labels.d Λ)
              (kappa (1 - δ)) (ell (1 - δ) ℓ) 1 F H Gb) = 0 := by
  intro labels
  obtain ⟨δp, hp, hex⟩ := exists_initial_profile hN hΛ
  obtain ⟨δq, hq, hfamily⟩ := exists_incident_wave_family
    (show (4 : ℝ) ≤ (Λ : ℝ) by exact_mod_cast hΛ) hN
  refine ⟨min δp δq, lt_min hp hq, fun lam hlam hrange hjet ↦ ?_⟩
  obtain ⟨p⟩ := hex lam hlam hrange hjet
  let p' := p.restrictSlab (sub_le_sub_left (min_le_left δp δq) 1)
  refine ⟨p', fun ℓ F H Gb hF ↦ ?_⟩
  exact initial_residual_one_resonant_projection _ hΛ (hfamily lam hlam hrange)
    p' (sub_le_sub_left (min_le_right δp δq) 1) ℓ F H Gb hF

end NLW

module

public import NLW.Acoustic.GraphTrialBaseReserve
public import NLW.Acoustic.GraphTrialPrefixLocality
public import NLW.Oscillator.TrialProjectionRecursion

/-! # The first shifted acoustic correction on the two-angle torus -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "BallChart" => Angles × Space
local notation "Profile" => ST → ℝ → ℝ

/-- The slow orbit through a point of the two-angle cover, with local time
zero at the center. -/
@[expose] def graphTrialFirstShiftOrbit (rate η : Angles) (z : ST) : BallChart :=
  (η + z.1 • rate, z.2)

/-- The degree-two profile from the actual degree-two residual and the
canonical Hill inverse. -/
@[expose] noncomputable def graphTrialFirstShiftWaves (p : ℕ) (δ T : ℝ)
    (base : ST → ℝ) (P v : ℝ → ℝ) : ℕ → Profile :=
  let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
  let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
  let S₂ := D.lowerResidualCoeff p 0 V₀ 2
  Function.update V₀ 2 (fun x ↦ oscillatorTrialProfile p P v (S₂ x) T)

/-- The actual degree-three forcing before projection, with the phase
correction of degree one set to zero. -/
@[expose] noncomputable def graphTrialFirstShiftSource (p : ℕ) (δ T : ℝ)
    (base : ST → ℝ) (P v : ℝ → ℝ) : Profile :=
  (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
    0 (graphTrialFirstShiftWaves p δ T base P v) 3

/-- The projected source on the two-angle cover, using the centered slow
orbit at each point. -/
@[expose] noncomputable def graphTrialFirstShiftForcing (p : ℕ) (δ T : ℝ)
    (rate : Angles) (base : BallChart → ℝ) (P v : ℝ → ℝ) (x : BallChart) : ℝ :=
  oscillatorTrialCoefficient v
    (graphTrialFirstShiftSource p δ T (base ∘ graphTrialFirstShiftOrbit rate x.1) P v
      (0, x.2)) T

/-- Translating the lift of either slow angle leaves the actual projected
forcing unchanged. -/
theorem graph_trial_first_shift_forcing_periodic
    (p : ℕ) (δ T : ℝ) (rate k : Angles) {base : BallChart → ℝ} (P v : ℝ → ℝ)
    (hper : Periodic base (k, 0)) :
    Periodic (graphTrialFirstShiftForcing p δ T rate base P v) (k, 0) := by
  intro x
  have h : base ∘ graphTrialFirstShiftOrbit rate (x.1 + k) =
      base ∘ graphTrialFirstShiftOrbit rate x.1 := by
    funext z
    simpa only [Function.comp_apply, graphTrialFirstShiftOrbit, Prod.mk_add_mk, add_zero,
      add_right_comm x.1 k (z.1 • rate)]
      using hper (graphTrialFirstShiftOrbit rate x.1 z)
  simp only [graphTrialFirstShiftForcing, Prod.fst_add, Prod.snd_add, add_zero, h]

/-- The actual first shifted forcing has the full slow reserve when
restricted to one centered spacetime orbit. -/
theorem contDiffAt_graph_trial_first_shift_source_projection
    {p : ℕ} {δ T : ℝ} {base : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hP₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ ∞ P) (hPT : Periodic P T) (hT : 0 < T)
    (hb : ContDiffAt ℝ 15923 base z) (hs : 0 < phaseGraphSlope 1 base z)
    (hm : 0 < physicalGraphRadicand base z) :
    ContDiffAt ℝ 15850 (fun x ↦
      oscillatorTrialCoefficient v (graphTrialFirstShiftSource p δ T base P v x) T) z :=
  contDiffAt_graph_trial_first_shifted_forcing hp ho hP hv hP₀ hPm hPT hT hb hs hm

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Family" => Angles × Point

private theorem family_field_slice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Angles × Y → ℝ} {η : Angles} {z : Y}
    (hF : DifferentiableAt ℝ F (η, z)) (d : Y) :
    fderiv ℝ (fun q : Y ↦ F (η, q)) z d = fderiv ℝ F (η, z) (0, d) := by
  have hslice : HasFDerivAt (fun q : Y ↦ (η, q))
      ((0 : Y →L[ℝ] Angles).prod (ContinuousLinearMap.id ℝ Y)) z :=
    (hasFDerivAt_const η z).prodMk (hasFDerivAt_id z)
  exact DFunLike.congr_fun (hF.hasFDerivAt.comp z hslice).fderiv d

private theorem contDiffAt_family_field {F : Family → ℝ} {d : Family → Point}
    {z : Family} {n : ℕ∞ω} (hF : ContDiffAt ℝ (n + 1) F z)
    (hd : ContDiffAt ℝ n d z) :
    ContDiffAt ℝ n (fun q ↦ fderiv ℝ F q (0, d q)) z :=
  hF.fderiv_right_succ.clm_apply (contDiffAt_const.prodMk hd)

private noncomputable def firstShiftFamilyBase (rate : Angles) (base : Angles × Space → ℝ)
    (q : Family) : ℝ :=
  base (graphTrialFirstShiftOrbit rate q.1 q.2.1)

private noncomputable def firstShiftFamilySlope (δ : ℝ) (B : Family → ℝ) (q : Family) : ℝ :=
  1 + fderiv ℝ B q (0, trialClockField δ 1 (fun _ ↦ (1, 0)) q.2)

private noncomputable def firstShiftFamilyVector (δ : ℝ) (B : Family → ℝ)
    (v : ST) (q : Family) : Point :=
  let w := v.2 + v.1 • q.2.1.2
  let T := Real.exp (-(q.2.1.1 + B q))
  let τ := (v.1 - fderiv ℝ B q (0, ((0, w), 0))) / (T * firstShiftFamilySlope δ B q)
  ((τ, T⁻¹ • w), -δ * τ * q.2.2)

private theorem firstShiftFamilyVector_slice {δ : ℝ} {B : Family → ℝ}
    {η : Angles} {z : Point} (hB : DifferentiableAt ℝ B (η, z)) (v : ST) :
    firstShiftFamilyVector δ B v (η, z) =
      graphTrialVector δ (fun q ↦ B (η, q)) v z := by
  simp only [firstShiftFamilyVector, firstShiftFamilySlope, graphTrialVector, acousticFieldDeriv,
    family_field_slice hB]

private theorem contDiffAt_firstShiftFamilyVector {δ : ℝ} {B : Family → ℝ} {q : Family}
    {n : ℕ∞ω} (hB : ContDiffAt ℝ (n + 1) B q) (hs : firstShiftFamilySlope δ B q ≠ 0)
    (v : ST) :
    ContDiffAt ℝ n (firstShiftFamilyVector δ B v) q := by
  let w (r : Family) := v.2 + v.1 • r.2.1.2
  let T (r : Family) := Real.exp (-(r.2.1.1 + B r))
  have hw : ContDiffAt ℝ n w q := by dsimp only [w]; fun_prop
  have hT : ContDiffAt ℝ n T q :=
    (contDiffAt_snd.fst.fst.add (hB.of_le le_self_add)).neg.exp
  have hclock : ContDiffAt ℝ n
      (fun r : Family ↦ trialClockField δ 1 (fun _ ↦ ((1 : ℝ), (0 : Space))) r.2) q := by
    change ContDiffAt ℝ n (fun r : Family ↦ (((1 : ℝ), (0 : Space)), -δ * 1 * r.2.2)) q
    fun_prop
  have hτ := (contDiffAt_const (c := v.1)).sub
    (contDiffAt_family_field hB ((contDiffAt_const (c := (0 : ℝ))).prodMk hw |>.prodMk (contDiffAt_const (c := (0 : ℝ)))))
    |>.div (hT.mul (contDiffAt_const.add (contDiffAt_family_field hB hclock)))
      (mul_ne_zero (Real.exp_ne_zero _) hs)
  exact (hτ.prodMk ((hT.inv (Real.exp_ne_zero _)).smul hw)).prodMk
    ((contDiffAt_const.mul hτ).mul contDiffAt_snd.snd)

private theorem contDiffAt_firstShift_trace {F : ST → Family → ℝ} {q : Family} {n : ℕ∞ω}
    (hF : ∀ v, ContDiffAt ℝ n (F v) q) :
    ContDiffAt ℝ n (fun r ↦ graphWaveTrace (fun v ↦ F v r)) q := by
  exact (hF (1, 0)).sub (ContDiffAt.sum fun i _ ↦
    hF (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private noncomputable def firstShiftFamilyMass (δ : ℝ) (B : Family → ℝ) (q : Family) : ℝ :=
  graphWaveTrace (fun v ↦ (firstShiftFamilyVector δ B v q).1.1 ^ 2)

private noncomputable def firstShiftFamilyAmplitude (α δ : ℝ) (B : Family → ℝ)
    (q : Family) : ℝ :=
  Real.exp (α * (Real.log (firstShiftFamilyMass δ B q) / 2 + δ * q.2.1.1))

private noncomputable def firstShiftFamilyWave (α δ : ℝ) (B : Family → ℝ) (q : Family) : ℝ :=
  graphWaveTrace (fun v ↦
    fderiv ℝ (fun r ↦ fderiv ℝ (firstShiftFamilyAmplitude α δ B) r
      (0, firstShiftFamilyVector δ B v r)) q (0, firstShiftFamilyVector δ B v q)) /
    (firstShiftFamilyMass δ B q * firstShiftFamilyAmplitude α δ B q)

private theorem contDiffAt_firstShiftFamilyWave {α δ : ℝ} {B : Family → ℝ} {q : Family}
    {n : ℕ∞ω} (hB : ContDiffAt ℝ (n + 1 + 1 + 1) B q)
    (hs : firstShiftFamilySlope δ B q ≠ 0) (hm : firstShiftFamilyMass δ B q ≠ 0) :
    ContDiffAt ℝ n (firstShiftFamilyWave α δ B) q := by
  have hvec (v : ST) := contDiffAt_firstShiftFamilyVector hB hs v
  have hmass : ContDiffAt ℝ (n + 1 + 1) (firstShiftFamilyMass δ B) q :=
    contDiffAt_firstShift_trace fun v ↦ ((hvec v).fst.fst).pow 2
  have hA : ContDiffAt ℝ (n + 1 + 1) (firstShiftFamilyAmplitude α δ B) q :=
    (contDiffAt_const.mul (((hmass.log hm).div_const 2).add
      (contDiffAt_const.mul contDiffAt_snd.fst.fst))).exp
  exact (contDiffAt_firstShift_trace fun v ↦
    contDiffAt_family_field (contDiffAt_family_field hA ((hvec v).of_le le_self_add))
      ((hvec v).of_le (le_self_add.trans le_self_add))).div
    ((hmass.of_le (le_self_add.trans le_self_add)).mul (hA.of_le (le_self_add.trans le_self_add)))
    (mul_ne_zero hm (Real.exp_ne_zero _))

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Profile" => ST → ℝ → ℝ
local notation "Chart" => Angles × Space

/-- The degree-three residual before inserting the degree-three Hill profile
is the sum of the lower source and the shift-`2δ` acoustic correction
multiplied by the translation mode. -/
theorem graph_trial_first_shift_residualCoeff
    {p : ℕ} {δ T : ℝ} {base u : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (hP : ∀ t, HasDerivAt P (v t) t) (hu : ContDiffAt ℝ 2 u z) (θ : ℝ) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    let f : ℕ → Profile := fun j ↦ if j = 2 then fun x _ ↦ u x else 0
    D.residualCoeff p f (graphTrialFirstShiftWaves p δ T base P v) 3 z θ =
      graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (2 * δ) base u z * v θ +
        graphTrialFirstShiftSource p δ T base P v z θ := by
  intro D f
  let V := graphTrialFirstShiftWaves p δ T base P v
  have hV₀ : V 0 = fun _ ↦ P := rfl
  have hV₃ : V 3 = 0 := rfl
  have hangle : D.angle (V 0) = fun _ ↦ v := by
    rw [hV₀]
    funext x t
    exact (trialAngleDerivative_apply (hP t).differentiableAt).trans (hP t).deriv
  have hlower : D.lowerResidualCoeff p f V 3 = D.lowerResidualCoeff p 0 V 3 := by
    apply D.lowerResidualCoeff_congr p (fun _ _ ↦ rfl)
    intro j _ hj
    have hn : j ≠ 2 := by omega
    simp only [f, ite_eq_right hn, Pi.zero_apply]
  have hslot : D.shiftedAcoustic 2 (f 2) z θ =
      graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (2 * δ) base u z := by
    have h := graphTrialActualFormalData_shiftedAcoustic_apply
      (2 / ((p : ℝ) - 1)) δ base 2 (u := fun x _ ↦ u x) (θ := θ) hu
    simpa only [D, f, ite_eq_left rfl, Nat.cast_ofNat] using h
  change D.residualCoeff p f V 3 z θ = _
  rw [D.residualCoeff_eq_linear_add_lower p f V (by decide : 2 ≤ 3)
    (fun k b ↦ by
      rw [hangle]
      exact graphTrialActualFormalData_drift_zero _ δ base k b v),
    hlower, hV₃, TrialFormalData.angleLinearization, map_zero, map_zero, mul_zero, add_zero,
    hangle]
  simp only [zero_add, Pi.add_apply, Pi.mul_apply]
  change v θ * D.shiftedAcoustic 2 (f 2) z θ + _ = _
  rw [hslot, mul_comm (v θ)]
  rfl

/-- Once the acoustic inverse has supplied the projected value, the
degree-three residual has zero pairing with the translation mode. -/
theorem graph_trial_first_shift_residual_projection_eq_zero
    {p : ℕ} {δ T : ℝ} {base u : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hP₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T) (hu : ContDiffAt ℝ 2 u z)
    (hS : Continuous (graphTrialFirstShiftSource p δ T base P v z))
    (heq : graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (2 * δ) base u z =
      oscillatorTrialCoefficient v (graphTrialFirstShiftSource p δ T base P v z) T) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    let f : ℕ → Profile := fun j ↦ if j = 2 then fun x _ ↦ u x else 0
    trialAngleMean T (fun θ ↦
      D.residualCoeff p f (graphTrialFirstShiftWaves p δ T base P v) 3 z θ * v θ) = 0 := by
  intro D f
  have hr (θ : ℝ) := graph_trial_first_shift_residualCoeff (p := p) (δ := δ) (T := T)
    (base := base) hP hu θ
  simp only at hr
  simp_rw [D, f, hr, heq]
  exact oscillatorTrialCoefficient_translation_mean_eq_zero ho hP hv
    (Or.inl hP₀) hPT hT hS

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Family" => Angles × Point

private theorem firstShiftFamilyMass_slice {δ : ℝ} {B : Family → ℝ}
    {η : Angles} {z : Point} (hB : DifferentiableAt ℝ B (η, z)) :
    firstShiftFamilyMass δ B (η, z) = graphTrialMassSq δ (fun q ↦ B (η, q)) z := by
  simp only [firstShiftFamilyMass, graphTrialMassSq, firstShiftFamilyVector_slice hB]

private theorem firstShiftFamilyWave_slice {α δ : ℝ} {B : Family → ℝ}
    {η : Angles} {z : Point} (hB : ContDiff ℝ 15923 B)
    (hs : firstShiftFamilySlope δ B (η, z) ≠ 0)
    (hm : firstShiftFamilyMass δ B (η, z) ≠ 0) :
    firstShiftFamilyWave α δ B (η, z) =
      (graphTrialSlowWaveCoeffs α δ (fun q ↦ B (η, q))).zeroth z := by
  let A := firstShiftFamilyAmplitude α δ B
  let X := firstShiftFamilyVector δ B
  have hvec (v : ST) : ContDiffAt ℝ 2 (X v) (η, z) :=
    contDiffAt_firstShiftFamilyVector ((hB.of_le (by decide : 2 + 1 ≤ (15923 : ℕ∞ω))).contDiffAt)
      hs v
  have hmass : ContDiffAt ℝ 2 (firstShiftFamilyMass δ B) (η, z) :=
    contDiffAt_firstShift_trace fun v ↦ ((hvec v).fst.fst).pow 2
  have hA : ContDiffAt ℝ 2 A (η, z) :=
    (contDiffAt_const.mul (((hmass.log hm).div_const 2).add
      (contDiffAt_const.mul contDiffAt_snd.fst.fst))).exp
  have hAeq : (fun q ↦ A (η, q)) = graphTrialRegularAmplitude α δ (fun q ↦ B (η, q)) := by
    funext q
    simp only [A, firstShiftFamilyAmplitude, graphTrialRegularAmplitude,
      firstShiftFamilyMass_slice (hB.differentiable (by decide) (η, q))]
  have hw (v : ST) :
      fderiv ℝ (fun r ↦ fderiv ℝ A r (0, X v r)) (η, z) (0, X v (η, z)) =
      acousticFieldDeriv (graphTrialVector δ (fun q ↦ B (η, q)) v)
        (acousticFieldDeriv (graphTrialVector δ (fun q ↦ B (η, q)) v)
          (graphTrialRegularAmplitude α δ (fun q ↦ B (η, q)))) z := by
    let G (r : Family) := fderiv ℝ A r (0, X v r)
    have hG : ContDiffAt ℝ 1 G (η, z) :=
      contDiffAt_family_field hA ((hvec v).of_le (by decide))
    have hGeq : (fun q ↦ G (η, q)) =ᶠ[𝓝 z]
        acousticFieldDeriv (graphTrialVector δ (fun q ↦ B (η, q)) v)
          (graphTrialRegularAmplitude α δ (fun q ↦ B (η, q))) := by
      have hc : ContinuousAt (fun q : Point ↦ (η, q)) z :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually (hA.eventually (by decide))] with q hq
      simp only [G, ← family_field_slice (hq.differentiableAt (by decide)), hAeq,
        X, firstShiftFamilyVector_slice (hB.differentiable (by decide) (η, q)), acousticFieldDeriv]
    change fderiv ℝ G (η, z) (0, X v (η, z)) = _
    rw [← family_field_slice (hG.differentiableAt (by decide)), hGeq.fderiv_eq (𝕜 := ℝ)]
    simp only [X, firstShiftFamilyVector_slice (hB.differentiable (by decide) (η, z)),
      acousticFieldDeriv]
  change (graphWaveTrace (fun v ↦ fderiv ℝ (fun r ↦ fderiv ℝ A r (0, X v r))
    (η, z) (0, X v (η, z)))) / _ = _
  simp only [hw, graphTrialSlowWaveCoeffs, graphTrialWave, ← hAeq, A,
    firstShiftFamilyMass_slice (hB.differentiable (by decide) (η, z))]

private noncomputable def firstShiftFamilyDrift (δ : ℝ) (B : Family → ℝ)
    (i : Fin 4) (q : Family) : ℝ :=
  graphWaveTrace (fun v ↦ (firstShiftFamilyVector δ B v q).1.1 *
    boxCoordinates (firstShiftFamilyVector δ B v q).1 i) / firstShiftFamilyMass δ B q

private theorem contDiffAt_firstShiftFamilyDrift {δ : ℝ} {B : Family → ℝ} {q : Family}
    {n : ℕ∞ω} (hB : ContDiffAt ℝ (n + 1) B q)
    (hs : firstShiftFamilySlope δ B q ≠ 0) (hm : firstShiftFamilyMass δ B q ≠ 0)
    (i : Fin 4) :
    ContDiffAt ℝ n (firstShiftFamilyDrift δ B i) q := by
  have hv (v : ST) := contDiffAt_firstShiftFamilyVector hB hs v
  have hmass : ContDiffAt ℝ n (firstShiftFamilyMass δ B) q :=
    contDiffAt_firstShift_trace fun v ↦ ((hv v).fst.fst).pow 2
  exact (contDiffAt_firstShift_trace fun v ↦ (hv v).fst.fst.mul
    (contDiffAt_pi.mp (boxCoordinates.contDiff.contDiffAt.comp q (hv v).fst) i)).div
    hmass hm

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Family" => Angles × Point
local notation "Profile" => ST → ℝ → ℝ

private theorem firstShift_profile_const_mul
    {p : ℕ} {P v : ℝ → ℝ} {T : ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T) (c : ℝ) :
    oscillatorTrialProfile p P v (fun t ↦ c * P t) T =
      fun t ↦ c * oscillatorTrialProfile p P v P T t := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  let W := oscillatorTrialProfile p P v P T
  have hz : oscillatorTrialCoefficient v P T = 0 := by
    simpa only [one_mul] using oscillator_trial_coefficient_mul_profile_eq_zero hP hvc hPT 1
  obtain ⟨hW, hper, horth, hode⟩ :=
    (oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT hPc hPT 0 W).mpr
      ⟨hz.symm, rfl⟩
  symm
  apply ((oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT
    (hPc.const_mul c) (fun t ↦ congrArg (c * ·) (hPT t)) 0 (fun t ↦ c * W t)).mp ?_).2
  refine ⟨contDiff_const.mul hW, fun t ↦ congrArg (c * ·) (hper t), ?_, fun t ↦ ?_⟩
  · simp only [mul_assoc, intervalIntegral.integral_const_mul, horth, mul_zero]
  · have hd (s : ℝ) : deriv (fun t ↦ c * W t) s = c * deriv W s :=
      (((hW.differentiable (by decide) s).hasDerivAt).const_mul c).deriv
    have hW' : ContDiff ℝ 1 (deriv W) := hW.deriv'
    rw [funext hd]
    simp only [zero_mul, add_zero]
    rw [(((hW'.differentiable (by decide) t).hasDerivAt).const_mul c).deriv]
    have h := hode t
    simp only [zero_mul, add_zero] at h
    linear_combination c * h

private theorem firstShiftSource_factor
    {p : ℕ} {δ T : ℝ} {base : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T)
    (hC : DifferentiableAt ℝ
      (fun x : ST ↦ (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ
        (fun w : Point ↦ base w.1)).zeroth (x, 0)) z) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let ψ : Point → ℝ := fun w ↦ base w.1
    let C := fun x : ST ↦ (graphTrialSlowWaveCoeffs α δ ψ).zeroth (x, 0)
    let W := oscillatorTrialProfile p P v P T
    let b := 2 * ∑ i : Fin 4, graphTrialLiftedDriftCoeff δ ψ i (z, 0) *
      trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) 2 C z
    let c := (trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ) 1).zeroth z
    graphTrialFirstShiftSource p δ T base P v z = fun t ↦ b * deriv W t + c * P t := by
  intro α ψ C W b c
  let D := graphTrialAlphaFormalData α δ base
  let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
  let S₂ := D.lowerResidualCoeff p 0 V₀ 2
  let V := graphTrialFirstShiftWaves p δ T base P v
  have hV₂ : V 2 = fun x t ↦ C x * W t := by
    funext x
    have hS₂ : S₂ x = fun t ↦ C x * P t :=
      funext (graphTrialActualFormalData_lowerResidualCoeff_two p δ base (fun _ ↦ 0)
        V₀ P v hP rfl rfl x)
    change Function.update V₀ 2 _ 2 x = _
    rw [Function.update_self]
    change oscillatorTrialProfile p P v (S₂ x) T = _
    rw [hS₂]
    exact firstShift_profile_const_mul hp ho hP hv h₀ hPT hT (C x)
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hW := ((oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT hPc hPT
    (oscillatorTrialCoefficient v P T) W).mpr ⟨rfl, rfl⟩).1
  have hANGLE : D.angle (V 2) = fun x t ↦ deriv W t * C x := by
    rw [hV₂]
    funext x t
    have hd := (hW.differentiable (by decide) t).hasDerivAt.const_mul (C x)
    exact (trialAngleDerivative_apply hd.differentiableAt).trans (hd.deriv.trans (mul_comm _ _))
  have he₃ : graphTrialFirstShiftSource p δ T base P v =
      2 * D.drift 0 2 0 (D.angle (V 2)) + D.slowWave 1 0 0 (fun _ ↦ P) :=
    graphTrialActualFormalData_lowerResidualCoeff_three p δ base (fun _ ↦ 0) V
      hP rfl rfl rfl
  have hpref (k : ℕ) : trialGraphPrefix base (0 : Fin k → ST → ℝ) = ψ := by
    funext w
    simp [trialGraphPrefix, ψ]
  have hwave (t : ℝ) : D.slowWave 1 0 0 (fun _ ↦ P) z t = c * P t := by
    change graphTrialSlowWaveSTSlot α δ base 1 0 0 (fun _ ↦ P) z t = _
    rw [graphTrialSlowWaveSTSlot_apply α δ (k := 1) (q := 0) base 0
      (u := fun _ ↦ P) (z := z) (θ := t) (contDiffAt_const (c := P t))]
    dsimp only
    have hz (i : Fin 4) : trialDegreeField δ (spacetimeBasisDirection i).1
        (trialChartDirection i) 0 (fun _ : ST ↦ P t) = 0 := by
      funext q
      simp [trialDegreeField, acousticFieldDeriv]
    have hprefix : trialGraphPrefix base (fun j x ↦ (0 : Fin 1 → Profile) j x t) = ψ :=
      hpref 1
    rw [hprefix]
    simp [hz, c, trialDegreeField, acousticFieldDeriv]
  have hdrift (t : ℝ) :
      D.drift 0 2 0 (D.angle (V 2)) z t = (b / 2) * deriv W t := by
    rw [hANGLE]
    change graphTrialDriftPrefixSlot δ base 0 2 0 (fun x t ↦ deriv W t * C x) z t = _
    rw [graphTrialDriftPrefixSlot_apply _ _ _ (hC.const_mul (deriv W t))]
    have hb : b / 2 = ∑ i : Fin 4, graphTrialLiftedDriftCoeff δ ψ i (z, 0) *
        trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) 2 C z := by
      dsimp only [b]
      ring
    rw [hb, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hprefix : trialGraphPrefix base (fun j x ↦ (0 : Fin 0 → Profile) j x t) = ψ :=
      hpref 0
    rw [hprefix]
    simp only [trialTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      trialDegreeField, acousticFieldDeriv]
    rw [((hC.hasFDerivAt).const_mul (deriv W t)).fderiv]
    simp only [IsSMulApply.smul_apply, smul_eq_mul]
    ring
  funext t
  rw [he₃]
  change 2 * D.drift 0 2 0 (D.angle (V 2)) z t + D.slowWave 1 0 0 (fun _ ↦ P) z t = _
  rw [hdrift, hwave]
  ring

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Family" => Angles × Point
local notation "Chart" => Angles × Space

private theorem firstShift_project_factor
    {p : ℕ} {P v : ℝ → ℝ} {T b c : ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T) :
    let W := oscillatorTrialProfile p P v P T
    Continuous (fun t ↦ b * deriv W t + c * P t) ∧
      oscillatorTrialCoefficient v (fun t ↦ b * deriv W t + c * P t) T =
        b * oscillatorTrialCoefficient v (deriv W) T := by
  intro W
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  have hW := ((oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT hPc hPT
    (oscillatorTrialCoefficient v P T) W).mpr ⟨rfl, rfl⟩).1
  have hW' : Continuous (deriv W) := (show ContDiff ℝ 1 (deriv W) from hW.deriv').continuous
  refine ⟨(hW'.const_mul b).add (hPc.const_mul c), ?_⟩
  have hfirst : IntervalIntegrable (fun t ↦ b * (deriv W t * v t)) volume 0 T :=
    ((hW'.mul hvc).const_mul b).intervalIntegrable 0 T
  have hsecond : IntervalIntegrable (fun t ↦ c * (P t * v t)) volume 0 T :=
    ((hPc.mul hvc).const_mul c).intervalIntegrable 0 T
  have hzero : (∫ t in 0..T, c * (P t * v t)) = 0 := by
    have hsq (t : ℝ) : HasDerivAt (fun s ↦ c * (P s * P s / 2)) (c * (P t * v t)) t := by
      refine ((((hP t).mul (hP t)).div_const 2).const_mul c).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsq t) hsecond,
      show P T = P 0 by simpa only [zero_add] using hPT 0, sub_self]
  simp only [oscillatorTrialCoefficient, add_mul, mul_assoc]
  rw [intervalIntegral.integral_add hfirst hsecond, hzero, add_zero,
    intervalIntegral.integral_const_mul]
  ring

private theorem firstShiftFamily_eval
    {p : ℕ} {δ T : ℝ} {rate : Angles} {base : Chart → ℝ} {P v : ℝ → ℝ} (y : Chart)
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let B := firstShiftFamilyBase rate base
    let j (q : Angles × ST) : Family := (q.1, q.2, 0)
    let k (y : Chart) : Angles × ST := (y.1, 0, y.2)
    let C := firstShiftFamilyWave α δ B ∘ j
    let W := oscillatorTrialProfile p P v P T
    let b (q : Angles × ST) := 2 * ∑ i : Fin 4, firstShiftFamilyDrift δ B i (j q) *
      (fderiv ℝ C q (0, spacetimeBasisDirection i) - (2 : ℝ) * δ *
        (spacetimeBasisDirection i).1 * C q)
    ContDiff ℝ 15923 B →
    DifferentiableAt ℝ C (k y) →
    (∀ᶠ z : ST in 𝓝 (0, y.2),
      firstShiftFamilySlope δ B (j (y.1, z)) ≠ 0 ∧
        firstShiftFamilyMass δ B (j (y.1, z)) ≠ 0) →
    graphTrialFirstShiftForcing p δ T rate base P v y =
      b (k y) * oscillatorTrialCoefficient v (deriv W) T ∧
    Continuous (graphTrialFirstShiftSource p δ T
      (base ∘ graphTrialFirstShiftOrbit rate y.1) P v (0, y.2)) := by
  intro α B j k C W b hB hd hlocal
  let ψ : Point → ℝ := fun q ↦ B (y.1, q)
  let C₀ (z : ST) := (graphTrialSlowWaveCoeffs α δ ψ).zeroth (z, 0)
  have hC₀ : (fun z ↦ C (y.1, z)) =ᶠ[𝓝 (0, y.2)] C₀ := by
    filter_upwards [hlocal] with z hz
    exact firstShiftFamilyWave_slice hB hz.1 hz.2
  have hcd : DifferentiableAt ℝ C₀ (0, y.2) := by
    have hd' : DifferentiableAt ℝ (fun z : ST ↦ C (y.1, z)) (0, y.2) :=
      hd.comp (0, y.2) ((differentiableAt_const y.1).prodMk differentiableAt_id)
    exact hd'.congr_of_eventuallyEq hC₀.symm
  have hcoeff (i : Fin 4) :
      firstShiftFamilyDrift δ B i (j (k y)) = graphTrialLiftedDriftCoeff δ ψ i ((0, y.2), 0) := by
    simp only [firstShiftFamilyDrift, graphTrialLiftedDriftCoeff, j, k, ψ,
      firstShiftFamilyVector_slice (hB.differentiable (by decide) (j (k y))),
      firstShiftFamilyMass_slice (hB.differentiable (by decide) (j (k y)))]
  have hdeg (i : Fin 4) : trialDegreeField δ (spacetimeBasisDirection i).1
      (trialChartDirection i) 2 C₀ (0, y.2) =
      fderiv ℝ C (k y) (0, spacetimeBasisDirection i) -
        (2 : ℝ) * δ * (spacetimeBasisDirection i).1 * C (k y) := by
    simp only [trialDegreeField, acousticFieldDeriv, trialChartDirection, Nat.cast_ofNat]
    rw [← hC₀.fderiv_eq (𝕜 := ℝ), family_field_slice hd, ← hC₀.eq_of_nhds]
  have he := firstShiftSource_factor (base := base ∘ graphTrialFirstShiftOrbit rate y.1)
    (δ := δ) (z := (0, y.2)) hp ho hP hv h₀ hPT hT hcd
  let c := (trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ) 1).zeroth (0, y.2)
  change graphTrialFirstShiftSource p δ T (base ∘ graphTrialFirstShiftOrbit rate y.1) P v
    (0, y.2) = fun t ↦ (2 * ∑ i : Fin 4, graphTrialLiftedDriftCoeff δ ψ i ((0, y.2), 0) *
      trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) 2 C₀ (0, y.2)) *
        deriv W t + c * P t at he
  have he' : graphTrialFirstShiftSource p δ T (base ∘ graphTrialFirstShiftOrbit rate y.1) P v
      (0, y.2) = fun t ↦ b (k y) * deriv W t + c * P t := by
    simpa only [b, ← hcoeff, hdeg] using he
  have H := firstShift_project_factor (b := b (k y)) (c := c) hp ho hP hv h₀ hPT hT
  unfold graphTrialFirstShiftForcing
  rw [he']
  exact ⟨H.2, H.1⟩

/-- The actual projected source is differentiable jointly in both slow angles
and the spatial variable, with the full degree-three reserve. -/
theorem contDiffAt_graph_trial_first_shift_forcing_torus
    {p : ℕ} {δ T : ℝ} {rate : Angles} {base : Chart → ℝ} {P v : ℝ → ℝ} {x : Chart}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T)
    (hb : ContDiff ℝ 15923 base)
    (hs : 0 < phaseGraphSlope 1 (base ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2))
    (hm : 0 < physicalGraphRadicand (base ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2)) :
    ContDiffAt ℝ 15850 (graphTrialFirstShiftForcing p δ T rate base P v) x ∧
    Continuous (graphTrialFirstShiftSource p δ T
      (base ∘ graphTrialFirstShiftOrbit rate x.1) P v (0, x.2)) := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let B := firstShiftFamilyBase rate base
  let j (q : Angles × ST) : Family := (q.1, q.2, 0)
  let k (y : Chart) : Angles × ST := (y.1, 0, y.2)
  let C := firstShiftFamilyWave α δ B ∘ j
  let W := oscillatorTrialProfile p P v P T
  have hj : ContDiff ℝ (15923 : ℕ∞ω) j := by dsimp only [j]; fun_prop
  have hk : ContDiff ℝ (15923 : ℕ∞ω) k := by dsimp only [k]; fun_prop
  have hB : ContDiff ℝ 15923 B := by
    apply hb.comp
    change ContDiff ℝ _ (fun q : Family ↦ (q.1 + q.2.1.1 • rate, q.2.1.2))
    fun_prop
  have hS (q : Family) :
      firstShiftFamilySlope δ B q =
        1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
          (fun r ↦ B (q.1, r)) q.2 := by
    simp only [firstShiftFamilySlope, acousticFieldDeriv,
      family_field_slice (hB.differentiable (by decide) q)]
  have hbs : ContDiffAt ℝ 1 (base ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2) := by
    apply (hb.of_le (by decide : (1 : ℕ∞ω) ≤ 15923)).contDiffAt.comp (0, x.2)
    change ContDiffAt ℝ _ (fun z : ST ↦ (x.1 + z.1 • rate, z.2)) _
    fun_prop
  obtain ⟨hs₀, hm₀⟩ := graph_trial_base_denominators (δ := δ) hbs.differentiableAt_one hs hm
  have hsj : firstShiftFamilySlope δ B (j (k x)) ≠ 0 := (hS _).trans_ne hs₀
  have hmj : firstShiftFamilyMass δ B (j (k x)) ≠ 0 :=
    (firstShiftFamilyMass_slice (hB.differentiable (by decide) (j (k x)))).trans_ne hm₀
  have hsC : ContinuousAt (firstShiftFamilySlope δ B) (j (k x)) := by
    have hc : ContDiffAt ℝ 0 (fun q : Family ↦ trialClockField δ 1 (fun _ ↦ (1, 0)) q.2)
        (j (k x)) := by
      change ContDiffAt ℝ 0 (fun q : Family ↦ (((1 : ℝ), (0 : Space)), -δ * 1 * q.2.2)) _
      fun_prop
    exact (contDiffAt_const.add (contDiffAt_family_field
      ((hB.of_le (by decide : 0 + 1 ≤ (15923 : ℕ∞ω))).contDiffAt) hc)).continuousAt
  have hmC : ContinuousAt (firstShiftFamilyMass δ B) (j (k x)) :=
    (contDiffAt_firstShift_trace fun v ↦
      ((contDiffAt_firstShiftFamilyVector
        ((hB.of_le (by decide : 0 + 1 ≤ (15923 : ℕ∞ω))).contDiffAt) hsj v).fst.fst).pow 2).continuousAt
  have hnear : ∀ᶠ q in 𝓝 (j (k x)),
      firstShiftFamilySlope δ B q ≠ 0 ∧ firstShiftFamilyMass δ B q ≠ 0 :=
    (hsC.eventually (isOpen_ne.mem_nhds hsj)).and (hmC.eventually (isOpen_ne.mem_nhds hmj))
  have hC : ContDiffAt ℝ 15920 C (k x) :=
    (contDiffAt_firstShiftFamilyWave hB.contDiffAt hsj hmj).comp (k x)
      (hj.of_le (by decide : (15920 : ℕ∞ω) ≤ 15923)).contDiffAt
  let b (q : Angles × ST) := 2 * ∑ i : Fin 4, firstShiftFamilyDrift δ B i (j q) *
    (fderiv ℝ C q (0, spacetimeBasisDirection i) - (2 : ℝ) * δ *
      (spacetimeBasisDirection i).1 * C q)
  have hbC : ContDiffAt ℝ 15850 b (k x) := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_)
    have hD := (contDiffAt_firstShiftFamilyDrift
      ((hB.of_le (by decide : (15850 : ℕ∞ω) + 1 ≤ 15923)).contDiffAt) hsj hmj i).comp
      (k x) (hj.of_le (by decide : (15850 : ℕ∞ω) ≤ 15923)).contDiffAt
    have hC₁ := hC.of_le (by decide : (15850 : ℕ∞ω) + 1 ≤ 15920)
    exact hD.mul ((hC₁.fderiv_right_succ.clm_apply contDiffAt_const).sub
      (contDiffAt_const.mul (hC.of_le (by decide))))
  have heval (y : Chart) (hd : DifferentiableAt ℝ C (k y))
      (hlocal : ∀ᶠ z : ST in 𝓝 (0, y.2),
        firstShiftFamilySlope δ B (j (y.1, z)) ≠ 0 ∧
          firstShiftFamilyMass δ B (j (y.1, z)) ≠ 0) :
      graphTrialFirstShiftForcing p δ T rate base P v y =
        b (k y) * oscillatorTrialCoefficient v (deriv W) T ∧
      Continuous (graphTrialFirstShiftSource p δ T
        (base ∘ graphTrialFirstShiftOrbit rate y.1) P v (0, y.2)) :=
    firstShiftFamily_eval (δ := δ) (rate := rate) (base := base) y hp ho hP hv h₀ hPT hT
      hB hd hlocal
  have hnear' : ∀ᶠ q in 𝓝 (k x),
      firstShiftFamilySlope δ B (j q) ≠ 0 ∧ firstShiftFamilyMass δ B (j q) ≠ 0 :=
    hj.continuous.continuousAt.eventually hnear
  have hk' : ContinuousAt k x := hk.continuous.continuousAt
  have hlocal (y : Chart) (hy : ∀ᶠ q in 𝓝 (k y),
      firstShiftFamilySlope δ B (j q) ≠ 0 ∧ firstShiftFamilyMass δ B (j q) ≠ 0) :
      ∀ᶠ z : ST in 𝓝 (0, y.2),
        firstShiftFamilySlope δ B (j (y.1, z)) ≠ 0 ∧
        firstShiftFamilyMass δ B (j (y.1, z)) ≠ 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually hy
  refine ⟨?_, (heval x (hC.differentiableAt (by decide)) (hlocal x hnear')).2⟩
  refine ((hbC.comp x (hk.of_le (by decide : (15850 : ℕ∞ω) ≤ 15923)).contDiffAt).mul
    (contDiffAt_const (c := oscillatorTrialCoefficient v (deriv W) T))).congr_of_eventuallyEq ?_
  filter_upwards [hk'.eventually hnear'.eventually_nhds, hk'.eventually (hC.eventually (by decide))]
    with y hy hd
  exact (heval y (hd.differentiableAt (by decide)) (hlocal y hy)).1

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Chart" => Angles × Space
local notation "Profile" => ST → ℝ → ℝ

/-- The two coordinate generators of the period lattice of the angle cover. -/
@[expose] noncomputable def graphTrialAnglePeriods : Set Angles :=
  {(2 * Real.pi, 0), (0, 2 * Real.pi)}

/-- Finitely many derivatives of a periodic lift are bounded on the entire
ball cylinder once they are continuous through the closed spatial ball. -/
theorem exists_graph_trial_torus_ball_jet_bound {m : ℕ} {R : ℝ} (hR : 0 < R)
    {F : Chart → ℝ} (hF : ∀ x ∈ trialBallDomain Angles R, ContDiffAt ℝ m F x)
    (hper : ∀ a ∈ graphTrialAnglePeriods, Periodic F (a, 0)) :
    ∃ B ≥ 0, ∀ j ≤ m, ∀ x ∈ trialBallDomain Angles R,
      ‖iteratedFDerivWithin ℝ j F (trialBallDomain Angles R) x‖ ≤ B := by
  let T := 2 * Real.pi
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  let K : Set Chart := (Icc 0 T ×ˢ Icc 0 T) ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hjet (j : Fin (m + 1)) :
      ∃ B ≥ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ j.val F x‖ ≤ B := by
    have hc : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ j.val F x‖) K := by
      intro x hx
      exact ((hF x ⟨mem_univ _, hx.2⟩).continuousAt_iteratedFDeriv
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦
      (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  have hreduce (x : ℝ) : x - ⌊x / T⌋ * T ∈ Icc 0 T := by
    have h₁ := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    have h₂ := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
    constructor <;> linarith only [h₁, h₂]
  have hperJet (a : Angles) (ha : a ∈ graphTrialAnglePeriods) (j : ℕ) :
      Periodic (iteratedFDeriv ℝ j F) (a, 0) := by
    intro x
    rw [← iteratedFDeriv_comp_add_right]
    exact congrFun (congrArg (iteratedFDeriv ℝ j) (funext (hper a ha))) x
  choose B hB hB' using hjet
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ ↦ hB j), fun j hj x hx ↦ ?_⟩
  let l₁ := ⌊x.1.1 / T⌋
  let l₂ := ⌊x.1.2 / T⌋
  let y : Chart := ((x.1.1 - l₁ * T, x.1.2 - l₂ * T), x.2)
  have hy : y ∈ K := ⟨⟨hreduce x.1.1, hreduce x.1.2⟩, hx.2⟩
  have he₁ := (hperJet (T, 0) (by simp [graphTrialAnglePeriods, T]) j).sub_zsmul_eq (x := x) l₁
  have he₂ := (hperJet (0, T) (by simp [graphTrialAnglePeriods, T]) j).sub_zsmul_eq
    (x := x - l₁ • ((T, 0), 0)) l₂
  have he : y = x - l₁ • ((T, 0), 0) - l₂ • ((0, T), 0) := by
    rcases x with ⟨⟨x₁, x₂⟩, y⟩
    simp [y, Prod.sub_def, zsmul_eq_mul]
  have hu : UniqueDiffOn ℝ (trialBallDomain Angles (Y := Space) R) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R)
      ((Metric.nonempty_ball.mpr hR).mono Metric.ball_subset_interior_closedBall))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hF x hx).of_le (Nat.cast_le.mpr hj)) hx,
    ← he₁, ← he₂, ← he]
  exact (hB' ⟨j, by omega⟩ y hy).trans
    (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))

/-- The actual homogeneous acoustic operator at the first nonzero recursion
shift, evaluated in the centered chart on the two-angle cover. -/
@[expose] noncomputable def graphTrialFirstShiftOperator (p : ℕ) (δ : ℝ)
    (rate : Angles) (base f : Chart → ℝ) (x : Chart) : ℝ :=
  graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (2 * δ)
    (base ∘ graphTrialFirstShiftOrbit rate x.1)
    (f ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2)

/-- Apply the finite-jet shifted acoustic right inverse to the reflected
degree-three source. The reflection agrees with the source on the whole
closed ball, where the resulting degree-two phase correction cancels the
degree-three translation projection. -/
theorem exists_graph_trial_first_shift_correction
    {p : ℕ} {δ R : ℝ} (hR : 0 < R)
    (rate : Angles) {base : Chart → ℝ} {P v : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P (2 * Real.pi))
    (hb : ContDiff ℝ 15923 base)
    (hper : ∀ a ∈ graphTrialAnglePeriods, Periodic base (a, 0))
    (hs : ∀ x ∈ trialBallDomain Angles R,
      0 < phaseGraphSlope 1 (base ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2))
    (hm : ∀ x ∈ trialBallDomain Angles R,
      0 < physicalGraphRadicand (base ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2))
    (hAcoustic : ∀ (b : Chart → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' graphTrialAnglePeriods)
        (trialWaveBallOrder 3) b B →
      ∃ (f : Chart → ℝ) (A : ℝ), 0 ≤ A ∧
        TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' graphTrialAnglePeriods)
          (trialPhaseBallOrder 2) f A ∧
        EqOn (graphTrialFirstShiftOperator p δ rate base f) b (trialBallDomain Angles R)) :
    ∃ (f : Chart → ℝ) (A : ℝ), 0 ≤ A ∧
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' graphTrialAnglePeriods)
        15790 f A ∧
      EqOn (graphTrialFirstShiftOperator p δ rate base f)
        (graphTrialFirstShiftForcing p δ (2 * Real.pi) rate base P v) (trialBallDomain Angles R) ∧
      ∀ x ∈ trialBallDomain Angles R,
        let baseₓ := base ∘ graphTrialFirstShiftOrbit rate x.1
        let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ baseₓ
        let g : ℕ → Profile := fun i ↦ if i = 2 then
          fun z _ ↦ f (graphTrialFirstShiftOrbit rate x.1 z) else 0
        trialAngleMean (2 * Real.pi) (fun θ ↦ D.residualCoeff p g
          (graphTrialFirstShiftWaves p δ (2 * Real.pi) baseₓ P v) 3 (0, x.2) θ * v θ) = 0 := by
  let T := 2 * Real.pi
  let F := graphTrialFirstShiftForcing p δ T rate base P v
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  have hreg (x : Chart) (hx : x ∈ trialBallDomain Angles R) :=
    contDiffAt_graph_trial_first_shift_forcing_torus (δ := δ) hp ho hP hv h₀ hPT hT hb
      (hs x hx) (hm x hx)
  have hF (x : Chart) (hx : x ∈ trialBallDomain Angles R) : ContDiffAt ℝ 15850 F x :=
    (hreg x hx).1
  have hFper (a : Angles) (ha : a ∈ graphTrialAnglePeriods) : Periodic F (a, 0) :=
    graph_trial_first_shift_forcing_periodic p δ T rate a P v (hper a ha)
  obtain ⟨B, hB, hjet⟩ := exists_graph_trial_torus_ball_jet_bound hR hF hFper
  let e := ContinuousLinearEquiv.refl ℝ Chart
  have hFc : ContDiffOn ℝ (15850 : ℕ) F (trialBallDomain Angles R) :=
    fun x hx ↦ (hF x hx).contDiffWithinAt
  obtain ⟨hext, hbound, heq, hperiod, _, _⟩ := trialBallCoefficientExtension_jets e hR hB hFc hjet
    (periods := graphTrialAnglePeriods) (fun a ha y _ η ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using hFper a ha (η, y))
  let b := trialBallCoefficientExtension e 15850 R F
  have hfin (j : Fin (15850 + 1)) :
      ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j.val b x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound j.val (Nat.le_of_lt_succ j.isLt)
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  choose C hC hC' using hfin
  let B' := ∑ j, C j
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun j _ ↦ hC j
  have hjets : TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' graphTrialAnglePeriods)
      15850 b B' := by
    refine ⟨hext, ?_, fun x j hj ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hperiod a ha
    · exact (hC' ⟨j, by omega⟩ x).trans
        (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ _))
  obtain ⟨f, A, hA, hf, hSolve⟩ := hAcoustic b B' hB'
    (trial_base_ball_order_values.2.2.1.symm ▸ hjets)
  have hSol : EqOn (graphTrialFirstShiftOperator p δ rate base f) F (trialBallDomain Angles R) :=
    fun x hx ↦ (hSolve hx).trans (heq hx)
  refine ⟨f, A, hA, trial_base_ball_order_values.2.2.2 ▸ hf, hSol, fun x hx ↦ ?_⟩
  have hu : ContDiffAt ℝ 2 (f ∘ graphTrialFirstShiftOrbit rate x.1) (0, x.2) := by
    have hf₂ : ContDiff ℝ 2 f := hf.contDiff.of_le (by
      rw [trial_base_ball_order_values.2.2.2]
      decide)
    apply hf₂.contDiffAt.comp (0, x.2)
    change ContDiffAt ℝ _ (fun z : ST ↦ (x.1 + z.1 • rate, z.2)) _
    fun_prop
  exact graph_trial_first_shift_residual_projection_eq_zero ho hP hv h₀ hPT hT hu
    (hreg x hx).2 (hSol hx)

end NLW

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Profile" => ST → ℝ → ℝ

private theorem firstShift_zero_phase_polynomial (base : ST → ℝ) (θ : ℝ) (N : ℕ) :
    graphTrialPhasePolynomial base (0 : ℕ → Profile) θ N = fun q : Point ↦ base q.1 := by
  funext q
  unfold graphTrialPhasePolynomial
  rw [Finset.sum_eq_single 0]
  · simp [graphTrialPhaseCoefficients]
  · intro j _ h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp [graphTrialPhaseCoefficients]
  · simp

private theorem firstShift_lowerResidual_eq_components
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (U : ℕ → Profile) (z : ST) (θ : ℝ)
    (hU : U 1 = 0)
    (hV : ContDiffAt ℝ 2 (fun x ↦ U 0 x θ) z)
    (hB : ContDiffAt ℝ 4 base z)
    (hs : graphTrialSlope δ (fun q : Point ↦ base q.1) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (fun q : Point ↦ base q.1) (z, 0) ≠ 0) :
    (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p 0 U 3 z θ =
      (graphTrialActualFormalData p δ base).lowerResidualCoeff p 0 U 3 z θ := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let D := graphTrialAlphaFormalData α δ base
  let D' := graphTrialActualFormalData p δ base
  let W : ℕ → Profile := fun j ↦ if j < 3 then U j else 0
  have hW₁ : W 1 = 0 := hU
  have hW₀ : W 0 = U 0 := rfl
  have hf : (fun j : ℕ ↦ if 0 < j ∧ j < 3 - 1 then (0 : ℕ → Profile) j else 0) = 0 := by
    funext j
    simp
  have hw : D.slowWave 1 0 0 (U 0) z θ = D'.slowWave 1 0 0 (U 0) z θ := by
    have hpoly := firstShift_zero_phase_polynomial base θ 1
    have hjet (j : ℕ) (hj : j ≤ 1) :
        ContDiffAt ℝ (1 + 1 + 1 + 1 : ℕ∞ω)
          (graphTrialPhaseCoefficients base (0 : ℕ → Profile) θ j) z := by
      cases j with
      | zero => exact hB
      | succ j => exact contDiffAt_const
    have h₁ := graphTrialPhaseSlowWavePrefixSlot_apply α δ base (0 : ℕ → Profile) (U 0)
      θ z 0 (k := 1) (N := 1) le_rfl hjet (hpoly.symm ▸ hs) (hpoly.symm ▸ hm) hV
    have h₂ := graphTrialSlowWaveSTSlot_apply α δ base (k := 1) (q := 0)
      (0 : Fin 1 → Profile) hV
    change D.slowWave 1 0 0 (U 0) z θ = _
    change D'.slowWave 1 0 0 (U 0) z θ = _ at h₁
    change D.slowWave 1 0 0 (U 0) z θ = _ at h₂
    have hpre : trialGraphPrefix base (fun j x ↦ (0 : Fin 1 → Profile) j x θ) =
        fun q : Point ↦ base q.1 := by
      funext q
      simp [trialGraphPrefix]
    dsimp only at h₁ h₂
    rw [hpoly] at h₁
    rw [hpre] at h₂
    exact h₂.trans h₁.symm
  change D.lowerResidualCoeff p 0 U 3 z θ = D'.lowerResidualCoeff p 0 U 3 z θ
  unfold TrialFormalData.lowerResidualCoeff
  rw [hf]
  change D.residualCoeff p 0 W 3 z θ = D'.residualCoeff p 0 W 3 z θ
  unfold TrialFormalData.residualCoeff
  simp only [Pi.add_apply, layerShift]
  have hslow (E : TrialFormalData Profile (ST → ℝ → ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ))) :
      TrialFormalData.trialSlowCoeff E.slowWave 0 W 1 = E.slowWave 1 0 0 (U 0) := by
    simp only [TrialFormalData.trialSlowCoeff, show (1 + 1 : ℕ) = 2 by decide,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.sub_self, hW₁, hW₀, map_zero, Pi.zero_apply]
    rfl
  rw [hslow, hslow, hw]
  rfl

end NLW

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Profile" => ST → ℝ → ℝ

/-- On the regular acoustic branch the actual degree-three forcing is the
local Taylor source of the prefix. Both formulations use the canonical
degree-two profile. -/
theorem graph_trial_first_shift_source_eq_prefix
    {p : ℕ} {δ T : ℝ} {base : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ 2 P) (hPT : Periodic P T) (hT : 0 < T)
    (hb : ContDiffAt ℝ 15923 base z)
    (hs : 0 < graphTrialSlope δ (fun q : Point ↦ base q.1) (z, 0))
    (hm : 0 < graphTrialMassSq δ (fun q : Point ↦ base q.1) (z, 0))
    (hbase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ base q.1) (z, 0) = 0) (θ : ℝ) :
    graphTrialFirstShiftSource p δ T base P v z θ =
      graphTrialPrefixSource p δ base 0 (graphTrialFirstShiftWaves p δ T base P v) 3 θ z := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let ψ : Point → ℝ := fun q ↦ base q.1
  let V := graphTrialFirstShiftWaves p δ T base P v
  let W := oscillatorTrialProfile p P v P T
  let C (x : ST) := (graphTrialSlowWaveCoeffs α δ ψ).zeroth (x, 0)
  have hV₂ : V 2 = fun x t ↦ C x * W t := by
    let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
    let D := graphTrialAlphaFormalData α δ base
    funext x
    have hS : D.lowerResidualCoeff p 0 V₀ 2 x = fun t ↦ C x * P t :=
      funext (graphTrialActualFormalData_lowerResidualCoeff_two p δ base (fun _ ↦ 0)
        V₀ P v hP rfl rfl x)
    change Function.update V₀ 2 _ 2 x = _
    rw [Function.update_self]
    change oscillatorTrialProfile p P v (D.lowerResidualCoeff p 0 V₀ 2 x) T = _
    rw [hS]
    exact firstShift_profile_const_mul hp ho hP hv h₀ hPT hT (C x)
  have hV₀ : V 0 = fun _ ↦ P := rfl
  have hVzero (j : ℕ) (h₀ : j ≠ 0) (h₂ : j ≠ 2) : V j = 0 := by
    simp only [V, graphTrialFirstShiftWaves, Function.update_of_ne h₂, ite_eq_right h₀]
  have hψ : ContDiffAt ℝ 15923 ψ (z, 0) := hb.comp (z, (0 : ℝ)) contDiffAt_fst
  have hC' : ContDiffAt ℝ (15920 : ℕ) (graphTrialSlowWaveCoeffs α δ ψ).zeroth (z, 0) :=
    contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite hψ hs.ne' hm.ne'
  have hC : ContDiffAt ℝ (15920 : ℕ) C z :=
    hC'.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hW := ((oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT hPm.continuous hPT
    (oscillatorTrialCoefficient v P T) W).mpr ⟨rfl, rfl⟩).1
  have hAngle (j : ℕ) (x : ST) : ContDiff ℝ 2 (V j x) := by
    by_cases h₀ : j = 0
    · rw [h₀, hV₀]
      exact hPm
    by_cases h₂ : j = 2
    · rw [h₂, hV₂]
      exact contDiff_const.mul hW
    rw [hVzero j h₀ h₂]
    exact contDiff_const
  have hV (j : ℕ) : ContDiffAt ℝ 202 (fun x ↦ V j x θ) z := by
    by_cases h₀ : j = 0
    · rw [h₀, hV₀]
      exact contDiffAt_const
    by_cases h₂ : j = 2
    · rw [h₂, hV₂]
      exact (hC.of_le (by decide)).mul contDiffAt_const
    rw [hVzero j h₀ h₂]
    exact contDiffAt_const
  have hVθ (j : ℕ) :
      ContDiffAt ℝ 201 (fun x ↦ trialAngleDerivative (V j) x θ) z := by
    have he : (fun x ↦ trialAngleDerivative (V j) x θ) = fun x ↦ deriv (V j x) θ :=
      funext fun x ↦ trialAngleDerivative_apply ((hAngle j x).differentiable (by decide) θ)
    rw [he]
    by_cases h₀ : j = 0
    · rw [h₀, hV₀]
      exact contDiffAt_const
    by_cases h₂ : j = 2
    · rw [h₂, hV₂]
      have hd (x : ST) : deriv (fun t ↦ C x * W t) θ = C x * deriv W θ :=
        (((hW.differentiable (by decide) θ).hasDerivAt).const_mul (C x)).deriv
      simp only [hd]
      exact (hC.of_le (by decide)).mul contDiffAt_const
    rw [hVzero j h₀ h₂]
    change ContDiffAt ℝ 201 (fun _ : ST ↦ deriv (0 : ℝ → ℝ) θ) z
    exact contDiffAt_const
  have hsl : ContinuousAt (graphTrialSlope δ ψ) (z, 0) :=
    continuousAt_const.add
      ((hψ.of_le (by decide : (0 : ℕ∞ω) + 1 ≤ 15923)).fderiv_right_succ (n := 0)
        |>.continuousAt.clm_apply (continuousAt_const.prodMk (continuousAt_const.mul continuousAt_snd)))
  have hmass : ContinuousAt (graphTrialMassSq δ ψ) (z, 0) :=
    (contDiffAt_graphTrialMassSq_finite (n := 0)
      (contDiffAt_graphTrialVector_finite (hψ.of_le (by decide)) hs.ne')).continuousAt
  have nearMap : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hN : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (3 + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      graphTrialSlope δ ψ (z, H) ≠ 0 ∧ 0 < graphTrialMassSq δ ψ (z, H) := by
    filter_upwards [nearMap.eventually (hψ.eventually (by decide)),
      nearMap.eventually (hsl.eventually (Ioi_mem_nhds hs)),
      nearMap.eventually (hmass.eventually (Ioi_mem_nhds hm))] with H h₁ h₂ h₃
    exact ⟨h₁.of_le (by decide), h₂.ne', h₃⟩
  have hg (j : ℕ) : ContDiffAt ℝ 201 (graphTrialPhaseCoefficients base (0 : ℕ → Profile) θ j) z := by
    cases j with
    | zero => exact hb.of_le (by decide)
    | succ j => exact contDiffAt_const
  have hwave : trialProfilePolynomial 200 (fun j t x ↦ V j x t) =
      trialProfilePolynomial 2 (fun j t x ↦ V j x t) := by
    funext t q
    unfold trialProfilePolynomial
    symm
    apply Finset.sum_subset (Finset.range_mono (by decide))
    intro j _ hj
    have hj' : 3 ≤ j := Nat.le_of_not_gt fun hj' ↦ hj (Finset.mem_range.mpr hj')
    change q.2 ^ j * V j q.1 t = 0
    rw [hVzero j (by omega) (by omega)]
    simp
  have ht := trialTaylorCoeff_graphTrialActualResidual_eq_residualCoeff p δ base 0 V θ z
    (n := 3) (by decide) (fun j _ ↦ hg j) hbase
    ((firstShift_zero_phase_polynomial base θ 200).symm ▸ hN)
    (fun j _ x ↦ hAngle j x) (fun j _ ↦ hV j) (fun j _ ↦ hVθ j)
  rw [firstShift_zero_phase_polynomial, hwave] at ht
  have htrunc : (fun j ↦ if j < 3 then V j else 0) = V := by
    funext j
    by_cases h : j < 3
    · exact ite_eq_left h
    · rw [ite_eq_right h, hVzero j (by omega) (by omega)]
  have hzero : (fun j : ℕ ↦ if 0 < j ∧ j < 3 - 1 then (0 : ℕ → Profile) j else 0) = 0 := by
    funext j
    simp
  change (graphTrialAlphaFormalData α δ base).lowerResidualCoeff p 0 V 3 z θ = _
  rw [firstShift_lowerResidual_eq_components p δ base V z θ (hVzero 1 (by decide) (by decide))
    ((hV 0).of_le (by decide)) (hb.of_le (by decide)) hs.ne' hm.ne',
    TrialFormalData.lowerResidualCoeff, htrunc, hzero]
  change graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ base).residualCoeff p 0 V 3) = _
  rw [← ht]
  unfold graphTrialPrefixSource
  rw [firstShift_zero_phase_polynomial]

end NLW

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Chart" => Angles × Space

/-- Translating slow time in the actual degree-three source advances the
center along the torus flow and pulls back the previously constructed wave
along the same translation. The resulting source is the local Taylor
coefficient in the new centered chart. -/
theorem graph_trial_first_shift_source_recenter
    {p : ℕ} {δ T : ℝ} (rate η : Angles) (a : ℝ) (z : ST)
    {base : Chart → ℝ} {P v : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ 2 P) (hPT : Periodic P T) (hT : 0 < T) :
    let B := base ∘ graphTrialFirstShiftOrbit rate η
    let B' := base ∘ graphTrialFirstShiftOrbit rate (η + a • rate)
    let ψ : Point → ℝ := fun q ↦ B q.1
    let ψ' : Point → ℝ := fun q ↦ B' q.1
    ContDiffAt ℝ 15923 B (z + (a, 0)) →
    0 < graphTrialSlope δ ψ (z + (a, 0), 0) →
    0 < graphTrialMassSq δ ψ (z + (a, 0), 0) →
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z + (a, 0), 0) = 0 →
    ContDiffAt ℝ 1 ψ' (z, 0) →
    graphTrialSlope δ ψ' (z, 0) ≠ 0 →
    0 < graphTrialMassSq δ ψ' (z, 0) →
    ∀ θ, graphTrialFirstShiftSource p δ T B P v (z + (a, 0)) θ =
      graphTrialPrefixSource p δ B' 0
        (fun j x ↦ graphTrialFirstShiftWaves p δ T B P v j (x + (a, 0))) 3 θ z := by
  intro B B' ψ ψ' hb hs hm hac hB' hs' hm' θ
  rw [graph_trial_first_shift_source_eq_prefix hp ho hP hv h₀ hPm hPT hT hb hs hm hac θ]
  have hBshift : (fun x : ST ↦ B (x + (a, 0))) = B' := by
    funext x
    change base (η + (x.1 + a) • rate, x.2 + 0) = base (η + a • rate + x.1 • rate, x.2)
    rw [add_zero, add_smul, ← add_assoc, add_right_comm η]
  have hψshift : graphTrialPhasePolynomial B 0 θ (3 - 2) ∘ trialGraphTimeShift a = ψ' := by
    rw [firstShift_zero_phase_polynomial]
    exact congrArg (fun b : ST → ℝ ↦ fun q : Point ↦ b q.1) hBshift
  have h := graphTrialPrefixSource_timeShift p δ B 0
    (graphTrialFirstShiftWaves p δ T B P v) 3 θ a z
    (hψshift.symm ▸ hB') (hψshift.symm ▸ hs') (hψshift.symm ▸ hm')
  rw [hBshift] at h
  exact h

end NLW

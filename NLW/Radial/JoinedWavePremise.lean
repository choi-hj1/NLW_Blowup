module

public import NLW.Radial.JoinedWaveTransfer

import NLW.Angular.CircleDecay
import NLW.Angular.CircleReconstruction

import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedShellAverages
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Phase families for the joined wave test

The operator harmonics are summed in operator norm. Only the Sobolev
orders used by the two radial momenta are needed to construct the family.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace NLW

private theorem norm_joinedWave_character (m : ℤ × ℤ) (θ : OuterTorus) :
    ‖ballTimeCharacter m θ‖ = 1 := by
  rw [ballTimeCharacter_apply, norm_mul]
  simp [AddCircle.fourier_apply]

/-- The normalized torus drift for the actual incident labels gives the unscaled temporal frequency
of each harmonic ((5.5)). -/
theorem ballTimeCharacter_joinedWave_incident_orbit (N : ℕ) (i : AngularIndex N) (l : ℤ)
    (θ : OuterTorus) (t : ℝ) :
    ballTimeCharacter (l • angularLabel N i)
      (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t) =
      ballTimeCharacter (l • angularLabel N i) θ *
        Complex.exp (↑((angularTemporal N i * (l : ℝ)) * t) * Complex.I) := by
  rw [ballTimeCharacter_phase_add, ballTimeCharacter_outerPhaseShift]
  congr 2
  have he : 2 * Real.pi * (((((l • angularLabel N i) : ℤ × ℤ).1 : ℤ) : ℝ) *
      (((2 * Real.pi)⁻¹ • angularTime N : ℝ × ℝ).1) +
      ((((l • angularLabel N i) : ℤ × ℤ).2 : ℤ) : ℝ) *
      (((2 * Real.pi)⁻¹ • angularTime N : ℝ × ℝ).2)) = angularTemporal N i * (l : ℝ) := by
    rw [← angular_label_pair_time]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul]
    field_simp [Real.pi_ne_zero]
  rw [he]
  push_cast
  ring

section Harmonics

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The phase family obtained by summing the spatial harmonics of one
incident line. The spatial modulation is part of the coefficient `T`. -/
noncomputable def joinedWaveIncidentFamily (N : ℕ) (i : AngularIndex N) (T : ℤ → H)
    (hT : Summable fun l => ‖T l‖) : C(OuterTorus, H) :=
  ⟨fun θ => ∑' l, ballTimeCharacter (l • angularLabel N i) θ • T l,
    continuous_tsum (fun l => (ballTimeCharacter (l • angularLabel N i)).continuous.smul continuous_const)
      hT (fun l θ => by rw [norm_smul, norm_joinedWave_character, one_mul])⟩

/-- Lemma 5.5: weighting each incident harmonic by its imaginary temporal frequency constructs the
strong phase derivative. -/
theorem hasDerivAt_joinedWaveIncidentFamily (N : ℕ) (i : AngularIndex N) (T : ℤ → H)
    (hT : Summable fun l => ‖T l‖)
    (hD : Summable fun l => ‖(↑(angularTemporal N i * (l : ℝ)) * Complex.I) • T l‖)
    (θ : OuterTorus) :
    HasDerivAt (fun t => joinedWaveIncidentFamily N i T hT
      (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
      (joinedWaveIncidentFamily N i
        (fun l => (↑(angularTemporal N i * (l : ℝ)) * Complex.I) • T l) hD θ) 0 := by
  let freq := fun l : ℤ => angularTemporal N i * (l : ℝ)
  let c := fun l : ℤ => ballTimeCharacter (l • angularLabel N i) θ
  have h₁ : Summable fun l => ‖c l • T l‖ := by
    simpa only [norm_smul, c, norm_joinedWave_character, one_mul] using hT
  have h₂ : Summable fun l => abs (freq l) * ‖c l • T l‖ := by
    simpa only [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, abs_mul,
      Real.norm_eq_abs, c, norm_joinedWave_character, one_mul, freq] using hD
  convert hasDerivAt_joinedWave_harmonicSeries freq (fun l => c l • T l) h₁ h₂ 0 using 1
  · funext t
    change (∑' l : ℤ, ballTimeCharacter (l • angularLabel N i)
      (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t) • T l) = _
    congr 1
    funext l
    rw [ballTimeCharacter_joinedWave_incident_orbit, smul_smul, mul_comm]
  · change (∑' l : ℤ, c l • ((↑(freq l) * Complex.I) • T l)) = _
    congr 1
    funext l
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, smul_smul]
    rw [mul_comm]

end Harmonics

section OperatorHarmonics

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Lemma 5.5, (5.31): opposite harmonics are adjoints, so the summed phase test is symmetric at
each phase. -/
theorem inner_joinedWaveIncidentFamily (N : ℕ) (i : AngularIndex N) (T : ℤ → G →L[ℂ] G)
    (hT : Summable fun l => ‖T l‖)
    (hstar : ∀ l u v, ⟪T l u, v⟫_ℂ = ⟪u, T (-l) v⟫_ℂ)
    (θ : OuterTorus) (u v : G) :
    ⟪joinedWaveIncidentFamily N i T hT θ u, v⟫_ℂ =
      ⟪u, joinedWaveIncidentFamily N i T hT θ v⟫_ℂ := by
  let F := fun l : ℤ => ballTimeCharacter (l • angularLabel N i) θ • T l
  have hF : Summable F := hT.of_norm_bounded (fun l => by
    rw [show ‖F l‖ = ‖ballTimeCharacter (l • angularLabel N i) θ • T l‖ from rfl,
      norm_smul, norm_joinedWave_character, one_mul])
  let P := (innerSLFlip ℂ v).comp (ContinuousLinearMap.apply ℂ G u)
  let Q := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ G v)
  change P (∑' l, F l) = Q (∑' l, F l)
  rw [P.map_tsum hF, Q.map_tsum hF, ← (Equiv.neg ℤ).tsum_eq (fun l => Q (F l))]
  congr 1
  funext l
  change ⟪(ballTimeCharacter (l • angularLabel N i) θ) • T l u, v⟫_ℂ =
    ⟪u, (ballTimeCharacter ((-l) • angularLabel N i) θ) • T (-l) v⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hstar]
  congr 1
  simp only [ballTimeCharacter_apply, Prod.smul_fst, Prod.smul_snd, neg_zsmul,
    Prod.fst_neg, Prod.snd_neg, AddCircle.fourier_neg, map_mul]

end OperatorHarmonics

section Sandwich

local notation "S" => SchwartzMap Space ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "p" => schwartzWaveSeminorm
local notation "e" => shellWaveEmbedding

/-- Lemma 5.5, (5.31): the bounded radial sandwich needs only the middle estimate from order minus
one to order one, not an estimate uniform in all Sobolev orders. -/
theorem exists_joinedWavePremise_sandwich (x : Space) (M : Module.End ℂ S)
    {b : ℝ} (hb : 0 ≤ b) (hM : ∀ v, p 1 (M v) ≤ b * p (-1) v) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    ∃ A : L² →L[ℂ] L², ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * b ∧
      ∀ z, A (e z) = e ((X * M * X) z) := by
  intro X
  let c := 2 * Real.pi * ‖x‖
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  apply exists_wave_l2_extension _ (show 0 ≤ c ^ 2 * b by positivity)
  intro z
  change p 0 (X (M (X z))) ≤ c ^ 2 * b * p 0 z
  have h₀ : p (-1) (X z) ≤ c * p 0 z := by
    simpa only [zero_add] using wave_gain_momentum x 0 z
  have h₁ : p 0 (X (M (X z))) ≤ c * p 1 (M (X z)) := by
    simpa only [Int.reduceAdd] using wave_gain_momentum x 1 (M (X z))
  exact h₁.trans ((mul_le_mul_of_nonneg_left ((hM (X z)).trans
    (mul_le_mul_of_nonneg_left h₀ hb)) hc).trans_eq (by ring))

end Sandwich

section Modal

variable {a b J : ℝ}
local notation "Amp" => Lp ℂ 2 (shellIntervalMeasure a b)
local notation "ν" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 ν

private theorem memLp_joinedWaveModalSeed (Y : C(UnitSphere, ℝ)) (q : Amp) :
    MemLp (fun z : UnitSphere × ℝ => (Y z.1 : ℂ) * (Icc a b).indicator q z.2) 2 ν := by
  have hq : MemLp ((Icc a b).indicator q) 2 (volume : Measure ℝ) := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      ← restrict_Ioc_eq_restrict_Icc]
    exact Lp.memLp q
  have h := hq.comp_snd (physicalSphereArea J)
  apply h.of_le_mul (c := ‖Y‖) ((Complex.continuous_ofReal.comp (Y.continuous.comp continuous_fst)).aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    rw [Pi.mul_apply, norm_mul, Function.comp_apply, Function.comp_apply, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Y z.1) (norm_nonneg _)

private noncomputable def joinedWaveModalRead (Y : C(UnitSphere, ℝ)) (q : Amp) : ℂ →L[ℝ] Shell :=
  let w : Shell := (memLp_joinedWaveModalSeed (J := J) Y q).toLp _
  let re := (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2 ν
  re ∘L (ContinuousLinearMap.id ℂ ℂ |>.smulRight w |>.restrictScalars ℝ) ∘L
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)

/-- The averaged separated mode has a continuous phase representative on the
full radial line. Zero extension is applied to the amplitude class alone. -/
noncomputable def joinedWaveModalFamily (m : ℤ × ℤ) (Y : C(UnitSphere, ℝ)) (q : Amp) :
    C(OuterTorus, Shell) :=
  ⟨fun θ => joinedWaveModalRead Y q (ballTimeCharacter m θ),
    (joinedWaveModalRead Y q).continuous.comp (ballTimeCharacter m).continuous⟩

private theorem joinedWaveModalRead_ae (Y : C(UnitSphere, ℝ)) (q : Amp) (c : ℂ) :
    joinedWaveModalRead (J := J) Y q c =ᵐ[ν]
      fun z => ((Y z.1 * (2 * (c * (Icc a b).indicator q z.2).re) : ℝ) : ℂ) := by
  let w : Shell := (memLp_joinedWaveModalSeed (J := J) Y q).toLp _
  let re := Complex.ofRealCLM.comp Complex.reCLM
  change re.compLpL 2 ν (((2 : ℝ) • c) • w) =ᵐ[ν] _
  filter_upwards [re.coeFn_compLpL (((2 : ℝ) • c) • w), Lp.coeFn_smul ((2 : ℝ) • c) w,
    (memLp_joinedWaveModalSeed (J := J) Y q).coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, show w z = _ from h₃]
  simp only [re, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Section 5.4, (5.37): the full-line phase isometry reads a separated native amplitude as the
explicit continuous phase family. This also applies to amplitudes in `L²` produced by the restricted
radial average. -/
theorem joinedNativePhaseSliceLine_modal (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y)
    (q : Amp) :
    let C := joinedShellModalSlice J m hY
    joinedNativePhaseSliceLine a b J (C.compLpL 2 (shellIntervalMeasure a b) q) =ᵐ[outerTorusMeasure]
      joinedWaveModalFamily (J := J) m ⟨fun y => Y y, hY.comp continuous_subtypeVal⟩ q := by
  intro C
  let f : ℝ × (OuterTorus × UnitSphere) → ℝ := fun z => matchedTorusPair m z.2.1 (Y z.2.2) (q z.1)
  have hf : Measurable f := by
    unfold f matchedTorusPair
    fun_prop (disch := exact (Lp.stronglyMeasurable q).measurable)
  have h := joinedNativePhaseSliceLine_ae (C.compLpL 2 (shellIntervalMeasure a b) q) hf (by
    filter_upwards [C.coeFn_compLpL q] with x hx
    rw [hx]
    exact joinedShellModalSlice_ae_eq J m hY (q x))
  filter_upwards [h] with θ hθ
  apply Lp.ext
  refine hθ.trans ?_
  symm
  change joinedWaveModalRead (J := J) ⟨fun y => Y y, hY.comp continuous_subtypeVal⟩ q
    (ballTimeCharacter m θ) =ᵐ[ν] (univ ×ˢ Icc a b).indicator (fun z => (f (z.2, θ, z.1) : ℂ))
  filter_upwards [joinedWaveModalRead_ae (J := J) ⟨fun y => Y y, hY.comp continuous_subtypeVal⟩ q
    (ballTimeCharacter m θ)] with z hz
  rw [hz]
  by_cases hm : z.2 ∈ Icc a b
  · have hzmem : z ∈ (univ : Set UnitSphere) ×ˢ Icc a b := ⟨mem_univ _, hm⟩
    rw [indicator_of_mem hzmem, indicator_of_mem hm]
    rfl
  · have hzmem : z ∉ (univ : Set UnitSphere) ×ˢ Icc a b := fun h => hm h.2
    rw [indicator_of_notMem hzmem, indicator_of_notMem hm]
    simp

/-- Multiplication of the phase character by a constant complex scalar
can be performed on the radial amplitude before taking the real pair. -/
private theorem joinedWaveModalRead_mul (Y : C(UnitSphere, ℝ)) (q : Amp) (d c : ℂ) :
    joinedWaveModalRead (J := J) Y q (d * c) = joinedWaveModalRead Y (d • q) c := by
  apply Lp.ext
  have hm : (Icc a b).indicator (⇑(d • q)) =ᵐ[volume]
      fun r => d * (Icc a b).indicator q r := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact Lp.coeFn_smul d q)] with r hr
    by_cases hx : r ∈ Icc a b
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hr hx
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hs : QuasiMeasurePreserving (Prod.snd : UnitSphere × ℝ → ℝ) ν volume :=
    Measure.quasiMeasurePreserving_snd
  have ha := hs.ae_eq_comp hm
  filter_upwards [joinedWaveModalRead_ae (J := J) Y q (d * c),
    joinedWaveModalRead_ae (J := J) Y (d • q) c, ha] with z h₁ h₂ h₃
  rw [h₁, h₂, show (Icc a b).indicator (⇑(d • q)) z.2 = _ from h₃]
  simp only [Function.comp_apply]
  rw [← mul_assoc c d, mul_comm c d]

/-- Lemma 5.5: the directional derivative of the averaged modal field is obtained by weighting its
amplitude by the imaginary phase frequency. In particular it survives application of any fixed chart
map. -/
theorem hasDerivAt_joinedWaveModalFamily (m : ℤ × ℤ) (V : ℝ × ℝ)
    (Y : C(UnitSphere, ℝ)) (q : Amp) (θ : OuterTorus) :
    let d : ℂ := Complex.I * ↑(2 * Real.pi * ((m.1 : ℝ) * V.1 + (m.2 : ℝ) * V.2))
    HasDerivAt (fun t => joinedWaveModalFamily (J := J) m Y q (θ + outerPhaseShift V t))
      (joinedWaveModalFamily (J := J) m Y (d • q) θ) 0 := by
  intro d
  have h := (joinedWaveModalRead (J := J) Y q).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_ballTimeCharacter_translate m V θ 0)
  change HasDerivAt (fun t => joinedWaveModalRead (J := J) Y q
    (ballTimeCharacter m (θ + outerPhaseShift V t)))
    (joinedWaveModalRead (J := J) Y q (d * ballTimeCharacter m (θ + outerPhaseShift V 0))) 0 at h
  rw [outerPhaseShift_zero, add_zero, joinedWaveModalRead_mul] at h
  exact h

/-- Section 5.4, (5.37): the actual averaged radial component of a smooth native mode has the
continuous phase readback used by the chart flux. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSliceLine_average_radial {R ε τ : ℝ} {Ω : ℝ × ℝ}
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) :
    let av : Amp →L[ℝ] Amp := shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
      joinedShellKernel integrable_joinedShellKernel τ
    joinedNativePhaseSliceLine a b J (joinedShellAverage a b J τ ((p.jet ε Ω J hR hab).snd.fst 1))
      =ᵐ[outerTorusMeasure] joinedWaveModalFamily (J := J) p.frequency
        ⟨fun y => p.harmonic y, p.solid.contDiff.continuous.comp continuous_subtypeVal⟩
        (av (p.joinedWaveRadialAmplitudeLp hab)) := by
  intro av
  let C := p.shellSlice J
  let q := p.joinedWaveRadialAmplitudeLp hab
  have hU : (p.jet ε Ω J hR hab).snd.fst 1 = C.compLpL 2 (shellIntervalMeasure a b) q := by
    apply Lp.ext
    filter_upwards [p.shellScalar_ae (ε := ε) (Ω := Ω) (S := J) hR hab 1,
      C.coeFn_compLpL q, (MemLp.coeFn_toLp _ : q =ᵐ[shellIntervalMeasure a b] p.shellRadial)]
      with x h₁ h₂ h₃
    exact h₁.trans (by rw [h₂, show q x = p.shellRadial x from h₃]; rfl)
  rw [hU]
  have h := compLpL_shellRestrictedKernel measurableSet_Ioc C joinedShellKernel
    integrable_joinedShellKernel τ q
  change C.compLpL 2 (shellIntervalMeasure a b) (av q) =
    joinedShellAverage a b J τ (C.compLpL 2 (shellIntervalMeasure a b) q) at h
  rw [← h]
  exact joinedNativePhaseSliceLine_modal _ p.solid.contDiff.continuous _

/-- Section 5.4, (5.37): the actual averaged native wave load has a continuous full-line
representative with the modal time and angular weights. No differentiability across a zero-extension
boundary is asserted. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSliceLine_average_waveLoad {R ε τ : ℝ} {Ω : ℝ × ℝ}
    (p : JoinedSmoothJetMode R a b) (hab : a < b) :
    let av : Amp →L[ℝ] Amp := shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
      joinedShellKernel integrable_joinedShellKernel τ
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency p.frequency Ω ε)
    let lam₀ := (J ^ 2)⁻¹ / 4 * (-(p.degree : ℝ) * (p.degree + 1))
    joinedNativePhaseSliceLine a b J (joinedShellAverage a b J τ (p.nativeWaveLoad hab ε J Ω))
      =ᵐ[outerTorusMeasure] joinedWaveModalFamily (J := J) p.frequency
        ⟨fun y => p.harmonic y, p.solid.contDiff.continuous.comp continuous_subtypeVal⟩
        (d • av (p.joinedWaveRadialAmplitudeLp hab) + lam₀ • av p.joinedWaveValueAmplitudeLp) := by
  intro av d lam₀
  rw [p.joinedShellAverage_nativeWaveLoad hab ε τ Ω]
  have hmul : (ContinuousLinearMap.lsmul ℝ ℂ d).compLpL 2 (shellIntervalMeasure a b)
      (av (p.joinedWaveRadialAmplitudeLp hab)) = d • av (p.joinedWaveRadialAmplitudeLp hab) := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℂ d).coeFn_compLpL
      (av (p.joinedWaveRadialAmplitudeLp hab)), Lp.coeFn_smul d (av (p.joinedWaveRadialAmplitudeLp hab))]
      with x h₁ h₂
    exact h₁.trans h₂.symm
  change joinedNativePhaseSliceLine a b J ((p.shellSlice J).compLpL 2 (shellIntervalMeasure a b)
      ((ContinuousLinearMap.lsmul ℝ ℂ d).compLpL 2 (shellIntervalMeasure a b)
        (av (p.joinedWaveRadialAmplitudeLp hab)) + lam₀ • av p.joinedWaveValueAmplitudeLp)) =ᵐ[_] _
  rw [hmul]
  exact joinedNativePhaseSliceLine_modal _ p.solid.contDiff.continuous _

end Modal

section MetricPairing

variable {V G : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (e : V →ₗ[ℂ] G)
local notation "End" => Module.End ℂ V
local notation "[" x "," y "]ₑ" => inner ℂ (e x) (e y)

/-- Lemma 5.5: the contribution of the angular metric change is a paired commutator. The mismatch of
an extended primitive and its radial field can be ignored where the supported middle operator kills
the angular jet of the mismatch. The angular load itself need not factor through the radial field.
-/
theorem re_inner_joinedWave_metric_eq_commutator (X M E : End)
    (hX : ∀ f g, [X f, g]ₑ = [f, X g]ₑ)
    (hM : ∀ f g, [M f, g]ₑ = [f, M g]ₑ)
    (hE : ∀ f g, [E f, g]ₑ = [f, E g]ₑ)
    (hXE : Commute X E) {f u : V}
    (hcut : M (E (X f + Complex.I • u)) = 0) :
    2 * ([-(1 / 4 : ℂ) • E f, (X * M * X) u]ₑ).re =
      ([(Complex.I / 4 : ℂ) • waveSpatialDifference X M E u, u]ₑ).re := by
  have hXE' : X (E f) = E (X f) := LinearMap.congr_fun hXE.eq f
  have hm : M (E (X f)) = -Complex.I • M (E u) := by
    simp only [map_add, map_smul] at hcut
    rw [eq_neg_of_add_eq_zero_left hcut, neg_smul]
  have hprim : [E f, (X * M * X) u]ₑ = Complex.I * [E u, M (X u)]ₑ := by
    change [E f, X (M (X u))]ₑ = _
    rw [← hX, hXE', ← hM, hm, map_smul, inner_smul_left, map_neg, Complex.conj_I,
      neg_neg, hM]
  have hleft : [X (M (E u)), u]ₑ = [E u, M (X u)]ₑ := by rw [hX, hM]
  have hright : [E (M (X u)), u]ₑ = [M (X u), E u]ₑ := hE _ _
  have him := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (e (E u)) (e (M (X u))))
  simp only [Complex.conj_im] at him
  change [E f, X (M (X u))]ₑ = _ at hprim
  rw [waveSpatialDifference]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_sub, inner_smul_left,
    inner_sub_left, hleft, hright, hprim]
  norm_num [map_div₀, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_im]
  linarith only [him]

end MetricPairing

section PhaseSandwich

local notation "S" => SchwartzMap Space ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "p" => schwartzWaveSeminorm
local notation "e" => shellWaveEmbedding

/-- Lemma 5.5, (5.31): construct a continuous bounded radial sandwich and its norm derivative from a
summable family of middle harmonics. The complex adjoint relation is between opposite harmonics, not
between each harmonic and itself. -/
theorem exists_joinedWaveIncidentSandwichFamily (N : ℕ) (i : AngularIndex N)
    (x : Space) (M : ℤ → Module.End ℂ S) (b : ℤ → ℝ)
    (hb : ∀ l, 0 ≤ b l) (hs : Summable b) (hs' : Summable fun l : ℤ => |(l : ℝ)| * b l)
    (hM : ∀ l v, p 1 (M l v) ≤ b l * p (-1) v)
    (hstar : ∀ l u v, ⟪e (M l u), e v⟫_ℂ = ⟪e u, e (M (-l) v)⟫_ℂ) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    ∃ A D : C(OuterTorus, Op),
      (∀ θ, ‖A θ‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * ∑' l, b l) ∧
      (∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t)) (D θ) 0) ∧
      (∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ) ∧
      ∀ θ z, A θ (e z) = ∑' l : ℤ, ballTimeCharacter (l • angularLabel N i) θ • e ((X * M l * X) z) := by
  intro X
  choose T hTnorm hTcore using fun l => exists_joinedWavePremise_sandwich x (M l) (hb l) (hM l)
  let c := (2 * Real.pi * ‖x‖) ^ 2
  have hT : Summable fun l => ‖T l‖ := (hs.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _) hTnorm
  let d := fun l : ℤ => (↑(angularTemporal N i * (l : ℝ)) : ℂ) * Complex.I
  have hD : Summable fun l => ‖d l • T l‖ := by
    apply (hs'.mul_left (|angularTemporal N i| * c)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro l
    simp only [norm_smul, d, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hTnorm l) (by positivity)).trans_eq (by dsimp only [c]; ring)
  refine ⟨joinedWaveIncidentFamily N i T hT, joinedWaveIncidentFamily N i (fun l => d l • T l) hD,
    ?_, hasDerivAt_joinedWaveIncidentFamily N i T hT hD, ?_, ?_⟩
  · intro θ
    change ‖∑' l : ℤ, ballTimeCharacter (l • angularLabel N i) θ • T l‖ ≤ c * ∑' l, b l
    have he (l : ℤ) : ‖ballTimeCharacter (l • angularLabel N i) θ • T l‖ = ‖T l‖ := by
      rw [norm_smul, norm_joinedWave_character, one_mul]
    have hsumm : Summable fun l : ℤ => ‖ballTimeCharacter (l • angularLabel N i) θ • T l‖ := by
      simpa only [he] using hT
    refine (norm_tsum_le_tsum_norm hsumm).trans ?_
    simp only [he, ← tsum_mul_left]
    exact hT.tsum_le_tsum hTnorm (hs.mul_left c)
  · apply inner_joinedWaveIncidentFamily
    intro l u v
    have hd := SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (μ := volume)
      («p» := 2) ENNReal.ofNat_ne_top
    refine hd.induction_on u (isClosed_eq ((T l).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) (fun y => ?_)
    refine hd.induction_on v (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (T (-l)).continuous)) (fun z => ?_)
    change ⟪T l (e y), e z⟫_ℂ = ⟪e y, T (-l) (e z)⟫_ℂ
    rw [hTcore, hTcore]
    have hX (f g : S) : ⟪e (X f), e g⟫_ℂ = ⟪e f, e (X g)⟫_ℂ :=
      inner_wave_realFourierMultiplier (waveMomentumSymbol_hasTemperateGrowth x) f g
    change ⟪e (X (M l (X y))), e z⟫_ℂ = ⟪e y, e (X (M (-l) (X z)))⟫_ℂ
    rw [hX, hstar, hX]
  · intro θ z
    let F := fun l : ℤ => ballTimeCharacter (l • angularLabel N i) θ • T l
    have hF : Summable F := hT.of_norm_bounded (fun l => by
      dsimp only [F]; rw [norm_smul, norm_joinedWave_character, one_mul])
    let eval := ContinuousLinearMap.apply ℂ L² (e z)
    change eval (∑' l, F l) = _
    rw [eval.map_tsum hF]
    congr 1
    funext l
    change ballTimeCharacter (l • angularLabel N i) θ • T l (e z) = _
    rw [hTcore]

end PhaseSandwich

section PrincipalHarmonics

open scoped ComplexConjugate

/-- The actual incident harmonics have the reality symmetry required by the phase sandwich (5.31).
-/
theorem joinedActualWaveIncidentHarmonic_neg (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (i : AngularIndex N) (l : ℤ) (z : ProfilePoint) :
    joinedActualWaveIncidentHarmonic N Λ lam i (-l) z =
      conj (joinedActualWaveIncidentHarmonic N Λ lam i l z) :=
  fourierCoeffOn_neg_eq_conj Real.two_pi_pos (fun _ _ => Complex.ofReal_im _) _

private theorem tsum_joinedWave_radialHarmonic {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * Real.pi)) (s θ : ℝ) :
    (∑' l : {l : ℤ // l ≠ 0}, waveShiftRadialFactor l.1 s *
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun t => (f t : ℂ)) l.1 *
      Complex.exp (↑((l.1 : ℝ) * θ) * Complex.I)) = ((-s * deriv f θ : ℝ) : ℂ) := by
  let F := fun t => (f t : ℂ)
  let A := AddCircle.fourierCoeffOn Real.two_pi_pos F
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hper : Function.Periodic F (2 * Real.pi) := fun t => congrArg Complex.ofReal (hp t)
  have hb := summable_one_add_abs_pow_mul_norm_fourierCoeffOn Real.two_pi_pos hper hF
  have hA : Summable fun l => ‖A l‖ := by simpa only [pow_zero, one_mul, A] using hb 0
  have hB : Summable fun l : ℤ => |(l : ℝ)| * ‖A l‖ := by
    apply (hb 1).of_nonneg_of_le (fun _ => by positivity)
    intro l
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hr (t : ℝ) : (∑' l : ℤ, Complex.exp (↑((l : ℝ) * t) * Complex.I) • A l) = F t := by
    have he := (hasSum_fourierCoeffOn_mul_exp Real.two_pi_pos hF.continuous hper hA.of_norm t).tsum_eq
    convert he using 1
    congr 1
    funext l
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hder := hasDerivAt_joinedWave_harmonicSeries (fun l : ℤ => (l : ℝ)) A hA hB θ
  rw [funext hr] at hder
  have hd := hder.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
    (hf.differentiable (by simp) θ).hasDerivAt)
  change (∑' l : ℤ, (Complex.exp (↑((l : ℝ) * θ) * Complex.I) * (↑(l : ℝ) * Complex.I)) • A l) =
    ((deriv f θ : ℝ) : ℂ) at hd
  let g : ℤ → ℂ := fun l => waveShiftRadialFactor l s * A l * Complex.exp (↑((l : ℝ) * θ) * Complex.I)
  have hg : Function.support g ⊆ {l : ℤ | l ≠ 0} := by
    intro l hl hz
    subst l
    exact hl (by simp [g, waveShiftRadialFactor])
  change (∑' l : {l : ℤ // l ≠ 0}, g l.1) = _
  have hsub : (∑' l : {l : ℤ // l ≠ 0}, g l.1) = ∑' l : ℤ, g l :=
    tsum_subtype_eq_of_support_subset hg
  rw [hsub, Complex.ofReal_mul, ← hd, ← tsum_mul_left]
  congr 1
  funext l
  simp only [g, waveShiftRadialFactor, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- (5.5): at a fixed slow point, the nonzero radial harmonics reconstruct the fast radial
derivative of the actual incident profile, with its offset and the sign of the incoming radial
frequency. -/
theorem IsIncidentWave.tsum_joinedActualWave_radialHarmonic {N : ℕ} {Λ δ : ℝ}
    {lam : ℝ × ℝ → ℝ} {i : AngularIndex N}
    (hQ : IsIncidentWave N Λ δ lam i (incidentWave N Λ lam i))
    {z : ProfilePoint} (hz : 1 - δ ≤ z.1) (θ : ℝ) :
    (∑' l : {l : ℤ // l ≠ 0}, waveShiftRadialFactor l.1 (angularRadial N Λ i) *
      joinedActualWaveIncidentHarmonic N Λ lam i l.1 z *
      Complex.exp (↑((l.1 : ℝ) * θ) * Complex.I)) =
      ((-angularRadial N Λ i * deriv (fun w => incidentWave N Λ lam i
        (z.1, z.2, w + angularOffset N i)) θ : ℝ) : ℂ) := by
  let f := fun t : ℝ => incidentWave N Λ lam i (z.1, z.2, t + angularOffset N i)
  have hf : ContDiff ℝ ∞ f := hQ.contDiff_angle_shift hz _ _
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro t
    change incidentWave N Λ lam i (z.1, z.2, t + 2 * Real.pi + angularOffset N i) = f t
    rw [add_right_comm t (2 * Real.pi)]
    exact (hQ.2.2.2.1 z.1 hz z.2).1 (t + angularOffset N i)
  exact tsum_joinedWave_radialHarmonic hf hp _ θ

private theorem ballTimeCharacter_joinedWave_coe (m : ℤ × ℤ) (l : ℤ) (u v : ℝ) :
    ballTimeCharacter (l • m) (((u / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((v / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      Complex.exp (↑((l : ℝ) * ((m.1 : ℝ) * u + (m.2 : ℝ) * v)) * Complex.I) := by
  have he : outerPhaseShift (u / (2 * Real.pi), v / (2 * Real.pi)) 1 =
      (((u / (2 * Real.pi) : ℝ) : UnitAddCircle), ((v / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
    simp [outerPhaseShift]
  rw [← he, ballTimeCharacter_outerPhaseShift, Complex.ofReal_one, mul_one, mul_comm Complex.I]
  congr 2
  apply congrArg Complex.ofReal
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul, Int.cast_id, Int.cast_mul]
  field_simp [Real.pi_ne_zero]

/-- (5.5): the actual modulated harmonics on a joint chart sum to the tapered fast radial derivative
of the incident coefficient. The torus is normalized to period one and the spatial Fourier transform
uses its own `2π` normalization. -/
theorem IsIncidentWave.tsum_joinedActualWave_chartPrincipal {N : ℕ} {Λ δ : ℝ}
    {lam : ℝ × ℝ → ℝ} {i : AngularIndex N}
    (hQ : IsIncidentWave N Λ δ lam i (incidentWave N Λ lam i))
    {z : ProfilePoint} (hz : 1 - δ ≤ z.1) (c u v : ℝ) (x : Space) :
    let s := angularRadial N Λ i
    let k := angularWaveVector N Λ i
    let m := angularLabel N i
    let θ : OuterTorus := ((↑(u / (2 * Real.pi)) : UnitAddCircle), ↑(v / (2 * Real.pi)))
    let phase := (m.1 : ℝ) * u + (m.2 : ℝ) * v + inner ℝ (waveShiftVector s k.1 k.2) x
    (∑' l : {l : ℤ // l ≠ 0}, ballTimeCharacter (l.1 • m) θ *
      (waveShiftRadialFactor l.1 s * ((c * z.1 ^ 2 : ℝ) : ℂ) *
        joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) *
      l2ModulationPhase (waveShiftFrequency l.1 s k.1 k.2) x) =
      ((-s * (c * (z.1 ^ 2 * deriv (fun w => incidentWave N Λ lam i
        (z.1, z.2, w + angularOffset N i)) phase)) : ℝ) : ℂ) := by
  intro s k m θ phase
  have he (l : {l : ℤ // l ≠ 0}) :
      ballTimeCharacter (l.1 • m) θ * l2ModulationPhase (waveShiftFrequency l.1 s k.1 k.2) x =
        Complex.exp (↑((l.1 : ℝ) * phase) * Complex.I) := by
    rw [show ballTimeCharacter (l.1 • m) θ = _ from ballTimeCharacter_joinedWave_coe m _ u v,
      l2ModulationPhase_waveShiftFrequency, ← Complex.exp_add, real_inner_smul_left]
    congr 1
    dsimp only [phase]
    push_cast
    ring
  conv_lhs =>
    arg 1
    ext l
    rw [show ∀ a b c d : ℂ, a * (b * c) * d = (a * d) * (b * c) by intros; ring, he]
  have hfactor : ∀ l : {l : ℤ // l ≠ 0}, Complex.exp (↑((l.1 : ℝ) * phase) * Complex.I) *
      (waveShiftRadialFactor l.1 s * (↑(c * z.1 ^ 2) : ℂ) * joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) =
      (↑(c * z.1 ^ 2) : ℂ) * (waveShiftRadialFactor l.1 s *
        joinedActualWaveIncidentHarmonic N Λ lam i l.1 z * Complex.exp (↑((l.1 : ℝ) * phase) * Complex.I)) := by
    intro l
    ring
  simp only [hfactor, tsum_mul_left]
  dsimp only [s]
  rw [hQ.tsum_joinedActualWave_radialHarmonic hz phase]
  push_cast
  ring

/-- Section 5.1, (5.6): the harmonic series appearing in the separated-cone form estimate has size
`C/N` for the actual incident wave, uniformly in the phase, spatial point, and real taper of
magnitude at most one. -/
theorem exists_norm_joinedActualWave_chartPrincipal_le {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N) (z : ProfilePoint),
      1 - δ ≤ z.1 → ∀ (c : ℝ), |c| ≤ 1 → ∀ (θ : OuterTorus) (x : Space),
      let s := angularRadial N Λ i
      let k := angularWaveVector N Λ i
      ‖∑' l : {l : ℤ // l ≠ 0}, ballTimeCharacter (l.1 • angularLabel N i) θ *
        (waveShiftRadialFactor l.1 s * ((c * z.1 ^ 2 : ℝ) : ℂ) *
          joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) *
        l2ModulationPhase (waveShiftFrequency l.1 s k.1 k.2) x‖ ≤
          (5 * (573440 * (512 * Real.exp 1))) / (N : ℝ) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_incident_wave_family hΛ hN
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_joinedActualWave_incident_multiplier_bound hN hΛ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro lam hl hr i z hz c hc θ x s k
  have hz₁ := (sub_le_sub_left (min_le_left δ₁ δ₂) 1).trans hz
  have hz₂ := (sub_le_sub_left (min_le_right δ₁ δ₂) 1).trans hz
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective θ.1
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective θ.2
  let a := u * (2 * Real.pi)
  let b := v * (2 * Real.pi)
  have hθ : θ = ((↑(a / (2 * Real.pi)) : UnitAddCircle), ↑(b / (2 * Real.pi))) := by
    have hp : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    dsimp only [a, b]
    rw [mul_div_cancel_right₀ _ hp, mul_div_cancel_right₀ _ hp, hu, hv]
  rw [hθ, (h₁ lam hl hr i).tsum_joinedActualWave_chartPrincipal hz₁ c a b x, Complex.norm_real, Real.norm_eq_abs]
  let phase := ((angularLabel N i).1 : ℝ) * a + ((angularLabel N i).2 : ℝ) * b +
    inner ℝ (waveShiftVector s k.1 k.2) x
  let q := fun w => incidentWave N Λ lam i (z.1, z.2, w)
  have hq : ∀ w, HasDerivAt q (deriv q w) w := by
    intro w
    have h := (h₁ lam hl hr i).contDiff_angle_shift hz₁ z.2 0
    simp only [add_zero] at h
    exact (h.differentiable (by simp) w).hasDerivAt
  have hd := ((hq (phase + angularOffset N i)).comp phase
    ((hasDerivAt_id phase).add_const (angularOffset N i))).deriv
  simp only [mul_one] at hd
  change |-s * (c * (z.1 ^ 2 * deriv (fun w => q (w + angularOffset N i)) phase))| ≤ _
  rw [show deriv (fun w => q (w + angularOffset N i)) phase = deriv q (phase + angularOffset N i) from hd]
  exact h₂ lam hr i z.1 hz₂ z.2 (phase + angularOffset N i) c hc

end PrincipalHarmonics

end NLW

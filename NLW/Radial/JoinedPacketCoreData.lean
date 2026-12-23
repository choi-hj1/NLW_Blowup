module

public import NLW.Radial.JoinedSphericalCore
public import NLW.Radial.JoinedNativeLoads

import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Radial.JoinedCompatibleSpace

/-! # Native chart data for the joined packet test

Lemma 5.5, (5.37) and (5.40). Constructs the chart representatives on the Schwartz core, proves the
cut primitive identity, and identifies the averaged native modal wave load and the scalar clock load
split.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NLW

local notation "SW" => 𝓢(Space, ℂ)
local notation "EndS" => Module.End ℂ 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "jw" => shellWaveEmbedding
local notation "Shell[" S "]" =>
  Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))

/-- The representative of a shell chart after multiplication by its cutoff. -/
noncomputable def joinedPacketChartFunction (S : ℝ) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (F : UnitSphere × ℝ → ℂ) (v : Space) : ℂ :=
  (frameChartDisk S ×ˢ (univ : Set ℝ)).indicator
    (fun z => (Real.sqrt (frameChartAreaDensity S z.1 : ℝ) : ℂ) *
      ((χ (frameChartDirection y S z.1, z.2) : ℂ) *
        F (frameChartDirection y S z.1, z.2))) (((v 1, v 2) : ℝ × ℝ), v 0)

/-- Lemma 5.5: a smooth compactly supported chart representative gives a Schwartz representative of
the native chart class. -/
theorem exists_joinedPacketChartSchwartz {S : ℝ} (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (w : Shell[S]) {F : UnitSphere × ℝ → ℂ}
    (hw : w =ᵐ[(physicalSphereArea S).prod (volume : Measure ℝ)] F)
    (hc : HasCompactSupport (joinedPacketChartFunction S y χ F))
    (hs : ContDiff ℝ ∞ (joinedPacketChartFunction S y χ F)) :
    ∃ f : SW, (∀ x, f x = joinedPacketChartFunction S y χ F x) ∧
      l2ChartMap (l2ShellWaveChart hS y) χ hχ hχb w = jw f := by
  let f := hc.toSchwartzMap hs
  refine ⟨f, fun _ => rfl, Lp.ext ?_⟩
  have h := l2ShellWaveChart_cutoff_rep hS y χ hχ hχb w hw
  have hf : jw f =ᵐ[volume] joinedPacketChartFunction S y χ F :=
    f.coeFn_toLp (by norm_num) volume
  exact h.trans hf.symm

/-- The momentum in a fixed chart direction on the Schwartz core. -/
noncomputable def joinedPacketMomentum (x : Space) : EndS :=
  (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap

theorem inner_joinedPacketMomentum (x : Space) (f g : SW) :
    ⟪jw (joinedPacketMomentum x f), jw g⟫_ℂ =
      ⟪jw f, jw (joinedPacketMomentum x g)⟫_ℂ :=
  inner_wave_realFourierMultiplier (waveMomentumSymbol_hasTemperateGrowth x) f g

theorem commute_joinedPacketMomentum (x y : Space) :
    Commute (joinedPacketMomentum x) (joinedPacketMomentum y) := by
  apply LinearMap.ext
  intro f
  let a := waveMomentumSymbol x
  let b := waveMomentumSymbol y
  change SchwartzMap.fourierMultiplierCLM ℂ a (SchwartzMap.fourierMultiplierCLM ℂ b f) =
    SchwartzMap.fourierMultiplierCLM ℂ b (SchwartzMap.fourierMultiplierCLM ℂ a f)
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (waveMomentumSymbol_hasTemperateGrowth y) (waveMomentumSymbol_hasTemperateGrowth x),
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (waveMomentumSymbol_hasTemperateGrowth x) (waveMomentumSymbol_hasTemperateGrowth y),
    mul_comm b a]

/-- Lemma 5.5: radial momentum commutes with an ordered metric term formed from the lifted
coefficient and two chart momenta. -/
theorem commute_joinedPacketMomentum_liftedMetricWord
    (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hP : ‖P‖ ≤ 1)
    (x y z : Space) (hx : P x = 0) {S d : ℝ}
    (hd : 1 ≤ d) (hS : 12 * d ≤ S) (term : ChartMetricTerm) :
    Commute (joinedPacketMomentum x)
      (joinedPacketMomentum y *
        (SchwartzMap.smulLeftCLM ℂ (liftedWaveMetricCoefficient P S d term)).toLinearMap *
        joinedPacketMomentum z) := by
  have h := commute_waveMomentum_liftedWaveMetricCoefficient P hP x hx hd hS term
  exact ((commute_joinedPacketMomentum x y).mul_right h).mul_right
    (commute_joinedPacketMomentum x z)

/-- Lemma 5.5: the two radial momenta give a bounded symmetric sandwich from the order-two estimate
for a symmetric middle operator. -/
theorem exists_joinedPacketMomentumSandwich (x : Space) (M : EndS)
    {B : ℝ} (hB : 0 ≤ B) (hg : WaveGainAt (-1) 2 B M)
    (hM : ∀ f g, ⟪jw (M f), jw g⟫_ℂ = ⟪jw f, jw (M g)⟫_ℂ) :
    ∃ A : L² →L[ℂ] L², ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * B ∧
      (∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) ∧
      ∀ f, A (jw f) = jw ((joinedPacketMomentum x * M * joinedPacketMomentum x) f) := by
  obtain ⟨A, hA, hcore⟩ := exists_waveMomentumSandwich_extension_at x hB hg
  refine ⟨A, hA, inner_wave_l2_extension hcore ?_, hcore⟩
  intro f g
  let X := joinedPacketMomentum x
  change ⟪jw (X (M (X f))), jw g⟫_ℂ = ⟪jw f, jw (X (M (X g)))⟫_ℂ
  rw [inner_joinedPacketMomentum x (M (X f)) g, hM (X f) (X g),
    inner_joinedPacketMomentum x f (M (X g))]

/-- Lemma 5.5: an angular chart cutoff preserves the interior primitive relation. The two radial
factors in the middle operator allow the primitive and radial field to be extended independently off
the interval. -/
theorem joinedPacketCore_cut_mismatch_eq_zero {S a b : ℝ} (y : UnitSphere)
    (χ : UnitSphere → ℝ) {F U : UnitSphere × ℝ → ℂ} {f u : SW} {x : Space}
    (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    (hD : ∀ w, ∀ r ∈ Ioo a b, HasDerivAt (fun t => F (w, t)) (U (w, r)) r)
    (hf : ∀ v, f v = joinedPacketChartFunction S y (fun z => χ z.1) F v)
    (hu : ∀ v, u v = joinedPacketChartFunction S y (fun z => χ z.1) U v)
    {ζ : Space → ℂ} (hζ : ζ.HasTemperateGrowth)
    (hζ₀ : ∀ v : Space, v 0 ∉ Ioo a b → ζ v = 0)
    (K M₀ : EndS)
    (hK : Commute (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap K) :
    let Z := (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap
    (Z * M₀ * Z) (K (joinedPacketMomentum x f + Complex.I • u)) = 0 := by
  let Z := (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap
  have hm : Z (joinedPacketMomentum x f + Complex.I • u) = 0 :=
    smulLeftCLM_shellWave_mismatch_eq_zero y hx₀ hx₁ hx₂
      (F := fun z => (χ z.1 : ℂ) * F z) (U := fun z => (χ z.1 : ℂ) * U z)
      (fun w r hr => (hD w r hr).const_mul (χ w : ℂ)) hf hu hζ hζ₀
  have hcomm (w : SW) : Z (K w) = K (Z w) := LinearMap.congr_fun hK.eq w
  change Z (M₀ (Z (K (joinedPacketMomentum x f + Complex.I • u)))) = 0
  rw [hcomm, hm, map_zero, map_zero, map_zero]

section ModalReadback

variable {R a b S ε τ : ℝ} {Ω : ℝ × ℝ}
local notation "Amp" => Lp ℂ 2 (shellIntervalMeasure a b)
local notation "av" => (shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
  joinedShellKernel integrable_joinedShellKernel τ)

/-- Section 5.4, (5.37): the native value slot has the full-line phase representative of the
averaged primitive amplitude. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSliceLine_average_value
    (mode : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) :
    joinedNativePhaseSliceLine a b S
        (joinedShellAverage a b S τ ((mode.jet ε Ω S hR hab).snd.fst 0))
      =ᵐ[outerTorusMeasure] joinedWaveModalFamily (J := S) mode.frequency
        ⟨fun y => mode.harmonic y, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
        (av mode.joinedWaveValueAmplitudeLp) := by
  let C := mode.shellSlice S
  let q := mode.joinedWaveValueAmplitudeLp
  have hq : q =ᵐ[shellIntervalMeasure a b] mode.shellValue := MemLp.coeFn_toLp _
  have hF : (mode.jet ε Ω S hR hab).snd.fst 0 =
      C.compLpL 2 (shellIntervalMeasure a b) q := by
    apply Lp.ext
    filter_upwards [mode.shellScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab 0,
      C.coeFn_compLpL q, hq] with x h₁ h₂ h₃
    exact h₁.trans (by rw [h₂, show q x = mode.shellValue x from h₃]; rfl)
  rw [hF]
  have h := compLpL_shellRestrictedKernel measurableSet_Ioc C joinedShellKernel
    integrable_joinedShellKernel τ q
  change C.compLpL 2 (shellIntervalMeasure a b) (av q) =
    joinedShellAverage a b S τ (C.compLpL 2 (shellIntervalMeasure a b) q) at h
  rw [← h]
  exact joinedNativePhaseSliceLine_modal _ mode.solid.contDiff.continuous _

/-- Proposition 5.7, (5.40), (5.37): the chart load for one native smooth mode is the chart of the
explicit averaged modal wave amplitude. Thus the load equality for this choice of chart load has
zero remainder. -/
theorem JoinedSmoothJetMode.joinedPacketChart_average_waveLoad
    (mode : JoinedSmoothJetMode R a b) (hab : a < b) (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1) :
    let B := l2ChartMap (l2ShellWaveChart hS y) χ hχ hχb
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency mode.frequency Ω ε)
    let lam₀ := (S ^ 2)⁻¹ / 4 * (-(mode.degree : ℝ) * (mode.degree + 1))
    ∀ᵐ θ ∂outerTorusMeasure,
      B (joinedNativePhaseSliceLine a b S
        (joinedShellAverage a b S τ (mode.nativeWaveLoad hab ε S Ω)) θ) =
      B (joinedWaveModalFamily (J := S) mode.frequency
        ⟨fun y => mode.harmonic y, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
        (d • av (mode.joinedWaveRadialAmplitudeLp hab) +
          lam₀ • av mode.joinedWaveValueAmplitudeLp) θ) := by
  intro B d lam₀
  filter_upwards [mode.joinedNativePhaseSliceLine_average_waveLoad
    (J := S) (ε := ε) (τ := τ) (Ω := Ω) hab] with θ hθ
  exact congrArg (fun u => B u) hθ

end ModalReadback

section WeakClock

variable {ε ℓ α rc a : ℝ} {v ξ : ℝ → ℝ}
local notation "Couter" => (radialOuterCoefficients ε ℓ α v)
local notation "Cball" => (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r))))

/-- Proposition 5.7, (5.40): the complex scalar weak clock yields the native wave term as the source
minus the radial flux derivative, with the lower order and coefficient terms displayed. It also
gives the seam normal jet. -/
theorem joinedActual_waveLoad_split_of_complex_weak_clock {E : Type*}
    {f : OuterFields E} {g : BallFields E} {sB sJ : ℝ → ℝ}
    (he : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hrc : 0 < rc) (hab : a < (Couter).xc)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hξpos : 0 < ξ rc)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hF : HasDerivAt (fun x => f.F x 0) (f.U (Couter).xc 0) (Couter).xc)
    (hB : ContDiffOn ℝ 1 (fun r => g.U r 0) (Icc 0 rc))
    (hP : ContDiffOn ℝ 1 (Couter).P (Icc a (Couter).xc))
    (hU : ContDiffOn ℝ 1 (fun x => f.U x 0) (Icc a (Couter).xc))
    (hCB : ContinuousOn (Cball).C (Icc 0 rc))
    (hQB : ContinuousOn (Cball).Q (Icc 0 rc))
    (hsB : ContinuousOn sB (Icc 0 rc))
    (hdUB : ContinuousOn (fun r => deriv (g.U r) 0) (Icc 0 rc))
    (hlapB : ContinuousOn (fun r => g.lap r 0) (Icc 0 rc))
    (hFB : ContinuousOn (fun r => g.F r 0) (Icc 0 rc))
    (hbJ : ContinuousOn (Couter).b (Icc a (Couter).xc))
    (hqJ : ContinuousOn (Couter).q (Icc a (Couter).xc))
    (hsJ : ContinuousOn sJ (Icc a (Couter).xc))
    (hdUJ : ContinuousOn (fun x => deriv (f.U x) 0) (Icc a (Couter).xc))
    (hlapJ : ContinuousOn (fun x => f.lap x 0) (Icc a (Couter).xc))
    (hFJ : ContinuousOn (fun x => f.F x 0) (Icc a (Couter).xc))
    (hweak : ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ (Couter).xc →
      (∫ r in 0..rc, (joinedBallClockLoad Cball g sB r : ℂ) * (φ r : ℂ) +
        (g.U r 0 : ℂ) * deriv (fun t => (φ t : ℂ)) r) +
        ((2 / ε : ℝ) : ℂ) * (∫ x in a..(Couter).xc,
          (joinedShellClockLoad Couter f sJ x : ℂ) * (ψ x : ℂ) +
          (((Couter).P x * f.U x 0 : ℝ) : ℂ) * deriv (fun t => (ψ t : ℂ)) x) = 0) :
    (∀ r ∈ Ioo 0 rc, (Cball).operator g r 0 = sB r) ∧
    (∀ x ∈ Ioo a (Couter).xc,
      deriv (f.U x) 0 + f.lap x 0 / 4 =
        sJ x - deriv (fun t => (Couter).P t * f.U t 0) x +
          (1 - (Couter).k) * deriv (f.U x) 0 + (Couter).eps * (Couter).B * f.U x 0 +
          (1 - (Couter).b x) / 4 * f.lap x 0 + (Couter).q x * f.F x 0) ∧
    HasDerivAt (fun r => f.F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) 0)
      (g.U rc 0) rc := by
  obtain ⟨hball, hshell, hnormal⟩ :=
    joinedActual_load_and_normal_of_complex_weak_clock he hℓ hα hα₁ hK hrc hab hξ₁ hξc hξpos
      hv hv₁ hclock hF hB hP hU hCB hQB hsB hdUB hlapB hFB hbJ hqJ hsJ hdUJ hlapJ hFJ hweak
  refine ⟨hball, fun x hx => ?_, hnormal⟩
  rw [← hshell x hx, OuterCoefficients.operator]
  ring

end WeakClock

end NLW

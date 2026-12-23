module

public import NLW.Radial.JoinedPacketCoreData
public import NLW.Radial.JoinedSphericalRealization

import all NLW.Radial.JoinedWavePremise
import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Angular.ChartOperators

/-! # Paired defects of the averaged native wave load

Lemma 5.5, (5.37), (5.40). The modal readback splits the averaged load into the phase derivative and
the spherical eigenvalue term. A localized spherical eigenvalue identity reduces the difference from
the planar load to the metric commutator in the real wave pairing.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "SW" => 𝓢(Space, ℂ)
local notation "EndS" => Module.End ℂ SW
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "jw" => shellWaveEmbedding

variable {R a b S ε τ : ℝ} {Ω : ℝ × ℝ}

local notation "Amp" => Lp ℂ 2 (shellIntervalMeasure a b)
local notation "μ" => Measure.prod (physicalSphereArea S) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 μ
local notation "av" => (shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
  joinedShellKernel integrable_joinedShellKernel τ)

private theorem joinedWaveModalFamily_add_real_smul
    (m : ℤ × ℤ) (Y : C(UnitSphere, ℝ)) (q p : Amp) (c : ℝ) (θ : OuterTorus) :
    joinedWaveModalFamily (J := S) m Y (q + c • p) θ =
      joinedWaveModalFamily (J := S) m Y q θ +
        (c : ℂ) • joinedWaveModalFamily (J := S) m Y p θ := by
  let z := ballTimeCharacter m θ
  change joinedWaveModalRead (J := S) Y (q + c • p) z =
    joinedWaveModalRead (J := S) Y q z + (c : ℂ) • joinedWaveModalRead (J := S) Y p z
  have hAmp : (Icc a b).indicator (⇑(q + c • p)) =ᵐ[volume]
      fun r => (Icc a b).indicator q r + (c : ℂ) * (Icc a b).indicator p r := by
    have hsum : ∀ᵐ r ∂shellIntervalMeasure a b,
        (q + c • p) r = q r + (c : ℂ) * p r := by
      filter_upwards [Lp.coeFn_add q (c • p), Lp.coeFn_smul c p] with r h₁ h₂
      rw [h₁, Pi.add_apply, show (c • p) r = (c : ℂ) * p r from h₂]
    have hsum' : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Icc a b →
        (q + c • p) r = q r + (c : ℂ) * p r :=
      (ae_restrict_iff' measurableSet_Icc).mp (by
        rw [← restrict_Ioc_eq_restrict_Icc]
        exact hsum)
    filter_upwards [hsum'] with r hr
    by_cases hm : r ∈ Icc a b
    · simpa only [indicator_of_mem hm] using hr hm
    · simp only [indicator_of_notMem hm, mul_zero, add_zero]
  have hs : QuasiMeasurePreserving (Prod.snd : UnitSphere × ℝ → ℝ) μ volume :=
    Measure.quasiMeasurePreserving_snd
  apply Lp.ext
  filter_upwards [joinedWaveModalRead_ae (J := S) Y (q + c • p) z,
    joinedWaveModalRead_ae (J := S) Y q z, joinedWaveModalRead_ae (J := S) Y p z,
    Lp.coeFn_add (joinedWaveModalRead (J := S) Y q z)
      ((c : ℂ) • joinedWaveModalRead (J := S) Y p z),
    Lp.coeFn_smul (c : ℂ) (joinedWaveModalRead (J := S) Y p z),
    hs.ae_eq_comp hAmp] with w h₁ h₂ h₃ h₄ h₅ h₆
  change (Icc a b).indicator (⇑(q + c • p)) w.2 =
    (Icc a b).indicator q w.2 + (c : ℂ) * (Icc a b).indicator p w.2 at h₆
  rw [h₁, h₄, Pi.add_apply, h₂, h₅, Pi.smul_apply, h₃, h₆]
  simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Section 5.4, (5.37), (5.40): the native averaged load is the directional phase derivative of the
continuous averaged radial mode plus its spherical angular load. The formulas hold on the full
radial line. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSliceLine_average_waveLoad_split
    (mode : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hε : 0 < ε) :
    let Y : C(UnitSphere, ℝ) :=
      ⟨fun y => mode.harmonic y, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
    let qU : Amp := av (mode.joinedWaveRadialAmplitudeLp hab)
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency mode.frequency Ω ε)
    let v := joinedWaveModalFamily (J := S) mode.frequency Y (d • qU)
    let κ := (S ^ 2)⁻¹ * ((mode.degree : ℝ) * (mode.degree + 1))
    let f₀ := joinedNativePhaseSliceLine a b S
      (joinedShellAverage a b S τ ((mode.jet ε Ω S hR hab).snd.fst 0))
    let l := joinedNativePhaseSliceLine a b S
      (joinedShellAverage a b S τ (mode.nativeWaveLoad hab ε S Ω))
    (∀ θ, HasDerivAt
      (fun t => joinedWaveModalFamily (J := S) mode.frequency Y qU
        (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • Ω) t)) (v θ) 0) ∧
    (∀ᵐ θ ∂outerTorusMeasure, l θ = v θ - (1 / 4 : ℂ) • ((κ : ℂ) • f₀ θ)) := by
  intro Y qU d v κ f₀ l
  constructor
  · intro θ
    let V : ℝ × ℝ := (2 * Real.pi)⁻¹ • Ω
    have hfreq : 2 * Real.pi *
        ((mode.frequency.1 : ℝ) * V.1 + (mode.frequency.2 : ℝ) * V.2) =
        ε * matchedBallFrequency mode.frequency Ω ε := by
      simp only [V, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, matchedBallFrequency]
      field_simp [Real.pi_ne_zero, hε.ne'] <;> ring
    have hscalar : (Complex.I * ↑(2 * Real.pi *
        ((mode.frequency.1 : ℝ) * V.1 + (mode.frequency.2 : ℝ) * V.2))) = d :=
      congrArg (fun s : ℝ => Complex.I * (s : ℂ)) hfreq
    exact HasDerivAt.congr_deriv
      (hasDerivAt_joinedWaveModalFamily (a := a) (b := b) (J := S) mode.frequency V Y qU θ)
      (congrArg
        (fun c : ℂ => joinedWaveModalFamily (a := a) (b := b) (J := S)
          mode.frequency Y (c • qU) θ) hscalar)
  · let lam₀ : ℝ := (S ^ 2)⁻¹ / 4 * (-(mode.degree : ℝ) * (mode.degree + 1))
    let qF : Amp := av mode.joinedWaveValueAmplitudeLp
    have hlam : lam₀ = -(1 / 4 : ℝ) * κ := by
      dsimp only [lam₀, κ]
      ring
    have hlamComplex : (lam₀ : ℂ) = -(1 / 4 : ℂ) * (κ : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using
        congrArg (fun x : ℝ => (x : ℂ)) hlam
    have hangular (w : Shell) :
        (lam₀ : ℂ) • w = -((1 / 4 : ℂ) • ((κ : ℂ) • w)) := by
      rw [hlamComplex, mul_smul, neg_smul]
    filter_upwards [
      mode.joinedNativePhaseSliceLine_average_waveLoad (J := S) (ε := ε) (τ := τ)
        (Ω := Ω) hab,
      mode.joinedNativePhaseSliceLine_average_value (S := S) (ε := ε) (τ := τ)
        (Ω := Ω) hR hab] with θ hl hf
    change l θ = joinedWaveModalFamily (J := S) mode.frequency Y
      (d • qU + lam₀ • qF) θ at hl
    change f₀ θ = joinedWaveModalFamily (J := S) mode.frequency Y qF θ at hf
    calc
      l θ = joinedWaveModalFamily (J := S) mode.frequency Y (d • qU + lam₀ • qF) θ := hl
      _ = v θ + (lam₀ : ℂ) • joinedWaveModalFamily (J := S) mode.frequency Y qF θ :=
        joinedWaveModalFamily_add_real_smul (a := a) (b := b) (S := S)
          mode.frequency Y (d • qU) qF lam₀ θ
      _ = v θ + (lam₀ : ℂ) • f₀ θ :=
        congrArg (fun w : Shell => v θ + (lam₀ : ℂ) • w) hf.symm
      _ = v θ - (1 / 4 : ℂ) • ((κ : ℂ) • f₀ θ) := by
        rw [hangular, sub_eq_add_neg]

private theorem abs_re_inner_joinedPairedDefect_of_local_eigenvalue
    {X M C K E Y Z : EndS} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : WaveGainAt 0 0 δ (waveSpatialDifference X (C * M * C) E))
    (hX : ∀ f g, ⟪jw (X f), jw g⟫_ℂ = ⟪jw f, jw (X g)⟫_ℂ)
    (hC : ∀ f g, ⟪jw (C f), jw g⟫_ℂ = ⟪jw f, jw (C g)⟫_ℂ)
    (hM : ∀ f g, ⟪jw (M f), jw g⟫_ℂ = ⟪jw f, jw (M g)⟫_ℂ)
    (hE : ∀ f g, ⟪jw (E f), jw g⟫_ℂ = ⟪jw f, jw (E g)⟫_ℂ)
    (hXE : Commute X E) (hCZ : C = Y * Z) (hZE : Commute Z E)
    (hYZ : Commute Y Z) (hYX : Commute Y X)
    (f z : SW) (v : PlaneL2) (κ : ℂ)
    (heigen : Y ((K + E) f) = κ • Y f)
    (hprimitive : Z (X f + Complex.I • z) = 0) :
    |(⟪(v - (1 / 4 : ℂ) • (κ • jw f)) - (v - (1 / 4 : ℂ) • jw (K f)),
      jw ((X * (C * M * C) * X) z)⟫_ℂ).re| ≤ (δ / 8) * ‖jw z‖ ^ 2 := by
  let g := (K + E) f - κ • f
  have hYg : Y g = 0 := by
    simp only [g, map_sub, map_smul, heigen, sub_self]
  have hCX : C (X g) = 0 := by
    rw [hCZ, hYZ.eq]
    change Z (Y (X g)) = 0
    rw [show Y (X g) = X (Y g) from LinearMap.congr_fun hYX.eq g,
      hYg, map_zero, map_zero]
  have horth : ⟪jw g, jw ((X * (C * M * C) * X) z)⟫_ℂ = 0 := by
    change ⟪jw g, jw (X (C (M (C (X z)))))⟫_ℂ = 0
    rw [← hX, ← hC, hCX, map_zero, inner_zero_left]
  have hsplit :
      (v - (1 / 4 : ℂ) • (κ • jw f)) - (v - (1 / 4 : ℂ) • jw (K f)) =
        -(1 / 4 : ℂ) • jw (E f) + (1 / 4 : ℂ) • jw g := by
    simp only [g, LinearMap.add_apply, map_sub, map_add, map_smul, smul_sub,
      smul_add, neg_smul]
    abel
  rw [hsplit, inner_add_left, inner_smul_left _ _ (1 / 4 : ℂ), horth, mul_zero, add_zero]
  exact abs_re_inner_joinedSphericalMetric_le hδ hgain hX hC hM hE
    hXE hCZ hZE hprimitive

/-- Lemma 5.5, (5.37), (5.40): the native modal load has a paired defect of at most `δ / 8` relative
to the planar load. The angular eigenvalue identity is required where the angular test cutoff acts.
The radial primitive relation is required where the radial test cutoff acts. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le
    {ι : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (X C K E Y Z : ι → EndS) (M : ι → OuterTorus → EndS)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : ∀ i ∈ I, ∀ θ,
      WaveGainAt 0 0 δ (waveSpatialDifference (X i) (C i * M i θ * C i) (E i)))
    (hX : ∀ i ∈ I, ∀ f g, ⟪jw (X i f), jw g⟫_ℂ = ⟪jw f, jw (X i g)⟫_ℂ)
    (hC : ∀ i ∈ I, ∀ f g, ⟪jw (C i f), jw g⟫_ℂ = ⟪jw f, jw (C i g)⟫_ℂ)
    (hM : ∀ i ∈ I, ∀ θ f g, ⟪jw (M i θ f), jw g⟫_ℂ = ⟪jw f, jw (M i θ g)⟫_ℂ)
    (hE : ∀ i ∈ I, ∀ f g, ⟪jw (E i f), jw g⟫_ℂ = ⟪jw f, jw (E i g)⟫_ℂ)
    (hXE : ∀ i ∈ I, Commute (X i) (E i)) (hCZ : ∀ i ∈ I, C i = Y i * Z i)
    (hZE : ∀ i ∈ I, Commute (Z i) (E i)) (hYZ : ∀ i ∈ I, Commute (Y i) (Z i))
    (hYX : ∀ i ∈ I, Commute (Y i) (X i)) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let H : C(UnitSphere, ℝ) :=
      ⟨fun w => mode.harmonic w, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency mode.frequency Ω ε)
    let v := joinedWaveModalFamily (J := S) mode.frequency H
      (d • av (mode.joinedWaveRadialAmplitudeLp hab))
    let κ := (S ^ 2)⁻¹ * ((mode.degree : ℝ) * (mode.degree + 1))
    let avg := joinedShellAverage a b S τ
    let f₀ := joinedNativePhaseSliceLine a b S (avg ((mode.jet ε Ω S hR hab).snd.fst 0))
    let u₀ := joinedNativePhaseSliceLine a b S (avg ((mode.jet ε Ω S hR hab).snd.fst 1))
    let l := joinedNativePhaseSliceLine a b S (avg (mode.nativeWaveLoad hab ε S Ω))
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f z : SW,
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      Y i ((K i + E i) f) = (κ : ℂ) • Y i f ∧
      Z i (X i f + Complex.I • z) = 0) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f : SW, B i (f₀ θ) = jw f ∧
      let load := B i (v θ) - (1 / 4 : ℂ) • jw (K i f)
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (δ / 8) * ‖B i (u₀ θ)‖ ^ 2) := by
  intro B H d v κ avg f₀ u₀ l hcore
  have hsplit : ∀ᵐ θ ∂outerTorusMeasure,
      l θ = v θ - (1 / 4 : ℂ) • ((κ : ℂ) • f₀ θ) :=
    (mode.joinedNativePhaseSliceLine_average_waveLoad_split
      (S := S) (τ := τ) (Ω := Ω) hR hab hε).2
  filter_upwards [hsplit, hcore] with θ hload hθ
  intro i hi
  obtain ⟨f, z, hf, hz, hAz, heigen, hprimitive⟩ := hθ i hi
  refine ⟨f, hf, ?_⟩
  dsimp only
  have hl : B i (l θ) = B i (v θ) - (1 / 4 : ℂ) • ((κ : ℂ) • jw f) := by
    rw [hload, map_sub, map_smul, map_smul, hf]
  rw [hl, hz, hAz]
  exact abs_re_inner_joinedPairedDefect_of_local_eigenvalue hδ (hgain i hi θ)
    (hX i hi) (hC i hi) (hM i hi θ) (hE i hi) (hXE i hi) (hCZ i hi)
    (hZE i hi) (hYZ i hi) (hYX i hi) f z (B i (v θ)) (κ : ℂ)
    heigen hprimitive

/-- Lemma 5.5: an exponential chart error with the inverse square loss fits any fixed positive
pairing budget for sufficiently small positive `ε`. -/
theorem eventually_joinedPairedDefect_exp_budget_le (G : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), G * (Real.exp (-ε⁻¹) * (ε⁻¹) ^ 2) / 8 ≤ d := by
  have h := (tendsto_wave_chart_exponential_budget G).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hb := (tendsto_order.1 h).2 (8 * d) (mul_pos (by norm_num) hd)
  filter_upwards [hb] with ε hε
  change G * (Real.exp (-ε⁻¹) * (ε⁻¹) ^ 2) < 8 * d at hε
  linarith only [hε]

end NLW

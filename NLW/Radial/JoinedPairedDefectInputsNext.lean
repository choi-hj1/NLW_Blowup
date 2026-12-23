module

public import NLW.Radial.JoinedPairedDefectInputs

import all NLW.Radial.JoinedPairedDefectInputs
import all NLW.Radial.JoinedPacketCoreData

/-! # Symmetry, commutation, and metric-sum inputs for joined paired defects

Lemma 5.5, (5.37), (5.40). Discharges the remaining symmetry, commutation, and spatial-difference
inputs of `JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_cutoffs` and
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le` for finite metric sums `∑ j, A j * W j`,
the commutative real-multiplier specialization, and the actual radial momentum
`joinedPacketMomentum`.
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

local notation "av" => (shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
  joinedShellKernel integrable_joinedShellKernel τ)

/-- A finite sum of endomorphisms symmetric for the `L²` pairing induced by
`shellWaveEmbedding` is again symmetric. -/
theorem inner_shellWaveEmbedding_sum {κ : Type*} (J : Finset κ) (T : κ → EndS)
    (hT : ∀ j ∈ J, ∀ f g, ⟪jw (T j f), jw g⟫_ℂ = ⟪jw f, jw (T j g)⟫_ℂ)
    (f g : SW) :
    ⟪jw ((∑ j ∈ J, T j) f), jw g⟫_ℂ = ⟪jw f, jw ((∑ j ∈ J, T j) g)⟫_ℂ := by
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun j hj => hT j hj f g

/-- A finite sum of products of commuting `L²`-symmetric endomorphisms is
symmetric for the `L²` pairing induced by `shellWaveEmbedding`. -/
theorem inner_shellWaveEmbedding_sum_mul_commute {κ : Type*} (J : Finset κ)
    (A W : κ → EndS)
    (hA : ∀ j ∈ J, ∀ f g, ⟪jw (A j f), jw g⟫_ℂ = ⟪jw f, jw (A j g)⟫_ℂ)
    (hW : ∀ j ∈ J, ∀ f g, ⟪jw (W j f), jw g⟫_ℂ = ⟪jw f, jw (W j g)⟫_ℂ)
    (hAW : ∀ j ∈ J, Commute (A j) (W j)) (f g : SW) :
    ⟪jw ((∑ j ∈ J, A j * W j) f), jw g⟫_ℂ =
      ⟪jw f, jw ((∑ j ∈ J, A j * W j) g)⟫_ℂ :=
  inner_shellWaveEmbedding_sum J (fun j => A j * W j)
    (fun j hj => inner_shellWaveEmbedding_mul_commute_symm (hA j hj) (hW j hj) (hAW j hj))
    f g

/-- An endomorphism commuting with every summand commutes with the finite sum. -/
theorem commute_sum_right {κ : Type*} (J : Finset κ) (X : EndS) (T : κ → EndS)
    (hT : ∀ j ∈ J, Commute X (T j)) :
    Commute X (∑ j ∈ J, T j) := by
  change X * ∑ j ∈ J, T j = (∑ j ∈ J, T j) * X
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => (hT j hj).eq

/-- An endomorphism commuting with each coefficient and word commutes with
their finite sum of products `∑ j ∈ J, A j * W j`. -/
theorem commute_sum_mul_right {κ : Type*} (J : Finset κ) (X : EndS) (A W : κ → EndS)
    (hA : ∀ j ∈ J, Commute X (A j)) (hW : ∀ j ∈ J, Commute X (W j)) :
    Commute X (∑ j ∈ J, A j * W j) :=
  commute_sum_right J X (fun j => A j * W j) fun j hj => (hA j hj).mul_right (hW j hj)

/-- When `X`, `L`, and `E` pairwise commute, the spatial difference
`waveSpatialDifference X L E` vanishes and therefore satisfies `WaveGainAt 0 0 0`. -/
theorem waveGainAt_waveSpatialDifference_of_commute {X L E : EndS}
    (hXL : Commute X L) (hXE : Commute X E) (hLE : Commute L E) :
    WaveGainAt 0 0 0 (waveSpatialDifference X L E) := by
  have hzero : waveSpatialDifference X L E = 0 := by
    unfold waveSpatialDifference
    calc
      X * L * E - E * L * X = X * (L * E) - E * (L * X) := by rw [mul_assoc, mul_assoc]
      _ = X * (E * L) - E * (X * L) := by rw [hLE.eq, hXL.symm.eq]
      _ = (X * E) * L - (E * X) * L := by rw [← mul_assoc, ← mul_assoc]
      _ = (E * X) * L - (E * X) * L := by rw [hXE.eq]
      _ = 0 := sub_self _
  intro v
  simp only [hzero, LinearMap.zero_apply, map_zero, zero_mul, le_refl]

/-- Radial cutoff localization of the chart mismatch for `joinedPacketMomentum`,
wrapping `smulLeftCLM_shellWave_mismatch_eq_zero` for `realMulEnd`. -/
theorem realMulEnd_joinedPacketMomentum_mismatch_eq_zero {J r₁ r₂ : ℝ} (y : UnitSphere)
    {F U : UnitSphere × ℝ → ℂ} {f u : SW} {x : Space}
    (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    (hD : ∀ w, ∀ r ∈ Ioo r₁ r₂, HasDerivAt (fun t => F (w, t)) (U (w, r)) r)
    (hf : ∀ v, f v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        F (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    (hu : ∀ v, u v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        U (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    {χZ : Space → ℝ} (hχZ : (fun v => (χZ v : ℂ)).HasTemperateGrowth)
    (hχZ₀ : ∀ v : Space, v 0 ∉ Ioo r₁ r₂ → χZ v = 0) :
    realMulEnd χZ (joinedPacketMomentum x f + Complex.I • u) = 0 :=
  smulLeftCLM_shellWave_mismatch_eq_zero y hx₀ hx₁ hx₂ hD hf hu hχZ
    (fun v hv => by simp only [hχZ₀ v hv, Complex.ofReal_zero])

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_real_multipliers` when each error
operator `E i` is also a real-valued temperate-growth multiplier. All operator symmetry,
commutation, and spatial-difference premises (`hgain`, `hE`, `hXE`, `hZE`) are discharged with `δ =
0`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_all_real_multipliers
    {ι : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (χX χY χZ e : ι → Space → ℝ) (m : ι → OuterTorus → Space → ℝ)
    (hχX : ∀ i, (fun x => (χX i x : ℂ)).HasTemperateGrowth)
    (hχY : ∀ i, (fun x => (χY i x : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun x => (χZ i x : ℂ)).HasTemperateGrowth)
    (he : ∀ i, (fun x => (e i x : ℂ)).HasTemperateGrowth)
    (hm : ∀ i θ, (fun x => (m i θ x : ℂ)).HasTemperateGrowth)
    (K : ι → EndS) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => realMulEnd (χX i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let E := fun i => realMulEnd (e i)
    let M := fun i θ => realMulEnd (m i θ)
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
      (∀ x : Space, χY i x ≠ 0 → (K i + E i) f x = (κ : ℂ) * f x) ∧
      (∀ x : Space, χZ i x ≠ 0 → (χX i x : ℂ) * f x + Complex.I * z x = 0)) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f : SW, B i (f₀ θ) = jw f ∧
      let load := B i (v θ) - (1 / 4 : ℂ) • jw (K i f)
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤ 0) := by
  intro B X Y Z C E M H d v κ avg f₀ u₀ l hcore
  have hgain : ∀ i ∈ I, ∀ θ,
      WaveGainAt 0 0 0
        (waveSpatialDifference (X i) (C i * M i θ * C i) (E i)) := by
    intro i _ θ
    have hCE : Commute (C i) (E i) :=
      (commute_realMulEnd (χY i) (e i) (hχY i) (he i)).mul_left
        (commute_realMulEnd (χZ i) (e i) (hχZ i) (he i))
    have hCX : Commute (X i) (C i) :=
      (commute_realMulEnd (χX i) (χY i) (hχX i) (hχY i)).mul_right
        (commute_realMulEnd (χX i) (χZ i) (hχX i) (hχZ i))
    have hXM : Commute (X i) (M i θ) := commute_realMulEnd (χX i) (m i θ) (hχX i) (hm i θ)
    have hME : Commute (M i θ) (E i) := commute_realMulEnd (m i θ) (e i) (hm i θ) (he i)
    exact waveGainAt_waveSpatialDifference_of_commute
      ((hCX.mul_right hXM).mul_right hCX)
      (commute_realMulEnd (χX i) (e i) (hχX i) (he i))
      ((hCE.mul_left hME).mul_left hCE)
  have h := mode.ae_abs_re_inner_joinedPairedDefect_le_of_real_multipliers I hR hab hε hS
    y χ hχ hχb A χX χY χZ m hχX hχY hχZ hm K E (δ := 0) le_rfl hgain
    (fun i _ => inner_shellWaveEmbedding_realMulEnd (e i) (he i))
    (fun i _ => commute_realMulEnd (χX i) (e i) (hχX i) (he i))
    (fun i _ => commute_realMulEnd (χZ i) (e i) (hχZ i) (he i))
    hcore
  simpa only [zero_div, zero_mul] using h

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le` for the actual project radial momentum
`joinedPacketMomentum (x i)`, real-valued temperate-growth angular and radial cutoffs `χY`, `χZ`,
and a finite metric discrepancy sum `E i = ∑ j ∈ J i, Aerr i j * Werr i j`. Discharges `hX`, `hC`,
`hE`, `hXE`, `hCZ`, `hZE`, `hYZ`, and `hgain` (via `wave_gain_localized_shell_metric_sum`), and
reduces the local eigenvalue identity to a pointwise relation on the nonzero set of `χY`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_metric_sum
    {ι κ : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι) (J : ι → Finset κ)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (x : ι → Space) (χY χZ : ι → Space → ℝ)
    (hχY : ∀ i, (fun v => (χY i v : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun v => (χZ i v : ℂ)).HasTemperateGrowth)
    (K : ι → EndS) (M : ι → OuterTorus → EndS)
    (Aerr Werr : ι → κ → EndS) (mOrd : ι → κ → ℤ)
    {c bM dC eX δA w D bA γ η δ : ℝ}
    (hc : 0 ≤ c) (hbM : 0 ≤ bM) (hdC : 0 ≤ dC) (heX : 0 ≤ eX)
    (hδA : 0 ≤ δA) (hw : 0 ≤ w) (hD : 0 ≤ D) (hbA : 0 ≤ bA)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hδ_bound : ∀ i ∈ I,
      ((J i).card : ℝ) *
        (δA * ((2 * c * bM * dC + c ^ 2 * eX) * w +
          D * (2 * Real.pi * ‖x i‖) * (w + 2))) ≤ δ)
    (hM : ∀ i ∈ I, ∀ θ f g, ⟪jw (M i θ f), jw g⟫_ℂ = ⟪jw f, jw (M i θ g)⟫_ℂ)
    (hAerr_symm : ∀ i ∈ I, ∀ j ∈ J i, ∀ f g,
      ⟪jw (Aerr i j f), jw g⟫_ℂ = ⟪jw f, jw (Aerr i j g)⟫_ℂ)
    (hWerr_symm : ∀ i ∈ I, ∀ j ∈ J i, ∀ f g,
      ⟪jw (Werr i j f), jw g⟫_ℂ = ⟪jw f, jw (Werr i j g)⟫_ℂ)
    (hAW_comm : ∀ i ∈ I, ∀ j ∈ J i, Commute (Aerr i j) (Werr i j))
    (hYX : ∀ i ∈ I, Commute (realMulEnd (χY i)) (joinedPacketMomentum (x i)))
    (hCAerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (realMulEnd (χY i) * realMulEnd (χZ i)) (Aerr i j))
    (hZAerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (χZ i)) (Aerr i j))
    (hZWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (χZ i)) (Werr i j))
    (hXAerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (joinedPacketMomentum (x i)) (Aerr i j))
    (hXWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (joinedPacketMomentum (x i)) (Werr i j))
    (hC_gain : ∀ i ∈ I, WaveGainOn (-3) 2 0 c (realMulEnd (χY i) * realMulEnd (χZ i)))
    (hM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 bM (M i θ))
    (hXC_gain : ∀ i ∈ I, WaveGainOn (-2) 2 0 dC
      (joinedPacketMomentum (x i) * (realMulEnd (χY i) * realMulEnd (χZ i)) -
        (realMulEnd (χY i) * realMulEnd (χZ i)) * joinedPacketMomentum (x i)))
    (hXM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 eX
      (joinedPacketMomentum (x i) * M i θ - M i θ * joinedPacketMomentum (x i)))
    (hmOrd : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ mOrd i j ∧ mOrd i j ≤ 2)
    (hWerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-1) 0 (-mOrd i j) w (Werr i j))
    (hAerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-2) 2 0 δA (Aerr i j))
    (hMAerr_gain : ∀ i ∈ I, ∀ θ, ∀ j ∈ J i,
      WaveGainAt (-1 + -mOrd i j) 3 bA (M i θ * Aerr i j - Aerr i j * M i θ))
    (hCWerr_gain : ∀ i ∈ I, ∀ j ∈ J i,
      WaveGainOn (-1) 1 (1 - mOrd i j) γ
        ((realMulEnd (χY i) * realMulEnd (χZ i)) * Werr i j -
          Werr i j * (realMulEnd (χY i) * realMulEnd (χZ i))))
    (hMWerr_gain : ∀ i ∈ I, ∀ θ, ∀ j ∈ J i,
      WaveGainAt (-1) (3 - mOrd i j) η (M i θ * Werr i j - Werr i j * M i θ))
    (hDA : c ^ 2 * bA ≤ D * δA) (hDW : 2 * c * bM * γ + c ^ 2 * η ≤ 2 * D) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => joinedPacketMomentum (x i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let E := fun i => ∑ j ∈ J i, Aerr i j * Werr i j
    let H : C(UnitSphere, ℝ) :=
      ⟨fun w => mode.harmonic w, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency mode.frequency Ω ε)
    let v := joinedWaveModalFamily (J := S) mode.frequency H
      (d • av (mode.joinedWaveRadialAmplitudeLp hab))
    let κ₀ := (S ^ 2)⁻¹ * ((mode.degree : ℝ) * (mode.degree + 1))
    let avg := joinedShellAverage a b S τ
    let f₀ := joinedNativePhaseSliceLine a b S (avg ((mode.jet ε Ω S hR hab).snd.fst 0))
    let u₀ := joinedNativePhaseSliceLine a b S (avg ((mode.jet ε Ω S hR hab).snd.fst 1))
    let l := joinedNativePhaseSliceLine a b S (avg (mode.nativeWaveLoad hab ε S Ω))
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f z : SW,
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      (∀ v : Space, χY i v ≠ 0 → (K i + E i) f v = (κ₀ : ℂ) * f v) ∧
      Z i (X i f + Complex.I • z) = 0) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f : SW, B i (f₀ θ) = jw f ∧
      let load := B i (v θ) - (1 / 4 : ℂ) • jw (K i f)
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (δ / 8) * ‖B i (u₀ θ)‖ ^ 2) := by
  intro B X Y Z C E H d v κ₀ avg f₀ u₀ l hcore
  have hY : ∀ i ∈ I, ∀ f g, ⟪jw (Y i f), jw g⟫_ℂ = ⟪jw f, jw (Y i g)⟫_ℂ :=
    fun i _ => inner_shellWaveEmbedding_realMulEnd (χY i) (hχY i)
  have hZ : ∀ i ∈ I, ∀ f g, ⟪jw (Z i f), jw g⟫_ℂ = ⟪jw f, jw (Z i g)⟫_ℂ :=
    fun i _ => inner_shellWaveEmbedding_realMulEnd (χZ i) (hχZ i)
  have hYZ : ∀ i ∈ I, Commute (Y i) (Z i) :=
    fun i _ => commute_realMulEnd (χY i) (χZ i) (hχY i) (hχZ i)
  have hC : ∀ i ∈ I, ∀ f g, ⟪jw (C i f), jw g⟫_ℂ = ⟪jw f, jw (C i g)⟫_ℂ :=
    fun i hi => inner_shellWaveEmbedding_mul_commute_symm (hY i hi) (hZ i hi) (hYZ i hi)
  have hE : ∀ i ∈ I, ∀ f g, ⟪jw (E i f), jw g⟫_ℂ = ⟪jw f, jw (E i g)⟫_ℂ :=
    fun i hi => inner_shellWaveEmbedding_sum_mul_commute (J i) (Aerr i) (Werr i)
      (hAerr_symm i hi) (hWerr_symm i hi) (hAW_comm i hi)
  have hXE : ∀ i ∈ I, Commute (X i) (E i) :=
    fun i hi => commute_sum_mul_right (J i) (X i) (Aerr i) (Werr i)
      (hXAerr i hi) (hXWerr i hi)
  have hZE : ∀ i ∈ I, Commute (Z i) (E i) :=
    fun i hi => commute_sum_mul_right (J i) (Z i) (Aerr i) (Werr i)
      (hZAerr i hi) (hZWerr i hi)
  have hgain : ∀ i ∈ I, ∀ θ,
      WaveGainAt 0 0 δ (waveSpatialDifference (X i) (C i * M i θ * C i) (E i)) := by
    intro i hi θ
    exact (wave_gain_localized_shell_metric_sum (J i) (Aerr i) (Werr i) (mOrd i)
      hc hbM hdC heX hδA hw hD hbA hγ hη
      (hC_gain i hi) (hM_gain i hi θ) (wave_gain_momentum (x i) 0)
      (hXC_gain i hi) (hXM_gain i hi θ) (hmOrd i hi)
      (hXAerr i hi) (hXWerr i hi) (hWerr_gain i hi) (hAerr_gain i hi)
      (hCAerr i hi) (hMAerr_gain i hi θ) (hCWerr_gain i hi) (hMWerr_gain i hi θ)
      hDA hDW).mono le_rfl (hδ_bound i hi)
  have hcore' : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f z : SW,
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      Y i ((K i + E i) f) = (κ₀ : ℂ) • Y i f ∧
      Z i (X i f + Complex.I • z) = 0 := by
    filter_upwards [hcore] with θ hθ i hi
    obtain ⟨f, z, hf, hz, hAz, heigen, hprim⟩ := hθ i hi
    exact ⟨f, z, hf, hz, hAz,
      realMulEnd_eigen_of_pointwise (χY i) (hχY i) (K i + E i) f (κ₀ : ℂ) heigen,
      hprim⟩
  exact mode.ae_abs_re_inner_joinedPairedDefect_le I hR hab hε hS y χ hχ hχb
    A X C K E Y Z M hδ hgain
    (fun i _ => inner_joinedPacketMomentum (x i))
    hC hM hE hXE (fun _ _ => rfl) hZE hYZ hYX hcore'

end NLW

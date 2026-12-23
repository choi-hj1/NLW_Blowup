module

public import NLW.Radial.JoinedPairedDefectInputsNext

/-! # Real-multiplier metric sums and chart-mismatch inputs for joined paired defects

Lemma 5.5, (5.37), (5.40). Continues `NLW.Radial.JoinedPairedDefectInputsNext` by discharging the
operator symmetry, commutation, commutator-gain, and chart-mismatch inputs of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_metric_sum` when the symbol
multipliers and metric coefficients are real-valued temperate-growth multipliers and when the radial
profile satisfies the frame chart derivative relation.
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

/-- The zero endomorphism satisfies `WaveGainAt p q 0` at every weight pair. -/
theorem waveGainAt_zero (p q : ℤ) : WaveGainAt p q 0 (0 : EndS) := by
  intro v
  simp only [LinearMap.zero_apply, map_zero, zero_mul, le_refl]

/-- The commutator of two commuting endomorphisms vanishes and therefore
satisfies `WaveGainAt p q 0` at every weight pair. -/
theorem waveGainAt_commutator_of_commute {T₁ T₂ : EndS} (p q : ℤ)
    (h : Commute T₁ T₂) :
    WaveGainAt p q 0 (T₁ * T₂ - T₂ * T₁) := by
  have hzero : T₁ * T₂ - T₂ * T₁ = 0 := sub_eq_zero.mpr h.eq
  rw [hzero]
  exact waveGainAt_zero p q

/-- The product of two real-valued temperate-growth multipliers commutes with
any third real-valued temperate-growth multiplier. -/
theorem commute_mul_realMulEnd_realMulEnd {χY χZ g : Space → ℝ}
    (hχY : (fun v => (χY v : ℂ)).HasTemperateGrowth)
    (hχZ : (fun v => (χZ v : ℂ)).HasTemperateGrowth)
    (hg : (fun v => (g v : ℂ)).HasTemperateGrowth) :
    Commute (realMulEnd χY * realMulEnd χZ) (realMulEnd g) :=
  (commute_realMulEnd χY g hχY hg).mul_left (commute_realMulEnd χZ g hχZ hg)

/-- A finite sum of products of real-valued temperate-growth multipliers with
a single family is symmetric for `shellWaveEmbedding` whenever each pair
commutes and each right factor is symmetric. -/
theorem inner_shellWaveEmbedding_sum_realMulEnd_mul {κ : Type*} (J : Finset κ)
    (g : κ → Space → ℝ)
    (hg : ∀ j ∈ J, (fun v => (g j v : ℂ)).HasTemperateGrowth)
    (W : κ → EndS)
    (hW : ∀ j ∈ J, ∀ f₁ f₂, ⟪jw (W j f₁), jw f₂⟫_ℂ = ⟪jw f₁, jw (W j f₂)⟫_ℂ)
    (hgW : ∀ j ∈ J, Commute (realMulEnd (g j)) (W j))
    (f₁ f₂ : SW) :
    ⟪jw ((∑ j ∈ J, realMulEnd (g j) * W j) f₁), jw f₂⟫_ℂ =
      ⟪jw f₁, jw ((∑ j ∈ J, realMulEnd (g j) * W j) f₂)⟫_ℂ :=
  inner_shellWaveEmbedding_sum_mul_commute J (fun j => realMulEnd (g j)) W
    (fun j hj => inner_shellWaveEmbedding_realMulEnd (g j) (hg j hj))
    hW hgW f₁ f₂

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_metric_sum` when the symbol
`M i θ = realMulEnd (m i θ)` and the metric error coefficients `Aerr i j = realMulEnd (aerr i j)`
are real-valued temperate-growth multipliers. Discharges `hM`, `hAerr_symm`, `hCAerr`, `hZAerr`,
`hMAerr_gain` (with `bA = 0`), and `hDA`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum
    {ι κ : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι) (J : ι → Finset κ)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (x : ι → Space) (χY χZ : ι → Space → ℝ)
    (hχY : ∀ i, (fun v => (χY i v : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun v => (χZ i v : ℂ)).HasTemperateGrowth)
    (K : ι → EndS) (m : ι → OuterTorus → Space → ℝ)
    (hm : ∀ i θ, (fun v => (m i θ v : ℂ)).HasTemperateGrowth)
    (aerr : ι → κ → Space → ℝ)
    (haerr : ∀ i j, (fun v => (aerr i j v : ℂ)).HasTemperateGrowth)
    (Werr : ι → κ → EndS) (mOrd : ι → κ → ℤ)
    {c bM dC eX δA w D γ η δ : ℝ}
    (hc : 0 ≤ c) (hbM : 0 ≤ bM) (hdC : 0 ≤ dC) (heX : 0 ≤ eX)
    (hδA : 0 ≤ δA) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hδ_bound : ∀ i ∈ I,
      ((J i).card : ℝ) *
        (δA * ((2 * c * bM * dC + c ^ 2 * eX) * w +
          D * (2 * Real.pi * ‖x i‖) * (w + 2))) ≤ δ)
    (hWerr_symm : ∀ i ∈ I, ∀ j ∈ J i, ∀ f g,
      ⟪jw (Werr i j f), jw g⟫_ℂ = ⟪jw f, jw (Werr i j g)⟫_ℂ)
    (hAW_comm : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (aerr i j)) (Werr i j))
    (hYX : ∀ i ∈ I, Commute (realMulEnd (χY i)) (joinedPacketMomentum (x i)))
    (hZWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (χZ i)) (Werr i j))
    (hXAerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (aerr i j)))
    (hXWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (joinedPacketMomentum (x i)) (Werr i j))
    (hC_gain : ∀ i ∈ I, WaveGainOn (-3) 2 0 c (realMulEnd (χY i) * realMulEnd (χZ i)))
    (hM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 bM (realMulEnd (m i θ)))
    (hXC_gain : ∀ i ∈ I, WaveGainOn (-2) 2 0 dC
      (joinedPacketMomentum (x i) * (realMulEnd (χY i) * realMulEnd (χZ i)) -
        (realMulEnd (χY i) * realMulEnd (χZ i)) * joinedPacketMomentum (x i)))
    (hXM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 eX
      (joinedPacketMomentum (x i) * realMulEnd (m i θ) -
        realMulEnd (m i θ) * joinedPacketMomentum (x i)))
    (hmOrd : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ mOrd i j ∧ mOrd i j ≤ 2)
    (hWerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-1) 0 (-mOrd i j) w (Werr i j))
    (hAerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-2) 2 0 δA (realMulEnd (aerr i j)))
    (hCWerr_gain : ∀ i ∈ I, ∀ j ∈ J i,
      WaveGainOn (-1) 1 (1 - mOrd i j) γ
        ((realMulEnd (χY i) * realMulEnd (χZ i)) * Werr i j -
          Werr i j * (realMulEnd (χY i) * realMulEnd (χZ i))))
    (hMWerr_gain : ∀ i ∈ I, ∀ θ, ∀ j ∈ J i,
      WaveGainAt (-1) (3 - mOrd i j) η
        (realMulEnd (m i θ) * Werr i j - Werr i j * realMulEnd (m i θ)))
    (hDW : 2 * c * bM * γ + c ^ 2 * η ≤ 2 * D) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => joinedPacketMomentum (x i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let M := fun i θ => realMulEnd (m i θ)
    let E := fun i => ∑ j ∈ J i, realMulEnd (aerr i j) * Werr i j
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
  exact mode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_metric_sum I J
    hR hab hε hS y χ hχ hχb A x χY χZ hχY hχZ K
    (fun i θ => realMulEnd (m i θ))
    (fun i j => realMulEnd (aerr i j))
    Werr mOrd
    hc hbM hdC heX hδA hw hD (bA := 0) le_rfl hγ hη hδ
    hδ_bound
    (fun i _ θ => inner_shellWaveEmbedding_realMulEnd (m i θ) (hm i θ))
    (fun i _ j _ => inner_shellWaveEmbedding_realMulEnd (aerr i j) (haerr i j))
    hWerr_symm hAW_comm hYX
    (fun i _ j _ => commute_mul_realMulEnd_realMulEnd (hχY i) (hχZ i) (haerr i j))
    (fun i _ j _ => commute_realMulEnd (χZ i) (aerr i j) (hχZ i) (haerr i j))
    hZWerr hXAerr hXWerr
    hC_gain hM_gain hXC_gain hXM_gain hmOrd
    hWerr_gain hAerr_gain
    (fun i _ θ j _ =>
      waveGainAt_commutator_of_commute (-1 + -mOrd i j) 3
        (commute_realMulEnd (m i θ) (aerr i j) (hm i θ) (haerr i j)))
    hCWerr_gain hMWerr_gain
    (by simpa only [mul_zero] using mul_nonneg hD hδA)
    hDW

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum` that also
discharges the chart-mismatch hypothesis `Z i (X i f + I • z) = 0` from the radial frame-chart
derivative relation via `realMulEnd_joinedPacketMomentum_mismatch_eq_zero`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum_chart
    {ι κ : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι) (J : ι → Finset κ)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (x : ι → Space) (χY χZ : ι → Space → ℝ)
    (hχY : ∀ i, (fun v => (χY i v : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun v => (χZ i v : ℂ)).HasTemperateGrowth)
    (r₁ r₂ : ι → ℝ)
    (hx₀ : ∀ i ∈ I, x i 0 = 1) (hx₁ : ∀ i ∈ I, x i 1 = 0) (hx₂ : ∀ i ∈ I, x i 2 = 0)
    (hχZ₀ : ∀ i ∈ I, ∀ v : Space, v 0 ∉ Ioo (r₁ i) (r₂ i) → χZ i v = 0)
    (K : ι → EndS) (m : ι → OuterTorus → Space → ℝ)
    (hm : ∀ i θ, (fun v => (m i θ v : ℂ)).HasTemperateGrowth)
    (aerr : ι → κ → Space → ℝ)
    (haerr : ∀ i j, (fun v => (aerr i j v : ℂ)).HasTemperateGrowth)
    (Werr : ι → κ → EndS) (mOrd : ι → κ → ℤ)
    {c bM dC eX δA w D γ η δ : ℝ}
    (hc : 0 ≤ c) (hbM : 0 ≤ bM) (hdC : 0 ≤ dC) (heX : 0 ≤ eX)
    (hδA : 0 ≤ δA) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hδ_bound : ∀ i ∈ I,
      ((J i).card : ℝ) *
        (δA * ((2 * c * bM * dC + c ^ 2 * eX) * w +
          D * (2 * Real.pi * ‖x i‖) * (w + 2))) ≤ δ)
    (hWerr_symm : ∀ i ∈ I, ∀ j ∈ J i, ∀ f g,
      ⟪jw (Werr i j f), jw g⟫_ℂ = ⟪jw f, jw (Werr i j g)⟫_ℂ)
    (hAW_comm : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (aerr i j)) (Werr i j))
    (hYX : ∀ i ∈ I, Commute (realMulEnd (χY i)) (joinedPacketMomentum (x i)))
    (hZWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (realMulEnd (χZ i)) (Werr i j))
    (hXAerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (aerr i j)))
    (hXWerr : ∀ i ∈ I, ∀ j ∈ J i, Commute (joinedPacketMomentum (x i)) (Werr i j))
    (hC_gain : ∀ i ∈ I, WaveGainOn (-3) 2 0 c (realMulEnd (χY i) * realMulEnd (χZ i)))
    (hM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 bM (realMulEnd (m i θ)))
    (hXC_gain : ∀ i ∈ I, WaveGainOn (-2) 2 0 dC
      (joinedPacketMomentum (x i) * (realMulEnd (χY i) * realMulEnd (χZ i)) -
        (realMulEnd (χY i) * realMulEnd (χZ i)) * joinedPacketMomentum (x i)))
    (hXM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 eX
      (joinedPacketMomentum (x i) * realMulEnd (m i θ) -
        realMulEnd (m i θ) * joinedPacketMomentum (x i)))
    (hmOrd : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ mOrd i j ∧ mOrd i j ≤ 2)
    (hWerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-1) 0 (-mOrd i j) w (Werr i j))
    (hAerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-2) 2 0 δA (realMulEnd (aerr i j)))
    (hCWerr_gain : ∀ i ∈ I, ∀ j ∈ J i,
      WaveGainOn (-1) 1 (1 - mOrd i j) γ
        ((realMulEnd (χY i) * realMulEnd (χZ i)) * Werr i j -
          Werr i j * (realMulEnd (χY i) * realMulEnd (χZ i))))
    (hMWerr_gain : ∀ i ∈ I, ∀ θ, ∀ j ∈ J i,
      WaveGainAt (-1) (3 - mOrd i j) η
        (realMulEnd (m i θ) * Werr i j - Werr i j * realMulEnd (m i θ)))
    (hDW : 2 * c * bM * γ + c ^ 2 * η ≤ 2 * D) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => joinedPacketMomentum (x i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let M := fun i θ => realMulEnd (m i θ)
    let E := fun i => ∑ j ∈ J i, realMulEnd (aerr i j) * Werr i j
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
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ (f z : SW) (F U : UnitSphere × ℝ → ℂ),
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      (∀ v : Space, χY i v ≠ 0 → (K i + E i) f v = (κ₀ : ℂ) * f v) ∧
      (∀ w, ∀ r ∈ Ioo (r₁ i) (r₂ i), HasDerivAt (fun t => F (w, t)) (U (w, r)) r) ∧
      (∀ v, f v = (frameChartDisk S ×ˢ (univ : Set ℝ)).indicator
        (fun p => (Real.sqrt (frameChartAreaDensity S p.1 : ℝ) : ℂ) *
          F (frameChartDirection (y i) S p.1, p.2)) (((v 1, v 2) : ℝ × ℝ), v 0)) ∧
      (∀ v, z v = (frameChartDisk S ×ˢ (univ : Set ℝ)).indicator
        (fun p => (Real.sqrt (frameChartAreaDensity S p.1 : ℝ) : ℂ) *
          U (frameChartDirection (y i) S p.1, p.2)) (((v 1, v 2) : ℝ × ℝ), v 0))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f : SW, B i (f₀ θ) = jw f ∧
      let load := B i (v θ) - (1 / 4 : ℂ) • jw (K i f)
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (δ / 8) * ‖B i (u₀ θ)‖ ^ 2) := by
  intro B X Y Z C M E H d v κ₀ avg f₀ u₀ l hcore
  have hcore' : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f z : SW,
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      (∀ v : Space, χY i v ≠ 0 → (K i + E i) f v = (κ₀ : ℂ) * f v) ∧
      Z i (X i f + Complex.I • z) = 0 := by
    filter_upwards [hcore] with θ hθ i hi
    obtain ⟨f, z, F, U, hf, hz, hAz, heigen, hD', hf', hz'⟩ := hθ i hi
    exact ⟨f, z, hf, hz, hAz, heigen,
      realMulEnd_joinedPacketMomentum_mismatch_eq_zero (y i)
        (hx₀ i hi) (hx₁ i hi) (hx₂ i hi) hD' hf' hz' (hχZ i) (hχZ₀ i hi)⟩
  exact mode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum I J
    hR hab hε hS y χ hχ hχb A x χY χZ hχY hχZ K m hm aerr haerr Werr mOrd
    hc hbM hdC heX hδA hw hD hγ hη hδ
    hδ_bound hWerr_symm hAW_comm hYX hZWerr hXAerr hXWerr
    hC_gain hM_gain hXC_gain hXM_gain hmOrd
    hWerr_gain hAerr_gain hCWerr_gain hMWerr_gain hDW hcore'

end NLW

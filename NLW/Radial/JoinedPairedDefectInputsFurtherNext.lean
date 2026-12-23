module

public import NLW.Radial.JoinedPairedDefectInputsFurther

/-! # Real-multiplier error families for joined paired defects

Lemma 5.5, (5.37), (5.40). Continues `NLW.Radial.JoinedPairedDefectInputsFurther` by discharging the
remaining operator symmetry, commutation, and `WaveGainAt` commutator-gain inputs of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum` and its
chart variant when the error factors `Werr i j` are also real-valued temperate-growth multipliers
`realMulEnd (werr i j)`.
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

/-- The commutator of two real-valued temperate-growth multipliers vanishes and
therefore satisfies `WaveGainAt p q 0` at every weight pair. -/
theorem waveGainAt_commutator_realMulEnd {f g : Space → ℝ} (p q : ℤ)
    (hf : (fun v => (f v : ℂ)).HasTemperateGrowth)
    (hg : (fun v => (g v : ℂ)).HasTemperateGrowth) :
    WaveGainAt p q 0 (realMulEnd f * realMulEnd g - realMulEnd g * realMulEnd f) :=
  waveGainAt_commutator_of_commute p q (commute_realMulEnd f g hf hg)

/-- A real-valued temperate-growth multiplier commutes with any finite sum of
products of two real-valued temperate-growth multipliers. -/
theorem commute_realMulEnd_sum_realMulEnd_mul {κ : Type*} (J : Finset κ)
    (g : Space → ℝ) (hg : (fun v => (g v : ℂ)).HasTemperateGrowth)
    (a w : κ → Space → ℝ)
    (ha : ∀ j ∈ J, (fun v => (a j v : ℂ)).HasTemperateGrowth)
    (hw : ∀ j ∈ J, (fun v => (w j v : ℂ)).HasTemperateGrowth) :
    Commute (realMulEnd g) (∑ j ∈ J, realMulEnd (a j) * realMulEnd (w j)) :=
  Commute.sum_right J _ _ fun j hj =>
    (commute_realMulEnd g (a j) hg (ha j hj)).mul_right
      (commute_realMulEnd g (w j) hg (hw j hj))

/-- A finite sum of products of two real-valued temperate-growth multipliers is
symmetric for `shellWaveEmbedding`. -/
theorem inner_shellWaveEmbedding_sum_realMulEnd_mul_realMulEnd {κ : Type*} (J : Finset κ)
    (a w : κ → Space → ℝ)
    (ha : ∀ j ∈ J, (fun v => (a j v : ℂ)).HasTemperateGrowth)
    (hw : ∀ j ∈ J, (fun v => (w j v : ℂ)).HasTemperateGrowth)
    (f₁ f₂ : SW) :
    ⟪jw ((∑ j ∈ J, realMulEnd (a j) * realMulEnd (w j)) f₁), jw f₂⟫_ℂ =
      ⟪jw f₁, jw ((∑ j ∈ J, realMulEnd (a j) * realMulEnd (w j)) f₂)⟫_ℂ :=
  inner_shellWaveEmbedding_sum_realMulEnd_mul J a ha (fun j => realMulEnd (w j))
    (fun j hj => inner_shellWaveEmbedding_realMulEnd (w j) (hw j hj))
    (fun j hj => commute_realMulEnd (a j) (w j) (ha j hj) (hw j hj)) f₁ f₂

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum` when the
error factors `Werr i j = realMulEnd (werr i j)` are real-valued temperate-growth multipliers.
Discharges `hWerr_symm`, `hAW_comm`, `hZWerr`, and `hMWerr_gain` (with `η = 0`), reducing `hDW` to
`c * bM * γ ≤ D`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_pair_sum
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
    (aerr werr : ι → κ → Space → ℝ)
    (haerr : ∀ i j, (fun v => (aerr i j v : ℂ)).HasTemperateGrowth)
    (hwerr : ∀ i j, (fun v => (werr i j v : ℂ)).HasTemperateGrowth)
    (mOrd : ι → κ → ℤ)
    {c bM dC eX δA w D γ δ : ℝ}
    (hc : 0 ≤ c) (hbM : 0 ≤ bM) (hdC : 0 ≤ dC) (heX : 0 ≤ eX)
    (hδA : 0 ≤ δA) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hδ_bound : ∀ i ∈ I,
      ((J i).card : ℝ) *
        (δA * ((2 * c * bM * dC + c ^ 2 * eX) * w +
          D * (2 * Real.pi * ‖x i‖) * (w + 2))) ≤ δ)
    (hYX : ∀ i ∈ I, Commute (realMulEnd (χY i)) (joinedPacketMomentum (x i)))
    (hXAerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (aerr i j)))
    (hXWerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (werr i j)))
    (hC_gain : ∀ i ∈ I, WaveGainOn (-3) 2 0 c (realMulEnd (χY i) * realMulEnd (χZ i)))
    (hM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 bM (realMulEnd (m i θ)))
    (hXC_gain : ∀ i ∈ I, WaveGainOn (-2) 2 0 dC
      (joinedPacketMomentum (x i) * (realMulEnd (χY i) * realMulEnd (χZ i)) -
        (realMulEnd (χY i) * realMulEnd (χZ i)) * joinedPacketMomentum (x i)))
    (hXM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 eX
      (joinedPacketMomentum (x i) * realMulEnd (m i θ) -
        realMulEnd (m i θ) * joinedPacketMomentum (x i)))
    (hmOrd : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ mOrd i j ∧ mOrd i j ≤ 2)
    (hWerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-1) 0 (-mOrd i j) w (realMulEnd (werr i j)))
    (hAerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-2) 2 0 δA (realMulEnd (aerr i j)))
    (hCWerr_gain : ∀ i ∈ I, ∀ j ∈ J i,
      WaveGainOn (-1) 1 (1 - mOrd i j) γ
        ((realMulEnd (χY i) * realMulEnd (χZ i)) * realMulEnd (werr i j) -
          realMulEnd (werr i j) * (realMulEnd (χY i) * realMulEnd (χZ i))))
    (hDW : c * bM * γ ≤ D) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => joinedPacketMomentum (x i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let M := fun i θ => realMulEnd (m i θ)
    let E := fun i => ∑ j ∈ J i, realMulEnd (aerr i j) * realMulEnd (werr i j)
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
  exact mode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum I J
    hR hab hε hS y χ hχ hχb A x χY χZ hχY hχZ K m hm aerr haerr
    (fun i j => realMulEnd (werr i j)) mOrd
    hc hbM hdC heX hδA hw hD hγ (η := 0) le_rfl hδ
    hδ_bound
    (fun i _ j _ => inner_shellWaveEmbedding_realMulEnd (werr i j) (hwerr i j))
    (fun i _ j _ => commute_realMulEnd (aerr i j) (werr i j) (haerr i j) (hwerr i j))
    hYX
    (fun i _ j _ => commute_realMulEnd (χZ i) (werr i j) (hχZ i) (hwerr i j))
    hXAerr hXWerr
    hC_gain hM_gain hXC_gain hXM_gain hmOrd
    hWerr_gain hAerr_gain hCWerr_gain
    (fun i _ θ j _ =>
      waveGainAt_commutator_realMulEnd (-1) (3 - mOrd i j) (hm i θ) (hwerr i j))
    (by
      rw [mul_zero, add_zero, mul_assoc 2 c bM, mul_assoc 2 (c * bM) γ]
      exact mul_le_mul_of_nonneg_left hDW (by norm_num : (0 : ℝ) ≤ 2))

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum_chart` when
the error factors `Werr i j = realMulEnd (werr i j)` are real-valued temperate-growth multipliers.
Discharges `hWerr_symm`, `hAW_comm`, `hZWerr`, `hMWerr_gain` (with `η = 0`), and the chart-mismatch
hypothesis from the radial frame-chart derivative relation. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_pair_sum_chart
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
    (aerr werr : ι → κ → Space → ℝ)
    (haerr : ∀ i j, (fun v => (aerr i j v : ℂ)).HasTemperateGrowth)
    (hwerr : ∀ i j, (fun v => (werr i j v : ℂ)).HasTemperateGrowth)
    (mOrd : ι → κ → ℤ)
    {c bM dC eX δA w D γ δ : ℝ}
    (hc : 0 ≤ c) (hbM : 0 ≤ bM) (hdC : 0 ≤ dC) (heX : 0 ≤ eX)
    (hδA : 0 ≤ δA) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hδ_bound : ∀ i ∈ I,
      ((J i).card : ℝ) *
        (δA * ((2 * c * bM * dC + c ^ 2 * eX) * w +
          D * (2 * Real.pi * ‖x i‖) * (w + 2))) ≤ δ)
    (hYX : ∀ i ∈ I, Commute (realMulEnd (χY i)) (joinedPacketMomentum (x i)))
    (hXAerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (aerr i j)))
    (hXWerr : ∀ i ∈ I, ∀ j ∈ J i,
      Commute (joinedPacketMomentum (x i)) (realMulEnd (werr i j)))
    (hC_gain : ∀ i ∈ I, WaveGainOn (-3) 2 0 c (realMulEnd (χY i) * realMulEnd (χZ i)))
    (hM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 bM (realMulEnd (m i θ)))
    (hXC_gain : ∀ i ∈ I, WaveGainOn (-2) 2 0 dC
      (joinedPacketMomentum (x i) * (realMulEnd (χY i) * realMulEnd (χZ i)) -
        (realMulEnd (χY i) * realMulEnd (χZ i)) * joinedPacketMomentum (x i)))
    (hXM_gain : ∀ i ∈ I, ∀ θ, WaveGainOn (-2) 0 2 eX
      (joinedPacketMomentum (x i) * realMulEnd (m i θ) -
        realMulEnd (m i θ) * joinedPacketMomentum (x i)))
    (hmOrd : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ mOrd i j ∧ mOrd i j ≤ 2)
    (hWerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-1) 0 (-mOrd i j) w (realMulEnd (werr i j)))
    (hAerr_gain : ∀ i ∈ I, ∀ j ∈ J i, WaveGainOn (-2) 2 0 δA (realMulEnd (aerr i j)))
    (hCWerr_gain : ∀ i ∈ I, ∀ j ∈ J i,
      WaveGainOn (-1) 1 (1 - mOrd i j) γ
        ((realMulEnd (χY i) * realMulEnd (χZ i)) * realMulEnd (werr i j) -
          realMulEnd (werr i j) * (realMulEnd (χY i) * realMulEnd (χZ i))))
    (hDW : c * bM * γ ≤ D) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => joinedPacketMomentum (x i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
    let M := fun i θ => realMulEnd (m i θ)
    let E := fun i => ∑ j ∈ J i, realMulEnd (aerr i j) * realMulEnd (werr i j)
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
  exact mode.ae_abs_re_inner_joinedPairedDefect_le_of_momentum_real_metric_sum_chart I J
    hR hab hε hS y χ hχ hχb A x χY χZ hχY hχZ r₁ r₂ hx₀ hx₁ hx₂ hχZ₀ K m hm aerr haerr
    (fun i j => realMulEnd (werr i j)) mOrd
    hc hbM hdC heX hδA hw hD hγ (η := 0) le_rfl hδ
    hδ_bound
    (fun i _ j _ => inner_shellWaveEmbedding_realMulEnd (werr i j) (hwerr i j))
    (fun i _ j _ => commute_realMulEnd (aerr i j) (werr i j) (haerr i j) (hwerr i j))
    hYX
    (fun i _ j _ => commute_realMulEnd (χZ i) (werr i j) (hχZ i) (hwerr i j))
    hXAerr hXWerr
    hC_gain hM_gain hXC_gain hXM_gain hmOrd
    hWerr_gain hAerr_gain hCWerr_gain
    (fun i _ θ j _ =>
      waveGainAt_commutator_realMulEnd (-1) (3 - mOrd i j) (hm i θ) (hwerr i j))
    (by
      rw [mul_zero, add_zero, mul_assoc 2 c bM, mul_assoc 2 (c * bM) γ]
      exact mul_le_mul_of_nonneg_left hDW (by norm_num : (0 : ℝ) ≤ 2))

end NLW

module

public import NLW.Radial.JoinedPairedDefect

/-! # Real cutoff and multiplier inputs for joined paired defects

Lemma 5.5, (5.37), (5.40). Real-valued temperate-growth cutoff operators on `𝓢(Space, ℂ)` supply the
symmetry, factorization, and commutation inputs required by
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le`. The local eigenvalue and primitive
identities reduce to pointwise relations on the nonzero sets of the angular and radial cutoffs.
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

/-- Multiplication by a real-valued function as a linear endomorphism of
complex Schwartz space on `Space`. It agrees with pointwise multiplication
whenever the complexified coefficient has temperate growth. -/
noncomputable def realMulEnd (r : Space → ℝ) : EndS :=
  (SchwartzMap.smulLeftCLM ℂ (fun x => (r x : ℂ))).toLinearMap

/-- Pointwise evaluation of a real-valued temperate-growth multiplier. -/
theorem realMulEnd_apply (r : Space → ℝ)
    (hr : (fun x => (r x : ℂ)).HasTemperateGrowth) (f : SW) (x : Space) :
    realMulEnd r f x = (r x : ℂ) * f x := by
  simp only [realMulEnd, ContinuousLinearMap.coe_coe,
    SchwartzMap.smulLeftCLM_apply_apply hr, smul_eq_mul]

/-- Real-valued temperate-growth multipliers are symmetric for the `L²`
pairing induced by `shellWaveEmbedding`. -/
theorem inner_shellWaveEmbedding_realMulEnd (r : Space → ℝ)
    (hr : (fun x => (r x : ℂ)).HasTemperateGrowth) (f g : SW) :
    ⟪jw (realMulEnd r f), jw g⟫_ℂ = ⟪jw f, jw (realMulEnd r g)⟫_ℂ := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(realMulEnd r f).coeFn_toLp h2 volume, g.coeFn_toLp h2 volume,
    f.coeFn_toLp h2 volume, (realMulEnd r g).coeFn_toLp h2 volume]
    with x h1 h2f h3 h4
  change ⟪(realMulEnd r f).toLp 2 volume x, g.toLp 2 volume x⟫_ℂ =
    ⟪f.toLp 2 volume x, (realMulEnd r g).toLp 2 volume x⟫_ℂ
  rw [h1, h2f, h3, h4, realMulEnd_apply r hr, realMulEnd_apply r hr]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Any two real-valued temperate-growth multipliers commute in `Module.End ℂ SW`. -/
theorem commute_realMulEnd (r₁ r₂ : Space → ℝ)
    (hr₁ : (fun x => (r₁ x : ℂ)).HasTemperateGrowth)
    (hr₂ : (fun x => (r₂ x : ℂ)).HasTemperateGrowth) :
    Commute (realMulEnd r₁) (realMulEnd r₂) := by
  apply LinearMap.ext
  intro f
  apply SchwartzMap.ext
  intro x
  change realMulEnd r₁ (realMulEnd r₂ f) x = realMulEnd r₂ (realMulEnd r₁ f) x
  rw [realMulEnd_apply r₁ hr₁, realMulEnd_apply r₂ hr₂,
    realMulEnd_apply r₂ hr₂, realMulEnd_apply r₁ hr₁]
  ring

/-- The product of two commuting symmetric endomorphisms is symmetric for the
`L²` pairing induced by `shellWaveEmbedding`. -/
theorem inner_shellWaveEmbedding_mul_commute_symm {Y Z : EndS}
    (hY : ∀ f g, ⟪jw (Y f), jw g⟫_ℂ = ⟪jw f, jw (Y g)⟫_ℂ)
    (hZ : ∀ f g, ⟪jw (Z f), jw g⟫_ℂ = ⟪jw f, jw (Z g)⟫_ℂ)
    (hYZ : Commute Y Z) (f g : SW) :
    ⟪jw ((Y * Z) f), jw g⟫_ℂ = ⟪jw f, jw ((Y * Z) g)⟫_ℂ := by
  change ⟪jw (Y (Z f)), jw g⟫_ℂ = ⟪jw f, jw (Y (Z g))⟫_ℂ
  rw [hY, hZ, show Z (Y g) = Y (Z g) from LinearMap.congr_fun hYZ.symm.eq g]

/-- A pointwise eigenvalue relation on the nonzero set of a real cutoff
implies the corresponding operator identity after applying the cutoff. -/
theorem realMulEnd_eigen_of_pointwise (r : Space → ℝ)
    (hr : (fun x => (r x : ℂ)).HasTemperateGrowth)
    (T : EndS) (f : SW) (κ : ℂ)
    (h : ∀ x : Space, r x ≠ 0 → T f x = κ * f x) :
    realMulEnd r (T f) = κ • realMulEnd r f := by
  apply SchwartzMap.ext
  intro x
  change realMulEnd r (T f) x = κ * realMulEnd r f x
  rw [realMulEnd_apply r hr, realMulEnd_apply r hr]
  by_cases hx : r x = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul, mul_zero]
  · rw [h x hx]
    ring

/-- A pointwise radial primitive relation on the nonzero set of a real radial
cutoff implies the corresponding operator identity. -/
theorem realMulEnd_primitive_of_pointwise (rZ rX : Space → ℝ)
    (hrZ : (fun x => (rZ x : ℂ)).HasTemperateGrowth)
    (hrX : (fun x => (rX x : ℂ)).HasTemperateGrowth)
    (f z : SW)
    (h : ∀ x : Space, rZ x ≠ 0 → (rX x : ℂ) * f x + Complex.I * z x = 0) :
    realMulEnd rZ (realMulEnd rX f + Complex.I • z) = 0 := by
  apply SchwartzMap.ext
  intro x
  rw [realMulEnd_apply rZ hrZ]
  change (rZ x : ℂ) * (realMulEnd rX f x + Complex.I * z x) = 0
  rw [realMulEnd_apply rX hrX]
  by_cases hx : rZ x = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul]
  · rw [h x hx, mul_zero]

/-- Lemma 5.5, (5.37), (5.40): restatement of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le` with the chart cutoffs `X`, `Y`, `Z`
realized as real-valued temperate-growth multipliers and `C = Y * Z`. Symmetry of `X`, `C`, the
factorization `C = Y * Z`, and the commutators `Commute Y Z` and `Commute Y X` are discharged, and
the local eigenvalue and primitive identities are reduced to pointwise relations on the nonzero sets
of `χY` and `χZ`. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_cutoffs
    {ι : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (χX χY χZ : ι → Space → ℝ)
    (hχX : ∀ i, (fun x => (χX i x : ℂ)).HasTemperateGrowth)
    (hχY : ∀ i, (fun x => (χY i x : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun x => (χZ i x : ℂ)).HasTemperateGrowth)
    (K E : ι → EndS) (M : ι → OuterTorus → EndS)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : ∀ i ∈ I, ∀ θ,
      WaveGainAt 0 0 δ
        (waveSpatialDifference (realMulEnd (χX i))
          ((realMulEnd (χY i) * realMulEnd (χZ i)) * M i θ *
            (realMulEnd (χY i) * realMulEnd (χZ i)))
          (E i)))
    (hM : ∀ i ∈ I, ∀ θ f g, ⟪jw (M i θ f), jw g⟫_ℂ = ⟪jw f, jw (M i θ g)⟫_ℂ)
    (hE : ∀ i ∈ I, ∀ f g, ⟪jw (E i f), jw g⟫_ℂ = ⟪jw f, jw (E i g)⟫_ℂ)
    (hXE : ∀ i ∈ I, Commute (realMulEnd (χX i)) (E i))
    (hZE : ∀ i ∈ I, Commute (realMulEnd (χZ i)) (E i)) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => realMulEnd (χX i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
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
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (δ / 8) * ‖B i (u₀ θ)‖ ^ 2) := by
  intro B X Y Z C H d v κ avg f₀ u₀ l hcore
  have hX : ∀ i ∈ I, ∀ f g, ⟪jw (X i f), jw g⟫_ℂ = ⟪jw f, jw (X i g)⟫_ℂ :=
    fun i _ => inner_shellWaveEmbedding_realMulEnd (χX i) (hχX i)
  have hY : ∀ i ∈ I, ∀ f g, ⟪jw (Y i f), jw g⟫_ℂ = ⟪jw f, jw (Y i g)⟫_ℂ :=
    fun i _ => inner_shellWaveEmbedding_realMulEnd (χY i) (hχY i)
  have hZ : ∀ i ∈ I, ∀ f g, ⟪jw (Z i f), jw g⟫_ℂ = ⟪jw f, jw (Z i g)⟫_ℂ :=
    fun i _ => inner_shellWaveEmbedding_realMulEnd (χZ i) (hχZ i)
  have hYZ : ∀ i ∈ I, Commute (Y i) (Z i) :=
    fun i _ => commute_realMulEnd (χY i) (χZ i) (hχY i) (hχZ i)
  have hYX : ∀ i ∈ I, Commute (Y i) (X i) :=
    fun i _ => commute_realMulEnd (χY i) (χX i) (hχY i) (hχX i)
  have hC : ∀ i ∈ I, ∀ f g, ⟪jw (C i f), jw g⟫_ℂ = ⟪jw f, jw (C i g)⟫_ℂ :=
    fun i hi => inner_shellWaveEmbedding_mul_commute_symm (hY i hi) (hZ i hi) (hYZ i hi)
  have hcore' : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ∃ f z : SW,
      B i (f₀ θ) = jw f ∧ B i (u₀ θ) = jw z ∧
      A i θ (jw z) = jw ((X i * (C i * M i θ * C i) * X i) z) ∧
      Y i ((K i + E i) f) = (κ : ℂ) • Y i f ∧
      Z i (X i f + Complex.I • z) = 0 := by
    filter_upwards [hcore] with θ hθ i hi
    obtain ⟨f, z, hf, hz, hAz, heigen, hprim⟩ := hθ i hi
    exact ⟨f, z, hf, hz, hAz,
      realMulEnd_eigen_of_pointwise (χY i) (hχY i) (K i + E i) f (κ : ℂ) heigen,
      realMulEnd_primitive_of_pointwise (χZ i) (χX i) (hχZ i) (hχX i) f z hprim⟩
  exact mode.ae_abs_re_inner_joinedPairedDefect_le I hR hab hε hS y χ hχ hχb
    A X C K E Y Z M hδ hgain hX hC hM hE hXE (fun _ _ => rfl) hZE hYZ hYX hcore'

/-- Lemma 5.5, (5.37), (5.40): specialization of
`JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_cutoffs` when each chart metric factor
`M i θ` is also realized by a real-valued temperate-growth multiplier, discharging `hM` as well. -/
theorem JoinedSmoothJetMode.ae_abs_re_inner_joinedPairedDefect_le_of_real_multipliers
    {ι : Type*} (mode : JoinedSmoothJetMode R a b) (I : Finset ι)
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i w, |χ i w| ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (χX χY χZ : ι → Space → ℝ) (m : ι → OuterTorus → Space → ℝ)
    (hχX : ∀ i, (fun x => (χX i x : ℂ)).HasTemperateGrowth)
    (hχY : ∀ i, (fun x => (χY i x : ℂ)).HasTemperateGrowth)
    (hχZ : ∀ i, (fun x => (χZ i x : ℂ)).HasTemperateGrowth)
    (hm : ∀ i θ, (fun x => (m i θ x : ℂ)).HasTemperateGrowth)
    (K E : ι → EndS)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : ∀ i ∈ I, ∀ θ,
      WaveGainAt 0 0 δ
        (waveSpatialDifference (realMulEnd (χX i))
          ((realMulEnd (χY i) * realMulEnd (χZ i)) *
            realMulEnd (m i θ) *
            (realMulEnd (χY i) * realMulEnd (χZ i)))
          (E i)))
    (hE : ∀ i ∈ I, ∀ f g, ⟪jw (E i f), jw g⟫_ℂ = ⟪jw f, jw (E i g)⟫_ℂ)
    (hXE : ∀ i ∈ I, Commute (realMulEnd (χX i)) (E i))
    (hZE : ∀ i ∈ I, Commute (realMulEnd (χZ i)) (E i)) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let X := fun i => realMulEnd (χX i)
    let Y := fun i => realMulEnd (χY i)
    let Z := fun i => realMulEnd (χZ i)
    let C := fun i => Y i * Z i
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
      |(⟪B i (l θ) - load, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (δ / 8) * ‖B i (u₀ θ)‖ ^ 2) :=
  mode.ae_abs_re_inner_joinedPairedDefect_le_of_cutoffs I hR hab hε hS y χ hχ hχb
    A χX χY χZ hχX hχY hχZ K E (fun i θ => realMulEnd (m i θ)) hδ hgain
    (fun i _ θ => inner_shellWaveEmbedding_realMulEnd (m i θ) (hm i θ)) hE hXE hZE

end NLW

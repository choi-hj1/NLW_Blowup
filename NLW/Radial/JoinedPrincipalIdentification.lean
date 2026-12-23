module

public import NLW.Radial.JoinedNativeBaseBounds
public import NLW.Radial.JoinedWaveTransfer

import all NLW.Radial.JoinedActualWaveBudget

/-! # Conditional transfers for the compressed wave coefficient and `∂ₓP₁`

Proposition 5.7, (5.7), (5.37) and (5.40). These are conditional transfer lemmas, not an
identification of `P'` with `ε W₀`. Assumed data: a chart realization `P' = compression (chart sum
of Dp + Esm)`, chartwise bounds `‖Dp - ε W‖ ≤ ε r₁` and `‖Esm‖ ≤ ε r₂`, the spherical realization of
the load, and the chartwise local cancellation up to `r ‖B u₀‖²`. From these, the norm bound `‖P' -
ε • W₀‖ ≤ ε (r₁ + r₂)` is derived (no `o(ε)` is asserted). Compatibility with the actual wave and
parameter-uniform choice of the budgets are not established here. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

section Linear

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
local notation "H" => Lp G 2 outerTorusMeasure

/-- The phase lift is affine in the phase family. -/
theorem joinedActualWavePhaseLift_sub_smul (A D : C(OuterTorus, G →L[ℂ] G)) (c : ℂ) (u : H) :
    joinedActualWavePhaseLift (A - c • D) u =
      joinedActualWavePhaseLift A u - c • joinedActualWavePhaseLift D u := by
  apply Lp.ext
  filter_upwards [joinedActualWavePhaseLift_ae (A - c • D) u, joinedActualWavePhaseLift_ae A u,
    joinedActualWavePhaseLift_ae D u,
    Lp.coeFn_sub (joinedActualWavePhaseLift A u) (c • joinedActualWavePhaseLift D u),
    Lp.coeFn_smul c (joinedActualWavePhaseLift D u)] with θ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, Pi.sub_apply, h₂, h₅, Pi.smul_apply, h₃]
  simp only [sub_apply, smul_apply]

end Linear

section ChartSum

variable {ι 𝕜 H : Type*} {G : ι → Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  [∀ i, CompleteSpace (G i)]

/-- The chart transfer is affine in the chart operators. -/
theorem chartOperatorSum_sub_smul (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M N : ∀ i, G i →L[𝕜] G i) (c : 𝕜) :
    chartOperatorSum s B M - c • chartOperatorSum s B N =
      chartOperatorSum s B (fun i => M i - c • N i) := by
  ext u : 1
  apply ext_inner_right 𝕜
  intro v
  rw [sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, inner_chartOperatorSum, inner_chartOperatorSum, inner_chartOperatorSum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left]

end ChartSum

section Identification

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- The native compression is real-affine in the phase family. -/
theorem joinedActualWaveCompression_sub_smul (A D : C(OuterTorus, Shell →L[ℂ] Shell)) (c : ℝ) :
    joinedActualWaveCompression (a := a) (b := b) (A - (c : ℂ) • D) =
      joinedActualWaveCompression (a := a) (b := b) A -
        c • joinedActualWaveCompression (a := a) (b := b) D := by
  ext u : 1
  apply ext_inner_right ℝ
  intro v
  rw [sub_apply, smul_apply, inner_sub_left,
    real_inner_smul_left, inner_joinedActualWaveCompression, inner_joinedActualWaveCompression,
    inner_joinedActualWaveCompression, joinedActualWavePhaseLift_sub_smul, inner_sub_left,
    inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul]

/-- (5.7): if the native derivative coefficient is the compression of a phase family `D` with `‖D -
ε G‖ ≤ ε r` at every phase, then it differs from `ε` times the compressed `G` by at most `ε r`. -/
theorem norm_joinedPrincipal_sub_smul_compression_le (P' : Hx →L[ℝ] Hx)
    (D G : C(OuterTorus, Shell →L[ℂ] Shell)) {ε r : ℝ} (hεr : 0 ≤ ε * r)
    (hreal : P' = joinedActualWaveCompression (a := a) (b := b) D)
    (hD : ∀ θ, ‖D θ - (ε : ℂ) • G θ‖ ≤ ε * r) :
    ‖P' - ε • joinedActualWaveCompression (a := a) (b := b) G‖ ≤ ε * r := by
  rw [hreal, ← joinedActualWaveCompression_sub_smul]
  exact norm_joinedActualWaveCompression_le _ hεr fun θ => by
    rw [sub_apply, smul_apply]
    exact hD θ

/-- (5.7), chart form: the native derivative coefficient is realized as the compressed chart sum of
the native chart coefficients `Dp` plus a smoothing remainder `E`. The chart errors `‖Dp i - ε W i‖
≤ ε r₁` are spent once by square summation, and the remainder costs `ε r₂`. -/
theorem norm_joinedPrincipal_sub_smul_chartCompression_le {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (Dp W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) (E : C(OuterTorus, Shell →L[ℂ] Shell))
    (P' : Hx →L[ℝ] Hx) {ε r₁ r₂ : ℝ} (h₁ : 0 ≤ ε * r₁) (h₂ : 0 ≤ ε * r₂)
    (hchart : ∀ θ, ∀ i ∈ I, ‖Dp i θ - (ε : ℂ) • W i θ‖ ≤ ε * r₁)
    (hsmooth : ∀ θ, ‖E θ‖ ≤ ε * r₂) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    P' = joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B Dp + E) →
    ‖P' - ε • joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)‖ ≤
      ε * (r₁ + r₂) := by
  intro B hreal
  apply norm_joinedPrincipal_sub_smul_compression_le P' _ _ (by rw [mul_add]; exact add_nonneg h₁ h₂)
    hreal
  intro θ
  change ‖chartOperatorSum I B (fun i => Dp i θ) + E θ -
    (ε : ℂ) • chartOperatorSum I B (fun i => W i θ)‖ ≤ _
  rw [add_sub_right_comm, chartOperatorSum_sub_smul, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hsmooth θ))
  exact norm_chartOperatorSum_le I B _ h₁ (hchart θ) fun u => by
    simpa only [one_mul] using sum_norm_sq_l2ShellWaveChart_le I hS y χ hχ hχb hk u

/-- Proposition 5.7, (5.39) with (5.7): the radial premise of
`joined_basic_B_of_integrated_wave_test` for the actual compressed chart operator `W₀`, including
the smoothing error of the averaged principal term `∂ₓ Π P₁ Π U + j Π (∂ₓP₁) Π U`. -/
theorem abs_inner_joinedPrincipal_radial_sub_chartCompression_le {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (Dp W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) (E : C(OuterTorus, Shell →L[ℂ] Shell))
    (hτ : τ ≠ 0) (P P' : Hx →L[ℝ] Hx)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (hdP : let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
      let R := LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
      HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
        ((E.comp (P.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
        (E.comp (P'.comp R)) 0)
    {ε r₁ r₂ : ℝ} (he : 0 ≤ ε) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {j m : ℕ} (hj : j ≤ m)
    (hchart : ∀ θ, ∀ i ∈ I, ‖Dp i θ - (ε : ℂ) • W i θ‖ ≤ ε * r₁)
    (hsmooth : ∀ θ, ‖E θ‖ ≤ ε * r₂) (U : Hx) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    P' = joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B Dp + E) →
    |⟪joinedShellAverageDeriv a b S τ (P (joinedShellAverage a b S τ U)) +
        (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ) P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier (joinedShellAverage a b S τ)
        (joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)) U,
          U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * (r₁ + r₂)) * ‖U‖ ^ 2 := by
  intro B hreal
  exact abs_inner_joinedShell_radial_sub_le hτ P P' _ hP hP' hdP he (add_nonneg hr₁ hr₂) hj
    (norm_joinedPrincipal_sub_smul_chartCompression_le I hS y χ hχ hχb hk Dp W E P'
      (mul_nonneg he hr₁) (mul_nonneg he hr₂) hchart hsmooth hreal) U

/-- Proposition 5.7, (5.40), Lemma 5.5: the wave premise of `joined_basic_B_of_integrated_wave_test`
from three separately named pieces: the phase test family (`hA`, `hu`, `hs`, `hAb`), the spherical
realization of the averaged load on each chart (`hsph`), and the separated-cone remainder of the
local cancellation (`hcone`). -/
theorem abs_inner_joinedWave_premise_of_pieces {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A D W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) (L U : Hx)
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (D i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    {ε Cwave rWave B₀ d r : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ Cwave) (hj : j ≤ m)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hbudget : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave)
    (hAb : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
    let avg := joinedShellAverage a b S τ
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖Rl θ i‖ ≤ d ∧
      B i (l θ) = load θ i + Rl θ i (B i (u₀ θ))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (B i (u₀ θ)), B i (u₀ θ)⟫_ℂ).re -
        joinedWaveTransferFluxJet A D u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2 := by
  intro B S₀ W₀ avg l u₀ hsph hcone
  exact abs_inner_joinedWaveTransfer_integrated_le I hS y χ hχ hχb hk A D W L U u v load Rl Ω τ
    hA hu hs hε hC hj hB₀ hd hr hbudget (by
      filter_upwards [hsph, hcone] with θ h₁ h₂
      exact fun i hi => ⟨hAb θ i hi, (h₁ i hi).1, (h₁ i hi).2, h₂ i hi⟩)

/-- Proposition 5.7, (5.40), with (5.7): a conditional source-to-energy bound (not a paired
inequality) of `joined_basic_B_of_integrated_wave_test_of_split_ball` for the compressed chart
operators `S₀`, `W₀`. Assumed: the chart realization of `P'`, the chartwise bounds `‖Dp - ε W‖ ≤ ε
r₁`, `‖Esm‖ ≤ ε r₂`, the load realization, the chartwise cancellation, and separate energy and
budget bounds (`hbase`, `hEta`, `hMass`, `hJ`, `hDamp`, `hDiv`, `hErr`, `hbudget`). The radial input
is only `‖P' - ε • W₀‖ ≤ ε (r₁ + r₂)`. The hypotheses are not shown to be compatible with the actual
wave. -/
theorem joined_basic_B_of_principal_identification {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A Dφ W Dp : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (Esm : C(OuterTorus, Shell →L[ℂ] Shell))
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    (hτ : τ ≠ 0) (P P' : Hx →L[ℝ] Hx)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (hdP : let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
      let R := LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
      HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
        ((E.comp (P.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
        (E.comp (P'.comp R)) 0)
    {U V F MV X L Rx Q Jd Ex hx : Hx}
    {ε lam K Bd C Cwave rWave A₀ Ib pb₀ pb Cb Sb B₀ d r r₁ r₂ : ℝ} {j m N : ℕ}
    (hQ : Q = joinedShellAverageDeriv a b S τ (P (joinedShellAverage a b S τ U)))
    (hJd : Jd = (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ) P' U)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hj : j ≤ m)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + Rx + (-(ε * Bd)) • U) (heq : hx = X + (Q + Jd) + Ex)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A₀ ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪Jd, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave (((m : ℝ) + 1 / 2) * (r₁ + r₂)) rWave m N ≤
      1 / 16)
    (hwave : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave)
    (hAb : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀)
    (hchart : ∀ θ, ∀ i ∈ I, ‖Dp i θ - (ε : ℂ) • W i θ‖ ≤ ε * r₁)
    (hsmooth : ∀ θ, ‖Esm θ‖ ≤ ε * r₂) :
    let avg := joinedShellAverage a b S τ
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let T := ε • joinedPairingMultiplier avg S₀ U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    P' = joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B Dp + Esm) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖Rl θ i‖ ≤ d ∧
      B i (l θ) = load θ i + Rl θ i (B i (u₀ θ))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (B i (u₀ θ)), B i (u₀ θ)⟫_ℂ).re -
        joinedWaveTransferFluxJet A Dφ u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    |Bd| * ‖S₀‖ ≤ C →
    (|⟪Rx + (Q + Jd), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪Ex, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 64) →
    (|pb - pb₀| ≤ E₀ / 64) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) /
      (1 / 32) := by
  intro avg B S₀ l u₀ T E₀ ℬ hreal hsph hcone hDamp hDiv hErr hxball hBall
  subst hQ hJd
  have hWave := abs_inner_joinedWave_premise_of_pieces (τ := τ) I hS y χ hχ hχb hk A Dφ W L U
    u v load Rl Ω hA hu hs hε.le hCwave hj hB₀ hd hr hwave hAb hsph hcone
  have hRad := abs_inner_joinedPrincipal_radial_sub_chartCompression_le I hS y χ hχ hχb hk
    Dp W Esm hτ P P' hP hP' hdP hε.le hr₁ hr₂ hj hchart hsmooth U hreal
  exact joined_basic_B_of_integrated_wave_test_of_split_ball (τ := τ) S₀ _ hε hε₁ hlam hK hC
    hCwave (by positivity) hrw hIb hCb hSb hF hM hX heq hbase hEta hMass hJ hDamp hbudget
    hWave hRad hDiv hErr hxball hBall

end Identification

end NLW

module

public import NLW.Radial.JoinedSmoothingBudget

import all NLW.Radial.JoinedShellWaveGain
import all NLW.Angular.ChartIsometry
import all NLW.Angular.ChartTransfer
import all NLW.Angular.ChartOperators

/-! # The transferred principal multiplier

Proposition 5.7, (5.40), and Lemma 5.5. The operators `Wᵢ` in the theorems which lead to (5.40) are
a free parameter. Choosing the transferred multiplication `Wᵢ θ = ε⁻¹ Tᵢ M θ Tᵢ†`, where `M θ` is
multiplication by `deriv p` on the full-line physical shell and `Tᵢ = l2ShellWaveChart hS (y i)`,
the local chart comparison of `joined_basic_B_of_joinedCoefficientMul_of_localChart` holds with `r₂
= 0`.

On the planar side `Tᵢ` intertwines the shell multiplication with the
multiplication by the transported coefficient `q ∘ chart`, so on fields
supported in the chart `ε Wᵢ θ` is that planar multiplication. The quadratic
form of `Wᵢ θ` on a chart field is `ε⁻¹` times the shell quadratic form of `M θ`.
-/

public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace NLW

variable {S : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "μz" => Measure.prod (physicalSphereArea S) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- The phase coefficient transported to planar chart coordinates `(x, z₁, z₂)`. -/
@[expose] noncomputable def joinedChartPhaseProfile (S : ℝ) (y : UnitSphere) (q : ℝ → C(Y, ℝ))
    (θ : OuterTorus) (v : Space) : ℂ :=
  joinedPhaseProfile q θ (frameChartDirection y S (v 1, v 2), v 0)

/-- The joint shell chart intertwines the phase multiplication with the planar
multiplication by the transported coefficient. -/
theorem l2ShellWaveChart_joinedPhaseShellMul_ae (hS : 0 < S) (y : UnitSphere)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) (θ : OuterTorus)
    (w : Shell) :
    l2ShellWaveChart hS y (joinedPhaseShellMul S q hq hqc θ w) =ᵐ[volume]
      fun v => joinedChartPhaseProfile S y q θ v * l2ShellWaveChart hS y w v := by
  have hf : (joinedPhaseShellMul S q hq hqc θ w : UnitSphere × ℝ → ℂ)
      =ᵐ[(μz).restrict (frameChartUnitHemisphere y ×ˢ univ)]
        fun z => joinedPhaseProfile q θ z * w z :=
    ae_restrict_of_ae (joinedPhaseShellMul_ae S hq hqc θ w)
  have h₂ : l2PhysicalFrameChartProd volume hS y (joinedPhaseShellMul S q hq hqc θ w)
      =ᵐ[(volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)]
        (frameChartDisk S ×ˢ (univ : Set ℝ)).indicator
          (fun z => (Real.sqrt (frameChartAreaDensity S z.1 : ℝ) : ℂ) *
            (joinedPhaseProfile q θ (frameChartDirection y S z.1, z.2) *
              w (frameChartDirection y S z.1, z.2))) :=
    l2ChartTransfer_coeFn_of_ae_eq _ _ _ _ _ hf
  have h₁ := Lp.coeFn_compMeasurePreserving
    (l2PhysicalFrameChartProd volume hS y (joinedPhaseShellMul S q hq hqc θ w))
    measurePreserving_shellWaveCoordinates
  have h₃ := measurePreserving_shellWaveCoordinates.quasiMeasurePreserving.ae_eq_comp h₂
  filter_upwards [h₁.trans h₃, l2ShellWaveChart_coeFn hS y w] with v hv hw
  change l2ShellWaveChart hS y (joinedPhaseShellMul S q hq hqc θ w) v = _ at hv
  rw [hv, hw, Function.comp_apply, joinedChartPhaseProfile]
  by_cases hmem : (((v 1, v 2) : ℝ × ℝ), v 0) ∈ frameChartDisk S ×ˢ (univ : Set ℝ)
  · rw [indicator_of_mem hmem, indicator_of_mem hmem]
    ring
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]

/-- The joint shell chart is isometric on fields vanishing off its hemisphere. -/
theorem norm_l2ShellWaveChart_of_ae_zero_off (hS : 0 < S) (y : UnitSphere) (u : Shell)
    (hu : ∀ᵐ z ∂μz, z.1 ∉ frameChartUnitHemisphere y → u z = 0) :
    ‖l2ShellWaveChart hS y u‖ = ‖u‖ := by
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_shellWaveCoordinates
      (l2PhysicalFrameChartProd volume hS y u)‖ = _
  rw [LinearIsometry.norm_map]
  exact norm_l2PhysicalFrameChartProd_eq_of_ae_zero_off (ρ := volume) hS y u hu

/-- The adjoint of the joint shell chart inverts it on fields vanishing off its hemisphere. -/
theorem l2ShellWaveChart_adjoint_apply_apply (hS : 0 < S) (y : UnitSphere) (u : Shell)
    (hu : ∀ᵐ z ∂μz, z.1 ∉ frameChartUnitHemisphere y → u z = 0) :
    ((l2ShellWaveChart hS y)†) (l2ShellWaveChart hS y u) = u :=
  adjoint_apply_apply_eq_of_norm_eq _ (norm_l2ShellWaveChart_le_one hS y)
    (norm_l2ShellWaveChart_of_ae_zero_off hS y u hu)

/-- The transferred principal multiplier `θ ↦ ε⁻¹ T M θ T†` of one chart. -/
@[expose] noncomputable def joinedTransferredPrincipal (hS : 0 < S) (y : UnitSphere) (q : ℝ → C(Y, ℝ))
    (hq : Continuous q) (hqc : HasCompactSupport q) (ε : ℝ) :
    C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2) :=
  ⟨fun θ => (ε : ℂ)⁻¹ • (l2ShellWaveChart hS y ∘L joinedPhaseShellMul S q hq hqc θ ∘L
      (l2ShellWaveChart hS y)†),
    by
      have h : Continuous fun θ => l2ShellWaveChart hS y ∘L
          joinedPhaseShellMul S q hq hqc θ ∘L (l2ShellWaveChart hS y)† :=
        continuous_const.clm_comp
          ((joinedPhaseShellMul S q hq hqc).continuous.clm_comp continuous_const)
      exact h.const_smul ((ε : ℂ)⁻¹)⟩

theorem joinedTransferredPrincipal_apply (hS : 0 < S) (y : UnitSphere) {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q) (ε : ℝ) (θ : OuterTorus) :
    joinedTransferredPrincipal hS y q hq hqc ε θ = (ε : ℂ)⁻¹ • (l2ShellWaveChart hS y ∘L
      joinedPhaseShellMul S q hq hqc θ ∘L (l2ShellWaveChart hS y)†) := rfl

/-- The local chart comparison holds exactly for the transferred multiplier. -/
theorem norm_sub_smul_joinedTransferredPrincipal (hS : 0 < S) (y : UnitSphere)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) {ε : ℝ} (hε : ε ≠ 0)
    (θ : OuterTorus) :
    ‖l2ShellWaveChart hS y ∘L joinedPhaseShellMul S q hq hqc θ ∘L (l2ShellWaveChart hS y)† -
      (ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ‖ ≤ ε * 0 := by
  rw [joinedTransferredPrincipal_apply, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hε), sub_self,
    norm_zero, mul_zero]

/-- On fields supported in the chart hemisphere, `ε W θ` is the planar
multiplication by the transported coefficient. -/
theorem joinedTransferredPrincipal_apply_ae (hS : 0 < S) (y : UnitSphere)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) {ε : ℝ} (hε : ε ≠ 0)
    (θ : OuterTorus) (u : Shell)
    (hu : ∀ᵐ z ∂μz, z.1 ∉ frameChartUnitHemisphere y → u z = 0) :
    (ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ (l2ShellWaveChart hS y u)
      =ᵐ[volume] fun v => joinedChartPhaseProfile S y q θ v * l2ShellWaveChart hS y u v := by
  have hW : (ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ =
      l2ShellWaveChart hS y ∘L joinedPhaseShellMul S q hq hqc θ ∘L (l2ShellWaveChart hS y)† := by
    rw [joinedTransferredPrincipal_apply, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hε)]
  rw [show (ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ (l2ShellWaveChart hS y u) =
      ((ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ) (l2ShellWaveChart hS y u) from rfl,
    hW, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, l2ShellWaveChart_adjoint_apply_apply hS y u hu]
  exact l2ShellWaveChart_joinedPhaseShellMul_ae hS y hq hqc θ u

/-- The quadratic form of the transferred multiplier on a chart field is `ε⁻¹`
times the shell quadratic form of the phase multiplication. -/
theorem inner_joinedTransferredPrincipal (hS : 0 < S) (y : UnitSphere)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) (ε : ℝ)
    (θ : OuterTorus) (u : Shell)
    (hu : ∀ᵐ z ∂μz, z.1 ∉ frameChartUnitHemisphere y → u z = 0) :
    ⟪joinedTransferredPrincipal hS y q hq hqc ε θ (l2ShellWaveChart hS y u),
      l2ShellWaveChart hS y u⟫_ℂ = (ε : ℂ)⁻¹ * ⟪joinedPhaseShellMul S q hq hqc θ u, u⟫_ℂ := by
  change ⟪(ε : ℂ)⁻¹ • (l2ShellWaveChart hS y ∘L joinedPhaseShellMul S q hq hqc θ ∘L
      (l2ShellWaveChart hS y)†) (l2ShellWaveChart hS y u), l2ShellWaveChart hS y u⟫_ℂ = _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    l2ShellWaveChart_adjoint_apply_apply hS y u hu, ← Complex.ofReal_inv, inner_smul_left,
    Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_right,
    l2ShellWaveChart_adjoint_apply_apply hS y u hu]


/-- On a cut-off chart field, the quadratic form of the transferred multiplier
is `ε⁻¹` times the shell quadratic form of the phase multiplication on the
cut-off field. -/
theorem inner_joinedTransferredPrincipal_l2ChartMap (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (hzero : ∀ z, z.1 ∉ frameChartUnitHemisphere y → χ z = 0)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) (ε : ℝ)
    (θ : OuterTorus) (w : Shell) :
    ⟪joinedTransferredPrincipal hS y q hq hqc ε θ (l2ChartMap (l2ShellWaveChart hS y) χ hχ hχb w),
      l2ChartMap (l2ShellWaveChart hS y) χ hχ hχb w⟫_ℂ = (ε : ℂ)⁻¹ *
        ⟪joinedPhaseShellMul S q hq hqc θ (l2ChartCutoff χ hχ hχb w), l2ChartCutoff χ hχ hχb w⟫_ℂ :=
  inner_joinedTransferredPrincipal hS y hq hqc ε θ (l2ChartCutoff χ hχ hχb w) (by
    filter_upwards [l2ChartCutoff_coeFn χ hχ hχb w] with z hz hout
    exact hz.trans (by rw [hzero z hout, Complex.ofReal_zero, zero_smul]))

section Actual

variable {a b τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40), with Lemma 5.5 and (5.7): the paired energy inequality for the actual
coefficient `P = joinedCoefficientMul p` with the wave test multipliers chosen as the transferred
multiplications `Wᵢ θ = ε⁻¹ Tᵢ M θ Tᵢ†`. The smoothing budget is then spent with `r₂ = 0`; the
remaining chart-specific inputs, in addition to the assumed base energy and pairing bounds, are the
chart load decomposition and the local flux comparison for these `Wᵢ`. -/
theorem joined_basic_B_of_joinedCoefficientMul_of_transferredPrincipal {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A Dφ : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    (hτ : τ ≠ 0) {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b)
    {U V F MV X L Rx Q Jd Ex hx : Hx}
    {ε lam K Bd C Cwave rWave A₀ Ib pb₀ pb Cb Sb B₀ d r : ℝ} {j m N : ℕ}
    (hQ : Q = joinedShellAverageDeriv a b S τ
      (joinedCoefficientMul a b S p hp.continuous hpc (joinedShellAverage a b S τ U)))
    (hJd : Jd = (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ)
      (joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv) U)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) (hj : j ≤ m)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + Rx + (-(ε * Bd)) • U) (heq : hx = X + (Q + Jd) + Ex)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A₀ ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪Jd, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave 0 rWave m N ≤
      1 / 16)
    (hwave : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave)
    (hAb : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀)
    (hzero : ∀ i z, z.1 ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    (hcov : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
      z.2 ∈ Ioc a b → ∑ i ∈ I, (χ i z) ^ 2 = 1) :
    let avg := joinedShellAverage a b S τ
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let T := ε • joinedPairingMultiplier avg S₀ U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    let M := joinedPhaseShellMul S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖Rl θ i‖ ≤ d ∧
      B i (l θ) = load θ i + Rl θ i (B i (u₀ θ))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (((ε : ℂ)⁻¹ * ⟪M θ (l2ChartCutoff (χ i) (hχ i) (hχb i) (u₀ θ)),
          l2ChartCutoff (χ i) (hχ i) (hχb i) (u₀ θ)⟫_ℂ).re) -
        joinedWaveTransferFluxJet A Dφ u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    |Bd| * ‖S₀‖ ≤ C →
    (|⟪Rx + (Q + Jd), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪Ex, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 64) →
    (|pb - pb₀| ≤ E₀ / 64) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) /
      (1 / 32) := by
  intro avg B S₀ l u₀ T E₀ ℬ M hR hflux
  have hb : outerZeroOrderBudget ε lam K C Cwave (((m : ℝ) + 1 / 2) * 0) rWave m N ≤ 1 / 16 := by
    rwa [mul_zero]
  exact joined_basic_B_of_joinedCoefficientMul_of_localChart I hS y χ hχ hχb hk A Dφ
    (fun i => joinedTransferredPrincipal hS (y i) (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv ε) u v load Rl Ω hA hu hs hτ hp hpc hps hQ hJd hε hε₁ hlam hK hC hCwave hrw
    hIb hCb hSb hB₀ hd hr le_rfl hj hF hM hX heq hbase hEta hMass hJ hb hwave hAb hzero hcov
    (fun θ i _ => norm_sub_smul_joinedTransferredPrincipal hS (y i) _ _ hε.ne' θ) hR (by
      filter_upwards [hflux] with θ hθ i hi
      rw [show ⟪joinedTransferredPrincipal hS (y i) (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv ε θ (B i (u₀ θ)),
          B i (u₀ θ)⟫_ℂ = _ from inner_joinedTransferredPrincipal_l2ChartMap hS (y i) (χ i) (hχ i)
          (hχb i) (hzero i) _ _ ε θ (u₀ θ)]
      exact hθ i hi)

end Actual

end NLW

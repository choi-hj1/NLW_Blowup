module

public import NLW.Radial.JoinedPrincipalRealization

/-! # The conditional source-to-energy norm bound for (5.40) for an actual coefficient

Section 5.4, (5.40), (5.37) with Section 6.1, (5.7). This module instantiates
`joined_basic_B_of_principal_identification` with the actual native coefficient `P =
joinedCoefficientMul p` of a `C²` transverse profile `p` supported in `Ioc a b`, and `P' =
joinedCoefficientMul (deriv p)`.

Discharged here: the symmetry inputs `hP`, `hP'`, the translation derivative
`hdP`, the chart realization of `P'` (with native chart coefficients
`Dp = ε W` and smoothing remainder `Esm = M - chart(ε W)`, where `M` is the
phase family of full-line multiplications by `deriv p`), and the chart error
`hchart` (with `r₁ = 0`).

Still assumed: the phasewise smoothing budget `‖M θ - chart(ε W) θ‖ ≤ ε r₂`,
the phase test family inputs (`hA`, `hu`, `hs`, `hAb`), the load realization
and the local cancellation, and the energy bounds `hbase`, `hEta`, `hMass`,
`hJ`, `hDamp`, `hDiv`, `hErr`, the ball bounds and the zero-order budget.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

section Actual

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Y" => OuterTorus × UnitSphere

/-- Section 5.4, (5.40) with Section 6.1, (5.7): the conditional source-to-energy norm bound for
(5.40) of the joined problem for the actual interior coefficient `P = joinedCoefficientMul p`, `P' =
joinedCoefficientMul (deriv p)`. The chart realization of `P'`, its symmetry and the translation
derivative are proved; the radial input that remains is the phasewise smoothing budget `‖M θ -
chart(ε W) θ‖ ≤ ε r₂` for the multiplication `M` by `deriv p`. -/
theorem joined_basic_B_of_joinedCoefficientMul {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A Dφ W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    (hτ : τ ≠ 0) {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b)
    {U V F MV X L Rx Q Jd Ex hx : Hx}
    {ε lam K Bd C Cwave rWave A₀ Ib pb₀ pb Cb Sb B₀ d r r₂ : ℝ} {j m N : ℕ}
    (hQ : Q = joinedShellAverageDeriv a b S τ
      (joinedCoefficientMul a b S p hp.continuous hpc (joinedShellAverage a b S τ U)))
    (hJd : Jd = (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ)
      (joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv) U)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) (hj : j ≤ m)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + Rx + (-(ε * Bd)) • U) (heq : hx = X + (Q + Jd) + Ex)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A₀ ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪Jd, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave (((m : ℝ) + 1 / 2) * r₂) rWave m N ≤
      1 / 16)
    (hwave : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave)
    (hAb : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀) :
    let avg := joinedShellAverage a b S τ
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let T := ε • joinedPairingMultiplier avg S₀ U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    let M := joinedPhaseShellMul S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    (∀ θ, ‖M θ - joinedActualWaveChartFamily I B (fun i => (ε : ℂ) • W i) θ‖ ≤ ε * r₂) →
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
  intro avg B S₀ l u₀ T E₀ ℬ M hsm hsph hcone hDamp hDiv hErr hxball hBall
  let Dp : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2) := fun i => (ε : ℂ) • W i
  have hreal : joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num))
      hpc.deriv = joinedActualWaveCompression (a := a) (b := b)
        (joinedActualWaveChartFamily I B Dp + (M - joinedActualWaveChartFamily I B Dp)) := by
    rw [add_sub_cancel]
    exact joinedCoefficientMul_eq_joinedActualWaveCompression _ _
  have hbudget' : outerZeroOrderBudget ε lam K C Cwave (((m : ℝ) + 1 / 2) * (0 + r₂)) rWave
      m N ≤ 1 / 16 := by
    rwa [zero_add]
  exact joined_basic_B_of_principal_identification (τ := τ) (r₁ := 0) I hS y χ hχ hχb hk A Dφ W
    Dp (M - joinedActualWaveChartFamily I B Dp) u v load Rl Ω hA hu hs hτ _ _
    (inner_joinedCoefficientMul_comm _ _) (inner_joinedCoefficientMul_comm _ _)
    (hasDerivAt_joinedCoefficientMul_translate hp hpc hps) hQ hJd hε hε₁ hlam hK hC hCwave hrw
    hIb hCb hSb hB₀ hd hr le_rfl hr₂ hj hF hM hX heq hbase hEta hMass hJ hbudget' hwave hAb
    (fun θ i _ => by rw [smul_apply, sub_self, norm_zero, mul_zero]) hsm
    hreal hsph hcone hDamp hDiv hErr hxball hBall

end Actual

end NLW

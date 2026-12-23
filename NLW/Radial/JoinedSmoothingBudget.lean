module

public import NLW.Radial.JoinedBasicBActual

import all NLW.Angular.ChartOperators
import all NLW.Radial.JoinedShellWaveGain
import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Radial.JoinedPrincipalRealization

/-! # The smoothing budget of the principal coefficient

Proposition 5.7, (5.40), with (5.7). The paired energy inequality
`joined_basic_B_of_joinedCoefficientMul` assumes the phasewise smoothing budget `‖M θ - chart(ε W)
θ‖ ≤ ε r₂`, where `M θ` is multiplication by `deriv p` on the full-line physical shell and `chart(ε
W) θ = ∑ᵢ Bᵢ† (ε Wᵢ θ) Bᵢ` with `Bᵢ = Tᵢ ∘ χᵢ` a cutoff followed by the joint shell chart `Tᵢ`.

The multiplication by `deriv p` commutes with every cutoff, the chart `Tᵢ` is
a contraction that is isometric on fields supported in its hemisphere, and the
squared cutoffs sum to one where `deriv p` lives. Hence `M θ` is reconstructed
exactly as the chart sum of its own chart transfers `Tᵢ M θ Tᵢ†`: there is no
commutator error. The budget therefore reduces to the purely local chart
comparison `‖Tᵢ M θ Tᵢ† - ε Wᵢ θ‖ ≤ ε r₂`, spent once by square summation.
-/

public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace NLW

section Abstract

variable {ι 𝕜 H : Type*} {G : ι → Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H] [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace 𝕜 (G i)] [∀ i, CompleteSpace (G i)]

/-- A contraction which preserves the norm of `u` is inverted on `u` by its adjoint. -/
theorem adjoint_apply_apply_eq_of_norm_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (T : E →L[𝕜] F) (hT : ‖T‖ ≤ 1) {u : E} (hu : ‖T u‖ = ‖u‖) :
    (T†) (T u) = u := by
  have h₁ : ‖(T†) (T u)‖ ≤ ‖u‖ := by
    calc ‖(T†) (T u)‖ ≤ ‖T†‖ * ‖T u‖ := (T†).le_opNorm _
      _ ≤ 1 * ‖u‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, hu]
        exact mul_le_mul_of_nonneg_right hT (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have h₂ : RCLike.re ⟪(T†) (T u), u⟫_𝕜 = ‖u‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq, hu]
  have h₃ : ‖(T†) (T u) - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), h₂]
    nlinarith [norm_nonneg ((T†) (T u)), norm_nonneg u]
  have h₄ : ‖(T†) (T u) - u‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h₃ (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h₄)

/-- The chart sum is additive in the middle operators. -/
theorem chartOperatorSum_sub (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (N W : ∀ i, G i →L[𝕜] G i) :
    chartOperatorSum s B N - chartOperatorSum s B W =
      chartOperatorSum s B (fun i => N i - W i) := by
  unfold chartOperatorSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

/-- Exact reconstruction: if the self-adjoint cutoffs `K i` commute with `M`,
their squares sum to the identity on the range of `M`, and each chart `T i` is
inverted by its adjoint on the range of `K i`, then `M` is the chart sum of its
chart transfers `T i M (T i)†`. -/
theorem chartOperatorSum_conj_eq_of_cover (s : Finset ι) (T : ∀ i, H →L[𝕜] G i)
    (K : ι → H →L[𝕜] H) (M : H →L[𝕜] H) (hK : ∀ i ∈ s, IsSelfAdjoint (K i))
    (hfix : ∀ i ∈ s, ∀ u, ((T i)†) (T i (K i u)) = K i u)
    (hcomm : ∀ i ∈ s, M ∘L K i = K i ∘L M) (hcover : (∑ i ∈ s, K i ∘L K i) ∘L M = M) :
    chartOperatorSum s (fun i => T i ∘L K i) (fun i => T i ∘L M ∘L (T i)†) = M := by
  refine ContinuousLinearMap.ext fun u => ?_
  conv_rhs => rw [← hcover]
  simp only [chartOperatorSum, sum_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : M (K i u) = K i (M u) := by
    simpa using DFunLike.congr_fun (hcomm i hi) u
  rw [ContinuousLinearMap.adjoint_comp, (hK i hi).adjoint_eq, ContinuousLinearMap.comp_apply,
    hfix i hi, hc, hfix i hi]

/-- Under the hypotheses of `chartOperatorSum_conj_eq_of_cover`, the distance
from `M` to a chart sum is controlled by the local chart errors. -/
theorem norm_sub_chartOperatorSum_le_of_cover (s : Finset ι) (T : ∀ i, H →L[𝕜] G i)
    (K : ι → H →L[𝕜] H) (M : H →L[𝕜] H) (W : ∀ i, G i →L[𝕜] G i)
    (hK : ∀ i ∈ s, IsSelfAdjoint (K i))
    (hfix : ∀ i ∈ s, ∀ u, ((T i)†) (T i (K i u)) = K i u)
    (hcomm : ∀ i ∈ s, M ∘L K i = K i ∘L M) (hcover : (∑ i ∈ s, K i ∘L K i) ∘L M = M)
    {C : ℝ} (hC : 0 ≤ C) (hloc : ∀ i ∈ s, ‖T i ∘L M ∘L (T i)† - W i‖ ≤ C)
    (hB : ∀ u, ∑ i ∈ s, ‖T i (K i u)‖ ^ 2 ≤ ‖u‖ ^ 2) :
    ‖M - chartOperatorSum s (fun i => T i ∘L K i) W‖ ≤ C := by
  conv_lhs => rw [← chartOperatorSum_conj_eq_of_cover s T K M hK hfix hcomm hcover]
  rw [chartOperatorSum_sub]
  exact norm_chartOperatorSum_le s _ _ hC hloc fun u => hB u

end Abstract

section Concrete

variable {S : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "μz" => Measure.prod (physicalSphereArea S) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- Multiplication by a phase coefficient commutes with a chart cutoff. -/
theorem joinedPhaseShellMul_comp_l2ChartCutoff {q : ℝ → C(Y, ℝ)} (hq : Continuous q)
    (hqc : HasCompactSupport q) (θ : OuterTorus) (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ)
    (hχb : ∀ z, |χ z| ≤ 1) :
    joinedPhaseShellMul S q hq hqc θ ∘L l2ChartCutoff (F := ℂ) (μ := μz) χ hχ hχb =
      l2ChartCutoff (F := ℂ) (μ := μz) χ hχ hχb ∘L joinedPhaseShellMul S q hq hqc θ := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply Lp.ext
  filter_upwards [joinedPhaseShellMul_ae S hq hqc θ (l2ChartCutoff χ hχ hχb w),
    l2ChartCutoff_coeFn χ hχ hχb w,
    l2ChartCutoff_coeFn χ hχ hχb (joinedPhaseShellMul S q hq hqc θ w),
    joinedPhaseShellMul_ae S hq hqc θ w] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_eq_mul, smul_eq_mul]
  ring

/-- Where the squared cutoffs sum to one on the support of the coefficient,
the squared cutoffs reproduce the multiplication. -/
theorem sum_l2ChartCutoff_sq_comp_joinedPhaseShellMul {ι : Type*} (I : Finset ι)
    (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q) (θ : OuterTorus)
    (hcov : ∀ᵐ z ∂μz, joinedPhaseProfile q θ z ≠ 0 → ∑ i ∈ I, χ i z ^ 2 = 1) :
    (∑ i ∈ I, l2ChartCutoff (F := ℂ) (μ := μz) (χ i) (hχ i) (hχb i) ∘L
      l2ChartCutoff (F := ℂ) (μ := μz) (χ i) (hχ i) (hχb i)) ∘L
        joinedPhaseShellMul S q hq hqc θ = joinedPhaseShellMul S q hq hqc θ := by
  classical
  let K := fun i => l2ChartCutoff (F := ℂ) (μ := μz) (χ i) (hχ i) (hχb i)
  have hsq : ∀ (s : Finset ι) (x : Shell), (∑ i ∈ s, K i ∘L K i) x =ᵐ[μz]
      fun z => ((∑ i ∈ s, χ i z ^ 2 : ℝ) : ℂ) * x z := by
    intro s x
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty, Complex.ofReal_zero, zero_mul]
      exact Lp.coeFn_zero ℂ 2 _
    · intro i s hi ih
      rw [Finset.sum_insert hi, show (K i ∘L K i + ∑ j ∈ s, K j ∘L K j) x =
        (K i ∘L K i) x + (∑ j ∈ s, K j ∘L K j) x from rfl]
      filter_upwards [Lp.coeFn_add ((K i ∘L K i) x) ((∑ i ∈ s, K i ∘L K i) x), ih,
        l2ChartCutoff_coeFn (χ i) (hχ i) (hχb i) (K i x),
        l2ChartCutoff_coeFn (χ i) (hχ i) (hχb i) x] with z h₁ h₂ h₃ h₄
      rw [h₁, Pi.add_apply, h₂, ContinuousLinearMap.comp_apply, h₃, h₄, Finset.sum_insert hi]
      push_cast
      simp only [smul_eq_mul]
      ring
  refine ContinuousLinearMap.ext fun w => Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [hsq I (joinedPhaseShellMul S q hq hqc θ w), joinedPhaseShellMul_ae S hq hqc θ w,
    hcov] with z h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases h0 : joinedPhaseProfile q θ z = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [h₃ h0, Complex.ofReal_one, one_mul]

/-- The joint shell chart is a contraction. -/
theorem norm_l2ShellWaveChart_le_one (hS : 0 < S) (y : UnitSphere) :
    ‖l2ShellWaveChart hS y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, norm_l2ShellWaveChart, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure v Measure.restrict_le_self)

/-- The joint shell chart is isometric on fields cut off inside its hemisphere. -/
theorem norm_l2ShellWaveChart_l2ChartCutoff (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (hzero : ∀ z, z.1 ∉ frameChartUnitHemisphere y → χ z = 0) (u : Shell) :
    ‖l2ShellWaveChart hS y (l2ChartCutoff χ hχ hχb u)‖ = ‖l2ChartCutoff χ hχ hχb u‖ := by
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_shellWaveCoordinates
      (l2PhysicalFrameChartProd volume hS y _)‖ = _
  rw [LinearIsometry.norm_map]
  refine norm_l2PhysicalFrameChartProd_eq_of_ae_zero_off (ρ := volume) hS y _ ?_
  filter_upwards [l2ChartCutoff_coeFn χ hχ hχb u] with z hz hout
  rw [hz, hzero z hout, Complex.ofReal_zero, zero_smul]

/-- Proposition 5.7, (5.40), with (5.7): the smoothing budget `‖M θ - chart(ε W) θ‖ ≤ ε r₂` of the
phase multiplication `M θ` by `q`. The chart cutoffs vanish off their hemispheres, their squares sum
to one where `q` is nonzero, and the only remaining cost is the local comparison of the chart
transfer `Tᵢ M θ Tᵢ†` with `ε Wᵢ θ`. -/
theorem norm_joinedPhaseShellMul_sub_chartFamily_le {ι : Type*} (I : Finset ι) (hS : 0 < S)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i z, |χ i z| ≤ 1) (hk : ∀ᵐ z ∂μz, ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (hzero : ∀ i z, z.1 ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q)
    (W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) {ε r₂ : ℝ} (hεr : 0 ≤ ε * r₂)
    (θ : OuterTorus) (hcov : ∀ᵐ z ∂μz, joinedPhaseProfile q θ z ≠ 0 → ∑ i ∈ I, χ i z ^ 2 = 1)
    (hloc : ∀ i ∈ I, ‖l2ShellWaveChart hS (y i) ∘L joinedPhaseShellMul S q hq hqc θ ∘L
      (l2ShellWaveChart hS (y i))† - (ε : ℂ) • W i θ‖ ≤ ε * r₂) :
    ‖joinedPhaseShellMul S q hq hqc θ - joinedActualWaveChartFamily I
      (fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i))
      (fun i => (ε : ℂ) • W i) θ‖ ≤ ε * r₂ := by
  change ‖_ - chartOperatorSum I
    (fun i => l2ShellWaveChart hS (y i) ∘L l2ChartCutoff (χ i) (hχ i) (hχb i))
    (fun i => (ε : ℂ) • W i θ)‖ ≤ _
  refine norm_sub_chartOperatorSum_le_of_cover I (fun i => l2ShellWaveChart hS (y i))
    (fun i => l2ChartCutoff (χ i) (hχ i) (hχb i)) _ _
    (fun i _ => isSelfAdjoint_l2ChartCutoff _ _ _)
    (fun i _ u => adjoint_apply_apply_eq_of_norm_eq _ (norm_l2ShellWaveChart_le_one hS (y i))
      (norm_l2ShellWaveChart_l2ChartCutoff hS (y i) _ _ _ (hzero i) u))
    (fun i _ => joinedPhaseShellMul_comp_l2ChartCutoff hq hqc θ _ _ _)
    (sum_l2ChartCutoff_sq_comp_joinedPhaseShellMul I χ hχ hχb hq hqc θ hcov) hεr hloc
    fun u => ?_
  have h := sum_norm_sq_l2ShellWaveChart_le I hS y χ hχ hχb hk u
  rw [one_mul] at h
  exact h

end Concrete

section Actual

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Y" => OuterTorus × UnitSphere

/-- Proposition 5.7, (5.40), with (5.7): the paired energy inequality for the actual coefficient `P
= joinedCoefficientMul p`, with the phasewise smoothing budget discharged. The cover hypotheses are
that each cutoff vanishes off its chart hemisphere and the squared cutoffs sum to one over `Ioc a
b`; the radial input that remains is the local chart comparison `‖Tᵢ M θ Tᵢ† - ε Wᵢ θ‖ ≤ ε r₂` of
the chart transfer of the multiplication `M` by `deriv p` with the wave test multiplier. -/
theorem joined_basic_B_of_joinedCoefficientMul_of_localChart {ι : Type*} (I : Finset ι)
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
    (∀ θ, ∀ i ∈ I, ‖l2ShellWaveChart hS (y i) ∘L M θ ∘L (l2ShellWaveChart hS (y i))† -
      (ε : ℂ) • W i θ‖ ≤ ε * r₂) →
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
  intro avg B S₀ l u₀ T E₀ ℬ M hloc
  have hsm : ∀ θ, ‖M θ - joinedActualWaveChartFamily I B (fun i => (ε : ℂ) • W i) θ‖ ≤
      ε * r₂ := fun θ =>
    norm_joinedPhaseShellMul_sub_chartFamily_le I hS y χ hχ hχb hk hzero _ _ W
      (mul_nonneg hε.le hr₂) θ (by
        filter_upwards [hcov] with z hz hne
        refine hz (hps (tsupport_deriv_subset (subset_tsupport _ fun h => hne ?_)))
        rw [joinedPhaseProfile, h]
        simp) (hloc θ)
  exact joined_basic_B_of_joinedCoefficientMul I hS y χ hχ hχb hk A Dφ W u v load Rl Ω hA hu hs
    hτ hp hpc hps hQ hJd hε hε₁ hlam hK hC hCwave hrw hIb hCb hSb hB₀ hd hr hr₂ hj hF hM hX heq
    hbase hEta hMass hJ hbudget hwave hAb hsm

end Actual

end NLW

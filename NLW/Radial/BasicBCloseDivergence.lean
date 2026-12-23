module

public import NLW.Radial.JoinedPrincipalRealization
public import NLW.Radial.JoinedActualBaseBounds
public import NLW.Radial.JoinedBasicBInputs
public import NLW.Acoustic.ShiftedPairedSolver

import all NLW.Radial.JoinedShellAverages
import all NLW.Radial.JoinedActualWaveBudget

/-! # Leibniz' rule and the additional radial test for the actual coefficient

Section 5.4, (5.40), (5.36). For the native interior coefficient `P = joinedCoefficientMul p` and
`P' = joinedCoefficientMul (deriv p)`, the differentiated average obeys Leibniz' rule `Π'_τ P Π_τ =
Π_τ P' Π_τ + Π_τ P Π'_τ`: the averaged zero extension is a full-line field with a strong radial
derivative, and multiplication by `p` is differentiable under conjugation by translations. The
compressed chart operator `S₀` is symmetric when its chart operators are.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

section Leibniz

variable {a b S τ : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40), (5.36): Leibniz' rule `Π'_τ P Π_τ = Π_τ P' Π_τ + Π_τ P Π'_τ` for the actual
interior coefficient, the input `hleib` of the additional radial test. -/
theorem joinedShellAverageDeriv_comp_joinedCoefficientMul (hτ : τ ≠ 0)
    {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b) :
    let P := joinedCoefficientMul a b S p hp.continuous hpc
    let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    let avg := joinedShellAverage a b S τ
    let avgD := joinedShellAverageDeriv a b S τ
    avgD.comp (P.comp avg) = avg.comp (P'.comp avg) + avg.comp (P.comp avgD) := by
  intro P P' avg avgD
  ext1 U
  let E := (shellZeroExtend (V := Vx) (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
  let R := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
  let K := shellLineKernel (V := Vx) joinedShellKernel integrable_joinedShellKernel τ
  let D := shellLineKernel (V := Vx) (fun v => -τ⁻¹ * deriv joinedShellKernel v)
    (integrable_deriv_joinedShellKernel.const_mul _) τ
  let g := K (E U)
  have hg : HasDerivAt (fun t : ℝ => shellLineTranslate t g) (D (E U)) 0 :=
    hasDerivAt_shellLineAverage τ hτ (E U)
  have havg : avg U = R g := rfl
  have havgD : avgD U = R (D (E U)) := rfl
  have hA := hasDerivAt_joinedCoefficientMul_translate (S := S) hp hpc hps
  have hprod := hA.clm_apply hg
  have hfun : (fun t : ℝ => ((shellLineTranslate t).toContinuousLinearMap.comp
      ((E.comp (P.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
      (shellLineTranslate t g)) = fun t => shellLineTranslate t (E (P (avg U))) := by
    funext t
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [← shellLineTranslate_add_apply, neg_add_cancel, shellLineTranslate_zero, havg]
    rfl
  have key : HasDerivAt (fun t : ℝ => shellLineTranslate t (E (P (avg U))))
      (E (P' (avg U) + P (avgD U))) 0 := by
    rw [← hfun]
    convert hprod using 1
    simp only [ContinuousLinearMap.comp_apply, havg, havgD, neg_zero,
      LinearIsometry.coe_toContinuousLinearMap, shellLineTranslate_zero]
    exact map_add E _ _
  have h := joinedShellAverageDeriv_apply_of_hasDerivAt (S := S) hτ (P (avg U))
    (P' (avg U) + P (avgD U)) key
  change avgD (P (avg U)) = avg (P' (avg U)) + avg (P (avgD U))
  rw [h, map_add]

end Leibniz

section Symmetric

variable {a b S : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- Section 5.4, (5.40): the chart sum of self-adjoint chart operators is self-adjoint at every
phase. -/
theorem inner_joinedActualWaveChartFamily_comm {ι : Type*} (I : Finset ι)
    (B : ι → Shell →L[ℂ] PlaneL2) (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (hA : ∀ i ∈ I, ∀ θ s t, ⟪A i θ s, t⟫_ℂ = ⟪s, A i θ t⟫_ℂ) (θ : OuterTorus) (x w : Shell) :
    ⟪joinedActualWaveChartFamily I B A θ x, w⟫_ℂ =
      ⟪x, joinedActualWaveChartFamily I B A θ w⟫_ℂ := by
  change ⟪chartOperatorSum I B (fun i => A i θ) x, w⟫_ℂ =
    ⟪x, chartOperatorSum I B (fun i => A i θ) w⟫_ℂ
  rw [inner_chartOperatorSum, ← inner_conj_symm, inner_chartOperatorSum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hA i hi, inner_conj_symm]

/-- Section 5.4, (5.40): the compression of a phasewise self-adjoint family is symmetric (the input
`hS₀` of the additional radial test). -/
theorem inner_joinedActualWaveCompression_comm (F : C(OuterTorus, Shell →L[ℂ] Shell))
    (hF : ∀ θ x w, ⟪F θ x, w⟫_ℂ = ⟪x, F θ w⟫_ℂ) (u v : Hx) :
    ⟪joinedActualWaveCompression (a := a) (b := b) F u, v⟫_ℝ =
      ⟪u, joinedActualWaveCompression (a := a) (b := b) F v⟫_ℝ := by
  rw [real_inner_comm (joinedActualWaveCompression (a := a) (b := b) F v) u,
    inner_joinedActualWaveCompression, inner_joinedActualWaveCompression]
  set P := joinedNativePhaseSliceLine a b S
  have h : ⟪joinedActualWavePhaseLift F (P u), P v⟫_ℂ =
      ⟪P u, joinedActualWavePhaseLift F (P v)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [joinedActualWavePhaseLift_ae F (P u), joinedActualWavePhaseLift_ae F (P v)]
      with θ h₁ h₂
    rw [h₁, h₂]
    exact hF θ _ _
  rw [h]
  exact inner_re_symm (𝕜 := ℂ) _ _

end Symmetric

section Additional

variable {a b S τ : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => PlaneL2 →L[ℂ] PlaneL2

/-- Section 5.4, (5.40), (5.36), the additional radial test for the actual coefficient `P =
joinedCoefficientMul p` and the actual chart compression `S₀`. Leibniz' rule, the symmetry of `P`,
`P'`, `S₀`, and the norms `‖P'‖ ≤ dε`, `‖S₀‖ ≤ C_A` are proved; the field enters only through the
boundary Green identity of the radial operator (with boundary term `Pb'`) and the commutator of the
radial operator with the compressed correction. -/
theorem abs_inner_joinedShell_additional_actual_le {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χs : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χs i)) (hχb : ∀ i z, |χs i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χs i z) ^ 2 ≤ 1)
    (A : ι → C(OuterTorus, Op)) (hs : ∀ i ∈ I, ∀ θ s t, ⟪A i θ s, t⟫_ℂ = ⟪s, A i θ t⟫_ℂ)
    {CA C d b₀ k ε : ℝ} {j : ℕ} (he : 0 ≤ ε) (hτ : τ ≠ 0) (hCA : 0 ≤ CA) (hd : 0 ≤ d)
    (hb₀ : 0 ≤ b₀) (hC : (k + (b₀ + (1 + 2 * (j : ℝ)) * d) * CA) / 2 ≤ C)
    (hABound : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ CA)
    {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b) (hp' : ∀ r ∈ Ioc a b, ∀ z, |deriv p r z| ≤ d * ε)
    (U R RZ Pb' : Hx) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χs i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let avg := joinedShellAverage a b S τ
    let avgD := joinedShellAverageDeriv a b S τ
    let P := joinedCoefficientMul a b S p hp.continuous hpc
    let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    let Z := joinedPairingMultiplier avg S₀
    let D := joinedSmoothedDivergence (j : ℝ) avg avgD P P'
    ⟪R, Z U⟫_ℝ = -⟪U, RZ⟫_ℝ + ⟪Pb', Z U⟫_ℝ →
    ‖Pb'‖ ≤ ε * b₀ * ‖U‖ →
    ‖Z (R + D U) - (RZ + D (Z U))‖ ≤ ε * k * ‖U‖ →
    |⟪R + (avgD (P (avg U)) + (j : ℝ) • joinedSmoothedDefect avg P' U), ε • Z U⟫_ℝ| ≤
      C * ε ^ 2 * ‖U‖ ^ 2 := by
  intro B S₀ avg avgD P P' Z D hR hPb hc
  have hP'n : ‖P'‖ ≤ ε * d := by
    rw [mul_comm]
    exact norm_joinedCoefficientMul_le (hp.continuous_deriv (by norm_num)) hpc.deriv
      (tsupport_deriv_subset.trans hps) (mul_nonneg hd he) hp'
  have hS₀ : ‖S₀‖ ≤ CA :=
    norm_joinedActualWaveCompression_le_of_ae (a := a) (b := b) (S := S)
      (joinedActualWaveChartFamily I B A) hCA (by
        filter_upwards [hABound] with θ hθ
        exact norm_joinedActualWaveChartFamily_le I hS y χs hχ hχb hk A hCA θ hθ)
  have hC' : (k + (b₀ + (1 + 2 * (j : ℝ)) * d) * ‖S₀‖) / 2 ≤ C := by
    refine le_trans ?_ hC
    gcongr
  exact abs_inner_joinedShell_additional_radial_le P P' S₀ U R RZ he
    (inner_joinedCoefficientMul_comm hp.continuous hpc)
    (inner_joinedCoefficientMul_comm (hp.continuous_deriv (by norm_num)) hpc.deriv)
    (inner_joinedActualWaveCompression_comm _ (inner_joinedActualWaveChartFamily_comm I B A hs))
    (joinedShellAverageDeriv_comp_joinedCoefficientMul hτ hp hpc hps) hP'n hC' Pb' hR hPb hc

end Additional

end NLW

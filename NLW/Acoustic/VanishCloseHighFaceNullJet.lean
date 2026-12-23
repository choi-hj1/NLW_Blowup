module

public import NLW.Acoustic.VanishCloseHighFaceNullInverse

import all NLW.Acoustic.GraphSignedNullArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of a graph in the physical chart

Section 7.2: where the cutoffs are one, the metric and the drift of the graph give the square
completion of the Minkowski form in the physical chart. The statement is
`graph_high_jet_hamiltonians_eq_light_chart` for a phase with two derivatives.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => StrongDual ℝ ST
local notation "Ray" => TorusRayPhase Space

/-- Section 7.2: the momentum and the root of the graph coefficients are those of the Minkowski form
in the physical chart, for a phase with two derivatives. -/
theorem graph_high_jet_hamiltonians_eq_light_chart_two
    (Φ : OpenPartialHomeomorph ST ST) {ψ phase : ST → ℝ} {s₀ R margin : ℝ}
    {χ : Space → ℝ} {z : ST} (hz : z ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ z)
    (hInv : ContDiffOn ℝ 2 phase (physicalGraphTail s₀ R))
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates phase)
    (htarget : Φ.target = physicalGraphTail s₀ R)
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0)
    (hm : 0 < margin)
    (hmargin : margin ≤ graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0)
    (hχ : χ z.2 = 1) (u : Space) :
    let d := fderiv ℝ ψ z
    ⟪graphHighJetDrift margin χ d z.2, u⟫_ℝ = lightChartM Φ (z.1, z.2, u) ∧
      Real.sqrt ⟪graphHighJetMetric margin χ d z.2 u, u⟫_ℝ =
        lightChartK Φ (z.1, z.2, u) := by
  intro d
  let P := graphHighJetPrincipal d z.2
  let T := Real.exp (-(z.1 + ψ z))
  let w := phaseGraphSlope 1 ψ z
  let scale := (T * w)⁻¹ ^ 2
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : ST →L[ℝ] D :=
    ((compL ℝ ST ST ℝ).flip (Ring.inverse (fderiv ℝ Φ z))).comp lightChartCovector
  let g := fun i : Fin 4 ↦ L (graphCoordinateDirection i)
  have htargetz : Φ z ∈ physicalGraphTail s₀ R := htarget ▸ Φ.map_source hz
  have hi : DifferentiableAt ℝ Φ.symm (Φ z) := by
    rw [hinv]
    have hc := hInv.prodMk ((contDiffOn_physicalToSimilarity (E := Space) s₀ R).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)).snd
    exact (hc.contDiffAt ((isOpen_physicalGraphTail s₀ R).mem_nhds htargetz)).differentiableAt (by simp)
  have hright (p : ST) (hp : p ∈ physicalGraphTail s₀ R) :
      physicalGraphMap ψ (physicalGraphCoordinates phase p) = p := by
    rw [← hinv, ← hforward]
    exact Φ.right_inv (htarget.symm ▸ hp)
  have hi_z : physicalGraphCoordinates phase (Φ z) = z := by
    rw [← hinv, Φ.left_inv hz]
  have hL (v : ST) : Ring.inverse (fderiv ℝ Φ z) v = graphPhysicalVector ψ v z := by
    rw [(graph_signed_inverse_derivative Φ hz hΦ hi).2, hinv,
      fderiv_physicalGraphCoordinates_apply_two htargetz hInv hright (hi_z.symm ▸ hψ)
        (hi_z.symm ▸ hw), hi_z]
  have hg (i : Fin 4) (v : ST) :
      g i v = graphCoordinateComponent i (graphPhysicalVector ψ v z) := by
    change lightChartCovector (graphCoordinateDirection i) (Ring.inverse (fderiv ℝ Φ z) v) = _
    rw [hL, light_chart_covector_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_zero, one_mul,
        inner_zero_left, add_zero, coe_fst']
    · simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_succ, zero_mul,
        zero_add, EuclideanSpace.basisFun_inner, ContinuousLinearMap.comp_apply, coe_snd']
      rfl
  have hP (i j : Fin 4) : lightMinkowskiForm (g i) (g j) = scale * P i j := by
    rw [light_minkowski_form_eq_basis]
    simp only [hg]
    exact graph_high_jet_principal_eq hw i j
  have hη : lightChartSpatialCovector Φ z u = ∑ i : Fin 3, u i • g i.succ := by
    change L (0, u) = _
    have hsum : ∑ i : Fin 3, u i • e i = u := by
      simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr u
    have hvec : ∑ i : Fin 3, u i • ((0, e i) : ST) = (0, u) := by
      simp only [Prod.smul_mk, smul_zero]
      exact Prod.ext (by simp only [Prod.fst_sum, Finset.sum_const_zero])
        (by simpa only [Prod.snd_sum] using hsum)
    rw [← hvec, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (u i) (0, e i)
  have hn : lightChartNormal Φ z = g 0 := rfl
  have hC : lightChartC Φ z = scale * P 0 0 := hP 0 0
  have hscale : scale ≠ 0 := pow_ne_zero _ (inv_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hw))
  have hinvP : graphHighPrincipalInv margin (P 0 0) = (P 0 0)⁻¹ :=
    graph_high_principal_inv_eq hm hmargin
  let b := fun i : Fin 3 ↦ P i.succ 0 / P 0 0
  have hmix : lightChartM Φ (z.1, z.2, u) = ∑ i : Fin 3, u i * b i := by
    change lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartNormal Φ z) /
      lightChartC Φ z = _
    rw [hη, hn, hC]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hP]
    simp_rw [mul_left_comm _ scale]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hscale, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  have hsp : lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartSpatialCovector Φ z u) /
      lightChartC Φ z = ∑ i : Fin 3, ∑ j : Fin 3, u i * (u j * (P i.succ j.succ / P 0 0)) := by
    rw [hη, hC]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hP]
    have hcomm (i j : Fin 4) : P i j = P j i := by
      simp only [P, graphHighJetPrincipal, mul_comm]
    simp_rw [mul_left_comm _ scale, ← Finset.mul_sum]
    simp_rw [show ∀ x y : ℝ, x * (scale * y) = scale * (x * y) by intros; ring,
      ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ hscale, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div]
    exact congrArg (u i * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc, hcomm j.succ i.succ])
  constructor
  · rw [hmix, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, RCLike.inner_apply]
    change χ z.2 * (P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) * u i = _
    rw [hχ, one_mul, hinvP]
    exact mul_comm _ _
  · unfold lightChartK
    congr 1
    rw [lightChartKSq]
    change _ = lightChartM Φ (z.1, z.2, u) ^ 2 -
      lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartSpatialCovector Φ z u) /
        lightChartC Φ z
    rw [hmix, hsp, real_inner_comm, graphHighJetMetric, Matrix.inner_toEuclideanCLM]
    change (∑ i : Fin 3, u i * ∑ j : Fin 3,
      ((if i = j then 1 else 0) + χ z.2 *
        ((P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) *
          (P j.succ 0 * graphHighPrincipalInv margin (P 0 0)) -
            P i.succ j.succ * graphHighPrincipalInv margin (P 0 0) -
              (if i = j then 1 else 0))) * u j) = _
    simp only [hχ, one_mul, hinvP, add_sub_cancel, ← div_eq_mul_inv]
    change (∑ i : Fin 3, u i * ∑ j : Fin 3,
      (b i * b j - P i.succ j.succ / P 0 0) * u j) = _
    simp only [Fin.sum_univ_three]
    ring

end NLW

module

public import NLW.Acoustic.VanishCloseRayGeomNullChart

import all NLW.Acoustic.GraphSignedNullArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The wave symbol in a physical chart of finite regularity

Section 7.2: up to a nonzero factor the symbol of the physical wave operator in the graph
coordinates is `(ζ_τ + 𝐛 · ζ)² - k²`. The library proves this for infinitely differentiable graphs.
Here the chart is only twice differentiable.

* `nullChart_fderiv_symm`: the differential of the inverse chart.
* `nullChart_normal`: regularity and positivity of the physical covector of the phase.
* `nullChart_hamiltonians`: the limiting Hamiltonians `𝔪` and `k` are the square completion of the
  Minkowski form.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => StrongDual ℝ ST

/-- The differential of the inverse chart is the explicit graph velocity. -/
theorem nullChart_fderiv_symm (Φ : OpenPartialHomeomorph ST ST) {ψ : ST → ℝ} {z : ST}
    (hz : z ∈ Φ.source) (hi : DifferentiableAt ℝ Φ.symm (Φ z))
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates (physicalGraphPhase ψ))
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) :
    fderiv ℝ Φ.symm (Φ z) v = graphPhysicalVector ψ v z := by
  let p := Φ z
  let phase := physicalGraphPhase ψ
  have hp : p.1 < 0 := by
    change (Φ z).1 < 0
    rw [hforward]
    exact neg_neg_of_pos (Real.exp_pos _)
  have hleft : (phase p, (physicalToSimilarity p).2) = z := by
    have he := Φ.left_inv hz
    rwa [hinv] at he
  have hy₂ : (physicalToSimilarity p).2 = z.2 := by
    have h := congrArg (fun q : ST ↦ q.2) hleft
    exact h
  have ha : DifferentiableAt ℝ phase p := by
    have h := hi.fst
    rwa [hinv] at h
  have hgraph : ∀ᶠ q in 𝓝 p, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1 := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hz)] with q hq
    have he := Φ.right_inv hq
    rw [hforward, hinv] at he
    have he' := congrArg physicalToSimilarity he
    change physicalToSimilarity (similarityToPhysical _) = _ at he'
    rw [physicalToSimilarity_similarityToPhysical] at he'
    exact congrArg Prod.fst he'
  have hT : Real.exp (-(z.1 + ψ z)) = -p.1 := by
    change _ = -(Φ z).1
    rw [hforward]
    exact (neg_neg _).symm
  have h₂ : HasFDerivAt (fun q : ST ↦ (Φ.symm q).2)
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (fderiv ℝ Φ.symm p)) p := hi.hasFDerivAt.snd
  refine Prod.ext ?_ ?_
  · have h₁ : HasFDerivAt phase
        ((ContinuousLinearMap.fst ℝ ℝ Space).comp (fderiv ℝ Φ.symm p)) p := by
      have h := hi.hasFDerivAt.fst
      have he : (fun q : ST ↦ (Φ.symm q).1) = phase := by rw [hinv]; rfl
      rwa [he] at h
    have h := fderiv_physical_graph_phase_apply hp ha (hleft.symm ▸ hψ) (hleft.symm ▸ hw) hgraph v
    rw [h₁.fderiv, hleft, ← hT] at h
    refine h.trans ?_
    rw [graphPhysicalVector, hy₂]
  · have h₃ := (differentiableAt_physicalToSimilarity hp).hasFDerivAt.snd
    have he : (fun q : ST ↦ (Φ.symm q).2) = fun q ↦ (physicalToSimilarity q).2 := by
      rw [hinv]
      rfl
    rw [he] at h₂
    have h := congrArg (fun A : ST →L[ℝ] Space ↦ A v) (h₂.unique h₃)
    refine h.trans ?_
    change (fderiv ℝ physicalToSimilarity p v).2 = _
    rw [fderiv_physicalToSimilarity_apply hp, graphPhysicalVector, hT]
    exact congrArg (fun y : Space ↦ (-p.1)⁻¹ • (v.2 + v.1 • y)) hy₂

/-- The physical covector of the phase and the coefficient of the square completion in a twice
differentiable chart with timelike phase. -/
theorem nullChart_normal
    (Φ : OpenPartialHomeomorph ST ST) (hΦ : ContDiffOn ℝ 2 Φ Φ.source)
    (hInv : ContDiffOn ℝ 2 Φ.symm Φ.target) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖)) :
    let A := fderiv ℝ Φ.symm
    let N := fun z ↦ lightCovectorComponents (lightChartNormal Φ z)
    ContDiffOn ℝ 1 A Φ.target ∧
      (∀ z ∈ Φ.target, HasFDerivAt Φ.symm (A z) z) ∧
      (∀ z ∈ Φ.source, IsUnit (fderiv ℝ Φ z)) ∧
      ContDiffOn ℝ 1 N Φ.source ∧
      (∀ z ∈ Φ.source, 0 < lightChartC Φ z) ∧
      (∀ z ∈ Φ.source, DifferentiableAt ℝ (lightChartC Φ) z) := by
  dsimp only
  let A := fderiv ℝ Φ.symm
  have hΦat (z : ST) (hz : z ∈ Φ.source) : ContDiffAt ℝ 2 Φ z :=
    hΦ.contDiffAt (Φ.open_source.mem_nhds hz)
  have hInvAt (z : ST) (hz : z ∈ Φ.target) : ContDiffAt ℝ 2 Φ.symm z :=
    hInv.contDiffAt (Φ.open_target.mem_nhds hz)
  have hA : ContDiffOn ℝ 1 A Φ.target := fun z hz ↦
    ((hInvAt z hz).fderiv_right (m := 1) one_add_one_eq_two.le).contDiffWithinAt
  have hAd (z : ST) (hz : z ∈ Φ.target) : HasFDerivAt Φ.symm (A z) z :=
    ((hInvAt z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hunit (z : ST) (hz : z ∈ Φ.source) :=
    graph_signed_inverse_derivative Φ hz ((hΦat z hz).differentiableAt (by norm_num))
      (hAd _ (Φ.map_source hz)).differentiableAt
  let N := fun z : ST ↦ lightCovectorComponents (lightChartNormal Φ z)
  have hN : ContDiffOn ℝ 1 N Φ.source := by
    have heq (z : ST) (hz : z ∈ Φ.source) :
        lightChartNormal Φ z = (ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)) := by
      rw [lightChartNormal, lightPhysicalCovector, (hunit z hz).2]
      apply ContinuousLinearMap.ext
      intro w
      change lightChartCovector (1, 0) (A (Φ z) w) = (A (Φ z) w).1
      rw [light_chart_covector_apply, one_mul, inner_zero_left, add_zero]
    have hN' : ContDiffOn ℝ 1 (fun z ↦ lightCovectorComponents
        ((ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)))) Φ.source :=
      lightCovectorComponents.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).clm_comp
          (hA.comp (hΦ.of_le one_le_two) Φ.mapsTo))
    exact hN'.congr fun z hz ↦ congrArg lightCovectorComponents (heq z hz)
  have hc (z : ST) (hz : z ∈ Φ.source) : 0 < lightChartC Φ z := by
    rw [light_chart_c_eq]
    have hl := hc₀.trans_le (hlower z hz).2
    have hdiff := (mul_pos_iff_of_pos_left (neg_pos.mpr (hlower z hz).1)).mp hl
    have hsum : 0 < (N z).1 + ‖(N z).2‖ := by dsimp only [N] at *; linarith [norm_nonneg (N z).2]
    nlinarith only [mul_pos hdiff hsum]
  have hcd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ (lightChartC Φ) z := by
    have hn := hN.contDiffAt (Φ.open_source.mem_nhds hz)
    have hdiff := (hn.fst.pow 2).sub
      ((hn.snd.inner ℝ hn.snd))
    have he : (fun z ↦ (N z).1 ^ 2 - ⟪(N z).2, (N z).2⟫_ℝ) = lightChartC Φ := by
      funext w
      rw [light_chart_c_eq, real_inner_self_eq_norm_sq]
    rw [he] at hdiff
    exact hdiff.differentiableAt (by norm_num)
  exact ⟨hA, hAd, fun z hz ↦ (hunit z hz).1, hN, hc, hcd⟩

/-- On the region where the reciprocal and spatial cutoffs equal their physical values, the
limiting Hamiltonians are the square completion of the Minkowski form, for a chart which is only
differentiable at the point and at its image. -/
theorem nullChart_hamiltonians
    (Φ : OpenPartialHomeomorph ST ST) {ψ : ST → ℝ} {margin : ℝ}
    {χ : Space → ℝ} {z : ST} (hz : z ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ z)
    (hi : DifferentiableAt ℝ Φ.symm (Φ z))
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates (physicalGraphPhase ψ))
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
  have hL (v : ST) : Ring.inverse (fderiv ℝ Φ z) v = graphPhysicalVector ψ v z := by
    rw [(graph_signed_inverse_derivative Φ hz hΦ hi).2,
      nullChart_fderiv_symm Φ hz hi hforward hinv hψ hw]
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
  have hsp : lightMinkowskiForm (lightChartSpatialCovector Φ z u)
      (lightChartSpatialCovector Φ z u) / lightChartC Φ z =
        ∑ i : Fin 3, ∑ j : Fin 3, u i * (u j * (P i.succ j.succ / P 0 0)) := by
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
    exact congrArg (u i * ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_div_assoc, hcomm j.succ i.succ])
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

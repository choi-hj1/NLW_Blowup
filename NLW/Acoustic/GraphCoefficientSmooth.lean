module

public import NLW.Acoustic.GraphScalarEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Smooth coefficients of the graph correction equation

The normalized scalar equation has smooth coefficients on an open graph domain
with a strict timelike gap and positive slope. The normalization uses the canonical
mass, scale, amplitude, and correction weight.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- At a smooth graph point with positive scale, positive slope, and a strict
timelike gap, all five canonical scalar coefficient families are smooth. The
power restriction matches the scalar equation used for the correction. -/
theorem contDiffAt_graph_scalar_coefficients {p : ℕ} (_hp : 1 < p)
    {ψ V : ST → ℝ} {z : ST} (hψ : ContDiffAt ℝ ∞ ψ z) (hV : ContDiffAt ℝ ∞ V z)
    {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hgap : let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    (∀ i j, ContDiffAt ℝ ∞ (graphScalarSpatial ψ i j) z) ∧
    (∀ i, ContDiffAt ℝ ∞ (graphScalarMixed ψ i) z) ∧
    (∀ i, ContDiffAt ℝ ∞ (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ) i) z) ∧
    ContDiffAt ℝ ∞ (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ)) z ∧
    (∀ l, ContDiffAt ℝ ∞ (graphScalarPower p ψ h δ V l) z) := by
  let H := fun r : ST ↦ acousticScale h δ r.1
  let A := graphTrialAmplitude p ψ h δ
  let D := graphCorrectionWeight p ψ h δ
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  have hratio := div_pos (Real.sqrt_pos.2 hrad) hw
  obtain ⟨hm, _, hnorm⟩ := graph_correction_denominator_pos (p := p) (δ := δ) hh hε hgap hw
  have hσ : 0 < physicalGraphSigma p ψ z :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hratio _)) hw
  have hH : 0 < H z := mul_pos hh (Real.exp_pos _)
  obtain ⟨hmdiff, hσdiff⟩ := contDiffAt_physicalGraphMass_sigma p hψ hrad hw
  have hHdiff : ContDiffAt ℝ ∞ H z :=
    contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp)
  have hbase := div_pos hm hH
  have hA : 0 < A z := Real.rpow_pos_of_pos hbase _
  have hAdiff : ContDiffAt ℝ ∞ A z :=
    (hmdiff.div hHdiff hH.ne').rpow_const_of_ne hbase.ne'
  have hDdiff : ContDiffAt ℝ ∞ D z := hAdiff.mul (hσdiff.rpow_const_of_ne hσ.ne')
  have hnormdiff : ContDiffAt ℝ ∞ (graphCorrectionDenominator ψ D) z :=
    (hmdiff.pow 2).mul hDdiff
  have hfirst (i : Fin 4) :
      ContDiffAt ℝ ∞ (fun r ↦ -(graphWaveJetFirst ψ D i r / graphCorrectionDenominator ψ D r)) z :=
    ((contDiffAt_graphWaveJetFirst hψ hDdiff hw.ne' i).div hnormdiff hnorm.ne').neg
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ hfirst i.succ, hfirst 0, fun l ↦ ?_⟩
  · exact (contDiffAt_graph_principal_coefficient_div_mass_sq hψ hε hgap hw i.succ j.succ).neg
  · change ContDiffAt ℝ ∞ (fun r ↦ -(2 * graphPrincipalCoefficient ψ i.succ 0 r /
      physicalGraphMass ψ r ^ 2)) z
    simp only [mul_div_assoc]
    exact (contDiffAt_const.mul
      (contDiffAt_graph_principal_coefficient_div_mass_sq hψ hε hgap hw i.succ 0)).neg
  · unfold graphScalarPower
    have hHinv : ContDiffAt ℝ ∞ (fun r ↦ (H r ^ 2)⁻¹) z :=
      (hHdiff.pow 2).inv (pow_ne_zero 2 hH.ne')
    have hAV := hAdiff.mul hV
    by_cases hl₀ : l.val = 0
    · simp only [ite_eq_left hl₀]
      have hquot := (hHdiff.pow 2).div ((hmdiff.pow 2).mul hAdiff)
        (mul_ne_zero (pow_ne_zero 2 hm.ne') hA.ne')
      have hwave := contDiffAt_graphWaveOperator hψ hAV hw.ne'
      have hσhalf : ContDiffAt ℝ ∞ (fun r ↦ physicalGraphSigma p ψ r ^ (1 / 2 : ℝ)) z :=
        hσdiff.rpow_const_of_ne hσ.ne'
      exact ((hσhalf.mul hHinv).mul (hquot.mul (hwave.add (hAV.pow p)))).neg
    · by_cases hl₁ : l.val = 1
      · simp only [ite_eq_right hl₀, ite_eq_left hl₁]
        have hzero := contDiffAt_graphWaveJetZero hψ hDdiff hw.ne'
        exact ((hzero.add ((contDiffAt_const.mul (hAV.pow (p - 1))).mul hDdiff)).div
          hnormdiff hnorm.ne').neg
      · simp only [ite_eq_right hl₀, ite_eq_right hl₁]
        have hσpower : ContDiffAt ℝ ∞
            (fun r ↦ physicalGraphSigma p ψ r ^ ((1 - (l.val : ℝ)) / 2)) z :=
          hσdiff.rpow_const_of_ne hσ.ne'
        exact (hHinv.mul ((contDiffAt_const.mul hσpower).mul (hV.pow (p - l.val)))).neg

/-- All five canonical coefficient families are smooth on an open graph domain.
At each `z ∈ Ω`, the hypotheses for `canonical_graph_correction_eq_iff_scalar`
are `hΩ`, `hp`, `hψ`, smoothness of the correction `q` on `Ω`, membership of
`z`, `hh`, `hε`, the timelike gap at `z`, and positive slope at `z`. Smoothness
of `V` is used here for the power coefficients. -/
theorem contDiffOn_graph_scalar_coefficients {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} (hp : 1 < p) {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hgap : ∀ z ∈ Ω, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z) :
    (∀ i j, ContDiffOn ℝ ∞ (graphScalarSpatial ψ i j) Ω) ∧
    (∀ i, ContDiffOn ℝ ∞ (graphScalarMixed ψ i) Ω) ∧
    (∀ i, ContDiffOn ℝ ∞ (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ) i) Ω) ∧
    ContDiffOn ℝ ∞ (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ)) Ω ∧
    (∀ l, ContDiffOn ℝ ∞ (graphScalarPower p ψ h δ V l) Ω) := by
  have hAt (z : ST) (hz : z ∈ Ω) :=
    contDiffAt_graph_scalar_coefficients (δ := δ) hp (hψ.contDiffAt (hΩ.mem_nhds hz))
      (hV.contDiffAt (hΩ.mem_nhds hz)) hh hε (hgap z hz) (hw z hz)
  exact ⟨fun i j z hz ↦ ((hAt z hz).1 i j).contDiffWithinAt,
    fun i z hz ↦ ((hAt z hz).2.1 i).contDiffWithinAt,
    fun i z hz ↦ ((hAt z hz).2.2.1 i).contDiffWithinAt,
    fun z hz ↦ (hAt z hz).2.2.2.1.contDiffWithinAt,
    fun l z hz ↦ ((hAt z hz).2.2.2.2 l).contDiffWithinAt⟩

end NLW

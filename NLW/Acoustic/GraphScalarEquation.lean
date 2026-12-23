module

public import NLW.Acoustic.GraphPrincipal
public import NLW.Acoustic.GraphWaveJets
public import NLW.Acoustic.PhysicalRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise polynomial form of the graph correction equation

The coefficient of the second time derivative is normalized by the canonical
mass and correction weight. The right-hand side uses ordered spatial pairs
and spatial derivatives of the time partial, as in `eval_boxWavePolynomial`.
-/

public section

open Filter Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The canonical graph trial amplitude `(m / H) ^ (2 / (p - 1))`. -/
@[expose] noncomputable def graphTrialAmplitude (p : ℕ) (ψ : ST → ℝ)
    (h δ : ℝ) (z : ST) : ℝ :=
  (physicalGraphMass ψ z / acousticScale h δ z.1) ^ (2 / ((p : ℝ) - 1))

/-- The canonical weight multiplying the correction in the physical field. -/
@[expose] noncomputable def graphCorrectionWeight (p : ℕ) (ψ : ST → ℝ)
    (h δ : ℝ) (z : ST) : ℝ :=
  graphTrialAmplitude p ψ h δ z * physicalGraphSigma p ψ z ^ (-(1 / 2) : ℝ)

/-- The normalization denominator for the wave acting on the weighted correction. -/
@[expose] noncomputable def graphCorrectionDenominator (ψ D : ST → ℝ) (z : ST) : ℝ :=
  physicalGraphMass ψ z ^ 2 * D z

/-- The coefficient of the ordered spatial derivative `∂ᵢ∂ⱼ q`. -/
@[expose] noncomputable def graphScalarSpatial (ψ : ST → ℝ) (i j : Fin 3) (z : ST) : ℝ :=
  -(graphPrincipalCoefficient ψ i.succ j.succ z / physicalGraphMass ψ z ^ 2)

/-- The coefficient of `∂ᵢ∂ₐ q`, combining both orders of the mixed derivative. -/
@[expose] noncomputable def graphScalarMixed (ψ : ST → ℝ) (i : Fin 3) (z : ST) : ℝ :=
  -(2 * graphPrincipalCoefficient ψ i.succ 0 z / physicalGraphMass ψ z ^ 2)

/-- The coefficient of the first spatial derivative `∂ᵢ q`. -/
@[expose] noncomputable def graphScalarSpatialFirst (ψ D : ST → ℝ) (i : Fin 3) (z : ST) : ℝ :=
  -(graphWaveJetFirst ψ D i.succ z / graphCorrectionDenominator ψ D z)

/-- The coefficient of the first time derivative `∂ₐ q`. -/
@[expose] noncomputable def graphScalarTimeFirst (ψ D : ST → ℝ) (z : ST) : ℝ :=
  -(graphWaveJetFirst ψ D 0 z / graphCorrectionDenominator ψ D z)

/-- The source obtained by multiplying the normalized trial error by
`-σ^(1/2) * H⁻²`. -/
@[expose] noncomputable def graphCorrectionTrialSource (p : ℕ) (ψ : ST → ℝ)
    (h δ : ℝ) (V : ST → ℝ) (z : ST) : ℝ :=
  let H := acousticScale h δ z.1
  let A := graphTrialAmplitude p ψ h δ
  (-(physicalGraphSigma p ψ z ^ (1 / 2 : ℝ) * (H ^ 2)⁻¹ *
    (H ^ 2 / (physicalGraphMass ψ z ^ 2 * A z) *
      (graphWaveOperator ψ (fun r ↦ A r * V r) z + (A z * V z) ^ p))))

/-- The coefficient of degree `l`. Degree zero is the trial source, degree one
contains the wave of the weight and the linearized power, and degrees two
through `p` are the signed binomial remainder. -/
@[expose] noncomputable def graphScalarPower (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ)
    (V : ST → ℝ) (l : Fin (p + 1)) (z : ST) : ℝ :=
  let A := graphTrialAmplitude p ψ h δ
  let D := graphCorrectionWeight p ψ h δ
  if l.val = 0 then graphCorrectionTrialSource p ψ h δ V z
  else if l.val = 1 then
    -((graphWaveJetZero ψ D z + (p : ℝ) * (A z * V z) ^ (p - 1) * D z) /
      graphCorrectionDenominator ψ D z)
  else
    -((acousticScale h δ z.1 ^ 2)⁻¹ *
      ((p.choose l.val : ℝ) * physicalGraphSigma p ψ z ^ ((1 - (l.val : ℝ)) / 2) *
        V z ^ (p - l.val)))

private theorem graph_coordinate_component_eq_box (i : Fin 4) (v : ST) :
    graphCoordinateComponent i v = boxCoordinates v i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [boxCoordinates_zero]
    rfl
  · rw [boxCoordinates_succ]
    rfl

/-- Multiplication by the correction weight scales each ordered principal coefficient. -/
theorem graph_wave_jet_principal_eq_weight_mul (ψ D : ST → ℝ) (i j : Fin 4) (z : ST) :
    graphWaveJetPrincipal ψ D i j z = D z * graphPrincipalCoefficient ψ i j z := by
  simp only [graphWaveJetPrincipal, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk,
    graphPrincipalCoefficient, graphPhysicalComponent, graph_coordinate_component_eq_box]

private theorem graph_wave_jet_principal_div (ψ D : ST → ℝ) (i j : Fin 4) (z : ST)
    (hD : D z ≠ 0) :
    graphWaveJetPrincipal ψ D i j z / graphCorrectionDenominator ψ D z =
      graphPrincipalCoefficient ψ i j z / physicalGraphMass ψ z ^ 2 := by
  rw [graph_wave_jet_principal_eq_weight_mul, graphCorrectionDenominator, mul_comm (D z),
    mul_div_mul_right _ _ hD]

private theorem graph_wave_jet_mixed_div (ψ D : ST → ℝ) (i : Fin 3) (z : ST)
    (hD : D z ≠ 0) :
    graphWaveJetMixed ψ D i z / graphCorrectionDenominator ψ D z =
      2 * graphPrincipalCoefficient ψ i.succ 0 z / physicalGraphMass ψ z ^ 2 := by
  rw [graphWaveJetMixed, mul_div_assoc, graph_wave_jet_principal_div ψ D _ _ z hD,
    mul_div_assoc]

private theorem sum_power_coefficients {p : ℕ} (hp : 1 < p)
    (source potential H σ V q : ℝ) :
    (∑ l : Fin (p + 1),
      (if l.val = 0 then source else if l.val = 1 then -potential else
        -((H ^ 2)⁻¹ * ((p.choose l.val : ℝ) * σ ^ ((1 - (l.val : ℝ)) / 2) *
          V ^ (p - l.val)))) * q ^ l.val) =
      source - potential * q - physicalNonlinearRemainder p H σ V q := by
  have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : 0 ∉ insert 1 (Finset.Icc 2 p) := by
    simp
  have hone : 1 ∉ Finset.Icc 2 p := by simp
  let term (l : ℕ) : ℝ :=
    (if l = 0 then source else if l = 1 then -potential else
      -((H ^ 2)⁻¹ * ((p.choose l : ℝ) * σ ^ ((1 - (l : ℝ)) / 2) * V ^ (p - l)))) * q ^ l
  change (∑ l : Fin (p + 1), term l.val) = _
  rw [Fin.sum_univ_eq_sum_range term, hrange, Finset.sum_insert hzero, Finset.sum_insert hone]
  have hrest : (∑ l ∈ Finset.Icc 2 p, term l) = -physicalNonlinearRemainder p H σ V q := by
    rw [physicalNonlinearRemainder, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlo := (Finset.mem_Icc.mp hl).1
    have hl0 : l ≠ 0 := by omega
    have hl1 : l ≠ 1 := by omega
    simp only [term, ite_eq_right hl0, ite_eq_right hl1, neg_mul]
  rw [hrest]
  simp only [term, eq_self, ite_true, Nat.one_ne_zero, ite_false, pow_zero, pow_one, mul_one]
  ring

/-- Evaluating the finite scalar polynomial yields the trial source minus the
undifferentiated linearized term and the original nonlinear remainder. -/
theorem sum_graph_scalar_power {p : ℕ} (hp : 1 < p) (ψ : ST → ℝ) (h δ : ℝ)
    (V : ST → ℝ) (z : ST) (q : ℝ) :
    let A := graphTrialAmplitude p ψ h δ
    let D := graphCorrectionWeight p ψ h δ
    (∑ l : Fin (p + 1), graphScalarPower p ψ h δ V l z * q ^ l.val) =
      graphCorrectionTrialSource p ψ h δ V z -
        (graphWaveJetZero ψ D z + (p : ℝ) * (A z * V z) ^ (p - 1) * D z) /
          graphCorrectionDenominator ψ D z * q -
        physicalNonlinearRemainder p (acousticScale h δ z.1) (physicalGraphSigma p ψ z) (V z) q :=
  sum_power_coefficients hp _ _ _ _ _ _

private theorem graph_correction_factors_pos {p : ℕ} {ψ : ST → ℝ} {z : ST} {h δ : ℝ}
    (hh : 0 < h) (hrad : 0 < physicalGraphRadicand ψ z) (hw : 0 < phaseGraphSlope 1 ψ z) :
    0 < physicalGraphMass ψ z ∧ 0 < physicalGraphSigma p ψ z ∧ 0 < acousticScale h δ z.1 := by
  have hratio := div_pos (Real.sqrt_pos.2 hrad) hw
  exact ⟨mul_pos (Real.exp_pos _) hratio,
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hratio _)) hw,
    mul_pos hh (Real.exp_pos _)⟩

/-- On a positive-slope timelike graph, the canonical correction weight and
the full normalization denominator are positive. -/
theorem graph_correction_denominator_pos {p : ℕ} {ψ : ST → ℝ} {z : ST} {h δ ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (hgap : let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    0 < physicalGraphMass ψ z ∧ 0 < graphCorrectionWeight p ψ h δ z ∧
      0 < graphCorrectionDenominator ψ (graphCorrectionWeight p ψ h δ) z := by
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  obtain ⟨hm, hσ, hH⟩ := graph_correction_factors_pos (p := p) (δ := δ) hh hrad hw
  have hD : 0 < graphCorrectionWeight p ψ h δ z :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hm hH) _) (Real.rpow_pos_of_pos hσ _)
  exact ⟨hm, hD, mul_pos (pow_pos hm 2) hD⟩

private theorem contDiffAt_graphCorrectionWeight {p : ℕ} {ψ : ST → ℝ} {z : ST} {h δ : ℝ}
    (hh : 0 < h) (hψ : ContDiffAt ℝ ∞ ψ z) (hrad : 0 < physicalGraphRadicand ψ z)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    ContDiffAt ℝ ∞ (graphCorrectionWeight p ψ h δ) z := by
  obtain ⟨hm, hσ, hH⟩ := graph_correction_factors_pos (p := p) (δ := δ) hh hrad hw
  have hHdiff : ContDiffAt ℝ ∞ (fun r : ST ↦ acousticScale h δ r.1) z :=
    contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp)
  obtain ⟨hmdiff, hσdiff⟩ := contDiffAt_physicalGraphMass_sigma p hψ hrad hw
  exact ((hmdiff.div hHdiff hH.ne').rpow_const_of_ne (div_pos hm hH).ne').mul
    (hσdiff.rpow_const_of_ne hσ.ne')

private theorem isolate_graph_time (t s b c d l R N : ℝ) :
    t + (s + (b + (c + (d + l)))) = R - N ↔
      t = -s + (-b + (-c + (-d + (R - l - N)))) := by
  constructor <;> intro he <;> linarith only [he]

/-- At any smooth point with positive slope and a strict timelike gap, the
canonical graph correction equation is equivalent to the scalar polynomial
equation for the second time derivative. The spatial and mixed words use the
same outermost-first order as the box wave polynomial. -/
theorem canonical_graph_correction_eq_iff_scalar {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} (hp : 1 < p) {ψ V q : ST → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) {z : ST} (hz : z ∈ Ω) {h δ ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (hgap : let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    let A := graphTrialAmplitude p ψ h δ
    let D := graphCorrectionWeight p ψ h δ
    ((graphWaveOperator ψ (fun r ↦ D r * q r) z +
        (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) /
        graphCorrectionDenominator ψ D z =
      graphCorrectionTrialSource p ψ h δ V z -
        physicalNonlinearRemainder p (acousticScale h δ z.1) (physicalGraphSigma p ψ z)
          (V z) (q z)) ↔
    spacetimeBasisPartial 0 (spacetimeBasisPartial 0 q) z =
      (∑ i, ∑ j, graphScalarSpatial ψ i j z * spatialSliceWord q [i, j] z) +
        ((∑ i, graphScalarMixed ψ i z * spatialSliceWord (spacetimeBasisPartial 0 q) [i] z) +
          ((∑ i, graphScalarSpatialFirst ψ D i z * spatialSliceWord q [i] z) +
            (graphScalarTimeFirst ψ D z * spacetimeBasisPartial 0 q z +
              ∑ l, graphScalarPower p ψ h δ V l z * q z ^ l.val))) := by
  intro A D
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  have hψat := hψ.contDiffAt (hΩ.mem_nhds hz)
  obtain ⟨_, hD, _⟩ := graph_correction_denominator_pos (p := p) (δ := δ) hh hε hgap hw
  let U := Ω ∩ {r | 0 < physicalGraphRadicand ψ r ∧ 0 < phaseGraphSlope 1 ψ r}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have hmem := hΩ.mem_nhds hr.1
    have hψr := hψ.contDiffAt hmem
    have hradNear := continuousAt_const.eventually_lt
      (contDiffAt_physicalGraphRadicand hψr).continuousAt hr.2.1
    have hwNear := continuousAt_const.eventually_lt
      (contDiffAt_physical_graph_slope hψr).continuousAt hr.2.2
    exact Filter.Eventually.and (show ∀ᶠ r' in 𝓝 r, r' ∈ Ω from hmem)
      (hradNear.and hwNear)
  have hDU : ContDiffOn ℝ ∞ D U := fun r hr ↦
    (contDiffAt_graphCorrectionWeight hh (hψ.contDiffAt (hΩ.mem_nhds hr.1))
      hr.2.1 hr.2.2).contDiffWithinAt
  have hjet := graphWaveOperator_mul_eq_spatial_jets hU
    (hψ.mono (fun _ hr ↦ hr.1)) hDU (hq.mono (fun _ hr ↦ hr.1))
    (show z ∈ U from ⟨hz, hrad, hw⟩) hw.ne'
  have htime :=
    graph_time_coefficient_div_mass_sq (hψat.differentiableAt (by simp)) hε hgap hw
  rw [hjet, sum_graph_scalar_power hp]
  simp only [graphScalarSpatial, graphScalarMixed, graphScalarSpatialFirst, graphScalarTimeFirst,
    neg_mul, Finset.sum_neg_distrib]
  have hlin :
      graphWaveJetZero ψ D z / graphCorrectionDenominator ψ D z * q z +
        (p : ℝ) / graphCorrectionDenominator ψ D z * (A z * V z) ^ (p - 1) * (D z * q z) =
      (graphWaveJetZero ψ D z / graphCorrectionDenominator ψ D z +
        (p : ℝ) / graphCorrectionDenominator ψ D z * (A z * V z) ^ (p - 1) * D z) * q z := by
    ring
  rw [add_div]
  simp only [add_div, Finset.sum_div, mul_div_right_comm,
    graph_wave_jet_principal_div ψ D _ _ z hD.ne', graph_wave_jet_mixed_div ψ D _ z hD.ne',
    htime, one_mul]
  simp only [add_assoc]
  rw [hlin]
  exact isolate_graph_time _ _ _ _ _ _ _ _

end NLW

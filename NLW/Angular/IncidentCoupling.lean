module

public import NLW.Angular.IncidentGenerator
public import NLW.Angular.IncidentSeries
public import NLW.Angular.ResonantLine
public import NLW.Angular.ForcedLineEquation

import NLW.Angular.LabelDistinct
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Ring

/-! # The incident coupling on the nonzero angular resonances

The full incident convolution decouples by angular direction. On an incident
line the velocity lives on the primitive lattice, while the incident factor
still uses its original generator and prescribed phase.
-/

public section

open scoped BigOperators ContDiff Interval

namespace NLW

private theorem det_eq_zero_comm {v w : ℤ × ℤ} :
    angularLabelDet v w = 0 ↔ angularLabelDet w v = 0 := by
  have h : angularLabelDet v w = -angularLabelDet w v := by
    unfold angularLabelDet
    ring
  rw [h, neg_eq_zero]

private theorem det_eq_zero_iff_of_collinear {v w : ℤ × ℤ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : angularLabelDet v w = 0) (u : ℤ × ℤ) :
    angularLabelDet v u = 0 ↔ angularLabelDet w u = 0 := by
  constructor
  · intro hvu
    by_contra hwu
    exact hv (angular_label_eq_zero_of_det_eq_zero hwu
      (det_eq_zero_comm.mp hvw) (det_eq_zero_comm.mp hvu))
  · intro hwu
    by_contra hvu
    exact hw (angular_label_eq_zero_of_det_eq_zero hvu hvw (det_eq_zero_comm.mp hwu))

section Incident

variable {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
  {δ : ℝ} {lam : ℝ × ℝ → ℝ}
  (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
  {κ : ℝ} (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ)

include hQ hκ


local notation "labels" => incidentLabels hN hΛ
local notation "C" => incidentCoefficients labels lam κ y
local notation "Cᵢ" => fun i : AngularIndex N ↦
  incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y (angularOffset N i)

private theorem support_incident_factor (i : AngularIndex N) :
    Function.support (Cᵢ i) ⊆ (labels).incidentResonances i := by
  intro r hr
  obtain ⟨hres, ha⟩ := ((hQ i).resonant_line hN hΛ hκ y (angularOffset N i)).2.2.1 hr
  refine ⟨⟨ha, hres⟩, ?_⟩
  have hrange : r ∈ Set.range (fun k : ℤ ↦ k • (labels).q i) :=
    support_line_embedding_subset _ _ hr
  obtain ⟨k, rfl⟩ := hrange
  let v := ((labels).q i).1
  change v.1 * (k * v.2) - v.2 * (k * v.1) = 0
  ring

private theorem support_incident_sum :
    Function.support C ⊆ (labels).nonzeroAngularResonances := by
  intro r hr
  by_contra hn
  apply hr
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hi
  exact hn (support_incident_factor hN hΛ hQ hκ y i hi).1

private theorem conv_eq_restricted_incident {U : WaveLattice → ℂ}
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances)
    {q : WaveLattice} (hq : q ∈ (labels).nonzeroAngularResonances) :
    latticeConv C U q =
      latticeConv (restrictAngularLine q.1 C) (restrictAngularLine q.1 U) q := by
  have hC := support_incident_sum hN hΛ hQ hκ y
  exact lattice_conv_eq_restrict_angular_line_of_resonant_support
    (labels).P_pos ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
    (fun r hr ↦ by by_contra hc; exact (hC hc).1 hr)
    (fun r hr ↦ by by_contra hu; exact (hU hu).1 hr)
    (fun r hr ↦ by by_contra hc; exact hr (hC hc).2)
    (fun r hr ↦ by by_contra hu; exact hr (hU hu).2) hq.1 hq.2

variable {U : WaveLattice → ℂ}

/-- At every output the full incident convolution with a rapid velocity is
absolutely summable. This requires no resonance restriction on the velocity. -/
theorem summable_norm_incident_conv_term (hU : RapidLattice U) (q : WaveLattice) :
    Summable (fun r ↦ ‖C r * U (q - r)‖) :=
  summable_norm_lattice_conv_term
    ((incident_series_of_is_incident_wave hN hΛ hQ hκ y).1 0) (hU 0) q

/-- At a nonzero angular resonance off all incident lines, the convolution with
the full shifted incident sum has zero coefficient. The restriction is termwise,
so this applies to arbitrary rapidly decreasing velocities with the stated support. -/
theorem lattice_conv_incident_coefficients_eq_zero_of_off_incident
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances) {q : WaveLattice}
    (hq : q ∈ (labels).offIncidentResonances) : latticeConv C U q = 0 := by
  have hC : restrictAngularLine q.1 C = 0 := by
    funext r
    by_cases hr : angularLabelDet q.1 r.1 = 0
    · rw [restrictAngularLine, ite_eq_left hr, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_contra hi
      have hm := support_incident_factor hN hΛ hQ hκ y i hi
      exact hm.1.1 (angular_label_eq_zero_of_det_eq_zero (hq.2 i) hm.2 hr)
    · simp only [restrictAngularLine, ite_eq_right hr, Pi.zero_apply]
  rw [conv_eq_restricted_incident hN hΛ hQ hκ y hU hq.1, hC, latticeConv]
  simp only [Pi.zero_apply, zero_mul, tsum_zero]

/-- At an incident resonance, only the prescribed shifted incident factor on
that line and the angular restriction of the velocity to that line contribute. -/
theorem lattice_conv_incident_coefficients_eq_on_incident
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances) (i : AngularIndex N)
    {q : WaveLattice} (hq : q ∈ (labels).incidentResonances i) :
    latticeConv C U q = latticeConv (Cᵢ i) (restrictAngularLine ((labels).q i).1 U) q := by
  have hrestrict (f : WaveLattice → ℂ) :
      restrictAngularLine q.1 f = restrictAngularLine ((labels).q i).1 f := by
    funext r
    simp only [restrictAngularLine,
      ← det_eq_zero_iff_of_collinear ((labels).angular_ne_zero i) hq.1.1 hq.2 r.1]
  have hC : restrictAngularLine ((labels).q i).1 C = Cᵢ i := by
    classical
    funext r
    by_cases hr : angularLabelDet ((labels).q i).1 r.1 = 0
    · rw [restrictAngularLine, ite_eq_left hr, incidentCoefficients]
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      by_contra hj
      have hm := support_incident_factor hN hΛ hQ hκ y j hj
      exact hm.1.1 (angular_label_eq_zero_of_det_eq_zero
        ((labels).angular_label_det_ne_zero hji.symm) hr hm.2)
    · rw [restrictAngularLine, ite_eq_right hr]
      by_contra hi
      exact hr (support_incident_factor hN hΛ hQ hκ y i (Ne.symm hi)).2
  rw [conv_eq_restricted_incident hN hΛ hQ hκ y hU hq.1, hrestrict C, hrestrict U, hC]

/-- Fast axial differentiation preserves the vanishing of the coupling at every
nonzero angular resonance off the incident lines. -/
theorem lattice_axial_derivative_incident_conv_eq_zero_of_off_incident
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    latticeAxialDerivative (labels).d (latticeConv C U) q = 0 := by
  rw [latticeAxialDerivative,
    lattice_conv_incident_coefficients_eq_zero_of_off_incident hN hΛ hQ hκ y hU hq, mul_zero]

/-- The axial derivative of the full convolution at an incident resonance uses
just the shifted incident factor and the restriction of the velocity to that line. -/
theorem lattice_axial_derivative_incident_conv_eq_on_incident
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances) (i : AngularIndex N)
    {q : WaveLattice} (hq : q ∈ (labels).incidentResonances i) :
    latticeAxialDerivative (labels).d (latticeConv C U) q =
      latticeAxialDerivative (labels).d
        (latticeConv (Cᵢ i) (restrictAngularLine ((labels).q i).1 U)) q := by
  simp only [latticeAxialDerivative,
    lattice_conv_incident_coefficients_eq_on_incident hN hΛ hQ hκ y hU i hq]

/-- In primitive harmonic coordinates, the velocity input is evaluated at the
output harmonic minus the incident harmonic times the cover degree. The incident
coefficient is taken on its original circle, with its prescribed phase. -/
theorem lattice_conv_incident_coefficients_apply_primitive_harmonic
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances)
    (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    let p := (labels).primitiveGenerator i
    let M := (labels).primitiveMultiplicity i
    latticeConv C U (k • p) =
      ∑' j : ℤ, AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ (incidentWave N Λ lam i (κ, y, θ + angularOffset N i) : ℂ)) j *
        U ((k - (M : ℤ) * j) • p) := by
  intro p M
  have hq := (labels).primitive_harmonic_mem_incident_resonances i hk
  rw [lattice_conv_incident_coefficients_eq_on_incident hN hΛ hQ hκ y hU i hq,
    latticeConv]
  have hinj : Function.Injective (fun j : ℤ ↦ j • (labels).q i) :=
    IsAddTorsionFree.zsmul_left_injective
      (fun hz ↦ (labels).angular_ne_zero i (congrArg Prod.fst hz))
  have hsupp : Function.support (fun r ↦ Cᵢ i r *
      restrictAngularLine ((labels).q i).1 U (k • p - r)) ⊆
      Set.range (fun j : ℤ ↦ j • (labels).q i) := by
    intro r hr
    apply support_line_embedding_subset _ _ (a := r)
    intro hz
    exact hr (show Cᵢ i r * restrictAngularLine ((labels).q i).1 U (k • p - r) = 0 by
      rw [show Cᵢ i r = 0 from hz, zero_mul])
  rw [← hinj.tsum_eq hsupp]
  apply tsum_congr
  intro j
  have hdiff : k • p - j • (labels).q i = (k - (M : ℤ) * j) • p := by
    rw [(labels).eq_primitive_multiplicity_nsmul i]
    change k • p - j • (M • p) = _
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm j (M : ℤ), sub_zsmul, sub_eq_add_neg]
  have hdet (l : ℤ) : angularLabelDet ((labels).q i).1 (l • p).1 = 0 := by
    by_cases hl : l = 0
    · simp only [hl, zero_smul, Prod.fst_zero, Prod.snd_zero, angularLabelDet, mul_zero, sub_self]
    · exact ((labels).primitive_harmonic_mem_incident_resonances i hl).2
  change Cᵢ i (j • (labels).q i) *
    restrictAngularLine ((labels).q i).1 U (k • p - j • (labels).q i) = _
  dsimp only
  rw [incident_line_coefficients_apply_zsmul, hdiff, restrictAngularLine, ite_eq_left (hdet _)]

/-- On the primitive cover the axial coupling is the integer convolution
multiplied by the lattice's axial character multiplier at the output harmonic. -/
theorem lattice_axial_derivative_incident_conv_apply_primitive_harmonic
    (hU : Function.support U ⊆ (labels).nonzeroAngularResonances)
    (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    let p := (labels).primitiveGenerator i
    let M := (labels).primitiveMultiplicity i
    latticeAxialDerivative (labels).d (latticeConv C U) (k • p) =
      latticeCharDerivativeMultiplier (labels).d 0 1 (k • p) *
        ∑' j : ℤ, AddCircle.fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ (incidentWave N Λ lam i (κ, y, θ + angularOffset N i) : ℂ)) j *
          U ((k - (M : ℤ) * j) • p) := by
  intro p M
  rw [latticeAxialDerivative]
  exact congrArg (latticeCharDerivativeMultiplier (labels).d 0 1 (k • p) * ·)
    (lattice_conv_incident_coefficients_apply_primitive_harmonic hN hΛ hQ hκ y hU i hk)

/-- The covered characteristic solution satisfies the normalized lattice equation
at every nonzero resonance on its line after adding arbitrary velocity supported
on the remaining nonzero angular resonances. The coupling in this equation is
computed using the full incident sum and the assembled velocity. -/
theorem forced_burg_wave_lattice_equation_with_incident_sum
    (i : AngularIndex N) {κ₀ : ℝ} (hκ₀ : κ₀ ≤ κ) (hlam : ContDiff ℝ ∞ lam)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFp : ∀ s z, Function.Periodic (fun θ ↦ F (s, z, θ))
      (2 * Real.pi * ((labels).primitiveMultiplicity i : ℝ)))
    (hmean : ∀ s ∈ Set.Icc κ₀ κ,
      (∫ θ in (0 : ℝ)..2 * Real.pi * ((labels).primitiveMultiplicity i : ℝ),
        F (s, y - (κ - 1) • incidentVelocity N Λ i + (s - 1) • incidentVelocity N Λ i, θ)) = 0)
    (hnc : ∀ s ∈ Set.Icc κ₀ κ,
      |angularTemporal N i * incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
        burgIntegral (angularDamping N Λ i) s| < 1)
    {V : (ℝ × (ℝ × ℝ)) → WaveLattice → ℂ}
    (hV : ∀ x, Function.support (V x) ⊆
      (labels).nonzeroAngularResonances \ (labels).incidentResonances i)
    {q : WaveLattice} (hq : q ∈ (labels).incidentResonances i) :
    let p := (labels).primitiveGenerator i
    let M := (labels).primitiveMultiplicity i
    let φ := angularOffset N i
    let b := angularDamping N Λ i
    let v := incidentVelocity N Λ i
    let W := coveredLineCoefficients p M φ
      (forcedBurgWave b (angularTemporal N i) κ₀ v (incidentAmplitude N Λ lam) F)
    let U := fun x ↦ W x + V x
    fderiv ℝ (fun x ↦ U x q) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) q + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative (labels).d (latticeConv C (U (κ, y))) q) =
      coveredLineCoefficients p M φ F (κ, y) q := by
  intro p M φ b v W U
  have hp := (labels).primitive_generator_angular_ne_zero i
  have hM := (labels).primitive_multiplicity_pos i
  have hpRes : latticeInwardSymbol (labels).P (labels).d Λ p = 0 := by
    simpa only [one_zsmul] using (labels).primitive_harmonic_inward_symbol_eq_zero i 1
  have hW₀ : Function.support (W (κ, y)) ⊆
      {r | latticeInwardSymbol (labels).P (labels).d Λ r = 0 ∧ r.1 ≠ 0} :=
    support_covered_line_coefficients_forcedBurgWave_subset hp hpRes hM hκ₀ hF.continuous
      hnc hFp hmean
  have hW : Function.support (W (κ, y)) ⊆ (labels).incidentResonances i := by
    intro r hr
    have hrange : r ∈ Set.range (fun j : ℤ ↦ j • p) :=
      support_line_embedding_subset _ _ hr
    obtain ⟨j, rfl⟩ := hrange
    exact (labels).primitive_harmonic_mem_incident_resonances i
      (((labels).primitive_harmonic_angular_ne_zero_iff i j).mp (hW₀ hr).2)
  have hU : Function.support (U (κ, y)) ⊆ (labels).nonzeroAngularResonances := by
    intro r hr
    by_contra hn
    have hw : W (κ, y) r = 0 := by
      by_contra hw
      exact hn (hW hw).1
    have hv : V (κ, y) r = 0 := by
      by_contra hv
      exact hn (hV (κ, y) hv).1
    apply hr
    change W (κ, y) r + V (κ, y) r = 0
    rw [hw, hv, add_zero]
  have hrestrict : restrictAngularLine ((labels).q i).1 (U (κ, y)) = W (κ, y) := by
    funext r
    by_cases hr : angularLabelDet ((labels).q i).1 r.1 = 0
    · rw [restrictAngularLine, ite_eq_left hr]
      change W (κ, y) r + V (κ, y) r = W (κ, y) r
      suffices V (κ, y) r = 0 by rw [this, add_zero]
      by_contra hv
      exact (hV (κ, y) hv).2 ⟨(hV (κ, y) hv).1, hr⟩
    · rw [restrictAngularLine, ite_eq_right hr]
      by_contra hw
      exact hr (hW (Ne.symm hw)).2
  have hval : (fun x ↦ U x q) = fun x ↦ W x q := by
    funext x
    change W x q + V x q = W x q
    suffices V x q = 0 by rw [this, add_zero]
    by_contra hv
    exact (hV x hv).2 hq
  rw [hval, congrFun hval (κ, y),
    lattice_axial_derivative_incident_conv_eq_on_incident hN hΛ hQ hκ y hU i hq,
    hrestrict]
  exact (labels).forced_burg_wave_lattice_equation hN ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
    i hp hM ((labels).eq_primitive_multiplicity_nsmul i) hlam hF hFp
    (hnc κ ⟨hκ₀, le_rfl⟩) q

end Incident

end NLW

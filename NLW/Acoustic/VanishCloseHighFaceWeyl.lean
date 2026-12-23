module

public import NLW.Acoustic.GraphJoinSignedDiagonal
public import NLW.Acoustic.VanishCloseTransportBounded

import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Scalar.HighSignedGenerator
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The compactified pairings as midpoint pairings

Appendix B.4, (B.19), and (8.8): the pairings of the compact extraction are the midpoint pairings,
over the common weighted shift measure, of the compactified symbol in the radian covector with the
unitary dilation of the state, when the midpoint kernel is integrable.

* `integral_highSignedShiftAmplitude_mul`: the weighted shift integral is the plain one.
* `evaluatedWeylPairing_eq_midpointPairing`: the identity for the pairings.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate FourierTransform Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

/-- An amplitude without constant part over the common weighted shift measure integrates as the
angular Fourier transform of the symbol over the shifts. -/
theorem integral_highSignedShiftAmplitude_mul (a : Space → Space → ℂ)
    (ξ : Space → Space) {ψ : Space → ℂ}
    (hi : Integrable (fun z ↦ highSignedShiftAmplitude 0 a z (ξ z) * ψ z) νs) :
    ∫ z, highSignedShiftAmplitude 0 a z (ξ z) * ψ z ∂νs =
      ∫ z : Space, ((2 * Real.pi) ^ (3 : ℕ))⁻¹ •
        (angularFourier (fun y ↦ a y (ξ z)) z * ψ z) := by
  have hi' := hi
  rw [highSignedShiftMeasure, integrable_add_measure] at hi'
  have hz : highSignedShiftAmplitude 0 a 0 (ξ 0) = 0 := by
    simp [highSignedShiftAmplitude, signedAtomShiftAmplitude]
  have hw (z : Space) : signedShiftWeight z • (highSignedShiftAmplitude 0 a z (ξ z) * ψ z) =
      signedAtomShiftAmplitude 0 a z (ξ z) * ψ z := by
    rw [← smul_mul_assoc]
    congr 1
    change (japaneseBracket z ^ (12 : ℕ))⁻¹ •
      ((japaneseBracket z ^ (12 : ℕ)) • signedAtomShiftAmplitude 0 a z (ξ z)) = _
    exact inv_smul_smul₀ (pow_ne_zero _ (japaneseBracket_pos z).ne') _
  have hR : radianShiftMeasure =
      ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℕ))⁻¹ • (volume : Measure Space) := by
    unfold radianShiftMeasure
    rw [Measure.map_addHaar_smul volume Real.two_pi_pos.ne', finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  rw [highSignedShiftMeasure, integral_add_measure hi'.1 hi'.2, integral_dirac, hz, zero_mul,
    zero_add, integral_withDensity_eq_integral_smul measurable_signedShiftWeight]
  simp only [hw]
  have hae : (fun z ↦ signedAtomShiftAmplitude 0 a z (ξ z) * ψ z) =ᵐ[radianShiftMeasure]
      fun z ↦ angularFourier (fun y ↦ a y (ξ z)) z * ψ z :=
    signed_radian_ne_zero_ae.mono fun z hz ↦ by
      simp only [signedAtomShiftAmplitude, hz, ite_false]
      rfl
  rw [integral_congr_ae hae, hR, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_smul]

/-- (8.8): the pairing of the compact extraction is the midpoint pairing of the compactified symbol
in the radian covector with the unitary dilation of the state. The midpoint kernel is assumed
integrable. -/
theorem evaluatedWeylPairing_eq_midpointPairing
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → ℝ) (p : ℝ → WeylPhaseAmbient) (H N : ℝ → ℝ) (u : FT → ℂ) :
    let c : ℝ := 2 * Real.pi
    let q : ℝ → Space → Space → ℂ := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun x ↦ (Q x : ℂ)) (p t) (H t) (N t) (c⁻¹ • ξ) y)
    let v : FT → ℂ := fun x ↦ Real.sqrt ((c ^ (3 : ℕ))⁻¹) • u (x.1, c⁻¹ • x.2)
    Integrable (highPhysicalMidpointKernel id q v v) (Measure.prod νs MFT) →
      evaluatedWeylPairing volume B χ ρ Q p H N u = (graphJoinMidpointPairing νs q v v).re := by
  intro c q v hi
  rw [graph_join_diagonal_evaluated_eq_unitary_radian_midpoint]
  refine congrArg Complex.re ?_
  unfold graphJoinMidpointPairing
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_left_ae] with x hx
  let a (y ξ : Space) : ℂ := compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
    (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun x ↦ (Q x : ℂ)) (p x.1) (H x.1) (N x.1) (c⁻¹ • ξ) y
  have h := integral_highSignedShiftAmplitude_mul a (fun z ↦ x.2 - (1 / 2 : ℝ) • z)
    (ψ := fun z ↦ v (x.1, x.2 - z) * conj (v x)) (hx.congr (.of_forall fun z ↦ by
      simp only [highPhysicalMidpointKernel, id_eq, mul_assoc]
      rfl))
  have h₁ : (∫ z, highPhysicalMidpointKernel id q v v (z, x) ∂νs) =
      ∫ z, highSignedShiftAmplitude 0 a z (x.2 - (1 / 2 : ℝ) • z) *
        (v (x.1, x.2 - z) * conj (v x)) ∂νs := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [highPhysicalMidpointKernel, id_eq, mul_assoc]
    rfl
  rw [h₁, h, ← integral_mul_const]
  have hm (r : ℝ) (A V W : ℂ) : r • (A * (V * W)) = r • (A * V) * W := by
    rw [smul_mul_assoc, mul_assoc]
  exact integral_congr_ae (.of_forall fun z ↦ (hm _ _ _ _).symm)

end NLW

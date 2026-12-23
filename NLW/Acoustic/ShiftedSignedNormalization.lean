module

public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Acoustic.AcousticOverlapEnergy
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Signed normalization on outer continuation sections

The left side contains the residual of the actual potential minus that of the comparison. The
comparison residual changes sides in the forced equation. The clock direction of the graph is `∂_Ω =
ε ∂_τ`.
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace NLW

/-- The multiplier taking the normalized potential to the physical difference. -/
@[expose] noncomputable def FiniteGraphNormalization.potentialVariationScale
    (mode : FiniteGraphNormalization) (ε : ℝ) : ℝ :=
  match mode with
  | .transition => ε ^ 4
  | .outgoing => -ε

/-- The multiplier taking the normalized velocity to the physical difference in `R`. -/
@[expose] noncomputable def FiniteGraphNormalization.velocityVariationScale
    (mode : FiniteGraphNormalization) (ε : ℝ) : ℝ :=
  match mode with
  | .transition => -ε ^ 2
  | .outgoing => 1

/-- The multiplier on the difference of the physical residuals. -/
@[expose] noncomputable def FiniteGraphNormalization.signedResidualMultiplier
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => -d / ε ^ 2
  | .outgoing => d

/-- The multiplier on derivatives of the normalized potential in the residual. -/
@[expose] noncomputable def FiniteGraphNormalization.signedResidualScale
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => -(d * ε ^ 2)
  | .outgoing => -(d * ε)

/-- With `hₜ = b₁ u`, the normal chain rule gives the stipulated difference in `R`. -/
theorem FiniteGraphNormalization.velocity_variation_eq
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (hₜ u : ℝ) (ht : hₜ = mode.b ε d * u) :
    2 * (mode.heightRate ε d)⁻¹ * (mode.potentialVariationScale ε * hₜ) =
      mode.velocityVariationScale ε * u := by
  rw [ht]
  cases mode <;>
    simp only [FiniteGraphNormalization.heightRate, FiniteGraphNormalization.b,
      FiniteGraphNormalization.potentialVariationScale,
      FiniteGraphNormalization.velocityVariationScale] <;>
    field_simp [hε, hd]

/-- The multiplier is determined by the coefficient of the leading clock transport. -/
theorem FiniteGraphNormalization.residual_multiplier_eq_iff
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (d m : ℝ) :
    m * mode.velocityVariationScale ε / ε = d / ε ↔
      m = mode.signedResidualMultiplier ε d := by
  rw [div_left_inj₀ hε]
  cases mode with
  | transition =>
    simp only [FiniteGraphNormalization.velocityVariationScale,
      FiniteGraphNormalization.signedResidualMultiplier]
    constructor
    · intro h
      apply (eq_div_iff (pow_ne_zero 2 hε)).2
      calc
        m * ε ^ 2 = -(m * -ε ^ 2) := by ring
        _ = -d := congrArg Neg.neg h
    · intro h
      rw [h]
      field_simp [hε]
  | outgoing => simp [FiniteGraphNormalization.velocityVariationScale,
      FiniteGraphNormalization.signedResidualMultiplier]

/-- The product of the potential and residual multipliers fixes the signs of both tensors. -/
theorem FiniteGraphNormalization.signed_residual_scale_eq
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (d : ℝ) :
    mode.signedResidualMultiplier ε d * mode.potentialVariationScale ε =
      mode.signedResidualScale ε d := by
  cases mode <;>
    simp only [FiniteGraphNormalization.signedResidualMultiplier,
      FiniteGraphNormalization.potentialVariationScale,
      FiniteGraphNormalization.signedResidualScale] <;>
    field_simp [hε]

/-- The comparison residual in the velocity equation after moving it to the right side. -/
@[expose] noncomputable def acousticOuterSignedComparisonSource
    (mode : FiniteGraphNormalization) (ε d F : ℝ) : ℝ :=
  -mode.signedResidualMultiplier ε d * F

/-- The right side has the comparison signs of both intervals: plus in the transition layer and
minus on the outgoing side. -/
theorem acoustic_outer_signed_comparison_source_eq
    (mode : FiniteGraphNormalization) (ε d F : ℝ) :
    acousticOuterSignedComparisonSource mode ε d F =
      match mode with
      | .transition => (d / ε ^ 2) * F
      | .outgoing => -d * F := by
  cases mode <;> simp [acousticOuterSignedComparisonSource,
    FiniteGraphNormalization.signedResidualMultiplier, neg_div]

/-- The forced difference equation is equivalent to the original equation. -/
theorem acoustic_outer_signed_comparison_eq_iff
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (F Fv : ℝ) :
    mode.signedResidualMultiplier ε d * (F - Fv) =
      acousticOuterSignedComparisonSource mode ε d Fv ↔ F = 0 := by
  have hm : mode.signedResidualMultiplier ε d ≠ 0 := by
    cases mode with
    | transition => exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hε)
    | outgoing => exact hd
  rw [acousticOuterSignedComparisonSource, mul_sub, neg_mul, ← zero_sub
    (mode.signedResidualMultiplier ε d * Fv), sub_left_inj, mul_eq_zero]
  exact or_iff_right hm

/-- The exact subtraction separates the actual principal coefficient from the
first-jet change at the fixed comparison Hessian. -/
theorem acoustic_outer_signed_residual_sub
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (d α L κ δ : ℝ) (p pv : AcousticOuterFirstJet) (Hv K : AcousticOuterSecondJet) :
    mode.signedResidualMultiplier ε d *
        (acousticOuterResidual α L κ δ p (Hv + mode.potentialVariationScale ε • K) -
          acousticOuterResidual α L κ δ pv Hv) =
      mode.signedResidualScale ε d * acousticOuterPrincipal α L κ p K +
        mode.signedResidualMultiplier ε d *
          (acousticOuterResidual α L κ δ p Hv - acousticOuterResidual α L κ δ pv Hv) := by
  rw [acousticOuterResidual_add_smul, ← mode.signed_residual_scale_eq hε d]
  ring

/-- Fixed-height frame with the physical clock row using `∂_τ = ∂_Ω / ε`. -/
@[expose] noncomputable def acousticOuterSignedFrame (mode : FiniteGraphNormalization)
    (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 5) ℝ :=
  acousticOuterSectionFrame (mode.heightRate ε d) YB
    (Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0) (fun i => Fin.cases 0 (X i))))

/-- Embed the coefficients of two local rotations into the graph frame,
with zero coefficient on the unused third rotation. -/
@[expose] def acousticOuterTwoRotationCoordinates (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i => Fin.lastCases 0 (X i)

/-- The two chart coefficients keep their original values under the embedding. -/
theorem acoustic_outer_two_rotation_coordinates_castSucc (X : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    acousticOuterTwoRotationCoordinates X i j.castSucc = X i j := by
  simp [acousticOuterTwoRotationCoordinates]

/-- The unused direction has no contribution to the physical frame in the two-rotation chart. -/
theorem acoustic_outer_signed_frame_two_rotation_last (mode : FiniteGraphNormalization)
    (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 4) :
    acousticOuterSignedFrame mode ε d YB (acousticOuterTwoRotationCoordinates X) i
      (Fin.last 4) = 0 := by
  change acousticOuterSignedFrame mode ε d YB (acousticOuterTwoRotationCoordinates X) i
    ((Fin.last 2).succ.succ) = 0
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases ?_ (fun k => ?_) j
  · change ε⁻¹ * finiteGraphE0 (Fin.last 2).succ = 0
    simp [finiteGraphE0]
  · change acousticOuterTwoRotationCoordinates X k (Fin.last 2) = 0
    change Fin.lastCases (motive := fun _ => ℝ) 0 (X k) (Fin.last 2) = 0
    rw [Fin.lastCases_last]

/-- The signed Hessian coefficient in the moving section. -/
@[expose] noncomputable def acousticOuterSignedTensor
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  mode.signedResidualScale ε d • acousticOuterSectionTensor
    (acousticOuterPhysicalTensor α L κ p) (acousticOuterSignedFrame mode ε d YB X)

/-- The signed first differential, including the covariant derivative of the corrected frame. -/
@[expose] noncomputable def acousticOuterSignedFirst
    (mode : FiniteGraphNormalization) (ε d α L κ δ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) : Fin 5 → ℝ :=
  mode.signedResidualScale ε d • acousticOuterSectionFirst (acousticOuterPhysicalTensor α L κ p)
    (acousticOuterPhysicalFirst α L κ δ p H) (acousticOuterSignedFrame mode ε d YB X) Γ

/-- The scalar principal coefficients in the normalized velocity equation. -/
@[expose] noncomputable def acousticOuterSignedPrincipal
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    ℝ × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
  acousticOuterGraphPrincipal (mode.b ε d) (acousticOuterSignedTensor mode ε d α L κ p YB X)

/-- The scalar lower coefficients for a physical shift `exp (-γ (a - a₀))`.
The rate along the graph clock is `ε γ`. -/
@[expose] noncomputable def acousticOuterSignedLower
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) (YB Yb : Fin 4 → ℝ) (bt : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) :
    ℝ × (Fin 4 → ℝ) × ℝ :=
  acousticOuterGraphLower (mode.b ε d) bt Yb (acousticOuterSignedTensor mode ε d α L κ p YB X)
    (acousticOuterSignedFirst mode ε d α L κ δ p H YB X Γ) 0 (ε * γ)

/-- The mass matrix built from the signed scalar principal coefficients. -/
@[expose] noncomputable def acousticOuterSignedMass
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterSignedPrincipal mode ε d α L κ p YB X
  finiteGraphOverlapMass mode ε d A T M

/-- The flux matrix built from the signed scalar principal coefficients. -/
@[expose] noncomputable def acousticOuterSignedFlux
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (k : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterSignedPrincipal mode ε d α L κ p YB X
  finiteGraphOverlapFlux mode ε d A T M k

/-- The shifted lower matrix from the signed scalar principal and lower coefficients. -/
@[expose] noncomputable def acousticOuterSignedLowerMatrix
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) (YB Yb : Fin 4 → ℝ) (bt : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let b := mode.b ε d
  let η := mode.eta ε
  let (A, T, M) := acousticOuterSignedPrincipal mode ε d α L κ p YB X
  let (c, e, z) := acousticOuterSignedLower mode ε d α L κ δ γ p H YB Yb bt X Γ
  finiteGraphLowerMatrix ε η A b c z e Yb (finiteGraphModifiedMatrix ε η A b T M)

/-- The comparison residual is inserted in the velocity row. -/
@[expose] noncomputable def acousticOuterSignedComparisonForcing
    (mode : FiniteGraphNormalization) (ε d F : ℝ) : Fin 6 → ℝ :=
  Fin.cases 0 (Fin.cases (acousticOuterSignedComparisonSource mode ε d F) fun _ => 0)

/-- The covariant first and second variation gives precisely the signed moving coefficients. -/
theorem acoustic_outer_signed_linearization_eq
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (d α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ) :
    let S := acousticOuterSignedFrame mode ε d YB X
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v
    let w := S *ᵥ v
    K.IsSymm →
    mode.signedResidualMultiplier ε d * (mode.potentialVariationScale ε *
      (acousticOuterPrincipal α L κ p
        ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3] +
      fderiv ℝ (fun b => acousticOuterResidual α L κ δ b H) p (2 * w 0, w 1, w 2, w 3))) =
      Matrix.trace (acousticOuterSignedTensor mode ε d α L κ p YB X * Jᵀ) +
        acousticOuterSignedFirst mode ε d α L κ δ p H YB X Γ ⬝ᵥ v := by
  intro S K w hs
  have h := acoustic_outer_linearization_section_eq α L κ δ p H S J Γ v hs
  dsimp only at h
  change _ * (_ * (_ + _)) = _
  rw [← mul_assoc, mode.signed_residual_scale_eq hε d]
  rw [h]
  rw [acousticOuterSignedTensor, acousticOuterSignedFirst, Matrix.smul_mul,
    Matrix.trace_smul, smul_dotProduct]
  exact mul_add _ _ _

/-- At the flat first jet the radial, mixed clock, clock-square and
angular coefficients can all be read directly from the scaled residual. -/
theorem acoustic_outer_principal_flat_eq (α L : ℝ) (K : AcousticOuterSecondJet) :
    acousticOuterPrincipal α L 0 (1, 0, 0, 0) K =
      -K 0 + (1 + 2 * α) * K 1 - (1 + 2 * α) * α * K 2 +
        (1 - α * L) ^ 2 / 2 * (K 7 + K 9) := by
  norm_num [acousticOuterPrincipal, acousticOuterResidual, acousticOuterJet,
    ScaledAcousticJet.scaledRhs, ScaledAcousticJet.chartDenom, ScaledAcousticJet.angularCoeff,
    ScaledAcousticJet.numerator, ScaledAcousticJet.slope, ScaledAcousticJet.numeratorκ,
    ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGNumerator,
    ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa, ScaledAcousticJet.gradSq,
    ScaledAcousticJet.hessGG,
    ScaledAcousticJet.lapG, Pi.zero_apply]
  ring

/-- The exact physical Hessian tensor on the flat test jet at zero height. -/
theorem acoustic_outer_physical_tensor_flat_eq (α L : ℝ) :
    acousticOuterPhysicalTensor α L 0 (1, 0, 0, 0) =
      !![-2, 1 + 2 * α, 0, 0;
         1 + 2 * α, -(1 + 2 * α) * α, 0, 0;
         0, 0, (1 - α * L) ^ 2 / 2, 0;
         0, 0, 0, (1 - α * L) ^ 2 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [acousticOuterPhysicalTensor, acousticOuterSecondSlot,
      acoustic_outer_principal_flat_eq, Pi.single_apply]
  ring

private theorem flat_frame_normal (B : ℝ) (W : Matrix (Fin 3) (Fin 4) ℝ)
    (i : Fin 4) :
    acousticOuterSectionFrame B 0 W i 0 = Fin.cases B⁻¹ (fun _ => 0) i := by
  refine Fin.cases rfl (fun j => ?_) i
  change -(W j ⬝ᵥ (0 : Fin 4 → ℝ)) / B = 0
  simp

private theorem flat_frame_tangent (B : ℝ) (W : Matrix (Fin 3) (Fin 4) ℝ)
    (i j : Fin 4) :
    acousticOuterSectionFrame B 0 W i j.succ = Fin.cases 0 (fun k => W k j) i := by
  refine Fin.cases rfl (fun k => rfl) i

private theorem flat_graph_principal (scale B b clock : ℝ) (α L : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let W : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of (Fin.cases (clock • finiteGraphE0) (fun i => Fin.cases 0 (X i)))
    let C := scale • acousticOuterSectionTensor (acousticOuterPhysicalTensor α L 0 (1, 0, 0, 0))
      (acousticOuterSectionFrame B 0 W)
    (acousticOuterGraphPrincipal b C).1 = b * (scale * (-2 * B⁻¹ ^ 2)) ∧
    (acousticOuterGraphPrincipal b C).2.1 =
      fun i => b * (scale * (2 * (1 + 2 * α) * B⁻¹ * clock * finiteGraphE0 i)) := by
  intro W C
  let S := acousticOuterSectionFrame B 0 W
  have hS := acoustic_outer_section_tensor_isSymm
    (acoustic_outer_physical_tensor_isSymm α L 0 (1, 0, 0, 0)) S
  have hrow (j : Fin 5) :
      (acousticOuterSectionTensor (acousticOuterPhysicalTensor α L 0 (1, 0, 0, 0)) S)
        0 j = (B⁻¹ * -2) * S 0 j + (B⁻¹ * (1 + 2 * α)) * S 1 j := by
    simp only [acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply, S,
      flat_frame_normal, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [acoustic_outer_physical_tensor_flat_eq]
    simp
  constructor
  · change b * (scale * (acousticOuterSectionTensor _ S) 0 0) = _
    simp only [hrow, S, flat_frame_normal]
    change b * (scale * (B⁻¹ * -2 * B⁻¹ + B⁻¹ * (1 + 2 * α) * 0)) = _
    ring
  · funext i
    change b * (scale * (acousticOuterSectionTensor _ S) 0 i.succ +
      scale * (acousticOuterSectionTensor _ S) i.succ 0) = _
    rw [hS.apply 0 i.succ]
    simp only [hrow, S, flat_frame_tangent]
    change b * (scale * (B⁻¹ * -2 * 0 + B⁻¹ * (1 + 2 * α) * (clock * finiteGraphE0 i)) +
      scale * (B⁻¹ * -2 * 0 + B⁻¹ * (1 + 2 * α) * (clock * finiteGraphE0 i))) = _
    ring

/-- In the upstream flat test the velocity mass has the reversed sign and
the clock coefficient lacks the factor from the physical clock scaling. -/
theorem acoustic_outer_continuation_principal_flat_eq
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (α L : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterGraphPrincipal (mode.b ε d)
      (acousticOuterContinuationTensor mode ε d α L 0 (1, 0, 0, 0) 0 X)
    P.1 = (match mode with | .transition => -(ε ^ 2)⁻¹ | .outgoing => -1) ∧
    P.2.1 = fun i => -(1 + 2 * α) * d * finiteGraphE0 i := by
  dsimp only
  obtain ⟨hA, hT⟩ := flat_graph_principal (mode.residualScale ε d) (mode.heightRate ε d)
    (mode.b ε d) 1 α L X
  have hframe : (1 : ℝ) • finiteGraphE0 = finiteGraphE0 := one_smul _ _
  simp only [hframe] at hA hT
  change _ = _ ∧ _ = _
  rw [show (acousticOuterGraphPrincipal (mode.b ε d)
      (acousticOuterContinuationTensor mode ε d α L 0 (1, 0, 0, 0) 0 X)).1 = _ from hA,
    show (acousticOuterGraphPrincipal (mode.b ε d)
      (acousticOuterContinuationTensor mode ε d α L 0 (1, 0, 0, 0) 0 X)).2.1 = _ from hT]
  constructor
  · cases mode <;>
      simp only [FiniteGraphNormalization.residualScale, FiniteGraphNormalization.heightRate,
        FiniteGraphNormalization.b] <;>
      field_simp [hε, hd]
  · funext i
    cases mode <;>
      simp only [FiniteGraphNormalization.residualScale, FiniteGraphNormalization.heightRate,
        FiniteGraphNormalization.b] <;>
      field_simp [hε, hd]

/-- Corrected mass and transport at the flat section. The transport multiplier
is exactly the leading one when the finite-power parameter is zero. -/
theorem acoustic_outer_signed_principal_flat_eq
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (α L : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterSignedPrincipal mode ε d α L 0 (1, 0, 0, 0) 0 X
    P.1 = (match mode with | .transition => (ε ^ 2)⁻¹ | .outgoing => 1) ∧
    P.2.1 = fun i => (1 + 2 * α) * (d / ε) * finiteGraphE0 i := by
  dsimp only [acousticOuterSignedPrincipal, acousticOuterSignedTensor, acousticOuterSignedFrame]
  obtain ⟨hA, hT⟩ := flat_graph_principal (mode.signedResidualScale ε d)
    (mode.heightRate ε d) (mode.b ε d) ε⁻¹ α L X
  rw [hA, hT]
  constructor
  · cases mode <;>
      simp only [FiniteGraphNormalization.signedResidualScale, FiniteGraphNormalization.heightRate,
        FiniteGraphNormalization.b] <;>
      field_simp [hε, hd]
  · funext i
    cases mode <;>
      simp only [FiniteGraphNormalization.signedResidualScale, FiniteGraphNormalization.heightRate,
        FiniteGraphNormalization.b] <;>
      field_simp [hε, hd]

/-- The shifted graph operator has these scalar coefficients once the potential
equation is used. The ordered spatial Hessian remains in the formula. -/
theorem acoustic_outer_signed_graph_scalar_eq
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (hb : ev b ≠ 0) (hmode : ev b = mode.b ε d)
    (ht : Dₜ h = b * u) (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R)) :
    let W : Fin 5 → Derivation ℝ R R := Fin.cases Dₜ Y
    let C := acousticOuterSignedTensor mode ε d α L κ p YB X
    let D := acousticOuterSignedFirst mode ε d α L κ δ p H YB X Γ
    let P := acousticOuterSignedPrincipal mode ε d α L κ p YB X
    let Q := acousticOuterSignedLower mode ε d α L κ δ γ p H YB
      (fun i => ev (Y i b)) (ev (Dₜ b)) X Γ
    (∑ i, ∑ j, C i j * ev (W i (W j h))) +
      (∑ i, (D i - (ε * γ) * (C i 1 + C 1 i)) * ev (W i h)) +
      (0 - (ε * γ) * D 1 + (ε * γ) ^ 2 * C 1 1) * ev h =
      P.1 * ev (Dₜ u) + P.2.1 ⬝ᵥ (fun i => ev (Y i u)) -
        ev b * finiteGraphContract P.2.2 (Matrix.of fun i j => ev (Y i (Y j h))) +
        Q.1 * ev u + Q.2.1 ⬝ᵥ (fun i => ev (Y i h)) + Q.2.2 * ev h := by
  dsimp only [acousticOuterSignedPrincipal, acousticOuterSignedLower]
  rw [← hmode]
  exact acoustic_outer_graph_scalar_eq ev Dₜ Y b u h hb ht htY _ _ 0 (ε * γ)

/-- The physical trial source converted to the signed differential of the
normalized residual. The comparison source has its own sign from subtraction. -/
@[expose] noncomputable def acousticOuterSignedTrialSource
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet) (F : ℝ) : ℝ :=
  (mode.signedResidualScale ε d / 2) *
    (α * acousticOuterNumerator α L κ p / acousticOuterSlope α p) * F

/-- The shifted trial source identity for a path whose amplitude is the
physical potential variation of the chosen interval. -/
theorem acoustic_outer_signed_trial_source_eq
    (mode : FiniteGraphNormalization) {α L δ γ ε d : ℝ} (hε : ε ≠ 0)
    {G V : ℝ × ℝ × Space → ℝ} {z : ℝ × Space} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let ψ := outerSimilarityGraph α L G
    let u : ℝ × Space → ℝ := fun y => V (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2,
      (sphereNormalize y.2 : Space))
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ℝ × ℝ × Space) => G x +
      s * ((2 * mode.potentialVariationScale ε) / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (P s) z.1 κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i))
      trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i))
        trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P s) q ∧
      0 < phaseGraphSlope α (P s) q ∧ 0 < phaseGraphMetricNumerator α L (P s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : (ℝ × Space) × ℝ => ψ w.1) (z, 0) = 0 →
    mode.signedResidualMultiplier ε d * (acousticOuterPrincipal α L κ (p 0) K +
      fderiv ℝ (fun b => acousticOuterResidual α L κ δ b (H 0)) (p 0) v) =
      acousticOuterSignedTrialSource mode ε d α L κ (p 0)
        (graphTrialShiftedPhaseLinearization α δ γ ψ u z) := by
  intro ψ u κ ang q P j p H hψ hu hs hm hd hnear hp hH hzero
  let σ := mode.potentialVariationScale ε
  have hσ : σ ≠ 0 := by
    cases mode with
    | transition => exact pow_ne_zero 4 hε
    | outgoing => exact neg_ne_zero.mpr hε
  have hh := graphTrialShiftedPhaseLinearization_outer_source (δ := δ) (γ := γ) (ε := 2 * σ) (d := 1)
    (G := G) (V := V) (v := v) (K := K) he hα hL hLam₁ hy hψ hu hs hm hd hnear hp hH hzero
  let D := acousticOuterPrincipal α L κ (p 0) K +
    fderiv ℝ (fun b => acousticOuterResidual α L κ δ b (H 0)) (p 0) v
  let N := α * acousticOuterNumerator α L κ (p 0) / acousticOuterSlope α (p 0)
  let F := graphTrialShiftedPhaseLinearization α δ γ ψ u z
  change 1 * (2 * σ) * D = (1 * (2 * σ) ^ 2 / 4) * N * F at hh
  have hD : D = (σ / 2) * N * F := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hσ)
    calc
      (2 * σ) * D = 1 * (2 * σ) * D := by rw [one_mul]
      _ = (1 * (2 * σ) ^ 2 / 4) * N * F := hh
      _ = (2 * σ) * (σ / 2 * N * F) := by ring
  change mode.signedResidualMultiplier ε d * D = (mode.signedResidualScale ε d / 2) * N * F
  rw [hD, ← mode.signed_residual_scale_eq hε d]
  ring

/-- The first-jet coefficient for exact finite subtraction is the averaged
differential along the segment with the comparison Hessian held fixed. -/
@[expose] noncomputable def acousticOuterFirstSecant (α L κ δ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet) :
    AcousticOuterFirstJet →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1,
    fderiv ℝ (fun q => acousticOuterResidual α L κ δ q Hv) (AffineMap.lineMap pv p s)

private theorem outer_residual_first_contDiffAt (α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (hN : acousticOuterNumerator α L κ p ≠ 0) (hw : acousticOuterSlope α p ≠ 0) :
    ContDiffAt ℝ 1 (fun q => acousticOuterResidual α L κ δ q H) p := by
  have hN₂ : 2 * acousticOuterNumerator α L κ p ≠ 0 := mul_ne_zero two_ne_zero hN
  have hw₂ := pow_ne_zero 2 hw
  simp only [acousticOuterResidual, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator,
    ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa,
    ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, ScaledAcousticJet.numerator,
    ScaledAcousticJet.slope, ScaledAcousticJet.gradSq, acousticOuterJet]
  fun_prop (disch := first | assumption | exact hN | exact hN₂ | exact hw | exact hw₂)

/-- The averaged first derivative recovers the exact first-jet difference on
every segment with a nonzero metric numerator and slope. -/
theorem acoustic_outer_first_secant_apply (α L κ δ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    acousticOuterFirstSecant α L κ δ p pv Hv (p - pv) =
      acousticOuterResidual α L κ δ p Hv - acousticOuterResidual α L κ δ pv Hv := by
  let f := fun q => acousticOuterResidual α L κ δ q Hv
  let Lp := AffineMap.lineMap (k := ℝ) pv p
  have hs (s : ℝ) (h : s ∈ Set.uIcc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 f (Lp s) := by
    rw [Set.uIcc_of_le zero_le_one] at h
    exact outer_residual_first_contDiffAt α L κ δ _ Hv (hN s h) (hw s h)
  have hcont : ContinuousOn (fun s => fderiv ℝ f (Lp s)) (Set.uIcc (0 : ℝ) 1) :=
    fun s h => ((hs s h).continuousAt_fderiv one_ne_zero).comp
      (AffineMap.hasDerivAt_lineMap (a := pv) (b := p) (x := s)).continuousAt
      |>.continuousWithinAt
  have hderiv (s : ℝ) (h : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (Lp t)) (fderiv ℝ f (Lp s) (p - pv)) s :=
    ((hs s h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (AffineMap.hasDerivAt_lineMap (a := pv) (b := p) (x := s))
  change (∫ s in (0 : ℝ)..1, fderiv ℝ f (Lp s)) (p - pv) = _
  rw [ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable (p - pv),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.clm_apply continuousOn_const).intervalIntegrable]
  simp [Lp, f]

/-- In finite subtraction the actual Hessian coefficient and the comparison
first-jet secant carry the same signed scale when applied to normalized jets. -/
theorem acoustic_outer_signed_residual_sub_secant
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (d α L κ δ : ℝ) (p pv q : AcousticOuterFirstJet) (Hv K : AcousticOuterSecondJet)
    (hp : p - pv = mode.potentialVariationScale ε • q)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    mode.signedResidualMultiplier ε d *
        (acousticOuterResidual α L κ δ p (Hv + mode.potentialVariationScale ε • K) -
          acousticOuterResidual α L κ δ pv Hv) =
      mode.signedResidualScale ε d *
        (acousticOuterPrincipal α L κ p K + acousticOuterFirstSecant α L κ δ p pv Hv q) := by
  rw [acoustic_outer_signed_residual_sub mode hε, ← acoustic_outer_first_secant_apply _ _ _ _ _ _ _ hN hw,
    hp, map_smul, smul_eq_mul, ← mode.signed_residual_scale_eq hε d]
  ring

/-- If the two local rotations have coordinate rows `Q` in the physical
orthonormal frame, the rows of the inverse express that frame in the rotations. -/
theorem acoustic_outer_two_rotation_chart_reconstruct
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : IsUnit Q.det) (v : Fin 2 → ℝ) :
    Q⁻¹ *ᵥ (Q *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]

/-- The two-rotation chart yields zero Hessian coefficient on the unused direction. -/
theorem acoustic_outer_signed_tensor_two_rotation_last
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 5) :
    acousticOuterSignedTensor mode ε d α L κ p YB (acousticOuterTwoRotationCoordinates X)
        i (Fin.last 4) = 0 ∧
      acousticOuterSignedTensor mode ε d α L κ p YB (acousticOuterTwoRotationCoordinates X)
        (Fin.last 4) i = 0 := by
  let S := acousticOuterSignedFrame mode ε d YB (acousticOuterTwoRotationCoordinates X)
  have hS := acoustic_outer_section_tensor_isSymm
    (acoustic_outer_physical_tensor_isSymm α L κ p) S
  have hcol : acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ p) S i (Fin.last 4) = 0 := by
    simp only [acousticOuterSectionTensor, Matrix.mul_apply, S,
      acoustic_outer_signed_frame_two_rotation_last, mul_zero, Finset.sum_const_zero]
  change mode.signedResidualScale ε d •
      acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ p) S i (Fin.last 4) = 0 ∧
    mode.signedResidualScale ε d •
      acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ p) S (Fin.last 4) i = 0
  constructor
  · rw [hcol, smul_zero]
  · rw [hS.apply i (Fin.last 4), hcol, smul_zero]

/-- First coefficient for exact subtraction in the corrected frame. The
connection is contracted with the actual principal tensor and the coefficient
of the first jet is averaged at the comparison Hessian. -/
@[expose] noncomputable def acousticOuterSignedSecantFirst
    (mode : FiniteGraphNormalization) (ε d α L κ δ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) : Fin 5 → ℝ :=
  let S := acousticOuterSignedFrame mode ε d YB X
  let D := acousticOuterFirstSecant α L κ δ p pv Hv
  mode.signedResidualScale ε d • acousticOuterSectionFirst (acousticOuterPhysicalTensor α L κ p)
    ![D (2, 0, 0, 0), D (0, 1, 0, 0), D (0, 0, 1, 0), D (0, 0, 0, 1)] S Γ

/-- Lower coefficients of the finite comparison equation after using
the potential identity and conjugating by the physical shift. -/
@[expose] noncomputable def acousticOuterSignedSecantLower
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB Yb : Fin 4 → ℝ) (bt : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) : ℝ × (Fin 4 → ℝ) × ℝ :=
  acousticOuterGraphLower (mode.b ε d) bt Yb (acousticOuterSignedTensor mode ε d α L κ p YB X)
    (acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB X Γ) 0 (ε * γ)

private theorem outer_first_clm_eq_dot (D : AcousticOuterFirstJet →L[ℝ] ℝ) (v : Fin 4 → ℝ) :
    D (2 * v 0, v 1, v 2, v 3) =
      ![D (2, 0, 0, 0), D (0, 1, 0, 0), D (0, 0, 1, 0), D (0, 0, 0, 1)] ⬝ᵥ v := by
  have he : (2 * v 0, v 1, v 2, v 3) =
      v 0 • ((2, 0, 0, 0) : AcousticOuterFirstJet) + v 1 • (0, 1, 0, 0) +
        v 2 • (0, 0, 1, 0) + v 3 • (0, 0, 0, 1) := by
    simp [smul_eq_mul, mul_comm]
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul, dotProduct, Fin.sum_univ_four]
  change _ = D (2, 0, 0, 0) * v 0 + D (0, 1, 0, 0) * v 1 +
    D (0, 0, 1, 0) * v 2 + D (0, 0, 0, 1) * v 3
  ring

/-- Exact finite subtraction in the corrected frame, with both the principal
and first-order terms derived from the physical residual. -/
theorem acoustic_outer_signed_secant_section_eq
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (d α L κ δ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    let S := acousticOuterSignedFrame mode ε d YB X
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v
    let w := S *ᵥ v
    p - pv = mode.potentialVariationScale ε • ((2 * w 0, w 1, w 2, w 3) : AcousticOuterFirstJet) →
    K.IsSymm →
    mode.signedResidualMultiplier ε d *
        (acousticOuterResidual α L κ δ p (Hv + mode.potentialVariationScale ε •
          ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3]) -
          acousticOuterResidual α L κ δ pv Hv) =
      Matrix.trace (acousticOuterSignedTensor mode ε d α L κ p YB X * Jᵀ) +
        acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB X Γ ⬝ᵥ v := by
  intro S K w hp hs
  rw [acoustic_outer_signed_residual_sub_secant mode hε d α L κ δ p pv _ Hv _ hp hN hw,
    acoustic_outer_principal_eq_contract _ _ _ _ _ hs, outer_first_clm_eq_dot]
  let C := acousticOuterPhysicalTensor α L κ p
  have hadd (K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ) :
      finiteGraphContract C (K₁ + K₂) = finiteGraphContract C K₁ + finiteGraphContract C K₂ := by
    simp only [finiteGraphContract, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  dsimp only [K, w]
  rw [hadd, acoustic_outer_section_contract, add_right_comm, add_assoc,
    acoustic_outer_section_first_eq_dot]
  rw [acousticOuterSignedTensor, acousticOuterSignedSecantFirst, Matrix.smul_mul,
    Matrix.trace_smul, smul_dotProduct]
  exact mul_add _ _ _

/-- The lower matrix of the finite comparison equation uses the signed
secant coefficient at the comparison Hessian. -/
@[expose] noncomputable def acousticOuterSignedSecantLowerMatrix
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB Yb : Fin 4 → ℝ) (bt : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let b := mode.b ε d
  let η := mode.eta ε
  let (A, T, M) := acousticOuterSignedPrincipal mode ε d α L κ p YB X
  let (c, e, z) := acousticOuterSignedSecantLower mode ε d α L κ δ γ p pv Hv YB Yb bt X Γ
  finiteGraphLowerMatrix ε η A b c z e Yb (finiteGraphModifiedMatrix ε η A b T M)

/-- The local chart retains both rotational coefficients in each physical
angular row of the fixed-height frame. -/
theorem acoustic_outer_signed_frame_two_rotation_tangent
    (mode : FiniteGraphNormalization) (ε d : ℝ) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    acousticOuterSignedFrame mode ε d YB (acousticOuterTwoRotationCoordinates X)
        i.succ.succ j.castSucc.succ.succ = X i j := by
  change acousticOuterTwoRotationCoordinates X i j.castSucc = X i j
  exact acoustic_outer_two_rotation_coordinates_castSucc X i j

/-- At fixed height the normal correction in an angular row uses exactly the
two local rotation derivatives of the height. -/
theorem acoustic_outer_signed_frame_two_rotation_normal
    (mode : FiniteGraphNormalization) (ε d : ℝ) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    acousticOuterSignedFrame mode ε d YB (acousticOuterTwoRotationCoordinates X)
        i.succ.succ 0 =
      -(∑ j : Fin 2, X i j * YB j.castSucc.succ) / mode.heightRate ε d := by
  change -(Fin.cases 0 (acousticOuterTwoRotationCoordinates X i) ⬝ᵥ YB) /
      mode.heightRate ε d = _
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  have h₂ : (0 : Fin 1).succ.succ = Fin.last 2 := rfl
  have h₀ : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h₁ : (0 : Fin 1).succ.castSucc = (0 : Fin 2).succ := rfl
  have hz : acousticOuterTwoRotationCoordinates X i (Fin.last 2) = 0 := by
    change Fin.lastCases (motive := fun _ => ℝ) 0 (X i) (Fin.last 2) = 0
    rw [Fin.lastCases_last]
  have ha := acoustic_outer_two_rotation_coordinates_castSucc X i 0
  have hb := acoustic_outer_two_rotation_coordinates_castSucc X i (0 : Fin 1).succ
  rw [h₀] at ha
  rw [h₁] at hb
  simp only [h₂, hz, zero_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ha, hb, h₀, h₁]

end NLW

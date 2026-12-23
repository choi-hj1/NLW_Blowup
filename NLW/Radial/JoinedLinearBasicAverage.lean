module

public import NLW.Radial.JoinedLinearBasicLarge
public import NLW.Radial.PrincipalSmallUnit

import all NLW.Radial.PrincipalSmallFull
import all NLW.Radial.PrincipalSmallUnit
import all NLW.Radial.PrincipalSmallFamily
import all NLW.Radial.PrincipalSmallRotation
import NLW.Radial.PrincipalSmallKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average of the joined operator and its conjugation by the weight

Proposition 5.7, step 1 of the proof, and Lemma B.1(iii). On `L²` of the extended outer interval the
average `Π_τ` is a symmetric contraction which commutes with `∂ₓ`, `∂_Ω` and the scaled rotations.
Its conjugation by `√ρ` differs from it by an operator which is bounded by the logarithmic gradient
of `ρ`, also after one derivative `∂ₓ` of the argument. The bounds are uniform in the width.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

variable (k : AcousticAverageProfile) {S τ : ℝ} (Ω : ℝ × ℝ) {ν : Measure SmallVector}
  [IsProbabilityMeasure ν]

private theorem weight_one (u : Lp ℝ 2 (smallLineMeasure S)) :
    smallWeightMul S (ρ := fun _ => 1) continuous_const (fun _ => one_pos) u = u ∧
      smallWeightInv S (ρ := fun _ => 1) continuous_const (fun _ => one_pos) u = u := by
  constructor
  · apply Lp.ext
    filter_upwards [smallWeightMul_ae (ρ := fun _ => 1) continuous_const (fun _ => one_pos) u]
      with z hz
    rw [hz, Real.sqrt_one, one_mul]
  · apply Lp.ext
    filter_upwards [smallWeightInv_ae (ρ := fun _ => 1) continuous_const (fun _ => one_pos) u]
      with z hz
    rw [hz, Real.sqrt_one, inv_one, one_mul]

/-- The logarithmic gradient of the weight one vanishes. -/
theorem norm_outerLogWeightGradient_one_le (y : UnitSphere) :
    ‖outerLogWeightGradient S (fun _ : Space => (1 : ℝ)) y‖ ≤ 1 / 3 := by
  have h : outerLogWeightGradient S (fun _ : Space => (1 : ℝ)) y = 0 := by
    apply PiLp.ext
    intro ij
    simp [outerLogWeightGradient, outerRotationGradient, scaledAngularWord, angularDerivative]
  rw [h, norm_zero]
  norm_num

/-- The geometry of the outer interval with the weight one. -/
@[expose] noncomputable def joinedBasicGeometry (S : ℝ) (Ω : ℝ × ℝ) :
    SmallGeometry SmallDirection SmallLine (smallLineMeasure S) :=
  smallOuterGeometry S Ω (ρ := fun _ => 1) contDiff_const (fun _ => one_pos)
    norm_outerLogWeightGradient_one_le

/-- With the weight one the derivatives need no correction. -/
theorem joinedBasicGeometry_deriv (i : SmallDirection) (u u' : Lp ℝ 2 (smallLineMeasure S)) :
    (joinedBasicGeometry S Ω).frame.deriv i u u' ↔
      flowDeriv (smallOuterFlow S Ω i).lpFlow 0 u u' := by
  have h : (joinedBasicGeometry S Ω).frame.weight i = 0 := by
    ext1 u
    apply Lp.ext
    filter_upwards [smallMul_ae ((joinedBasicGeometry S Ω).bounded i) u, Lp.coeFn_zero ℝ 2
      (smallLineMeasure S)] with z h₁ h₂
    change smallMul _ ((joinedBasicGeometry S Ω).bounded i) u z = (0 : Lp ℝ 2 (smallLineMeasure S)) z
    rw [h₁, h₂]
    have h₃ : (joinedBasicGeometry S Ω).logDeriv i z = 0 := by
      rcases i with _ | _ | l
      · rfl
      · rfl
      · change (2 * (1 : ℝ))⁻¹ * scaledAngularWord S [(l, l + 1)] (fun _ : Space => (1 : ℝ)) _ = 0
        simp [scaledAngularWord, angularDerivative]
    rw [h₃, zero_mul]
    rfl
  change flowDeriv _ ((joinedBasicGeometry S Ω).frame.weight i) u u' ↔ _
  rw [h]
  rfl

/-- The average of the joined operator is a regularizer for the weight one. -/
theorem smallRegularizer_unitAverage (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) :
    SmallRegularizer (joinedBasicGeometry S Ω).frame (fun j => (smallUnitFlow S j).lpFlow)
      {none, some none} (smallUnitConstant k Ω) (smallUnitAverage k S τ ν)
      (smallUnitAverage k S τ ν) := by
  have h := smallRegularizer_unit (S := S) k Ω (ρ := fun _ => 1) continuous_const
    (fun _ => one_pos) contDiff_const norm_outerLogWeightGradient_one_le hν hτ
  have h₁ : smallUnitWeighted k S τ ν (ρ := fun _ => 1) continuous_const (fun _ => one_pos) =
      smallUnitAverage k S τ ν := by
    ext1 u
    change smallWeightMul S (ρ := fun _ => 1) continuous_const (fun _ => one_pos)
      (smallUnitAverage k S τ ν (smallWeightInv S (ρ := fun _ => 1) continuous_const
        (fun _ => one_pos) u)) = _
    rw [(weight_one u).2, (weight_one _).1]
  have h₂ : smallUnitAdjoint k S τ ν (ρ := fun _ => 1) continuous_const (fun _ => one_pos) =
      smallUnitAverage k S τ ν := by
    ext1 u
    change smallWeightInv S (ρ := fun _ => 1) continuous_const (fun _ => one_pos)
      (smallUnitAverage k S τ ν (smallWeightMul S (ρ := fun _ => 1) continuous_const
        (fun _ => one_pos) u)) = _
    rw [(weight_one u).1, (weight_one _).2]
  rwa [h₁, h₂] at h

theorem norm_smallUnitAverage_apply_le (u : Lp ℝ 2 (smallLineMeasure S)) :
    ‖smallUnitAverage k S τ ν u‖ ≤ ‖u‖ := by
  have hR : ‖smallRotationMean S 0 τ ν u‖ ≤ ‖u‖ := by
    have h := norm_smallFamilyAverage_sub_le (ν := ν) (continuous_smallRotationMember S 0 τ)
      (ContinuousLinearMap.id ℝ _) 0 u u (C := ‖u‖) fun v =>
        (congrArg norm (sub_zero (smallRotationMember S 0 τ v u))).trans_le
          ((smallRotationMember S 0 τ v).norm_map u).le
    exact (congrArg norm (sub_zero (smallRotationMean S 0 τ ν u))).symm.trans_le h
  have h₁ := AcousticTranslationFlow.norm_average_apply_le (smallUnitFlow S (Sum.inl 1)).lpFlow k τ
    (smallRotationMean S 0 τ ν u)
  have h₂ := AcousticTranslationFlow.norm_average_apply_le (smallUnitFlow S (Sum.inl 0)).lpFlow k τ
    ((smallUnitFlow S (Sum.inl 1)).lpFlow.average k τ (smallRotationMean S 0 τ ν u))
  exact (AcousticTranslationFlow.norm_average_apply_le (smallOuterFlow S 0 none).lpFlow k τ _).trans
    (h₂.trans (h₁.trans hR))

/-- Proposition 5.7, step 1 of the proof: on `L²` the average is a symmetric contraction which
commutes with `∂ₓ`, `∂_Ω` and the scaled rotations. -/
theorem joinedBasicAverage_unit (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) (i : SmallDirection) :
    JoinedBasicAverage (flowDeriv (smallOuterFlow S Ω i).lpFlow 0) (smallUnitAverage k S τ ν) := by
  have h := smallRegularizer_unitAverage (S := S) k Ω hν hτ
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_, h.adj, fun u u' hu => ?_⟩
  · rw [one_mul]
    exact norm_smallUnitAverage_apply_le k u
  · exact (joinedBasicGeometry_deriv Ω i _ _).1
      (h.deriv i u u' ((joinedBasicGeometry_deriv Ω i u u').2 hu))

section Difference

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y) {Λ : ℝ}

/-- The change of the average over the rotations by the conjugation with `√ρ`. -/
private theorem norm_rotation_difference_le (hρ' : ContDiff ℝ ∞ ρ)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) (hτ : 3 * Λ * |τ| ≤ 1)
    (u : Lp ℝ 2 (smallLineMeasure S)) :
    ‖smallWeightMul S hρ hpos (smallRotationMean S 0 τ ν (smallWeightInv S hρ hpos u)) -
      smallRotationMean S 0 τ ν u‖ ≤ 6 * Λ * |τ| * ‖u‖ := by
  have h := norm_smallFamilyAverage_sub_le (ν := ν) (continuous_smallRotationMember S 0 τ)
    (smallWeightMul S hρ hpos) (ContinuousLinearMap.id ℝ _) (smallWeightInv S hρ hpos u) u
    (C := 6 * Λ * |τ| * ‖u‖) fun v => ?_
  · exact h
  let T := (smallAuxFlow S 0 (some v)).lpFlow.act τ
  change ‖smallWeightMul S hρ hpos (T (smallWeightInv S hρ hpos u)) - T u‖ ≤ _
  have hc : ∀ᵐ z ∂smallLineMeasure S,
      ‖(smallWeightMul S hρ hpos (T (smallWeightInv S hρ hpos u)) - T u :
        Lp ℝ 2 (smallLineMeasure S)) z‖ ≤ 6 * Λ * |τ| * ‖T u z‖ := by
    let φ := smallAuxFlow S 0 (some v)
    filter_upwards [Lp.coeFn_sub (smallWeightMul S hρ hpos (T (smallWeightInv S hρ hpos u))) (T u),
      smallWeightMul_ae hρ hpos (T (smallWeightInv S hρ hpos u)),
      φ.lpFlow_ae τ (smallWeightInv S hρ hpos u), φ.lpFlow_ae τ u,
      (φ.measurePreserving τ).quasiMeasurePreserving.ae_eq_comp (smallWeightInv_ae hρ hpos u)]
      with z h₁ h₂ h₃ h₄ h₅
    have h₆ : smallWeightInv S hρ hpos u (φ.map τ z) =
        (Real.sqrt (ρ (φ.map τ z).2.2))⁻¹ * u (φ.map τ z) := h₅
    rw [h₁, Pi.sub_apply, h₂, h₃, h₆, ← h₄]
    have h₇ := (abs_smallDensity_ratio_sub_le (S := S) hρ' hpos hΛ hτ v z.2.2).1
    have h₈ : Real.sqrt (ρ z.2.2) * ((Real.sqrt (ρ (φ.map τ z).2.2))⁻¹ * φ.lpFlow.act τ u z) -
        T u z = (Real.sqrt (ρ z.2.2) * (Real.sqrt (ρ ((smallExpFlow S v).map τ z.2.2)))⁻¹ - 1) *
          T u z := by
      change _ - φ.lpFlow.act τ u z = _ * φ.lpFlow.act τ u z
      rw [sub_mul, one_mul, mul_assoc]
      rfl
    rw [h₈, norm_mul]
    exact mul_le_mul_of_nonneg_right h₇ (norm_nonneg _)
  exact (Lp.norm_le_mul_norm_of_ae_le_mul hc).trans_eq (by rw [T.norm_map])

/-- An average along a flow commutes with a bounded operator which commutes with the flow. -/
private theorem average_comm (T : AcousticTranslationFlow (Lp ℝ 2 (smallLineMeasure S)))
    {B : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)}
    (hB : ∀ t u, T.act t (B u) = B (T.act t u)) (u : Lp ℝ 2 (smallLineMeasure S)) :
    T.average k τ (B u) = B (T.average k τ u) := by
  have h := norm_average_comm_le (k := k) (smallLip_zero_of_comm hB) le_rfl τ u
  rw [zero_mul, zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- Proposition 5.7, step 1 of the proof: the conjugation of the average by `√ρ` changes it by an
operator of the size of the logarithmic gradient `Λ` of `ρ`, also after one derivative `∂ₓ` of the
argument. The bounds are uniform in the width, with zero included. -/
theorem norm_smallUnitWeighted_sub_le (hν : SmallRotationLaw ν) (hρ' : ContDiff ℝ ∞ ρ)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hτ : 3 * Λ * |τ| ≤ 1) :
    (∀ u, ‖smallUnitWeighted k S τ ν hρ hpos u - smallUnitAverage k S τ ν u‖ ≤
      6 * Λ * |τ| * ‖u‖) ∧
    ∀ ⦃u u' : Lp ℝ 2 (smallLineMeasure S)⦄, flowDeriv (smallOuterFlow S Ω none).lpFlow 0 u u' →
      ‖smallUnitWeighted k S τ ν hρ hpos u' - smallUnitAverage k S τ ν u'‖ ≤
        6 * Λ * k.radialDerivativeMass * ‖u‖ := by
  let X := (smallOuterFlow S 0 none).lpFlow
  let T₀ := (smallUnitFlow S (Sum.inl 0)).lpFlow
  let T₁ := (smallUnitFlow S (Sum.inl 1)).lpFlow
  let R := smallRotationMean S 0 τ ν
  let W := smallWeightMul S hρ hpos
  let W' := smallWeightInv S hρ hpos
  let D := W.comp (R.comp W') - R
  have hD (u) : ‖D u‖ ≤ 6 * Λ * |τ| * ‖u‖ := norm_rotation_difference_le hρ hpos hρ' hΛ hτ u
  have hsplit (u) : smallUnitWeighted k S τ ν hρ hpos u - smallUnitAverage k S τ ν u =
      X.average k τ (T₀.average k τ (T₁.average k τ (D u))) := by
    rw [(unit_eq k hρ hpos).1]
    change X.average k τ (T₀.average k τ (T₁.average k τ (W (R (W' u))))) -
      X.average k τ (T₀.average k τ (T₁.average k τ (R u))) = _
    rw [← map_sub, ← map_sub, ← map_sub]
    rfl
  have hle (u) : ‖T₀.average k τ (T₁.average k τ (D u))‖ ≤ 6 * Λ * |τ| * ‖u‖ :=
    (AcousticTranslationFlow.norm_average_apply_le _ k τ _).trans
      ((AcousticTranslationFlow.norm_average_apply_le _ k τ _).trans (hD u))
  refine ⟨fun u => ?_, fun u u' hu => ?_⟩
  · rw [hsplit]
    exact (AcousticTranslationFlow.norm_average_apply_le _ k τ _).trans (hle u)
  · have hX₀ (s t : ℝ) (w) : X.act s (T₀.act t w) = T₀.act t (X.act s w) :=
      SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t w
    have hX₁ (s t : ℝ) (w) : X.act s (T₁.act t w) = T₁.act t (X.act s w) :=
      SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t w
    have hXD (s : ℝ) (w) : X.act s (D w) = D (X.act s w) := by
      have h₁ := weight_flow hρ hpos (smallOuterFlow S 0 none) (fun _ _ => rfl) s
      have h₂ (w) : X.act s (R w) = R (X.act s w) :=
        smallRotationMean_flow (Ω' := 0) (τ := τ) hν 0 none s w
      change X.act s (W (R (W' w)) - R w) = W (R (W' (X.act s w))) - R (X.act s w)
      rw [map_sub, h₂]
      exact congrArg (· - _) ((h₁ _).1.trans (congrArg W ((h₂ _).trans (congrArg R (h₁ w).2))))
    let B := (T₀.average k τ).comp ((T₁.average k τ).comp D)
    have hB (s : ℝ) (w) : X.act s (B w) = B (X.act s w) := by
      have h₀ (w) := average_comm k (τ := τ) T₀ (B := (X.act s).toContinuousLinearMap)
        (fun t u => (hX₀ s t u).symm) w
      have h₁ (w) := average_comm k (τ := τ) T₁ (B := (X.act s).toContinuousLinearMap)
        (fun t u => (hX₁ s t u).symm) w
      change X.act s (T₀.average k τ (T₁.average k τ (D w))) =
        T₀.average k τ (T₁.average k τ (D (X.act s w)))
      rw [← hXD]
      exact ((h₀ _).trans (congrArg _ rfl)).symm.trans (congrArg _ (h₁ _).symm)
    rw [hsplit]
    change ‖X.average k τ (B u')‖ ≤ _
    rw [average_comm k X hB]
    rcases eq_or_ne τ 0 with rfl | hτ₀
    · refine (hle _).trans ?_
      rw [abs_zero, mul_zero, zero_mul]
      have := k.radialDerivativeMass_nonneg
      positivity
    · have hu' : HasDerivAt (fun t => X.act t u) u' 0 := by
        have h : HasDerivAt (fun t => X.act t u)
          (u' + (0 : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)) u) 0 := hu
        rwa [show (0 : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)) u = 0
          from rfl, add_zero] at h
      refine (hle _).trans ((mul_le_mul_of_nonneg_left (norm_average_deriv_le (k := k) hτ₀ hu')
        (by positivity)).trans_eq ?_)
      field_simp [abs_ne_zero.2 hτ₀]

end Difference

end NLW

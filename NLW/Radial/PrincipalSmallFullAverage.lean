module

public import NLW.Radial.PrincipalSmallFull
import all NLW.Radial.PrincipalSmallFull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conjugated full average is a regularizer

Section 5.4, (5.36) and (5.38), and Lemma B.1(iii). The average `Π_τ` on the outer interval is the
product of the averages along `∂ₓ`, along `∂_Ω`, along a second velocity `Ω'` of the torus, and over
the rotations with vectors `τ v / S`. On fields multiplied by `√ρ` it becomes `√ρ Π_τ (1 / √ρ)`.
Assume that the law of `v` is rotation invariant (`SmallRotationLaw`), that `ρ` is smooth and
positive with logarithmic gradient at most `1 / 3`, and that `|τ| ≤ 1`. Then `(1 / √ρ) Π_τ √ρ` is
the adjoint, and these two operators have all the properties used in the pairings, with a constant
depending on the profile only. For a kernel of width `τ τ₁` in the second direction the velocity
`Ω'` contains the factor `τ₁`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

variable (k : AcousticAverageProfile) (S : ℝ) (Ω Ω' : ℝ × ℝ) (τ : ℝ) (ν : Measure SmallVector)
  [IsProbabilityMeasure ν]

/-- The full average `Π_τ` on the extended outer interval. -/
@[expose] noncomputable def smallFullAverage :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  ((smallOuterFlow S Ω none).lpFlow.average k τ).comp
    (((smallOuterFlow S Ω (some none)).lpFlow.average k τ).comp
      (((smallAuxFlow S Ω' none).lpFlow.average k τ).comp (smallRotationMean S Ω' τ ν)))

/-- At width zero the full average is the identity. -/
theorem smallFullAverage_zero : smallFullAverage k S Ω Ω' 0 ν = ContinuousLinearMap.id ℝ _ := by
  have h : smallRotationMean S Ω' 0 ν = ContinuousLinearMap.id ℝ _ := by
    ext1 u
    change ∫ v, (smallAuxFlow S Ω' (some v)).lpFlow.act 0 u ∂ν = u
    simp only [AcousticTranslationFlow.act_zero]
    rw [integral_const, probReal_univ, one_smul]
  unfold smallFullAverage
  rw [average_width_zero, average_width_zero, average_width_zero, h]
  rfl

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

/-- The full average on fields multiplied by `√ρ`. -/
@[expose] noncomputable def smallWeightedAverage :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightMul S hρ hpos).comp
    ((smallFullAverage k S Ω Ω' τ ν).comp (smallWeightInv S hρ hpos))

/-- The conjugate `(1 / √ρ) Π_τ √ρ` with the reverse weights. It is the adjoint of
`smallWeightedAverage` when `ν` satisfies `SmallRotationLaw`, `ρ` is smooth with logarithmic
gradient at most `1 / 3` and `|τ| ≤ 1` (`smallRegularizer_weightedAverage`). -/
@[expose] noncomputable def smallWeightedAdjoint :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightInv S hρ hpos).comp
    ((smallFullAverage k S Ω Ω' τ ν).comp (smallWeightMul S hρ hpos))

/-- At width zero the weighted average is the identity. -/
theorem smallWeightedAverage_zero :
    smallWeightedAverage k S Ω Ω' 0 ν hρ hpos = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  unfold smallWeightedAverage
  rw [smallFullAverage_zero]
  exact smallWeightMul_inv hρ hpos u

/-- The constant of the weighted average. -/
@[expose] noncomputable def smallFullConstant : ℝ :=
  smallFactorConstant k (1 / 3) (4 * (3 + 4 * (1 / 3)) *
    (4 * (3 + 4 * (1 / 3)) * smallFamilyConstant (1 / 3) (6 * (1 / 3))))

theorem one_le_smallFullConstant : 1 ≤ smallFullConstant k := by
  have h₁ := k.radialDerivativeMass_nonneg
  have h₂ := k.one_le_radialCommutatorConstant
  have h₃ : (1 : ℝ) ≤ 4 * (3 + 4 * (1 / 3)) *
      (4 * (3 + 4 * (1 / 3)) * smallFamilyConstant (1 / 3) (6 * (1 / 3))) := by
    unfold smallFamilyConstant
    norm_num
  unfold smallFullConstant smallFactorConstant
  exact one_le_mul_of_one_le_of_one_le (by linarith only [h₁, h₂]) h₃

variable {S Ω τ ν}

private theorem conj_commute (φ : SmallPointFlow SmallLine (smallLineMeasure S))
    (h : ∀ t z, (φ.map t z).2.2 = z.2.2) {R : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] _}
    (hR : ∀ t u, φ.lpFlow.act t (R u) = R (φ.lpFlow.act t u)) (t : ℝ) (u) :
    φ.lpFlow.act t ((smallWeightMul S hρ hpos).comp (R.comp (smallWeightInv S hρ hpos)) u) =
        (smallWeightMul S hρ hpos).comp (R.comp (smallWeightInv S hρ hpos)) (φ.lpFlow.act t u) ∧
      φ.lpFlow.act t ((smallWeightInv S hρ hpos).comp (R.comp (smallWeightMul S hρ hpos)) u) =
        (smallWeightInv S hρ hpos).comp (R.comp (smallWeightMul S hρ hpos))
          (φ.lpFlow.act t u) := by
  constructor
  · change φ.lpFlow.act t (smallWeightMul S hρ hpos (R (smallWeightInv S hρ hpos u))) =
      smallWeightMul S hρ hpos (R (smallWeightInv S hρ hpos (φ.lpFlow.act t u)))
    rw [(weight_flow hρ hpos φ h t _).1, hR, (weight_flow hρ hpos φ h t _).2]
  · change φ.lpFlow.act t (smallWeightInv S hρ hpos (R (smallWeightMul S hρ hpos u))) =
      smallWeightInv S hρ hpos (R (smallWeightMul S hρ hpos (φ.lpFlow.act t u)))
    rw [(weight_flow hρ hpos φ h t _).2, hR, (weight_flow hρ hpos φ h t _).1]

private theorem average_weight (φ : SmallPointFlow SmallLine (smallLineMeasure S))
    (h : ∀ t z, (φ.map t z).2.2 = z.2.2) (u) :
    φ.lpFlow.average k τ (smallWeightMul S hρ hpos u) =
        smallWeightMul S hρ hpos (φ.lpFlow.average k τ u) ∧
      φ.lpFlow.average k τ (smallWeightInv S hρ hpos u) =
        smallWeightInv S hρ hpos (φ.lpFlow.average k τ u) :=
  ⟨average_apply_comm k (fun t u => (weight_flow hρ hpos φ h t u).1) τ u,
    average_apply_comm k (fun t u => (weight_flow hρ hpos φ h t u).2) τ u⟩

/-- The factors of the weighted average. The averages in `x` and on the torus commute
with the density. -/
private theorem weighted_eq :
    smallWeightedAverage k S Ω Ω' τ ν hρ hpos =
        ((smallOuterFlow S Ω none).lpFlow.average k τ).comp
          (((smallOuterFlow S Ω (some none)).lpFlow.average k τ).comp
            (((smallAuxFlow S Ω' none).lpFlow.average k τ).comp
              ((smallWeightMul S hρ hpos).comp
                ((smallRotationMean S Ω' τ ν).comp (smallWeightInv S hρ hpos))))) ∧
      smallWeightedAdjoint k S Ω Ω' τ ν hρ hpos =
        ((smallOuterFlow S Ω none).lpFlow.average k τ).comp
          (((smallOuterFlow S Ω (some none)).lpFlow.average k τ).comp
            (((smallAuxFlow S Ω' none).lpFlow.average k τ).comp
              ((smallWeightInv S hρ hpos).comp
                ((smallRotationMean S Ω' τ ν).comp (smallWeightMul S hρ hpos))))) := by
  have h₁ := average_weight k (τ := τ) hρ hpos (smallOuterFlow S Ω none) fun _ _ => rfl
  have h₂ := average_weight k (τ := τ) hρ hpos (smallOuterFlow S Ω (some none)) fun _ _ => rfl
  have h₃ := average_weight k (τ := τ) hρ hpos (smallAuxFlow S Ω' none) fun _ _ => rfl
  constructor
  · ext1 u
    refine Eq.symm ?_
    exact (congrArg _ ((congrArg _ (h₃ _).1).trans (h₂ _).1)).trans (h₁ _).1
  · ext1 u
    refine Eq.symm ?_
    exact (congrArg _ ((congrArg _ (h₃ _).2).trans (h₂ _).2)).trans (h₁ _).2

variable (hρ' : ContDiff ℝ ∞ ρ)
  (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ 1 / 3)

private theorem rotation_factor {κ : Type*} {Z : κ → SmallPointFlow SmallLine (smallLineMeasure S)}
    {r : SmallVector → κ} (hZ : ∀ v, Z (r v) = smallAuxFlow S Ω' (some v))
    (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) :
    SmallRegularFactor (smallOuterGeometry S Ω hρ' hpos hΛ).frame
      (fun j => (Z j).lpFlow) τ (smallFamilyConstant (1 / 3) (6 * (1 / 3)))
      ((smallWeightMul S hρ hpos).comp
        ((smallRotationMean S Ω' τ ν).comp (smallWeightInv S hρ hpos)))
      ((smallWeightInv S hρ hpos).comp
        ((smallRotationMean S Ω' τ ν).comp (smallWeightMul S hρ hpos))) := by
  let G := smallOuterGeometry S Ω hρ' hpos hΛ
  have hG : (0 : ℝ) ≤ G.bound := by
    change (0 : ℝ) ≤ 1 / 3
    norm_num
  have hr := fun v (z : SmallLine) => abs_smallDensity_ratio_sub_le hρ' hpos hΛ
    (τ := τ) (by linarith only [hτ]) v z.2.2
  refine smallRegularFactor_family
    (G.smallDensity hG (fun z => Real.sqrt_pos.2 (hpos _)) (exists_bounds hρ hpos).choose_spec.1
      (exists_bounds hρ hpos).choose_spec.2) (continuous_smallRotationMember S Ω' τ)
    (smallRotationMean_symm hν) (smallRotationMean_flow hν Ω) (fun v u => ?_) (fun v u => ?_)
    (fun T P hT v u => ?_) (G.norm_weight_le hG) hG (by norm_num) hτ
  · exact norm_smallMul_comp_sub_le ((smallAuxFlow S Ω' (some v)).measurePreserving τ) _ _
      (fun z => (hr v z).1) u
  · exact norm_smallMul_comp_sub_le ((smallAuxFlow S Ω' (some v)).measurePreserving τ) _ _
      (fun z => (hr v z).2) u
  · have hP : 0 ≤ P := (norm_nonneg _).trans hT.norm_le
    have h := hT.lip_aux (r v) τ u
    simp only [hZ] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    exact mul_le_mul_of_nonneg_right (by linarith only [hP]) (abs_nonneg τ)

/-- Section 5.4, (5.36), and Lemma B.1(iii): the full average on fields multiplied by `√ρ`, with its
adjoint, is a regularizer for the test derivatives `∂ₓ` and `∂_Ω`, uniformly in the width `|τ| ≤ 1`,
when the logarithmic gradient of `ρ` on the sphere is at most `1 / 3`. The width zero is included.
The constant depends on the profile only. -/
theorem smallRegularizer_weightedAverage (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) :
    SmallRegularizer (smallOuterGeometry S Ω hρ' hpos hΛ).frame
      (fun j => (smallAuxFlow S Ω' j).lpFlow) {none, some none} (smallFullConstant k)
      (smallWeightedAverage k S Ω Ω' τ ν hρ hpos) (smallWeightedAdjoint k S Ω Ω' τ ν hρ hpos) := by
  let G := smallOuterGeometry S Ω hρ' hpos hΛ
  have hG : (0 : ℝ) ≤ G.bound := by
    change (0 : ℝ) ≤ 1 / 3
    norm_num
  have hC : 0 ≤ smallFamilyConstant (1 / 3) (6 * (1 / 3)) := by
    unfold smallFamilyConstant
    norm_num
  let T := (smallAuxFlow S Ω' none).lpFlow
  let R := smallRotationMean S Ω' τ ν
  let W := (smallWeightMul S hρ hpos).comp (R.comp (smallWeightInv S hρ hpos))
  let W' := (smallWeightInv S hρ hpos).comp (R.comp (smallWeightMul S hρ hpos))
  have hB : SmallRegularFactor G.frame (fun j => (smallAuxFlow S Ω' j).lpFlow) τ _ W W' :=
    rotation_factor Ω' hρ hpos hρ' hΛ (r := some) (fun _ => rfl) hν hτ
  have hT : ∀ i s t u, T.act s ((G.frame.flow i).act t u) = (G.frame.flow i).act t (T.act s u) := by
    rintro (_ | _ | l) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _
        (fun _ _ z => Prod.ext rfl (Prod.ext (add_right_comm z.2.1 _ _) rfl)) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  have hTw (i : SmallDirection) (s : ℝ) (u) :
      T.act s (G.frame.weight i u) = G.frame.weight i (T.act s u) := by
    refine smallMul_lpFlow_comm (smallAuxFlow S Ω' none) (G.bounded i) (fun t z => ?_) s u
    rcases i with _ | _ | l <;> rfl
  have hA := smallRegularFactor_aux (Z := fun j => (smallAuxFlow S Ω' j).lpFlow) (j := none)
    k hT hTw (G.norm_weight_le hG) hG τ
  have hTW := conj_commute hρ hpos (smallAuxFlow S Ω' none) (fun _ _ => rfl)
    (smallRotationMean_aux (τ := τ) (ν := ν))
  have hAW (u) : T.average k τ (W u) = W (T.average k τ u) :=
    average_apply_comm k (fun t u => (hTW t u).1) τ u
  have hAW' (u) : T.average k τ (W' u) = W' (T.average k τ u) :=
    average_apply_comm k (fun t u => (hTW t u).2) τ u
  have hAB := hA.mul hB hAW (by change (0 : ℝ) ≤ 3 + 4 * (1 / 3); norm_num) hC
  have he : W'.comp (T.average k τ) = (T.average k τ).comp W' :=
    ContinuousLinearMap.ext fun u => (hAW' u).symm
  rw [he] at hAB
  have hflow : ∀ i ∈ ({none, some none} : Set SmallDirection), ∀ t u,
      (G.frame.flow i).act t ((T.average k τ).comp W u) =
          (T.average k τ).comp W ((G.frame.flow i).act t u) ∧
        (G.frame.flow i).act t ((T.average k τ).comp W' u) =
          (T.average k τ).comp W' ((G.frame.flow i).act t u) := by
    intro i hi t u
    have h₁ (w) : (G.frame.flow i).act t (T.average k τ w) =
        T.average k τ ((G.frame.flow i).act t w) :=
      (average_apply_comm k (A := ((G.frame.flow i).act t).toContinuousLinearMap)
        (fun s v => hT i s t v) τ w).symm
    have h₂ := conj_commute hρ hpos (smallOuterFlow S Ω i) (by
      rcases hi with rfl | rfl <;> exact fun _ _ => rfl)
        (smallRotationMean_flow (Ω' := Ω') (τ := τ) hν Ω i) t u
    exact ⟨(h₁ _).trans (congrArg _ h₂.1), (h₁ _).trans (congrArg _ h₂.2)⟩
  have h := SmallRegularFactor.regularizer_two_flows k
    (smallOuterGeometry_central_radial (hρ := hρ') (hpos := hpos) (hΛ := hΛ) (Ω := Ω)).frame
    (smallOuterGeometry_central_phase (hρ := hρ') (hpos := hpos) (hΛ := hΛ) (Ω := Ω)).frame
    hAB (fun i hi t u => (hflow i hi t u).1) (fun i hi t u => (hflow i hi t u).2)
    (G.norm_weight_le hG) hG (by
      change (0 : ℝ) ≤ 4 * (3 + 4 * (1 / 3)) * _
      positivity)
  rw [(weighted_eq k Ω' hρ hpos).1, (weighted_eq k Ω' hρ hpos).2]
  exact h

end NLW

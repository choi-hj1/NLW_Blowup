module

public import NLW.Radial.PrincipalSmallExtend
public import NLW.Radial.PrincipalSmallFullAverage
public import NLW.Radial.JoinedShellAverages
import all NLW.Radial.PrincipalSmallFull
import all NLW.Radial.PrincipalSmallFullAverage
import all NLW.Radial.JoinedShellAverages

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average along the unit directions of the torus is a regularizer

Section 5.4, (5.36) and (5.38), and Lemma B.1(iii). The average `Π_τ` of the joined operator on the
outer interval is the product of the averages along `∂ₓ`, along the two unit directions of the torus
and over the rotations, with the fixed profile of the radial average. On fields multiplied by `√ρ`
it is a regularizer for the test derivatives `∂ₓ` and `∂_Ω`, uniformly in the width. The
coefficients of the operator are differentiated along `∂ₓ`, `∂_Ω` and the rotations only.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The profile of the averages of the joined operator. -/
@[expose] noncomputable def smallShellProfile : AcousticAverageProfile where
  toFun := joinedShellKernel
  contDiff := by exact contDiff_joinedShellKernel.of_le (by norm_num)
  support_subset v hv := by
    have h : v ∈ Function.support joinedShellBump := fun h => hv (by
      change joinedShellBump v / _ = 0
      rw [h, zero_div])
    rw [joinedShellBump.support_eq, Real.ball_eq_Ioo] at h
    change v ∈ Ioo (0 - (1 : ℝ)) (0 + 1) at h
    rwa [zero_sub, zero_add] at h
  even := by exact joinedShellKernel_even
  nonneg := by exact joinedShellKernel_nonneg
  integral_eq_one := by exact integral_joinedShellKernel

/-- The velocities of the unit translations of the torus. -/
@[expose] def smallTorusVelocity : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- The additional flows: the two unit translations of the torus, and the rotations. -/
@[expose] noncomputable def smallUnitFlow (S : ℝ) :
    Fin 2 ⊕ SmallVector → SmallPointFlow SmallLine (smallLineMeasure S) :=
  Sum.elim (fun i => smallAuxFlow S (smallTorusVelocity i) none) fun v => smallAuxFlow S 0 (some v)

variable (k : AcousticAverageProfile) (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) (ν : Measure SmallVector)
  [IsProbabilityMeasure ν]

/-- The product of the averages along `∂ₓ`, along the unit directions of the torus and over
the rotations. -/
@[expose] noncomputable def smallUnitAverage :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  ((smallOuterFlow S 0 none).lpFlow.average k τ).comp
    (((smallUnitFlow S (Sum.inl 0)).lpFlow.average k τ).comp
      (((smallUnitFlow S (Sum.inl 1)).lpFlow.average k τ).comp (smallRotationMean S 0 τ ν)))

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

/-- The average on fields multiplied by `√ρ`. -/
@[expose] noncomputable def smallUnitWeighted :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightMul S hρ hpos).comp ((smallUnitAverage k S τ ν).comp (smallWeightInv S hρ hpos))

/-- The adjoint of the average on fields multiplied by `√ρ`. -/
@[expose] noncomputable def smallUnitAdjoint :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightInv S hρ hpos).comp ((smallUnitAverage k S τ ν).comp (smallWeightMul S hρ hpos))

/-- The constant of the weighted average for a velocity `Ω` of `∂_Ω`. -/
@[expose] noncomputable def smallUnitConstant : ℝ :=
  (1 + |Ω.1| + |Ω.2|) *
    smallThreeConstant k (1 / 3) (2 * smallFamilyConstant (1 / 3) (6 * (1 / 3)))

theorem one_le_smallUnitConstant : 1 ≤ smallUnitConstant k Ω := by
  have h₁ := k.radialDerivativeMass_nonneg
  have h₂ := k.one_le_radialCommutatorConstant
  have h₃ : (1 : ℝ) ≤ 4 * (3 + 4 * (1 / 3)) * (4 * (3 + 4 * (1 / 3)) *
      (2 * smallFamilyConstant (1 / 3) (6 * (1 / 3)))) := by
    unfold smallFamilyConstant
    norm_num
  unfold smallUnitConstant smallThreeConstant smallFactorConstant
  exact one_le_mul_of_one_le_of_one_le (by linarith only [abs_nonneg Ω.1, abs_nonneg Ω.2])
    (one_le_mul_of_one_le_of_one_le (by linarith only [h₁, h₂]) h₃)

variable {S τ ν}

/-- The factors of the weighted average. -/
private theorem unit_eq :
    smallUnitWeighted k S τ ν hρ hpos =
        ((smallOuterFlow S 0 none).lpFlow.average k τ).comp
          (((smallUnitFlow S (Sum.inl 0)).lpFlow.average k τ).comp
            (((smallUnitFlow S (Sum.inl 1)).lpFlow.average k τ).comp
              ((smallWeightMul S hρ hpos).comp
                ((smallRotationMean S 0 τ ν).comp (smallWeightInv S hρ hpos))))) ∧
      smallUnitAdjoint k S τ ν hρ hpos =
        ((smallOuterFlow S 0 none).lpFlow.average k τ).comp
          (((smallUnitFlow S (Sum.inl 0)).lpFlow.average k τ).comp
            (((smallUnitFlow S (Sum.inl 1)).lpFlow.average k τ).comp
              ((smallWeightInv S hρ hpos).comp
                ((smallRotationMean S 0 τ ν).comp (smallWeightMul S hρ hpos))))) := by
  have h₁ := average_weight k (τ := τ) hρ hpos (smallOuterFlow S 0 none) fun _ _ => rfl
  have h₂ := average_weight k (τ := τ) hρ hpos (smallUnitFlow S (Sum.inl 0)) fun _ _ => rfl
  have h₃ := average_weight k (τ := τ) hρ hpos (smallUnitFlow S (Sum.inl 1)) fun _ _ => rfl
  constructor
  · ext1 u
    refine Eq.symm ?_
    exact (congrArg _ ((congrArg _ (h₃ _).1).trans (h₂ _).1)).trans (h₁ _).1
  · ext1 u
    refine Eq.symm ?_
    exact (congrArg _ ((congrArg _ (h₃ _).2).trans (h₂ _).2)).trans (h₁ _).2

private theorem rotationMean_unit (i : Fin 2) (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallUnitFlow S (Sum.inl i)).lpFlow.act t (smallRotationMean S 0 τ ν u) =
      smallRotationMean S 0 τ ν ((smallUnitFlow S (Sum.inl i)).lpFlow.act t u) :=
  smallRotationMean_aux (Ω' := smallTorusVelocity i) t u

/-- The translation along `∂_Ω` is the product of translations along the unit directions. -/
private theorem phase_act (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallOuterFlow S Ω (some none)).lpFlow.act t u =
      (smallUnitFlow S (Sum.inl 0)).lpFlow.act (Ω.1 * t)
        ((smallUnitFlow S (Sum.inl 1)).lpFlow.act (Ω.2 * t) u) := by
  apply Lp.ext
  filter_upwards [(smallOuterFlow S Ω (some none)).lpFlow_ae t u,
    (smallUnitFlow S (Sum.inl 0)).lpFlow_ae (Ω.1 * t)
      ((smallUnitFlow S (Sum.inl 1)).lpFlow.act (Ω.2 * t) u),
    ((smallUnitFlow S (Sum.inl 0)).measurePreserving (Ω.1 * t)).quasiMeasurePreserving.ae_eq_comp
      ((smallUnitFlow S (Sum.inl 1)).lpFlow_ae (Ω.2 * t) u)] with z h₁ h₂ h₃
  rw [h₁, h₂]
  refine Eq.trans (congrArg u ?_) h₃.symm
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change z.2.1 + outerPhaseShift Ω t =
    z.2.1 + outerPhaseShift (1, 0) (Ω.1 * t) + outerPhaseShift (0, 1) (Ω.2 * t)
  rw [add_assoc]
  refine congrArg (z.2.1 + ·) (Prod.ext ?_ ?_) <;>
    simp [outerPhaseShift]

variable (hρ' : ContDiff ℝ ∞ ρ)
  (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ 1 / 3)

/-- Section 5.4, (5.36), and Lemma B.1(iii): the average of the joined operator on fields multiplied
by `√ρ`, with its adjoint, is a regularizer for the test derivatives `∂ₓ` and `∂_Ω`, uniformly in
the width `|τ| ≤ 1`, when the logarithmic gradient of `ρ` on the sphere is at most `1 / 3`. The
width zero is included. The constant depends on the profile and on `|Ω|` only. -/
theorem smallRegularizer_unit (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) :
    SmallRegularizer (smallOuterGeometry S Ω hρ' hpos hΛ).frame
      (fun j => (smallUnitFlow S j).lpFlow) {none, some none} (smallUnitConstant k Ω)
      (smallUnitWeighted k S τ ν hρ hpos) (smallUnitAdjoint k S τ ν hρ hpos) := by
  let G := smallOuterGeometry S Ω hρ' hpos hΛ
  let Z := fun j => (smallUnitFlow S j).lpFlow
  let Y := G.frame.extend Z (Sum.inl : Fin 2 → Fin 2 ⊕ SmallVector)
  have hG : (0 : ℝ) ≤ G.bound := by
    change (0 : ℝ) ≤ 1 / 3
    norm_num
  let W := (smallWeightMul S hρ hpos).comp
    ((smallRotationMean S 0 τ ν).comp (smallWeightInv S hρ hpos))
  let W' := (smallWeightInv S hρ hpos).comp
    ((smallRotationMean S 0 τ ν).comp (smallWeightMul S hρ hpos))
  have hW (i : Fin 2) := conj_commute hρ hpos (smallUnitFlow S (Sum.inl i)) (fun _ _ => rfl)
    (rotationMean_unit (τ := τ) (ν := ν) i)
  have hB : SmallRegularFactor Y Z τ (2 * smallFamilyConstant (1 / 3) (6 * (1 / 3))) W W' :=
    (rotation_factor 0 hρ hpos hρ' hΛ (Z := smallUnitFlow S) (r := Sum.inr) (fun _ => rfl)
      hν hτ).extend (fun i t u => (hW i t u).1) fun i t u => (hW i t u).2
  have hflow (i : Fin 2) (l : SmallDirection) (s t : ℝ) (u) :
      (Z (Sum.inl i)).act s ((G.frame.flow l).act t u) =
        (G.frame.flow l).act t ((Z (Sum.inl i)).act s u) := by
    rcases l with _ | _ | l
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _
        (fun _ _ z => Prod.ext rfl (Prod.ext (add_right_comm z.2.1 _ _) rfl)) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  have hflow' (i j : Fin 2) (s t : ℝ) (u) : (Z (Sum.inl i)).act s ((Z (Sum.inl j)).act t u) =
      (Z (Sum.inl j)).act t ((Z (Sum.inl i)).act s u) :=
    SmallPointFlow.lpFlow_comm _ _
      (fun _ _ z => Prod.ext rfl (Prod.ext (add_right_comm z.2.1 _ _) rfl)) s t u
  have hweight (i : Fin 2) (l : SmallDirection) (s : ℝ) (u) :
      (Z (Sum.inl i)).act s (G.frame.weight l u) = G.frame.weight l ((Z (Sum.inl i)).act s u) := by
    refine smallMul_lpFlow_comm (smallUnitFlow S (Sum.inl i)) (G.bounded l) (fun t z => ?_) s u
    rcases l with _ | _ | l <;> rfl
  have hr := (smallOuterGeometry_central_radial (hρ := hρ') (hpos := hpos) (hΛ := hΛ)
    (Ω := Ω)).frame
  have hcr : Y.Central (Sum.inl none) := by
    refine ⟨hr.weight_eq_zero, ?_, ?_⟩
    · rintro (l | i) s t u
      · exact hr.comm_flow l s t u
      · exact (hflow i none t s u).symm
    · rintro (l | i) s u
      · exact hr.comm_weight l s u
      · exact map_zero _
  have hco (i : Fin 2) : Y.Central (Sum.inr i) := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro (l | j) s t u
      · exact hflow i l s t u
      · exact hflow' i j s t u
    · rintro (l | j) s u
      · exact hweight i l s u
      · exact map_zero _
  have hYW : ∀ i ∈ ({Sum.inl none, Sum.inr 0, Sum.inr 1} : Set (SmallDirection ⊕ Fin 2)), ∀ t u,
      (Y.flow i).act t (W u) = W ((Y.flow i).act t u) ∧
        (Y.flow i).act t (W' u) = W' ((Y.flow i).act t u) := by
    rintro i (rfl | rfl | rfl) t u
    · exact conj_commute hρ hpos (smallOuterFlow S Ω none) (fun _ _ => rfl)
        (smallRotationMean_flow (Ω' := 0) (τ := τ) hν Ω none) t u
    · exact hW 0 t u
    · exact hW 1 t u
  have hYΛ : ∀ i, ‖Y.weight i‖ ≤ 1 / 3 := by
    rintro (l | i)
    · exact G.norm_weight_le hG l
    · change ‖(0 : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S))‖ ≤ 1 / 3
      rw [norm_zero]
      norm_num
  have h := hB.regularizer_three_flows k hcr (hco 0) (hco 1) (fun i hi t u => (hYW i hi t u).1)
    (fun i hi t u => (hYW i hi t u).2) hYΛ (by norm_num) (by
      unfold smallFamilyConstant
      norm_num)
  have h' := h.of_extend (a := Ω.1) (a' := Ω.2) (o := some none)
    (smallOuterGeometry_central_phase (hρ := hρ') (hpos := hpos) (hΛ := hΛ)
      (Ω := Ω)).frame.weight_eq_zero (phase_act Ω)
  rw [(unit_eq k hρ hpos).1, (unit_eq k hρ hpos).2]
  exact h'

end NLW

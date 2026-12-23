module

public import NLW.Radial.JoinedLinearBasicLinear

import NLW.Radial.PrincipalSmallLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first derivatives of the cut-off outer field

Proposition 5.7, step 1 of the proof. In the representation multiplied by `√ρ` the scaled rotations
of a field are derivatives along flows corrected by the logarithmic derivative of `√ρ`, which is
bounded by the logarithmic gradient `Λ` of the weight. The derivative `∂ₓ` of a rotation of the
cut-off field is the rotation of the cut-off derivative plus a term from the cutoff
(`radial_cutRotation`); this identity involves a rotation of the cut-off `F_x`, hence a mixed second
derivative of `F`, which is not bounded here. The rotations of the cut-off field and the remainders
from the cutoff are bounded by the weighted norms of the field and its first derivatives.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {i : Option UnitSphere} {Λ : ℝ}

/-- The multiplication by the logarithmic derivative of `√ρ` along a scaled rotation. -/
@[expose] noncomputable def rotationWeight
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ) (k : Fin 3) :
    Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S) :=
  (smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ).frame.weight
    (some (some k))

variable (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)

theorem norm_rotationWeight_le (hΛ₀ : 0 ≤ Λ) (k : Fin 3) : ‖rotationWeight hΛ k‖ ≤ Λ :=
  (smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ).norm_weight_le hΛ₀ _

/-- The logarithmic derivative of the weight does not depend on `x`. -/
theorem rotationWeight_deriv (k : Fin 3) ⦃v v' : Lp ℝ 2 (smallLineMeasure q.S)⦄
    (hv : flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 v v') :
    flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 (rotationWeight hΛ k v)
      (rotationWeight hΛ k v') := by
  rw [flowDeriv_zero_eq] at hv ⊢
  have hc := (smallOuterGeometry_central_radial (S := q.S) (Ω := q.Ω) (hρ := q.contDiff_basicRho i)
    (hpos := q.basicRho_pos i) (hΛ := hΛ)).frame.comm_weight (some (some k))
  exact ((rotationWeight hΛ k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv).congr_of_eventuallyEq
    (Eventually.of_forall fun t => hc t v)

/-- The scaled rotations of an element `√ρ g`. -/
theorem rotation_lineVec {g : Smooth} (hg : SmallInside g) (k : Fin 3) :
    flowDeriv (smallOuterFlow q.S q.Ω (some (some k))).lpFlow (rotationWeight hΛ k) (q.lineVec i hg)
      (q.lineVec i (q.small_outerField_inside hg (some (some k)))) :=
  (q.smallField_smooth (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ hg).jet.first (some (some k))

/-- The rotations of a function multiplied by `√ρ`. -/
theorem lineVec_rotation_root {g : Smooth} (hg : SmallInside g) (k : Fin 3) :
    q.lineVec none (q.small_outerField_inside (hg.mul_left (q.basicRoot_periodic i))
      (some (some k))) = q.lineVec i (q.small_outerField_inside hg (some (some k))) +
        rotationWeight hΛ k (q.lineVec i hg) := by
  have h₁ := rotation_lineVec hΛ hg k
  have hgrad : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho none) y‖ ≤ 1 / 3 :=
    norm_outerLogWeightGradient_one_le
  have h₂ := rotation_lineVec hgrad (hg.mul_left (q.basicRoot_periodic i)) k
  have h₃ : flowDeriv (smallOuterFlow q.S q.Ω (some (some k))).lpFlow 0
      (q.lineVec none (hg.mul_left (q.basicRoot_periodic i)))
        (q.lineVec none (q.small_outerField_inside (hg.mul_left (q.basicRoot_periodic i))
          (some (some k)))) := (joinedBasicGeometry_deriv q.Ω (some (some k)) _ _).1 h₂
  rw [flowDeriv_zero_eq, ← lineVec_eq_root hg] at h₃
  exact h₃.unique h₁

section Cut

variable {F : Smooth} (hF : F ∈ smallPeriodic)

/-- The cut-off field `√ρ χ F`. -/
noncomputable abbrev cutField (q : JoinedParams) (i : Option UnitSphere) (hF : F ∈ smallPeriodic) :
    Lp ℝ 2 (smallLineMeasure q.S) := q.lineVec i (basicCut_mul_outerInside q hF).small

/-- The rotation of the cut-off field. -/
noncomputable abbrev cutRotation (q : JoinedParams) (i : Option UnitSphere)
    (hF : F ∈ smallPeriodic) (k : Fin 3) : Lp ℝ 2 (smallLineMeasure q.S) :=
  q.lineVec i (q.small_outerField_inside (basicCut_mul_outerInside q hF).small (some (some k)))

theorem radialCut_mul_inside (q : JoinedParams) {g : Smooth} (hg : g ∈ smallPeriodic) :
    SmallInside (joinedSmoothRadial q.cut * g) := by
  have h := (basicCut_mul_outerInside q (one_mem smallPeriodic)).small
  rw [mul_one] at h
  exact (q.small_outerField_inside h none).mul_right hg

/-- The term from the derivative of the cutoff is bounded by the field. -/
theorem norm_radialCut_mul_le {D : ℝ}
    (hD : ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D) {g : Smooth} (hg : g ∈ smallPeriodic) :
    ‖q.lineVec i (radialCut_mul_inside q hg)‖ ≤ D * (q.ε / q.K) *
      joinedWeightedSeminorm (q.outerMeasure_memLp i) g := by
  have hc : q.cut = q.scaledRadial (contDiff_joinedLinearBand (-2) (9 / 10)) := rfl
  have hin : q.OuterInside (joinedSmoothRadial q.cut * g) := by
    refine ⟨mul_mem (radial_mem_smallPeriodic (q.basicCut_periodic _ _)) hg, fun z hz => ?_⟩
    change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
    have hK := q.one_le_K
    have h₀ : ¬ (-2 * q.K < 1 + q.ε * z.1 ∧ 1 + q.ε * z.1 < 9 / 10 * q.K) := fun h => by
      refine hz ⟨?_, ?_⟩
      · rw [left, div_lt_iff₀ q.eps_pos]
        linarith [h.1]
      · rw [right, lt_div_iff₀ q.eps_pos]
        linarith [h.2]
    have h₁ : deriv (joinedLinearBand (-2) (9 / 10)) ((1 + q.ε * z.1) / q.K) = 0 := by
      have hmin : IsLocalMin (joinedLinearBand (-2) (9 / 10)) ((1 + q.ε * z.1) / q.K) :=
        Eventually.of_forall fun t => by
          rw [joinedLinearBand_eq_zero (t := (1 + q.ε * z.1) / q.K)]
          · exact (joinedLinearBand_mem_Icc _ _ t).1
          · rcases not_and_or.1 h₀ with h | h
            · exact Or.inl ((div_le_iff₀ q.K_pos).2 (not_lt.1 h))
            · exact Or.inr ((le_div_iff₀ q.K_pos).2 (not_lt.1 h))
      exact hmin.deriv_eq_zero
    rw [hc, radial_scaledRadial_apply, h₁, zero_mul, zero_mul]
  refine (norm_lineVec hin).trans_le (joinedWeightedSeminorm_mul_le _ _ _ (c := D * (q.ε / q.K))
    (Eventually.of_forall fun z => ?_))
  rw [hc]
  exact q.abs_radial_scaledRadial_le _ hD z

/-- The derivative `∂ₓ` of the cut-off field. -/
theorem radial_cutField : flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 (q.cutField i hF)
    (q.cutRadial i hF + q.lineVec i (radialCut_mul_inside q hF)) := by
  have h₁ := flowDeriv_lineVec (q := q) (i := i) (basicCut_mul_outerInside q hF).small (Or.inl rfl)
  have h₂ := (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small
  have e : q.lineVec i (q.small_outerField_inside (basicCut_mul_outerInside q hF).small none) =
      q.cutRadial i hF + q.lineVec i (radialCut_mul_inside q hF) :=
    (lineVec_congr _ (h₂.add (radialCut_mul_inside q hF)) (radial_cut_mul F)).trans
      (lineVec_add h₂ (radialCut_mul_inside q hF))
  exact (congrArg (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 (q.cutField i hF)) e).mp h₁

theorem rotation_radial (k : Fin 3) (F : Smooth) :
    joinedSmoothRadial (q.outerField (some (some k)) F) =
      q.outerField (some (some k)) (joinedSmoothRadial F) := by
  have h := joinedSmoothRadial_angular F q.S (k, k + 1)
  rwa [joinedLinearAngular_succ, joinedLinearAngular_succ] at h

/-- The derivative `∂ₓ` of a rotation of the cut-off field is the rotation of the cut-off derivative
plus a term from the cutoff. -/
theorem radial_cutRotation (k : Fin 3) :
    flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 (q.cutRotation i hF k)
      (q.cutRotation i (radial_mem_smallPeriodic hF) k + q.lineVec i (radialCut_mul_inside q
        (q.small_outerField_periodic hF (some (some k))))) := by
  have hk := q.small_outerField_periodic hF (some (some k))
  have h₀ := q.small_outerField_inside (basicCut_mul_outerInside q hF).small (some (some k))
  have h₁ := flowDeriv_lineVec (q := q) (i := i) h₀ (Or.inl rfl)
  have h₂ := q.small_outerField_inside (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small
    (some (some k))
  have e : q.outerField none (q.outerField (some (some k)) (q.cut * F)) =
      q.outerField (some (some k)) (q.cut * joinedSmoothRadial F) +
        joinedSmoothRadial q.cut * q.outerField (some (some k)) F := by
    rw [rotation_cut_mul, rotation_cut_mul, ← rotation_radial]
    exact radial_cut_mul _
  rwa [lineVec_congr _ (h₂.add (radialCut_mul_inside q hk)) e,
    lineVec_add h₂ (radialCut_mul_inside q hk)] at h₁

theorem norm_cutRotation_le (k : Fin 3) : ‖q.cutRotation i hF k‖ ≤
    joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some (some k)) F) := by
  have hk := q.small_outerField_periodic hF (some (some k))
  rw [cutRotation, lineVec_congr _ (basicCut_mul_outerInside q hk).small (rotation_cut_mul k F)]
  exact norm_lineVec_cut_le hk

end Cut

end JoinedParams

end NLW

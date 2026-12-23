module

public import NLW.Acoustic.SeedTrialOpOuterLocal
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The projection to the unit sphere of the outer variables

Section 6.1. The coefficients of the outer operator are functions of the derivatives of the base and
of the trial field along `∂_x`, the torus and the rotations at the points with `|y| = 1`. They are
continued to a neighbourhood of the sphere through `y / |y|`. The derivative of `u(x, Θ, y / |y|)`
is a combination of the derivatives of `u` along these fields.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The projection `(x, Θ, y) ↦ (x, Θ, y / |y|)`. -/
@[expose] noncomputable def seedTrialOpProj (z : Outer) : Outer := (z.1, z.2.1, ‖z.2.2‖⁻¹ • z.2.2)

/-- The set `y ≠ 0`. -/
@[expose] def seedTrialOpPunctured : Set Outer := {z | z.2.2 ≠ 0}

theorem isOpen_seedTrialOpPunctured : IsOpen seedTrialOpPunctured :=
  isOpen_ne.preimage (continuous_snd.comp continuous_snd)

theorem mem_seedTrialOpPunctured {z : Outer} (hz : ‖z.2.2‖ = 1) : z ∈ seedTrialOpPunctured := by
  intro h
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

theorem seedTrialOpProj_eq {z : Outer} (hz : ‖z.2.2‖ = 1) : seedTrialOpProj z = z := by
  rw [seedTrialOpProj, hz, inv_one, one_smul]

theorem norm_seedTrialOpProj {z : Outer} (hz : z ∈ seedTrialOpPunctured) :
    ‖(seedTrialOpProj z).2.2‖ = 1 := by
  rw [seedTrialOpProj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

theorem contDiffAt_seedTrialOpProj {z : Outer} (hz : z ∈ seedTrialOpPunctured) :
    ContDiffAt ℝ ∞ seedTrialOpProj z := by
  have h : ContDiffAt ℝ ∞ (fun z : Outer => z.2.2) z := contDiffAt_snd.snd
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (((contDiffAt_norm ℝ hz).comp z h).inv (norm_ne_zero_iff.2 hz) |>.smul h))

/-- The covectors dual to `∂_x`, the torus derivatives and the rotations along the spheres. -/
@[expose] noncomputable def seedTrialOpCoframe : Option Letters → Outer → Outer →L[ℝ] ℝ
  | none, _ => ContinuousLinearMap.fst ℝ ℝ Cell
  | some (Sum.inl i), _ => (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L ContinuousLinearMap.fst ℝ Angles Space ∘L
        ContinuousLinearMap.snd ℝ ℝ Cell
  | some (Sum.inr i), z => (‖z.2.2‖⁻¹ ^ 2) • (innerSL ℝ (joinedRotation i z.2.2) ∘L
      ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell)

/-- The scale of the letters: the rotations are divided by the radius. -/
@[expose] def seedTrialOpLetterScale (S : ℝ) : Option Letters → ℝ
  | none => 1
  | some (Sum.inl _) => 1
  | some (Sum.inr _) => S

/-- The rotations span the tangent space of the sphere. -/
private theorem sum_rotation (y h : Space) :
    ∑ i, inner ℝ (joinedRotation i y) h • joinedRotation i y = ‖y‖ ^ 2 • h - inner ℝ y h • y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  ext j
  fin_cases j <;> simp [joinedRotation, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

private theorem hasFDerivAt_normalize {y : Space} (hy : y ≠ 0) :
    HasFDerivAt (fun y : Space => ‖y‖⁻¹ • y) (‖y‖⁻¹ • ContinuousLinearMap.id ℝ Space -
      (‖y‖⁻¹ ^ 3 • innerSL ℝ y).smulRight y) y := by
  have h₀ : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h₁ : HasFDerivAt (fun y : Space => ‖y‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 h₀)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Real.sqrt_sq (norm_nonneg z)).symm)
    refine ContinuousLinearMap.ext fun w => ?_
    rw [Real.sqrt_sq (norm_nonneg y)]
    change 1 / (2 * ‖y‖) * ((2 : ℕ) • inner ℝ y w) = ‖y‖⁻¹ * inner ℝ y w
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  have h₂ := ((hasDerivAt_inv h₀).comp_hasFDerivAt y h₁).smul (hasFDerivAt_id y)
  refine h₂.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  change ‖y‖⁻¹ • w + (-(‖y‖ ^ 2)⁻¹ * (‖y‖⁻¹ * inner ℝ y w)) • y =
    ‖y‖⁻¹ • w - (‖y‖⁻¹ ^ 3 * inner ℝ y w) • y
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

private theorem letter_apply (S : ℝ) (j : Option Letters) (u : Smooth) (z : Outer) :
    (joinedLinearOrderLetter S j u : Outer → ℝ) z = fderiv ℝ (u : Outer → ℝ) z
      (match j with
        | none => (1, (0, 0), 0)
        | some (Sum.inl i) => (0, (if i = 0 then (1, 0) else (0, 1)), 0)
        | some (Sum.inr i) => (0, (0, 0), S⁻¹ • joinedRotation i z.2.2)) := by
  rcases j with _ | i | i
  · change fderiv ℝ (u : Outer → ℝ) z ((1, 0) + 0) = _
    rw [add_zero]
    rfl
  · change fderiv ℝ (u : Outer → ℝ) z ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0) = _
    rw [add_zero]
  · change fderiv ℝ (u : Outer → ℝ) z (0 + joinedOuterRotation S i z) = _
    rw [zero_add, joinedOuterRotation_apply]
    rfl

/-- The derivative of `u(x, Θ, y / |y|)` through the letters of `u`. -/
theorem fderiv_comp_seedTrialOpProj {S : ℝ} (hS : S ≠ 0) (u : Smooth) {z : Outer}
    (hz : z ∈ seedTrialOpPunctured) :
    fderiv ℝ (fun z => (u : Outer → ℝ) (seedTrialOpProj z)) z =
      ∑ j, ((joinedLinearOrderLetter S j u : Outer → ℝ) (seedTrialOpProj z)) •
        (seedTrialOpLetterScale S j • seedTrialOpCoframe j z) := by
  have h₀ : ‖z.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hp : HasFDerivAt seedTrialOpProj ((ContinuousLinearMap.fst ℝ ℝ Cell).prod
      ((ContinuousLinearMap.fst ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell).prod
        ((‖z.2.2‖⁻¹ • ContinuousLinearMap.id ℝ Space -
          (‖z.2.2‖⁻¹ ^ 3 • innerSL ℝ z.2.2).smulRight z.2.2) ∘L
            ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell))) z :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp z hasFDerivAt_snd).prodMk
      (HasFDerivAt.comp (g := fun y : Space => ‖y‖⁻¹ • y) (f := fun z : Outer => z.2.2) z
        (hasFDerivAt_normalize hz) (hasFDerivAt_snd.comp z hasFDerivAt_snd)))
  have hu := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp)
    (seedTrialOpProj z)).hasFDerivAt.comp z hp
  refine hu.fderiv.trans (ContinuousLinearMap.ext fun h => ?_)
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, letter_apply]
  set D := fderiv ℝ (u : Outer → ℝ) (seedTrialOpProj z) with hD
  have hv : ((ContinuousLinearMap.fst ℝ ℝ Cell).prod
      ((ContinuousLinearMap.fst ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell).prod
        ((‖z.2.2‖⁻¹ • ContinuousLinearMap.id ℝ Space -
          (‖z.2.2‖⁻¹ ^ 3 • innerSL ℝ z.2.2).smulRight z.2.2) ∘L
            ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell))) h =
      h.1 • ((1, (0, 0), 0) : Outer) + (h.2.1.1 • ((0, (1, 0), 0) : Outer) +
        h.2.1.2 • ((0, (0, 1), 0) : Outer)) +
        ∑ i, (S * (‖z.2.2‖⁻¹ ^ 2 * inner ℝ (joinedRotation i z.2.2) h.2.2)) •
          ((0, (0, 0), S⁻¹ • joinedRotation i (‖z.2.2‖⁻¹ • z.2.2)) : Outer) := by
    have hs : ∑ i, (S * (‖z.2.2‖⁻¹ ^ 2 * inner ℝ (joinedRotation i z.2.2) h.2.2)) •
          ((0, (0, 0), S⁻¹ • joinedRotation i (‖z.2.2‖⁻¹ • z.2.2)) : Outer) =
        (0, (0, 0), ‖z.2.2‖⁻¹ • h.2.2 - (‖z.2.2‖⁻¹ ^ 3 * inner ℝ z.2.2 h.2.2) • z.2.2) := by
      have h₁ : ∑ i, (S * (‖z.2.2‖⁻¹ ^ 2 * inner ℝ (joinedRotation i z.2.2) h.2.2)) •
          (S⁻¹ • joinedRotation i (‖z.2.2‖⁻¹ • z.2.2)) =
            ‖z.2.2‖⁻¹ • h.2.2 - (‖z.2.2‖⁻¹ ^ 3 * inner ℝ z.2.2 h.2.2) • z.2.2 := by
        have h₂ : ∀ i : Fin 3, (S * (‖z.2.2‖⁻¹ ^ 2 * inner ℝ (joinedRotation i z.2.2) h.2.2)) •
            (S⁻¹ • joinedRotation i (‖z.2.2‖⁻¹ • z.2.2)) = ‖z.2.2‖⁻¹ ^ 3 •
              (inner ℝ (joinedRotation i z.2.2) h.2.2 • joinedRotation i z.2.2) := fun i => by
          rw [map_smul, smul_smul, smul_smul, smul_smul]
          congr 1
          field_simp
        rw [sum_congr rfl fun i _ => h₂ i, ← smul_sum, sum_rotation, smul_sub, smul_smul, smul_smul]
        congr 2
        field_simp
      rw [← h₁]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [Prod.fst_sum, Prod.snd_sum]
    rw [hs]
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
  refine (congrArg D hv).trans ?_
  rw [map_add, map_add, map_add, map_sum, Fintype.sum_option, Fintype.sum_sum_type,
    Fin.sum_univ_two, add_assoc (D _)]
  simp only [D.map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
    (sum_congr rfl fun i _ => ?_))
  · simp [seedTrialOpLetterScale, seedTrialOpCoframe, mul_comm]
  · simp [seedTrialOpLetterScale, seedTrialOpCoframe, mul_comm]
  · simp [seedTrialOpLetterScale, seedTrialOpCoframe, mul_comm]
  · exact mul_comm _ _

/-- The dual covectors are smooth away from `y = 0`. -/
theorem contDiffOn_seedTrialOpCoframe (j : Option Letters) :
    ContDiffOn ℝ ∞ (seedTrialOpCoframe j) seedTrialOpPunctured := by
  rcases j with _ | i | i
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro z hz
    have h : ContDiffAt ℝ ∞ (fun z : Outer => z.2.2) z := contDiffAt_snd.snd
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.smul
      ((((contDiffAt_norm ℝ hz).comp z h).inv (norm_ne_zero_iff.2 hz)).pow 2) ?_)
    exact (((innerSL ℝ).contDiff.comp (joinedRotation i).contDiff).contDiffAt.comp z h).clm_comp
      contDiffAt_const

end NLW

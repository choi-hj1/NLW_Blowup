module

public import NLW.Radial.JoinedLinearDefsPeriodic
import all NLW.Radial.JoinedHighOrderActualFields
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedLinearBallActual
import all NLW.Radial.SmallProductRotation
import Mathlib.Tactic.Linarith

/-! # Operations which preserve the joined fields

Section 5.5, (5.42), and the averages in Section 5.4. The smooth joined fields are preserved by the
torus derivatives and the rotations, acting on both components, and by the averages in the torus
variables and over the rotations, acting on both components. For `l ≥ 1` the function `θ ^ l ∂_x ^ l
F` on the outer interval, with the zero function on the ball, is a joined field, because `θ`
vanishes near the interface and near `x_-`. The radial average does not preserve the joined fields;
it is applied to functions supported away from the interface and from `x_-`, and such functions with
the zero function on the ball are joined fields.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "End₃" => Space →L[ℝ] Space

section RotationAverage

private theorem contDiff_rotated (f : Ball) : ContDiff ℝ ∞ (Function.uncurry fun (y : Cell) (M : End₃) =>
    (f : Cell → ℝ) (y.1, M y.2)) :=
  (joinedSmoothAlgebra_contDiff f).comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.clm_apply (contDiff_snd.comp contDiff_fst)))

theorem contDiff_joinedLinearBallRotation (c : ℝ) (f : Ball) : ContDiff ℝ ∞ fun y : Cell =>
    ∫ w : Metric.closedBall (0 : Space) 1, (f : Cell → ℝ) (y.1, joinedLinearCayley c w y.2)
      ∂joinedLinearKernel :=
  contDiff_compact_integral_image (A := fun w : Metric.closedBall (0 : Space) 1 =>
    joinedLinearCayley c w) ((contDiff_joinedLinearCayley c).continuous.comp continuous_subtypeVal)
      (contDiff_rotated f)

/-- The average over small rotations about the origin of the ball, with the kernel of the average
over the rotations of the sphere of radius `S`. -/
@[expose] noncomputable def joinedLinearBallRotationAverage (S τ : ℝ) : Ball →ₗ[ℝ] Ball where
  toFun f := ⟨fun y => ∫ w : Metric.closedBall (0 : Space) 1,
    (f : Cell → ℝ) (y.1, joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w y.2)
      ∂joinedLinearKernel, mem_joinedSmoothAlgebra (contDiff_joinedLinearBallRotation _ f)⟩
  map_add' f g := Subtype.ext <| funext fun y => by
    have hi (f : Ball) : Integrable (fun w : Metric.closedBall (0 : Space) 1 => (f : Cell → ℝ)
        (y.1, joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w y.2)) joinedLinearKernel :=
      ((joinedSmoothAlgebra_contDiff f).continuous.comp (continuous_const.prodMk
        (((contDiff_joinedLinearCayley _).continuous.comp continuous_subtypeVal).clm_apply
          continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_add (hi f) (hi g)
  map_smul' c _ := Subtype.ext <| funext fun _ => integral_const_mul c _

/-- The tangential average on the ball: the averages in the torus variables and over the rotations. -/
@[expose] noncomputable def joinedLinearBallTangentialAverage (S τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedSmoothAverage (joinedLinearTorusUnit 0) τ ∘ₗ
    joinedSmoothAverage (joinedLinearTorusUnit 1) τ ∘ₗ joinedLinearBallRotationAverage S τ

end RotationAverage

namespace JoinedParams

variable (q : JoinedParams)

/-- A function on the outer interval which vanishes near the interface and at `x_-`, with the
zero function on the ball, is a joined field. -/
theorem zero_prod_mem_fieldSpace {G : Smooth} (hG : G ∈ smallPeriodic)
    (h₀ : ∀ y : Cell, (G : Outer → ℝ) (q.left, y) = 0)
    (h : ∀ w : Outer, w.1 ∈ q.overlap → (G : Outer → ℝ) w = 0) : ((0 : Ball), G) ∈ q.fieldSpace := by
  refine ⟨zero_mem _, hG, h₀, fun w hw => ?_⟩
  change ((G - q.transition 0 : Smooth) : Outer → ℝ) w = 0
  rw [map_zero, sub_zero]
  exact h w (Set.notMem_compl_iff.1 hw)

/-- The torus derivatives and the rotations preserve the joined fields. -/
theorem letter_mem_fieldSpace {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (j : Letters) :
    (joinedBallLetter q.S j z.1, joinedSmoothLetter q.S j z.2) ∈ q.fieldSpace := by
  refine ⟨?_, letter_mem_smallPeriodic q.S j hz.2.1, fun y =>
    joinedSmoothLetter_eq_zero_at hz.2.2.1 q.S j y, fun w hw => ?_⟩
  · cases j with
    | inl i => exact affine_mem_ballPeriodic hz.1 _ fun _ => rfl
    | inr i =>
      refine affine_mem_ballPeriodic hz.1 _ fun k => ?_
      rw [joinedBallRotation_apply]
      change ((0 : ℝ × ℝ), q.S⁻¹ • joinedRotation i 0) = 0
      rw [map_zero, smul_zero]
      rfl
  · have hw' : w.1 ∈ q.overlap := Set.notMem_compl_iff.1 hw
    have h := (joinedLinearDerivation_congr (joinedSmoothLetter q.S j)
      (q.fieldSpace_eventuallyEq ⟨z, hz⟩ hw')).self_of_nhds
    rw [q.letter_transition] at h
    exact sub_eq_zero.2 h

/-- The words in the torus derivatives and the rotations preserve the joined fields. -/
theorem word_mem_fieldSpace {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (b : List Letters) :
    (derivationWord (joinedBallLetter q.S) b z.1, derivationWord (joinedSmoothLetter q.S) b z.2) ∈
      q.fieldSpace := by
  induction b with
  | nil => exact hz
  | cons j b ih => exact q.letter_mem_fieldSpace ih j

/-- Section 5.5, (5.42): for `l ≥ 1` the function `θ ^ l ∂_x ^ l F` on the outer interval, with the
zero function on the ball, is a joined field for every periodic `F`. -/
theorem theta_mem_fieldSpace {F : Smooth} (hF : F ∈ smallPeriodic) {l : ℕ} (hl : 1 ≤ l) :
    ((0 : Ball), joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l *
      derivationPower joinedSmoothRadial l F) ∈ q.fieldSpace := by
  have hK := q.K_pos
  have hd (l : ℕ) : derivationPower joinedSmoothRadial l F ∈ smallPeriodic := by
    induction l with
    | zero => exact hF
    | succ l ih => exact radial_mem_smallPeriodic ih
  have hzero {w : Outer} (h : joinedOuterTheta q.ε w.1 = 0) (u : Smooth) :
      ((joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l * u :
        Smooth) : Outer → ℝ) w = 0 := by
    change joinedOuterTheta q.ε w.1 ^ l * (u : Outer → ℝ) w = 0
    rw [h, zero_pow (by omega), zero_mul]
  refine q.zero_prod_mem_fieldSpace (mul_mem (pow_mem (radialFunction_mem_smallPeriodic _) _) (hd l))
    (fun y => hzero (joinedOuterTheta_eq_zero q.K_pos (Or.inl ?_)) _)
      fun w hw => hzero (joinedOuterTheta_eq_zero q.K_pos (Or.inr ?_)) _
  · change 1 + q.ε * (-3 * q.K / q.ε) ≤ -2 * q.K
    rw [mul_div_cancel₀ _ q.eps_pos.ne']
    linarith [q.one_le_K]
  · change 4 / 5 * q.K ≤ _
    linarith [(q.mem_overlap.1 hw).1]

section Average

theorem torusAverage_transition (i : Fin 2) (τ : ℝ) (f : Ball) :
    joinedSmoothAverage (smallTorusUnit i) τ (q.transition f) =
      q.transition (joinedSmoothAverage (joinedLinearTorusUnit i) τ f) :=
  Subtype.ext <| funext fun z => by
    rw [transition_eq, joinedSmoothAverage_apply, joinedSmoothAverage_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change q.amplitude (z.1 + _ • (0 : ℝ)) * (f : Cell → ℝ) (z.2.1 + _ + q.phase (z.1 + _ • (0 : ℝ)) • q.Ω,
      q.radius (z.1 + _ • (0 : ℝ)) • (z.2.2 + _ • (0 : Space))) = q.amplitude z.1 * (f : Cell → ℝ)
        (z.2.1 + q.phase z.1 • q.Ω + _, q.radius z.1 • z.2.2 + _ • (0 : Space))
    rw [smul_zero, smul_zero, add_zero, add_zero, add_zero, add_right_comm]
    rfl

theorem rotationAverage_transition (τ : ℝ) (f : Ball) :
    joinedLinearRotationAverage q.S τ (q.transition f) =
      q.transition (joinedLinearBallRotationAverage q.S τ f) :=
  Subtype.ext <| funext fun z => by
    rw [transition_eq, joinedLinearRotationAverage, smallRotationAverage_apply]
    change _ = q.amplitude z.1 * ∫ w : Metric.closedBall (0 : Space) 1, _ ∂joinedLinearKernel
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change q.amplitude z.1 * (f : Cell → ℝ) (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 •
      joinedLinearCayley _ (w : Space) z.2.2) = q.amplitude z.1 * (f : Cell → ℝ)
        (z.2.1 + q.phase z.1 • q.Ω, joinedLinearCayley _ (w : Space) (q.radius z.1 • z.2.2))
    rw [map_smul]

/-- The tangential averages of the two components correspond. -/
theorem tangentialAverage_transition (τ : ℝ) (f : Ball) :
    joinedLinearTangentialAverage q.S τ (q.transition f) =
      q.transition (joinedLinearBallTangentialAverage q.S τ f) := by
  change joinedSmoothAverage _ τ (joinedSmoothAverage _ τ (joinedLinearRotationAverage q.S τ
    (q.transition f))) = _
  rw [rotationAverage_transition, torusAverage_transition, torusAverage_transition]
  rfl

/-- The tangential average of a function at `x` vanishes if the function vanishes at `x`. -/
private theorem tangentialAverage_eq_zero {S τ x : ℝ} {u : Smooth}
    (h : ∀ y : Cell, (u : Outer → ℝ) (x, y) = 0) (y : Cell) :
    (joinedLinearTangentialAverage S τ u : Outer → ℝ) (x, y) = 0 := by
  have hr (y : Cell) : (joinedLinearRotationAverage S τ u : Outer → ℝ) (x, y) = 0 := by
    rw [joinedLinearRotationAverage, smallRotationAverage_apply]
    refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero' _ _)
    rw [smallOuterRotation_apply]
    exact h _
  have ht {f : Smooth} (i : Fin 2) (hf : ∀ y : Cell, (f : Outer → ℝ) (x, y) = 0) (y : Cell) :
      (joinedSmoothAverage (smallTorusUnit i) τ f : Outer → ℝ) (x, y) = 0 := by
    rw [joinedSmoothAverage_apply]
    refine (integral_congr_ae (Eventually.of_forall fun k => ?_)).trans (integral_zero' _ _)
    change (f : Outer → ℝ) (x + _ • (0 : ℝ), _) = 0
    rw [smul_zero, add_zero]
    exact hf _
  exact ht 0 (ht 1 hr) y

/-- The averages in the torus variables and over the rotations preserve the joined fields. -/
theorem tangentialAverage_mem_fieldSpace {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (τ : ℝ) :
    (joinedLinearBallTangentialAverage q.S τ z.1, joinedLinearTangentialAverage q.S τ z.2) ∈
      q.fieldSpace := by
  refine ⟨?_, ?_, fun y => tangentialAverage_eq_zero hz.2.2.1 y, fun w hw => ?_⟩
  · have h₁ {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (e : Cell) :
        joinedSmoothAverage e τ u ∈ joinedLinearBallPeriodic := fun i y => by
      rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      change (u : Cell → ℝ) (y + joinedLinearTorusUnit i + _) = (u : Cell → ℝ) (y + _)
      rw [add_right_comm]
      exact hu i _
    have h₂ : joinedLinearBallRotationAverage q.S τ z.1 ∈ joinedLinearBallPeriodic := fun i y => by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      refine Eq.trans (congrArg (z.1 : Cell → ℝ) ?_) (hz.1 i
        (y.1, joinedLinearCayley (joinedLinearWidth τ / (5 * q.S)) (w : Space) y.2))
      refine Prod.ext rfl ?_
      change joinedLinearCayley _ (w : Space) (y.2 + 0) = joinedLinearCayley _ (w : Space) y.2 + 0
      rw [add_zero, add_zero]
    exact h₁ (h₁ h₂ _) _
  · exact average_mem_smallPeriodic _ _ (average_mem_smallPeriodic _ _
      (joinedLinearRotationAverage_periodic q.S hz.2.1))
  · have hw' : w.1 ∈ q.overlap := Set.notMem_compl_iff.1 hw
    change ((joinedLinearTangentialAverage q.S τ z.2 -
      q.transition (joinedLinearBallTangentialAverage q.S τ z.1) : Smooth) : Outer → ℝ) w = 0
    rw [← tangentialAverage_transition, ← map_sub]
    exact tangentialAverage_eq_zero (x := w.1) (fun y => hz.2.2.2 (w.1, y)
      (Set.notMem_compl_iff.2 hw')) w.2

end Average

end JoinedParams

end NLW

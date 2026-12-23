module

public import NLW.Acoustic.JoinedLinearShiftedMap
public import NLW.Radial.JoinedLinearDefsBallField
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cartesian derivatives of the two representations of a field

Sections 5.1 and 6.5. At fixed `ε`, on a compact set of the ball coordinates, the derivatives of
order at most `k` in the constant directions of the torus and of the variable `Y = sinh ξ ω` are
bounded, for a function on the ball, by its derivatives in the letters of the joined norms, and for
the pullback of a function of the outer variables, on a set with `κ < 1.5 K`, by the derivatives in
the outer letters at the corresponding point. The constants may depend on the whole parameter
structure `q` (including `Ω`), the set and `k`.
-/

public section

open Filter Finset
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The derivatives in the constant directions of the torus and of the space variable. -/
@[expose] noncomputable def cartesianLetter : Letters → Derivation ℝ Ball Ball
  | Sum.inl i => joinedAffineDerivation (joinedLinearTorusUnit i) 0
  | Sum.inr j => ballConstantField (ballFrame j)

section Frame

variable {Q : Set Cell}

private theorem boundAt_ball_letter {k : ℕ} (h : JoinedLinearBoundAt Q cartesianLetter k
    (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) fun f : Ball => f)
    (l : Letters) : JoinedLinearBoundAt Q cartesianLetter k
      (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 1) f)
        fun f : Ball => joinedLinearBallLetter l f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun y hy f => (h y hy _).trans
    (mul_le_mul_of_nonneg_left (smallJet_field_le _ _ _ _ _) hC)⟩

/-- On a compact set the Cartesian derivatives of a function on the ball are bounded by its
derivatives in the frame. -/
theorem boundAt_cartesian_ball (hQ : IsCompact Q) (k : ℕ) :
    JoinedLinearBoundAt Q cartesianLetter k
      (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) fun f : Ball => f := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q cartesianLetter 0
      (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) fun f : Ball => f :=
    ⟨1, zero_le_one, fun y _ f => (le_smallJet _ _ k f).trans_eq (one_mul _).symm⟩
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    refine (h₀ _).succ fun i => ?_
    match i with
    | Sum.inl i => exact boundAt_ball_letter ih (Sum.inl i)
    | Sum.inr j =>
      have h : (fun f : Ball => cartesianLetter (Sum.inr j) f) = fun f =>
          joinedLinearFrame j f - joinedLinearFrameCoefficient j *
            ∑ i, joinedLinearEulerCoefficient i * joinedLinearFrame i f := by
        funext f
        have h := ballConstantField_eq_frame j f
        rw [ballEulerField_eq_frame] at h
        exact h
      rw [h]
      exact (boundAt_ball_letter ih (Sum.inr j)).sub ((JoinedLinearBoundAt.sum _ fun i _ =>
        (boundAt_ball_letter ih (Sum.inr i)).mul_left hQ _).mul_left hQ _)

end Frame

section Direction

/-- The derivative of the direction `Y / |Y|` along a line. -/
private theorem hasDerivAt_direction {Y : Space} (hY : Y ≠ 0) (e : Space) :
    HasDerivAt (fun t : ℝ => ‖Y + t • e‖⁻¹ • (Y + t • e))
      (‖Y‖⁻¹ • (e - (⟪Y, e⟫_ℝ / ‖Y‖ ^ 2) • Y)) 0 := by
  have hn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have h₁ : HasDerivAt (fun t : ℝ => Y + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Y
  have h₂ : HasDerivAt (fun t : ℝ => ‖Y + t • e‖) (⟪Y, e⟫_ℝ / ‖Y‖) 0 := by
    have h₃ := h₁.norm_sq
    rw [zero_smul, add_zero] at h₃
    have h₄ := h₃.sqrt (by rw [zero_smul, add_zero]; exact pow_ne_zero 2 hn)
    rw [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at h₄
    refine h₄.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h₅ := (h₂.inv (by rw [zero_smul, add_zero]; exact hn)).smul h₁
  rw [zero_smul, add_zero] at h₅
  have h₆ : (fun t : ℝ => ‖Y + t • e‖)⁻¹ 0 = ‖Y‖⁻¹ := by simp
  refine h₅.congr_deriv ?_
  rw [h₆, smul_sub, smul_smul, neg_div, neg_smul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) rfl (congrArg (· • Y) ?_)
  field_simp

/-- The tangential part of a coordinate vector at a unit vector is a combination of the rotation
fields. -/
private theorem tangent_eq_sum {w : Space} (hw : ‖w‖ = 1) (j : Fin 3) :
    ballFrame j - w j • w = ∑ k, w k • (w k • ballFrame j - w j • ballFrame k) := by
  have h₁ : ∑ k, w k * w k = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq w
    rw [hw, one_pow] at h
    simpa only [← sq] using h.symm
  have h₂ : ∑ k, w k • ballFrame k = w := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  simp only [smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, h₁, one_smul]
  refine congrArg _ ((congrArg (w j • ·) h₂.symm).trans (smul_sum.trans ?_))
  exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]

/-- Every rotation field in an ordered coordinate plane is a multiple of a letter. -/
private theorem angular_eq_letter (S : ℝ) (k j : Fin 3) : ∃ (c : ℝ) (l : Fin 3), ∀ F : Smooth,
    joinedLinearAngular S (k, j) F = c • joinedSmoothLetter S (Sum.inr l) F := by
  have h₀ (i : Fin 3) : ∃ (c : ℝ) (l : Fin 3), ∀ F : Smooth,
      joinedLinearAngular S (i, i) F = c • joinedSmoothLetter S (Sum.inr l) F :=
    ⟨0, 0, fun F => by rw [joinedLinearAngular_self, zero_smul]⟩
  have h₁ (i : Fin 3) : ∃ (c : ℝ) (l : Fin 3), ∀ F : Smooth,
      joinedLinearAngular S (i, i + 1) F = c • joinedSmoothLetter S (Sum.inr l) F :=
    ⟨1, i, fun F => by rw [joinedLinearAngular_succ, one_smul]⟩
  have h₂ (i : Fin 3) : ∃ (c : ℝ) (l : Fin 3), ∀ F : Smooth,
      joinedLinearAngular S (i + 1, i) F = c • joinedSmoothLetter S (Sum.inr l) F :=
    ⟨-1, i, fun F => by rw [joinedLinearAngular_swap, joinedLinearAngular_succ, neg_one_smul]⟩
  fin_cases k <;> fin_cases j
  exacts [h₀ 0, h₁ 0, h₂ 2, h₂ 0, h₀ 1, h₁ 1, h₁ 2, h₂ 1, h₀ 2]

end Direction

namespace JoinedParams

variable (q : JoinedParams)

section Coefficients

/-- The coefficient of `∂_x` in the derivative of the pullback in the direction `j`. -/
private noncomputable def pullRadial (j : Fin 3) : Ball :=
  q.cutBall (fun y => fderiv ℝ q.ballOuter y.2 (ballFrame j)) fun y hy =>
    (((q.contDiffAt_ballOuter hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp
      y contDiffAt_snd

/-- The coefficient of the torus derivatives in the derivative of the pullback. -/
private noncomputable def pullPhase (j : Fin 3) (a : ℝ) : Ball :=
  q.cutBall (fun y => -(fderiv ℝ (fun Y => q.phaseAt (hyperbolicRadius Y)) y.2 (ballFrame j) * a))
    fun y hy => ((((contDiffAt_comp_radius q.contDiffOn_phaseAt hy).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiffAt_const).comp y contDiffAt_snd).mul contDiffAt_const |>.neg

/-- The coefficient of the rotation in the plane `(k, j)` in the derivative of the pullback. -/
private noncomputable def pullAngular (k : Fin 3) : Ball :=
  q.cutBall (fun y => q.S * ‖y.2‖⁻¹ * (‖y.2‖⁻¹ * y.2 k)) fun y hy => by
    have hn : ContDiffAt ℝ ∞ (fun y : Cell => ‖y.2‖⁻¹) y :=
      ((contDiffAt_norm ℝ hy).comp y contDiffAt_snd).inv (norm_ne_zero_iff.2 hy)
    exact (contDiffAt_const.mul hn).mul (hn.mul
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp y
        contDiffAt_snd))

end Coefficients

private theorem ballKappa_lt_ne_zero {Y : Space} (h : q.ballKappa Y ≤ 3 * q.K) : Y ≠ 0 := by
  rintro rfl
  exact absurd h (not_le.2 q.three_mul_K_lt_ballKappa_zero)

/-- The derivative of the pullback in a direction of the torus. -/
theorem outerPull_torus (i : Fin 2) (F : Smooth) :
    cartesianLetter (Sum.inl i) (q.outerPull F) =
      q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) := by
  refine Subtype.ext <| funext fun y => ?_
  let e : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)
  have h₁ : HasDerivAt (fun t : ℝ => (q.outerPull F : Cell → ℝ) (y + t • (e, (0 : Space))))
      ((cartesianLetter (Sum.inl i) (q.outerPull F) : Cell → ℝ) y) 0 := by
    have h := ((joinedSmoothAlgebra_contDiff (q.outerPull F)).differentiable (by simp)
      (y + (0 : ℝ) • ((e, 0) : Cell))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).smul_const ((e, 0) : Cell)).const_add y)
    refine h.congr_deriv ?_
    rw [zero_smul, add_zero, one_smul]
    change _ = fderiv ℝ (q.outerPull F : Cell → ℝ) y ((e, 0) + 0)
    rw [add_zero]
  have h₂ : HasDerivAt
      (fun t : ℝ => (F : Outer → ℝ) (q.readPoint y + t • ((0 : ℝ), e, (0 : Space))))
      ((joinedSmoothLetter q.S (Sum.inl i) F : Outer → ℝ) (q.readPoint y)) 0 := by
    have h := ((joinedSmoothAlgebra_contDiff F).differentiable (by simp)
      (q.readPoint y + (0 : ℝ) • ((0, e, 0) : Outer))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).smul_const ((0, e, 0) : Outer)).const_add (q.readPoint y))
    refine h.congr_deriv ?_
    rw [zero_smul, add_zero, one_smul]
    change _ = fderiv ℝ (F : Outer → ℝ) (q.readPoint y) ((0, e, 0) + 0)
    rw [add_zero]
  refine h₁.unique ((h₂.const_mul ((q.farCutoff : Cell → ℝ) y)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  have hy : (y + t • ((e, (0 : Space)) : Cell)).2 = y.2 := by simp
  change (q.outerPull F : Cell → ℝ) (y + t • ((e, (0 : Space)) : Cell)) = _
  rw [outerPull_apply, q.farCutoff_congr hy]
  refine congrArg (fun z : Outer => _ * (F : Outer → ℝ) z) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change q.ballOuter (y + t • ((e, (0 : Space)) : Cell)).2 = q.ballOuter y.2 + t • 0
    rw [hy, smul_zero, add_zero]
  · change y.1 + t • e - q.phaseAt (hyperbolicRadius (y + t • ((e, (0 : Space)) : Cell)).2) • q.Ω =
      y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω + t • e
    rw [hy, add_sub_right_comm]
  · change ‖(y + t • ((e, (0 : Space)) : Cell)).2‖⁻¹ • (y + t • ((e, (0 : Space)) : Cell)).2 =
      ‖y.2‖⁻¹ • y.2 + t • 0
    rw [hy, smul_zero, add_zero]

/-- The derivative of the pullback in a direction of the space variable, for `κ < 1.5 K`. -/
private theorem outerPull_space_apply (j : Fin 3) (F : Smooth) {y : Cell}
    (hy : q.ballKappa y.2 < 3 / 2 * q.K) :
    (cartesianLetter (Sum.inr j) (q.outerPull F) : Cell → ℝ) y =
      ((q.pullRadial j * q.outerPull (joinedSmoothRadial F) +
        ∑ i : Fin 2, q.pullPhase j (if i = 0 then q.Ω.1 else q.Ω.2) *
          q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) +
        ∑ k : Fin 3, q.pullAngular k * q.outerPull (joinedLinearAngular q.S (k, j) F) : Ball) :
          Cell → ℝ) y := by
  have hK := q.K_pos
  have hY : y.2 ≠ 0 := q.ballKappa_lt_ne_zero (by linarith)
  have hn : ‖y.2‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hone : (q.farCutoff : Cell → ℝ) y = 1 := q.farCutoff_eq_one hy.le
  let P := q.readPoint y
  let L := fderiv ℝ (F : Outer → ℝ) P
  let e := ballFrame j
  let w : Space := ‖y.2‖⁻¹ • y.2
  have hw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  let a := fderiv ℝ q.ballOuter y.2 e
  let b := fderiv ℝ (fun Y => q.phaseAt (hyperbolicRadius Y)) y.2 e
  -- the derivative of the pullback along the line
  have hline : HasDerivAt (fun t : ℝ => y.2 + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y.2
  have hslice {g : Space → ℝ} (hg : ContDiffAt ℝ ∞ g y.2) :
      HasDerivAt (fun t : ℝ => g (y.2 + t • e)) (fderiv ℝ g y.2 e) 0 := by
    have h := hg.differentiableAt (by simp)
    have h' : HasFDerivAt g (fderiv ℝ g y.2) (y.2 + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact h.hasFDerivAt
    exact h'.comp_hasDerivAt (0 : ℝ) hline
  have h₁ := hslice (q.contDiffAt_ballOuter hY)
  have h₂ := ((hslice (contDiffAt_comp_radius q.contDiffOn_phaseAt hY)).smul_const
    q.Ω).const_sub y.1
  have h₃ := hasDerivAt_direction hY e
  have hP : HasDerivAt (fun t : ℝ => q.readPoint (y + t • ((0, e) : Cell)))
      (a, -(b • q.Ω), ‖y.2‖⁻¹ • (e - (⟪y.2, e⟫_ℝ / ‖y.2‖ ^ 2) • y.2)) 0 := by
    have h : HasDerivAt (fun t : ℝ => ((q.ballOuter (y.2 + t • e),
        y.1 - q.phaseAt (hyperbolicRadius (y.2 + t • e)) • q.Ω,
          ‖y.2 + t • e‖⁻¹ • (y.2 + t • e)) : Outer))
        (a, -(b • q.Ω), ‖y.2‖⁻¹ • (e - (⟪y.2, e⟫_ℝ / ‖y.2‖ ^ 2) • y.2)) 0 :=
      h₁.prodMk (h₂.prodMk h₃)
    have hfun : (fun t : ℝ => q.readPoint (y + t • ((0, e) : Cell))) = fun t : ℝ =>
        ((q.ballOuter (y.2 + t • e), y.1 - q.phaseAt (hyperbolicRadius (y.2 + t • e)) • q.Ω,
          ‖y.2 + t • e‖⁻¹ • (y.2 + t • e)) : Outer) := by
      funext t
      have h₀ : y.1 + t • (0 : ℝ × ℝ) = y.1 := by rw [smul_zero, add_zero]
      exact Prod.ext rfl (Prod.ext (congrArg (· - q.phaseAt (hyperbolicRadius (y.2 + t • e)) • q.Ω)
        h₀) rfl)
    rw [hfun]
    exact h
  have hF : HasFDerivAt (F : Outer → ℝ) L (q.readPoint (y + (0 : ℝ) • ((0, e) : Cell))) := by
    rw [zero_smul, add_zero]
    exact ((joinedSmoothAlgebra_contDiff F).differentiable (by simp) P).hasFDerivAt
  have hpull := hF.comp_hasDerivAt (0 : ℝ) hP
  have hc : Continuous fun t : ℝ => q.ballKappa (y.2 + t • e) :=
    q.continuous_ballKappa.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (q.outerPull F : Cell → ℝ) (y + t • ((0, e) : Cell)) =
      (F : Outer → ℝ) (q.readPoint (y + t • ((0, e) : Cell))) := by
    have h : q.ballKappa (y.2 + (0 : ℝ) • e) < 3 / 2 * q.K := by rwa [zero_smul, add_zero]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact q.outerPull_eq F (y := y + t • ((0, e) : Cell)) ht.le
  have hD : HasDerivAt (fun t : ℝ => (q.outerPull F : Cell → ℝ) (y + t • ((0, e) : Cell)))
      ((cartesianLetter (Sum.inr j) (q.outerPull F) : Cell → ℝ) y) 0 := by
    have h := ((joinedSmoothAlgebra_contDiff (q.outerPull F)).differentiable (by simp)
      (y + (0 : ℝ) • ((0, e) : Cell))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).smul_const ((0, e) : Cell)).const_add y)
    refine h.congr_deriv ?_
    rw [zero_smul, add_zero, one_smul]
    change _ = fderiv ℝ (q.outerPull F : Cell → ℝ) y ((0, e) + 0)
    rw [add_zero]
  rw [hD.unique (hpull.congr_of_eventuallyEq hnear)]
  -- the derivative of `F` in the letters
  have hτ : ‖y.2‖⁻¹ • (e - (⟪y.2, e⟫_ℝ / ‖y.2‖ ^ 2) • y.2) =
      ∑ k, (‖y.2‖⁻¹ * w k) • (w k • e - w j • ballFrame k) := by
    have hinner : ⟪y.2, e⟫_ℝ = y.2 j := by
      change ⟪y.2, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ = _
      simp [PiLp.inner_apply]
    have hwj : w j = ‖y.2‖⁻¹ * y.2 j := rfl
    have h : (⟪y.2, e⟫_ℝ / ‖y.2‖ ^ 2) • y.2 = w j • w := by
      change _ = w j • ‖y.2‖⁻¹ • y.2
      rw [hinner, hwj, smul_smul]
      refine congrArg (· • y.2) ?_
      field_simp
    rw [h, tangent_eq_sum hw, smul_sum]
    exact sum_congr rfl fun k _ => smul_smul _ _ _
  have hang (k : Fin 3) : (joinedLinearAngular q.S (k, j) F : Outer → ℝ) P =
      q.S⁻¹ * L (0, 0, w k • e - w j • ballFrame k) := by
    change fderiv ℝ (F : Outer → ℝ) P (0 + joinedLinearPlane q.S (k, j) P) = _
    have hsmul (c : ℝ) (v : Outer) : c * L v = L (c • v) := by rw [map_smul, smul_eq_mul]
    rw [zero_add, joinedLinearPlane_apply, hsmul]
    exact congrArg L (Prod.ext (smul_zero (q.S⁻¹)).symm (Prod.ext (smul_zero (q.S⁻¹)).symm rfl))
  have hsplit : L (a, -(b • q.Ω), ‖y.2‖⁻¹ • (e - (⟪y.2, e⟫_ℝ / ‖y.2‖ ^ 2) • y.2)) =
      a * L (1, 0, 0) + (-(b * q.Ω.1) * L (0, (1, 0), 0) + -(b * q.Ω.2) * L (0, (0, 1), 0)) +
        ∑ k, ‖y.2‖⁻¹ * w k * L (0, 0, w k • e - w j • ballFrame k) := by
    have hsmul (c : ℝ) (v : Outer) : c * L v = L (c • v) := by rw [map_smul, smul_eq_mul]
    rw [hτ]
    simp only [hsmul, ← map_sum, ← map_add]
    refine congrArg L (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sum,
        Prod.fst_sum, smul_zero, sum_const_zero, add_zero, zero_add]
      refine Prod.ext ?_ ?_ <;> simp
    · simp [Prod.snd_sum]
  refine hsplit.trans ?_
  have hx : (joinedSmoothRadial F : Outer → ℝ) P = L (1, 0, 0) := by
    change L ((1, 0, 0) + 0) = _
    rw [add_zero]
  have hθ (i : Fin 2) : (joinedSmoothLetter q.S (Sum.inl i) F : Outer → ℝ) P =
      L (0, (if i = 0 then (1, 0) else (0, 1)), 0) := by
    change L ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0) = _
    rw [add_zero]
  have hcut (g : Cell → ℝ) (hg) : (q.cutBall g hg : Cell → ℝ) y = g y := by
    change (q.farCutoff : Cell → ℝ) y * g y = _
    rw [hone, one_mul]
  have hval (G : Smooth) : (q.outerPull G : Cell → ℝ) y = (G : Outer → ℝ) P :=
    q.outerPull_eq G hy.le
  change _ = (q.pullRadial j : Cell → ℝ) y * (q.outerPull (joinedSmoothRadial F) : Cell → ℝ) y +
    ((∑ i : Fin 2, q.pullPhase j (if i = 0 then q.Ω.1 else q.Ω.2) *
      q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) : Ball) : Cell → ℝ) y +
    ((∑ k : Fin 3, q.pullAngular k * q.outerPull (joinedLinearAngular q.S (k, j) F) : Ball) :
      Cell → ℝ) y
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [Fin.sum_univ_two]
  change _ = (q.pullRadial j : Cell → ℝ) y * (q.outerPull (joinedSmoothRadial F) : Cell → ℝ) y +
    ((q.pullPhase j (if (0 : Fin 2) = 0 then q.Ω.1 else q.Ω.2) : Cell → ℝ) y *
      (q.outerPull (joinedSmoothLetter q.S (Sum.inl 0) F) : Cell → ℝ) y +
     (q.pullPhase j (if (1 : Fin 2) = 0 then q.Ω.1 else q.Ω.2) : Cell → ℝ) y *
      (q.outerPull (joinedSmoothLetter q.S (Sum.inl 1) F) : Cell → ℝ) y) +
    ∑ k : Fin 3, (q.pullAngular k : Cell → ℝ) y *
      (q.outerPull (joinedLinearAngular q.S (k, j) F) : Cell → ℝ) y
  simp only [hval, hx, hθ, hang, pullRadial, pullPhase, pullAngular, hcut]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => ?_)
  change _ = q.S * ‖y.2‖⁻¹ * (‖y.2‖⁻¹ * y.2 k) * (q.S⁻¹ * _)
  change ‖y.2‖⁻¹ * (‖y.2‖⁻¹ * y.2 k) * _ = _
  have hS := q.S_pos.ne'
  field_simp

private theorem outerPull_space_eventuallyEq (j : Fin 3) (F : Smooth) {y : Cell}
    (hy : q.ballKappa y.2 < 3 / 2 * q.K) :
    (cartesianLetter (Sum.inr j) (q.outerPull F) : Cell → ℝ) =ᶠ[𝓝 y]
      ((q.pullRadial j * q.outerPull (joinedSmoothRadial F) +
        ∑ i : Fin 2, q.pullPhase j (if i = 0 then q.Ω.1 else q.Ω.2) *
          q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) +
        ∑ k : Fin 3, q.pullAngular k * q.outerPull (joinedLinearAngular q.S (k, j) F) : Ball) :
          Cell → ℝ) :=
  ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hy)).mono
    fun _ hz => q.outerPull_space_apply j F hz

section Bound

variable {q} {Q : Set Cell}

private theorem boundAt_outer_letter {k : ℕ} (h : JoinedLinearBoundAt Q cartesianLetter k
    (fun y F => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k F) q.outerPull)
    (l : Option Letters) : JoinedLinearBoundAt Q cartesianLetter k
      (fun y F => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter (k + 1) F)
        fun F => q.outerPull (q.outerLetter l F) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun y hy F => (h y hy _).trans
    (mul_le_mul_of_nonneg_left (smallJet_field_le _ _ _ _ _) hC)⟩

/-- On a compact set where `κ < 1.5 K` the Cartesian derivatives of the pullback of an outer
function are bounded by its derivatives in the outer letters at the corresponding point. -/
theorem boundAt_cartesian_pull (hQ : IsCompact Q) (hQ' : ∀ y ∈ Q, q.ballKappa y.2 < 3 / 2 * q.K)
    (k : ℕ) : JoinedLinearBoundAt Q cartesianLetter k
      (fun y F => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k F) q.outerPull := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q cartesianLetter 0
      (fun y F => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k F) q.outerPull := by
    refine ⟨1, zero_le_one, fun y hy F => ?_⟩
    change |(q.outerPull F : Cell → ℝ) y| ≤ _
    rw [q.outerPull_eq F (hQ' y hy).le, one_mul]
    exact le_smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k F
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    refine (h₀ _).succ fun i => ?_
    match i with
    | Sum.inl i =>
      simp only [q.outerPull_torus]
      exact boundAt_outer_letter ih (some (Sum.inl i))
    | Sum.inr j =>
      refine JoinedLinearBoundAt.congr ?_ fun y hy F =>
        q.outerPull_space_eventuallyEq j F (hQ' y hy)
      refine ((JoinedLinearBoundAt.mul_left hQ _ (boundAt_outer_letter ih none)).add
        (.sum _ fun i _ => .mul_left hQ _ (boundAt_outer_letter ih (some (Sum.inl i))))).add
          (.sum _ fun k' _ => .mul_left hQ _ ?_)
      obtain ⟨c, l, h⟩ := angular_eq_letter q.S k' j
      simp only [h, map_smul]
      exact (boundAt_outer_letter ih (some (Sum.inr l))).const_smul c

end Bound

end JoinedParams

end NLW

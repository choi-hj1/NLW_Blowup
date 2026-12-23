module

public import NLW.Acoustic.JoinedLinearShiftedRead
public import NLW.Acoustic.JoinedLinearSeedLocalRates
import all NLW.Acoustic.JoinedLinearShiftedPull
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frame of the ball on functions of the outer variables

Section 5.1. Below the interface a joined field is read in the ball coordinates as `d_b⁻¹ F(x, Θ + Ω
H_b / ε, ω)`. For `κ < 1.5 K` and `Y ≠ 0` the file computes the derivative along the vector `E_i` of
the frame of the ball of the two factors: of the reciprocal of the amplitude, with the logarithmic
derivative of the amplitude as coefficient, and of the pullback of `F`, as a combination of `∂_x F`,
the torus derivatives and the rotations of `F` with the coefficients `-2 κ / ε`, the derivative of
the phase and `J / (ε sinh ξ)`. -/

public section

open Filter Finset
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

open JoinedParams

/-- The vector `E_i` of the frame of the ball at `Y`. -/
@[expose] noncomputable def seedFrameVector (i : Fin 3) (Y : Space) : Space :=
  ballFrame i + (Y i / (1 + joinedHyperboloidTime Y)) • Y

private theorem time_pos (Y : Space) : 0 < joinedHyperboloidTime Y := by
  unfold joinedHyperboloidTime
  positivity

private theorem time_sq (Y : Space) : joinedHyperboloidTime Y ^ 2 = 1 + ‖Y‖ ^ 2 := by
  unfold joinedHyperboloidTime
  exact Real.sq_sqrt (by positivity)

private theorem inner_ballFrame (Y : Space) (i : Fin 3) : ⟪Y, ballFrame i⟫_ℝ = Y i := by
  change ⟪Y, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = _
  simp [PiLp.inner_apply]

/-- The pairing of `E_i` with the position is `Y_i cosh ξ`. -/
private theorem inner_frameVector (i : Fin 3) (Y : Space) :
    ⟪Y, seedFrameVector i Y⟫_ℝ = Y i * joinedHyperboloidTime Y := by
  have h₁ := time_pos Y
  have h₂ : ‖Y‖ ^ 2 = joinedHyperboloidTime Y ^ 2 - 1 := by rw [time_sq]; ring
  rw [seedFrameVector, inner_add_right, inner_ballFrame, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h₂]
  field_simp
  ring

/-- The frame on a function of the hyperbolic radius: the radial derivative times `ω_i`. -/
theorem fderiv_radius_frameVector {g : ℝ → ℝ} {g' : ℝ} {Y : Space} (hY : Y ≠ 0)
    (hg : HasDerivAt g g' (hyperbolicRadius Y)) (i : Fin 3) :
    fderiv ℝ (fun Y => g (hyperbolicRadius Y)) Y (seedFrameVector i Y) = g' * (‖Y‖⁻¹ * Y i) := by
  have hn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  set w := seedFrameVector i Y with hw
  have h₁ : HasDerivAt (fun t : ℝ => Y + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add Y
  have h₂ : HasDerivAt (fun t : ℝ => ‖Y + t • w‖) (⟪Y, w⟫_ℝ / ‖Y‖) 0 := by
    have h₃ := h₁.norm_sq
    rw [zero_smul, add_zero] at h₃
    have h₄ := h₃.sqrt (by rw [zero_smul, add_zero]; exact pow_ne_zero 2 hn)
    rw [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at h₄
    refine h₄.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h₀ : Y + (0 : ℝ) • w = Y := by rw [zero_smul, add_zero]
  have h₃ : HasDerivAt (fun t : ℝ => hyperbolicRadius (Y + t • w))
      ((joinedHyperboloidTime Y)⁻¹ * (⟪Y, w⟫_ℝ / ‖Y‖)) 0 := by
    have h := (Real.hasDerivAt_arsinh ‖Y + (0 : ℝ) • w‖).comp (0 : ℝ) h₂
    rw [h₀] at h
    exact h
  have h₄ : HasDerivAt (fun t : ℝ => g (hyperbolicRadius (Y + t • w)))
      (g' * ((joinedHyperboloidTime Y)⁻¹ * (⟪Y, w⟫_ℝ / ‖Y‖))) 0 := by
    have h : HasDerivAt g g' (hyperbolicRadius (Y + (0 : ℝ) • w)) := by rwa [h₀]
    exact h.comp (0 : ℝ) h₃
  have h₅ : DifferentiableAt ℝ (fun Y => g (hyperbolicRadius Y)) (Y + (0 : ℝ) • w) := by
    rw [h₀]
    exact hg.differentiableAt.comp Y
      ((contDiffAt_hyperbolicRadius hY).differentiableAt (by simp))
  have h₆ : HasDerivAt (fun t : ℝ => g (hyperbolicRadius (Y + t • w)))
      (fderiv ℝ (fun Y => g (hyperbolicRadius Y)) (Y + (0 : ℝ) • w) w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun Y => g (hyperbolicRadius Y)) h₅.hasFDerivAt h₁
  have h₇ := h₆.unique h₄
  rw [h₀] at h₇
  rw [h₇, hw, inner_frameVector]
  have := (time_pos Y).ne'
  field_simp

/-- The frame of the ball in terms of the derivative. -/
theorem joinedLinearFrame_eq_fderiv (i : Fin 3) (u : Ball) (y : Cell) :
    (joinedLinearFrame i u : Cell → ℝ) y =
      fderiv ℝ (u : Cell → ℝ) y (0, seedFrameVector i y.2) := by
  change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame i) + 0) +
    y.2 i / (1 + joinedHyperboloidTime y.2) * fderiv ℝ (u : Cell → ℝ) y (0 + (0, y.2)) = _
  rw [add_zero, zero_add, ← smul_eq_mul, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ rfl)
  change (0 : ℝ × ℝ) + (y.2 i / (1 + joinedHyperboloidTime y.2)) • (0 : ℝ × ℝ) = 0
  rw [smul_zero, add_zero]

/-- The frame of a function of the space variable. -/
private theorem frame_of_eventuallyEq {u : Ball} {g : Space → ℝ} {y : Cell}
    (hg : DifferentiableAt ℝ g y.2) (h : (u : Cell → ℝ) =ᶠ[𝓝 y] fun y => g y.2) (i : Fin 3) :
    (joinedLinearFrame i u : Cell → ℝ) y = fderiv ℝ g y.2 (seedFrameVector i y.2) := by
  rw [joinedLinearFrame_eq_fderiv, h.fderiv_eq]
  have h₁ := (hg.hasFDerivAt.comp y hasFDerivAt_snd).fderiv
  change fderiv ℝ (g ∘ Prod.snd) y _ = _
  rw [h₁]
  rfl

/-- The frame in terms of the derivatives along the coordinate vectors. -/
private theorem frame_eq_cartesian (i : Fin 3) (u : Ball) (y : Cell) :
    (joinedLinearFrame i u : Cell → ℝ) y =
      ∑ j, seedFrameVector i y.2 j * (cartesianLetter (Sum.inr j) u : Cell → ℝ) y := by
  have h₁ (j : Fin 3) : (cartesianLetter (Sum.inr j) u : Cell → ℝ) y =
      fderiv ℝ (u : Cell → ℝ) y (0, ballFrame j) := by
    change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame j) + 0) = _
    rw [add_zero]
  have h₂ : ((0 : ℝ × ℝ), seedFrameVector i y.2) =
      ∑ j, seedFrameVector i y.2 j • ((0 : ℝ × ℝ), ballFrame j) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr _).symm
  rw [joinedLinearFrame_eq_fderiv, h₂, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, h₁]

/-- The frame of a function of the space variable, summed over the coordinate vectors. -/
private theorem sum_fderiv (g : Space → ℝ) (i : Fin 3) (Y : Space) :
    ∑ j, seedFrameVector i Y j * fderiv ℝ g Y (ballFrame j) =
      fderiv ℝ g Y (seedFrameVector i Y) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (seedFrameVector i Y)
  conv_rhs => rw [← h, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; rfl

/-- The rotations in the direction of the position cancel. -/
private theorem sum_rotation (i : Fin 3) (Y : Space) {C : Fin 3 → Fin 3 → ℝ}
    (hC : ∀ j k, C j k = -C k j) :
    ∑ j, seedFrameVector i Y j * ∑ k, Y k * C k j = ∑ k, Y k * C k i := by
  have h₁ (j : Fin 3) : seedFrameVector i Y j =
      (if j = i then 1 else 0) + Y i / (1 + joinedHyperboloidTime Y) * Y j := by
    rw [seedFrameVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    change EuclideanSpace.basisFun (Fin 3) ℝ i j = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have h₂ : ∑ j, Y j * ∑ k, Y k * C k j = 0 := by
    have h₃ : ∑ j, Y j * ∑ k, Y k * C k j = -∑ j, Y j * ∑ k, Y k * C k j := by
      conv_lhs => simp only [mul_sum]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [hC k j]; ring
    linarith only [h₃]
  simp only [h₁, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    mul_assoc, ← mul_sum, h₂, mul_zero, add_zero]

namespace JoinedParams

variable (q : JoinedParams)

/-- The logarithmic derivative of the amplitude at the radius `s`. -/
@[expose] noncomputable def seedGrowthAt (s : ℝ) : ℝ :=
  (Real.cosh s / Real.sinh s - radialConjugationB q.α) * (radialA q.α (q.v s))⁻¹

/-- The derivative of the phase at the radius `s`, up to the sign. -/
@[expose] noncomputable def seedPhaseAt (s : ℝ) : ℝ :=
  q.ε⁻¹ * (((1 + 2 * q.α) * q.v s - √(1 + 2 * q.α)) * (radialA q.α (q.v s))⁻¹)

private theorem hasDerivAt_phaseAt (s : ℝ) : HasDerivAt q.phaseAt (-q.seedPhaseAt s) s := by
  have hc : Continuous fun u => ((1 + 2 * q.α) * q.v u - Real.sqrt (1 + 2 * q.α)) /
      radialA q.α (q.v u) :=
    ((continuous_const.mul q.slope.smooth.continuous).sub continuous_const).div
      q.contDiff_radialA.continuous fun u => (q.coefficient_bounds u).2.1.ne'
  refine ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul
      (-(1 / q.ε))).congr_deriv ?_
  rw [seedPhaseAt, one_div, div_eq_mul_inv, neg_mul]

private theorem hasDerivAt_amplitudeAt_inv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => (q.amplitudeAt s)⁻¹) (-(q.seedGrowthAt s * (q.amplitudeAt s)⁻¹)) s := by
  have hc : ContinuousOn (fun u => (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
      radialA q.α (q.v u)) (Set.Ioi 0) :=
    ((Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn fun u hu =>
      (Real.sinh_pos_iff.2 hu).ne').sub continuousOn_const).div
        q.contDiff_radialA.continuous.continuousOn fun u _ => (q.coefficient_bounds u).2.1.ne'
  have hi : IntervalIntegrable (fun u => (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
      radialA q.α (q.v u)) MeasureTheory.volume q.xiCut s := by
    refine ContinuousOn.intervalIntegrable (hc.mono fun u hu => ?_)
    exact (lt_min q.xiCut_pos hs).trans_le hu.1
  have h₁ := (intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hs) (hc.continuousAt (Ioi_mem_nhds hs))).exp
  have h₂ := h₁.inv (Real.exp_pos _).ne'
  refine h₂.congr_deriv ?_
  have h₃ := (Real.exp_pos (∫ u in q.xiCut..s, (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
    radialA q.α (q.v u))).ne'
  rw [seedGrowthAt, amplitudeAt]
  field_simp

private theorem hasDerivAt_ballOuterAt (s : ℝ) :
    HasDerivAt (fun s => (radialKappa q.α q.L s - 1) / q.ε)
      (-(2 * radialKappa q.α q.L s) * q.ε⁻¹) s := by
  have h := ((((hasDerivAt_id' s).const_mul (-2)).exp.div_const (q.α * q.L)).sub_const 1).div_const q.ε
  refine h.congr_deriv ?_
  rw [radialKappa]
  ring

/-- The frame on the reciprocal of the amplitude, for `κ < 1.5 K`. -/
theorem frame_amplitudeInverse (i : Fin 3) {y : Cell} (hy : q.ballKappa y.2 < 3 / 2 * q.K)
    (hY : y.2 ≠ 0) : (joinedLinearFrame i q.amplitudeInverse : Cell → ℝ) y =
      -(q.seedGrowthAt (hyperbolicRadius y.2) * (q.amplitudeAt (hyperbolicRadius y.2))⁻¹) *
        (‖y.2‖⁻¹ * y.2 i) := by
  have h₀ := q.hasDerivAt_amplitudeAt_inv (hyperbolicRadius_pos hY)
  have h₁ : (q.amplitudeInverse : Cell → ℝ) =ᶠ[𝓝 y]
      fun y => (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ := by
    filter_upwards [(q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds hy)] with w hw
    change (q.farCutoff : Cell → ℝ) w * _ = _
    rw [q.farCutoff_eq_one (le_of_lt hw), one_mul]
  rw [frame_of_eventuallyEq (g := fun Y => (q.amplitudeAt (hyperbolicRadius Y))⁻¹) ?_ h₁,
    fderiv_radius_frameVector hY h₀]
  exact h₀.differentiableAt.comp y.2 ((contDiffAt_hyperbolicRadius hY).differentiableAt (by simp))

/-- The frame on the pullback of a function of the outer variables, for `κ < 1.5 K`. -/
theorem frame_outerPull (i : Fin 3) (F : Smooth) {y : Cell} (hy : q.ballKappa y.2 < 3 / 2 * q.K)
    (hY : y.2 ≠ 0) : (joinedLinearFrame i (q.outerPull F) : Cell → ℝ) y =
      ‖y.2‖⁻¹ * y.2 i * (-(2 * q.ballKappa y.2) * q.ε⁻¹ *
          (joinedSmoothRadial F : Outer → ℝ) (q.readPoint y) +
        q.seedPhaseAt (hyperbolicRadius y.2) *
          (q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) F : Outer → ℝ) (q.readPoint y) +
            q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) F : Outer → ℝ) (q.readPoint y))) +
      q.S * ‖y.2‖⁻¹ * ∑ k, ‖y.2‖⁻¹ * y.2 k *
        (joinedLinearAngular q.S (k, i) F : Outer → ℝ) (q.readPoint y) := by
  have hone : (q.farCutoff : Cell → ℝ) y = 1 := q.farCutoff_eq_one hy.le
  have hcut (g : Cell → ℝ) (hg) : (q.cutBall g hg : Cell → ℝ) y = g y := by
    change (q.farCutoff : Cell → ℝ) y * g y = _
    rw [hone, one_mul]
  have hval (G : Smooth) : (q.outerPull G : Cell → ℝ) y = (G : Outer → ℝ) (q.readPoint y) :=
    q.outerPull_eq G hy.le
  set A := (joinedSmoothRadial F : Outer → ℝ) (q.readPoint y)
  set B₀ := (joinedSmoothLetter q.S (Sum.inl 0) F : Outer → ℝ) (q.readPoint y)
  set B₁ := (joinedSmoothLetter q.S (Sum.inl 1) F : Outer → ℝ) (q.readPoint y)
  let C (k j : Fin 3) : ℝ := (joinedLinearAngular q.S (k, j) F : Outer → ℝ) (q.readPoint y)
  let b : Space → ℝ := fun Y => q.phaseAt (hyperbolicRadius Y)
  have hC (j k : Fin 3) : C j k = -C k j :=
    congrArg (fun G : Smooth => (G : Outer → ℝ) (q.readPoint y)) (by
      rw [joinedLinearAngular_swap] :
        joinedLinearAngular q.S (j, k) F = -joinedLinearAngular q.S (k, j) F)
  have h₁ (j : Fin 3) : (cartesianLetter (Sum.inr j) (q.outerPull F) : Cell → ℝ) y =
      fderiv ℝ q.ballOuter y.2 (ballFrame j) * A -
        fderiv ℝ b y.2 (ballFrame j) * (q.Ω.1 * B₀ + q.Ω.2 * B₁) +
          q.S * ‖y.2‖⁻¹ * ‖y.2‖⁻¹ * ∑ k, y.2 k * C k j := by
    rw [q.outerPull_space_apply j F hy]
    change (q.pullRadial j : Cell → ℝ) y * (q.outerPull (joinedSmoothRadial F) : Cell → ℝ) y +
      ((∑ i : Fin 2, q.pullPhase j (if i = 0 then q.Ω.1 else q.Ω.2) *
        q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) : Ball) : Cell → ℝ) y +
      ((∑ k : Fin 3, q.pullAngular k * q.outerPull (joinedLinearAngular q.S (k, j) F) : Ball) :
        Cell → ℝ) y = _
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rw [Fin.sum_univ_two]
    change (q.pullRadial j : Cell → ℝ) y * (q.outerPull (joinedSmoothRadial F) : Cell → ℝ) y +
      ((q.pullPhase j (if (0 : Fin 2) = 0 then q.Ω.1 else q.Ω.2) : Cell → ℝ) y *
        (q.outerPull (joinedSmoothLetter q.S (Sum.inl 0) F) : Cell → ℝ) y +
       (q.pullPhase j (if (1 : Fin 2) = 0 then q.Ω.1 else q.Ω.2) : Cell → ℝ) y *
        (q.outerPull (joinedSmoothLetter q.S (Sum.inl 1) F) : Cell → ℝ) y) +
      ∑ k : Fin 3, (q.pullAngular k : Cell → ℝ) y *
        (q.outerPull (joinedLinearAngular q.S (k, j) F) : Cell → ℝ) y = _
    simp only [hval, pullRadial, pullPhase, pullAngular, hcut, mul_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun k _ => ?_)
    · change _ * A + (-(_ * q.Ω.1) * B₀ + -(_ * q.Ω.2) * B₁) = _
      ring
    · change _ * C k j = _ * (y.2 k * C k j)
      ring
  have h₂ := fderiv_radius_frameVector hY (q.hasDerivAt_ballOuterAt (hyperbolicRadius y.2)) i
  have h₃ := fderiv_radius_frameVector hY (q.hasDerivAt_phaseAt (hyperbolicRadius y.2)) i
  rw [frame_eq_cartesian]
  simp only [h₁]
  have h₄ : ∑ j, seedFrameVector i y.2 j * (fderiv ℝ q.ballOuter y.2 (ballFrame j) * A -
        fderiv ℝ b y.2 (ballFrame j) * (q.Ω.1 * B₀ + q.Ω.2 * B₁) +
          q.S * ‖y.2‖⁻¹ * ‖y.2‖⁻¹ * ∑ k, y.2 k * C k j) =
      (∑ j, seedFrameVector i y.2 j * fderiv ℝ q.ballOuter y.2 (ballFrame j)) * A -
        (∑ j, seedFrameVector i y.2 j * fderiv ℝ b y.2 (ballFrame j)) * (q.Ω.1 * B₀ + q.Ω.2 * B₁) +
          q.S * ‖y.2‖⁻¹ * ‖y.2‖⁻¹ * ∑ j, seedFrameVector i y.2 j * ∑ k, y.2 k * C k j := by
    rw [sum_mul, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h₄, sum_fderiv, sum_fderiv, sum_rotation i y.2 hC]
  have h₅ : fderiv ℝ q.ballOuter y.2 (seedFrameVector i y.2) =
      -(2 * q.ballKappa y.2) * q.ε⁻¹ * (‖y.2‖⁻¹ * y.2 i) := h₂
  have h₆ : fderiv ℝ b y.2 (seedFrameVector i y.2) =
      -q.seedPhaseAt (hyperbolicRadius y.2) * (‖y.2‖⁻¹ * y.2 i) := h₃
  have h₇ : ∑ k, ‖y.2‖⁻¹ * y.2 k * C k i = ‖y.2‖⁻¹ * ∑ k, y.2 k * C k i := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h₅, h₆]
  change _ = _ + q.S * ‖y.2‖⁻¹ * ∑ k, ‖y.2‖⁻¹ * y.2 k * C k i
  rw [h₇]
  ring

end JoinedParams

end NLW

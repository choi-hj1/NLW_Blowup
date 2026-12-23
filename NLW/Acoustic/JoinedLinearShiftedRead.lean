module

public import NLW.Acoustic.JoinedLinearShiftedPull
public import NLW.Radial.JoinedLinearDefsSpace
import all NLW.Radial.JoinedHighOrderActualFields
import NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A joined field as a function of the ball coordinates

Section 5.1, (5.2), and Section 6.5. A joined field `z = (f, F)` defines one function of `(Θ, Y)`,
`Y = sinh ξ ω`: it is `f` for `κ ≥ K` and `d_b⁻¹ F(x, Θ + Ω H_b / ε, ω)` for `κ < K`. Since the two
representations agree near the interface this function is smooth, also far beyond the interface. The
file defines it, and the corresponding function of a joined source with the factor `4 κ / (d_b ε²)`.
For joined fields it proves smoothness and periodicity and bounds the Cartesian derivatives, on
compact sets on either side of the interface, by the derivatives which enter the joined norms.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The function of the ball coordinates of a joined field. -/
@[expose] noncomputable def readField (z : Ball × Smooth) (y : Cell) : ℝ :=
  open Classical in
  if q.K ≤ q.ballKappa y.2 then (z.1 : Cell → ℝ) y
  else (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ * (z.2 : Outer → ℝ) (q.readPoint y)

/-- The factor `d_b ε² / (4 κ)` between the two representations of a source, for all positive
`ξ`. -/
@[expose] noncomputable def sourceFactorAt (Y : Space) : ℝ :=
  q.amplitudeAt (hyperbolicRadius Y) * (q.ε ^ 2 / (4 * q.ballKappa Y))

/-- The function of the ball coordinates of a joined source. -/
@[expose] noncomputable def readSource (h : Ball × Smooth) (y : Cell) : ℝ :=
  open Classical in
  if q.K ≤ q.ballKappa y.2 then (h.1 : Cell → ℝ) y
  else (q.sourceFactorAt y.2)⁻¹ * (h.2 : Outer → ℝ) (q.readPoint y)

theorem sourceFactorAt_pos (Y : Space) : 0 < q.sourceFactorAt Y :=
  mul_pos (q.amplitudeAt_pos _)
    (div_pos (pow_pos q.eps_pos 2) (mul_pos four_pos (q.ballKappa_pos Y)))

section Regular

theorem contDiffAt_amplitude_inv {y : Cell} (hy : y.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Cell => (q.amplitudeAt (hyperbolicRadius y.2))⁻¹) y :=
  ((contDiffAt_comp_radius q.contDiffOn_amplitudeAt hy).inv (q.amplitudeAt_pos _).ne').comp y
    contDiffAt_snd

/-- The inverse amplitude, cut off near the center. -/
@[expose] noncomputable def amplitudeInverse : Ball :=
  q.cutBall (fun y => (q.amplitudeAt (hyperbolicRadius y.2))⁻¹) fun _ hy =>
    q.contDiffAt_amplitude_inv hy

/-- The part of a joined field given by the outer function, as a function on the ball. -/
@[expose] noncomputable def readOuter : Smooth →ₗ[ℝ] Ball :=
  LinearMap.mulLeft ℝ q.amplitudeInverse ∘ₗ q.outerPull

theorem readOuter_apply (F : Smooth) : q.readOuter F = q.amplitudeInverse * q.outerPull F := rfl

theorem readOuter_eq (F : Smooth) {y : Cell} (h : q.ballKappa y.2 ≤ 3 / 2 * q.K) :
    (q.readOuter F : Cell → ℝ) y =
      (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ * (F : Outer → ℝ) (q.readPoint y) := by
  change (q.farCutoff : Cell → ℝ) y * (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ *
    (q.outerPull F : Cell → ℝ) y = _
  rw [q.farCutoff_eq_one h, one_mul, q.outerPull_eq F h]

/-- The function of a joined field, as a linear map into the smooth functions on the ball. -/
@[expose] noncomputable def readBall : Ball × Smooth →ₗ[ℝ] Ball :=
  LinearMap.mulLeft ℝ q.ballOuterCutoff ∘ₗ LinearMap.fst ℝ Ball Smooth +
    LinearMap.mulLeft ℝ (1 - q.ballOuterCutoff) ∘ₗ q.readOuter ∘ₗ LinearMap.snd ℝ Ball Smooth

theorem readBall_apply (z : Ball × Smooth) :
    q.readBall z = q.ballOuterCutoff * z.1 + (1 - q.ballOuterCutoff) * q.readOuter z.2 := rfl

private theorem ballOuterCutoff_eq (y : Cell) : (q.ballOuterCutoff : Cell → ℝ) y =
    1 - joinedShellErrorCutoff q.K (q.ballKappa y.2) := rfl

private theorem readBall_value (z : Ball × Smooth) (y : Cell) : (q.readBall z : Cell → ℝ) y =
    (q.ballOuterCutoff : Cell → ℝ) y * (z.1 : Cell → ℝ) y +
      (1 - (q.ballOuterCutoff : Cell → ℝ) y) * (q.readOuter z.2 : Cell → ℝ) y := rfl

/-- For `κ ≤ 1.1 K` the function of a joined field is given by the outer function. -/
theorem readBall_eq_outer (z : Ball × Smooth) {y : Cell} (h : q.ballKappa y.2 ≤ 11 / 10 * q.K) :
    (q.readBall z : Cell → ℝ) y = (q.readOuter z.2 : Cell → ℝ) y := by
  rw [readBall_value, ballOuterCutoff_eq, joinedShellErrorCutoff_eq_one q.K_pos (by linarith)]
  ring

/-- On the overlap `0.9 K < κ < 1.5 K` the outer function of a joined field read in the ball
coordinates is the function on the ball. -/
theorem readOuter_eq_ball {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) {y : Cell}
    (h₁ : 9 / 10 * q.K < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) :
    (q.readOuter z.2 : Cell → ℝ) y = (z.1 : Cell → ℝ) y := by
  have hK := q.K_pos
  have hY : y.2 ≠ 0 := by
    intro h
    rw [h] at h₂
    linarith [q.three_mul_K_lt_ballKappa_zero]
  have hx : 1 + q.ε * q.ballOuter y.2 = q.ballKappa y.2 := by
    rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hmem : q.ballOuter y.2 ∈ q.overlap := q.mem_overlap.2 (by rw [hx]; exact ⟨h₁, h₂⟩)
  have hxi := q.xi_ballOuter (Y := y.2) (by linarith) (by linarith)
  have hagree : (z.2 : Outer → ℝ) (q.readPoint y) =
      (q.transition z.1 : Outer → ℝ) (q.readPoint y) :=
    sub_eq_zero.1 (hz.2.2.2 (q.readPoint y) (not_not_intro hmem))
  have hpoint : ((q.readPoint y).2.1 + q.phase (q.readPoint y).1 • q.Ω,
      q.radius (q.readPoint y).1 • (q.readPoint y).2.2) = y := by
    refine Prod.ext ?_ ?_
    · change y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω +
        q.phaseAt (q.xi (q.ballOuter y.2)) • q.Ω = y.1
      rw [hxi, sub_add_cancel]
    · change Real.sinh (q.xi (q.ballOuter y.2)) • ‖y.2‖⁻¹ • y.2 = y.2
      rw [hxi, hyperbolicRadius, Real.sinh_arsinh, smul_inv_smul₀ (norm_ne_zero_iff.2 hY)]
  have hamp : q.amplitude (q.readPoint y).1 = q.amplitudeAt (hyperbolicRadius y.2) := by
    change q.amplitudeAt (q.xi (q.ballOuter y.2)) = _
    rw [hxi]
  rw [q.readOuter_eq _ h₂.le, hagree, transition_apply, hpoint, hamp,
    inv_mul_cancel_left₀ (q.amplitudeAt_pos _).ne']

/-- For `κ > 0.9 K` the function of a joined field is given by the function on the ball. -/
theorem readBall_eq_ball {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) {y : Cell}
    (h : 9 / 10 * q.K < q.ballKappa y.2) : (q.readBall z : Cell → ℝ) y = (z.1 : Cell → ℝ) y := by
  have hK := q.K_pos
  rw [readBall_value]
  rcases lt_or_ge (q.ballKappa y.2) (3 / 2 * q.K) with h' | h'
  · rw [q.readOuter_eq_ball hz h h']
    ring
  · rw [ballOuterCutoff_eq, joinedShellErrorCutoff_eq_zero hK (by linarith)]
    ring

/-- The function of a joined field is smooth: it is the value of the linear map `readBall`. -/
theorem readField_eq_readBall {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) :
    q.readField z = (q.readBall z : Cell → ℝ) := by
  have hK := q.K_pos
  funext y
  unfold readField
  split_ifs with h
  · exact (q.readBall_eq_ball hz (by linarith)).symm
  · rw [not_le] at h
    rw [q.readBall_eq_outer z (by linarith), q.readOuter_eq _ (by linarith)]

end Regular

section Periodic

theorem outerPull_mem_periodic {F : Smooth} (hF : F ∈ smallPeriodic) :
    q.outerPull F ∈ joinedLinearBallPeriodic := fun i y => by
  have hy : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero _
  rw [outerPull_apply, outerPull_apply, q.farCutoff_congr hy, ← hF i (q.readPoint y)]
  refine congrArg (fun w : Outer => _ * (F : Outer → ℝ) w) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change q.ballOuter (y + joinedLinearTorusUnit i).2 = q.ballOuter y.2 + 0
    rw [hy, add_zero]
  · change y.1 + _ - q.phaseAt (hyperbolicRadius (y + joinedLinearTorusUnit i).2) • q.Ω =
      y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω + _
    rw [hy, add_sub_right_comm]
    rfl
  · change ‖(y + joinedLinearTorusUnit i).2‖⁻¹ • (y + joinedLinearTorusUnit i).2 =
      ‖y.2‖⁻¹ • y.2 + 0
    rw [hy, add_zero]

/-- A function on the ball which does not depend on the angles is periodic. -/
theorem mem_ballPeriodic_of_radial {a : Ball}
    (ha : ∀ y y' : Cell, y.2 = y'.2 → (a : Cell → ℝ) y = (a : Cell → ℝ) y') :
    a ∈ joinedLinearBallPeriodic := fun _ y => ha _ _ (add_zero y.2)

theorem readBall_mem_periodic {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) :
    q.readBall z ∈ joinedLinearBallPeriodic := by
  have h₁ : q.ballOuterCutoff ∈ joinedLinearBallPeriodic :=
    mem_ballPeriodic_of_radial fun y y' h => by
      rw [ballOuterCutoff_eq, ballOuterCutoff_eq, h]
  have h₂ : q.amplitudeInverse ∈ joinedLinearBallPeriodic :=
    mem_ballPeriodic_of_radial fun y y' h => by
      change (q.farCutoff : Cell → ℝ) y * (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ =
        (q.farCutoff : Cell → ℝ) y' * (q.amplitudeAt (hyperbolicRadius y'.2))⁻¹
      rw [q.farCutoff_congr h, h]
  exact add_mem (mul_mem h₁ hz.1) (mul_mem (sub_mem (one_mem _) h₁)
    (mul_mem h₂ (q.outerPull_mem_periodic hz.2.1)))

end Periodic

section Bound

variable {q} {Q : Set Cell}

/-- On a compact set with `κ ≥ K` the Cartesian derivatives of the function of a joined field, times
a fixed smooth function, are bounded by the derivatives of the function on the ball. -/
theorem boundAt_read_inner (hQ : IsCompact Q) (hQ' : ∀ y ∈ Q, q.K ≤ q.ballKappa y.2) (a : Ball)
    (k : ℕ) : JoinedLinearBoundAt Q cartesianLetter k
      (fun y (z : q.fieldSpace) => smallJet (joinedLinearPoint y) joinedLinearBallLetter k z.1.1)
        fun z => a * q.readBall z.1 := by
  have h : JoinedLinearBoundAt Q cartesianLetter k (fun y (z : q.fieldSpace) =>
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k z.1.1) fun z => z.1.1 := by
    obtain ⟨C, hC, h⟩ := boundAt_cartesian_ball hQ k
    exact ⟨C, hC, fun y hy z => h y hy z.1.1⟩
  refine (h.congr (T' := fun z : q.fieldSpace => q.readBall z.1) fun y hy z => ?_).mul_left hQ a
  have hlt : 9 / 10 * q.K < q.ballKappa y.2 := by linarith [hQ' y hy, q.K_pos]
  exact ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hlt)).mono fun w hw => q.readBall_eq_ball z.2 hw

/-- On a compact set with `κ ≤ K` the Cartesian derivatives of the function of a joined field, times
a fixed smooth function, are bounded by the derivatives of the outer function at the
corresponding point. -/
theorem boundAt_read_outer (hQ : IsCompact Q) (hQ' : ∀ y ∈ Q, q.ballKappa y.2 ≤ q.K) (a : Ball)
    (k : ℕ) : JoinedLinearBoundAt Q cartesianLetter k (fun y (z : q.fieldSpace) =>
      smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k z.1.2)
        fun z => a * q.readBall z.1 := by
  have h : JoinedLinearBoundAt Q cartesianLetter k (fun y (z : q.fieldSpace) =>
      smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k z.1.2)
        fun z => q.outerPull z.1.2 := by
    obtain ⟨C, hC, h⟩ := boundAt_cartesian_pull hQ
      (fun y hy => (hQ' y hy).trans_lt (by linarith [q.K_pos])) k
    exact ⟨C, hC, fun y hy z => h y hy z.1.2⟩
  refine ((h.mul_left hQ q.amplitudeInverse).congr
    (T' := fun z : q.fieldSpace => q.readBall z.1) fun y hy z => ?_).mul_left hQ a
  have hlt : q.ballKappa y.2 < 11 / 10 * q.K := by linarith [hQ' y hy, q.K_pos]
  exact ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds hlt)).mono fun w hw => q.readBall_eq_outer z.1 (le_of_lt hw)

end Bound

end JoinedParams

end NLW

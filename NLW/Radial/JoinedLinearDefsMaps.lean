module

public import NLW.Radial.BallEllipticActual
public import NLW.Radial.JoinedLinearDefs
public import NLW.Radial.SmallProductBallSobolev
public import NLW.Radial.SmallProductTangential
import all NLW.Radial.JoinedRegularizationCompact
import NLW.Radial.JoinedKernelSupports
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of representation of fields and sources

Section 5.1, (5.2). A field on the ball is a smooth function of the torus variables and of `Y = sinh
ξ ω`. Its outer representation is `F(x, Θ, ω) = d_b f(Θ - Ω H_b / ε, Y)`, and a source `g` of the
ball equation becomes `d_b ε² / (4 κ) g` in the outer equation, because the outer equation is the
ball equation multiplied by this factor. The file defines both changes, the inverse change of a
source supported near the interface, the operator `L_b` of the parameters, and the frame `E_i = ∂_i
+ Y_i (1 + T)⁻¹ Y · ∂_Y`, `T = √(1 + |Y|²)`, of bounded geometry on the ball.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The outer representation of a field on the ball near the interface. -/
@[expose] noncomputable def transition : Ball →ₗ[ℝ] Smooth :=
  joinedTransition q.contDiff_amplitude q.contDiff_phase q.contDiff_radius q.Ω

/-- The outer representation of a source on the ball near the interface. -/
@[expose] noncomputable def sourceTransition : Ball →ₗ[ℝ] Smooth :=
  joinedTransition q.contDiff_sourceFactor q.contDiff_phase q.contDiff_radius q.Ω

theorem transition_apply (f : Ball) (z : Outer) : (q.transition f : Outer → ℝ) z =
    q.amplitude z.1 * (f : Cell → ℝ) (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2) := rfl

theorem sourceTransition_apply (f : Ball) (z : Outer) : (q.sourceTransition f : Outer → ℝ) z =
    q.sourceFactor z.1 * (f : Cell → ℝ) (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2) := rfl

/-- The part `0.9 K < κ < 1.5 K` of the outer line on which the two representations of a
field agree. It contains the interface. -/
@[expose] noncomputable def overlap : Set ℝ :=
  Ioo ((9 / 10 * q.K - 1) / q.ε) ((3 / 2 * q.K - 1) / q.ε)

theorem mem_overlap {x : ℝ} : x ∈ q.overlap ↔ 9 / 10 * q.K < 1 + q.ε * x ∧
    1 + q.ε * x < 3 / 2 * q.K := by
  rw [overlap, mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem right_mem_overlap : q.right ∈ q.overlap := by
  have h : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
  rw [mem_overlap, h]
  constructor <;> linarith [q.K_pos]

/-- The scaled coordinate `κ` of a point of the ball. -/
@[expose] noncomputable def ballKappa (Y : Space) : ℝ := radialKappa q.α q.L (Real.arsinh ‖Y‖)

theorem ballKappa_pos (Y : Space) : 0 < q.ballKappa Y :=
  div_pos (Real.exp_pos _) (mul_pos q.alpha_pos q.L_pos)

theorem three_mul_K_lt_ballKappa_zero : 3 * q.K < q.ballKappa 0 := by
  have h : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  rw [ballKappa, norm_zero, Real.arsinh_zero, radialKappa, mul_zero, Real.exp_zero,
    lt_div_iff₀ h, mul_comm]
  exact q.mul_L_mul_lt le_rfl

theorem ballKappa_radius_smul (x : ℝ) {y : Space} (hy : ‖y‖ = 1) :
    q.ballKappa (q.radius x • y) = q.kappa x := by
  rw [ballKappa, norm_smul, hy, mul_one, Real.norm_of_nonneg (q.radius_pos x).le, radius,
    Real.arsinh_sinh, xi, radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos x)]

theorem continuous_ballKappa : Continuous q.ballKappa :=
  (Real.continuous_exp.comp (continuous_const.mul
    (Real.continuous_arsinh.comp continuous_norm))).div_const _

theorem contDiffAt_ballKappa {Y : Space} (hY : Y ≠ 0) : ContDiffAt ℝ ∞ q.ballKappa Y :=
  (Real.contDiff_exp.contDiffAt.comp Y (contDiffAt_const.mul
    (Real.contDiff_arsinh.contDiffAt.comp Y (contDiffAt_norm ℝ hY)))).div_const _

/-- A smooth function of `κ` which is constant for `κ ≥ 2 K`, as a function on the ball. -/
@[expose] noncomputable def ballCutoff (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (c : ℝ)
    (hc : ∀ κ, 2 * q.K ≤ κ → χ κ = c) : Ball :=
  ⟨fun y => χ (q.ballKappa y.2), mem_joinedSmoothAlgebra <| by
    refine ContDiff.comp (g := fun Y => χ (q.ballKappa Y)) (contDiff_iff_contDiffAt.2 fun Y => ?_)
      contDiff_snd
    by_cases hY : Y = 0
    · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      have h : 2 * q.K < q.ballKappa Y := by
        rw [hY]
        exact lt_trans (by linarith [q.K_pos]) q.three_mul_K_lt_ballKappa_zero
      filter_upwards [q.continuous_ballKappa.continuousAt.eventually (lt_mem_nhds h)] with Z hZ
      exact hc _ hZ.le
    · exact hχ.contDiffAt.comp Y (q.contDiffAt_ballKappa hY)⟩

/-- The outer variable `x = (κ - 1) / ε` of a point of the ball. -/
@[expose] noncomputable def ballOuter (Y : Space) : ℝ := (q.ballKappa Y - 1) / q.ε

/-- The point of the outer representation of a point of the ball. -/
@[expose] noncomputable def ballPoint (y : Cell) : Outer :=
  (q.ballOuter y.2, y.1 - q.phase (q.ballOuter y.2) • q.Ω, ‖y.2‖⁻¹ • y.2)

private theorem contDiffAt_ballPoint {y : Cell} (hy : y.2 ≠ 0) : ContDiffAt ℝ ∞ q.ballPoint y := by
  have h₁ : ContDiffAt ℝ ∞ (fun y : Cell => q.ballOuter y.2) y :=
    (((q.contDiffAt_ballKappa hy).comp y contDiffAt_snd).sub contDiffAt_const).div_const _
  have h₂ : ContDiffAt ℝ ∞ (fun y : Cell => ‖y.2‖⁻¹) y :=
    ((contDiffAt_norm ℝ hy).comp y contDiffAt_snd).inv (norm_ne_zero_iff.2 hy)
  exact h₁.prodMk ((contDiffAt_fst.sub
    ((q.contDiff_phase.contDiffAt.comp y h₁).smul contDiffAt_const)).prodMk
      (h₂.smul contDiffAt_snd))

/-- The source on the ball of an outer source, cut off to `0.8 K < κ < 1.6 K` by a function
which is one on `0.9 K ≤ κ ≤ 1.5 K`. -/
@[expose] noncomputable def sourceToBall : Smooth →ₗ[ℝ] Ball where
  toFun g := ⟨fun y => joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) *
      (q.sourceFactor (q.ballOuter y.2))⁻¹ * (g : Outer → ℝ) (q.ballPoint y),
    mem_joinedSmoothAlgebra <| contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : y.2 = 0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have h : 8 / 5 * q.K < q.ballKappa y.2 := by
          rw [hy]
          exact lt_trans (by linarith [q.K_pos]) q.three_mul_K_lt_ballKappa_zero
        filter_upwards [(q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
          (lt_mem_nhds h)] with z hz
        change 8 / 5 * q.K < q.ballKappa z.2 at hz
        rw [joinedLinearBand_eq_zero (Or.inr ((le_div_iff₀ q.K_pos).2 hz.le)), zero_mul,
          zero_mul]
      · have h₁ : ContDiffAt ℝ ∞ (fun y : Cell => q.ballKappa y.2) y :=
          (q.contDiffAt_ballKappa hy).comp y contDiffAt_snd
        refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_)
          ((joinedSmoothAlgebra_contDiff g).contDiffAt.comp y (q.contDiffAt_ballPoint hy))
        · exact (contDiff_joinedLinearBand _ _).contDiffAt.comp y (h₁.div_const _)
        · exact (q.contDiff_sourceFactor.contDiffAt.comp y ((h₁.sub contDiffAt_const).div_const _)).inv
            (q.sourceFactor_pos _).ne'⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => mul_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => mul_left_comm _ _ _

theorem sourceToBall_apply (g : Smooth) (y : Cell) : (q.sourceToBall g : Cell → ℝ) y =
    joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) *
      (q.sourceFactor (q.ballOuter y.2))⁻¹ * (g : Outer → ℝ) (q.ballPoint y) := rfl

/-- On the overlap and on the unit sphere the source on the ball represents the given outer
source. -/
theorem sourceTransition_sourceToBall (g : Smooth) {z : Outer} (hz : z.1 ∈ q.overlap)
    (hy : ‖z.2.2‖ = 1) :
    (q.sourceTransition (q.sourceToBall g) : Outer → ℝ) z = (g : Outer → ℝ) z := by
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hz
  have hK := q.K_pos
  have hκ : q.kappa z.1 = 1 + q.ε * z.1 := q.kappa_eq (by linarith) (by linarith)
  have hb : q.ballKappa (q.radius z.1 • z.2.2) = 1 + q.ε * z.1 := by
    rw [q.ballKappa_radius_smul _ hy, hκ]
  have hx : q.ballOuter (q.radius z.1 • z.2.2) = z.1 := by
    rw [ballOuter, hb, add_sub_cancel_left, mul_div_cancel_left₀ _ q.eps_pos.ne']
  have hp : q.ballPoint (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2) = z := by
    refine Prod.ext hx (Prod.ext ?_ ?_)
    · change z.2.1 + q.phase z.1 • q.Ω - q.phase (q.ballOuter (q.radius z.1 • z.2.2)) • q.Ω = z.2.1
      rw [hx, add_sub_cancel_right]
    · change ‖q.radius z.1 • z.2.2‖⁻¹ • q.radius z.1 • z.2.2 = z.2.2
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (q.radius_pos _).le,
        inv_smul_smul₀ (q.radius_pos _).ne']
  have hband : joinedLinearBand (4 / 5) (8 / 5) ((1 + q.ε * z.1) / q.K) = 1 := by
    refine joinedLinearBand_eq_one ?_ ?_
    · rw [le_div_iff₀ hK]
      linarith
    · rw [div_le_iff₀ hK]
      linarith
  rw [sourceTransition_apply, sourceToBall_apply, hp, hb, hx, hband, one_mul,
    mul_inv_cancel_left₀ (q.sourceFactor_pos _).ne']

theorem isBallProfile : IsBallProfile q.v := q.slope.isBallProfile q.alpha_pos

/-- The operator `L_b` of the parameters on smooth fields on the ball. -/
@[expose] noncomputable def ballOperator : Ball →ₗ[ℝ] Ball :=
  ballActualOperator q.isBallProfile q.α q.ε q.Ω

end JoinedParams

section Periodic

/-- The unit vectors of the two torus directions of the ball. -/
@[expose] def joinedLinearTorusUnit (i : Fin 2) : Cell := ((if i = 0 then (1, 0) else (0, 1)), 0)

/-- The smooth functions on the ball of period one in both torus variables. This is the
subalgebra `smallBallPeriodic`, with its condition written with the unit vectors of the ball. -/
@[expose] noncomputable def joinedLinearBallPeriodic : Subalgebra ℝ Ball :=
  smallBallPeriodic.copy
    {u | ∀ i y, (u : Cell → ℝ) (y + joinedLinearTorusUnit i) = (u : Cell → ℝ) y} rfl

theorem mem_joinedLinearBallPeriodic {u : Ball} : u ∈ joinedLinearBallPeriodic ↔
    ∀ i y, (u : Cell → ℝ) (y + joinedLinearTorusUnit i) = (u : Cell → ℝ) y := Iff.rfl

end Periodic

section Frame

/-- The coefficient `Y_i / (1 + √(1 + |Y|²))` of the frame. -/
@[expose] noncomputable def joinedLinearFrameCoefficient (i : Fin 3) : Ball :=
  ⟨fun y => y.2 i / (1 + joinedHyperboloidTime y.2), mem_joinedSmoothAlgebra <| by
    have hT : ContDiff ℝ ∞ fun y : Cell => joinedHyperboloidTime y.2 := by
      unfold joinedHyperboloidTime
      exact (contDiff_const.add (contDiff_snd.norm_sq ℝ)).sqrt fun y => by positivity
    refine ContDiff.div ?_ (contDiff_const.add hT) fun y => ?_
    · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    · have : 0 ≤ joinedHyperboloidTime y.2 := Real.sqrt_nonneg _
      positivity⟩

/-- The frame `E_i = ∂_i + Y_i (1 + T)⁻¹ Y · ∂_Y` of the hyperbolic space in the coordinates
`Y = sinh ξ ω`. It is orthonormal, and its commutators have bounded coefficients. -/
@[expose] noncomputable def joinedLinearFrame (i : Fin 3) : Derivation ℝ Ball Ball :=
  ballConstantField (ballFrame i) + joinedLinearFrameCoefficient i • ballEulerField

/-- The letters of the derivatives on the ball: the torus derivatives and the frame. -/
@[expose] noncomputable def joinedLinearBallLetter : Fin 2 ⊕ Fin 3 → Derivation ℝ Ball Ball
  | Sum.inl i => joinedAffineDerivation (joinedLinearTorusUnit i) 0
  | Sum.inr i => joinedLinearFrame i

/-- The fields of the small operator on the ball: `∂_τ = ε⁻¹ Ω · ∂_Θ` and the frame. -/
@[expose] noncomputable def JoinedParams.ballField (q : JoinedParams) :
    Option (Fin 3) → Derivation ℝ Ball Ball
  | none => ballTimeField q.ε q.Ω
  | some i => joinedLinearFrame i

/-- The letters of the derivatives on the outer interval: `∂_x`, the torus derivatives and
the rotations divided by the radius. -/
@[expose] noncomputable def JoinedParams.outerLetter (q : JoinedParams) :
    Option (Fin 2 ⊕ Fin 3) → Derivation ℝ Smooth Smooth
  | none => joinedSmoothRadial
  | some j => joinedSmoothLetter q.S j

end Frame

end NLW

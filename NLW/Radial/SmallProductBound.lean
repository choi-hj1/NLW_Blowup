module

public import NLW.Radial.SmallProductBoundBall
public import NLW.Radial.JoinedHighOrderCloseEnergy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the averaged small operator in the commuted equations

Section 5.4, (5.37). The small operator is used in the form `Π_τ χ E Π_τ` in the outer variables and
`Π_τ (1 - χ) E Π_τ` in the ball. In the joined equations the small perturbation of a pair `(g, F)`
is

* `T_s (E_ball g) + E_out F` in the outer equation, with `T_s` the outer representation of sources,
* `E_ball g + T_s⁻¹ (E_out F)` in the equation on the ball.

The three bounds required in the estimate of order `m` hold with the constant `C ε ^ (-c) η` times
the sum of the norm of order `m` of `F` on `[x_-, x_c]` and the square root of the energy of order
`m` of `g` on the ball, if `F` is the outer representation of `g` near the interface and the
coefficients are periodic and satisfy the product estimates with the bound `η`. The letters are the
derivatives in at most two given torus directions and the rotations. The bounds are uniform in the
width `|τ| ≤ 1 / 100` and in the center of the weight.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

variable {T : Type*} [Fintype T]

/-- The derivatives of order at most `m - 1` of the small perturbation of a pair `z` in the outer
equation, and its commutators with the operations `(Y ^ b, θ ^ l ∂_x ^ l Y ^ b)` of (5.42), `l + |b|
≤ m`, in both equations, are at most `R`. The first component of the commuted pair is zero for `l >
0`. -/
structure SmallPerturbationBound (q : JoinedParams) (E : JoinedSmallOperator) (τ : ℝ)
    (t : T → ℝ × ℝ) (d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth) (i : Option UnitSphere) (m : ℕ)
    (z : Ball × Smooth) (R : ℝ) : Prop where
  outer : ∀ (n : ℕ) (b : List (T ⊕ Fin 3)), n + b.length < m → q.orderOuter i (d.D n (d.W b
    (q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2))) ≤ R
  outer_comm : ∀ (l : ℕ) (b : List (T ⊕ Fin 3)), l + b.length ≤ m →
    q.orderOuter i (d.θ ^ l * d.D l (d.W b
      (q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2)) -
        (q.sourceTransition (q.averagedBall E τ
          (if l = 0 then derivationWord (smallBallLetter t q.S) b z.1 else 0)) +
            q.averagedOuter E τ (d.θ ^ l * d.D l (d.W b z.2)))) ≤ R
  ball_comm : ∀ (l : ℕ) (b : List (T ⊕ Fin 3)), l + b.length ≤ m →
    q.orderBall i ((if l = 0 then derivationWord (smallBallLetter t q.S) b
      (q.averagedBall E τ z.1 + q.sourceToBall (q.averagedOuter E τ z.2)) else 0) -
        (q.averagedBall E τ (if l = 0 then derivationWord (smallBallLetter t q.S) b z.1 else 0) +
          q.sourceToBall (q.averagedOuter E τ (d.θ ^ l * d.D l (d.W b z.2))))) ≤ R

/-- The outer representation of the part averaged on the ball, and its derivatives, vanish on
the outer interval in the norm up to `x_c`. -/
theorem orderOuter_averagedBall_eq_zero {q : JoinedParams} {t : T → ℝ × ℝ}
    {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth} (hd : SmallJoinedLetters q t d)
    (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (i : Option UnitSphere) (g : Ball) (n : ℕ)
    (b : List (T ⊕ Fin 3)) :
    q.orderOuter i (d.D n (d.W b (q.sourceTransition (q.averagedBall E τ g)))) = 0 := by
  have hU : IsOpen {x | q.xiCut - 1 / 100 < q.xi x} :=
    isOpen_lt continuous_const q.contDiff_xi.continuous
  have h₀ : ∀ z ∈ joinedLinearOrderLocus {x | q.xiCut - 1 / 100 < q.xi x},
      (q.sourceTransition (q.averagedBall E τ g) : Outer → ℝ) z = 0 := by
    intro z hz
    have h₁ : q.xiCut - 1 / 100 < q.xi z.1 := hz.1
    have h₂ : hyperbolicChartDist (q.outerPoint z).2 0 = q.xi z.1 := by
      change hyperbolicChartDist (q.radius z.1 • z.2.2) 0 = _
      rw [hyperbolicChartDist_zero, norm_smul, hz.2, mul_one, Real.norm_of_nonneg
        (q.radius_pos z.1).le, JoinedParams.radius, Real.arsinh_sinh]
    rw [q.sourceTransition_apply]
    change _ * (q.averagedBall E τ g : Cell → ℝ) (q.outerPoint z) = 0
    rw [q.averagedBall_eq_zero E hτ g _ (by rw [h₂]; exact h₁.le), mul_zero]
  refine joinedWeightedSeminorm_eq_zero _ ((q.ae_outerMeasure i).mono fun z hz => ?_)
  refine hd.derivative_eq_zero hU h₀ n b z ⟨?_, mem_sphere_zero_iff_norm.1 hz.2.2⟩
  have h₁ : q.xiCut ≤ q.xi z.1 :=
    JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hz.1.2)
  change q.xiCut - 1 / 100 < q.xi z.1
  linarith only [h₁]

/-- Proposition 5.8, (5.43). The bounds of the averaged small operator in the commuted joined
equations, for at most two torus directions `t` with `Ω = ∑ s_i t_i`, `∑ |s_i| ≤ Ω₀`. The pair `(g,
F)` consists of functions of period one, and `F` is the outer representation of `g` on the unit
sphere for `0.9 K < κ < 1.5 K`. The number `X` is any bound for the square root of the energy of
order `m` of `g` on the ball. The coefficients satisfy the product estimates of order `m` with the
bound `η` and are of period one. The numbers `c` and `C` depend only on `m`, on the set of
directions and on `Ω₀`. -/
theorem exists_smallPerturbationBound (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator},
      E.OuterForall (fun e => ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
        q.left b e) → E.OuterForall (· ∈ smallPeriodic) → E.BallForall (· ∈ joinedLinearBallPeriodic) →
      SmallBallOperator t q.Ω m (1 / 100) (radialXi q.α q.L (11 / 10 * q.K)) η (q.smallBallCut E) →
      ∀ {g : Ball} {F : Smooth}, g ∈ smallBallPeriodic → F ∈ smallPeriodic →
      (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition g : Outer → ℝ) z) →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
        SmallPerturbationBound q E τ t d i m (g, F)
          (C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X)) := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := exists_averagedOuter_le T m hΩ₀
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := exists_ballPerturbation_comm_le T m hΩ₀
  refine ⟨c₁ + c₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hE hper hper' hB g F hg hF hgF X hX hen
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  set Z := d.orderNorm (q.orderOuter i) m F + X with hZ
  have hZ₀ : 0 ≤ Z := add_nonneg (JoinedOuterCalculus.orderNorm_nonneg _ _ _ _) hX
  have hle₁ : C₁ * q.ε⁻¹ ^ c₁ * η * Z ≤ (C₁ + C₂) * q.ε⁻¹ ^ (c₁ + c₂) * η * Z := by
    have h := pow_le_pow_right₀ ht (Nat.le_add_right c₁ c₂)
    have h' : C₁ ≤ C₁ + C₂ := le_add_of_nonneg_right hC₂
    gcongr
  have hle₂ : C₂ * q.ε⁻¹ ^ c₂ * η * Z ≤ (C₁ + C₂) * q.ε⁻¹ ^ (c₁ + c₂) * η * Z := by
    have h := pow_le_pow_right₀ ht (Nat.le_add_left c₂ c₁)
    have h' : C₂ ≤ C₁ + C₂ := le_add_of_nonneg_left hC₁
    gcongr
  have hR₀ : 0 ≤ (C₁ + C₂) * q.ε⁻¹ ^ (c₁ + c₂) * η * Z := by positivity
  obtain ⟨hA, hcomm⟩ := h₁ hq hrange hd i hη hτ hE hg hF hgF hX hen
  have hmono (u : Smooth) : q.orderOuter i u ≤
      smallSeminorm q.S q.left q.smallEnd (q.continuous_outerWeight i) u := by
    rw [q.orderOuter_eq]
    exact smallSeminorm_mono _ le_rfl q.right_le_smallEnd u
  have hzero (g : Ball) (n : ℕ) (b : List (T ⊕ Fin 3)) :=
    orderOuter_averagedBall_eq_zero hd.letters E hτ i g n b
  have hθ : d.θ = joinedSmoothRadialFunction (joinedOuterTheta q.ε)
      (contDiff_joinedOuterTheta q.ε) := hd.widening.theta.symm.trans hd.outer.theta
  have hθle (l : ℕ) (u : Smooth) : q.orderOuter i (d.θ ^ l * u) ≤ q.orderOuter i u := by
    have h := joinedWeightedSeminorm_le (q.outerMeasure_memLp i) (c := 1) (d.θ ^ l * u) u
      (Filter.Eventually.of_forall fun z => by
        rw [hθ]
        change |joinedOuterTheta q.ε z.1 ^ l * (u : Outer → ℝ) z| ≤ _
        rw [abs_mul, one_mul, abs_of_nonneg (pow_nonneg (joinedOuterTheta_nonneg _ _) l)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (joinedOuterTheta_nonneg _ _) (joinedOuterTheta_le_one _ _)))
    rwa [one_mul] at h
  refine ⟨fun n b hb => ?_, fun l b hb => ?_, fun l b hb => ?_⟩
  · rw [map_add (d.W b), map_add (d.D n)]
    refine (map_add_le_add _ _ _).trans ?_
    rw [hzero, zero_add]
    exact (hmono _).trans ((hA n b hb).trans hle₁)
  · rw [map_add (d.W b), map_add (d.D l), mul_add, add_sub_add_comm]
    refine (map_add_le_add _ _ _).trans ?_
    have h₃ : q.orderOuter i (d.θ ^ l * d.D l (d.W b (q.sourceTransition (q.averagedBall E τ g))) -
        q.sourceTransition (q.averagedBall E τ
          (if l = 0 then derivationWord (smallBallLetter t q.S) b g else 0))) ≤ 0 := by
      refine (map_sub_le_add _ _ _).trans ?_
      have h₄ := hzero (if l = 0 then derivationWord (smallBallLetter t q.S) b g else 0) 0 []
      rw [show q.orderOuter i (q.sourceTransition (q.averagedBall E τ
        (if l = 0 then derivationWord (smallBallLetter t q.S) b g else 0))) = 0 from h₄, add_zero]
      exact (hθle l _).trans (hzero g l b).le
    exact (add_le_add h₃ ((hmono _).trans ((hcomm l b hb).trans hle₁))).trans_eq (zero_add _)
  · rcases l with - | l
    · rw [ite_eq_left rfl, ite_eq_left rfl, pow_zero, one_mul]
      exact (h₂ hq hrange hd i hη hτ hE hper hper' hB hg hF hgF hX hen b (by omega)).trans hle₂
    · rw [ite_eq_right (Nat.succ_ne_zero l), ite_eq_right (Nat.succ_ne_zero l), map_zero, zero_add, zero_sub,
        map_neg_eq_map]
      refine le_trans (le_of_eq ?_) hR₀
      refine JoinedParams.orderBall_sourceToBall_eq_zero hrange i fun z hz => ?_
      refine JoinedParams.averagedOuter_theta_eq_zero hrange E hτ (fun w hw => ?_) hz
      rw [hθ]
      change joinedOuterTheta q.ε w.1 ^ (l + 1) * _ = (0 : ℝ)
      rw [joinedOuterTheta_eq_zero q.K_pos (Or.inr hw), zero_pow (Nat.succ_ne_zero l), zero_mul]

/-- A commuted joined problem on the smooth functions whose small perturbation is the averaged small
operator on both sides of the interface, with the letters given by `t`. -/
structure SmallJoinedProblem (q : JoinedParams) (E : JoinedSmallOperator) (τ : ℝ) (t : T → ℝ × ℝ)
    (p : JoinedCommutedProblem (T ⊕ Fin 3) Smooth Ball) : Prop where
  letter : ∀ j f, p.Yb j f = smallBallLetter t q.S j f
  outer : ∀ z, p.Ex z = q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2
  ball : ∀ z, p.Eb z = q.averagedBall E τ z.1 + q.sourceToBall (q.averagedOuter E τ z.2)

/-- The bounds of the averaged small operator are the hypothesis `SmallBound` of the abstract
estimate of order `m`. -/
theorem SmallPerturbationBound.smallBound {q : JoinedParams} {E : JoinedSmallOperator} {τ : ℝ}
    {t : T → ℝ × ℝ} {p : JoinedCommutedProblem (T ⊕ Fin 3) Smooth Ball}
    (hp : SmallJoinedProblem q E τ t p) (hθ : p.θ = joinedSmoothRadialFunction
      (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε)) {i : Option UnitSphere} {m : ℕ}
    {z : Ball × Smooth} {R : ℝ}
    (h : SmallPerturbationBound q E τ t p.toJoinedOuterCalculus i m z R) :
    p.SmallBound (q.orderOuter i) (q.orderBall i) m z R := by
  have hword (b : List (T ⊕ Fin 3)) (f : Ball) :
      p.ballWord b f = derivationWord (smallBallLetter t q.S) b f := by
    induction b with
    | nil => rfl
    | cons j b ih =>
      change p.Yb j (p.ballWord b f) = smallBallLetter t q.S j _
      rw [ih, hp.letter]
  have hpart (l : ℕ) (b : List (T ⊕ Fin 3)) (f : Ball) : p.ballPart l b f =
      if l = 0 then derivationWord (smallBallLetter t q.S) b f else 0 := by
    rcases l with - | l
    · exact hword b f
    · rfl
  refine ⟨fun n b hb => ?_, fun l b hb => ?_, fun l b hb => ?_⟩
  · rw [hp.outer]
    have hle := joinedWeightedSeminorm_le (q.outerMeasure_memLp i) (c := 1)
      (p.θ ^ n * p.D n (p.W b (q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2)))
      (p.D n (p.W b (q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2)))
      (Filter.Eventually.of_forall fun y => by
        rw [hθ]
        change |joinedOuterTheta q.ε y.1 ^ n * _| ≤ 1 * |_|
        rw [abs_mul, one_mul, abs_of_nonneg (pow_nonneg (joinedOuterTheta_nonneg _ _) n)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (joinedOuterTheta_nonneg _ _) (joinedOuterTheta_le_one _ _)))
    rw [one_mul] at hle
    exact hle.trans (h.outer n b (by omega))
  · have h₁ := h.outer_comm l b hb
    rw [← hp.outer z, ← hpart] at h₁
    rw [hp.outer (p.pair z l b)]
    exact h₁
  · have h₁ := h.ball_comm l b hb
    rw [← hp.ball z, ← hpart, ← hpart] at h₁
    rw [hp.ball (p.pair z l b)]
    exact h₁

end NLW

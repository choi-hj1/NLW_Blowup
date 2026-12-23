module

public import NLW.Radial.JoinedLinearOrderCenterNorm
public import NLW.Radial.JoinedLinearOrderReverse
public import NLW.Radial.JoinedLinearOrderWindow
public import NLW.Radial.SmallProductBoundActual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small perturbation of a joined field

Proposition 5.8, (5.43). For a small operator with coefficients at most `η` in the uniformly local
norms of order `m ≥ 10`, the small perturbation of a smooth joined field `z` satisfies the bounds
`JoinedLinearOrderPerturbation` with `ε ^ (-c) η 𝒳_m(z)`. This holds under the conditions
`SmallTransferRange m` and `JoinedLinearOrderRange`, with `|Ω₁| + |Ω₂| ≤ Ω₀ ≤ ε⁻¹` and `|τ| ≤ 1 /
100`. The bounds of the ordered outer derivatives and of the commutators are those of
`exists_smallPerturbationBound_local`. The frame words of order at most `m - 1` on the ball are
estimated in two parts: the part averaged on the ball in the centered charts, and the part averaged
in the outer variables through its derivatives on `K ≤ κ ≤ 1.4 K`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The square integrals of the frame words of a sum. -/
private theorem ballFrameIntegral_add_le {T : Type*} [Fintype T] {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}
    (hw : Measurable w) (R : ℝ) (t : T → ℝ × ℝ) (n : ℕ) (h g : Ball) :
    ballFrameIntegral σ w R t n (h + g) ≤
      2 * (ballFrameIntegral σ w R t n h + ballFrameIntegral σ w R t n g) := by
  have h₁ (u u' : Ball) : ballJetIntegral σ w R 0 (u + u') ≤
      2 * (ballJetIntegral σ w R 0 u + ballJetIntegral σ w R 0 u') := by
    have h₂ := ballJetIntegral_sum_smul_le (σ := σ) (R := R) hw (Finset.univ : Finset (Fin 2))
      ![(1 : ℝ), 1] ![u, u'] 0
    have h₃ : ENNReal.ofReal (∑ i, ![(1 : ℝ), 1] i ^ 2) = 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [h₃] at h₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at h₂
    exact h₂
  unfold ballFrameIntegral ballWordSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [map_add]
  exact h₁ _ _

/-- A constant times a power of `ε⁻¹ ≥ 4` is at most a larger power. -/
private theorem exists_pow_bound (K : ℝ) (c : ℕ) : ∃ k : ℕ, ∀ {t : ℝ}, 4 ≤ t → ∀ k' ≥ k,
    K * t ^ c ≤ t ^ k' := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 4)
  refine ⟨k + c, fun {t} ht k' hk' => ?_⟩
  have ht₁ : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 4).trans ht
  refine le_trans ?_ (pow_le_pow_right₀ ht₁ hk')
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ (by norm_num) ht k))
    (pow_nonneg (zero_le_one.trans ht₁) c)

/-- The coefficients of a small operator satisfy the product estimates in the outer variables. -/
private theorem exists_outerCoefficient {m : ℕ} (hm : 10 ≤ m) : ∃ C ≥ (0 : ℝ), ∀ {q : JoinedParams},
    JoinedLinearOrderRange q → ∀ (i : Option UnitSphere) {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator},
      E.Small q m η → E.OuterForall fun e => ∀ b, SmallOuterCoefficient (q.calculus 0 0) q.S
        (q.continuous_outerWeight i) m (C * η) q.left b e := by
  refine ⟨7116521984 * 3, by norm_num, fun {q} hrange i {η} hη {E} hE => ?_⟩
  have houter {e : Smooth} (hper : e ∈ smallPeriodic)
      (hsupp : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (he : SmallLocalBound q.S m η e) (b : ℝ) : SmallOuterCoefficient (q.calculus 0 0) q.S
        (q.continuous_outerWeight i) m (7116521984 * 3 * η) q.left b e :=
    smallOuterCoefficient_of_local (q.continuous_outerWeight i) hm hrange.four_le_S hη (by norm_num)
      (hrange.weightBound i) rfl rfl he hper (hrange.mem_smallRadialIdeal hsupp)
  obtain ⟨hp, hs, hb⟩ := And.intro hE.outer_periodic (And.intro hE.support hE.outer_bound)
  exact ⟨fun k n => houter (hp.1 k n) (hs.1 k n) (hb.1 k n),
    fun k => houter (hp.2.1 k) (hs.2.1 k) (hb.2.1 k), houter hp.2.2 hs.2.2 hb.2.2⟩

/-- The frame words of order at most `m - 1` of the small perturbation on the ball. The numbers `X`
and `Y` bound the ordered outer norm of order `m` and the square root of the energy of order `m`. -/
private theorem exists_ball_frame_le {m : ℕ} (hm : 10 ≤ m) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ c : ℕ, ∀ {q : JoinedParams}, SmallTransferRange m q → JoinedLinearOrderRange q →
      |q.Ω.1| + |q.Ω.2| ≤ Ω₀ → Ω₀ ≤ q.ε⁻¹ → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.Small q m η → ∀ {z : Ball × Smooth},
      z ∈ q.fieldSpace → ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy smallCoordinates q.Ω (q.ballWeight i) q.xiCut m z.1 ≤ ENNReal.ofReal (X ^ 2) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1)
          (q.orderBallPerturbation E τ z) ≤ ENNReal.ofReal
            ((q.ε⁻¹ ^ c * η * ((q.calculus 0 0).orderNorm (q.orderOuter i) m z.2 + X)) ^ 2) := by
  obtain ⟨C₁, hC₁, hball⟩ := JoinedParams.exists_averagedBall_le (Fin 2) m hΩ₀
  obtain ⟨C₂, hC₂, hop⟩ := JoinedParams.exists_smallBallOperator_of_local hm
  obtain ⟨C₃, hC₃, hcenter⟩ := exists_ballFrameIntegral_le_center (m - 1)
  obtain ⟨c₄, C₄, hC₄, houter⟩ := exists_averagedOuter_le (Fin 2) m hΩ₀
  obtain ⟨C₅, hC₅, hcoef⟩ := exists_outerCoefficient hm
  obtain ⟨c₆, hwindow⟩ := exists_sourceToBall_frame_le (m - 1)
  obtain ⟨k₁, hk₁⟩ := exists_pow_bound (2 * (C₃ * (C₁ * C₂))) 2
  obtain ⟨k₂, hk₂⟩ := exists_pow_bound (2 * (C₄ * C₅)) (c₆ + c₄)
  refine ⟨k₁ + k₂, fun {q} hq hrange hΩ hΩε i {η τ} hη hτ {E} hE {z} hz {X} hX hen => ?_⟩
  have ht := hrange.four_le_inv
  have ht₁ := hrange.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have hC₃₀ : 0 ≤ C₃ := zero_le_one.trans hC₃
  have hdir := (smallJoinedCalculus_actual hrange hΩ 0 0).directions
  set Z := (q.calculus 0 0).orderNorm (q.orderOuter i) m z.2 + X with hZ
  have hXZ : X ≤ Z := le_add_of_nonneg_left (JoinedOuterCalculus.orderNorm_nonneg _ _ _ _)
  have hZ₀ : 0 ≤ Z := hX.trans hXZ
  set P := q.ε⁻¹ ^ (k₁ + k₂) * η * Z with hP
  have hηZ : 0 ≤ η * Z := mul_nonneg hη hZ₀
  -- the part averaged on the ball
  have h₁ : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1)
      (q.averagedBall E τ z.1) ≤ ENNReal.ofReal ((P / 2) ^ 2) := by
    have h₂ := (hball q hrange.one_le_S hdir (hop q hη hE.ball_periodic hE.ball_bound) hτ i
      (g := z.1) hz.1).2 (m - 1) (by omega)
    refine (hcenter q i _).trans ((mul_le_mul_right (h₂.trans (mul_le_mul_right hen _)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC₃₀]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ : C₃ * (C₁ * (C₂ * q.ε⁻¹ ^ 2 * η) * X) ≤ P / 2 := by
      have h₄ := hk₁ ht (k₁ + k₂) (Nat.le_add_right _ _)
      have h₅ := mul_le_mul_of_nonneg_right h₄ hηZ
      have h₆ : C₃ * (C₁ * (C₂ * q.ε⁻¹ ^ 2 * η) * X) ≤ C₃ * (C₁ * (C₂ * q.ε⁻¹ ^ 2 * η) * Z) := by
        gcongr
      rw [hP]
      linarith only [h₅, h₆, show 2 * (C₃ * (C₁ * C₂)) * q.ε⁻¹ ^ 2 * (η * Z) =
        2 * (C₃ * (C₁ * (C₂ * q.ε⁻¹ ^ 2 * η) * Z)) by ring,
        show q.ε⁻¹ ^ (k₁ + k₂) * (η * Z) = q.ε⁻¹ ^ (k₁ + k₂) * η * Z by ring]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₃ 2)
    have h₇ : C₃ ≤ C₃ ^ 2 := le_self_pow₀ hC₃ two_ne_zero
    have h₈ := mul_le_mul_of_nonneg_right h₇
      (sq_nonneg (C₁ * (C₂ * q.ε⁻¹ ^ 2 * η) * X))
    refine le_trans (le_of_eq ?_) (h₈.trans_eq ?_) <;> ring
  -- the part averaged in the outer variables
  have h₂ : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1)
      (q.sourceToBall (q.averagedOuter E τ z.2)) ≤ ENNReal.ofReal ((P / 2) ^ 2) := by
    have h₃ := (houter hq hrange (smallJoinedCalculus_actual hrange hΩ 0 0) i
      (mul_nonneg hC₅ hη) hτ (hcoef hrange i hη hE) hz.1 hz.2.1
        (fun w hw => sub_eq_zero.1 (hz.2.2.2 w fun h => h hw.1)) hX hen).1
    set V := C₄ * q.ε⁻¹ ^ c₄ * (C₅ * η) * Z with hV
    have hV₀ : 0 ≤ V := by positivity
    have hq' : SmallTransferRange (m - 1) q := ⟨fun x hx =>
      have g := hq.good x hx
      ⟨g.range, g.mem, g.two_K_le, g.scale, fun j hj => g.P_le j (by omega), g.P_lower⟩,
      hq.two_le, hq.alpha_le, hq.L_le⟩
    refine (hwindow hq' hrange (hΩ.trans hΩε) i (q.averagedOuter_periodic hE.outer_periodic τ hz.2.1)
      (fun w hw => JoinedParams.averagedOuter_eq_zero hrange E (hτ.trans (by norm_num)) z.2 hw)
        hV₀ fun n b hb => ?_).trans ?_
    · refine le_trans (smallSeminorm_mono _ ?_ le_rfl _) (h₃ n b (by omega))
      refine div_le_div_of_nonneg_right ?_ q.eps_pos.le
      linarith only [hrange.four_le_K]
    · refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ _) hV₀) ?_ 2)
      have h₄ := mul_le_mul_of_nonneg_right (hk₂ ht (k₁ + k₂) (Nat.le_add_left _ _)) hηZ
      rw [hP, hV]
      linarith only [h₄, show 2 * (C₄ * C₅) * q.ε⁻¹ ^ (c₆ + c₄) * (η * Z) =
        2 * (q.ε⁻¹ ^ c₆ * (C₄ * q.ε⁻¹ ^ c₄ * (C₅ * η) * Z)) by ring,
        show q.ε⁻¹ ^ (k₁ + k₂) * (η * Z) = q.ε⁻¹ ^ (k₁ + k₂) * η * Z by ring]
  refine (ballFrameIntegral_add_le (q.measurable_ballWeight i) _ _ _ _ _).trans
    ((mul_le_mul_right (add_le_add h₁ h₂) _).trans ?_)
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem calculus_dx (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).dx = joinedSmoothRadial := rfl

private theorem calculus_Y (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).Y = joinedSmoothLetter q.S := rfl

private theorem calculus_time (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) : (q.calculus P₁ τ).time =
    Sum.elim (fun i => if i = 0 then q.Ω.1 else q.Ω.2) fun _ => 0 := rfl

private theorem calculus_rot (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).rot = Sum.elim (fun _ => 0) fun _ => 1 := rfl

private theorem calculus_theta (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).θ = q.orderTheta := rfl

private theorem calculus_D (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (n : ℕ) :
    (q.calculus P₁ τ).D n = derivationPower joinedSmoothRadial n := by
  rw [JoinedOuterCalculus.D, calculus_dx]

private theorem calculus_W (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (b : List Letters) :
    (q.calculus P₁ τ).W b = derivationWord (joinedSmoothLetter q.S) b := by
  rw [JoinedOuterCalculus.W, calculus_Y]

/-- The ordered norm depends only on the derivatives of a calculus. -/
private theorem orderNorm_congr {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
    {d d' : JoinedOuterCalculus J A} (hdx : d.dx = d'.dx) (hY : d.Y = d'.Y) (ht : d.time = d'.time)
    (hr : d.rot = d'.rot) (N : Seminorm ℝ A) (m : ℕ) (F : A) :
    d.orderNorm N m F = d'.orderNorm N m F := by
  have h₀ : d.D₀ = d'.D₀ := by rw [JoinedOuterCalculus.D₀, JoinedOuterCalculus.D₀, hY, ht]
  have h : d.orderTerm N F = d'.orderTerm N F := by
    funext i b
    rw [JoinedOuterCalculus.orderTerm, JoinedOuterCalculus.orderTerm, JoinedOuterCalculus.D,
      JoinedOuterCalculus.D, JoinedOuterCalculus.W, h₀, hdx, hY, hr]
  rw [JoinedOuterCalculus.orderNorm, JoinedOuterCalculus.orderNorm, h]

/-- The ordered norm of the outer calculus does not depend on the large coefficient and the width. -/
private theorem calculus_orderNorm (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (P₁' : Smooth) (τ' : ℝ)
    (N : Seminorm ℝ Smooth) (m : ℕ) (F : Smooth) :
    (q.calculus P₁ τ).orderNorm N m F = (q.calculus P₁' τ').orderNorm N m F :=
  orderNorm_congr ((calculus_dx q P₁ τ).trans (calculus_dx q P₁' τ').symm)
    ((calculus_Y q P₁ τ).trans (calculus_Y q P₁' τ').symm)
    ((calculus_time q P₁ τ).trans (calculus_time q P₁' τ').symm)
    ((calculus_rot q P₁ τ).trans (calculus_rot q P₁' τ').symm) N m F

/-- Proposition 5.8, (5.43). Let `m ≥ 10` and `Ω₀ ≥ 0`. There is an exponent `c`, depending only on
`m` and `Ω₀`, such that for parameters with the conditions `SmallTransferRange m`,
`JoinedLinearOrderRange` and `|Ω₁| + |Ω₂| ≤ Ω₀ ≤ ε⁻¹`, for every center, every width `|τ| ≤ 1 /
100`, every operator `E` which is small of order `m` with the bound `η ≥ 0`, and every smooth joined
field `z`, the small perturbation of `z` at order `m` satisfies the bounds
`JoinedLinearOrderPerturbation` with `ε ^ (-c) η 𝒳_m(z)`. -/
theorem exists_joinedLinearOrder_perturbation {m : ℕ} (hm : 10 ≤ m) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ c : ℕ, ∀ {q : JoinedParams}, SmallTransferRange m q → JoinedLinearOrderRange q →
      |q.Ω.1| + |q.Ω.2| ≤ Ω₀ → Ω₀ ≤ q.ε⁻¹ → ∀ (i₀ i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.Small q m η → ∀ z : q.fieldSpace,
        JoinedLinearOrderPerturbation q E τ m i z
          (q.ε⁻¹ ^ c * η * q.fieldNorm i (q.fieldJet m i₀ z)) := by
  obtain ⟨c₁, C₁, hC₁, hlocal⟩ := exists_smallPerturbationBound_local hm hΩ₀
  obtain ⟨c₂, hframe⟩ := exists_ball_frame_le hm hΩ₀
  obtain ⟨C₃, hC₃, henergy⟩ := exists_smallBallEnergy_le m
  obtain ⟨C₄, hC₄, hfield⟩ := exists_orderNorm_le_fieldNorm m
  obtain ⟨k₁, hk₁⟩ := exists_pow_bound (C₁ * (C₃ * C₄)) c₁
  obtain ⟨k₂, hk₂⟩ := exists_pow_bound (C₃ * C₄) c₂
  refine ⟨k₁ + k₂, fun {q} hq hrange hΩ hΩε i₀ i {η τ} hη hτ {E} hE z => ?_⟩
  have ht := hrange.four_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans hrange.one_le_inv
  have hC₃₀ : 0 ≤ C₃ := zero_le_one.trans hC₃
  set W := q.fieldNorm i (q.fieldJet m i₀ z) with hW
  set A := (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 with hA
  set B := q.orderBallNorm i m (z : Ball × Smooth).1 with hB
  have hA₀ : 0 ≤ A := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hB₀ : 0 ≤ B := q.orderBallNorm_nonneg i m _
  have hsum : A + B ≤ C₄ * W := hfield q hrange.one_le_S i₀ i z
  have hW₀ : 0 ≤ W := by
    have h := (add_nonneg hA₀ hB₀).trans hsum
    exact nonneg_of_mul_nonneg_right h (zero_lt_one.trans_le hC₄)
  have hX₀ : 0 ≤ C₃ * B := mul_nonneg hC₃₀ hB₀
  have hAX : A + C₃ * B ≤ C₃ * C₄ * W := by
    have h₁ : A ≤ C₃ * A := le_mul_of_one_le_left hA₀ hC₃
    have h₂ := mul_le_mul_of_nonneg_left hsum hC₃₀
    linarith only [h₁, h₂, show C₃ * (A + B) = C₃ * A + C₃ * B by ring,
      show C₃ * (C₄ * W) = C₃ * C₄ * W by ring]
  have hen := henergy q i (z : Ball × Smooth).1
  have hηW : 0 ≤ η * W := mul_nonneg hη hW₀
  have hbound := hlocal hq hrange hΩ i 0 hη hτ hE z.2 hX₀ hen
  have hAcalc : (q.calculus 0 τ).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 = A :=
    calculus_orderNorm q 0 τ 0 0 _ m _
  rw [hAcalc] at hbound
  have hR₁ : C₁ * q.ε⁻¹ ^ c₁ * η * (A + C₃ * B) ≤ q.ε⁻¹ ^ (k₁ + k₂) * η * W := by
    have h₁ := mul_le_mul_of_nonneg_right (hk₁ ht (k₁ + k₂) (Nat.le_add_right _ _)) hηW
    have h₂ : C₁ * q.ε⁻¹ ^ c₁ * η * (A + C₃ * B) ≤ C₁ * q.ε⁻¹ ^ c₁ * η * (C₃ * C₄ * W) := by
      gcongr
    refine h₂.trans ((le_of_eq ?_).trans (h₁.trans_eq ?_)) <;> ring
  have hR₂ : q.ε⁻¹ ^ c₂ * η * (A + C₃ * B) ≤ q.ε⁻¹ ^ (k₁ + k₂) * η * W := by
    have h₁ := mul_le_mul_of_nonneg_right (hk₂ ht (k₁ + k₂) (Nat.le_add_left _ _)) hηW
    have h₂ : q.ε⁻¹ ^ c₂ * η * (A + C₃ * B) ≤ q.ε⁻¹ ^ c₂ * η * (C₃ * C₄ * W) := by
      gcongr
    refine h₂.trans ((le_of_eq ?_).trans (h₁.trans_eq ?_)) <;> ring
  have hword (b : List Letters) (f : Ball) : derivationWord (smallBallLetter smallCoordinates q.S) b f =
      ballFieldWord (joinedBallLetter q.S) b f := by
    rw [ballFieldWord_eq_derivationWord, show smallBallLetter smallCoordinates q.S =
      joinedBallLetter q.S from smallBallLetter_coordinate q.S]
  refine ⟨fun n b hb => ?_, fun l b hb => ?_, ?_, fun l b hb => ?_⟩
  · have h := hbound.outer n b (by omega)
    rw [calculus_D, calculus_W] at h
    exact h.trans hR₁
  · have h := hbound.outer_comm l b hb
    rw [hword, calculus_D, calculus_W, calculus_theta] at h
    exact h.trans hR₁
  · refine (hframe hq hrange hΩ hΩε i hη hτ hE z.2 hX₀ hen).trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ (by positivity) hR₂ 2
  · have h := hbound.ball_comm l b hb
    rw [hword, hword] at h
    exact h.trans hR₁

end NLW

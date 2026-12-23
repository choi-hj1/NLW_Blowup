module

public import NLW.Acoustic.JoinedLinearLineClass
public import NLW.Acoustic.JoinedLinearLineJet
import all NLW.Radial.JoinedRegularizationCompact
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical perturbation is small in the joined representations

Section 6.5: the additional changes of the coefficients, supported in a ball of radius less than
one, smooth, periodic, symmetric in the second order part and small in supremum with the derivatives
along `∂_τ` and in space, give a small operator of the joined problem in the directional sense. The
constant depends on the parameters, on the chart, on the radius of the support and on the number of
derivatives, and not on the perturbation. No derivative transverse to the time direction is used.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The hypotheses on a perturbation with smooth coefficients in the physical fields: the second
order part is symmetric, the coefficients are periodic in the angles, vanish for `ρ ≤ |y|`, and the
sum of the absolute values of their derivatives of order at most `m` along `∂_τ` and `∂_y` is at
most `η` at every point. -/
structure LinePhysSmall (q : JoinedParams) (D : LineCoefficients (Fin 4) Ball) (ρ : ℝ) (m : ℕ)
    (η : ℝ) : Prop where
  symm : D.Symm
  periodic : D.All (· ∈ joinedLinearBallPeriodic)
  support : D.All fun d => ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0
  bound : D.All fun d => ∀ p : Cell, smallJet (joinedLinearPoint p) q.linePhys m d ≤ η

section Periodic

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
  {P : Subalgebra ℝ (joinedSmoothAlgebra E)}

/-- The derivatives of a function of a class of periodic functions at a translated point. -/
private theorem jet_translate (hX : ∀ i, ∀ a ∈ P, X i a ∈ P) {z z' : E}
    (hP : ∀ a ∈ P, (a : E → ℝ) z = (a : E → ℝ) z') (n : ℕ) {a : joinedSmoothAlgebra E} (ha : a ∈ P) :
    smallJet (joinedLinearPoint z) X n a = smallJet (joinedLinearPoint z') X n a := by
  induction n generalizing a with
  | zero => exact congrArg abs (hP a ha)
  | succ n ih =>
    exact congrArg₂ (· + ·) (congrArg abs (hP a ha)) (sum_congr rfl fun i _ => ih (hX i a ha))

private theorem fract_ball (y : Cell) : ∀ a ∈ joinedLinearBallPeriodic, (a : Cell → ℝ) y =
    (a : Cell → ℝ) ((Int.fract y.1.1, Int.fract y.1.2), y.2) := fun a ha => by
  have h₁ : Function.Periodic (a : Cell → ℝ) ((1, 0), 0) := fun y => ha 0 y
  have h₂ : Function.Periodic (a : Cell → ℝ) ((0, 1), 0) := fun y => ha 1 y
  have h : ((Int.fract y.1.1, Int.fract y.1.2), y.2) =
      y - ⌊y.1.1⌋ • (((1, 0), 0) : Cell) - ⌊y.1.2⌋ • (((0, 1), 0) : Cell) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  rw [h, h₂.sub_zsmul_eq, h₁.sub_zsmul_eq]

private theorem fract_outer (z : Outer) : ∀ a ∈ smallPeriodic, (a : Outer → ℝ) z =
    (a : Outer → ℝ) (z.1, (Int.fract z.2.1.1, Int.fract z.2.1.2), z.2.2) := fun a ha => by
  have h₁ : Function.Periodic (a : Outer → ℝ) (0, (1, 0), 0) := fun y => ha 0 y
  have h₂ : Function.Periodic (a : Outer → ℝ) (0, (0, 1), 0) := fun y => ha 1 y
  have h : ((z.1, (Int.fract z.2.1.1, Int.fract z.2.1.2), z.2.2) : Outer) =
      z - ⌊z.2.1.1⌋ • ((0, (1, 0), 0) : Outer) - ⌊z.2.1.2⌋ • ((0, (0, 1), 0) : Outer) := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
  rw [h, h₂.sub_zsmul_eq, h₁.sub_zsmul_eq]

private theorem fract_mem (Θ : ℝ × ℝ) :
    ((Int.fract Θ.1, Int.fract Θ.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

end Periodic

/-- The germs which vanish at a point. -/
private def germIdeal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    Ideal (joinedSmoothAlgebra E) where
  carrier := {u | (u : E → ℝ) =ᶠ[𝓝 z] fun _ => 0}
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv] with x hx hy
    change (u : E → ℝ) x + (v : E → ℝ) x = 0
    rw [hx, hy, add_zero]
  zero_mem' := .rfl
  smul_mem' a u hu := by
    filter_upwards [hu] with x hx
    change (a : E → ℝ) x * (u : E → ℝ) x = 0
    rw [hx, mul_zero]

private theorem jet_eq_zero {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I]
    {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {z : E}
    {u : joinedSmoothAlgebra E} (hu : u ∈ germIdeal z) (n : ℕ) :
    smallJet (joinedLinearPoint z) X n u = 0 := by
  have h : (u : E → ℝ) =ᶠ[𝓝 z] ((0 : joinedSmoothAlgebra E) : E → ℝ) := hu
  rw [joinedLinearJet_congr X n h, smallJet_zero]

private theorem abs_word_le {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) {m : ℕ}
    (w : JoinedLinearWord I m) (e : joinedSmoothAlgebra E) (z : E) :
    |(w.map X e : E → ℝ) z| ≤ smallJet (joinedLinearPoint z) X m e :=
  word_le_smallJet (joinedLinearPoint z) X (List.ofFn w.2)
    (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2) e

/-- The derivatives of all coefficients of a physical operator at a point. -/
private noncomputable def physJet (q : JoinedParams) (m : ℕ) (p : Cell)
    (D : LineCoefficients (Fin 4) Ball) : ℝ :=
  ∑ k, ∑ l, smallJet (joinedLinearPoint p) q.linePhys m (D.two k l) +
    ∑ k, smallJet (joinedLinearPoint p) q.linePhys m (D.one k) +
      smallJet (joinedLinearPoint p) q.linePhys m D.zero

private theorem physJet_nonneg (q : JoinedParams) (m : ℕ) (p : Cell)
    (D : LineCoefficients (Fin 4) Ball) : 0 ≤ physJet q m p D :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)
    (sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)) (smallJet_nonneg _ _ _ _)

private theorem physJet_le {q : JoinedParams} {m : ℕ} {D : LineCoefficients (Fin 4) Ball} {η : ℝ}
    (h : D.All fun d => ∀ p : Cell, smallJet (joinedLinearPoint p) q.linePhys m d ≤ η) (p : Cell) :
    physJet q m p D ≤ 21 * η := by
  have h₁ : ∑ k, ∑ l, smallJet (joinedLinearPoint p) q.linePhys m (D.two k l) ≤ 16 * η := by
    refine (sum_le_sum fun k _ => sum_le_sum fun l _ => h.1 k l p).trans_eq ?_
    simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₂ : ∑ k, smallJet (joinedLinearPoint p) q.linePhys m (D.one k) ≤ 4 * η := by
    refine (sum_le_sum fun k _ => h.2.1 k p).trans_eq ?_
    simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₃ := h.2.2 p
  unfold physJet
  linarith

/-- The pullbacks of the coefficients are bounded by the coefficients at the physical point. -/
private theorem boundAt_map (q : JoinedParams) {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I]
    {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {φ : E → Cell}
    {hφ : ContDiff ℝ ∞ φ} {n : I → Fin 4 → joinedSmoothAlgebra E}
    (h : ∀ i g, X i (linePullback φ hφ g) = ∑ k, n i k * linePullback φ hφ (q.linePhys k g))
    {Q : Set E} (hQ : IsCompact Q) (m : ℕ) :
    LineCoefficients.BoundAt Q X m (fun z D => physJet q m (φ z) D)
      fun D : LineCoefficients (Fin 4) Ball => D.map (linePullback φ hφ) := by
  obtain ⟨C, hC, hb⟩ := linePullback_boundAt h hQ m
  have hj (p : Cell) (d : Ball) := smallJet_nonneg (joinedLinearPoint p) q.linePhys m d
  have h₂ (p : Cell) (D : LineCoefficients (Fin 4) Ball) :
      0 ≤ ∑ k, ∑ l, smallJet (joinedLinearPoint p) q.linePhys m (D.two k l) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hj _ _
  have h₁ (p : Cell) (D : LineCoefficients (Fin 4) Ball) :
      0 ≤ ∑ k, smallJet (joinedLinearPoint p) q.linePhys m (D.one k) := sum_nonneg fun _ _ => hj _ _
  refine ⟨fun k l => ⟨C, hC, fun z hz D => (hb z hz _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩,
    fun k => ⟨C, hC, fun z hz D => (hb z hz _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩,
    ⟨C, hC, fun z hz D => (hb z hz _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩⟩
  · have h₃ := (single_le_sum (f := fun l => smallJet (joinedLinearPoint (φ z)) q.linePhys m
      (D.two k l)) (fun l _ => hj _ _) (Finset.mem_univ l)).trans
        (single_le_sum (f := fun k => ∑ l, smallJet (joinedLinearPoint (φ z)) q.linePhys m
          (D.two k l)) (fun k _ => sum_nonneg fun l _ => hj _ _) (Finset.mem_univ k))
    unfold physJet
    linarith [h₁ (φ z) D, hj (φ z) D.zero]
  · have h₃ := single_le_sum (f := fun k => smallJet (joinedLinearPoint (φ z)) q.linePhys m
      (D.one k)) (fun k _ => hj _ _) (Finset.mem_univ k)
    unfold physJet
    linarith [h₂ (φ z) D, hj (φ z) D.zero]
  · unfold physJet
    linarith [h₂ (φ z) D, h₁ (φ z) D]

section BallBound

variable (q : JoinedParams)

/-- The points of the ball over the physical ball of radius `ρ` and a period cell. -/
private def ballSupport (ρ : ℝ) : Set Cell :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
    {Y : Space | ‖(joinedHyperboloidTime Y)⁻¹ • Y‖ ≤ ρ}

private theorem isCompact_ballSupport {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    IsCompact (ballSupport ρ) := by
  refine (isCompact_Icc.prod isCompact_Icc).prod ?_
  have hc : Continuous fun Y : Space => ‖(joinedHyperboloidTime Y)⁻¹ • Y‖ :=
    ((contDiff_joinedHyperboloidTime.continuous.inv₀ fun Y => (joinedHyperboloidTime_pos Y).ne').smul
      continuous_id).norm
  refine (isCompact_closedBall (0 : Space) (ρ / Real.sqrt (1 - ρ ^ 2))).of_isClosed_subset
    (isClosed_le hc continuous_const) fun Y hY => ?_
  have h₁ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hY' : ‖(lineBallPoint ((0, 0), Y)).2‖ ≤ ρ := hY
  have h₂ := lineBallInverse_point ((0, 0), Y)
  have h₃ : Y = (Real.sqrt (1 - ‖(lineBallPoint ((0, 0), Y)).2‖ ^ 2))⁻¹ •
      (lineBallPoint ((0, 0), Y)).2 := (congrArg Prod.snd h₂).symm
  rw [mem_closedBall_zero_iff, h₃, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_eq_inv_mul]
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hY' 2
  exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.2 h₁) (Real.sqrt_le_sqrt (by linarith))) hY'
    (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))

private theorem ballUp_periodic (k : Fin 4) (i : Option (Fin 3)) :
    lineBallUp k i ∈ joinedLinearBallPeriodic := fun j y => by
  have h : (y + joinedLinearTorusUnit j).2 = y.2 := add_zero _
  refine Fin.cases ?_ (fun k => ?_) k
  · rcases i with _ | i <;> rfl
  · rcases i with _ | i
    · rfl
    · change (if k = i then joinedHyperboloidTime (y + joinedLinearTorusUnit j).2 else 0) +
        (y + joinedLinearTorusUnit j).2 k * (y + joinedLinearTorusUnit j).2 i *
          (joinedHyperboloidTime (y + joinedLinearTorusUnit j).2 *
            (1 + joinedHyperboloidTime (y + joinedLinearTorusUnit j).2)⁻¹) = _
      rw [h]
      rfl

private theorem perturbBall_periodic {D : LineCoefficients (Fin 4) Ball}
    (hD : D.All (· ∈ joinedLinearBallPeriodic)) :
    (linePerturbBall q D).All (· ∈ joinedLinearBallPeriodic) := by
  have h (d : Ball) (hd : d ∈ joinedLinearBallPeriodic) :
      lineBallPull d ∈ joinedLinearBallPeriodic := fun j y => by
    rw [lineBallPull_apply, lineBallPull_apply]
    refine Eq.trans (congrArg (d : Cell → ℝ) ?_) (hd j (lineBallPoint y))
    refine Prod.ext rfl ?_
    change (joinedHyperboloidTime (y.2 + 0))⁻¹ • (y.2 + 0) = (joinedHyperboloidTime y.2)⁻¹ • y.2 + 0
    rw [add_zero, add_zero]
  exact LineCoefficients.All.push (P := joinedLinearBallPeriodic)
    (e := D.map lineBallPull) ⟨fun k l => h _ (hD.1 k l), fun k => h _ (hD.2.1 k), h _ hD.2.2⟩
      (fun i a ha => q.ballComponent_mem_periodic (some i) ha) ballUp_periodic

/-- The bound of the coefficients on the ball. -/
private theorem exists_ball_bound {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : LineCoefficients (Fin 4) Ball) (η : ℝ), LinePhysSmall q D ρ m η →
      (linePerturbBall q D).All fun e => ∀ (w : LineBallWord m) (y : Cell),
        |(w.map q.ballField e : Cell → ℝ) y| ≤ C * η := by
  have hQ := isCompact_ballSupport hρ₀ hρ
  have hb := (boundAt_map q (X := q.ballField) (φ := lineBallPoint)
    (hφ := contDiff_lineBallPoint) (ballField_lineBallPull q) hQ m).push hQ lineBallUp
  obtain ⟨C, hC, h⟩ := hb.exists_const fun z _ D => physJet_nonneg q m _ D
  refine ⟨C * 21, by positivity, fun D η hD => ?_⟩
  have hη : 0 ≤ η := (smallJet_nonneg _ _ _ _).trans (hD.bound.2.2 0)
  have hper := perturbBall_periodic q hD.periodic
  have key : ∀ y : Cell, (linePerturbBall q D).All fun e =>
      smallJet (joinedLinearPoint y) q.ballField m e ≤ C * 21 * η := fun y => by
    by_cases hy : ‖(joinedHyperboloidTime y.2)⁻¹ • y.2‖ ≤ ρ
    · have h₁ := h ((Int.fract y.1.1, Int.fract y.1.2), y.2) ⟨fract_mem y.1, hy⟩ D
      have h₂ : C * physJet q m (lineBallPoint ((Int.fract y.1.1, Int.fract y.1.2), y.2)) D ≤
          C * 21 * η := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (physJet_le hD.bound _) hC
      have h₃ {e : Ball} (he : e ∈ joinedLinearBallPeriodic) := jet_translate
        (P := joinedLinearBallPeriodic) (X := q.ballField)
          (fun i a ha => q.ballComponent_mem_periodic (some i) ha) (fract_ball y) m he
      exact ⟨fun i j => (h₃ (hper.1 i j)).trans_le ((h₁.1 i j).trans h₂),
        fun i => (h₃ (hper.2.1 i)).trans_le ((h₁.2.1 i).trans h₂),
        (h₃ hper.2.2).trans_le (h₁.2.2.trans h₂)⟩
    · have hc : Continuous fun y : Cell => ‖(lineBallPoint y).2‖ :=
        (continuous_norm.comp continuous_snd).comp contDiff_lineBallPoint.continuous
      have h₁ (d : Ball) (hd : ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0) :
          lineBallPull d ∈ germIdeal y :=
        (hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hy))).mono fun x hx =>
          hd _ (le_of_lt hx)
      have h₂ : (D.map lineBallPull).All (· ∈ germIdeal y) :=
        ⟨fun k l => h₁ _ (hD.support.1 k l), fun k => h₁ _ (hD.support.2.1 k),
          h₁ _ hD.support.2.2⟩
      have h₃ := h₂.push_ideal (X := q.ballField) lineBallUp
      have h₄ {e : Ball} (he : e ∈ germIdeal y) :
          smallJet (joinedLinearPoint y) q.ballField m e ≤ C * 21 * η := by
        rw [jet_eq_zero he]
        positivity
      exact ⟨fun i j => h₄ (h₃.1 i j), fun i => h₄ (h₃.2.1 i), h₄ h₃.2.2⟩
  exact ⟨fun i j w y => (abs_word_le _ w _ y).trans ((key y).1 i j),
    fun i w y => (abs_word_le _ w _ y).trans ((key y).2.1 i),
    fun w y => (abs_word_le _ w _ y).trans (key y).2.2⟩

end BallBound

section OuterBound

variable {q : JoinedParams} (c : LineChart q)

private theorem outerUp_periodic (k : Fin 4) (i : Option (Option (Fin 3))) :
    c.outerUp k i ∈ smallPeriodic := by
  have hω (j : Fin 3) : lineOuterCoordinate j ∈ smallPeriodic := fun l z =>
    congrArg (fun y : Space => y j) (add_zero z.2.2)
  have hite (P : Prop) [Decidable P] (j : Fin 3) :
      (if P then lineOuterCoordinate j else 0) ∈ smallPeriodic := by
    split
    · exact hω j
    · exact zero_mem _
  refine Fin.cases ?_ (fun k => ?_) k
  · rcases i with _ | _ | i
    · exact zero_mem _
    · exact smallPeriodic.algebraMap_mem _
    · exact zero_mem _
  · rcases i with _ | _ | i
    · exact mul_mem (radialFunction_mem_smallPeriodic _) (hω k)
    · exact mul_mem (radialFunction_mem_smallPeriodic _) (hω k)
    · exact mul_mem (radialFunction_mem_smallPeriodic _) (sub_mem (hite _ _) (hite _ _))

private theorem perturbOuter_periodic {D : LineCoefficients (Fin 4) Ball}
    (hD : D.All (· ∈ joinedLinearBallPeriodic)) : (c.perturbOuter D).All (· ∈ smallPeriodic) := by
  have h (d : Ball) (hd : d ∈ joinedLinearBallPeriodic) : c.outerPull d ∈ smallPeriodic :=
    fun j z => by
      rw [c.outerPull_apply, c.outerPull_apply]
      refine Eq.trans (congrArg (d : Cell → ℝ) ?_) (hd j (c.outerPoint z))
      refine Prod.ext ?_ ?_
      · change z.2.1 + _ + c.phase (z.1 + 0) • q.Ω = z.2.1 + c.phase z.1 • q.Ω + _
        rw [add_zero]
        exact add_right_comm _ _ _
      · change c.rad (z.1 + 0) • (z.2.2 + 0) = c.rad z.1 • z.2.2 + 0
        rw [add_zero, add_zero, add_zero]
  have h₁ : (D.map c.outerPull).All (· ∈ smallPeriodic) :=
    ⟨fun k l => h _ (hD.1 k l), fun k => h _ (hD.2.1 k), h _ hD.2.2⟩
  have hX (i) (a) (ha : a ∈ smallPeriodic) := q.outerField_periodic i ha
  exact ((h₁.push hX (outerUp_periodic c)).conj hX (radialFunction_mem_smallPeriodic _)).scale
    (radialFunction_mem_smallPeriodic _)

/-- The bound of the coefficients on the outer interval. -/
private theorem exists_outer_bound {ρ : ℝ} (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : LineCoefficients (Fin 4) Ball) (η : ℝ), LinePhysSmall q D ρ m η →
      (c.perturbOuter D).All fun e => ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 →
        |(w.map q.outerField e : Outer → ℝ) z| ≤ C * η := by
  have hQ : IsCompact (Icc (c.inv ρ) (c.inv (-ρ)) ×ˢ smallCellSet) :=
    isCompact_Icc.prod isCompact_smallCellSet
  have hb := (((boundAt_map q (X := q.outerField) (φ := c.outerPoint) (hφ := c.contDiff_outerPoint)
    c.outerField_outerPull hQ m).push hQ c.outerUp).conj hQ c.amplitudeInv).scale hQ c.sourceFn
  obtain ⟨C, hC, h⟩ := hb.exists_const fun z _ D => physJet_nonneg q m _ D
  refine ⟨C * 21, by positivity, fun D η hD => ?_⟩
  have hη : 0 ≤ η := (smallJet_nonneg _ _ _ _).trans (hD.bound.2.2 0)
  have hper := perturbOuter_periodic c hD.periodic
  have key : ∀ z : Outer, ‖z.2.2‖ = 1 → (c.perturbOuter D).All fun e =>
      smallJet (joinedLinearPoint z) q.outerField m e ≤ C * 21 * η := fun z hz => by
    have hn : ‖(c.outerPoint z).2‖ = |c.rad z.1| := by
      change ‖c.rad z.1 • z.2.2‖ = _
      rw [norm_smul, hz, mul_one, Real.norm_eq_abs]
    by_cases hy : |c.rad z.1| ≤ ρ
    · have hx : z.1 ∈ Icc (c.inv ρ) (c.inv (-ρ)) := by
        obtain ⟨h₁, h₂⟩ := abs_le.1 hy
        exact ⟨c.strictAnti_rad.le_iff_ge.1 (by rwa [c.rad_inv]),
          c.strictAnti_rad.le_iff_ge.1 (by rwa [c.rad_inv])⟩
      have h₁ := h (z.1, (Int.fract z.2.1.1, Int.fract z.2.1.2), z.2.2)
        ⟨hx, fract_mem z.2.1, mem_sphere_zero_iff_norm.2 hz⟩ D
      have h₂ : C * physJet q m (c.outerPoint (z.1, (Int.fract z.2.1.1, Int.fract z.2.1.2),
          z.2.2)) D ≤ C * 21 * η := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (physJet_le hD.bound _) hC
      have h₃ {e : Smooth} (he : e ∈ smallPeriodic) := jet_translate (P := smallPeriodic)
        (X := q.outerField) (fun i a ha => q.outerField_periodic i ha) (fract_outer z) m he
      exact ⟨fun i j => (h₃ (hper.1 i j)).trans_le ((h₁.1 i j).trans h₂),
        fun i => (h₃ (hper.2.1 i)).trans_le ((h₁.2.1 i).trans h₂),
        (h₃ hper.2.2).trans_le (h₁.2.2.trans h₂)⟩
    · have hc : Continuous fun z : Outer => ‖(c.outerPoint z).2‖ :=
        (continuous_norm.comp continuous_snd).comp c.contDiff_outerPoint.continuous
      have hlt : ρ < ‖(c.outerPoint z).2‖ := by
        rw [hn]
        exact not_le.1 hy
      have h₁ (d : Ball) (hd : ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0) :
          c.outerPull d ∈ germIdeal z :=
        (hc.continuousAt.eventually (lt_mem_nhds hlt)).mono fun x hx => hd _ (le_of_lt hx)
      have h₂ : (D.map c.outerPull).All (· ∈ germIdeal z) :=
        ⟨fun k l => h₁ _ (hD.support.1 k l), fun k => h₁ _ (hD.support.2.1 k),
          h₁ _ hD.support.2.2⟩
      have h₃ := ((h₂.push_ideal (X := q.outerField) c.outerUp).conj_ideal (X := q.outerField)
        c.amplitudeInv).scale_ideal c.sourceFn
      have h₄ {e : Smooth} (he : e ∈ germIdeal z) :
          smallJet (joinedLinearPoint z) q.outerField m e ≤ C * 21 * η := by
        rw [jet_eq_zero he]
        positivity
      exact ⟨fun i j => h₄ (h₃.1 i j), fun i => h₄ (h₃.2.1 i), h₄ h₃.2.2⟩
  exact ⟨fun i j w z hz => (abs_word_le _ w _ z).trans ((key z hz).1 i j),
    fun i w z hz => (abs_word_le _ w _ z).trans ((key z hz).2.1 i),
    fun w z hz => (abs_word_le _ w _ z).trans (key z hz).2.2⟩

/-- Section 6.5: a perturbation with smooth physical coefficients, small in supremum with its
derivatives of order at most `m` along `∂_τ` and in space and supported in `|y| < ρ < 1`, is a small
operator of the joined problem in the directional sense. The constant does not depend on the
perturbation; nothing is assumed on its derivatives transverse to `Ω`. -/
theorem LineChart.exists_lineSmall_perturb {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : LineCoefficients (Fin 4) Ball) (η : ℝ), LinePhysSmall q D ρ m η →
      (c.perturb D).LineSmall q m (C * η) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ball_bound q hρ₀ hρ m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_outer_bound c (ρ := ρ) m
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun D η hD => ?_⟩
  have hη : 0 ≤ η := (smallJet_nonneg _ _ _ _).trans (hD.bound.2.2 0)
  have hb := h₁ D η hD
  have ho := h₂ D η hD
  have hsymm : (D.map c.outerPull).Symm := fun k l => congrArg c.outerPull (hD.symm k l)
  have hsymm' : (D.map lineBallPull).Symm := fun k l => congrArg lineBallPull (hD.symm k l)
  have hcut (e : Smooth) (z : Outer) (hz : 1 + q.ε * z.1 < 1 / 4) :
      ((c.sourceFn * e : Smooth) : Outer → ℝ) z = 0 := by
    change q.lineCut z.1 * c.sourceFactor z.1 * (e : Outer → ℝ) z = 0
    rw [JoinedParams.lineCut_eq_zero hz.le, zero_mul, zero_mul]
  have hl₁ : C₁ * η ≤ max C₁ C₂ * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη
  have hl₂ : C₂ * η ≤ max C₁ C₂ * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  exact {
    outer_symm := fun i j => congrArg (c.sourceFn * ·) (congrArg (c.amplitudeInv * ·)
      (hsymm.push (X := q.outerField) c.outerUp i j))
    ball_symm := fun i j => hsymm'.push (X := q.ballField) lineBallUp i j
    outer_periodic := perturbOuter_periodic c hD.periodic
    ball_periodic := perturbBall_periodic q hD.periodic
    support := ⟨fun i j z hz => hcut _ z hz, fun i z hz => hcut _ z hz, fun z hz => hcut _ z hz⟩
    transition := c.perturb_transition D
    outer_bound := ⟨fun i j w z hz => (ho.1 i j w z hz).trans hl₂,
      fun i w z hz => (ho.2.1 i w z hz).trans hl₂, fun w z hz => (ho.2.2 w z hz).trans hl₂⟩
    ball_bound := ⟨fun i j w y => (hb.1 i j w y).trans hl₁,
      fun i w y => (hb.2.1 i w y).trans hl₁, fun w y => (hb.2.2 w y).trans hl₁⟩ }

end OuterBound

end NLW

module

public import NLW.Radial.SmallProductBound
public import NLW.Radial.SmallProductBallActual
public import NLW.Radial.JoinedLinearDefsWave

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator with small coefficients in the joined equations

Section 5.4, (5.37), and (5.43). The bounds of the small perturbation hold in two cases.

* The coefficients are at most `η` in the uniformly local norms of order `m ≥ 10`, and the letters
  are the two derivatives in the torus variables and the rotations.
* The derivatives of order at most `m` of the coefficients along the letters and the space
  variables are at most `η`. The letters are the derivatives in at most two torus directions,
  for instance `D₀ = Ω · ∂_Θ` alone, and the rotations.

In the second case `m ≥ 1`, the coefficients are of period one, and the coefficients on the
outer interval vanish for `κ < 1 / 4`.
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

section Mono

/-- The product estimate with a larger bound. -/
theorem JoinedOuterCalculus.ProductCoefficient.mono {J A : Type*} [Fintype J] [CommRing A]
    [Algebra ℝ A] {d : JoinedOuterCalculus J A} {N₁ N₂ : Seminorm ℝ A} {m : ℕ} {η η' : ℝ} {e : A}
    (hm : 1 ≤ m) (h : d.ProductCoefficient N₁ N₂ m η e) (hη : η ≤ η') :
    d.ProductCoefficient N₁ N₂ m η' e where
  mul_le u := (h.mul_le u).trans (mul_le_mul_of_nonneg_right hη (apply_nonneg _ _))
  product v V hv := by
    have hV : 0 ≤ V := (apply_nonneg N₂ _).trans (hv 0 [] (by simp; omega))
    exact fun i a k b h₁ h₂ => (h.product v V hv i a k b h₁ h₂).trans
      (mul_le_mul_of_nonneg_right hη hV)

theorem SmallOuterCoefficient.mono {d : JoinedOuterCalculus Letters Smooth} {S : ℝ} {ρ : Cell → ℝ}
    {hρ : Continuous ρ} {m : ℕ} {η η' a b : ℝ} {e : Smooth} (hm : 1 ≤ m)
    (h : SmallOuterCoefficient d S hρ m η a b e) (hη : η ≤ η') :
    SmallOuterCoefficient d S hρ m η' a b e :=
  ⟨h.product.mono hm hη, h.periodic, h.support⟩

theorem SmallBallOperator.mono {T : Type*} [Fintype T] {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} {m : ℕ}
    {r R₁ η η' : ℝ} {E : Ball →ₗ[ℝ] Ball} (h : SmallBallOperator t Ω m r R₁ η E) (hη₀ : 0 ≤ η)
    (hη : η ≤ η') : SmallBallOperator t Ω m r R₁ η' E where
  periodic := h.periodic
  support := h.support
  chart c hc := by
    obtain ⟨a, ha, hp⟩ := h.chart c hc
    refine ⟨a, ha, fun g hg => ?_⟩
    obtain ⟨M, h₁, h₂, h₃, h₄⟩ := hp g hg
    exact ⟨M, h₁, h₂, h₃, h₄.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη₀ hη 2)) _)⟩

end Mono

/-- The calculus of the joined problem with the two torus derivatives and the rotations. -/
theorem smallJoinedCalculus_actual {q : JoinedParams} (hq : JoinedLinearOrderRange q) {Ω₀ : ℝ}
    (hΩ : |q.Ω.1| + |q.Ω.2| ≤ Ω₀) (P₁ : Smooth) (τ : ℝ) :
    SmallJoinedCalculus q Ω₀ smallCoordinates (q.calculus P₁ τ) (q.calculus P₁ τ) id where
  letters := smallJoinedLetters_calculus q P₁ τ
  directions := by
    obtain ⟨s, h₁, h₂⟩ := smallDirections_coordinate q.Ω
    exact ⟨s, h₁, h₂.trans hΩ⟩
  widening := JoinedOuterCalculus.Widening.refl _
  outer :=
    have h := smallOuterCalculus_actual (Ω := q.Ω) (P₁ := P₁) (τ := τ) (hP := q.contDiff_outerP)
      (hb := q.contDiff_outerB) (hq := q.contDiff_outerQ) hq.one_le_S hΩ
    ⟨rfl, h.letter, rfl, ⟨h.relations.1, h.relations.2, h.relations.3⟩, h.time⟩
  frame := q.calculus_frame P₁ τ

/-- The calculus of the joined problem with the time derivative `D₀ = Ω · ∂_Θ` and the rotations. -/
theorem smallJoinedCalculus_directional {q : JoinedParams} (hq : JoinedLinearOrderRange q)
    {d : JoinedOuterCalculus (Unit ⊕ Fin 3) Smooth} (hd : SmallDirectionalCalculus q.S q.ε q.Ω d)
    (hrot : d.rot (Sum.inl ()) = 0) :
    SmallJoinedCalculus q 1 (fun _ => q.Ω) d d.widen (Sum.map (fun _ => 0) id) := by
  have htime (u : Smooth) : d.D₀ u = q.outerField (some none) u := by
    rw [JoinedOuterCalculus.D₀_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    simp only [hd.time_rotation, zero_smul, Finset.sum_const_zero, add_zero]
    rw [show d.time (Sum.inl default) = 1 from hd.time_phase, one_smul]
    exact hd.phase u
  exact
    { letters := ⟨hd.dx, fun _ => hd.phase, hd.rotation, htime, fun _ => hrot, hd.rot⟩
      directions := smallDirections_unit q.Ω
      widening := JoinedOuterCalculus.widening_widen d
      outer := smallOuterCalculus_directional hq.one_le_S hd
      frame := fun k => by
        refine LinearMap.ext fun u => ?_
        rcases k with - | - | r
        · exact congrArg (fun L : Derivation ℝ Smooth Smooth => L u) hd.dx
        · exact ((JoinedOuterCalculus.widening_widen d).D₀ u).trans (htime u)
        · exact congrArg (fun L : Derivation ℝ Smooth Smooth => L u) (hd.rotation r) }

/-- The radius of the sphere is at least four. -/
theorem JoinedLinearOrderRange.four_le_S {q : JoinedParams} (hq : JoinedLinearOrderRange q) :
    4 ≤ q.S := by
  have h₁ := hq.one_le_radialXi
  have h₂ : 1 ≤ Real.sinh (radialXi q.α q.L 1) :=
    h₁.trans (Real.self_le_sinh_iff.2 (zero_le_one.trans h₁))
  change 4 ≤ Real.sinh (radialXi q.α q.L 1) / q.ε
  rw [le_div_iff₀ q.eps_pos]
  linarith only [h₂, hq.eps_le]

/-- The outer component of a joined field represents the component on the ball near the interface. -/
theorem JoinedParams.field_eq_transition {q : JoinedParams} {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) :
    ∀ w ∈ joinedLinearOrderLocus q.overlap,
      (z.2 : Outer → ℝ) w = (q.transition z.1 : Outer → ℝ) w := fun w hw =>
  sub_eq_zero.1 (hz.2.2.2 w fun h => h hw.1)

/-- Proposition 5.8, (5.43). The coefficients of a small operator which are at most `η` in the
uniformly local norms of order `m ≥ 10` satisfy the product estimates of order `m` on the outer
interval and on the ball, with the bound `C ε ^ (-2) η`. The constant depends only on `m`. -/
theorem exists_smallCoefficient_of_local {m : ℕ} (hm : 10 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : JoinedParams}, JoinedLinearOrderRange q →
      ∀ (i : Option UnitSphere) (P₁ : Smooth) (τ : ℝ) {η : ℝ}, 0 ≤ η →
      ∀ {E : JoinedSmallOperator}, E.Small q m η →
        E.OuterForall (fun e => ∀ b, SmallOuterCoefficient (q.calculus P₁ τ) q.S
          (q.continuous_outerWeight i) m (C * q.ε⁻¹ ^ 2 * η) q.left b e) ∧
        SmallBallOperator smallCoordinates q.Ω m (1 / 100) (radialXi q.α q.L (11 / 10 * q.K))
          (C * q.ε⁻¹ ^ 2 * η) (q.smallBallCut E) := by
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.exists_smallBallOperator_of_local hm
  set K : ℝ := 7116521984 * 3 with hK
  refine ⟨K + C₁, by positivity, ?_⟩
  intro q hrange i P₁ τ η hη E hE
  have ht : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le)
  have ht₀ : 0 ≤ q.ε⁻¹ ^ 2 := zero_le_one.trans ht
  have hle₁ : K * η ≤ (K + C₁) * q.ε⁻¹ ^ 2 * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    exact (le_add_of_nonneg_right hC₁).trans (le_mul_of_one_le_right (by positivity) ht)
  have hle₂ : C₁ * q.ε⁻¹ ^ 2 * η ≤ (K + C₁) * q.ε⁻¹ ^ 2 * η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      ht₀) hη
  have houter {e : Smooth} (hper : e ∈ smallPeriodic)
      (hsupp : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (he : SmallLocalBound q.S m η e) (b : ℝ) : SmallOuterCoefficient (q.calculus P₁ τ) q.S
        (q.continuous_outerWeight i) m ((K + C₁) * q.ε⁻¹ ^ 2 * η) q.left b e :=
    (smallOuterCoefficient_of_local (q.continuous_outerWeight i) hm hrange.four_le_S hη (by norm_num)
      (hrange.weightBound i) rfl rfl he hper (hrange.mem_smallRadialIdeal hsupp)).mono (by omega) hle₁
  obtain ⟨hp, hs, hb⟩ := And.intro hE.outer_periodic (And.intro hE.support hE.outer_bound)
  exact ⟨⟨fun k n => houter (hp.1 k n) (hs.1 k n) (hb.1 k n),
    fun k => houter (hp.2.1 k) (hs.2.1 k) (hb.2.1 k), houter hp.2.2 hs.2.2 hb.2.2⟩,
      (h₁ q hη hE.ball_periodic hE.ball_bound).mono (by positivity) hle₂⟩

/-- Proposition 5.8, (5.43). The bounds of the averaged small operator, whose coefficients are at
most `η` in the uniformly local norms of order `m ≥ 10`, in the joined equations with the torus
derivatives and the rotations. The pair `z` is a smooth joined field, and `X` is any bound for the
square root of the energy of order `m` of its component on the ball. The numbers `c` and `C` depend
only on `m` and `Ω₀`. The bounds are uniform in the center of the weight and in the width `|τ| ≤ 1 /
100`. -/
theorem exists_smallPerturbationBound_local {m : ℕ} (hm : 10 ≤ m) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ → ∀ (i : Option UnitSphere) (P₁ : Smooth)
      {η τ : ℝ}, 0 ≤ η → |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.Small q m η →
      ∀ {z : Ball × Smooth}, z ∈ q.fieldSpace → ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy smallCoordinates q.Ω (q.ballWeight i) q.xiCut m z.1 ≤
          ENNReal.ofReal (X ^ 2) →
        SmallPerturbationBound q E τ smallCoordinates (q.calculus P₁ τ) i m z
          (C * q.ε⁻¹ ^ c * η * ((q.calculus P₁ τ).orderNorm (q.orderOuter i) m z.2 + X)) := by
  obtain ⟨c, C, hC, h⟩ := exists_smallPerturbationBound (Fin 2) m hΩ₀
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallCoefficient_of_local hm
  refine ⟨c + 2, C * C₁, by positivity, ?_⟩
  intro q hq hrange hΩ i P₁ η τ hη hτ E hE z hz X hX hen
  obtain ⟨houter, hball⟩ := h₁ hrange i P₁ τ hη hE
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hmain := h hq hrange (smallJoinedCalculus_actual hrange hΩ P₁ τ) i (by positivity) hτ
    houter hE.outer_periodic hE.ball_periodic hball hz.1 hz.2.1 (JoinedParams.field_eq_transition hz) hX hen
  convert hmain using 1
  rw [pow_add]
  ring

/-- The derivatives `∂_x ^ i Y ^ w`, `i + |w| ≤ m`, of a coefficient along the letters of the
calculus are at most `η` on the outer interval. No other derivative is bounded. -/
@[expose] def SmallOuterSupBound {J : Type*} [Fintype J] (d : JoinedOuterCalculus J Smooth) (m : ℕ)
    (η : ℝ) (e : Smooth) : Prop :=
  ∀ (i : ℕ) (w : List J), i + w.length ≤ m → ∀ z : Outer, z.2 ∈ smallCellSet →
    |(d.D i (d.W w e) : Outer → ℝ) z| ≤ η

theorem SmallOuterSupBound.widen {J : Type*} [Fintype J] {d : JoinedOuterCalculus J Smooth}
    {d' : JoinedOuterCalculus Letters Smooth} {ι : J → Letters} (h : d.Widening d' ι) {m : ℕ} {η : ℝ}
    (hη : 0 ≤ η) {e : Smooth} (he : SmallOuterSupBound d m η e) : SmallOuterSupBound d' m η e := by
  intro i w hw z hz
  by_cases hr : ∀ j ∈ w, j ∈ Set.range ι
  · obtain ⟨v, rfl⟩ : ∃ v : List J, v.map ι = w := by
      clear hw
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons j w ih =>
        obtain ⟨k, hk⟩ := hr j List.mem_cons_self
        obtain ⟨v, hv⟩ := ih fun j hj => hr j (List.mem_cons_of_mem _ hj)
        exact ⟨k :: v, by rw [List.map_cons, hk, hv]⟩
    rw [h.W, h.D]
    exact he i v (by rwa [List.length_map] at hw) z hz
  · push Not at hr
    rw [h.W_eq_zero hr, show d'.D i 0 = 0 from map_zero _]
    exact abs_zero.trans_le hη

/-- Proposition 5.8, (5.43). The bounds of the averaged small operator for coefficients with
derivatives of order at most `m ≥ 1` bounded by `η` along the letters and the space variables. The
coefficients are of period one, and the outer ones vanish for `κ < 1 / 4`. There are at most two
torus directions `t`, otherwise arbitrary, with `Ω = ∑ s_i t_i`, `∑ |s_i| ≤ Ω₀`, and no derivative
of a coefficient in another torus direction is bounded. With the single direction `Ω` this is the
case of the letters `D₀` and the rotations. -/
theorem exists_smallPerturbationBound_sup (T : Type*) [Fintype T] {m : ℕ} (hm : 1 ≤ m) {Ω₀ : ℝ}
    (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.OuterForall (· ∈ smallPeriodic) →
      E.BallForall (· ∈ joinedLinearBallPeriodic) →
      E.OuterForall (fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) →
      E.OuterForall (SmallOuterSupBound d m η) → E.BallForall (SmallBallSupBound t m η) →
      ∀ {z : Ball × Smooth}, z ∈ q.fieldSpace → ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m z.1 ≤ ENNReal.ofReal (X ^ 2) →
        SmallPerturbationBound q E τ t d i m z
          (C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m z.2 + X)) := by
  obtain ⟨c, C, hC, h⟩ := exists_smallPerturbationBound T m hΩ₀
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.exists_smallBallOperator_of_sup T m
  refine ⟨c + 2, C * (1 + C₁), by positivity, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hp hp' hs hb hb' z hz X hX hen
  have ht : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le)
  have ht₀ : 0 ≤ q.ε⁻¹ ^ 2 := zero_le_one.trans ht
  have hle₁ : η ≤ (1 + C₁) * q.ε⁻¹ ^ 2 * η := le_mul_of_one_le_left hη
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC₁) ht)
  have hle₂ : C₁ * q.ε⁻¹ ^ 2 * η ≤ (1 + C₁) * q.ε⁻¹ ^ 2 * η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      ht₀) hη
  have houter {e : Smooth} (hper : e ∈ smallPeriodic)
      (hsupp : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (he : SmallOuterSupBound d m η e) (b : ℝ) : SmallOuterCoefficient d' q.S
        (q.continuous_outerWeight i) m ((1 + C₁) * q.ε⁻¹ ^ 2 * η) q.left b e :=
    (smallOuterCoefficient_of_sup (q.continuous_outerWeight i) hm hη (he.widen hd.widening hη) hper
      (hrange.mem_smallRadialIdeal hsupp)).mono hm hle₁
  have hball := (h₁ q hη hp' hb').mono (by positivity) hle₂
  have hmain := h hq hrange hd i (by positivity) hτ
    (E := E) ⟨fun k n => houter (hp.1 k n) (hs.1 k n) (hb.1 k n),
      fun k => houter (hp.2.1 k) (hs.2.1 k) (hb.2.1 k), houter hp.2.2 hs.2.2 hb.2.2⟩ hp
    hp' hball hz.1 hz.2.1 (JoinedParams.field_eq_transition hz) hX hen
  convert hmain using 1
  rw [pow_add]
  ring

end NLW

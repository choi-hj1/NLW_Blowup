module

public import NLW.Acoustic.VanishCloseRayGeomData
public import NLW.Acoustic.VanishCloseSlopeCharts
public import NLW.Acoustic.VanishClosePathEstSpeed
public import NLW.Acoustic.VanishClosePathEstMotion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The glued seed and its phase bounds

Proposition 6.1 and Theorem 2: the properties of the glued seed which the geometry of the rays in
Section 7 uses.

* `RayGeomSeed`: the radial background, the matching on the overlap, the jets of the correction in
  the ball up to `κ = 3 K / 4`, and the phase bounds on the outer interval.
* `RayGeomSeed.outer_budget`: the first-order bounds behind `b = 1 + O(α)`.
* `RayGeomSeed.ball_budget`: the first jet of the correction along the orbits of the time angles.
* `RayGeomSeed.speed_overlap`: the background speed on the overlap.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The data of the glued seed: `g` is the radial reference with speed `g'`, the correction in the
ball is `(α ε / 2) fb`, and `Gc` is the outer profile. The ball correction has jets at most `ε ^ n`
in the hyperbolic charts of Proposition 6.1, up to the null coordinate `3 K / 4`. The profile
satisfies the inequalities of Theorem 2, and the packet centers are separated by `d`.
-/
structure RayGeomSeed {ι : Type*} (n : ℕ) (α L K ε Λ d C c : ℝ) (rate : Angles)
    (center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))) (g : ℝ → ℝ)
    (fb : Angles × Space → ℝ) (Gc : Seed → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  even : Function.Even g
  /-- (3.7). -/
  ode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x
  slope_zero : deriv (deriv g) 0 = 2 * (1 - α) / 3
  range : ∀ x > 0, 0 < deriv g x ∧ deriv g x < 1 - α
  /-- The bound of Lemma 3.4 at the interface. -/
  potential : deriv (seedRadialPotential α L g) K ≤ 257 / K
  matching : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
    hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
        (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
      radialXi α L κ + α * Gc (θ, κ, (y : Space))
  /-- Proposition 6.1 in the ball, with one collar `3 K / 4 ≤ κ ≤ K` of the overlap. -/
  ball : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L (3 * K / 4) →
    let F := seedBallChart fb θ (similarityToHyperboloid y)
    |fb (θ, similarityToHyperboloid y)| ≤ ε ^ n ∧
      ContDiffAt ℝ 2 fb (θ, similarityToHyperboloid y) ∧ ‖fderiv ℝ F 0‖ ≤ ε ^ n ∧
        ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ ε ^ n
  /-- Theorem 2. -/
  phase : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc
  separated : ∀ ⦃i j⦄, i ≠ j →
    d ≤ nullSphereRadius (α * L) * packetRoundAngle (center i) (center j)

namespace RayGeomSeed

variable {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (h : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)

include h

theorem speed_zero : deriv g 0 = 0 := by
  have h₁ := deriv_comp_neg g 0
  have e : (fun x ↦ g (-x)) = g := funext h.even
  rw [e, neg_zero] at h₁
  linarith only [h₁]

theorem speed_continuous : Continuous (deriv g) := h.smooth.continuous_deriv (by simp)

/-- `α ≤ 1 - v_b²` for the background. -/
theorem speed_gap (hα : 0 < α) (hα₁ : α ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ deriv g ξ ∧ α ≤ 1 - deriv g ξ ^ 2 := by
  rcases hξ.eq_or_lt with rfl | hξ
  · rw [h.speed_zero]
    exact ⟨le_rfl, by linarith only [hα₁]⟩
  · obtain ⟨h₁, h₂⟩ := h.range ξ hξ
    refine ⟨h₁.le, ?_⟩
    have h₃ : deriv g ξ ^ 2 ≤ deriv g ξ :=
      pow_le_of_le_one h₁.le (by linarith only [h₂, hα]) two_ne_zero
    linarith only [h₂, h₃]

/-- The background speed from the interface on. -/
theorem speed_overlap (hα : 0 < α) (hα₁ : α ≤ 1 / 1028) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) :
    ∀ ξ, vanishCloseHyperbolic (interiorSimilarityRadius α L K) ≤ ξ →
      1 / 2 ≤ deriv g ξ ∧ |1 - deriv g ξ| ≤ 514 * α :=
  radial_speed_overlap hα hα₁ hL hK hscale h.speed_continuous h.speed_zero h.ode h.range
    (h.smooth.differentiable (by simp)) rfl h.potential

/-- The first-order bounds of the profile on the whole outer interval. -/
theorem outer_budget (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hK : 2 ≤ K)
    (hα : 0 ≤ α) (hαC : α * C ≤ 1 / 2) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K)
    (ang : UnitSphere) :
    let G := fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)
    (DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      1 / (C * K) ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ C ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ C ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) ∧
      |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ C := by
  intro G
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hpow (s : ℝ) (hs : 0 ≤ s) : C * ε / Λ ^ s ≤ C :=
    (div_le_self (by positivity) (Real.one_le_rpow hΛ hs)).trans (mul_le_of_le_one_right hC₀.le hε₁)
  obtain ⟨r₁, r₂, -⟩ := h.phase.radial hC hΛ θ hκ ang
  obtain ⟨s₁, s₂, -⟩ := h.phase.slow θ κ hκ ang
  have hs : |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ C := s₁.trans (hpow _ (by norm_num))
  refine ⟨⟨(h.phase.slice_regular θ hκ ang).differentiableAt (by norm_num), le_trans ?_ r₁, r₂,
    s₂.trans (hpow _ (by norm_num)), (mul_le_mul_of_nonneg_left hs hα).trans hαC⟩, hs⟩
  have hm : 0 < max 2 κ := two_pos.trans_le (le_max_left _ _)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (max_le hK hκ.2) hC₀.le)

/-- The first jet of the correction along the orbits of the time angles. -/
theorem ball_budget {B : ℝ} (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B) (θ : Angles) {y : Space}
    (hy : ‖y‖ ≤ interiorSimilarityRadius α L (3 * K / 4)) :
    let f := fun z : ST ↦ fb (z.1 • rate + θ, z.2)
    let x := similarityToHyperboloid y
    DifferentiableAt ℝ f (0, x) ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ f (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (0, x) (1, 0)| ≤ B := by
  intro f x
  obtain ⟨-, hd, hj, -⟩ := h.ball θ y hy
  have hd' : DifferentiableAt ℝ fb (θ, x) := hd.differentiableAt (by norm_num)
  have e : (fun u : Space ↦ f (0, u)) = fun u ↦ fb (θ, u) := by
    funext u
    change fb ((0 : ℝ) • rate + θ, u) = _
    rw [zero_smul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · have h₀ : DifferentiableAt ℝ fb (((0 : ℝ), x).1 • rate + θ, ((0 : ℝ), x).2) := by
      rw [zero_smul, zero_add]
      exact hd'
    exact DifferentiableAt.comp ((0 : ℝ), x) h₀
      (((differentiableAt_fst.smul_const rate).add_const θ).prodMk differentiableAt_snd)
  · rw [e]
    exact (norm_hyperboloidDualVector_le_seedBallChart hd').trans (hj.trans hB)
  · exact (abs_fderiv_orbit_le_seedBallChart hd').trans
      ((mul_le_mul_of_nonneg_right hj (norm_nonneg rate)).trans hBr)

end RayGeomSeed

end NLW

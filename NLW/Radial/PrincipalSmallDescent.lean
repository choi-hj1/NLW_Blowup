module

public import NLW.Radial.PrincipalSmallLocal
public import NLW.Radial.PrincipalSmallOuter
public import NLW.Radial.JoinedLinearBridgeTorus
public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.JoinedLinearDefsTame

import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith

/-! # Smooth periodic functions as fields on the extended outer interval

Lemma 5.6, (5.38), and the norms in Section 5.1. A smooth function of the outer variables, periodic
in the angles and zero for large `|x|`, defines a function on the line times the torus and the
sphere. Its derivatives along the flows of `∂ₓ`, `∂_Ω` and the scaled rotations are the functions
given by the fields of the joined norms. Hence it is a field with two weighted square integrable
derivatives. Smooth periodic coefficients which are bounded together with their first derivatives
along these fields are coefficients of a small operator.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The function on the extended outer interval of a smooth function of the outer variables. -/
@[expose] noncomputable def smallLineFun (g : Smooth) (z : SmallLine) : ℝ :=
  joinedLinearDescent g z.1 z.2.1 z.2.2

/-- The function is periodic in the angles and vanishes for large `|x|`. -/
@[expose] def SmallInside (g : Smooth) : Prop :=
  g ∈ smallPeriodic ∧ ∃ R : ℝ, ∀ z : Outer, R < |z.1| → (g : Outer → ℝ) z = 0

theorem smallLineFun_apply (g : Smooth) (z : SmallLine) :
    smallLineFun g z = (g : Outer → ℝ) (z.1, joinedLinearTorusRep z.2.1, z.2.2) := rfl

theorem continuous_smallLineFun {g : Smooth} (hg : g ∈ smallPeriodic) :
    Continuous (smallLineFun g) := continuous_joinedLinearDescent hg

/-- A bound at the points with `|y| = 1` is a bound on the extended outer interval. -/
theorem abs_smallLineFun_le {g : Smooth} {C : ℝ}
    (h : ∀ z : Outer, ‖z.2.2‖ = 1 → |(g : Outer → ℝ) z| ≤ C) (z : SmallLine) :
    |smallLineFun g z| ≤ C := h _ (mem_sphere_zero_iff_norm.1 z.2.2.2)

namespace SmallInside

variable {g : Smooth}

theorem mul_left {a : Smooth} (ha : a ∈ smallPeriodic) (hg : SmallInside g) :
    SmallInside (a * g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine ⟨mul_mem ha hg.1, R, fun z hz => ?_⟩
  change (a : Outer → ℝ) z * (g : Outer → ℝ) z = 0
  rw [hR z hz, mul_zero]

theorem mul_right {a : Smooth} (ha : a ∈ smallPeriodic) (hg : SmallInside g) :
    SmallInside (g * a) := by
  rw [mul_comm]
  exact hg.mul_left ha

theorem add {g' : Smooth} (hg : SmallInside g) (hg' : SmallInside g') : SmallInside (g + g') := by
  obtain ⟨R, hR⟩ := hg.2
  obtain ⟨R', hR'⟩ := hg'.2
  refine ⟨add_mem hg.1 hg'.1, max R R', fun z hz => ?_⟩
  change (g : Outer → ℝ) z + (g' : Outer → ℝ) z = 0
  rw [hR z ((le_max_left _ _).trans_lt hz), hR' z ((le_max_right _ _).trans_lt hz), add_zero]

theorem sum {ι : Type*} (s : Finset ι) {g : ι → Smooth} (hg : ∀ i ∈ s, SmallInside (g i)) :
    SmallInside (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact zero_mem _, 0, fun _ _ => by
      rw [Finset.sum_empty]; rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem hasCompactSupport (hg : SmallInside g) : HasCompactSupport (smallLineFun g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine HasCompactSupport.intro (K := Icc (-R) R ×ˢ univ) (isCompact_Icc.prod isCompact_univ)
    fun z hz => hR _ (lt_of_not_ge fun h => hz ⟨abs_le.1 h, mem_univ _⟩)

/-- The function is square integrable with every continuous weight. -/
theorem memLp (hg : SmallInside g) {S : ℝ} {r : SmallLine → ℝ} (hr : Continuous r) :
    MemLp (fun z => r z * smallLineFun g z) 2 (smallLineMeasure S) :=
  (hr.mul (continuous_smallLineFun hg.1)).memLp_of_hasCompactSupport hg.hasCompactSupport.mul_left

end SmallInside

namespace JoinedParams

variable (q : JoinedParams)

theorem small_outerField_periodic {g : Smooth} (hg : g ∈ smallPeriodic) (i : SmallDirection) :
    q.outerField i g ∈ smallPeriodic := by
  rcases i with _ | _ | k
  · exact radial_mem_smallPeriodic hg
  · rw [← outerField_phase]
    exact phase_mem_smallPeriodic hg _
  · exact letter_mem_smallPeriodic _ _ hg

theorem small_outerField_inside {g : Smooth} (hg : SmallInside g) (i : SmallDirection) :
    SmallInside (q.outerField i g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine ⟨q.small_outerField_periodic hg.1 i, R, fun z hz => ?_⟩
  have h : (g : Outer → ℝ) =ᶠ[𝓝 z] ((0 : Smooth) : Outer → ℝ) := by
    have h₁ : Continuous fun z : Outer => |z.1| := continuous_fst.abs
    filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact hR y hy
  have h₁ := (joinedLinearDerivation_congr (q.outerField i) h).self_of_nhds
  rw [map_zero] at h₁
  exact h₁

/-- The derivative along a flow of the outer interval is the field of the joined norms. -/
theorem hasDerivAt_smallLineFun {g : Smooth} (hg : g ∈ smallPeriodic) (i : SmallDirection)
    (z : SmallLine) (t : ℝ) :
    HasDerivAt (fun t => smallLineFun g ((smallOuterFlow q.S q.Ω i).map t z))
      (smallLineFun (q.outerField i g) ((smallOuterFlow q.S q.Ω i).map t z)) t := by
  rcases i with _ | _ | k
  · exact (hasDerivAt_joinedLinearDescent_radial g (z.1 + t) z.2.1 z.2.2).comp_const_add z.1 t
  · rw [← outerField_phase]
    exact hasDerivAt_joinedLinearDescent_phase hg q.Ω z.1 t z.2.1 z.2.2
  · have h := hasDerivAt_smallRotation q.S (contDiff_joinedLinearDescent g z.1 z.2.1) k z.2.2 t
    rw [scaledAngularWord_joinedLinearDescent, joinedLinearAngular_succ] at h
    exact h

theorem small_deriv {g : Smooth} (hg : g ∈ smallPeriodic) (i : SmallDirection) :
    (smallOuterFlow q.S q.Ω i).Deriv (smallLineFun g) (smallLineFun (q.outerField i g)) := by
  intro z
  have hc : Continuous fun t => (smallOuterFlow q.S q.Ω i).map t z :=
    (smallOuterFlow q.S q.Ω i).continuous_map.comp (continuous_id.prodMk continuous_const)
  exact ⟨(continuous_smallLineFun hg).comp hc, ⟨∅, countable_empty, fun t _ =>
    q.hasDerivAt_smallLineFun hg i z t⟩, fun a b => ((continuous_smallLineFun
      (q.small_outerField_periodic hg i)).comp hc).intervalIntegrable a b⟩

variable {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y) {Λ : ℝ}
  (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S ρ y‖ ≤ Λ)

/-- A smooth periodic function which vanishes for large `|x|` is a field with two weighted
square integrable derivatives. -/
theorem smallField_smooth {g : Smooth} (hg : SmallInside g) :
    SmallField (smallOuterGeometry q.S q.Ω hρ hpos hΛ) (smallLineFun g)
      (fun i => smallLineFun (q.outerField i g))
      fun i j => smallLineFun (q.outerField i (q.outerField j g)) := by
  have hr : Continuous fun z : SmallLine => Real.sqrt (ρ z.2.2) := Real.continuous_sqrt.comp
    (hρ.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  have h₁ := q.small_outerField_inside hg
  have h₂ := fun i j => q.small_outerField_inside (h₁ j) i
  exact ⟨(continuous_smallLineFun hg.1).measurable,
    fun i => (continuous_smallLineFun (h₁ i).1).measurable,
    fun i j => (continuous_smallLineFun (h₂ i j).1).measurable, q.small_deriv hg.1,
    fun i j => q.small_deriv (h₁ j).1 i, hg.memLp hr, fun i => (h₁ i).memLp hr,
    fun i j => (h₂ i j).memLp hr⟩

theorem small_lipschitz {e : Smooth} (he : e ∈ smallPeriodic) {δ : ℝ} (i : SmallDirection)
    (h : ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.outerField i e : Outer → ℝ) z| ≤ δ) (t : ℝ)
    (z : SmallLine) :
    |smallLineFun e ((smallOuterFlow q.S q.Ω i).map t z) - smallLineFun e z| ≤ δ * |t| := by
  have h₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun s _ => (q.hasDerivAt_smallLineFun he i z s).hasDerivWithinAt)
    (fun s _ => abs_smallLineFun_le h _) convex_univ (mem_univ 0) (mem_univ t)
  rwa [(smallOuterFlow q.S q.Ω i).map_zero, sub_zero] at h₁

/-- Smooth periodic coefficients, with the bound `δ` for the coefficients and for the first
derivatives of the principal ones at the points with `|y| = 1`, are the coefficients of a small
operator on the extended outer interval. -/
theorem smallCoefficientField_smooth {e : SmallDirection → SmallDirection → Smooth}
    {b : SmallDirection → Smooth} {c : Smooth} {δ : ℝ} (hsymm : ∀ i j, e i j = e j i)
    (he : ∀ i j, e i j ∈ smallPeriodic) (hb : ∀ i, b i ∈ smallPeriodic) (hc : c ∈ smallPeriodic)
    (he₀ : ∀ i j, ∀ z : Outer, ‖z.2.2‖ = 1 → |(e i j : Outer → ℝ) z| ≤ δ)
    (he₁ : ∀ k i j, ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.outerField k (e i j) : Outer → ℝ) z| ≤ δ)
    (hb₀ : ∀ i, ∀ z : Outer, ‖z.2.2‖ = 1 → |(b i : Outer → ℝ) z| ≤ δ)
    (hc₀ : ∀ z : Outer, ‖z.2.2‖ = 1 → |(c : Outer → ℝ) z| ≤ δ) :
    SmallCoefficientField (smallOuterGeometry q.S q.Ω hρ hpos hΛ)
      (fun i j => smallLineFun (e i j)) (fun i => smallLineFun (b i)) (smallLineFun c) δ where
  array_symm i j x := by rw [hsymm]
  bounded i j := ⟨(continuous_smallLineFun (he i j)).measurable, abs_smallLineFun_le (he₀ i j)⟩
  lip k i j t x := q.small_lipschitz (he i j) k (he₁ k i j) t x
  bounded_first i := ⟨(continuous_smallLineFun (hb i)).measurable, abs_smallLineFun_le (hb₀ i)⟩
  bounded_zeroth := ⟨(continuous_smallLineFun hc).measurable, abs_smallLineFun_le hc₀⟩

end JoinedParams

end NLW

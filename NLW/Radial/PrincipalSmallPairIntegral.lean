module

public import NLW.Radial.PrincipalSmallPairLine

import NLW.Radial.JoinedLinearBridgeMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of the two pairings with an outer source

(5.16), (5.17) and (5.29). For an outer source `h` which vanishes for `x ≤ x_-` and for `κ ≥ 1.4 K`,
the pairing of `h` with the outer multiplier on the outer interval, minus the pairing of its
representation on the ball with the ball multiplier, is the integral over the line, the torus and
the sphere of `ρ_c h` times the local multiplier. On the ball side the clock is the variable of
integration in the pairing, and the change of variables to `x` has the Jacobian `ε / (2 P_b)`. -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

/-- The product of the weight `ρ_c`, the local multiplier applied to a field on the outer
line and a source. -/
@[expose] noncomputable def smallPairDensity (q : JoinedParams) (rc : ℝ) (ξ : ℝ → ℝ)
    (i : Option UnitSphere) (F h : Smooth) (z : SmallLine) : ℝ :=
  q.smallWeight i z.2.2 * q.smallPairTest rc ξ i (smallLineFun F)
    (fun k => smallLineFun (q.outerField k F)) z * smallLineFun h z

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

section Integrable

private theorem integrable_term (i : Option UnitSphere) {m : SmallLine → ℝ} {P : ℝ}
    (hm : SmallBounded m P) {u h : Smooth} (hu : u ∈ smallPeriodic) (hh : SmallInside h) :
    Integrable (fun z => m z * (q.smallWeight i z.2.2 * smallLineFun (u * h) z))
      (smallLineMeasure q.S) := by
  have hin := hh.mul_left hu
  have hr : Continuous fun z : SmallLine => q.smallWeight i z.2.2 :=
    (q.contDiff_smallWeight i).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have h₁ : Integrable (fun z : SmallLine => q.smallWeight i z.2.2 * smallLineFun (u * h) z)
      (smallLineMeasure q.S) :=
    (hr.mul (continuous_smallLineFun hin.1)).integrable_of_hasCompactSupport
      hin.hasCompactSupport.mul_left
  exact h₁.bdd_mul hm.measurable.aestronglyMeasurable (Eventually.of_forall hm.bound)

include H

/-- The product of the local multiplier of a periodic field and a source which vanishes for large
`|x|` is integrable. -/
theorem integrable_smallPairDensity (ha₀ : 0 < a₀) (hξ : 3 ≤ ξ rc) {D : ℝ}
    (hD : ∀ s, |deriv (ballRadialCutoff q.ε) s| ≤ D)
    (hΛ : ∀ ystar y : UnitSphere,
      ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ 1)
    (i : Option UnitSphere) {F h : Smooth} (hF : F ∈ smallPeriodic) (hh : SmallInside h) :
    Integrable (q.smallPairDensity rc ξ i F h) (smallLineMeasure q.S) := by
  have hl := q.left_lt_right.le
  have hr : q.right ≤ smallCollarEnd q.ε := by
    refine div_le_div_of_nonneg_right ?_ q.eps_pos.le
    change q.K - 1 ≤ 2 * q.K - 1
    linarith [q.K_pos]
  have h₁ := integrable_term (q := q) i ((smallPair_seam_radial H ha₀ hξ hD i).smallBounded hl hr)
    (q.small_outerField_periodic hF none) hh
  have h₂ := integrable_term (q := q) i ((smallPair_seam_phase H ha₀ hξ hD hΛ i).smallBounded hl hr)
    (q.small_outerField_periodic hF (some none)) hh
  have h₃ := integrable_term (q := q) i ((smallPair_seam_value H ha₀ hξ hD hΛ i).smallBounded hl hr)
    hF hh
  refine ((h₁.add h₂).add h₃).congr (Eventually.of_forall fun z => ?_)
  have hmul (u : Smooth) : smallLineFun (u * h) z = smallLineFun u z * smallLineFun h z := rfl
  simp only [Pi.add_apply, hmul, smallPairDensity, smallPairTest]
  ring

end Integrable

section Before

/-- The part of the integral up to the interface is the pairing on the outer interval. -/
theorem small_integral_pairDensity_outer (rc : ℝ) (ξ : ℝ → ℝ) (i : Option UnitSphere) {F h : Smooth}
    (hF : F ∈ smallPeriodic) (hh : h ∈ smallPeriodic)
    (hh₀ : ∀ w : Outer, w.1 ≤ q.left → (h : Outer → ℝ) w = 0)
    (hi : Integrable (q.smallPairDensity rc ξ i F h) (smallLineMeasure q.S)) :
    ∫ z in Iic q.right ×ˢ univ, q.smallPairDensity rc ξ i F h z ∂smallLineMeasure q.S =
      ∫ w, (q.outerMultiplier F : Outer → ℝ) w * (h : Outer → ℝ) w ∂q.outerMeasure i := by
  let μ := joinedAngularArea q.S • outerTransverseMeasure
  have hl := q.left_lt_right.le
  have hr : q.right ≤ smallCollarEnd q.ε := by
    refine div_le_div_of_nonneg_right ?_ q.eps_pos.le
    change q.K - 1 ≤ 2 * q.K - 1
    linarith [q.K_pos]
  have h₁ : ∫ z in Iic q.right ×ˢ univ, q.smallPairDensity rc ξ i F h z ∂smallLineMeasure q.S =
      ∫ z in Ioc q.left q.right ×ˢ univ, q.smallPairDensity rc ξ i F h z ∂smallLineMeasure q.S := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Iic.prod .univ)
      (prod_mono Ioc_subset_Iic_self Subset.rfl) fun z hz => ?_
    have hz₁ : z.1 ≤ q.left := not_lt.1 fun h' => hz.2 ⟨⟨h', hz.1.1⟩, mem_univ _⟩
    have hz₂ : smallLineFun h z = 0 := hh₀ _ hz₁
    rw [smallPairDensity, hz₂, mul_zero]
  have h₂ : (smallLineMeasure q.S).restrict (Ioc q.left q.right ×ˢ univ) =
      (volume.restrict (Ioc q.left q.right)).prod μ := by
    rw [smallLineMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  have h₃ := hi.integrableOn (s := Ioc q.left q.right ×ˢ univ)
  rw [IntegrableOn, h₂] at h₃
  have hφ : q.outerMultiplier F * h ∈ smallPeriodic :=
    mul_mem (outerMultiplier_mem_smallPeriodic hF) hh
  rw [h₁, h₂, integral_prod_symm _ h₃]
  refine Eq.trans ?_ (q.integral_outerMeasure i hφ)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine Eq.trans ?_ (intervalIntegral.integral_of_le hl).symm
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : (x, y).1 ∈ Icc q.left q.right := ⟨hx.1.le, hx.2⟩
  change q.smallWeight i y.2 * (_ * _ + _ * _ + _ * _) * _ = _
  rw [smallSeam_of_le hx' hr, smallSeam_of_le hx' hr, smallSeam_of_le hx' hr,
    outerWeight_eq_smallWeight, mul_assoc, one_mul]
  rfl

end Before

section Beyond

include H

omit H in
private theorem measurableSet_beyond : MeasurableSet q.smallBeyond := measurableSet_Ico

private theorem measurableSet_image : MeasurableSet (q.smallClock '' q.smallBeyond) :=
  measurableSet_beyond.image_of_continuousOn_injOn
    (fun _ hx => (hasDerivAt_smallClock H hx).2.continuousAt.continuousWithinAt)
    (smallClock_injOn H)

/-- The part of the integral beyond the interface is minus the pairing on the ball. -/
theorem small_integral_pairDensity_ball {z : Ball × Smooth} (hz : z ∈ q.fieldSpace)
    (i : Option UnitSphere) {h : Smooth}
    (hh₁ : ∀ w : Outer, 7 / 5 * q.K ≤ 1 + q.ε * w.1 → (h : Outer → ℝ) w = 0)
    (hi : Integrable (q.smallPairDensity rc ξ i z.2 h) (smallLineMeasure q.S))
    (hb : Integrable (ballLoadDensity H i z.1 (q.sourceToBall h : Cell → ℝ))
      (q.ballClockMeasure rc)) :
    ∫ z' in Ioi q.right ×ˢ univ, q.smallPairDensity rc ξ i z.2 h z' ∂smallLineMeasure q.S =
      -ballLoad H i z.1 (q.sourceToBall h : Cell → ℝ) := by
  let μ := joinedAngularArea q.S • outerTransverseMeasure
  let D := ballLoadDensity H i z.1 (q.sourceToBall h : Cell → ℝ)
  let G := q.smallPairDensity rc ξ i z.2 h
  have hms := measurableSet_beyond (q := q)
  have hmi := measurableSet_image H
  have hK := q.K_pos
  have hsub : q.smallClock '' q.smallBeyond ⊆ Ioc 0 rc := by
    rintro _ ⟨x, hx, rfl⟩
    exact smallClock_mem H hx
  -- the pairing on the ball lives on the image of the clock
  have hprod (s : Set ℝ) : ((volume : Measure ℝ).prod μ).restrict (s ×ˢ univ) =
      (volume.restrict s).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hball : ballLoad H i z.1 (q.sourceToBall h : Cell → ℝ) =
      ∫ y, D y ∂(volume.restrict (q.smallClock '' q.smallBeyond)).prod μ := by
    change ∫ y, D y ∂(volume.restrict (Ioc 0 rc)).prod μ = _
    rw [← hprod, ← hprod]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.prod .univ)
      (prod_mono hsub Subset.rfl) fun y hy => ?_
    have hκ : 7 / 5 * q.K ≤ radialKappa q.α q.L (ξ y.1) := by
      refine not_lt.1 fun h' => ?_
      obtain ⟨x, hx, hxy⟩ := small_exists_clock H hy.1.1 h'
      exact hy.2 ⟨⟨x, hx, hxy⟩, mem_univ _⟩
    change _ * (q.sourceToBall h : Cell → ℝ) (q.ballClockPoint rc ξ y) = 0
    rw [small_sourceToBall_eq_zero H hh₁ hy.1.1.1 hκ, mul_zero]
  have hbi : Integrable D ((volume.restrict (q.smallClock '' q.smallBeyond)).prod μ) := by
    have h₁ : Integrable D ((volume.restrict (Ioc 0 rc)).prod μ) := hb
    rw [← hprod] at h₁ ⊢
    exact h₁.mono_measure (Measure.restrict_mono (prod_mono hsub Subset.rfl) le_rfl)
  -- the integral beyond the interface lives on the part before the end of the clock
  have hline : ∫ z' in Ioi q.right ×ˢ univ, G z' ∂smallLineMeasure q.S =
      ∫ z' in q.smallBeyond ×ˢ univ, G z' ∂smallLineMeasure q.S := by
    have h₁ : ∫ z' in Ioi q.right ×ˢ univ, G z' ∂smallLineMeasure q.S =
        ∫ z' in Ici q.right ×ˢ univ, G z' ∂smallLineMeasure q.S := by
      rw [smallLineMeasure, hprod, hprod, restrict_Ioi_eq_restrict_Ici]
    rw [h₁]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ici.prod .univ)
      (prod_mono Ico_subset_Ici_self Subset.rfl) fun y hy => ?_
    have hy₁ : (17 / 10 * q.K - 1) / q.ε ≤ y.1 :=
      not_lt.1 fun h' => hy.2 ⟨⟨hy.1.1, h'⟩, mem_univ _⟩
    have hy₂ := (div_le_iff₀ q.eps_pos).1 hy₁
    have hy₃ : smallLineFun h y = 0 := hh₁ _ (by
      change 7 / 5 * q.K ≤ 1 + q.ε * y.1
      linarith)
    change _ * smallLineFun h y = 0
    rw [hy₃, mul_zero]
  have hGi := hi.integrableOn (s := q.smallBeyond ×ˢ univ)
  rw [IntegrableOn, smallLineMeasure, hprod] at hGi
  rw [hball, integral_prod_symm _ hbi]
  change ∫ z' in Ioi q.right ×ˢ univ, G z' ∂smallLineMeasure q.S = _
  rw [hline, smallLineMeasure, hprod, integral_prod_symm _ hGi, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ∫ x in q.smallBeyond, G (x, y) = -∫ r in q.smallClock '' q.smallBeyond, D (r, y)
  rw [integral_image_eq_integral_abs_deriv_smul hms
    (fun x hx => (hasDerivAt_smallClock H hx).2.hasDerivWithinAt) (smallClock_injOn H),
    ← integral_neg]
  have hae : ∀ᵐ x ∂volume.restrict q.smallBeyond, x ≠ q.right :=
    ae_restrict_of_ae (Measure.ae_ne volume q.right)
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem hms] with x hx₀ hx
  have hP := (hasDerivAt_smallClock H hx).1
  have hε := q.eps_pos
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  exact (neg_eq_iff_eq_neg.2 (small_ballLoadDensity_clock H hz hh₁ i hx hx₀ y)).symm

/-- (5.29): for an outer source `h` which vanishes for `x ≤ x_-` and for `κ ≥ 1.4 K`, the pairing
with the outer multiplier on the outer interval minus the pairing of the representation of `h` on
the ball with the ball multiplier is one integral over the extended outer interval. There is no
boundary term at the interface. The integrability of the two densities is assumed. -/
theorem small_pairing_eq {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (i : Option UnitSphere)
    {h : Smooth} (hh : h ∈ smallPeriodic)
    (hh₀ : ∀ w : Outer, w.1 ≤ q.left → (h : Outer → ℝ) w = 0)
    (hh₁ : ∀ w : Outer, 7 / 5 * q.K ≤ 1 + q.ε * w.1 → (h : Outer → ℝ) w = 0)
    (hi : Integrable (q.smallPairDensity rc ξ i z.2 h) (smallLineMeasure q.S))
    (hb : Integrable (ballLoadDensity H i z.1 (q.sourceToBall h : Cell → ℝ))
      (q.ballClockMeasure rc)) :
    (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (h : Outer → ℝ) w ∂q.outerMeasure i) -
        ballLoad H i z.1 (q.sourceToBall h : Cell → ℝ) =
      ∫ z', q.smallPairDensity rc ξ i z.2 h z' ∂smallLineMeasure q.S := by
  have hm : MeasurableSet (Iic q.right ×ˢ (univ : Set Z)) := measurableSet_Iic.prod .univ
  have hc : (Iic q.right ×ˢ (univ : Set Z))ᶜ = Ioi q.right ×ˢ univ := by
    ext y
    simp
  rw [← integral_add_compl hm hi, hc, small_integral_pairDensity_outer rc ξ i hz.2.1 hh hh₀ hi,
    small_integral_pairDensity_ball H hz i hh₁ hi hb]
  rfl

end Beyond

end JoinedParams

end NLW

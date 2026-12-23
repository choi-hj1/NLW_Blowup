module

public import NLW.Radial.PrincipalSmallEnergyBall
public import NLW.Radial.JoinedLinearBridgeBasic

import NLW.Scalar.SmoothRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first-order norm of the glued field in the interior forms

Proposition 5.7, step 4 of the proof (the square of the first-order norm is absorbed with a
polynomial loss). For a joined field `(f, F)` the first-order norm of `χ F` over the extended outer
line, with the weight `ρ_c` of a center, is bounded by the outer energy of `F` and the energy of `f`
on the ball. Here `χ` is the radial cutoff which is one for `1/8 ≤ κ ≤ 1.4 K` and zero for `κ ≤
1/16` and `κ ≥ 1.45 K`. The exponent of the loss is numerical.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

private theorem integrable_component {q : JoinedParams} (i : Option UnitSphere) {F : Smooth}
    (hF : F ∈ smallPeriodic) (a : Option SmallDirection) :
    Integrable (fun w => q.smallWeight i w.2.2 *
      smallLineFun (q.smallComponent a (q.smallPlateau * F)) w ^ 2) (smallLineMeasure q.S) := by
  let g := q.smallComponent a (q.smallPlateau * F)
  have hg : SmallInside g := by
    rcases a with - | k
    · exact q.smallPlateau_inside hF
    · exact q.small_outerField_inside (q.smallPlateau_inside hF) k
  have hφ := hg.mul_left hg.1
  have hr : Continuous fun z : SmallLine => q.smallWeight i z.2.2 :=
    (q.contDiff_smallWeight i).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hi : Integrable (fun z => q.smallWeight i z.2.2 * smallLineFun (g * g) z)
      (smallLineMeasure q.S) :=
    (hr.mul (continuous_smallLineFun hφ.1)).integrable_of_hasCompactSupport
      hφ.hasCompactSupport.mul_left
  refine hi.congr (Eventually.of_forall fun z => ?_)
  exact congrArg (q.smallWeight i z.2.2 * ·) (pow_two (smallLineFun g z)).symm

/-- The volume of the line beyond the interface. -/
private theorem exists_volume_le : ∃ c : ℕ, ∀ (q : JoinedParams) (x : ℝ),
    JoinedLinearOrderGood 1 q x → 2 * q.kappa x / q.ε * (q.S / q.radius x) ^ 2 ≤ 2 * q.ε⁻¹ ^ c := by
  obtain ⟨c, hc⟩ := joinedLinearOrderPoly_ratio 0 1
  refine ⟨2 + 2 * c, fun q x hx => ?_⟩
  have h₁ := (hc q x hx).le 0 le_rfl
  rw [iteratedDeriv_zero] at h₁
  have h₂ : (q.S / q.radius x) ^ 2 ≤ (q.ε⁻¹ ^ c) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₃ : q.kappa x ≤ q.ε⁻¹ := hx.kappa_bounds.2.trans hx.two_K_le
  have hε := inv_pos.2 q.eps_pos
  calc
    _ = 2 * (q.kappa x * q.ε⁻¹ * (q.S / q.radius x) ^ 2) := by ring
    _ ≤ 2 * (q.ε⁻¹ * q.ε⁻¹ * (q.ε⁻¹ ^ c) ^ 2) := by
      have := q.kappa_pos x
      gcongr
    _ = _ := by ring

/-- Proposition 5.7, step 4 of the proof. There are an exponent `c` and a constant `C` such that for
every actual radial clock, every weight of the joined norms and every joined field `(f, F)` the
weighted square integrals over the extended line of the components of `χ F` are at most `C ε ^ (-c)`
times the outer energy of `F` plus the weighted integral of `f² + (∂_τ f)² + Σ (E_i f)²` over the
ball. The conditions `JoinedLinearOrderGood 1` are assumed for `0.8 K < κ < 1.7 K`. -/
theorem exists_small_component_energy_le : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ},
      IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc →
      (∀ x ∈ q.clampInterval, JoinedLinearOrderGood 1 q x) →
      ∀ (i : Option UnitSphere) {z : Ball × Smooth}, z ∈ q.fieldSpace → ∀ a : Option SmallDirection,
        ∫ w, q.smallWeight i w.2.2 * smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2
          ∂smallLineMeasure q.S ≤ C * q.ε⁻¹ ^ c *
            ((∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
              ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) := by
  obtain ⟨M, hM₀, hM⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := exists_smallComponent_transition_le
  obtain ⟨c₂, h₂⟩ := exists_volume_le
  refine ⟨6 + 2 * c₁ + c₂, (2 + 2 * (36 * M) ^ 2) * 128 + 5 * ((1 + 36 * M) * C₁) ^ 2 * 2,
    by positivity, fun {q a₀ Cρ rc ξ ϱ} H hgood i z hz a => ?_⟩
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hmem {x : ℝ} (hx : x ∈ q.smallBeyond) : x ∈ q.clampInterval ∧ q.K ≤ q.kappa x := by
    obtain ⟨h₃, h₄⟩ := mem_smallBeyond.1 hx
    have hK := q.K_pos
    refine ⟨q.mem_clampInterval.2 ⟨by linarith, h₄⟩, ?_⟩
    rw [q.kappa_eq (by linarith) h₄.le]
    exact h₃
  have hm : MeasurableSet (Iic q.right ×ˢ (univ : Set (OuterTorus × UnitSphere))) :=
    measurableSet_Iic.prod .univ
  have hc : (Iic q.right ×ˢ (univ : Set (OuterTorus × UnitSphere)))ᶜ = Ioi q.right ×ˢ univ := by
    ext y
    simp
  set X := ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i with hXdef
  set Y := ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i with hYdef
  have hX : 0 ≤ X := q.integral_outerDensity_nonneg i z.2
  have hY : 0 ≤ Y := integral_nonneg (ballEnergyDensity_nonneg z.1)
  have h₃ := small_integral_component_outer_le hM i hz.2.1 hz.2.2.1 a
  have h₄ := small_integral_component_beyond_le H hM
    (show 0 ≤ 2 * q.ε⁻¹ ^ c₂ by positivity)
    (fun x hx w hw b f => h₁ q x (hgood x (hmem hx).1) (hmem hx).2 w hw b f)
    (fun x hx => h₂ q x (hgood x (hmem hx).1)) i hz a
  rw [← integral_add_compl hm (integrable_component i hz.2.1 a), hc]
  refine (add_le_add h₃ h₄).trans ?_
  have hp₁ : q.ε⁻¹ ^ 6 ≤ q.ε⁻¹ ^ (6 + 2 * c₁ + c₂) := pow_le_pow_right₀ ht (by omega)
  have hp₂ : (q.ε⁻¹ ^ c₁) ^ 2 * q.ε⁻¹ ^ c₂ ≤ q.ε⁻¹ ^ (6 + 2 * c₁ + c₂) := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ ht (by omega)
  set P := q.ε⁻¹ ^ (6 + 2 * c₁ + c₂)
  have hP : 0 ≤ P := pow_nonneg ht₀ _
  have h₅ : (2 + 2 * (36 * M) ^ 2) * (128 * q.ε⁻¹ ^ 6 * X) ≤
      (2 + 2 * (36 * M) ^ 2) * 128 * P * (X + Y) := by
    calc
      _ = (2 + 2 * (36 * M) ^ 2) * 128 * (q.ε⁻¹ ^ 6 * X) := by ring
      _ ≤ (2 + 2 * (36 * M) ^ 2) * 128 * (P * (X + Y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hp₁ (le_add_of_nonneg_right hY) hX hP
      _ = _ := by ring
  have h₆ : 5 * ((1 + 36 * M) * (C₁ * q.ε⁻¹ ^ c₁)) ^ 2 * (2 * q.ε⁻¹ ^ c₂) * Y ≤
      5 * ((1 + 36 * M) * C₁) ^ 2 * 2 * P * (X + Y) := by
    calc
      _ = 5 * ((1 + 36 * M) * C₁) ^ 2 * 2 * ((q.ε⁻¹ ^ c₁) ^ 2 * q.ε⁻¹ ^ c₂ * Y) := by ring
      _ ≤ 5 * ((1 + 36 * M) * C₁) ^ 2 * 2 * (P * (X + Y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hp₂ (le_add_of_nonneg_left hX) hY hP
      _ = _ := by ring
  linarith

end JoinedParams

end NLW

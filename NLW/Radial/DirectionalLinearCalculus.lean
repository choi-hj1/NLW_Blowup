module

public import NLW.Radial.DirectionalLinearAverage
public import NLW.Radial.DirectionalLinearLarge
public import NLW.Radial.DirectionalLinearNarrow
public import NLW.Radial.JoinedLinearOrderCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer calculus with the directional averages

Proposition 5.3(ii). The calculus of the outer equation with the directional average on the
functions of period one in the torus variables, first with the two torus derivatives and the
rotations as letters, then with `∂_Ω = Ω · ∂_Θ` and the rotations. It satisfies the coefficient
bounds `Bounds` and `RegionBounds` of the estimate of order `m`. The input is the bound
`JoinedLargeCoefficient` of the large coefficient. The threshold for `ε` does not depend on the
width `τ`, `|τ| ≤ 1`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

/-- The directional average on the functions of period one. -/
@[expose] noncomputable def directionalPeriodicAverage (q : JoinedParams) (τ : ℝ) :
    smallPeriodic →ₗ[ℝ] smallPeriodic :=
  subalgebraRestrict (directionalOuterAverage q.S q.Ω τ) fun _ h =>
    directionalOuterAverage_periodic q.S q.Ω τ h

/-- The calculus of the outer equation with the directional average on the functions of period one,
with the letters of Section 5.5 on the torus. -/
@[expose] noncomputable def directionalPeriodicCalculus (q : JoinedParams) (hq : JoinedLinearOrderRange q)
    {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic) (τ : ℝ) : JoinedOuterCalculus Letters smallPeriodic :=
  (q.orderCalculus hq hP₁ 0).withAverage (q.directionalPeriodicAverage τ)
    (fun a => Subtype.ext (directionalOuterAverage_radial q.S_pos q.Ω τ (a : Smooth)))
    fun j a => Subtype.ext (directionalOuterAverage_letter q.S_pos q.Ω τ j (a : Smooth))

variable {q : JoinedParams} (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ)

theorem coe_directionalPeriodicCalculus_word (n : ℕ) (b : List Letters) (u : smallPeriodic) :
    (((q.directionalPeriodicCalculus hq hP₁ τ).D n
      ((q.directionalPeriodicCalculus hq hP₁ τ).W b u) : smallPeriodic) : Smooth) =
        derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b (u : Smooth)) := by
  rw [directionalPeriodicCalculus, JoinedOuterCalculus.withAverage_D, JoinedOuterCalculus.withAverage_W]
  exact ((q.calculus P₁ 0).coe_restrict_D (q.calculus_stable hq hP₁ 0) n _).trans
    (congrArg _ ((q.calculus P₁ 0).coe_restrict_W (q.calculus_stable hq hP₁ 0) b u))

theorem coe_directionalPeriodicCalculus_large (n : ℕ) (b : List Letters) :
    (((q.orderCalculus hq hP₁ 0).D n ((q.orderCalculus hq hP₁ 0).W b (q.orderCalculus hq hP₁ 0).P₁) :
      smallPeriodic) : Smooth) = q.largeDerivative P₁ n b :=
  ((q.calculus P₁ 0).coe_restrict_D (q.calculus_stable hq hP₁ 0) n _).trans
    (congrArg _ ((q.calculus P₁ 0).coe_restrict_W (q.calculus_stable hq hP₁ 0) b ⟨P₁, hP₁⟩))

theorem coe_orderCalculus_theta_pow (l : ℕ) :
    (((q.orderCalculus hq hP₁ 0).θ ^ l : smallPeriodic) : Smooth) = q.thetaSmooth ^ l :=
  SubmonoidClass.coe_pow _ _

/-- The unperturbed operator of the periodic calculus. -/
theorem coe_directionalPeriodicCalculus_L (F : smallPeriodic) :
    (((q.directionalPeriodicCalculus hq hP₁ τ).L F : smallPeriodic) : Smooth) =
      (q.directionalCalculus P₁ τ).L (F : Smooth) := by
  rw [directionalPeriodicCalculus, JoinedOuterCalculus.withAverage_L, q.directionalCalculus_L P₁ τ P₁ 0]
  exact (q.calculus P₁ 0).coe_restrict_L (q.calculus_stable hq hP₁ 0) F

/-- The large term of the periodic calculus. -/
theorem coe_directionalPeriodicCalculus_T (j : ℕ) (F : smallPeriodic) :
    (((q.directionalPeriodicCalculus hq hP₁ τ).T j F : smallPeriodic) : Smooth) =
      (q.directionalCalculus P₁ τ).T j (F : Smooth) := by
  rw [directionalPeriodicCalculus, JoinedOuterCalculus.withAverage_T, directionalCalculus_T,
    AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul]
  rfl

theorem isTorusTime_directionalPeriodicCalculus :
    (q.directionalPeriodicCalculus hq hP₁ τ).IsTorusTime where
  time_rotation _ := rfl
  rot_torus _ := rfl

/-- The coefficient bounds of the estimate of order `m` with the directional average, from those with
the average of width zero. -/
private theorem bounds_directional {m : ℕ} {C₁ σ σθ β ν M₀ M ε₁ : ℝ} {i : Option UnitSphere}
    {τ : ℝ} (hτ : |τ| ≤ 1) (hC₁ : 0 ≤ C₁)
    (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁)
    (hε₁ : (smallKernelConstant * 3) ^ 2 * (C₁ * q.ε) ≤ 1)
    (h : (q.orderCalculus hq hP₁ 0).Bounds (q.orderNormOuter i) m σ σθ β ν M₀ M ε₁) :
    (q.directionalPeriodicCalculus hq hP₁ τ).Bounds (q.orderNormOuter i) m σ σθ β ν M₀ M
      ((smallKernelConstant * 3) ^ 2 * (C₁ * q.ε)) := by
  have hT := hq.directionalAverage i τ
  have hc (b : List Letters) (n : ℕ) := coe_directionalPeriodicCalculus_large hq hP₁ n b
  refine h.withAverage _ _ (mul_nonneg (sq_nonneg _) (mul_nonneg hC₁ q.eps_pos.le)) hε₁
    (fun b n hn v l => ?_) (fun b n v => Subtype.ext ?_) (fun b n v => Subtype.ext ?_)
    fun b n v => Subtype.ext ?_
  · have h₁ := largeDerivative_average_le hq hL hT hτ hP₁ hC₁ n b hn v.2 l
    change q.orderOuter i (directionalOuterAverage q.S q.Ω τ ((_ : Smooth) *
      directionalOuterAverage q.S q.Ω τ (v : Smooth))) ≤ _ * q.orderOuter i
        ((((q.orderCalculus hq hP₁ 0).θ ^ l : smallPeriodic) : Smooth) * (v : Smooth))
    rw [hc, coe_orderCalculus_theta_pow]
    exact h₁
  · change q.thetaSmooth * directionalOuterAverage q.S q.Ω τ ((_ : Smooth) * (v : Smooth)) =
      directionalOuterAverage q.S q.Ω τ ((_ : Smooth) * (v : Smooth))
    rw [hc]
    exact thetaSmooth_mul_average hq hL hT hτ n b (v : Smooth)
  · change directionalOuterAverage q.S q.Ω τ ((_ : Smooth) * directionalOuterAverage q.S q.Ω τ
      (q.thetaSmooth * (v : Smooth))) = directionalOuterAverage q.S q.Ω τ ((_ : Smooth) *
        directionalOuterAverage q.S q.Ω τ (v : Smooth))
    rw [hc]
    exact congrArg _ (largeDerivative_mul_theta hq hL hT hτ n b (v : Smooth))
  · change directionalOuterAverage q.S q.Ω τ ((_ : Smooth) * directionalOuterAverage q.S q.Ω τ
      (joinedSmoothRadial q.thetaSmooth * (v : Smooth))) = 0
    rw [hc]
    have h₁ := largeDerivative_mul_deriv_theta hq hL hT hτ n b (v : Smooth)
    exact (congrArg _ h₁).trans (map_zero _)

private theorem regionBounds_directional {m : ℕ} {C₁ Λ : ℝ} {i : Option UnitSphere} {τ : ℝ}
    (hτ : |τ| ≤ 1) (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁)
    (h : (q.orderCalculus hq hP₁ 0).RegionBounds (q.orderNormOuter i)
      (q.orderNormOn i (joinedThetaRegion q.ε)) (q.orderNormOn i (joinedThetaRegion q.ε)ᶜ) m Λ) :
    (q.directionalPeriodicCalculus hq hP₁ τ).RegionBounds (q.orderNormOuter i)
      (q.orderNormOn i (joinedThetaRegion q.ε)) (q.orderNormOn i (joinedThetaRegion q.ε)ᶜ) m Λ := by
  refine h.withAverage _ _ fun n b F => ?_
  have h₁ := orderOuter_restrict_large_eq_zero hq hL (hq.directionalAverage i τ) hτ n b
    (directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial (F : Smooth)))
  have h₂ := coe_directionalPeriodicCalculus_word hq hP₁ τ n b
    ((q.directionalPeriodicCalculus hq hP₁ τ).T 0 F)
  rw [coe_directionalPeriodicCalculus_T, directionalCalculus_T, zero_smul, add_zero] at h₂
  exact (congrArg (joinedWeightedSeminorm fun f =>
    (q.outerMeasure_memLp i f).restrict (joinedThetaRegion q.ε)ᶜ) h₂).trans h₁

/-- The calculus of the outer equation with the directional average and the letters `∂_Ω` and the
scaled rotations, on the functions of period one. -/
@[expose] noncomputable def lineCalculus (q : JoinedParams) (hq : JoinedLinearOrderRange q)
    {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic) (τ : ℝ) :
    JoinedOuterCalculus (Unit ⊕ Fin 3) smallPeriodic :=
  (q.directionalPeriodicCalculus hq hP₁ τ).directional
    (isTorusTime_directionalPeriodicCalculus hq hP₁ τ)

end JoinedParams

/-- Proposition 5.3(ii): the coefficient bounds of the estimate of order `m` with the directional
average and the letters `∂_Ω` and the rotations, on the functions of period one. For all small `ε`
they hold for every odd exponent rounding the exponent parameter, all parameters with `|Ω₁| + |Ω₂| ≤
1`, every center `i`, every periodic large coefficient with `JoinedLargeCoefficient m C₁` in the
measure of `i`, and every width `|τ| ≤ 1`. The constant `D` may depend on `m` and `a`. The smallness
`σ₀` of the returned terms and the exponent `a ≥ 3` are arbitrary. -/
theorem exists_eventually_line_bounds (m : ℕ) {a : ℕ} (ha : 3 ≤ a) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ℓ σ₀ C₁ : ℝ}, 0 < ℓ → 0 < σ₀ → 0 ≤ C₁ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ 1 →
      ∀ (hq : JoinedLinearOrderRange q) (i : Option UnitSphere) {P₁ : Smooth}
        (hP₁ : P₁ ∈ smallPeriodic), JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁ →
      ∀ τ : ℝ, |τ| ≤ 1 →
        (q.lineCalculus hq hP₁ τ).Bounds (q.orderNormOuter i) m (σ₀ * q.ε) (D * (q.ε / q.K))
          (q.ε ^ 3) (q.ε ^ (-(3 / 128) : ℝ)) (1 + 4) (q.ε⁻¹ ^ a)
          ((smallKernelConstant * 3) ^ 2 * (C₁ * q.ε)) ∧
        (q.lineCalculus hq hP₁ τ).RegionBounds (q.orderNormOuter i)
          (q.orderNormOn i (joinedThetaRegion q.ε)) (q.orderNormOn i (joinedThetaRegion q.ε)ᶜ)
          m (q.ε⁻¹ ^ a) := by
  obtain ⟨D, hD, h⟩ := exists_eventually_joinedLinearOrder_bounds m ha
  refine ⟨D, hD, fun {ℓ σ₀ C₁} hℓ hσ₀ hC₁ => ?_⟩
  filter_upwards [h hℓ hσ₀ hC₁ zero_le_one] with ε h
  intro pexp hodd hp q hqε hqℓ hα hΩ hq i P₁ hP₁ hL τ hτ
  obtain ⟨h₁, h₂⟩ := h pexp hodd hp q hqε hqℓ hα hΩ hq i hP₁ hL 0 (by rw [abs_zero]; exact zero_le_one)
  exact ⟨(JoinedParams.bounds_directional hq hP₁ hτ hC₁ hL h₁.ε₁_le_one h₁).directional _ hΩ,
    (JoinedParams.regionBounds_directional hq hP₁ hτ hL h₂).directional _⟩

end NLW

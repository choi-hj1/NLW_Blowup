module

public import NLW.Acoustic.JoinedLinearSeedSpaces
public import NLW.Radial.JoinedLinearOrderNorm
public import NLW.Radial.JoinedLinearOrderTangent
import NLW.Acoustic.SeedSourceActualArea
import NLW.Radial.JoinedLinearBaseShoot
import NLW.Radial.JoinedLinearDefsInjective
import NLW.Radial.JoinedLinearDefsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm of a source on the outer interval

Section 6.1: the source of the seed problem is a function on the outer interval which vanishes near
the interface, extended by zero to the ball. Its norm of order `m`, with the supremum over the
localized weights, is bounded by its derivatives through order `m` on the unit sphere with a loss
polynomial in `1/ε`, by the weighted area of the sphere.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- A smooth joined source of order `m` with the supremum norm of the localized weights. -/
@[expose] noncomputable def seedSourceOf (m : ℕ) (y₀ : UnitSphere) (h : q.sourceSpace) :
    q.SupSource m y₀ :=
  ⟨q.toSup _ _ y₀ (q.smoothSourceJet m (some y₀) h),
    (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet m (some y₀)) h).2⟩

theorem ofSupSource_seedSourceOf (m : ℕ) (y₀ : UnitSphere) (h : q.sourceSpace) :
    (q.ofSupSource m y₀ (q.seedSourceOf m y₀ h) : q.SourceSlots m (some y₀)) =
      q.smoothSourceJet m (some y₀) h := rfl

/-- A periodic function on the outer interval which vanishes on the unit sphere over the overlap is a
joined source with the function zero on the ball. -/
theorem seedSource_mem {h : Smooth} (hp : h ∈ smallPeriodic)
    (h₀ : ∀ z : Outer, z.1 ∈ q.overlap → ‖z.2.2‖ = 1 → (h : Outer → ℝ) z = 0) :
    ((0, h) : Ball × Smooth) ∈ q.sourceSpace := by
  refine ⟨zero_mem _, hp, fun z hz hy => ?_⟩
  change (h : Outer → ℝ) z = (q.sourceTransition 0 : Outer → ℝ) z
  rw [map_zero, h₀ z hz hy]
  rfl

variable {q}

/-- The norm of a bounded function on the outer interval. -/
private theorem norm_outer_le {y : UnitSphere} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm : q.outerMeasure (some y) univ ≤ ENNReal.ofReal (M ^ 2))
    {u : Lp ℝ 2 (q.outerMeasure (some y))} (hu : ∀ᵐ z ∂q.outerMeasure (some y), ‖u z‖ ≤ δ) :
    ‖u‖ ≤ M * δ := by
  refine (Lp.norm_le_of_ae_bound hδ hu).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  have h : (measureUnivNNReal (q.outerMeasure (some y)) : ℝ) ≤ M ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg M) hm
  rw [ENNReal.toReal_ofNat]
  refine (Real.rpow_le_rpow (NNReal.coe_nonneg _) h (by norm_num)).trans_eq ?_
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hM]

/-- The norm of a source which is zero on the ball, from the bounds of its derivatives through order
`m` on the unit sphere and a bound `M²` of the weighted areas of the outer interval. -/
theorem norm_seedSourceOf_le {m : ℕ} {y₀ : UnitSphere} {h : q.sourceSpace}
    (h₀ : (h : Ball × Smooth).1 = 0) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm : ∀ y : UnitSphere, q.outerMeasure (some y) univ ≤ ENNReal.ofReal (M ^ 2))
    (hj : ∀ z : Outer, ‖z.2.2‖ = 1 → q.orderJet z m (h : Ball × Smooth).2 ≤ δ) :
    ‖q.seedSourceOf m y₀ h‖ ≤ Fintype.card (JoinedLinearWord (Option Letters) m) * (M * δ) := by
  have hMδ : 0 ≤ M * δ := mul_nonneg hM hδ
  change q.supNorm (q.smoothSourceJet m (some y₀) h) ≤ _
  refine supNorm_le (by positivity) fun y => ?_
  change ∑ s, ‖q.reweight (some y₀) (some y) s (q.smoothSourceJet m (some y₀) h s)‖ ≤ _
  rw [Fintype.sum_sum_type]
  have hl (a : JoinedLinearWord Letters m) : ‖q.reweight (some y₀) (some y) (Sum.inl a)
      (q.smoothSourceJet m (some y₀) h (Sum.inl a))‖ = 0 := by
    have h₁ : q.smoothSourceJet m (some y₀) h (Sum.inl a) = 0 := by
      change joinedSmoothToLp (q.ballMeasure_memLp (some y₀))
        (a.map joinedLinearBallLetter (h : Ball × Smooth).1) = 0
      rw [h₀, map_zero, map_zero]
    rw [h₁, map_zero, norm_zero]
  rw [sum_congr rfl fun a _ => hl a, sum_const_zero, zero_add]
  refine (sum_le_card_nsmul univ _ (M * δ) fun b _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  let u : Lp ℝ 2 (q.outerMeasure (some y₀)) :=
    joinedSmoothToLp (q.outerMeasure_memLp (some y₀)) (b.map q.outerLetter (h : Ball × Smooth).2)
  have h₁ : (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (q.outerMeasure_le (some y) (some y₀)) u :
      Outer → ℝ) =ᵐ[q.outerMeasure (some y)] u := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u
  have h₂ : (u : Outer → ℝ) =ᵐ[q.outerMeasure (some y)]
      (b.map q.outerLetter (h : Ball × Smooth).2 : Outer → ℝ) :=
    (Measure.absolutelyContinuous_of_le_smul (q.outerMeasure_le (some y) (some y₀))).ae_eq
      (q.outerMeasure_memLp (some y₀) _).coeFn_toLp
  change ‖(Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (q.outerMeasure_le (some y) (some y₀)) u :
    Lp ℝ 2 (q.outerMeasure (some y)))‖ ≤ _
  refine norm_outer_le hM hδ (hm y) ?_
  filter_upwards [h₁, h₂, q.ae_outerMeasure_mem (some y)] with z h₁ h₂ h₃
  rw [h₁, h₂, Real.norm_eq_abs]
  refine (b.abs_map_le q.outerLetter z _).trans ?_
  rw [q.outerLetter_eq]
  exact hj z h₃.2

/-- Section 6.1 with Lemma 5.2(ii): for all small `ε`, every odd exponent in the rounding interval
and all parameters `q`, the norm of order `m` of a source which is zero on the ball, with the
supremum over the localized weights, is at most `ε ^ (-(N₀ + 6))` times the largest of its
derivatives through order `m` on the unit sphere. The weight one is not included. -/
theorem eventually_norm_seedSourceOf_le (m : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
      q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ∀ (y₀ : UnitSphere) (h : q.sourceSpace),
        (h : Ball × Smooth).1 = 0 → ∀ δ : ℝ, 0 ≤ δ →
          (∀ z : Outer, ‖z.2.2‖ = 1 → q.orderJet z m (h : Ball × Smooth).2 ≤ δ) →
          ‖q.seedSourceOf m y₀ h‖ ≤ q.ε⁻¹ ^ (q.N₀ + 6) * δ := by
  filter_upwards [eventually_seedSource_outerMass hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop
      (Fintype.card (JoinedLinearWord (Option Letters) m) : ℝ)] with ε hmass hcard
  rintro p hodd hp q rfl rfl hα y₀ h h₀ δ hδ hj
  have h₁ : 0 ≤ q.ε⁻¹ := (inv_pos.2 q.eps_pos).le
  refine (norm_seedSourceOf_le h₀ (M := q.ε⁻¹ ^ (q.N₀ + 5)) (pow_nonneg h₁ _) hδ (fun y => ?_)
    hj).trans ?_
  · refine (hmass p hodd hp q rfl rfl hα y).trans_eq ?_
    rw [← pow_mul]
    congr 2
    ring
  · refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg h₁ _) hδ)).trans_eq ?_
    ring

end JoinedParams

end NLW

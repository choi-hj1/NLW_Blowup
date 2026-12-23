module

public import NLW.Radial.JoinedLinearOrderBounds

import all NLW.Radial.JoinedLinearOrderBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hypotheses of the outer estimate of order `m` for the joined problem

Proposition 5.8, step 3 of the proof. The calculus of the outer equation with the full average
`Π_τ`, on the functions of period one in the torus variables, satisfies the coefficient bounds
`Bounds` and `RegionBounds` of the estimate of order `m`. The input is the bound
`JoinedLargeCoefficient` of the large coefficient. The threshold for `ε` does not depend on the
width `τ`, `|τ| ≤ 1`, on the center or on the localization exponent.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The calculus of the outer equation on the periodic functions. -/
@[expose] noncomputable def orderCalculus (hq : JoinedLinearOrderRange q) {P₁ : Smooth}
    (hP₁ : P₁ ∈ smallPeriodic) (τ : ℝ) : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) smallPeriodic :=
  (q.calculus P₁ τ).restrict (q.calculus_stable hq hP₁ τ)

/-- The weighted norm of the outer interval on the periodic functions. -/
@[expose] noncomputable def orderNormOuter (i : Option UnitSphere) : Seminorm ℝ smallPeriodic :=
  subalgebraSeminorm (q.orderOuter i) smallPeriodic

/-- The weighted norm of a part of the outer interval on the periodic functions. -/
@[expose] noncomputable def orderNormOn (i : Option UnitSphere) (R : Set Outer) :
    Seminorm ℝ smallPeriodic :=
  subalgebraSeminorm (joinedWeightedSeminorm fun f => (q.outerMeasure_memLp i f).restrict R)
    smallPeriodic

theorem orderNormOuter_apply (i : Option UnitSphere) (f : smallPeriodic) :
    q.orderNormOuter i f = q.orderOuter i (f : Smooth) := rfl

end JoinedParams

theorem JoinedLargeCoefficient.mono {m : ℕ} {C C' ε S : ℝ} {M : Measure Outer} {P₁ : Smooth}
    (h : JoinedLargeCoefficient m C ε S M P₁) (hC : C ≤ C') (hε : 0 ≤ ε) :
    JoinedLargeCoefficient m C' ε S M P₁ :=
  ⟨h.support, fun a i hi => (h.bound a i hi).mono fun _ hz =>
    hz.trans (mul_le_mul_of_nonneg_right hC hε)⟩

variable {q : JoinedParams} {m a : ℕ} {σ₀ D C₁ C₁' M₀ τ τ₀ : ℝ} {P₁ : Smooth} {i : Option UnitSphere}

/-- The coefficient bounds which do not involve the average carry over from the calculus with
the radial average, and those of the large coefficient hold for the full average. -/
private theorem bounds_restrict (hq : JoinedLinearOrderRange q) (hP₁ : P₁ ∈ smallPeriodic)
    (hC₁ : 0 ≤ C₁) (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁) (hτ : |τ| ≤ 1)
    {σ σθ β ν M ε₁ : ℝ} (hε₁ : (smallKernelConstant * 3) ^ 2 * (C₁ * q.ε) ≤ 1)
    (h : (joinedActualCalculus q.ε q.ℓ q.α q.v q.contDiff_outerP q.contDiff_outerB q.contDiff_outerQ
      q.S q.Ω P₁ τ₀).Bounds (q.orderOuter i) m σ σθ β ν M₀ M ε₁) :
    (q.orderCalculus hq hP₁ τ).Bounds (q.orderNormOuter i) m σ σθ β ν M₀ M
      ((smallKernelConstant * 3) ^ 2 * (C₁ * q.ε)) := by
  have hs := q.calculus_stable hq hP₁ τ
  have hD (f v : smallPeriodic) (n : ℕ) : q.orderNormOuter i ((q.orderCalculus hq hP₁ τ).D n f * v) =
      q.orderOuter i (derivationPower joinedSmoothRadial n (f : Smooth) * (v : Smooth)) := by
    exact congrArg (fun u : Smooth => q.orderOuter i (u * (v : Smooth)))
      ((q.calculus P₁ τ).coe_restrict_D hs n f)
  have hc (b : List (Fin 2 ⊕ Fin 3)) (n : ℕ) : (((q.orderCalculus hq hP₁ τ).D n
      ((q.orderCalculus hq hP₁ τ).W b (q.orderCalculus hq hP₁ τ).P₁) : smallPeriodic) : Smooth) =
      (q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b P₁) := by
    exact ((q.calculus P₁ τ).coe_restrict_D hs n _).trans
      (congrArg _ ((q.calculus P₁ τ).coe_restrict_W hs b ⟨P₁, hP₁⟩))
  refine
    { σ_nonneg := h.σ_nonneg
      σ_le_one := h.σ_le_one
      σθ_nonneg := h.σθ_nonneg
      β_nonneg := h.β_nonneg
      one_le_ν := h.one_le_ν
      one_le_M₀ := h.one_le_M₀
      one_le_M := h.one_le_M
      ε₁_nonneg := mul_nonneg (sq_nonneg _) (mul_nonneg hC₁ q.eps_pos.le)
      ε₁_le_one := hε₁
      mσθ := h.mσθ
      σθν := h.σθν
      βν := h.βν
      θ_le := fun v => h.θ_le v
      dθ := fun v => h.dθ v
      ddθ := fun v => h.ddθ v
      dθ_sq := fun v => h.dθ_sq v
      P_le := fun v => h.P_le v
      dP := fun v => h.dP v
      DP := fun n hn hn' v => (hD _ v n).trans_le (h.DP n hn hn' v)
      Db := fun n hn v => (hD _ v n).trans_le (h.Db n hn v)
      Db_small := fun n hn hn' v => (hD _ v n).trans_le (h.Db_small n hn hn' v)
      Dq := fun n hn v => (hD _ v n).trans_le (h.Dq n hn v)
      k_le := h.k_le
      e_le := h.e_le
      time_le := h.time_le
      rot_le := h.rot_le
      large := fun b n hn v l => ?_
      av_θ := fun b n v => Subtype.ext ?_
      large_θ := fun b n v => Subtype.ext ?_
      large_dθ := fun b n v => Subtype.ext ?_ }
  · have h₁ := joinedLinearOrder_large hq hP₁ hL hτ hC₁ b n hn v.2 l
    have h₂ : (((q.orderCalculus hq hP₁ τ).θ ^ l : smallPeriodic) : Smooth) = (q.calculus P₁ τ).θ ^ l :=
      SubmonoidClass.coe_pow _ _
    change q.orderOuter i ((q.calculus P₁ τ).av ((_ : Smooth) * (q.calculus P₁ τ).av (v : Smooth))) ≤
      _ * q.orderOuter i ((((q.orderCalculus hq hP₁ τ).θ ^ l : smallPeriodic) : Smooth) * (v : Smooth))
    rw [hc, h₂]
    exact h₁
  · change (q.calculus P₁ τ).θ * (q.calculus P₁ τ).av ((_ : Smooth) * (v : Smooth)) =
      (q.calculus P₁ τ).av ((_ : Smooth) * (v : Smooth))
    rw [hc]
    refine Subtype.ext <| funext fun z => ?_
    have hsupp := smallOuterAverage_support (hq.tangentialAverage i τ) hτ
      (joinedLinearOrder_support_mul (coefficient_support (τ := τ) hL b n) (v : Smooth))
    by_cases hz : z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)
    · have h₁ := theta_mul hq P₁ τ 1 ((q.calculus P₁ τ).av ((q.calculus P₁ τ).D n
        ((q.calculus P₁ τ).W b P₁) * (v : Smooth))) hz
      rwa [pow_one] at h₁
    · change (_ : ℝ) * (_ : ℝ) = (_ : ℝ)
      rw [q.calculus_av, hsupp z hz, mul_zero]
  · change (q.calculus P₁ τ).av ((_ : Smooth) * (q.calculus P₁ τ).av ((q.calculus P₁ τ).θ *
      (v : Smooth))) = (q.calculus P₁ τ).av ((_ : Smooth) * (q.calculus P₁ τ).av (v : Smooth))
    rw [hc]
    refine congrArg _ (inner_congr hq hτ b n hL fun z hz => ?_)
    have h₁ := theta_mul hq P₁ τ 1 (v : Smooth) hz
    rwa [pow_one] at h₁
  · change (q.calculus P₁ τ).av ((_ : Smooth) * (q.calculus P₁ τ).av ((q.calculus P₁ τ).dx
      (q.calculus P₁ τ).θ * (v : Smooth))) = 0
    rw [hc, inner_congr hq hτ b n hL (u' := 0) fun z hz => ?_, map_zero, mul_zero, map_zero]
    change (_ : ℝ) * (_ : ℝ) = 0
    have h₁ : ((q.calculus P₁ τ).dx (q.calculus P₁ τ).θ : Outer → ℝ) z =
        deriv (joinedOuterTheta q.ε) z.1 := by
      change ((joinedSmoothRadial (joinedSmoothRadialFunction _ (contDiff_joinedOuterTheta q.ε)) :
        Smooth) : Outer → ℝ) z = _
      rw [joinedSmoothRadial_radialFunction]
      rfl
    rw [h₁, deriv_theta_eq hq hz, zero_mul]

private theorem regionBounds_restrict (hq : JoinedLinearOrderRange q) (hP₁ : P₁ ∈ smallPeriodic)
    (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁) (hτ : |τ| ≤ 1) {Λ : ℝ}
    (h : (joinedActualCalculus q.ε q.ℓ q.α q.v q.contDiff_outerP q.contDiff_outerB q.contDiff_outerQ
      q.S q.Ω P₁ τ₀).RegionBounds (q.orderOuter i)
        (joinedWeightedSeminorm fun f => (q.outerMeasure_memLp i f).restrict (joinedThetaRegion q.ε))
        (joinedWeightedSeminorm fun f => (q.outerMeasure_memLp i f).restrict (joinedThetaRegion q.ε)ᶜ)
        m Λ) :
    (q.orderCalculus hq hP₁ τ).RegionBounds (q.orderNormOuter i)
      (q.orderNormOn i (joinedThetaRegion q.ε)) (q.orderNormOn i (joinedThetaRegion q.ε)ᶜ) m Λ := by
  have hs := q.calculus_stable hq hP₁ τ
  have hD (f v : smallPeriodic) (n : ℕ) (R : Set Outer) :
      q.orderNormOn i R ((q.orderCalculus hq hP₁ τ).D n f * v) =
        joinedWeightedSeminorm (fun f => (q.outerMeasure_memLp i f).restrict R)
          (derivationPower joinedSmoothRadial n (f : Smooth) * (v : Smooth)) := by
    exact congrArg (fun u : Smooth => joinedWeightedSeminorm
      (fun f => (q.outerMeasure_memLp i f).restrict R) (u * (v : Smooth)))
        ((q.calculus P₁ τ).coe_restrict_D hs n f)
  refine
    { one_le := h.one_le
      le_add := fun v => h.le_add v
      cutoff := fun l v => ?_
      le := fun v => h.le v
      inv := fun v => h.inv v
      DP := fun n hn v => (hD _ v n _).trans_le (h.DP n hn v)
      Db := fun n hn v => (hD _ v n _).trans_le (h.Db n hn v)
      Dq := fun n hn v => (hD _ v n _).trans_le (h.Dq n hn v)
      k_le := h.k_le
      e_le := h.e_le
      time_le := h.time_le
      rot_le := h.rot_le
      large := fun n b F => ?_ }
  · have h₂ : (((q.orderCalculus hq hP₁ τ).θ ^ l : smallPeriodic) : Smooth) = (q.calculus P₁ τ).θ ^ l :=
      SubmonoidClass.coe_pow _ _
    exact (h.cutoff l v).trans_eq
      (congrArg (fun u : Smooth => q.orderOuter i (u * (v : Smooth))) h₂.symm)
  · have hav := (hq.tangentialAverage i τ)
    have h₁ : JoinedRadialSupport (Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1))
        ((q.calculus P₁ τ).T 0 F) := by
      have h₂ := (smallOuterAverage_support hav hτ (joinedLinearOrder_support_mul hL.support
        ((q.calculus P₁ τ).av ((q.calculus P₁ τ).dx (F : Smooth))))).radial isClosed_Icc
      rw [JoinedOuterCalculus.T, zero_smul, add_zero]
      exact h₂
    have h₂ : JoinedRadialSupport (Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1))
        ((q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b ((q.calculus P₁ τ).T 0 F))) :=
      (h₁.word isClosed_Icc q.S b).power isClosed_Icc n
    have hRm : MeasurableSet (joinedThetaRegion q.ε) := measurableSet_Icc.prod .univ
    have h₃ : (((q.orderCalculus hq hP₁ τ).D n ((q.orderCalculus hq hP₁ τ).W b
        ((q.orderCalculus hq hP₁ τ).T 0 F)) : smallPeriodic) : Smooth) =
        (q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b ((q.calculus P₁ τ).T 0 F)) :=
      ((q.calculus P₁ τ).coe_restrict_D hs n _).trans (congrArg _
        (((q.calculus P₁ τ).coe_restrict_W hs b _).trans
          (congrArg _ ((q.calculus P₁ τ).coe_restrict_T hs 0 F))))
    refine (congrArg (joinedWeightedSeminorm fun f =>
      (q.outerMeasure_memLp i f).restrict (joinedThetaRegion q.ε)ᶜ) h₃).trans ?_
    refine joinedWeightedSeminorm_eq_zero _ ((ae_restrict_mem hRm.compl).mono fun z hz => ?_)
    exact h₂ z fun h => hz (region_subset hq ⟨h, mem_univ _⟩)

/-- Proposition 5.8, step 3 of the proof: the coefficient bounds of the estimate of order `m` for
the outer calculus of the joined problem with the full average `Π_τ`, on the periodic functions. For
all small `ε` they hold for every odd exponent rounding the exponent parameter, every center `i`,
every periodic large coefficient with `JoinedLargeCoefficient m C₁` in the measure of `i`, every
width `|τ| ≤ 1` and all parameters with `|Ω₁| + |Ω₂| ≤ Ω₀`. The constant `D` depends only on `m` and
`a`. The threshold for `ε` may depend on `ℓ`, `σ₀`, `C₁` and `Ω₀`. The smallness `σ₀` of the
returned terms and the exponent `a ≥ 3` are arbitrary. -/
theorem exists_eventually_joinedLinearOrder_bounds (m : ℕ) {a : ℕ} (ha : 3 ≤ a) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ℓ σ₀ C₁ Ω₀ : ℝ}, 0 < ℓ → 0 < σ₀ → 0 ≤ C₁ → 0 ≤ Ω₀ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ (hq : JoinedLinearOrderRange q) (i : Option UnitSphere) {P₁ : Smooth}
        (hP₁ : P₁ ∈ smallPeriodic), JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁ →
      ∀ τ : ℝ, |τ| ≤ 1 →
        (q.orderCalculus hq hP₁ τ).Bounds (q.orderNormOuter i) m (σ₀ * q.ε) (D * (q.ε / q.K))
          (q.ε ^ 3) (q.ε ^ (-(3 / 128) : ℝ)) (Ω₀ + 4) (q.ε⁻¹ ^ a)
          ((smallKernelConstant * 3) ^ 2 * (C₁ * q.ε)) ∧
        (q.orderCalculus hq hP₁ τ).RegionBounds (q.orderNormOuter i)
          (q.orderNormOn i (joinedThetaRegion q.ε)) (q.orderNormOn i (joinedThetaRegion q.ε)ᶜ)
          m (q.ε⁻¹ ^ a) := by
  obtain ⟨D, hD, h⟩ := exists_eventually_joinedActual_bounds m ha
  refine ⟨D, hD, fun {ℓ σ₀ C₁ Ω₀} hℓ hσ₀ hC₁ hΩ₀ => ?_⟩
  have hk : 0 ≤ (smallKernelConstant * 3) ^ 2 := sq_nonneg _
  have hC₁' : 0 ≤ C₁ * (1 + (smallKernelConstant * 3) ^ 2) :=
    mul_nonneg hC₁ (add_nonneg zero_le_one hk)
  filter_upwards [h hℓ hσ₀ hC₁' hΩ₀, eventually_joinedActual_rounding hℓ] with ε hε hround
  rintro pexp hodd hp q rfl rfl hα hΩ hq i P₁ hP₁ hL τ hτ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hround pexp hodd hp
  rw [← hα] at h₁ h₂ h₃ h₄
  have hle : C₁ ≤ C₁ * (1 + (smallKernelConstant * 3) ^ 2) :=
    le_mul_of_one_le_right hC₁ (le_add_of_nonneg_right hk)
  obtain ⟨δ, hδ, hB⟩ := hε q.α h₁ h₂ h₃ h₄ q.v q.slope q.contDiff_outerP q.contDiff_outerB
    q.contDiff_outerQ q.S q.Ω hΩ (smallCellMeasure q.S) smallCellSet isCompact_smallCellSet
    (ae_smallCellMeasure q.S) (fun z => q.outerWeight i z.2)
    ((q.continuous_outerWeight i).comp continuous_snd) (fun z => q.outerWeight_pos i z.2) P₁
    (hL.mono hle q.eps_pos.le)
  obtain ⟨hB₁, hB₂⟩ := hB 0 (by rw [abs_zero]; exact hδ.le)
  refine ⟨bounds_restrict hq hP₁ hC₁ hL hτ ?_ hB₁, regionBounds_restrict hq hP₁ hL hτ hB₂⟩
  have h₅ := hB₁.ε₁_le_one
  have h₆ : 0 ≤ C₁ * q.ε := mul_nonneg hC₁ q.eps_pos.le
  have h₇ := mul_nonneg hk h₆
  linarith only [h₅, h₆, h₇, show 4 * (C₁ * (1 + (smallKernelConstant * 3) ^ 2)) * q.ε =
    4 * (C₁ * q.ε) + 4 * ((smallKernelConstant * 3) ^ 2 * (C₁ * q.ε)) by ring]

end NLW

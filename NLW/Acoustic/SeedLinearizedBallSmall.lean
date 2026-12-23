module

public import NLW.Acoustic.SeedLinearizedBallPart
public import NLW.Acoustic.SeedLinearizedBounds
import all NLW.Acoustic.SeedTrialOpBallPartSmall
import NLW.Acoustic.SeedTrialOpBallPeriodic
import NLW.Acoustic.SeedTrialOpJoinedSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The part of the true linearization on the ball is small

Section 6.5, (2.12). The coefficients of the operator `seedLinearizedBallPart` have derivatives
through order `m` in the hyperbolic charts which are at most a fixed power of `ε⁻¹` times the size
of the first and second jets of `v`, of the damping `δ` and of the shift `γ`. The same holds for the
change of the coefficients with `(v, δ, γ)`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

/-- The first and the covariant second jets of `v` in the chart recentered at `x` have derivatives
through order `m` at most `η` at `θ`. -/
abbrev SeedLinearizedBallJets (q : JoinedParams) (m : ℕ) (η : ℝ) (v : Slow → ℝ) (θ : Angles)
    (x : Space) : Prop :=
  SeedLinearizedChartJets m η q.ε q.Ω stdBasis v θ x

theorem SeedLinearizedBallJets.zero (q : JoinedParams) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) (θ : Angles)
    (x : Space) : SeedLinearizedBallJets q m η 0 θ x := by
  have h (z : Slow) : seedTrialOpChartSecond q.ε q.Ω stdBasis x 0 z = 0 := by
    have h : seedInputsOrbit q.ε q.Ω (seedBoostField x (0 : Slow → ℝ)) z.1 = fun _ => 0 := rfl
    rw [seedTrialOpChartSecond, h]
    simp [acousticInteriorCartesianSecond]
    exact ⟨rfl, rfl⟩
  have h₀ : SeedTrialOpJet m (fun _ : Slow => (0 : ℝ)) (θ, 0) η := .const (by rwa [abs_zero])
  refine ⟨.zero m hη _ _ _ _ _, ?_⟩
  rw [show seedTrialOpChartSecond q.ε q.Ω stdBasis x (0 : Slow → ℝ) = fun _ => 0 from funext h]
  exact ⟨fun _ _ => h₀, fun _ => h₀, h₀⟩

section Pair

variable {m N : ℕ} {Λ η : ℝ} {x : Slow}

/-- A number in `[-1, 1]` as a pair. -/
private theorem pair_number {δ δ' : ℝ} (hδ : |δ| ≤ 1) (hδ' : |δ'| ≤ 1)
    (h : |δ - δ'| ≤ η) : SeedTrialOpPair m Λ η 0 (fun _ : Slow => δ) (fun _ => δ') x :=
  ⟨.const (by rwa [pow_zero]), .const (by rwa [pow_zero]), .const (by rwa [pow_zero, one_mul])⟩

end Pair

/-- Section 6.5, (2.12): the coefficients of the shifted and damped linearization on the ball, minus
those of `L_b`, with the cutoff. The exponent `N` depends only on `m`. For all small `ε`, every
admissible exponent `p`, smooth fields `v, w` with nondegenerate denominators, dampings and shifts
in `[-1, 1]`, and `η > 0` with `|δ - δ'| ≤ η`, `|γ - γ'| ≤ η`: at a point at which the first and
second jets of `v`, `w` have derivatives through order `m` at most one, and those of `v - w` at most
`η`, the derivatives of the coefficients through order `m` are at most `ε ^ (-N)`, and those of
their change are at most `ε ^ (-N) η`. The bounds on the fields are needed only for `κ > 0.9 K`. -/
theorem exists_seedLinearizedChange_pair (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ v w : Slow → ℝ, ContDiff ℝ ∞ v → ContDiff ℝ ∞ w →
        SeedTrialOpBallAdmissible q g v → SeedTrialOpBallAdmissible q g w →
        ∀ δ δ' γ γ' η : ℝ, |δ| ≤ 1 → |δ'| ≤ 1 → |γ| ≤ 1 → |γ'| ≤ 1 → 0 < η → |δ - δ'| ≤ η →
        |γ - γ'| ≤ η → ∀ (θ : Angles) (x : Space), (9 / 10 * q.K < q.ballKappa x →
          SeedLinearizedBallJets q m 1 v θ x ∧ SeedLinearizedBallJets q m 1 w θ x ∧
            SeedLinearizedBallJets q m η (v - w) θ x) →
          (∀ k l, SeedTrialOpPair m ε⁻¹ η N
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₂ q g v k l)))
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₂ q g w k l))) (θ, 0)) ∧
          (∀ k, SeedTrialOpPair m ε⁻¹ η N
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₁ q g v δ γ k)))
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₁ q g w δ' γ' k))) (θ, 0)) ∧
          SeedTrialOpPair m ε⁻¹ η N
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₀ q g v δ γ)))
            (seedBoostField x (seedTrialOpBallCut q (seedLinearizedChange₀ q g w δ' γ'))) (θ, 0) := by
  obtain ⟨N₁, h₁⟩ := exists_seedLinearizedBall_pair m
  -- the losses of the products
  obtain ⟨N₃, C₃, h₃⟩ := exists_cut_pair m (6 * N₁ + 20)
  refine ⟨N₃, fun ℓ Ω₀ hℓ => ?_⟩
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [h₁ ℓ Ω₀ hℓ, hinf.eventually_ge_atTop C₃,
    hinf.eventually_ge_atTop (seedTrialOpThreshold m)] with
    ε h₁ hC₃ hΛ p hp hpε q hε hq hα hΩ g hg v w hv hw hav haw δ δ' γ γ' η hδ hδ' hγ hγ' hη hδδ hγγ θ x hj
  subst hε
  have h₁ := h₁ p hp hpε
  rw [← hα, ← hq] at h₁
  have h2 : 2 ≤ q.ε⁻¹ := (two_le_seedTrialOpThreshold m).trans hΛ
  have h1 : 1 ≤ q.ε⁻¹ := by linarith
  have hc (hx : 9 / 10 * q.K < q.ballKappa x) :=
    h₁ g hg.smooth hg.even hg.hasDerivAt stdBasis q.Ω hΩ v w (hv.of_le (cast_le_infty _))
      (hw.of_le (cast_le_infty _)) θ x (arsinh_le q hx) (hj hx).1 (hj hx).2.1 η hη (hj hx).2.2
  have hc₀ (hx : 9 / 10 * q.K < q.ballKappa x) :=
    h₁ g hg.smooth hg.even hg.hasDerivAt stdBasis q.Ω hΩ 0 0 contDiff_const contDiff_const θ x
      (arsinh_le q hx) (SeedLinearizedBallJets.zero q m zero_le_one _ _)
      (SeedLinearizedBallJets.zero q m zero_le_one _ _) η hη (by
        rw [sub_self]
        exact SeedLinearizedBallJets.zero q m hη.le _ _)
  have hD := pair_number (m := m) (Λ := q.ε⁻¹) (x := (θ, 0)) hδ hδ' hδδ
  have hG := pair_number (m := m) (Λ := q.ε⁻¹) (x := (θ, 0)) hγ hγ' hγγ
  obtain ⟨c₂, c₁, c₀⟩ := coe_seedLinearizedChange δ γ hg hv hav
  obtain ⟨d₂, d₁, d₀⟩ := coe_seedLinearizedChange δ' γ' hg hw haw
  refine ⟨fun k l => ?_, fun k => ?_, ?_⟩
  · exact h₃ q hC₃ hη.le (c₂ k l) (d₂ k l) θ x fun hx =>
      (((hc hx).1 k l).sub ((hc₀ hx).1 k l) h2 hη.le).mono h1 hη.le (by omega)
  · refine h₃ q hC₃ hη.le (c₁ k) (d₁ k) θ x fun hx => ?_
    exact (((((hc hx).2.1 k).sub ((hc₀ hx).2.1 k) h2 hη.le).add
      (hD.mul ((hc hx).2.2 k) hΛ hη.le) h2 hη.le).sub
        (hG.mul (((hc hx).1 none k).add ((hc hx).1 k none) h2 hη.le) hΛ hη.le) h2 hη.le).mono
          h1 hη.le (by omega)
  · refine h₃ q hC₃ hη.le c₀ d₀ θ x fun hx => ?_
    exact ((hG.mul (hG.mul ((hc hx).1 none none) hΛ hη.le) hΛ hη.le).sub
      (hG.mul (((hc hx).2.1 none).add (hD.mul ((hc hx).2.2 none) hΛ hη.le) h2 hη.le) hΛ hη.le)
        h2 hη.le).mono h1 hη.le (by omega)

/-- The coefficients without trial field, damping and shift vanish. -/
theorem seedLinearizedChange_zero (q : JoinedParams) (g : ℝ → ℝ) :
    (∀ k l, seedTrialOpBallCut q (seedLinearizedChange₂ q g 0 k l) = 0) ∧
      (∀ k, seedTrialOpBallCut q (seedLinearizedChange₁ q g 0 0 0 k) = 0) ∧
        seedTrialOpBallCut q (seedLinearizedChange₀ q g 0 0 0) = 0 := by
  have h : seedTrialOpBallCut q (fun _ => 0) = 0 := by
    refine Subtype.ext ?_
    rw [coe_seedTrialOpBallCut fun z _ => contDiffAt_const]
    funext z
    exact mul_zero _
  refine ⟨fun k l => ?_, fun k => ?_, ?_⟩
  · rw [← h]
    exact congrArg _ (funext fun z => sub_self _)
  · rw [← h]
    exact congrArg _ (funext fun z => by rw [seedLinearizedChange₁]; ring)
  · rw [← h]
    exact congrArg _ (funext fun z => by rw [seedLinearizedChange₀]; ring)

end NLW

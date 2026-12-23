module

public import NLW.Acoustic.SeedTrialOpBallPart
import NLW.Acoustic.SeedTrialOpBallCutoff
import NLW.Acoustic.SeedTrialOpGlobalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of a trial field on the ball is small

Proof of Lemma 6.2 in the ball. The coefficients of `SeedTrialOpBallPart` have derivatives through
order `m` in the hyperbolic charts which are at most a fixed power of `ε⁻¹`, if the derivatives
through order `m` of the first derivatives of the trial fields are at most one. Their change with
the trial field is at most this power times a bound of the change of these derivatives.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The radial equation of the slope of the joined problem on both sides of zero. -/
theorem SeedTrialOpProfile.hasDerivAt {q : JoinedParams} {g : ℝ → ℝ} (h : SeedTrialOpProfile q g)
    (x : ℝ) (hx : x ≠ 0) : HasDerivAt (deriv g) (radialField q.α x (deriv g x)) x := by
  rw [h.slope]
  have hd : HasDerivAt q.v (deriv q.v x) x :=
    (q.slope.smooth.differentiable (by simp) x).hasDerivAt
  refine hd.congr_deriv ?_
  have key (t : ℝ) (ht : 0 < t) : deriv q.v t = radialField q.α t (q.v t) := by
    have h₁ := (q.slope.equation t ht).2.2.2.2
    have h₂ := q.coefficient_bounds t
    have h₃ : 1 - (1 + 2 * q.α) * q.v t ^ 2 ≠ 0 := by
      have h := h₂.2.1
      rw [radialA] at h
      exact fun h' => by
        rw [h', zero_div] at h
        exact lt_irrefl _ h
    rw [radialField, eq_div_iff h₃, ← h₁]
    field_simp [h₂.1.ne']
  rcases hx.lt_or_gt with h' | h'
  · have h₁ := key (-x) (neg_pos.2 h')
    have h₂ : deriv q.v (-x) = deriv q.v x := by
      have h := deriv_comp_neg q.v x
      rw [show (fun x => q.v (-x)) = fun x => -q.v x from funext fun t => q.slope.odd t] at h
      have h₃ : deriv (fun x => -q.v x) x = -deriv q.v x := deriv.fun_neg
      rw [h₃] at h
      linarith
    rw [← h₂, h₁, radialField, radialField, q.slope.odd, Real.cosh_neg, Real.sinh_neg, div_neg]
    ring
  · exact key x h'

/-- In the support of the partition function the radius is at most `ρ_+ + 1`. -/
private theorem arsinh_le (q : JoinedParams) {x : Space} (hx : 9 / 10 * q.K < q.ballKappa x) :
    Real.arsinh ‖x‖ ≤ radialXi q.α q.L (radialCut q.ε) + 1 := by
  have h := radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos
  have hK := q.K_pos
  have hA : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  rw [radialKappa, div_eq_iff hA.ne'] at h
  rw [JoinedParams.ballKappa, radialKappa, lt_div_iff₀ hA, mul_assoc, ← h] at hx
  change _ ≤ radialXi q.α q.L q.K + 1
  have h₂ : Real.exp (-2) ≤ 9 / 10 := by
    rw [Real.exp_neg]
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact (inv_anti₀ two_pos h).trans (by norm_num)
  have h₃ : Real.exp (-2 * (radialXi q.α q.L q.K + 1)) < Real.exp (-2 * Real.arsinh ‖x‖) := by
    refine lt_of_le_of_lt ?_ hx
    rw [mul_add, Real.exp_add, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  linarith [Real.exp_lt_exp.1 h₃]

/-- The derivatives through order `m` of the first derivatives of `v` along the clock and the frame, in
the chart recentered at `x`, are at most `η` (times the weight of the order) at `(θ, x)`. -/
abbrev SeedTrialOpBallJets [SeedTrialOpWeight] (q : JoinedParams) (m : ℕ) (η : ℝ) (v : Slow → ℝ)
    (θ : Angles) (x : Space) : Prop :=
  SeedTrialOpChartJets m η q.ε q.Ω stdBasis v θ x

/-- A cut function has bounded derivatives at a point if the function has bounded derivatives there
in the case `κ > 0.9 K`. -/
private theorem exists_cut_pair (m k : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ [SeedTrialOpWeight] (q : JoinedParams),
    C ≤ q.ε⁻¹ → ∀ {η : ℝ} {f g : Slow → ℝ} {F G : Ball}, 0 ≤ η →
    (F : Slow → ℝ) = (fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * f z) →
    (G : Slow → ℝ) = (fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * g z) →
    ∀ (θ : Angles) (x : Space), (9 / 10 * q.K < q.ballKappa x →
      SeedTrialOpPair m q.ε⁻¹ η k (seedBoostField x f) (seedBoostField x g) (θ, 0)) →
      SeedTrialOpPair m q.ε⁻¹ η N (seedBoostField x F) (seedBoostField x G) (θ, 0) := by
  obtain ⟨C, hC₀, hC⟩ := exists_seedTrialOpBlend_jet m
  refine ⟨1 + k + 1, seedTrialOpThreshold m + C, fun {_} q hq η f g F G hη hF hG θ x h => ?_⟩
  have ht := two_le_seedTrialOpThreshold m
  have hΛ : seedTrialOpThreshold m ≤ q.ε⁻¹ := by linarith
  have h0 : 0 ≤ q.ε⁻¹ := by linarith
  by_cases hx : 9 / 10 * q.K < q.ballKappa x
  · have hb := SeedTrialOpPair.same (η := η)
      ((hC q θ x).weighted.mono (B := q.ε⁻¹ ^ 1) (by rw [pow_one]; linarith)) h0 hη
    have hp := hb.mul (h hx) hΛ hη
    rw [hF, hG]
    exact hp
  · have hx' : q.ballKappa x < 91 / 100 * q.K := by linarith [q.K_pos]
    have hc : Continuous fun z : Slow => q.ballKappa (joinedHyperboloidBoost z.2 (-x)) :=
      q.continuous_ballKappa.comp
        ((contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp continuous_snd)
    have hz : ∀ᶠ z : Slow in 𝓝 (θ, 0),
        q.ballKappa (joinedHyperboloidBoost z.2 (-x)) < 91 / 100 * q.K := by
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      change q.ballKappa (joinedHyperboloidBoost 0 (-x)) < _
      rwa [seedLocal_boost_pole]
    have key {f : Slow → ℝ} {F : Ball}
        (hF : (F : Slow → ℝ) = fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * f z) :
        seedBoostField x F =ᶠ[𝓝 (θ, 0)] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with z hz
      rw [seedBoostField, hF]
      dsimp only
      rw [seedTrialOpBlend_eq_zero q.K_pos (le_of_lt hz), zero_mul]
    exact (SeedTrialOpPair.const (by rw [abs_zero]; positivity) h0 hη).congr (key hF) (key hG)

/-- The trial ball satisfies the assumption of nondegenerate denominators. -/
theorem eventually_seedTrialOpBallAdmissible (ℓ Ω₀ : ℝ) (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ v : Slow → ℝ, ContDiff ℝ ∞ v →
        (∀ (θ : Angles) (x : Space), 9 / 10 * q.K < q.ballKappa x → SeedTrialOpBallJets q 0 1 v θ x) →
          SeedTrialOpBallAdmissible q g v := by
  filter_upwards [eventually_seedTrialOpBallGap ℓ Ω₀ hℓ] with ε h p hp hpε q hε hq hα hΩ g hg v hv
    hj z hz
  have hx := arsinh_le q hz
  subst hε
  have h' := h p hp hpε
  rw [← hα, ← hq] at h'
  exact h' g hg.smooth hg.even hg.hasDerivAt _ q.Ω hΩ v (hv.of_le (by simp)) z.1 z.2 hx
    (hj z.1 z.2 hz)

/-- Proof of Lemma 6.2 in the ball: the operator of a trial field on the ball and its damping term.
The exponent `N` depends only on `m`. For all small `ε`, every admissible exponent `p`, and smooth
trial fields `v, w` with nondegenerate denominators the coefficients are smooth functions on the
ball. At a point at which the derivatives through order `m` of the first derivatives of `v` and `w`
are at most one and those of `v - w` are at most `η` (for a general weight, times the weight of the
order), the derivatives of the coefficients through order `m` are at most `ε ^ (-N)`, and those of
their change are at most `ε ^ (-N) * η`. The bounds on the fields are needed only at points with `κ
> 0.9 K`. For `w = 0` the coefficients of `E` vanish, so those for `v` are at most `ε ^ (-N) * η`.
-/
theorem exists_seedTrialOpBallE_pair (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ v w : Slow → ℝ, ContDiff ℝ ∞ v → ContDiff ℝ ∞ w →
        SeedTrialOpBallAdmissible q g v → SeedTrialOpBallAdmissible q g w →
        ∀ [SeedTrialOpWeight] (θ : Angles) (x : Space) (η : ℝ), 0 ≤ η → (9 / 10 * q.K < q.ballKappa x →
          SeedTrialOpBallJets q m 1 v θ x ∧ SeedTrialOpBallJets q m 1 w θ x ∧
            SeedTrialOpBallJets q m η (v - w) θ x) →
          (∀ k l, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedTrialOpBallE₂ q g v k l))
            (seedBoostField x (seedTrialOpBallE₂ q g w k l)) (θ, 0)) ∧
          (∀ k, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedTrialOpBallE₁ q g v k))
            (seedBoostField x (seedTrialOpBallE₁ q g w k)) (θ, 0)) ∧
          ∀ k, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedTrialOpBallD₁ q g v k))
            (seedBoostField x (seedTrialOpBallD₁ q g w k)) (θ, 0) := by
  obtain ⟨N₁, h₁⟩ := exists_seedTrialOpBallCoeff_pair m
  obtain ⟨N₂, h₂⟩ := exists_seedTrialOpBallDamping_pair m
  obtain ⟨N₃, C₃, h₃⟩ := exists_cut_pair m (N₁ + N₁ + 1)
  obtain ⟨N₄, C₄, h₄⟩ := exists_cut_pair m N₂
  refine ⟨N₃ + N₄, fun ℓ Ω₀ hℓ => ?_⟩
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, hinf.eventually_ge_atTop C₃, hinf.eventually_ge_atTop C₄,
    hinf.eventually_ge_atTop 2] with
    ε h₁ h₂ hC₃ hC₄ h2 p hp hpε q hε hq hα hΩ g hg v w hv hw hav haw _ θ x η hη hj
  subst hε
  have h₁ := h₁ p hp hpε
  have h₂ := h₂ p hp hpε
  rw [← hα, ← hq] at h₁ h₂
  have hle : ContDiff ℝ (m + 1 : ℕ) v ∧ ContDiff ℝ (m + 1 : ℕ) w :=
    ⟨hv.of_le (cast_le_infty _), hw.of_le (cast_le_infty _)⟩
  have hc (hx : 9 / 10 * q.K < q.ballKappa x) :=
    h₁ g hg.smooth hg.even hg.hasDerivAt stdBasis q.Ω hΩ v w hle.1 hle.2 θ x (arsinh_le q hx)
      (hj hx).1 (hj hx).2.1 η (hj hx).2.2
  have hc₀ (hx : 9 / 10 * q.K < q.ballKappa x) :=
    h₁ g hg.smooth hg.even hg.hasDerivAt stdBasis q.Ω hΩ 0 0 contDiff_const contDiff_const θ x
      (arsinh_le q hx) (.zero m zero_le_one _ _ _ _ _) (.zero m zero_le_one _ _ _ _ _) η (by
        rw [sub_self]
        exact .zero m hη _ _ _ _ _)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith
  refine ⟨fun k l => ?_, fun k => ?_, fun k => ?_⟩
  · exact (h₃ q hC₃ hη (coe_seedTrialOpBallE₂ hg hv hav k l) (coe_seedTrialOpBallE₂ hg hw haw k l) θ x
      fun hx => ((hc hx).1 k l).sub ((hc₀ hx).1 k l) h2 hη).mono h1 hη (by omega)
  · exact (h₃ q hC₃ hη (coe_seedTrialOpBallE₁ hg hv hav k) (coe_seedTrialOpBallE₁ hg hw haw k) θ x
      fun hx => ((hc hx).2 k).sub ((hc₀ hx).2 k) h2 hη).mono h1 hη (by omega)
  · exact (h₄ q hC₄ hη (coe_seedTrialOpBallD₁ hg hv hav k) (coe_seedTrialOpBallD₁ hg hw haw k) θ x
      fun hx => h₂ g hg.smooth hg.even hg.hasDerivAt stdBasis q.Ω hΩ v w hle.1 hle.2 θ x
        (arsinh_le q hx) (hj hx).1 (hj hx).2.1 η (hj hx).2.2 k).mono h1 hη (by omega)

end NLW

module

public import NLW.Acoustic.OuterDampingLevelAssembly
public import NLW.Acoustic.BaseFamilySeedEstLocal

import NLW.Acoustic.VanishCloseSlopeCharts
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The jets of all orders of the fields of the trial ball

The contraction in the proof of Proposition 6.1. The fields of the trial ball are limits of smooth
fields in the norm of the slots. A linear readout with `k` continuous derivatives is considered,
whose values are bounded by the slots. By the Banach–Steinhaus theorem, applied to difference
quotients, every derivative of order at most `k` at a fixed point is then a continuous function of
the slots. So bounds of these derivatives pass from the smooth fields to the fields of the trial
ball. No bound of the derivatives of the readout by the slots is assumed.

* `continuous_raySeedJets_iteratedFDeriv`: the continuity of the derivatives.
* `raySeedJets_hyperbolicJet_le_of_mem_ball`: the bound for the trial ball.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- **Derivatives of a linear family of functions.** Let `T` be a linear map from a Banach space to
the functions on a normed space, such that all functions `T u` are of class `C^k` and all values
`T u z` are continuous in `u`. Then for `i ≤ k` the derivative of order `i` of `T u` at a point,
applied to `i` vectors, is continuous in `u`. -/
theorem continuous_raySeedJets_iteratedFDeriv {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] (T : M →ₗ[ℝ] (X → ℝ)) {k : ℕ}
    (hT : ∀ u, ContDiff ℝ k (T u)) (hc : ∀ z, Continuous fun u ↦ T u z) {i : ℕ} (hi : i ≤ k) (z : X)
    (v : Fin i → X) : Continuous fun u ↦ iteratedFDeriv ℝ i (T u) z v := by
  induction i generalizing z with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hc z
  | succ i ih =>
    have hi' : i ≤ k := (Nat.le_succ i).trans hi
    have hik : ((i : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast hi'
    -- The derivatives of order `i` as continuous linear functionals.
    let L (z : X) : M →L[ℝ] ℝ :=
      { toFun := fun u ↦ iteratedFDeriv ℝ i (T u) z (Fin.tail v)
        map_add' := fun a b ↦ by
          have h : iteratedFDeriv ℝ i (T a + T b) z = _ :=
            iteratedFDeriv_add_apply ((hT a).of_le hik).contDiffAt ((hT b).of_le hik).contDiffAt
          rw [map_add, h]
          rfl
        map_smul' := fun r a ↦ by
          have h : iteratedFDeriv ℝ i (r • T a) z = _ :=
            iteratedFDeriv_const_smul_apply ((hT a).of_le hik).contDiffAt
          rw [map_smul, h]
          rfl
        cont := ih hi' z (Fin.tail v) }
    let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hh (n : ℕ) : h n ≠ 0 := (one_div_pos.mpr (by positivity)).ne'
    have hh₀ : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hh⟩
    have hlim : Tendsto (fun n u ↦ ((h n)⁻¹ • (L (z + h n • v 0) - L z)) u) atTop
        (𝓝 fun u ↦ iteratedFDeriv ℝ (i + 1) (T u) z v) := by
      refine tendsto_pi_nhds.mpr fun u ↦ ?_
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i (T u)) z :=
        ((hT u).differentiable_iteratedFDeriv (by exact_mod_cast hi)) z
      have h₁ : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ i (T u) (z + t • v 0))
          (fderiv ℝ (iteratedFDeriv ℝ i (T u)) z (v 0)) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ z + t • v 0) (v 0) 0 :=
          (((hasDerivAt_id' (0 : ℝ)).smul_const (v 0)).const_add z).congr_deriv (one_smul ℝ _)
        have hd' : HasFDerivAt (iteratedFDeriv ℝ i (T u)) (fderiv ℝ (iteratedFDeriv ℝ i (T u)) z)
            (z + (0 : ℝ) • v 0) := by
          rw [zero_smul, add_zero]
          exact hd.hasFDerivAt
        exact hd'.comp_hasDerivAt 0 hl
      have h₂ := (hasDerivAt_iff_tendsto_slope.mp h₁).comp hh₀
      have h₃ := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ X) ℝ
        (Fin.tail v)).continuous.tendsto _).comp h₂
      refine h₃.congr fun n ↦ ?_
      change (slope (fun t : ℝ ↦ iteratedFDeriv ℝ i (T u) (z + t • v 0)) 0 (h n)) (Fin.tail v) =
        (h n)⁻¹ • (iteratedFDeriv ℝ i (T u) (z + h n • v 0) (Fin.tail v) -
          iteratedFDeriv ℝ i (T u) z (Fin.tail v))
      rw [slope_def_module, sub_zero, zero_smul, add_zero]
      rfl
    exact (continuousLinearMapOfTendsto _ hlim).continuous

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- **The jets of order at most `k` of the trial fields at a point `(θ, x)`** (the contraction in
the proof of Proposition 6.1). The linear readout `rd` of the complete space of intermediate slots
has `k` continuous derivatives, its values are bounded by the slots with any constant `C`, and it is
the function `val v` of a smooth field `v` for `|x| ≤ ρ`. If at a point with `|x| < ρ` the
derivative of order `i ≤ k`, in the hyperbolic chart centered at `x`, of the function of every
smooth field is bounded by `D` times the localized norm of one center, that of the field of every
element of the trial ball is at most `D` times the radius of the ball. -/
theorem raySeedJets_hyperbolicJet_le_of_mem_ball [CompleteSpace M]
    {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
    {rd : M →ₗ[ℝ] (Torus × Space → ℝ)} {val : V →ₗ[ℝ] (Torus × Space → ℝ)} {C D ρ : ℝ} (hD : 0 ≤ D)
    {k : ℕ} (hreg : ∀ u, ContDiff ℝ k (graphTrialSeedLift (rd u)))
    (hbound : ∀ u z, |graphTrialSeedLift (rd u) z| ≤ C * ‖u‖)
    (hval : ∀ v, ∀ z : Slow, ‖z.2‖ ≤ ρ →
      graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z)
    {θ : Angles} {x : Space} (hx : ‖x‖ < ρ) {i₀ : I} {i : ℕ} (hi : i ≤ k)
    (hcore : ∀ v, ‖seedHyperbolicJet i (graphTrialSeedLift (val v)) θ x‖ ≤
      D * seedJoinedCenterNorm f.weight i₀ (jet v))
    {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) :
    ‖seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid u))) θ x‖ ≤ D * f.radius := by
  let T : M →ₗ[ℝ] (Slow → ℝ) :=
    { toFun := fun u ↦ seedBoostField x (graphTrialSeedLift (rd u))
      map_add' := fun a b ↦ by
        funext z
        simp only [seedBoostField, graphTrialSeedLift, map_add, Pi.add_apply]
      map_smul' := fun r a ↦ by
        funext z
        simp only [seedBoostField, graphTrialSeedLift, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hT (u : M) : ContDiff ℝ k (T u) := contDiff_seedBoostField x (by simp) (hreg u)
  have hTc (z : Slow) : Continuous fun u ↦ T u z :=
    (LinearMap.mkContinuous ((LinearMap.proj z).comp T) C fun u ↦ hbound u _).continuous
  obtain ⟨s, hsm, hlim⟩ :=
    mem_closure_iff_seq_limit.mp (show u ∈ closure (Set.range jet) from hu.1)
  choose v hv using hsm
  have hjet : Tendsto (fun n ↦ jet (v n)) atTop (𝓝 u) := by simpa only [hv] using hlim
  -- The jets of the smooth fields.
  have hsmooth (w : V) : ‖seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid (jet w)))) θ x‖ ≤
      D * seedJoinedCenterNorm f.weight i₀ (jet w) := by
    refine le_of_eq_of_le ?_ (hcore w)
    have hev : seedBoostField x (graphTrialSeedLift (rd (f.mid (jet w)))) =ᶠ[𝓝 (θ, (0 : Space))]
        seedBoostField x (graphTrialSeedLift (val w)) := by
      have hc : Continuous fun z : Slow ↦ ‖joinedHyperboloidBoost z.2 (-x)‖ :=
        ((contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp continuous_snd).norm
      have h₀ : ‖joinedHyperboloidBoost ((θ, (0 : Space)) : Slow).2 (-x)‖ < ρ := by
        rwa [joinedHyperboloidBoost_zero_neg]
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with z hz
      exact hval w (z.1, joinedHyperboloidBoost z.2 (-x)) hz.le
    rw [seedHyperbolicJet, seedHyperbolicJet, (hev.iteratedFDeriv ℝ i).eq_of_nhds]
  have hr : 0 ≤ D * f.radius := mul_nonneg hD f.radius_pos.le
  refine ContinuousMultilinearMap.opNorm_le_bound hr fun m ↦ ?_
  -- The limit.
  have hcont := continuous_raySeedJets_iteratedFDeriv T hT hTc hi (θ, (0 : Space)) m
  have h₁ : Tendsto (fun n ↦ ‖iteratedFDeriv ℝ i (T (f.mid (jet (v n)))) (θ, (0 : Space)) m‖) atTop
      (𝓝 ‖iteratedFDeriv ℝ i (T (f.mid u)) (θ, (0 : Space)) m‖) :=
    ((hcont.comp f.mid.continuous).norm.tendsto u).comp hjet
  have h₂ : Tendsto (fun n ↦ D * seedJoinedCenterNorm f.weight i₀ (jet (v n)) * ∏ j, ‖m j‖) atTop
      (𝓝 (D * seedJoinedCenterNorm f.weight i₀ u * ∏ j, ‖m j‖)) :=
    (((continuous_seedJoinedCenterNorm f.weight i₀).tendsto u).comp hjet |>.const_mul D).mul_const _
  have h₃ := le_of_tendsto_of_tendsto' h₁ h₂ fun n ↦ (ContinuousMultilinearMap.le_opNorm
    (seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid (jet (v n))))) θ x) m).trans
      (mul_le_mul_of_nonneg_right (hsmooth (v n)) (Finset.prod_nonneg fun j _ ↦ norm_nonneg _))
  exact h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu.2 i₀) hD)
    (Finset.prod_nonneg fun j _ ↦ norm_nonneg _))

end NLW

module

public import NLW.Acoustic.OuterDampingLevelAssembly
public import NLW.Acoustic.VanishCloseSlopeCharts

import NLW.Acoustic.BaseFamilySeedEstLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The jets of the trial fields in the regular hyperbolic charts

The contraction in the proof of Proposition 6.1. A field of the trial ball of the solver is a limit
of smooth joined fields. A readout of the intermediate slots with bounded derivatives is continuous,
so a pointwise bound of the jets of smooth fields by the localized norm of one center passes to the
fields of the trial ball, whose localized norms are at most the radius of the ball.

* `exists_raySeed_hyperbolicJet_le`: continuity of the jets at one point.
* `raySeed_hyperbolicJet_le_of_mem_ball`: the bound on the trial ball.
* `raySeed_ballChart_bounds`: the jets in the form used along the rays.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- The derivatives of order at most two in the chart recentered at a fixed point are bounded by the
derivatives in the fixed coordinates. The constant depends on the point. -/
private theorem exists_boost_bound (θ : Angles) (x : Space) : ∃ D ≥ (1 : ℝ), ∀ f : Slow → ℝ,
    ContDiff ℝ 2 f → ∀ {A : ℝ}, (∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      ∀ i ≤ 2, ‖seedHyperbolicJet i f θ x‖ ≤ 2 * A * D ^ 2 := by
  let B : Slow → Slow := fun w ↦ (w.1, joinedHyperboloidBoost w.2 (-x))
  have hB : ContDiff ℝ ∞ B :=
    contDiff_fst.prodMk ((contDiff_joinedHyperboloidBoost_fixed (-x)).comp contDiff_snd)
  let D : ℝ := 1 + ‖iteratedFDeriv ℝ 1 B (θ, 0)‖ + ‖iteratedFDeriv ℝ 2 B (θ, 0)‖
  have h₁ := norm_nonneg (iteratedFDeriv ℝ 1 B (θ, 0))
  have h₂ := norm_nonneg (iteratedFDeriv ℝ 2 B (θ, 0))
  have hD : 1 ≤ D := by linarith only [h₁, h₂]
  refine ⟨D, hD, fun f hf A hA i hi ↦ ?_⟩
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) (θ, 0))
  have h := norm_iteratedFDeriv_comp_le (g := f) (f := B) (n := i) hf (hB.of_le (by simp))
    (by exact_mod_cast hi) (θ, 0) (C := A) (D := D) (fun k hk ↦ hA k (hk.trans hi) _)
    (fun k hk hki ↦ by
      refine le_trans ?_ (le_self_pow₀ hD (by omega))
      have hk₂ : k = 1 ∨ k = 2 := by omega
      rcases hk₂ with rfl | rfl
      · linarith only [h₂]
      · linarith only [h₁])
  refine h.trans ?_
  have hf₂ : ((i.factorial : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hi
  calc _ ≤ 2 * A * D ^ i := by gcongr
    _ ≤ 2 * A * D ^ 2 := by gcongr

/-- The jets of a bounded readout at one point are bounded by the slots. -/
theorem exists_raySeed_hyperbolicJet_le {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (rd : M →ₗ[ℝ] (Torus × Space → ℝ)) {C : ℝ}
    (hreg : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u)))
    (hbound : ∀ u, ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    (θ : Angles) (x : Space) : ∃ C' : ℝ, ∀ u, ∀ i ≤ 2,
      ‖seedHyperbolicJet i (graphTrialSeedLift (rd u)) θ x‖ ≤ C' * ‖u‖ := by
  obtain ⟨D, -, h⟩ := exists_boost_bound θ x
  refine ⟨2 * C * D ^ 2, fun u i hi ↦ (h _ (hreg u) (hbound u) i hi).trans_eq (by ring)⟩

/-- The jets are additive. -/
private theorem raySeed_jet_sub {f g : Slow → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (θ : Angles) (x : Space) {i : ℕ} (hi : i ≤ 2) :
    seedHyperbolicJet i (fun z ↦ f z - g z) θ x =
      seedHyperbolicJet i f θ x - seedHyperbolicJet i g θ x := by
  have h₁ := (contDiff_seedBoostField x (by simp) hf).of_le (m := i) (by exact_mod_cast hi)
  have h₂ := (contDiff_seedBoostField x (by simp) hg).of_le (m := i) (by exact_mod_cast hi)
  exact congrFun (iteratedFDeriv_sub h₁ h₂) (θ, 0)

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- The contraction in the proof of Proposition 6.1: the jets of the trial fields at a point `(θ,
x)`. The readout `rd` has two continuous derivatives, bounded by the slots with any constant `C`,
and it is the function `val v` of a smooth field `v` for `|x| ≤ ρ`. If at a point with `|x| < ρ` the
jets of order at most two of all smooth fields are bounded by `D` times the localized norm of one
center, those of the fields of the trial ball are at most `D` times its radius. -/
theorem raySeed_hyperbolicJet_le_of_mem_ball {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
    {rd : M →ₗ[ℝ] (Torus × Space → ℝ)} {val : V →ₗ[ℝ] (Torus × Space → ℝ)} {C D ρ : ℝ} (hD : 0 ≤ D)
    (hreg : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u)))
    (hbound : ∀ u, ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    (hval : ∀ v, ∀ z : Slow, ‖z.2‖ ≤ ρ →
      graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z)
    {θ : Angles} {x : Space} (hx : ‖x‖ < ρ) {i₀ : I}
    (hcore : ∀ v, ∀ i ≤ 2, ‖seedHyperbolicJet i (graphTrialSeedLift (val v)) θ x‖ ≤
      D * seedJoinedCenterNorm f.weight i₀ (jet v))
    {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) {i : ℕ} (hi : i ≤ 2) :
    ‖seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid u))) θ x‖ ≤ D * f.radius := by
  obtain ⟨C', hC'⟩ := exists_raySeed_hyperbolicJet_le rd hreg hbound θ x
  obtain ⟨s, hsm, hlim⟩ :=
    mem_closure_iff_seq_limit.mp (show u ∈ closure (Set.range jet) from hu.1)
  choose v hv using hsm
  have hjet : Tendsto (fun k ↦ jet (v k)) atTop (𝓝 u) := by simpa only [hv] using hlim
  -- The jets of the smooth fields.
  have hsmooth (w : V) : ‖seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid (jet w)))) θ x‖ ≤
      D * seedJoinedCenterNorm f.weight i₀ (jet w) := by
    refine le_of_eq_of_le ?_ (hcore w i hi)
    have hev : seedBoostField x (graphTrialSeedLift (rd (f.mid (jet w)))) =ᶠ[𝓝 (θ, (0 : Space))]
        seedBoostField x (graphTrialSeedLift (val w)) := by
      have hc : Continuous fun z : Slow ↦ ‖joinedHyperboloidBoost z.2 (-x)‖ :=
        ((contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp continuous_snd).norm
      have h₀ : ‖joinedHyperboloidBoost ((θ, (0 : Space)) : Slow).2 (-x)‖ < ρ := by
        rwa [joinedHyperboloidBoost_zero_neg]
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with z hz
      exact hval w (z.1, joinedHyperboloidBoost z.2 (-x)) hz.le
    rw [seedHyperbolicJet, seedHyperbolicJet, (hev.iteratedFDeriv ℝ i).eq_of_nhds]
  -- The limit.
  have hle (k : ℕ) : ‖seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid u))) θ x‖ ≤
      C' * ‖f.mid u - f.mid (jet (v k))‖ + D * seedJoinedCenterNorm f.weight i₀ (jet (v k)) := by
    have h₁ : graphTrialSeedLift (rd (f.mid u - f.mid (jet (v k)))) = fun z ↦
        graphTrialSeedLift (rd (f.mid u)) z - graphTrialSeedLift (rd (f.mid (jet (v k)))) z := by
      funext z
      simp only [graphTrialSeedLift, map_sub, Pi.sub_apply]
    have h₂ := hC' (f.mid u - f.mid (jet (v k))) i hi
    rw [h₁, raySeed_jet_sub (hreg _) (hreg _) θ x hi] at h₂
    have h₃ := norm_sub_norm_le (seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid u))) θ x)
      (seedHyperbolicJet i (graphTrialSeedLift (rd (f.mid (jet (v k))))) θ x)
    linarith only [h₂, h₃, hsmooth (v k)]
  have ht₁ : Tendsto (fun k ↦ C' * ‖f.mid u - f.mid (jet (v k))‖) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := f.mid u)).sub
      ((f.mid.continuous.tendsto u).comp hjet)).norm.const_mul C'
    simpa only [sub_self, norm_zero, mul_zero, Function.comp_def] using h
  have ht₂ : Tendsto (fun k ↦ D * seedJoinedCenterNorm f.weight i₀ (jet (v k))) atTop
      (𝓝 (D * seedJoinedCenterNorm f.weight i₀ u)) :=
    (((continuous_seedJoinedCenterNorm f.weight i₀).tendsto u).comp hjet).const_mul D
  have h := ge_of_tendsto' (ht₁.add ht₂) hle
  rw [zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hu.2 i₀) hD)

/-- The derivatives of the function `seedBallChart` at the center of the chart are those of the
chart recentered at `x`. -/
theorem raySeed_ballChart_jets {φ : Slow → ℝ} (hφ : ContDiff ℝ 2 φ) {θ : Angles} {x : Space} {σ : ℝ}
    (h : ∀ i ≤ 2, ‖seedHyperbolicJet i φ θ x‖ ≤ σ) :
    ContDiffAt ℝ 2 (seedBallChart φ θ x) 0 ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (seedBallChart φ θ x) 0‖ ≤ σ := by
  have hF : seedBallChart φ θ x = fun q : Slow ↦ seedBoostField x φ ((θ, (0 : Space)) + q) := by
    funext q
    change φ (θ + q.1, joinedHyperboloidBoost q.2 (-x)) =
      φ (θ + q.1, joinedHyperboloidBoost (0 + q.2) (-x))
    rw [zero_add]
  rw [hF]
  refine ⟨((contDiff_seedBoostField x (by simp) hφ).comp
    (contDiff_const.add contDiff_id)).contDiffAt, fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_comp_add_left, add_zero]
  exact h i hi

/-- The jets of order at most two of a field in the chart centered at `x`, in the form used along
the rays: the value, the first and the second derivative of `seedBallChart`. -/
theorem raySeed_ballChart_bounds {φ : Slow → ℝ} (hφ : ContDiff ℝ 2 φ) {θ : Angles} {x : Space}
    {σ : ℝ} (h : ∀ i ≤ 2, ‖seedHyperbolicJet i φ θ x‖ ≤ σ) :
    let F := seedBallChart φ θ x
    |φ (θ, x)| ≤ σ ∧ ContDiffAt ℝ 2 φ (θ, x) ∧ ‖fderiv ℝ F 0‖ ≤ σ ∧
      ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ σ := by
  intro F
  have hjet := (raySeed_ballChart_jets hφ h).2
  refine ⟨?_, hφ.contDiffAt, ?_, ?_⟩
  · have h₀ := hjet 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h₀
    have h₁ : seedBallChart φ θ x 0 = φ (θ, x) := by
      change φ (θ + (0 : Slow).1, joinedHyperboloidBoost (0 : Slow).2 (-x)) = _
      rw [Prod.fst_zero, Prod.snd_zero, add_zero, joinedHyperboloidBoost_zero_neg]
    rw [h₁] at h₀
    exact h₀
  · rw [← norm_iteratedFDeriv_one]
    exact hjet 1 (by norm_num)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hjet 2 le_rfl

end NLW

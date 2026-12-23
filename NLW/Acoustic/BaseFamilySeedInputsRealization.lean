module

public import NLW.Acoustic.BaseFamilySeedInputsLimit
import Mathlib.Tactic.Positivity

/-! # The trial segment on the ball and the limits of a linear readout

Section 6.1. Two facts are used to pass from the slots of the solver to the equation of the seed.
The segment between the first jets of the background and of the perturbed graph on the ball stays in
the domain where the equation is nondegenerate. A linear readout with two derivatives bounded by the
norm converges with two derivatives along convergent slot vectors. The region of the hyperboloid
above a null height is defined here. The equation of the seed is not proved in this module.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

section Segment

variable {α ε : ℝ} {Ω : Angles} {g : ℝ → ℝ} {f : Slow → ℝ}

/-- Section 6.1: the interior trial segment stays nondegenerate. Assume `0 < α`, `0 < ε`, `0 ≤ B`,
`ε B ≤ 1 / 3`, `α ε B ≤ 1`, a smooth even `g` and a field `f` of class `C²`. At the point `z` assume
`α ≤ 1 - |∇g|²` for the hyperbolic gradient of the reference height, and the bound `B` for the
hyperbolic gradient and for the time derivative of the orbit of `f`. Then for `0 ≤ t ≤ 1` the first
jet of the reference height plus `t α ε / 2` times the first jet of the orbit has nonzero slope and
nonzero spacelike factor. -/
theorem seedInputsBall_segment {B : ℝ} (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B)
    (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (hf : ContDiff ℝ 2 f) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {z : Slow} (hgap : α ≤ 1 -
      ‖hyperboloidDualVector z.2 (gradient (hyperboloidReferenceHeight g) z.2)‖ ^ 2)
    (hgrad : ‖hyperboloidDualVector z.2
      (gradient (fun w ↦ seedInputsOrbit ε Ω f z.1 (0, w)) z.2)‖ ≤ B)
    (htime : |fderiv ℝ (seedInputsOrbit ε Ω f z.1) (0, z.2) (1, 0)| ≤ B) :
    (acousticInteriorCartesianFirst b
        (fun q : ST ↦ hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2) := by
  let w : ST := (0, z.2)
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
  let corr := seedInputsOrbit ε Ω f z.1
  have hcorr : ContDiffAt ℝ 2 corr w := (contDiff_seedInputsOrbit hf z.1).contDiffAt
  have hgb : ContDiffAt ℝ 2 (hyperboloidReferenceHeight g) z.2 :=
    ((contDiff_hyperboloidReferenceHeight hg hge).of_le (by simp)).contDiffAt
  have hg₀ : ContDiffAt ℝ 2 g₀ w := hgb.fun_comp w contDiffAt_snd
  let p := acousticInteriorCartesianFirst b g₀ w
  let v := acousticInteriorCartesianFirst b corr w
  have hw : 1 ≤ seedSlope p := by
    have hD := (hgb.differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
    simp only [p, seedSlope, acousticInteriorCartesianFirst,
      show fderiv ℝ g₀ w = _ from hD.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', map_zero, add_zero, le_refl]
  have hW : 1 * α ≤ seedSpacelike p := by
    rw [one_mul]
    exact (seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hg₀.differentiableAt (by simp))).symm ▸ hgap
  have hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2 := by
    have hh := seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hcorr.differentiableAt (by simp))
    change 1 - (∑ i, v.2 i ^ 2) =
      1 - ‖hyperboloidDualVector z.2 (gradient (fun w ↦ corr (0, w)) z.2)‖ ^ 2 at hh
    rw [sub_right_inj] at hh
    rw [hh]
    exact (sq_le_sq₀ (norm_nonneg _) hB).2 hgrad
  obtain ⟨hbw, hbW⟩ := seed_segment_budgets_of_radial hα.le hε.le hB (le_refl (1 * α)) hsmall
    (le_min hbudget (hbudget.trans (by norm_num)))
  intro t ht
  obtain ⟨hs, hS⟩ := seed_segment_denominator_lower_bounds hw hW (by positivity) hB htime hv
    hbw hbW ht
  exact ⟨((half_pos (mul_pos zero_lt_one hα)).trans_le hS).ne',
    ((half_pos zero_lt_one).trans_le hs).ne'⟩

end Segment

section Closure

private theorem tendsto_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] {s : ℕ → E} {a : E}
    {c : ℕ → ℝ} (h : ∀ k, ‖s k - a‖ ≤ c k) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) h hc)

/-- Let `rd` be a linear readout whose lifts are of class `C²` with the derivatives
of order at most two bounded by `C ‖u‖` at every point. Along a convergent sequence
of vectors the first and the second derivatives of the lifts converge at each
point. -/
theorem seedInputs_readout_tendsto {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L₁ L₂ C : ℝ} (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    (hreg : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u)))
    (hbound : ∀ u, ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    {s : ℕ → W} {u : W} (h : Tendsto s atTop (𝓝 u)) (z : Slow) :
    Tendsto (fun k ↦ fderiv ℝ (graphTrialSeedLift (rd (s k))) z) atTop
        (𝓝 (fderiv ℝ (graphTrialSeedLift (rd u)) z)) ∧
      Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (graphTrialSeedLift (rd (s k)))) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (graphTrialSeedLift (rd u))) z)) := by
  have hz : Tendsto (fun k ↦ C * ‖s k - u‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul C
  have he (k : ℕ) : graphTrialSeedLift (rd (s k - u)) = fun q ↦
      graphTrialSeedLift (rd (s k)) q - graphTrialSeedLift (rd u) q := by
    funext q
    simp only [graphTrialSeedLift, map_sub, Pi.sub_apply]
  have hd (w : W) : Differentiable ℝ (graphTrialSeedLift (rd w)) :=
    (hreg w).differentiable (by simp)
  have hd2 (w : W) : Differentiable ℝ (fderiv ℝ (graphTrialSeedLift (rd w))) :=
    ((hreg w).fderiv_right (m := 1) le_rfl).differentiable (by simp)
  have e1 (k : ℕ) : fderiv ℝ (graphTrialSeedLift (rd (s k - u))) = fun q ↦
      fderiv ℝ (graphTrialSeedLift (rd (s k))) q - fderiv ℝ (graphTrialSeedLift (rd u)) q := by
    funext q
    rw [he, fderiv_fun_sub (hd _ q) (hd _ q)]
  constructor
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hz)
    have hb := hbound (s k - u) 1 one_le_two z
    rwa [norm_iteratedFDeriv_one, e1] at hb
  · refine tendsto_of_norm_sub_le (E := Slow →L[ℝ] Slow →L[ℝ] ℝ) (fun k ↦ ?_) hz
    have hb := hbound (s k - u) 2 le_rfl z
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, e1,
      fderiv_fun_sub (hd2 _ z) (hd2 _ z)] at hb

end Closure

/-- The angles and the points `x ≠ 0` of the hyperboloid with `‖x‖ < sinh ξ(low)`,
that is, off the axis and above the null height `low`. -/
@[expose] def seedInputsRegion (α L low : ℝ) : Set Slow :=
  {z | z.2 ≠ 0 ∧ ‖z.2‖ < Real.sinh (radialXi α L low)}

/-- The region above a null height is open. -/
theorem isOpen_seedInputsRegion (α L low : ℝ) : IsOpen (seedInputsRegion α L low) :=
  (isOpen_ne.preimage continuous_snd).inter (isOpen_lt continuous_snd.norm continuous_const)

end NLW

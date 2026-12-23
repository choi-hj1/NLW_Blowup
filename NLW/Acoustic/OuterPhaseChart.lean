module

public import NLW.Acoustic.VanishCloseSlopeCharts
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change from the hyperbolic chart to the outer chart

Proposition 6.1 measures derivatives in the hyperbolic metric for `κ ≥ K` and in `κ` and the metric
of `S_J` for `κ ≤ K`. In the hyperbolic chart centered at a point `S u` with `|u| = 1`, `S ≥ 1`, the
height `κ` divided by its value at the center and the direction in the gnomonic chart at `u`,
multiplied by `S`, are functions of the chart variable and of the parameters `√(1 + S²) / S ∈ [1,
2]`, `1 / S ∈ [0, 1]` and `u`. This file defines these functions and proves that their first and
second derivatives at the center are bounded uniformly for parameters in this compact set, hence
independently of `S`. The identification with the height and the direction is made in
`OuterPhaseCollar`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Par" => ℝ × ℝ × Space

/-- The ratio of the null height at the point `q` of the chart to the height at the center. -/
@[expose] def outerPhaseHeightRatio (p : Par) (q : Space) : ℝ :=
  ((1 + p.1) / (Real.sqrt ((Real.sqrt (1 + ‖q‖ ^ 2) + p.1 * ⟪q, p.2.2⟫_ℝ) ^ 2 +
    p.2.1 ^ 2 * (‖q‖ ^ 2 - ⟪q, p.2.2⟫_ℝ ^ 2)) + p.1 * Real.sqrt (1 + ‖q‖ ^ 2) + ⟪q, p.2.2⟫_ℝ)) ^ 2

/-- The direction at the point `q` of the chart in the gnomonic chart at the center, times `S`. -/
@[expose] def outerPhaseDirection (p : Par) (q : Space) : Space :=
  (Real.sqrt (1 + ‖q‖ ^ 2) + p.1 * ⟪q, p.2.2⟫_ℝ)⁻¹ • (q - ⟪q, p.2.2⟫_ℝ • p.2.2)

theorem outerPhaseHeightRatio_zero {p : Par} (hp : 0 ≤ p.1) : outerPhaseHeightRatio p 0 = 1 := by
  have h : 1 + p.1 ≠ 0 := by linarith only [hp]
  simp [outerPhaseHeightRatio, h]

theorem outerPhaseDirection_zero (p : Par) : outerPhaseDirection p 0 = 0 := by
  simp [outerPhaseDirection]

/-- The compact set of parameters. -/
private def params : Set Par := Icc (1 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Space) 1)

private theorem contDiffAt_joint {p : Par} (hp : p ∈ params) :
    ContDiffAt ℝ ∞ (fun x : Par × Space ↦ (outerPhaseHeightRatio x.1 x.2, outerPhaseDirection x.1 x.2))
      (p, 0) := by
  have h₁ : 1 ≤ p.1 := hp.1.1
  have hq : ContDiff ℝ ∞ (fun x : Par × Space ↦ x.2) := contDiff_snd
  have ht : ContDiff ℝ ∞ (fun x : Par × Space ↦ Real.sqrt (1 + ‖x.2‖ ^ 2)) :=
    (contDiff_const.add (hq.norm_sq ℝ)).sqrt fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x.2‖ ^ 2).ne'
  have hl : ContDiff ℝ ∞ (fun x : Par × Space ↦ ⟪x.2, x.1.2.2⟫_ℝ) :=
    hq.inner ℝ contDiff_fst.snd.snd
  have hm : ContDiff ℝ ∞ (fun x : Par × Space ↦ Real.sqrt (1 + ‖x.2‖ ^ 2) + x.1.1 * ⟪x.2, x.1.2.2⟫_ℝ) :=
    ht.add (contDiff_fst.fst.mul hl)
  have hs : ContDiffAt ℝ ∞ (fun x : Par × Space ↦
      Real.sqrt ((Real.sqrt (1 + ‖x.2‖ ^ 2) + x.1.1 * ⟪x.2, x.1.2.2⟫_ℝ) ^ 2 +
        x.1.2.1 ^ 2 * (‖x.2‖ ^ 2 - ⟪x.2, x.1.2.2⟫_ℝ ^ 2))) (p, 0) :=
    ((hm.pow 2).add ((contDiff_fst.snd.fst.pow 2).mul
      ((hq.norm_sq ℝ).sub (hl.pow 2)))).contDiffAt.sqrt (by simp)
  refine ContDiffAt.prodMk ?_ ?_
  · refine ((contDiffAt_const.add contDiffAt_fst.fst).div
      ((hs.add (contDiff_fst.fst.mul ht).contDiffAt).add hl.contDiffAt) ?_).pow 2
    have : 1 + p.1 ≠ 0 := by linarith only [h₁]
    simpa using this
  · refine (hm.contDiffAt.inv (by simp)).smul ((hq.sub (hl.smul contDiff_fst.snd.snd)).contDiffAt)

/-- The first two derivatives of the two functions at the center are bounded uniformly in the
parameters. -/
theorem exists_outerPhase_chart_bound : ∃ C ≥ (1 : ℝ), ∀ (τ s : ℝ) (u : Space), τ ∈ Icc (1 : ℝ) 2 →
    s ∈ Icc (0 : ℝ) 1 → ‖u‖ = 1 →
      ContDiffAt ℝ ∞ (fun q ↦ (outerPhaseHeightRatio (τ, s, u) q, outerPhaseDirection (τ, s, u) q)) 0 ∧
      ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun q ↦ (outerPhaseHeightRatio (τ, s, u) q,
        outerPhaseDirection (τ, s, u) q)) 0‖ ≤ C := by
  let F : Par × Space → ℝ × Space := fun x ↦ (outerPhaseHeightRatio x.1 x.2, outerPhaseDirection x.1 x.2)
  have hK : IsCompact params := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  have hb (i : ℕ) : ∃ A : ℝ, ∀ p ∈ params, ‖iteratedFDeriv ℝ i F (p, 0)‖ ≤ A := by
    refine hK.exists_bound_of_continuousOn fun p hp ↦ ContinuousAt.continuousWithinAt ?_
    have h₁ : ContinuousAt (iteratedFDeriv ℝ i F) (p, 0) :=
      ((contDiffAt_joint hp).iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact ContinuousAt.comp (f := fun p : Par ↦ (p, (0 : Space))) h₁
      (continuous_id.prodMk continuous_const).continuousAt
  choose A hA using hb
  refine ⟨1 + |A 1| + |A 2|, by linarith only [abs_nonneg (A 1), abs_nonneg (A 2)], ?_⟩
  intro τ s u hτ hs hu
  have hp : ((τ, s, u) : Par) ∈ params := ⟨hτ, hs, mem_sphere_zero_iff_norm.mpr hu⟩
  let ι : Space →L[ℝ] Par × Space := ContinuousLinearMap.inr ℝ Par Space
  have he : (fun q ↦ (outerPhaseHeightRatio (τ, s, u) q, outerPhaseDirection (τ, s, u) q)) =
      fun q ↦ F (ι q + ((τ, s, u), 0)) := by
    funext q
    have h₁ : ι q + (((τ, s, u) : Par), (0 : Space)) = ((τ, s, u), q) := by
      change ((0 : Par), q) + ((τ, s, u), 0) = _
      rw [Prod.mk_add_mk, zero_add, add_zero]
    rw [h₁]
  have h₀ : ι 0 + (((τ, s, u) : Par), (0 : Space)) = ((τ, s, u), 0) := by rw [map_zero, zero_add]
  have hF : ContDiffAt ℝ ∞ F (ι 0 + ((τ, s, u), 0)) := by
    rw [h₀]
    exact contDiffAt_joint hp
  rw [he]
  refine ⟨ContDiffAt.comp (f := fun q : Space ↦ ι q + ((τ, s, u), 0)) 0 hF
    (ι.contDiff.add contDiff_const).contDiffAt, fun i h₁ h₂ ↦ ?_⟩
  have hn := seedTaper_norm_iteratedFDeriv_comp_affine_le ι (ContinuousLinearMap.norm_inr_le_one ℝ Par Space)
    (((τ, s, u) : Par), (0 : Space)) hF i
  refine hn.trans ?_
  rw [h₀]
  refine (hA i _ hp).trans ((le_abs_self _).trans ?_)
  interval_cases i
  · linarith only [abs_nonneg (A 2)]
  · linarith only [abs_nonneg (A 1)]

end NLW

module

public import NLW.Acoustic.BaseFamilySeedInputsPointwise
public import NLW.Acoustic.JoinedLinearShiftedRead
public import NLW.Acoustic.ShiftedSolvesActualLocal
import NLW.Acoustic.ShiftedCloseInterior
import NLW.Angular.ConeSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graph of a trial field in the coordinates of the ball

Section 4.1, (4.8), and Sections 6.1 and 6.5. The null height of a point of the hyperboloid is the
one of its similarity point. The hyperboloidal graph of the glued base `seedTrialBase` is the sum of
the radial background, of `α` times the nonradial approximation with its cutoff, and of `α ε / 2`
times the field.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space

section Height

variable {Y : Space}

private theorem norm_similarity (Y : Space) :
    ‖acousticHyperboloidToSimilarity Y‖ = ‖Y‖ / √(1 + ‖Y‖ ^ 2) := by
  have h : 0 < √(1 + ‖Y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [acousticHyperboloidToSimilarity, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_eq_div]

/-- The null height in the two charts. -/
theorem seedLinearized_nullHeight_similarity (l : ℝ) (Y : Space) :
    tiltedNullHeight l (acousticHyperboloidToSimilarity Y) = Real.exp (-2 * Real.arsinh ‖Y‖) / l := by
  have hc : 0 < √(1 + ‖Y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(1 + ‖Y‖ ^ 2) ^ 2 = 1 + ‖Y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn := norm_nonneg Y
  have he : Real.exp (-2 * Real.arsinh ‖Y‖) = ((‖Y‖ + √(1 + ‖Y‖ ^ 2)) ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_arsinh, ← sq]
  have hs : 0 < ‖Y‖ + √(1 + ‖Y‖ ^ 2) := by positivity
  rw [tiltedNullHeight_eq, norm_similarity, he]
  set c := √(1 + ‖Y‖ ^ 2)
  set r := ‖Y‖
  have h₁ : (1 - r / c) / (1 + r / c) = ((r + c) ^ 2)⁻¹ := by
    have e₁ : 1 - r / c = (c - r) / c := by rw [sub_div, div_self hc.ne']
    have e₂ : 1 + r / c = (r + c) / c := by rw [add_div, div_self hc.ne', add_comm]
    rw [e₁, e₂, div_div_div_cancel_right₀ hc.ne', div_eq_iff hs.ne', inv_mul_eq_div, eq_div_iff (by positivity)]
    linear_combination (r + c) * hsq
  rw [mul_comm l, ← div_div, h₁]

end Height

/-- The hyperboloidal graph of the glued base of a field: the graph of the whole seed. -/
theorem seedLinearized_hyperboloidBaseGraph {α L K ε : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) {g : ℝ → ℝ}
    (hg : Function.Even g) (P : Cover → ℝ) (f : Slow → ℝ) (z : Slow)
    (hz : seedInputsHeight α L z.2 < K → z.2 ≠ 0) :
    hyperboloidBaseGraph (seedTrialBase α L K ε g P f) z = seedInputsGraph α L K ε g P f z := by
  have hl : 0 < α * L := mul_pos hα hL
  set s := acousticHyperboloidToSimilarity z.2 with hs
  have hκ : tiltedNullHeight (α * L) s = seedInputsHeight α L z.2 :=
    seedLinearized_nullHeight_similarity _ _
  have hback : similarityToHyperboloid s = z.2 := similarityToHyperboloid_acousticHyperboloidToSimilarity z.2
  have hpos : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
  have hrad : ‖s‖ ≤ interiorSimilarityRadius α L K ↔ K ≤ seedInputsHeight α L z.2 := by
    have h₁ : 0 < 1 + α * L * K := by positivity
    have h₂ : 0 < 1 + ‖s‖ := by positivity
    rw [← hκ, tiltedNullHeight_eq, interiorSimilarityRadius, le_div_iff₀ h₁, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hyperboloidBaseGraph, seedTrialBase, graphTrialGluedBase, seedSimilarityGraph, seedInputsGraph]
  by_cases h : K ≤ seedInputsHeight α L z.2
  · rw [ite_eq_left (hrad.2 h), interiorSimilarityGraph, seedBallGraph]
    change hyperboloidReferenceHeight g (similarityToHyperboloid s) +
      α * ε / 2 * f (z.1, similarityToHyperboloid s) + Real.log (1 - ‖s‖ ^ 2) / 2 +
        Real.log (1 + ‖z.2‖ ^ 2) / 2 = _
    rw [hback, hs, one_sub_norm_acousticHyperboloidToSimilarity_sq, Real.log_inv,
      acousticRamp_eq_one (by linarith : K / 4 < K / 2) (by linarith : K / 2 ≤ seedInputsHeight α L z.2)]
    ring
  · have hz₀ := hz (not_le.1 h)
    rw [ite_eq_right (fun h' => h (hrad.1 h')), outerSimilarityGraph]
    have hn : 0 < ‖z.2‖ := norm_pos_iff.2 hz₀
    have hc : 0 < √(1 + ‖z.2‖ ^ 2) := Real.sqrt_pos.2 hpos
    have hdir : sphereNormalize s = sphereNormalize z.2 := by
      have h₁ : acousticHyperboloidToSimilarity z.2 =
          ((√(1 + ‖z.2‖ ^ 2))⁻¹ * ‖z.2‖) • (sphereNormalize z.2 : Space) := by
        rw [coe_sphereNormalize_of_ne_zero hz₀, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
        rfl
      rw [hs, h₁, sphereNormalize_pos_smul _ (by positivity)]
    have hξ : radialXi α L (seedInputsHeight α L z.2) = Real.arsinh ‖z.2‖ :=
      radialXi_seedInputsHeight hα hL z.2
    have hlog : Real.log (1 + ‖s‖) + Real.log (1 + ‖z.2‖ ^ 2) / 2 = Real.arsinh ‖z.2‖ := by
      have h₁ : Real.log (1 + ‖z.2‖ ^ 2) / 2 = Real.log √(1 + ‖z.2‖ ^ 2) := (Real.log_sqrt hpos.le).symm
      rw [h₁, hs, norm_similarity, ← Real.log_mul (by positivity) hc.ne', add_mul, one_mul,
        div_mul_cancel₀ _ hc.ne', add_comm]
      rfl
    change α * dampingSeed α L K ε (seedRadialPotential α L g) P f
      (z.1, (nullPlaneCoords (α * L) 1 ‖s‖).2, (sphereNormalize s : Space)) + Real.log (1 + ‖s‖) +
        Real.log (1 + ‖z.2‖ ^ 2) / 2 = _
    rw [show (nullPlaneCoords (α * L) 1 ‖s‖).2 = seedInputsHeight α L z.2 from hκ, hdir, dampingSeed]
    dsimp only
    rw [sinh_radialXi_seedInputsHeight_smul hα hL hz₀, add_assoc, hlog]
    have hm := seedRadialPotential_match (L := L) hα hg (seedInputsHeight α L z.2) (sphereNormalize z.2)
    rw [sinh_radialXi_seedInputsHeight_smul hα hL hz₀, hξ] at hm
    rw [hm]
    ring

/-- The points of the cylinder of the hyperboloidal radius of the level `low` have a null height above
`low`. -/
theorem JoinedParams.seedLinearized_lt_ballKappa {q : JoinedParams} {low : ℝ} (h₀ : 0 < low)
    (h₁ : q.α * q.L * low < 1) {Y : Space}
    (hY : ‖Y‖ < hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) : low < q.ballKappa Y := by
  have h := level_lt_nullHeight (mul_pos q.alpha_pos q.L_pos) h₀ h₁ hY
  rwa [seedLinearized_nullHeight_similarity] at h

end NLW

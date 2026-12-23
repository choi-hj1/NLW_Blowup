module

public import NLW.Acoustic.VanishCloseRayGeomNullRadial
public import NLW.Acoustic.VanishClosePathEstCore
public import NLW.Acoustic.VanishClosePathEstMotion
public import NLW.Acoustic.GraphGluedPathGeometry

import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (7.8) in the core and the bound of the phase

Proof of Lemma 7.3, for the glued seed.

* `core_null_algebra`: the extremal null derivative in terms of the hyperbolic differential.
* `RayGeomSeed.base_core`, `RayGeomSeed.base_outer`: the values of the glued base in the two charts.
* `RayGeomSeed.abs_base_core_le`: the phase is bounded by `15` for `κ ≥ K`, when the background is
  normalized at `κ = 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The extremal null derivative of a phase whose hyperbolic differential has radial component `V`
and squared angular component `O`, close to the speed `v` of the background. -/
theorem core_null_algebra {p y : Space} {V O v e a b : ℝ} (hy : y ≠ 0) (hy₁ : ‖y‖ < 1)
    (hp : ⟪p, y⟫_ℝ = ‖y‖ * (V - ‖y‖) / (1 - ‖y‖ ^ 2))
    (hN : pathJetRadicand p y * (1 - ‖y‖ ^ 2) = 1 - (V ^ 2 + O)) (hV : |V - v| ≤ e)
    (hO : O ≤ e ^ 2) (hv : v ≤ 1) (ha : 1 - v ≤ a * (1 - ‖y‖)) (hb : e ≤ b * (1 - ‖y‖)) :
    1 - ⟪p, y⟫_ℝ + ‖p‖ ≤ a + 2 + 2 * b := by
  set ρ := ‖y‖ with hρ
  have hρ₀ : 0 < ρ := norm_pos_iff.mpr hy
  have h₁ : 0 < 1 - ρ := sub_pos.mpr hy₁
  have h₂ : 0 < 1 + ρ := by positivity
  have e₁ : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  have h₃ : 0 < 1 - ρ ^ 2 := e₁ ▸ mul_pos h₁ h₂
  have he : 0 ≤ e := (abs_nonneg _).trans hV
  obtain ⟨hV₁, hV₂⟩ := abs_le.mp hV
  have hb₀ : 0 ≤ b := by
    by_contra! h
    linarith only [mul_neg_of_neg_of_pos h h₁, hb, he]
  have ha₀ : 0 ≤ a := by
    by_contra! h
    linarith only [mul_neg_of_neg_of_pos h h₁, ha, hv]
  have hbρ : 0 ≤ b * ρ := mul_nonneg hb₀ hρ₀.le
  have hpy : (1 - ⟪p, y⟫_ℝ) * (1 - ρ ^ 2) = 1 - ρ * V := by
    rw [hp]
    field_simp
    ring
  have hsq : (‖p‖ * (1 - ρ ^ 2)) ^ 2 = (V - ρ) ^ 2 + (1 - ρ ^ 2) * O := by
    have h₄ : ‖p‖ ^ 2 = (1 - ⟪p, y⟫_ℝ) ^ 2 - pathJetRadicand p y := by
      rw [pathJetRadicand]
      ring
    calc (‖p‖ * (1 - ρ ^ 2)) ^ 2 = ((1 - ⟪p, y⟫_ℝ) * (1 - ρ ^ 2)) ^ 2 -
          pathJetRadicand p y * (1 - ρ ^ 2) * (1 - ρ ^ 2) := by
          rw [mul_pow, h₄]
          ring
      _ = _ := by
          rw [hpy, hN]
          ring
  have hnorm : ‖p‖ * (1 - ρ ^ 2) ≤ |V - ρ| + e := by
    refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) he)
    have h₅ : (1 - ρ ^ 2) * O ≤ e ^ 2 := by
      rcases le_total O 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos h₃.le h).trans (sq_nonneg e)
      · exact (mul_le_of_le_one_left h (by linarith only [sq_nonneg ρ])).trans hO
    have h₆ := mul_nonneg (abs_nonneg (V - ρ)) he
    calc (‖p‖ * (1 - ρ ^ 2)) ^ 2 = |V - ρ| ^ 2 + (1 - ρ ^ 2) * O := by rw [hsq, sq_abs]
      _ ≤ (|V - ρ| + e) ^ 2 := by linarith only [h₅, h₆]
  refine le_of_mul_le_mul_right ?_ h₃
  rw [add_mul, hpy]
  have hee : e ≤ b * (1 - ρ ^ 2) := by
    refine hb.trans ?_
    rw [e₁, ← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg hb₀ h₁.le) (by linarith only [hρ₀])
  have hmain : 1 - ρ * V + |V - ρ| ≤ (a + 2 + b) * (1 - ρ ^ 2) := by
    rcases le_total V ρ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have h₇ : 1 - V ≤ (a + b) * (1 - ρ) := by linarith only [ha, hb, hV₁]
      have h₈ := mul_le_mul_of_nonneg_right h₇ h₂.le
      rw [e₁]
      linarith only [h₈, mul_pos h₁ h₂]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have h₇ : 1 + V ≤ 2 + b := by linarith only [hV₂, hv, hb, hbρ]
      have h₈ := mul_le_mul_of_nonneg_right h₇ h₁.le
      have h₉ : (2 + b) * (1 - ρ) ≤ (a + 2 + b) * (1 - ρ ^ 2) := by
        rw [e₁, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_right (by linarith only [ha₀] : 2 + b ≤ a + 2 + b)
          h₁.le).trans (le_mul_of_one_le_right (mul_nonneg (by positivity) h₁.le) ?_)
        linarith only [hρ₀]
      linarith only [h₈, h₉]
  linarith only [hmain, hnorm, hee]

/-- The null coordinate at the interface radius. -/
theorem nullPlaneCoords_interiorSimilarityRadius {α L K : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) : (nullPlaneCoords (α * L) 1 (interiorSimilarityRadius α L K)).2 = K := by
  change (1 - interiorSimilarityRadius α L K) / (α * L * (1 + interiorSimilarityRadius α L K)) = K
  rw [interiorSimilarityRadius]
  have hd : (1 + α * L * K : ℝ) ≠ 0 := by positivity
  have hα' := hα.ne'
  have hL' := hL.ne'
  field_simp
  ring_nf

variable {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}

namespace RayGeomSeed

variable (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)

include hs hα hL hK hscale

/-- The value of the glued base in the core, with the height of the background. -/
theorem base_core (θ : Angles) {y : Space} (hy : ‖y‖ < interiorSimilarityRadius α L (K / 2)) :
    graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y) =
      g (vanishCloseHyperbolic ‖y‖) - vanishCloseHyperbolic ‖y‖ +
        (α * ε / 2) * fb (θ, similarityToHyperboloid y) + Real.log (1 + ‖y‖) := by
  have hy₁ : ‖y‖ < 1 := hy.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  have hgerm := (glued_slice_eventuallyEq_interior (a := 0) hα hL hK hscale rate θ hs.matching
    hy).eq_of_nhds
  have e₁ : graphTrialBallSlowSlice rate θ
      (graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc) (0, y) =
        graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y) := by
    simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
  rw [← e₁, hgerm]
  change g (Real.arsinh ‖similarityToHyperboloid y‖) +
    α * ε / 2 * fb ((0 : ℝ) • rate + θ, similarityToHyperboloid y) +
      Real.log (1 - ‖y‖ ^ 2) / 2 = _
  have h₁ : 0 < 1 - ‖y‖ := sub_pos.mpr hy₁
  have h₂ : 0 < 1 + ‖y‖ := by positivity
  have e₂ : Real.log (1 - ‖y‖ ^ 2) / 2 = Real.log (1 + ‖y‖) - vanishCloseHyperbolic ‖y‖ := by
    rw [vanishCloseHyperbolic, Real.log_div h₂.ne' h₁.ne',
      show 1 - ‖y‖ ^ 2 = (1 + ‖y‖) * (1 - ‖y‖) by ring, Real.log_mul h₂.ne' h₁.ne']
    ring
  rw [arsinh_norm_similarityToHyperboloid hy₁, zero_smul, zero_add, e₂]
  change g (vanishCloseHyperbolic ‖y‖) + _ + _ = _
  ring

/-- The value of the glued base in the outer chart. -/
theorem base_outer (θ : Angles) {y : Space} (hy : interiorSimilarityRadius α L K < ‖y‖ ∨
      (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K)) :
    graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y) =
      α * Gc (θ, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) +
        Real.log (1 + ‖y‖) := by
  have hgerm := (graphTrialGluedBase_slice_eventuallyEq_outer (a := 0) hα hL hK hscale rate θ
    hs.matching hy).eq_of_nhds
  have e₁ : graphTrialBallSlowSlice rate θ
      (graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc) (0, y) =
        graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y) := by
    simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
  rw [← e₁, hgerm, outerSimilarityGraph]
  simp only [zero_smul, zero_add]

/-- The phase of the glued seed is bounded by `15` for `κ ≥ K`, when the background is normalized at
`κ = 1`. -/
theorem abs_base_core_le (hα₁ : α < 1) (hK₁ : 1 ≤ K) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hnorm : g (radialXi α L 1) = radialXi α L 1) (hξ : α * radialXi α L 1 ≤ 1) (θ : Angles)
    {y : Space} (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :
    |graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y)| ≤ 15 := by
  have hr₁ := interiorSimilarityRadius_lt_one hα hL hK
  have hy₁ : ‖y‖ < 1 := hy.trans_lt hr₁
  have hKr : interiorSimilarityRadius α L K < interiorSimilarityRadius α L (K / 2) :=
    interiorSimilarityRadius_lt hα hL (half_pos hK) (half_lt_self hK)
  have hKr' : interiorSimilarityRadius α L K ≤ interiorSimilarityRadius α L (3 * K / 4) :=
    (interiorSimilarityRadius_lt hα hL (by positivity) (by linarith only [hK])).le
  have hle : vanishCloseHyperbolic ‖y‖ ≤ radialXi α L 1 := by
    rw [← vanishCloseHyperbolic_interiorSimilarityRadius hα hL one_pos]
    refine vanishCloseHyperbolic_mono (norm_nonneg _) (hy.trans ?_)
      (interiorSimilarityRadius_lt_one hα hL one_pos)
    rcases hK₁.eq_or_lt with h | h
    · rw [← h]
    · exact (interiorSimilarityRadius_lt hα hL one_pos h).le
  obtain ⟨h₁, h₂⟩ := hs.height_bounds hα hα₁ hnorm
    (vanishCloseHyperbolic_nonneg (norm_nonneg y) hy₁) hle
  have h₃ := (hs.ball θ y (hy.trans hKr')).1
  have h₄ : |α * ε / 2 * fb (θ, similarityToHyperboloid y)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h₅ : α * ε / 2 ≤ 1 := by
      have := (mul_le_of_le_one_left hε hα₁.le).trans hε₁
      linarith only [this]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₅).trans (h₃.trans (pow_le_one₀ hε hε₁))
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₄
  have h₇ : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith only [norm_nonneg y])
  have h₈ : Real.log (1 + ‖y‖) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hy₁])
  rw [hs.base_core hα hL hK hscale θ (hy.trans_lt hKr), abs_le]
  exact ⟨by linarith only [h₁, h₅, h₇], by linarith only [h₂, h₆, h₈, hξ]⟩

end RayGeomSeed

end NLW

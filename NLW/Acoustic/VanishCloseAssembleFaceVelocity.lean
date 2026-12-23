module

public import NLW.Acoustic.VanishCloseAssembleFacePositive

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishClosePairingFace
import all NLW.Acoustic.VanishClosePositiveSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The velocity measure on the finite face

The second identity of (8.23), for an extraction: if the finite-scale covariance holds at all
positive slots, then the velocity measure is absolutely continuous with respect to the position
measure on the finite face away from the slot zero.

* `VanishCloseGapFastExtraction.assembleFace_velocity_ac`: the statement above a slot `a₁`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
  {μ : Fin 4 → Measure (Carrier outer)}

/-- The second identity of (8.23), for an extraction with the covariance above the slot `a₁ / 2`: on
the finite face, at slots at least `a₁`, a set of zero position measure has zero velocity measure.
-/
theorem VanishCloseGapFastExtraction.assembleFace_velocity_ac
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ) {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {f : (Carrier outer) → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) (hfT : ∀ x, f (vanishCloseGapRescale hf₀ x) = f x) (r : C(Carrier outer, ℝ))
    (hr : ∀ x, 0 < r x) (hrT : ∀ x, r (vanishCloseGapRescale hf₀ x) = r x) {a₁ : ℝ} (ha₁ : 0 < a₁)
    (hcov : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f r (a₁ / 2))
    {A : Set (Carrier outer)} (hA : MeasurableSet A)
    (hAs : A ⊆ graphJoinFiniteLogFace outer ∩ {x | a₁ ≤ x.val.2.2.2.1}) (hA₀ : μ 0 A = 0) :
    μ 1 A = 0 := by
  have hμ := E.isFiniteMeasure
  let T := vanishCloseGapRescale hf₀
  have hTe : MeasurableEmbedding T := measurableEmbedding_vanishCloseGapRescale hf hf₀ hfT
  have hT : Measurable T := hTe.measurable
  let W := vanishClosePositiveSlots outer a₁
  have hW : MeasurableSet W := (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  have hAW : A ⊆ W := fun x hx ↦ (hAs hx).2
  let ν := vanishClosePairingRestrict E.ν a₁ T
  have hνf (j : Fin 4) : IsFiniteMeasure (ν j) := Measure.isFiniteMeasure_map _ _
  have hpsd := pairingFace_posSemidef E hT a₁
  have hweak : VanishCloseGapWeakCovariance V r ν := vanishCloseGap_weak_map
    (ν := fun j ↦ (E.ν j).restrict (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁)) hV hf hf₀
    r.continuous hrT fun φ a b R _ hb hφ hs hR hper hherm ↦
      vanishClosePositive_weak_restrict hV hf hf₀ r.continuous (half_pos ha₁) (half_lt_self ha₁)
        (fun φ a b R ha₀ ha hb hφ hs hR hper hherm ↦
          E.integral_symbol_eq_zero_of_test hV hf hf₀ r.continuous ha hb hφ hs hR hper
            (hcov φ a b R ha₀ ha hb hφ hs hR hper hherm)) φ a b R hb hφ hs hR hper hherm
  have hmar (j : Fin 4) : (ν j).map Prod.snd = ((μ j).restrict W).map T :=
    pairingFace_marginal E hT a₁ j
  obtain ⟨c, hc, hcf⟩ := exists_vanishCloseGap_pos_lower hf hf₀
  have hAT : T '' A ⊆ vanishClosePairingUpper outer (c * a₁) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(vanishCloseGapRescale_mem_finiteLogFace hf₀ x).mpr (hAs hx).1, ?_⟩
    rw [graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ (hAs hx).1.2]
    have hu : x.val.2.2.2.1 < 1 := (hAs hx).1.2
    have hu₁ : a₁ ≤ x.val.2.2.2.1 := (hAs hx).2
    refine mul_le_mul (hcf x) ?_ ha₁.le (hf₀ x).le
    change a₁ ≤ x.val.2.2.2.1 / (1 - x.val.2.2.2.1)
    refine hu₁.trans ((le_div_iff₀ (sub_pos.mpr hu)).mpr ?_)
    exact mul_le_of_le_one_right (ha₁.le.trans hu₁) (by linarith only [ha₁.le.trans hu₁])
  have hz (j : Fin 4) : (ν j).map Prod.snd (T '' A) = μ j A := by
    rw [hmar, hTe.map_apply, preimage_image_eq _ hTe.injective, Measure.restrict_apply hA,
      inter_eq_left.mpr hAW]
  rw [← hz 1]
  exact assembleFace_velocity_null hV r hr hpsd hweak (mul_pos hc ha₁)
    (hTe.measurableSet_image.mpr hA) hAT ((hz 0).trans hA₀)

end NLW

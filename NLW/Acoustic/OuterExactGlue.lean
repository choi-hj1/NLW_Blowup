module

public import NLW.Acoustic.OuterExactPhase
import NLW.Acoustic.OuterDampingPatchwork
import NLW.Acoustic.OuterDampingProfile
import all NLW.Acoustic.OuterExactPhase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One phase from two which agree on common graphs

Section 6.3: the interior phase, the phase of the transition and the phase of the outgoing interval
agree on common graphs over the unit sphere. Away from the unit sphere the three are different
extensions, which use different comparisons. Here two phases which are assumed to agree on common
graphs are joined by a smooth transition in the graph parameter to one function with the derivatives
of both.

The results summarized here hold under the hypotheses of `contDiffAt_outerExactGlue`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The transition in the graph parameter: zero up to `s`, one from `s'` on. -/
private def outerExactGlueCutoff (height : Phys → ℝ) (s s' : ℝ) (q : Phys) : ℝ :=
  Real.smoothTransition ((dampingTime height q - s) / (s' - s))

/-- The phase equal to `U` on the graphs up to `s` and to `U'` on the graphs from `s'` on. -/
def outerExactGlue (height : Phys → ℝ) (s s' : ℝ) (U U' : Phys → ℝ) (q : Phys) : ℝ :=
  (1 - outerExactGlueCutoff height s s' q) * U q + outerExactGlueCutoff height s s' q * U' q

variable {height U U' : Phys → ℝ} {s s' : ℝ}

private theorem outerExactGlueCutoff_height (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (x : Phys) :
    outerExactGlueCutoff height s s' (height x, x.2) =
      Real.smoothTransition ((x.1 - s) / (s' - s)) := by
  rw [outerExactGlueCutoff, dampingTime_height hh hrate x]

/-- On a graph where the phases agree the joined phase is their common value; on the graphs
up to `s` it is `U` and on the graphs from `s'` on it is `U'`. -/
theorem outerExactGlue_height (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (hs : s < s') (x : Phys)
    (hagree : x.1 ∈ Icc s s' → U (height x, x.2) = U' (height x, x.2)) :
    (x.1 ≤ s' → outerExactGlue height s s' U U' (height x, x.2) = U (height x, x.2)) ∧
      (s ≤ x.1 → outerExactGlue height s s' U U' (height x, x.2) = U' (height x, x.2)) := by
  have hd : 0 < s' - s := sub_pos.mpr hs
  rw [outerExactGlue, outerExactGlueCutoff_height hh hrate]
  constructor
  · intro hx
    rcases le_or_gt x.1 s with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)]
      ring
    · rw [hagree ⟨h.le, hx⟩]
      ring
  · intro hx
    rcases le_or_gt s' x.1 with h | h
    · rw [Real.smoothTransition.one_of_one_le
        ((one_le_div₀ hd).mpr (by linarith only [h]))]
      ring
    · rw [hagree ⟨hx, h.le⟩]
      ring

/-- The joined phase has the derivatives of the two phases: of `U` on the graphs up to `s'`
and of `U'` on the graphs from `s` on. -/
theorem contDiffAt_outerExactGlue (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (hs : s < s') {n : ℕ} (x : Phys)
    (hU : x.1 ≤ s' → ContDiffAt ℝ n U (height x, x.2))
    (hU' : s ≤ x.1 → ContDiffAt ℝ n U' (height x, x.2)) :
    ContDiffAt ℝ n (outerExactGlue height s s' U U') (height x, x.2) := by
  have hd : 0 < s' - s := sub_pos.mpr hs
  obtain ⟨hT, -⟩ := contDiffAt_dampingTime hh hrate x
  have hval : dampingTime height (height x, x.2) = x.1 := dampingTime_height hh hrate x
  have hχ : ContDiffAt ℝ n (outerExactGlueCutoff height s s') (height x, x.2) :=
    (Real.smoothTransition.contDiff.contDiffAt.comp (height x, x.2)
      (((hT.of_le (by simp)).sub contDiffAt_const).div_const _))
  rcases lt_or_ge x.1 s with h | h
  · refine (hU (h.le.trans hs.le)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q in 𝓝 ((height x, x.2) : Phys), dampingTime height q < s :=
      hT.continuousAt.eventually_lt_const (by rw [hval]; exact h)
    filter_upwards [hev] with q hq
    rw [outerExactGlue, outerExactGlueCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) hd.le)]
    ring
  · rcases lt_or_ge s' x.1 with h' | h'
    · refine (hU' h).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ q in 𝓝 ((height x, x.2) : Phys), s' < dampingTime height q :=
        hT.continuousAt.eventually_const_lt (by rw [hval]; exact h')
      filter_upwards [hev] with q hq
      rw [outerExactGlue, outerExactGlueCutoff, Real.smoothTransition.one_of_one_le
        ((one_le_div₀ hd).mpr (by linarith only [hq]))]
      ring
    · exact ((contDiffAt_const.sub hχ).mul (hU h')).add (hχ.mul (hU' h))

theorem periodic_outerExactGlue (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (hhp : AcousticPhysicalPeriodic height)
    (hU : AcousticPhysicalPeriodic U) (hU' : AcousticPhysicalPeriodic U') :
    AcousticPhysicalPeriodic (outerExactGlue height s s' U U') := by
  intro i q
  have h := DampingPieces.dampingTime_periodic hh hrate hhp i q
  simp only [outerExactGlue, outerExactGlueCutoff, h, hU i q, hU' i q]

/-- The phase of a solution is periodic in the angles. -/
theorem periodic_outerExactPhase {mode : FiniteGraphNormalization} {ε : ℝ} {reference : Phys → ℝ}
    {G : List Letter → ℝ → C(X, Vec)} (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (hhp : AcousticPhysicalPeriodic height)
    (hrefp : AcousticPhysicalPeriodic reference) :
    AcousticPhysicalPeriodic (outerExactPhase mode ε height reference G) := by
  intro i q
  have h₁ := DampingPieces.dampingTime_periodic hh hrate hhp i q
  have h₂ := dampingLift_periodic (G []) i (dampingTime height q, q.2)
  have h₃ : ((dampingTime height q, q.2) : Phys) + acousticPhysicalAnglePeriod i =
      (dampingTime height q, (q + acousticPhysicalAnglePeriod i).2) :=
    Prod.ext (add_zero _) rfl
  rw [h₃] at h₂
  simp only [outerExactPhase, h₁, hrefp i q]
  exact congrArg (fun z ↦ reference q + mode.potentialVariationScale ε * z) h₂

end NLW

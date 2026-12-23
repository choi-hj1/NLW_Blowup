module

public import NLW.Acoustic.SeedTrialOpProjJet
public import NLW.Acoustic.SeedTrialOpBallPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth function with given values on the unit sphere

Section 6.1. A function `c` of the points `(x, Θ, y)`, `|y| = 1`, is multiplied by a cutoff in `x`
and continued by a function of `y / |y|`, cut off near `y = 0`. The derivatives of the result along
`∂_x`, the torus and the scaled rotations are bounded by the derivatives of `χ(x) c(x, Θ, y / |y|)`
in the coordinates near the point.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The cutoff near `y = 0`. -/
private noncomputable def hole (z : Outer) : ℝ := Real.smoothTransition (4 * ‖z.2.2‖ ^ 2 - 1)

private theorem contDiff_hole : ContDiff ℝ ∞ hole :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp contDiff_snd.snd)).sub contDiff_const)

private theorem hole_eventually_one {z : Outer} (hz : ‖z.2.2‖ = 1) : hole =ᶠ[𝓝 z] 1 := by
  have h : ∀ᶠ w : Outer in 𝓝 z, 1 / 2 < ‖w.2.2‖ ^ 2 := by
    refine (Continuous.continuousAt (by fun_prop)).eventually (lt_mem_nhds ?_)
    rw [hz]
    norm_num
  filter_upwards [h] with w hw
  exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem hole_eventually_zero {z : Outer} (hz : z.2.2 = 0) : hole =ᶠ[𝓝 z] 0 := by
  have h : ∀ᶠ w : Outer in 𝓝 z, ‖w.2.2‖ ^ 2 < 1 / 4 := by
    refine (Continuous.continuousAt (by fun_prop)).eventually (gt_mem_nhds ?_)
    rw [hz, norm_zero]
    norm_num
  filter_upwards [h] with w hw
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The smooth function which is `χ(x) c(x, Θ, y)` on the unit sphere. -/
@[expose] noncomputable def seedTrialOpSpread (χ : ℝ → ℝ) (c : Outer → ℝ) : Smooth :=
  seedTrialOpSmooth fun z => χ z.1 *
    (Real.smoothTransition (4 * ‖z.2.2‖ ^ 2 - 1) * c (seedTrialOpProj z))

variable {χ : ℝ → ℝ} {c : Outer → ℝ} {I : Set ℝ}

/-- The conditions under which the function is smooth: the cutoff vanishes near the points outside
an open set, and the function is smooth over this set. -/
structure SeedTrialOpSpreadable (χ : ℝ → ℝ) (I : Set ℝ) (c : Outer → ℝ) : Prop where
  cutoff : ContDiff ℝ ∞ χ
  support : ∀ x, x ∈ I ∨ χ =ᶠ[𝓝 x] 0
  smooth : ∀ z : Outer, z.1 ∈ I → ‖z.2.2‖ = 1 → ContDiffAt ℝ ∞ (fun z => c (seedTrialOpProj z)) z

private theorem proj_proj {z : Outer} (hz : z ∈ seedTrialOpPunctured) :
    seedTrialOpProj (seedTrialOpProj z) = seedTrialOpProj z :=
  seedTrialOpProj_eq (norm_seedTrialOpProj hz)

namespace SeedTrialOpSpreadable

variable (h : SeedTrialOpSpreadable χ I c)

include h

private theorem contDiffAt_proj {z : Outer} (hz : z.1 ∈ I) (hy : z ∈ seedTrialOpPunctured) :
    ContDiffAt ℝ ∞ (fun z => c (seedTrialOpProj z)) z := by
  have h₁ := (h.smooth (seedTrialOpProj z) hz (norm_seedTrialOpProj hy)).comp z
    (contDiffAt_seedTrialOpProj hy)
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_seedTrialOpPunctured.mem_nhds hy] with w hw
  exact congrArg c (proj_proj hw).symm

theorem contDiff : ContDiff ℝ ∞ fun z : Outer => χ z.1 *
    (Real.smoothTransition (4 * ‖z.2.2‖ ^ 2 - 1) * c (seedTrialOpProj z)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases h.support z.1 with hz | hz
  · refine (h.cutoff.comp contDiff_fst).contDiffAt.mul ?_
    by_cases hy : z.2.2 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hole_eventually_zero hy] with w hw
      exact (congrArg (· * _) hw).trans (zero_mul _)
    · exact contDiff_hole.contDiffAt.mul (h.contDiffAt_proj hz hy)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hz] with w hw
    exact (congrArg (· * _) hw).trans (zero_mul _)

theorem coe_eq (z : Outer) : (seedTrialOpSpread χ c : Outer → ℝ) z = χ z.1 *
    (Real.smoothTransition (4 * ‖z.2.2‖ ^ 2 - 1) * c (seedTrialOpProj z)) :=
  congrFun (coe_seedTrialOpSmooth h.contDiff) z

/-- The values on the unit sphere. -/
theorem apply {z : Outer} (hy : ‖z.2.2‖ = 1) :
    (seedTrialOpSpread χ c : Outer → ℝ) z = χ z.1 * c z := by
  have h₁ : Real.smoothTransition (4 * ‖z.2.2‖ ^ 2 - 1) = 1 :=
    (hole_eventually_one hy).self_of_nhds
  rw [h.coe_eq, h₁, one_mul, seedTrialOpProj_eq hy]

/-- The derivatives along the fields from the derivatives in the coordinates near a point. -/
theorem jet_le {S : ℝ} (hS : 1 ≤ S) (m : ℕ) {z : Outer} (hy : ‖z.2.2‖ = 1) {A : ℝ}
    (hA : SeedTrialOpJet m (fun w : Outer => χ w.1 *
      c (seedTrialOpProj (seedTrialOpZoom S z.2.2 w))) (seedTrialOpZoomPoint z) A) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m (seedTrialOpSpread χ c) ≤
      (8 * 2 ^ m) ^ m * A := by
  refine smallJet_letter_le_of_jet hS m hy (hA.congr ?_).le
  have hc := (contDiff_seedTrialOpZoom S z.2.2).continuous.continuousAt (x := seedTrialOpZoomPoint z)
  have h₁ : ∀ᶠ w in 𝓝 (seedTrialOpZoomPoint z), hole (seedTrialOpZoom S z.2.2 w) = 1 := by
    have h₂ : ∀ᶠ y in 𝓝 (seedTrialOpZoom S z.2.2 (seedTrialOpZoomPoint z)), hole y = 1 := by
      rw [seedTrialOpZoom_point]
      exact hole_eventually_one hy
    exact Tendsto.eventually hc h₂
  filter_upwards [h₁] with w hw
  refine (h.coe_eq _).trans ?_
  change χ w.1 * (hole (seedTrialOpZoom S z.2.2 w) * _) = _
  rw [hw, one_mul]

theorem eq_zero {z : Outer} (hz : χ z.1 = 0) : (seedTrialOpSpread χ c : Outer → ℝ) z = 0 := by
  rw [h.coe_eq, hz, zero_mul]

/-- The function has period one in the angles if `c` has. -/
theorem periodic (hc : ∀ (i : Fin 2) (z : Outer), c (z + smallTorusUnit i) = c z) :
    seedTrialOpSpread χ c ∈ smallPeriodic := fun i z => by
  have h₁ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  have h₂ : (z + smallTorusUnit i).2.2 = z.2.2 := add_zero z.2.2
  have h₃ : seedTrialOpProj (z + smallTorusUnit i) = seedTrialOpProj z + smallTorusUnit i := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ‖(z + smallTorusUnit i).2.2‖⁻¹ • (z + smallTorusUnit i).2.2 = ‖z.2.2‖⁻¹ • z.2.2 + 0
    rw [h₂, add_zero]
  rw [h.coe_eq, h.coe_eq, h₁, h₂, h₃, hc]

end SeedTrialOpSpreadable

end NLW

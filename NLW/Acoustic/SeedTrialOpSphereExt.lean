module

public import NLW.Radial.SmallProductTangential
public import NLW.Radial.WaveActualCoefficientWords
import NLW.Angular.PacketBump
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth extension from the unit sphere

A function of `(x, R y, 2 π Θ)` which is smooth near the points of the sphere and periodic in the angles agrees on the
unit sphere with a smooth function of the outer variables which has period one in the angles.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The projection to the unit sphere in the space variable. -/
private noncomputable def normalize (z : Outer) : Outer := (z.1, z.2.1, ‖z.2.2‖⁻¹ • z.2.2)

private theorem contDiffAt_normalize {z : Outer} (hz : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ normalize z := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : Outer => z.2.2) z := contDiffAt_snd.snd
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (((h₁.norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul h₁))

private noncomputable def radial (y : Space) : ℝ :=
  1 - radialCutoff (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 3 / 4 by norm_num) y

/-- Section 6.1: a function of `(x, R y, 2 π Θ)` which is smooth at the points of the sphere of
radius `R` and has the period `2 π` in the angles extends from the unit sphere to a smooth periodic
function of the outer variables. -/
theorem exists_seedTrialOp_sphere_extension {R : ℝ} (hR : 0 < R) {g : InwardSpherePoint → ℝ}
    (hg : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → ContDiffAt ℝ ∞ g w)
    (h₁ : ∀ (x : ℝ) (Y : Space) (θ : ℝ × ℝ), ‖Y‖ = R → g (x, Y, θ + (2 * Real.pi, 0)) = g (x, Y, θ))
    (h₂ : ∀ (x : ℝ) (Y : Space) (θ : ℝ × ℝ), ‖Y‖ = R → g (x, Y, θ + (0, 2 * Real.pi)) = g (x, Y, θ)) :
    ∃ f : Smooth, f ∈ smallPeriodic ∧
      ∀ z : Outer, ‖z.2.2‖ = 1 → (f : Outer → ℝ) z = g (waveActualScale R z) := by
  let F : Outer → ℝ := fun z => radial z.2.2 * g (waveActualScale R (normalize z))
  have hrad : ContDiff ℝ ∞ radial := contDiff_const.sub (contDiff_radialCutoff _ _)
  have hn {z : Outer} (hz : z.2.2 ≠ 0) : ‖R • (normalize z).2.2‖ = R := by
    change ‖R • ‖z.2.2‖⁻¹ • z.2.2‖ = R
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), mul_one,
      Real.norm_of_nonneg hR.le]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z.2.2 = 0
    · have h₃ : F =ᶠ[𝓝 z] fun _ => 0 := by
        have h₄ : ∀ᶠ u : Outer in 𝓝 z, ‖u.2.2‖ < 1 / 2 :=
          (continuous_snd.snd.norm).continuousAt.eventually (Iio_mem_nhds (by
            change ‖z.2.2‖ < 1 / 2
            rw [hz, norm_zero]
            norm_num))
        filter_upwards [h₄] with u hu
        change radial u.2.2 * _ = 0
        rw [radial, radialCutoff_eq_one _ _ hu.le, sub_self, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h₃
    · have h₄ : ContDiffAt ℝ ∞ (fun u => waveActualScaleCLM R (normalize u)) z :=
        (waveActualScaleCLM R).contDiff.contDiffAt.comp z (contDiffAt_normalize hz)
      exact (hrad.contDiffAt.comp z contDiffAt_snd.snd).mul
        ((hg (waveActualScaleCLM R (normalize z)) (hn hz)).comp z h₄)
  refine ⟨⟨F, mem_joinedSmoothAlgebra hF⟩, fun i z => ?_, fun z hz => ?_⟩
  · have h₀ : (z + smallTorusUnit i).2.2 = z.2.2 := add_zero _
    change radial (z + smallTorusUnit i).2.2 * g (waveActualScale R (normalize (z + smallTorusUnit i))) =
      radial z.2.2 * g (waveActualScale R (normalize z))
    by_cases hz : z.2.2 = 0
    · have h₃ : radial z.2.2 = 0 := by
        rw [radial, radialCutoff_eq_one _ _ (by rw [hz, norm_zero]; norm_num), sub_self]
      rw [h₀, h₃, zero_mul, zero_mul]
    · have h₃ : waveActualScale R (normalize (z + smallTorusUnit i)) = (z.1, R • (normalize z).2.2,
          (2 * Real.pi) • z.2.1 + (2 * Real.pi) • (if i = 0 then (1, 0) else (0, 1))) := by
        rw [waveActualScale, normalize, h₀, ← smul_add]
        exact Prod.ext (add_zero _) rfl
      have h₄ : waveActualScale R (normalize z) = (z.1, R • (normalize z).2.2, (2 * Real.pi) • z.2.1) := rfl
      rw [h₀, h₃, h₄]
      congr 1
      split
      · rw [show (2 * Real.pi) • ((1, 0) : ℝ × ℝ) = (2 * Real.pi, 0) from Prod.ext (mul_one _) (mul_zero _)]
        exact h₁ _ _ _ (hn hz)
      · rw [show (2 * Real.pi) • ((0, 1) : ℝ × ℝ) = (0, 2 * Real.pi) from Prod.ext (mul_zero _) (mul_one _)]
        exact h₂ _ _ _ (hn hz)
  · have h₃ : normalize z = z := by rw [normalize, hz, inv_one, one_smul]
    change radial z.2.2 * g (waveActualScale R (normalize z)) = _
    rw [h₃, radial, radialCutoff_eq_zero _ _ (by rw [hz]; norm_num), sub_zero, one_mul]

end NLW

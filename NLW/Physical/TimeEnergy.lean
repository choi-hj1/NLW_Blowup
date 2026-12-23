module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import NLW.Physical.Flux

/-! # Time derivative of the weighted physical wave energy -/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the weighted wave energy density at a time when the derivative
of the position `z` is the velocity `v`. -/
theorem hasDerivAt_weighted_wave_energy {w v z : ℝ → ℝ} {g : ℝ → E}
    {t wt vt : ℝ} {gt : E} (hw : HasDerivAt w wt t) (hv : HasDerivAt v vt t)
    (hg : HasDerivAt g gt t) (hz : HasDerivAt z (v t) t) :
    HasDerivAt (fun s => w s * ((v s ^ 2 + ‖g s‖ ^ 2 + z s ^ 2) / 2))
      (wt * (v t ^ 2 + ‖g t‖ ^ 2 + z t ^ 2) / 2 +
        w t * (v t * vt + ⟪gt, g t⟫_ℝ + z t * v t)) t := by
  have hsum := HasDerivAt.fun_add (HasDerivAt.fun_add (hv.fun_pow 2) hg.norm_sq)
    (hz.fun_pow 2)
  have hprod := hw.fun_mul (hsum.div_const 2)
  convert hprod using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, real_inner_comm gt (g t)]
  ring

/-- Bound the expanded time derivative by the pointwise spatial flux divergence
plus `2 * C` times the weighted energy density. -/
theorem weighted_wave_energy_time_deriv_le (g h gt : E) (v z : ℝ)
    {w wt vt lap C : ℝ} (hw : 0 ≤ w) (hwt : wt ≤ -‖h‖) (hC : 0 ≤ C)
    (hreaction : v * (vt - lap + z) ≤ C * (z ^ 2 + v ^ 2)) :
    wt * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 + w * (v * vt + ⟪gt, g⟫_ℝ + z * v) ≤
      (v * ⟪h, g⟫_ℝ + w * ⟪gt, g⟫_ℝ + w * v * lap) +
        2 * C * (w * ((v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2)) := by
  have hbalance := weighted_wave_energy_deriv_sub_div_le g h v z hw hwt hC hreaction
  calc
    _ = (v * ⟪h, g⟫_ℝ + w * ⟪gt, g⟫_ℝ + w * v * lap) +
        (wt * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 - v * ⟪h, g⟫_ℝ +
          w * (v * (vt - lap + z))) := by ring
    _ ≤ _ := add_le_add (le_refl _) hbalance

end NLW

module

public import NLW.Angular.InhomogeneousHeat
public import NLW.Angular.ProjectionRotation
import NLW.Angular.DuhamelDecay
import NLW.Angular.MeanTimeDecay
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Positivity

/-! # Rotation derivatives of the summed spherical heat inverse -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The inverse-square time weight is integrable on a nonnegative half-line. -/
theorem integrableOn_inverse_square_time_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ((1 + t / b) ^ 2)⁻¹) (Ioi a) := by
  let w (t : ℝ) := ((1 + max t 0 / b) ^ 2)⁻¹
  have hw : Continuous w :=
    ((continuous_const.add ((continuous_id.max continuous_const).div_const b)).pow 2).inv₀
      (fun t => by
        have ht : 0 ≤ max t 0 := le_max_right _ _
        exact pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht hb.le)).ne')
  have heq (t : ℝ) (ht : t ∈ Ioi a) : w t = ((1 + t / b) ^ 2)⁻¹ := by
    dsimp only [w]
    rw [max_eq_left (ha.trans ht.le)]
  have hbound (t : ℝ) (ht : t ∈ Ioi a) :
      |w t| ≤ 1 * ((1 + t / b) ^ (0 + 2))⁻¹ := by
    rw [heq t ht, abs_of_nonneg (by positivity), one_mul, Nat.zero_add]
  have hint := (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hb ha hw 0 hbound).1
  exact hint.congr_fun heq measurableSet_Ioi

/-- Summable degree-wise bounds on the source modes and their angular
derivatives justify differentiating the heat inverse series along a rotation. -/
theorem hasDerivAt_angularHeatInverse_rotPlane_of_mode_bounds {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (hij : i ≠ j)
    (r : ℝ) {a b x : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    {c d : ℕ → ℝ} (hc : ∀ l, 0 ≤ c l) (hd : ∀ l, 0 ≤ d l)
    (hcs : Summable c) (hds : Summable d)
    (hsrc : ∀ (z : UnitSphere) l t, a ≤ t →
      |heatSourceMode f z l t| ≤ c l * ((1 + t / b) ^ 2)⁻¹)
    (hang : ∀ (z : UnitSphere) l t, a ≤ t →
      |heatSourceMode (fun t => angularDerivative i j (f t)) z l t| ≤ d l * ((1 + t / b) ^ 2)⁻¹)
    (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => angularHeatInverse r b a f x (sphereMap (rotPlane i j hij z) y))
      (angularHeatInverse r b a (fun t => angularDerivative i j (f t)) x
        (sphereMap (rotPlane i j hij s) y)) s := by
  let V (t : ℝ) := ((1 + t / b) ^ 2)⁻¹
  let R (z : ℝ) := sphereMap (rotPlane i j hij z) y
  let F (l : ℕ) (z : ℝ) := heatModeInverse (zonalEigen r l) b a (heatSourceMode f (R z) l) x
  let F' (l : ℕ) (z : ℝ) :=
    heatModeInverse (zonalEigen r l) b a (heatSourceMode (fun t => angularDerivative i j (f t)) (R z) l) x
  have hV : IntegrableOn V (Ioi a) := integrableOn_inverse_square_time_weight ha (zero_lt_one.trans_le hb)
  have hderiv (l : ℕ) (z : ℝ) : HasDerivAt (F l) (F' l z) z :=
    hasDerivAt_heatModeInverse_heatSourceMode_rotPlane hf i j hij r b hx l y z
      (hV.const_mul (c l)) (hV.const_mul (d l)) (fun q t => hsrc q l t) (fun q t => hang q l t)
  obtain ⟨C, _, hC⟩ := exists_abs_heat_mode_inverse_le_of_scaled_time_decay 0
  have hnorm {g : ℝ → ℝ} {M : ℝ} (l : ℕ) (hg : Continuous g) (hM : 0 ≤ M)
      (hdecay : ∀ t, a ≤ t → |g t| ≤ M * V t) :
      ‖heatModeInverse (zonalEigen r l) b a g x‖ ≤ (C * b) * M := by
    have heig : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
    simpa only [Real.norm_eq_abs, mul_right_comm C, pow_zero, inv_one, mul_one] using
      (hC heig hb ha hx hg hM hdecay).2
  have hsum : Summable (fun l => F l s) := by
    refine (hcs.mul_left (C * b)).of_norm_bounded fun l => ?_
    exact hnorm l (continuous_heatSourceMode hf.continuous (R s) l) (hc l) (hsrc (R s) l)
  have hmajor (l : ℕ) (z : ℝ) : ‖F' l z‖ ≤ (C * b) * d l :=
    hnorm l (continuous_heatSourceMode (contDiff_uncurry_angularDerivative hf i j).continuous (R z) l)
      (hd l) (hang (R z) l)
  exact hasDerivAt_tsum (hds.mul_left (C * b)) hderiv hmajor hsum s

/-- A rotation derivative of the spherical heat inverse transfers to the
source when the source, its angular derivative, and their sixth spherical
Laplacian powers decay quadratically in time. -/
theorem hasDerivAt_angularHeatInverse_rotPlane {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (hij : i ≠ j)
    (r : ℝ) {a b x A : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x) (hA : 0 ≤ A)
    (hsize : ∀ t, a ≤ t → ∀ y : UnitSphere, |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hlap : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[6]) (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hangle : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |angularDerivative i j (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hanglap : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[6]) (angularDerivative i j (f t)) (y : Space)| ≤
        A * ((1 + t / b) ^ 2)⁻¹) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => angularHeatInverse r b a f x (sphereMap (rotPlane i j hij z) y))
      (angularHeatInverse r b a (fun t => angularDerivative i j (f t)) x
        (sphereMap (rotPlane i j hij s) y)) s := by
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨c, hc, hcs, _, hsrc⟩ := exists_heatSourceMode_majorant hslice hA hsize hlap r
  obtain ⟨d, hd, hds, _, hang⟩ := exists_heatSourceMode_majorant
    (fun t => contDiff_angular_derivative (hslice t) i j) hA hangle hanglap r
  exact hasDerivAt_angularHeatInverse_rotPlane_of_mode_bounds hf i j hij r ha hb hx hc hd hcs hds
    hsrc hang y s

end NLW

module

public import NLW.Angular.SourceProjection
public import NLW.Angular.HeatDuhamel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rotation derivatives of time-integrated spherical modes -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff

namespace NLW

private theorem hasDerivAt_weighted_time_integral {U : Set ℝ} (hU : MeasurableSet U)
    {a s B : ℝ} (hUa : U ⊆ Ioi a) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : Continuous w)
    (hwB : ∀ t ∈ U, |w t| ≤ B) {g dg : ℝ → ℝ → ℝ}
    (hg : ∀ z, Continuous (g z)) (hdg : ∀ z, Continuous (dg z))
    (hderiv : ∀ z t, HasDerivAt (g · t) (dg z t) z) {G D : ℝ → ℝ}
    (hG : IntegrableOn G (Ioi a)) (hD : IntegrableOn D (Ioi a))
    (hgG : ∀ z t, a ≤ t → |g z t| ≤ G t)
    (hdgD : ∀ z t, a ≤ t → |dg z t| ≤ D t) :
    HasDerivAt (fun z => ∫ t in U, w t * g z t) (∫ t in U, w t * dg s t) s := by
  have hbound (F M : ℝ → ℝ) (hFM : ∀ t, a ≤ t → |F t| ≤ M t) :
      ∀ t ∈ U, ‖w t * F t‖ ≤ B * M t := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hwB t ht) (hFM t (hUa ht).le) (abs_nonneg _) hB
  have hint : Integrable (fun t => w t * g s t) (volume.restrict U) := by
    refine ((hG.mono_set hUa).const_mul B).mono' (hw.mul (hg s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hU] with t ht
    exact hbound (g s) G (hgG s) t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun t => B * D t)
    univ_mem (Eventually.of_forall fun z => (hw.mul (hg z)).aestronglyMeasurable) hint
    (F' := fun z t => w t * dg z t)
    (hw.mul (hdg s)).aestronglyMeasurable ?_ ((hD.mono_set hUa).const_mul B) ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) hU] with t ht
    exact fun z _ => hbound (dg z) D (hdgD z) t ht
  · exact Eventually.of_forall fun t z _ => (hderiv z t).const_mul (w t)

/-- Differentiation in an external parameter commutes with the scalar heat
inverse under integrable bounds on the source and its parameter derivative. -/
theorem hasDerivAt_heatModeInverse_param {μ b a x s : ℝ} (hμ : 0 ≤ μ) (hx : a ≤ x)
    {g dg : ℝ → ℝ → ℝ} (hg : ∀ z, Continuous (g z)) (hdg : ∀ z, Continuous (dg z))
    (hderiv : ∀ z t, HasDerivAt (g · t) (dg z t) z) {G D : ℝ → ℝ}
    (hG : IntegrableOn G (Ioi a)) (hD : IntegrableOn D (Ioi a))
    (hgG : ∀ z t, a ≤ t → |g z t| ≤ G t)
    (hdgD : ∀ z t, a ≤ t → |dg z t| ≤ D t) :
    HasDerivAt (fun z => heatModeInverse μ b a (g z) x)
      (heatModeInverse μ b a (dg s) x) s := by
  have he : Continuous (fun t : ℝ => Real.exp (μ * t)) :=
    (continuous_const.mul continuous_id).rexp
  have hforward := hasDerivAt_weighted_time_integral (s := s) measurableSet_Ioc
    (fun _ ht => (show _ ∈ Ioc a x from ht).1) (Real.exp_pos (μ * x)).le he
    (fun _ ht => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ))
    hg hdg hderiv hG hD hgG hdgD
  have hχ : Continuous (fun t : ℝ => spectralCutoff ((b + t) * μ)) :=
    contDiff_spectralCutoff.continuous.comp ((continuous_const.add continuous_id).mul_const μ)
  have htail_bound (t : ℝ) :
      |Real.exp (μ * t) * spectralCutoff ((b + t) * μ)| ≤ Real.exp (2 - μ * b) := by
    by_cases ht : 2 ≤ |(b + t) * μ|
    · rw [spectralCutoff_eq_zero ht, mul_zero, abs_zero]
      exact (Real.exp_pos _).le
    · have ha := spectralCutoff_mem_Icc ((b + t) * μ)
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ha.1)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le ha.2).trans (Real.exp_le_exp.mpr ?_)
      have ht' := (le_abs_self ((b + t) * μ)).trans (le_of_not_ge ht)
      linarith only [ht']
  have htail := hasDerivAt_weighted_time_integral (s := s) measurableSet_Ioi
    Subset.rfl (Real.exp_pos (2 - μ * b)).le (he.mul hχ) (fun t _ => htail_bound t)
    hg hdg hderiv hG hD hgG hdgD
  simpa only [heatModeInverse, intervalIntegral.integral_of_le hx, Pi.mul_apply, Pi.sub_apply,
    mul_assoc] using
    (hforward.sub htail).const_mul (Real.exp (-μ * x))

/-- Taking an angular derivative of every spatial slice preserves joint
smoothness in time and space. -/
theorem contDiff_uncurry_angularDerivative {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) :
    ContDiff ℝ ∞ (uncurry (fun t => angularDerivative i j (f t))) := by
  have h : ContDiffOn ℝ (∞ + 1) (uncurry f) (univ ×ˢ univ) := by
    simpa only [ENat.coe_top_add_one] using hf.contDiffOn
  have hF : ContDiff ℝ ∞ (uncurry (fun t => fderiv ℝ (f t))) := by
    simpa only [univ_prod_univ, contDiffOn_univ, uncurry_def] using h.fderiv_right isOpen_univ
  have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × Space => z.2 k) := by
    let proj : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
    simpa only [proj, Function.comp_def, PiLp.proj_apply] using
      proj.contDiff.comp (contDiff_snd (E := ℝ) (F := Space) (n := ∞) (𝕜 := ℝ))
  exact hF.clm_apply
    (((hcoord i).smul contDiff_const).sub ((hcoord j).smul contDiff_const))

/-- Differentiating the scalar mode inverse along a plane rotation transfers
the infinitesimal rotation onto the source. -/
theorem hasDerivAt_heatModeInverse_heatSourceMode_rotPlane {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (hij : i ≠ j)
    (r b : ℝ) {a x : ℝ} (hx : a ≤ x) (l : ℕ) (y : UnitSphere) (s : ℝ) {G D : ℝ → ℝ}
    (hG : IntegrableOn G (Ioi a)) (hD : IntegrableOn D (Ioi a))
    (hgG : ∀ z : UnitSphere, ∀ t ≥ a, |heatSourceMode f z l t| ≤ G t)
    (hdgD : ∀ z : UnitSphere, ∀ t ≥ a,
      |heatSourceMode (fun t => angularDerivative i j (f t)) z l t| ≤ D t) :
    HasDerivAt
      (fun z => heatModeInverse (zonalEigen r l) b a
        (heatSourceMode f (sphereMap (rotPlane i j hij z) y) l) x)
      (heatModeInverse (zonalEigen r l) b a
        (heatSourceMode (fun t => angularDerivative i j (f t))
          (sphereMap (rotPlane i j hij s) y) l) x) s := by
  refine hasDerivAt_heatModeInverse_param (by unfold zonalEigen; positivity) hx
    (dg := fun z => heatSourceMode (fun t => angularDerivative i j (f t))
      (sphereMap (rotPlane i j hij z) y) l)
    (fun z => continuous_heatSourceMode hf.continuous _ l)
    (fun z => continuous_heatSourceMode (contDiff_uncurry_angularDerivative hf i j).continuous _ l)
    (fun z t => ?_) hG hD (fun z => hgG (sphereMap (rotPlane i j hij z) y))
    (fun z => hdgD (sphereMap (rotPlane i j hij z) y))
  have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  exact (hasDerivAt_zonalIntegral_rotPlane (contDiff_legendre l).continuous hslice
    i j hij (y : Space) z).const_mul (2 * (l : ℝ) + 1)

end NLW

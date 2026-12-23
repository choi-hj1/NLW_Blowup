module

public import NLW.Radial.Sinhc
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import NLW.Radial.IntegralODE
import NLW.Radial.Original
import NLW.Radial.Uniform
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Joint smoothness and uniform radial derivative bounds at the axis -/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace NLW

private theorem contDiffOn_radial_derivative {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => deriv (fun x => F (q.1, x)) q.2) U := by
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  refine (hDF.clm_apply (g := fun _ => ((0 : ℝ), (1 : ℝ))) contDiffOn_const).congr ?_
  rintro ⟨α, x⟩ hq
  have hF' := ((hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hslice : HasDerivAt (fun t : ℝ => (α, t)) (0, 1) x :=
    (hasDerivAt_const x α).prodMk (hasDerivAt_id' x)
  exact (hF'.comp_hasDerivAt x hslice).deriv

/-- Iterated ordinary derivatives in the radius remain jointly smooth on the
open parameter and radius domain. -/
theorem contDiffOn_iterated_radial_derivative {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv n (fun x => F (q.1, x)) q.2) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero, Prod.mk.eta] using hF
  | succ n ih => simpa only [iteratedDeriv_succ] using contDiffOn_radial_derivative hU ih

/-- Each fixed order of radial derivative has a uniform bound on the compact
half square inside its joint open domain. -/
theorem exists_bound_iterated_radial_derivative_on_half_square {r : ℝ} {F : ℝ × ℝ → ℝ}
    (hr : 0 < r) (hF : ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ Ioo (-r) r)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α x : ℝ, |α| ≤ r / 2 → |x| ≤ r / 2 →
      |iteratedDeriv n (fun t => F (α, t)) x| ≤ C := by
  let K := Icc (-(r / 2)) (r / 2) ×ˢ Icc (-(r / 2)) (r / 2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub {x : ℝ} (hx : x ∈ Icc (-(r / 2)) (r / 2)) : x ∈ Ioo (-r) r :=
    abs_lt.mp ((abs_le.mpr hx).trans_lt (half_lt_self hr))
  have hsubK : K ⊆ Ioo (-r) r ×ˢ Ioo (-r) r := fun _ hq => ⟨hsub hq.1, hsub hq.2⟩
  have hc := contDiffOn_iterated_radial_derivative (isOpen_Ioo.prod isOpen_Ioo) hF n
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hsubK)
  refine ⟨max C 0, le_max_right _ _, fun α x hα hx => ?_⟩
  have h := hC (α, x) ⟨abs_le.mp hα, abs_le.mp hx⟩
  exact (by simpa only [Real.norm_eq_abs] using h :
    |iteratedDeriv n (fun t => F (α, t)) x| ≤ C).trans (le_max_left _ _)

private theorem contDiffOn_radius_slice {d α : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-d) d ×ˢ Ioo (-d) d)) (hα : |α| < d) :
    ContDiffOn ℝ ∞ (fun x => F (α, x)) (Ioo (-d) d) :=
  hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨abs_lt.mp hα, hx⟩)

/-- The regularized radial profile and its odd slope are jointly smooth on a
fixed square about the axis and parameter zero. Every fixed radial derivative
of both profiles is uniformly bounded on the half square. -/
theorem exists_uniform_radial_axis :
    ∃ r : ℝ, 0 < r ∧ ∃ V : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ V (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2 * V q) (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      (∀ α : ℝ, |α| < r → V (α, 0) = 2 * (1 - α) / 3 ∧
        deriv (fun t => t * V (α, t)) 0 = 2 * (1 - α) / 3) ∧
      (∀ α x : ℝ, |α| < r → |x| < r →
        V (α, -x) = V (α, x) ∧ -x * V (α, -x) = -(x * V (α, x)) ∧ |x * V (α, x)| < 1 ∧
        (1 - (1 + 2 * α) * (x * V (α, x)) ^ 2) *
          (x * deriv (fun t => V (α, t)) x + 3 * V (α, x) - 2 * V (α, x)) -
          2 * ((1 - α) - radialCoth x * V (α, x)) * (1 - (x * V (α, x)) ^ 2) = 0) ∧
      (∀ α x : ℝ, |α| < r → |x| < r → x ≠ 0 →
        (1 - (1 + 2 * α) * (x * V (α, x)) ^ 2) / (1 - (x * V (α, x)) ^ 2) *
          deriv (fun t => t * V (α, t)) x =
          2 * (1 - α) - 2 * (x * V (α, x)) * (Real.cosh x / Real.sinh x)) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ α x : ℝ, |α| ≤ r / 2 → |x| ≤ r / 2 →
        |iteratedDeriv n (fun t => V (α, t)) x| ≤ C ∧
        |iteratedDeriv n (fun t => t * V (α, t)) x| ≤ C := by
  obtain ⟨d, hd, y, hy, hy0, hfamily⟩ := exists_uniform_local_radial_family
  let F := fun q : ℝ × ℝ => y q 1
  let V := fun q : ℝ × ℝ => radialAverage (y q) 1
  let v := fun q : ℝ × ℝ => q.2 * V q
  let eval := ContinuousMap.evalCLM ℝ (M := ℝ) (1 : unitInterval)
  have hF : ContDiffOn ℝ ∞ F (Ioo (-d) d ×ˢ Ioo (-d) d) := eval.contDiff.comp_contDiffOn hy
  have hV : ContDiffOn ℝ ∞ V (Ioo (-d) d ×ˢ Ioo (-d) d) :=
    eval.contDiff.comp_contDiffOn (radialAverage.contDiff.comp_contDiffOn hy)
  have hv : ContDiffOn ℝ ∞ v (Ioo (-d) d ×ˢ Ioo (-d) d) := contDiffOn_snd.mul hV
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hvAt0 : ContinuousAt v ((0 : ℝ), (0 : ℝ)) :=
    (hv.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0, h0⟩)).continuousAt
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), |v q| < 1 :=
    hvAt0.abs.eventually_lt continuousAt_const (by simpa only [v, zero_mul, abs_zero] using zero_lt_one)
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min d e
  have hr : 0 < r := lt_min hd he
  have hrd : r ≤ d := min_le_left _ _
  have hre : r ≤ e := min_le_right _ _
  have hsubset : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ Ioo (-d) d ×ˢ Ioo (-d) d := fun _ hq =>
    ⟨abs_lt.mp ((abs_lt.mpr hq.1).trans_le hrd), abs_lt.mp ((abs_lt.mpr hq.2).trans_le hrd)⟩
  have hvsmall {α x : ℝ} (hα : |α| < r) (hx : |x| < r) : |x * V (α, x)| < 1 := by
    change |v (α, x)| < 1
    apply hsmall
    change dist (α, x) (0 : ℝ × ℝ) < e
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hα.trans_le hre, hx.trans_le hre⟩
  have hVdiff {α x : ℝ} (hα : |α| < d) (hx : |x| < d) :
      DifferentiableAt ℝ (fun t => V (α, t)) x :=
    ((contDiffOn_radius_slice hV hα).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))).differentiableAt
      (by simp)
  have hregular (α : ℝ) (hα : |α| < d) (x : ℝ) (hx : |x| < d) :
      (1 - (1 + 2 * α) * (x * V (α, x)) ^ 2) *
        (x * deriv (fun t => V (α, t)) x + 3 * V (α, x) - 2 * V (α, x)) -
        2 * ((1 - α) - radialCoth x * V (α, x)) * (1 - (x * V (α, x)) ^ 2) = 0 := by
    have hVint (x : ℝ) (hx : |x| < d) :
        V (α, x) = ∫ t in (0 : ℝ)..1, t ^ 2 * F (α, x * t) := by
      change radialAverage (y (α, x)) 1 = _
      rw [radialAverage_apply]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hdil := congrArg (fun z : C(unitInterval, ℝ) => z 1) ((hfamily α x hα hx).2.2 ⟨t, ht⟩)
      have hvalue : F (α, x * t) = y (α, x) ⟨t, ht⟩ := by
        simpa only [F, radialDilate_apply, mul_one] using hdil
      simp only [one_mul, projIcc_of_mem _ ht, hvalue]
    have hVa := contDiffOn_radius_slice hV hα
    have hdensity := mul_deriv_add_three_mul_eq_of_radial_integral hd
      (contDiffOn_radius_slice hF hα).continuousOn hVa.continuousOn
      (hVa.differentiableOn (by simp)) hVint x hx
    have hpoint := congrArg (fun z : C(unitInterval, ℝ) => z 1) (hfamily α x hα hx).1
    have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [radialResidual_apply, zero_apply, hone, mul_one] at hpoint
    change (1 - (1 + 2 * α) * (x * V (α, x)) ^ 2) * (F (α, x) - 2 * V (α, x)) -
      2 * ((1 - α) - radialCoth x * V (α, x)) * (1 - (x * V (α, x)) ^ 2) = 0 at hpoint
    rwa [← hdensity] at hpoint
  refine ⟨r, hr, V, hV.mono hsubset, hv.mono hsubset, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have hαd := hα.trans_le hrd
    have hV0 : V (α, 0) = 2 * (1 - α) / 3 := by
      change radialAverage (y (α, 0)) 1 = _
      rw [hy0 α hαd, radialAverage_const, ContinuousMap.const_apply]
    exact ⟨hV0, (deriv_radial_slope_zero (hVdiff hαd (by simpa only [abs_zero] using hd))).trans hV0⟩
  · intro α x hα hx
    have hαd := hα.trans_le hrd
    have hxd := hx.trans_le hrd
    have heven : V (α, -x) = V (α, x) :=
      congrArg (fun z : C(unitInterval, ℝ) => radialAverage z 1) (hfamily α x hαd hxd).2.1
    exact ⟨heven, by rw [heven, neg_mul], hvsmall hα hx, hregular α hαd x hxd⟩
  · intro α x hα hx hx0
    have hαd := hα.trans_le hrd
    have hxd := hx.trans_le hrd
    exact radial_ode_of_regularized hx0 (hVdiff hαd hxd) (hvsmall hα hx) (hregular α hαd x hxd)
  · intro n
    obtain ⟨C₁, hC₁, hboundV⟩ := exists_bound_iterated_radial_derivative_on_half_square hr (hV.mono hsubset) n
    obtain ⟨C₂, _, hboundv⟩ := exists_bound_iterated_radial_derivative_on_half_square hr (hv.mono hsubset) n
    exact ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun α x hα hx =>
      ⟨(hboundV α x hα hx).trans (le_max_left _ _), (hboundv α x hα hx).trans (le_max_right _ _)⟩⟩

end NLW

end

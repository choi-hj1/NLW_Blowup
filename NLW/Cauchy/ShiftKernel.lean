module

public import NLW.Cauchy.Kirchhoff
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Regularity of the time-shifted Kirchhoff kernel -/

public section

open Function MeasureTheory Metric
open scoped ContDiff

namespace NLW

/-- For smooth spacetime forcing, Kirchhoff propagation from source time `s` to time `t`
is jointly smooth in both times and position, including along `t = s`. -/
theorem contDiff_kirchhoff_shift {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => kirchhoff (F z.2.1) (z.1 - z.2.1) z.2.2) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hsource : ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hlag : ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => z.1 - z.2.1) :=
    contDiff_fst.sub hsource
  have hpos : ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hmean := contDiff_compact_integral_image (μ := sphereProb) (n := ⊤)
    (F := fun (z : ℝ × ℝ × Space) (y : Space) => F z.2.1 (z.2.2 + (z.1 - z.2.1) • y))
    (A := (Subtype.val : UnitSphere → Space)) continuous_subtypeVal
    (hF.comp ((hsource.comp contDiff_fst).prodMk
      ((hpos.comp contDiff_fst).add ((hlag.comp contDiff_fst).smul contDiff_snd))))
  simpa only [kirchhoff, sphereMean] using hlag.mul hmean

private theorem contDiff_deriv_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun t => g (t, p.2)) p.1) := by
  have heq (p : ℝ × ℝ) :
      deriv (fun t => g (t, p.2)) p.1 = fderiv ℝ g p (1, 0) := by
    have hslice := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hderiv := (hg.differentiable (by simp) p).hasFDerivAt
    exact (hderiv.comp_hasDerivAt p.1 hslice).deriv
  simpa only [heq] using (hg.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := ((1, 0) : ℝ × ℝ)))

private theorem contDiff_kirchhoff_shift_fixed_space {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (x : Space) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => kirchhoff (F p.2) (p.1 - p.2) x) :=
  (contDiff_kirchhoff_shift hF).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

/-- At fixed position, the first observation-time derivative is continuous in both times. -/
theorem continuous_deriv_kirchhoff_shift {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (x : Space) :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => kirchhoff (F p.2) (t - p.2) x) p.1) :=
  (contDiff_deriv_fst (contDiff_kirchhoff_shift_fixed_space hF x)).continuous

/-- At fixed position, the second observation-time derivative is continuous in both times. -/
theorem continuous_deriv_deriv_kirchhoff_shift {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (x : Space) :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun t => kirchhoff (F p.2) (t - p.2) x)) p.1) :=
  (contDiff_deriv_fst (contDiff_deriv_fst (contDiff_kirchhoff_shift_fixed_space hF x))).continuous

end NLW

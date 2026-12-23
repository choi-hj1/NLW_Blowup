module

public import NLW.Cauchy.CompactIntegral
public import NLW.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Spatial differentiation of oriented time integrals -/

public section

open Function MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Integrating a jointly (C^n) function over a fixed oriented time interval
preserves (C^n) regularity in the spatial variable. -/
theorem contDiff_spatial_intervalIntegral {w : ℝ → H → G} {n : ℕ∞}
    (hw : ContDiff ℝ n (uncurry w)) (a b : ℝ) :
    ContDiff ℝ n (fun x ↦ ∫ s in a..b, w s x) := by
  have hswap : ContDiff ℝ n (uncurry (fun (x : H) (s : ℝ) ↦ w s x)) :=
    hw.comp (contDiff_snd.prodMk contDiff_fst)
  have h := hswap.parametric_integral (μ := volume) (k := uIcc a b) (s₀ := uIoc a b)
    isCompact_uIcc uIoc_subset_uIcc measure_uIoc_lt_top.ne
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact contDiff_const.smul h

/-- The spatial Fréchet derivative of an oriented time integral is the time
integral of the spatial derivatives. -/
theorem hasFDerivAt_spatial_intervalIntegral {w : ℝ → H → G}
    (hw : ContDiff ℝ 1 (uncurry w)) (a b : ℝ) (x : H) :
    HasFDerivAt (fun y ↦ ∫ s in a..b, w s y)
      (∫ s in a..b, fderiv ℝ (w s) x) x := by
  have hswap : ContDiff ℝ 1 (uncurry (fun (y : H) (s : ℝ) ↦ w s y)) :=
    hw.comp (contDiff_snd.prodMk contDiff_fst)
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    (u := univ) (k := uIcc a b) (s := uIoc a b) Filter.univ_mem isCompact_uIcc
    measure_uIoc_lt_top.ne uIoc_subset_uIcc hswap.contDiffOn
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact h.const_smul _

private theorem contDiff_spatial_fderiv {w : ℝ → H → G}
    (hw : ContDiff ℝ ∞ (uncurry w)) :
    ContDiff ℝ ∞ (uncurry (fun s ↦ fderiv ℝ (w s))) := by
  have h : ContDiffOn ℝ (∞ + 1) (uncurry w) (univ ×ˢ univ) := by
    simpa only [ENat.coe_top_add_one] using hw.contDiffOn
  simpa only [univ_prod_univ, contDiffOn_univ, uncurry_def] using h.fderiv_right isOpen_univ

private theorem spatial_second_fderiv_intervalIntegral {w : ℝ → H → G}
    (hw : ContDiff ℝ ∞ (uncurry w)) (a b : ℝ) (x v u : H) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∫ s in a..b, w s y)) x v u =
      ∫ s in a..b, fderiv ℝ (fderiv ℝ (w s)) x v u := by
  have hfirst : fderiv ℝ (fun y ↦ ∫ s in a..b, w s y) =
      fun y ↦ ∫ s in a..b, fderiv ℝ (w s) y :=
    funext fun y ↦ (hasFDerivAt_spatial_intervalIntegral (hw.of_le (by simp)) a b y).fderiv
  have hw' := contDiff_spatial_fderiv hw
  have hsecond := (hasFDerivAt_spatial_intervalIntegral (hw'.of_le (by simp)) a b x).fderiv
  rw [hfirst, hsecond]
  have hcont : Continuous (fun s ↦ fderiv ℝ (fderiv ℝ (w s)) x) :=
    (contDiff_spatial_fderiv hw').continuous.uncurry_right x
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable a b) v,
    ContinuousLinearMap.intervalIntegral_apply
      ((hcont.clm_apply continuous_const).intervalIntegrable a b) u]

/-- The spatial Laplacian commutes with the oriented time integral from zero
to any real endpoint. -/
theorem laplacian_intervalIntegral {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (uncurry w)) (t : ℝ) (x : Space) :
    Laplacian.laplacian (fun y ↦ ∫ s in (0 : ℝ)..t, w s y) x =
      ∫ s in (0 : ℝ)..t, Laplacian.laplacian (w s) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcont : Continuous (fun s ↦ fderiv ℝ (fderiv ℝ (w s)) x) :=
    (contDiff_spatial_fderiv (contDiff_spatial_fderiv hw)).continuous.uncurry_right x
  have hint (i : Fin 3) : IntervalIntegrable
      (fun s ↦ fderiv ℝ (fderiv ℝ (w s)) x (e i) (e i)) volume 0 t :=
    ((hcont.clm_apply continuous_const).clm_apply continuous_const).intervalIntegrable 0 t
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
  exact Finset.sum_congr rfl fun i _ ↦ spatial_second_fderiv_intervalIntegral hw 0 t x (e i) (e i)

end NLW

module

public import NLW.Scalar.MollifiedDivergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integration by parts for stationary densities

A compactly supported current permits arbitrary smooth ambient tests in the
divergence identity. A nonnegative density then converts the resulting
Lebesgue integrals to the form used by weighted flow invariance.
-/

public section

namespace NLW

open MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- Integration by parts for a compactly supported coordinate current and an arbitrary
`C¹` ambient test. -/
theorem integral_fderiv_apply_eq_neg_integral_coordinateDivergence
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hV : ContDiff ℝ 1 V) (hVc : HasCompactSupport V) (hf : ContDiff ℝ 1 f) :
    (∫ x, fderiv ℝ f x (V x)) = -(∫ x, coordinateDivergence V x * f x) := by
  classical
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have hcoord (i : Fin n) : ContDiff ℝ 1 (fun x ↦ V x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hV
  have hcoordc (i : Fin n) : HasCompactSupport (fun x ↦ V x i) :=
    hVc.comp_left (g := fun v : Fin n → ℝ ↦ v i) rfl
  have hpartial (i : Fin n) (x : Fin n → ℝ) :
      fderiv ℝ (fun y ↦ V y i) x (e i) = fderiv ℝ V x (e i) i := by
    have hderiv :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x
        (hV.differentiable one_ne_zero x).hasFDerivAt
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (e i)) hderiv.fderiv
  have hleft (i : Fin n) : Integrable (fun x ↦ V x i * fderiv ℝ f x (e i)) := by
    exact ((hcoord i).continuous.mul
      ((hf.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := e i)))).integrable_of_hasCompactSupport (hcoordc i).mul_right
  have hright (i : Fin n) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ V y i) x (e i) * f x) := by
    have hcont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ V y i) x (e i)) :=
      ((hcoord i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.mul hf.continuous).integrable_of_hasCompactSupport
      ((hcoordc i).fderiv_apply ℝ (e i)).mul_right
  have hparts (i : Fin n) :
      (∫ x, V x i * fderiv ℝ f x (e i)) =
        -(∫ x, fderiv ℝ (fun y ↦ V y i) x (e i) * f x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i)
      (((hcoord i).continuous.mul hf.continuous).integrable_of_hasCompactSupport
        (hcoordc i).mul_right)
      (fun x _ ↦ (hcoord i).differentiable one_ne_zero x)
      (fun x _ ↦ hf.differentiable one_ne_zero x)
  have hdecomp (x : Fin n → ℝ) : ∑ i, V x i • e i = V x := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  have hleftSum (x : Fin n → ℝ) :
      (∑ i, V x i * fderiv ℝ f x (e i)) = fderiv ℝ f x (V x) := by
    calc
      _ = fderiv ℝ f x (∑ i, V x i • e i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [hdecomp x]
  have hrightSum (x : Fin n → ℝ) :
      (∑ i, fderiv ℝ (fun y ↦ V y i) x (e i) * f x) = coordinateDivergence V x * f x := by
    simp only [hpartial, coordinateDivergence, Finset.sum_mul, e]
  calc
    (∫ x, fderiv ℝ f x (V x)) = ∑ i, ∫ x, V x i * fderiv ℝ f x (e i) := by
      rw [← integral_finsetSum _ (fun i _ ↦ hleft i)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hleftSum x).symm)
    _ = -(∑ i, ∫ x, fderiv ℝ (fun y ↦ V y i) x (e i) * f x) := by
      simp only [hparts, Finset.sum_neg_distrib]
    _ = -(∫ x, coordinateDivergence V x * f x) := by
      rw [← integral_finsetSum _ (fun i _ ↦ hright i)]
      congr 1
      exact integral_congr_ae (ae_of_all _ hrightSum)

/-- A continuous compactly supported density defines a finite measure. -/
theorem isFiniteMeasure_withDensity_of_hasCompactSupport {h : (Fin n → ℝ) → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) :
    IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ h)) :=
  isFiniteMeasure_withDensity_ofReal (hh.integrable_of_hasCompactSupport hhc).2

/-- The measure of a continuous density is concentrated on the topological support
of that density. -/
theorem ae_mem_tsupport_withDensity {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) :
    ∀ᵐ x ∂volume.withDensity (ENNReal.ofReal ∘ h), x ∈ tsupport h := by
  rw [ae_withDensity_iff (ENNReal.continuous_ofReal.measurable.comp hh.measurable)]
  refine ae_of_all _ fun x hx ↦ subset_tsupport h ?_
  intro hz
  exact hx (by simp only [Function.comp_apply, hz, ENNReal.ofReal_zero])

/-- The pointwise divergence identity for a nonnegative compactly supported density
implies weak stationarity for every smooth ambient test. -/
theorem integral_stationary_withDensity_of_coordinateDivergence
    {h q : (Fin n → ℝ) → ℝ} {Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (hhn : ∀ x, 0 ≤ h x)
    (hZ : ContDiff ℝ ∞ Z) (hq : ContDiff ℝ ∞ q)
    (hdiv : ∀ x, coordinateDivergence (fun y ↦ h y • Z y) x = h x * q x)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x, fderiv ℝ f x (Z x) + q x * f x ∂volume.withDensity (ENNReal.ofReal ∘ h)) = 0 := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hV : ContDiff ℝ 1 (fun x ↦ h x • Z x) := (hh.smul hZ).of_le (by simp)
  have hparts := integral_fderiv_apply_eq_neg_integral_coordinateDivergence
    hV hhc.smul_right hf₁
  simp_rw [hdiv, map_smul, smul_eq_mul] at hparts
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.continuous_ofReal.measurable.comp hh.continuous.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hhn _), smul_eq_mul, mul_add]
  have hfirst : Integrable (fun x ↦ h x * fderiv ℝ f x (Z x)) :=
    (hh.continuous.mul ((hf₁.continuous_fderiv one_ne_zero).clm_apply
      hZ.continuous)).integrable_of_hasCompactSupport hhc.mul_right
  have hsecond : Integrable (fun x ↦ h x * (q x * f x)) :=
    (hh.continuous.mul (hq.continuous.mul hf.continuous)).integrable_of_hasCompactSupport
      hhc.mul_right
  rw [integral_add hfirst hsecond, hparts]
  simp only [mul_assoc, neg_add_cancel]

end NLW

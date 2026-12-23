module

public import NLW.Angular.HeatFinite
public import NLW.Angular.ZonalOperator

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Application of finite zonal heat kernels -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

/-- Apply the finite zonal heat kernel to a function on the sphere, with an ambient center. -/
@[expose] noncomputable def heatApply (L : ℕ) (a : ℕ → ℝ) (r t : ℝ)
    (f : UnitSphere → ℝ) (x : Space) : ℝ :=
  ∫ u : UnitSphere, heatZonal L a r t (u : Space) x * f u ∂sphereProb

/-- At time zero the heat operator on the sphere equals the finite zonal operator. -/
@[simp] theorem heatApply_zero (L : ℕ) (a : ℕ → ℝ) (r : ℝ) (f : UnitSphere → ℝ)
    (x : UnitSphere) : heatApply L a r 0 f (x : Space) = zonalApply L a f x := by
  unfold heatApply zonalApply
  simp only [heatZonal_zero, real_inner_comm (x : Space)]

private theorem contDiff_heatZonal_all (L : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space => heatZonal L a r p.1.1 p.2 p.1.2) := by
  unfold heatZonal zonalSum
  apply ContDiff.sum
  intro j _
  have htime : ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space =>
      Real.exp (-(zonalEigen r j) * p.1.1)) :=
    (contDiff_const.mul (contDiff_fst.comp contDiff_fst)).exp
  have hspace : ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space =>
      legendre j (inner ℝ p.2 p.1.2)) :=
    (contDiff_legendre j).comp (contDiff_snd.inner ℝ (contDiff_snd.comp contDiff_fst))
  exact (contDiff_const.mul (htime.mul contDiff_const)).mul hspace

/-- For continuous input, the applied heat kernel is smooth jointly in time and ambient
position. The input is used as a continuous weight in the compact parameter integral. -/
theorem contDiff_heatApply (L : ℕ) (a : ℕ → ℝ) (r : ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => heatApply L a r p.1 f p.2) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact contDiff_compact_integral_image (μ := sphereProb)
    (F := fun (p : ℝ × Space) (v : Space × ℝ) => heatZonal L a r p.1 v.1 p.2 * v.2)
    (A := fun u : UnitSphere => ((u : Space), f u))
    (continuous_subtypeVal.prodMk hf)
    (((contDiff_heatZonal_all L a r).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_snd.comp contDiff_snd))

/-- The applied heat kernel is continuous jointly in time and ambient position. -/
theorem continuous_heatApply (L : ℕ) (a : ℕ → ℝ) (r : ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) :
    Continuous (fun p : ℝ × Space => heatApply L a r p.1 f p.2) :=
  (contDiff_heatApply L a r hf).continuous

private theorem hasDerivAt_heatZonal_coeff (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) (u x : Space) :
    HasDerivAt (fun s => heatZonal L a r s u x)
      (heatZonal L (fun j => a j * (-zonalEigen r j)) r t u x) t := by
  unfold heatZonal zonalSum
  refine HasDerivAt.fun_sum (u := Finset.range L) fun j _ => ?_
  have h := (((hasDerivAt_id' t).const_mul (-(zonalEigen r j))).exp.mul_const (a j)).const_mul
    (2 * (j : ℝ) + 1)
  refine (h.mul_const (legendre j (inner ℝ u x))).congr_deriv ?_
  simp only [mul_one]
  ring

private theorem continuous_heatApply_integrand (L : ℕ) (a : ℕ → ℝ) (r : ℝ)
    {f : UnitSphere → ℝ} (hf : Continuous f) (x : Space) :
    Continuous (fun p : ℝ × UnitSphere => heatZonal L a r p.1 (p.2 : Space) x * f p.2) :=
  ((contDiff_heatZonal_all L a r).continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_subtypeVal.comp continuous_snd))).mul (hf.comp continuous_snd)

/-- The time derivative inserts the negative zonal eigenvalue into each coefficient. -/
theorem hasDerivAt_heatApply (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) (x : Space) :
    HasDerivAt (fun s => heatApply L a r s f x)
      (heatApply L (fun j => a j * (-zonalEigen r j)) r t f x) t := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hasDerivAt_compact_integral (μ := sphereProb)
    (F := fun s u => heatZonal L a r s (u : Space) x * f u)
    (F' := fun s u => heatZonal L (fun j => a j * (-zonalEigen r j)) r s (u : Space) x * f u)
    (continuous_heatApply_integrand L a r hf x)
    (continuous_heatApply_integrand L (fun j => a j * (-zonalEigen r j)) r hf x)
    (fun s u => (hasDerivAt_heatZonal_coeff L a r s (u : Space) x).mul_const (f u)) t

/-- The ordinary time derivative is the heat operator with eigenvalue-weighted coefficients. -/
theorem deriv_heatApply (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) (x : Space) :
    deriv (fun s => heatApply L a r s f x) t =
      heatApply L (fun j => a j * (-zonalEigen r j)) r t f x :=
  (hasDerivAt_heatApply L a r t hf x).deriv

end NLW

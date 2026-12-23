module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Time and radial derivatives in the regular null coordinates of Section 3.1

The radial identities hold on both sides of the light cone and at `κ = 0`.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The regular null coordinates `(s, κ)` with `s = -log (T + r)`. -/
@[expose] noncomputable def nullPlaneCoords (lam T r : ℝ) : ℝ × ℝ :=
  (-Real.log (T + r), (T - r) / (lam * (T + r)))

/-- The physical time and radius pullback of a scalar function of the null coordinates. -/
@[expose] noncomputable def nullPlanePullback (lam : ℝ) (F : ℝ × ℝ → ℝ) (T r : ℝ) : ℝ :=
  F (nullPlaneCoords lam T r)

/-- The time slice uses `ε = 1` and the radial slice uses `ε = -1`. -/
private noncomputable def nullSlice (lam ε c x : ℝ) : ℝ × ℝ :=
  (-Real.log (x + c), ε * (x - c) / (lam * (x + c)))

private noncomputable def nullSliceVelocity (lam ε c x : ℝ) : ℝ × ℝ :=
  (-(x + c)⁻¹, 2 * ε * c / (lam * (x + c) ^ 2))

private theorem null_slice_time (lam T r : ℝ) :
    nullSlice lam 1 r T = nullPlaneCoords lam T r := by
  simp only [nullSlice, nullPlaneCoords, one_mul]

private theorem null_slice_radius (lam T r : ℝ) :
    nullSlice lam (-1) T r = nullPlaneCoords lam T r := by
  have hp : (-1 : ℝ) * (r - T) = T - r := by ring
  simp only [nullSlice, nullPlaneCoords, hp, add_comm r T]

private theorem null_plane_time_slice (lam r : ℝ) (F : ℝ × ℝ → ℝ) :
    (fun t => nullPlanePullback lam F t r) = fun t => F (nullSlice lam 1 r t) :=
  funext fun t => congrArg F (null_slice_time lam t r).symm

private theorem null_plane_radius_slice (lam T : ℝ) (F : ℝ × ℝ → ℝ) :
    (fun ρ => nullPlanePullback lam F T ρ) = fun ρ => F (nullSlice lam (-1) T ρ) :=
  funext fun ρ => congrArg F (null_slice_radius lam T ρ).symm

private theorem hasDerivAt_null_slice {lam ε c x : ℝ} (hlam : lam ≠ 0) (hq : x + c ≠ 0) :
    HasDerivAt (nullSlice lam ε c) (nullSliceVelocity lam ε c x) x := by
  have hsum : HasDerivAt (fun y : ℝ => y + c) 1 x :=
    (hasDerivAt_id' x).add_const c
  have hlog : HasDerivAt (fun y : ℝ => -Real.log (y + c)) (-(x + c)⁻¹) x := by
    simpa only [one_div] using (hsum.log hq).fun_neg
  have hnum : HasDerivAt (fun y : ℝ => ε * (y - c)) ε x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const c).const_mul ε
  have hden : HasDerivAt (fun y : ℝ => lam * (y + c)) lam x := by
    simpa only [mul_one] using hsum.const_mul lam
  have hv := hnum.div hden (mul_ne_zero hlam hq)
  have hcoeff : (ε * (lam * (x + c)) - ε * (x - c) * lam) / (lam * (x + c)) ^ 2 =
      2 * ε * c / (lam * (x + c) ^ 2) := by
    field_simp [hlam, hq]
    ring
  rw [hcoeff] at hv
  exact hlog.prodMk hv

private theorem hasDerivAt_null_slice_velocity {lam ε c x : ℝ} (hlam : lam ≠ 0)
    (hq : x + c ≠ 0) :
    HasDerivAt (nullSliceVelocity lam ε c)
      (1 / (x + c) ^ 2, -(2 / (x + c)) * (2 * ε * c / (lam * (x + c) ^ 2))) x := by
  have hsum : HasDerivAt (fun y : ℝ => y + c) 1 x :=
    (hasDerivAt_id' x).add_const c
  have hfirst : HasDerivAt (fun y : ℝ => -(y + c)⁻¹) (1 / (x + c) ^ 2) x := by
    simpa only [neg_div, neg_neg] using (hsum.fun_inv hq).fun_neg
  have hden : HasDerivAt (fun y : ℝ => lam * (y + c) ^ 2) (lam * (2 * (x + c))) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using
      (hsum.pow 2).const_mul lam
  have hv := (hasDerivAt_const x (2 * ε * c)).fun_div hden
    (mul_ne_zero hlam (pow_ne_zero _ hq))
  have hcoeff :
      (0 * (lam * (x + c) ^ 2) - (2 * ε * c) * (lam * (2 * (x + c)))) /
        (lam * (x + c) ^ 2) ^ 2 =
      -(2 / (x + c)) * (2 * ε * c / (lam * (x + c) ^ 2)) := by
    field_simp [hlam, hq]
    ring
  rw [hcoeff] at hv
  exact hfirst.prodMk hv

private theorem hasDerivAt_null_slice_comp {lam ε c x : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : x + c ≠ 0) (hF : DifferentiableAt ℝ F (nullSlice lam ε c x)) :
    HasDerivAt (fun y => F (nullSlice lam ε c y))
      (fderiv ℝ F (nullSlice lam ε c x) (nullSliceVelocity lam ε c x)) x :=
  hF.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_null_slice hlam hq)

private theorem deriv_deriv_null_slice_comp {lam ε c x : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : x + c ≠ 0) (hF : ContDiffAt ℝ 2 F (nullSlice lam ε c x)) :
    deriv (deriv (fun y => F (nullSlice lam ε c y))) x =
      iteratedFDeriv ℝ 2 F (nullSlice lam ε c x)
        ![nullSliceVelocity lam ε c x, nullSliceVelocity lam ε c x] +
      fderiv ℝ F (nullSlice lam ε c x)
        (1 / (x + c) ^ 2, -(2 / (x + c)) * (2 * ε * c / (lam * (x + c) ^ 2))) := by
  have hc := hasDerivAt_null_slice (ε := ε) hlam hq
  have hDF : ContDiffAt ℝ 1 (fderiv ℝ F) (nullSlice lam ε c x) := hF.fderiv_right le_rfl
  have hD := (hDF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hc
  have hv := hD.clm_apply (hasDerivAt_null_slice_velocity (ε := ε) hlam hq)
  have heq : deriv (fun y => F (nullSlice lam ε c y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ F (nullSlice lam ε c y) (nullSliceVelocity lam ε c y)) := by
    have hqev : ∀ᶠ y : ℝ in 𝓝 x, y + c ≠ 0 :=
      (continuous_id.add continuous_const).continuousAt.eventually_ne hq
    filter_upwards [hc.continuousAt.eventually (hF.eventually (by simp)), hqev] with y hy hqy
    exact (hasDerivAt_null_slice_comp hlam hqy (hy.differentiableAt two_ne_zero)).deriv
  rw [iteratedFDeriv_two_apply]
  exact (hv.congr_of_eventuallyEq heq).deriv

private theorem clm_apply_real_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × ℝ) →L[ℝ] E) (a b : ℝ) :
    L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  have h : (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]

private theorem iteratedFDeriv_real_pair_diag {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F z) (a b : ℝ) :
    iteratedFDeriv ℝ 2 F z ![(a, b), (a, b)] =
      a ^ 2 * iteratedFDeriv ℝ 2 F z ![(1, 0), (1, 0)] +
      2 * a * b * iteratedFDeriv ℝ 2 F z ![(1, 0), (0, 1)] +
      b ^ 2 * iteratedFDeriv ℝ 2 F z ![(0, 1), (0, 1)] := by
  have hsymm := hF.isSymmSndFDerivAt (by simp)
  have hm := hsymm ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [clm_apply_real_pair (fderiv ℝ (fderiv ℝ F) z)]
  simp only [add_apply, smul_apply]
  rw [clm_apply_real_pair (fderiv ℝ (fderiv ℝ F) z (1, 0)),
    clm_apply_real_pair (fderiv ℝ (fderiv ℝ F) z (0, 1)), hm]
  simp only [smul_eq_mul]
  ring

/-- The physical time derivative at fixed radius in the regular null coordinates. -/
theorem deriv_nullPlanePullback_time {lam T r : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : T + r ≠ 0) (hF : DifferentiableAt ℝ F (nullPlaneCoords lam T r)) :
    let z := nullPlaneCoords lam T r
    deriv (fun t => nullPlanePullback lam F t r) T =
      -(T + r)⁻¹ * fderiv ℝ F z (1, 0) +
        (2 * r / (lam * (T + r) ^ 2)) * fderiv ℝ F z (0, 1) := by
  rw [null_plane_time_slice,
    (hasDerivAt_null_slice_comp hlam hq ((null_slice_time lam T r).symm ▸ hF)).deriv, null_slice_time]
  simp only [nullSliceVelocity, mul_one]
  rw [clm_apply_real_pair]
  rfl

/-- The physical radial derivative at fixed time in the regular null coordinates. -/
theorem deriv_nullPlanePullback_radius {lam T r : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : T + r ≠ 0) (hF : DifferentiableAt ℝ F (nullPlaneCoords lam T r)) :
    let z := nullPlaneCoords lam T r
    deriv (fun ρ => nullPlanePullback lam F T ρ) r =
      -(T + r)⁻¹ * fderiv ℝ F z (1, 0) -
        (2 * T / (lam * (T + r) ^ 2)) * fderiv ℝ F z (0, 1) := by
  rw [null_plane_radius_slice, (hasDerivAt_null_slice_comp hlam (add_comm T r ▸ hq)
    ((null_slice_radius lam T r).symm ▸ hF)).deriv, null_slice_radius]
  simp only [nullSliceVelocity, add_comm r T]
  rw [clm_apply_real_pair]
  simp only [smul_eq_mul,
    mul_neg, mul_one, neg_mul, neg_div, sub_eq_add_neg]

/-- The scaled time-minus-radial derivative pairing of two physical pullbacks. -/
theorem scaled_nullPlane_bracket {lam T r : ℝ} {F K : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : T + r ≠ 0)
    (hF : DifferentiableAt ℝ F (nullPlaneCoords lam T r))
    (hK : DifferentiableAt ℝ K (nullPlaneCoords lam T r)) :
    let q := T + r
    let z := nullPlaneCoords lam T r
    lam * q ^ 2 *
      (deriv (fun t => nullPlanePullback lam F t r) T *
        deriv (fun t => nullPlanePullback lam K t r) T -
      deriv (fun ρ => nullPlanePullback lam F T ρ) r *
        deriv (fun ρ => nullPlanePullback lam K T ρ) r) =
      -2 * (fderiv ℝ F z (1, 0) * fderiv ℝ K z (0, 1) +
        fderiv ℝ F z (0, 1) * fderiv ℝ K z (1, 0)) -
      4 * z.2 * fderiv ℝ F z (0, 1) * fderiv ℝ K z (0, 1) := by
  dsimp only
  rw [deriv_nullPlanePullback_time hlam hq hF, deriv_nullPlanePullback_time hlam hq hK,
    deriv_nullPlanePullback_radius hlam hq hF, deriv_nullPlanePullback_radius hlam hq hK]
  rw [show (nullPlaneCoords lam T r).2 = (T - r) / (lam * (T + r)) from rfl]
  field_simp [hlam, hq]
  ring

/-- The scaled radial wave operator `∂_T² - ∂_r² - (2/r) ∂_r` on a physical pullback. -/
theorem scaled_nullPlane_wave {lam T r : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : T + r ≠ 0) (hr : r ≠ 0)
    (hF : ContDiffAt ℝ 2 F (nullPlaneCoords lam T r)) :
    let q := T + r
    let z := nullPlaneCoords lam T r
    let d := 1 - lam * z.2
    lam * q ^ 2 *
      (deriv (deriv (fun t => nullPlanePullback lam F t r)) T -
        deriv (deriv (fun ρ => nullPlanePullback lam F T ρ)) r -
        (2 / r) * deriv (fun ρ => nullPlanePullback lam F T ρ) r) =
      (4 * lam / d) * fderiv ℝ F z (1, 0) +
        (8 * lam * z.2 / d) * fderiv ℝ F z (0, 1) -
        4 * iteratedFDeriv ℝ 2 F z ![(1, 0), (0, 1)] -
        4 * z.2 * iteratedFDeriv ℝ 2 F z ![(0, 1), (0, 1)] := by
  have htime : deriv (deriv (fun t => nullPlanePullback lam F t r)) T =
      iteratedFDeriv ℝ 2 F (nullPlaneCoords lam T r)
        ![nullSliceVelocity lam 1 r T, nullSliceVelocity lam 1 r T] +
      fderiv ℝ F (nullPlaneCoords lam T r)
        (1 / (T + r) ^ 2, -(2 / (T + r)) * (2 * 1 * r / (lam * (T + r) ^ 2))) := by
    rw [null_plane_time_slice,
      deriv_deriv_null_slice_comp hlam hq ((null_slice_time lam T r).symm ▸ hF), null_slice_time]
  have hradius : deriv (deriv (fun ρ => nullPlanePullback lam F T ρ)) r =
      iteratedFDeriv ℝ 2 F (nullPlaneCoords lam T r)
        ![nullSliceVelocity lam (-1) T r, nullSliceVelocity lam (-1) T r] +
      fderiv ℝ F (nullPlaneCoords lam T r)
        (1 / (r + T) ^ 2, -(2 / (r + T)) * (2 * (-1) * T / (lam * (r + T) ^ 2))) := by
    rw [null_plane_radius_slice, deriv_deriv_null_slice_comp hlam (add_comm T r ▸ hq)
      ((null_slice_radius lam T r).symm ▸ hF), null_slice_radius]
  have hd : 1 - lam * (nullPlaneCoords lam T r).2 = 2 * r / (T + r) := by
    change 1 - lam * ((T - r) / (lam * (T + r))) = _
    field_simp [hlam, hq]
    ring
  dsimp only
  rw [htime, hradius, deriv_nullPlanePullback_radius hlam hq (hF.differentiableAt two_ne_zero), hd]
  simp only [nullSliceVelocity, add_comm r T]
  rw [iteratedFDeriv_real_pair_diag hF _ (2 * 1 * r / (lam * (T + r) ^ 2)),
    iteratedFDeriv_real_pair_diag hF _ (2 * (-1) * T / (lam * (T + r) ^ 2))]
  simp only [clm_apply_real_pair _ (1 / (T + r) ^ 2), smul_eq_mul]
  rw [show (nullPlaneCoords lam T r).2 = (T - r) / (lam * (T + r)) from rfl]
  field_simp [hlam, hq, hr]
  ring

/-- The radial wave operator on a physical pullback, in the unscaled convention. -/
theorem nullPlane_wave {lam T r : ℝ} {F : ℝ × ℝ → ℝ}
    (hlam : lam ≠ 0) (hq : T + r ≠ 0) (hr : r ≠ 0)
    (hF : ContDiffAt ℝ 2 F (nullPlaneCoords lam T r)) :
    let q := T + r
    let z := nullPlaneCoords lam T r
    let d := 1 - lam * z.2
    deriv (deriv (fun t => nullPlanePullback lam F t r)) T -
      deriv (deriv (fun ρ => nullPlanePullback lam F T ρ)) r -
      (2 / r) * deriv (fun ρ => nullPlanePullback lam F T ρ) r =
      ((4 * lam / d) * fderiv ℝ F z (1, 0) +
        (8 * lam * z.2 / d) * fderiv ℝ F z (0, 1) -
        4 * iteratedFDeriv ℝ 2 F z ![(1, 0), (0, 1)] -
        4 * z.2 * iteratedFDeriv ℝ 2 F z ![(0, 1), (0, 1)]) / (lam * q ^ 2) := by
  dsimp only
  apply (eq_div_iff (mul_ne_zero hlam (pow_ne_zero _ hq))).2
  rw [mul_comm]
  exact scaled_nullPlane_wave hlam hq hr hF

end NLW

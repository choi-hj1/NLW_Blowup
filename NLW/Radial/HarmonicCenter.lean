module

public import NLW.Statement
import NLW.Radial.EvenAxis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regular spatial modes at the radial center

Multiplying a solid harmonic by an even radial quotient reconstructs the
regular mode in Cartesian coordinates. Its Laplacian is computed in the
ambient three-dimensional Euclidean space.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- A smooth profile that is even on an open symmetric interval gives a
smooth spatial mode on the full corresponding open ball, including its center. -/
theorem contDiffOn_solid_mul_even_comp_norm {R : ℝ} (hR : 0 < R)
    {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Ioo (-R) R))
    (heven : ∀ r ∈ Ioo (-R) R, u (-r) = u r) :
    ContDiffOn ℝ ∞ (fun x : Space ↦ P x * u ‖x‖) (Metric.ball 0 R) := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨R / 2, 3 * R / 4, by linarith only [hR], by linarith only [hR]⟩
  let v : ℝ → ℝ := fun r ↦ χ r * u r
  have hzero (r : ℝ) (hr : 3 * R / 4 ≤ |r|) : v r = 0 := by
    have hc : χ r = 0 :=
      χ.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hr)
    change χ r * u r = 0
    rw [hc, zero_mul]
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : r ∈ Ioo (-R) R
    · exact χ.contDiff.contDiffAt.mul (hu.contDiffAt (isOpen_Ioo.mem_nhds hr))
    · have hlarge : 3 * R / 4 < |r| :=
        lt_of_lt_of_le (by linarith only [hR]) (le_of_not_gt fun h ↦ hr (abs_lt.mp h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hlarge)
        fun s hs ↦ hzero s hs.le
  have hveven : Function.Even v := by
    intro r
    by_cases hr : r ∈ Ioo (-R) R
    · change χ (-r) * u (-r) = χ r * u r
      rw [χ.neg, heven r hr]
    · have hlarge : 3 * R / 4 ≤ |r| :=
        (show 3 * R / 4 ≤ R by linarith only [hR]).trans
          (le_of_not_gt fun h ↦ hr (abs_lt.mp h))
      rw [hzero r hlarge, hzero (-r) (by rwa [abs_neg])]
  intro x hx
  have hrad : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hxzero : x = 0
  · subst x
    apply (hP.mul (contDiff_even_comp_norm hv hveven)).contDiffAt.congr_of_eventuallyEq
    have hnear := Metric.ball_mem_nhds (0 : Space) (show 0 < R / 2 by linarith only [hR])
    filter_upwards [hnear] with y hy
    have hc : χ ‖y‖ = 1 := χ.one_of_mem_closedBall (by
      have hy' : ‖y‖ < R / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]
        using hy'.le)
    change P y * u ‖y‖ = P y * (χ ‖y‖ * u ‖y‖)
    rw [hc, one_mul]
  · exact hP.contDiffAt.mul
      ((hu.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr hR) (norm_nonneg x), hrad⟩)).comp x
          (contDiffAt_norm ℝ hxzero))

/-- Evaluating a homogeneous function on the unit direction and multiplying
by the radial power recovers its solid value at each nonzero point. -/
theorem solid_eq_radial_pow_mul_unit {l : ℕ} {P : Space → ℝ}
    (hhom : ∀ (r : ℝ) (x : Space), 0 < r → P (r • x) = r ^ l * P x)
    {x : Space} (hx : x ≠ 0) :
    P x = ‖x‖ ^ l * P (‖x‖⁻¹ • x) := by
  have hr := norm_pos_iff.mpr hx
  rw [← hhom ‖x‖ (‖x‖⁻¹ • x) hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- Euler's identity for a differentiable positively homogeneous spatial function. -/
theorem fderiv_apply_self_of_homogeneous {l : ℕ} {P : Space → ℝ} {x : Space}
    (hP : DifferentiableAt ℝ P x)
    (hhom : ∀ (r : ℝ) (x : Space), 0 < r → P (r • x) = r ^ l * P x) :
    fderiv ℝ P x x = (l : ℝ) * P x := by
  have hline : HasDerivAt (fun r : ℝ ↦ r • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hleft := hP.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ x).symm
  have hright : HasDerivAt (fun r : ℝ ↦ r ^ l * P x) ((l : ℝ) * P x) 1 := by
    simpa only [one_pow, mul_one] using (hasDerivAt_pow l (1 : ℝ)).mul_const (P x)
  have heq : (fun r : ℝ ↦ P (r • x)) =ᶠ[𝓝 (1 : ℝ)] (fun r ↦ r ^ l * P x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact hhom r x hr
  exact hleft.deriv.symm.trans (heq.deriv_eq.trans hright.deriv)

private theorem hasFDerivAt_space_norm {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hfun : (fun y : Space ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x), ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
    smul_smul] at h
  convert h using 2
  field_simp [norm_ne_zero_iff.mpr hx]

private theorem fderiv_radial {u : ℝ → ℝ} {x : Space}
    (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖) :
    fderiv ℝ (fun y : Space ↦ u ‖y‖) x = (deriv u ‖x‖ / ‖x‖) • innerSL ℝ x := by
  rw [div_eq_mul_inv, ← smul_smul]
  exact (hu.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_space_norm hx)).fderiv

private theorem hasFDerivAt_fderiv_apply {F : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) (e : Space) :
    HasFDerivAt (fun y ↦ fderiv ℝ F y e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
    ((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

private theorem second_eq_fderiv_fderiv_apply {F : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) (e : Space) :
    iteratedFDeriv ℝ 2 F x ![e, e] = fderiv ℝ (fun y ↦ fderiv ℝ F y e) x e := by
  rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_apply hF e).fderiv]
  rfl

private theorem laplacian_mul_space {F G : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    Laplacian.laplacian (fun y ↦ F y * G y) x =
      G x * Laplacian.laplacian F x + F x * Laplacian.laplacian G x +
      2 * ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
        fderiv ℝ G x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnear := (hF.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).and
    (hG.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))
  have hsecond (e : Space) :
      iteratedFDeriv ℝ 2 (fun y ↦ F y * G y) x ![e, e] =
        G x * iteratedFDeriv ℝ 2 F x ![e, e] + F x * iteratedFDeriv ℝ 2 G x ![e, e] +
          2 * (fderiv ℝ F x e * fderiv ℝ G x e) := by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ F z * G z) y e) =ᶠ[𝓝 x]
        (fun y ↦ G y * fderiv ℝ F y e + F y * fderiv ℝ G y e) := by
      filter_upwards [hnear] with y hy
      have hd := ((hy.1.differentiableAt (by norm_num)).hasFDerivAt.mul
        (hy.2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [show fderiv ℝ (fun z ↦ F z * G z) y = _ from hd]
      simp only [add_apply, smul_apply, smul_eq_mul,
        add_comm]
    have hd := (((hG.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hasFDerivAt_fderiv_apply hF e)).add
      ((hF.differentiableAt (by norm_num)).hasFDerivAt.mul
        (hasFDerivAt_fderiv_apply hG e))).fderiv
    rw [second_eq_fderiv_fderiv_apply (hF.mul hG), heq.fderiv_eq,
      show fderiv ℝ (fun y ↦ G y * fderiv ℝ F y e + F y * fderiv ℝ G y e) x = _ from hd,
      second_eq_fderiv_fderiv_apply hF, second_eq_fderiv_fderiv_apply hG,
      (hasFDerivAt_fderiv_apply hF e).fderiv, (hasFDerivAt_fderiv_apply hG e).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis G b]
  change (∑ i, _) = _ + _ + 2 * ∑ i, fderiv ℝ F x (b i) * fderiv ℝ G x (b i)
  simp only [hsecond, Finset.sum_add_distrib, Finset.mul_sum]

private theorem laplacian_comp_space_norm {u : ℝ → ℝ} {x : Space}
    (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u ‖x‖) :
    Laplacian.laplacian (fun y : Space ↦ u ‖y‖) x =
      deriv (deriv u) ‖x‖ + 2 * (deriv u ‖x‖ / ‖x‖) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let q := fun r : ℝ ↦ deriv u r / r
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG := hu.comp x (contDiffAt_norm ℝ (n := 2) hx)
  have hq : HasDerivAt q
      ((deriv (deriv u) ‖x‖ * ‖x‖ - deriv u ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
    have hd : ContDiffAt ℝ 1 (deriv u) ‖x‖ := hu.derivWithin le_rfl
    simpa only [mul_one] using
      (hd.differentiableAt one_ne_zero).hasDerivAt.fun_div (hasDerivAt_id' ‖x‖) hr
  have hnear : ∀ᶠ y : Space in 𝓝 x, ContDiffAt ℝ 2 u ‖y‖ ∧ y ≠ 0 :=
    ((continuous_norm.continuousAt (x := x)).tendsto.eventually
      (hu.eventually (by norm_num))).and
      (isOpen_ne.mem_nhds hx : {y : Space | y ≠ 0} ∈ 𝓝 x)
  have hsecond (e : Space) :
      iteratedFDeriv ℝ 2 (fun y : Space ↦ u ‖y‖) x ![e, e] =
        (((deriv (deriv u) ‖x‖ * ‖x‖ - deriv u ‖x‖) / ‖x‖ ^ 2) / ‖x‖) *
          inner ℝ x e ^ 2 + q ‖x‖ * ‖e‖ ^ 2 := by
    have heq : (fun y : Space ↦ fderiv ℝ (fun z : Space ↦ u ‖z‖) y e) =ᶠ[𝓝 x]
        (fun y ↦ q ‖y‖ * inner ℝ e y) := by
      filter_upwards [hnear] with y hy
      rw [fderiv_radial hy.2 (hy.1.differentiableAt (by norm_num)),
        smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm y e]
    have hd := ((hq.comp_hasFDerivAt x (hasFDerivAt_space_norm hx)).mul
      (innerSL ℝ e).hasFDerivAt).fderiv
    rw [second_eq_fderiv_fderiv_apply (F := fun y : Space ↦ u ‖y‖) hG e, heq.fderiv_eq,
      show fderiv ℝ (fun y : Space ↦ q ‖y‖ * inner ℝ e y) x = _ from hd]
    simp only [add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm e x, Function.comp_apply, div_eq_mul_inv]
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, _) = _
  simp only [hsecond, Finset.sum_add_distrib, ← Finset.mul_sum, b.norm_eq_one, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b.sum_sq_inner_left]
  dsimp [q]
  field_simp [hr]
  ring

/-- In three dimensions, multiplying a degree-l homogeneous harmonic
function by a radial profile gives the radial Laplacian with coefficient
`2 * l + 2`. The identity uses only local `C²` regularity at the evaluation points. -/
theorem laplacian_solid_harmonic_mul_comp_norm {l : ℕ} {P : Space → ℝ}
    {u : ℝ → ℝ} {x : Space} (hx : x ≠ 0) (hP : ContDiffAt ℝ 2 P x)
    (hharm : Laplacian.laplacian P x = 0)
    (hhom : ∀ (r : ℝ) (y : Space), 0 < r → P (r • y) = r ^ l * P y)
    (hu : ContDiffAt ℝ 2 u ‖x‖) :
    Laplacian.laplacian (fun y : Space ↦ P y * u ‖y‖) x =
      P x * (deriv (deriv u) ‖x‖ + (2 * (l : ℝ) + 2) * (deriv u ‖x‖ / ‖x‖)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcross :
      (∑ i, fderiv ℝ P x (b i) * fderiv ℝ (fun y : Space ↦ u ‖y‖) x (b i)) =
        (deriv u ‖x‖ / ‖x‖) * fderiv ℝ P x x := by
    calc
      _ = (deriv u ‖x‖ / ‖x‖) *
          ∑ i, inner ℝ (b i) x * fderiv ℝ P x (b i) := by
        rw [fderiv_radial hx (hu.differentiableAt (by norm_num)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
          real_inner_comm x (b i)]
        ring
      _ = _ := by
        congr 1
        calc
          _ = fderiv ℝ P x (∑ i, inner ℝ (b i) x • b i) := by
            rw [map_sum]
            simp only [map_smul, smul_eq_mul]
          _ = _ := by rw [b.sum_repr' x]
  rw [laplacian_mul_space (G := fun y : Space ↦ u ‖y‖) hP
      (hu.comp x (contDiffAt_norm ℝ (n := 2) hx)), hharm,
    laplacian_comp_space_norm hx hu, hcross,
    fderiv_apply_self_of_homogeneous (hP.differentiableAt (by norm_num)) hhom]
  ring

end NLW

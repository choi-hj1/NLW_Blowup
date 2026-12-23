module

public import NLW.Radial.HyperbolicBallCoefficientBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.ComplexModeReconstruction
import all NLW.Radial.PhysicalBallEllipticJets
import NLW.Radial.EvenAxis
import NLW.Radial.Interior
import NLW.Radial.CutScale
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import all NLW.Radial.HyperbolicBallCover
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The acoustic ball operator in boosted Cartesian coordinates -/

public section

open Filter InnerProductSpace Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

/-- Radius from the original pole in the spatial hyperboloid chart centered at `y`. -/
@[expose] noncomputable def acousticChartRadius (y x : Space) : ℝ :=
  Real.arsinh ‖joinedHyperboloidBoost x y‖

/-- The radial velocity in the boosted chart, expressed by its smooth quotient
at the pole. -/
@[expose] noncomputable def acousticChartVelocity (v : ℝ → ℝ) (y x : Space) : Space :=
  let r := acousticChartRadius y x
  (dslope v 0 r / sinhc r) • (Real.cosh r • x - y)

/-- The Euclidean principal symbol of the spatial operator in a boosted chart. -/
@[expose] noncomputable def acousticChartSpatialSymbol (α : ℝ) (v : ℝ → ℝ)
    (y x p : Space) : ℝ :=
  let r := acousticChartRadius y x
  ‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2 -
    (2 * α / (1 - v r ^ 2)) * ⟪acousticChartVelocity v y x, p⟫_ℝ ^ 2

private theorem chart_time_pos (x : Space) : 0 < joinedHyperboloidTime x :=
  Real.sqrt_pos.2 (by positivity)

private theorem chart_time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem chart_dslope_eq_modeTaylorQuotient {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    dslope v 0 = modeTaylorQuotient v := by
  funext t
  by_cases ht : t = 0
  · subst t
    simp [modeTaylorQuotient]
  · rw [dslope_of_ne _ ht, slope_def_field, sub_zero, modeTaylorQuotient_eq hv ht]

private theorem chart_boost_smooth (y : Space) :
    ContDiff ℝ ∞ (fun x => joinedHyperboloidBoost x y) := by
  exact contDiff_joinedHyperboloidBoost.comp (contDiff_id.prodMk contDiff_const)

/-- Even smooth functions of the radius are smooth through the pole. -/
theorem contDiff_even_comp_acousticChartRadius {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g) (y : Space) :
    ContDiff ℝ ∞ (fun x => g (acousticChartRadius y x)) := by
  have h : Function.Even (g ∘ Real.arsinh) := fun s => by
    simp only [Function.comp_apply, Real.arsinh_neg, he.eq]
  exact (contDiff_even_comp_norm (hg.comp Real.contDiff_arsinh) h).comp (chart_boost_smooth y)

/-- The velocity coefficient is smooth through the original pole. -/
theorem contDiff_acousticChartVelocity {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (y : Space) :
    ContDiff ℝ ∞ (acousticChartVelocity v y) := by
  unfold acousticChartVelocity
  dsimp only
  rw [chart_dslope_eq_modeTaylorQuotient hv]
  have hq : ContDiff ℝ ∞ (fun r => modeTaylorQuotient v r / sinhc r) :=
    (contDiff_modeTaylorQuotient hv).div contDiff_sinhc (fun r => (sinhc_pos r).ne')
  have he : Function.Even (fun r => modeTaylorQuotient v r / sinhc r) := fun r => by
    simp only [(modeTaylorQuotient_even ho).eq, sinhc_even.eq]
  exact (contDiff_even_comp_acousticChartRadius hq he y).smul
    (((contDiff_even_comp_acousticChartRadius Real.contDiff_cosh Real.cosh_neg y).smul
      contDiff_id).sub contDiff_const)

/-- Away from the pole the smooth velocity is the radial slope times the
hyperboloid-metric gradient of the chart radius. -/
theorem acousticChartVelocity_eq_radialField {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x y : Space}
    (hr : 0 < acousticChartRadius y x) :
    acousticChartVelocity v y x = v (acousticChartRadius y x) •
      normalizedHyperbolicRadialField ((joinedHyperboloidTime y)⁻¹ • y)
        (joinedHyperboloidTime y)⁻¹ x := by
  let r := acousticChartRadius y x
  let T := joinedHyperboloidTime y
  let q := normalizedHyperbolicCosh (T⁻¹ • y) x
  have hT := chart_time_pos y
  have hq : q = Real.cosh r / T := by
    have h := cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized x y
    change Real.cosh r = T * q at h
    rw [h]
    exact (mul_div_cancel_left₀ _ hT.ne').symm
  have hs : Real.sqrt (q ^ 2 - (T⁻¹) ^ 2) = Real.sinh r / T := by
    rw [hq, ← one_div, div_pow, div_pow, one_pow, ← sub_div, ← Real.sinh_sq,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hr.le),
      Real.sqrt_sq hT.le]
  have hc : q • x - T⁻¹ • y = T⁻¹ • (Real.cosh r • x - y) := by
    rw [hq, smul_sub, smul_smul, div_eq_inv_mul]
  change (dslope v 0 r / sinhc r) • (Real.cosh r • x - y) =
    v r • (Real.sqrt (q ^ 2 - (T⁻¹) ^ 2))⁻¹ • (q • x - T⁻¹ • y)
  rw [hs, hc, chart_dslope_eq_modeTaylorQuotient hv, modeTaylorQuotient_eq hv hr.ne', ho.map_zero, sub_zero, div_div,
    mul_sinhc, smul_smul, smul_smul]
  congr 1
  change v r / Real.sinh r = _
  have ht : T ≠ 0 := hT.ne'
  field_simp [(Real.sinh_pos_iff.mpr hr).ne', ht]

/-- The radial velocity vanishes at the original pole. -/
theorem acousticChartVelocity_eq_zero_of_radius_eq_zero {v : ℝ → ℝ} {x y : Space}
    (hr : acousticChartRadius y x = 0) :
    acousticChartVelocity v y x = 0 := by
  have hz : joinedHyperboloidBoost x y = 0 :=
    norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp hr)
  have hxy : x = y := by
    rw [← joinedHyperboloidBoost_neg_inverse x y, hz, boost_pole]
  unfold acousticChartVelocity
  dsimp only
  rw [hr, Real.cosh_zero, one_smul, hxy, sub_self, smul_zero]

private theorem dual_pairing_sq_le {x V p : Space}
    (hV : ‖V‖ ^ 2 - ⟪V, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1) :
    ⟪V, p⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2 := by
  let d := 1 + ‖x‖ ^ 2
  let a := ⟪x, p⟫_ℝ
  let b := ⟪V, p⟫_ℝ
  let c := ⟪V, x⟫_ℝ
  let W := p + a • x - b • V
  have hd : 0 < d := by dsimp [d]; positivity
  have hW : 0 ≤ ‖W‖ ^ 2 - ⟪W, x⟫_ℝ ^ 2 / d := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm W x) 2
    rw [sq_abs, mul_pow] at h
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    exact h.trans (by dsimp [d]; nlinarith only [sq_nonneg ‖W‖])
  have hWx : ⟪W, x⟫_ℝ = a * d - b * c := by
    dsimp only [W, a, b, c, d]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm p x]
    ring
  have hWW : ‖W‖ ^ 2 =
      ‖p‖ ^ 2 + a ^ 2 * (‖x‖ ^ 2 + 2) + b ^ 2 * ‖V‖ ^ 2 -
        2 * b * (b + a * c) := by
    dsimp only [W, a, b, c]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_right,
      real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_comm p x, real_inner_comm p V, real_inner_comm x V]
    ring
  change ‖V‖ ^ 2 - c ^ 2 / d = 1 at hV
  rw [hWx, hWW, show ‖V‖ ^ 2 = 1 + c ^ 2 / d by linarith only [hV],
    show ‖x‖ ^ 2 = d - 1 by dsimp [d]; ring] at hW
  have he : ‖p‖ ^ 2 + a ^ 2 * (d - 1 + 2) + b ^ 2 * (1 + c ^ 2 / d) -
      2 * b * (b + a * c) - (a * d - b * c) ^ 2 / d = ‖p‖ ^ 2 + a ^ 2 - b ^ 2 := by
    field_simp [hd.ne']
    ring
  rw [he] at hW
  exact sub_nonneg.mp hW

/-- A radial ellipticity lower bound propagates to the Euclidean chart symbol.
The same estimate holds at the pole. -/
theorem acousticChartSpatialSymbol_lower_bound {α κ : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (x y p : Space)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hden : 0 < 1 - v (acousticChartRadius y x) ^ 2)
    (hA : κ ≤ radialA α (v (acousticChartRadius y x))) :
    κ * ‖p‖ ^ 2 ≤ acousticChartSpatialSymbol α v y x p := by
  let r := acousticChartRadius y x
  rcases eq_or_lt_of_le (Real.arsinh_nonneg_iff.mpr (norm_nonneg (joinedHyperboloidBoost x y))) with
    hzero | hpos
  · have hu := acousticChartVelocity_eq_zero_of_radius_eq_zero (v := v) hzero.symm
    unfold acousticChartSpatialSymbol
    dsimp only
    rw [hu, inner_zero_left, zero_pow two_ne_zero, mul_zero, sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hκ₁ (sq_nonneg ‖p‖), sq_nonneg ⟪x, p⟫_ℝ]
  · have hu := acousticChartVelocity_eq_radialField hv ho hpos
    let V := normalizedHyperbolicRadialField ((joinedHyperboloidTime y)⁻¹ • y)
      (joinedHyperboloidTime y)⁻¹ x
    have hV : ‖V‖ ^ 2 - ⟪V, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1 :=
      (joinedHyperboloidBoost_radialField_gradient_unit x y hpos).2
    have hQ := dual_pairing_sq_le (p := p) hV
    have hc : 0 ≤ (2 * α / (1 - v r ^ 2)) * v r ^ 2 := by positivity
    have hcoef : 1 - (2 * α / (1 - v r ^ 2)) * v r ^ 2 = radialA α (v r) := by
      unfold radialA
      have hd : 1 - v r ^ 2 ≠ 0 := hden.ne'
      field_simp [hd]
      ring
    unfold acousticChartSpatialSymbol
    dsimp only
    rw [hu, real_inner_smul_left, mul_pow, ← mul_assoc]
    change κ * ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2 -
      (2 * α / (1 - v r ^ 2) * v r ^ 2) * ⟪V, p⟫_ℝ ^ 2
    calc
      _ ≤ κ * (‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hκ
      _ ≤ radialA α (v r) * (‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ _ := by
        rw [← hcoef, sub_mul, one_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hQ hc) _

section Hessian

variable {E G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The second Fréchet derivative under a coordinate change, including the
first derivative of the field applied to the acceleration of the chart. -/
theorem iteratedFDeriv_two_comp_apply_of_contDiff {f : G → H} {g : E → G}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x p q : E) :
    iteratedFDeriv ℝ 2 (f ∘ g) x ![p, q] =
      iteratedFDeriv ℝ 2 f (g x) ![fderiv ℝ g x p, fderiv ℝ g x q] +
        fderiv ℝ f (g x) (iteratedFDeriv ℝ 2 g x ![p, q]) := by
  have hfd := hf.differentiable (by decide)
  have hgd := hg.differentiable (by decide)
  have hff := (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiable (by decide)
  have hgg := (hg.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiable (by decide)
  have he : fderiv ℝ (f ∘ g) = fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) :=
    funext fun z => fderiv_comp z (hfd _) (hgd _)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he]
  have h := fderiv_clm_comp ((hff (g x)).comp x (hgd x)) (hgg x)
  dsimp only [Function.comp_apply] at h
  rw [h, fderiv_comp x (hff _) (hgd x)]
  exact add_comm _ _

end Hessian

/-- The map from original normal coordinates to the boosted Cartesian chart. -/
@[expose] noncomputable def acousticNormalToChart (y w : Space) : Space :=
  joinedHyperboloidBoost (sinhc ‖w‖ • w) (-y)

/-- The map from the boosted Cartesian chart to original normal coordinates. -/
@[expose] noncomputable def acousticChartToNormal (y x : Space) : Space :=
  let z := joinedHyperboloidBoost x y
  dslope Real.arsinh 0 ‖z‖ • z

/-- The normal-to-chart map is smooth, including at the pole. -/
theorem contDiff_acousticNormalToChart (y : Space) :
    ContDiff ℝ ∞ (acousticNormalToChart y) :=
  (chart_boost_smooth (-y)).comp
    ((contDiff_even_comp_norm contDiff_sinhc sinhc_even).smul contDiff_id)

/-- The chart-to-normal map is smooth, including at the pole. -/
theorem contDiff_acousticChartToNormal (y : Space) :
    ContDiff ℝ ∞ (acousticChartToNormal y) := by
  have hd := chart_dslope_eq_modeTaylorQuotient Real.contDiff_arsinh
  unfold acousticChartToNormal
  simp only [hd]
  exact ((contDiff_even_comp_norm (contDiff_modeTaylorQuotient Real.contDiff_arsinh)
    (modeTaylorQuotient_even Real.arsinh_neg)).smul contDiff_id).comp (chart_boost_smooth y)

/-- The original normal radius equals the radial distance in the boost chart. -/
theorem norm_acousticChartToNormal (y x : Space) :
    ‖acousticChartToNormal y x‖ = acousticChartRadius y x := by
  let z := joinedHyperboloidBoost x y
  change ‖dslope Real.arsinh 0 ‖z‖ • z‖ = Real.arsinh ‖z‖
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, smul_zero, norm_zero, Real.arsinh_zero]
  have hn := norm_pos_iff.mpr hz
  rw [dslope_of_ne _ hn.ne', slope_def_field, sub_zero, Real.arsinh_zero, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (Real.arsinh_nonneg_iff.mpr hn.le) hn.le), div_mul_cancel₀ _ hn.ne']

/-- Composing the coordinate maps in the direction used by the operator
pullback gives the original chart point. -/
@[simp] theorem acousticNormalToChart_acousticChartToNormal (y x : Space) :
    acousticNormalToChart y (acousticChartToNormal y x) = x := by
  unfold acousticNormalToChart
  rw [norm_acousticChartToNormal]
  let z := joinedHyperboloidBoost x y
  have h : sinhc (acousticChartRadius y x) • acousticChartToNormal y x = z := by
    change sinhc (Real.arsinh ‖z‖) • dslope Real.arsinh 0 ‖z‖ • z = z
    rcases eq_or_ne z 0 with hz | hz
    · simp only [hz, smul_zero]
    have hn := norm_pos_iff.mpr hz
    rw [smul_smul, dslope_of_ne _ hn.ne', slope_def_field, sub_zero, Real.arsinh_zero,
      sub_zero, ← mul_div_assoc, mul_comm (sinhc _), mul_sinhc, Real.sinh_arsinh,
      div_self hn.ne', one_smul]
  rw [h]
  exact joinedHyperboloidBoost_neg_inverse x y

/-- Coordinate expression obtained by pushing the normal-coordinate principal
directions and the chart acceleration into Euclidean first and second jets. -/
noncomputable def acousticChartOperator (α : ℝ) (v : ℝ → ℝ) (y : Space)
    (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  let w := acousticChartToNormal y x
  let r := ‖w‖
  let G := acousticNormalToChart y
  let J := fderiv ℝ G w
  let B := iteratedFDeriv ℝ 2 G w
  let e := stdOrthonormalBasis ℝ Space
  let H := iteratedFDeriv ℝ 2 (F t) x
  let D := fderiv ℝ (F t) x
  ballAngularScale r * (∑ i, (H ![J (e i), J (e i)] + D (B ![e i, e i]))) +
    ballCartesianHessian α v r * (H ![J w, J w] + D (B ![w, w])) +
    ballCartesianDrift α v r * D (J w) -
    2 * (1 + 2 * α) * modeTaylorQuotient v r *
      fderiv ℝ (fun z => deriv (fun s => F s z) t) x (J w) -
    (1 + 2 * α) * (1 - v r ^ 2) * deriv (fun s => deriv (fun a => F a x) s) t

/-- First-order spatial coefficient of the Euclidean pullback, with the
coordinate acceleration contracted against the normal principal part. -/
noncomputable def acousticChartDrift (α : ℝ) (v : ℝ → ℝ) (y x : Space) : Space :=
  let w := acousticChartToNormal y x
  let r := ‖w‖
  let G := acousticNormalToChart y
  let B := iteratedFDeriv ℝ 2 G w
  let e := stdOrthonormalBasis ℝ Space
  ballAngularScale r • (∑ i, B ![e i, e i]) +
    ballCartesianHessian α v r • B ![w, w] +
    ballCartesianDrift α v r • fderiv ℝ G w w

/-- The Euclidean first-order coefficient is smooth in the chart, including at
the pole. The normal coefficients are evaluated using their smooth quotients. -/
theorem contDiff_acousticChartDrift {α : ℝ} {v : ℝ → ℝ} (y : Space)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hw : ∀ r, 1 - v r ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (acousticChartDrift α v y) := by
  let G := acousticNormalToChart y
  let w := acousticChartToNormal y
  let e := stdOrthonormalBasis ℝ Space
  have hg := contDiff_acousticNormalToChart y
  have hW := contDiff_acousticChartToNormal y
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hg.fderiv_right (by simp)
  have hh : ContDiff ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ G) (w x)) :=
    (hd.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).comp hW
  have h1 : ContDiff ℝ ∞ (fun x => ballAngularScale ‖w x‖) :=
    (contDiff_even_comp_norm contDiff_ballAngularScale even_ballAngularScale).comp hW
  have h2 : ContDiff ℝ ∞ (fun x => ballCartesianHessian α v ‖w x‖) :=
    (contDiff_even_comp_norm (contDiff_ballCartesianHessian hv hw)
      (even_ballCartesianHessian ho)).comp hW
  have h3 : ContDiff ℝ ∞ (fun x => ballCartesianDrift α v ‖w x‖) :=
    (contDiff_even_comp_norm (contDiff_ballCartesianDrift hv hw)
      (even_ballCartesianDrift ho)).comp hW
  have htrace : ContDiff ℝ ∞ (fun x => ∑ i, fderiv ℝ (fderiv ℝ G) (w x) (e i) (e i)) :=
    ContDiff.sum fun _ _ => (hh.clm_apply contDiff_const).clm_apply contDiff_const
  have h := ((h1.smul htrace).add
    (h2.smul ((hh.clm_apply hW).clm_apply hW))).add
    (h3.smul ((hd.comp hW).clm_apply hW))
  unfold acousticChartDrift
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply', Function.comp_apply, G, w, e] using h

/-- The spatial principal term acts on a Euclidean Hessian by contracting the
pushed-forward normal principal directions. -/
noncomputable def acousticChartPrincipalPart (α : ℝ) (v : ℝ → ℝ) (y x : Space)
    (H : Space [×2]→L[ℝ] ℝ) : ℝ :=
  let w := acousticChartToNormal y x
  let J := fderiv ℝ (acousticNormalToChart y) w
  let e := stdOrthonormalBasis ℝ Space
  ballAngularScale ‖w‖ * (∑ i, H ![J (e i), J (e i)]) +
    ballCartesianHessian α v ‖w‖ * H ![J w, J w]

/-- The spatial restriction of the exact pullback separates into the
Euclidean principal contraction and a single spatial drift vector. -/
theorem acousticChartOperator_const_time (α : ℝ) (v : ℝ → ℝ) (y : Space)
    (f : Space → ℝ) (t : ℝ) (x : Space) :
    acousticChartOperator α v y (fun _ => f) t x =
      acousticChartPrincipalPart α v y x (iteratedFDeriv ℝ 2 f x) +
        fderiv ℝ f x (acousticChartDrift α v y x) := by
  have hzero (q : Space) : (0 : Space →L[ℝ] ℝ) q = 0 := rfl
  simp only [acousticChartOperator, acousticChartPrincipalPart, acousticChartDrift,
    deriv_const, fderiv_const_apply, hzero, mul_zero, sub_zero, map_add, map_smul,
    smul_eq_mul, map_sum, Finset.sum_add_distrib]
  ring

/-- Exact pullback of the acoustic ball operator by the boosted chart. The
acceleration terms arise from the coordinate Hessian chain rule. All
coefficients use the smooth normal-coordinate quotients at the pole. -/
theorem acousticCartesianBallOperator_pullback (α : ℝ) (v : ℝ → ℝ) (y : Space)
    (F : ℝ → Space → ℝ) (t : ℝ) (x : Space)
    (hF : ContDiff ℝ 2 (F t))
    (htF : DifferentiableAt ℝ (fun z => deriv (fun s => F s z) t) x) :
    acousticCartesianBallOperator α v (fun s => F s ∘ acousticNormalToChart y)
      t (acousticChartToNormal y x) = acousticChartOperator α v y F t x := by
  let w := acousticChartToNormal y x
  let G := acousticNormalToChart y
  have hG : ContDiff ℝ 2 G := (contDiff_acousticNormalToChart y).of_le (by simp)
  have hop : G w = x := acousticNormalToChart_acousticChartToNormal y x
  have ht : (fun z => deriv (fun s => (F s ∘ G) z) t) =
      (fun z => deriv (fun s => F s z) t) ∘ G := rfl
  have htg : DifferentiableAt ℝ (fun z => deriv (fun s => F s z) t) (G w) :=
    hop.symm ▸ htF
  have hess (a : Space) := iteratedFDeriv_two_comp_apply_of_contDiff hF hG w a a
  have hwdiag (a : Space) : ![a, a] = (fun _ : Fin 2 => a) := by
    funext i
    fin_cases i <;> rfl
  unfold acousticCartesianBallOperator acousticChartOperator
  dsimp only
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, ← hwdiag w, ht,
    fderiv_comp w htg (hG.differentiable (by decide) w),
    fderiv_comp w (hF.differentiable (by decide) (G w)) (hG.differentiable (by decide) w)]
  dsimp only [w, G] at hess hop ⊢
  simp only [hess, hop, ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Euclidean representative of the pullback of a covector by the spatial
differential of the Lorentz boost. -/
@[expose] noncomputable def boostPullbackCovector (x y p : Space) : Space :=
  p + (⟪y, p⟫_ℝ / (1 + joinedHyperboloidTime y)) • y -
    (⟪y, p⟫_ℝ / joinedHyperboloidTime x) • x

/-- Pairing a covector with the boosted tangent agrees with applying the
pulled-back covector to the original tangent. -/
theorem inner_fderiv_joinedHyperboloidBoost (x y p q : Space) :
    ⟪fderiv ℝ (fun z => joinedHyperboloidBoost z y) x q, p⟫_ℝ =
      ⟪q, boostPullbackCovector x y p⟫_ℝ := by
  rw [(boost_hasFDerivAt x y).fderiv]
  change ⟪q + ((1 + joinedHyperboloidTime y)⁻¹ * ⟪y, q⟫_ℝ -
      (joinedHyperboloidTime x)⁻¹ * ⟪x, q⟫_ℝ) • y, p⟫_ℝ =
    ⟪q, p + (⟪y, p⟫_ℝ / (1 + joinedHyperboloidTime y)) • y -
      (⟪y, p⟫_ℝ / joinedHyperboloidTime x) • x⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  rw [real_inner_comm y q, real_inner_comm x q]
  simp only [div_eq_inv_mul]
  ring

/-- The Lorentz boost preserves the inverse-metric norm of covectors. -/
theorem boostPullbackCovector_cometric (x y p : Space) :
    let z := joinedHyperboloidBoost x y
    let P := boostPullbackCovector x y p
    ‖P‖ ^ 2 + ⟪x, P⟫_ℝ ^ 2 = ‖p‖ ^ 2 + ⟪z, p⟫_ℝ ^ 2 := by
  intro z P
  let A := joinedHyperboloidTime x
  let B := joinedHyperboloidTime y
  let b := ⟪y, p⟫_ℝ
  let c := ⟪x, p⟫_ℝ
  let d := ⟪x, y⟫_ℝ
  have hA : A ≠ 0 := (chart_time_pos x).ne'
  have hB : 1 + B ≠ 0 := (add_pos zero_lt_one (chart_time_pos y)).ne'
  have hx : ‖x‖ ^ 2 = A ^ 2 - 1 := by linarith only [chart_time_sq x]
  have hy : ‖y‖ ^ 2 = B ^ 2 - 1 := by linarith only [chart_time_sq y]
  have hp : ‖P‖ ^ 2 = ‖p‖ ^ 2 + (b / (1 + B)) ^ 2 * (B ^ 2 - 1) +
      2 * (b / (1 + B)) * b + (b / A) ^ 2 * (A ^ 2 - 1) -
      2 * (b / A) * (c + (b / (1 + B)) * d) := by
    change ‖p + (b / (1 + B)) • y - (b / A) • x‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_right, real_inner_smul_right, inner_add_left,
      real_inner_smul_left, real_inner_comm y p, real_inner_comm x p,
      real_inner_comm x y, hx, hy]
    change ‖p‖ ^ 2 + 2 * (b / (1 + B) * b) + _ - _ + _ = _
    ring
  have hi : ⟪x, P⟫_ℝ = c + b / (1 + B) * d - b / A * (A ^ 2 - 1) := by
    change ⟪x, p + (b / (1 + B)) • y - (b / A) • x⟫_ℝ = _
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx]
  have hz : ⟪z, p⟫_ℝ = c + (d / (1 + B) - A) * b := by
    change ⟪x + (d / (1 + B) - A) • y, p⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left]
  rw [hp, hi, hz]
  field_simp [hA, hB]
  ring

private noncomputable def normalLift (w : Space) : Space :=
  sinhc ‖w‖ • w

private theorem contDiff_normalLift : ContDiff ℝ ∞ normalLift :=
  (contDiff_even_comp_norm contDiff_sinhc sinhc_even).smul contDiff_id

private theorem hasFDerivAt_norm_of_ne_zero {w : Space} (hw : w ≠ 0) :
    HasFDerivAt norm (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hr := norm_pos_iff.mpr hw
  have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (pow_ne_zero 2 hr.ne')
  rw [Real.sqrt_sq (norm_nonneg w)] at h
  have he : (fun z : Space => Real.sqrt (‖z‖ ^ 2)) = norm :=
    funext fun z => Real.sqrt_sq (norm_nonneg z)
  rw [he] at h
  refine h.congr_fderiv ?_
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  congr 1
  field_simp [hr.ne']

private theorem fderiv_normalLift_apply {w : Space} (hw : w ≠ 0) (q : Space) :
    fderiv ℝ normalLift w q =
      sinhc ‖w‖ • q + (deriv sinhc ‖w‖ * (⟪w, q⟫_ℝ / ‖w‖)) • w := by
  have h := ((contDiff_sinhc.differentiable (by simp) ‖w‖).hasDerivAt
    |>.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).smul (hasFDerivAt_id w)
  change HasFDerivAt normalLift _ w at h
  rw [h.fderiv]
  change _ = _
  simp [ContinuousLinearMap.smulRight_apply, div_eq_inv_mul, mul_comm]

private theorem fderiv_normalLift_zero :
    fderiv ℝ normalLift 0 = ContinuousLinearMap.id ℝ Space := by
  have h := (contDiff_even_comp_norm contDiff_sinhc sinhc_even).differentiable
    (by simp) (0 : Space)
  have hu := h.hasFDerivAt.smul (hasFDerivAt_id (0 : Space))
  change HasFDerivAt normalLift _ 0 at hu
  rw [hu.fderiv]
  ext q
  simp [sinhc_zero]

private theorem deriv_sinhc_mul_add (r : ℝ) :
    sinhc r + deriv sinhc r * r = Real.cosh r := by
  have h : (fun t : ℝ => t * sinhc t) = Real.sinh := funext mul_sinhc
  have hd := (hasDerivAt_id r).mul
    (contDiff_sinhc.differentiable (by simp) r).hasDerivAt
  change HasDerivAt (fun t => t * sinhc t) (1 * sinhc r + r * deriv sinhc r) r at hd
  rw [h] at hd
  simpa only [one_mul, mul_comm r] using hd.deriv.symm.trans (Real.hasDerivAt_sinh r).deriv

private theorem adjoint_fderiv_normalLift_apply {w : Space} (hw : w ≠ 0) (p : Space) :
    (fderiv ℝ normalLift w).adjoint p =
      sinhc ‖w‖ • p + (deriv sinhc ‖w‖ * (⟪w, p⟫_ℝ / ‖w‖)) • w := by
  apply ext_inner_left ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right, fderiv_normalLift_apply hw, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm q w]
  ring

private theorem adjoint_fderiv_acousticNormalToChart (y w p : Space) :
    (fderiv ℝ (acousticNormalToChart y) w).adjoint p =
      (fderiv ℝ normalLift w).adjoint (boostPullbackCovector (normalLift w) (-y) p) := by
  apply ext_inner_left ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪fderiv ℝ ((fun z => joinedHyperboloidBoost z (-y)) ∘ normalLift) w q, p⟫_ℝ = _
  rw [fderiv_comp w ((chart_boost_smooth (-y)).differentiable (by simp) _)
    (contDiff_normalLift.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    inner_fderiv_joinedHyperboloidBoost]

/-- Principal symbol of the exact pullback, obtained by transporting the normal
symbol by the transpose of the chart Jacobian. -/
noncomputable def acousticChartOperatorSymbol (α : ℝ) (v : ℝ → ℝ) (y x p : Space) : ℝ :=
  let w := acousticChartToNormal y x
  acousticBallSpatialSymbol α v w ((fderiv ℝ (acousticNormalToChart y) w).adjoint p)

/-- The chart symbol is the contraction of the pure second-order coefficients
of the pulled-back operator with a Euclidean covector twice. -/
private theorem acousticChartOperatorSymbol_eq_sum (α : ℝ) (v : ℝ → ℝ) (y x p : Space) :
    let w := acousticChartToNormal y x
    let J := fderiv ℝ (acousticNormalToChart y) w
    let e := stdOrthonormalBasis ℝ Space
    acousticChartOperatorSymbol α v y x p =
      ballAngularScale ‖w‖ * (∑ i, ⟪J (e i), p⟫_ℝ ^ 2) +
        ballCartesianHessian α v ‖w‖ * ⟪J w, p⟫_ℝ ^ 2 := by
  intro w J e
  have hsum : (∑ i, ⟪J (e i), p⟫_ℝ ^ 2) = ‖J.adjoint p‖ ^ 2 := by
    simp_rw [← J.adjoint_inner_right]
    calc
      _ = ∑ i, ⟪J.adjoint p, e i⟫_ℝ * ⟪e i, J.adjoint p⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two, real_inner_comm (e i) (J.adjoint p)]
      _ = _ := (e.sum_inner_mul_inner _ _).trans (real_inner_self_eq_norm_sq _)
  unfold acousticChartOperatorSymbol
  change acousticBallSpatialSymbol α v w (J.adjoint p) = _
  rw [hsum, ← J.adjoint_inner_right, acousticBallSpatialSymbol]

/-- Contracting the Euclidean principal part with the square of a covector
recovers the chart symbol. -/
theorem acousticChartPrincipalPart_rankOne (α : ℝ) (v : ℝ → ℝ) (y x p : Space) :
    acousticChartPrincipalPart α v y x
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
        (fun _ => (innerSL ℝ).flip p)) = acousticChartOperatorSymbol α v y x p := by
  rw [acousticChartOperatorSymbol_eq_sum]
  simp only [acousticChartPrincipalPart, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.flip_apply, coe_innerSL_apply, pow_two]

private theorem normalLift_principal_eq {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (w p : Space)
    (hden : 1 - v ‖w‖ ^ 2 ≠ 0) :
    acousticBallSpatialSymbol α v w ((fderiv ℝ normalLift w).adjoint p) =
      (‖p‖ ^ 2 + ⟪normalLift w, p⟫_ℝ ^ 2) -
        (1 - radialA α (v ‖w‖)) * (Real.cosh ‖w‖ * (⟪w, p⟫_ℝ / ‖w‖)) ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [acousticBallSpatialSymbol_zero, fderiv_normalLift_zero]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, normalLift,
      smul_zero, inner_zero_left, zero_pow two_ne_zero, add_zero,
      zero_div, mul_zero, sub_zero]
  let r := ‖w‖
  let s := sinhc r
  let C := Real.cosh r
  let a := ⟪w, p⟫_ℝ / r
  let k := deriv sinhc r * a
  let W := s • p + k • w
  have hr := norm_pos_iff.mpr hw
  have hs : s ≠ 0 := (sinhc_pos r).ne'
  have hd : s + deriv sinhc r * r = C := deriv_sinhc_mul_add r
  have ha : ⟪w, p⟫_ℝ = a * r := by dsimp only [a]; rw [div_mul_cancel₀ _ hr.ne']
  have hW : ⟪w, W⟫_ℝ / r = C * a := by
    dsimp only [W]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ha]
    change (s * (a * r) + k * r ^ 2) / r = C * a
    rw [← hd]
    dsimp only [k]
    have hr' : r ≠ 0 := hr.ne'
    field_simp [hr']
  have hWn : ‖W‖ ^ 2 = s ^ 2 * (‖p‖ ^ 2 - a ^ 2) + (C * a) ^ 2 := by
    dsimp only [W]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_comm w p, ha, ← hd]
    change s ^ 2 * ‖p‖ ^ 2 + 2 * (s * (k * (a * r))) + k ^ 2 * r ^ 2 = _
    dsimp only [k]
    ring
  have hN : ‖p‖ ^ 2 + ⟪normalLift w, p⟫_ℝ ^ 2 = (C * a) ^ 2 + (‖p‖ ^ 2 - a ^ 2) := by
    unfold normalLift
    rw [real_inner_smul_left, ha]
    have hsr : s * r = Real.sinh r := (mul_comm s r).trans (mul_sinhc r)
    have hC : C ^ 2 = 1 + Real.sinh r ^ 2 := Real.cosh_sq' r
    change ‖p‖ ^ 2 + (s * (a * r)) ^ 2 = _
    rw [show s * (a * r) = (s * r) * a by ring, hsr, mul_pow, mul_pow, hC]
    ring
  rw [adjoint_fderiv_normalLift_apply hw, acousticBallSpatialSymbol_eq_polar hv ho hw hden]
  change radialA α (v r) * (⟪w, W⟫_ℝ / r) ^ 2 +
    (s ^ 2)⁻¹ * (‖W‖ ^ 2 - (⟪w, W⟫_ℝ / r) ^ 2) = _
  rw [hN, hW, hWn, add_sub_cancel_right, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hs), one_mul]
  ring

private theorem normalLift_acousticChartToNormal (y x : Space) :
    normalLift (acousticChartToNormal y x) = joinedHyperboloidBoost x y := by
  let z := joinedHyperboloidBoost x y
  unfold normalLift
  rw [norm_acousticChartToNormal]
  change sinhc (Real.arsinh ‖z‖) • dslope Real.arsinh 0 ‖z‖ • z = z
  rcases eq_or_ne z 0 with hz | hz
  · simp only [hz, smul_zero]
  have hn := norm_pos_iff.mpr hz
  rw [smul_smul, dslope_of_ne _ hn.ne', slope_def_field, sub_zero, Real.arsinh_zero,
    sub_zero, ← mul_div_assoc, mul_comm (sinhc _), mul_sinhc, Real.sinh_arsinh,
    div_self hn.ne', one_smul]

private theorem fderiv_normalLift_radial (w : Space) :
    fderiv ℝ normalLift w w = Real.cosh ‖w‖ • w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [map_zero, smul_zero]
  have hr := norm_pos_iff.mpr hw
  rw [fderiv_normalLift_apply hw, real_inner_self_eq_norm_sq, ← add_smul, ← deriv_sinhc_mul_add]
  congr 1
  field_simp [hr.ne']

private theorem fderiv_boost_neg_radial (z y : Space) :
    fderiv ℝ (fun u => joinedHyperboloidBoost u (-y)) z
      (joinedHyperboloidTime z • z) =
      joinedHyperboloidTime z • joinedHyperboloidBoost z (-y) - y := by
  let T := joinedHyperboloidTime z
  let S := joinedHyperboloidTime (-y)
  have hT : T ≠ 0 := (chart_time_pos z).ne'
  rw [(boost_hasFDerivAt z (-y)).fderiv]
  change T • z + ((1 + S)⁻¹ * ⟪-y, T • z⟫_ℝ - T⁻¹ * ⟪z, T • z⟫_ℝ) • (-y) =
    T • (z + (⟪z, -y⟫_ℝ / (1 + S) - T) • (-y)) - y
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    smul_add, smul_smul, add_sub_assoc]
  congr 1
  calc
    _ = (T * (⟪z, -y⟫_ℝ / (1 + S) - T) + 1) • (-y) := by
      congr 1
      have he : T⁻¹ * (T * ‖z‖ ^ 2) = ‖z‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hT, one_mul]
      rw [he, show ‖z‖ ^ 2 = T ^ 2 - 1 by linarith only [chart_time_sq z],
        real_inner_comm z (-y), div_eq_inv_mul]
      ring
    _ = _ := by rw [add_smul, one_smul]; rfl

/-- The transported mixed derivative direction is the smooth chart velocity. -/
theorem acousticChartVelocity_eq_pushforward (v : ℝ → ℝ) (y x : Space) :
    let w := acousticChartToNormal y x
    acousticChartVelocity v y x =
      dslope v 0 ‖w‖ • fderiv ℝ (acousticNormalToChart y) w w := by
  intro w
  let r := acousticChartRadius y x
  have hw : ‖w‖ = r := norm_acousticChartToNormal y x
  rcases eq_or_ne w 0 with hw₀ | hw₀
  · have hr : r = 0 := by rw [← hw, hw₀, norm_zero]
    rw [acousticChartVelocity_eq_zero_of_radius_eq_zero hr, hw₀, map_zero, smul_zero]
  have hs : sinhc r ≠ 0 := (sinhc_pos r).ne'
  let z := normalLift w
  have Hz : joinedHyperboloidTime z = Real.cosh r := by
    rw [show z = joinedHyperboloidBoost x y from normalLift_acousticChartToNormal y x]
    exact (Real.cosh_arsinh _).symm
  have hD : fderiv ℝ (acousticNormalToChart y) w =
      (fderiv ℝ (fun a => joinedHyperboloidBoost a (-y)) z).comp (fderiv ℝ normalLift w) :=
    fderiv_comp w ((chart_boost_smooth (-y)).differentiable (by simp) _)
      (contDiff_normalLift.differentiable (by simp) _)
  have hz : sinhc r • w = z := by rw [← hw]; rfl
  have hP : sinhc r • fderiv ℝ (acousticNormalToChart y) w w = Real.cosh r • x - y := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_normalLift_radial, hw, ← map_smul,
      smul_comm (sinhc r) (Real.cosh r), hz]
    rw [← Hz, fderiv_boost_neg_radial]
    change joinedHyperboloidTime z • acousticNormalToChart y w - y = _
    rw [acousticNormalToChart_acousticChartToNormal, Hz]
  unfold acousticChartVelocity
  dsimp only
  rw [hw, ← hP, smul_smul, div_mul_cancel₀ _ hs]

/-- The principal symbol of the exact pullback equals the inverse hyperboloid
metric corrected by the rank-one acoustic velocity term. -/
theorem acousticChartOperatorSymbol_eq_spatialSymbol {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (x y p : Space)
    (hden : 1 - v (acousticChartRadius y x) ^ 2 ≠ 0) :
    acousticChartOperatorSymbol α v y x p = acousticChartSpatialSymbol α v y x p := by
  let w := acousticChartToNormal y x
  let P := boostPullbackCovector (normalLift w) (-y) p
  let r := acousticChartRadius y x
  have hw : ‖w‖ = r := norm_acousticChartToNormal y x
  have he := boostPullbackCovector_cometric (normalLift w) (-y) p
  change ‖P‖ ^ 2 + ⟪normalLift w, P⟫_ℝ ^ 2 = ‖p‖ ^ 2 + ⟪acousticNormalToChart y w, p⟫_ℝ ^ 2 at he
  rw [acousticNormalToChart_acousticChartToNormal] at he
  have hP : ⟪fderiv ℝ (acousticNormalToChart y) w w, p⟫_ℝ = Real.cosh ‖w‖ * ⟪w, P⟫_ℝ := by
    change ⟪fderiv ℝ ((fun z => joinedHyperboloidBoost z (-y)) ∘ normalLift) w w, p⟫_ℝ = _
    rw [fderiv_comp w ((chart_boost_smooth (-y)).differentiable (by simp) _)
      (contDiff_normalLift.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      fderiv_normalLift_radial, inner_fderiv_joinedHyperboloidBoost, real_inner_smul_left]
  have hU := acousticChartVelocity_eq_pushforward v y x
  change acousticChartVelocity v y x = dslope v 0 ‖w‖ • fderiv ℝ (acousticNormalToChart y) w w at hU
  have hU' : ⟪acousticChartVelocity v y x, p⟫_ℝ = v r * (Real.cosh ‖w‖ * (⟪w, P⟫_ℝ / ‖w‖)) := by
    rcases eq_or_ne w 0 with hzero | hne
    · rw [hU, hzero, map_zero, smul_zero, inner_zero_left, inner_zero_left, zero_div,
        mul_zero, mul_zero]
    · rw [hU, real_inner_smul_left, hP, dslope_of_ne _ (norm_ne_zero_iff.mpr hne),
        slope_def_field, sub_zero, ho.map_zero, sub_zero]
      change v ‖w‖ / ‖w‖ * (Real.cosh ‖w‖ * ⟪w, P⟫_ℝ) = _
      rw [← hw]
      ring
  have hden' : 1 - v ‖w‖ ^ 2 ≠ 0 := hw.symm ▸ hden
  unfold acousticChartOperatorSymbol acousticChartSpatialSymbol
  dsimp only
  rw [adjoint_fderiv_acousticNormalToChart, normalLift_principal_eq hv ho w P hden', he, hU']
  have ha : 1 - radialA α (v ‖w‖) = 2 * α / (1 - v r ^ 2) * v r ^ 2 := by
    rw [hw, radialA]
    have hd : 1 - v r ^ 2 ≠ 0 := hden
    field_simp [hd]
    ring
  rw [ha]
  change _ = ‖p‖ ^ 2 + ⟪x, p⟫_ℝ ^ 2 -
    (2 * α / (1 - v r ^ 2)) * (v r * (Real.cosh ‖w‖ * (⟪w, P⟫_ℝ / ‖w‖))) ^ 2
  ring

/-- The principal symbol of the actual Euclidean pullback is elliptic with the
radial lower bound, with no loss from recentering the chart. -/
theorem acousticChartOperatorSymbol_lower_bound {α κ : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (x y p : Space)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hden : 0 < 1 - v (acousticChartRadius y x) ^ 2)
    (hA : κ ≤ radialA α (v (acousticChartRadius y x))) :
    κ * ‖p‖ ^ 2 ≤ acousticChartOperatorSymbol α v y x p := by
  rw [acousticChartOperatorSymbol_eq_spatialSymbol hv ho x y p hden.ne']
  exact acousticChartSpatialSymbol_lower_bound hv ho x y p hα hκ hκ₁ hden hA

/-- The time-dependent part of the exact chart operator has the smooth mixed
velocity and the scalar acoustic time coefficient. -/
theorem acousticChartOperator_sub_spatial (α : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (y : Space)
    (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    let r := acousticChartRadius y x
    acousticChartOperator α v y F t x -
      acousticChartOperator α v y (fun _ => F t) t x =
      -2 * (1 + 2 * α) *
        fderiv ℝ (fun z => deriv (fun s => F s z) t) x (acousticChartVelocity v y x) -
      (1 + 2 * α) * (1 - v r ^ 2) * deriv (fun s => deriv (fun a => F a x) s) t := by
  intro r
  have h := acousticChartVelocity_eq_pushforward v y x
  unfold acousticChartOperator
  dsimp only
  have hzero (q : Space) : (0 : Space →L[ℝ] ℝ) q = 0 := rfl
  simp only [deriv_const, fderiv_const_apply, hzero, mul_zero, sub_zero]
  rw [h, chart_dslope_eq_modeTaylorQuotient hv, map_smul, smul_eq_mul]
  have hr := norm_acousticChartToNormal y x
  change ‖acousticChartToNormal y x‖ = r at hr
  rw [hr]
  ring

private theorem radialField_norm_le_two_of_norm_le_one {x V : Space}
    (hx : ‖x‖ ≤ 1)
    (hV : ‖V‖ ^ 2 - ⟪V, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1) : ‖V‖ ≤ 2 := by
  have hq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V x) 2
  rw [sq_abs, mul_pow] at hq
  have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hh : (‖V‖ ^ 2 - 1) * (1 + ‖x‖ ^ 2) = ⟪V, x⟫_ℝ ^ 2 :=
    (eq_div_iff hd.ne').mp (by linarith only [hV])
  have hs := pow_le_pow_left₀ (norm_nonneg x) hx 2
  nlinarith only [hq, hh, hs, norm_nonneg V, sq_nonneg (‖V‖ - 2)]

/-- Fixed-order jets of the mixed-time velocity are polynomially bounded on
the positive-radius portion of the interior chart. -/
theorem eventually_norm_iteratedFDeriv_acousticChartVelocity_le
    (n : ℕ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space, ‖x‖ ≤ 1 →
            η ≤ acousticChartRadius y x → acousticChartRadius y x ≤ radialXi α L K + 1 →
            ‖iteratedFDeriv ℝ n (acousticChartVelocity v y) x‖ ≤ C / ε ^ (8 * (n + 1)) := by
  choose B hB hb using fun j : Fin (n + 1) =>
    eventually_norm_iteratedFDeriv_joinedBoost_drift_time_scalars_le j.val hℓ hη
  choose M hM hm using fun j : Fin n =>
    exists_norm_iteratedFDeriv_joinedHyperboloidBoost_radius_radialField_le
      (j.val + 1) (Nat.succ_pos _) hη
  let D := ∑ j : Fin (n + 1), B j
  let E := 2 + ∑ j : Fin n, M j
  let S := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => hB j)
  have hE : 2 ≤ E := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hM j))
  refine ⟨S * D * E, by positivity, ?_⟩
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hε₀, hε₁, eventually_all.mpr hb] with ε hε hε' hbound
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax
  let r := acousticChartRadius y
  let T := joinedHyperboloidTime y
  let b := T⁻¹ • y
  let V := normalizedHyperbolicRadialField b T⁻¹
  let u := {z : Space | 0 < r z}
  have hru : Continuous r :=
    Real.continuous_arsinh.comp (chart_boost_smooth y).continuous.norm
  have hu : IsOpen u := isOpen_lt continuous_const hru
  have hxu : x ∈ u := hη.trans_le hr
  have hrves : ContDiffOn ℝ ∞ (fun z => v (r z)) u := by
    apply hv.comp_contDiffOn
    intro z hz
    have hz₀ : joinedHyperboloidBoost z y ≠ 0 := by
      intro h
      have hz' : 0 < r z := hz
      exact hz'.ne' (by simp only [r, acousticChartRadius, h, norm_zero, Real.arsinh_zero])
    exact (Real.contDiff_arsinh.contDiffAt.comp z
      ((contDiffAt_norm ℝ hz₀).comp z (chart_boost_smooth y).contDiffAt)).contDiffWithinAt
  have hVu : ContDiffOn ℝ ∞ V u := by
    let q : Space → ℝ := normalizedHyperbolicCosh b
    have hT := chart_time_pos y
    have hq (z : Space) : q z = Real.cosh (r z) / T := by
      have h := cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized z y
      change Real.cosh (r z) = T * q z at h
      rw [h, mul_div_cancel_left₀ _ hT.ne']
    have hqdiff : ContDiff ℝ ∞ q :=
      ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ => by positivity)).sub
        ((innerSL ℝ).flip b).contDiff
    have hs (z : Space) (hz : z ∈ u) : 0 < q z ^ 2 - (T⁻¹) ^ 2 := by
      rw [hq, ← one_div, div_pow, div_pow, one_pow, ← sub_div, ← Real.sinh_sq]
      exact div_pos (pow_pos (Real.sinh_pos_iff.mpr hz) _) (pow_pos hT _)
    have hsqrt := ((hqdiff.pow 2).sub contDiff_const).contDiffOn.sqrt
      (fun z hz => (hs z hz).ne')
    exact (hsqrt.inv (fun z hz => (Real.sqrt_pos.2 (hs z hz)).ne')).smul
      (((hqdiff.smul contDiff_id).sub contDiff_const).contDiffOn)
  have hvel : acousticChartVelocity v y =ᶠ[𝓝 x] fun z => v (r z) • V z := by
    filter_upwards [hu.mem_nhds hxu] with z hz
    exact acousticChartVelocity_eq_radialField hv ho hz
  have hV (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j V x‖ ≤ E := by
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact (radialField_norm_le_two_of_norm_le_one hx
        (joinedHyperboloidBoost_radialField_gradient_unit x y hxu).2).trans hE
    · let i : Fin n := ⟨j, Nat.lt_of_succ_le hj⟩
      exact ((hm i x y hx hr).2).trans
        ((Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_two))
  have hscalar (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun z => v (r z)) x‖ ≤ D / ε ^ (8 * (n + 1)) := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hi := (hbound i α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax).2.1
    have hBD : B i ≤ D := Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ i)
    exact hi.trans ((div_le_div_of_nonneg_right hBD (pow_nonneg hε.le _)).trans
      (div_le_div_of_nonneg_left hD (pow_pos hε _)
        (pow_le_pow_of_le_one hε.le hε'.le (by omega))))
  rw [(hvel.iteratedFDeriv ℝ n).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hu hxu]
  refine (norm_iteratedFDerivWithin_smul_le hrves hVu hu.uniqueDiffOn hxu
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  simp_rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) _ hu hxu]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (D / ε ^ (8 * (n + 1))) * E := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hscalar i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (Nat.cast_nonneg _))
        (hV (n - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_div_assoc, div_mul_eq_mul_div]

/-- The pure-time coefficient is smooth through the pole because the square
of the radial slope is even. -/
theorem contDiff_acousticChart_pureTimeCoefficient {v : ℝ → ℝ} (α : ℝ) (y : Space)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) :
    ContDiff ℝ ∞ (fun x => (1 + 2 * α) * (1 - v (acousticChartRadius y x) ^ 2)) := by
  have he : Function.Even (fun r => 1 - v r ^ 2) := fun r => by
    simp only [ho r, neg_sq]
  exact contDiff_const.mul
    (contDiff_even_comp_acousticChartRadius (contDiff_const.sub (hv.pow 2)) he y)

/-- The mixed and pure-time coefficients of the exact operator have
polynomial spatial jets on positive-radius unit charts. -/
theorem eventually_norm_iteratedFDeriv_acousticChart_timeCoefficients_le
    (n : ℕ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space, ‖x‖ ≤ 1 →
            η ≤ acousticChartRadius y x → acousticChartRadius y x ≤ radialXi α L K + 1 →
            ‖iteratedFDeriv ℝ n (fun z => (2 * (1 + 2 * α)) • acousticChartVelocity v y z) x‖ ≤
              C / ε ^ (8 * (n + 1)) ∧
            ‖iteratedFDeriv ℝ n (fun z => (1 + 2 * α) * (1 - v (acousticChartRadius y z) ^ 2)) x‖ ≤
              C / ε ^ (8 * (n + 1)) := by
  obtain ⟨B, hB, hb⟩ := eventually_norm_iteratedFDeriv_acousticChartVelocity_le n hℓ hη
  obtain ⟨D, hD, hd⟩ := eventually_norm_iteratedFDeriv_joinedBoost_drift_time_scalars_le n hℓ hη
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨4 * (B + D), by positivity, ?_⟩
  filter_upwards [hε₀, hb, hd] with ε hε hb' hd'
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax
  have hV := hb' α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax
  have htime := (hd' α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax).2.2
  have hs₀ : 0 ≤ 1 + 2 * α := by positivity
  have hs₁ : 1 + 2 * α ≤ 2 := by linarith only [hα₁]
  have hm₁ : 2 * (1 + 2 * α) ≤ 4 := by linarith only [hs₁]
  have hcs : ContDiff ℝ ∞ (fun z => 1 - v (acousticChartRadius y z) ^ 2) := by
    simpa only [mul_zero, add_zero, one_mul] using
      contDiff_acousticChart_pureTimeCoefficient (v := v) 0 y hv ho
  constructor
  · rw [iteratedFDeriv_const_smul_apply'
      ((contDiff_acousticChartVelocity hv ho y).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two hs₀), mul_div_assoc]
    exact mul_le_mul hm₁ (hV.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hD) (pow_nonneg hε.le _))) (norm_nonneg _) (by norm_num)
  · change ‖iteratedFDeriv ℝ n (fun z => (1 + 2 * α) • (1 - v (acousticChartRadius y z) ^ 2)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hcs.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀, mul_div_assoc]
    exact mul_le_mul (hs₁.trans (by norm_num)) (htime.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hB) (pow_nonneg hε.le _))) (norm_nonneg _) (by norm_num)

private theorem norm_iteratedFDeriv_mul_le_of_bounds
    {u : Set Space} (hu : IsOpen u) {x : Space} (hx : x ∈ u)
    {f g : Space → ℝ} (hf : ContDiffOn ℝ ∞ f u) (hg : ContDiffOn ℝ ∞ g u)
    (n : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * A * B := by
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hu hx]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hu.uniqueDiffOn hx
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  simp_rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) _ hu hx]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (Nat.cast_nonneg _))
    (hb (n - i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)

/-- Every fixed-order jet of the actual Euclidean principal symbol has a
polynomial bound in a unit chart separated from the original pole. -/
theorem eventually_norm_iteratedFDeriv_acousticChartOperatorSymbol_le
    (n : ℕ) (p : Space) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space, ‖x‖ ≤ 1 →
            η ≤ acousticChartRadius y x → acousticChartRadius y x ≤ radialXi α L K + 1 →
            ‖iteratedFDeriv ℝ n (fun z => acousticChartOperatorSymbol α v y z p) x‖ ≤
              C / ε ^ (20 * n + 16) := by
  choose B hB hb using fun j : Fin (n + 1) =>
    eventually_norm_iteratedFDeriv_acousticChartVelocity_le j.val hℓ hη
  choose D hD hd using fun j : Fin (n + 1) =>
    eventually_norm_iteratedFDeriv_joinedBoost_acoustic_ratio_radialA_le j.val hℓ hη
  let F : Space → ℝ := fun z => ‖p‖ ^ 2 + ⟪z, p⟫_ℝ ^ 2
  have hF : ContDiff ℝ ∞ F := contDiff_const.add (((innerSL ℝ).flip p).contDiff.pow 2)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousOn
  let P := ‖(innerSL ℝ).flip p‖ * ∑ j : Fin (n + 1), B j
  let R := 2 * ∑ j : Fin (n + 1), D j
  let S (k : ℕ) := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)
  let U := ∑ j : Fin (n + 1), S j.val
  let m := 8 * (n + 1)
  let k := 4 * n
  let T := S n * R * (U * P * P)
  have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hB j)
  have hR : 0 ≤ R := mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => hD j)
  have hS (j : ℕ) : 0 ≤ S j := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hU : 0 ≤ U := Finset.sum_nonneg fun j _ => hS j.val
  have hT : 0 ≤ T := by positivity
  refine ⟨max A 0 + T, add_nonneg (le_max_right _ _) hT, ?_⟩
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hε₀, hε₁, eventually_all.mpr hb, eventually_all.mpr hd]
    with ε hε hε' hb' hd'
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax
  let r := acousticChartRadius y
  let a : Space → ℝ := fun z => α / (1 - v (r z) ^ 2)
  let b : Space → ℝ := fun z => 2 * a z
  let d : Space → ℝ := fun z => ⟪acousticChartVelocity v y z, p⟫_ℝ
  let s : Set Space := {z | 0 < r z} ∩ {z | 1 - v (r z) ^ 2 ≠ 0}
  have hrcont : Continuous r :=
    Real.continuous_arsinh.comp (chart_boost_smooth y).continuous.norm
  have hs : IsOpen s := (isOpen_lt continuous_const hrcont).inter
    (isOpen_ne_fun (continuous_const.sub ((hv.continuous.comp hrcont).pow 2)) continuous_const)
  have hrx : 0 < r x := hη.trans_le hr
  have hxden : 1 - v (r x) ^ 2 ≠ 0 := by
    have hs₀ := (hode _ hrx).2.1
    have hs₁ := (hode _ hrx).2.2.1
    rw [show 1 - v (r x) ^ 2 = (1 - v (r x)) * (1 + v (r x)) by ring]
    exact (mul_pos (by linarith only [hs₁, hα]) (by linarith only [hs₀])).ne'
  have hxs : x ∈ s := ⟨hrx, hxden⟩
  have hrs : ContDiffOn ℝ ∞ r s := by
    intro z hz
    have hpos : 0 < r z := hz.1
    have hn : joinedHyperboloidBoost z y ≠ 0 := by
      intro hz₀
      exact hpos.ne' (by simp only [r, acousticChartRadius, hz₀, norm_zero, Real.arsinh_zero])
    exact (Real.contDiff_arsinh.contDiffAt.comp z ((contDiffAt_norm ℝ hn).comp z
      (chart_boost_smooth y).contDiffAt)).contDiffWithinAt
  have ha : ContDiffOn ℝ ∞ a s :=
    contDiffOn_const.div (contDiffOn_const.sub ((hv.comp_contDiffOn hrs).pow 2)) fun _ hz => hz.2
  have hbS : ContDiffOn ℝ ∞ b s := contDiffOn_const.mul ha
  have hdS : ContDiff ℝ ∞ d :=
    ((innerSL ℝ).flip p).contDiff.comp (contDiff_acousticChartVelocity hv ho y)
  have hscale {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (hq₂ : 0 ≤ q₂) {i j : ℕ} (hij : i ≤ j) :
      q₁ / ε ^ i ≤ q₂ / ε ^ j :=
    (div_le_div_of_nonneg_right hq (pow_nonneg hε.le _)).trans
      (div_le_div_of_nonneg_left hq₂ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε'.le hij))
  have hbJ (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j b x‖ ≤ R / ε ^ k := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hcurr := (hd' i α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax).1
    have hi : D i ≤ ∑ j : Fin (n + 1), D j :=
      Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
    let twice : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have h := twice.norm_iteratedFDeriv_comp_left
      (ha.contDiffAt (hs.mem_nhds hxs)) (by simp : (j : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ j b x‖ ≤ _ at h
    refine h.trans ?_
    calc
      _ ≤ 2 * (∑ j : Fin (n + 1), D j) / ε ^ k := by
        have hh : ‖twice‖ ≤ 2 := by
          apply ContinuousLinearMap.opNorm_le_bound _ zero_le_two
          intro z
          change ‖(2 : ℝ) * z‖ ≤ 2 * ‖z‖
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg zero_le_two]
        rw [mul_div_assoc]
        exact mul_le_mul hh (hcurr.trans (hscale hi (Finset.sum_nonneg fun j _ => hD j)
          (Nat.mul_le_mul_left 4 hj))) (norm_nonneg _) zero_le_two
      _ = _ := rfl
  have hdJ (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j d x‖ ≤ P / ε ^ m := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hcurr := hb' i α hα hα₁ hround hlog v ho hv hode hcomp x y hx hr hrmax
    have hi : B i ≤ ∑ j : Fin (n + 1), B j :=
      Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
    have h := ((innerSL ℝ).flip p).norm_iteratedFDeriv_comp_left (x := x)
      (contDiff_acousticChartVelocity hv ho y).contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ j d x‖ ≤ _ at h
    rw [show P / ε ^ m = ‖(innerSL ℝ).flip p‖ * ((∑ j : Fin (n + 1), B j) / ε ^ m) by
      rw [mul_div_assoc]]
    exact h.trans (mul_le_mul_of_nonneg_left
      (hcurr.trans (hscale hi (Finset.sum_nonneg fun j _ => hB j) (by dsimp only [i, m]; omega)))
      (norm_nonneg _))
  have hd₂J (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun z => d z * d z) x‖ ≤ U * (P / ε ^ m) * (P / ε ^ m) := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hi : S j ≤ U := Finset.single_le_sum (fun z _ => hS z.val) (Finset.mem_univ i)
    exact (norm_iteratedFDeriv_mul_le_of_bounds hs hxs hdS.contDiffOn hdS.contDiffOn j
      (div_nonneg hP (pow_nonneg hε.le _)) (fun a ha => hdJ a (ha.trans hj))
      (fun a ha => hdJ a (ha.trans hj))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi
        (div_nonneg hP (pow_nonneg hε.le _))) (div_nonneg hP (pow_nonneg hε.le _)))
  have he :
      (fun z => acousticChartOperatorSymbol α v y z p) =ᶠ[𝓝 x] fun z => F z - b z * (d z * d z) := by
    filter_upwards [hs.mem_nhds hxs] with z hz
    rw [acousticChartOperatorSymbol_eq_spatialSymbol hv ho z y p hz.2]
    unfold acousticChartSpatialSymbol
    change F z - (2 * α / (1 - v (r z) ^ 2)) * d z ^ 2 = F z - b z * (d z * d z)
    rw [pow_two (d z), mul_div_assoc]
  have hprod := norm_iteratedFDeriv_mul_le_of_bounds hs hxs hbS
    ((hdS.mul hdS).contDiffOn) n (div_nonneg hR (pow_nonneg hε.le _)) hbJ hd₂J
  have hFbd := hA x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hFbd' : ‖iteratedFDeriv ℝ n F x‖ ≤ max A 0 := hFbd.trans (le_max_left _ _)
  have hf' : ContDiffAt ℝ n F x := hF.contDiffAt.of_le (by simp)
  have hg' : ContDiffAt ℝ n (fun z => b z * (d z * d z)) x :=
    ((hbS.mul (hdS.mul hdS).contDiffOn).contDiffAt (hs.mem_nhds hxs)).of_le
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (F - fun z => b z * (d z * d z)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hf' hg']
  refine (norm_sub_le _ _).trans ((add_le_add hFbd' hprod).trans ?_)
  have hTε : S n * (R / ε ^ k) * (U * (P / ε ^ m) * (P / ε ^ m)) =
      T / ε ^ (20 * n + 16) := by
    have hk : 20 * n + 16 = k + m + m := by dsimp only [k, m]; omega
    rw [hk, pow_add, pow_add]
    dsimp only [T]
    field_simp [hε.ne']
  rw [hTε, add_div]
  exact add_le_add ((le_div_iff₀ (pow_pos hε _)).mpr
    (mul_le_of_le_one_right (le_max_right _ _) (pow_le_one₀ hε.le hε'.le))) le_rfl

/-- Polynomial ellipticity for the exact chart operator throughout the interior
region, including at the original pole. -/
theorem eventually_acousticChartOperatorSymbol_lower_bound {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y p : Space, acousticChartRadius y x ≤ radialXi α L K + 1 →
            (Real.exp (-2) * L * K) * ‖p‖ ^ 2 ≤ acousticChartOperatorSymbol α v y x p := by
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hεpos, eventually_radial_interior_coefficient hℓ] with ε hε he
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y p hr
  let r := acousticChartRadius y x
  have hr₀ : 0 ≤ r := Real.arsinh_nonneg_iff.mpr (norm_nonneg _)
  have hh : ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
        ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t) := hode
  have hlower := (he α hα hα₁ hround hlog v ho.map_zero hv hh hcomp).2
  have hA : Real.exp (-2) * L * K ≤ radialA α (v r) := hlower r ⟨hr₀, hr⟩
  have hzero : 0 ≤ radialXi α L K + 1 := hr₀.trans hr
  have hκ₁ : Real.exp (-2) * L * K ≤ 1 := by
    have h : Real.exp (-2) * L * K ≤ radialA α (v 0) := hlower 0 ⟨le_rfl, hzero⟩
    simpa only [ho.map_zero, radialA, zero_pow two_ne_zero, mul_zero, sub_zero, div_one]
      using h
  have hden : 0 < 1 - v r ^ 2 := by
    rcases hr₀.eq_or_lt with hz | hp
    · rw [← hz, ho.map_zero, zero_pow two_ne_zero, sub_zero]
      exact zero_lt_one
    · have hs := (hode r hp).2.1
      have ht := (hode r hp).2.2.1
      rw [show 1 - v r ^ 2 = (1 - v r) * (1 + v r) by ring]
      exact mul_pos (by linarith only [hα, ht]) (by linarith only [hs])
  have hK : 0 < K := radialCut_pos hε
  exact acousticChartOperatorSymbol_lower_bound hv ho x y p hα.le
    (by dsimp only [L]; positivity) hκ₁ hden hA

end NLW

module

public import NLW.Radial.ComplexModeReconstruction
public import NLW.Radial.InteriorEstimate
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import all NLW.Radial.ComplexModeReconstruction
import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.Interior
import all NLW.Radial.Asymptotic
import NLW.Radial.EvenAxis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial ellipticity of the physical acoustic ball operator -/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace SchwartzMap FourierTransform LineDeriv BigOperators Topology

namespace NLW

private theorem contDiff_ballAngularScale :
    ContDiff ℝ ∞ ballAngularScale :=
  (contDiff_sinhc.pow 2).inv (fun r => pow_ne_zero _ (sinhc_pos r).ne')

private theorem even_ballAngularScale : Function.Even ballAngularScale := by
  intro r
  simp only [ballAngularScale, sinhc_even.eq]

private theorem contDiff_ballAngularCorrection :
    ContDiff ℝ ∞ ballAngularCorrection :=
  (contDiff_modeTaylorQuotient (contDiff_modeTaylorQuotient (contDiff_sinhc.pow 2))).div
    (contDiff_sinhc.pow 2) (fun r => pow_ne_zero _ (sinhc_pos r).ne')

private theorem even_ballAngularCorrection : Function.Even ballAngularCorrection := by
  intro r
  have hs : Function.Even (fun s : ℝ => sinhc s ^ 2) := fun s => by
    simp only [sinhc_even.eq]
  simp only [ballAngularCorrection, (modeTaylorQuotient_even (modeTaylorQuotient_odd hs)).eq,
    sinhc_even.eq]

private theorem contDiff_ballCartesianHessian {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ r, 1 - v r ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (ballCartesianHessian α v) :=
  contDiff_ballAngularCorrection.sub
    ((contDiff_const.mul ((contDiff_modeTaylorQuotient hv).pow 2)).div
      (contDiff_const.sub (hv.pow 2)) hw)

private theorem even_ballCartesianHessian {α : ℝ} {v : ℝ → ℝ} (ho : Function.Odd v) :
    Function.Even (ballCartesianHessian α v) := by
  intro r
  simp only [ballCartesianHessian, ballMetricCorrection, even_ballAngularCorrection.eq,
    (modeTaylorQuotient_even ho).eq, ho r, neg_sq]

private theorem contDiff_ballCartesianDrift {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ r, 1 - v r ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (ballCartesianDrift α v) :=
  (((contDiff_const.mul (contDiff_modeTaylorQuotient hv)).mul
    (ContDiff.deriv' (n := ∞) (by simpa using hv))).div ((contDiff_const.sub (hv.pow 2)).pow 2)
      (fun r => pow_ne_zero _ (hw r))).add
    (contDiff_const.mul
      ((contDiff_modeTaylorQuotient (contDiff_modeTaylorQuotient contDiff_radialCoth)).add
        contDiff_ballAngularCorrection))

private theorem even_ballCartesianDrift {α : ℝ} {v : ℝ → ℝ} (ho : Function.Odd v) :
    Function.Even (ballCartesianDrift α v) := by
  intro r
  simp only [ballCartesianDrift, (modeTaylorQuotient_even ho).eq, (deriv_even_of_odd ho).eq,
    ho r, neg_sq, (modeTaylorQuotient_even (modeTaylorQuotient_odd radialCoth_even)).eq,
    even_ballAngularCorrection.eq]

/-- The quadratic principal symbol of the spatial operator in normal Cartesian coordinates. -/
noncomputable def acousticBallSpatialSymbol (α : ℝ) (v : ℝ → ℝ) (x p : Space) : ℝ :=
  ballAngularScale ‖x‖ * ‖p‖ ^ 2 + ballCartesianHessian α v ‖x‖ * ⟪x, p⟫ ^ 2

/-- The Cartesian principal symbol is smooth as a function of the base point,
including at the axis. -/
theorem contDiff_acousticBallSpatialSymbol {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hw : ∀ r, 1 - v r ^ 2 ≠ 0)
    (p : Space) :
    ContDiff ℝ ∞ (fun x => acousticBallSpatialSymbol α v x p) :=
  by
    unfold acousticBallSpatialSymbol
    have hp : ContDiff ℝ ∞ (fun x : Space => ⟪x, p⟫) :=
      ((innerSL ℝ).flip p).contDiff
    exact ((contDiff_even_comp_norm contDiff_ballAngularScale even_ballAngularScale).mul
      contDiff_const).add
      ((contDiff_even_comp_norm (contDiff_ballCartesianHessian hv hw)
        (even_ballCartesianHessian ho)).mul (hp.pow 2))

/-- At the axis the principal symbol is the Euclidean squared norm. -/
@[simp] theorem acousticBallSpatialSymbol_zero (α : ℝ) (v : ℝ → ℝ) (p : Space) :
    acousticBallSpatialSymbol α v 0 p = ‖p‖ ^ 2 := by
  simp [acousticBallSpatialSymbol, ballAngularScale, sinhc_zero]

/-- The spatial symbol is diagonal in the radial and tangential splitting in
normal coordinates. The tangential coefficient is the square of the conversion
from the hyperbolic orthonormal frame to normal coordinates. -/
theorem acousticBallSpatialSymbol_eq_polar {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x : Space} (hx : x ≠ 0)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (p : Space) :
    acousticBallSpatialSymbol α v x p =
      radialA α (v ‖x‖) * (⟪x, p⟫ / ‖x‖) ^ 2 +
        (sinhc ‖x‖ ^ 2)⁻¹ * (‖p‖ ^ 2 - (⟪x, p⟫ / ‖x‖) ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [acousticBallSpatialSymbol, ballCartesianHessian_eq hv ho hr hw, ballAngularScale]
  field_simp
  ring


/-- Conversion of an orthonormal hyperbolic covector to a normal-coordinate
covector gives radial coefficient `radialA` and unit tangential coefficient. -/
theorem acousticBallSpatialSymbol_orthonormal_polar {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x w : Space} (hx : x ≠ 0)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (hperp : ⟪x, w⟫ = 0) (a : ℝ) :
    acousticBallSpatialSymbol α v x ((a / ‖x‖) • x + sinhc ‖x‖ • w) =
      radialA α (v ‖x‖) * a ^ 2 + ‖w‖ ^ 2 := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs := (sinhc_pos ‖x‖).ne'
  have hi : ⟪x, (a / ‖x‖) • x + sinhc ‖x‖ • w⟫ / ‖x‖ = a := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hperp,
      mul_zero, add_zero, real_inner_self_eq_norm_sq]
    field_simp
  have hn : ‖(a / ‖x‖) • x + sinhc ‖x‖ • w‖ ^ 2 =
      a ^ 2 + sinhc ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    congr 1
    field_simp
  rw [acousticBallSpatialSymbol_eq_polar hv ho hx hw, hi, hn, add_sub_cancel_left,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]

/-- The radial lower bound propagates to all orthonormal hyperbolic components
with no loss from the size of the ball. -/
theorem acousticBallSpatialSymbol_orthonormal_lower_bound {α ell : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x w : Space} (hx : x ≠ 0)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (hperp : ⟪x, w⟫ = 0) (a : ℝ)
    (hell : ell ≤ 1) (hA : ell ≤ radialA α (v ‖x‖)) :
    ell * (a ^ 2 + ‖w‖ ^ 2) ≤
      acousticBallSpatialSymbol α v x ((a / ‖x‖) • x + sinhc ‖x‖ • w) := by
  rw [acousticBallSpatialSymbol_orthonormal_polar hv ho hx hw hperp, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hell (sq_nonneg ‖w‖))

/-- The least orthonormal eigenvalue and the normal-coordinate angular scale give a
lower bound for the normal-coordinate quadratic symbol. -/
theorem acousticBallSpatialSymbol_lower_bound {α ell : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (x p : Space)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (h₁ : ell ≤ 1)
    (hA : ell ≤ radialA α (v ‖x‖)) (hS : ell ≤ (sinhc ‖x‖ ^ 2)⁻¹) :
    ell * ‖p‖ ^ 2 ≤ acousticBallSpatialSymbol α v x p := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [acousticBallSpatialSymbol_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖p‖)
  · rw [acousticBallSpatialSymbol_eq_polar hv ho hx hw]
    have hr := norm_pos_iff.mpr hx
    have hp : |⟪x, p⟫ / ‖x‖| ≤ ‖p‖ := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
      exact abs_real_inner_le_norm x p
    have hsq : (⟪x, p⟫ / ‖x‖) ^ 2 ≤ ‖p‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
    calc
      _ = ell * (⟪x, p⟫ / ‖x‖) ^ 2 + ell * (‖p‖ ^ 2 - (⟪x, p⟫ / ‖x‖) ^ 2) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hsq))

/-- In the polar jet formula, the radial second derivative has coefficient
`radialA`, and the angular jet divided by the squared hyperbolic sphere radius
has coefficient one. -/
theorem acousticCartesianBallOperator_eq_orthonormal_jets {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x : Space} (hx : x ≠ 0)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (F : ℝ → Space → ℝ) (t : ℝ) :
    let r := ‖x‖
    let G := fderiv ℝ (F t) x x / r
    let J := iteratedFDeriv ℝ 2 (F t) x (fun _ => r⁻¹ • x)
    acousticCartesianBallOperator α v F t x =
      radialA α (v r) * J +
        (deriv (fun s => radialA α (v s)) r + 2 * (Real.cosh r / Real.sinh r)) * G +
        (Laplacian.laplacian (F t) x - J - 2 * G / r) / sinhc r ^ 2 -
        2 * (1 + 2 * α) * v r * (fderiv ℝ (fun y => deriv (fun s => F s y) t) x x / r) -
        (1 + 2 * α) * (1 - v r ^ 2) * deriv (fun s => deriv (fun a => F a x) s) t := by
  dsimp only
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs := (sinhc_pos ‖x‖).ne'
  have hJ : iteratedFDeriv ℝ 2 (F t) x (fun _ => ‖x‖⁻¹ • x) =
      iteratedFDeriv ℝ 2 (F t) x (fun _ => x) / ‖x‖ ^ 2 := by
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, inv_pow,
      div_eq_inv_mul]
  rw [acousticCartesianBallOperator_eq_polar_jets hv ho hx hw, hJ, ← mul_sinhc]
  field_simp

/-- The spatial part of the Cartesian acoustic operator, including its radial drift. -/
noncomputable def acousticBallSpatialPart (α : ℝ) (v : ℝ → ℝ) (f : Space → ℝ)
    (x : Space) : ℝ :=
  ballAngularScale ‖x‖ * Laplacian.laplacian f x +
    ballCartesianHessian α v ‖x‖ * iteratedFDeriv ℝ 2 f x (fun _ => x) +
    ballCartesianDrift α v ‖x‖ * fderiv ℝ f x x

/-- All five normal-coordinate scalar coefficients have smooth extensions
through the axis. The spatial and temporal derivative slots are arbitrary. -/
theorem exists_smooth_acousticCartesianBallOperator_coefficients {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hw : ∀ r, 1 - v r ^ 2 ≠ 0) :
    ∃ a b c d e : Space → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧
      ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ e ∧
      ∀ (F : ℝ → Space → ℝ) (t : ℝ) (x : Space),
        acousticCartesianBallOperator α v F t x =
          a x * Laplacian.laplacian (F t) x +
          b x * iteratedFDeriv ℝ 2 (F t) x (fun _ => x) +
          c x * fderiv ℝ (F t) x x -
          d x * fderiv ℝ (fun y => deriv (fun s => F s y) t) x x -
          e x * deriv (fun s => deriv (fun a => F a x) s) t := by
  have hv₂ : Function.Even (fun r => 1 - v r ^ 2) := fun r => by
    simp only [ho r, neg_sq]
  refine ⟨fun x => ballAngularScale ‖x‖, fun x => ballCartesianHessian α v ‖x‖,
    fun x => ballCartesianDrift α v ‖x‖, fun x => 2 * (1 + 2 * α) * modeTaylorQuotient v ‖x‖,
    fun x => (1 + 2 * α) * (1 - v ‖x‖ ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_even_comp_norm contDiff_ballAngularScale even_ballAngularScale
  · exact contDiff_even_comp_norm (contDiff_ballCartesianHessian hv hw)
      (even_ballCartesianHessian ho)
  · exact contDiff_even_comp_norm (contDiff_ballCartesianDrift hv hw)
      (even_ballCartesianDrift ho)
  · exact contDiff_const.mul (contDiff_even_comp_norm (contDiff_modeTaylorQuotient hv)
      (modeTaylorQuotient_even ho))
  · exact contDiff_const.mul (contDiff_even_comp_norm (contDiff_const.sub (hv.pow 2)) hv₂)
  · intro F t x
    simp only [acousticCartesianBallOperator, sub_mul, mul_assoc]

/-- The terms moved to the right of the spatial equation require exactly the
gradient of the first time derivative and the second time derivative. This uniform
pointwise bound applies at the axis as well. -/
theorem abs_acousticCartesianBallOperator_sub_spatialPart_le
    {α : ℝ} (hα : 0 ≤ α) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) (hsub : |v ‖x‖| ≤ 1) :
    |acousticCartesianBallOperator α v F t x - acousticBallSpatialPart α v (F t) x| ≤
      (1 + 2 * α) * (2 * ‖fderiv ℝ (fun y => deriv (fun s => F s y) t) x‖ +
        |deriv (fun s => deriv (fun a => F a x) s) t|) := by
  let M := fderiv ℝ (fun y => deriv (fun s => F s y) t) x
  let u := deriv (fun s => deriv (fun a => F a x) s) t
  let q := modeTaylorQuotient v ‖x‖
  have hq : |q| * ‖x‖ ≤ 1 := by
    rcases eq_or_ne ‖x‖ 0 with hr | hr
    · rw [hr, mul_zero]
      exact zero_le_one
    · dsimp only [q]
      rw [modeTaylorQuotient_eq hv hr, ho.map_zero, sub_zero, abs_div,
        abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ hr]
      exact hsub
  have hv₂ : v ‖x‖ ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
  have hM := M.le_opNorm x
  have hqM : |q * M x| ≤ ‖M‖ := by
    rw [abs_mul]
    calc
      _ ≤ |q| * (‖M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hM (abs_nonneg _)
      _ = ‖M‖ * (|q| * ‖x‖) := by ring
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hq
  have hu : |(1 - v ‖x‖ ^ 2) * u| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hv₂)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))
  have heq : acousticCartesianBallOperator α v F t x - acousticBallSpatialPart α v (F t) x =
      -(2 * (1 + 2 * α) * (q * M x) + (1 + 2 * α) * ((1 - v ‖x‖ ^ 2) * u)) := by
    simp only [acousticCartesianBallOperator, acousticBallSpatialPart, M, u, q]
    ring
  rw [heq, abs_neg]
  calc
    _ ≤ |2 * (1 + 2 * α) * (q * M x)| + |(1 + 2 * α) * ((1 - v ‖x‖ ^ 2) * u)| :=
      abs_add_le _ _
    _ ≤ (2 * (1 + 2 * α)) * ‖M‖ + (1 + 2 * α) * |u| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + 2 * α))]
      rw [abs_mul ((1 + 2 * α) : ℝ), abs_of_nonneg (by positivity : 0 ≤ 1 + 2 * α)]
      exact add_le_add (mul_le_mul_of_nonneg_left hqM (by positivity))
        (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = _ := by
      change _ = (1 + 2 * α) * (2 * ‖M‖ + |u|)
      ring

/-- The slope deficit in a first derivative estimate cancels the denominator
in the derivative of the radial principal coefficient. -/
theorem abs_deriv_radialA_le_of_slope_deficit {α M r : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hα : 0 < α) (hv₀ : 0 ≤ v r)
    (hv₁ : v r ≤ 1 - α) (hM : 0 ≤ M) (hd : |deriv v r| ≤ M * (1 - v r)) :
    |deriv (fun s => radialA α (v s)) r| ≤ 4 * M := by
  have hgap : α ≤ 1 - v r := by linarith only [hv₁]
  have hgap₀ := hα.trans_le hgap
  have hvle : v r ≤ 1 := by linarith only [hgap₀]
  have hgap₂ : 1 - v r ≤ 1 - v r ^ 2 := by
    have h := mul_le_of_le_one_right hv₀ hvle
    rw [← pow_two] at h
    exact sub_le_sub_left h _
  have hpos := hgap₀.trans_le hgap₂
  rw [deriv_radialA_fourier hv hpos.ne']
  simp only [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (1 - v r ^ 2)),
    abs_of_nonneg hα.le, abs_of_nonneg hv₀, abs_of_nonneg (zero_le_four : (0 : ℝ) ≤ 4)]
  apply (div_le_iff₀ (pow_pos hpos 2)).mpr
  have hA : α * v r ≤ 1 - v r ^ 2 :=
    (mul_le_of_le_one_right hα.le hvle).trans (hgap.trans hgap₂)
  have hd' : |deriv v r| ≤ M * (1 - v r ^ 2) :=
    hd.trans (mul_le_mul_of_nonneg_left hgap₂ hM)
  calc
    _ = 4 * ((α * v r) * |deriv v r|) := by ring
    _ ≤ 4 * ((1 - v r ^ 2) * (M * (1 - v r ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hA hd' (abs_nonneg _) hpos.le) zero_le_four
    _ = _ := by ring

private theorem radialXi_antitone_pos {α L k₁ k₂ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    radialXi α L k₂ ≤ radialXi α L k₁ := by
  unfold radialXi
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (one_div_pos.mpr (mul_pos (mul_pos hα hL) (hk₁.trans_le hk)))
      (one_div_le_one_div_of_le (mul_pos (mul_pos hα hL) hk₁)
        (mul_le_mul_of_nonneg_left hk (mul_pos hα hL).le))) (by norm_num)

/-- The two overlap balls have a fixed positive radial separation. -/
theorem radialXi_physical_overlap_gap {α L K : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) :
    radialXi α L (11 / 20 * K) - radialXi α L (13 / 20 * K) =
      Real.log (13 / 11) / 2 := by
  have hbase : 0 < α * L * K := by positivity
  have hk₁ : 0 < (11 / 20 : ℝ) := by norm_num
  have hk₂ : 0 < (13 / 20 : ℝ) := by norm_num
  unfold radialXi
  rw [show α * L * (11 / 20 * K) = (α * L * K) * (11 / 20) by ring,
    show α * L * (13 / 20 * K) = (α * L * K) * (13 / 20) by ring,
    Real.log_div one_ne_zero (mul_pos hbase hk₁).ne',
    Real.log_div one_ne_zero (mul_pos hbase hk₂).ne',
    Real.log_mul hbase.ne' hk₁.ne', Real.log_mul hbase.ne' hk₂.ne']
  rw [show (13 / 11 : ℝ) = (13 / 20) / (11 / 20) by norm_num,
    Real.log_div hk₂.ne' hk₁.ne']
  ring

private theorem radialXi_physical_overlap_le {α L K : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    radialXi α L (11 / 20 * K) ≤ radialXi α L K + 1 := by
  rw [← radialXi_exp_neg_two_mul hα hL hK]
  apply radialXi_antitone_pos hα hL (mul_pos (Real.exp_pos _) hK)
  apply mul_le_mul_of_nonneg_right _ hK.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have hExp : (3 : ℝ) ≤ Real.exp 2 := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using Real.add_one_le_exp (2 : ℝ)
  exact (show (1 : ℝ) ≤ (11 / 20) * 3 by norm_num).trans
    (mul_le_mul_of_nonneg_left hExp (by norm_num))

/-- The radial eigenvalue has a polynomial lower bound all the way from the axis
through the larger physical overlap ball. -/
theorem eventually_radialA_physical_overlap_lower_bound {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t = 2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          0 < radialXi α L (13 / 20 * K) ∧
          ∀ r ∈ Icc 0 (radialXi α L (11 / 20 * K)),
            (Real.exp (-2) * ℓ) * ε ^ 2 * K ≤ radialA α (v r) := by
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hεpos, eventually_radial_interior_coefficient hℓ] with ε hε hb
  intro L K α hα hαhalf hround hlog v ho hv hODE hcompare
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 < K := radialCut_pos hε
  obtain ⟨hξ, hbound⟩ := hb α hα hαhalf hround hlog v ho.map_zero hv hODE hcompare
  have houter := radialXi_physical_overlap_le hα hL hK
  refine ⟨hξ.trans_le (radialXi_antitone_pos hα hL (by positivity) ?_), ?_⟩
  · exact mul_le_of_le_one_left hK.le (by norm_num)
  · intro r hr
    calc
      _ = Real.exp (-2) * (ε ^ 2 * ℓ) * radialCut ε := by dsimp only [K]; ring
      _ ≤ radialA α (v r) := hbound r ⟨hr.1, hr.2.trans houter⟩

/-- Away from the axis on the physical overlap ball, the radial principal
eigenvalue has a Lipschitz bound of order inverse fourth power in the scale. -/
theorem eventually_abs_deriv_radialA_physical_overlap_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, v 0 = 0 → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t = 2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ r ∈ Icc 1 (radialXi α L (11 / 20 * K)),
            |deriv (fun s => radialA α (v s)) r| ≤ C / ε ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := eventually_radial_interior_iteratedDeriv_le 1 (by norm_num) hℓ
  refine ⟨4 * C, mul_nonneg zero_le_four hC, ?_⟩
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hεpos, hbound] with ε hε hb
  intro L K α hα hαhalf hround hlog v hv₀ hv hODE hcompare r hr
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 < K := radialCut_pos hε
  have houter := radialXi_physical_overlap_le hα hL hK
  have hp := hODE r (zero_lt_one.trans_le hr.1)
  have hD := hb α hα hαhalf hround hlog v hv₀ hv hODE hcompare r
    ⟨hr.1, hr.2.trans houter⟩
  rw [iteratedDeriv_one] at hD
  norm_num at hD
  rw [mul_div_assoc]
  apply abs_deriv_radialA_le_of_slope_deficit hv hα hp.2.1.le hp.2.2.1.le (by positivity)
  exact hD.trans_eq (by ring)

private theorem fourier_lineDeriv_eval (f : 𝓢(Space, ℂ)) (p ξ : Space) :
    (𝓕 (∂_{p} f)) ξ = (2 * Real.pi * Complex.I) * (⟪ξ, p⟫ : ℂ) * (𝓕 f) ξ := by
  have hp : (fun z : Space => ⟪z, p⟫).HasTemperateGrowth :=
    ((innerSL ℝ).flip p).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hp,
    Complex.real_smul]
  ring

private theorem fourier_second_lineDeriv_eval (f : 𝓢(Space, ℂ)) (p q ξ : Space) :
    (𝓕 (∂_{p} (∂_{q} f))) ξ =
      (⟪ξ, p⟫ : ℂ) * (⟪ξ, q⟫ : ℂ) * ((2 * Real.pi * Complex.I) ^ 2 * (𝓕 f) ξ) := by
  rw [fourier_lineDeriv_eval, fourier_lineDeriv_eval]
  ring

/-- A constant-coefficient operator consisting of a finite sum of second
directional derivatives, acting on complex Schwartz functions. -/
@[expose] noncomputable def frozenBallOperator {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (e d : ι → Space) (f : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  ∑ i, (a i : ℂ) • ∂_{e i} (∂_{d i} f)

private theorem fourier_frozenBallOperator_eval {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (e d : ι → Space) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    (𝓕 (frozenBallOperator a e d f)) ξ =
      ((∑ i, a i * ⟪ξ, e i⟫ * ⟪ξ, d i⟫ : ℝ) : ℂ) *
        ((2 * Real.pi * Complex.I) ^ 2 * (𝓕 f) ξ) := by
  simp only [frozenBallOperator, FourierTransform.fourier_sum, FourierTransform.fourier_smul,
    sum_apply, smul_apply, smul_eq_mul, fourier_second_lineDeriv_eval, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, mul_assoc]

/-- Plancherel controls a unit-direction Hessian component by a constant-coefficient
operator whose quadratic symbol is bounded below by `ell` times the squared frequency. -/
theorem norm_second_lineDeriv_le_frozenBallOperator {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (e d : ι → Space) {ell : ℝ} (hell : 0 < ell)
    (hsymbol : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, a i * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (f : 𝓢(Space, ℂ)) {p q : Space} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖(∂_{p} (∂_{q} f)).toLp 2 (volume : Measure Space)‖ ≤ ell⁻¹ * ‖(frozenBallOperator a e d f).toLp 2 (volume : Measure Space)‖ := by
  rw [← SchwartzMap.norm_fourier_toL2_eq (∂_{p} (∂_{q} f)),
    ← SchwartzMap.norm_fourier_toL2_eq (frozenBallOperator a e d f)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (∂_{p} (∂_{q} f))) (p := 2) (by norm_num),
    SchwartzMap.coeFn_toLp (𝓕 (frozenBallOperator a e d f)) (p := 2) (by norm_num)] with ξ h₁ h₂
  rw [h₁, h₂, fourier_second_lineDeriv_eval, fourier_frozenBallOperator_eval]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hin (u : Space) (hu : ‖u‖ ≤ 1) : |⟪ξ, u⟫| ≤ ‖ξ‖ :=
    (abs_real_inner_le_norm ξ u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hs := hsymbol ξ
  have hsn : 0 ≤ ∑ i, a i * ⟪ξ, e i⟫ * ⟪ξ, d i⟫ :=
    (mul_nonneg hell.le (sq_nonneg _)).trans hs
  rw [abs_of_nonneg hsn, ← mul_assoc ell⁻¹]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ‖ξ‖ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hin p hp) (hin q hq) (abs_nonneg _) (norm_nonneg _)
    _ ≤ ell⁻¹ * (∑ i, a i * ⟪ξ, e i⟫ * ⟪ξ, d i⟫) := by
      rwa [inv_mul_eq_div, le_div_iff₀ hell, mul_comm (‖ξ‖ ^ 2)]

private noncomputable def frozenAcousticDirection (x : Space) : Option (Fin 3) → Space
  | none => x
  | some i => EuclideanSpace.basisFun (Fin 3) ℝ i

private noncomputable def frozenAcousticCoefficient (α : ℝ) (v : ℝ → ℝ) (x : Space) :
    Option (Fin 3) → ℝ
  | none => ballCartesianHessian α v ‖x‖
  | some _ => ballAngularScale ‖x‖

/-- Freeze the actual spatial second-order coefficients at a normal-coordinate
point. The resulting operator acts on Schwartz functions in the frozen chart. -/
noncomputable def frozenAcousticBallPrincipal
    (α : ℝ) (v : ℝ → ℝ) (x : Space) (f : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  frozenBallOperator (frozenAcousticCoefficient α v x)
    (frozenAcousticDirection x) (frozenAcousticDirection x) f

/-- The frozen principal part is the sum of the angular-scale Laplacian and the
radial rank-one correction, with both coefficients evaluated at the chart center. -/
theorem frozenAcousticBallPrincipal_eq {α : ℝ} {v : ℝ → ℝ} (x : Space)
    (f : 𝓢(Space, ℂ)) :
    ∃ c : ℝ, frozenAcousticBallPrincipal α v x f =
      ((sinhc ‖x‖ ^ 2)⁻¹ : ℝ) • Laplacian.laplacian f + c • ∂_{x} (∂_{x} f) := by
  refine ⟨ballCartesianHessian α v ‖x‖, ?_⟩
  rw [frozenAcousticBallPrincipal, frozenBallOperator, Fintype.sum_option,
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), Finset.smul_sum, add_comm]
  ext y
  simp only [frozenAcousticCoefficient, frozenAcousticDirection, ballAngularScale,
    add_apply, sum_apply, smul_apply, Complex.real_smul, smul_eq_mul]

private theorem frozenAcousticBall_symbol_eq (α : ℝ) (v : ℝ → ℝ) (x p : Space) :
    (∑ i, frozenAcousticCoefficient α v x i *
      ⟪p, frozenAcousticDirection x i⟫ * ⟪p, frozenAcousticDirection x i⟫) =
      acousticBallSpatialSymbol α v x p := by
  rw [Fintype.sum_option]
  simp only [frozenAcousticCoefficient, frozenAcousticDirection, acousticBallSpatialSymbol]
  have hs := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left p
  simp_rw [mul_assoc, ← pow_two, ← Finset.mul_sum, hs, real_inner_comm p x]
  exact add_comm _ _

/-- The Fourier multiplier of the frozen acoustic principal part is its
Cartesian quadratic symbol times the common second-derivative factor. -/
theorem fourier_frozenAcousticBallPrincipal_eval
    (α : ℝ) (v : ℝ → ℝ) (x ξ : Space) (f : 𝓢(Space, ℂ)) :
    (𝓕 (frozenAcousticBallPrincipal α v x f)) ξ =
      (acousticBallSpatialSymbol α v x ξ : ℂ) *
        ((2 * Real.pi * Complex.I) ^ 2 * (𝓕 f) ξ) := by
  rw [frozenAcousticBallPrincipal, fourier_frozenBallOperator_eval, frozenAcousticBall_symbol_eq]

/-- Plancherel bound for a unit-direction Hessian component of a field acted on by
the frozen acoustic principal operator. This includes freezing at the axis. -/
theorem norm_second_lineDeriv_le_frozenAcousticBallPrincipal
    {α ell : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (x : Space) (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (hell : 0 < ell) (h₁ : ell ≤ 1)
    (hA : ell ≤ radialA α (v ‖x‖)) (hS : ell ≤ (sinhc ‖x‖ ^ 2)⁻¹)
    (f : 𝓢(Space, ℂ)) {p q : Space} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖(∂_{p} (∂_{q} f)).toLp 2 (volume : Measure Space)‖ ≤ ell⁻¹ * ‖(frozenAcousticBallPrincipal α v x f).toLp 2 (volume : Measure Space)‖ := by
  unfold frozenAcousticBallPrincipal
  exact norm_second_lineDeriv_le_frozenBallOperator _ _ _ hell
    (fun ξ => (acousticBallSpatialSymbol_lower_bound hv ho x ξ hw h₁ hA hS).trans_eq
      (frozenAcousticBall_symbol_eq α v x ξ).symm) f hp hq

private theorem norm_frozenBallOperator_sub_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (b : ι → Space → ℝ) (e d : ι → Space) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : 𝓢(Space, ℂ)) (g : Lp ℂ 2 (volume : Measure Space))
    (hg : ∀ᵐ x ∂(volume : Measure Space), g x =
      ∑ i, (b i x : ℂ) * (∂_{e i} (∂_{d i} f)) x)
    (hvar : ∀ᵐ x ∂(volume : Measure Space), ∀ i,
      (∂_{e i} (∂_{d i} f)) x ≠ 0 → |a i - b i x| ≤ δ) :
    ‖(frozenBallOperator a e d f).toLp 2 (volume : Measure Space) - g‖ ≤
      δ * (∑ i, ‖(∂_{e i} (∂_{d i} f)).toLp 2 (volume : Measure Space)‖) := by
  let H (i : ι) : 𝓢(Space, ℂ) := ∂_{e i} (∂_{d i} f)
  let Q := (frozenBallOperator a e d f).toLp 2 (volume : Measure Space)
  let hH (i : ι) : MemLp (fun x => ‖H i x‖) 2 (volume : Measure Space) :=
    ((H i).memLp 2 (by norm_num)).norm
  let T (i : ι) := (hH i).toLp _
  have hT (i : ι) : ‖T i‖ = ‖(H i).toLp 2 (volume : Measure Space)‖ := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [(hH i).coeFn_toLp, (H i).coeFn_toLp (p := 2) (by norm_num)] with x h₁ h₂
    rw [h₁, h₂, Real.norm_of_nonneg (norm_nonneg _)]
  have hpoint : ∀ᵐ x ∂(volume : Measure Space), ∀ i, T i x = ‖H i x‖ :=
    Filter.eventually_all.mpr fun i => (hH i).coeFn_toLp
  calc
    ‖Q - g‖ ≤ δ * ‖∑ i, T i‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub Q g, (frozenBallOperator a e d f).coeFn_toLp (p := 2)
        (by norm_num), hg, hvar, hpoint, Lp.coeFn_fun_finsetSum Finset.univ T]
        with x hsub hq hgx hx htx hsum
      change (Q - g) x = Q x - g x at hsub
      change Q x = _ at hq
      rw [hsub, hq, hgx, hsum]
      simp only [frozenBallOperator, sum_apply, smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, |a i - b i x| * ‖H i x‖ := by
          simpa only [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
            Real.norm_eq_abs] using norm_sum_le Finset.univ
              (fun i => ((a i : ℂ) - b i x) * H i x)
        _ ≤ δ * ‖∑ i, T i x‖ := by
          simp only [htx]
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (H i x)),
            Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : H i x = 0
          · simp only [hi, norm_zero, mul_zero, le_refl]
          · exact mul_le_mul_of_nonneg_right (hx i hi) (norm_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hδ
      simpa only [hT] using norm_sum_le Finset.univ T

private theorem absorb_frozen_hessian_bound {ell δ N H Q G : ℝ} (hell : 0 < ell)
    (hN : 0 ≤ N) (hH : 0 ≤ H) (hsmall : 2 * N * δ ≤ ell)
    (hHess : H ≤ N * (ell⁻¹ * Q)) (hQ : Q ≤ G + δ * H) :
    H ≤ (2 * N / ell) * G := by
  have hHess' : ell * H ≤ N * Q := by
    calc
      _ ≤ ell * (N * (ell⁻¹ * Q)) := mul_le_mul_of_nonneg_left hHess hell.le
      _ = _ := by field_simp
  have habsorb := mul_le_mul_of_nonneg_right hsmall hH
  have hlast := mul_le_mul_of_nonneg_left hQ hN
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hell).mpr
  linarith only [hHess', habsorb, hlast]

/-- Small coefficient variation is absorbed in the Fourier estimate. Here `g`
is the actual variable-coefficient principal part in `L²`. The estimate uses one
uniform variation bound on the support of the second directional derivatives. -/
theorem sum_norm_second_lineDeriv_le_of_coefficient_variation {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (b : ι → Space → ℝ) (e d : ι → Space) {ell δ : ℝ}
    (hell : 0 < ell) (hδ : 0 ≤ δ) (hsmall : 2 * (Fintype.card ι : ℝ) * δ ≤ ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, a i * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (f : 𝓢(Space, ℂ)) (g : Lp ℂ 2 (volume : Measure Space))
    (hg : ∀ᵐ x ∂(volume : Measure Space), g x =
      ∑ i, (b i x : ℂ) * (∂_{e i} (∂_{d i} f)) x)
    (hvar : ∀ᵐ x ∂(volume : Measure Space), ∀ i,
      (∂_{e i} (∂_{d i} f)) x ≠ 0 → |a i - b i x| ≤ δ) :
    (∑ i, ‖(∂_{e i} (∂_{d i} f)).toLp 2 (volume : Measure Space)‖) ≤
      (2 * (Fintype.card ι : ℝ) / ell) * ‖g‖ := by
  let H (i : ι) : 𝓢(Space, ℂ) := ∂_{e i} (∂_{d i} f)
  let Q := (frozenBallOperator a e d f).toLp 2 (volume : Measure Space)
  have herr : ‖Q - g‖ ≤ δ * (∑ i, ‖(H i).toLp 2 (volume : Measure Space)‖) :=
    norm_frozenBallOperator_sub_le a b e d hδ f g hg hvar
  have hQ : ‖Q‖ ≤ ‖g‖ + δ * ∑ i, ‖(H i).toLp 2 (volume : Measure Space)‖ := by
    calc
      ‖Q‖ = ‖(Q - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ ‖Q - g‖ + ‖g‖ := norm_add_le _ _
      _ ≤ (δ * ∑ i, ‖(H i).toLp 2 (volume : Measure Space)‖) + ‖g‖ :=
        add_le_add herr le_rfl
      _ = _ := add_comm _ _
  have hHess : ∑ i, ‖(H i).toLp 2 (volume : Measure Space)‖ ≤ (Fintype.card ι : ℝ) * (ell⁻¹ * ‖Q‖) := by
    calc
      _ ≤ ∑ _ : ι, ell⁻¹ * ‖Q‖ :=
        Finset.sum_le_sum fun i _ =>
          norm_second_lineDeriv_le_frozenBallOperator a e d hell hpos f (he i) (hd i)
      _ = _ := by simp
  exact absorb_frozen_hessian_bound hell (Nat.cast_nonneg _) (Finset.sum_nonneg
    fun _ _ => norm_nonneg _) hsmall hHess hQ

/-- Freezing on a chart ball with radius below the ellipticity bound divided by
the coefficient Lipschitz bound absorbs the variation for every supported field.
The radius is also truncated by the available chart size. -/
theorem sum_norm_second_lineDeriv_le_on_frozen_chart {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, b i z * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (hb : ∀ i, ∀ x ∈ closedBall z R, DifferentiableAt ℝ (b i) x)
    (hb' : ∀ i, ∀ x ∈ closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    (f : 𝓢(Space, ℂ)) (g : Lp ℂ 2 (volume : Measure Space))
    (hg : ∀ᵐ x ∂(volume : Measure Space), g x =
      ∑ i, (b i x : ℂ) * (∂_{e i} (∂_{d i} f)) x)
    (hsupp : ∀ x i, (∂_{e i} (∂_{d i} f)) x ≠ 0 →
      x ∈ closedBall z (min R (ell / (2 * ((Fintype.card ι : ℝ) + 1) * B)))) :
    (∑ i, ‖(∂_{e i} (∂_{d i} f)).toLp 2 (volume : Measure Space)‖) ≤
      (2 * (Fintype.card ι : ℝ) / ell) * ‖g‖ := by
  let C := (Fintype.card ι : ℝ) + 1
  let r := min R (ell / (2 * C * B))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 2 * C * B := by positivity
  have hr : 0 < r := lt_min hR (div_pos hell hden)
  have hrR : r ≤ R := min_le_left _ _
  have hsmall : 2 * (Fintype.card ι : ℝ) * (B * r) ≤ ell := by
    calc
      _ ≤ 2 * C * (B * r) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB.le hr.le)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le_two
      _ = r * (2 * C * B) := by ring
      _ ≤ ell := (le_div_iff₀ hden).mp (min_le_right _ _)
  apply sum_norm_second_lineDeriv_le_of_coefficient_variation (fun i => b i z) b e d
    hell (mul_nonneg hB.le hr.le) hsmall hpos he hd f g hg
  filter_upwards with x
  intro i hi
  have hx : x ∈ closedBall z r := hsupp x i hi
  have hxR := closedBall_subset_closedBall hrR hx
  have hzR : z ∈ closedBall z R := mem_closedBall_self hR.le
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (hb i) (hb' i)
    (convex_closedBall z R) hxR hzR
  rw [Real.norm_eq_abs] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hx) hB.le)

/-- Summing squared local estimates uses only pointwise overlap of the chart
indicators. The constant does not depend on the number or total volume of charts. -/
theorem sum_integral_indicator_le_of_overlap {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    {w : X → ℝ} (hw : Integrable w μ) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x) {N : ℝ}
    (hoverlap : ∀ᵐ x ∂μ, ∑ i, (S i).indicator (fun _ => (1 : ℝ)) x ≤ N) :
    (∑ i, ∫ x, (S i).indicator w x ∂μ) ≤ N * ∫ x, w x ∂μ := by
  classical
  have h₁ (i : ι) : Integrable ((S i).indicator w) μ := hw.indicator (hS i)
  rw [← integral_finsetSum Finset.univ (fun i _ => h₁ i), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum Finset.univ fun i _ => h₁ i)
    (hw.const_mul N)
  filter_upwards [hwn, hoverlap] with x hx hn
  change (∑ i, (S i).indicator w x) ≤ N * w x
  calc
    _ = (∑ i, (S i).indicator (fun _ => (1 : ℝ)) x) * w x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x ∈ S i <;> simp [hi]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hx

end NLW

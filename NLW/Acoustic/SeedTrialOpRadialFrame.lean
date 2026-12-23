module

public import NLW.Acoustic.InteriorCartesianLinearization
public import NLW.Radial.HyperboloidCartesian
import NLW.Acoustic.VanishClosePathEstCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The contraction of the radial Hessian with the gradient

Proof of Lemma 6.2 in the ball. For a radial graph the covariant Hessian applied twice to the
gradient is `v² v_ρ`. The identity holds in every orthonormal frame and at the axis. In the trial
operator this contraction is divided by `W_b` without a factor `α`
(`SeedTrialOpRadialBounds.contraction`).
-/

public section

open Filter
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The radial derivative of the reference in the length of the Cartesian vector. -/
@[expose] noncomputable def seedTrialOpSlope (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv g (Real.arsinh s) * (Real.sqrt (1 + s ^ 2))⁻¹

private theorem hasDerivAt_seedTrialOpSlope {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    HasDerivAt (seedTrialOpSlope g)
      (deriv (deriv g) (Real.arsinh s) * ((Real.sqrt (1 + s ^ 2))⁻¹) ^ 2 -
        deriv g (Real.arsinh s) * s * ((Real.sqrt (1 + s ^ 2))⁻¹) ^ 3) s := by
  have h0 : 0 < 1 + s ^ 2 := by positivity
  have h1 : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have hd : HasDerivAt (deriv g) (deriv (deriv g) (Real.arsinh s)) (Real.arsinh s) :=
    ((contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  refine ((hd.comp s (Real.hasDerivAt_arsinh s)).mul ((h2.sqrt h0.ne').inv h1)).congr_deriv ?_
  change deriv (deriv g) (Real.arsinh s) * (Real.sqrt (1 + s ^ 2))⁻¹ * (Real.sqrt (1 + s ^ 2))⁻¹ +
    deriv g (Real.arsinh s) * (-(2 * s / (2 * Real.sqrt (1 + s ^ 2))) /
      Real.sqrt (1 + s ^ 2) ^ 2) = _
  field_simp
  ring

theorem seedTrialOp_fderiv_reference {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) {Y : Space}
    (hY : Y ≠ 0) (u : Space) :
    fderiv ℝ (fun q : ST => hyperboloidReferenceHeight g q.2) (a, Y) (0, u) =
      seedTrialOpSlope g ‖Y‖ * (‖Y‖⁻¹ * ⟪Y, u⟫) := by
  have h := ((hg.differentiable (by simp) (Real.arsinh ‖Y‖)).hasDerivAt.comp ‖Y‖
    (Real.hasDerivAt_arsinh ‖Y‖)).comp_hasFDerivAt Y
      (hasFDerivAt_norm_eq_innerSL_sphereNormalize hY)
  have h' : HasFDerivAt (fun q : ST => hyperboloidReferenceHeight g q.2) _ (a, Y) :=
    HasFDerivAt.comp (g := hyperboloidReferenceHeight g) (a, Y) h hasFDerivAt_snd
  rw [h'.fderiv]
  change deriv g (Real.arsinh ‖Y‖) * (Real.sqrt (1 + ‖Y‖ ^ 2))⁻¹ *
    ⟪(sphereNormalize Y : Space), u⟫ = _
  rw [coe_sphereNormalize_of_ne_zero hY, real_inner_smul_left, seedTrialOpSlope]

private theorem fderiv_fderiv_reference {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : Function.Even g) (a : ℝ) {n : Space} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ fun q : ST => hyperboloidReferenceHeight g q.2) (a, r • n) (0, n) (0, n) =
      deriv (deriv g) (Real.arsinh r) * ((Real.sqrt (1 + r ^ 2))⁻¹) ^ 2 -
        deriv g (Real.arsinh r) * r * ((Real.sqrt (1 + r ^ 2))⁻¹) ^ 3 := by
  let G : ST → ℝ := fun q => hyperboloidReferenceHeight g q.2
  have hG : ContDiff ℝ ∞ G := (contDiff_hyperboloidReferenceHeight hg he).comp contDiff_snd
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (a, r • n) :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have hline : HasDerivAt (fun s : ℝ => ((a, s • n) : ST)) (0, n) r := by
    have h := (hasDerivAt_id r).smul_const n
    rw [one_smul] at h
    exact (hasDerivAt_const r a).prodMk h
  have h0 : HasDerivAt (fun s : ℝ => fderiv ℝ G (a, s • n))
      (fderiv ℝ (fderiv ℝ G) (a, r • n) (0, n)) r := hd.hasFDerivAt.comp_hasDerivAt r hline
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ G (a, s • n) (0, n))
      (fderiv ℝ (fderiv ℝ G) (a, r • n) (0, n) (0, n)) r :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, n) : ST)).hasFDerivAt.comp_hasDerivAt r h0)
  have h2 : (fun s : ℝ => fderiv ℝ G (a, s • n) (0, n)) =ᶠ[𝓝 r] seedTrialOpSlope g := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    have hs0 : s • n ≠ 0 := smul_ne_zero hs.ne' (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
    rw [seedTrialOp_fderiv_reference hg a hs0, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos hs,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      inv_mul_cancel₀ hs.ne', mul_one]
  exact h1.unique ((hasDerivAt_seedTrialOpSlope hg r).congr_of_eventuallyEq h2)

private theorem frameMap_unit {n : Space} (hn : ‖n‖ = 1) (r : ℝ) :
    interiorHyperbolicFrameMap (r • n) n = Real.sqrt (1 + r ^ 2) • n := by
  have h0 : 0 ≤ 1 + r ^ 2 := by positivity
  have h1 : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt h0
  have h2 : 0 < 1 + Real.sqrt (1 + r ^ 2) := by positivity
  rw [interiorHyperbolicFrameMap_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, one_pow, mul_one, smul_smul]
  conv_lhs => rw [← one_smul ℝ n, smul_smul, mul_one]
  rw [← add_smul]
  congr 1
  field_simp
  linarith

/-- Proof of Lemma 6.2 in the ball: in every orthonormal frame the Hessian of the radial background
applied twice to its gradient is `v² v_ρ`, also at the axis. -/
theorem seedTrialOp_radial_contraction (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g) (a : ℝ) (X : Space) :
    let p := acousticInteriorCartesianFirst e (fun q => hyperboloidReferenceHeight g q.2) (a, X)
    let H := acousticInteriorCartesianSecond e (fun q => hyperboloidReferenceHeight g q.2) (a, X)
    ∑ i, ∑ j, H.1 i j * (p.2 i * p.2 j) =
      deriv g (Real.arsinh ‖X‖) ^ 2 * deriv (deriv g) (Real.arsinh ‖X‖) := by
  intro p H
  let G : ST → ℝ := fun q => hyperboloidReferenceHeight g q.2
  have hG : ContDiff ℝ ∞ G := (contDiff_hyperboloidReferenceHeight hg he).comp contDiff_snd
  rcases eq_or_ne X 0 with rfl | hX
  · have h0 : deriv g (Real.arsinh ‖(0 : Space)‖) = 0 := by
      rw [norm_zero, Real.arsinh_zero]
      have h : deriv g (-0) = -deriv g 0 := by
        have h' := deriv_comp_neg g 0
        rw [show (fun x => g (-x)) = g from funext he] at h'
        rw [h', neg_neg]
      rw [neg_zero] at h
      linarith
    have h1 : seedSpacelike p = 1 := by
      change seedSpacelike (acousticInteriorCartesianFirst e G ((a, 0) : ST)) = 1
      rw [seedSpacelike_acousticInteriorCartesianFirst_eq_dual e (hG.differentiable (by simp) _)]
      change 1 - ‖hyperboloidDualVector 0 (gradient (hyperboloidReferenceHeight g) 0)‖ ^ 2 = 1
      rw [norm_hyperboloidDualVector_gradient_reference_sq (hg.of_le (by simp)) he, h0]
      norm_num
    have h2 : ∑ i, p.2 i ^ 2 = 0 := by
      unfold seedSpacelike at h1
      linarith
    have h3 (i : Fin 3) : p.2 i = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h2 i (Finset.mem_univ i))
    simp only [h3, h0, zero_mul, mul_zero, Finset.sum_const_zero, ne_eq, two_ne_zero,
      not_false_eq_true, zero_pow]
  · set r := ‖X‖ with hr
    have hr0 : 0 < r := norm_pos_iff.mpr hX
    obtain ⟨n, hn, hXn⟩ : ∃ n : Space, ‖n‖ = 1 ∧ X = r • n :=
      ⟨r⁻¹ • X, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne'], by
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]⟩
    let τ := Real.sqrt (1 + r ^ 2)
    let v := deriv g (Real.arsinh r)
    have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ2 : τ ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    let P : Space →L[ℝ] ST :=
      (ContinuousLinearMap.inr ℝ ℝ Space).comp (interiorHyperbolicFrameMap X)
    have hfirst (u : Space) : fderiv ℝ G (a, X) (0, u) = v * τ⁻¹ * ⟪n, u⟫ := by
      rw [seedTrialOp_fderiv_reference hg a hX, ← hr, seedTrialOpSlope]
      conv_lhs => rw [hXn, real_inner_smul_left]
      rw [inv_mul_cancel_left₀ hr0.ne']
    have hp (i : Fin 3) : p.2 i = v * ⟪n, e i⟫ := by
      change fderiv ℝ G (a, X) (0, interiorHyperbolicFrameMap X (e i)) = _
      rw [hfirst, ← inner_interiorHyperbolicFrameMap, hXn, frameMap_unit hn, real_inner_smul_left]
      change v * τ⁻¹ * (τ * _) = _
      field_simp
    have hH (i j : Fin 3) : H.1 i j =
        fderiv ℝ (fderiv ℝ G) (a, X) (P (e i)) (P (e j)) + ⟪e i, e j⟫ * (v * τ⁻¹ * r) := by
      change fderiv ℝ (fderiv ℝ G) (a, X) (0, interiorHyperbolicFrameMap X (e i))
          (0, interiorHyperbolicFrameMap X (e j)) -
        fderiv ℝ G (a, X) (0, interiorHyperbolicConnection X (interiorHyperbolicFrameMap X (e i))
          (interiorHyperbolicFrameMap X (e j))) = _
      rw [hfirst, interiorHyperbolicConnection, interiorHyperbolicMetric_frameMap, neg_smul,
        inner_neg_right, real_inner_smul_right]
      have h5 : ⟪n, X⟫ = r := by
        conv_lhs => rw [hXn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
        ring
      rw [h5]
      change _ = fderiv ℝ (fderiv ℝ G) (a, X) (0, interiorHyperbolicFrameMap X (e i))
        (0, interiorHyperbolicFrameMap X (e j)) + _
      ring
    have hexp : ∑ i, ⟪n, e i⟫ • e i = n := by
      conv_rhs => rw [← e.sum_repr' n]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    have hsq : ∑ i, ⟪n, e i⟫ * ⟪n, e i⟫ = 1 := by
      have h := e.sum_sq_inner_left n
      rw [hn, one_pow] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have hB : ∑ i, ∑ j, fderiv ℝ (fderiv ℝ G) (a, X) (P (e i)) (P (e j)) *
        (⟪n, e i⟫ * ⟪n, e j⟫) = fderiv ℝ (fderiv ℝ G) (a, X) (P n) (P n) := by
      conv_rhs => rw [← hexp]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hI : ∑ i, ∑ j, ⟪e i, e j⟫ * (⟪n, e i⟫ * ⟪n, e j⟫) = 1 := by
      simp only [e.inner_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      exact hsq
    have hPn : P n = τ • ((0, n) : ST) := by
      change ((0 : ℝ), interiorHyperbolicFrameMap X n) = _
      rw [hXn, frameMap_unit hn, Prod.smul_mk, smul_zero]
    have hsecond : fderiv ℝ (fderiv ℝ G) (a, X) (0, n) (0, n) =
        deriv (deriv g) (Real.arsinh r) * τ⁻¹ ^ 2 - v * r * τ⁻¹ ^ 3 := by
      conv_lhs => rw [hXn]
      exact fderiv_fderiv_reference hg he a hn hr0
    have hsum : ∑ i, ∑ j, H.1 i j * (p.2 i * p.2 j) = v ^ 2 *
        (∑ i, ∑ j, fderiv ℝ (fderiv ℝ G) (a, X) (P (e i)) (P (e j)) * (⟪n, e i⟫ * ⟪n, e j⟫)) +
          v ^ 2 * (v * τ⁻¹ * r) * ∑ i, ∑ j, ⟪e i, e j⟫ * (⟪n, e i⟫ * ⟪n, e j⟫) := by
      simp only [hH, hp, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hB, hI, hPn, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hsecond]
    change _ = v ^ 2 * _
    field_simp
    ring

end NLW

module

public import NLW.Acoustic.SeedTrialOpFrameAlgebra
public import NLW.Radial.BallEllipticActual
import NLW.Acoustic.SeedTrialOpRadialFrame
import NLW.Acoustic.SeedRadialTrialJets
import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.BallEllipticFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball operator at the zero trial field

(5.1) and the proof of Lemma 6.2 in the ball. At the trial field zero the operator of the physical
prescription on the radial background is the operator `L_b` on smooth fields on the ball, at every
point including the center.
-/

public section

open Finset Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace NLW

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow

/-- The operator at the zero trial field when the gradient of the background is an
eigenvector of its Hessian. -/
theorem seedTrialOperator_zero_of_eigen {n : ℕ} (α c : ℝ) {p q : SeedFirstJet n}
    {H K : SeedHessianJet n} {w : ℝ} (hp : p.1 = 0) (hH₁ : H.2.1 = 0) (hH₂ : H.2.2 = 0)
    (hs : ∀ i j, H.1 i j = H.1 j i) (hw : ∀ j, ∑ i, H.1 i j * p.2 i = w * p.2 j) :
    seedTrialOperator α c p 0 q H K =
      ∑ i, K.1 i i - 2 * α / (1 - ∑ i, p.2 i ^ 2) * ∑ i, ∑ j, K.1 i j * (p.2 i * p.2 j) -
        4 * α * w / (1 - ∑ i, p.2 i ^ 2) ^ 2 * (∑ i, p.2 i * q.2 i) -
          2 * (1 + 2 * α) * (∑ i, p.2 i * K.2.1 i) -
            (1 + 2 * α) * (1 - ∑ i, p.2 i ^ 2) * K.2.2 := by
  set W := 1 - ∑ i, p.2 i ^ 2 with hWdef
  have hsp : seedSpacelike p = W := rfl
  have hvar : seedSpacelikeVariation p q = -(2 * ∑ i, p.2 i * q.2 i) := by
    rw [seedSpacelikeVariation, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h₁ : ∑ i, ∑ j, H.1 i j * (q.2 i * p.2 j) = w * ∑ i, p.2 i * q.2 i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := hw i
    simp only [hs _ i] at h
    calc
      _ = q.2 i * ∑ j, H.1 i j * p.2 j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h]; ring
  have h₂ : ∑ i, ∑ j, H.1 i j * (p.2 i * q.2 j) = w * ∑ i, p.2 i * q.2 i := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]; ring
  have h₃ : ∑ i, ∑ j, H.1 i j * (p.2 i * p.2 j) = w * (1 - W) := by
    rw [sum_comm, hWdef, sub_sub_cancel, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = p.2 j * ∑ i, H.1 i j * p.2 i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hw]; ring
  have hK : seedContract K (seedTensor α p) = ∑ i, K.1 i i -
      2 * α / W * ∑ i, ∑ j, K.1 i j * (p.2 i * p.2 j) - 2 * (1 + 2 * α) * (∑ i, p.2 i * K.2.1 i) -
        (1 + 2 * α) * W * K.2.2 := by
    rw [seedContract_apply]
    have e₁ : ∑ i, ∑ j, K.1 i j * (seedTensor α p).1 i j =
        ∑ i, K.1 i i - 2 * α / W * ∑ i, ∑ j, K.1 i j * (p.2 i * p.2 j) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      simp only [seedTensor, hsp, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
        sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have e₂ : ∑ i, 2 * K.2.1 i * (seedTensor α p).2.1 i =
        -(2 * (1 + 2 * α) * ∑ i, p.2 i * K.2.1 i) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [seedTensor, seedSlope, hp, add_zero, div_one]
      ring
    rw [e₁, e₂]
    simp only [seedTensor, seedSlope, hp, hsp, add_zero, one_pow, div_one]
    ring
  have hH : seedContract H (seedTensorVariation α p q) =
      -(4 * α * w / W ^ 2 * ∑ i, p.2 i * q.2 i) := by
    rw [seedContract_apply]
    simp only [hH₁, hH₂, Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
    have e : ∑ i, ∑ j, H.1 i j * (seedTensorVariation α p q).1 i j =
        -(2 * α) / W ^ 2 * (W * (∑ i, ∑ j, H.1 i j * (q.2 i * p.2 j) +
          ∑ i, ∑ j, H.1 i j * (p.2 i * q.2 j)) -
            seedSpacelikeVariation p q * ∑ i, ∑ j, H.1 i j * (p.2 i * p.2 j)) := by
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [seedTensorVariation, hsp]
      ring
    rw [e, h₁, h₂, h₃, hvar]
    ring
  rw [seed_trial_operator_zero, hK, hH]
  ring

section Radial

variable {g : ℝ → ℝ} {Y : Space}

private theorem time_eq (Y : Space) : joinedHyperboloidTime Y = Real.sqrt (1 + ‖Y‖ ^ 2) := rfl

/-- The derivative along a frame vector of a radial function. -/
private theorem deriv_radial (hg : ContDiff ℝ ∞ g) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3) {z : Slow} (hz : z.2 ≠ 0) :
    seedTrialOpDeriv ε Ω b (some i) (fun y : Slow => hyperboloidReferenceHeight g y.2) z =
      deriv g (Real.arsinh ‖z.2‖) * (‖z.2‖⁻¹ * ⟪z.2, b i⟫) := by
  have hT : 0 < Real.sqrt (1 + ‖z.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ 2 = 1 + ‖z.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 < ‖z.2‖ := norm_pos_iff.2 hz
  have hd : DifferentiableAt ℝ (hyperboloidReferenceHeight g) z.2 :=
    ((hg.differentiable (by simp) _).comp _ (Real.differentiable_arsinh _)).comp z.2
      ((contDiffAt_norm ℝ hz).differentiableAt one_ne_zero)
  have h₁ : HasFDerivAt (fun y : Slow => hyperboloidReferenceHeight g y.2) _ z :=
    HasFDerivAt.comp (g := hyperboloidReferenceHeight g) z hd.hasFDerivAt hasFDerivAt_snd
  have h₂ : HasFDerivAt (fun q : ST => hyperboloidReferenceHeight g q.2) _ ((0 : ℝ), z.2) :=
    HasFDerivAt.comp (g := hyperboloidReferenceHeight g) ((0 : ℝ), z.2) hd.hasFDerivAt
      hasFDerivAt_snd
  have h := seedTrialOp_fderiv_reference hg 0 hz (interiorHyperbolicFrameMap z.2 (b i))
  rw [h₂.fderiv] at h
  have h₃ : seedTrialOpDeriv ε Ω b (some i) (fun y : Slow => hyperboloidReferenceHeight g y.2) z =
      fderiv ℝ (hyperboloidReferenceHeight g) z.2 (interiorHyperbolicFrameMap z.2 (b i)) := by
    rw [seedTrialOpDeriv, h₁.fderiv]
    rfl
  refine h₃.trans (h.trans ?_)
  rw [seedTrialOpSlope, interiorHyperbolicFrameMap_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have h₄ : ‖z.2‖ ^ 2 = Real.sqrt (1 + ‖z.2‖ ^ 2) ^ 2 - 1 := by rw [hsq]; ring
  set T := Real.sqrt (1 + ‖z.2‖ ^ 2)
  have h₅ : ⟪z.2, b i⟫ + ⟪z.2, b i⟫ / (1 + T) * ‖z.2‖ ^ 2 = T * ⟪z.2, b i⟫ := by
    rw [h₄]
    field_simp
    ring
  rw [h₅]
  field_simp

private theorem deriv_even_zero (hge : Function.Even g) : deriv g 0 = 0 := by
  have h := deriv_comp_neg g 0
  rw [show (fun x => g (-x)) = g from funext hge, neg_zero] at h
  linarith

/-- The spacelike factor of the background is `1 - v ^ 2`. -/
theorem seedSpacelike_seedTrialOpBallBase (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) :
    seedSpacelike (seedTrialOpBallBase g b z) = 1 - deriv g (Real.arsinh ‖z.2‖) ^ 2 := by
  have hG : ContDiff ℝ ∞ (fun q : ST => hyperboloidReferenceHeight g q.2) :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have h := seedSpacelike_acousticInteriorCartesianFirst_eq_dual b (a := 0) (x := z.2)
    (hG.differentiable (by simp) _)
  change _ = 1 - ‖hyperboloidDualVector z.2 (gradient (hyperboloidReferenceHeight g) z.2)‖ ^ 2 at h
  rw [norm_hyperboloidDualVector_gradient_reference_sq (hg.of_le (by simp)) hge] at h
  exact h

/-- The square of the gradient of the background. -/
private theorem sum_sq_gradient (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) :
    ∑ i, seedTrialOpDeriv ε Ω b (some i) (fun y : Slow => hyperboloidReferenceHeight g y.2) z ^ 2 =
      deriv g (Real.arsinh ‖z.2‖) ^ 2 := by
  have hG' : ContDiff ℝ ∞ (fun q : Slow => hyperboloidReferenceHeight g q.2) :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have h := seedSpacelike_seedTrialOpBallBase hg hge b z
  have h₁ : seedTrialOpBallBase g b z =
      seedTrialOpBallFirst ε Ω b (fun y : Slow => hyperboloidReferenceHeight g y.2) z := rfl
  rw [h₁, seedTrialOpBallFirst_eq ε Ω b (hG'.of_le (by simp)), seedSpacelike] at h
  linarith

private theorem gradient_zero (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3) {z : Slow} (hz : z.2 = 0) :
    seedTrialOpDeriv ε Ω b (some i) (fun y : Slow => hyperboloidReferenceHeight g y.2) z = 0 := by
  have h := sum_sq_gradient hg hge ε Ω b z
  rw [hz, norm_zero, Real.arsinh_zero, deriv_even_zero hge, zero_pow two_ne_zero] at h
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h i (Finset.mem_univ i))

/-- The gradient of the background is an eigenvector of its Hessian. -/
private theorem hessian_gradient (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) (j : Fin 3) :
    let G : Slow → ℝ := fun y => hyperboloidReferenceHeight g y.2
    ∑ i, (seedTrialOpBallSecond ε Ω b G z).1 i j * seedTrialOpDeriv ε Ω b (some i) G z =
      deriv (deriv g) (Real.arsinh ‖z.2‖) * seedTrialOpDeriv ε Ω b (some j) G z := by
  intro G
  have hG : ContDiff ℝ ∞ G := (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  by_cases hz : z.2 = 0
  · have h (i : Fin 3) : seedTrialOpDeriv ε Ω b (some i) G z = 0 :=
      gradient_zero hg hge ε Ω b i hz
    simp only [h, mul_zero, sum_const_zero]
  · have hv : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    have h := sum_seedTrialOpBallSecond_mul_gradient ε Ω b hG z j
    have h₁ : (fun y => ∑ i, seedTrialOpDeriv ε Ω b (some i) G y *
        seedTrialOpDeriv ε Ω b (some i) G y) =
          fun y : Slow => hyperboloidReferenceHeight (fun t => deriv g t ^ 2) y.2 := by
      funext y
      refine (sum_congr rfl fun i _ => (sq _).symm).trans ?_
      exact sum_sq_gradient hg hge ε Ω b y
    rw [h₁, deriv_radial (hv.pow 2) ε Ω b j hz] at h
    have h₂ : deriv (fun t => deriv g t ^ 2) (Real.arsinh ‖z.2‖) =
        2 * (deriv g (Real.arsinh ‖z.2‖) * deriv (deriv g) (Real.arsinh ‖z.2‖)) := by
      have h := ((hv.differentiable (by simp) (Real.arsinh ‖z.2‖)).hasDerivAt.pow 2).deriv
      refine h.trans ?_
      push_cast
      ring
    rw [h₂] at h
    have h₃ : seedTrialOpDeriv ε Ω b (some j) G z = _ := deriv_radial hg ε Ω b j hz
    rw [h₃]
    linear_combination h / 2

/-- The derivative along the gradient of the background is the derivative along the velocity
field `v ∂_ξ`. -/
private theorem along_eq (hv : IsBallProfile (deriv g)) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space) (u : Ball) :
    seedTrialOpAlong ε Ω b (fun y => hyperboloidReferenceHeight g y.2) (u : Slow → ℝ) =
      (ballVelocityMap hv u : Slow → ℝ) := by
  funext z
  have hR : (ballVelocityMap hv u : Slow → ℝ) z =
      ballVelocityFactor (deriv g) (Real.arsinh ‖z.2‖) * fderiv ℝ (u : Slow → ℝ) z (0, z.2) := by
    change ballVelocityFactor (deriv g) (acousticChartRadius 0 z.2) *
      fderiv ℝ (u : Slow → ℝ) z (0 + (0, z.2)) = _
    rw [zero_add, acousticChartRadius, joinedHyperboloidBoost_zero]
  rw [hR]
  by_cases hz : z.2 = 0
  · have h (i : Fin 3) : seedTrialOpDeriv ε Ω b (some i)
        (fun y : Slow => hyperboloidReferenceHeight g y.2) z = 0 := gradient_zero hg hge ε Ω b i hz
    simp only [seedTrialOpAlong, h, zero_mul, sum_const_zero, hz, Prod.mk_zero_zero, map_zero,
      mul_zero]
  · have hn : 0 < ‖z.2‖ := norm_pos_iff.2 hz
    set T := Real.sqrt (1 + ‖z.2‖ ^ 2) with hTdef
    have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
    have hsq : T ^ 2 = 1 + ‖z.2‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hξ : 0 < Real.arsinh ‖z.2‖ := Real.arsinh_pos_iff.2 hn
    have h₁ : ((0 : Angles), T • z.2) = ∑ i, ⟪z.2, b i⟫ • seedTrialOpVector ε Ω b (some i) z := by
      have h : ∑ i, ⟪z.2, b i⟫ • interiorHyperbolicFrameMap z.2 (b i) = T • z.2 := by
        have h := congrArg (interiorHyperbolicFrameMap z.2) (b.sum_repr' z.2)
        rw [map_sum] at h
        have h' : ∑ i, ⟪z.2, b i⟫ • interiorHyperbolicFrameMap z.2 (b i) =
            interiorHyperbolicFrameMap z.2 z.2 := by
          rw [← h]
          exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]
        have h₂ : 1 + ‖z.2‖ ^ 2 / (1 + T) = T := by
          rw [show ‖z.2‖ ^ 2 = T ^ 2 - 1 by rw [hsq]; ring]
          field_simp
          ring
        rw [h', interiorHyperbolicFrameMap_apply, real_inner_self_eq_norm_sq]
        conv_rhs => rw [← h₂]
        rw [add_smul, one_smul]
      refine Prod.ext ?_ ?_
      · simp [seedTrialOpVector, Prod.fst_sum]
      · simpa [seedTrialOpVector, Prod.snd_sum] using h.symm
    have h₂ : T * fderiv ℝ (u : Slow → ℝ) z (0, z.2) =
        ∑ i, ⟪z.2, b i⟫ * seedTrialOpDeriv ε Ω b (some i) (u : Slow → ℝ) z := by
      have h := congrArg (fderiv ℝ (u : Slow → ℝ) z) h₁
      rw [map_sum, show ((0 : Angles), T • z.2) = T • ((0, z.2) : Slow) by
        rw [Prod.smul_mk, smul_zero], map_smul, smul_eq_mul] at h
      refine h.trans (sum_congr rfl fun i _ => ?_)
      rw [map_smul, smul_eq_mul]
      rfl
    have h₃ : ballVelocityFactor (deriv g) (Real.arsinh ‖z.2‖) =
        deriv g (Real.arsinh ‖z.2‖) * (‖z.2‖⁻¹ * T) := by
      rw [ballVelocityFactor, dslope_of_ne _ hξ.ne', slope_def_field, sub_zero,
        deriv_even_zero hge, sub_zero, sinhc_eq_sinh_div hξ.ne', Real.sinh_arsinh,
        Real.cosh_arsinh, ← hTdef]
      field_simp
    rw [h₃, mul_assoc, mul_assoc, h₂, seedTrialOpAlong, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h₄ : seedTrialOpDeriv ε Ω b (some i) (fun y : Slow => hyperboloidReferenceHeight g y.2) z =
      _ := deriv_radial hg ε Ω b i hz
    rw [h₄]
    ring

end Radial

section Operator

variable {g : ℝ → ℝ}

private theorem ratioSlope_eq (hv : IsBallProfile (deriv g)) (α s : ℝ) :
    ballRatioSlope α (deriv g) s = 2 * α * deriv (deriv g) s * (1 + deriv g s ^ 2) /
      (1 - deriv g s ^ 2) ^ 2 := by
  have hd := (hv.smooth.differentiable (by simp) s).hasDerivAt
  have hW := hv.one_sub_ne s
  have h := (((hasDerivAt_const s (2 * α)).div ((hd.pow 2).const_sub 1) hW).mul hd).deriv
  refine h.trans ?_
  push_cast
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

/-- The trace of the covariant Hessian of a smooth field on the ball. -/
private theorem trace_eq (ε : ℝ) (Ω : Angles) (u : Ball) (z : Slow) :
    ∑ i, (seedTrialOpBallSecond ε Ω (EuclideanSpace.basisFun (Fin 3) ℝ) (u : Slow → ℝ) z).1 i i =
      (ballFlatLaplacian u : Slow → ℝ) z + (ballEulerField (ballEulerField u) : Slow → ℝ) z +
        2 * (ballEulerField u : Slow → ℝ) z := by
  have hu : ContDiff ℝ ∞ (u : Slow → ℝ) := joinedSmoothAlgebra_contDiff u
  have hd : DifferentiableAt ℝ (fderiv ℝ (u : Slow → ℝ)) z :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hE (y : Slow) : (ballEulerField u : Slow → ℝ) y = fderiv ℝ (u : Slow → ℝ) y (0, y.2) := by
    change fderiv ℝ (u : Slow → ℝ) y (0 + (0, y.2)) = _
    rw [zero_add]
  have hEE : (ballEulerField (ballEulerField u) : Slow → ℝ) z =
      fderiv ℝ (fderiv ℝ (u : Slow → ℝ)) z (0, z.2) (0, z.2) +
        fderiv ℝ (u : Slow → ℝ) z (0, z.2) := by
    change fderiv ℝ (ballEulerField u : Slow → ℝ) z (0 + (0, z.2)) = _
    rw [zero_add, funext hE]
    have h : HasFDerivAt (fun y : Slow => ((0 : Angles), y.2)) _ z :=
      (hasFDerivAt_const (0 : Angles) z).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Angles) (F := Space) (p := z))
    rw [fderiv_clm_apply hd h.differentiableAt, h.fderiv]
    exact add_comm _ _
  have hL : (ballFlatLaplacian u : Slow → ℝ) z = ∑ i, fderiv ℝ (fderiv ℝ (u : Slow → ℝ)) z
      (0, EuclideanSpace.basisFun (Fin 3) ℝ i) (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [ballFlatLaplacian_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    have hc (y : Slow) : (ballConstantField (ballFrame i) u : Slow → ℝ) y =
        fderiv ℝ (u : Slow → ℝ) y (0, ballFrame i) := by
      change fderiv ℝ (u : Slow → ℝ) y ((0, ballFrame i) + 0) = _
      rw [add_zero]
    change fderiv ℝ (ballConstantField (ballFrame i) u : Slow → ℝ) z ((0, ballFrame i) + 0) = _
    rw [add_zero, funext hc, fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    change fderiv ℝ (u : Slow → ℝ) z 0 + _ = _
    rw [map_zero, zero_add]
    rfl
  rw [sum_seedTrialOpBallSecond_diag ε Ω _ (hu.of_le (cast_le_infty 2)), hEE, hL, hE]
  ring

/-- (5.1) and the proof of Lemma 6.2 in the ball: at the zero trial field the ball prescription on
the radial background is the operator `L_b`. -/
theorem seedInputsBallTrial_zero_eq_ballActualOperator (hv : IsBallProfile (deriv g))
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (α ε : ℝ) (Ω : Angles) (u : Ball) (z : Slow) :
    seedInputsBallTrial α ε 0 Ω g (EuclideanSpace.basisFun (Fin 3) ℝ) 0 (u : Slow → ℝ) z =
      (ballActualOperator hv α ε Ω u : Slow → ℝ) z := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G : Slow → ℝ := fun y => hyperboloidReferenceHeight g y.2
  let D := fun i => seedTrialOpDeriv ε Ω b (some i)
  let ξ := Real.arsinh ‖z.2‖
  have hu : ContDiff ℝ ∞ (u : Slow → ℝ) := joinedSmoothAlgebra_contDiff u
  have hG : ContDiff ℝ ∞ G := (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have h2 {f : Slow → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := hf.of_le (cast_le_infty 2)
  have hnone (f : Slow → ℝ) : seedTrialOpDeriv 0 0 b none f z = 0 := by
    have h : seedTrialOpVector 0 0 b none z = 0 := Prod.ext (smul_zero _) rfl
    rw [seedTrialOpDeriv, h, map_zero]
  have hfirst : seedTrialOpBallBase g b z = (0, fun i => D i G z) :=
    (seedTrialOpBallFirst_eq 0 0 b (hG.of_le (by simp)) z).trans (Prod.ext (hnone G) rfl)
  have htrial : seedTrialOpBallFirst ε Ω b 0 z = 0 := by
    refine (seedTrialOpBallFirst_eq ε Ω b contDiff_const z).trans ?_
    have h (k : Option (Fin 3)) : seedTrialOpDeriv ε Ω b k 0 z = 0 := by
      change fderiv ℝ (fun _ : Slow => (0 : ℝ)) z _ = 0
      rw [fderiv_fun_const]
      rfl
    exact Prod.ext (h none) (funext fun i => h (some i))
  have hq : seedTrialOpBallFirst ε Ω b (u : Slow → ℝ) z =
      (seedTrialOpDeriv ε Ω b none (u : Slow → ℝ) z, fun i => D i u z) :=
    seedTrialOpBallFirst_eq ε Ω b (hu.of_le (by simp)) z
  have hH := seedTrialOpBallSecond_eq 0 0 b (h2 hG) z
  have htime : (ballTimeField ε Ω u : Slow → ℝ) = seedTrialOpDeriv ε Ω b none (u : Slow → ℝ) :=
    funext fun y => by
      change fderiv ℝ (u : Slow → ℝ) y ((ε⁻¹ • Ω, 0) + 0) = _
      rw [add_zero]
      rfl
  have htime₂ : (ballTimeField ε Ω (ballTimeField ε Ω u) : Slow → ℝ) z =
      seedTrialOpDeriv ε Ω b none (seedTrialOpDeriv ε Ω b none (u : Slow → ℝ)) z := by
    rw [← htime]
    change fderiv ℝ (ballTimeField ε Ω u : Slow → ℝ) z ((ε⁻¹ • Ω, 0) + 0) = _
    rw [add_zero]
    rfl
  have hK := seedTrialOpBallSecond_eq ε Ω b (h2 hu) z
  have hsq : ∑ i, D i G z ^ 2 = deriv g ξ ^ 2 := sum_sq_gradient hg hge ε Ω b z
  have hV : ∑ i, D i G z * D i u z = (ballVelocityMap hv u : Slow → ℝ) z :=
    congrFun (along_eq hv hg hge ε Ω b u) z
  have hVV := seedTrialOpAlong_along ε Ω b hG hu
    (fun j => hessian_gradient hg hge ε Ω b z j)
  have hVt : ∑ i, D i G z * (seedTrialOpBallSecond ε Ω b (u : Slow → ℝ) z).2.1 i =
      (ballVelocityMap hv (ballTimeField ε Ω u) : Slow → ℝ) z := by
    refine Eq.trans ?_ (congrFun (along_eq hv hg hge ε Ω b (ballTimeField ε Ω u)) z)
    refine sum_congr rfl fun i _ => ?_
    rw [hK, htime]
    exact congrArg (D i G z * ·) (seedTrialOpDeriv_none_comm ε Ω b (h2 hu) i z)
  rw [along_eq hv hg hge ε Ω b u, along_eq hv hg hge ε Ω b (ballVelocityMap hv u)] at hVV
  rw [seedInputsBallTrial_zero]
  change seedTrialOperator α (α * ε / 2) (seedTrialOpBallBase g b z)
    (seedTrialOpBallFirst ε Ω b 0 z) (seedTrialOpBallFirst ε Ω b (u : Slow → ℝ) z)
      (seedTrialOpBallSecond 0 0 b G z) (seedTrialOpBallSecond ε Ω b (u : Slow → ℝ) z) = _
  rw [htrial, hfirst, hq, seedTrialOperator_zero_of_eigen α (α * ε / 2) (w := deriv (deriv g) ξ) rfl
    ((congrArg (fun J => J.2.1) hH).trans (funext fun i => hnone _))
    ((congrArg (fun J => J.2.2) hH).trans (hnone _))
    (seedTrialOpBallSecond_symm 0 0 b (h2 hG) z) (fun j => hessian_gradient hg hge 0 0 b z j)]
  have hR : (ballActualOperator hv α ε Ω u : Slow → ℝ) z =
      ((ballFlatLaplacian u : Slow → ℝ) z + (ballEulerField (ballEulerField u) : Slow → ℝ) z +
        2 * (ballEulerField u : Slow → ℝ) z) -
      ballRatio α (deriv g) ξ * (ballVelocityMap hv (ballVelocityMap hv u) : Slow → ℝ) z -
      ballRatioSlope α (deriv g) ξ * (ballVelocityMap hv u : Slow → ℝ) z -
      (2 * (1 + 2 * α)) * (ballVelocityMap hv (ballTimeField ε Ω u) : Slow → ℝ) z -
      (1 + 2 * α) * ((1 - deriv g ξ ^ 2) *
        (ballTimeField ε Ω (ballTimeField ε Ω u) : Slow → ℝ) z) := by
    have h : acousticChartRadius 0 z.2 = ξ := by rw [acousticChartRadius, joinedHyperboloidBoost_zero]
    rw [← h]
    rfl
  have hKK : ∑ i, ∑ j, (seedTrialOpBallSecond ε Ω b (u : Slow → ℝ) z).1 i j *
      (D i G z * D j G z) = (ballVelocityMap hv (ballVelocityMap hv u) : Slow → ℝ) z -
        deriv (deriv g) ξ * (ballVelocityMap hv u : Slow → ℝ) z := by
    rw [hVV]
    ring
  have hW := hv.one_sub_ne ξ
  rw [hR, ← trace_eq ε Ω u z, htime₂, ← hVt, ratioSlope_eq hv, ballRatio]
  dsimp only
  rw [hsq, hV, hKK, congrArg (fun J => J.2.2) hK]
  field_simp
  ring

end Operator

end NLW

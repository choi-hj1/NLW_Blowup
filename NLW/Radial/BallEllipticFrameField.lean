module

public import NLW.Radial.BallEllipticFrame
public import NLW.Radial.BallEllipticStep

import all NLW.Radial.BallEllipticCovariance
import all NLW.Radial.BallEllipticFrame
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orthonormal frame of the ball in the hyperbolic charts

Section 5.1. The fields `E_i = ∂_i + x_i (1 + T)⁻¹ x · ∂`, `T = √(1 + |x|²)`, are orthonormal on
hyperbolic space in the coordinates `sinh ξ ω`. In the chart with center `c` the field `E_i` has the
coefficient `e_i + p_i w - 2 q_i u` with `u = c / (1 + T_c)` and rational functions `p_i, q_i` of
`w, T_w, u`, which are smooth for `|u| ≤ 1`. At the center it is `e_i`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

/-- The derivative `E_i g` along the frame. -/
@[expose] noncomputable def ballFrameDerivative (i : Fin 3) (g : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ g x (ballFrame i) + x i / (1 + joinedHyperboloidTime x) * fderiv ℝ g x x

/-- The denominator of the coefficients of the frame in a chart. -/
@[expose] noncomputable def ballFrameDenominator (u w : Space) : ℝ :=
  1 - ‖u‖ ^ 2 + joinedHyperboloidTime w * (1 + ‖u‖ ^ 2) + 2 * ⟪u, w⟫_ℝ

/-- The function `q_i` of the coefficients of the frame in a chart. -/
@[expose] noncomputable def ballFrameQ (i : Fin 3) (u w : Space) : ℝ :=
  (w i + (joinedHyperboloidTime w - 1) * u i) / ballFrameDenominator u w

/-- The coefficient of `E_i` in the chart with `c / (1 + T_c) = u`. -/
@[expose] noncomputable def ballFrameCoefficient (i : Fin 3) (u w : Space) : Space :=
  ballFrame i + (u i + (1 - ‖u‖ ^ 2) * ballFrameQ i u w) • w - (2 * ballFrameQ i u w) • u

/-- The parameter `c / (1 + T_c)` of the chart with center `c`. -/
@[expose] noncomputable def ballFrameParameter (c : Space) : Space :=
  (1 + joinedHyperboloidTime c)⁻¹ • c

private theorem frameTime_pos (x : Space) : 0 < joinedHyperboloidTime x :=
  Real.sqrt_pos.2 (by positivity)

private theorem frameTime_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem norm_lt_frameTime (x : Space) : ‖x‖ < joinedHyperboloidTime x :=
  Real.lt_sqrt_of_sq_lt (by linarith only)

theorem norm_ballFrameParameter_le (c : Space) : ‖ballFrameParameter c‖ ≤ 1 := by
  have h₁ := frameTime_pos c
  have h₂ := norm_lt_frameTime c
  rw [ballFrameParameter, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith only [h₂]

theorem ballFrameDenominator_pos {u : Space} (hu : ‖u‖ ≤ 1) (w : Space) :
    0 < ballFrameDenominator u w := by
  have h₁ := norm_lt_frameTime w
  have h₂ := abs_le.mp (abs_real_inner_le_norm u w)
  have h₃ := pow_le_one₀ (n := 2) (norm_nonneg u) hu
  have h₄ := mul_nonneg (norm_nonneg w) (sq_nonneg (1 - ‖u‖))
  have h₅ := mul_pos (sub_pos.mpr h₁) (show 0 < 1 + ‖u‖ ^ 2 by positivity)
  unfold ballFrameDenominator
  linarith only [h₂.1, h₃, h₄, h₅,
    show ‖w‖ * (1 - ‖u‖) ^ 2 = ‖w‖ * (1 + ‖u‖ ^ 2) - 2 * (‖u‖ * ‖w‖) by ring,
    show (joinedHyperboloidTime w - ‖w‖) * (1 + ‖u‖ ^ 2) =
      joinedHyperboloidTime w * (1 + ‖u‖ ^ 2) - ‖w‖ * (1 + ‖u‖ ^ 2) by ring]

/-- At the center of the chart the frame is the Cartesian one. -/
theorem ballFrameCoefficient_zero (i : Fin 3) (u : Space) : ballFrameCoefficient i u 0 = ballFrame i := by
  have h : ballFrameQ i u 0 = 0 := by
    simp [ballFrameQ, joinedHyperboloidTime]
  rw [ballFrameCoefficient, h, smul_zero, mul_zero, zero_smul, add_zero, sub_zero]

private theorem inner_ballFrame (i : Fin 3) (x : Space) : ⟪x, ballFrame i⟫_ℝ = x i := by
  simp [ballFrame, PiLp.inner_apply]

private theorem parameter_relations (c w : Space) :
    let u := ballFrameParameter c
    let a := (1 + joinedHyperboloidTime c)⁻¹
    ‖u‖ ^ 2 = 1 - 2 * a ∧ c = (1 + joinedHyperboloidTime c) • u ∧
      joinedHyperboloidBoost w (-c) = w + (⟪u, w⟫_ℝ + joinedHyperboloidTime w) • c ∧
      1 + joinedHyperboloidTime (joinedHyperboloidBoost w (-c)) =
        (1 + joinedHyperboloidTime c) / 2 * ballFrameDenominator u w := by
  intro u a
  have ht := frameTime_pos c
  have ht₁ : 1 + joinedHyperboloidTime c ≠ 0 := by positivity
  have hn : joinedHyperboloidTime (-c) = joinedHyperboloidTime c := by
    simp only [joinedHyperboloidTime, norm_neg]
  have hu : ⟪u, w⟫_ℝ = a * ⟪c, w⟫_ℝ := real_inner_smul_left _ _ _
  have h₁ : ‖u‖ ^ 2 = 1 - 2 * a := by
    have h : ‖u‖ = a * ‖c‖ := by
      rw [show u = a • c from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hc := frameTime_sq c
    rw [h, mul_pow, show ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 by linarith only [hc]]
    simp only [a]
    field_simp
    ring
  have h₂ : c = (1 + joinedHyperboloidTime c) • u := by
    rw [show u = (1 + joinedHyperboloidTime c)⁻¹ • c from rfl, smul_smul, mul_inv_cancel₀ ht₁, one_smul]
  have h₃ : joinedHyperboloidBoost w (-c) = w + (⟪u, w⟫_ℝ + joinedHyperboloidTime w) • c := by
    rw [joinedHyperboloidBoost, hn, inner_neg_right, real_inner_comm, hu, smul_neg, ← neg_smul]
    congr 2
    simp only [a]
    ring
  refine ⟨h₁, h₂, h₃, ?_⟩
  have h₄ : joinedHyperboloidTime (joinedHyperboloidBoost w (-c)) =
      joinedHyperboloidTime w * joinedHyperboloidTime c + ⟪c, w⟫_ℝ := by
    have h := cosh_arsinh_norm_joinedHyperboloidBoost w (-c)
    rw [Real.cosh_arsinh, hn, inner_neg_right, real_inner_comm] at h
    rw [joinedHyperboloidTime, h]
    ring
  rw [h₄, ballFrameDenominator, h₁, hu]
  simp only [a]
  field_simp
  ring

private theorem frame_ratio (i : Fin 3) (c w : Space) :
    let u := ballFrameParameter c
    joinedHyperboloidBoost w (-c) i / (1 + joinedHyperboloidTime (joinedHyperboloidBoost w (-c))) =
      u i + (1 - ‖u‖ ^ 2) * ballFrameQ i u w := by
  intro u
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parameter_relations c w
  have ht : 1 + joinedHyperboloidTime c ≠ 0 := by have := frameTime_pos c; positivity
  have hE : ballFrameDenominator u w ≠ 0 :=
    (ballFrameDenominator_pos (norm_ballFrameParameter_le c) w).ne'
  have hc : c i = (1 + joinedHyperboloidTime c) * u i := by
    conv_lhs => rw [h₂]
    rfl
  have hE₂ : ballFrameDenominator u w = 2 * (1 + joinedHyperboloidTime c)⁻¹ +
      joinedHyperboloidTime w * (2 - 2 * (1 + joinedHyperboloidTime c)⁻¹) + 2 * ⟪u, w⟫_ℝ := by
    rw [ballFrameDenominator, h₁]
    ring
  rw [h₄, h₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, h₁, ballFrameQ]
  set E := ballFrameDenominator u w
  field_simp
  field_simp at hE₂
  linear_combination -(u i) * hE₂

/-- The differential of the chart carries the coefficient to the frame. -/
theorem fderiv_boost_ballFrameCoefficient (i : Fin 3) (c w : Space) :
    fderiv ℝ (fun w => joinedHyperboloidBoost w (-c)) w
        (ballFrameCoefficient i (ballFrameParameter c) w) =
      ballFrame i + (joinedHyperboloidBoost w (-c) i /
        (1 + joinedHyperboloidTime (joinedHyperboloidBoost w (-c)))) • joinedHyperboloidBoost w (-c) := by
  have hr := frame_ratio i c w
  obtain ⟨h₁, h₂, h₃, -⟩ := parameter_relations c w
  set u := ballFrameParameter c
  dsimp only at hr
  rw [hr, h₃, fderiv_joinedHyperboloidBoost_apply]
  have hn : joinedHyperboloidTime (-c) = joinedHyperboloidTime c := by
    simp only [joinedHyperboloidTime, norm_neg]
  have ht : 1 + joinedHyperboloidTime c ≠ 0 := by have := frameTime_pos c; positivity
  have hT := (frameTime_pos w).ne'
  have hw := frameTime_sq w
  have hE := (ballFrameDenominator_pos (norm_ballFrameParameter_le c) w).ne'
  set T := joinedHyperboloidTime w
  set a := (1 + joinedHyperboloidTime c)⁻¹
  set q := ballFrameQ i u w with hq
  set p := u i + (1 - ‖u‖ ^ 2) * q with hp
  have hq' : q * (2 * a + T * (2 - 2 * a) + 2 * ⟪u, w⟫_ℝ) = w i + (T - 1) * u i := by
    have h := div_mul_cancel₀ (w i + (T - 1) * u i) hE
    rw [show ballFrameDenominator u w = 2 * a + T * (2 - 2 * a) + 2 * ⟪u, w⟫_ℝ by
      rw [ballFrameDenominator, h₁]; ring] at h
    rw [hq, ballFrameQ, show ballFrameDenominator u w = 2 * a + T * (2 - 2 * a) + 2 * ⟪u, w⟫_ℝ by
      rw [ballFrameDenominator, h₁]; ring]
    exact h
  have hA : ballFrameCoefficient i u w = ballFrame i + p • w - (2 * q) • u := rfl
  have hi₁ : ⟪u, ballFrameCoefficient i u w⟫_ℝ = u i + p * ⟪u, w⟫_ℝ - 2 * q * ‖u‖ ^ 2 := by
    rw [hA, inner_sub_right, inner_add_right, inner_ballFrame, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hi₂ : ⟪w, ballFrameCoefficient i u w⟫_ℝ = w i + p * (T ^ 2 - 1) - 2 * q * ⟪u, w⟫_ℝ := by
    rw [hA, inner_sub_right, inner_add_right, inner_ballFrame, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u w, hw]
    ring
  have hi₃ : (1 + joinedHyperboloidTime (-c))⁻¹ * ⟪-c, ballFrameCoefficient i u w⟫_ℝ =
      -⟪u, ballFrameCoefficient i u w⟫_ℝ := by
    rw [hn, inner_neg_left, show ⟪u, ballFrameCoefficient i u w⟫_ℝ =
      a * ⟪c, ballFrameCoefficient i u w⟫_ℝ from real_inner_smul_left _ _ _]
    ring
  rw [hi₃, hi₁, hi₂, smul_neg, ← neg_smul, hA]
  have hu : u = a • c := rfl
  have hs : -(2 * q) * a + -(-(u i + p * ⟪u, w⟫_ℝ - 2 * q * ‖u‖ ^ 2) -
      T⁻¹ * (w i + p * (T ^ 2 - 1) - 2 * q * ⟪u, w⟫_ℝ)) = p * (⟪u, w⟫_ℝ + T) := by
    rw [hp, h₁]
    field_simp
    linear_combination -hq'
  have hv : ballFrame i + p • w - (2 * q) • u + -(-(u i + p * ⟪u, w⟫_ℝ - 2 * q * ‖u‖ ^ 2) -
      T⁻¹ * (w i + p * (T ^ 2 - 1) - 2 * q * ⟪u, w⟫_ℝ)) • c =
      ballFrame i + p • w + (-(2 * q) * a + -(-(u i + p * ⟪u, w⟫_ℝ - 2 * q * ‖u‖ ^ 2) -
      T⁻¹ * (w i + p * (T ^ 2 - 1) - 2 * q * ⟪u, w⟫_ℝ))) • c := by
    have hcu : (-(2 * q) * a) • c = -((2 * q) • u) :=
      calc
        _ = -(((2 * q) * a) • c) := by rw [neg_mul, neg_smul]
        _ = -((2 * q) • (a • c)) := by rw [mul_smul (2 * q) a c]
    rw [add_smul _ _ c, hcu]
    abel
  rw [hv, hs, smul_add, smul_smul]
  abel

/-- The derivative along the coefficient of `E_i` in the chart with center `c`. -/
@[expose] noncomputable def ballFrameChart (i : Fin 3) (c : Space) (G : Space → ℝ) (w : Space) : ℝ :=
  fderiv ℝ G w (ballFrameCoefficient i (ballFrameParameter c) w)

/-- The frame derivative in the chart with center `c`. -/
theorem ballBoost_frameDerivative (i : Fin 3) (c : Space) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    ballBoost c (ballFrameDerivative i g) = ballFrameChart i c (ballBoost c g) := by
  funext w
  have hB := contDiff_joinedHyperboloidBoost_fixed (-c)
  have h := fderiv_comp w (hg.differentiable (by simp) _) (hB.differentiable (by simp) w)
  have h₁ : fderiv ℝ (ballBoost c g) w = (fderiv ℝ g (joinedHyperboloidBoost w (-c))).comp
      (fderiv ℝ (fun w => joinedHyperboloidBoost w (-c)) w) := h
  rw [ballFrameChart, h₁, ContinuousLinearMap.comp_apply, fderiv_boost_ballFrameCoefficient,
    map_add, map_smul, smul_eq_mul]
  rfl

private theorem contDiff_frameTime : ContDiff ℝ ∞ joinedHyperboloidTime := by
  have h : ContDiff ℝ ∞ fun x : Space => 1 + ‖x‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  exact h.sqrt fun x => by positivity

private theorem contDiff_component (i : Fin 3) : ContDiff ℝ ∞ fun x : Space => x i :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff

theorem contDiff_ballFrameDerivative (i : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ballFrameDerivative i g) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hr : ContDiff ℝ ∞ fun x : Space => x i / (1 + joinedHyperboloidTime x) :=
    (contDiff_component i).div (contDiff_const.add contDiff_frameTime) fun x => by
      have := frameTime_pos x
      positivity
  exact (hd.clm_apply contDiff_const).add (hr.mul (hd.clm_apply contDiff_id))

private theorem contDiff_denominator :
    ContDiff ℝ ∞ fun z : Space × Space => ballFrameDenominator z.1 z.2 := by
  have hT : ContDiff ℝ ∞ fun z : Space × Space => joinedHyperboloidTime z.2 :=
    contDiff_frameTime.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun z : Space × Space => ‖z.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun z : Space × Space => ⟪z.1, z.2⟫_ℝ := contDiff_fst.inner ℝ contDiff_snd
  unfold ballFrameDenominator
  exact ((contDiff_const.sub hu).add (hT.mul (contDiff_const.add hu))).add (contDiff_const.mul hi)

private theorem contDiffOn_q (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Space × Space => ballFrameQ i z.1 z.2)
      {z | 0 < ballFrameDenominator z.1 z.2} := by
  have hT : ContDiff ℝ ∞ fun z : Space × Space => joinedHyperboloidTime z.2 :=
    contDiff_frameTime.comp contDiff_snd
  have h₁ : ContDiff ℝ ∞ fun z : Space × Space => z.1 i := (contDiff_component i).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun z : Space × Space => z.2 i := (contDiff_component i).comp contDiff_snd
  have h₃ : ContDiff ℝ ∞ fun z : Space × Space =>
      z.2 i + (joinedHyperboloidTime z.2 - 1) * z.1 i := h₂.add ((hT.sub contDiff_const).mul h₁)
  exact ContDiffOn.div h₃.contDiffOn contDiff_denominator.contDiffOn fun z hz => ne_of_gt hz

private theorem contDiffOn_coefficient (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Space × Space => ballFrameCoefficient i z.1 z.2)
      {z | 0 < ballFrameDenominator z.1 z.2} := by
  have hu : ContDiff ℝ ∞ fun z : Space × Space => 1 - ‖z.1‖ ^ 2 :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have h₁ : ContDiff ℝ ∞ fun z : Space × Space => z.1 i := (contDiff_component i).comp contDiff_fst
  have hq := contDiffOn_q i
  have hp := h₁.contDiffOn.add (hu.contDiffOn.mul hq)
  have hr := (contDiffOn_const (c := (2 : ℝ))).mul hq
  unfold ballFrameCoefficient
  exact (contDiffOn_const.add (hp.smul contDiffOn_snd)).sub (hr.smul contDiffOn_fst)

private theorem isOpen_denominator : IsOpen {z : Space × Space | 0 < ballFrameDenominator z.1 z.2} :=
  isOpen_lt continuous_const contDiff_denominator.continuous

theorem contDiff_ballFrameCoefficient (i : Fin 3) (c : Space) :
    ContDiff ℝ ∞ (ballFrameCoefficient i (ballFrameParameter c)) := by
  generalize hu : ballFrameParameter c = u
  have hu₁ : ‖u‖ ≤ 1 := hu ▸ norm_ballFrameParameter_le c
  have h₁ : ContDiff ℝ ∞ fun w : Space => (u, w) := contDiff_const.prodMk contDiff_id
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  have h₂ : ContDiffAt ℝ ∞ (fun z : Space × Space => ballFrameCoefficient i z.1 z.2) (u, w) :=
    (contDiffOn_coefficient i).contDiffAt
      (isOpen_denominator.mem_nhds (ballFrameDenominator_pos hu₁ w))
  exact h₂.comp w h₁.contDiffAt

/-- The coefficients of the frame have bounded derivatives in the charts, uniformly in
the center. -/
theorem exists_ballFrameCoefficient_jets (n : ℕ) : ∃ Λ ≥ (1 : ℝ), ∀ (i : Fin 3) (c w : Space),
    ‖w‖ ≤ 1 → BallPointJetLe n (ballFrameCoefficient i (ballFrameParameter c)) w Λ := by
  choose A hA₀ hA using fun (i : Fin 3) (j : ℕ) => exists_norm_iteratedFDeriv_slice_le (P := Space)
    (E := Space) (K := closedBall (0 : Space) 1 ×ˢ closedBall (0 : Space) 1) isOpen_denominator
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (fun z hz => ballFrameDenominator_pos (mem_closedBall_zero_iff.mp hz.1) z.2)
    (contDiffOn_coefficient i) j
  refine ⟨1 + ∑ i, ∑ j ∈ Finset.range (n + 1), A i j, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA₀ i j), fun i c w hw j hj => ?_⟩
  refine (hA i j _ w ⟨mem_closedBall_zero_iff.mpr (norm_ballFrameParameter_le c),
    mem_closedBall_zero_iff.mpr hw⟩).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact (Finset.single_le_sum (fun j _ => hA₀ i j) (Finset.mem_range.mpr (by omega))).trans
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (n + 1), A i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hA₀ i j) (Finset.mem_univ i))

end NLW

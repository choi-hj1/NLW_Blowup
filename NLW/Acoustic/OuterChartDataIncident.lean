module

public import NLW.Acoustic.OuterChartDataScaled

import NLW.Angular.InwardTiltFourier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flat operator on one outgoing primitive

Section 4.3, the waves in the proof of Lemma 4.5: the principal part of the flat operator vanishes
on a function of one transported phase, and the term of the next order is the linear part of the
residual of order one.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- A function of the radius, the slow position and one phase, as a function of
two phases. -/
@[expose] def outerChartSingle (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (p : OutgoingPairPoint) : ℝ :=
  F (p.1, p.2.1, p.2.2.1)

private noncomputable def forget : OutgoingPairPoint →L[ℝ] ℝ × (ℝ × ℝ) × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ _))))

variable {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : OutgoingPairPoint}

theorem contDiffAt_outerChartSingle (hF : ContDiffAt ℝ ∞ F (p.1, p.2.1, p.2.2.1)) :
    ContDiffAt ℝ ∞ (outerChartSingle F) p :=
  ContDiffAt.comp (g := F) (f := fun p ↦ forget p) p hF forget.contDiff.contDiffAt

theorem fderiv_outerChartSingle (hF : ContDiffAt ℝ ∞ F (p.1, p.2.1, p.2.2.1)) (v : OutgoingPairPoint) :
    fderiv ℝ (outerChartSingle F) p v =
      fderiv ℝ F (p.1, p.2.1, p.2.2.1) (v.1, v.2.1, v.2.2.1) := by
  have h : HasFDerivAt F (fderiv ℝ F (forget p)) (forget p) :=
    (ContDiffAt.differentiableAt hF (by simp)).hasFDerivAt
  exact congrArg (fun L : OutgoingPairPoint →L[ℝ] ℝ ↦ L v) (h.comp p forget.hasFDerivAt).fderiv

theorem hessian_outerChartSingle (hF : ContDiffAt ℝ ∞ F (p.1, p.2.1, p.2.2.1))
    (v w : OutgoingPairPoint) : outgoingPairHessian (outerChartSingle F) p v w =
      fderiv ℝ (fderiv ℝ F) (p.1, p.2.1, p.2.2.1) (v.1, v.2.1, v.2.2.1)
        (w.1, w.2.1, w.2.2.1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (forget p) :=
    (ContDiffAt.fderiv_right (m := ∞) hF (by simp)).differentiableAt (by simp)
  have he : (fun q ↦ fderiv ℝ (outerChartSingle F) q w) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ F (forget q) (forget w) := by
    have h := (ContDiffAt.of_le hF (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [forget.continuous.continuousAt.eventually h] with q hq
    have h₁ : HasFDerivAt F (fderiv ℝ F (forget q)) (forget q) :=
      (hq.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun L : OutgoingPairPoint →L[ℝ] ℝ ↦ L w) (h₁.comp q forget.hasFDerivAt).fderiv
  rw [OuterChartPairBounded.hessian_eq (contDiffAt_outerChartSingle hF), he.fderiv_eq]
  have h₂ := (hd.hasFDerivAt.comp p forget.hasFDerivAt).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (forget w) p)
  have h₃ := congrArg (fun L : OutgoingPairPoint →L[ℝ] ℝ ↦ L v) h₂.fderiv
  refine h₃.trans ?_
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  rfl

variable {N Λ : ℕ}

private theorem fast_time (i : AngularIndex N) (r : ℝ) :
    outgoingPairPhaseRate N Λ i r (outgoingFlatTime (10 * N)) = angularTemporal N i := by
  rw [angular_temporal_eq_quad_value_div]
  simp only [outgoingPairPhaseRate, outgoingFlatTime, mul_zero, sub_zero, outgoingPairAngleRate]
  unfold quadValue
  rw [Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem fast_angular (i : AngularIndex N) (r : ℝ) (k : Fin 2) :
    outgoingPairPhaseRate N Λ i r (outgoingFlatAngular (10 * N) Λ k) =
      if k = 0 then (angularWaveVector N Λ i).1 else (angularWaveVector N Λ i).2 := by
  rw [angular_wave_vector_eq_label_div]
  fin_cases k <;>
    simp [outgoingPairPhaseRate, outgoingFlatAngular, outgoingPairAngleRate, mul_comm,
      mul_div_assoc]

/-- The first slow correction of the flat operator on a function of one phase. -/
theorem linearCorrection_outerChartSingle (hF : ContDiffAt ℝ ∞ F (p.1, p.2.1, p.2.2.1))
    (i : AngularIndex N) :
    let H := fderiv ℝ (fderiv ℝ F) (p.1, p.2.1, p.2.2.1)
    outgoingPairLinearCorrection N Λ i i (outerChartSingle F) p =
      2 * (p.1 - 1) * (-2 * outgoingAngularRoot N Λ i p.1 * H (1, 0, 0) (0, 0, 1) -
        deriv (outgoingAngularRoot N Λ i) p.1 * fderiv ℝ F (p.1, p.2.1, p.2.2.1) (0, 0, 1)) +
      2 * angularTemporal N i * H (1, 0, 0) (0, 0, 1) +
      H (0, angularWaveVector N Λ i, 0) (0, 0, 1) := by
  intro H
  have hs (v w) : H v w = H w v := ContDiffAt.isSymmSndFDerivAt hF (by simp) v w
  have hw : H (0, angularWaveVector N Λ i, 0) (0, 0, 1) =
      (angularWaveVector N Λ i).1 * H (0, (1, 0), 0) (0, 0, 1) +
      (angularWaveVector N Λ i).2 * H (0, (0, 1), 0) (0, 0, 1) := by
    have h : ((0, angularWaveVector N Λ i, 0) : ℝ × (ℝ × ℝ) × ℝ) =
        (angularWaveVector N Λ i).1 • ((0, (1, 0), 0) : ℝ × (ℝ × ℝ) × ℝ) +
        (angularWaveVector N Λ i).2 • ((0, (0, 1), 0) : ℝ × (ℝ × ℝ) × ℝ) := by simp
    rw [h, map_add, map_smul, map_smul]
    rfl
  have hz : H (0, 0, 0) = 0 := map_zero H
  have h₁ (v v' w w' : OutgoingJetPoint) :
      outgoingPairFirst N Λ i i (outerChartSingle F) p v v' w w' =
        outgoingPairPhaseRate N Λ i p.1 v * H (w.1, w'.2.1, 0) (0, 0, 1) +
        outgoingPairPhaseRate N Λ i p.1 w * H (v.1, v'.2.1, 0) (0, 0, 1) -
        deriv (outgoingAngularRoot N Λ i) p.1 * v.1 * w.1 *
          fderiv ℝ F (p.1, p.2.1, p.2.2.1) (0, 0, 1) := by
    unfold outgoingPairFirst
    rw [hessian_outerChartSingle hF, hessian_outerChartSingle hF, fderiv_outerChartSingle hF]
    have ha (c : ℝ) : ((0, 0, c) : ℝ × (ℝ × ℝ) × ℝ) = c • (0, 0, 1) := by simp
    change H (0, 0, outgoingPairPhaseRate N Λ i p.1 v) (w.1, w'.2.1, 0) +
      H (v.1, v'.2.1, 0) (0, 0, outgoingPairPhaseRate N Λ i p.1 w) +
      fderiv ℝ F _ (0, 0, -deriv (outgoingAngularRoot N Λ i) p.1 * v.1 * w.1) = _
    rw [hs, ha (outgoingPairPhaseRate N Λ i p.1 v), ha (outgoingPairPhaseRate N Λ i p.1 w),
      ha (-deriv (outgoingAngularRoot N Λ i) p.1 * v.1 * w.1), map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hr : outgoingPairPhaseRate N Λ i p.1 outgoingFlatRadial = -outgoingAngularRoot N Λ i p.1 := by
    simp [outgoingPairPhaseRate, outgoingFlatRadial, outgoingPairAngleRate]
  unfold outgoingPairLinearCorrection
  simp only [Fin.sum_univ_two, h₁, hr, fast_time, fast_angular]
  rw [hw]
  simp [outgoingFlatRadial, outgoingFlatTime, outgoingFlatAngular, outgoingFlatSlow, hz]
  ring

/-- The principal part of the flat operator vanishes on a function of one phase. -/
theorem principal_outerChartSingle (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (i : AngularIndex N)
    (p : OutgoingPairPoint) : outgoingPairPrincipalCoefficient N Λ i i (outerChartSingle F) p = 0 := by
  unfold outgoingPairPrincipalCoefficient outerChartSingle
  simp only [deriv_const, mul_zero]

section Lines

variable {G : ℝ × (ℝ × ℝ) × ℝ → ℝ} {r a : ℝ} {y : ℝ × ℝ}

private theorem angle_line (t z : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ((t, y, z) : ℝ × (ℝ × ℝ) × ℝ)) (0, 0, 1) z :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))

private theorem radius_line (t z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((t, y, z) : ℝ × (ℝ × ℝ) × ℝ)) (1, 0, 0) t :=
  (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)

private theorem second_differentiable (hG : ContDiffAt ℝ ∞ G (r, y, a)) :
    HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (r, y, a)) (r, y, a) :=
  ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt

private theorem mixed_radius_angle (hG : ∀ z, ContDiffAt ℝ ∞ G (r, y, z)) :
    deriv (fun z ↦ 2 * deriv (fun t ↦ G (t, y, z)) r) a =
      2 * fderiv ℝ (fderiv ℝ G) (r, y, a) (1, 0, 0) (0, 0, 1) := by
  have h₁ (z : ℝ) : deriv (fun t ↦ G (t, y, z)) r = fderiv ℝ G (r, y, z) (1, 0, 0) :=
    (((hG z).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (radius_line r z)).deriv
  have hc : HasDerivAt (fun z ↦ fderiv ℝ G (r, y, z))
      (fderiv ℝ (fderiv ℝ G) (r, y, a) (0, 0, 1)) a :=
    (second_differentiable (hG a)).comp_hasDerivAt a (angle_line r a)
  have h := (hc.clm_apply (hasDerivAt_const a ((1, 0, 0) : ℝ × (ℝ × ℝ) × ℝ))).const_mul (2 : ℝ)
  rw [map_zero, add_zero] at h
  simp only [h₁]
  rw [h.deriv, ContDiffAt.isSymmSndFDerivAt (hG a) (by simp) (0, 0, 1) (1, 0, 0)]

private theorem wave_radius {W : ℝ → ℝ} {μ : ℝ → ℝ} (hG : ContDiffAt ℝ ∞ G (r, y, a))
    (hμ : DifferentiableAt ℝ μ r)
    (hW : W =ᶠ[𝓝 r] fun t ↦ -2 * μ t * fderiv ℝ G (t, y, a) (0, 0, 1)) :
    deriv W r = -2 * deriv μ r * fderiv ℝ G (r, y, a) (0, 0, 1) +
      -2 * μ r * fderiv ℝ (fderiv ℝ G) (r, y, a) (1, 0, 0) (0, 0, 1) := by
  have hc : HasDerivAt (fun t ↦ fderiv ℝ G (t, y, a))
      (fderiv ℝ (fderiv ℝ G) (r, y, a) (1, 0, 0)) r :=
    (second_differentiable hG).comp_hasDerivAt r (radius_line r a)
  have h := (hμ.hasDerivAt.const_mul (-2)).mul
    (hc.clm_apply (hasDerivAt_const r ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ)))
  rw [map_zero, add_zero] at h
  exact hW.deriv_eq.trans h.deriv

private theorem slow_angle (hG : ContDiffAt ℝ ∞ G (r, y, a)) (v w : ℝ × (ℝ × ℝ) × ℝ) :
    fderiv ℝ (fun p ↦ fderiv ℝ G p w) (r, y, a) v =
      fderiv ℝ (fderiv ℝ G) (r, y, a) v w := by
  have h := (second_differentiable hG).clm_apply (hasFDerivAt_const (𝕜 := ℝ) w (r, y, a))
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

end Lines

/-- The first slow correction on a primitive is the linear part of the residual
of order one. -/
theorem linearCorrection_outerChartPrimitive {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (i : AngularIndex N)
    {r a b : ℝ} {y : ℝ × ℝ} (hr : r < 1) :
    outgoingPairLinearCorrection N Λ i i (outerChartSingle (outgoingAngularPrimitive N Λ lam i))
        (r, y, a, b) =
      outgoingIncidentOrderOneLinear r (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam) y a := by
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ i
  have hs {t z : ℝ} (ht : t ≤ 1) : ContDiffAt ℝ ∞ (outgoingAngularPrimitive N Λ lam i) (t, y, z) :=
    contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i ht
  have hμ : DifferentiableAt ℝ (outgoingAngularRoot N Λ i) r :=
    ((contDiffOn_outerChartRoot hn).contDiffAt ((isOpen_outerChartBranch _ _).mem_nhds
      (mem_outerChartBranch hk.le hr.le))).differentiableAt (by simp)
  have he : (fun t ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (t, y, a)) =ᶠ[𝓝 r] fun t ↦ -2 * outgoingAngularRoot N Λ i t *
        fderiv ℝ (outgoingAngularPrimitive N Λ lam i) (t, y, a) (0, 0, 1) := by
    filter_upwards [Iio_mem_nhds hr] with t ht
    rw [← mul_deriv_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt ht)]
    exact congrArg (_ * ·) (((hs (le_of_lt ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt a (angle_line t a)).deriv
  rw [linearCorrection_outerChartSingle (p := (r, y, a, b)) (hs hr.le),
    outgoing_incident_order_one_linear_eq_primitive hN hΛ hlam hrange i hr.le]
  dsimp only
  rw [mixed_radius_angle fun z ↦ hs hr.le, wave_radius (hs hr.le) hμ he, slow_angle (hs hr.le)]
  ring

end NLW

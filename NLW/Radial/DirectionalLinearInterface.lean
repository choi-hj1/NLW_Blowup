module

public import NLW.Radial.DirectionalLinearBallCore
public import NLW.Radial.DirectionalLinearFrame
public import NLW.Radial.DirectionalLinearOuterCore
public import NLW.Radial.SmallProductTransferWeight

import all NLW.Radial.DirectionalLinearBallFamily
import all NLW.Radial.JoinedLinearDefsBallField
import all NLW.Radial.JoinedLinearDefsCloseBall
import NLW.Radial.JoinedLinearDefsPoint
import NLW.Radial.SmallProductBoundBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional norms near the interface at fixed parameters

Proposition 5.3(ii) and (5.2). The norms in the two representations are equivalent at fixed
parameters. Let `F` be the outer representation of a field `f` on the ball. Over an interval `[x_c,
b]` with `κ < 1.7 K`, on the ball side of the interface, the directional norm of order `k` of `F` is
bounded by the directional norm of order `k` of `f` over `{κ ≥ K}`. Conversely the directional norm
over `{κ ≥ K}` of the representation on the ball of a source `G`, which vanishes for `x > b`, is
bounded by the directional norm of `G` over `[x_c, b]`, if `κ < 1.5 K` there. The constants depend
on the parameters, which satisfy `SmallTransferRange`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem eNorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two,
    sq_abs]

namespace JoinedParams

variable (q : JoinedParams)

section Congr

/-- The outer fields at a point of the unit sphere depend only on the values on the sphere nearby. -/
theorem outerField_congr {U : Set ℝ} (hU : IsOpen U) {u u' : Smooth}
    (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z)
    (j : Option (Option (Fin 3))) : ∀ z ∈ joinedLinearOrderLocus U,
      (q.outerField j u : Outer → ℝ) z = (q.outerField j u' : Outer → ℝ) z := by
  intro z hz
  have h₁ := q.linePointJet_congr hU hz 1 (u := u - u') (u' := 0) fun w hw => sub_eq_zero.2 (h w hw)
  have h₀ : q.linePointJet z 1 (0 : Smooth) = 0 := by
    have h₂ := smallJet_smul (joinedLinearPoint z) q.outerField 1 (0 : ℝ) (0 : Smooth)
    rwa [zero_smul, abs_zero, zero_mul] at h₂
  have h₂ := smallJet_field_le (joinedLinearPoint z) q.outerField 0 j (u - u')
  have h₃ : |(q.outerField j (u - u') : Outer → ℝ) z| ≤ 0 := h₂.trans (h₁.trans h₀).le
  have h₄ := abs_nonpos_iff.1 h₃
  rw [map_sub] at h₄
  exact sub_eq_zero.1 h₄

/-- The directional norms over an interval depend only on the values on the unit sphere over a
neighborhood of the interval. -/
theorem lineWindowJet_congr {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : Icc a b ⊆ U) (k : ℕ)
    {u u' : Smooth} (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    smallJet (q.lineWindowNorm a b) q.outerField k u = smallJet (q.lineWindowNorm a b) q.outerField k u' := by
  have key {u u' : Smooth} (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
      q.lineWindowNorm a b u ≤ q.lineWindowNorm a b u' := by
    refine (joinedWeightedSeminorm_le (q.lineWindowMeasure_memLp a b) (c := 1) u u'
      ((q.lineWindowMeasure_ae_mem a b).mono fun z hz => ?_)).trans_eq (one_mul _)
    rw [one_mul, h z ⟨hab hz.1, mem_sphere_zero_iff_norm.1 hz.2.2⟩]
  induction k generalizing u u' with
  | zero => exact le_antisymm (key h) (key fun z hz => (h z hz).symm)
  | succ k ih =>
    exact congrArg₂ (· + ·) (le_antisymm (key h) (key fun z hz => (h z hz).symm))
      (sum_congr rfl fun j _ => ih (q.outerField_congr hU h j))

end Congr

section Pull

theorem contDiff_lineOuterPoint : ContDiff ℝ ∞ q.outerPoint :=
  (contDiff_snd.fst.add ((q.contDiff_phase.comp contDiff_fst).smul contDiff_const)).prodMk
    ((q.contDiff_radius.comp contDiff_fst).smul contDiff_snd.snd)

/-- The function on the ball read at the corresponding points of the outer variables. -/
noncomputable def linePull (f : Ball) : Smooth := ⟨fun z => (f : Cell → ℝ) (q.outerPoint z),
  mem_joinedSmoothAlgebra ((joinedSmoothAlgebra_contDiff f).comp q.contDiff_lineOuterPoint)⟩

private theorem transition_eq_pull (f : Ball) : q.transition f =
    joinedSmoothRadialFunction q.amplitude q.contDiff_amplitude * q.linePull f := rfl

private noncomputable def outerVector : Option (Option (Fin 3)) → Outer → Outer
  | none => fun _ => (1, 0, 0)
  | some none => fun _ => (0, q.Ω, 0)
  | some (some i) => fun w => (0, 0, q.S⁻¹ • joinedRotation i w.2.2)

private theorem contDiff_outerVector (j) : ContDiff ℝ ∞ (q.outerVector j) := by
  rcases j with - | - | i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.prodMk (contDiff_const.prodMk (((joinedRotation i).contDiff.comp
      contDiff_snd.snd).const_smul _))

private theorem outerField_eq_vector (j) (u : Smooth) (w : Outer) :
    (q.outerField j u : Outer → ℝ) w = fderiv ℝ (u : Outer → ℝ) w (q.outerVector j w) := by
  rcases j with - | - | i
  · exact q.outerField_radial_apply u w
  · exact q.outerField_time_eq_fderiv u w
  · exact q.outerField_rotation_apply i u w

/-- The torus component of the derivative of the corresponding point is a multiple of `ε⁻¹ Ω`. -/
private theorem exists_outerPoint_fst (j) : ∃ a : Outer → ℝ, ContDiff ℝ ∞ a ∧ ∀ z,
    (fderiv ℝ q.outerPoint z (q.outerVector j z)).1 = a z • q.ε⁻¹ • q.Ω := by
  have hε := q.eps_pos.ne'
  have hd (z v : Outer) {W : ℝ × ℝ} (h : HasDerivAt (fun t : ℝ => (q.outerPoint (z + t • v)).1) W 0) :
      (fderiv ℝ q.outerPoint z v).1 = W := by
    have h₃ := lineFamily_fderiv_of_curve (Φ := fun y => (q.outerPoint y).1)
      q.contDiff_lineOuterPoint.fst h
    have h₄ := congrArg (fun L => L v) ((q.contDiff_lineOuterPoint.differentiable
      (by simp) z).hasFDerivAt.fst).fderiv
    exact h₄.symm.trans h₃
  rcases j with - | - | i
  · refine ⟨fun z => q.ε * deriv q.phase z.1, contDiff_const.mul
      (((contDiff_infty_iff_deriv.1 q.contDiff_phase).2).comp contDiff_fst), fun z => ?_⟩
    have h : HasDerivAt (fun t : ℝ => (q.outerPoint (z + t • (1, 0, 0))).1) (deriv q.phase z.1 • q.Ω) 0 := by
      have h₁ : HasDerivAt (fun t : ℝ => q.phase (z.1 + t)) (deriv q.phase z.1) 0 := by
        have h₂ := ((q.contDiff_phase.differentiable (by simp)) (z.1 + 0)).hasDerivAt
        have h₃ := h₂.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add z.1)
        rw [one_smul, add_zero] at h₃
        exact h₃
      refine ((h₁.smul_const q.Ω).const_add z.2.1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      change z.2.1 + t • (0 : ℝ × ℝ) + q.phase (z.1 + t * 1) • q.Ω = z.2.1 + q.phase (z.1 + t) • q.Ω
      rw [smul_zero, add_zero, mul_one]
    rw [outerVector, hd z _ h, smul_smul]
    congr 1
    field_simp
  · refine ⟨fun _ => q.ε, contDiff_const, fun z => ?_⟩
    have h : HasDerivAt (fun t : ℝ => (q.outerPoint (z + t • (0, q.Ω, 0))).1) q.Ω 0 := by
      have h₁ : HasDerivAt (fun t : ℝ => t • q.Ω) q.Ω 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const q.Ω
      refine ((h₁.const_add z.2.1).add_const (q.phase z.1 • q.Ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      change z.2.1 + t • q.Ω + q.phase (z.1 + t * 0) • q.Ω = z.2.1 + t • q.Ω + q.phase z.1 • q.Ω
      rw [mul_zero, add_zero]
    rw [outerVector, hd z _ h, smul_inv_smul₀ hε]
  · refine ⟨fun _ => 0, contDiff_const, fun z => ?_⟩
    have h : HasDerivAt (fun t : ℝ => (q.outerPoint (z + t • (0, 0, q.S⁻¹ • joinedRotation i z.2.2))).1)
        (0 : ℝ × ℝ) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (z.2.1 + q.phase z.1 • q.Ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      change z.2.1 + t • (0 : ℝ × ℝ) + q.phase (z.1 + t * 0) • q.Ω = z.2.1 + q.phase z.1 • q.Ω
      rw [smul_zero, add_zero, mul_zero, add_zero]
    rw [outerVector, hd z _ h, zero_smul]

/-- The outer fields of a function read at the corresponding points are combinations of its
derivatives along `∂_τ` and the frame, read at these points. -/
theorem exists_outerField_pull (j : Option (Option (Fin 3))) : ∃ n : Option (Fin 3) → Smooth,
    ∀ f : Ball, q.outerField j (q.linePull f) = ∑ k, n k * q.linePull (q.ballField k f) := by
  obtain ⟨a, ha, h⟩ := q.exists_outerPoint_fst j
  have hΦ := q.contDiff_lineOuterPoint
  let v : Outer → Space := fun z => (fderiv ℝ q.outerPoint z (q.outerVector j z)).2
  have hv : ContDiff ℝ ∞ v :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply (q.contDiff_outerVector j)).snd
  let n : Option (Fin 3) → Smooth
    | none => ⟨a, mem_joinedSmoothAlgebra ha⟩
    | some i => ⟨fun z => letterCoefficient (q.outerPoint z, (0, v z)) (Sum.inr i),
        mem_joinedSmoothAlgebra ((contDiff_letterCoefficient (Sum.inr i)).comp
          (hΦ.prodMk (contDiff_const.prodMk hv)))⟩
  refine ⟨n, fun f => Subtype.ext <| funext fun z => ?_⟩
  have hf := joinedSmoothAlgebra_contDiff f
  have h₁ : fderiv ℝ (q.linePull f : Outer → ℝ) z (q.outerVector j z) =
      fderiv ℝ (f : Cell → ℝ) (q.outerPoint z) (fderiv ℝ q.outerPoint z (q.outerVector j z)) :=
    congrArg (fun L => L (q.outerVector j z)) (((hf.differentiable (by simp)) _).hasFDerivAt.comp z
      ((hΦ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have h₂ : fderiv ℝ q.outerPoint z (q.outerVector j z) = (a z • q.ε⁻¹ • q.Ω, v z) := Prod.ext (h z) rfl
  rw [outerField_eq_vector, h₁, h₂, q.fderiv_eq_ballFields, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, Fintype.sum_option]
  rfl

end Pull

section Field

variable {m : ℕ} {q}

private theorem orderBall_sq (f : Ball) : ENNReal.ofReal (q.orderBall none f) ^ (2 : ℝ) =
    smallBallSq (q.ballWeight none) q.xiCut fun Θ Y => ‖(f : Cell → ℝ) (Θ, Y)‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (apply_nonneg _ _) zero_le_two, Real.rpow_two, q.ofReal_orderBall_sq]
  simp only [eNorm_rpow_two]

private theorem periodic_sq {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) (r s : ℝ) (y : Space) :
    ‖(f : Cell → ℝ) ((r + 1, s), y)‖ₑ ^ (2 : ℝ) = ‖(f : Cell → ℝ) ((r, s), y)‖ₑ ^ (2 : ℝ) ∧
      ‖(f : Cell → ℝ) ((r, s + 1), y)‖ₑ ^ (2 : ℝ) = ‖(f : Cell → ℝ) ((r, s), y)‖ₑ ^ (2 : ℝ) := by
  have h₁ := hf 0 ((r, s), y)
  have h₂ := hf 1 ((r, s), y)
  have e₁ : ((r, s), y) + joinedLinearTorusUnit 0 = (((r + 1, s), y) : Cell) := by
    simp [joinedLinearTorusUnit]
  have e₂ : ((r, s), y) + joinedLinearTorusUnit 1 = (((r, s + 1), y) : Cell) := by
    simp [joinedLinearTorusUnit]
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨by rw [h₁], by rw [h₂]⟩

/-- Proposition 5.3(ii), at fixed parameters: over an interval `[x_c, b]` in `0.8 K < κ < 1.7 K` the
directional norm of order `k` of the outer representation of a periodic field on the ball is bounded
by the directional norm of order `k` of the field over `{κ ≥ K}`. The parameters satisfy
`SmallTransferRange`. -/
theorem exists_transition_window_le (ht : SmallTransferRange m q) {b : ℝ} (hb : q.right ≤ b)
    (hsub : Icc q.right b ⊆ q.clampInterval) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ joinedLinearBallPeriodic,
      smallJet (q.lineWindowNorm q.right b) q.outerField k (q.transition f) ≤ C * q.lineBallNorm k f := by
  obtain ⟨c, hc⟩ := exists_lintegral_window_le
  have hD : 0 ≤ 2 * q.ε⁻¹ ^ c := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _)
  have hzero (f : Ball) (hf : f ∈ joinedLinearBallPeriodic) :
      q.lineWindowNorm q.right b (q.linePull f) ≤ √(2 * q.ε⁻¹ ^ c) * q.orderBall none f := by
    have hm : Measurable fun y : Cell => ‖(f : Cell → ℝ) y‖ₑ ^ (2 : ℝ) :=
      (joinedSmoothAlgebra_contDiff f).continuous.measurable.eNorm.pow_const _
    have h := hc ht hb hsub none hm (fun r s y => (periodic_sq hf r s y).1)
      fun r s y => (periodic_sq hf r s y).2
    refine lineKernel_le_of_sq (q.lineWindowMeasure_memLp q.right b)
      (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)) ?_
    rw [q.lintegral_lineWindowMeasure]
    have h₁ : ∀ y : Cell, ENNReal.ofReal (q.outerWeight none y) = 1 := fun _ => ENNReal.ofReal_one
    simp only [h₁, one_mul] at h
    refine h.trans (le_of_eq ?_)
    rw [← orderBall_sq, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two, Real.sq_sqrt hD]
  choose n hn using q.exists_outerField_pull
  have hmul := q.lineWindow_multiplier q.right b
  have hpull : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ joinedLinearBallPeriodic,
      smallJet (q.lineWindowNorm q.right b) q.outerField k (q.linePull f) ≤ C * q.lineBallNorm k f := by
    induction k with
    | zero => exact ⟨_, Real.sqrt_nonneg _, hzero⟩
    | succ k ih =>
      obtain ⟨C, hC, h⟩ := ih
      choose M hM hMn using fun j i => hmul.order (D := q.outerField) (n j i) k
      refine ⟨√(2 * q.ε⁻¹ ^ c) + ∑ j, ∑ i, M j i * C, add_nonneg (Real.sqrt_nonneg _)
        (sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hM j i) hC), fun f hf => ?_⟩
      rw [add_mul, sum_mul]
      refine add_le_add ((hzero f hf).trans (mul_le_mul_of_nonneg_left
        (le_smallJet (q.orderBall none) q.ballField (k + 1) f) (Real.sqrt_nonneg _)))
          (sum_le_sum fun j _ => ?_)
      rw [hn, sum_mul]
      refine (smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun i _ => ?_)
      rw [mul_assoc]
      refine (hMn j i (q.linePull (q.ballField i f))).trans (mul_le_mul_of_nonneg_left ?_ (hM j i))
      exact (h _ (q.ballField_mem_periodic i hf)).trans (mul_le_mul_of_nonneg_left
        (smallJet_field_le (q.orderBall none) q.ballField k i f) hC)
  obtain ⟨C, hC, h⟩ := hpull
  obtain ⟨M, hM, hMa⟩ := hmul.order (D := q.outerField)
    (joinedSmoothRadialFunction q.amplitude q.contDiff_amplitude) k
  refine ⟨M * C, mul_nonneg hM hC, fun f hf => ?_⟩
  rw [transition_eq_pull, mul_assoc]
  exact (hMa (q.linePull f)).trans (mul_le_mul_of_nonneg_left (h f hf) hM)

end Field

section Source

variable {k : ℕ} {q}

private theorem ballField_zero_of_open {U : Set Cell} (hU : IsOpen U) {f : Ball}
    (hf : ∀ y ∈ U, (f : Cell → ℝ) y = 0) (j : Option (Fin 3)) :
    ∀ y ∈ U, (q.ballField j f : Cell → ℝ) y = 0 := by
  intro y hy
  obtain ⟨R, -, hR⟩ := q.lineBallFamily_field j
  have h₁ : (f : Cell → ℝ) =ᶠ[𝓝 y] fun _ => 0 := (hU.mem_nhds hy : U ∈ 𝓝 y) |> fun h =>
    Filter.mem_of_superset h fun w hw => hf w hw
  rw [hR, h₁.fderiv_eq, fderiv_fun_const]
  rfl

/-- The representation on the ball of a source which vanishes for `x > b` vanishes for `|Y| < r(b)`. -/
private theorem lineSourceToBall_eq_zero {b : ℝ} (hb : b ∈ q.clampInterval) {G : Smooth}
    (hG : ∀ z : Outer, b < z.1 → (G : Outer → ℝ) z = 0) (y : Cell) (hy : ‖y.2‖ < q.radius b) :
    (q.sourceToBall G : Cell → ℝ) y = 0 := by
  have hp : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have h₁ : Real.arsinh ‖y.2‖ < q.xi b := by
    have h := Real.arsinh_lt_arsinh.2 hy
    rwa [JoinedParams.radius, Real.arsinh_sinh] at h
  have h₂ : q.kappa b < q.ballKappa y.2 := by
    have h : radialKappa q.α q.L (q.xi b) = q.kappa b :=
      radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos b)
    rw [← h]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 (by linarith only [h₁])) hp
  have h₃ : b < q.ballOuter y.2 := by
    have h : q.kappa b = 1 + q.ε * b := kappa_eq_of_mem hb
    have h' := q.one_add_eps_ballOuter y.2
    rw [h, ← h'] at h₂
    exact lt_of_mul_lt_mul_left (by linarith only [h₂]) q.eps_pos.le
  change _ * (G : Outer → ℝ) (q.ballPoint y) = 0
  rw [hG _ h₃, mul_zero]

/-- Proposition 5.3(ii), at fixed parameters: the directional norm of order `k` over `{κ ≥ K}` of
the representation on the ball of a periodic source `G` which vanishes for `x > b`, where `[x_c, b]`
lies in `κ < 1.5 K`, is bounded by the directional norm of order `k` of `G` over `[x_c, b]`. The
parameters satisfy `SmallTransferRange k` and `|Ω₁| + |Ω₂| ≤ 1`. -/
theorem exists_sourceToBall_window_le (ht : SmallTransferRange k q) (hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1) {b : ℝ}
    (hb : q.right ≤ b) (hsub : Icc q.right b ⊆ q.overlap) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ smallPeriodic,
      (∀ z : Outer, b < z.1 → (G : Outer → ℝ) z = 0) → q.lineBallNorm k (q.sourceToBall G) ≤
        C * smallJet (q.lineWindowNorm q.right b) q.outerField k G := by
  obtain ⟨c, hc⟩ := exists_line_word_le_source k
  have hclamp : Icc q.right b ⊆ q.clampInterval := hsub.trans q.overlap_subset_clampInterval
  -- the factor of the sources is bounded below
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := q.right) (b := b)).exists_bound_of_continuousOn
    (f := fun x => (q.sourceFactor x)⁻¹) ((q.contDiff_sourceFactor.continuous.inv₀ fun x =>
      (q.sourceFactor_pos x).ne').continuousOn)
  set D : ℝ := max M 0 * q.ε⁻¹ ^ c with hD
  have hD₀ : 0 ≤ D := mul_nonneg (le_max_right _ _) (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _)
  refine ⟨Fintype.card (LineBallWord k) * (2 * D), by positivity, fun G hG hG₀ => ?_⟩
  set X := smallJet (q.lineWindowNorm q.right b) q.outerField k G with hX
  have hX₀ : 0 ≤ X := smallJet_nonneg _ _ _ _
  rw [mul_assoc]
  refine smallJet_le_of_words_le (q.orderBall none) q.ballField k _ fun w hw => ?_
  set f := derivationWord q.ballField w (q.sourceToBall G) with hf
  have hper : f ∈ joinedLinearBallPeriodic := lineBallWord_mem_periodic q w (q.sourceToBall_periodic hG)
  have hopen : IsOpen {y : Cell | ‖y.2‖ < q.radius b} :=
    isOpen_lt continuous_snd.norm continuous_const
  have hvan : ∀ (w : List (Option (Fin 3))), ∀ y ∈ {y : Cell | ‖y.2‖ < q.radius b},
      (derivationWord q.ballField w (q.sourceToBall G) : Cell → ℝ) y = 0 := by
    intro w
    induction w with
    | nil => exact fun y hy => lineSourceToBall_eq_zero (hclamp ⟨hb, le_rfl⟩) hG₀ y hy
    | cons j w ih => exact ballField_zero_of_open hopen ih j
  have hm : Measurable fun y : Cell => ‖(f : Cell → ℝ) y‖ₑ ^ (2 : ℝ) :=
    (joinedSmoothAlgebra_contDiff f).continuous.measurable.eNorm.pow_const _
  have h := smallBallSq_le_window ht hb hclamp none hm (fun r s y => (periodic_sq hper r s y).1)
    (fun r s y => (periodic_sq hper r s y).2) fun Θ Y hY => by
      rw [hvan w (Θ, Y) hY, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
  rw [← orderBall_sq] at h
  have hpoint (z : Outer) (hz : z ∈ Icc q.right b ×ˢ smallCellSet) :
      |(f : Cell → ℝ) (q.outerPoint z)| ≤ D * q.linePointJet z k G := by
    have hy : ‖z.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2.2
    have h₁ := (hc q isOpen_Ioo q.overlap_subset_clampInterval z ⟨hsub hz.1, hy⟩ (ht.good _ (hclamp hz.1))
      hΩ (q.sourceToBall G) G (fun y hy => (q.sourceTransition_sourceToBall G hy.1 hy.2).symm) w hw).1
    have hs := q.sourceFactor_pos z.1
    rw [q.sourceTransition_apply, abs_mul, abs_of_pos hs] at h₁
    have h₂ : (q.sourceFactor z.1)⁻¹ ≤ max M 0 :=
      ((le_abs_self _).trans (hM z.1 hz.1)).trans (le_max_left _ _)
    have h₃ : 0 ≤ q.ε⁻¹ ^ c * q.linePointJet z k G :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _) (smallJet_nonneg _ _ _ _)
    calc
      _ = (q.sourceFactor z.1)⁻¹ * (q.sourceFactor z.1 * |(f : Cell → ℝ) (q.outerPoint z)|) := by
        rw [inv_mul_cancel_left₀ hs.ne']
      _ ≤ max M 0 * (q.ε⁻¹ ^ c * q.linePointJet z k G) :=
        mul_le_mul h₂ h₁ (mul_nonneg hs.le (abs_nonneg _)) (le_max_right _ _)
      _ = _ := by rw [hD, mul_assoc]
  have h₁ : ∫⁻ z in Icc q.right b ×ˢ Set.univ, ENNReal.ofReal (q.outerWeight none z.2) *
      ‖(f : Cell → ℝ) (q.outerPoint z)‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
        ENNReal.ofReal ((D * X) ^ 2) := by
    have h₂ : ∀ y : Cell, ENNReal.ofReal (q.outerWeight none y) = 1 := fun _ => ENNReal.ofReal_one
    simp only [h₂, one_mul]
    rw [← q.lintegral_lineWindowMeasure q.right b fun z => ‖(f : Cell → ℝ) (q.outerPoint z)‖ₑ ^ (2 : ℝ)]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (q.linePointJet z k G ^ 2)
          ∂q.lineWindowMeasure q.right b := by
        refine lintegral_mono_ae ((q.lineWindowMeasure_ae_mem _ _).mono fun z hz => ?_)
        rw [eNorm_rpow_two, ← ENNReal.ofReal_mul (sq_nonneg D), ← mul_pow, ← sq_abs]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hpoint z hz) 2)
      _ = ENNReal.ofReal (D ^ 2) * ∫⁻ z, ENNReal.ofReal (q.linePointJet z k G ^ 2)
          ∂q.lineWindowMeasure q.right b := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (X ^ 2) :=
        mul_le_mul_right (lintegral_smallJet_sq_le (q.lineWindowMeasure_memLp _ _) q.outerField k G) _
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg D), ← mul_pow]
  have h₂ := h.trans (mul_le_mul_right h₁ 4)
  have h₃ : (4 : ℝ≥0∞) * ENNReal.ofReal ((D * X) ^ 2) = ENNReal.ofReal ((2 * D * X) ^ 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h₃, ENNReal.ofReal_rpow_of_nonneg (apply_nonneg _ _) zero_le_two, Real.rpow_two,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h₂
  exact (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).1 h₂

end Source

end JoinedParams

end NLW

module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.FinitePhysicalFrames
public import NLW.Angular.ChordAngle
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Angular.CapArea
import NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise values from integrals over small balls

Section 6.3, local embedding, in the form used for differences with polynomially bounded
derivatives. A function on the product of the torus and the sphere whose first derivatives in the
angles and in the rotations divided by `Q` are at most `B` is comparable to its value at a point on
a ball of radius comparable to that value divided by `B`. Hence its value is bounded by a power of
the integral of its square near the point.

The results summarized here hold under the hypotheses of `outerExact_pow_six_le`.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

local instance instCompactSpaceUnitSphereOuterExactBall : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem abs_inner_rotation_le {y v : Space} (hy : ‖y‖ = 1) (hv : ‖v‖ = 1) (i : Fin 3) :
    |⟪acousticOuterRotationVector y i, v⟫_ℝ| ≤ 1 := by
  have h : ‖acousticOuterRotationVector y i‖ ≤ 1 := by
    have hs : ‖acousticOuterRotationVector y i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      have h₀ := sq_nonneg (y 0)
      have h₁ := sq_nonneg (y 1)
      have h₂ := sq_nonneg (y 2)
      fin_cases i <;> simp [acousticOuterRotationVector, EuclideanSpace.basisFun_apply] <;>
        linarith only [h₀, h₁, h₂]
    rw [hy] at hs
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hs
  calc _ ≤ ‖acousticOuterRotationVector y i‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul h hv.le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The derivative in a tangent direction through the rotations. -/
private theorem abs_fderiv_tangent_le {Q B t : ℝ} {F : Phys → ℝ} (hQ : 0 < Q) (θ : Angles)
    {z v : Space} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hzv : ⟪z, v⟫_ℝ = 0)
    (hb : ∀ i : Fin 3, |dampingAmbientWord Q F [some (.inr i)] (t, (θ, z))| ≤ B) :
    |fderiv ℝ F (t, (θ, z)) (0, (0, v))| ≤ 3 * (Q * B) := by
  let T : Space →ₗ[ℝ] ℝ := (fderiv ℝ F (t, (θ, z))).toLinearMap.comp
    ((LinearMap.inr ℝ ℝ (Angles × Space)).comp (LinearMap.inr ℝ Angles Space))
  have hw (i : Fin 3) : T (acousticOuterRotationVector z i) =
      Q * dampingAmbientWord Q F [some (.inr i)] (t, (θ, z)) := by
    have h : dampingAmbientWord Q F [some (.inr i)] (t, (θ, z)) =
        T (Q⁻¹ • acousticOuterRotationVector z i) := rfl
    rw [h, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hQ.ne']
  have hres := acoustic_outer_rotation_resolution z v
  rw [hz, one_pow, one_smul, hzv, zero_smul, sub_zero] at hres
  have hterm (i : Fin 3) : |⟪acousticOuterRotationVector z i, v⟫_ℝ * T (acousticOuterRotationVector z i)| ≤
      Q * B := by
    rw [abs_mul, hw, abs_mul, abs_of_pos hQ]
    exact (mul_le_mul (abs_inner_rotation_le hz hv i) (mul_le_mul_of_nonneg_left (hb i) hQ.le)
      (by positivity) zero_le_one).trans_eq (one_mul _)
  have hTv : T v = ∑ i, ⟪acousticOuterRotationVector z i, v⟫_ℝ * T (acousticOuterRotationVector z i) := by
    conv_lhs => rw [← hres]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  change |T v| ≤ _
  rw [hTv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- A function on the sphere is Lipschitz with a constant given by its rotations, along the great
circle between two points of distance at most one. -/
private theorem abs_sub_sphere_le {Q B t : ℝ} {F : Phys → ℝ} (hQ : 0 < Q) (hF : ContDiff ℝ 1 F)
    (θ : Angles) (y₀ y : UnitSphere) (hr : sphericalArc y y₀ ≤ 1)
    (hb : ∀ z : UnitSphere, ‖(z : Space) - y₀‖ ≤ sphericalArc y y₀ → ∀ i : Fin 3,
      |dampingAmbientWord Q F [some (.inr i)] (t, (θ, (z : Space)))| ≤ B) :
    |F (t, (θ, (y : Space))) - F (t, (θ, (y₀ : Space)))| ≤ 3 * (Q * B) * sphericalArc y y₀ := by
  set φ := sphericalArc y y₀ with hφ
  have hφ₀ : 0 ≤ φ := sphericalArc_nonneg y y₀
  have hn₀ : ‖(y₀ : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y₀.property
  have hn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  rcases eq_or_lt_of_le hφ₀ with h0 | hpos
  · have hd := dist_le_sphericalArc y y₀
    have h : dist y y₀ = 0 := le_antisymm (hd.trans_eq h0.symm) dist_nonneg
    rw [dist_eq_zero.mp h, sub_self, abs_zero, ← h0, mul_zero]
  have hcos : Real.cos φ = ⟪(y : Space), (y₀ : Space)⟫_ℝ := by
    have h := abs_real_inner_le_norm (y : Space) (y₀ : Space)
    rw [hn, hn₀, one_mul] at h
    exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hpos (hr.trans_lt (by linarith only [Real.two_le_pi]))
  have hsc := Real.sin_sq_add_cos_sq φ
  let e : Space := (Real.sin φ)⁻¹ • ((y : Space) - Real.cos φ • (y₀ : Space))
  have hy₀y₀ : ⟪(y₀ : Space), (y₀ : Space)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn₀, one_pow]
  have hyy : ⟪(y : Space), (y : Space)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have he₀ : ⟪(y₀ : Space), e⟫_ℝ = 0 := by
    rw [show ⟪(y₀ : Space), e⟫_ℝ = (Real.sin φ)⁻¹ * (⟪(y : Space), (y₀ : Space)⟫_ℝ - Real.cos φ * 1) by
      simp only [e, inner_smul_right, inner_sub_right, hy₀y₀, real_inner_comm (y : Space) (y₀ : Space)],
      ← hcos, mul_one, sub_self, mul_zero]
  have he : ⟪e, e⟫_ℝ = 1 := by
    have h : ⟪e, e⟫_ℝ = (Real.sin φ)⁻¹ ^ 2 * (1 - Real.cos φ ^ 2) := by
      simp only [e, inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left, hy₀y₀, hyy,
        conj_trivial, real_inner_comm (y : Space) (y₀ : Space), ← hcos]
      ring
    rw [h, show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith only [hsc]]
    field_simp
  let γ (s : ℝ) : Space := Real.cos s • (y₀ : Space) + Real.sin s • e
  let γ' (s : ℝ) : Space := -Real.sin s • (y₀ : Space) + Real.cos s • e
  have hγ (s : ℝ) : HasDerivAt γ (γ' s) s :=
    ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)
  have hin (a b c d : ℝ) : ⟪a • (y₀ : Space) + b • e, c • (y₀ : Space) + d • e⟫_ℝ = a * c + b * d := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hy₀y₀, he, he₀,
      real_inner_comm (y₀ : Space) e, conj_trivial]
    ring
  have hγn (s : ℝ) : ‖γ s‖ = 1 := by
    have h : ‖γ s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hin]
      linarith only [Real.sin_sq_add_cos_sq s]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hγ'n (s : ℝ) : ‖γ' s‖ = 1 := by
    have h : ‖γ' s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hin]
      linarith only [Real.sin_sq_add_cos_sq s]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hperp (s : ℝ) : ⟪γ s, γ' s⟫_ℝ = 0 := by
    rw [hin]
    ring
  have hγ₀ : γ 0 = y₀ := by simp [γ]
  have hγφ : γ φ = y := by
    simp only [γ, e, smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]
    abel
  have hnear (s : ℝ) (hs : s ∈ Icc 0 φ) : ‖γ s - y₀‖ ≤ φ := by
    have h : ‖γ s - y₀‖ ^ 2 ≤ s ^ 2 := by
      have h₁ : γ s - y₀ = (Real.cos s - 1) • (y₀ : Space) + Real.sin s • e := by
        simp only [γ, sub_smul, one_smul]
        abel
      rw [← real_inner_self_eq_norm_sq, h₁, hin]
      nlinarith only [Real.sin_sq_add_cos_sq s, Real.one_sub_sq_div_two_le_cos (x := s)]
    exact ((sq_le_sq₀ (norm_nonneg _) hs.1).mp h).trans hs.2
  have hcurve (s : ℝ) : HasDerivAt (fun s ↦ ((t, (θ, γ s)) : Phys)) (0, (0, γ' s)) s :=
    (hasDerivAt_const s t).prodMk ((hasDerivAt_const s θ).prodMk (hγ s))
  have hg (s : ℝ) : HasDerivAt (fun s ↦ F (t, (θ, γ s)))
      (fderiv ℝ F (t, (θ, γ s)) (0, (0, γ' s))) s :=
    ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hcurve s)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := φ) (C := 3 * (Q * B))
    (fun s _ ↦ (hg s).hasDerivWithinAt) (fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs
      exact abs_fderiv_tangent_le hQ θ (hγn s) (hγ'n s) (hperp s) fun i ↦
        hb ⟨γ s, mem_sphere_zero_iff_norm.mpr (hγn s)⟩ (hnear s hs') i) φ ⟨hφ₀, le_rfl⟩
  rw [hγφ, hγ₀, sub_zero] at h
  exact h

private theorem abs_sub_torus_le {Q B t : ℝ} {F : Phys → ℝ} (hF : ContDiff ℝ 1 F) (y : Space)
    (θ θ' : Angles) (hb : ∀ (θ : Angles) (k : Fin 2),
      |dampingAmbientWord Q F [some (.inl k)] (t, (θ, y))| ≤ B) :
    |F (t, (θ, y)) - F (t, (θ', y))| ≤ B * (|θ.1 - θ'.1| + |θ.2 - θ'.2|) := by
  let v := θ - θ'
  have hcurve (s : ℝ) : HasDerivAt (fun s : ℝ ↦ ((t, (θ' + s • v, y)) : Phys)) (0, (v, 0)) s := by
    refine (hasDerivAt_const s t).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const s y))
    simpa using ((hasDerivAt_id s).smul_const v).const_add θ'
  have hg (s : ℝ) : HasDerivAt (fun s : ℝ ↦ F (t, (θ' + s • v, y)))
      (fderiv ℝ F (t, (θ' + s • v, y)) (0, (v, 0))) s :=
    ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hcurve s)
  have hd (q : Phys) : fderiv ℝ F q (0, (v, 0)) = v.1 * dampingAmbientWord Q F [some (.inl 0)] q +
      v.2 * dampingAmbientWord Q F [some (.inl 1)] q := by
    have hv : ((0, (v, 0)) : Phys) = v.1 • dampingVelocity Q (some (.inl 0)) q +
        v.2 • dampingVelocity Q (some (.inl 1)) q := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [dampingVelocity, flowVelocity, tracePhaseVelocity]
    rw [hv, map_add, map_smul, map_smul]
    rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (C := B * (|θ.1 - θ'.1| + |θ.2 - θ'.2|)) (fun s _ ↦ (hg s).hasDerivWithinAt) (fun s _ ↦ by
      rw [hd, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_add, mul_comm B, mul_comm B]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb _ 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hb _ 1) (abs_nonneg _))) 1 ⟨zero_le_one, le_rfl⟩
  simpa only [one_smul, zero_smul, add_zero, v, add_sub_cancel, sub_zero, mul_one, Real.norm_eq_abs] using h

/-- A point of a small ball of the circle has a lift near a given lift of the center. -/
private theorem exists_circle_lift {δ a : ℝ} {z : UnitAddCircle} (hz : z ∈ closedBall (a : UnitAddCircle) δ) :
    ∃ s : ℝ, (s : UnitAddCircle) = z ∧ |s - a| ≤ δ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [mem_closedBall, dist_eq_norm] at hz
  change ‖((s - a : ℝ) : UnitAddCircle)‖ ≤ δ at hz
  rw [UnitAddCircle.norm_eq] at hz
  refine ⟨s - round (s - a), ?_, by rwa [show s - round (s - a) - a = s - a - round (s - a) by ring]⟩
  rw [AddCircle.coe_sub]
  have : ((round (s - a) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨round (s - a), by simp⟩
  rw [this, sub_zero]

/-- Section 6.3, local embedding for functions with bounded first derivatives. Let the first
derivatives of the periodic function `F` in the angles and in the rotations divided by `Q ≥ 1` be at
most `B` over the disk of slow radius one about `y₀`, let `e` be nonnegative on `U` and at least `c
F²` over that disk, and let `U` contain the disk. Here `F` is of class `C¹`, `B > 0`, `c ≥ 0`, `e`
is continuous and `U` is measurable. If `|F| ≤ B` at the point `(θ₀, y₀)`, then `c` times the sixth
power of this value is at most `147456 B⁴ Q²` times the integral of `e` over `U`. -/
theorem outerExact_pow_six_le {Q B c t : ℝ} {F : Phys → ℝ} (hQ : 1 ≤ Q) (hB : 0 < B) (hc : 0 ≤ c)
    (hF : ContDiff ℝ 1 F) (hFp : DampingPeriodic F) (θ₀ : Angles) (y₀ : UnitSphere)
    (hrot : ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - y₀‖ < 1 → ∀ i : Fin 3,
      |dampingAmbientWord Q F [some (.inr i)] (t, (θ, (y : Space)))| ≤ B)
    (htor : ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - y₀‖ < 1 → ∀ k : Fin 2,
      |dampingAmbientWord Q F [some (.inl k)] (t, (θ, (y : Space)))| ≤ B)
    (hm : |F (t, (θ₀, (y₀ : Space)))| ≤ B) {e : X → ℝ} (he : Continuous e) {U : Set X}
    (hU : MeasurableSet U) (hUe : ∀ x ∈ U, 0 ≤ e x)
    (hsub : ∀ x : X, Q * ‖(x.2 : Space) - y₀‖ < 1 → x ∈ U ∧ c * dampingDescend F t x ^ 2 ≤ e x) :
    c * F (t, (θ₀, (y₀ : Space))) ^ 6 ≤ 147456 * (B ^ 4 * Q ^ 2) * ∫ x in U, e x ∂μ := by
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  set m := |F (t, (θ₀, (y₀ : Space)))|
  have hm₀ : 0 ≤ m := abs_nonneg _
  have hint : 0 ≤ ∫ x in U, e x ∂μ := setIntegral_nonneg hU hUe
  have hF6 : F (t, (θ₀, (y₀ : Space))) ^ 6 = m ^ 6 := (Even.pow_abs (by decide) _).symm
  rw [hF6]
  let δ := m / (8 * B)
  let r := m / (24 * (Q * B))
  have hδ₀ : 0 ≤ δ := by positivity
  have hr₀ : 0 ≤ r := by positivity
  have hδ₁ : δ ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hm]
  have hQr : Q * r ≤ 1 / 20 := by
    have : Q * r = m / (24 * B) := by
      simp only [r]
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith only [hm, hB]
  have hr₁ : r ≤ 1 / 20 := (le_mul_of_one_le_left hr₀ hQ).trans hQr
  let S : Set X := (closedBall (θ₀.1 : UnitAddCircle) δ ×ˢ closedBall (θ₀.2 : UnitAddCircle) δ) ×ˢ
    ball y₀ r
  have hSm : MeasurableSet S :=
    (measurableSet_closedBall.prod measurableSet_closedBall).prod measurableSet_ball
  have hμS : (μ).real S = δ ^ 2 * r ^ 2 := by
    have hv (z : UnitAddCircle) : (volume : Measure UnitAddCircle).real (closedBall z δ) = 2 * δ := by
      rw [Measure.real, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (le_min zero_le_one (by positivity)),
        min_eq_right (by linarith only [hδ₁])]
    simp only [S, outerTransverseMeasure, outerTorusMeasure, measureReal_prod_prod, hv]
    rw [sphereProb_real_ball_eq_sq_div_four y₀ hr₀ (by linarith only [hr₁])]
    ring
  have hSx (x : X) (hx : x ∈ S) : x ∈ U ∧ c * m ^ 2 / 4 ≤ e x := by
    obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
    obtain ⟨s₁, h₁, hs₁⟩ := exists_circle_lift hx₁
    obtain ⟨s₂, h₂, hs₂⟩ := exists_circle_lift hx₂
    have hd : dist x.2 y₀ < r := hx₃
    have hdn : ‖(x.2 : Space) - y₀‖ < r := by
      rw [← dist_eq_norm]
      exact hd
    have hnear : Q * ‖(x.2 : Space) - y₀‖ < 1 :=
      ((mul_le_mul_of_nonneg_left hdn.le hQ₀.le).trans hQr).trans_lt (by norm_num)
    obtain ⟨hxU, hle⟩ := hsub x hnear
    refine ⟨hxU, le_trans ?_ hle⟩
    have harc : sphericalArc x.2 y₀ ≤ 2 * r := by
      refine (sphericalArc_le_pi_div_two_mul_dist x.2 y₀).trans ?_
      have hpi : Real.pi / 2 ≤ 2 := by linarith only [Real.pi_le_four]
      exact mul_le_mul hpi hd.le dist_nonneg (by norm_num)
    have hval : dampingDescend F t x = F (t, ((s₁, s₂), (x.2 : Space))) := by
      have hx' : x = (((s₁ : UnitAddCircle), (s₂ : UnitAddCircle)), x.2) := by
        rw [h₁, h₂]
      conv_lhs => rw [hx']
      exact hFp.descend_eq t (s₁, s₂) x.2
    have hLs : |F (t, ((s₁, s₂), (x.2 : Space))) - F (t, ((s₁, s₂), (y₀ : Space)))| ≤ m / 4 := by
      refine (abs_sub_sphere_le (B := B) hQ₀ hF (s₁, s₂) y₀ x.2 (by linarith only [harc, hr₁])
        fun z hz i ↦ hrot _ z ?_ i).trans ?_
      · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hz.trans harc) hQ₀.le) ?_
        linarith only [hQr]
      · refine (mul_le_mul_of_nonneg_left harc (by positivity)).trans_eq ?_
        simp only [r]
        field_simp
        ring
    have hLt : |F (t, ((s₁, s₂), (y₀ : Space))) - F (t, (θ₀, (y₀ : Space)))| ≤ m / 4 := by
      refine (abs_sub_torus_le (B := B) hF (y₀ : Space) (s₁, s₂) θ₀ fun θ k ↦
        htor θ y₀ (by simp) k).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) hB.le).trans_eq ?_
      simp only [δ]
      field_simp
      ring
    have hlow : m / 2 ≤ |dampingDescend F t x| := by
      rw [hval]
      have h₃ := abs_sub_abs_le_abs_sub (F (t, (θ₀, (y₀ : Space)))) (F (t, ((s₁, s₂), (x.2 : Space))))
      have h₄ : |F (t, (θ₀, (y₀ : Space))) - F (t, ((s₁, s₂), (x.2 : Space)))| ≤ m / 4 + m / 4 := by
        rw [abs_sub_comm]
        refine le_trans ?_ (add_le_add hLs hLt)
        rw [show F (t, ((s₁, s₂), (x.2 : Space))) - F (t, (θ₀, (y₀ : Space))) =
          (F (t, ((s₁, s₂), (x.2 : Space))) - F (t, ((s₁, s₂), (y₀ : Space)))) +
            (F (t, ((s₁, s₂), (y₀ : Space))) - F (t, (θ₀, (y₀ : Space)))) by ring]
        exact abs_add_le _ _
      change m - _ ≤ _ at h₃
      linarith only [h₃, h₄]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ m / 2) hlow 2
    rw [sq_abs] at hsq
    calc c * m ^ 2 / 4 = c * (m / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hc
  have hei : Integrable e μ := disk_integrable he
  have hle : c * m ^ 2 / 4 * (δ ^ 2 * r ^ 2) ≤ ∫ x in U, e x ∂μ := by
    calc c * m ^ 2 / 4 * (δ ^ 2 * r ^ 2) = ∫ _ in S, c * m ^ 2 / 4 ∂μ := by
          rw [setIntegral_const, hμS, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, e x ∂μ := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hei.integrableOn hSm fun x hx ↦ (hSx x hx).2
      _ ≤ ∫ x in U, e x ∂μ := setIntegral_mono_set hei.integrableOn
          ((ae_restrict_iff' hU).mpr (Filter.Eventually.of_forall hUe))
          (Filter.Eventually.of_forall fun x hx ↦ (hSx x hx).1)
  have hK : 0 ≤ 147456 * (B ^ 4 * Q ^ 2) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle hK)
  simp only [δ, r]
  field_simp
  ring

end NLW

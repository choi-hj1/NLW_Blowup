module

public import NLW.Scalar.WeylCompactLimit
public import NLW.Angular.FourierModulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity estimates for scalar Weyl pairings -/

public section

namespace NLW

open Filter MeasureTheory FourierTransform
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap Topology

/-- Converting a radian shift integral to Mathlib frequency incorporates the
three-dimensional Jacobian in the density. -/
theorem integral_radianWeyl_shift (f : Space → Space → ℂ) (k : Space → ℂ) :
    (∫ z : Space, ((2 * Real.pi) ^ 3)⁻¹ • (angularFourier (f z) z * k z)) =
      ∫ z : Space, 𝓕 (f ((2 * Real.pi) • z)) z * k ((2 * Real.pi) • z) := by
  rw [integral_smul]
  have hc : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z : Space ↦ angularFourier (f z) z * k z) _ (hR := hc.le)
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change angularFourier (f ((2 * Real.pi) • z)) ((2 * Real.pi) • z) *
      k ((2 * Real.pi) • z) = 𝓕 (f ((2 * Real.pi) • z)) z * k ((2 * Real.pi) • z)
    unfold angularFourier
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The radian shift density gives the usual Weyl action at the rescaled
frequencies, with the covector of the spatial symbol evaluated in radians. -/
theorem integral_radianWeyl_midpoint (q : Space → Space → ℂ) (v : Space → ℂ) (ξ : Space) :
    (∫ z : Space, ((2 * Real.pi) ^ 3)⁻¹ •
      (angularFourier (q ((2 * Real.pi) • ξ - (1 / 2 : ℝ) • z)) z *
        v ((2 * Real.pi) • ξ - z))) =
      weylFourierOp volume (fun z η ↦ 𝓕 (q ((2 * Real.pi) • η)) z)
        (fun η ↦ v ((2 * Real.pi) • η)) ξ := by
  rw [integral_radianWeyl_shift]
  unfold weylFourierOp
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    simp only [smul_sub, smul_comm (2 * Real.pi) (1 / 2 : ℝ) z]

/-- The exterior value contributes a zero-shift atom to the Weyl operator of a
symbol with spatially compact difference. The compact part uses the ordinary
spatial Fourier density. -/
theorem weylFourierOp_compactWeylShiftAmplitude
    {T : Type*} (c : T × Space → ℂ) (q : T × Space × Space → ℂ)
    (t : T) (v : Space → ℂ) (ξ : Space)
    (hi : Integrable (fun z : Space ↦ 𝓕 (fun y ↦ q (t, y, ξ - (1 / 2 : ℝ) • z)) z *
      v (ξ - z))) :
    weylFourierOp (volume + Measure.dirac 0) (fun z η ↦ compactWeylShiftAmplitude c q (t, z, η))
      v ξ = c (t, ξ) * v ξ +
        weylFourierOp volume (fun z η ↦ 𝓕 (fun y ↦ q (t, y, η)) z) v ξ := by
  let f (z : Space) := compactWeylShiftAmplitude c q (t, z, ξ - (1 / 2 : ℝ) • z) *
    v (ξ - z)
  have he : f =ᵐ[volume] (fun z : Space ↦ 𝓕 (fun y ↦ q (t, y, ξ - (1 / 2 : ℝ) • z)) z *
      v (ξ - z)) :=
    (Measure.ae_ne volume (0 : Space)).mono fun z hz ↦ by
      simp only [f, compactWeylShiftAmplitude, ite_eq_right hz]
  have hz : f 0 = c (t, ξ) * v ξ := by
    simp only [f, smul_zero, sub_zero, compactWeylShiftAmplitude, ite_true]
  change (∫ z, f z ∂(volume + Measure.dirac 0)) = _
  rw [integral_add_measure (hi.congr he.symm) (integrable_dirac eNorm_lt_top),
    integral_dirac, hz, integral_congr_ae he, add_comm]
  rfl

private theorem weyl_order_zero_norm_bound {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (z x : Space) : ‖q z x‖ ≤ hq.C₀ := by
  simpa only [Real.rpow_zero, mul_one] using hq.norm_le z x

/-- The square of an order-zero Weyl operator differs from the action of its
pointwise square symbol by the second-order remainder. The linear Taylor
term vanishes under exchange of the two shifts. -/
theorem weylFourierOp_sq_sub_product_eq_ae {ν : Measure Space} [IsFiniteMeasure ν]
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0)
    {v : Space → ℂ} (hv : Measurable v) {B : ℝ} (hvB : ∀ x, ‖v x‖ ≤ B)
    (hvi : MemLp (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν) :
    (fun x ↦ weylFourierOp ν q (weylFourierOp ν q v) x -
      weylPairIntegral ν ν (fun p y ↦ q p.1 y * q p.2 y) v x) =ᵐ[volume]
      weylPairIntegral ν ν (weylPairRemainderAmplitude q q) v := by
  have hC : 0 ≤ hq.C₀ := (norm_nonneg _).trans (weyl_order_zero_norm_bound hq 0 0)
  have hg (z y : Space) : ‖q z y‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖y‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using weyl_order_zero_norm_bound hq z y
  have hm : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) ν := by
    simp only [pow_zero]
    exact integrable_const _
  have hr := memLp_weyl_pair_remainder (μ := ν) (ν := ν) (-2) hq hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by simpa only [add_zero, zero_sub] using hν)
    (by simpa only [add_zero, zero_sub] using hν) hv hvi
  filter_upwards [hr.1] with x hx
  let y (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let u (p : Space × Space) := v (x - (p.1 + p.2))
  let E (p : Space × Space) := weylComposeAmplitude q q p.1 p.2 (y p) * u p
  let R (p : Space × Space) := weylPairRemainderAmplitude q q p (y p) * u p
  let L (p : Space × Space) := weylPairTaylorAmplitude q q p (y p) * u p
  let P (p : Space × Space) := q p.1 (y p) * q p.2 (y p) * u p
  have hE : Integrable E (ν.prod ν) :=
    integrable_weyl_compose_integrand hq.measurable hq.measurable hv hC hC hg hg hvB hm hm x
  have hR : Integrable R (ν.prod ν) := hx
  have hEL (p : Space × Space) : E p - R p = L p := by
    dsimp only [E, R, L, weylPairRemainderAmplitude]
    ring
  have hL : Integrable L (ν.prod ν) := (hE.sub hR).congr (.of_forall hEL)
  have hsum (p : Space × Space) : L p + L p.swap = (2 : ℂ) * P p := by
    have hy : y p.swap = y p := by dsimp only [y, Prod.swap]; rw [add_comm p.2 p.1]
    have hu : u p.swap = u p := by dsimp only [u, Prod.swap]; rw [add_comm p.2 p.1]
    simp only [L, P, hy, hu, weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
    rw [weyl_shift_correction_swap]
    ring
  have hs : (∫ p, (2 : ℂ) * P p ∂(ν.prod ν)) =
      (∫ p, L p ∂(ν.prod ν)) + ∫ p, L p ∂(ν.prod ν) := by
    simp_rw [← hsum]
    change (∫ p, L p + (L ∘ Prod.swap) p ∂(ν.prod ν)) = _
    rw [integral_add hL hL.swap]
    congr 1
    exact integral_prod_swap L
  have hP : (∫ p, P p ∂(ν.prod ν)) = ∫ p, L p ∂(ν.prod ν) := by
    rw [integral_const_mul, ← two_mul] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hs
  change weylFourierOp ν q (weylFourierOp ν q v) x -
    (∫ p, P p ∂(ν.prod ν)) = ∫ p, R p ∂(ν.prod ν)
  rw [weyl_fourier_op_comp hq.measurable hq.measurable hv hC hC hg hg hvB hm hm]
  change (∫ p, E p ∂(ν.prod ν)) - (∫ p, P p ∂(ν.prod ν)) = _
  rw [hP]
  have he : (∫ p, E p ∂(ν.prod ν)) - (∫ p, R p ∂(ν.prod ν)) =
      ∫ p, L p ∂(ν.prod ν) := by
    rw [← integral_sub hE hR]
    exact integral_congr_ae (.of_forall hEL)
  linear_combination (norm := ring) he

/-- An order-zero Weyl square has an unweighted remainder controlled by the
input norm of order minus two. -/
theorem lpNorm_weylFourierOp_order_zero_sq_sub_product_le {ν : Measure Space}
    [IsFiniteMeasure ν] {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0)
    {v : Space → ℂ} (hv : Measurable v) {B : ℝ} (hvB : ∀ x, ‖v x‖ ≤ B)
    (hvi : MemLp (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν) :
    let e := fun x ↦ weylFourierOp ν q (weylFourierOp ν q v) x -
      weylPairIntegral ν ν (fun p y ↦ q p.1 y * q p.2 y) v x
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      ((hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4) *
        (∫ z, weylPairMoment (-2) (-2) z ∂ν) ^ 2 *
        lpNorm (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume := by
  have he := weylFourierOp_sq_sub_product_eq_ae hq hv hvB hvi hν
  have hr := (memLp_weyl_pair_remainder (μ := ν) (ν := ν) (-2) hq hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by simpa only [add_zero, zero_sub] using hν)
    (by simpa only [add_zero, zero_sub] using hν) hv hvi).2
  norm_num only [add_zero, zero_sub, sub_self, Real.rpow_zero, one_smul] at hr
  dsimp only
  refine ⟨(memLp_congr_ae he).2 hr.1, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm, sq]
  exact hr.2


private theorem memLp_conj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} (hu : MemLp u 2 μ) : MemLp (fun x ↦ conj (u x)) 2 μ :=
  hu.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun x ↦ (Complex.norm_conj (u x)).symm)

private theorem lpNorm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℂ} (hu : MemLp u 2 μ) :
    lpNorm u 2 μ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The squared norm is the real self-pairing of an `L²` Fourier representative. -/
theorem re_integral_mul_conj_self_eq_lpNorm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℂ} (hu : MemLp u 2 μ) :
    (∫ x, u x * conj (u x) ∂μ).re = lpNorm u 2 μ ^ 2 := by
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  exact (lpNorm_sq_eq_integral_sq hu).symm

/-- The principal part of the square pairing is the squared output norm
minus the pairing with the second-order remainder. Reflection invariance and
conjugate symmetry are the Fourier-side real-symbol conditions. -/
theorem re_weyl_pair_product_eq_sq_sub_remainder {ν : Measure Space}
    [IsFiniteMeasure ν] {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0)
    (hνneg : ν.map (fun z : Space ↦ -z) = ν)
    (hqreal : ∀ z x, conj (q (-z) x) = q z x)
    {v : Space → ℂ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvi : MemLp (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν) :
    (∫ x, weylPairIntegral ν ν (fun p y ↦ q p.1 y * q p.2 y) v x * conj (v x)).re =
      lpNorm (weylFourierOp ν q v) 2 volume ^ 2 -
        (∫ x, weylPairIntegral ν ν (weylPairRemainderAmplitude q q) v x * conj (v x)).re := by
  let A := weylFourierOp ν q
  obtain ⟨D, hD⟩ := hvs.isCompact.exists_bound_of_continuousOn hv.continuousOn
  have hD' (x : Space) : ‖v x‖ ≤ max D 0 := by
    by_cases hx : v x = 0
    · rw [hx, norm_zero]
      exact le_max_right _ _
    · exact (hD x (subset_tsupport v hx)).trans (le_max_left _ _)
  have hC : 0 ≤ hq.C₀ := (norm_nonneg _).trans (weyl_order_zero_norm_bound hq 0 0)
  have hAm {w : Space → ℂ} (hw : Measurable w) : Measurable (A w) := by
    have harg : Measurable (fun p : Space × Space ↦
        (p.2, p.1 - (1 / 2 : ℝ) • p.2)) := by fun_prop
    have hshift : Measurable (fun p : Space × Space ↦ p.1 - p.2) := by fun_prop
    exact ((hq.measurable.comp harg).mul (hw.comp hshift)).stronglyMeasurable.integral_prod_right'.measurable
  have hql {w : Space → ℂ} (hw : MemLp w 2 volume) : MemLp (A w) 2 volume := by
    have hm : Integrable (fun _ : Space ↦ hq.C₀) ν := integrable_const _
    have hh := memLp_weylShiftIntegral (μ := ν) (v := w) (A := fun _ ↦ hq.C₀) 0 0
      hq.measurable (.of_forall fun z x ↦ hq.norm_le z x)
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm)
      (by simpa only [Real.rpow_zero, one_smul] using hw)
    change MemLp (fun x ↦ ∫ z, q z (x - (1 / 2 : ℝ) • z) * w (x - z) ∂ν) 2 volume
    simpa only [sub_zero, Real.rpow_zero, one_smul, weylShiftIntegral] using hh.2.1
  have hv₂ : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hvs
  have hAv := hql hv₂
  have hAAv := hql hAv
  have hnorm (x : Space) : ‖A v x‖ ≤ (hq.C₀ * max D 0) * ν.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    exact .of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul (weyl_order_zero_norm_bound hq _ _) (hD' _)
        (norm_nonneg _) hC
  have hadj := weyl_fourier_op_adjoint (m := 0) hq.measurable (hAm hv.measurable) hv hvs hC
    (fun z y ↦ by simpa only [pow_zero, mul_one] using weyl_order_zero_norm_bound hq z y)
    hnorm (by simpa only [pow_zero] using (integrable_const (1 : ℝ) (μ := ν)))
  rw [hνneg, show (fun z x ↦ conj (q (-z) x)) = q from funext fun z ↦ funext (hqreal z)] at hadj
  have hsquare := re_integral_mul_conj_self_eq_lpNorm_sq hAv
  let R := weylPairIntegral ν ν (weylPairRemainderAmplitude q q) v
  have hr : MemLp R 2 volume := by
    have h := (memLp_weyl_pair_remainder (μ := ν) (ν := ν) (-2) hq hq
      (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
      (by simpa only [add_zero, zero_sub] using hν)
      (by simpa only [add_zero, zero_sub] using hν) hv.measurable hvi).2.1
    simpa only [R, add_zero, zero_sub, sub_self, Real.rpow_zero, one_smul] using h
  have he := weylFourierOp_sq_sub_product_eq_ae hq hv.measurable hD' hvi hν
  have hp : (fun x ↦ weylPairIntegral ν ν (fun p y ↦ q p.1 y * q p.2 y) v x *
      conj (v x)) =ᵐ[volume] (fun x ↦ (A (A v) x - R x) * conj (v x)) := by
    filter_upwards [he] with x hx
    apply congrArg (· * conj (v x))
    change A (A v) x - _ = R x at hx
    linear_combination (norm := ring) -hx
  have haI := hAAv.integrable_mul (memLp_conj hv₂)
  have hrI := hr.integrable_mul (memLp_conj hv₂)
  change Integrable (fun x ↦ A (A v) x * conj (v x)) volume at haI
  change Integrable (fun x ↦ R x * conj (v x)) volume at hrI
  change (∫ x, A (A v) x * conj (v x)) = ∫ x, A v x * conj (A v x) at hadj
  rw [integral_congr_ae hp]
  simp_rw [sub_mul]
  rw [integral_sub haI hrI, hadj, Complex.sub_re, hsquare]

/-- A spatial plateau acts as the identity on every localized Schwartz slice,
so its uncut joint Fourier pairing is exactly the squared Fourier norm. -/
theorem re_timeWeyl_spatial_plateau_eq_lpNorm_sq
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    (χ : 𝓢(Space, ℂ)) (w : T → 𝓢(Space, ℂ))
    (hχ : ∀ t y, χ y * w t y = w t y)
    (hu : MemLp (spatialFourierSlices (fun p : T × Space ↦ w p.1 p.2)) 2 (τ.prod volume)) :
    let u := spatialFourierSlices (fun p : T × Space ↦ w p.1 p.2)
    (∫ x, timeWeylShiftIntegral volume (fun p : T × Space × Space ↦
      𝓕 (χ : Space → ℂ) p.2.1) u x * conj (u x) ∂(τ.prod volume)).re =
      lpNorm u 2 (τ.prod volume) ^ 2 := by
  intro u
  have he (x : T × Space) :
      timeWeylShiftIntegral volume (fun p : T × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1) u x =
        u x := by
    change weylFourierOp volume (fun z _ ↦ 𝓕 (χ : Space → ℂ) z)
      (𝓕 (w x.1 : Space → ℂ)) x.2 = 𝓕 (w x.1 : Space → ℂ) x.2
    rw [weylFourierOp_fourier_spatial_cutoff, funext (hχ x.1)]
  simp_rw [he]
  exact re_integral_mul_conj_self_eq_lpNorm_sq hu


/-- Multiplying an order-zero shift amplitude by a bounded factor that
vanishes outside a fixed midpoint ball gives a vanishing joint Weyl action
on sequences free of bounded frequencies. -/
theorem tendsto_timeWeylShiftIntegral_of_midpoint_cutoff
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : ℕ → T × Space × Space → ℂ} {u : ℕ → T × Space → ℂ}
    {F : Space → ℂ} {W : Space → ℝ} {R M : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hum : ∀ n, Measurable (u n)) (ha : ∀ n, Measurable (a n))
    (hF : Measurable F) (hFb : ∀ ξ, ‖F ξ‖ ≤ M) (hR : 0 ≤ R)
    (hFz : ∀ ξ, R ≤ ‖ξ‖ → F ξ = 0)
    (hW₀ : ∀ z, 0 ≤ W z) (hW : Integrable (fun z ↦ W z * (2 * japaneseBracket z)) ν)
    (haW : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖a n (t, z, ξ)‖ ≤ W z) :
    let v := fun n ↦ timeWeylShiftIntegral ν (fun p ↦ F p.2.2 * a n p) (u n)
    (∀ n, MemLp (v n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (v n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro v
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFb 0)
  let D := M * (1 + R)
  have hD : 0 ≤ D := mul_nonneg hM (by positivity)
  have hW' : Integrable (fun z ↦ (D * W z) * (2 * japaneseBracket z)) ν := by
    simpa only [mul_assoc] using hW.const_mul D
  have hb (n : ℕ) : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ,
      ‖F ξ * a n (t, z, ξ)‖ ≤ (D * W z) * japaneseBracket ξ ^ (-1 : ℝ) := by
    filter_upwards [haW n] with t ht
    filter_upwards [ht] with z hz ξ
    by_cases hξ : R ≤ ‖ξ‖
    · rw [hFz ξ hξ, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hD (hW₀ z))
        (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
    have hJ : japaneseBracket ξ ≤ 1 + R := by
      have h := japaneseBracket_add_le (0 : Space) ξ
      simp only [zero_add, japaneseBracket, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        add_zero, Real.sqrt_one] at h
      exact h.trans (add_le_add_right (le_of_lt (lt_of_not_ge hξ)) _)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (japaneseBracket_pos ξ), norm_mul]
    calc
      ‖F ξ‖ * ‖a n (t, z, ξ)‖ * japaneseBracket ξ ≤ M * W z * (1 + R) :=
        mul_le_mul (mul_le_mul (hFb ξ) (hz ξ) (norm_nonneg _) hM) hJ
          (japaneseBracket_pos ξ).le (mul_nonneg hM (hW₀ z))
      _ = D * W z := by simp only [D]; ring
  obtain ⟨hv, hlim⟩ := tendsto_timeWeylShiftIntegral_order_neg_one
    (q := fun n p ↦ F p.2.2 * a n p) hu hum
    (fun n ↦ (hF.comp measurable_snd.snd).mul (ha n)) hb (fun _ ↦ hW')
    (integral_nonneg fun z ↦ mul_nonneg (mul_nonneg hD (hW₀ z))
      (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)) (fun _ ↦ le_rfl)
  refine ⟨hv, ?_⟩
  simpa only [v, Lp.norm_toLp, toReal_eLpNorm, norm_zero]
    using hlim.norm


/-- Cauchy–Schwarz bounds the real Fourier pairing by the two joint
`L²` seminorms. -/
theorem abs_re_integral_mul_conj_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |(∫ x, u x * conj (v x) ∂μ).re| ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  have hU : MemLp u (ENNReal.ofReal 2) μ := by simpa using hu
  have hV : MemLp v (ENNReal.ofReal 2) μ := by simpa using hv
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hU hV
  simp only [Real.rpow_two] at hh
  have hnorm {f : X → ℂ} (hf : MemLp f 2 μ) :
      (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = lpNorm f 2 μ := by
    rw [← Real.sqrt_eq_rpow, ← lpNorm_sq_eq_integral_sq hf,
      Real.sqrt_sq lpNorm_nonneg]
  rw [hnorm hu, hnorm hv] at hh
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simpa only [norm_mul, Complex.norm_conj] using hh


/-- The real principal-square pairing is bounded below by the negative-order
remainder norm times the unweighted norm of the input. -/
theorem neg_lpNorm_weyl_square_remainder_le_re_pair_product {ν : Measure Space}
    [IsFiniteMeasure ν] {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0)
    (hνneg : ν.map (fun z : Space ↦ -z) = ν)
    (hqreal : ∀ z x, conj (q (-z) x) = q z x)
    {v : Space → ℂ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvi : MemLp (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν) :
    -(((hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4) *
        (∫ z, weylPairMoment (-2) (-2) z ∂ν) ^ 2 *
        lpNorm (fun x ↦ japaneseBracket x ^ (-2 : ℝ) • v x) 2 volume *
        lpNorm v 2 volume) ≤
      (∫ x, weylPairIntegral ν ν (fun p y ↦ q p.1 y * q p.2 y) v x * conj (v x)).re := by
  have hr := (memLp_weyl_pair_remainder (μ := ν) (ν := ν) (-2) hq hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by simpa only [add_zero, zero_sub] using hν)
    (by simpa only [add_zero, zero_sub] using hν) hv.measurable hvi).2
  norm_num only [add_zero, zero_sub, sub_self, Real.rpow_zero, one_smul] at hr
  rw [re_weyl_pair_product_eq_sq_sub_remainder hq hνneg hqreal hv hvs hvi hν]
  have hb := (le_abs_self _).trans
    ((abs_re_integral_mul_conj_le hr.1 (hv.memLp_of_hasCompactSupport hvs)).trans
      (mul_le_mul_of_nonneg_right hr.2 (lpNorm_nonneg (f := v) (μ := volume) (p := 2))))
  simp only [pow_two] at hb ⊢
  refine (neg_le_neg hb).trans ?_
  simpa only [zero_sub, pow_two] using
    sub_le_sub_right (sq_nonneg (lpNorm (weylFourierOp ν q v) 2 volume))
      (∫ x, weylPairIntegral ν ν (weylPairRemainderAmplitude q q) v x * conj (v x)).re


private theorem lpNorm_spatialFourierSlices_schwartz
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (w : T → 𝓢(Space, ℂ)) (hm : Measurable (fun p : T × Space ↦ w p.1 p.2))
    (hw : MemLp (fun p : T × Space ↦ w p.1 p.2) 2 (τ.prod volume)) :
    let U := spatialFourierSlices (fun p : T × Space ↦ w p.1 p.2)
    MemLp U 2 (τ.prod volume) ∧
      lpNorm U 2 (τ.prod volume) = lpNorm (fun p : T × Space ↦ w p.1 p.2) 2 (τ.prod volume) := by
  intro U
  have hU : Measurable U := measurable_spatialFourierSlices hm
  have hUf (t : T) (ξ : Space) : U (t, ξ) = (𝓕 (w t)) ξ := by
    rw [SchwartzMap.fourier_coe]
    rfl
  have he (t : T) : (∫ ξ, ‖U (t, ξ)‖ ^ 2) = ∫ y, ‖w t y‖ ^ 2 := by
    simp_rw [hUf]
    exact SchwartzMap.integral_norm_sq_fourier (w t)
  have hwI := hw.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hms : AEStronglyMeasurable (fun p ↦ ‖U p‖ ^ 2) (τ.prod volume) :=
    hU.aestronglyMeasurable.norm.pow 2
  have hUI : Integrable (fun p ↦ ‖U p‖ ^ 2) (τ.prod volume) := by
    refine (integrable_prod_iff hms).2 ⟨?_, ?_⟩
    · exact .of_forall fun t ↦ by
        simp_rw [hUf]
        exact ((𝓕 (w t)).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide)
    · refine hwI.integral_prod_left.congr (.of_forall fun t ↦ ?_)
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (he t).symm
  have hU₂ : MemLp U 2 (τ.prod volume) :=
    (integrable_norm_rpow_iff hU.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top).1
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hUI)
  refine ⟨hU₂, (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).1 ?_⟩
  rw [lpNorm_sq_eq_integral_sq hU₂, lpNorm_sq_eq_integral_sq hw, integral_prod _ hUI,
    integral_prod _ hwI]
  exact integral_congr_ae (.of_forall he)

/-- The fixed direction cutoff leaves the spatial plateau pairing convergent
to the squared-norm limit when the physical complement tends to zero. -/
theorem tendsto_re_timeWeyl_spatial_plateau_with_cutoff
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (χ : 𝓢(Space, ℂ)) (w : ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun p : T × Space ↦ w n p.1 p.2))
    (hχ : ∀ n, MemLp (fun p : T × Space ↦ (1 - χ p.2) * w n p.1 p.2) 2 (τ.prod volume))
    (hχlim : Tendsto (fun n ↦ lpNorm (fun p : T × Space ↦ (1 - χ p.2) * w n p.1 p.2)
      2 (τ.prod volume)) atTop (𝓝 0))
    {ρ : Space → ℂ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 ≤ R)
    (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) {E : ℝ} :
    let u := fun n ↦ spatialFourierSlices (fun p : T × Space ↦ w n p.1 p.2)
    free_of_bounded_frequencies (τ.prod volume) u →
    Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) →
    Tendsto (fun n ↦ (∫ x, timeWeylShiftIntegral volume
      (fun p : T × Space × Space ↦ ρ p.2.2 * 𝓕 (χ : Space → ℂ) p.2.1)
        (u n) x * conj (u n x) ∂(τ.prod volume)).re) atTop (𝓝 E) := by
  intro u hu hlim
  have hum (n : ℕ) : Measurable (u n) := measurable_spatialFourierSlices (hw n)
  let d (n : ℕ) (t : T) := w n t -
    SchwartzMap.smulLeftCLM ℂ (χ : Space → ℂ) (w n t)
  have hd (n : ℕ) (t : T) (y : Space) : d n t y = (1 - χ y) * w n t y := by
    simp only [d, sub_apply,
      SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul, sub_mul, one_mul]
  let g (n : ℕ) := spatialFourierSlices (fun p : T × Space ↦ d n p.1 p.2)
  have hg (n : ℕ) := lpNorm_spatialFourierSlices_schwartz (τ := τ) (d n)
    (by simp_rw [hd]; exact (measurable_const.sub (χ.continuous.measurable.comp measurable_snd)).mul (hw n))
    (by simp_rw [hd]; exact hχ n)
  have hglim : Tendsto (fun n ↦ lpNorm (g n) 2 (τ.prod volume)) atTop (𝓝 0) :=
    hχlim.congr fun n ↦ by simpa only [g, hd] using (hg n).2.symm
  let F (ξ : Space) := ρ ξ - 1
  let a (p : T × Space × Space) := 𝓕 (χ : Space → ℂ) p.2.1
  let W (z : Space) := ‖(𝓕 χ) z‖
  let v := fun n ↦ timeWeylShiftIntegral volume (fun p ↦ F p.2.2 * a p) (u n)
  have hF : Continuous F := hρ.sub continuous_const
  have hFz (ξ : Space) (hξ : R ≤ ‖ξ‖) : F ξ = 0 := sub_eq_zero.mpr (hρ₁ ξ hξ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    hF.continuousOn
  have hFb (ξ : Space) : ‖F ξ‖ ≤ max M 0 := by
    by_cases hξ : R ≤ ‖ξ‖
    · rw [hFz ξ hξ, norm_zero]
      exact le_max_right _ _
    · apply (hM ξ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (lt_of_not_ge hξ)
  have hW : Integrable (fun z ↦ W z * (2 * japaneseBracket z)) := by
    refine (((𝓕 χ).integrable.norm.add ((𝓕 χ).integrable_pow_mul volume 1)).const_mul
      2).mono' (((𝓕 χ).continuous.norm.mul
        (continuous_const.mul lipschitzWith_japaneseBracket.continuous)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have hj := japaneseBracket_add_le (0 : Space) z
    have hz : japaneseBracket (0 : Space) = 1 := by norm_num [japaneseBracket]
    rw [zero_add, hz] at hj
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num) (japaneseBracket_pos z).le))]
    simp only [Pi.add_apply, pow_one]
    calc
      ‖(𝓕 χ) z‖ * (2 * japaneseBracket z) ≤ ‖(𝓕 χ) z‖ * (2 * (1 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by norm_num)) (norm_nonneg _)
      _ = _ := by ring
  have ham : Measurable a := by
    simpa only [a, ← SchwartzMap.fourier_coe] using
      (𝓕 χ).continuous.measurable.comp (measurable_snd.fst : Measurable (fun p : T × Space × Space ↦ p.2.1))
  obtain ⟨hv, hvlim⟩ := tendsto_timeWeylShiftIntegral_of_midpoint_cutoff
    (ν := volume) (a := fun _ ↦ a) hu hum (fun _ ↦ ham) hF.measurable hFb hR hFz
    (fun _ ↦ norm_nonneg _) hW (fun _ ↦ .of_forall fun _ ↦ .of_forall fun z _ ↦ by
      simp only [a, SchwartzMap.fourier_coe]
      exact le_rfl)
  have he (n : ℕ) (x : T × Space) :
      timeWeylShiftIntegral volume (fun p : T × Space × Space ↦
        ρ p.2.2 * 𝓕 (χ : Space → ℂ) p.2.1) (u n) x = v n x + (u n x - g n x) := by
    let k (z : Space) := (𝓕 χ) z * (𝓕 (w n x.1)) (x.2 - z)
    let f (z : Space) := F (x.2 - (1 / 2 : ℝ) • z) * k z
    have hk : Integrable k := by
      refine ((𝓕 χ).integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 (w n x.1)))).mono'
        (by dsimp only [k]; fun_prop) (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ _ _) (norm_nonneg _)
    have hf : Integrable f := by
      refine (hk.norm.const_mul (max M 0)).mono'
        (by dsimp only [f, k]; fun_prop) (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hFb _) (norm_nonneg _)
    have huEq : (∫ z, k z) = u n x - g n x := by
      change weylFourierOp volume (fun z _ ↦ 𝓕 (χ : Space → ℂ) z)
        (𝓕 (w n x.1 : Space → ℂ)) x.2 =
          𝓕 (w n x.1 : Space → ℂ) x.2 - 𝓕 (d n x.1 : Space → ℂ) x.2
      let b := SchwartzMap.smulLeftCLM ℂ (χ : Space → ℂ) (w n x.1)
      have hb : (b : Space → ℂ) = fun y ↦ χ y * w n x.1 y := by
        funext y
        rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
      rw [weylFourierOp_fourier_spatial_cutoff, ← hb]
      change 𝓕 (b : Space → ℂ) x.2 =
        𝓕 (w n x.1 : Space → ℂ) x.2 - 𝓕 ((w n x.1 - b : 𝓢(Space, ℂ)) : Space → ℂ) x.2
      simp only [← SchwartzMap.fourier_coe, fourier_sub, sub_apply]
      ring
    have hvEq : v n x = ∫ z, f z := by
      simp only [v, a, f, k, u, spatialFourierSlices, timeWeylShiftIntegral, weylShiftIntegral,
        SchwartzMap.fourier_coe, mul_assoc]
    rw [hvEq, ← huEq, ← integral_add hf hk]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      simp only [f, k, F, u, spatialFourierSlices, SchwartzMap.fourier_coe]
      ring
  obtain ⟨B, hB⟩ := hu.2.1
  have hzero {j : ℕ → T × Space → ℂ} (hj : ∀ n, MemLp (j n) 2 (τ.prod volume))
      (hjlim : Tendsto (fun n ↦ lpNorm (j n) 2 (τ.prod volume)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (∫ x, j n x * conj (u n x) ∂(τ.prod volume)).re) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
      (abs_re_integral_mul_conj_le (hj n) (hu.1 n)).trans
        (mul_le_mul_of_nonneg_left (hB n) lpNorm_nonneg)) ?_
    simpa only [zero_mul] using hjlim.mul tendsto_const_nhds
  have htotal := (hzero hv hvlim).add (hlim.sub (hzero (fun n ↦ (hg n).1) hglim))
  rw [sub_zero, zero_add] at htotal
  refine htotal.congr fun n ↦ ?_
  have hvi := (hv n).integrable_mul (memLp_conj (hu.1 n))
  have hui := (hu.1 n).integrable_mul (memLp_conj (hu.1 n))
  have hgi := (hg n).1.integrable_mul (memLp_conj (hu.1 n))
  change Integrable (fun x ↦ v n x * conj (u n x)) (τ.prod volume) at hvi
  change Integrable (fun x ↦ u n x * conj (u n x)) (τ.prod volume) at hui
  change Integrable (fun x ↦ g n x * conj (u n x)) (τ.prod volume) at hgi
  simp_rw [he n, add_mul, sub_mul]
  have hdI : Integrable (fun x ↦ u n x * conj (u n x) - g n x * conj (u n x))
      (τ.prod volume) := hui.sub hgi
  rw [integral_add hvi hdI, integral_sub hui hgi, Complex.add_re, Complex.sub_re,
    re_integral_mul_conj_self_eq_lpNorm_sq (hu.1 n)]

end NLW

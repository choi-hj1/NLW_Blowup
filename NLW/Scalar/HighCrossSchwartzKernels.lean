module

public import NLW.Scalar.HighCrossEvolution
public import NLW.Scalar.HighSignedReconstruction
public import NLW.Scalar.AdjointJointSchwartz

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Ring

/-! # Absolute kernels for high mixed radian Weyl pairings -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap Topology

local notation "J" => japaneseBracket
local notation "W" => fun z : Space ↦ 2 * J z

private theorem one_le_shift_weight (z : Space) : 1 ≤ (W) z :=
  (one_le_japaneseBracket z).trans (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))

private theorem integrable_cross_shift_moment {μ : Measure Space} {d : ℕ} (hd : d ≤ 7)
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ) :
    Integrable (fun z : Space ↦ (W) z ^ d) μ := by
  refine hμ.mono' ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul _).pow_const
    d).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_shift_weight z)) _)]
  exact pow_le_pow_right₀ (one_le_shift_weight z) hd

/-- The common signed measure has a seventh shift moment, including its exterior atom. -/
theorem integrable_high_signed_cross_shift_seven :
    Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) highSignedShiftMeasure := by
  have he : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
  have hm : weylPairMoment (-1) (-1) = fun z : Space ↦ (W) z ^ (7 : ℕ) := by
    funext z
    rw [weylPairMoment, he, Real.rpow_natCast]
  rw [← hm]
  exact integrable_highSignedShiftMeasure_moment

/-- Joint Schwartz seminorms control every polynomially weighted spatial slice,
uniformly in time. -/
theorem exists_japaneseBracket_pow_norm_joint_schwartz_le
    (U : 𝓢(ℝ × Space, ℂ)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, J x ^ d * ‖U (t, x)‖ ≤ C := by
  refine ⟨2 ^ d * (Finset.Iic (d, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) U, by positivity, fun t x ↦ ?_⟩
  have hb : J x ≤ 1 + ‖(t, x)‖ :=
    (sqrt_one_add_norm_sq_le x).trans (add_le_add_right (norm_snd_le (t, x)) 1)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (japaneseBracket_pos x).le hb _)
    (norm_nonneg _)).trans (by
      simpa only [norm_iteratedFDeriv_zero] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (d, 0))
          (k := d) (n := 0) le_rfl le_rfl U (t, x))

/-- The joint Schwartz time derivative, evaluated in the unit time direction. -/
noncomputable def highCrossSchwartzTimeDerivative (U : 𝓢(ℝ × Space, ℂ)) : 𝓢(ℝ × Space, ℂ) :=
  SchwartzMap.evalCLM ℂ (ℝ × Space) ℂ (1, 0)
    (SchwartzMap.fderivCLM ℂ (ℝ × Space) ℂ U)

/-- The joint Schwartz time derivative is the derivative of each fixed-frequency slice. -/
theorem hasDerivAt_high_cross_schwartz_slice (U : 𝓢(ℝ × Space, ℂ)) (t : ℝ) (x : Space) :
    HasDerivAt (fun r ↦ U (r, x)) (highCrossSchwartzTimeDerivative U (t, x)) t := by
  have hpath : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := (U.hasFDerivAt (t, x)).comp_hasDerivAt t hpath
  simpa only [Function.comp_def, id_eq, highCrossSchwartzTimeDerivative, SchwartzMap.evalCLM_apply_apply,
    SchwartzMap.fderivCLM_apply] using h

private theorem midpoint_bracket_le (z x : Space) :
    J (x - (1 / 2 : ℝ) • z) ≤ (W) z * J (x - z) := by
  have he : x - z + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • z := by
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    calc
      x - z + (1 / 2 : ℝ) • z =
          x - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • z := by rw [hz]
      _ = _ := by abel
  simpa only [he, abs_one, Real.rpow_one] using
    japaneseBracket_add_smul_rpow_le (x - z) z (s := 1 / 2) (by norm_num) 1

private theorem bracket_le_shifted (z x : Space) : J x ≤ (W) z * J (x - z) := by
  simpa only [sub_add_cancel, mul_comm] using japaneseBracket_add_le_mul (x - z) z

private theorem norm_cross_weyl_integrand_weighted_le
    {q : Space → Space → ℂ} {u : Space → ℂ} {A U : ℝ} {d : ℕ}
    (hA : 0 ≤ A)
    (hq : ∀ z x, ‖q z x‖ ≤ A * J x) (hu : ∀ x, J x ^ (d + 1) * ‖u x‖ ≤ U)
    (z x : Space) :
    J x ^ d * ‖q z (x - (1 / 2 : ℝ) • z) * u (x - z)‖ ≤ A * U * (W) z ^ (d + 1) := by
  have hw : 0 ≤ (W) z := zero_le_one.trans (one_le_shift_weight z)
  have hq' := (hq z (x - (1 / 2 : ℝ) • z)).trans
    (mul_le_mul_of_nonneg_left (midpoint_bracket_le z x) hA)
  calc
    _ ≤ ((W) z * J (x - z)) ^ d * ((A * ((W) z * J (x - z))) * ‖u (x - z)‖) := by
      rw [norm_mul]
      exact mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos x).le (bracket_le_shifted z x) _)
        (mul_le_mul_of_nonneg_right hq' (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (pow_nonneg (mul_nonneg hw (japaneseBracket_pos _).le) _)
    _ = (A * (W) z ^ (d + 1)) * (J (x - z) ^ (d + 1) * ‖u (x - z)‖) := by
      rw [mul_pow, pow_succ, pow_succ]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hu _) (mul_nonneg hA (pow_nonneg hw _))).trans_eq
      (by ring)

/-- An order-one Weyl action loses one spatial weight. Its output estimate costs
a shift moment of degree one more than the desired output weight. -/
theorem japaneseBracket_pow_norm_cross_weylFourierOp_le {μ : Measure Space}
    {q : Space → Space → ℂ} {u : Space → ℂ} {A U : ℝ} {d : ℕ}
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (d + 1)) μ)
    (hA : 0 ≤ A) (hq : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hu : ∀ x, J x ^ (d + 1) * ‖u x‖ ≤ U) (x : Space) :
    J x ^ d * ‖weylFourierOp μ q u x‖ ≤
      A * U * ∫ z, (W) z ^ (d + 1) ∂μ := by
  have hx : 0 < J x ^ d := pow_pos (japaneseBracket_pos x) _
  have hi := hμ.const_mul (A * U / J x ^ d)
  have hb (z : Space) := norm_cross_weyl_integrand_weighted_le hA hq hu z x
  have h := norm_integral_le_of_norm_le hi (.of_forall fun z ↦
    (le_div_iff₀ hx).2 (by simpa only [mul_comm (J x ^ d)] using hb z) |>.trans_eq (by ring))
  change ‖weylFourierOp μ q u x‖ ≤ _ at h
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h hx.le).trans_eq (by field_simp)

private theorem measurable_cross_weyl_integrand {q : ℝ → Space → Space → ℂ}
    {u : ℝ → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable (fun p : ℝ × Space ↦ u p.1 p.2)) :
    Measurable (fun p : (ℝ × Space) × Space ↦
      q p.1.1 p.2 (p.1.2 - (1 / 2 : ℝ) • p.2) * u p.1.1 (p.1.2 - p.2)) := by
  have ht : Measurable (fun p : (ℝ × Space) × Space ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hx : Measurable (fun p : (ℝ × Space) × Space ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hz : Measurable (Prod.snd : (ℝ × Space) × Space → Space) := measurable_snd
  exact (hq.comp (ht.prodMk (hz.prodMk (hx.sub (hz.fun_const_smul _))))).mul
    (hu.comp (ht.prodMk (hx.sub hz)))

/-- The radian Weyl action is jointly measurable in time and output frequency. -/
theorem measurable_high_cross_weylFourierOp {μ : Measure Space} [SFinite μ]
    {q : ℝ → Space → Space → ℂ} {u : ℝ → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable (fun p : ℝ × Space ↦ u p.1 p.2)) :
    Measurable (fun p : ℝ × Space ↦ weylFourierOp μ (q p.1) (u p.1) p.2) :=
  (measurable_cross_weyl_integrand hq hu).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_high_cross_kernel {q : ℝ → Space → Space → ℂ}
    {u v : ℝ → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable (fun p : ℝ × Space ↦ u p.1 p.2))
    (hv : Measurable (fun p : ℝ × Space ↦ v p.1 p.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ highCrossWeylKernel (q p.1) (u p.1) (v p.1) p.2) := by
  have hm : Measurable (fun p : ℝ × Space × Space ↦ ((p.1, p.2.2), p.2.1)) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  exact ((measurable_cross_weyl_integrand hq hu).comp hm).mul
    (Complex.continuous_conj.measurable.comp
      (hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

private theorem cross_kernel_majorant_integrable {μ : Measure Space}
    (hμ : Integrable (fun z : Space ↦ (W) z) μ) (C : ℝ) :
    Integrable (fun p : Space × Space ↦ C * ((W) p.1 * J p.2 ^ (-5 : ℤ))) (μ.prod volume) :=
  (hμ.mul_prod integrable_weyl_moment_majorant).const_mul C

private theorem norm_high_cross_kernel_le
    {q : Space → Space → ℂ} {u v : Space → ℂ} {A U V : ℝ} (hA : 0 ≤ A)
    (hq : ∀ z x, ‖q z x‖ ≤ A * J x) (hu : ∀ x, J x * ‖u x‖ ≤ U)
    (hV : ∀ x, J x ^ (5 : ℕ) * ‖v x‖ ≤ V) (p : Space × Space) :
    ‖highCrossWeylKernel q u v p‖ ≤ A * U * V * ((W) p.1 * J p.2 ^ (-5 : ℤ)) := by
  have hb := norm_cross_weyl_integrand_weighted_le (d := 0) hA hq
    (fun x ↦ by simpa only [Nat.zero_add, pow_one] using hu x) p.1 p.2
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one] at hb
  have hv : ‖v p.2‖ ≤ V * J p.2 ^ (-5 : ℤ) := by
    rw [show (-5 : ℤ) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (japaneseBracket_pos _) _)).2
      (by rw [mul_comm]; exact hV _)
  rw [highCrossWeylKernel, norm_mul, Complex.norm_conj]
  exact (mul_le_mul hb hv (norm_nonneg _)
    ((norm_nonneg _).trans hb)).trans_eq (by ring)


private theorem integrable_cross_kernel_of_weighted
    {μ : Measure Space} {q : Space → Space → ℂ} {u v : Space → ℂ} {A U V : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z) μ)
    (hm : Measurable (highCrossWeylKernel q u v))
    (hA : 0 ≤ A) (hq : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hu : ∀ x, J x * ‖u x‖ ≤ U) (hv : ∀ x, J x ^ (5 : ℕ) * ‖v x‖ ≤ V) :
    Integrable (highCrossWeylKernel q u v) (μ.prod volume) :=
  (cross_kernel_majorant_integrable hμ (A * U * V)).mono' hm.aestronglyMeasurable
    (.of_forall (norm_high_cross_kernel_le hA hq hu hv))

private theorem integrable_high_cross_pairing_of_weighted
    {μ : Measure Space} [SFinite μ] {q : ℝ → Space → Space → ℂ}
    {u v : ℝ → Space → ℂ} {K : Set ℝ} {A U V : ℝ}
    (hK : IsCompact K) (hzero : ∀ t ∉ K, highCrossWeylPairing μ (q t) (u t) (v t) = 0)
    (hμ : Integrable (fun z : Space ↦ (W) z) μ)
    (hm : Measurable (fun p : ℝ × Space × Space ↦ highCrossWeylKernel (q p.1) (u p.1) (v p.1) p.2))
    (hA : 0 ≤ A) (hq : ∀ t ∈ K, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hu : ∀ t ∈ K, ∀ x, J x * ‖u t x‖ ≤ U)
    (hv : ∀ t ∈ K, ∀ x, J x ^ (5 : ℕ) * ‖v t x‖ ≤ V) :
    Integrable (fun t ↦ highCrossWeylPairing μ (q t) (u t) (v t)) := by
  let B (p : Space × Space) := A * U * V * ((W) p.1 * J p.2 ^ (-5 : ℤ))
  let C := ∫ p, B p ∂(μ.prod volume)
  have hi : Integrable (K.indicator fun _ ↦ C) :=
    (integrableOn_const (C := C) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine hi.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ K
  · rw [indicator_of_mem ht]
    exact norm_integral_le_of_norm_le (cross_kernel_majorant_integrable hμ (A * U * V))
      (.of_forall (norm_high_cross_kernel_le (hA) (hq t ht) (hu t ht) (hv t ht)))
  · rw [indicator_of_notMem ht, hzero t ht, norm_zero]

private theorem slice_weight_one (U : 𝓢(ℝ × Space, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, J x * ‖U (t, x)‖ ≤ C := by
  simpa only [pow_one] using exists_japaneseBracket_pow_norm_joint_schwartz_le U 1

private theorem integrable_high_cross_kernel_at {μ : Measure Space}
    {q : ℝ → Space → Space → ℂ} {u v : ℝ → Space → ℂ} {A U V : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z) μ)
    (hm : Measurable (fun p : ℝ × Space × Space ↦ highCrossWeylKernel (q p.1) (u p.1) (v p.1) p.2))
    (t : ℝ) (hA : 0 ≤ A) (hq : ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hu : ∀ x, J x * ‖u t x‖ ≤ U) (hv : ∀ x, J x ^ (5 : ℕ) * ‖v t x‖ ≤ V) :
    Integrable (highCrossWeylKernel (q t) (u t) (v t)) (μ.prod volume) :=
  integrable_cross_kernel_of_weighted hμ (hm.comp measurable_prodMk_left) hA hq hu hv

/-- The differentiated mixed test for two joint Schwartz fields. A common
polynomial bound for the symbol and its derivative is only needed on the
neighborhood used for differentiation. -/
theorem hasDerivAt_high_cross_radian_joint_schwartz
    {μ ν : Measure Space} {q qt f b p : ℝ → Space → Space → ℂ}
    {Lu Lv : ℝ → Space → ℂ}
    (U V : 𝓢(ℝ × Space, ℂ)) {a : ℝ} {s : Set ℝ} {A : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z) μ) (hs : s ∈ 𝓝 a) (hA : 0 ≤ A)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    (hqb : ∀ t ∈ s, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hqtb : ∀ t ∈ s, ∀ z x, ‖qt t z x‖ ≤ A * J x)
    (hq : ∀ z ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ q r z ξ) (qt t z ξ) t) :
    let u (t : ℝ) (x : Space) := U (t, x)
    let v (t : ℝ) (x : Space) := V (t, x)
    let ut t := highCrossRadianRate ν (f t) (b t) (p t) true (u t) (v t) (Lu t)
    let vt t := highCrossRadianRate ν (f t) (b t) (p t) false (v t) (u t) (Lv t)
    (∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ u r x) (ut t x) t) →
    (∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ v r x) (vt t x) t) →
    HasDerivAt (fun t ↦ highCrossWeylPairing μ (q t) (u t) (v t))
      (highCrossWeylPairing μ (qt a) (u a) (v a) +
        highCrossWeylPairing μ (q a) (ut a) (v a) +
        highCrossWeylPairing μ (q a) (u a) (vt a)) a := by
  intro u v ut vt hud hvd
  have hUt (t : ℝ) (ht : t ∈ s) : ut t = fun x ↦ highCrossSchwartzTimeDerivative U (t, x) :=
    funext fun x ↦ (hud x t ht).unique (hasDerivAt_high_cross_schwartz_slice U t x)
  have hVt (t : ℝ) (ht : t ∈ s) : vt t = fun x ↦ highCrossSchwartzTimeDerivative V (t, x) :=
    funext fun x ↦ (hvd x t ht).unique (hasDerivAt_high_cross_schwartz_slice V t x)
  obtain ⟨Cu, _, hu⟩ := slice_weight_one U
  obtain ⟨Cut, _, hut⟩ := slice_weight_one (highCrossSchwartzTimeDerivative U)
  obtain ⟨Cv, _, hv⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le V 5
  obtain ⟨Cvt, _, hvt⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le
    (highCrossSchwartzTimeDerivative V) 5
  have hm := measurable_high_cross_kernel (u := fun t x ↦ U (t, x)) (v := fun t x ↦ V (t, x))
    hqm U.continuous.measurable V.continuous.measurable
  have hmt := measurable_high_cross_kernel (u := u) (v := v)
    hqtm U.continuous.measurable V.continuous.measurable
  have hmu := measurable_high_cross_kernel
    (u := fun t x ↦ highCrossSchwartzTimeDerivative U (t, x)) (v := v) hqm
    (highCrossSchwartzTimeDerivative U).continuous.measurable V.continuous.measurable
  have hmv := measurable_high_cross_kernel
    (u := u) (v := fun t x ↦ highCrossSchwartzTimeDerivative V (t, x)) hqm U.continuous.measurable
    (highCrossSchwartzTimeDerivative V).continuous.measurable
  have ha : a ∈ s := mem_of_mem_nhds hs
  let B (p : Space × Space) := (A * Cu * Cv + A * Cut * Cv + A * Cu * Cvt) *
    ((W) p.1 * J p.2 ^ (-5 : ℤ))
  refine hasDerivAt_high_cross_radian_evolution hs hq hud hvd
    (.of_forall fun _ ↦ (hm.comp measurable_prodMk_left).aestronglyMeasurable)
    (integrable_high_cross_kernel_at hμ hm a hA (hqb a ha) (hu a) (hv a))
    (integrable_high_cross_kernel_at hμ hmt a hA (hqtb a ha) (hu a) (hv a))
    ?_ ?_ ⟨B, cross_kernel_majorant_integrable hμ _, .of_forall fun p t ht ↦ ?_⟩
  · change Integrable (highCrossWeylKernel (q a) (ut a) (v a)) _
    rw [hUt a ha]
    exact integrable_high_cross_kernel_at (u := fun t x ↦ highCrossSchwartzTimeDerivative U (t, x))
      (v := v) hμ hmu a hA (hqb a ha) (hut a) (hv a)
  · change Integrable (highCrossWeylKernel (q a) (u a) (vt a)) _
    rw [hVt a ha]
    exact integrable_high_cross_kernel_at (u := u)
      (v := fun t x ↦ highCrossSchwartzTimeDerivative V (t, x)) hμ hmv a hA (hqb a ha) (hu a) (hvt a)
  · change ‖highCrossWeylKernel (qt t) (u t) (v t) p +
      highCrossWeylKernel (q t) (ut t) (v t) p + highCrossWeylKernel (q t) (u t) (vt t) p‖ ≤ B p
    rw [hUt t ht, hVt t ht]
    have h₀ := norm_high_cross_kernel_le hA (hqtb t ht) (hu t) (hv t) p
    have h₁ := norm_high_cross_kernel_le hA (hqb t ht) (hut t) (hv t) p
    have h₂ := norm_high_cross_kernel_le hA (hqb t ht) (hu t) (hvt t) p
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    dsimp only [B]
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add h₀ h₁) h₂


/-- The two kernels with a generator in either slot and the kernel obtained
by moving the output generator across the pairing are absolutely integrable. -/
theorem integrable_high_cross_joint_schwartz_generator_kernels
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {q g : ℝ → Space → Space → ℂ}
    (U V X Y : 𝓢(ℝ × Space, ℂ)) (t : ℝ) {A G : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) ν)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgm : Measurable (fun p : ℝ × Space × Space ↦ g p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hq : ∀ z x, ‖q t z x‖ ≤ A * J x) (hg : ∀ z x, ‖g t z x‖ ≤ G * J x) :
    let u (x : Space) := U (t, x)
    let v (x : Space) := V (t, x)
    let x (a : Space) := X (t, a)
    let y (a : Space) := Y (t, a)
    Integrable (highCrossWeylKernel (q t) (weylFourierOp ν (g t) x) v) (μ.prod volume) ∧
    Integrable (highCrossWeylKernel (q t) u (weylFourierOp ν (g t) y)) (μ.prod volume) ∧
    Integrable (highCrossWeylKernel (g t) (weylFourierOp μ (q t) u) y) (ν.prod volume) := by
  intro u v x y
  have hμ₁ : Integrable (fun z : Space ↦ (W) z) μ := by
    simpa only [pow_one] using integrable_cross_shift_moment (d := 1) (by decide) hμ
  have hν₁ : Integrable (fun z : Space ↦ (W) z) ν := by
    simpa only [pow_one] using integrable_cross_shift_moment (d := 1) (by decide) hν
  obtain ⟨_, _, hu⟩ := slice_weight_one U
  obtain ⟨_, _, hu₂⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U 2
  obtain ⟨_, _, hv⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le V 5
  obtain ⟨_, _, hx⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le X 2
  obtain ⟨_, _, hy⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le Y 6
  obtain ⟨_, _, hy₅⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le Y 5
  have hX := measurable_high_cross_weylFourierOp (μ := ν)
    (u := fun t x ↦ X (t, x)) hgm X.continuous.measurable
  have hY := measurable_high_cross_weylFourierOp (μ := ν)
    (u := fun t x ↦ Y (t, x)) hgm Y.continuous.measurable
  have hU := measurable_high_cross_weylFourierOp (μ := μ)
    (u := fun t x ↦ U (t, x)) hqm U.continuous.measurable
  have hgx (a : Space) := japaneseBracket_pow_norm_cross_weylFourierOp_le
    (d := 1) (integrable_cross_shift_moment (by decide) hν) hG hg (hx t) a
  have hgy (a : Space) := japaneseBracket_pow_norm_cross_weylFourierOp_le
    (d := 5) (integrable_cross_shift_moment (by decide) hν) hG hg (hy t) a
  have hqu (a : Space) := japaneseBracket_pow_norm_cross_weylFourierOp_le
    (d := 1) (integrable_cross_shift_moment (by decide) hμ) hA hq (hu₂ t) a
  exact ⟨integrable_high_cross_kernel_at
      (u := fun r ↦ weylFourierOp ν (g r) (fun a ↦ X (r, a))) (v := fun r a ↦ V (r, a))
      hμ₁ (measurable_high_cross_kernel
        (u := fun r ↦ weylFourierOp ν (g r) (fun a ↦ X (r, a)))
        (v := fun r a ↦ V (r, a)) hqm hX V.continuous.measurable) t hA hq
      (fun a ↦ by simpa only [pow_one] using hgx a) (hv t),
    integrable_high_cross_kernel_at
      (u := fun r a ↦ U (r, a)) (v := fun r ↦ weylFourierOp ν (g r) (fun a ↦ Y (r, a)))
      hμ₁ (measurable_high_cross_kernel (u := fun r a ↦ U (r, a))
        (v := fun r ↦ weylFourierOp ν (g r) (fun a ↦ Y (r, a))) hqm U.continuous.measurable hY) t hA hq (hu t) hgy,
    integrable_high_cross_kernel_at
      (u := fun r ↦ weylFourierOp μ (q r) (fun a ↦ U (r, a))) (v := fun r a ↦ Y (r, a))
      hν₁ (measurable_high_cross_kernel
        (u := fun r ↦ weylFourierOp μ (q r) (fun a ↦ U (r, a)))
        (v := fun r a ↦ Y (r, a)) hgm hU Y.continuous.measurable) t hG hg
      (fun a ↦ by simpa only [pow_one] using hqu a) (hy₅ t)⟩

/-- Moving a real order-one generator across a mixed Schwartz pairing
preserves the pairing, with absolute integrability on both sides. -/
theorem integral_high_cross_move_real_joint_schwartz_generator
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {q g : ℝ → Space → Space → ℂ}
    (U Y : 𝓢(ℝ × Space, ℂ)) (t : ℝ) {A G : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) ν)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgm : Measurable (fun p : ℝ × Space × Space ↦ g p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hq : ∀ z x, ‖q t z x‖ ≤ A * J x) (hg : ∀ z x, ‖g t z x‖ ≤ G * J x)
    (hνsym : ν.map (fun z : Space ↦ -z) = ν)
    (hreal : ∀ z x, conj (g t (-z) x) = g t z x) :
    highCrossWeylPairing μ (q t) (fun x ↦ U (t, x))
        (weylFourierOp ν (g t) (fun x ↦ Y (t, x))) =
      highCrossWeylPairing ν (g t) (weylFourierOp μ (q t) (fun x ↦ U (t, x)))
        (fun x ↦ Y (t, x)) := by
  obtain ⟨_, hi, hj⟩ := integrable_high_cross_joint_schwartz_generator_kernels
    U Y U Y t hμ hν hqm hgm hA hG hq hg
  rw [high_cross_weyl_pairing_eq_integral hi, high_cross_weyl_pairing_eq_integral hj]
  exact integral_high_cross_move_real_generator hνsym hreal hj


private theorem cross_pairing_zero_right (μ : Measure Space) (q : Space → Space → ℂ)
    (u v : Space → ℂ) (hv : ∀ x, v x = 0) : highCrossWeylPairing μ q u v = 0 := by
  simp only [highCrossWeylPairing, highCrossWeylKernel, hv, map_zero, mul_zero, integral_zero]

private theorem cross_pairing_zero_left (μ : Measure Space) (q : Space → Space → ℂ)
    (u v : Space → ℂ) (hu : ∀ x, u x = 0) : highCrossWeylPairing μ q u v = 0 := by
  simp only [highCrossWeylPairing, highCrossWeylKernel, hu, mul_zero, zero_mul, integral_zero]

/-- A mixed Schwartz pairing is integrable in time when one slot has compact
temporal support. Only a symbol bound on that support is required. -/
theorem integrable_high_cross_joint_schwartz_pairing
    {μ : Measure Space} [SFinite μ] {q : ℝ → Space → Space → ℂ}
    (U V : 𝓢(ℝ × Space, ℂ)) {K : Set ℝ} {A : ℝ} (hK : IsCompact K)
    (hs : (∀ t ∉ K, ∀ x, U (t, x) = 0) ∨ (∀ t ∉ K, ∀ x, V (t, x) = 0))
    (hμ : Integrable (fun z : Space ↦ (W) z) μ) (hA : 0 ≤ A)
    (hq : ∀ t ∈ K, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)) :
    Integrable (fun t ↦ highCrossWeylPairing μ (q t) (fun x ↦ U (t, x)) (fun x ↦ V (t, x))) := by
  obtain ⟨_, _, hu⟩ := slice_weight_one U
  obtain ⟨_, _, hv⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le V 5
  have hzero (t : ℝ) (ht : t ∉ K) :
      highCrossWeylPairing μ (q t) (fun x ↦ U (t, x)) (fun x ↦ V (t, x)) = 0 :=
    hs.elim (fun h ↦ cross_pairing_zero_left μ _ _ _ (h t ht))
      (fun h ↦ cross_pairing_zero_right μ _ _ _ (h t ht))
  exact integrable_high_cross_pairing_of_weighted hK hzero hμ
    (measurable_high_cross_kernel (u := fun t x ↦ U (t, x)) (v := fun t x ↦ V (t, x))
    hqm U.continuous.measurable V.continuous.measurable) hA hq
    (fun t _ ↦ hu t) (fun t _ ↦ hv t)

/-- The signed rate in the differentiated mixed test is time integrable.
The Fourier profiles may have full spatial frequency support. -/
theorem integrable_high_cross_radian_joint_schwartz_rate
    {μ ν : Measure Space} [SFinite μ] {q qt f b p : ℝ → Space → Space → ℂ}
    {Lu Lv : ℝ → Space → ℂ} (U V : 𝓢(ℝ × Space, ℂ)) {K : Set ℝ} {A : ℝ}
    (hK : IsCompact K) (hU : ∀ t ∉ K, ∀ x, U (t, x) = 0)
    (hV : ∀ t ∉ K, ∀ x, V (t, x) = 0)
    (hμ : Integrable (fun z : Space ↦ (W) z) μ) (hA : 0 ≤ A)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    (hq : ∀ t ∈ K, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hqt : ∀ t ∈ K, ∀ z x, ‖qt t z x‖ ≤ A * J x) :
    let u (t : ℝ) (x : Space) := U (t, x)
    let v (t : ℝ) (x : Space) := V (t, x)
    let ut t := highCrossRadianRate ν (f t) (b t) (p t) true (u t) (v t) (Lu t)
    let vt t := highCrossRadianRate ν (f t) (b t) (p t) false (v t) (u t) (Lv t)
    (∀ t x, HasDerivAt (fun r ↦ u r x) (ut t x) t) →
    (∀ t x, HasDerivAt (fun r ↦ v r x) (vt t x) t) →
    Integrable (fun t ↦ highCrossWeylPairing μ (qt t) (u t) (v t) +
      highCrossWeylPairing μ (q t) (ut t) (v t) + highCrossWeylPairing μ (q t) (u t) (vt t)) := by
  intro u v ut vt hud hvd
  have hUt (t : ℝ) : ut t = fun x ↦ highCrossSchwartzTimeDerivative U (t, x) :=
    funext fun x ↦ (hud t x).unique (hasDerivAt_high_cross_schwartz_slice U t x)
  have hVt (t : ℝ) : vt t = fun x ↦ highCrossSchwartzTimeDerivative V (t, x) :=
    funext fun x ↦ (hvd t x).unique (hasDerivAt_high_cross_schwartz_slice V t x)
  simp_rw [hUt, hVt]
  exact ((integrable_high_cross_joint_schwartz_pairing U V hK (Or.inl hU) hμ hA hqt hqtm).add
    (integrable_high_cross_joint_schwartz_pairing (highCrossSchwartzTimeDerivative U) V
      hK (Or.inr hV) hμ hA hq hqm)).add
    (integrable_high_cross_joint_schwartz_pairing U (highCrossSchwartzTimeDerivative V)
      hK (Or.inl hU) hμ hA hq hqm)

/-- The radian Fourier transform of a compact smooth physical field,
as a joint time and covector Schwartz map. -/
noncomputable def highCrossRadianFourierTest {w : ℝ × Space → ℂ}
    (hc : HasCompactSupport w) (hs : ContDiff ℝ ∞ w) : 𝓢(ℝ × Space, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.smulLeft (M₁ := Space)
        (Units.mk0 (2 * Real.pi : ℝ)⁻¹ (by positivity))))
    (jointSpatialFourier (hc.toSchwartzMap hs))

/-- The radian transform evaluates on each time slice at the rescaled Fourier covector. -/
theorem high_cross_radian_fourier_test_apply {w : ℝ × Space → ℂ}
    (hc : HasCompactSupport w) (hs : ContDiff ℝ ∞ w) (t : ℝ) (x : Space) :
    highCrossRadianFourierTest hc hs (t, x) =
      𝓕 (fun y ↦ w (t, y)) ((2 * Real.pi : ℝ)⁻¹ • x) := by
  rw [highCrossRadianFourierTest, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact jointSpatialFourier_apply (hc.toSchwartzMap hs) t _

/-- Spatial Fourier transformation preserves the time support of a compact
physical test, with the projection of its physical support as a compact bound. -/
theorem high_cross_radian_fourier_test_time_support {w : ℝ × Space → ℂ}
    (hc : HasCompactSupport w) (hs : ContDiff ℝ ∞ w) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, ∀ x, highCrossRadianFourierTest hc hs (t, x) = 0 := by
  refine ⟨Prod.fst '' tsupport w, hc.isCompact.image continuous_fst, fun t ht x ↦ ?_⟩
  have hz (y : Space) : w (t, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(t, y), h, rfl⟩
  simp only [high_cross_radian_fourier_test_apply, Real.fourier_eq', hz, smul_zero, integral_zero]


/-- The free dispersion, common drift, and cutoff reciprocal potential,
in the order used by the radian mixed evolution. -/
@[expose] noncomputable def highCrossRadianGeneratorSymbol (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space → Space → ℝ) (B : Space → Space) (i : Fin 3) (y ξ : Space) : ℂ :=
  if i = 0 then (lam y ξ : ℂ)
  else if i = 1 then (inner ℝ (B y) ξ : ℂ)
  else ((χ (H * lam y ξ) * (V / (2 * H ^ 2) / lam y ξ) : ℝ) : ℂ)

/-- The three generator amplitudes have the same signed shift measure.
At zero shift the amplitude uses the exterior dispersion, drift or potential. -/
@[expose] noncomputable def highCrossRadianGeneratorAmplitude (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space → Space → ℝ) (B : Space → Space) (ext : Space → ℝ) (B₀ : Space)
    (i : Fin 3) : Space → Space → ℂ :=
  let S := highCrossRadianGeneratorSymbol χ H V lam B i
  let E := highCrossRadianGeneratorSymbol χ H V (fun _ ↦ ext) (fun _ ↦ B₀) i 0
  highSignedShiftAmplitude E (fun y ξ ↦ S y ξ - E ξ)

/-- Physical symbol jets on a time set give a common bound for all three
signed generator amplitudes, including the values at the exterior atom. -/
theorem exists_high_cross_radian_generator_amplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : Set ℝ} {χ H V : ℝ → ℝ}
      {lam : ℝ → Space → Space → ℝ} {B : ℝ → Space → Space}
      {ext : ℝ → Space → ℝ} {B₀ : ℝ → Space} {L : ℝ}, 0 ≤ L →
      (∀ t ∈ T, ∀ y ∉ K, (∀ ξ, lam t y ξ = ext t ξ) ∧ B t y = B₀ t) →
      let E := fun i t ↦ highCrossRadianGeneratorSymbol χ (H t) (V t)
        (fun _ ↦ ext t) (fun _ ↦ B₀ t) i 0
      let a := fun i t y ξ ↦ highCrossRadianGeneratorSymbol χ (H t) (V t)
        (lam t) (B t) i y ξ - E i t ξ
      (∀ i t, t ∈ T → ContDiff ℝ ∞ (Function.uncurry (a i t))) →
      (∀ i t, t ∈ T → ContDiff ℝ 2 (E i t)) →
      (∀ i t, t ∈ T → ∀ n ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ n (fun x ↦ a i t x ξ) y‖ ≤ L * J ξ) →
      (∀ i t, t ∈ T → ∀ n ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a i t x) ξ) y‖ ≤ L) →
      (∀ i t, t ∈ T → ∀ n ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a i t x)) ξ) y‖ ≤
          L * J ξ ^ (-1 : ℝ)) →
      (∀ i t, t ∈ T → ∀ ξ, ‖E i t ξ‖ ≤ L * J ξ) →
      (∀ i t, t ∈ T → ∀ ξ, ‖fderiv ℝ (E i t) ξ‖ ≤ L) →
      (∀ i t, t ∈ T → ∀ ξ, ‖fderiv ℝ (fderiv ℝ (E i t)) ξ‖ ≤ L * J ξ ^ (-1 : ℝ)) →
      ∀ i t, t ∈ T →
        ∃ h : WeylAmplitudeBounds
          (highCrossRadianGeneratorAmplitude χ (H t) (V t) (lam t) (B t) (ext t) (B₀ t) i) 1,
          h.C₀ = C * L ∧ h.C₁ = C * L ∧ h.C₂ = C * L := by
  obtain ⟨C, hC, h⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨C, hC, ?_⟩
  intro T χ H V lam B ext B₀ L hL hext E a ha hE ha₀ ha₁ ha₂ he₀ he₁ he₂ i t ht
  have hs (ξ : Space) : tsupport (fun x ↦ a i t x ξ) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra hn
    obtain ⟨hl, hb⟩ := hext t ht y hn
    exact hy (by simp only [a, E, highCrossRadianGeneratorSymbol, hl ξ, hb, sub_self])
  have h' := h (a := a i t) (p := E i t) (j := 1) hL (ha i t ht) hs
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
    show (1 : ℝ) - 2 = -1 by norm_num] at h'
  exact h' (ha₀ i t ht) (ha₁ i t ht) (ha₂ i t ht) (hE i t ht)
    (he₀ i t ht) (he₁ i t ht) (he₂ i t ht)

/-- The first shift moment used for the time-differentiated mixed kernel. -/
theorem integrable_high_signed_cross_shift_one :
    Integrable (fun z : Space ↦ (W) z) highSignedShiftMeasure := by
  simpa only [pow_one] using
    integrable_cross_shift_moment (d := 1) (by decide) integrable_high_signed_cross_shift_seven

/-- The signed Fourier rows in the plus and minus convention, obtained from
two compact smooth physical rows by spatial Fourier transformation alone. -/
noncomputable def highCrossSignedFourierTest {w₁ w₂ : ℝ × Space → ℂ}
    (hc₁ : HasCompactSupport w₁) (hs₁ : ContDiff ℝ ∞ w₁)
    (hc₂ : HasCompactSupport w₂) (hs₂ : ContDiff ℝ ∞ w₂) (positive : Bool) :
    𝓢(ℝ × Space, ℂ) :=
  (1 / 2 : ℂ) • (highCrossRadianFourierTest hc₁ hs₁ -
    (if positive then Complex.I else -Complex.I) • highCrossRadianFourierTest hc₂ hs₂)

/-- The signed Fourier rows vanish outside the same compact time set. -/
theorem high_cross_signed_fourier_test_time_support {w₁ w₂ : ℝ × Space → ℂ}
    (hc₁ : HasCompactSupport w₁) (hs₁ : ContDiff ℝ ∞ w₁)
    (hc₂ : HasCompactSupport w₂) (hs₂ : ContDiff ℝ ∞ w₂) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, ∀ x positive,
      highCrossSignedFourierTest hc₁ hs₁ hc₂ hs₂ positive (t, x) = 0 := by
  obtain ⟨K₁, hK₁, h₁⟩ := high_cross_radian_fourier_test_time_support hc₁ hs₁
  obtain ⟨K₂, hK₂, h₂⟩ := high_cross_radian_fourier_test_time_support hc₂ hs₂
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun t ht x pos ↦ ?_⟩
  simp only [highCrossSignedFourierTest, smul_apply, sub_apply,
    h₁ t (fun h ↦ ht (Or.inl h)) x, h₂ t (fun h ↦ ht (Or.inr h)) x, smul_zero, sub_zero]


/-- A single mixed kernel of two joint Schwartz slices is absolutely integrable. -/
theorem integrable_high_cross_joint_schwartz_kernel
    {μ : Measure Space} {q : ℝ → Space → Space → ℂ}
    (U V : 𝓢(ℝ × Space, ℂ)) (t : ℝ) {A : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z) μ) (hA : 0 ≤ A)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hq : ∀ z x, ‖q t z x‖ ≤ A * J x) :
    Integrable (highCrossWeylKernel (q t) (fun x ↦ U (t, x)) (fun x ↦ V (t, x)))
      (μ.prod volume) := by
  obtain ⟨_, _, hu⟩ := slice_weight_one U
  obtain ⟨_, _, hv⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le V 5
  exact integrable_high_cross_kernel_at (u := fun r x ↦ U (r, x)) (v := fun r x ↦ V (r, x)) hμ
    (measurable_high_cross_kernel (u := fun r x ↦ U (r, x)) (v := fun r x ↦ V (r, x))
      hqm U.continuous.measurable V.continuous.measurable) t hA hq (hu t) (hv t)

/-- The lower-output kernels of the two signed equations are absolutely
integrable, by isolating the lower output in the pointwise signed equation. -/
theorem integrable_high_cross_joint_schwartz_lower_kernels
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f b p : ℝ → Space → Space → ℂ} {Lu Lv : ℝ → Space → ℂ}
    (U V : 𝓢(ℝ × Space, ℂ)) (t : ℝ) {A F B P : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) ν)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hfm : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2))
    (hbm : Measurable (fun p : ℝ × Space × Space ↦ b p.1 p.2.1 p.2.2))
    (hpm : Measurable (fun s : ℝ × Space × Space ↦ p s.1 s.2.1 s.2.2))
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hq : ∀ z x, ‖q t z x‖ ≤ A * J x) (hf : ∀ z x, ‖f t z x‖ ≤ F * J x)
    (hb : ∀ z x, ‖b t z x‖ ≤ B * J x) (hp : ∀ z x, ‖p t z x‖ ≤ P * J x) :
    let u := fun x : Space ↦ U (t, x)
    let v := fun x : Space ↦ V (t, x)
    (∀ x, HasDerivAt (fun r ↦ U (r, x))
      (highCrossRadianRate ν (f t) (b t) (p t) true u v (Lu t) x) t) →
    (∀ x, HasDerivAt (fun r ↦ V (r, x))
      (highCrossRadianRate ν (f t) (b t) (p t) false v u (Lv t) x) t) →
    Integrable (highCrossWeylKernel (q t) (Lu t) v) (μ.prod volume) ∧
    Integrable (highCrossWeylKernel (q t) u (Lv t)) (μ.prod volume) := by
  intro u v hud hvd
  have hμ₁ : Integrable (fun z : Space ↦ (W) z) μ := by
    simpa only [pow_one] using integrable_cross_shift_moment (d := 1) (by decide) hμ
  obtain ⟨h₁f, h₂f, _⟩ := integrable_high_cross_joint_schwartz_generator_kernels
    U V U V t hμ hν hqm hfm hA hF hq hf
  obtain ⟨h₁b, h₂b, _⟩ := integrable_high_cross_joint_schwartz_generator_kernels
    U V U V t hμ hν hqm hbm hA hB hq hb
  obtain ⟨h₁p, h₂p, _⟩ := integrable_high_cross_joint_schwartz_generator_kernels
    U V (U + V) (U + V) t hμ hν hqm hpm hA hP hq hp
  have h₁d := integrable_high_cross_joint_schwartz_kernel
    (highCrossSchwartzTimeDerivative U) V t hμ₁ hA hqm hq
  have h₂d := integrable_high_cross_joint_schwartz_kernel
    U (highCrossSchwartzTimeDerivative V) t hμ₁ hA hqm hq
  constructor
  · refine ((h₁d.sub ((h₁f.add h₁p).const_mul Complex.I)).add (h₁b.const_mul Complex.I)).congr
      (.of_forall fun z ↦ ?_)
    have he := (hasDerivAt_high_cross_schwartz_slice U t (z.2 - z.1)).unique
      (hud (z.2 - z.1))
    simp only [Pi.add_apply, Pi.sub_apply, highCrossWeylKernel, he, highCrossRadianRate,
      ite_true, add_apply, u, v]
    ring
  · refine ((h₂d.sub ((h₂f.add h₂p).const_mul Complex.I)).sub (h₂b.const_mul Complex.I)).congr
      (.of_forall fun z ↦ ?_)
    have he := (hasDerivAt_high_cross_schwartz_slice V t z.2).unique (hvd z.2)
    have hswap : (fun x ↦ v x + u x) = (fun x ↦ u x + v x) :=
      funext fun _ ↦ add_comm _ _
    simp only [Pi.add_apply, Pi.sub_apply, highCrossWeylKernel, he, highCrossRadianRate,
      Bool.false_eq_true, ite_false, hswap, add_apply, u, v, map_add, map_sub,
      map_mul, map_neg, Complex.conj_I]
    ring


/-- For spatially constant exterior symbols with compact perturbations, the
weighted shift synthesis recovers the physical generator in every covector. -/
theorem weylShiftSymbol_high_cross_radian_generator
    {K : Set Space} (hK : IsCompact K) (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space → Space → ℝ) (B : Space → Space) (ext : Space → ℝ) (B₀ : Space)
    (i : Fin 3) (y ξ : Space)
    (hext : ∀ x ∉ K, (∀ η, lam x η = ext η) ∧ B x = B₀)
    (hs : ContDiff ℝ 8 (fun x ↦ highCrossRadianGeneratorSymbol χ H V lam B i x ξ)) :
    weylShiftSymbol highSignedShiftMeasure
        (highCrossRadianGeneratorAmplitude χ H V lam B ext B₀ i) y ξ =
      highCrossRadianGeneratorSymbol χ H V lam B i y ξ := by
  let S := highCrossRadianGeneratorSymbol χ H V lam B i
  let E := highCrossRadianGeneratorSymbol χ H V (fun _ ↦ ext) (fun _ ↦ B₀) i 0
  have hsub : ContDiff ℝ 8 (fun x ↦ S x ξ - E ξ) := hs.sub contDiff_const
  have hc : HasCompactSupport (fun x ↦ S x ξ - E ξ) := by
    apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hn
    obtain ⟨hl, hb⟩ := hext x hn
    exact hx (by simp only [S, E, highCrossRadianGeneratorSymbol, hl ξ, hb, sub_self])
  exact (weylShiftSymbol_highSignedShiftAmplitude (a := fun x η ↦ S x η - E η)
    E y ξ hsub hc).2.trans (by abel)

/-- All spatial integrability and differentiation premises for the high mixed
limit follow from the joint Schwartz rows and the signed pointwise equations.
The lower outputs enter through those equations. -/
theorem high_cross_radian_joint_schwartz_premises
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q qt : ℝ → Space → Space → ℂ} {g : Fin 3 → ℝ → Space → Space → ℂ}
    {Lu Lv : ℝ → Space → ℂ} (U V : 𝓢(ℝ × Space, ℂ)) (t : ℝ) {s : Set ℝ} {A G : ℝ}
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) ν)
    (hs : s ∈ 𝓝 t) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    (hgm : ∀ i, Measurable (fun p : ℝ × Space × Space ↦ g i p.1 p.2.1 p.2.2))
    (hqb : ∀ r ∈ s, ∀ z x, ‖q r z x‖ ≤ A * J x)
    (hqtb : ∀ r ∈ s, ∀ z x, ‖qt r z x‖ ≤ A * J x)
    (hgb : ∀ i z x, ‖g i t z x‖ ≤ G * J x)
    (hq : ∀ z ξ, ∀ r ∈ s, HasDerivAt (fun a ↦ q a z ξ) (qt r z ξ) r) :
    let u (r : ℝ) (x : Space) := U (r, x)
    let v (r : ℝ) (x : Space) := V (r, x)
    let ut r := highCrossRadianRate ν (g 0 r) (g 1 r) (g 2 r) true (u r) (v r) (Lu r)
    let vt r := highCrossRadianRate ν (g 0 r) (g 1 r) (g 2 r) false (v r) (u r) (Lv r)
    let left (i : Fin 3) (x : Space) := if i = 2 then u t x + v t x else u t x
    let right (i : Fin 3) (x : Space) := if i = 2 then u t x + v t x else v t x
    (∀ x, ∀ r ∈ s, HasDerivAt (fun a ↦ u a x) (ut r x) r) →
    (∀ x, ∀ r ∈ s, HasDerivAt (fun a ↦ v a x) (vt r x) r) →
    Integrable (highCrossWeylKernel (qt t) (u t) (v t)) (μ.prod volume) ∧
    Integrable (highCrossWeylKernel (q t) (Lu t) (v t)) (μ.prod volume) ∧
    Integrable (highCrossWeylKernel (q t) (u t) (Lv t)) (μ.prod volume) ∧
    (∀ i,
      Integrable (highCrossWeylKernel (q t) (weylFourierOp ν (g i t) (left i)) (v t))
        (μ.prod volume) ∧
      Integrable (highCrossWeylKernel (q t) (u t) (weylFourierOp ν (g i t) (right i)))
        (μ.prod volume) ∧
      Integrable (highCrossWeylKernel (g i t) (weylFourierOp μ (q t) (u t)) (right i))
        (ν.prod volume)) ∧
    HasDerivAt (fun r ↦ highCrossWeylPairing μ (q r) (u r) (v r))
      (highCrossWeylPairing μ (qt t) (u t) (v t) +
        highCrossWeylPairing μ (q t) (ut t) (v t) +
        highCrossWeylPairing μ (q t) (u t) (vt t)) t := by
  intro u v ut vt left right hud hvd
  have hts := mem_of_mem_nhds hs
  have hμ₁ : Integrable (fun z : Space ↦ (W) z) μ := by
    simpa only [pow_one] using integrable_cross_shift_moment (d := 1) (by decide) hμ
  obtain ⟨hLu, hLv⟩ := integrable_high_cross_joint_schwartz_lower_kernels
    (Lu := Lu) (Lv := Lv) U V t hμ hν hqm (hgm 0) (hgm 1) (hgm 2)
      hA hG hG hG (hqb t hts) (hgb 0) (hgb 1) (hgb 2)
      (fun x ↦ hud x t hts) (fun x ↦ hvd x t hts)
  refine ⟨integrable_high_cross_joint_schwartz_kernel U V t hμ₁ hA hqtm (hqtb t hts),
    hLu, hLv, ?_, hasDerivAt_high_cross_radian_joint_schwartz U V hμ₁ hs hA
      hqm hqtm hqb hqtb hq hud hvd⟩
  intro i
  by_cases hi : i = 2
  · simpa only [left, right, hi, ite_true, add_apply, u, v] using
      integrable_high_cross_joint_schwartz_generator_kernels U V (U + V) (U + V)
        t hμ hν hqm (hgm i) hA hG (hqb t hts) (hgb i)
  · simpa only [left, right, ite_eq_right hi, u, v] using
      integrable_high_cross_joint_schwartz_generator_kernels U V U V
        t hμ hν hqm (hgm i) hA hG (hqb t hts) (hgb i)


/-- A joint Schwartz field restricts at fixed time to a Schwartz covector
profile that can be passed to the high mixed limit. -/
noncomputable def highCrossSchwartzSlice (U : 𝓢(ℝ × Space, ℂ)) (t : ℝ) : 𝓢(Space, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : Space ↦ (t, x))
    (by
      have he : (fun x : Space ↦ (t, x)) =
          (fun _ : Space ↦ (t, (0 : Space))) +
            (ContinuousLinearMap.inr ℝ ℝ Space : Space → ℝ × Space) := by
        ext x <;> simp
      rw [he]
      exact (Function.HasTemperateGrowth.const _).add
        (ContinuousLinearMap.inr ℝ ℝ Space).hasTemperateGrowth)
    (K := 1) (by
      intro x y
      simpa only [ENNReal.coe_one, one_mul, Prod.edist_eq, edist_self, zero_max] using
        (le_rfl : edist x y ≤ edist x y)) U

/-- Evaluation of the covector slice agrees with evaluation of the joint field. -/
theorem high_cross_schwartz_slice_apply (U : 𝓢(ℝ × Space, ℂ)) (t : ℝ) (x : Space) :
    highCrossSchwartzSlice U t x = U (t, x) := by
  unfold highCrossSchwartzSlice
  exact congrFun (SchwartzMap.compCLMOfAntilipschitz_apply ℂ _ _ U) x

/-- A uniform order-one generator bound on a compact time set controls the
time integral of the pairing after the generator has moved to the other slot. -/
theorem integrable_high_cross_moved_joint_schwartz_generator_pairing
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {q g : ℝ → Space → Space → ℂ}
    (U Y : 𝓢(ℝ × Space, ℂ)) {K : Set ℝ} {A G : ℝ}
    (hK : IsCompact K) (hY : ∀ t ∉ K, ∀ x, Y (t, x) = 0)
    (hμ : Integrable (fun z : Space ↦ (W) z ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (W) z) ν)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgm : Measurable (fun p : ℝ × Space × Space ↦ g p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hq : ∀ t ∈ K, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hg : ∀ t ∈ K, ∀ z x, ‖g t z x‖ ≤ G * J x) :
    Integrable (fun t ↦ highCrossWeylPairing ν (g t)
      (weylFourierOp μ (q t) (fun x ↦ U (t, x))) (fun x ↦ Y (t, x))) := by
  obtain ⟨_, _, hu⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U 2
  obtain ⟨_, _, hy⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le Y 5
  let w t := weylFourierOp μ (q t) (fun x ↦ U (t, x))
  have hm : Measurable (fun p : ℝ × Space ↦ w p.1 p.2) :=
    measurable_high_cross_weylFourierOp (u := fun t x ↦ U (t, x)) hqm U.continuous.measurable
  have hW (t : ℝ) (ht : t ∈ K) (x : Space) :=
    japaneseBracket_pow_norm_cross_weylFourierOp_le (d := 1)
      (integrable_cross_shift_moment (d := 2) (by decide) hμ) hA (hq t ht) (hu t) x
  exact integrable_high_cross_pairing_of_weighted (u := w) (v := fun t x ↦ Y (t, x))
    hK (fun t ht ↦ cross_pairing_zero_right ν _ _ _ (hY t ht)) hν
    (measurable_high_cross_kernel (u := w) (v := fun t x ↦ Y (t, x))
      hgm hm Y.continuous.measurable) hG hg
    (fun t ht x ↦ by simpa only [pow_one] using hW t ht x)
    (fun t _ ↦ hy t)


/-- The zero shift of the normalized amplitude is the actual exterior symbol. -/
theorem high_cross_radian_generator_amplitude_zero (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space → Space → ℝ) (B : Space → Space) (ext : Space → ℝ) (B₀ : Space)
    (i : Fin 3) (ξ : Space) :
    highCrossRadianGeneratorAmplitude χ H V lam B ext B₀ i 0 ξ =
      highCrossRadianGeneratorSymbol χ H V (fun _ ↦ ext) (fun _ ↦ B₀) i 0 ξ := by
  simp [highCrossRadianGeneratorAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
    japaneseBracket]

/-- The signed amplitudes are jointly measurable for measurable physical
perturbations and exterior symbols. -/
theorem measurable_high_cross_signed_shift_amplitude
    {E : ℝ → Space → ℂ} {a : ℝ → Space → Space → ℂ}
    (hE : Measurable (fun p : ℝ × Space ↦ E p.1 p.2))
    (ha : Measurable (fun p : ℝ × Space × Space ↦ a p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ highSignedShiftAmplitude (E p.1) (a p.1) p.2.1 p.2.2) := by
  classical
  let k (p : ℝ × Space × Space) := (2 * Real.pi : ℝ)⁻¹ • p.2.1
  have hk : Measurable k := (measurable_fst.comp measurable_snd).fun_const_smul _
  have hphase : Continuous (fun p : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ p.1 p.2) * Complex.I)) := by fun_prop
  have hF : Measurable (fun p : (ℝ × Space × Space) × Space ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ p.2 (k p.1)) * Complex.I) •
        a p.1.1 p.2 p.1.2.2) :=
    (hphase.measurable.comp (measurable_snd.prodMk (hk.comp measurable_fst))).smul
      (ha.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hm : Measurable (fun p : ℝ × Space × Space ↦
      windowSpatialFourier (a p.1) (k p) p.2.2) := by
    simp only [windowSpatialFourier, Real.fourier_eq']
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hz : MeasurableSet {p : ℝ × Space × Space | p.2.1 = 0} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  exact ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const 12).comp
    (measurable_fst.comp measurable_snd)).smul
    ((hE.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).ite hz hm)

/-- Compact temporal support is preserved when signed Fourier profiles are
regarded as families of covector slices. -/
theorem hasCompactSupport_high_cross_signed_fourier_test_slices
    {w₁ w₂ : ℝ × Space → ℂ} (hc₁ : HasCompactSupport w₁) (hs₁ : ContDiff ℝ ∞ w₁)
    (hc₂ : HasCompactSupport w₂) (hs₂ : ContDiff ℝ ∞ w₂) (positive : Bool) :
    HasCompactSupport (fun t x ↦ highCrossSignedFourierTest hc₁ hs₁ hc₂ hs₂ positive (t, x)) := by
  obtain ⟨K, hK, h⟩ := high_cross_signed_fourier_test_time_support hc₁ hs₁ hc₂ hs₂
  apply hK.of_isClosed_subset isClosed_closure
  refine closure_minimal (fun t ht ↦ ?_) hK.isClosed
  by_contra hn
  exact ht (funext fun x ↦ h t hn x positive)


/-- The signed shift measure is reflection invariant, including the atom. -/
theorem high_signed_shift_measure_map_neg :
    highSignedShiftMeasure.map (fun z : Space ↦ -z) = highSignedShiftMeasure := by
  let e := MeasurableEquiv.neg Space
  have hm : radianShiftMeasure.map (fun z : Space ↦ -z) = radianShiftMeasure := by
    unfold radianShiftMeasure
    have hs : Measurable (fun z : Space ↦ (2 * Real.pi : ℝ) • z) := by fun_prop
    rw [Measure.map_map measurable_neg hs]
    have he : Neg.neg ∘ (fun z : Space ↦ (2 * Real.pi : ℝ) • z) =
        (fun z : Space ↦ (2 * Real.pi : ℝ) • z) ∘ Neg.neg :=
      funext fun z ↦ (smul_neg _ z).symm
    rw [he, ← Measure.map_map hs measurable_neg, (Measure.measurePreserving_neg
      (volume : Measure Space)).map_eq]
  have hden : (radianShiftMeasure.withDensity (fun z ↦ signedShiftWeight z)).map e =
      radianShiftMeasure.withDensity (fun z ↦ signedShiftWeight z) := by
    ext s hs
    let w (z : Space) : ℝ≥0∞ := signedShiftWeight z
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage e.measurable),
      ← lintegral_indicator hs]
    change (∫⁻ z, (e ⁻¹' s).indicator w z ∂radianShiftMeasure) =
      ∫⁻ z, s.indicator w z ∂radianShiftMeasure
    calc
      _ = ∫⁻ z, s.indicator w (e z) ∂radianShiftMeasure := by
        apply lintegral_congr
        intro z
        by_cases hz : e z ∈ s
        · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ e ⁻¹' s from hz)]
          change (signedShiftWeight z : ℝ≥0∞) = (signedShiftWeight (-z) : ℝ≥0∞)
          simp only [signedShiftWeight, japaneseBracket_neg]
        · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ e ⁻¹' s from hz)]
      _ = ∫⁻ z, s.indicator w z ∂radianShiftMeasure.map e := (lintegral_map_equiv _ e).symm
      _ = _ := by rw [show radianShiftMeasure.map e = radianShiftMeasure from hm]
  change highSignedShiftMeasure.map e = highSignedShiftMeasure
  rw [highSignedShiftMeasure, Measure.map_add _ _ e.measurable, Measure.map_dirac' e.measurable,
    hden, show e (0 : Space) = 0 from neg_zero]

end NLW

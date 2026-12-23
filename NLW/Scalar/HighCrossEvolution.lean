module

public import NLW.Scalar.HighCrossWeyl

import Mathlib.Tactic.Ring

/-! # Mixed pairings for the radian Fourier evolution -/

public section

namespace NLW

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology ContDiff

private theorem integrable_shift_pair_kernel
    {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    {σ : Measure P} {m : Measure X} [SFinite σ] [SFinite m]
    {S : P → X → X} {a : P → X → ℂ} {A : P → ℝ} {u v : X → ℂ}
    (hS : Measurable (Function.uncurry S)) (hpres : ∀ z, MeasurePreserving (S z) m m)
    (ha : Measurable (Function.uncurry a)) (hA : Integrable A σ) (hA₀ : ∀ z, 0 ≤ A z)
    (hb : ∀ z x, ‖a z x‖ ≤ A z)
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 m) (hv₂ : MemLp v 2 m) :
    Integrable (fun p : P × X ↦ a p.1 p.2 * (u (S p.1 p.2) * conj (v p.2))) (σ.prod m) := by
  let F (p : P × X) := a p.1 p.2 * (u (S p.1 p.2) * conj (v p.2))
  have hF : Measurable F := ha.mul ((hu.comp hS).mul
    (Complex.continuous_conj.measurable.comp (hv.comp measurable_snd)))
  have hv' : MemLp (fun x ↦ conj (v x)) 2 m :=
    hv₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv₂.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hUi (z : P) : MemLp (fun x ↦ u (S z x)) 2 m := hu₂.comp_measurePreserving (hpres z)
  have hN (z : P) :
      (∫ x, ‖u (S z x)‖ * ‖v x‖ ∂m) ≤ lpNorm u 2 m * lpNorm v 2 m := by
    have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (ht.symm ▸ hUi z) (ht.symm ▸ hv₂)
    have hnorm : lpNorm (fun x ↦ u (S z x)) 2 m = lpNorm u 2 m := by
      simp only [← toReal_eLpNorm]
      exact congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving hu₂.aestronglyMeasurable (hpres z))
    rw [← hnorm]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hUi z).aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hv₂.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, one_div] using h
  have hdom (z : P) (x : X) : ‖F (z, x)‖ ≤ A z * (‖u (S z x)‖ * ‖v x‖) := by
    simp only [F, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb z x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hp (z : P) : Integrable (fun x ↦ ‖u (S z x)‖ * ‖v x‖) m := by
    simpa only [Pi.mul_apply, norm_mul, Complex.norm_conj] using ((hUi z).integrable_mul (q := 2) hv').norm
  have hi (z : P) : Integrable (fun x ↦ F (z, x)) m :=
    ((hp z).const_mul _).mono' (hF.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (hdom z))
  apply (integrable_prod_iff hF.aestronglyMeasurable).2
  refine ⟨.of_forall hi, (hA.mul_const (lpNorm u 2 m * lpNorm v 2 m)).mono'
    hF.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun z ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    _ ≤ ∫ x, A z * (‖u (S z x)‖ * ‖v x‖) ∂m :=
      integral_mono (hi z).norm ((hp z).const_mul _) (hdom z)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hN z) (hA₀ z)


private noncomputable def crossShiftPair {P : Type*} [MeasurableSpace P]
    (σ : Measure P) (s : P → Space) (a : P → Space → ℂ) (u v : Space → ℂ) : ℂ :=
  ∫ x, (∫ z, a z (x - (1 / 2 : ℝ) • s z) * u (x - s z) ∂σ) * conj (v x)

private theorem crossShiftPair_time_integral {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {τ : Measure ℝ} [SFinite τ]
    {s : P → Space} {a : ℝ → P → Space → ℂ} {A : P → ℝ} {u v : ℝ × Space → ℂ}
    (hs : Measurable s) (ha : Measurable (fun p : ℝ × P × Space ↦ a p.1 p.2.1 p.2.2))
    (hA : Integrable A σ) (hA₀ : ∀ z, 0 ≤ A z) (hb : ∀ t z x, ‖a t z x‖ ≤ A z)
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 (τ.prod volume))
    (hv₂ : MemLp v 2 (τ.prod volume)) :
    let F (p : ℝ × Space) := (∫ z, a p.1 z (p.2 - (1 / 2 : ℝ) • s z) *
      u (p.1, p.2 - s z) ∂σ) * conj (v p)
    Integrable (fun t ↦ crossShiftPair σ s (a t) (fun x ↦ u (t, x)) (fun x ↦ v (t, x))) τ ∧
    (∫ p, F p ∂(τ.prod volume)) =
      ∫ t, crossShiftPair σ s (a t) (fun x ↦ u (t, x)) (fun x ↦ v (t, x)) ∂τ := by
  have hS : Measurable (fun p : P × (ℝ × Space) ↦ (p.2.1, p.2.2 - s p.1)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).sub (hs.comp measurable_fst))
  have hpres (z : P) :
      MeasurePreserving (fun p : ℝ × Space ↦ (p.1, p.2 - s z))
        (τ.prod volume) (τ.prod volume) :=
    (MeasurePreserving.id τ).prod (measurePreserving_sub_right volume (s z))
  have hmid : Measurable (fun p : P × (ℝ × Space) ↦
      (p.2.1, p.1, p.2.2 - (1 / 2 : ℝ) • s p.1)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).sub ((hs.comp measurable_fst).fun_const_smul _)))
  have hi := integrable_shift_pair_kernel (a := fun z (p : ℝ × Space) ↦ a p.1 z (p.2 - (1 / 2 : ℝ) • s z)) (S := fun z (p : ℝ × Space) ↦ (p.1, p.2 - s z)) hS hpres (ha.comp hmid) hA hA₀
    (fun z p ↦ hb p.1 z _) hu hv hu₂ hv₂
  have hF := hi.integral_prod_right
  simp only [← mul_assoc, integral_mul_const] at hF
  exact ⟨hF.integral_prod_left, integral_prod _ hF⟩

private theorem norm_cross_compose_sub_product_le {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1) (C : ℝ) (hC : 0 ≤ C)
    (h₁ : hq.C₁ * hf.C₀ ≤ C) (h₀ : hq.C₀ * hf.C₁ ≤ C)
    (h₂ : (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4 ≤ C)
    (z w x : Space) :
    let W := (2 * japaneseBracket z) ^ (6 : ℕ) * (2 * japaneseBracket w) ^ (6 : ℕ)
    ‖weylComposeAmplitude q f z w x - q z x * f w x‖ ≤
      (2 * C * W) * japaneseBracket x ^ (-1 : ℝ) ∧
    ‖weylComposeAmplitude f q w z x - q z x * f w x‖ ≤
      (2 * C * W) * japaneseBracket x ^ (-1 : ℝ) := by
  let Z := 2 * japaneseBracket z
  let U := 2 * japaneseBracket w
  let W := Z ^ (6 : ℕ) * U ^ (6 : ℕ)
  let J := japaneseBracket x
  have hz : 1 ≤ Z := by dsimp [Z]; linarith only [one_le_japaneseBracket z]
  have hw : 1 ≤ U := by dsimp [U]; linarith only [one_le_japaneseBracket w]
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (zero_le_one.trans hz) _) (pow_nonneg (zero_le_one.trans hw) _)
  have hzw : ‖w‖ + ‖z‖ ≤ W := by
    have hsum : ‖w‖ + ‖z‖ ≤ Z * U := by
      have hz' := one_le_japaneseBracket z
      have hw' := one_le_japaneseBracket w
      calc
        _ ≤ japaneseBracket w + japaneseBracket z :=
          add_le_add (norm_le_japaneseBracket _) (norm_le_japaneseBracket _)
        _ ≤ _ := by
          dsimp only [Z, U]
          nlinarith only [hz', hw', mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hw')]
    exact hsum.trans (mul_le_mul (le_self_pow₀ hz (by decide))
      (le_self_pow₀ hw (by decide)) (zero_le_one.trans hw)
      (pow_nonneg (zero_le_one.trans hz) _))
  have hj : 0 ≤ J ^ (-1 : ℝ) := Real.rpow_nonneg (japaneseBracket_pos x).le _
  have hc : ‖weylShiftCorrection (q z) (f w) x z w‖ ≤ (C * W) * J ^ (-1 : ℝ) := by
    apply (norm_high_cross_first_correction_le hq hf z w x).trans
    apply mul_le_mul_of_nonneg_right _ hj
    have hh := add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w))
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg z))
    rw [← mul_add] at hh
    exact (div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hzw hC))
      (by norm_num)).trans (div_le_self (mul_nonneg hC hW) (by norm_num))
  have hr {e : ℂ} {b : ℝ} (he : ‖e‖ ≤ b * W * J ^ (-2 : ℝ)) (hb : b ≤ C) :
      ‖e‖ ≤ (C * W) * J ^ (-1 : ℝ) :=
    he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hW)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by norm_num))
        (mul_nonneg hC hW)))
  have hr₁ := norm_weyl_pair_remainder_amplitude_le hq hf (by norm_num) (by norm_num) (z, w) x
  have hr₂ := norm_weyl_pair_remainder_amplitude_le hf hq (by norm_num) (by norm_num) (w, z) x
  rw [show (-1 : ℝ) + 1 - 2 = -2 by norm_num] at hr₁
  rw [show (1 : ℝ) + (-1) - 2 = -2 by norm_num] at hr₂
  have h₂' : (hf.C₂ * hq.C₀ + hf.C₀ * hq.C₂) / 8 + hf.C₁ * hq.C₁ / 4 ≤ C :=
    (le_of_eq (by ring)).trans h₂
  have finish (e d : ℂ) (he : ‖e‖ ≤ (C * W) * J ^ (-1 : ℝ))
      (hd : ‖d‖ ≤ (C * W) * J ^ (-1 : ℝ)) :
      ‖e + d‖ ≤ (2 * C * W) * J ^ (-1 : ℝ) :=
    (norm_add_le _ _).trans ((add_le_add he hd).trans_eq (by ring))
  constructor
  · convert finish _ _ (hr hr₁ h₂) hc using 2
    simp only [weylPairRemainderAmplitude, weylPairTaylorAmplitude, sub_add_eq_sub_sub]
    abel
  · have hc' : ‖weylShiftCorrection (f w) (q z) x w z‖ ≤ (C * W) * J ^ (-1 : ℝ) := by
      rw [weyl_shift_correction_swap (q z) (f w) x z w, norm_neg]
      exact hc
    have hr₂' : ‖weylPairRemainderAmplitude f q (w, z) x‖ ≤
        ((hf.C₂ * hq.C₀ + hf.C₀ * hq.C₂) / 8 + hf.C₁ * hq.C₁ / 4) * W * J ^ (-2 : ℝ) := by
      simpa only [W, Z, U, mul_comm (U ^ (6 : ℕ))] using hr₂
    convert finish _ _ (hr hr₂' h₂') hc' using 2
    simp only [weylPairRemainderAmplitude, weylPairTaylorAmplitude, sub_add_eq_sub_sub,
      mul_comm (f w x) (q z x)]
    abel


private theorem integrable_cross_shift_kernel
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {s : P → Space} {a : P → Space → ℂ} {A : P → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a)) (hA : Integrable A σ)
    (hb : ∀ z x, ‖a z x‖ ≤ A z) (u v : SchwartzMap Space ℂ) :
    Integrable (fun p : P × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (u (p.2 - s p.1) * star (v p.2))) (σ.prod volume) := by
  have hS := measurable_snd.sub (hs.comp (measurable_fst : Measurable (Prod.fst : P × Space → P)))
  exact integrable_shift_pair_kernel
    (a := fun z (x : Space) ↦ a z (x - (1 / 2 : ℝ) • s z))
    (S := fun z (x : Space) ↦ x - s z) hS (fun z ↦ measurePreserving_sub_right volume (s z))
    (ha.comp (measurable_fst.prodMk (measurable_snd.sub ((hs.comp measurable_fst).fun_const_smul _))))
    hA (fun z ↦ (norm_nonneg _).trans (hb z 0)) (fun z x ↦ hb z _)
    u.continuous.measurable v.continuous.measurable (u.memLp 2 (by norm_num) volume)
    (v.memLp 2 (by norm_num) volume)

private theorem crossShiftPair_eq_integral {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} {a : P → Space → ℂ} {u v : Space → ℂ}
    (hi : Integrable (fun p : P × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (u (p.2 - s p.1) * conj (v p.2))) (σ.prod volume)) :
    crossShiftPair σ s a u v =
      ∫ p : P × Space, a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
        (u (p.2 - s p.1) * conj (v p.2)) ∂(σ.prod volume) := by
  rw [integral_prod_symm _ hi]
  simp only [crossShiftPair, ← mul_assoc, integral_mul_const]

private theorem measurable_cross_compose {q f : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      weylComposeAmplitude (q p.1) (f p.1) p.2.1.1 p.2.1.2 p.2.2) ∧
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      q p.1 p.2.1.1 p.2.2 * f p.1 p.2.1.2 p.2.2) := by
  unfold weylComposeAmplitude
  constructor
  · exact (hq.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
      (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) by fun_prop)).mul
      (hf.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
        (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) by fun_prop))
  · exact (hq.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
      (p.1, p.2.1.1, p.2.2)) by fun_prop)).mul
      (hf.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
        (p.1, p.2.1.2, p.2.2)) by fun_prop))

private theorem cross_ordered_compose_eq
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {C D B : ℝ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hgq : ∀ z x, ‖q z x‖ ≤ C)
    (hgf : ∀ z x, ‖f z x‖ ≤ D * (1 + ‖z‖ + ‖x‖))
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (hν : Integrable (fun z : Space ↦ 1 + ‖z‖) ν)
    (hu : Measurable u) (hub : ∀ x, ‖u x‖ ≤ B) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f u) x =
      weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) u x ∧
    weylFourierOp ν f (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude f q p.2 p.1 y) u x := by
  have hC := (norm_nonneg _).trans (hgq 0 0)
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hgf 0 0)
  have hq' (z y : Space) : ‖q z y‖ ≤ C * (1 + ‖z‖ + ‖y‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hgq z y
  have hf' (z y : Space) : ‖f z y‖ ≤ D * (1 + ‖z‖ + ‖y‖) ^ (1 : ℕ) := by
    simpa only [pow_one] using hgf z y
  constructor
  · exact weyl_fourier_op_comp hq hf hu hC hD hq' hf' hub
      (by simpa only [zero_add, pow_one] using hμ) (by simpa only [pow_one] using hν) x
  · rw [weyl_fourier_op_comp hf hq hu hD hC hf' hq' hub
      (by simpa only [add_zero, pow_one] using hν)
      (by simpa only [pow_zero] using integrable_const (μ := μ) (1 : ℝ)) x]
    rw [← integral_prod_swap]
    simp only [weylPairIntegral, Prod.fst_swap, Prod.snd_swap, add_comm (Prod.snd _) (Prod.fst _)]


private theorem tendsto_crossShiftPair_of_order_neg_one
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {s : P → Space} {a : ℕ → ℝ → P → Space → ℂ} {A : P → ℝ}
    {u v : ℕ → ℝ × Space → ℂ} {M : ℝ}
    (hs : Measurable s) (hAm : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hAi : Integrable A σ) (hAi' : Integrable (fun z ↦ A z * (2 * japaneseBracket (s z))) σ)
    (ha : ∀ n, Measurable (fun p : ℝ × P × Space ↦ a n p.1 p.2.1 p.2.2))
    (hb : ∀ n t z x, ‖a n t z x‖ ≤ A z * japaneseBracket x ^ (-1 : ℝ))
    (hu : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) u)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hub : ∀ n t, ∃ D : ℝ, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 ((volume : Measure ℝ).prod volume))
    (hM : ∀ n, lpNorm (v n) 2 ((volume : Measure ℝ).prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ t, crossShiftPair σ s (a n t)
      (fun x ↦ u n (t, x)) (fun x ↦ v n (t, x))) atTop (𝓝 0) := by
  apply (tendsto_integral_high_cross_parametric_order_neg_one hs hAm hA₀ hAi hAi' ha hb
    hu hum hub hv hM).congr
  intro n
  exact (crossShiftPair_time_integral hs (ha n) hAi hA₀ (fun t z x ↦
    (hb n t z x).trans (mul_le_of_le_one_right (hA₀ z)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num))))
    (hum n) (hvm n) (hu.1 n) (hv n)).2

/-- The error after subtracting the common midpoint product from an ordered
composition. The reverse order retains the same indexing of the two shifts. -/
@[expose] noncomputable def highCrossCompositionError (reverse : Bool)
    (q f : Space → Space → ℂ) (p : Space × Space) (x : Space) : ℂ :=
  (if reverse then weylComposeAmplitude f q p.2 p.1 x
    else weylComposeAmplitude q f p.1 p.2 x) - q p.1 x * f p.2 x

private theorem high_cross_comp_error_measurable (reverse : Bool)
    {q f : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      highCrossCompositionError reverse (q p.1) (f p.1) p.2.1 p.2.2) := by
  obtain ⟨hfor, hmul⟩ := measurable_cross_compose hq hf
  have hrev := (measurable_cross_compose hf hq).1.comp
    (show Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.swap, p.2.2)) from
      measurable_fst.prodMk ((measurable_swap.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  cases reverse
  · exact hfor.sub hmul
  · exact hrev.sub hmul

/-- Both ordered compositions of the quotient test and an order-one
coefficient differ from their common product by an error that vanishes in
the time-integrated mixed pairing. The estimate uses a seventh moment of the
two shift measures and uniform bounds on the coefficient jets. -/
theorem tendsto_integral_high_cross_composition_error
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (reverse : Bool)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (h₁ : ∀ n t, (hq n t).C₁ * (hf n t).C₀ ≤ C)
    (h₀ : ∀ n t, (hq n t).C₀ * (hf n t).C₁ ≤ C)
    (h₂ : ∀ n t, ((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
      (hq n t).C₁ * (hf n t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) ν)
    (hu : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) u)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hub : ∀ n t, ∃ D : ℝ, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 ((volume : Measure ℝ).prod volume))
    (hM : ∀ n, lpNorm (v n) 2 ((volume : Measure ℝ).prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ t, ∫ x : Space, weylPairIntegral μ ν
      (highCrossCompositionError reverse (q n t) (f n t))
        (fun y ↦ u n (t, y)) x * conj (v n (t, x))) atTop (𝓝 0) := by
  let W (z : Space) := 2 * japaneseBracket z
  let A (p : Space × Space) := 2 * C * (W p.1 ^ (6 : ℕ) * W p.2 ^ (6 : ℕ))
  have hWm : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  have hW₁ (z : Space) : 1 ≤ W z := by dsimp [W]; linarith only [one_le_japaneseBracket z]
  have hAm : Measurable A := measurable_const.mul
    (((hWm.comp measurable_fst).pow_const _).mul ((hWm.comp measurable_snd).pow_const _))
  have hA₀ (p : Space × Space) : 0 ≤ A p := by dsimp only [A]; positivity
  have hsum (p : Space × Space) : W (p.1 + p.2) ≤ W p.1 * W p.2 := by
    have h := japaneseBracket_add_le_mul p.1 p.2
    dsimp only [W]
    nlinarith only [h]
  have hdom (p : Space × Space) :
      A p * W (p.1 + p.2) ≤ (2 * C) * (W p.1 ^ (7 : ℕ) * W p.2 ^ (7 : ℕ)) :=
    (mul_le_mul_of_nonneg_left (hsum p) (hA₀ p)).trans_eq (by dsimp only [A]; ring)
  have hi := (hμ.mul_prod hν).const_mul (2 * C)
  have hAi : Integrable A (μ.prod ν) := hi.mono' hAm.aestronglyMeasurable
    (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hA₀ p)]
      exact (le_mul_of_one_le_right (hA₀ p) (hW₁ _)).trans (hdom p))
  have hAi' : Integrable (fun p : Space × Space ↦ A p * W (p.1 + p.2)) (μ.prod ν) :=
    hi.mono' (hAm.mul (hWm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hA₀ p) (hW₀ _))]
        exact hdom p)
  have hb (n : ℕ) (t : ℝ) (p : Space × Space) (x : Space) :
      ‖highCrossCompositionError reverse (q n t) (f n t) p x‖ ≤
        A p * japaneseBracket x ^ (-1 : ℝ) := by
    have h := norm_cross_compose_sub_product_le (hq n t) (hf n t) C hC
      (h₁ n t) (h₀ n t) (h₂ n t) p.1 p.2 x
    cases reverse
    · exact h.1
    · exact h.2
  exact tendsto_crossShiftPair_of_order_neg_one (measurable_fst.add measurable_snd)
    hAm hA₀ hAi hAi' (fun n ↦ high_cross_comp_error_measurable reverse (hqm n) (hfm n)) hb
    hu hum hvm hub hv hM


private theorem crossShiftPair_add {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} {a b : P → Space → ℂ} {u v : Space → ℂ}
    (ha : Integrable (fun p : P × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (u (p.2 - s p.1) * conj (v p.2))) (σ.prod volume))
    (hb : Integrable (fun p : P × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (u (p.2 - s p.1) * conj (v p.2))) (σ.prod volume)) :
    crossShiftPair σ s (fun z x ↦ a z x + b z x) u v =
      crossShiftPair σ s a u v + crossShiftPair σ s b u v := by
  have hi : Integrable (fun p : P × Space ↦
      (a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) + b p.1 (p.2 - (1 / 2 : ℝ) • s p.1)) *
        (u (p.2 - s p.1) * conj (v p.2))) (σ.prod volume) := by
    apply (ha.add hb).congr
    exact .of_forall fun p ↦ (add_mul _ _ _).symm
  rw [crossShiftPair_eq_integral hi, crossShiftPair_eq_integral ha, crossShiftPair_eq_integral hb]
  simp only [add_mul]
  exact integral_add ha hb

private theorem norm_weylAmplitude_order_neg_one_le {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q (-1)) (z x : Space) : ‖q z x‖ ≤ hq.C₀ := by
  have hC : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq.norm_le z x))
    (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  exact (hq.norm_le z x).trans (mul_le_of_le_one_right hC
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num)))

private theorem norm_cross_product_le {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1) (z w x : Space) :
    ‖q z x * f w x‖ ≤ hq.C₀ * hf.C₀ := by
  have h := mul_le_mul (hq.norm_le z x) (hf.norm_le w x) (norm_nonneg _)
    ((norm_nonneg _).trans (hq.norm_le z x))
  rw [norm_mul]
  refine h.trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (japaneseBracket_pos x)]
  norm_num

private theorem cross_weyl_compose_split
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q (-1))
    (hf : WeylAmplitudeBounds f 1) {A : Space × Space → ℝ}
    (hA : Integrable A (μ.prod ν))
    (hE : ∀ r p x, ‖highCrossCompositionError r q f p x‖ ≤ A p)
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (hν : Integrable (fun z : Space ↦ 1 + ‖z‖) ν)
    (u v : SchwartzMap Space ℂ) (r : Bool) :
    (∫ x, (if r then weylFourierOp ν f (weylFourierOp μ q u) x
      else weylFourierOp μ q (weylFourierOp ν f u) x) * conj (v x)) =
      crossShiftPair (μ.prod ν) (fun p ↦ p.1 + p.2) (fun p x ↦ q p.1 x * f p.2 x) u v +
      crossShiftPair (μ.prod ν) (fun p ↦ p.1 + p.2) (highCrossCompositionError r q f) u v := by
  let s (p : Space × Space) := p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hqt : Measurable (fun p : ℝ × Space × Space ↦ q p.2.1 p.2.2) :=
    hq.measurable.comp measurable_snd
  have hft : Measurable (fun p : ℝ × Space × Space ↦ f p.2.1 p.2.2) :=
    hf.measurable.comp measurable_snd
  have hm : Measurable (Function.uncurry (highCrossCompositionError r q f)) :=
    (high_cross_comp_error_measurable r (q := fun _ ↦ q) (f := fun _ ↦ f) hqt hft).comp (measurable_const (a := (0 : ℝ)).prodMk measurable_id)
  have hp : Measurable (fun p : (Space × Space) × Space ↦ q p.1.1 p.2 * f p.1.2 p.2) :=
    (measurable_cross_compose (q := fun _ ↦ q) (f := fun _ ↦ f) hqt hft).2.comp (measurable_const (a := (0 : ℝ)).prodMk measurable_id)
  have hprod := integrable_cross_shift_kernel (a := fun (p : Space × Space) (x : Space) ↦ q p.1 x * f p.2 x) hs hp (integrable_const (μ := μ.prod ν) (hq.C₀ * hf.C₀))
    (fun p ↦ norm_cross_product_le hq hf p.1 p.2) u v
  have herr := integrable_cross_shift_kernel hs hm hA (hE r) u v
  have hF₀ : 0 ≤ hf.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hf.norm_le 0 0)) (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hF (z x : Space) : ‖f z x‖ ≤ hf.C₀ * (1 + ‖z‖ + ‖x‖) := by
    have hb := japaneseBracket_add_le (0 : Space) x
    simp only [zero_add, japaneseBracket, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_one] at hb
    have hx : japaneseBracket x ≤ 1 + ‖z‖ + ‖x‖ :=
      hb.trans (add_le_add (le_add_of_nonneg_right (norm_nonneg z)) le_rfl)
    exact (hf.norm_le z x).trans (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hx hF₀)
  have hc x := cross_ordered_compose_eq hq.measurable hf.measurable
    (norm_weylAmplitude_order_neg_one_le hq) hF hμ hν u.continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ u) x
  rw [← crossShiftPair_add hprod herr]
  unfold crossShiftPair
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  cases r
  · simp only [Bool.false_eq_true, ite_false, (hc x).1, weylPairIntegral,
      highCrossCompositionError, add_sub_cancel, s]
  · simp only [ite_true, (hc x).2, weylPairIntegral,
      highCrossCompositionError, add_sub_cancel, s]


private theorem cross_principal_pair_eq
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b : Space → Space → ℂ} {B : Space → ℝ}
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1)
    (hb : Measurable (Function.uncurry b)) (hB : Integrable B ρ)
    (hbound : ∀ z x, ‖b z x‖ ≤ B z)
    (heq : ∀ y x, weylPairShiftSymbol μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) y x =
      weylShiftSymbol ρ b y x) (u v : SchwartzMap Space ℂ) :
    crossShiftPair (μ.prod ν) (fun p ↦ p.1 + p.2) (fun p x ↦ q p.1 x * f p.2 x) u v =
      crossShiftPair ρ id b u v := by
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hp : Measurable (fun p : (Space × Space) × Space ↦ q p.1.1 p.2 * f p.1.2 p.2) :=
    (hq.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hprod := integrable_cross_shift_kernel (a := fun (p : Space × Space) (x : Space) ↦ q p.1 x * f p.2 x) hs hp (integrable_const (μ := μ.prod ν) (hq.C₀ * hf.C₀))
    (fun p ↦ norm_cross_product_le hq hf p.1 p.2) u v
  have hi := integrable_cross_shift_kernel measurable_id hb hB hbound u v
  have h₁ (ξ : Space) : Integrable (fun p : Space × Space ↦ q p.1 ξ * f p.2 ξ) (μ.prod ν) :=
    (integrable_const (hq.C₀ * hf.C₀)).mono'
      (hp.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun p ↦ norm_cross_product_le hq hf p.1 p.2 ξ)
  have h₂ (ξ : Space) : Integrable (fun z ↦ b z ξ) ρ :=
    hB.mono' (hb.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ hbound z ξ)
  exact integral_weyl_pairing_eq_of_radian_symbols_eq hs measurable_id h₁ h₂
    (fun ξ y ↦ heq y ξ) u v hprod hi

/-- Radian Fourier amplitude of the slow test multiplied by the principal
inverse-square potential coefficient. -/
@[expose] noncomputable def highCrossPotentialAmplitude
    (k : Space → Space → ℝ) (Q : Space → Space → ℂ) (V : ℝ) (z x : Space) : ℂ :=
  windowSpatialFourier (fun y ξ ↦ ((V / (2 * k y ξ ^ 2) : ℝ) : ℂ) * Q y ξ)
    ((2 * Real.pi : ℝ)⁻¹ • z) x

/-- The principal order-zero product with the cut-off potential is the
Fourier transform of the slow test times the inverse-square potential.
This pairing equality is valid for two distinct Schwartz fields. -/
theorem integral_high_cross_principal_potential_eq
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q p Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N V : ℝ}
    (hqB : WeylAmplitudeBounds q (-1)) (hpB : WeylAmplitudeBounds p 1)
    (hs : ∀ y x, Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = Q y x / (lam y x : ℂ))
    (hp : ∀ y x, eta * N ≤ k y x → weylShiftSymbol ν p y x =
      (lam y x : ℂ) * ((V / (2 * k y x ^ 2) : ℝ) : ℂ))
    (hk : ∀ x, ContDiff ℝ 8 (fun y ↦ k y x)) (hk₀ : ∀ y x, k y x ≠ 0)
    (hQ : ∀ x, ContDiff ℝ 8 (fun y ↦ Q y x))
    (hQs : ∀ x, HasCompactSupport (fun y ↦ Q y x))
    (u v : SchwartzMap Space ℂ) {A : Space → ℝ} (hA : Integrable A radianShiftMeasure) :
    let b := highCrossPotentialAmplitude k Q V
    Measurable (Function.uncurry b) → (∀ z x, ‖b z x‖ ≤ A z) →
    (∫ x, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * p z.2 ξ) u x * conj (v x)) =
      ∫ x, weylFourierOp radianShiftMeasure b u x * conj (v x) := by
  intro b hb hbound
  have : SigmaFinite radianShiftMeasure :=
    (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi : ℝ)
      (by positivity : 2 * Real.pi ≠ 0)).toMeasurableEquiv.sigmaFinite_map
  exact cross_principal_pair_eq hqB hpB hb hA hbound
    (high_cross_potential_product_symbol_eq hs hlam hq hp hk hk₀ hQ hQs) u v


/-- The radian Fourier rate of one free coordinate. The potential acts on
the sum of both coordinates, the drift has the same sign in both equations,
and the lower matrix and forcing act through their sum in the given row. -/
@[expose] noncomputable def highCrossRadianRate
    (ν : Measure Space) (f b p : Space → Space → ℂ)
    (positive : Bool) (u v L : Space → ℂ) (x : Space) : ℂ :=
  (if positive then Complex.I else -Complex.I) *
    (weylFourierOp ν f u x + weylFourierOp ν p (fun y ↦ u y + v y) x) -
    Complex.I * weylFourierOp ν b u x + L x

/-- Differentiate the mixed quotient test with the actual two signed free
rates, common drift, cutoff potential, and lower outputs in the radian
Fourier convention. -/
theorem hasDerivAt_high_cross_radian_evolution
    {μ ν : Measure Space} {q qt f b p : ℝ → Space → Space → ℂ}
    {u v Lu Lv : ℝ → Space → ℂ} {a : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 a)
    (hq : ∀ z ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ q r z ξ) (qt t z ξ) t)
    (hu : ∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ u r x)
      (highCrossRadianRate ν (f t) (b t) (p t) true (u t) (v t) (Lu t) x) t)
    (hv : ∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ v r x)
      (highCrossRadianRate ν (f t) (b t) (p t) false (v t) (u t) (Lv t) x) t) :
    let Ut t := highCrossRadianRate ν (f t) (b t) (p t) true (u t) (v t) (Lu t)
    let Vt t := highCrossRadianRate ν (f t) (b t) (p t) false (v t) (u t) (Lv t)
    (∀ᶠ t in 𝓝 a, AEStronglyMeasurable (highCrossWeylKernel (q t) (u t) (v t))
      (μ.prod volume)) →
    Integrable (highCrossWeylKernel (q a) (u a) (v a)) (μ.prod volume) →
    Integrable (highCrossWeylKernel (qt a) (u a) (v a)) (μ.prod volume) →
    Integrable (highCrossWeylKernel (q a) (Ut a) (v a)) (μ.prod volume) →
    Integrable (highCrossWeylKernel (q a) (u a) (Vt a)) (μ.prod volume) →
    (∃ B : Space × Space → ℝ, Integrable B (μ.prod volume) ∧
      ∀ᵐ z ∂(μ.prod volume), ∀ t ∈ s,
        ‖highCrossWeylKernel (qt t) (u t) (v t) z +
          highCrossWeylKernel (q t) (Ut t) (v t) z +
          highCrossWeylKernel (q t) (u t) (Vt t) z‖ ≤ B z) →
    HasDerivAt (fun t ↦ highCrossWeylPairing μ (q t) (u t) (v t))
      (highCrossWeylPairing μ (qt a) (u a) (v a) +
        highCrossWeylPairing μ (q a) (Ut a) (v a) +
        highCrossWeylPairing μ (q a) (u a) (Vt a)) a := by
  intro Ut Vt hm hi hi₁ hi₂ hi₃ hdom
  obtain ⟨B, hBi, hB⟩ := hdom
  exact hasDerivAt_high_cross_weyl_pairing hs hq hu hv hm hi hi₁ hi₂ hi₃ hBi hB


private theorem integrable_cross_shift_power {μ : Measure Space}
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) μ) :
    Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (6 : ℕ)) μ ∧
    Integrable (fun z : Space ↦ 1 + ‖z‖) μ := by
  let W (z : Space) := 2 * japaneseBracket z
  have hW : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
  have h₁ (z : Space) : 1 ≤ W z := by dsimp [W]; linarith only [one_le_japaneseBracket z]
  constructor
  · refine hμ.mono' (hW.pow_const _).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖W z ^ (6 : ℕ)‖ ≤ W z ^ (7 : ℕ)
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (h₁ z)) _)]
    exact pow_le_pow_right₀ (h₁ z) (by decide)
  · refine hμ.mono' (measurable_const.add continuous_norm.measurable).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hz : 1 + ‖z‖ ≤ W z := by
      dsimp [W]
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    exact hz.trans (le_self_pow₀ (h₁ z) (by decide))

/-- Subtract the principal midpoint product from the ordered Weyl pairing. -/
@[expose] noncomputable def highCrossOrderedDifference
    (μ ν : Measure Space) (reverse : Bool) (q f : Space → Space → ℂ)
    (u v : Space → ℂ) : ℂ :=
  (∫ x, (if reverse then weylFourierOp ν f (weylFourierOp μ q u) x
    else weylFourierOp μ q (weylFourierOp ν f u) x) * conj (v x)) -
  ∫ x, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * f z.2 ξ) u x * conj (v x)

/-- Subtracting the common order-zero product from either ordered Weyl
pairing gives a vanishing time integral. This version applies directly to
the ordered operators in the evolution, before any symbol identification. -/
theorem tendsto_integral_high_cross_ordered_sub_principal
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    (u v : ℕ → ℝ → SchwartzMap Space ℂ) {C M : ℝ} (reverse : Bool)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (h₁ : ∀ n t, (hq n t).C₁ * (hf n t).C₀ ≤ C)
    (h₀ : ∀ n t, (hq n t).C₀ * (hf n t).C₁ ≤ C)
    (h₂ : ∀ n t, ((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
      (hq n t).C₁ * (hf n t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) ν) :
    let U (n : ℕ) (a : ℝ × Space) := u n a.1 a.2
    let V (n : ℕ) (a : ℝ × Space) := v n a.1 a.2
    let σ := (volume : Measure ℝ).prod (volume : Measure Space)
    free_of_bounded_frequencies σ U →
    (∀ n, Measurable (U n)) → (∀ n, Measurable (V n)) →
    (∀ n, MemLp (V n) 2 σ) → (∀ n, lpNorm (V n) 2 σ ≤ M) →
    (∀ n, Integrable (fun t ↦ highCrossOrderedDifference μ ν reverse
      (q n t) (f n t) (u n t) (v n t))) ∧
    Tendsto (fun n ↦ ∫ t, highCrossOrderedDifference μ ν reverse
      (q n t) (f n t) (u n t) (v n t)) atTop (𝓝 0) := by
  intro U V σ hu hum hvm hv hM
  obtain ⟨hμ₆, hμ₁⟩ := integrable_cross_shift_power hμ
  obtain ⟨hν₆, hν₁⟩ := integrable_cross_shift_power hν
  let A (z : Space × Space) := 2 * C *
    ((2 * japaneseBracket z.1) ^ (6 : ℕ) * (2 * japaneseBracket z.2) ^ (6 : ℕ))
  have hA : Integrable A (μ.prod ν) := (hμ₆.mul_prod hν₆).const_mul (2 * C)
  have hb (n : ℕ) (t : ℝ) (r : Bool) (z : Space × Space) (x : Space) :
      ‖highCrossCompositionError r (q n t) (f n t) z x‖ ≤ A z := by
    have h := norm_cross_compose_sub_product_le (hq n t) (hf n t) C hC
      (h₁ n t) (h₀ n t) (h₂ n t) z.1 z.2 x
    have hAz : 0 ≤ A z := by dsimp only [A]; positivity
    have hJ : japaneseBracket x ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
    refine le_trans (b := A z * japaneseBracket x ^ (-1 : ℝ)) ?_ (mul_le_of_le_one_right hAz hJ)
    cases r
    · exact h.1
    · exact h.2
  have hub (n : ℕ) (t : ℝ) : ∃ D : ℝ, ∀ x, ‖U n (t, x)‖ ≤ D :=
    ⟨_, SchwartzMap.norm_le_seminorm ℝ (u n t)⟩
  have he (n : ℕ) (t : ℝ) : highCrossOrderedDifference μ ν reverse
      (q n t) (f n t) (u n t) (v n t) =
    crossShiftPair (μ.prod ν) (fun z ↦ z.1 + z.2)
      (highCrossCompositionError reverse (q n t) (f n t)) (u n t) (v n t) := by
    unfold highCrossOrderedDifference
    rw [cross_weyl_compose_split (hq n t) (hf n t) hA (hb n t) hμ₁ hν₁ (u n t) (v n t) reverse]
    change (_ + _) - crossShiftPair (μ.prod ν) (fun z ↦ z.1 + z.2)
      (fun z ξ ↦ q n t z.1 ξ * f n t z.2 ξ) (u n t) (v n t) = _
    exact add_sub_cancel_left _ _
  constructor
  · intro n
    have hA₀ (z : Space × Space) : 0 ≤ A z := by dsimp only [A]; positivity
    exact (crossShiftPair_time_integral (τ := volume) (measurable_fst.add measurable_snd)
      (high_cross_comp_error_measurable reverse (hqm n) (hfm n))
      hA hA₀ (fun t z x ↦ hb n t reverse z x)
      (hum n) (hvm n) (hu.1 n) (hv n)).1.congr (.of_forall fun t ↦ (he n t).symm)
  · apply (tendsto_integral_high_cross_composition_error reverse hq hf hqm hfm hC h₁ h₀ h₂
      hμ hν hu hum hvm hub hv hM).congr
    intro n
    exact integral_congr_ae (.of_forall fun t ↦ (he n t).symm)


private theorem high_cross_pairing_input_rate
    {μ : Measure Space} {q : Space → Space → ℂ} {v F B P L : Space → ℂ}
    (hF : Integrable (highCrossWeylKernel q F v) (μ.prod volume))
    (hB : Integrable (highCrossWeylKernel q B v) (μ.prod volume))
    (hP : Integrable (highCrossWeylKernel q P v) (μ.prod volume))
    (hL : Integrable (highCrossWeylKernel q L v) (μ.prod volume)) :
    highCrossWeylPairing μ q (fun x ↦ Complex.I * (F x + P x) - Complex.I * B x + L x) v =
      Complex.I * (highCrossWeylPairing μ q F v + highCrossWeylPairing μ q P v) -
      Complex.I * highCrossWeylPairing μ q B v + highCrossWeylPairing μ q L v := by
  have he : highCrossWeylKernel q (fun x ↦ Complex.I * (F x + P x) - Complex.I * B x + L x) v =
      fun z ↦ Complex.I * (highCrossWeylKernel q F v z + highCrossWeylKernel q P v z) -
        Complex.I * highCrossWeylKernel q B v z + highCrossWeylKernel q L v z := by
    funext z
    simp only [highCrossWeylKernel]
    ring
  unfold highCrossWeylPairing
  rw [he]
  have hFP := (hF.add hP).const_mul Complex.I
  have hBi := hB.const_mul Complex.I
  rw [integral_add (f := fun z ↦ Complex.I * (highCrossWeylKernel q F v z +
      highCrossWeylKernel q P v z) - Complex.I * highCrossWeylKernel q B v z) (hFP.sub hBi) hL,
    integral_sub (f := fun z ↦ Complex.I * (highCrossWeylKernel q F v z +
      highCrossWeylKernel q P v z)) hFP hBi]
  simp only [integral_const_mul, integral_add hF hP]

private theorem high_cross_pairing_output_rate
    {μ : Measure Space} {q : Space → Space → ℂ} {u F B P L : Space → ℂ}
    (hF : Integrable (highCrossWeylKernel q u F) (μ.prod volume))
    (hB : Integrable (highCrossWeylKernel q u B) (μ.prod volume))
    (hP : Integrable (highCrossWeylKernel q u P) (μ.prod volume))
    (hL : Integrable (highCrossWeylKernel q u L) (μ.prod volume)) :
    highCrossWeylPairing μ q u (fun x ↦ -Complex.I * (F x + P x) - Complex.I * B x + L x) =
      Complex.I * (highCrossWeylPairing μ q u F + highCrossWeylPairing μ q u P) +
      Complex.I * highCrossWeylPairing μ q u B + highCrossWeylPairing μ q u L := by
  have he : highCrossWeylKernel q u (fun x ↦ -Complex.I * (F x + P x) - Complex.I * B x + L x) =
      fun z ↦ Complex.I * (highCrossWeylKernel q u F z + highCrossWeylKernel q u P z) +
        Complex.I * highCrossWeylKernel q u B z + highCrossWeylKernel q u L z := by
    funext z
    simp only [highCrossWeylKernel, map_add, map_sub, map_mul, map_neg, Complex.conj_I]
    ring
  unfold highCrossWeylPairing
  rw [he]
  have hFP := (hF.add hP).const_mul Complex.I
  have hBi := hB.const_mul Complex.I
  rw [integral_add (f := fun z ↦ Complex.I * (highCrossWeylKernel q u F z +
      highCrossWeylKernel q u P z) + Complex.I * highCrossWeylKernel q u B z) (hFP.add hBi) hL,
    integral_add (f := fun z ↦ Complex.I * (highCrossWeylKernel q u F z +
      highCrossWeylKernel q u P z)) hFP hBi]
  simp only [integral_const_mul, integral_add hF hP]

/-- Substitute the signed radian evolution into the compact-time boundary
identity. The free and potential contributions have equal signs in the two
slots, and the common drift has opposite signs. -/
theorem integral_high_cross_radian_evolution_eq_zero
    {μ ν : Measure Space} {q qt f b p : ℝ → Space → Space → ℂ}
    {u v Lu Lv : ℝ → Space → ℂ}
    (hs : HasCompactSupport v)
    (hF₁ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (weylFourierOp ν (f t) (u t)) (v t)) (μ.prod volume))
    (hF₂ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (u t) (weylFourierOp ν (f t) (v t))) (μ.prod volume))
    (hB₁ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (weylFourierOp ν (b t) (u t)) (v t)) (μ.prod volume))
    (hB₂ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (u t) (weylFourierOp ν (b t) (v t))) (μ.prod volume))
    (hP₁ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (weylFourierOp ν (p t) (fun x ↦ u t x + v t x)) (v t)) (μ.prod volume))
    (hP₂ : ∀ t, Integrable (highCrossWeylKernel (q t)
      (u t) (weylFourierOp ν (p t) (fun x ↦ u t x + v t x))) (μ.prod volume))
    (hL₁ : ∀ t, Integrable (highCrossWeylKernel (q t) (Lu t) (v t)) (μ.prod volume))
    (hL₂ : ∀ t, Integrable (highCrossWeylKernel (q t) (u t) (Lv t)) (μ.prod volume)) :
    let D t := highCrossWeylPairing μ (qt t) (u t) (v t) +
      highCrossWeylPairing μ (q t)
        (highCrossRadianRate ν (f t) (b t) (p t) true (u t) (v t) (Lu t)) (v t) +
      highCrossWeylPairing μ (q t) (u t)
        (highCrossRadianRate ν (f t) (b t) (p t) false (v t) (u t) (Lv t))
    let T t := highCrossWeylPairing μ (qt t) (u t) (v t)
    let F₁ t := highCrossWeylPairing μ (q t) (weylFourierOp ν (f t) (u t)) (v t)
    let F₂ t := highCrossWeylPairing μ (q t) (u t) (weylFourierOp ν (f t) (v t))
    let B₁ t := highCrossWeylPairing μ (q t) (weylFourierOp ν (b t) (u t)) (v t)
    let B₂ t := highCrossWeylPairing μ (q t) (u t) (weylFourierOp ν (b t) (v t))
    let P₁ t := highCrossWeylPairing μ (q t)
      (weylFourierOp ν (p t) (fun x ↦ u t x + v t x)) (v t)
    let P₂ t := highCrossWeylPairing μ (q t) (u t)
      (weylFourierOp ν (p t) (fun x ↦ u t x + v t x))
    let L₁ t := highCrossWeylPairing μ (q t) (Lu t) (v t)
    let L₂ t := highCrossWeylPairing μ (q t) (u t) (Lv t)
    (∀ t, HasDerivAt (fun a ↦ highCrossWeylPairing μ (q a) (u a) (v a)) (D t) t) →
    Integrable D →
    (∫ t, T t + Complex.I * (F₁ t + F₂ t) + Complex.I * (B₂ t - B₁ t) +
      Complex.I * (P₁ t + P₂ t) + L₁ t + L₂ t) = 0 := by
  intro D T F₁ F₂ B₁ B₂ P₁ P₂ L₁ L₂ hd hi
  rw [← integral_high_cross_weyl_derivative_eq_zero hs hd hi]
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  dsimp only [D, T, F₁, F₂, B₁, B₂, P₁, P₂, L₁, L₂]
  unfold highCrossRadianRate
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hsum : (fun x ↦ v t x + u t x) = (fun x ↦ u t x + v t x) := funext fun _ ↦ add_comm _ _
  rw [hsum]
  rw [high_cross_pairing_input_rate (hF₁ t) (hB₁ t) (hP₁ t) (hL₁ t),
    high_cross_pairing_output_rate (hF₂ t) (hB₂ t) (hP₂ t) (hL₂ t)]
  ring


/-- The common midpoint product of the quotient test and the real free
frequency acts, in the mixed pairing, as the original slow test. -/
theorem integral_high_cross_principal_free_eq
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N : ℝ}
    (hqB : WeylAmplitudeBounds q (-1)) (hfB : WeylAmplitudeBounds f 1)
    (hQ : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (lam y x : ℂ))
    (hf : ∀ y x, weylShiftSymbol ν f y x = (lam y x : ℂ))
    (u v : SchwartzMap Space ℂ) {A : Space → ℝ}
    (hQm : Measurable (Function.uncurry Q)) (hA : Integrable A ρ)
    (hb : ∀ z x, ‖Q z x‖ ≤ A z) :
    (∫ x, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * f z.2 ξ) u x * conj (v x)) =
      ∫ x, weylFourierOp ρ Q u x * conj (v x) := by
  exact cross_principal_pair_eq hqB hfB hQm hA hb (fun y x ↦ by
    rw [low_weyl_pair_zero_order_symbol, hq, hf,
      (high_cross_principal_products (hQ y x) (hlam y x)).1]) u v


/-- The lower output formed by the two order-zero Weyl entries of a row and
a forcing term is bounded in joint square norm by the shift masses and the
energies of the two coordinates and the forcing. -/
theorem memLp_high_cross_lower_output
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ] {q b : ℝ × Space × Space → ℂ} {A B : Space → ℝ}
    {u v F : ℝ × Space → ℂ}
    (hq : Measurable q) (hb : Measurable b) (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume))
    (hF : MemLp F 2 (τ.prod volume))
    (hA : Integrable A μ) (hB : Integrable B ν)
    (hA₀ : ∀ z, 0 ≤ A z) (hB₀ : ∀ z, 0 ≤ B z)
    (hqA : ∀ t z x, ‖q (t, z, x)‖ ≤ A z) (hbB : ∀ t z x, ‖b (t, z, x)‖ ≤ B z) :
    let L := timeWeylShiftIntegral μ q u + timeWeylShiftIntegral ν b v + F
    MemLp L 2 (τ.prod volume) ∧
    lpNorm L 2 (τ.prod volume) ≤
      (∫ z, A z ∂μ) * lpNorm u 2 (τ.prod volume) +
      (∫ z, B z ∂ν) * lpNorm v 2 (τ.prod volume) + lpNorm F 2 (τ.prod volume) := by
  intro L
  have h₁ := memLp_timeWeylShiftIntegral (τ := τ) (ν := μ) (C := ∫ z, A z ∂μ) 0 0 hq hu
    (A := A) (by simpa only [Real.rpow_zero, mul_one] using
      (.of_forall fun t ↦ .of_forall fun z x ↦ hqA t z x : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ,
        ∀ x, ‖q (t, z, x)‖ ≤ A z))
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
    (integral_nonneg hA₀)
    (by simp only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  have h₂ := memLp_timeWeylShiftIntegral (τ := τ) (ν := ν) (C := ∫ z, B z ∂ν) 0 0 hb hv
    (A := B) (by simpa only [Real.rpow_zero, mul_one] using
      (.of_forall fun t ↦ .of_forall fun z x ↦ hbB t z x : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν,
        ∀ x, ‖b (t, z, x)‖ ≤ B z))
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hB)
    (integral_nonneg hB₀)
    (by simp only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hv₂)
  simp only [sub_self, spatialFourierWeight_zero] at h₁ h₂
  refine ⟨(h₁.1.add h₂.1).add hF, ?_⟩
  exact (lpNorm_add_le (h₁.1.add h₂.1) (by norm_num)).trans
    (add_le_add ((lpNorm_add_le h₁.1 (by norm_num)).trans (add_le_add h₁.2 h₂.2)) le_rfl)


private theorem high_cross_weyl_adjoint_of_integrable
    {μ : Measure Space} [SFinite μ] (q : Space → Space → ℂ) (u v : Space → ℂ)
    (hK : Integrable (highCrossWeylKernel q u v) (μ.prod volume)) :
    (∫ x, weylFourierOp μ q u x * conj (v x)) =
      ∫ x, u x * conj (weylFourierOp (μ.map fun z ↦ -z)
        (fun z ξ ↦ conj (q (-z) ξ)) v x) := by
  let e := MeasurableEquiv.shearAddRight Space
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  let K := highCrossWeylKernel q u v
  have hK' := he.integrable_comp_of_integrable hK
  have hshift (z x : Space) :
      K (e (z, x)) = q z (x + (1 / 2 : ℝ) • z) * u x * conj (v (x + z)) := by
    change K (z, z + x) = _
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    have hhalf : z + x - (1 / 2 : ℝ) • z = x + (1 / 2 : ℝ) • z := by
      calc
        _ = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + x - (1 / 2 : ℝ) • z := by rw [hz]
        _ = _ := by abel
    dsimp only [K, highCrossWeylKernel]
    rw [hhalf, add_sub_cancel_left, add_comm z x]
  have hreflect (x : Space) :
      weylFourierOp (μ.map fun z ↦ -z) (fun z ξ ↦ conj (q (-z) ξ)) v x =
        ∫ z, conj (q z (x + (1 / 2 : ℝ) • z)) * v (x + z) ∂μ := by
    change (∫ z, conj (q (-z) (x - (1 / 2 : ℝ) • z)) * v (x - z)
      ∂(μ.map (MeasurableEquiv.neg Space))) = _
    rw [integral_map_equiv (MeasurableEquiv.neg Space)]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      change conj (q (-(-z)) (x - (1 / 2 : ℝ) • (-z))) * v (x - (-z)) = _
      rw [neg_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add]
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := (high_cross_weyl_pairing_eq_integral hK).symm
    _ = ∫ p, (K ∘ e) p ∂(μ.prod volume) := (he.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ hK']
      simp only [Function.comp_def, hreflect, ← integral_conj, ← integral_const_mul,
        map_mul, Complex.conj_conj]
      apply integral_congr_ae
      refine .of_forall fun x ↦ ?_
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        change K (e (z, x)) = _
        rw [hshift]
        ring

/-- A real radian Weyl generator moves across the mixed pairing whenever the
reflected shift measure is unchanged and the pairing kernel is integrable.
This form applies to untruncated Fourier profiles. -/
theorem integral_high_cross_move_real_generator
    {μ ν : Measure Space} [SFinite ν] {q f : Space → Space → ℂ} {u v : Space → ℂ}
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hf : ∀ z x, conj (f (-z) x) = f z x)
    (hK : Integrable (highCrossWeylKernel f (weylFourierOp μ q u) v) (ν.prod volume)) :
    (∫ x, weylFourierOp μ q u x * conj (weylFourierOp ν f v x)) =
      ∫ x, weylFourierOp ν f (weylFourierOp μ q u) x * conj (v x) := by
  have he := high_cross_weyl_adjoint_of_integrable f (weylFourierOp μ q u) v hK
  rw [hν] at he
  simp_rw [hf] at he
  exact he.symm


/-- A bounded lower output in the input slot contributes zero in the limit.
The proof uses square integrability of the slices to take the adjoint, so the
high-frequency component may be an untruncated Schwartz Fourier profile. -/
theorem tendsto_integral_high_cross_radian_lower_input
    {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℕ → ℝ × Space × Space → ℂ} {F V : ℕ → ℝ × Space → ℂ}
    {C M : ℝ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hm : Integrable (fun z ↦ 2 * japaneseBracket z) μ)
    (hV : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) V)
    (hVm : ∀ n, Measurable (V n)) (hFm : ∀ n, Measurable (F n))
    (hFs : ∀ n t, MemLp (fun x ↦ F n (t, x)) 2 (volume : Measure Space))
    (hVs : ∀ n t, MemLp (fun x ↦ V n (t, x)) 2 (volume : Measure Space))
    (hF : ∀ n, MemLp (F n) 2 ((volume : Measure ℝ).prod volume))
    (hM : ∀ n, lpNorm (F n) 2 ((volume : Measure ℝ).prod volume) ≤ M)
    (hqm : ∀ n, Measurable (q n)) (hC : 0 ≤ C)
    (hq : ∀ n t z x, ‖q n (t, z, x)‖ ≤ C * japaneseBracket x ^ (-1 : ℝ)) :
    Tendsto (fun n ↦ ∫ t, ∫ x : Space, weylFourierOp μ (fun z ξ ↦ q n (t, z, ξ))
      (fun y ↦ F n (t, y)) x * conj (V n (t, x))) atTop (𝓝 0) := by
  let q' (n : ℕ) (p : ℝ × Space × Space) := conj (q n (p.1, -p.2.1, p.2.2))
  have hq'm (n : ℕ) : Measurable (q' n) := Complex.continuous_conj.measurable.comp
    ((hqm n).comp (by fun_prop))
  have hC' : 0 ≤ ∫ z, C * (2 * japaneseBracket z) ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg hC (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
  have hlim := tendsto_iterated_integral_high_cross_order_neg_one (τ := volume)
    (q := q') (A := fun _ _ ↦ C) hV hVm hF hM hq'm
    (fun n ↦ .of_forall fun t ↦ .of_forall fun z x ↦
      (Complex.norm_conj _).trans_le (hq n t (-z) x))
    (fun _ ↦ hm.const_mul C) hC' (fun _ ↦ le_rfl)
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using Complex.continuous_conj.tendsto (0 : ℂ)
  apply (hc.comp hlim).congr
  intro n
  change conj (∫ t, ∫ x : Space, weylFourierOp μ (fun z ξ ↦ q' n (t, z, ξ))
    (fun y ↦ V n (t, y)) x * conj (F n (t, x))) = _
  rw [← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  let a (z x : Space) := q n (t, z, x)
  have ha : Measurable (Function.uncurry a) :=
    (hqm n).comp (measurable_const.prodMk measurable_id)
  have hK : Integrable (highCrossWeylKernel a (fun x ↦ F n (t, x)) (fun x ↦ V n (t, x)))
      (μ.prod volume) := by
    let a' (z x : Space) := a z (x - (1 / 2 : ℝ) • z)
    have ha' : Measurable (Function.uncurry a') :=
      ha.comp (measurable_fst.prodMk (measurable_snd.sub (measurable_fst.fun_const_smul _)))
    have hi := integrable_shift_pair_kernel (S := fun (z x : Space) ↦ x - z)
      (a := a') (A := fun _ ↦ C) (measurable_snd.sub measurable_fst)
      (measurePreserving_sub_right volume) ha' (integrable_const (μ := μ) C) (fun _ ↦ hC)
      (fun z x ↦ (hq n t z _).trans (mul_le_of_le_one_right hC
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))))
      ((hFm n).comp measurable_prodMk_left) ((hVm n).comp measurable_prodMk_left) (hFs n t) (hVs n t)
    exact hi.congr (.of_forall fun z ↦ (mul_assoc _ _ _).symm)
  have he := high_cross_weyl_adjoint_of_integrable a _ _ hK
  rw [hμ] at he
  change conj (∫ x : Space, weylFourierOp μ (fun z ξ ↦ q' n (t, z, ξ))
    (fun y ↦ V n (t, y)) x * conj (F n (t, x))) =
    ∫ x, weylFourierOp μ a (fun y ↦ F n (t, y)) x * conj (V n (t, x))
  rw [← integral_conj, he]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp only [q', a, map_mul, Complex.conj_conj, mul_comm]


private theorem tendsto_cross_of_integrated_derivative
    {μ : Measure Space} {q : ℕ → ℝ → Space → Space → ℂ}
    {u v : ℕ → ℝ → Space → ℂ} {D S R : ℕ → ℝ → ℂ}
    (hs : ∀ n, HasCompactSupport (v n))
    (hd : ∀ n t, HasDerivAt (fun a ↦ highCrossWeylPairing μ (q n a) (u n a) (v n a)) (D n t) t)
    (hD : ∀ n, Integrable (D n)) (hR : ∀ n, Integrable (R n))
    (he : ∀ n t, D n t = (2 * Complex.I) * S n t + R n t)
    (hlim : Tendsto (fun n ↦ ∫ t, R n t) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, S n t) atTop (𝓝 0) := by
  have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hlim' : Tendsto (fun n ↦ (2 * Complex.I : ℂ)⁻¹ * (-(∫ t, R n t))) atTop (𝓝 0) := by
    simpa only [neg_zero, mul_zero] using hlim.neg.const_mul (2 * Complex.I : ℂ)⁻¹
  apply hlim'.congr
  intro n
  have hpoint (t : ℝ) : S n t = (2 * Complex.I : ℂ)⁻¹ * (D n t - R n t) := by
    rw [he, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub (hD n) (hR n),
    integral_high_cross_weyl_derivative_eq_zero (hs n) (hd n) (hD n), zero_sub]


private theorem cross_potential_pair_limit
    {ρ : Measure Space} [SFinite ρ]
    {b : ℕ → ℝ → Space → Space → ℂ} {A : Space → ℝ} {N : ℕ → ℝ}
    {u v : ℕ → ℝ × Space → ℂ} {P : ℕ → ℝ → ℂ} {eta U W : ℝ}
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hbm : ∀ n, Measurable (fun a : ℝ × Space × Space ↦ b n a.1 a.2.1 a.2.2))
    (hAi : Integrable A ρ) (hA₀ : ∀ z, 0 ≤ A z)
    (hBd : ∀ n t z x, ‖b n t z x‖ ≤ (eta * N n)⁻¹ ^ 2 * A z)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 ((volume : Measure ℝ).prod volume))
    (hv : ∀ n, MemLp (v n) 2 ((volume : Measure ℝ).prod volume))
    (hU : ∀ n, lpNorm (u n) 2 ((volume : Measure ℝ).prod volume) ≤ U)
    (hW : ∀ n, lpNorm (v n) 2 ((volume : Measure ℝ).prod volume) ≤ W)
    (he : ∀ n t, P n t = crossShiftPair ρ id (b n t) (fun x ↦ u n (t, x)) (fun x ↦ v n (t, x))) :
    (∀ n, Integrable (P n)) ∧ Tendsto (fun n ↦ ∫ t, P n t) atTop (𝓝 0) := by
  have ht (n : ℕ) := crossShiftPair_time_integral (τ := volume) (σ := ρ) (s := id)
    (a := b n) (u := u n) (v := v n) measurable_id (hbm n) (hAi.const_mul ((eta * N n)⁻¹ ^ 2))
    (fun z ↦ mul_nonneg (sq_nonneg _) (hA₀ z)) (hBd n) (hum n) (hvm n) (hu n) (hv n)
  refine ⟨fun n ↦ (ht n).1.congr (.of_forall fun t ↦ (he n t).symm), ?_⟩
  have hlim := tendsto_integral_high_cross_potential (τ := volume) (ν := ρ) (A := A)
    (q := fun n a ↦ b n a.1 a.2.1 a.2.2) (u := u) (v := v) heta hN
    hu hum hU hv hW hbm hA₀ hAi (fun n ↦ .of_forall fun t ↦ .of_forall (hBd n t))
  apply hlim.congr
  intro n
  exact (ht n).2.trans (integral_congr_ae (.of_forall fun t ↦ (he n t).symm))

private theorem exists_high_cross_potential_shift_bound
    {k : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {eta B D M : ℝ} {K : Set Space}
    (hK : IsCompact K) (heta : 0 < eta) (hN₀ : ∀ n, 0 < N n)
    (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M) (hV : ∀ n t, |V n t| ≤ M)
    (hk : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ k n t y ξ))
    (hk₀ : ∀ n t y ξ, 0 < k n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hhi : ∀ n t ξ y, y ∈ tsupport (fun x ↦ Q n t x ξ) → eta * N n ≤ k n t y ξ)
    (hkj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ k n t x ξ) y‖ ≤ D * k n t y ξ)
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B) :
    ∃ A : Space → ℝ, Integrable A radianShiftMeasure ∧ (∀ z, 0 ≤ A z) ∧
      ∀ n t z x, ‖highCrossPotentialAmplitude (k n t) (Q n t) (V n t) z x‖ ≤
        (eta * N n)⁻¹ ^ 2 * A z := by
  obtain ⟨A, hA₀, hAi, hA₂, hAdom⟩ := exists_high_signed_potential_envelope_of_magnitude hK hD
  refine ⟨fun z ↦ (M * B) * A ((2 * Real.pi : ℝ)⁻¹ • z),
    (integrable_radian_shift_envelope hAi hA₂).1.const_mul (M * B),
    fun z ↦ mul_nonneg (mul_nonneg hM hB) (hA₀ _), ?_⟩
  intro n t z x
  have h := hAdom (k := k n t) (g := Q n t) (eta := eta) (N := N n)
    (V := V n t) hB (mul_pos heta (hN₀ n)) (hk n t) (hk₀ n t)
    (hQ n t) (hs n t) (hhi n t) (hkj n t) (hQj n t) ((2 * Real.pi : ℝ)⁻¹ • z) x
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hV n t) hB) (hA₀ _))
    (sq_nonneg _))

private theorem cross_principal_potential_of_smooth
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q p Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N V : ℝ}
    {K : Set Space} (hK : IsCompact K)
    (hqB : WeylAmplitudeBounds q (-1)) (hpB : WeylAmplitudeBounds p 1)
    (hhi : ∀ x y, y ∈ tsupport (fun y' ↦ Q y' x) → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = Q y x / (lam y x : ℂ))
    (hp : ∀ y x, eta * N ≤ k y x → weylShiftSymbol ν p y x =
      (lam y x : ℂ) * ((V / (2 * k y x ^ 2) : ℝ) : ℂ))
    (hk : ∀ x, ContDiff ℝ ∞ (fun y ↦ k y x)) (hk₀ : ∀ y x, 0 < k y x)
    (hQ : ∀ x, ContDiff ℝ ∞ (fun y ↦ Q y x))
    (hs : ∀ x, tsupport (fun y ↦ Q y x) ⊆ K)
    (u v : SchwartzMap Space ℂ) {A : Space → ℝ} (hA : Integrable A radianShiftMeasure) :
    let b := highCrossPotentialAmplitude k Q V
    Measurable (Function.uncurry b) → (∀ z x, ‖b z x‖ ≤ A z) →
    (∫ x, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * p z.2 ξ) u x * conj (v x)) =
      crossShiftPair radianShiftMeasure id b u v := by
  intro b hb hdom
  have h8 : (8 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hkc (x : Space) : ContDiff ℝ 8 (fun y ↦ k y x) := (hk x).of_le h8
  have hQc (x : Space) : ContDiff ℝ 8 (fun y ↦ Q y x) := (hQ x).of_le h8
  have hQs (x : Space) : HasCompactSupport (fun y ↦ Q y x) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs x)
  exact integral_high_cross_principal_potential_eq (k := k) (Q := Q)
    (lam := lam) (eta := eta) (N := N) (V := V) hqB hpB
    (fun y x hn ↦ hhi x y (subset_tsupport _ hn)) hlam hq hp hkc
    (fun y x ↦ (hk₀ y x).ne') hQc hQs u v hA hb hdom

/-- The principal potential term of an ordered composition is integrable in
time and tends to zero under the relative magnitude jet bounds. Its spatial
shift envelope follows from the inverse-square coefficient in the evolution. -/
theorem tendsto_integral_high_cross_principal_potential
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q p : ℕ → ℝ → Space → Space → ℂ}
    {k lam : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {eta B D M U W : ℝ} {K : Set Space}
    (hK : IsCompact K) (heta : 0 < eta) (hN : Tendsto N atTop atTop) (hN₀ : ∀ n, 0 < N n)
    (hqB : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hpB : ∀ n t, WeylAmplitudeBounds (p n t) 1)
    (hq : ∀ n t y x, weylShiftSymbol μ (q n t) y x = Q n t y x / (lam n t y x : ℂ))
    (hp : ∀ n t y x, eta * N n ≤ k n t y x → weylShiftSymbol ν (p n t) y x =
      (lam n t y x : ℂ) * ((V n t / (2 * k n t y x ^ 2) : ℝ) : ℂ))
    (hlam : ∀ n t y x, eta * N n ≤ k n t y x → lam n t y x ≠ 0)
    (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M) (hV : ∀ n t, |V n t| ≤ M)
    (hk : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ k n t y ξ))
    (hk₀ : ∀ n t y ξ, 0 < k n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hhi : ∀ n t ξ y, y ∈ tsupport (fun x ↦ Q n t x ξ) → eta * N n ≤ k n t y ξ)
    (hkj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ k n t x ξ) y‖ ≤ D * k n t y ξ)
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B)
    (u v : ℕ → ℝ → SchwartzMap Space ℂ) :
    let b (n : ℕ) (t : ℝ) := highCrossPotentialAmplitude (k n t) (Q n t) (V n t)
    let σ := (volume : Measure ℝ).prod (volume : Measure Space)
    let us (n : ℕ) (a : ℝ × Space) := u n a.1 a.2
    let vs (n : ℕ) (a : ℝ × Space) := v n a.1 a.2
    let P (n : ℕ) (t : ℝ) := ∫ x, weylPairIntegral μ ν
      (fun z ξ ↦ q n t z.1 ξ * p n t z.2 ξ) (u n t) x * conj (v n t x)
    (∀ n, Measurable (fun a : ℝ × Space × Space ↦ b n a.1 a.2.1 a.2.2)) →
    (∀ n, Measurable (us n)) → (∀ n, Measurable (vs n)) →
    (∀ n, MemLp (us n) 2 σ) → (∀ n, MemLp (vs n) 2 σ) →
    (∀ n, lpNorm (us n) 2 σ ≤ U) → (∀ n, lpNorm (vs n) 2 σ ≤ W) →
    (∀ n, Integrable (P n)) ∧ Tendsto (fun n ↦ ∫ t, P n t) atTop (𝓝 0) := by
  intro b σ us vs P hbm hum hvm hu hv hU hW
  have : SigmaFinite radianShiftMeasure :=
    (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi : ℝ)
      (by positivity : 2 * Real.pi ≠ 0)).toMeasurableEquiv.sigmaFinite_map
  obtain ⟨A, hAi, hA₀, hBd⟩ := exists_high_cross_potential_shift_bound (k := k) (Q := Q)
    (V := V) (N := N) hK heta hN₀ hB hD hM hV hk hk₀ hQ hs hhi hkj hQj
  refine cross_potential_pair_limit (ρ := radianShiftMeasure) (b := b) (P := P) (u := us) (v := vs)
    (A := A) heta hN hbm hAi hA₀ hBd hum hvm hu hv hU hW ?_
  intro n t
  have hinj : Measurable (fun z : Space × Space ↦ (t, z)) :=
    measurable_const.prodMk measurable_id
  have hbm' := (hbm n).comp hinj
  change Measurable (Function.uncurry (b n t)) at hbm'
  have hslice : P n t = crossShiftPair radianShiftMeasure id (b n t) (u n t) (v n t) :=
    cross_principal_potential_of_smooth (μ := μ) (ν := ν) (q := q n t) (p := p n t)
    (k := k n t) (Q := Q n t) (A := fun z ↦ (eta * N n)⁻¹ ^ 2 * A z)
    (lam := lam n t) (eta := eta) (N := N n) (V := V n t) hK (hqB n t) (hpB n t)
    (hhi n t) (hlam n t) (hq n t) (hp n t) (hk n t) (hk₀ n t) (hQ n t) (hs n t)
    (u n t) (v n t) (hAi.const_mul ((eta * N n)⁻¹ ^ 2)) hbm' (hBd n t)
  exact hslice


private theorem integral_limits_add {f g : ℕ → ℝ → ℂ}
    (hf : (∀ n, Integrable (f n)) ∧ Tendsto (fun n ↦ ∫ t, f n t) atTop (𝓝 0))
    (hg : (∀ n, Integrable (g n)) ∧ Tendsto (fun n ↦ ∫ t, g n t) atTop (𝓝 0)) :
    (∀ n, Integrable (fun t ↦ f n t + g n t)) ∧
      Tendsto (fun n ↦ ∫ t, f n t + g n t) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (hf.1 n).add (hg.1 n), ?_⟩
  have hlim : Tendsto (fun n ↦ (∫ t, f n t) + (∫ t, g n t)) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.2.add hg.2
  apply hlim.congr
  exact fun n ↦ (integral_add (hf.1 n) (hg.1 n)).symm

private theorem integral_limits_const_mul {f : ℕ → ℝ → ℂ} (c : ℂ)
    (hf : (∀ n, Integrable (f n)) ∧ Tendsto (fun n ↦ ∫ t, f n t) atTop (𝓝 0)) :
    (∀ n, Integrable (fun t ↦ c * f n t)) ∧
      Tendsto (fun n ↦ ∫ t, c * f n t) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (hf.1 n).const_mul c, ?_⟩
  simpa only [integral_const_mul, mul_zero] using hf.2.const_mul c

private theorem free_of_bounded_frequencies_add
    {u v : ℕ → ℝ × Space → ℂ} {τ : Measure (ℝ × Space)}
    (hu : free_of_bounded_frequencies τ u) (hv : free_of_bounded_frequencies τ v) :
    free_of_bounded_frequencies τ (fun n ↦ u n + v n) := by
  obtain ⟨Bu, hBu⟩ := hu.2.1
  obtain ⟨Bv, hBv⟩ := hv.2.1
  refine ⟨fun n ↦ (hu.1 n).add (hv.1 n), ⟨Bu + Bv, fun n ↦
    (lpNorm_add_le (hu.1 n) (by norm_num)).trans (add_le_add (hBu n) (hBv n))⟩, ?_⟩
  intro R
  let E := {p : ℝ × Space | japaneseBracket p.2 ≤ R}
  have hE : MeasurableSet E := measurableSet_le
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
  apply squeeze_zero (fun n ↦ lpNorm_nonneg)
    (g := fun n ↦ lpNorm (E.indicator (u n)) 2 τ + lpNorm (E.indicator (v n)) 2 τ)
  · intro n
    change lpNorm (E.indicator (fun x ↦ u n x + v n x)) 2 τ ≤ _
    rw [Set.indicator_add]
    exact lpNorm_add_le ((hu.1 n).indicator hE.nullMeasurableSet) (by norm_num)
  · simpa only [add_zero] using (hu.2.2 R).add (hv.2.2 R)

private theorem integrable_cross_pair_time {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℝ × Space × Space → ℂ} {u v : ℝ × Space → ℂ} {C : ℝ}
    (hq : Measurable q) (hC : 0 ≤ C) (hb : ∀ t z x, ‖q (t, z, x)‖ ≤ C)
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 ((volume : Measure ℝ).prod volume))
    (hv : MemLp v 2 ((volume : Measure ℝ).prod volume)) :
    Integrable (fun t ↦ crossShiftPair μ id (fun z ξ ↦ q (t, z, ξ))
      (fun x ↦ u (t, x)) (fun x ↦ v (t, x))) :=
  (crossShiftPair_time_integral (τ := volume) (σ := μ) (s := id) (a := fun t z ξ ↦ q (t, z, ξ))
    measurable_id hq (integrable_const C) (fun _ ↦ hC) hb hum hvm hu hv).1


private noncomputable def crossMidpointPair (μ ν : Measure Space) (q f : Space → Space → ℂ)
    (u v : Space → ℂ) : ℂ :=
  ∫ x, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * f z.2 ξ) u x * conj (v x)

private theorem cross_radian_rate_pairing_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {q qt : Space → Space → ℂ}
    {g : Fin 3 → Space → Space → ℂ} {u v Lu Lv : Space → ℂ}
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hreal : ∀ i z x, conj (g i (-z) x) = g i z x)
    (hT : Integrable (highCrossWeylKernel qt u v) (μ.prod volume))
    (hLu : Integrable (highCrossWeylKernel q Lu v) (μ.prod volume))
    (hLv : Integrable (highCrossWeylKernel q u Lv) (μ.prod volume)) :
    let w (x : Space) := u x + v x
    let a (i : Fin 3) := if i = 2 then w else u
    let b (i : Fin 3) := if i = 2 then w else v
    (∀ i, Integrable (highCrossWeylKernel q (weylFourierOp ν (g i) (a i)) v)
      (μ.prod volume)) →
    (∀ i, Integrable (highCrossWeylKernel q u (weylFourierOp ν (g i) (b i)))
      (μ.prod volume)) →
    (∀ i, Integrable (highCrossWeylKernel (g i) (weylFourierOp μ q u) (b i))
      (ν.prod volume)) →
    let E (r : Bool) (i : Fin 3) := highCrossOrderedDifference μ ν r q (g i)
      (if r then u else a i) (if r then b i else v)
    highCrossWeylPairing μ qt u v +
      highCrossWeylPairing μ q (highCrossRadianRate ν (g 0) (g 1) (g 2) true u v Lu) v +
      highCrossWeylPairing μ q u (highCrossRadianRate ν (g 0) (g 1) (g 2) false v u Lv) =
    (2 * Complex.I) * crossMidpointPair μ ν q (g 0) u v +
      (crossShiftPair μ id qt u v + Complex.I * (E false 0 + E true 0) +
        (Complex.I * E true 1 + -Complex.I * E false 1) +
        Complex.I * ((E false 2 + crossMidpointPair μ ν q (g 2) w v) +
          (E true 2 + crossMidpointPair μ ν q (g 2) u w)) +
        crossShiftPair μ id q Lu v + crossShiftPair μ id q u Lv) := by
  intro w a b hKa hKb hKadj E
  have ha (i : Fin 3) : highCrossWeylPairing μ q (weylFourierOp ν (g i) (a i)) v =
      E false i + crossMidpointPair μ ν q (g i) (a i) v := by
    rw [high_cross_weyl_pairing_eq_integral (hKa i)]
    simp only [E, highCrossOrderedDifference, Bool.false_eq_true, ite_false, crossMidpointPair,
      sub_add_cancel]
  have hb (i : Fin 3) : highCrossWeylPairing μ q u (weylFourierOp ν (g i) (b i)) =
      E true i + crossMidpointPair μ ν q (g i) u (b i) := by
    rw [high_cross_weyl_pairing_eq_integral (hKb i),
      integral_high_cross_move_real_generator hν (hreal i) (hKadj i)]
    simp only [E, highCrossOrderedDifference, ite_true, crossMidpointPair, sub_add_cancel]
  have ha₀ := ha 0
  have ha₁ := ha 1
  have ha₂ := ha 2
  have hb₀ := hb 0
  have hb₁ := hb 1
  have hb₂ := hb 2
  simp only [a, b, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true] at ha₀ ha₁ ha₂ hb₀ hb₁ hb₂
  have hAi := high_cross_pairing_input_rate (hKa 0) (hKa 1) (hKa 2) hLu
  have hBi := high_cross_pairing_output_rate (hKb 0) (hKb 1) (hKb 2) hLv
  simp only [a, b, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true] at hAi hBi
  have hsum : (fun x ↦ v x + u x) = w := funext fun _ ↦ add_comm _ _
  unfold highCrossRadianRate
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [hsum, hAi, hBi,
    ha₀, ha₁, ha₂, hb₀, hb₁, hb₂, high_cross_weyl_pairing_eq_integral hT,
    high_cross_weyl_pairing_eq_integral hLu, high_cross_weyl_pairing_eq_integral hLv]
  simp only [crossShiftPair, id_eq, weylFourierOp]
  ring

/-- The mixed radian Weyl pairing of the two free coordinates tends to zero
above the logarithmic scale. The real generator family consists of the free
frequency, the common drift and the cutoff potential, in that order. The
differentiated pairing uses the signed Fourier rates given by
`hasDerivAt_high_cross_radian_evolution`. -/
theorem tendsto_integral_high_cross_radian_evolution
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q qt : ℕ → ℝ → Space → Space → ℂ}
    {g : Fin 3 → ℕ → ℝ → Space → Space → ℂ}
    {Q : ℕ → ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {lam k : ℕ → ℝ → Space → Space → ℝ} {V : ℕ → ℝ → ℝ}
    {N : ℕ → ℝ} {eta B D M C Cq Ct ML : ℝ} {K : Set Space}
    (u v : ℕ → ℝ → SchwartzMap Space ℂ) (Lu Lv : ℕ → ℝ × Space → ℂ)
    (hμsym : μ.map (fun z : Space ↦ -z) = μ)
    (hνsym : ν.map (fun z : Space ↦ -z) = ν)
    (hgreal : ∀ i n t z x, conj (g i n t (-z) x) = g i n t z x)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) ν)
    (hμ₁ : Integrable (fun z : Space ↦ 2 * japaneseBracket z) μ)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hg : ∀ i n t, WeylAmplitudeBounds (g i n t) 1)
    (hqm : ∀ n, Measurable (fun a : ℝ × Space × Space ↦ q n a.1 a.2.1 a.2.2))
    (hgm : ∀ i n, Measurable (fun a : ℝ × Space × Space ↦ g i n a.1 a.2.1 a.2.2))
    (hC : 0 ≤ C) (h₁ : ∀ i n t, (hq n t).C₁ * (hg i n t).C₀ ≤ C)
    (h₀ : ∀ i n t, (hq n t).C₀ * (hg i n t).C₁ ≤ C)
    (h₂ : ∀ i n t, ((hq n t).C₂ * (hg i n t).C₀ + (hq n t).C₀ * (hg i n t).C₂) / 8 +
      (hq n t).C₁ * (hg i n t).C₁ / 4 ≤ C)
    (hCq : 0 ≤ Cq) (hCt : 0 ≤ Ct)
    (hqb : ∀ n t z x, ‖q n t z x‖ ≤ Cq * japaneseBracket x ^ (-1 : ℝ))
    (hqtb : ∀ n t z x, ‖qt n t z x‖ ≤ Ct * japaneseBracket x ^ (-1 : ℝ))
    (hqtm : ∀ n, Measurable (fun a : ℝ × Space × Space ↦ qt n a.1 a.2.1 a.2.2))
    (hQm : ∀ n t, Measurable (Function.uncurry (Q n t)))
    (hA : Integrable A ρ) (hAb : ∀ n t z x, ‖Q n t z x‖ ≤ A z)
    (hK : IsCompact K) (heta : 0 < eta) (hN : Tendsto N atTop atTop) (hN₀ : ∀ n, 0 < N n)
    (hqrec : ∀ n t y x, weylShiftSymbol μ (q n t) y x =
      weylShiftSymbol ρ (Q n t) y x / (lam n t y x : ℂ))
    (hfrec : ∀ n t y x, weylShiftSymbol ν (g 0 n t) y x = (lam n t y x : ℂ))
    (hprec : ∀ n t y x, eta * N n ≤ k n t y x → weylShiftSymbol ν (g 2 n t) y x =
      (lam n t y x : ℂ) * ((V n t / (2 * k n t y x ^ 2) : ℝ) : ℂ))
    (hlam : ∀ n t y x, eta * N n ≤ k n t y x → lam n t y x ≠ 0)
    (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M) (hV : ∀ n t, |V n t| ≤ M)
    (hk : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ k n t y ξ))
    (hk₀ : ∀ n t y ξ, 0 < k n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ weylShiftSymbol ρ (Q n t) y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ weylShiftSymbol ρ (Q n t) y ξ) ⊆ K)
    (hhi : ∀ n t ξ y, y ∈ tsupport (fun x ↦ weylShiftSymbol ρ (Q n t) x ξ) →
      eta * N n ≤ k n t y ξ)
    (hkj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 →
      ∀ y ∈ tsupport (fun x ↦ weylShiftSymbol ρ (Q n t) x ξ),
        ‖iteratedFDeriv ℝ i (fun x ↦ k n t x ξ) y‖ ≤ D * k n t y ξ)
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ i (fun x ↦ weylShiftSymbol ρ (Q n t) x ξ) y‖ ≤ B)
    (hpm : ∀ n, Measurable (fun a : ℝ × Space × Space ↦
      highCrossPotentialAmplitude (k n a.1) (weylShiftSymbol ρ (Q n a.1))
        (V n a.1) a.2.1 a.2.2)) :
    let σ := (volume : Measure ℝ).prod (volume : Measure Space)
    let us (n : ℕ) (a : ℝ × Space) := u n a.1 a.2
    let vs (n : ℕ) (a : ℝ × Space) := v n a.1 a.2
    let w (n : ℕ) (t : ℝ) := u n t + v n t
    let left (i : Fin 3) := if i = 2 then w else u
    let right (i : Fin 3) := if i = 2 then w else v
    let rate (n : ℕ) (t : ℝ) :=
      highCrossWeylPairing μ (qt n t) (u n t) (v n t) +
      highCrossWeylPairing μ (q n t)
        (highCrossRadianRate ν (g 0 n t) (g 1 n t) (g 2 n t) true (u n t) (v n t)
          (fun x ↦ Lu n (t, x))) (v n t) +
      highCrossWeylPairing μ (q n t) (u n t)
        (highCrossRadianRate ν (g 0 n t) (g 1 n t) (g 2 n t) false (v n t) (u n t)
          (fun x ↦ Lv n (t, x)))
    free_of_bounded_frequencies σ us → free_of_bounded_frequencies σ vs →
    (∀ n, Measurable (us n)) → (∀ n, Measurable (vs n)) →
    (∀ n, HasCompactSupport (fun t x ↦ v n t x)) →
    (∀ n, Measurable (Lu n)) → (∀ n, Measurable (Lv n)) →
    (∀ n t, MemLp (fun x ↦ Lu n (t, x)) 2 (volume : Measure Space)) →
    (∀ n, MemLp (Lu n) 2 σ) → (∀ n, MemLp (Lv n) 2 σ) →
    (∀ n, lpNorm (Lu n) 2 σ ≤ ML) → (∀ n, lpNorm (Lv n) 2 σ ≤ ML) →
    (∀ n t, Integrable (highCrossWeylKernel (qt n t) (u n t) (v n t)) (μ.prod volume)) →
    (∀ n t, Integrable (highCrossWeylKernel (q n t) (fun x ↦ Lu n (t, x)) (v n t))
      (μ.prod volume)) →
    (∀ n t, Integrable (highCrossWeylKernel (q n t) (u n t) (fun x ↦ Lv n (t, x)))
      (μ.prod volume)) →
    (∀ i n t, Integrable (highCrossWeylKernel (q n t)
      (weylFourierOp ν (g i n t) (left i n t)) (v n t)) (μ.prod volume)) →
    (∀ i n t, Integrable (highCrossWeylKernel (q n t)
      (u n t) (weylFourierOp ν (g i n t) (right i n t))) (μ.prod volume)) →
    (∀ i n t, Integrable (highCrossWeylKernel (g i n t)
      (weylFourierOp μ (q n t) (u n t)) (right i n t)) (ν.prod volume)) →
    (∀ n t, HasDerivAt (fun a ↦ highCrossWeylPairing μ (q n a) (u n a) (v n a)) (rate n t) t) →
    (∀ n, Integrable (rate n)) →
    Tendsto (fun n ↦ ∫ t, ∫ x, weylFourierOp ρ (Q n t) (u n t) x *
      conj (v n t x)) atTop (𝓝 0) := by
  intro σ us vs w left right rate hu hv hum hvm hcomp hLum hLvm hLus hLu hLv hLuB hLvB
    hKt hKLu hKLv hKleft hKright hKadj hd hrate
  obtain ⟨U, hU⟩ := hu.2.1
  obtain ⟨W, hW⟩ := hv.2.1
  let ws (n : ℕ) (a : ℝ × Space) := w n a.1 a.2
  have hw : free_of_bounded_frequencies σ ws := free_of_bounded_frequencies_add hu hv
  have hwm (n : ℕ) : Measurable (ws n) := (hum n).add (hvm n)
  obtain ⟨UW, hUW⟩ := hw.2.1
  let E (r : Bool) (i : Fin 3) (a b : ℕ → ℝ → SchwartzMap Space ℂ) (n : ℕ) (t : ℝ) :=
    highCrossOrderedDifference μ ν r (q n t) (g i n t) (a n t) (b n t)
  have hE (r : Bool) (i : Fin 3) (a b : ℕ → ℝ → SchwartzMap Space ℂ) (Z : ℝ) :=
    tendsto_integral_high_cross_ordered_sub_principal (μ := μ) (ν := ν)
      (q := q) (f := g i) a b (M := Z) r hq (hg i) hqm (hgm i) hC
      (h₁ i) (h₀ i) (h₂ i) hμ hν
  have hEf := hE false 0 u v W hu hum hvm hv.1 hW
  have hEr := hE true 0 u v W hu hum hvm hv.1 hW
  have hEb := hE false 1 u v W hu hum hvm hv.1 hW
  have hEbr := hE true 1 u v W hu hum hvm hv.1 hW
  have hEp := hE false 2 w v W hw hwm hvm hv.1 hW
  have hEpr := hE true 2 u w UW hu hum hwm hw.1 hUW
  let P (a b : ℕ → ℝ → SchwartzMap Space ℂ) (n : ℕ) (t : ℝ) :=
    crossMidpointPair μ ν (q n t) (g 2 n t) (a n t) (b n t)
  have hP (a b : ℕ → ℝ → SchwartzMap Space ℂ) (X Y : ℝ) :=
    tendsto_integral_high_cross_principal_potential (μ := μ) (ν := ν) (U := X) (W := Y)
      hK heta hN hN₀ hq (hg 2) hqrec hprec hlam hB hD hM hV hk hk₀ hQ hs hhi hkj hQj a b
  have hP₁ := hP w v UW W hpm hwm hvm hw.1 hv.1 hUW hW
  have hP₂ := hP u w U UW hpm hum hwm hu.1 hw.1 hU hUW
  let T (n : ℕ) (t : ℝ) := crossShiftPair μ id (qt n t) (u n t) (v n t)
  let L₁ (n : ℕ) (t : ℝ) := crossShiftPair μ id (q n t) (fun x ↦ Lu n (t, x)) (v n t)
  let L₂ (n : ℕ) (t : ℝ) := crossShiftPair μ id (q n t) (u n t) (fun x ↦ Lv n (t, x))
  have hneg (x : Space) : japaneseBracket x ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
  have hq₀ n t z x := (hqb n t z x).trans (mul_le_of_le_one_right hCq (hneg x))
  have hqt₀ n t z x := (hqtb n t z x).trans (mul_le_of_le_one_right hCt (hneg x))
  have time_limit (s : ℕ → ℝ → Space → Space → ℂ) (Cs Z : ℝ)
      (hs₀ : 0 ≤ Cs) (hsm : ∀ n, Measurable (fun a : ℝ × Space × Space ↦ s n a.1 a.2.1 a.2.2))
      (hb : ∀ n t z x, ‖s n t z x‖ ≤ Cs * japaneseBracket x ^ (-1 : ℝ))
      (y : ℕ → ℝ × Space → ℂ) (hy : ∀ n, MemLp (y n) 2 σ)
      (hyB : ∀ n, lpNorm (y n) 2 σ ≤ Z) :=
    tendsto_iterated_integral_high_cross_order_neg_one (τ := volume) (ν := μ)
      (q := fun n a ↦ s n a.1 a.2.1 a.2.2) (A := fun _ _ ↦ Cs) hu hum hy hyB hsm
      (fun n ↦ .of_forall fun t ↦ .of_forall fun z x ↦ hb n t z x)
      (fun _ ↦ hμ₁.const_mul Cs)
      (integral_nonneg fun z ↦ mul_nonneg hs₀ (mul_nonneg (by norm_num) (japaneseBracket_pos z).le))
      (fun _ ↦ le_rfl)
  have hT : (∀ n, Integrable (T n)) ∧ Tendsto (fun n ↦ ∫ t, T n t) atTop (𝓝 0) :=
    ⟨fun n ↦ integrable_cross_pair_time (hqtm n) hCt (hqt₀ n) (hum n) (hvm n) (hu.1 n) (hv.1 n),
      time_limit qt Ct W hCt hqtm hqtb vs hv.1 hW⟩
  have hL₁ : (∀ n, Integrable (L₁ n)) ∧ Tendsto (fun n ↦ ∫ t, L₁ n t) atTop (𝓝 0) :=
    ⟨fun n ↦ integrable_cross_pair_time (hqm n) hCq (hq₀ n) (hLum n) (hvm n) (hLu n) (hv.1 n),
      tendsto_integral_high_cross_radian_lower_input hμsym hμ₁ hv hvm hLum hLus
        (fun n t ↦ (v n t).memLp 2 (by norm_num) volume) hLu hLuB hqm hCq hqb⟩
  have hL₂ : (∀ n, Integrable (L₂ n)) ∧ Tendsto (fun n ↦ ∫ t, L₂ n t) atTop (𝓝 0) :=
    ⟨fun n ↦ integrable_cross_pair_time (hqm n) hCq (hq₀ n) (hum n) (hLvm n) (hu.1 n) (hLv n),
      time_limit q Cq ML hCq hqm hqb Lv hLv hLvB⟩
  let S (n : ℕ) (t : ℝ) := crossShiftPair ρ id (Q n t) (u n t) (v n t)
  let R (n : ℕ) (t : ℝ) :=
    T n t + Complex.I * (E false 0 u v n t + E true 0 u v n t) +
      (Complex.I * E true 1 u v n t + -Complex.I * E false 1 u v n t) +
      Complex.I * ((E false 2 w v n t + P w v n t) + (E true 2 u w n t + P u w n t)) +
      L₁ n t + L₂ n t
  have hR : (∀ n, Integrable (R n)) ∧ Tendsto (fun n ↦ ∫ t, R n t) atTop (𝓝 0) :=
    integral_limits_add (integral_limits_add (integral_limits_add (integral_limits_add
      (integral_limits_add hT (integral_limits_const_mul Complex.I (integral_limits_add hEf hEr)))
      (integral_limits_add (integral_limits_const_mul Complex.I hEbr)
        (integral_limits_const_mul (-Complex.I) hEb)))
      (integral_limits_const_mul Complex.I
        (integral_limits_add (integral_limits_add hEp hP₁) (integral_limits_add hEpr hP₂))))
      hL₁) hL₂
  refine tendsto_cross_of_integrated_derivative hcomp hd hrate hR.1 (S := S) ?_ hR.2
  intro n t
  have hfree : crossMidpointPair μ ν (q n t) (g 0 n t) (u n t) (v n t) = S n t :=
    integral_high_cross_principal_free_eq (hq n t) (hg 0 n t)
      (fun y x hn ↦ hhi n t x y (subset_tsupport _ hn)) (hlam n t)
      (hqrec n t) (hfrec n t) (u n t) (v n t) (hQm n t) hA (hAb n t)
  have hw_eq : (w n t : Space → ℂ) = (fun x ↦ u n t x + v n t x) :=
    funext fun x ↦ add_apply (u n t) (v n t) x
  have he := cross_radian_rate_pairing_eq (g := fun i ↦ g i n t)
    (u := u n t) (v := v n t) hνsym
    (fun i ↦ hgreal i n t) (hKt n t) (hKLu n t) (hKLv n t)
    (fun i ↦ by
      by_cases hi : i = 2 <;> simpa only [left, hi, ite_true, ite_false, hw_eq]
        using hKleft i n t)
    (fun i ↦ by
      by_cases hi : i = 2 <;> simpa only [right, hi, ite_true, ite_false, hw_eq]
        using hKright i n t)
    (fun i ↦ by
      by_cases hi : i = 2 <;> simpa only [right, hi, ite_true, ite_false, hw_eq]
        using hKadj i n t)
  rw [hfree] at he
  simpa only [rate, R, E, P, T, L₁, L₂, hw_eq, Bool.false_eq_true, ite_false, ite_true,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] using he

end NLW

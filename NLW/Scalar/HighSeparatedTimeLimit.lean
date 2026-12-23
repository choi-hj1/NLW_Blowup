module

public import NLW.Scalar.HighSeparatedWeakAssembly
public import NLW.Scalar.HighSeparatedLogTime
public import NLW.Scalar.HighSignedWeakAssembly
import NLW.Scalar.ShrinkingMollifier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Regularization limits for separated high-frequency currents

The physical weak rows determine the fixed-cutoff midpoint balance.
The logarithmic threshold controls the fast matrix term, and bounded
shift envelopes justify upper-cutoff limits for the paired Weyl terms.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

/-- The real current of two rows satisfying the Bochner weak time equation,
after removing the time mollifier. -/
theorem integral_high_separated_current_of_weak_time_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a₀ a b b₀ : ℝ} {A : ℝ → E →L[ℂ] E} {u v f g : ℝ → E}
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hwu : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a₀ b₀ → (∫ t, deriv φ t • u t) = -(∫ t, φ t • f t))
    (hwv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a₀ b₀ → (∫ t, deriv φ t • v t) = -(∫ t, φ t • g t)) :
    (∫ t, (inner ℂ (u t) (deriv A t (v t))).re +
      (inner ℂ (u t) (A t (g t))).re + (inner ℂ (f t) (A t (v t))).re) = 0 := by
  let T (t : ℝ) := Complex.I • A t
  have hT : ContDiff ℝ 1 T := ContDiff.const_smul Complex.I hA
  have hTs : tsupport T ⊆ Ioo a b := by
    apply subset_trans _ hAs
    apply closure_mono
    intro t ht hzero
    exact ht (by simp [T, hzero])
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)
  have hr₁ (n : ℕ) : r n ≤ 1 := by
    exact (div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  choose ρ hρ using fun n ↦ exists_smooth_mollifier (E := ℝ) (hr n)
  have h := integral_high_signed_current_of_weak_time_rows hab ha hb hT hTs
    tendsto_shrinking_mollifier_radii hr₁ (fun n ↦ (hρ n).1) (fun n ↦ (hρ n).2.2.1)
    (fun n ↦ (hρ n).2.2.2.1) (fun n ↦ (hρ n).2.2.2.2)
    hu hv hf hg hwu hwv
  have hderiv (t : ℝ) : deriv T t = Complex.I • deriv A t :=
    deriv_fun_const_smul Complex.I (hA.differentiable one_ne_zero t)
  have hI (L : E →L[ℂ] E) (w : E) : (Complex.I • L) w = Complex.I • L w := rfl
  simpa only [hderiv, T, hI, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] using h

/-- At any fixed bounded spatial projection, the two physical weak rows give
each real matrix entry of the time-integrated current in free coordinates. -/
theorem integral_high_separated_projected_current_of_weak_rows
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : E →L[ℂ] F) {a₀ a b b₀ : ℝ} {A : Fin 2 → Fin 2 → ℝ → F →L[ℂ] F}
    {z₁ z₂ f₁ f₂ : ℝ → E}
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hz₁ : MemLp z₁ 2 volume) (hz₂ : MemLp z₂ 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₁ t) = -(∫ t, φ t • f₁ t))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₂ t) = -(∫ t, φ t • f₂ t))
    (hA : ∀ i j, ContDiff ℝ 1 (A i j))
    (hAs : ∀ i j, tsupport (A i j) ⊆ Ioo a b) :
    let Y (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (z₁ t)) (P (z₂ t))
    let V (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (f₁ t)) (P (f₂ t))
    ∀ i j, (∫ t, (inner ℂ (Y i t) (deriv (A i j) t (Y j t))).re +
      (inner ℂ (Y i t) (A i j t (V j t))).re +
      (inner ℂ (V i t) (A i j t (Y j t))).re) = 0 := by
  intro Y V i j
  have hmem {x y : ℝ → E} (hx : MemLp x 2 volume) (hy : MemLp y 2 volume) (other : Bool) :
      MemLp (fun t ↦ (if other then highSignPlus else highSignMinus) (P (x t)) (P (y t)))
        2 volume := by
    have h₁ := P.comp_memLp' hx
    have h₂ := (P.comp_memLp' hy).const_smul Complex.I
    cases other
    · change MemLp ((1 / 2 : ℂ) •
        ((fun t ↦ P (x t)) + Complex.I • (fun t ↦ P (y t)))) 2 volume
      exact (h₁.add h₂).const_smul (1 / 2 : ℂ)
    · change MemLp ((1 / 2 : ℂ) •
        ((fun t ↦ P (x t)) - Complex.I • (fun t ↦ P (y t)))) 2 volume
      exact (h₁.sub h₂).const_smul (1 / 2 : ℂ)
  have hw (k : Fin 2) :=
    high_separated_projected_sign_of_weak_rows P
      (hz₁.locallyIntegrable (by norm_num)) (hz₂.locallyIntegrable (by norm_num))
      (hf₁.locallyIntegrable (by norm_num)) (hf₂.locallyIntegrable (by norm_num))
      hw₁ hw₂ (decide (k = 1))
  exact integral_high_separated_current_of_weak_time_rows hab ha hb (hA i j) (hAs i j)
    (hmem hz₁ hz₂ _) (hmem hz₁ hz₂ _) (hmem hf₁ hf₂ _) (hmem hf₁ hf₂ _) (hw i) (hw j)

/-- An order-zero shift amplitude with an integrable shift envelope gives an
absolutely integrable spacetime pairing on joint Fourier L² fields. The shift
parameter can denote a single Weyl shift or the sum of two shifts. -/
theorem integrable_high_separated_shift_kernel
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {A : P → ℝ}
    {q : ℝ → P → Space → ℂ} {u v : ℝ × Space → ℂ}
    (hs : Measurable s)
    (hq : Measurable (fun p : ℝ × P × Space ↦ q p.1 p.2.1 p.2.2))
    (hA : Integrable A σ) (hb : ∀ t z x, ‖q t z x‖ ≤ A z)
    (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) :
    Integrable (fun p : P × (ℝ × Space) ↦
      q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) *
        u (p.2.1, p.2.2 - s p.1) * conj (v p.2)) (σ.prod (τ.prod volume)) := by
  let W (z : P) (p : ℝ × Space) := (p.1, p.2 - s z)
  let K (p : P × (ℝ × Space)) :=
    q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) * u (W p.1 p.2) * conj (v p.2)
  have hW : Measurable (fun p : P × (ℝ × Space) ↦ W p.1 p.2) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.sub (hs.comp measurable_fst))
  have hm : Measurable K :=
    ((hq.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk
      (measurable_snd.snd.sub ((hs.comp measurable_fst).fun_const_smul _))))).mul
      (hu.comp hW)).mul (Complex.continuous_conj.measurable.comp (hv.comp measurable_snd))
  have hp (z : P) : MeasurePreserving (W z) (τ.prod volume) (τ.prod volume) :=
    (MeasurePreserving.id τ).prod (measurePreserving_sub_right volume (s z))
  let G (p : P × (ℝ × Space)) := A p.1 * (‖u (W p.1 p.2)‖ ^ (2 : ℕ) + ‖v p.2‖ ^ (2 : ℕ))
  have hU : Integrable (fun p ↦ ‖u p‖ ^ (2 : ℕ)) (τ.prod (volume : Measure Space)) :=
    hu₂.integrable_norm_pow (by decide)
  have hV : Integrable (fun p ↦ ‖v p‖ ^ (2 : ℕ)) (τ.prod (volume : Measure Space)) :=
    hv₂.integrable_norm_pow (by decide)
  have hGm : AEStronglyMeasurable G (σ.prod (τ.prod volume)) :=
    hA.aestronglyMeasurable.comp_fst.mul
      (((hu.comp hW).norm.pow_const 2).add ((hv.comp measurable_snd).norm.pow_const 2)).aestronglyMeasurable
  have h₀ (z : P) : 0 ≤ A z := (norm_nonneg _).trans (hb 0 z 0)
  have hGi : Integrable G (σ.prod (τ.prod volume)) := by
    apply (integrable_prod_iff hGm).mpr
    have hUi (z : P) : Integrable (fun p ↦ ‖u (W z p)‖ ^ (2 : ℕ)) (τ.prod volume) :=
      (hp z).integrable_comp_of_integrable hU
    refine ⟨.of_forall fun z ↦ by
      simpa only [G, Pi.add_apply] using ((hUi z).add hV).const_mul (A z), ?_⟩
    have he (z : P) : (∫ p, ‖G (z, p)‖ ∂(τ.prod (volume : Measure Space))) =
        A z * ((∫ p, ‖u p‖ ^ (2 : ℕ) ∂(τ.prod (volume : Measure Space))) +
          (∫ p, ‖v p‖ ^ (2 : ℕ) ∂(τ.prod (volume : Measure Space)))) := by
      simp only [G, Real.norm_of_nonneg (mul_nonneg (h₀ z) (add_nonneg (sq_nonneg _) (sq_nonneg _))),
        integral_const_mul]
      rw [integral_add (hUi z) hV]
      have hmap : AEStronglyMeasurable (fun p ↦ ‖u p‖ ^ (2 : ℕ))
          ((τ.prod volume).map (W z)) := by rw [(hp z).map_eq]; exact hU.aestronglyMeasurable
      have hI := integral_map (hp z).measurable.aemeasurable hmap
      rw [(hp z).map_eq] at hI
      rw [← hI]
    simp_rw [he]
    exact hA.mul_const _
  refine hGi.mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  simp only [G, norm_mul, Complex.norm_conj]
  rw [mul_assoc]
  apply mul_le_mul (hb _ _ _) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h₀ _)
  nlinarith only [sq_nonneg (‖u (W p.1 p.2)‖ - ‖v p.2‖),
    sq_nonneg ‖u (W p.1 p.2)‖, sq_nonneg ‖v p.2‖]

/-- Both upper Fourier multipliers can be removed from an absolutely
integrable shift pairing, including the pairing with a combined generator
amplitude for which the positive-order terms have already canceled. -/
theorem tendsto_integral_high_separated_shift_cutoff
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space}
    {q : ℝ → P → Space → ℂ} {u v : ℝ × Space → ℂ} {χ : ℝ → ℝ}
    (hs : Measurable s) (hχ : Continuous χ) (hχ₀ : χ 0 = 1) (hχB : ∀ x, |χ x| ≤ 1)
    (hi : Integrable (fun p : P × (ℝ × Space) ↦
      q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) *
        u (p.2.1, p.2.2 - s p.1) * conj (v p.2)) (σ.prod (τ.prod volume))) :
    let K (p : P × (ℝ × Space)) :=
      q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) *
        u (p.2.1, p.2.2 - s p.1) * conj (v p.2)
    Tendsto (fun n : ℕ ↦ ∫ p,
      ((carrierP χ (n : ℝ)⁻¹ (p.2.2 - s p.1) * carrierP χ (n : ℝ)⁻¹ p.2.2 : ℝ) : ℂ) *
        K p ∂(σ.prod (τ.prod volume))) atTop
      (𝓝 (∫ p, K p ∂(σ.prod (τ.prod volume)))) := by
  intro K
  let m (n : ℕ) (x : Space) := carrierP χ (n : ℝ)⁻¹ x
  let d (n : ℕ) (p : P × (ℝ × Space)) := ((m n (p.2.2 - s p.1) * m n p.2.2 : ℝ) : ℂ)
  have hm (n : ℕ) : Measurable (m n) :=
    hχ.measurable.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul _)
  change Tendsto (fun n ↦ ∫ p, d n p * K p ∂(σ.prod (τ.prod volume))) _ _
  apply tendsto_integral_of_dominated_convergence (fun p ↦ ‖K p‖)
  · intro n
    exact (Complex.continuous_ofReal.measurable.comp (((hm n).comp
      (measurable_snd.snd.sub (hs.comp measurable_fst))).mul
      ((hm n).comp measurable_snd.snd))).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact hi.norm
  · intro n
    apply Eventually.of_forall
    intro p
    have h (x : Space) : |m n x| ≤ 1 := hχB _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by simpa only [one_mul] using mul_le_mul (h _) (h _) (abs_nonneg _) zero_le_one)
  · apply Eventually.of_forall
    intro p
    have h (x : Space) : Tendsto (fun n ↦ m n x) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hj : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * japaneseBracket x) atTop (𝓝 0) := by
        simpa only [zero_mul] using hinv.mul_const (japaneseBracket x)
      change Tendsto (χ ∘ _) _ _
      rw [← hχ₀]
      exact (hχ.tendsto 0).comp hj
    have hprod := (h (p.2.2 - s p.1)).mul (h p.2.2)
    rw [one_mul] at hprod
    simpa only [d, Function.comp_apply, Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.tendsto 1).comp hprod).mul_const (K p)

/-- The logarithmic threshold of the actual decaying physical scale is affine
in slow time and has derivative `δ / a`. -/
theorem hasDerivAt_high_separated_log_threshold {a δ h t : ℝ} (hh : 0 < h) :
    HasDerivAt (fun s ↦ Real.log (1 / (h * Real.exp (-δ * s))) / a) (δ / a) t := by
  have he (s : ℝ) :
      Real.log (1 / (h * Real.exp (-δ * s))) / a = (Real.log (1 / h) + δ * s) / a := by
    simp only [one_div, Real.log_inv, Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h := (((hasDerivAt_id t).const_mul δ).const_add (Real.log (1 / h))).div_const a
  rw [mul_one] at h
  rwa [funext he]

/-- The extra covector dilation coefficient `N'/N` tends uniformly to zero on
positive time. The denominator is bounded below by the time-zero threshold. -/
theorem eventually_uniform_high_separated_log_dilation
    {a δ : ℝ} {h : ℕ → ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hhpos : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≥ (0 : ℝ),
      let N := Real.log (1 / (h n * Real.exp (-δ * t))) / a
      0 < N ∧ 0 ≤ (δ / a) / N ∧ (δ / a) / N < ε := by
  have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hh, hhpos⟩
  have hlog : Tendsto (fun n ↦ Real.log (1 / h n) / a) atTop atTop := by
    simpa only [one_div, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)).atTop_div_const ha
  filter_upwards [hhpos, hlog.eventually_gt_atTop (δ / a / ε)] with n hn hnlarge
  intro t ht
  dsimp only
  have he : Real.log (1 / (h n * Real.exp (-δ * t))) / a =
      Real.log (1 / h n) / a + (δ * t) / a := by
    simp only [one_div, Real.log_inv, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he]
  have h₀ := div_nonneg hδ ha.le
  have h₁ := div_nonneg (mul_nonneg hδ ht) ha.le
  have h₂ := div_nonneg h₀ hε.le
  have hpos := h₂.trans_lt hnlarge
  refine ⟨add_pos_of_pos_of_nonneg hpos h₁, div_nonneg h₀ (add_nonneg hpos.le h₁), ?_⟩
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg hpos h₁)).mpr
  have hbound := (div_lt_iff₀ hε).mp hnlarge
  rw [mul_comm ε]
  exact hbound.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₁) hε.le)

/-- The two ordered products in the matrix current split exactly into the
common-midpoint generator product, the first Weyl corrections, and the two
Taylor remainders. The second generator here is the adjoint amplitude, with
its shift moved after the test shift by product-measure swapping. -/
theorem high_separated_generator_products_split
    (Q G Gadj : Space → Space → Matrix (Fin 2) (Fin 2) ℂ)
    (z w x : Space) (i j : Fin 2) :
    (∑ k, (weylComposeAmplitude (fun r ξ ↦ Q r ξ i k) (fun r ξ ↦ G r ξ k j) z w x +
      weylComposeAmplitude (fun r ξ ↦ Gadj r ξ i k) (fun r ξ ↦ Q r ξ k j) w z x)) =
      (Q z x * G w x + Gadj w x * Q z x) i j +
      (∑ k, (weylShiftCorrection (fun ξ ↦ Q z ξ i k) (fun ξ ↦ G w ξ k j) x z w +
        weylShiftCorrection (fun ξ ↦ Gadj w ξ i k) (fun ξ ↦ Q z ξ k j) x w z)) +
      (∑ k, (weylPairRemainderAmplitude (fun r ξ ↦ Q r ξ i k) (fun r ξ ↦ G r ξ k j) (z, w) x +
        weylPairRemainderAmplitude (fun r ξ ↦ Gadj r ξ i k) (fun r ξ ↦ Q r ξ k j) (w, z) x)) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [weylPairRemainderAmplitude, weylPairTaylorAmplitude]
  ring

/-- On either sheet the entire fast matrix term tends to zero at the
time-dependent logarithmic threshold. The two row indices range over the
same physical free-coordinate field. -/
theorem tendsto_integral_high_separated_fast_matrix_log_time
    {K : Set Space} (hK : IsCompact K) {a δ : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hδ : 0 < δ) (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) {B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    {q g : ℕ → ℝ → Space → Space → ℝ} {q₀ g₀ : ℕ → ℝ → Space → ℝ}
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (hhpos : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hq : ∀ n t, 0 < t → ∀ ξ, ContDiff ℝ ∞ (fun y ↦ q n t y ξ))
    (hg : ∀ n t, 0 < t → ∀ ξ, ContDiff ℝ ∞ (fun y ↦ g n t y ξ))
    (hext : ∀ n t, 0 < t → ∀ ξ y, y ∉ K → q n t y ξ = q₀ n t ξ ∧ g n t y ξ = g₀ n t ξ)
    (hqB : ∀ n t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m ≤ 12,
      ‖iteratedFDeriv ℝ m (fun x ↦ q n t x ξ) y‖ ≤ B)
    (hgD : ∀ n t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m, 1 ≤ m → m ≤ 12 →
      ‖iteratedFDeriv ℝ m (fun x ↦ g n t x ξ) y‖ ≤ D ^ m)
    (other : Bool) {u : Fin 2 → ℕ → ℝ × Space → ℂ}
    (hum : ∀ j n, Measurable (u j n)) :
    let H (n : ℕ) (t : ℝ) := h n * Real.exp (-δ * t)
    let N (n : ℕ) (t : ℝ) := Real.log (1 / H n t) / a
    let τ := (volume : Measure ℝ).restrict (Ioi 0)
    let A (i j : Fin 2) (n : ℕ) (p : ℝ × Space × Space) := highRiccatiShiftAmplitude
      (fun y ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g n p.1 y ξ)) (q n p.1 y ξ))
      (fun ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g₀ n p.1 ξ)) (q₀ n p.1 ξ)) i j p.2.1 p.2.2
    (∀ᶠ n in atTop, ∀ t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) →
      10 * N n t < Real.exp (g n t y ξ)) →
    (∀ j n, MemLp (u j n) 2 (τ.prod volume)) →
    (∀ j n, lpNorm (u j n) 2 (τ.prod volume) ≤ M) →
    (∀ i j n, Measurable (A i j n)) →
    Tendsto (fun n ↦ ∑ i, ∑ j, (∫ x, timeWeylShiftIntegral highSignedShiftMeasure
      (A i j n) (u j n) x * conj (u i n x) ∂(τ.prod volume)).re) atTop (𝓝 0) := by
  intro H N τ A hsep hu huM hAm
  have he (i j : Fin 2) : Tendsto (fun n ↦ (∫ x, timeWeylShiftIntegral highSignedShiftMeasure
      (A i j n) (u j n) x * conj (u i n x) ∂(τ.prod volume)).re) atTop (𝓝 0) := by
    have h := tendsto_integral_high_separated_fast_entry_log_time
      hK ha hδ hV hper hreal hB hD hhpos hh hq hg hext hqB hgD other i j
      (hum j) hsep (hu j) (hu i) (huM j) (huM i) (hAm i j)
    simpa only [A, H, τ, Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp h
  simpa only [Fin.sum_univ_two, add_zero] using ((he 0 0).add (he 0 1)).add
    ((he 1 0).add (he 1 1))

/-- Projection of a pair of negatively weighted Fourier representatives
gives precisely the common upper cutoff of their unweighted free sign.
This also applies to the distributional rates of the two physical rows. -/
theorem high_separated_upper_cutoff_sign_ae
    {R b : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (m : ℕ)
    {z₁ z₂ : Lp ℂ 2 (volume : Measure Space)} {u v : Space → ℂ}
    (hu : z₁ =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ m)⁻¹ • u ξ)
    (hv : z₂ =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ m)⁻¹ • v ξ)
    (other : Bool) :
    let P := highSignedUpperCutoff hR hb hχm hχ hzero m
    let sign := if other then highSignPlus else highSignMinus
    (sign (P z₁) (P z₂) : Lp ℂ 2 (volume : Measure Space)) =ᵐ[volume]
      fun ξ ↦ carrierP χ R⁻¹ ξ • (if other then highSignPlus else highSignMinus) (u ξ) (v ξ) := by
  intro P sign
  have h₁ := highSignedUpperCutoff_of_weighted_slice hR hb hχm hχ hzero m hu
  have h₂ := highSignedUpperCutoff_of_weighted_slice hR hb hχm hχ hzero m hv
  change P z₁ =ᵐ[volume] _ at h₁
  change P z₂ =ᵐ[volume] _ at h₂
  cases other
  · change ((1 / 2 : ℂ) • (P z₁ + Complex.I • P z₂) : Lp ℂ 2 volume) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (P z₁ + Complex.I • P z₂),
      Lp.coeFn_add (P z₁) (Complex.I • P z₂), Lp.coeFn_smul Complex.I (P z₂), h₁, h₂]
      with ξ hhalf hadd hI hξ₁ hξ₂
    simp only [Pi.smul_apply, Pi.add_apply] at hhalf hadd hI
    rw [hhalf, hadd, hI, hξ₁, hξ₂]
    simp only [Bool.false_eq_true, ↓reduceIte, highSignMinus, Complex.real_smul, smul_eq_mul]
    ring
  · change ((1 / 2 : ℂ) • (P z₁ - Complex.I • P z₂) : Lp ℂ 2 volume) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (P z₁ - Complex.I • P z₂),
      Lp.coeFn_sub (P z₁) (Complex.I • P z₂), Lp.coeFn_smul Complex.I (P z₂), h₁, h₂]
      with ξ hhalf hsub hI hξ₁ hξ₂
    simp only [Pi.smul_apply, Pi.sub_apply] at hhalf hsub hI
    rw [hhalf, hsub, hI, hξ₁, hξ₂]
    simp only [↓reduceIte, highSignPlus, Complex.real_smul, smul_eq_mul]
    ring

/-- After subtracting the principal product of an order-zero test and an
order-one generator, the ordered midpoint product has an integrable
shift envelope of order zero under moment bounds. -/
theorem norm_high_separated_ordered_sub_principal_le
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    {C : ℝ} (hC : 0 ≤ C) (h₁ : hq.C₁ * hf.C₀ ≤ C) (h₀ : hq.C₀ * hf.C₁ ≤ C)
    (h₂ : (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4 ≤ C)
    (z w x : Space) :
    ‖weylComposeAmplitude q f z w x - q z x * f w x‖ ≤
      (C * ‖w‖ + C * ‖z‖) / 2 +
        C * ((2 * japaneseBracket z) ^ (6 : ℕ) * (2 * japaneseBracket w) ^ (6 : ℕ)) := by
  have he : weylComposeAmplitude q f z w x - q z x * f w x =
      weylShiftCorrection (q z) (f w) x z w + weylPairRemainderAmplitude q f (z, w) x := by
    simp only [weylPairRemainderAmplitude, weylPairTaylorAmplitude]
    ring
  have hn := norm_weyl_pair_remainder_amplitude_le hq hf (by norm_num) (by norm_num) (z, w) x
  have hx : japaneseBracket x ^ ((0 : ℝ) + 1 - 2) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x)
    norm_num
  have hW : 0 ≤ (2 * japaneseBracket z) ^ (6 : ℕ) * (2 * japaneseBracket w) ^ (6 : ℕ) :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)
      (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos w).le) _)
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_high_quadratic_order_zero_first_correction_le hq hf x z w).trans ?_)
    (hn.trans ?_)
  · exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w))
        (mul_le_mul_of_nonneg_right h₀ (norm_nonneg z))) (by norm_num)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hW)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _)).trans
      (mul_le_of_le_one_right (mul_nonneg hC hW) hx)

/-- The exact ordered product minus its principal product allows upper
Fourier cutoff removal on spacetime L² at fixed physical scale. The
assumptions use the actual order-zero and order-one symbol bounds. -/
theorem tendsto_integral_high_separated_ordered_sub_principal_cutoff
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℝ → Space → Space → ℂ} {u v : ℝ × Space → ℂ} {χ : ℝ → ℝ} {C : ℝ}
    (hq : ∀ t, WeylAmplitudeBounds (q t) 0) (hf : ∀ t, WeylAmplitudeBounds (f t) 1)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hfm : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (h₁ : ∀ t, (hq t).C₁ * (hf t).C₀ ≤ C)
    (h₀ : ∀ t, (hq t).C₀ * (hf t).C₁ ≤ C)
    (h₂ : ∀ t, ((hq t).C₂ * (hf t).C₀ + (hq t).C₀ * (hf t).C₂) / 8 +
      (hq t).C₁ * (hf t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (6 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (6 : ℕ)) ν)
    (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume))
    (hχ : Continuous χ) (hχ₀ : χ 0 = 1) (hχB : ∀ x, |χ x| ≤ 1) :
    let s (z : Space × Space) := z.1 + z.2
    let a (t : ℝ) (z : Space × Space) (x : Space) :=
      weylComposeAmplitude (q t) (f t) z.1 z.2 x - q t z.1 x * f t z.2 x
    let K (p : (Space × Space) × (ℝ × Space)) := a p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) *
      u (p.2.1, p.2.2 - s p.1) * conj (v p.2)
    Tendsto (fun n : ℕ ↦ ∫ p,
      ((carrierP χ (n : ℝ)⁻¹ (p.2.2 - s p.1) * carrierP χ (n : ℝ)⁻¹ p.2.2 : ℝ) : ℂ) *
        K p ∂((μ.prod ν).prod (τ.prod volume))) atTop
      (𝓝 (∫ p, K p ∂((μ.prod ν).prod (τ.prod volume)))) := by
  intro s a K
  let W (z : Space) := (2 * japaneseBracket z) ^ (6 : ℕ)
  have hW (z : Space) : japaneseBracket z ≤ W z := by
    have hz : 1 ≤ 2 * japaneseBracket z := by linarith only [one_le_japaneseBracket z]
    exact (by linarith only [japaneseBracket_pos z] : japaneseBracket z ≤ 2 * japaneseBracket z).trans
      (le_self_pow₀ hz (by decide))
  have hmaj (t : ℝ) (z : Space × Space) (x : Space) : ‖a t z x‖ ≤ (2 * C) * (W z.1 * W z.2) := by
    have hA (j k : Space) : ‖j‖ ≤ W j * W k :=
      (norm_le_japaneseBracket j).trans ((hW j).trans
        (le_mul_of_one_le_right ((japaneseBracket_pos j).le.trans (hW j))
          ((one_le_japaneseBracket k).trans (hW k))))
    have hB := hA z.2 z.1
    rw [mul_comm (W z.2)] at hB
    have hb := add_le_add (mul_le_mul_of_nonneg_left hB hC)
      (mul_le_mul_of_nonneg_left (hA z.1 z.2) hC)
    exact (norm_high_separated_ordered_sub_principal_le (hq t) (hf t) hC
      (h₁ t) (h₀ t) (h₂ t) z.1 z.2 x).trans
        (show (C * ‖z.2‖ + C * ‖z.1‖) / 2 + C * (W z.1 * W z.2) ≤
            (2 * C) * (W z.1 * W z.2) by linarith only [hb])
  have hS : Measurable s := measurable_fst.add measurable_snd
  have ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2) := by
    have hz : Measurable (fun p : ℝ × (Space × Space) × Space ↦ p.2.1.1) :=
      measurable_snd.fst.fst
    have hw : Measurable (fun p : ℝ × (Space × Space) × Space ↦ p.2.1.2) :=
      measurable_snd.fst.snd
    dsimp only [a, weylComposeAmplitude]
    exact ((hqm.comp (measurable_fst.prodMk (hz.prodMk
      (measurable_snd.snd.add (hw.fun_const_smul _))))).mul
      (hfm.comp (measurable_fst.prodMk (hw.prodMk
        (measurable_snd.snd.sub (hz.fun_const_smul _)))))).sub
      ((hqm.comp (measurable_fst.prodMk (hz.prodMk measurable_snd.snd))).mul
        (hfm.comp (measurable_fst.prodMk (hw.prodMk measurable_snd.snd))))
  exact tendsto_integral_high_separated_shift_cutoff hS hχ hχ₀ hχB
    (integrable_high_separated_shift_kernel hS ha ((hμ.mul_prod hν).const_mul (2 * C))
      hmaj hu hv hu₂ hv₂)

private theorem high_separated_weyl_input_congr
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ} {u v : Space → ℂ}
    (hu : Measurable u) (hv : Measurable v) (he : u =ᵐ[volume] v) :
    weylFourierOp μ q u =ᵐ[volume] weylFourierOp μ q v := by
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hm := measurableSet_eq_fun (hu.comp hs) (hv.comp hs)
  have ht : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂μ, u (x - z) = v (x - z) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun z ↦ (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae he
  filter_upwards [ht] with x hx
  exact integral_congr_ae (hx.mono fun z hz ↦ congrArg
    (fun c ↦ q z (x - (1 / 2 : ℝ) • z) * c) hz)

/-- A Weyl test on spatial Fourier L² has the midpoint pairing of any
measurable representatives of the two tested slots. -/
theorem high_separated_weyl_inner_of_ae
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ} {u v : Space → ℂ}
    {U V : Lp ℂ 2 (volume : Measure Space)}
    {A : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)}
    (hA : A U =ᵐ[volume] weylFourierOp μ q U)
    (hu : U =ᵐ[volume] u) (hv : V =ᵐ[volume] v) (hum : Measurable u)
    (hi : Integrable (highCrossWeylKernel q u v) (μ.prod volume)) :
    inner ℂ V (A U) = highCrossWeylPairing μ q u v := by
  rw [L2.inner_def, high_cross_weyl_pairing_eq_integral hi]
  apply integral_congr_ae
  filter_upwards [hA.trans (high_separated_weyl_input_congr
    (Lp.stronglyMeasurable U).measurable hum hu), hv] with x hUx hVx
  change (inner ℂ (V x) ((A U) x)) = _
  rw [hUx, hVx]
  simp only [RCLike.inner_apply]

/-- The fixed-cutoff current in the free coordinates, expressed directly as
midpoint Weyl pairings of the physical Fourier representatives. -/
theorem integral_high_separated_projected_weyl_current
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {μ : Measure Space} [SFinite μ]
    (P : E →L[ℂ] Lp ℂ 2 (volume : Measure Space))
    {a₀ a b b₀ : ℝ}
    {A : Fin 2 → Fin 2 → ℝ → Lp ℂ 2 (volume : Measure Space) →L[ℂ]
      Lp ℂ 2 (volume : Measure Space)}
    {q qt : Fin 2 → Fin 2 → ℝ → Space → Space → ℂ}
    {z₁ z₂ f₁ f₂ : ℝ → E} {u v : Fin 2 → ℝ → Space → ℂ}
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hz₁ : MemLp z₁ 2 volume) (hz₂ : MemLp z₂ 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₁ t) = -(∫ t, φ t • f₁ t))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₂ t) = -(∫ t, φ t • f₂ t))
    (hA : ∀ i j, ContDiff ℝ 1 (A i j))
    (hAs : ∀ i j, tsupport (A i j) ⊆ Ioo a b)
    (hOp : ∀ i j t (U : Lp ℂ 2 (volume : Measure Space)),
      A i j t U =ᵐ[volume] weylFourierOp μ (q i j t) U)
    (hOpt : ∀ i j t (U : Lp ℂ 2 (volume : Measure Space)),
      deriv (A i j) t U =ᵐ[volume] weylFourierOp μ (qt i j t) U)
    (hum : ∀ i t, Measurable (u i t)) (hvm : ∀ i t, Measurable (v i t)) :
    let Y (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (z₁ t)) (P (z₂ t))
    let V (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (f₁ t)) (P (f₂ t))
    (∀ i, ∀ᵐ t ∂volume, Y i t =ᵐ[volume] u i t) →
    (∀ i, ∀ᵐ t ∂volume, V i t =ᵐ[volume] v i t) →
    (∀ i j, ∀ᵐ t ∂volume, Integrable (highCrossWeylKernel (qt i j t) (u j t) (u i t))
      (μ.prod volume)) →
    (∀ i j, ∀ᵐ t ∂volume, Integrable (highCrossWeylKernel (q i j t) (v j t) (u i t))
      (μ.prod volume)) →
    (∀ i j, ∀ᵐ t ∂volume, Integrable (highCrossWeylKernel (q i j t) (u j t) (v i t))
      (μ.prod volume)) →
    ∀ i j, (∫ t, (highCrossWeylPairing μ (qt i j t) (u j t) (u i t)).re +
      (highCrossWeylPairing μ (q i j t) (v j t) (u i t)).re +
      (highCrossWeylPairing μ (q i j t) (u j t) (v i t)).re) = 0 := by
  intro Y V hu hv hIt hIr hIl i j
  have h := integral_high_separated_projected_current_of_weak_rows P
    hab ha hb hz₁ hz₂ hf₁ hf₂ hw₁ hw₂ hA hAs i j
  rw [← h]
  apply integral_congr_ae
  filter_upwards [hu i, hu j, hv i, hv j, hIt i j, hIr i j, hIl i j]
    with t hui huj hvi hvj ht hr hl
  change _ = (inner ℂ (Y i t) (deriv (A i j) t (Y j t))).re +
    (inner ℂ (Y i t) (A i j t (V j t))).re + (inner ℂ (V i t) (A i j t (Y j t))).re
  rw [high_separated_weyl_inner_of_ae (hOpt i j t (Y j t)) huj hui (hum j t) ht,
    high_separated_weyl_inner_of_ae (hOp i j t (V j t)) hvj hui (hvm j t) hr,
    high_separated_weyl_inner_of_ae (hOp i j t (Y j t)) huj hvi (hum j t) hl]

end NLW

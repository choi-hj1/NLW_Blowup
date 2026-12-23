module

public import NLW.Scalar.TerminalMoment

import NLW.Scalar.FourierField
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier envelopes of a compact spatial window symbol

The Fourier transform acts only on the spatial argument. Derivatives in the
window center pass through its defining integral over the common compact support.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff RealInnerProductSpace

/-- The spatial Fourier transform of a window symbol, in frequency and center order. -/
@[expose] noncomputable def windowSpatialFourier (q : Space → Space → ℂ) (l z : Space) : ℂ :=
  𝓕 (fun y ↦ q y z) l

private theorem hasFDerivAt_window_fourier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    {q : Space → Space → E} {K : Set Space} (hK : IsCompact K)
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (hs : ∀ y ∉ K, ∀ z, q y z = 0) (l z : Space) :
    HasFDerivAt (fun w ↦ 𝓕 (fun y ↦ q y w) l)
      (𝓕 (fun y ↦ fderiv ℝ (q y) z) l) z := by
  let k (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫) * Complex.I)
  let F (w y : Space) := k y • q y w
  have hF : ContDiff ℝ 1 (Function.uncurry F) := by
    change ContDiff ℝ 1 (fun p : Space × Space ↦ k p.2 • q p.2 p.1)
    have hk : ContDiff ℝ 1 (fun p : Space × Space ↦ k p.2) := by
      dsimp only [k]
      have hr : ContDiff ℝ 1 (fun p : Space × Space ↦ -2 * Real.pi * ⟪p.2, l⟫) := by
        exact contDiff_const.mul (((innerSL ℝ).flip l).contDiff.comp contDiff_snd)
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const)
    exact hk.smul (hq.comp (contDiff_snd.prodMk contDiff_fst))
  have hD (y : Space) : fderiv ℝ (fun w ↦ F w y) z = k y • fderiv ℝ (q y) z := by
    have hy : ContDiff ℝ 1 (q y) := hq.comp (contDiff_const.prodMk contDiff_id)
    exact (((hy.differentiable one_ne_zero z).hasFDerivAt).const_smul (k y)).fderiv
  have hInt := hasFDerivAt_integral_of_contDiffOn
    (μ := (volume : Measure Space)) (f := F) (x₀ := z)
    univ_mem hK hK.measure_ne_top (Subset.rfl) hF.contDiffOn
  simp_rw [hD] at hInt
  simp_rw [Real.fourier_eq']
  change HasFDerivAt (fun w ↦ ∫ y, F w y) (∫ y, k y • fderiv ℝ (q y) z) z
  have hF₀ (w : Space) : (∫ y in K, F w y) = ∫ y, F w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      change k y • q y w = 0
      rw [hs y hy, smul_zero]
  have hD₀ : (∫ y in K, k y • fderiv ℝ (q y) z) = ∫ y, k y • fderiv ℝ (q y) z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp only [show q y = 0 from funext (hs y hy), fderiv_zero, Pi.zero_apply, smul_zero]
  rwa [funext hF₀, hD₀] at hInt

private theorem contDiff_window_z_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : Space → Space → E}
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) :
    ContDiff ℝ ∞ (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun p : Space × Space ↦ q p.1)) :=
    hq.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hf.fderiv contDiff_snd (show ∞ + 1 ≤ ∞ from le_rfl)

/-- The first and second center derivatives are spatial Fourier transforms of the
corresponding center derivatives of the physical symbol. -/
theorem window_spatial_fourier_z_derivatives {q : Space → Space → ℂ} {K : Set Space}
    (hK : IsCompact K) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hs : ∀ z, tsupport (fun y ↦ q y z) ⊆ K) (l z : Space) :
    HasFDerivAt (windowSpatialFourier q l)
      (𝓕 (fun y ↦ fderiv ℝ (q y) z) l) z ∧
    HasFDerivAt (fderiv ℝ (windowSpatialFourier q l))
      (𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z) l) z := by
  have hs₀ (y : Space) (hy : y ∉ K) (w : Space) : q y w = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x ↦ q x w) (fun h ↦ hy (hs w h))
  have hfirst (w : Space) : HasFDerivAt (windowSpatialFourier q l)
      (𝓕 (fun y ↦ fderiv ℝ (q y) w) l) w :=
    hasFDerivAt_window_fourier hK (hq.of_le (by simp)) hs₀ l w
  refine ⟨hfirst z, ?_⟩
  rw [show fderiv ℝ (windowSpatialFourier q l) =
    (fun w ↦ 𝓕 (fun y ↦ fderiv ℝ (q y) w) l) from funext fun w ↦ (hfirst w).fderiv]
  exact hasFDerivAt_window_fourier hK
    ((contDiff_window_z_fderiv hq).of_le (by simp))
    (fun y hy w ↦ by simp only [show q y = 0 from funext (hs₀ y hy), fderiv_zero, Pi.zero_apply]) l z

private theorem norm_fourier_le_window_decay {K : Set Space} (hK : IsCompact K)
    {f : Space → ℂ} (hf : ContDiff ℝ 8 f) (hs : tsupport f ⊆ K) {L : ℝ}
    (hL : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L) (l : Space) :
    ‖𝓕 f l‖ ≤ (4112 * (9 * volume.real K)) * L * japaneseBracket l ^ (-8 : ℤ) := by
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  have hd (n : ℕ) (hn : n ∈ Finset.range 9) :
      (∫ y, ‖iteratedFDeriv ℝ n f y‖) ≤ volume.real K * L := by
    have hn8 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hi : Integrable (iteratedFDeriv ℝ n f) :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hn8)).integrable_of_hasCompactSupport
        (hcs.iteratedFDeriv n)
    have hz (y : Space) (hy : y ∉ K) : ‖iteratedFDeriv ℝ n f y‖ = 0 := by
      by_contra h
      exact hy (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) n
        (show y ∈ Function.support (iteratedFDeriv ℝ n f) from
          fun he ↦ h (by rw [he, norm_zero]))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hi.norm.integrableOn
        (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
        (fun y _ ↦ hL n hn8 y)
  have hb : japaneseBracket l ^ 8 * ‖𝓕 f l‖ ≤ (4112 * (9 * volume.real K)) * L := by
    calc
      _ ≤ 4112 * ∑ n ∈ Finset.range 9, ∫ y, ‖iteratedFDeriv ℝ n f y‖ :=
        japaneseBracket_pow_eight_mul_norm_fourier_le hf hcs l
      _ ≤ 4112 * ∑ _n ∈ Finset.range 9, volume.real K * L :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [zpow_neg]
  change ‖𝓕 f l‖ ≤ _ * (japaneseBracket l ^ (8 : ℕ))⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (japaneseBracket_pos l) _)).2 (by rwa [mul_comm])

private theorem fourier_window_clm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : Space → Space →L[ℝ] E}
    (hf : Integrable f) (l v : Space) :
    (𝓕 f l) v = 𝓕 (fun y ↦ f y v) l := by
  simp_rw [Real.fourier_eq]
  rw [ContinuousLinearMap.integral_apply ((Real.fourierIntegral_convergent_iff l).2 hf)]
  rfl

private theorem norm_fourier_window_clm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : Space → Space →L[ℝ] E}
    (hf : Integrable f) (l : Space) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖𝓕 (fun y ↦ f y v) l‖ ≤ M * ‖v‖) : ‖𝓕 f l‖ ≤ M :=
  (𝓕 f l).opNorm_le_bound hM fun v ↦ (fourier_window_clm_apply hf l v).symm ▸ h v

private theorem window_fourier_decay_clm {K : Set Space} (hK : IsCompact K)
    {f : Space → Space →L[ℝ] ℂ} (hf : ContDiff ℝ 8 f) (hs : tsupport f ⊆ K)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L)
    (l : Space) :
    ‖𝓕 f l‖ ≤ (4112 * (9 * volume.real K)) * L * japaneseBracket l ^ (-8 : ℤ) := by
  apply norm_fourier_window_clm_le
    (hf.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hs))
    l (by positivity)
  intro v
  have hv : tsupport (fun y ↦ f y v) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    exact hs (subset_tsupport f (fun hz ↦ hy (congrArg (fun T : Space →L[ℝ] _ ↦ T v) hz)))
  calc
    _ ≤ (4112 * (9 * volume.real K)) * (‖v‖ * L) * japaneseBracket l ^ (-8 : ℤ) :=
      norm_fourier_le_window_decay hK (hf.clm_apply contDiff_const) hv
        (fun n hn y ↦ (norm_iteratedFDeriv_clm_apply_const (c := v) hf.contDiffAt
          (by exact_mod_cast hn)).trans (mul_le_mul_of_nonneg_left (hL n hn y) (norm_nonneg _))) l
    _ = _ := by ring

/-- Compact spatial support and mixed derivative bounds through orders eight
and two give a common order-eight decay majorant for the symbol and its first
two center derivatives. The constant depends only on the spatial support. -/
theorem exists_window_spatial_fourier_decay {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : Space → Space → ℂ} {L : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (Function.uncurry q) → (∀ z, tsupport (fun y ↦ q y z) ⊆ K) →
      (∀ n ≤ 8, ∀ y z, ‖iteratedFDeriv ℝ n (fun x ↦ q x z) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y z, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (q x) z) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y z,
        ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (q x)) z) y‖ ≤ L) →
      ∀ l z, ‖windowSpatialFourier q l z‖ ≤ C * L * japaneseBracket l ^ (-8 : ℤ) ∧
        ‖fderiv ℝ (windowSpatialFourier q l) z‖ ≤ C * L * japaneseBracket l ^ (-8 : ℤ) ∧
        ‖fderiv ℝ (fderiv ℝ (windowSpatialFourier q l)) z‖ ≤
          C * L * japaneseBracket l ^ (-8 : ℤ) := by
  refine ⟨4112 * (9 * volume.real K), by positivity, ?_⟩
  intro q L hL hq hs hb₀ hb₁ hb₂ l z
  have hfirst := contDiff_window_z_fderiv hq
  have hsecond := contDiff_window_z_fderiv (q := fun y ↦ fderiv ℝ (q y)) hfirst
  have hq₀ (y : Space) (hy : y ∉ K) : q y = 0 := by
    funext w
    exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ q x w) (fun h ↦ hy (hs w h))
  have hs₁ : tsupport (fun y ↦ fderiv ℝ (q y) z) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra h
    exact hy (by simp only [hq₀ y h, fderiv_zero, Pi.zero_apply])
  have hs₂ : tsupport (fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra h
    exact hy (by simp only [hq₀ y h, fderiv_zero, Pi.zero_apply])
  have hc₁ : ContDiff ℝ 8 (fun y ↦ fderiv ℝ (q y) z) :=
    (hfirst.of_le (by simp : (8 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const)
  have hc₂ : ContDiff ℝ 8 (fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z) :=
    (hsecond.of_le (by simp : (8 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hD, hD₂⟩ := window_spatial_fourier_z_derivatives hK hq hs l z
  rw [hD.fderiv, hD₂.fderiv]
  refine ⟨norm_fourier_le_window_decay hK
    ((hq.of_le (by simp : (8 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const))
    (hs z) (fun n hn y ↦ hb₀ n hn y z) l,
    window_fourier_decay_clm hK hc₁ hs₁ hL (fun n hn y ↦ hb₁ n hn y z) l, ?_⟩
  apply norm_fourier_window_clm_le
    (hc₂.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hs₂))
    l (by positivity)
  intro v
  have hv : tsupport (fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z v) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    exact hs₂ (subset_tsupport _ (fun hz ↦ hy (congrArg (fun T : Space →L[ℝ] _ ↦ T v) hz)))
  calc
    _ ≤ (4112 * (9 * volume.real K)) * (‖v‖ * L) * japaneseBracket l ^ (-8 : ℤ) :=
      window_fourier_decay_clm hK (hc₂.clm_apply contDiff_const) hv
        (mul_nonneg (norm_nonneg _) hL)
        (fun n hn y ↦ (norm_iteratedFDeriv_clm_apply_const (c := v) hc₂.contDiffAt
          (by exact_mod_cast hn)).trans
            (mul_le_mul_of_nonneg_left (hb₂ n hn y z) (norm_nonneg _))) l
    _ = _ := by ring

/-- The spatial Fourier density of a jointly measurable symbol is jointly measurable
in the spatial frequency and the window center. -/
theorem measurable_window_spatial_fourier {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (windowSpatialFourier q)) := by
  change Measurable (fun p : Space × Space ↦ 𝓕 (fun y ↦ q y p.2) p.1)
  simp_rw [Real.fourier_eq']
  have hk : Continuous (fun p : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * ⟪p.1, p.2⟫) * Complex.I)) := by fun_prop
  have hm := (hk.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).smul
    (hq.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem integrable_window_decay_weight (j : ℤ) (hj : j ≤ -4) :
    Integrable (fun l : Space ↦ japaneseBracket l ^ j) := by
  refine integrable_japaneseBracket_neg_four.mono'
    (lipschitzWith_japaneseBracket.continuous.zpow₀ j
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).aestronglyMeasurable
    (.of_forall fun l ↦ ?_)
  rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos l).le j)]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket l) hj

/-- The actual spatial Fourier density has continuous nonnegative envelopes for
its value and Hessian, each a constant times the inverse eighth power of the
Japanese bracket. Their weighted mass is bounded linearly by the mixed derivative
bound, with constants depending only on the common compact spatial support. -/
theorem exists_window_spatial_fourier_envelopes {K : Set Space} (hK : IsCompact K) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {q : Space → Space → ℂ} {L : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (Function.uncurry q) → (∀ z, tsupport (fun y ↦ q y z) ⊆ K) →
      (∀ n ≤ 8, ∀ y z, ‖iteratedFDeriv ℝ n (fun x ↦ q x z) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y z, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (q x) z) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y z,
        ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (q x)) z) y‖ ≤ L) →
      ∃ A B : Space → ℝ,
        (∀ l, A l = C * L * japaneseBracket l ^ (-8 : ℤ) ∧ B l = A l) ∧
        Continuous A ∧ Continuous B ∧ (∀ l, 0 ≤ A l ∧ 0 ≤ B l) ∧
        (∀ l z, ‖windowSpatialFourier q l z‖ ≤ A l ∧
          ‖fderiv ℝ (windowSpatialFourier q l) z‖ ≤ A l ∧
          ‖fderiv ℝ (fderiv ℝ (windowSpatialFourier q l)) z‖ ≤ B l) ∧
        Integrable A ∧ Integrable (fun l ↦ ‖l‖ ^ 2 * A l) ∧ Integrable B ∧
        Integrable (fun l ↦ (1 + ‖l‖ ^ 2) * A l + B l) ∧
        (∫ l, (1 + ‖l‖ ^ 2) * A l + B l) ≤ D * L := by
  obtain ⟨C, hC, hdecay⟩ := exists_window_spatial_fourier_decay hK
  let w (l : Space) := japaneseBracket l ^ (-4 : ℤ)
  have hw₀ (l : Space) : 0 ≤ w l := zpow_nonneg (japaneseBracket_pos l).le _
  have hw : Integrable w := integrable_japaneseBracket_neg_four
  refine ⟨C, (2 * C) * (∫ l, w l), hC,
    mul_nonneg (by positivity) (integral_nonneg hw₀), ?_⟩
  intro q L hL hq hs hb₀ hb₁ hb₂
  let A (l : Space) := C * L * japaneseBracket l ^ (-8 : ℤ)
  have hA₀ (l : Space) : 0 ≤ A l :=
    mul_nonneg (mul_nonneg hC hL) (zpow_nonneg (japaneseBracket_pos l).le _)
  have hcA : Continuous A := continuous_const.mul
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne'))
  have hiA : Integrable A := (integrable_window_decay_weight (-8) (by norm_num)).const_mul _
  have hweight (l : Space) : (1 + ‖l‖ ^ 2) * A l = C * L * japaneseBracket l ^ (-6 : ℤ) := by
    have hsq : 1 + ‖l‖ ^ 2 = japaneseBracket l ^ (2 : ℤ) := by
      rw [zpow_ofNat, japaneseBracket, Real.sq_sqrt (by positivity)]
    rw [hsq]
    change japaneseBracket l ^ (2 : ℤ) * (C * L * japaneseBracket l ^ (-8 : ℤ)) = _
    rw [mul_left_comm, ← zpow_add₀ (japaneseBracket_pos l).ne']
    rfl
  have hiW : Integrable (fun l ↦ (1 + ‖l‖ ^ 2) * A l) := by
    simp_rw [hweight]
    exact (integrable_window_decay_weight (-6) (by norm_num)).const_mul _
  have hiA₂ : Integrable (fun l ↦ ‖l‖ ^ 2 * A l) :=
    (hiW.sub hiA).congr (.of_forall fun l ↦ by change (1 + ‖l‖ ^ 2) * A l - A l = _; ring)
  refine ⟨A, A, fun l ↦ ⟨rfl, rfl⟩, hcA, hcA, fun l ↦ ⟨hA₀ l, hA₀ l⟩,
    hdecay hL hq hs hb₀ hb₁ hb₂, hiA, hiA₂, hiA, hiW.add hiA, ?_⟩
  have hle (l : Space) : (1 + ‖l‖ ^ 2) * A l + A l ≤ (2 * (C * L)) * w l := by
    rw [hweight]
    change C * L * japaneseBracket l ^ (-6 : ℤ) +
        C * L * japaneseBracket l ^ (-8 : ℤ) ≤ _
    calc
      _ ≤ C * L * w l + C * L * w l :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (one_le_japaneseBracket l) (by norm_num)) (mul_nonneg hC hL))
          (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (one_le_japaneseBracket l) (by norm_num)) (mul_nonneg hC hL))
      _ = _ := by ring
  calc
    _ ≤ ∫ l, (2 * (C * L)) * w l :=
      integral_mono_of_nonneg (.of_forall fun l ↦
        add_nonneg (mul_nonneg (by positivity) (hA₀ l)) (hA₀ l))
        (hw.const_mul _) (.of_forall hle)
    _ = _ := by rw [integral_const_mul]; ring

end NLW

module

public import NLW.Scalar.WindowSharp
public import NLW.Scalar.WindowMatrixEnvelope

import NLW.Scalar.FourierField
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp Weyl bounds for physical matrix symbols

Fourier inversion recovers the physical matrix in each frozen multiplier,
so its pointwise norm and positivity transfer to the window average.
The envelope estimate uses finite regularity: the center Hessian has eight
spatial derivatives, obtained from the joint derivatives through order ten.
-/

public section

namespace NLW

open Filter MeasureTheory Set WithLp FourierTransform
open scoped ContDiff ComplexOrder InnerProductSpace RealInnerProductSpace

local notation "V" => (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 V)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem norm_iteratedFDeriv_spatial_slice_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space × Space → F} {N : ℕ∞ω} (hf : ContDiff ℝ N f)
    {n : ℕ} (hn : n ≤ N) (x z : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (y, z)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x, z)‖ := by
  let I := ContinuousLinearMap.inl ℝ Space Space
  have hI : ‖I‖ ≤ 1 := I.opNorm_le_bound zero_le_one fun y ↦ by
    change ‖(y, (0 : Space))‖ ≤ 1 * ‖y‖
    simp
  have hshift : ContDiff ℝ N (fun t : Space × Space ↦ f (t + (0, z))) :=
    hf.comp (contDiff_id.add contDiff_const)
  have heq : (fun y ↦ f (y, z)) = (fun t ↦ f (t + (0, z))) ∘ I := by
    funext y
    simp [I]
  rw [heq, I.iteratedFDeriv_comp_right hshift x hn, iteratedFDeriv_comp_add_right]
  simp only [I, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hprod : (∏ _ : Fin n, ‖I‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg I) hI
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hprod)

private theorem contDiff_center_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space × Space → F} {N m : ℕ∞ω} (hf : ContDiff ℝ N f) (hm : m + 1 ≤ N) :
    ContDiff ℝ m (fun t : Space × Space ↦ fderiv ℝ (fun w ↦ f (t.1, w)) t.2) :=
  (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).fderiv contDiff_snd hm

private theorem norm_iteratedFDeriv_center_derivative_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space × Space → F} {N : ℕ∞ω} {n : ℕ} (hf : ContDiff ℝ N f)
    (hn : (n : ℕ∞ω) + 1 ≤ N) (t : Space × Space) :
    ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ fderiv ℝ (fun w ↦ f (v.1, w)) v.2) t‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f t‖ := by
  let I := ContinuousLinearMap.inr ℝ Space Space
  let P := (ContinuousLinearMap.compL ℝ Space (Space × Space) F).flip I
  have hI : ‖I‖ ≤ 1 := I.opNorm_le_bound zero_le_one fun y ↦ by
    change ‖((0 : Space), y)‖ ≤ 1 * ‖y‖
    simp
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun T ↦
    (ContinuousLinearMap.opNorm_comp_le T I).trans (by simpa only [one_mul] using mul_le_of_le_one_right (norm_nonneg T) hI)
  have hN : (1 : ℕ∞ω) ≤ N := (le_add_of_nonneg_left (show 0 ≤ (n : ℕ∞ω) from bot_le)).trans hn
  have heq : (fun v : Space × Space ↦ fderiv ℝ (fun w ↦ f (v.1, w)) v.2) =
      P ∘ fderiv ℝ f := by
    funext v
    have hslice : HasFDerivAt (fun w : Space ↦ (v.1, w)) I v.2 :=
      by simpa [I] using I.hasFDerivAt.const_add (v.1, (0 : Space))
    exact (((hf.differentiable (ne_zero_of_lt (zero_lt_one.trans_le hN)) v).hasFDerivAt).comp
      v.2 hslice).fderiv
  rw [heq, ← norm_iteratedFDeriv_fderiv]
  exact (P.norm_iteratedFDeriv_comp_left (hf.fderiv_right hn).contDiffAt le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hP)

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

private theorem window_fourier_center_derivatives
    {q : Space → Space → ℂ} {K : Set Space} (hK : IsCompact K)
    (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hs : ∀ z, tsupport (fun y ↦ q y z) ⊆ K) (l z : Space) :
    HasFDerivAt (windowSpatialFourier q l)
      (𝓕 (fun y ↦ fderiv ℝ (q y) z) l) z ∧
    HasFDerivAt (fderiv ℝ (windowSpatialFourier q l))
      (𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z) l) z := by
  have hs₀ (y : Space) (hy : y ∉ K) (w : Space) : q y w = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x ↦ q x w) (fun h ↦ hy (hs w h))
  have hfirst (w : Space) : HasFDerivAt (windowSpatialFourier q l)
      (𝓕 (fun y ↦ fderiv ℝ (q y) w) l) w :=
    hasFDerivAt_window_fourier hK (hq.of_le (by norm_num)) hs₀ l w
  refine ⟨hfirst z, ?_⟩
  rw [show fderiv ℝ (windowSpatialFourier q l) =
    (fun w ↦ 𝓕 (fun y ↦ fderiv ℝ (q y) w) l) from funext fun w ↦ (hfirst w).fderiv]
  exact hasFDerivAt_window_fourier hK (contDiff_center_derivative hq (by norm_num))
    (fun y hy w ↦ by simp only [show q y = 0 from funext (hs₀ y hy), fderiv_zero, Pi.zero_apply]) l z

private theorem norm_window_fourier_clm_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : Space → Space →L[ℝ] F} (hf : Integrable f) (l : Space) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ v, ‖𝓕 (fun y ↦ f y v) l‖ ≤ B * ‖v‖) :
    ‖𝓕 f l‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  have heq : (𝓕 f l) v = 𝓕 (fun y ↦ f y v) l := by
    simp_rw [Real.fourier_eq]
    rw [ContinuousLinearMap.integral_apply ((Real.fourierIntegral_convergent_iff l).2 hf)]
    rfl
  rw [heq]
  exact hb v

private theorem norm_window_fourier_hessian_le {K : Set Space} (hK : IsCompact K)
    {f : Space → Space →L[ℝ] Space →L[ℝ] ℂ} (hf : ContDiff ℝ 8 f)
    (hs : tsupport f ⊆ K) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L) (l : Space) :
    ‖𝓕 f l‖ ≤ (4112 * (9 * volume.real K)) * L * japaneseBracket l ^ (-8 : ℤ) := by
  let C : ℝ := 4112 * (9 * volume.real K)
  let w := japaneseBracket l ^ (-8 : ℤ)
  have hw : 0 ≤ w := zpow_nonneg (japaneseBracket_pos l).le _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply norm_window_fourier_clm_le
    (hf.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hs))
    l (by change 0 ≤ C * L * w; positivity)
  intro v
  have hsv : tsupport (fun y ↦ f y v) ⊆ K := by
    refine closure_minimal (fun y hy ↦ hs (subset_tsupport f ?_)) hK.isClosed
    exact fun hz ↦ hy (congrArg (fun T : Space →L[ℝ] Space →L[ℝ] ℂ ↦ T v) hz)
  have hfv : ContDiff ℝ 8 (fun y ↦ f y v) := hf.clm_apply contDiff_const
  apply norm_window_fourier_clm_le
    (hfv.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hsv))
    l (by change 0 ≤ C * L * w * ‖v‖; positivity)
  intro u
  have hsu : tsupport (fun y ↦ f y v u) ⊆ K := by
    refine closure_minimal (fun y hy ↦ hsv (subset_tsupport (fun t ↦ f t v) ?_)) hK.isClosed
    exact fun hz ↦ hy (congrArg (fun T : Space →L[ℝ] ℂ ↦ T u) hz)
  have hbu (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ f x v u) y‖ ≤ ‖u‖ * (‖v‖ * L) := by
    have hnv : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
    have hv := norm_iteratedFDeriv_clm_apply_const (c := v) (x := y) hf.contDiffAt hnv
    have hu := norm_iteratedFDeriv_clm_apply_const (c := u) (x := y) hfv.contDiffAt hnv
    exact hu.trans (mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_left (hb n hn y) (norm_nonneg _))) (norm_nonneg _))
  calc
    _ ≤ C * (‖u‖ * (‖v‖ * L)) * w :=
      norm_fourier_le_window_decay hK (hfv.clm_apply contDiff_const) hsu hbu l
    _ = C * L * w * ‖v‖ * ‖u‖ := by ring

private theorem window_finite_decay {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {L : ℝ} (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hs : ∀ z, tsupport (fun y ↦ q y z) ⊆ K) (hL : 0 ≤ L)
    (hb₀ : ∀ n ≤ 8, ∀ y z, ‖iteratedFDeriv ℝ n (fun x ↦ q x z) y‖ ≤ L)
    (hb₂ : ∀ n ≤ 8, ∀ y z,
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (q x)) z) y‖ ≤ L) (l z : Space) :
    ‖windowSpatialFourier q l z‖ ≤ (4112 * (9 * volume.real K)) * L * japaneseBracket l ^ (-8 : ℤ) ∧
    ‖fderiv ℝ (fderiv ℝ (windowSpatialFourier q l)) z‖ ≤
      (4112 * (9 * volume.real K)) * L * japaneseBracket l ^ (-8 : ℤ) := by
  have hfirst : ContDiff ℝ 9 (fun t : Space × Space ↦ fderiv ℝ (q t.1) t.2) :=
    contDiff_center_derivative hq (by norm_num)
  have hsecond : ContDiff ℝ 8 (fun t : Space × Space ↦ fderiv ℝ (fderiv ℝ (q t.1)) t.2) :=
    contDiff_center_derivative hfirst (by norm_num)
  let f₂ : Space → Space →L[ℝ] Space →L[ℝ] ℂ :=
    fun y ↦ fderiv ℝ (fderiv ℝ (q y)) z
  have hs₂ : tsupport f₂ ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra h
    have hzero : q y = 0 := funext fun w ↦
      image_eq_zero_of_notMem_tsupport (f := fun x ↦ q x w) (fun hmem ↦ h (hs w hmem))
    apply hy
    change fderiv ℝ (fderiv ℝ (q y)) z = 0
    simp only [hzero, fderiv_zero, Pi.zero_apply]
  constructor
  · change ‖𝓕 (fun y ↦ q y z) l‖ ≤ _
    have hslice : ContDiff ℝ 8 (fun y ↦ q y z) :=
      (hq.of_le (by norm_num : (8 : ℕ∞ω) ≤ 10)).comp (contDiff_id.prodMk contDiff_const)
    exact norm_fourier_le_window_decay hK hslice (hs z) (fun n hn y ↦ hb₀ n hn y z) l
  · have hder : fderiv ℝ (fderiv ℝ (windowSpatialFourier q l)) z = 𝓕 f₂ l :=
      (window_fourier_center_derivatives (q := q) hK
        (hq.of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)) hs l z).2.fderiv
    have hslice : ContDiff ℝ 8 f₂ := hsecond.comp (contDiff_id.prodMk contDiff_const)
    have hbound (n : ℕ) (hn : n ≤ 8) (y : Space) : ‖iteratedFDeriv ℝ n f₂ y‖ ≤ L :=
      hb₂ n hn y z
    rw [hder]
    exact norm_window_fourier_hessian_le hK hslice hs₂ hL hbound l

private theorem integrable_window_decay_weight (j : ℤ) (hj : j ≤ -4) :
    Integrable (fun l : Space ↦ japaneseBracket l ^ j) := by
  refine integrable_japaneseBracket_neg_four.mono'
    (lipschitzWith_japaneseBracket.continuous.zpow₀ j
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).aestronglyMeasurable
    (.of_forall fun l ↦ ?_)
  rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos l).le j)]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket l) hj

private theorem exists_window_finite_envelope {K : Set Space} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {a : Space → Space → Mat₂} {L : ℝ}, 0 ≤ L →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ a t.1 t.2 i j)) →
      (∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K) →
      (∀ n ≤ 8, ∀ x z i j, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ ≤ L) →
      (∀ n ≤ 8, ∀ x z i j,
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fderiv ℝ (fun w ↦ a y w i j)) z) x‖ ≤ L) →
      ∃ A : Space → ℝ, (∀ l, 0 ≤ A l) ∧
        (∀ i j l z, ‖windowMatrixSpatialFourier a z i j l‖ ≤ A l ∧
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ windowMatrixSpatialFourier a w i j l)) z‖ ≤ A l) ∧
        Integrable A ∧ Integrable (fun l ↦ ‖l‖ ^ 2 * A l) ∧
        Integrable (fun l ↦ (1 + ‖l‖ ^ 2) * A l + A l) ∧
        (∫ l, (1 + ‖l‖ ^ 2) * A l + A l) ≤ D * L := by
  let C := 4112 * (9 * volume.real K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let w (l : Space) := japaneseBracket l ^ (-4 : ℤ)
  have hw₀ (l : Space) : 0 ≤ w l := zpow_nonneg (japaneseBracket_pos l).le _
  have hw : Integrable w := integrable_japaneseBracket_neg_four
  refine ⟨(2 * C) * (∫ l, w l),
    mul_nonneg (by positivity) (integral_nonneg hw₀), ?_⟩
  intro a L hL ha hs hb₀ hb₂
  let A (l : Space) := C * L * japaneseBracket l ^ (-8 : ℤ)
  have hA₀ (l : Space) : 0 ≤ A l :=
    mul_nonneg (mul_nonneg hC hL) (zpow_nonneg (japaneseBracket_pos l).le _)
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
  refine ⟨A, hA₀, ?_, hiA, hiA₂, hiW.add hiA, ?_⟩
  · intro i j l z
    exact window_finite_decay (q := fun y w ↦ a y w i j) hK (ha i j) (fun w ↦ hs w i j) hL
      (fun n hn y w ↦ hb₀ n hn y w i j) (fun n hn y w ↦ hb₂ n hn y w i j) l z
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

/-- The Weyl operator of a jointly C¹⁰ matrix with a common compact spatial support
for its nonconstant part. Only eight spatial derivatives and two center
derivatives enter the error. The parameter `H` uses angular frequency,
so the Mathlib Fourier rows use `2 * Real.pi * H`. -/
theorem exists_window_physical_weyl_of_contDiff {K : Set Space} (hK : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {a : Space → Space → Mat₂} {p : Space → Mat₂} {H L M : ℝ},
        0 < H → 0 ≤ L →
        (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ a t.1 t.2 i j)) →
        (∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K) →
        (∀ n ≤ 10, ∀ t i j,
          ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ a v.1 v.2 i j) t‖ ≤ L) →
        (∀ i j, ContDiff ℝ 2 (fun z ↦ p z i j)) →
        (∀ z i j, ‖p z i j‖ ≤ L) →
        (∀ z i j, ‖fderiv ℝ (fderiv ℝ (fun w ↦ p w i j)) z‖ ≤ L) →
        (∀ x z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (a x z + p z)‖ ≤ M) →
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = windowMatrixWeylPairing
            (fun i j l z ↦ windowMatrixSpatialFourier a z i j l) p (2 * Real.pi * H) u v) ∧
          ‖W‖ ≤ M + C_K * H * L ∧
          ((∀ x z, (a x z + p z).PosSemidef) →
            ∀ u, -(C_K * H * L) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re) := by
  obtain ⟨D, hD, henv⟩ := exists_window_finite_envelope hK
  let c := windowWeylErrorConstant
  have hc₀ : 0 ≤ c := by dsimp [c]; unfold windowWeylErrorConstant; positivity
  let E := 4 * ((1 + c) * D + 1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2 * Real.pi * E, by positivity, ?_⟩
  intro a p H L M hH hL ha hs hder hp hp₀ hp₂ hM
  let s := 2 * Real.pi * H
  have hscale : 0 < s := by dsimp [s]; positivity
  have h₀ (n : ℕ) (hn : n ≤ 8) (x z : Space) (i j : Fin 2) :
      ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ ≤ L :=
    (norm_iteratedFDeriv_spatial_slice_le (ha i j) (by exact_mod_cast (show n ≤ 10 by omega)) x z).trans
      (hder n (by omega) (x, z) i j)
  have h₂ (n : ℕ) (hn : n ≤ 8) (x z : Space) (i j : Fin 2) :
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fderiv ℝ (fun w ↦ a y w i j)) z) x‖ ≤ L := by
    let f (t : Space × Space) := a t.1 t.2 i j
    let g (t : Space × Space) := fderiv ℝ (fun w ↦ f (t.1, w)) t.2
    have hg : ContDiff ℝ 9 g := contDiff_center_derivative (ha i j) (by norm_num)
    have hgg : ContDiff ℝ 8 (fun t : Space × Space ↦ fderiv ℝ (fun w ↦ g (t.1, w)) t.2) :=
      contDiff_center_derivative hg (by norm_num)
    calc
      _ ≤ ‖iteratedFDeriv ℝ n
        (fun t : Space × Space ↦ fderiv ℝ (fun w ↦ g (t.1, w)) t.2) (x, z)‖ :=
        norm_iteratedFDeriv_spatial_slice_le hgg (by exact_mod_cast hn) x z
      _ ≤ ‖iteratedFDeriv ℝ (n + 1) g (x, z)‖ :=
        norm_iteratedFDeriv_center_derivative_le hg (by exact_mod_cast (show n + 1 ≤ 9 by omega)) _
      _ ≤ ‖iteratedFDeriv ℝ (n + 1 + 1) f (x, z)‖ :=
        norm_iteratedFDeriv_center_derivative_le (ha i j)
          (by exact_mod_cast (show n + 1 + 1 ≤ 10 by omega)) _
      _ ≤ L := hder _ (by omega) _ i j
  obtain ⟨A, hA, hb, hi, hi₂, hiW, hm⟩ := henv hL ha hs h₀ h₂
  let q (i j : Fin 2) (l z : Space) := windowMatrixSpatialFourier a z i j l
  have hc (i j : Fin 2) : Continuous (fun t : Space × Space ↦ a t.1 t.2 i j) :=
    (ha i j).continuous
  have hq (i j : Fin 2) : Measurable (Function.uncurry (q i j)) :=
    (continuous_window_spatial_fourier_of_compact_support
      (a := fun y z ↦ a y z i j) hK (hc i j) (fun z ↦ hs z i j)).measurable
  have hreg (i j : Fin 2) :
      ∀ᵐ l ∂V, Differentiable ℝ (q i j l) ∧ Differentiable ℝ (fderiv ℝ (q i j l)) :=
    Eventually.of_forall fun l ↦
      ⟨fun z ↦ (window_fourier_center_derivatives
        (q := fun y w ↦ a y w i j) hK ((ha i j).of_le (by norm_num)) (fun w ↦ hs w i j) l z).1.differentiableAt,
       fun z ↦ (window_fourier_center_derivatives
        (q := fun y w ↦ a y w i j) hK ((ha i j).of_le (by norm_num)) (fun w ↦ hs w i j) l z).2.differentiableAt⟩
  have hqa (i j : Fin 2) : ∀ᵐ l ∂V, ∀ z, ‖q i j l z‖ ≤ A l :=
    Eventually.of_forall fun l z ↦ (hb i j l z).1
  have hqb (i j : Fin 2) : ∀ᵐ l ∂V, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (q i j l)) z‖ ≤ A l :=
    Eventually.of_forall fun l z ↦ (hb i j l z).2
  obtain ⟨_, _, hsymbol⟩ :=
    window_matrix_fourier_of_compact_support hK hc hs hi (fun z i j l ↦ (hb i j l z).1) p
  have hpD (i j : Fin 2) : Differentiable ℝ (fun z ↦ p z i j) :=
    (hp i j).differentiable (by norm_num)
  have hpDD (i j : Fin 2) : Differentiable ℝ (fderiv ℝ (fun z ↦ p z i j)) :=
    ((hp i j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hbound : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt s), ∀ᵐ x ∂V,
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol (fun i j l ↦ q i j l z) (p z) x)‖ ≤ M :=
    Eventually.of_forall fun z ↦ Eventually.of_forall fun x ↦ by
      change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (windowMatrixSymbol (windowMatrixSpatialFourier a z) (p z) x)‖ ≤ M
      rw [hsymbol z x]
      exact hM x z
  let W := windowMatrixWeylOperator hscale hq hreg hqa hqb (fun _ _ ↦ hi)
    (fun _ _ ↦ hi₂) (fun _ _ ↦ hi) hpD hpDD (fun i j z ↦ hp₀ z i j)
    (fun i j z ↦ hp₂ z i j) hM₀ hbound
  have hmass : c * (∫ l, ‖l‖ ^ 2 * A l) + (∫ l, A l) ≤ (1 + c) * (D * L) := by
    calc
      _ = ∫ l, c * (‖l‖ ^ 2 * A l) + A l := by
        rw [integral_add (hi₂.const_mul _) hi, integral_const_mul]
      _ ≤ ∫ l, (1 + c) * ((1 + ‖l‖ ^ 2) * A l + A l) := by
        apply integral_mono ((hi₂.const_mul _).add hi) (hiW.const_mul _)
        intro l
        change c * (‖l‖ ^ 2 * A l) + A l ≤ (1 + c) * ((1 + ‖l‖ ^ 2) * A l + A l)
        have h : 0 ≤ (1 + ‖l‖ ^ 2 + 2 * c) * A l :=
          mul_nonneg (by positivity) (hA l)
        linarith only [h]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hcoef : windowMatrixErrorCoefficient (fun _ _ ↦ A) (fun _ _ ↦ A) (fun _ _ ↦ L) ≤ E * L := by
    unfold windowMatrixErrorCoefficient
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ((1 + c) * (D * L) + L) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ add_le_add_left hmass L
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, E]
        ring
  have herr : s * windowMatrixErrorCoefficient (fun _ _ ↦ A) (fun _ _ ↦ A) (fun _ _ ↦ L) ≤
      (2 * Real.pi * E) * H * L := by
    calc
      _ ≤ s * (E * L) := mul_le_mul_of_nonneg_left hcoef hscale.le
      _ = _ := by dsimp [s]; ring
  refine ⟨W, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [W]
    rw [windowMatrixWeylOperator_apply]
    exact (windowMatrixWeylPairing_eq_inner_action hq hqa (fun _ _ ↦ hi)
      (fun i j ↦ (hpD i j).continuous) (fun i j z ↦ hp₀ z i j) u v).symm
  · exact (norm_windowMatrixWeylOperator_le hscale hq hreg hqa hqb (fun _ _ ↦ hi)
      (fun _ _ ↦ hi₂) (fun _ _ ↦ hi) hpD hpDD (fun i j z ↦ hp₀ z i j)
      (fun i j z ↦ hp₂ z i j) hM₀ hbound).trans (add_le_add_right herr M)
  · intro hpos u
    have hpFrozen : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt s), ∀ᵐ x ∂V,
        (windowMatrixSymbol (fun i j l ↦ q i j l z) (p z) x).PosSemidef :=
      Eventually.of_forall fun z ↦ Eventually.of_forall fun x ↦ by
        change (windowMatrixSymbol (windowMatrixSpatialFourier a z) (p z) x).PosSemidef
        rw [hsymbol z x]
        exact hpos x z
    exact (mul_le_mul_of_nonneg_right (neg_le_neg herr) (sq_nonneg ‖u‖)).trans
      (re_inner_windowMatrixWeylOperator_diagonal_ge hscale hq hreg hqa hqb (fun _ _ ↦ hi)
        (fun _ _ ↦ hi₂) (fun _ _ ↦ hi) hpD hpDD (fun i j z ↦ hp₀ z i j)
        (fun i j z ↦ hp₂ z i j) hM₀ hbound hpFrozen u)

/-- Positivity alone suffices for the lower bound. The bounded entries of
both physical parts supply the finite norm bound needed to construct the
operator. -/
theorem exists_window_physical_weyl_of_posSemidef {K : Set Space} (hK : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {a : Space → Space → Mat₂} {p : Space → Mat₂} {H L : ℝ},
        0 < H → 0 ≤ L →
        (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ a t.1 t.2 i j)) →
        (∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K) →
        (∀ n ≤ 10, ∀ t i j,
          ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ a v.1 v.2 i j) t‖ ≤ L) →
        (∀ i j, ContDiff ℝ 2 (fun z ↦ p z i j)) →
        (∀ z i j, ‖p z i j‖ ≤ L) →
        (∀ z i j, ‖fderiv ℝ (fderiv ℝ (fun w ↦ p w i j)) z‖ ≤ L) →
        (∀ x z, (a x z + p z).PosSemidef) →
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = windowMatrixWeylPairing
            (fun i j l z ↦ windowMatrixSpatialFourier a z i j l) p (2 * Real.pi * H) u v) ∧
          (∀ u, -(C_K * H * L) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re) := by
  obtain ⟨C_K, hC, hW⟩ := exists_window_physical_weyl_of_contDiff hK
  refine ⟨C_K, hC, ?_⟩
  intro a p H L hH hL ha hs hd hp hp₀ hp₂ hpos
  have hM (x z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (a x z + p z)‖ ≤
      2 * (L + L) := by
    have hentry (i j : Fin 2) : ‖(a x z + p z) i j‖ ≤ L + L := by
      have h₀ := hd 0 (by decide) (x, z) i j
      rw [norm_iteratedFDeriv_zero] at h₀
      exact (norm_add_le _ _).trans (add_le_add h₀ (hp₀ z i j))
    have hnorm : (open scoped Matrix.Norms.Elementwise in ‖a x z + p z‖) ≤ L + L :=
      Matrix.norm_le_iff (add_nonneg hL hL) |>.2 hentry
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm (a x z + p z)).trans ?_
    have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, hsqrt] using
      mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨W, hpair, _, hlow⟩ := hW hH hL ha hs hd hp hp₀ hp₂ hM
  exact ⟨W, hpair, hlow hpos⟩

end NLW

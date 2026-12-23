module

public import NLW.Scalar.NarrowWindowQuantization
public import NLW.Scalar.WeylPairOrder

import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.Convolution

/-! # Composition of frozen narrow-window Weyl symbols -/

public section

namespace NLW

noncomputable section

open Filter MeasureTheory Set WithLp FourierTransform
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace ComplexConjugate Matrix.Norms.Elementwise

local notation "V" => (volume : Measure Space)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)

private theorem spatial_jet (f : Space × Space → ℂ)
    (hf : ContDiff ℝ 10 f) (n : ℕ) (hn : n ≤ 10) (x z : Space) :
    iteratedFDeriv ℝ n (fun y : Space ↦ f (y, z)) x =
      (iteratedFDeriv ℝ n f (x, z)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space) := by
  let I := ContinuousLinearMap.inl ℝ Space Space
  have hs : ContDiff ℝ 10 (fun t : Space × Space ↦ f (t + (0, z))) :=
    hf.comp (contDiff_id.add contDiff_const)
  have heq : (fun y : Space ↦ f (y, z)) = (fun t ↦ f (t + (0, z))) ∘ I := by
    funext y
    simp [I]
  rw [heq, I.iteratedFDeriv_comp_right hs x (by exact_mod_cast hn),
    iteratedFDeriv_comp_add_right]
  simp [I]

private theorem norm_spatial_jet_restrict_le {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Space × Space) ℂ) :
    ‖A.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space)‖ ≤ ‖A‖ := by
  have hI : ‖ContinuousLinearMap.inl ℝ Space Space‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hI)

private theorem norm_symbol_jet_sub_le {f : Space × Space → ℂ}
    (hf : ContDiff ℝ 10 f) {L : ℝ}
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n f t‖ ≤ L)
    {n : ℕ} (hn : n ≤ 8) (t s : Space × Space) :
    ‖iteratedFDeriv ℝ n f t - iteratedFDeriv ℝ n f s‖ ≤ L * ‖t - s‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ (convex_univ) (mem_univ s) (mem_univ t)
  · exact fun v _ ↦ (hf.differentiable_iteratedFDeriv (by exact_mod_cast (show n < 10 by omega)) v)
  · intro v _
    rw [norm_fderiv_iteratedFDeriv]
    exact hJ (n + 1) (by omega) v

private theorem norm_compact_fourier_le {K : Set Space} (hK : IsCompact K)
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

private theorem compact_symbol_support {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space}
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (z : Space) :
    tsupport (fun y ↦ q y z - q y₀ z) ⊆ K := by
  apply closure_minimal _ hK.isClosed
  intro y hy
  by_contra hn
  exact hy (sub_eq_zero.mpr (he y hn z))

/-- The compact spatial Fourier density of a frozen symbol has inverse
eighth-power decay, with the same decay for its frequency Lipschitz bound. -/
theorem narrowWindow_fourier_entry_envelopes {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {L : ℝ}
    (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z w : Space) :
    let a := windowSpatialFourier (fun y z ↦ q y z - q y₀ z) l
    let B := (4112 * (9 * volume.real K)) * (2 * L) * japaneseBracket l ^ (-8 : ℤ)
    ‖a z‖ ≤ B ∧ ‖a z - a w‖ ≤ B * ‖z - w‖ := by
  dsimp only
  let f (z : Space) (y : Space) := q y z - q y₀ z
  have hs (z : Space) : tsupport (f z) ⊆ K := compact_symbol_support hK he z
  have hd (z : Space) : ContDiff ℝ 8 (f z) := by
    exact ((hq.of_le (by norm_num : (8 : ℕ∞ω) ≤ 10)).comp
      (contDiff_id.prodMk contDiff_const)).sub contDiff_const
  have hsp (n : ℕ) (hn : n ≤ 8) (y z : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ q x z) y‖ ≤ L := by
    rw [show (fun x ↦ q x z) = (fun x ↦ Function.uncurry q (x, z)) by rfl,
      spatial_jet _ hq n (by omega) y z]
    exact (norm_spatial_jet_restrict_le _).trans (hJ n (by omega) (y, z))
  have hfreq (y : Space) :
      ‖q y z - q y w‖ ≤ L * ‖z - w‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Function.uncurry q) (C := L)
      (fun v _ ↦ hq.differentiable (by norm_num) v)
      (fun v _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hJ 1 (by omega) v)
      (convex_univ) (mem_univ (y, w)) (mem_univ (y, z))
    simpa [Function.uncurry] using h
  have hsmooth (v : Space) : ContDiff ℝ 10 (fun x ↦ q x v) :=
    hq.comp (contDiff_id.prodMk contDiff_const)
  have hj (n : ℕ) (hn : n ≤ 8) (y z : Space) :
      ‖iteratedFDeriv ℝ n (f z) y‖ ≤ 2 * L := by
    by_cases h : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero]
      have hv (x : Space) : ‖q x z‖ ≤ L := by
        simpa only [norm_iteratedFDeriv_zero, Function.uncurry] using hJ 0 (by omega) (x, z)
      exact (norm_sub_le _ _).trans (by linarith only [hv y, hv y₀])
    · change ‖iteratedFDeriv ℝ n ((fun x ↦ q x z) - fun _ ↦ q y₀ z) y‖ ≤ _
      rw [iteratedFDeriv_sub_apply
        ((hsmooth z).contDiffAt.of_le
          (by exact_mod_cast (show n ≤ 10 by omega)))
        (contDiffAt_const (c := q y₀ z)),
        iteratedFDeriv_const_of_ne h _, Pi.zero_apply, sub_zero]
      exact (hsp n hn y z).trans (by linarith only [hsp n hn y z, norm_nonneg (iteratedFDeriv ℝ n (fun x ↦ q x z) y)])
  refine ⟨norm_compact_fourier_le hK (hd z) (hs z) (fun n hn y ↦ hj n hn y z) l, ?_⟩
  have hi (v : Space) : Integrable (f v) :=
    (hd v).continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (hs v))
  change ‖(𝓕 (f z)) l - (𝓕 (f w)) l‖ ≤ _
  have hsub : (𝓕 (f z - f w)) l = (𝓕 (f z)) l - (𝓕 (f w)) l := by
    simp only [Real.fourier_eq', Pi.sub_apply, smul_sub]
    let e (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫_ℝ) * Complex.I)
    have hem : AEStronglyMeasurable e V := by fun_prop
    have heb : ∀ᵐ y ∂V, ‖e y‖ ≤ 1 :=
      .of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le
    exact integral_sub ((hi z).bdd_mul hem heb) ((hi w).bdd_mul hem heb)
  rw [← hsub]
  have hsup : tsupport (f z - f w) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    exact hy (by simp [f, he y hn])
  have hdiff (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (f z - f w) y‖ ≤ 2 * L * ‖z - w‖ := by
    by_cases h : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero]
      change ‖q y z - q y₀ z - (q y w - q y₀ w)‖ ≤ _
      rw [show q y z - q y₀ z - (q y w - q y₀ w) =
        (q y z - q y w) - (q y₀ z - q y₀ w) by ring]
      exact (norm_sub_le _ _).trans (by linarith only [hfreq y, hfreq y₀])
    · have h₈ : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
      have hj' (v : Space) : iteratedFDeriv ℝ n (f v) y =
          iteratedFDeriv ℝ n (fun x ↦ q x v) y := by
        change iteratedFDeriv ℝ n ((fun x ↦ q x v) - fun _ ↦ q y₀ v) y = _
        rw [iteratedFDeriv_sub_apply
          ((hsmooth v).contDiffAt.of_le
            (by exact_mod_cast (show n ≤ 10 by omega))) contDiffAt_const,
          iteratedFDeriv_const_of_ne h _, Pi.zero_apply, sub_zero]
      rw [iteratedFDeriv_sub_apply ((hd z).contDiffAt.of_le h₈) ((hd w).contDiffAt.of_le h₈),
        hj' z, hj' w]
      change ‖iteratedFDeriv ℝ n (fun x ↦ Function.uncurry q (x, z)) y -
        iteratedFDeriv ℝ n (fun x ↦ Function.uncurry q (x, w)) y‖ ≤ _
      rw [spatial_jet _ hq n (by omega) y z, spatial_jet _ hq n (by omega) y w]
      rw [show ∀ A B : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Space × Space) ℂ,
        A.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space) -
          B.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space) =
        (A - B).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space) by
          intro A B
          ext m
          rfl]
      have hb := (norm_spatial_jet_restrict_le _).trans
        (norm_symbol_jet_sub_le hq hJ hn (y, z) (y, w))
      have hb' : ‖(iteratedFDeriv ℝ n (Function.uncurry q) (y, z) -
          iteratedFDeriv ℝ n (Function.uncurry q) (y, w)).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space)‖ ≤ L * ‖z - w‖ := by
        simpa using hb
      exact hb'.trans (by linarith only [hb', norm_nonneg ((iteratedFDeriv ℝ n (Function.uncurry q) (y, z) -
          iteratedFDeriv ℝ n (Function.uncurry q) (y, w)).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inl ℝ Space Space))])
  exact (norm_compact_fourier_le hK ((hd z).sub (hd w)) hsup hdiff l).trans_eq (by ring)

local notation "Σ₀" => (V + Measure.dirac (0 : Space))

private theorem integrable_shift_weight (j : ℤ) (hj : j ≤ -4) :
    Integrable (fun l : Space ↦ japaneseBracket l ^ j) Σ₀ := by
  apply Integrable.add_measure
  · apply integrable_japaneseBracket_neg_four.mono'
      (lipschitzWith_japaneseBracket.continuous.zpow₀ j
        (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).aestronglyMeasurable
    exact .of_forall fun l ↦ by
      rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos l).le j)]
      exact zpow_le_zpow_right₀ (one_le_japaneseBracket l) hj
  · exact integrable_dirac eNorm_lt_top

/-- The common Fourier envelope has finite mass and finite first absolute
moment, including the exterior atom at zero. -/
theorem integrable_narrowWindow_first_shift_moment :
    Integrable (fun l : Space ↦ (1 + ‖l‖) * japaneseBracket l ^ (-8 : ℤ)) Σ₀ := by
  refine ((integrable_shift_weight (-7) (by norm_num)).const_mul 2).mono'
    (((continuous_const.add continuous_norm).mul
      (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
        (fun l ↦ Or.inl (japaneseBracket_pos l).ne'))).aestronglyMeasurable)
    (.of_forall fun l ↦ ?_)
  have hpos := japaneseBracket_pos l
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * japaneseBracket l) * japaneseBracket l ^ (-8 : ℤ) := by
      gcongr
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket l) (norm_le_japaneseBracket l)
    _ = _ := by
      rw [mul_assoc, show japaneseBracket l * japaneseBracket l ^ (-8 : ℤ) =
          japaneseBracket l ^ (-7 : ℤ) by
        simpa only [zpow_one, show (1 : ℤ) + -8 = -7 by decide] using
          (zpow_add₀ hpos.ne' (1 : ℤ) (-8 : ℤ)).symm]

open scoped Convolution in
/-- Fourier transform of a pointwise product as the ordered convolution of
the spatial Fourier densities. Continuity identifies every shift, allowing
the midpoint frequency to depend on the total shift. -/
theorem narrowWindow_fourier_mul_eq_convolution {f g : Space → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfi : Integrable f) (hgi : Integrable g)
    (hfF : Integrable (𝓕 f)) (hgF : Integrable (𝓕 g)) (hfg : Integrable (f * g))
    (l : Space) :
    𝓕 (f * g) l = ∫ p : Space, (𝓕 f) p * (𝓕 g) (l - p) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let c := (𝓕 f) ⋆[B] (𝓕 g)
  have hcI : Integrable c := hfF.integrable_convolution B hgF
  have hgFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hgi
  have hgFb : BddAbove (range fun x ↦ ‖(𝓕 g) x‖) := by
    refine ⟨∫ y, ‖g y‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact Real.norm_fourier_le_integral_norm g y
  have hc : Continuous c := hgFb.continuous_convolution_right_of_integrable B hfF hgFc
  have hInv : 𝓕⁻ c = f * g := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg]
    change 𝓕 ((𝓕 f) ⋆[ContinuousLinearMap.mul ℂ ℂ] (𝓕 g)) (-x) = f x * g x
    rw [Real.fourier_mul_convolution_eq hfF hgF, ← Real.fourierInv_eq_fourier_neg,
      ← Real.fourierInv_eq_fourier_neg, congrFun (hf.fourierInv_fourier_eq hfi hfF),
      congrFun (hg.fourierInv_fourier_eq hgi hgF)]
  have hFi : Integrable (𝓕 c) := by
    have hi : Integrable (𝓕⁻ c) := hInv.symm ▸ hfg
    refine ((Measure.measurePreserving_neg V).integrable_comp_of_integrable hi).congr (.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
  have heq := congrFun (hc.fourier_fourierInv_eq hcI hFi) l
  rw [hInv] at heq
  simpa only [c, B, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply'] using heq

/-- The continuum-continuum principal term reduces to a convolution at the
common midpoint by a volume-preserving shear and Fubini. The order of the
two factors is preserved. -/
theorem integral_narrowWindow_principal_density
    (q f : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (fun p : Space × Space ↦
      q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) ((V).prod V)) :
    weylPairIntegral V V (fun p z ↦ q p.1 z * f p.2 z) v x =
      ∫ l : Space, (∫ p : Space,
        q p (x - (1 / 2 : ℝ) • l) * f (l - p) (x - (1 / 2 : ℝ) • l)) * v (x - l) := by
  let T := MeasurableEquiv.shearAddRight Space
  have hT : MeasurePreserving T ((V).prod V) ((V).prod V) := measurePreserving_prod_add V V
  let F (p : Space × Space) := q p.1 (x - (1 / 2 : ℝ) • p.2) *
    f (p.2 - p.1) (x - (1 / 2 : ℝ) • p.2) * v (x - p.2)
  have hcomp (p : Space × Space) : F (T p) =
      q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)) := by
    change F (p.1, p.1 + p.2) = _
    simp only [F, add_sub_cancel_left]
  have hF : Integrable (F ∘ T) ((V).prod V) :=
    hi.congr (.of_forall fun p ↦ (hcomp p).symm)
  have hFi := (hT.integrable_comp_emb T.measurableEmbedding).mp hF
  calc
    _ = ∫ p, F (T p) ∂((V).prod V) :=
      integral_congr_ae (.of_forall fun p ↦ (hcomp p).symm)
    _ = ∫ p, F p ∂((V).prod V) := hT.integral_comp' F
    _ = _ := by rw [integral_prod_symm _ hFi]; simp only [F, integral_mul_const]

/-- An entry of the frozen Fourier Weyl amplitude. In the shift measure
`volume + Measure.dirac 0`, zero carries the exterior symbol and the
remaining shifts carry the compact Fourier density. -/
@[expose] def narrowWindowEntryAmplitude (q : Space → Space → ℂ) (y₀ : Space)
    (H : ℝ) (l z : Space) : ℂ :=
  if l = 0 then q y₀ ((2 * Real.pi * H) • z)
  else windowSpatialFourier (fun y w ↦ q y w - q y₀ w) l ((2 * Real.pi * H) • z)

private theorem measurable_narrowWindowEntryAmplitude {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (H : ℝ) (hq : Continuous (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) :
    Measurable (Function.uncurry (narrowWindowEntryAmplitude q y₀ H)) := by
  have hc : Continuous (fun t : Space × Space ↦
      windowSpatialFourier (fun y w ↦ q y w - q y₀ w) t.1 t.2) :=
    continuous_window_spatial_fourier_of_compact_support hK
      (hq.sub (hq.comp (continuous_const.prodMk continuous_snd)))
      (compact_symbol_support hK he)
  have hscale : Continuous (fun t : Space × Space ↦ (t.1, (2 * Real.pi * H) • t.2)) :=
    by fun_prop
  have hbase : Continuous (fun t : Space × Space ↦ q y₀ ((2 * Real.pi * H) • t.2)) :=
    hq.comp (f := fun t : Space × Space ↦ (y₀, (2 * Real.pi * H) • t.2)) (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    hbase.measurable (hc.comp hscale).measurable

private theorem scale_narrowWindowEntryAmplitude {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z w : Space) :
    let B := ((1 + 2 * (4112 * (9 * volume.real K))) * L) * japaneseBracket l ^ (-8 : ℤ)
    ‖narrowWindowEntryAmplitude q y₀ H l z‖ ≤ B ∧
      ‖narrowWindowEntryAmplitude q y₀ H l z - narrowWindowEntryAmplitude q y₀ H l w‖ ≤
        (2 * Real.pi * H) * B * ‖z - w‖ := by
  dsimp only
  let h := 2 * Real.pi * H
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hL : 0 ≤ L := (norm_nonneg _).trans (hJ 0 (by omega) (y₀, 0))
  have hC : 0 ≤ 4112 * (9 * volume.real K) := by positivity
  have hscale : ‖h • z - h • w‖ = h * ‖z - w‖ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh]
  by_cases hl : l = 0
  · subst l
    simp only [narrowWindowEntryAmplitude, ite_true, japaneseBracket, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_one, one_zpow, mul_one]
    have hbound : L ≤ (1 + 2 * (4112 * (9 * volume.real K))) * L := by
      nlinarith only [mul_nonneg hC hL]
    constructor
    · have hz : ‖q y₀ (h • z)‖ ≤ L := by
        simpa only [norm_iteratedFDeriv_zero, Function.uncurry] using
          hJ 0 (by omega) (y₀, h • z)
      exact hz.trans hbound
    · have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := Function.uncurry q) (C := L)
        (fun t _ ↦ hq.differentiable (by norm_num) t)
        (fun t _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hJ 1 (by omega) t)
        (convex_univ) (mem_univ (y₀, h • w)) (mem_univ (y₀, h • z))
      have hLip' : ‖q y₀ (h • z) - q y₀ (h • w)‖ ≤ L * ‖h • z - h • w‖ := by
        simpa [Function.uncurry] using hLip
      rw [hscale] at hLip'
      exact hLip'.trans (by
        change L * (h * ‖z - w‖) ≤ h * ((1 + 2 * (4112 * (9 * volume.real K))) * L) * ‖z - w‖
        rw [← mul_assoc, mul_comm L h]
        gcongr)
  · simp only [narrowWindowEntryAmplitude, ite_eq_right hl]
    obtain ⟨h₀, h₁⟩ := narrowWindow_fourier_entry_envelopes hK hq hJ he l (h • z) (h • w)
    have hbound : (4112 * (9 * volume.real K)) * (2 * L) * japaneseBracket l ^ (-8 : ℤ) ≤
        ((1 + 2 * (4112 * (9 * volume.real K))) * L) * japaneseBracket l ^ (-8 : ℤ) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (japaneseBracket_pos l).le _)
      linarith only [hL]
    rw [hscale] at h₁
    exact ⟨h₀.trans hbound, h₁.trans (by
      change _ ≤ h * (((1 + 2 * (4112 * (9 * volume.real K))) * L) * japaneseBracket l ^ (-8 : ℤ)) * _
      rw [← mul_assoc, mul_comm _ h]
      gcongr)⟩

private theorem weyl_compose_ae_of_envelopes {q f : Space → Space → ℂ} {v : Space → ℂ}
    {A B : Space → ℝ} (hq : Measurable (Function.uncurry q))
    (hf : Measurable (Function.uncurry f)) (hA : Measurable A) (hB : Measurable B)
    (hAi : Integrable A Σ₀) (hBi : Integrable B Σ₀)
    (ha : ∀ l z, ‖q l z‖ ≤ A l) (hb : ∀ l z, ‖f l z‖ ≤ B l)
    (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let s := fun x ↦ weylFourierOp Σ₀ q (weylFourierOp Σ₀ f v) x
    let p := weylPairIntegral Σ₀ Σ₀ (fun p z ↦ q p.1 z * f p.2 z) v
    let r := weylPairIntegral Σ₀ Σ₀
      (fun p z ↦ weylComposeAmplitude q f p.1 p.2 z - q p.1 z * f p.2 z) v
    (∀ᵐ x ∂V, s x - p x = r x) ∧
      (∀ᵐ x ∂V, Integrable (fun p : Space × Space ↦
        q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
          f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) ((Σ₀).prod Σ₀)) := by
  dsimp only
  let m (x : Space) (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let P (x : Space) (p : Space × Space) :=
    q p.1 (m x p) * f p.2 (m x p) * v (x - (p.1 + p.2))
  let S (x : Space) (p : Space × Space) :=
    weylComposeAmplitude q f p.1 p.2 (m x p) * v (x - (p.1 + p.2))
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := by fun_prop
  have hPm : Measurable (Function.uncurry P) := by
    unfold P m
    change Measurable (fun t : Space × (Space × Space) ↦
      q t.2.1 (t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2)) *
      f t.2.2 (t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2)) * v (t.1 - (t.2.1 + t.2.2)))
    exact ((hq.comp (f := fun t : Space × (Space × Space) ↦
      (t.2.1, t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2))) (by fun_prop)).mul
      (hf.comp (f := fun t : Space × (Space × Space) ↦
        (t.2.2, t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2))) (by fun_prop))).mul
      (hv.comp (f := fun t : Space × (Space × Space) ↦ t.1 - (t.2.1 + t.2.2)) (by fun_prop))
  have hSm : Measurable (Function.uncurry S) := by
    unfold S m weylComposeAmplitude
    change Measurable (fun t : Space × (Space × Space) ↦
      q t.2.1 (t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2) + (1 / 2 : ℝ) • t.2.2) *
      f t.2.2 (t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2) - (1 / 2 : ℝ) • t.2.1) *
        v (t.1 - (t.2.1 + t.2.2)))
    exact ((hq.comp (f := fun t : Space × (Space × Space) ↦
      (t.2.1, t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2) + (1 / 2 : ℝ) • t.2.2)) (by fun_prop)).mul
      (hf.comp (f := fun t : Space × (Space × Space) ↦
        (t.2.2, t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2) - (1 / 2 : ℝ) • t.2.1)) (by fun_prop))).mul
      (hv.comp (f := fun t : Space × (Space × Space) ↦ t.1 - (t.2.1 + t.2.2)) (by fun_prop))
  have hi := hAi.mul_prod hBi
  have hn p : 0 ≤ A (p : Space × Space).1 * B p.2 :=
    mul_nonneg ((norm_nonneg _).trans (ha p.1 0)) ((norm_nonneg _).trans (hb p.2 0))
  have hPm' := (memLp_integral_of_norm_le_parametric_shift hs hPm
    ((hA.comp measurable_fst).mul (hB.comp measurable_snd)) hi hn hv hv₂ (fun x p ↦ by
      dsimp only [P]
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (ha p.1 0))) (norm_nonneg _))).1
  have hSm' := (memLp_integral_of_norm_le_parametric_shift hs hSm
    ((hA.comp measurable_fst).mul (hB.comp measurable_snd)) hi hn hv hv₂ (fun x p ↦ by
      dsimp only [S, weylComposeAmplitude]
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (ha p.1 0))) (norm_nonneg _))).1
  refine ⟨?_, hPm'⟩
  filter_upwards [hPm', hSm'] with x hP hS
  have hcomp : weylFourierOp Σ₀ q (weylFourierOp Σ₀ f v) x = ∫ p, S x p ∂((Σ₀).prod Σ₀) := by
    rw [integral_prod _ hS]
    unfold weylFourierOp
    apply integral_congr_ae
    refine .of_forall fun l ↦ ?_
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun j ↦ ?_
    dsimp only [S, m, weylComposeAmplitude]
    have hl : (1 / 2 : ℝ) • l + (1 / 2 : ℝ) • l = l := by rw [← add_smul]; norm_num
    rw [smul_add, show x - ((1 / 2 : ℝ) • l + (1 / 2 : ℝ) • j) + (1 / 2 : ℝ) • j =
      x - (1 / 2 : ℝ) • l by abel,
      show x - ((1 / 2 : ℝ) • l + (1 / 2 : ℝ) • j) - (1 / 2 : ℝ) • l =
        x - l - (1 / 2 : ℝ) • j by
          calc
            _ = x - ((1 / 2 : ℝ) • l + (1 / 2 : ℝ) • l) - (1 / 2 : ℝ) • j := by abel
            _ = _ := by rw [hl],
      sub_add_eq_sub_sub, mul_assoc]
  rw [hcomp]
  change (∫ p, S x p ∂((Σ₀).prod Σ₀)) - (∫ p, P x p ∂((Σ₀).prod Σ₀)) = _
  rw [← integral_sub hS hP]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp only [S, P, m]; rw [sub_mul]

private theorem moment_product_integrable :
    Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) *
      (japaneseBracket p.1 ^ (-8 : ℤ) * japaneseBracket p.2 ^ (-8 : ℤ))) ((Σ₀).prod Σ₀) := by
  have hi := integrable_shift_weight (-8) (by norm_num)
  have hm : Integrable (fun l : Space ↦ ‖l‖ * japaneseBracket l ^ (-8 : ℤ)) Σ₀ :=
    (integrable_narrowWindow_first_shift_moment.sub hi).congr
      (.of_forall fun l ↦ by change (1 + ‖l‖) * _ - _ = _; ring)
  refine ((hm.mul_prod hi).add (hi.mul_prod hm)).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply]
  ring

private theorem norm_scalar_weyl_remainder {q f : Space → Space → ℂ} {v : Space → ℂ}
    {H D E : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hq₀ : ∀ p x, ‖q p x‖ ≤ D * japaneseBracket p ^ (-8 : ℤ))
    (hf₀ : ∀ p x, ‖f p x‖ ≤ E * japaneseBracket p ^ (-8 : ℤ))
    (hq₁ : ∀ p x y, ‖q p x - q p y‖ ≤
      (2 * Real.pi * H) * (D * japaneseBracket p ^ (-8 : ℤ)) * ‖x - y‖)
    (hf₁ : ∀ p x y, ‖f p x - f p y‖ ≤
      (2 * Real.pi * H) * (E * japaneseBracket p ^ (-8 : ℤ)) * ‖x - y‖)
    (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let r := weylPairIntegral Σ₀ Σ₀
      (fun p z ↦ weylComposeAmplitude q f p.1 p.2 z - q p.1 z * f p.2 z) v
    MemLp r 2 V ∧ lpNorm r 2 V ≤
      (Real.pi * H * D * E *
        (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) *
          (japaneseBracket p.1 ^ (-8 : ℤ) * japaneseBracket p.2 ^ (-8 : ℤ))
          ∂((Σ₀).prod Σ₀))) * lpNorm v 2 V := by
  dsimp only
  let s (p : Space × Space) := p.1 + p.2
  let W (p : Space × Space) :=
    (‖p.1‖ + ‖p.2‖) * (japaneseBracket p.1 ^ (-8 : ℤ) * japaneseBracket p.2 ^ (-8 : ℤ))
  let C := Real.pi * H * D * E
  have hw : Measurable W := by
    have hbr : Measurable (fun l : Space ↦ japaneseBracket l ^ (-8 : ℤ)) :=
      (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).measurable
    exact (measurable_fst.norm.add measurable_snd.norm).mul
      ((hbr.comp measurable_fst).mul (hbr.comp measurable_snd))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let m (t : Space × (Space × Space)) := t.1 - (1 / 2 : ℝ) • s t.2
  let K (x : Space) (p : Space × Space) :=
    (weylComposeAmplitude q f p.1 p.2 (m (x, p)) -
      q p.1 (m (x, p)) * f p.2 (m (x, p))) * v (x - s p)
  have hK : Measurable (Function.uncurry K) := by
    change Measurable (fun t : Space × (Space × Space) ↦
      (q t.2.1 (m t + (1 / 2 : ℝ) • t.2.2) * f t.2.2 (m t - (1 / 2 : ℝ) • t.2.1) -
        q t.2.1 (m t) * f t.2.2 (m t)) * v (t.1 - s t.2))
    have hp (g : Space × (Space × Space) → Space) (hg : Measurable g) :
        Measurable (fun t ↦ q t.2.1 (g t)) := hq.comp (measurable_snd.fst.prodMk hg)
    have hr (g : Space × (Space × Space) → Space) (hg : Measurable g) :
        Measurable (fun t ↦ f t.2.2 (g t)) := hf.comp (measurable_snd.snd.prodMk hg)
    have hm : Measurable m := by dsimp [m, s]; fun_prop
    have h₁ : Measurable (fun t : Space × (Space × Space) ↦ m t + (1 / 2 : ℝ) • t.2.2) := by fun_prop
    have h₂ : Measurable (fun t : Space × (Space × Space) ↦ m t - (1 / 2 : ℝ) • t.2.1) := by fun_prop
    have h₃ : Measurable (fun t : Space × (Space × Space) ↦ t.1 - s t.2) := by dsimp [s]; fun_prop
    exact (((hp _ h₁).mul (hr _ h₂)).sub ((hp m hm).mul (hr m hm))).mul (hv.comp h₃)
  have hdom (x : Space) (p : Space × Space) : ‖K x p‖ ≤ C * W p * ‖v (x - s p)‖ := by
    let z := m (x, p)
    let r := (1 / 2 : ℝ) • p.2
    let t := (1 / 2 : ℝ) • p.1
    let A := D * japaneseBracket p.1 ^ (-8 : ℤ)
    let B := E * japaneseBracket p.2 ^ (-8 : ℤ)
    have hA : 0 ≤ A := (norm_nonneg _).trans (hq₀ p.1 z)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf₀ p.2 z)
    have hq' : ‖q p.1 (z + r) - q p.1 z‖ ≤ (2 * Real.pi * H) * A * ‖r‖ := by
      simpa only [add_sub_cancel_left] using hq₁ p.1 (z + r) z
    have hf' : ‖f p.2 (z - t) - f p.2 z‖ ≤ (2 * Real.pi * H) * B * ‖t‖ := by
      simpa only [sub_sub_cancel_left, norm_neg] using hf₁ p.2 (z - t) z
    dsimp only [K]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖q p.1 (z + r) * f p.2 (z - t) - q p.1 z * f p.2 z‖ ≤ _
    rw [show q p.1 (z + r) * f p.2 (z - t) - q p.1 z * f p.2 z =
      (q p.1 (z + r) - q p.1 z) * f p.2 (z - t) +
        q p.1 z * (f p.2 (z - t) - f p.2 z) by ring]
    calc
      _ ≤ ‖q p.1 (z + r) - q p.1 z‖ * ‖f p.2 (z - t)‖ +
          ‖q p.1 z‖ * ‖f p.2 (z - t) - f p.2 z‖ := by
        simpa only [norm_mul] using norm_add_le
          ((q p.1 (z + r) - q p.1 z) * f p.2 (z - t))
          (q p.1 z * (f p.2 (z - t) - f p.2 z))
      _ ≤ ((2 * Real.pi * H) * A * ‖r‖) * B + A * ((2 * Real.pi * H) * B * ‖t‖) :=
        add_le_add (mul_le_mul hq' (hf₀ _ _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hq₀ _ _) hf' (norm_nonneg _) hA)
      _ = C * W p := by
        dsimp only [r, t, A, B, C, W]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        ring
  obtain ⟨_, hm, hb⟩ := memLp_integral_of_norm_le_parametric_shift
    (show Measurable s by exact measurable_fst.add measurable_snd) hK (hw.const_mul C)
    (moment_product_integrable.const_mul C) (fun p ↦ by dsimp [W]; positivity)
    hv hv₂ hdom
  rw [integral_const_mul] at hb
  exact ⟨hm, hb⟩

private theorem fourier_mul_sub_exterior {f g : Space → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfF : Integrable (𝓕 f)) (hgF : Integrable (𝓕 g)) (a b : ℂ) (l : Space) :
    𝓕 (fun y ↦ (f y + a) * (g y + b) - a * b) l =
      (∫ p : Space, (𝓕 f) p * (𝓕 g) (l - p)) + (𝓕 f) l * b + a * (𝓕 g) l := by
  have hfi : Integrable f V := hf.integrable_of_hasCompactSupport hfc
  have hgi : Integrable g V := hg.integrable_of_hasCompactSupport hgc
  have hfg : Integrable (f * g) :=
    (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right
  rw [← narrowWindow_fourier_mul_eq_convolution hf hg hfi hgi hfF hgF hfg l]
  let e (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫_ℝ) * Complex.I)
  have hem : AEStronglyMeasurable e V := by fun_prop
  have heb : ∀ᵐ y ∂V, ‖e y‖ ≤ 1 :=
    .of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have h₁ : Integrable (fun y ↦ e y * (f y * g y)) := hfg.bdd_mul hem heb
  have h₂ : Integrable (fun y ↦ e y * f y * b) := (hfi.bdd_mul hem heb).mul_const b
  have h₃ : Integrable (fun y ↦ a * (e y * g y)) := (hgi.bdd_mul hem heb).const_mul a
  simp only [Real.fourier_eq', smul_eq_mul]
  change (∫ y, e y * ((f y + a) * (g y + b) - a * b)) = _
  have heq (y : Space) : e y * ((f y + a) * (g y + b) - a * b) =
      (e y * (f y * g y) + e y * f y * b) + a * (e y * g y) := by ring
  simp_rw [heq]
  have h₁₂ : Integrable (fun y ↦ e y * (f y * g y) + e y * f y * b) := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_mul_const, integral_const_mul]
  rfl

private theorem integral_narrowWindow_principal_expand
    {q f : Space → Space → ℂ} {a b : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (ha : Measurable a) (hb : Measurable b) {v : Space → ℂ} (hv : Measurable v) (x : Space)
    (hi : Integrable (fun p : Space × Space ↦
      (if p.1 = 0 then a (x - (1 / 2 : ℝ) • (p.1 + p.2)) else q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2))) *
      (if p.2 = 0 then b (x - (1 / 2 : ℝ) • (p.1 + p.2)) else f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2))) *
        v (x - (p.1 + p.2))) ((Σ₀).prod Σ₀)) :
    let Q := fun l w ↦ if l = 0 then a w else q l w
    let F := fun l w ↦ if l = 0 then b w else f l w
    let m := fun l ↦ x - (1 / 2 : ℝ) • l
    Integrable (fun l : Space ↦ ((∫ p : Space, q p (m l) * f (l - p) (m l)) +
        q l (m l) * b (m l) + a (m l) * f l (m l)) * v (x - l)) V ∧
    weylPairIntegral Σ₀ Σ₀ (fun p w ↦ Q p.1 w * F p.2 w) v x =
      (∫ l : Space, ((∫ p : Space, q p (m l) * f (l - p) (m l)) +
        q l (m l) * b (m l) + a (m l) * f l (m l)) * v (x - l)) + a x * b x * v x := by
  dsimp only
  let Q (l w : Space) := if l = 0 then a w else q l w
  let F (l w : Space) := if l = 0 then b w else f l w
  let m (l : Space) := x - (1 / 2 : ℝ) • l
  let G (p : Space × Space) := Q p.1 (m (p.1 + p.2)) * F p.2 (m (p.1 + p.2)) *
    v (x - (p.1 + p.2))
  have hQm : Measurable (Function.uncurry Q) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (ha.comp measurable_snd) hq
  have hFm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (hb.comp measurable_snd) hf
  have hm : Measurable (fun p : Space × Space ↦ m (p.1 + p.2)) := by dsimp [m]; fun_prop
  have hG : Measurable G := ((hQm.comp (measurable_fst.prodMk hm)).mul
    (hFm.comp (measurable_snd.prodMk hm))).mul
      (hv.comp (measurable_const.sub (measurable_fst.add measurable_snd)))
  have hI : Integrable G ((Σ₀).prod Σ₀) := hi
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add] at hI
  obtain ⟨⟨hvv, hvd⟩, ⟨hdv, hdd⟩⟩ :=
    (integrable_add_measure.mp hI).imp integrable_add_measure.mp integrable_add_measure.mp
  have hz := Measure.ae_ne V (0 : Space)
  have hevv : G =ᵐ[(V).prod V] (fun p ↦
      q p.1 (m (p.1 + p.2)) * f p.2 (m (p.1 + p.2)) * v (x - (p.1 + p.2))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz,
      Measure.quasiMeasurePreserving_snd.ae hz] with p hp hr
    simp only [G, Q, F, ite_eq_right hp, ite_eq_right hr]
  have hevd : (fun l ↦ G (l, 0)) =ᵐ[V]
      (fun l ↦ q l (m l) * b (m l) * v (x - l)) := by
    filter_upwards [hz] with l hl
    simp only [G, Q, F, ite_eq_right hl, ite_true, add_zero]
  have hedv : (fun l ↦ G (0, l)) =ᵐ[V]
      (fun l ↦ a (m l) * f l (m l) * v (x - l)) := by
    filter_upwards [hz] with l hl
    simp only [G, Q, F, ite_eq_right hl, ite_true, zero_add]
  have hvd' : Integrable (fun l ↦ G (l, 0)) := by
    rw [Measure.prod_dirac] at hvd
    exact (integrable_map_measure hG.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mp hvd
  have hdv' : Integrable (fun l ↦ G (0, l)) := by
    rw [Measure.dirac_prod] at hdv
    exact (integrable_map_measure hG.aestronglyMeasurable
      (measurable_const.prodMk measurable_id).aemeasurable).mp hdv
  have hva : Integrable (fun l ↦ (∫ p : Space, q p (m l) * f (l - p) (m l)) * v (x - l)) := by
    let T := MeasurableEquiv.shearAddRight Space
    have hT : MeasurePreserving T ((V).prod V) ((V).prod V) := measurePreserving_prod_add V V
    let J (p : Space × Space) := q p.1 (m p.2) * f (p.2 - p.1) (m p.2) * v (x - p.2)
    have hJ : Integrable (J ∘ T) ((V).prod V) := (hvv.congr hevv).congr
      (.of_forall fun p ↦ by change _ = J (p.1, p.1 + p.2); simp only [J, add_sub_cancel_left])
    simpa only [J, integral_mul_const] using
      ((hT.integrable_comp_emb T.measurableEmbedding).mp hJ).integral_prod_right
  have hqa := hvd'.congr hevd
  have hfa := hdv'.congr hedv
  refine ⟨((hva.add hqa).add hfa).congr (.of_forall fun l ↦ by
    simp only [Pi.add_apply, add_mul, m]), ?_⟩
  have hml : Measurable (fun l : Space ↦ (l, (0 : Space))) := by fun_prop
  have hmr : Measurable (Prod.mk (0 : Space) : Space → Space × Space) := by
    exact measurable_const.prodMk measurable_id
  change (∫ p, G p ∂((Σ₀).prod Σ₀)) = _
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure (hvv.add_measure hvd) (hdv.add_measure hdd),
    integral_add_measure hvv hvd, integral_add_measure hdv hdd,
    integral_congr_ae hevv]
  change weylPairIntegral V V (fun p w ↦ q p.1 w * f p.2 w) v x + _ + _ = _
  rw [integral_narrowWindow_principal_density q f v x (hvv.congr hevv),
    Measure.prod_dirac, Measure.dirac_prod, Measure.dirac_prod_dirac,
    integral_map hml.aemeasurable hG.aestronglyMeasurable,
    integral_map hmr.aemeasurable hG.aestronglyMeasurable,
    integral_dirac, integral_congr_ae hevd, integral_congr_ae hedv]
  simp only [G, m, Q, F, zero_add, ite_true, smul_zero, sub_zero, add_mul]
  have hsum := integral_add (hva.add hqa) hfa
  simp only [Pi.add_apply, m] at hsum
  rw [hsum, integral_add hva hqa]
  ring

private theorem narrowWindow_principal_product {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : Continuous (Function.uncurry q)) (hf : Continuous (Function.uncurry f))
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    (hqi : ∀ z, Integrable (windowSpatialFourier (fun y w ↦ q y w - q y₀ w) · z))
    (hfi : ∀ z, Integrable (windowSpatialFourier (fun y w ↦ f y w - f y₀ w) · z))
    {v : Space → ℂ} (hv : Measurable v) (x : Space)
    (hi : Integrable (fun p : Space × Space ↦
      narrowWindowEntryAmplitude q y₀ H p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      narrowWindowEntryAmplitude f y₀ H p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) ((Σ₀).prod Σ₀)) :
    weylPairIntegral Σ₀ Σ₀ (fun p z ↦
      narrowWindowEntryAmplitude q y₀ H p.1 z * narrowWindowEntryAmplitude f y₀ H p.2 z) v x =
      weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H) v x := by
  let h := 2 * Real.pi * H
  let a (y z : Space) := q y z - q y₀ z
  let b (y z : Space) := f y z - f y₀ z
  let A (l z : Space) := windowSpatialFourier a l (h • z)
  let B (l z : Space) := windowSpatialFourier b l (h • z)
  let m (l : Space) := x - (1 / 2 : ℝ) • l
  have haq : Continuous (Function.uncurry a) :=
    hq.sub (hq.comp (continuous_const.prodMk continuous_snd))
  have hbf : Continuous (Function.uncurry b) :=
    hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
  have hs : Measurable (fun t : Space × Space ↦ (t.1, h • t.2)) := by fun_prop
  have hA : Measurable (Function.uncurry A) :=
    (continuous_window_spatial_fourier_of_compact_support hK haq
      (compact_symbol_support hK hqe)).measurable.comp hs
  have hB : Measurable (Function.uncurry B) :=
    (continuous_window_spatial_fourier_of_compact_support hK hbf
      (compact_symbol_support hK hfe)).measurable.comp hs
  have hq₀ : Measurable (fun z ↦ q y₀ (h • z)) :=
    hq.measurable.comp (f := fun z : Space ↦ (y₀, h • z)) (by fun_prop)
  have hf₀ : Measurable (fun z ↦ f y₀ (h • z)) :=
    hf.measurable.comp (f := fun z : Space ↦ (y₀, h • z)) (by fun_prop)
  obtain ⟨hI, hmain⟩ := integral_narrowWindow_principal_expand hA hB hq₀ hf₀ hv x hi
  refine hmain.trans ?_
  let P := narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H
  let d (l : Space) := windowSpatialFourier
    (fun y z ↦ q y z * f y z - q y₀ z * f y₀ z) l (h • m l)
  have hd (l : Space) :
      d l = (∫ p : Space, A p (m l) * B (l - p) (m l)) +
        A l (m l) * f y₀ (h • m l) + q y₀ (h • m l) * B l (m l) := by
    let z := h • m l
    have hc (c : Space → Space → ℂ) (hc : Continuous (Function.uncurry c)) :
        Continuous (fun y ↦ c y z) := hc.comp (continuous_id.prodMk continuous_const)
    have hca : HasCompactSupport (fun y ↦ a y z) :=
      hK.of_isClosed_subset isClosed_closure (compact_symbol_support hK hqe z)
    have hcb : HasCompactSupport (fun y ↦ b y z) :=
      hK.of_isClosed_subset isClosed_closure (compact_symbol_support hK hfe z)
    have heq : (fun y ↦ (a y z + q y₀ z) * (b y z + f y₀ z) - q y₀ z * f y₀ z) =
        (fun y ↦ q y z * f y z - q y₀ z * f y₀ z) := by
      funext y
      simp only [a, b, sub_add_cancel]
    have hF := fourier_mul_sub_exterior (hc a haq) (hc b hbf) hca hcb
      (hqi z) (hfi z) (q y₀ z) (f y₀ z) l
    rw [heq] at hF
    exact hF
  change Integrable (fun l ↦ ((∫ p : Space, A p (m l) * B (l - p) (m l)) +
    A l (m l) * f y₀ (h • m l) + q y₀ (h • m l) * B l (m l)) * v (x - l)) V at hI
  change (∫ l : Space, ((∫ p : Space, A p (m l) * B (l - p) (m l)) +
    A l (m l) * f y₀ (h • m l) + q y₀ (h • m l) * B l (m l)) * v (x - l)) +
    q y₀ (h • x) * f y₀ (h • x) * v x = _
  simp_rw [← hd] at hI ⊢
  let F (l : Space) := P l (m l) * v (x - l)
  have he : F =ᵐ[V] (fun l ↦ d l * v (x - l)) := by
    filter_upwards [Measure.ae_ne V (0 : Space)] with l hl
    simp only [F, P, narrowWindowEntryAmplitude, ite_eq_right hl, d, h]
  have hzero : F 0 = q y₀ (h • x) * f y₀ (h • x) * v x := by
    simp only [F, P, narrowWindowEntryAmplitude, ite_true, m, smul_zero, sub_zero, h]
  change _ = ∫ l, F l ∂Σ₀
  rw [integral_add_measure (hI.congr he.symm) (integrable_dirac eNorm_lt_top),
    integral_dirac, hzero, integral_congr_ae he]

private def narrowWindowEnvelopeConstant (K : Set Space) : ℝ :=
  1 + 2 * (4112 * (9 * volume.real K))

private theorem narrowWindowEnvelopeConstant_nonneg (K : Set Space) :
    0 ≤ narrowWindowEnvelopeConstant K := by unfold narrowWindowEnvelopeConstant; positivity

private def narrowWindowProductConstant (K : Set Space) : ℝ :=
  Real.pi * narrowWindowEnvelopeConstant K ^ 2 *
    (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) *
      (japaneseBracket p.1 ^ (-8 : ℤ) * japaneseBracket p.2 ^ (-8 : ℤ)) ∂((Σ₀).prod Σ₀))

private theorem narrowWindowProductConstant_nonneg (K : Set Space) :
    0 ≤ narrowWindowProductConstant K := by
  unfold narrowWindowProductConstant
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)

private theorem integrable_narrowWindow_density {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {L : ℝ}
    (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (z : Space) :
    Integrable (fun l ↦ windowSpatialFourier (fun y w ↦ q y w - q y₀ w) l z) V := by
  have hc := continuous_window_spatial_fourier_of_compact_support
    (a := fun y w ↦ q y w - q y₀ w) hK
    (hq.continuous.sub (hq.continuous.comp (continuous_const.prodMk continuous_snd)))
    (compact_symbol_support hK he)
  refine (((integrable_add_measure.mp (integrable_shift_weight (-8) (by norm_num))).1).const_mul
    ((4112 * (9 * volume.real K)) * (2 * L))).mono'
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (.of_forall fun l ↦ (narrowWindow_fourier_entry_envelopes hK hq hJ he l z z).1)

private theorem lpNorm_narrowWindow_scalar_product_le
    {K : Set Space} (hK : IsCompact K) {q f : Space → Space → ℂ} {y₀ : Space}
    {H L M : ℝ} (hH : 0 < H) (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hf : ContDiff ℝ 10 (Function.uncurry f))
    (hqJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hfJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let c := narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H
    let r := weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) - weylFourierOp Σ₀ c v
    MemLp r 2 V ∧ lpNorm r 2 V ≤ narrowWindowProductConstant K * H * L * M * lpNorm v 2 V := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H
  let b := narrowWindowEntryAmplitude f y₀ H
  let D := narrowWindowEnvelopeConstant K * L
  let E := narrowWindowEnvelopeConstant K * M
  let w (l : Space) := japaneseBracket l ^ (-8 : ℤ)
  have hw : Measurable w :=
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).measurable
  have hwI := integrable_shift_weight (-8) (by norm_num)
  have ha := measurable_narrowWindowEntryAmplitude hK H hq.continuous hqe
  have hb := measurable_narrowWindowEntryAmplitude hK H hf.continuous hfe
  have hqa : ∀ p x, ‖a p x‖ ≤ D * w p :=
    fun p x ↦ (scale_narrowWindowEntryAmplitude hK hH hq hqJ hqe p x x).1
  have hfb : ∀ p x, ‖b p x‖ ≤ E * w p :=
    fun p x ↦ (scale_narrowWindowEntryAmplitude hK hH hf hfJ hfe p x x).1
  have hD : 0 ≤ D := mul_nonneg (narrowWindowEnvelopeConstant_nonneg K)
    ((norm_nonneg _).trans (hqJ 0 (by omega) (0, 0)))
  have hE : 0 ≤ E := mul_nonneg (narrowWindowEnvelopeConstant_nonneg K)
    ((norm_nonneg _).trans (hfJ 0 (by omega) (0, 0)))
  obtain ⟨hcomp, hI⟩ := weyl_compose_ae_of_envelopes ha hb (hw.const_mul D) (hw.const_mul E)
    (hwI.const_mul D) (hwI.const_mul E) hqa hfb hv hv₂
  have he : (weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) -
      weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H) v) =ᵐ[V]
      weylPairIntegral Σ₀ Σ₀
        (fun p z ↦ weylComposeAmplitude a b p.1 p.2 z - a p.1 z * b p.2 z) v := by
    filter_upwards [hcomp, hI] with x hx hi
    rw [narrowWindow_principal_product hK H hq.continuous hf.continuous hqe hfe
      (integrable_narrowWindow_density hK hq hqJ hqe)
      (integrable_narrowWindow_density hK hf hfJ hfe) hv x hi] at hx
    exact hx
  obtain ⟨hr, hn⟩ := norm_scalar_weyl_remainder hH hD hE ha hb hqa hfb
    (fun p x y ↦ (scale_narrowWindowEntryAmplitude hK hH hq hqJ hqe p x y).2)
    (fun p x y ↦ (scale_narrowWindowEntryAmplitude hK hH hf hfJ hfe p x y).2) hv hv₂
  refine ⟨(memLp_congr_ae he).mpr hr, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
  apply hn.trans_eq
  unfold narrowWindowProductConstant
  dsimp only [D, E]
  ring

/-- In angular midpoint normalization the scalar Weyl composition differs from
the Weyl action of the pointwise product by an (L^2) remainder of order
`H ^ (1 - 2 / 100)`. The constant is uniform in the slice and depends only
on the common compact set and the two jet constants. -/
theorem memLp_narrowWindow_scalar_product {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q f : Space → Space → ℂ} {y₀ : Space} {H : ℝ},
    0 < H → ContDiff ℝ 10 (Function.uncurry q) → ContDiff ℝ 10 (Function.uncurry f) →
    (∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤
      L * H ^ (-(1 / 100 : ℝ))) →
    (∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤
      M * H ^ (-(1 / 100 : ℝ))) →
    (∀ y ∉ K, ∀ z, q y z = q y₀ z) → (∀ y ∉ K, ∀ z, f y z = f y₀ z) →
    ∀ v : L²,
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let c := narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H
    let r := weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) - weylFourierOp Σ₀ c v
    MemLp r 2 V ∧ lpNorm r 2 V ≤ C * H ^ (1 - 2 / 100 : ℝ) * ‖v‖ := by
  refine ⟨narrowWindowProductConstant K * L * M,
    mul_nonneg (mul_nonneg (narrowWindowProductConstant_nonneg K) hL) hM, ?_⟩
  intro q f y₀ H hH hq hf hqJ hfJ hqe hfe v
  obtain ⟨hr, hb⟩ := lpNorm_narrowWindow_scalar_product_le hK hH hq hf hqJ hfJ hqe hfe
    (Lp.stronglyMeasurable v).measurable (Lp.memLp v)
  refine ⟨hr, hb.trans_eq ?_⟩
  have hn : lpNorm v 2 V = ‖v‖ := by rw [← toReal_eLpNorm, Lp.norm_def]
  rw [hn, show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
    Real.rpow_add hH, Real.rpow_one, Real.rpow_add hH]
  ring

private theorem memLp_narrowWindowEntry {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) {v : Space → ℂ} (hv : MemLp v 2 V) :
    let Q := narrowWindowEntryAmplitude q y₀ H
    (∀ᵐ x ∂V, Integrable (fun l ↦ Q l (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀) ∧
      MemLp (weylFourierOp Σ₀ Q v) 2 V := by
  have hb (l z : Space) := (scale_narrowWindowEntryAmplitude hK hH hq hJ he l z z).1
  exact (memLp_weylFourierOp_of_norm_le
    (measurable_narrowWindowEntryAmplitude hK H hq.continuous he) (.of_forall hb)
    ((integrable_shift_weight (-8) (by norm_num)).const_mul _) hv).imp id And.left

private theorem measurable_weylFourierOp {q : Space → Space → ℂ} {v : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hv : Measurable v) :
    Measurable (weylFourierOp Σ₀ q v) := by
  have hm : Measurable (fun t : Space × Space ↦ (t.2, t.1 - (1 / 2 : ℝ) • t.2)) := by fun_prop
  have hs : Measurable (fun t : Space × Space ↦ t.1 - t.2) := by fun_prop
  exact ((hq.comp hm).mul (hv.comp hs)).stronglyMeasurable.integral_prod_right'.measurable

private theorem ae_weylFourierOp_congr {q : Space → Space → ℂ} {v w : Space → ℂ}
    (hv : Measurable v) (hw : Measurable w) (he : v =ᵐ[V] w) :
    weylFourierOp Σ₀ q v =ᵐ[V] weylFourierOp Σ₀ q w := by
  have hs : Measurable (fun t : Space × Space ↦ t.1 - t.2) := by fun_prop
  have ht : ∀ᵐ x ∂V, ∀ᵐ l ∂Σ₀, v (x - l) = w (x - l) := by
    have hm : MeasurableSet {t : Space × Space | v (t.1 - t.2) = w (t.1 - t.2)} :=
      measurableSet_eq_fun (hv.comp hs) (hw.comp hs)
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun l ↦ (measurePreserving_sub_right V l).quasiMeasurePreserving.ae he
  filter_upwards [ht] with x hx
  exact integral_congr_ae (hx.mono fun l hl ↦
    congrArg (q l (x - (1 / 2 : ℝ) • l) * ·) hl)

private theorem narrowWindow_entry_row_ae {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 10 (Function.uncurry q))
    (hJ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) {v : Space → ℂ} (hv : MemLp v 2 V) :
    weylFourierOp Σ₀ (narrowWindowEntryAmplitude q y₀ H) v =ᵐ[V]
      (weylFourierOp V (scaledWeylAmplitude (windowSpatialFourier (fun y z ↦ q y z - q y₀ z))
        (2 * Real.pi * H)) v + weylFourierOp (Measure.dirac 0)
          (scaledWeylAmplitude (fun _ ↦ q y₀) (2 * Real.pi * H)) v) := by
  filter_upwards [(memLp_narrowWindowEntry hK hH hq hJ he hv).1] with x hx
  obtain ⟨hV, hD⟩ := integrable_add_measure.mp hx
  simp only [weylFourierOp, Pi.add_apply]
  rw [integral_add_measure hV hD]
  congr 1
  · apply integral_congr_ae
    filter_upwards [Measure.ae_ne V (0 : Space)] with l hl
    simp only [narrowWindowEntryAmplitude, ite_eq_right hl, scaledWeylAmplitude]
  · simp only [integral_dirac, narrowWindowEntryAmplitude, ite_true, scaledWeylAmplitude]

private theorem narrowWindow_matrix_row_ae {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → Mat₂} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hJ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z)
    {W : PairL² →L[ℂ] PairL²} (hW : ∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v)
    (u : PairL²) (i : Fin 2) :
    (𝓕 ((W u) i) : L²) =ᵐ[V]
      (fun x ↦ ∑ j, weylFourierOp Σ₀ (narrowWindowEntryAmplitude
        (fun y z ↦ q y z i j) y₀ H) (𝓕 (u j) : L²) x) := by
  let R := windowMatrixWeylFourierRow
    (fun i j l z ↦ windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l)
    (q y₀) (2 * Real.pi * H) u
  let S (i j : Fin 2) := weylFourierOp Σ₀ (narrowWindowEntryAmplitude
    (fun y z ↦ q y z i j) y₀ H) (𝓕 (u j) : L²)
  have hentry (i j : Fin 2) : ∀ᵐ x ∂V,
      S i j x = weylFourierOp V (scaledWeylAmplitude (fun l z ↦
        windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l)
        (2 * Real.pi * H)) (𝓕 (u j) : L²) x +
      weylFourierOp (Measure.dirac 0) (scaledWeylAmplitude (fun _ z ↦ q y₀ z i j)
        (2 * Real.pi * H)) (𝓕 (u j) : L²) x :=
    narrowWindow_entry_row_ae hK (q := fun y z ↦ q y z i j) (y₀ := y₀) hH (hq i j) (fun n hn t ↦ hJ n hn t i j)
      (fun y hy z ↦ congrArg (fun A : Mat₂ ↦ A i j) (he y hy z)) (Lp.memLp _)
  have hR (i : Fin 2) : R i =ᵐ[V] (fun x ↦ ∑ j, S i j x) := by
    filter_upwards [ae_all_iff.2 (hentry i)] with x hx
    simp only [R, windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply, hx]
  have hmem (i : Fin 2) : MemLp (R i) 2 V := by
    apply (memLp_congr_ae (hR i)).mpr
    refine memLp_finsetSum _ fun j _ ↦ ?_
    exact (memLp_narrowWindowEntry hK (q := fun y z ↦ q y z i j) (y₀ := y₀) hH (hq i j) (fun n hn t ↦ hJ n hn t i j)
      (fun y hy z ↦ congrArg (fun A : Mat₂ ↦ A i j) (he y hy z)) (Lp.memLp _)).2
  have hEq : W u = (toLp 2 (fun i ↦ 𝓕⁻ ((hmem i).toLp (R i))) : PairL²) := by
    apply ext_inner_left ℂ
    intro v
    rw [hW]
    exact windowMatrixWeylPairing_eq_inner _ _ _ _ _ hmem
  have hFi : (𝓕 ((W u) i) : L²) = (hmem i).toLp (R i) := by
    rw [hEq]
    change (𝓕 (𝓕⁻ ((hmem i).toLp (R i))) : L²) = _
    exact FourierTransform.fourier_fourierInv_eq _
  rw [hFi]
  exact ((hmem i).coeFn_toLp).trans (hR i)

private theorem scalar_product_jet {f g : Space × Space → ℂ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : ContDiff ℝ 10 f) (hg : ContDiff ℝ 10 g)
    (hF : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n f t‖ ≤ L)
    (hG : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n g t‖ ≤ M)
    (n : ℕ) (hn : n ≤ 10) (t : Space × Space) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x * g x) t‖ ≤ (2 : ℝ)^10 * L * M := by
  refine (norm_iteratedFDeriv_mul_le hf hg t (by exact_mod_cast hn)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * L * M := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hF _ (hi'.trans hn) _
      · exact hG _ (by omega) _
    _ = (2 : ℝ)^n * L * M := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) hL) hM

private theorem matrix_product_jets {q f : Space → Space → Mat₂} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hf : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ f t.1 t.2 i j))
    (hQ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (hF : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤ M) :
    (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ (q t.1 t.2 * f t.1 t.2) i j)) ∧
    (∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n
      (fun s : Space × Space ↦ (q s.1 s.2 * f s.1 s.2) i j) t‖ ≤ 2 * ((2 : ℝ)^10 * L * M)) := by
  have hsm (i j k : Fin 2) : ContDiff ℝ 10
      (fun t : Space × Space ↦ q t.1 t.2 i k * f t.1 t.2 k j) :=
    (hq i k).mul (hf k j)
  refine ⟨fun i j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact (hsm i j 0).add (hsm i j 1), ?_⟩
  intro n hn t i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change ‖iteratedFDeriv ℝ n
    ((fun s : Space × Space ↦ q s.1 s.2 i 0 * f s.1 s.2 0 j) +
      (fun s : Space × Space ↦ q s.1 s.2 i 1 * f s.1 s.2 1 j)) t‖ ≤ _
  have hn' : (n : ℕ∞ω) ≤ 10 := by exact_mod_cast hn
  rw [iteratedFDeriv_add_apply ((hsm i j 0).contDiffAt.of_le hn') ((hsm i j 1).contDiffAt.of_le hn')]
  have hb (k : Fin 2) := scalar_product_jet hL hM (hq i k) (hf k j)
    (fun n hn t ↦ hQ n hn t i k) (fun n hn t ↦ hF n hn t k j) n hn t
  exact (norm_add_le _ _).trans (by linarith only [hb 0, hb 1])

private theorem narrowWindowEntryAmplitude_add {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : Continuous (Function.uncurry q)) (hf : Continuous (Function.uncurry f))
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    (l z : Space) :
    narrowWindowEntryAmplitude (fun y z ↦ q y z + f y z) y₀ H l z =
      narrowWindowEntryAmplitude q y₀ H l z + narrowWindowEntryAmplitude f y₀ H l z := by
  by_cases hl : l = 0
  · simp only [narrowWindowEntryAmplitude, hl, ite_true]
  · simp only [narrowWindowEntryAmplitude, ite_eq_right hl]
    let w := (2 * Real.pi * H) • z
    let a (y : Space) := q y w - q y₀ w
    let b (y : Space) := f y w - f y₀ w
    have ha : Integrable a V :=
      ((hq.comp (continuous_id.prodMk continuous_const)).sub continuous_const).integrable_of_hasCompactSupport
        (hK.of_isClosed_subset isClosed_closure (compact_symbol_support hK hqe w))
    have hb : Integrable b V :=
      ((hf.comp (continuous_id.prodMk continuous_const)).sub continuous_const).integrable_of_hasCompactSupport
        (hK.of_isClosed_subset isClosed_closure (compact_symbol_support hK hfe w))
    change (𝓕 (fun y ↦ q y w + f y w - (q y₀ w + f y₀ w))) l = (𝓕 a) l + (𝓕 b) l
    have heq : (fun y ↦ q y w + f y w - (q y₀ w + f y₀ w)) = a + b := by
      funext y
      change _ = (q y w - q y₀ w) + (f y w - f y₀ w)
      ring
    rw [heq]
    simp only [Real.fourier_eq', Pi.add_apply, smul_eq_mul, mul_add]
    let e (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫_ℝ) * Complex.I)
    have hem : AEStronglyMeasurable e V := by fun_prop
    have heb : ∀ᵐ y ∂V, ‖e y‖ ≤ 1 :=
      .of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le
    exact integral_add (ha.bdd_mul hem heb) (hb.bdd_mul hem heb)

private theorem ae_weylFourierOp_add_input {q : Space → Space → ℂ} {v w : Space → ℂ}
    (hi : ∀ᵐ x ∂V, Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀)
    (hj : ∀ᵐ x ∂V, Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * w (x - l)) Σ₀) :
    weylFourierOp Σ₀ q (v + w) =ᵐ[V] weylFourierOp Σ₀ q v + weylFourierOp Σ₀ q w := by
  filter_upwards [hi, hj] with x hx hy
  simp only [weylFourierOp, Pi.add_apply, mul_add, integral_add hx hy]

private theorem ae_weylFourierOp_add_amplitude {q f : Space → Space → ℂ} {v : Space → ℂ}
    (hi : ∀ᵐ x ∂V, Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀)
    (hj : ∀ᵐ x ∂V, Integrable (fun l ↦ f l (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀) :
    weylFourierOp Σ₀ (fun l z ↦ q l z + f l z) v =ᵐ[V]
      weylFourierOp Σ₀ q v + weylFourierOp Σ₀ f v := by
  filter_upwards [hi, hj] with x hx hy
  simp only [weylFourierOp, Pi.add_apply, add_mul, integral_add hx hy]

private theorem norm_narrowWindow_matrix_product_le
    {K : Set Space} (hK : IsCompact K) {q f : Space → Space → Mat₂} {y₀ : Space}
    {H L M : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hf : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ f t.1 t.2 i j))
    (hQ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (hF : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {A B P : PairL² →L[ℂ] PairL²}
    (hA : ∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v)
    (hB : ∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v)
    (hP : ∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y z) u v) :
    ‖A.comp B - P‖ ≤ 8 * (narrowWindowProductConstant K * H * L * M) := by
  let T := narrowWindowProductConstant K * H * L * M
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg
    (narrowWindowProductConstant_nonneg K) hH.le) hL) hM
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 8 * T)
  intro u
  let v (k : Fin 2) : L² := 𝓕 (u k)
  let Q (i j : Fin 2) (y z : Space) := q y z i j
  let F (j k : Fin 2) (y z : Space) := f y z j k
  let a (i j : Fin 2) := narrowWindowEntryAmplitude (Q i j) y₀ H
  let b (j k : Fin 2) := narrowWindowEntryAmplitude (F j k) y₀ H
  let c (i j k : Fin 2) := narrowWindowEntryAmplitude
    (fun y z ↦ Q i j y z * F j k y z) y₀ H
  let S (j k : Fin 2) := weylFourierOp Σ₀ (b j k) (v k)
  let R (i j k : Fin 2) := weylFourierOp Σ₀ (a i j) (S j k) - weylFourierOp Σ₀ (c i j k) (v k)
  have hQe (i j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      Q i j y z = Q i j y₀ z := congrArg (fun G : Mat₂ ↦ G i j) (hqe y hy z)
  have hFe (j k : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      F j k y z = F j k y₀ z := congrArg (fun G : Mat₂ ↦ G j k) (hfe y hy z)
  have hvm (k : Fin 2) := (Lp.stronglyMeasurable (v k)).measurable
  have hS (j k : Fin 2) : MemLp (S j k) 2 V :=
    (memLp_narrowWindowEntry hK (q := F j k) (y₀ := y₀) hH (hf j k) (fun n hn t ↦ hF n hn t j k)
      (hFe j k) (Lp.memLp (v k))).2
  have hSm (j k : Fin 2) : Measurable (S j k) :=
    measurable_weylFourierOp (measurable_narrowWindowEntryAmplitude hK (q := F j k) (y₀ := y₀) H
      (hf j k).continuous (hFe j k)) (hvm k)
  have hR (i j k : Fin 2) : MemLp (R i j k) 2 V ∧ lpNorm (R i j k) 2 V ≤ T * ‖u‖ := by
    obtain ⟨hr, hn⟩ := lpNorm_narrowWindow_scalar_product_le hK (q := Q i j) (f := F j k) (y₀ := y₀) hH (hq i j) (hf j k)
      (fun n hn t ↦ hQ n hn t i j) (fun n hn t ↦ hF n hn t j k)
      (hQe i j) (hFe j k) (hvm k) (Lp.memLp (v k))
    refine ⟨hr, hn.trans ?_⟩
    have hv : lpNorm (v k) 2 V ≤ ‖u‖ := by
      rw [← toReal_eLpNorm, ← Lp.norm_def]
      change ‖(𝓕 (u k) : L²)‖ ≤ _
      rw [Lp.norm_fourier_eq]
      exact PiLp.norm_apply_le u k
    exact mul_le_mul_of_nonneg_left hv hT
  have hArow (i : Fin 2) := narrowWindow_matrix_row_ae hK hH hq hQ hqe hA (B u) i
  have hBrow (j : Fin 2) :
      (𝓕 ((B u) j) : L²) =ᵐ[V] (S j 0 + S j 1) := by
    change (𝓕 ((B u) j) : L²) =ᵐ[V] (fun x ↦ S j 0 x + S j 1 x)
    simpa only [Fin.sum_univ_two, S, v, b, F] using
      narrowWindow_matrix_row_ae hK hH hf hF hfe hB u j
  have hBA (i j : Fin 2) :
      weylFourierOp Σ₀ (a i j) (𝓕 ((B u) j) : L²) =ᵐ[V]
        weylFourierOp Σ₀ (a i j) (S j 0) + weylFourierOp Σ₀ (a i j) (S j 1) := by
    refine (ae_weylFourierOp_congr (Lp.stronglyMeasurable _).measurable
      ((hSm j 0).add (hSm j 1)) (hBrow j)).trans ?_
    exact ae_weylFourierOp_add_input
      (memLp_narrowWindowEntry hK (q := fun y z ↦ q y z i j) (y₀ := y₀) hH (hq i j) (fun n hn t ↦ hQ n hn t i j) (hQe i j) (hS j 0)).1
      (memLp_narrowWindowEntry hK (q := fun y z ↦ q y z i j) (y₀ := y₀) hH (hq i j) (fun n hn t ↦ hQ n hn t i j) (hQe i j) (hS j 1)).1
  obtain ⟨hpf, hpJ⟩ := matrix_product_jets hL hM hq hf hQ hF
  have hpe (y : Space) (hy : y ∉ K) (z : Space) :
      q y z * f y z = q y₀ z * f y₀ z := by rw [hqe y hy, hfe y hy]
  have hProw (i : Fin 2) := narrowWindow_matrix_row_ae hK hH hpf hpJ hpe hP u i
  have hPC (i k : Fin 2) :
      weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ (q y z * f y z) i k) y₀ H) (v k) =ᵐ[V]
        weylFourierOp Σ₀ (c i 0 k) (v k) + weylFourierOp Σ₀ (c i 1 k) (v k) := by
    have hcf (j : Fin 2) : ContDiff ℝ 10 (Function.uncurry (fun y z ↦ Q i j y z * F j k y z)) :=
      (hq i j).mul (hf j k)
    have hce (j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
        Q i j y z * F j k y z = Q i j y₀ z * F j k y₀ z := by rw [hQe i j y hy, hFe j k y hy]
    have hcI (j : Fin 2) := (memLp_narrowWindowEntry hK (y₀ := y₀) hH (hcf j)
      (scalar_product_jet hL hM (hq i j) (hf j k)
        (fun n hn t ↦ hQ n hn t i j) (fun n hn t ↦ hF n hn t j k))
      (hce j) (Lp.memLp (v k))).1
    have heq : narrowWindowEntryAmplitude (fun y z ↦ (q y z * f y z) i k) y₀ H =
        fun l z ↦ c i 0 k l z + c i 1 k l z := by
      funext l z
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact narrowWindowEntryAmplitude_add hK H (hcf 0).continuous (hcf 1).continuous
        (hce 0) (hce 1) l z
    rw [heq]
    exact ae_weylFourierOp_add_amplitude (hcI 0) (hcI 1)
  let U := (A.comp B - P) u
  let E (i : Fin 2) := (R i 0 0 + R i 0 1) + (R i 1 0 + R i 1 1)
  have hU (i : Fin 2) : (𝓕 (U i) : L²) =ᵐ[V] E i := by
    have heq : (𝓕 (U i) : L²) = 𝓕 ((A (B u)) i) - 𝓕 ((P u) i) := by
      change (𝓕 ((A (B u)) i - (P u) i) : L²) = _
      exact fourier_sub _ _
    rw [heq]
    filter_upwards [Lp.coeFn_sub (𝓕 ((A (B u)) i) : L²) (𝓕 ((P u) i) : L²),
      hArow i, hProw i, hBA i 0, hBA i 1, hPC i 0, hPC i 1] with x hsub ha hp hab hac hpc hpd
    simp only [Fin.sum_univ_two, v, a, Q] at ha hp hab hac hpc hpd
    simp only [E, R, Pi.sub_apply, Pi.add_apply] at hsub hab hac hpc hpd ⊢
    rw [hsub, ha, hp, hab, hac, hpc, hpd]
    simp only [v]
    ring
  have hrow (i : Fin 2) : ‖U i‖ ≤ 4 * (T * ‖u‖) := by
    rw [← Lp.norm_fourier_eq, Lp.norm_def, eLpNorm_congr_ae (hU i), toReal_eLpNorm]
    have h₀ := lpNorm_add_le ((hR i 0 0).1.add (hR i 0 1).1)
      (g := R i 1 0 + R i 1 1) (by norm_num)
    have h₁ := lpNorm_add_le (hR i 0 0).1 (g := R i 0 1) (by norm_num)
    have h₂ := lpNorm_add_le (hR i 1 0).1 (g := R i 1 1) (by norm_num)
    change lpNorm ((R i 0 0 + R i 0 1) + (R i 1 0 + R i 1 1)) 2 V ≤ _
    linarith only [h₀, h₁, h₂, (hR i 0 0).2, (hR i 0 1).2, (hR i 1 0).2, (hR i 1 1).2]
  change ‖U‖ ≤ 8 * T * ‖u‖
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hrow 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2, sq_nonneg (T * ‖u‖)]

private theorem narrowWindow_measurePreserving_neg :
    MeasurePreserving (MeasurableEquiv.neg Space) Σ₀ Σ₀ := by
  refine ⟨(MeasurableEquiv.neg Space).measurable, ?_⟩
  rw [Measure.map_add _ _ (MeasurableEquiv.neg Space).measurable]
  change (V).map (fun l : Space ↦ -l) + (Measure.dirac (0 : Space)).map (fun l ↦ -l) = _
  rw [(Measure.measurePreserving_neg V).map_eq, Measure.map_dirac, neg_zero]

private theorem narrowWindow_entry_pairing_adjoint {q f : Space → Space → ℂ}
    {A : Space → ℝ} (hq : Measurable (Function.uncurry q)) (hAi : Integrable A Σ₀)
    (hA : ∀ l z, ‖q l z‖ ≤ A l) (hs : ∀ l z, f l z = conj (q (-l) z)) (v w : L²) :
    Integrable (fun x ↦ conj (w x) * weylFourierOp Σ₀ q v x) V ∧
    (∫ x, conj (w x) * weylFourierOp Σ₀ q v x) =
      conj (∫ x, conj (v x) * weylFourierOp Σ₀ f w x) := by
  let K (p : Space × Space) :=
    conj (w p.2) * (q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1))
  let T := MeasurableEquiv.shearAddRight Space
  have hT : MeasurePreserving T ((Σ₀).prod V) ((Σ₀).prod V) := measurePreserving_prod_add Σ₀ V
  have hshift (l x : Space) :
      K (T (l, x)) = conj (w (x + l)) * (q l (x + (1 / 2 : ℝ) • l) * v x) := by
    have hhalf : (1 / 2 : ℝ) • l + (1 / 2 : ℝ) • l = l := by rw [← add_smul]; norm_num
    have hm : l + x - (1 / 2 : ℝ) • l = x + (1 / 2 : ℝ) • l := by
      calc
        _ = ((1 / 2 : ℝ) • l + (1 / 2 : ℝ) • l) + x - (1 / 2 : ℝ) • l := by rw [hhalf]
        _ = _ := by abel
    change K (l, l + x) = _
    dsimp only [K]
    rw [hm, add_sub_cancel_left, add_comm l x]
  have hK : Integrable K ((Σ₀).prod V) := by
    have h₂ (z : L²) : Integrable (fun x ↦ ‖z x‖ ^ 2) V :=
      (Lp.memLp z).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hvI : Integrable (fun p : Space × Space ↦ A p.1 * ‖v (p.2 - p.1)‖ ^ 2)
        ((Σ₀).prod V) := by
      apply (hT.integrable_comp_emb T.measurableEmbedding).mp
      exact (hAi.mul_prod (h₂ v)).congr (.of_forall fun p ↦ by
        change _ = A p.1 * ‖v (p.1 + p.2 - p.1)‖ ^ 2
        rw [add_sub_cancel_left])
    have hwI := hAi.mul_prod (h₂ w)
    have hWm : Measurable (fun p : Space × Space ↦ conj (w p.2)) :=
      Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)
    have hVm : Measurable (fun p : Space × Space ↦ v (p.2 - p.1)) :=
      (Lp.stronglyMeasurable v).measurable.comp (measurable_snd.sub measurable_fst)
    have hQm : Measurable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1)) :=
      hq.comp (f := fun p : Space × Space ↦ (p.1, p.2 - (1 / 2 : ℝ) • p.1)) (by fun_prop)
    refine (hvI.add hwI).mono' (hWm.mul (hQm.mul hVm)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have ha : 0 ≤ A p.1 := (norm_nonneg _).trans (hA p.1 0)
    dsimp only [K, Pi.add_apply]
    simp only [norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖w p.2‖ * (A p.1 * ‖v (p.2 - p.1)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by
        rw [show ‖w p.2‖ * (A p.1 * ‖v (p.2 - p.1)‖) =
          A p.1 * (‖w p.2‖ * ‖v (p.2 - p.1)‖) by ring, ← mul_add]
        have hsq := sq_nonneg (‖v (p.2 - p.1)‖ - ‖w p.2‖)
        have hvSq := sq_nonneg (‖v (p.2 - p.1)‖)
        have hwSq := sq_nonneg (‖w p.2‖)
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hsq, hvSq, hwSq]) ha
  have hK' := hT.integrable_comp_of_integrable hK
  have hR (x : Space) : weylFourierOp Σ₀ f w x =
      ∫ l, conj (q l (x + (1 / 2 : ℝ) • l)) * w (x + l) ∂Σ₀ := by
    unfold weylFourierOp
    rw [← narrowWindow_measurePreserving_neg.integral_comp']
    apply integral_congr_ae
    exact .of_forall fun l ↦ by
      simp only [MeasurableEquiv.neg_apply, hs, neg_neg, smul_neg, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · simpa only [K, weylFourierOp, integral_const_mul] using hK.integral_prod_right
  calc
    _ = ∫ p, K p ∂((Σ₀).prod V) := by
      rw [integral_prod_symm _ hK]
      simp only [K, weylFourierOp, integral_const_mul]
    _ = ∫ p, (K ∘ T) p ∂((Σ₀).prod V) := (hT.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ hK', ← integral_conj]
      simp only [Function.comp_apply, hshift, hR, ← integral_conj, ← integral_const_mul,
        map_mul, Complex.conj_conj]
      congr 1
      funext x
      congr 1
      funext l
      ring

private theorem narrowWindowEntryAmplitude_conj {q f : Space → Space → ℂ}
    (h : ∀ y z, f y z = conj (q y z)) (y₀ : Space) (H : ℝ) (l z : Space) :
    narrowWindowEntryAmplitude f y₀ H l z = conj (narrowWindowEntryAmplitude q y₀ H (-l) z) := by
  by_cases hl : l = 0
  · simp only [hl, neg_zero, narrowWindowEntryAmplitude, ite_true, h]
  have hnl : -l ≠ 0 := neg_ne_zero.mpr hl
  simp only [narrowWindowEntryAmplitude, ite_eq_right hl, ite_eq_right hnl, windowSpatialFourier,
    Real.fourier_eq', smul_eq_mul, ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [map_mul, map_sub, h, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_right]
    congr 2
    push_cast
    ring

/-- A Hermitian frozen symbol gives a self-adjoint representative of the
narrow-window Weyl pairing, including its exterior multiplier. -/
theorem isSelfAdjoint_narrowWindow_weyl {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → Mat₂} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hQ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hHerm : ∀ y z, (q y z).IsHermitian)
    {W : PairL² →L[ℂ] PairL²} (hW : ∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) :
    IsSelfAdjoint W := by
  let a (i j : Fin 2) := narrowWindowEntryAmplitude (fun y z ↦ q y z i j) y₀ H
  let G (u v : PairL²) (i j : Fin 2) (x : Space) :=
    conj ((𝓕 (v i) : L²) x) * weylFourierOp Σ₀ (a i j) (𝓕 (u j) : L²) x
  have hAdj (u v : PairL²) (i j : Fin 2) :
      Integrable (G u v i j) V ∧ (∫ x, G u v i j x) = conj (∫ x, G v u j i x) := by
    apply narrowWindow_entry_pairing_adjoint
      (measurable_narrowWindowEntryAmplitude hK (q := fun y z ↦ q y z i j) (y₀ := y₀)
        H (hq i j).continuous (fun y hy z ↦ congrArg (fun M : Mat₂ ↦ M i j) (he y hy z)))
      ((integrable_shift_weight (-8) (by norm_num)).const_mul (narrowWindowEnvelopeConstant K * L))
    · intro l z
      exact (scale_narrowWindowEntryAmplitude hK (q := fun y z ↦ q y z i j) (y₀ := y₀)
        hH (hq i j) (fun n hn t ↦ hQ n hn t i j)
        (fun y hy z ↦ congrArg (fun M : Mat₂ ↦ M i j) (he y hy z)) l z z).1
    · exact narrowWindowEntryAmplitude_conj (fun y z ↦ ((hHerm y z).apply j i).symm) y₀ H
  have hpair (u v : PairL²) :
      ⟪v, W u⟫_ℂ = ∑ i, ∑ j, ∫ x, G u v i j x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Lp.inner_fourier_eq, L2.inner_def]
    have hrow := narrowWindow_matrix_row_ae hK hH hq hQ he hW u i
    calc
      _ = ∫ x, ∑ j, G u v i j x := by
        apply integral_congr_ae
        filter_upwards [hrow] with x hx
        rw [RCLike.inner_apply', hx]
        simp only [G, a, Finset.mul_sum]
      _ = _ := integral_finsetSum _ (fun j _ ↦ (hAdj u v i j).1)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪W u, v⟫_ℂ = ⟪u, W v⟫_ℂ
  rw [← inner_conj_symm, hpair, hpair]
  simp only [map_sum, fun i j ↦ (hAdj u v i j).2, Complex.conj_conj]
  exact Finset.sum_comm

private theorem exists_narrowWindow_representative {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → Mat₂} {y₀ : Space} {H L : ℝ} (hH : 0 < H) (hL : 0 ≤ L)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hQ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) :
    ∃ W : PairL² →L[ℂ] PairL², ∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v := by
  obtain ⟨_, _, hW⟩ := exists_narrowWindow_weyl_of_jets hK
    (mul_nonneg hL (Real.rpow_nonneg hH.le (1 / 100 : ℝ)))
  have hjet : L * H ^ (1 / 100 : ℝ) * H ^ (-(1 / 100 : ℝ)) = L := by
    rw [mul_assoc, ← Real.rpow_add hH, add_neg_cancel, Real.rpow_zero, mul_one]
  have hnorm (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ 2 * L := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm (q y z)).trans ?_
    have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb : ‖q y z‖ ≤ L := (Matrix.norm_le_iff hL).2 fun i j ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hQ 0 (by omega) (y, z) i j
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, hsqrt] using
      mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨W, hWp, _, _⟩ := hW hH hq (hjet.symm ▸ hQ) he hnorm
  exact ⟨W, hWp⟩

/-- Ordered frozen Weyl composition for two matrix symbols with a common
compact spatial perturbation. All three operators represent the actual
narrow-window pairings at midpoint scale `2 * Real.pi * H`. -/
theorem exists_narrowWindow_matrix_weyl_product {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q f : Space → Space → Mat₂} {y₀ : Space} {H : ℝ},
      0 < H →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ f t.1 t.2 i j)) →
      (∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤
        M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) → (∀ y ∉ K, ∀ z, f y z = f y₀ z) →
      ∃ A B P : PairL² →L[ℂ] PairL²,
        (∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) ∧
        (∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v) ∧
        (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y z) u v) ∧
        ‖A.comp B - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  refine ⟨8 * narrowWindowProductConstant K * L * M,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (narrowWindowProductConstant_nonneg K)) hL) hM, ?_⟩
  intro q f y₀ H hH hq hf hQ hF hqe hfe
  have hL' := mul_nonneg hL (Real.rpow_nonneg hH.le (-(1 / 100 : ℝ)))
  have hM' := mul_nonneg hM (Real.rpow_nonneg hH.le (-(1 / 100 : ℝ)))
  obtain ⟨hpf, hpJ⟩ := matrix_product_jets hL' hM' hq hf hQ hF
  have hpe (y : Space) (hy : y ∉ K) (z : Space) :
      q y z * f y z = q y₀ z * f y₀ z := by rw [hqe y hy, hfe y hy]
  obtain ⟨A, hA⟩ := exists_narrowWindow_representative hK hH hL' hq hQ hqe
  obtain ⟨B, hB⟩ := exists_narrowWindow_representative hK hH hM' hf hF hfe
  obtain ⟨P, hP⟩ := exists_narrowWindow_representative hK hH (by positivity) hpf hpJ hpe
  refine ⟨A, B, P, hA, hB, hP, (norm_narrowWindow_matrix_product_le hK hH hL' hM' hq hf
    hQ hF hqe hfe hA hB hP).trans_eq ?_⟩
  rw [show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
    Real.rpow_add hH, Real.rpow_one, Real.rpow_add hH]
  ring

/-- The metric cutoff times the identity has a self-adjoint Weyl operator.
Its square differs from the actual Weyl operator of the squared cutoff by a
uniform operator error of order `H ^ (1 - 2 / 100)`. -/
theorem exists_narrowWindow_metric_weyl_square {K : Set Space} (hK : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {y₀ : Space}
        {H : ℝ} {F : ℝ → ℝ}, 0 < H →
      (∀ y ∉ K, b y = b y₀) →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ narrowWindowMetricScalar b H F t.1 t.2 i j)) →
      (∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n
        (fun s : Space × Space ↦ narrowWindowMetricScalar b H F s.1 s.2 i j) t‖ ≤
          L * H ^ (-(1 / 100 : ℝ))) →
      ∃ Q Q₂ : PairL² →L[ℂ] PairL²,
        (∀ u v, ⟪v, Q u⟫_ℂ = narrowWindowWeylPairing y₀ H (narrowWindowMetricScalar b H F) u v) ∧
        (∀ u v, ⟪v, Q₂ u⟫_ℂ = narrowWindowWeylPairing y₀ H
          (narrowWindowMetricScalar b H (fun k ↦ F k ^ 2)) u v) ∧
        IsSelfAdjoint Q ∧ ‖Q₂ - Q.comp Q‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := exists_narrowWindow_matrix_weyl_product hK hL hL
  refine ⟨C, hC, ?_⟩
  intro b y₀ H F hH he hq hQ
  let q := narrowWindowMetricScalar b H F
  have hqe (y : Space) (hy : y ∉ K) (z : Space) : q y z = q y₀ z := by
    simp only [q, narrowWindowMetricScalar, narrowGapFrequency, he y hy]
  obtain ⟨A, B, P, hA, hB, hP, hn⟩ := hprod hH hq hq hQ hQ hqe hqe
  have hAB : B = A := by
    ext u : 1
    exact ext_inner_left ℂ fun v ↦ (hB u v).trans (hA u v).symm
  have hSq (y z : Space) :
      q y z * q y z = narrowWindowMetricScalar b H (fun k ↦ F k ^ 2) y z := by
    simp only [q, narrowWindowMetricScalar, smul_mul_smul_comm, mul_one, pow_two, Complex.ofReal_mul]
  have hHerm (y z : Space) : (q y z).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [q, narrowWindowMetricScalar]
    · simp [q, narrowWindowMetricScalar, hij, Ne.symm hij]
  refine ⟨A, P, hA, ?_, isSelfAdjoint_narrowWindow_weyl hK hH hq hQ hqe hHerm hA, ?_⟩
  · intro u v
    rw [hP, show (fun y z ↦ q y z * q y z) = narrowWindowMetricScalar b H
      (fun k ↦ F k ^ 2) from funext fun y ↦ funext (hSq y)]
  · rwa [hAB, norm_sub_rev] at hn

end

end NLW

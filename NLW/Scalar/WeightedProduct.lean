module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.MeanWeight
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.EqualInputs
import NLW.Scalar.IteratedYoung
import Mathlib.Data.List.InsertIdx

/-! # Fixed-time spatial products with threshold weights

The product of inverse Fourier transforms has the iterated complex convolution
as its frequency profile. Its weighted norm is bounded by a sum over input
positions with one weighted norm in each term.
-/

public section

namespace NLW

open MeasureTheory FourierTransform
open scoped BigOperators ENNReal SchwartzMap

private theorem lpNorm_le_of_ae_norm_le {f : Space → ℂ} {g : Space → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume)
    (h : ∀ᵐ x : Space, ‖f x‖ ≤ g x) :
    lpNorm f 2 volume ≤ lpNorm g 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)

private theorem lpNorm_two_mul_norm_eq {v : Space → ℝ} {f : Space → ℂ}
    (hv : ∀ x, 0 ≤ v x) (hf : AEStronglyMeasurable (fun x => v x • f x) volume) :
    lpNorm (fun x => v x * ‖f x‖) 2 volume = lpNorm (fun x => v x • f x) 2 volume := by
  simpa only [norm_smul, Real.norm_of_nonneg (hv _)] using lpNorm_norm hf 2

/-- For an integrable square-integrable profile, the pointwise inverse Fourier
integral represents Mathlib's inverse Fourier transform on `L²`. -/
theorem fourierInv_toLp_ae_eq {f : Space → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    ((𝓕⁻ hf₂.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let u : Lp ℂ 2 (volume : Measure Space) := 𝓕⁻ hf₂.toLp
  have hf₁ := memLp_one_iff_integrable.mpr hf
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← Real.Lp.fourierTransformInv_toLp hf₁]
    exact (Real.Lp.fourierTransformInv hf₁.toLp).continuous
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ := Complex.ofRealCLM.contDiff.comp hg
  let φ := hg₁.toSchwartzMap hg₂
  have hswap : (∫ x : Space, 𝓕⁻ f x * φ x) = ∫ x : Space, f x * 𝓕⁻ (φ : Space → ℂ) x := by
    have hL : Continuous (fun z : Space × Space => (-innerₗ Space) z.1 z.2) :=
      continuous_inner.neg
    have hflip : (-innerₗ Space).flip = -innerₗ Space := by
      ext x y
      exact congrArg Neg.neg (real_inner_comm x y)
    simpa only [hflip, ContinuousLinearMap.mul_apply', Real.fourierInv_eq,
      VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using
      VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ν := volume) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hf φ.integrable
  have hdist := congrArg (fun T : 𝓢'(Space, ℂ) => T φ)
    (Lp.fourierInv_toTemperedDistribution_eq hf₂.toLp)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hdist
  calc
    _ = ∫ x : Space, φ x • u x := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        rfl
    _ = ∫ x : Space, (𝓕⁻ φ) x • (hf₂.toLp : Space → ℂ) x := hdist.symm
    _ = ∫ x : Space, f x * 𝓕⁻ (φ : Space → ℂ) x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm, ← SchwartzMap.fourierInv_coe]
    _ = ∫ x : Space, 𝓕⁻ f x * φ x := hswap.symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun x => mul_comm (𝓕⁻ f x) (φ x)

private theorem memLp_of_thresholdWeightPlus {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H : ℝ} {f : Space → ℂ} (hΔ : ∀ i ∈ levels, 0 ≤ Δ i)
    (hf : AEStronglyMeasurable f volume)
    (h₂ : MemLp (fun x => (thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) *
      thresholdD4 H (japaneseBracket x)) • f x) 2 volume) : MemLp f 2 volume := by
  let U := fun x : Space => thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) *
    thresholdD4 H (japaneseBracket x)
  have hU (x : Space) : Real.exp F₀ ≤ U x := by
    have hw : Real.exp F₀ ≤ thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) := by
      apply Real.exp_le_exp.mpr
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => hΔ i (mem_thresholdLevels.mp hi).1)
    have hd : 1 ≤ thresholdD4 H (japaneseBracket x) :=
      le_add_of_nonneg_right (Even.pow_nonneg (by decide : Even (4 : ℕ)) _)
    exact hw.trans (le_mul_of_one_le_right (Real.exp_pos _).le hd)
  apply (h₂.const_smul (Real.exp F₀)⁻¹).of_le hf
  refine .of_forall fun x => ?_
  change ‖f x‖ ≤ ‖(Real.exp F₀)⁻¹ • (U x • f x)‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos _).le),
    Real.norm_of_nonneg ((Real.exp_pos _).le.trans (hU x)), ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_inv_mul₀ (Real.exp_pos _)).2 (hU x))

/-- At fixed time, a nonempty list of at most `p + 1` integrable Fourier profiles
with `W_o d₄`-weighted `L²` norms has a product with `W_+ d₄`-weighted `L²`
frequency profile. The product is square integrable, its `L²` Fourier transform is
represented by the integrable complex convolution, and the inverse integral of that
convolution recovers the product pointwise. The bound has factor `(p + 1)^4 H^(-1/32)`
and one summand per input position in Mathlib's Fourier normalization. -/
theorem threshold_weighted_spatial_product
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C h δ a : ℝ} {p : ℕ}
    {f : Space → ℂ} {fs : List (Space → ℂ)}
    (hcard : fs.length + 1 ≤ p + 1) (hp : 1 ≤ p)
    (hC : 1 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ (δ / 32) * a)
    (hinput : ∀ g ∈ f :: fs, Integrable g ∧
      MemLp (fun x => meanWeight levels K Δ F₀ C (h * Real.exp (-δ * a)) 1 x • g x)
        2 volume) :
    let H := h * Real.exp (-δ * a)
    let U := fun x : Space => thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) *
      thresholdD4 H (japaneseBracket x)
    let A := ((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ)
    let F := fs.foldl complexConvolution f
    let P := fun x => 𝓕⁻ f x * (fs.map (fun g : Space → ℂ => 𝓕⁻ g x)).prod
    Integrable F ∧
      (∀ x, 𝓕⁻ F x = P x) ∧
      (∃ hP : MemLp P 2 volume,
        ((𝓕 hP.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] F) ∧
      MemLp (fun x => U x • F x) 2 volume ∧
      lpNorm (fun x => U x • F x) 2 volume ≤ A *
        ∑ i : Fin (f :: fs).length,
          lpNorm (fun x => meanWeight levels K Δ F₀ C H 1 x • (f :: fs)[i] x) 2 volume *
            (((f :: fs).eraseIdx i).map (fun g => lpNorm g 1 volume)).prod := by
  intro H U A F P
  let V := meanWeight levels K Δ F₀ C H (E := Space)
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg hH.le _)
  have hVm (j : ℕ) : Measurable (V j) := measurable_meanWeight levels K Δ F₀ C H j
  have hV (j : ℕ) (x : Space) : 0 ≤ V j x := (meanWeight_pos levels K Δ F₀ C H j x).le
  have hU (x : Space) : 0 ≤ U x := (mul_pos (Real.exp_pos _) (thresholdD4_pos H _)).le
  have hUm : Measurable U :=
    ((measurable_thresholdWeight levels K Δ F₀ C⁻¹ H).mul
      (continuous_thresholdD4 H).measurable).comp
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hf := (hinput f (List.mem_cons_self ..)).1
  have hfs (g : Space → ℂ) (hg : g ∈ fs) : Integrable g :=
    (hinput g (List.mem_cons_of_mem _ hg)).1
  have hF := integrable_foldl_complexConvolution hf hfs
  let absProfile := fun g : Space → ℂ => fun x => ‖g x‖
  let G := (fs.map absProfile).foldl realConvolution (absProfile f)
  have habs (g : Space → ℂ) (hg : g ∈ f :: fs) :
      Integrable (absProfile g) ∧ (∀ᵐ x : Space, 0 ≤ absProfile g x) ∧
        MemLp (fun x => V 1 x * absProfile g x) 2 volume := by
    obtain ⟨hg₁, hg₂⟩ := hinput g hg
    refine ⟨hg₁.norm, .of_forall (fun x => norm_nonneg (g x)), ?_⟩
    change MemLp (fun x => V 1 x • g x) 2 volume at hg₂
    simpa only [absProfile, norm_smul, fun x => Real.norm_of_nonneg (hV 1 x)] using hg₂.norm
  obtain ⟨hf₁, hf₀, hf₂⟩ := habs f (List.mem_cons_self ..)
  have htail (g : Space → ℝ) (hg : g ∈ fs.map absProfile) :
      Integrable g ∧ (∀ᵐ x : Space, 0 ≤ g x) ∧ MemLp (fun x => V 1 x * g x) 2 volume := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    exact habs k (List.mem_cons_of_mem _ hk)
  obtain ⟨_, _, _, hG₂, hGnorm⟩ := weighted_young_foldl_realConvolution
    (fun j _ => hVm j) (fun j _ => hV j)
    (fun j hj x y => meanWeight_succ_le_max hH.le (fun i hi => (hΔ i hi).1) x y hj)
    hf₁ hf₀ hf₂ htail
  have hmajor : ∀ᵐ x : Space, ‖F x‖ ≤ G x := by
    have hpairs (q : (Space → ℂ) × (Space → ℝ))
        (hq : q ∈ fs.map (fun g => (g, absProfile g))) :
        Integrable q.1 ∧ Integrable q.2 ∧ ∀ᵐ x : Space, ‖q.1 x‖ ≤ q.2 x := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      exact ⟨hfs g hg, (hfs g hg).norm, .of_forall (fun _ => le_rfl)⟩
    simpa only [List.map_map, Function.comp_def, List.map_id'] using
      norm_foldl_complexConvolution_le_foldl_realConvolution hf hf₁
        (.of_forall fun _ => le_rfl) hpairs
  have hcompare (x : Space) : U x ≤ A * V (fs.length + 1) x :=
    japaneseBracket_weighted_sum_le_of_equal_inputs x (fs.length + 1) p
      (Nat.succ_le_succ (Nat.zero_le _)) hp hcard hC hh hh₁ hδ ha hK hgap hΔ
  let B := fun x => V (fs.length + 1) x * G x
  have hB : MemLp B 2 volume := by
    simpa only [List.length_map, B, G] using hG₂
  have hdom : ∀ᵐ x : Space, ‖U x • F x‖ ≤ A * B x := by
    filter_upwards [hmajor] with x hx
    rw [norm_smul, Real.norm_of_nonneg (hU x)]
    calc
      U x * ‖F x‖ ≤ U x * G x := mul_le_mul_of_nonneg_left hx (hU x)
      _ ≤ (A * V (fs.length + 1) x) * G x :=
        mul_le_mul_of_nonneg_right (hcompare x) ((norm_nonneg _).trans hx)
      _ = A * B x := mul_assoc _ _ _
  have hm := hUm.aestronglyMeasurable.smul hF.aestronglyMeasurable
  have hweightedF := (hB.const_mul A).mono' hm hdom
  have hFourier (x : Space) : 𝓕⁻ F x = P x := fourierInv_foldl_complexConvolution hf hfs x
  refine ⟨hF, hFourier, ?_, hweightedF, ?_⟩
  · have hF₂ := memLp_of_thresholdWeightPlus (fun i hi => (hΔ i hi).1)
      hF.aestronglyMeasurable hweightedF
    let u : Lp ℂ 2 (volume : Measure Space) := 𝓕⁻ hF₂.toLp
    have hu : (u : Space → ℂ) =ᵐ[volume] P :=
      (fourierInv_toLp_ae_eq hF hF₂).trans (.of_forall hFourier)
    have hP : MemLp P 2 volume := (Lp.memLp u).ae_eq hu
    have heq : u = hP.toLp := Lp.ext (hu.trans hP.coeFn_toLp.symm)
    refine ⟨hP, ?_⟩
    rw [← heq, show 𝓕 u = hF₂.toLp from fourier_fourierInv_eq _]
    exact hF₂.coeFn_toLp
  calc
    _ ≤ lpNorm (fun x => A * B x) 2 volume :=
      lpNorm_le_of_ae_norm_le hm (hB.const_mul A) hdom
    _ = A * lpNorm B 2 volume := by
      change lpNorm (A • B) 2 volume = _
      simpa only [coe_nnNorm, Real.norm_of_nonneg hA] using
        lpNorm_const_smul A B volume (p := 2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      have hmass (g : Space → ℂ) (hg : g ∈ f :: fs) :
          lpNorm (absProfile g) 1 volume = lpNorm g 1 volume :=
        lpNorm_norm (hinput g hg).1.aestronglyMeasurable 1
      have hweighted (g : Space → ℂ) (hg : g ∈ f :: fs) :
          lpNorm (fun x => V 1 x * absProfile g x) 2 volume =
            lpNorm (fun x => V 1 x • g x) 2 volume :=
        lpNorm_two_mul_norm_eq (hV 1) (hinput g hg).2.aestronglyMeasurable
      change lpNorm B 2 volume ≤ _
      simp only [List.length_map] at hGnorm
      change lpNorm B 2 volume ≤ ∑ i : Fin ((f :: fs).map absProfile).length,
        lpNorm (fun x => V 1 x * ((f :: fs).map absProfile)[i] x) 2 volume *
          ((((f :: fs).map absProfile).eraseIdx i).map (fun g => lpNorm g 1 volume)).prod
        at hGnorm
      refine (show lpNorm B 2 volume ≤ _ from hGnorm).trans_eq ?_
      refine Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ ?_
      intro i
      have hi : i.val < (f :: fs).length := by simpa only [List.length_map] using i.isLt
      change lpNorm (fun x => V 1 x * ((f :: fs).map absProfile)[i.val] x) 2 volume *
          ((((f :: fs).map absProfile).eraseIdx i.val).map (fun g => lpNorm g 1 volume)).prod =
        lpNorm (fun x => V 1 x • (f :: fs)[i.val] x) 2 volume *
          (((f :: fs).eraseIdx i.val).map (fun g => lpNorm g 1 volume)).prod
      simp only [List.getElem_map, List.eraseIdx_map, List.map_map, Function.comp_def]
      rw [hweighted ((f :: fs)[i.val]) (List.getElem_mem hi)]
      congr 2
      exact List.map_congr_left fun g hg => hmass g (List.mem_of_mem_eraseIdx hg)

/-- The first input can be a coefficient controlled with `W_+ d₄`. Its summand
uses that stronger weighted norm, and the other summands use `W_o d₄`. -/
theorem threshold_weighted_spatial_product_with_coefficient
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C h δ a : ℝ} {p : ℕ}
    {f : Space → ℂ} {fs : List (Space → ℂ)}
    (hcard : fs.length + 1 ≤ p + 1) (hp : 1 ≤ p)
    (hC : 1 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ (δ / 32) * a)
    (hf : Integrable f)
    (hf₂ : let H := h * Real.exp (-δ * a)
      MemLp (fun x => (thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) *
        thresholdD4 H (japaneseBracket x)) • f x) 2 volume)
    (hfs : ∀ g ∈ fs, Integrable g ∧
      MemLp (fun x => meanWeight levels K Δ F₀ C (h * Real.exp (-δ * a)) 1 x • g x)
        2 volume) :
    let H := h * Real.exp (-δ * a)
    let U := fun x : Space => thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket x) *
      thresholdD4 H (japaneseBracket x)
    let A := ((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ)
    let F := fs.foldl complexConvolution f
    let P := fun x => 𝓕⁻ f x * (fs.map (fun g : Space → ℂ => 𝓕⁻ g x)).prod
    Integrable F ∧
      (∀ x, 𝓕⁻ F x = P x) ∧
      (∃ hP : MemLp P 2 volume,
        ((𝓕 hP.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] F) ∧
      MemLp (fun x => U x • F x) 2 volume ∧
      lpNorm (fun x => U x • F x) 2 volume ≤ A *
        (lpNorm (fun x => U x • f x) 2 volume *
          (fs.map (fun g => lpNorm g 1 volume)).prod +
        lpNorm f 1 volume * ∑ i : Fin fs.length,
          lpNorm (fun x => meanWeight levels K Δ F₀ C H 1 x • fs[i] x) 2 volume *
            ((fs.eraseIdx i).map (fun g => lpNorm g 1 volume)).prod) := by
  intro H U A F P
  let V := meanWeight levels K Δ F₀ C H (E := Space) 1
  have hscale : C⁻¹ ≤ 4 * C :=
    (inv_le_one_of_one_le₀ hC).trans (by linarith)
  have hle (x : Space) : V x ≤ U x := by
    rw [show V x = _ from meanWeight_one levels K Δ F₀ C H x]
    exact mul_le_mul_of_nonneg_right
      (thresholdWeight_antitone_scale hscale (fun i _ => hK i) (fun i hi => (hΔ i hi).1))
      (thresholdD4_pos H _).le
  have hdom : ∀ᵐ x : Space, ‖V x • f x‖ ≤ ‖U x • f x‖ := .of_forall fun x => by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (meanWeight_pos levels K Δ F₀ C H 1 x).le,
      Real.norm_of_nonneg ((meanWeight_pos levels K Δ F₀ C H 1 x).le.trans (hle x))]
    exact mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
  have hm := (measurable_meanWeight (E := Space) levels K Δ F₀ C H 1).aestronglyMeasurable.smul
    hf.aestronglyMeasurable
  have hfV := hf₂.of_le hm hdom
  have hnorm : lpNorm (fun x => V x • f x) 2 volume ≤ lpNorm (fun x => U x • f x) 2 volume :=
    (lpNorm_le_of_ae_norm_le hm hf₂.norm hdom).trans_eq (lpNorm_norm hf₂.aestronglyMeasurable 2)
  have hinput (g : Space → ℂ) (hg : g ∈ f :: fs) :
      Integrable g ∧ MemLp (fun x => V x • g x) 2 volume := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨hf, hfV⟩
    · exact hfs g hg
  obtain ⟨hF, hFourierInv, hFourier, hF₂, hbound⟩ :=
    threshold_weighted_spatial_product hcard hp hC hh hh₁ hδ ha hK hgap hΔ hinput
  refine ⟨hF, hFourierInv, hFourier, hF₂, hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (Fin.sum_univ_succ (fun i : Fin (fs.length + 1) =>
    lpNorm (fun x => V x • (f :: fs)[i] x) 2 volume *
      (((f :: fs).eraseIdx i).map (fun g => lpNorm g 1 volume)).prod)).le.trans ?_
  rw [Finset.mul_sum]
  simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ,
    List.map_cons, List.prod_cons]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hnorm (List.prod_nonneg (by
      intro r hr
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
      exact lpNorm_nonneg))
  · exact Finset.sum_le_sum fun i _ => (mul_left_comm _ _ _).le

end NLW

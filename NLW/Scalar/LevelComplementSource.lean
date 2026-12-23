module

public import NLW.Scalar.LevelCutoffOperatorBounds
public import NLW.Scalar.LevelPhysicalCutoff

import NLW.Scalar.WeightedProduct
import NLW.Scalar.FourierField
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Complementary source slices for the weighted midpoint cutoff -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology Convolution

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "L₂" => Lp ℂ 2 (volume : Measure Space)
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

private def shiftAction (k : Space → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  ∫ z, k x z * v (x - z)

private theorem shiftAction_bound {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    (∀ᵐ x, Integrable (fun z ↦ k x z * v (x - z))) ∧
      MemLp (shiftAction k v) 2 volume ∧ norm₂ (shiftAction k v) ≤ (∫ z, B z) * norm₂ v :=
  memLp_integral_of_norm_le_shift
    (hk.mul (hv.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    hB (.of_forall hB₀) hv₂ (.of_forall fun x ↦ .of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hdom x z) (norm_nonneg _))

private theorem shiftAction_congr (k : Space → Space → ℂ) {u v : Space → ℂ}
    (h : u =ᵐ[volume] v) : shiftAction k u = shiftAction k v := by
  funext x
  apply integral_congr_ae
  filter_upwards [((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae h]
    with z hz
  exact congrArg (k x z * ·) hz

private def shiftCLM {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z) : L₂ →L[ℂ] L₂ := by
  let bd (u : L₂) := shiftAction_bound hk hB hB₀ hdom
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  let L : L₂ →ₗ[ℂ] L₂ :=
    { toFun := fun u ↦ (bd u).2.1.toLp (shiftAction k u)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        rw [shiftAction_congr k (Lp.coeFn_add u v)]
        filter_upwards [(bd u).1, (bd v).1] with x hu hv
        simp only [shiftAction, Pi.add_apply, mul_add, integral_add hu hv]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        rw [shiftAction_congr k (Lp.coeFn_smul c u)]
        exact .of_forall fun x ↦ by
          simp only [shiftAction, Pi.smul_apply, mul_smul_comm, integral_smul] }
  exact L.mkContinuous (∫ z, B z) fun u ↦ by
    change ‖(bd u).2.1.toLp (shiftAction k u)‖ ≤ _
    rw [Lp.norm_toLp]
    have hn := Lp.norm_toLp (u : Space → ℂ) (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hn
    rw [hn, toReal_eLpNorm, toReal_eLpNorm]
    exact (bd u).2.2

private theorem shiftCLM_ae {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z) (v : L₂) :
    (shiftCLM hk hB hB₀ hdom v : Space → ℂ) =ᵐ[volume] shiftAction k v :=
  (shiftAction_bound hk hB hB₀ hdom (Lp.stronglyMeasurable v).measurable (Lp.memLp v)).2.1.coeFn_toLp

private theorem shiftCLM_norm {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z) (v : L₂) :
    ‖shiftCLM hk hB hB₀ hdom v‖ = lpNorm (shiftAction k v) 2 volume := by
  rw [Lp.norm_def, eLpNorm_congr_ae (shiftCLM_ae hk hB hB₀ hdom v), toReal_eLpNorm]

private theorem shiftCLM_toLp {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z)
    {v : Space → ℂ} (hv : MemLp v 2 volume) (hv' : MemLp (shiftAction k v) 2 volume) :
    shiftCLM hk hB hB₀ hdom (hv.toLp v) = hv'.toLp (shiftAction k v) := by
  apply Lp.ext
  have h := shiftAction_bound hk hB hB₀ hdom
    (Lp.stronglyMeasurable (hv.toLp v)).measurable (Lp.memLp (hv.toLp v))
  exact h.2.1.coeFn_toLp.trans ((show shiftAction k (hv.toLp v : L₂) =ᵐ[volume] shiftAction k v from
    .of_forall (congrFun (shiftAction_congr k hv.coeFn_toLp))).trans hv'.coeFn_toLp.symm)

private def mulCLM {f : Space → ℂ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ x, ‖f x‖ ≤ M) : L₂ →L[ℂ] L₂ := by
  let hm (v : L₂) : MemLp (fun x ↦ f x * v x) 2 volume :=
    ((Lp.memLp v).norm.const_smul M).mono'
      (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  let L : L₂ →ₗ[ℂ] L₂ :=
    { toFun := fun v ↦ (hm v).toLp _
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, mul_smul_comm] }
  exact L.mkContinuous M fun v ↦ by
    change ‖(hm v).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      _ ≤ lpNorm (M • fun x ↦ ‖v x‖) 2 volume :=
        lpNorm_mono_real ((Lp.memLp v).norm.const_smul M) fun x ↦
          by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      _ = _ := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ((norm_nonneg _).trans (hM 0)),
          lpNorm_norm (Lp.aestronglyMeasurable v)]
        have hn := Lp.norm_toLp (v : Space → ℂ) (Lp.memLp v)
        rw [Lp.toLp_coeFn, toReal_eLpNorm] at hn
        rw [hn]

private theorem mulCLM_ae {f : Space → ℂ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ x, ‖f x‖ ≤ M) (v : L₂) :
    (mulCLM hf hM v : Space → ℂ) =ᵐ[volume] fun x ↦ f x * v x :=
  by
    have hm : MemLp (fun x ↦ f x * v x) 2 volume :=
      ((Lp.memLp v).norm.const_smul M).mono'
        (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
    exact hm.coeFn_toLp

private theorem forward_ae {u : Space → ℂ} (hu : Integrable u) (hu₂ : MemLp u 2 volume) :
    (𝓕 (hu₂.toLp u) : L₂) =ᵐ[volume] 𝓕 u := by
  have hn : MeasurePreserving (fun x : Space ↦ -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  let R : L₂ →ₗᵢ[ℂ] L₂ := Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space ↦ -x)
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving (p := 2)
  have hR (v : L₂) : (R v : Space → ℂ) =ᵐ[volume] fun x ↦ v (-x) :=
    Lp.coeFn_compMeasurePreserving v hn
  have hcomm (v : L₂) : R (𝓕⁻ v) = 𝓕 v := by
    apply DenseRange.induction_on (p := fun v : L₂ ↦ R (𝓕⁻ v) = 𝓕 v)
      (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) v
    · exact isClosed_eq (R.continuous.comp (Lp.fourierTransformₗᵢ Space ℂ).symm.continuous)
        (Lp.fourierTransformₗᵢ Space ℂ).continuous
    intro f
    change R (𝓕⁻ (f.toLp 2)) = 𝓕 (f.toLp 2)
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hfi : (((𝓕⁻ f).toLp 2 : L₂) : Space → ℂ) =ᵐ[volume] ((𝓕⁻ f : 𝓢(Space, ℂ)) : Space → ℂ) :=
      (𝓕⁻ f).coeFn_toLp (by norm_num) volume
    filter_upwards [hR ((𝓕⁻ f).toLp 2), hn.quasiMeasurePreserving.ae hfi,
      (𝓕 f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with x hx hy hz
    rw [hx, hy, hz]
    simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [← hcomm]
  filter_upwards [hR (𝓕⁻ (hu₂.toLp u)),
    hn.quasiMeasurePreserving.ae
      (fourierInv_toLp_ae_eq hu hu₂)] with x hx hy
  rw [hx, hy, Real.fourierInv_eq_fourier_neg, neg_neg]


private def lowShift (χ : Space → ℝ) (p : KS → ℝ) (a : ℝ) (x z : Space) : ℂ :=
  physicalLevelWeylKernel χ p ((a, x), x - z)

private theorem lowShift_measurable {χ : Space → ℝ} {p : KS → ℝ} {a : ℝ}
    (h : Continuous (physicalLevelWeylKernel χ p)) :
    Measurable (Function.uncurry (lowShift χ p a)) :=
  Complex.continuous_ofReal.measurable.comp
    (h.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_fst.sub measurable_snd)))

private theorem lowShift_action (χ : Space → ℝ) (p : KS → ℝ) (a : ℝ)
    (u : Space → ℂ) (x : Space) :
    shiftAction (lowShift χ p a) u x =
      ∫ y, (physicalLevelWeylKernel χ p ((a, x), y) : ℂ) * u y := by
  unfold shiftAction lowShift
  exact integral_sub_left_eq_self (fun y ↦ (physicalLevelWeylKernel χ p ((a, x), y) : ℂ) * u y)
    volume x

private theorem shiftAction_sub_kernel {k l : Space → Space → ℂ} {u : Space → ℂ}
    (hk : ∀ᵐ x, Integrable (fun z ↦ k x z * u (x - z)))
    (hl : ∀ᵐ x, Integrable (fun z ↦ l x z * u (x - z))) :
    shiftAction (fun x z ↦ k x z - l x z) u =ᵐ[volume]
      shiftAction k u - shiftAction l u := by
  filter_upwards [hk, hl] with x hx hy
  simp only [shiftAction, Pi.sub_apply, sub_mul, integral_sub hx hy]

private theorem bound_shift_L1 {k : Space → Space → ℂ} {B : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hB : Integrable B)
    (hB₀ : ∀ z, 0 ≤ B z) (hdom : ∀ x z, ‖k x z‖ ≤ B z)
    {v : Space → ℂ} (hv : Measurable v) (hv₁ : Integrable v) :
    Integrable (shiftAction k v) := by
  have hm : Measurable (fun p : Space × Space ↦ k p.1 p.2 * v (p.1 - p.2)) :=
    hk.mul (hv.comp (measurable_fst.sub measurable_snd))
  have hi : Integrable (fun p : Space × Space ↦ k p.1 p.2 * v (p.1 - p.2))
      ((volume : Measure Space).prod volume) := by
    apply Integrable.mono ((hB.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      hv₁.norm)) hm.aestronglyMeasurable
    exact .of_forall fun ⟨x, z⟩ ↦ by
      change ‖k x z * v (x - z)‖ ≤ ‖B z * ‖v (x - z)‖‖
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hB₀ z) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hdom x z) (norm_nonneg _)
  exact hi.integral_prod_left

private theorem free_slice_schwartz {p : KS → ℝ} {a : ℝ} {ext : Space → ℂ}
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hData : LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ))
    {B₀ : Space → ℝ} (hB₀ : Integrable B₀) (hBpos : ∀ z, 0 ≤ B₀ z)
    (hFree : ∀ x z, ‖lowShift (fun _ ↦ 1) p a x z‖ ≤ B₀ z)
    (f : 𝓢(Space, ℂ)) :
    let l := lowShift (fun _ ↦ 1) p a
    let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
    ∀ ξ : Space, 𝓕 (shiftAction l f) ξ =
      ext ξ * 𝓕 (f : Space → ℂ) ξ +
        weylFourierOp volume (windowSpatialFourier b) (𝓕 (f : Space → ℂ)) ξ := by
  intro l b
  have hl : Measurable (Function.uncurry l) := lowShift_measurable
    (contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hp hs).continuous
  have hff₁ : Integrable (𝓕 (f : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hpI := integrable_physicalLevelWeyl_slice hp.continuous hs
  have hslice (x : Space) :
      Integrable (fun y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * f y) := by
    have hfB : ∀ y : Space, ‖f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
      intro y
      exact f.norm_le_seminorm ℝ y
    have hExtF : Integrable (𝓕⁻ ext) := by
      simp only [show 𝓕⁻ ext = (𝓕 ext) ∘ Neg.neg from
        funext (Real.fourierInv_eq_fourier_neg ext)]
      exact (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving.integrable_comp_of_integrable
        hData.exterior_fourier_integrable
    have hExtC : Continuous (𝓕⁻ ext) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (-(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)).continuous₂ hData.exterior_integrable
    have hlx : Integrable (fun y ↦ l x (x - y) * f y) := by
      apply Integrable.mono' ((((volume : Measure Space).measurePreserving_sub_left x).integrable_comp_of_integrable
        hB₀).const_mul (SchwartzMap.seminorm ℝ 0 0 f))
        ((hl.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
          f.continuous.measurable).aestronglyMeasurable
      exact .of_forall fun y ↦ by
        change ‖l x (x - y) * f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f * B₀ (x - y)
        rw [norm_mul, mul_comm (SchwartzMap.seminorm ℝ 0 0 f)]
        exact mul_le_mul (hFree x _) (hfB y) (norm_nonneg _) (hBpos _)
    have hfx : Integrable (fun y ↦ 𝓕⁻ ext (x - y) * f y) := by
      refine (((volume : Measure Space).measurePreserving_sub_left x).integrable_comp_of_integrable
        hExtF.norm).const_mul (SchwartzMap.seminorm ℝ 0 0 f) |>.mono'
        ((hExtC.comp (continuous_const.sub continuous_id)).mul f.continuous).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfB _) (norm_nonneg _)
    refine (hlx.sub hfx).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, lowShift, l, sub_sub_cancel]
    rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hpI _) hEven,
      Complex.ofReal_one, one_mul, ← sub_mul]
    congr 1
    simp only [Real.fourierInv_eq_fourier_neg, b, Real.fourier_eq, smul_sub]
    exact (integral_sub ((Real.fourierIntegral_convergent_iff _).2 (hpI _))
      ((Real.fourierIntegral_convergent_iff _).2 hData.exterior_integrable)).symm
  intro ξ
  have hfB (y : Space) : ‖f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f :=
    f.norm_le_seminorm ℝ y
  rw [show shiftAction l f = (fun x ↦ _) from funext (lowShift_action _ _ _ _)]
  exact (fourier_physicalLevel_untruncated_low hpI hEven hData.exterior_continuous
    hData.exterior_integrable hData.exterior_fourier_integrable f.continuous f.integrable
    hff₁ hfB ξ hData.frequency_continuous hData.frequency_fourier_integrable
    hData.inverse_kernel_measurable hData.inverse_kernel_integrable hslice).2

private theorem shiftCLM_fourier_split {k l w : Space → Space → ℂ} {B₀ W : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hl : Measurable (Function.uncurry l))
    (hw : Measurable (Function.uncurry w))
    (hB₀ : Integrable B₀) (hBpos : ∀ z, 0 ≤ B₀ z)
    (hW : Integrable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hProper : ∀ x z, ‖k x z‖ ≤ B₀ z) (hFree : ∀ x z, ‖l x z‖ ≤ B₀ z)
    (hwB : ∀ x z, ‖w x z‖ ≤ W z)
    {ext : Space → ℂ} {M : ℝ} (hExtm : Measurable ext) (hExt : ∀ ξ, ‖ext ξ‖ ≤ M)
    (hfree : ∀ (f : 𝓢(Space, ℂ)) ξ, 𝓕 (shiftAction l f) ξ =
      ext ξ * 𝓕 (f : Space → ℂ) ξ + shiftAction w (𝓕 (f : Space → ℂ)) ξ)
    (v : L₂) :
    let e := fun x z ↦ k x z - l x z
    let he : Measurable (Function.uncurry e) := hk.sub hl
    let heB : ∀ x z, ‖e x z‖ ≤ B₀ z + B₀ z := fun x z ↦
      (norm_sub_le _ _).trans (add_le_add (hProper x z) (hFree x z))
    let Q := shiftCLM hk hB₀ hBpos hProper
    let T := shiftCLM he (hB₀.add hB₀) (fun z ↦ add_nonneg (hBpos z) (hBpos z)) heB
    let Z := shiftCLM hw hW hW₀ hwB
    let Mul := mulCLM hExtm hExt
    𝓕 (Q v) = (Mul (𝓕 v) + Z (𝓕 v)) + 𝓕 (T v) := by
  intro e he heB Q T Z Mul
  apply DenseRange.induction_on
    (p := fun v : L₂ ↦ 𝓕 (Q v) = (Mul (𝓕 v) + Z (𝓕 v)) + 𝓕 (T v))
    (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) v
  · have hF := (Lp.fourierTransformₗᵢ Space ℂ).continuous
    exact isClosed_eq (hF.comp Q.continuous)
      (((Mul.continuous.comp hF).add (Z.continuous.comp hF)).add (hF.comp T.continuous))
  intro f
  change 𝓕 (Q (f.toLp 2)) = (Mul (𝓕 (f.toLp 2)) + Z (𝓕 (f.toLp 2))) + 𝓕 (T (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq]
  have hff : MemLp (𝓕 (f : Space → ℂ)) 2 volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).memLp 2 (by norm_num) volume
  have hf₂ := f.memLp 2 (by norm_num) volume
  obtain ⟨hki, hk₂, _⟩ := shiftAction_bound hk hB₀ hBpos hProper f.continuous.measurable hf₂
  obtain ⟨hli, _, _⟩ := shiftAction_bound hl hB₀ hBpos hFree f.continuous.measurable hf₂
  obtain ⟨_, he₂, _⟩ := shiftAction_bound he (hB₀.add hB₀)
    (fun z ↦ add_nonneg (hBpos z) (hBpos z)) heB f.continuous.measurable hf₂
  obtain ⟨_, hw₂, _⟩ := shiftAction_bound hw hW hW₀ hwB
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous.measurable) hff
  have hk₁ := bound_shift_L1 hk hB₀ hBpos hProper f.continuous.measurable f.integrable
  have hl₁ := bound_shift_L1 hl hB₀ hBpos hFree f.continuous.measurable f.integrable
  have he₁ := bound_shift_L1 he (hB₀.add hB₀) (fun z ↦ add_nonneg (hBpos z) (hBpos z))
    heB f.continuous.measurable f.integrable
  have hLp (f : 𝓢(Space, ℂ)) : f.toLp 2 = (f.memLp 2 (by norm_num) volume).toLp f :=
    f.toLp_of_ne_zero (by norm_num)
  have hqEq : Q (f.toLp 2) = hk₂.toLp _ := by
    rw [hLp]
    exact shiftCLM_toLp hk hB₀ hBpos hProper hf₂ hk₂
  have heEq : T (f.toLp 2) = he₂.toLp _ := by
    rw [hLp]
    exact shiftCLM_toLp he (hB₀.add hB₀)
      (fun z ↦ add_nonneg (hBpos z) (hBpos z)) heB hf₂ he₂
  have hfFE : (𝓕 f).toLp 2 = hff.toLp (𝓕 (f : Space → ℂ)) := by
    apply Lp.ext
    filter_upwards [(𝓕 f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
      hff.coeFn_toLp] with ξ h₁ h₂
    rw [h₁, h₂, SchwartzMap.fourier_coe]
  have hwEq : Z ((𝓕 f).toLp 2) = hw₂.toLp _ := by
    rw [hfFE]
    exact shiftCLM_toLp hw hW hW₀ hwB hff hw₂
  have hsum : shiftAction k f =ᵐ[volume] shiftAction l f + shiftAction e f := by
    filter_upwards [shiftAction_sub_kernel hki hli] with x hx
    dsimp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
    rw [hx]
    ring
  have hsumF (ξ : Space) :
      𝓕 (shiftAction k f) ξ = 𝓕 (shiftAction l f) ξ + 𝓕 (shiftAction e f) ξ := by
    simp only [Real.fourier_eq]
    calc
      _ = ∫ x, Real.fourierChar (-inner ℝ x ξ) •
          (shiftAction l f x + shiftAction e f x) := by
        apply integral_congr_ae
        filter_upwards [hsum] with x hx
        exact congrArg (Real.fourierChar (-inner ℝ x ξ) • ·) hx
      _ = _ := by
        simp only [smul_add]
        exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hl₁)
          ((Real.fourierIntegral_convergent_iff ξ).2 he₁)
  have hloF := hfree f
  rw [hqEq, heEq, hwEq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Mul ((𝓕 f).toLp 2) + hw₂.toLp _) (𝓕 (he₂.toLp _)),
    Lp.coeFn_add (Mul ((𝓕 f).toLp 2)) (hw₂.toLp _),
    mulCLM_ae hExtm hExt ((𝓕 f).toLp 2),
    (𝓕 f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0), hw₂.coeFn_toLp,
    forward_ae hk₁ hk₂, forward_ae he₁ he₂] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₆, h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, h₅, h₇, hsumF, hloF]
  rw [SchwartzMap.fourier_coe]

private def sourceWeylConstant {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) {m d : ℕ} (hd : m + 5 ≤ d) : ℝ :=
  (memLp_high_input_level_weyl hS hK hC hd).choose

private theorem truncation_shift_bound {Sf : Set Space} (hSf : IsCompact Sf)
    {m d : ℕ} (hd : m + 8 ≤ 2 * d)
    {H r a E : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hE : 0 ≤ E)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hFreq : LevelScaledFrequencyBounds Sf H E a d p)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let e := fun x z ↦ lowShift (levelMidpointDiagonal r) p a x z -
      lowShift (fun _ ↦ 1) p a x z
    lpNorm (shiftAction e u) 2 volume ≤
      (compactFourierDecayConstant d Sf * E * (min (r / 2) 1)⁻¹ ^ (m + 3) *
        weylMomentConstant) * H ^ m * lpNorm u 2 volume := by
  intro e
  have hχ := (contDiff_levelMidpointDiagonal r).continuous.measurable
  obtain ⟨_, hErrN⟩ := physical_level_kernel_truncation_memLp hSf hH hH₁ (half_pos hr) hE
    hχ (fun x ↦ ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩) (fun _ hz ↦ levelMidpointDiagonal_eq_one hr hz.le)
    (integrable_physicalLevelWeyl_slice hp.continuous hs) hEven hd a
    hp.continuous.measurable hu hu₂
    (fun z ↦ (Complex.ofRealCLM.contDiff.comp
      (hp.comp (contDiff_const.prodMk (contDiff_id.const_smul H⁻¹)))).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤)))
    hFreq.support hFreq.jet
  have heAct : shiftAction e u = physicalLevelTruncationError r p a u := by
    funext x
    exact integral_sub_left_eq_self (fun y ↦
      ((physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) -
        (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ)) * u y) volume x
  rw [heAct]
  exact hErrN

private theorem norm_invFourier_indicator {U : Space → ℂ} (hU₂ : MemLp U 2 volume)
    {P : Set Space} {V : L₂} (hV : (V : Space → ℂ) =ᵐ[volume] P.indicator U) :
    lpNorm (𝓕⁻ V : L₂) 2 volume ≤ lpNorm U 2 volume := by
  let u := (𝓕⁻ V : L₂)
  have hu₂ := Lp.memLp u
  change lpNorm u 2 volume ≤ lpNorm U 2 volume
  have huEq : lpNorm u 2 volume = ‖u‖ := by
    rw [← toReal_eLpNorm, ← Lp.norm_toLp _ hu₂, Lp.toLp_coeFn]
  rw [huEq]
  change ‖(Lp.fourierTransformₗᵢ Space ℂ).symm V‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map, Lp.norm_def, eLpNorm_congr_ae hV, toReal_eLpNorm]
  refine (lpNorm_mono_real hU₂.norm fun ξ ↦ ?_).trans_eq (lpNorm_norm hU₂.aestronglyMeasurable 2)
  by_cases hξ : ξ ∈ P
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _

private theorem measurable_weyl_shift {b : Space → Space → ℂ}
    (hb : Measurable (Function.uncurry b)) :
    Measurable (fun q : Space × Space ↦ windowSpatialFourier b q.2 (q.1 - (1 / 2 : ℝ) • q.2)) := by
  let coords : Space × Space → Space × Space := fun p ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)
  have hsm : Continuous (fun z : Space ↦ (1 / 2 : ℝ) • z) := continuous_const_smul _
  have hz : Measurable (fun p : Space × Space ↦ (1 / 2 : ℝ) • p.2) :=
    hsm.measurable.comp measurable_snd
  have hx : Measurable (fun p : Space × Space ↦ p.1 - (1 / 2 : ℝ) • p.2) :=
    measurable_fst.sub hz
  have hc : Measurable coords := measurable_snd.prodMk hx
  change Measurable (Function.uncurry (windowSpatialFourier b) ∘ coords)
  exact (measurable_window_spatial_fourier hb).comp hc

private theorem weyl_shift_majorant {S : Set Space} (hS : IsCompact S)
    {d : ℕ} (hd : 4 ≤ 2 * d) {L : ℝ} (hL : 0 ≤ L) {b : Space → Space → ℂ}
    (hsmooth : ∀ ξ, ContDiff ℝ (2 * d : ℕ) (fun x ↦ b x ξ))
    (hs : ∀ ξ, tsupport (fun x ↦ b x ξ) ⊆ S)
    (hjets : ∀ j ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ j (fun y ↦ b y ξ) x‖ ≤ L) :
    ∃ W : Space → ℝ, Integrable W ∧ (∀ z, 0 ≤ W z) ∧
      ∀ x z, ‖windowSpatialFourier b z (x - (1 / 2 : ℝ) • z)‖ ≤ W z := by
  let J := compactFourierDecayConstant 2 S * L
  let W := fun z : Space ↦ J * japaneseBracket z ^ (-4 : ℤ)
  have hJ : 0 ≤ J := by unfold J compactFourierDecayConstant; positivity
  refine ⟨W, integrable_japaneseBracket_neg_four.const_mul J,
    fun z ↦ mul_nonneg hJ (zpow_nonneg (japaneseBracket_pos z).le _), ?_⟩
  intro x z
  let ξ := x - (1 / 2 : ℝ) • z
  have hc : ContDiff ℝ (2 * 2 : ℕ) (fun x ↦ b x ξ) :=
    (hsmooth ξ).of_le (by exact_mod_cast hd)
  have h (j : ℕ) (hj : j ≤ 2 * 2) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ b y ξ) x‖ ≤ L := hjets j (hj.trans hd) x ξ
  change ‖𝓕 (fun x ↦ b x ξ) z‖ ≤ _
  simpa only [W, J, Nat.reduceMul, Nat.cast_ofNat] using
    norm_fourier_le_compact_derivative_bound (n := 2) hS hc (hs ξ) h z

private theorem norm_lowShift_separated {S Sf : Set Space} (hS : IsCompact S)
    (hSf : IsCompact Sf) {m d : ℕ} (hd : m + 5 ≤ d)
    {H r a K C B E : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r)
    (hK : 0 < K) (hC : 1 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {ext : Space → ℂ} {M : ℝ} (hExt : ∀ ξ, ‖ext ξ‖ ≤ M)
    (hData : LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ))
    (hSpace : LevelWeylSymbolBounds S H K (2 * C) B d
      (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ))
    (hFreq : LevelScaledFrequencyBounds Sf H E a d p)
    {B₀ : Space → ℝ} (hB₀ : Integrable B₀) (hBpos : ∀ z, 0 ≤ B₀ z)
    (hProper : ∀ x z, ‖lowShift (levelMidpointDiagonal r) p a x z‖ ≤ B₀ z)
    (hFree : ∀ x z, ‖lowShift (fun _ ↦ 1) p a x z‖ ≤ B₀ z)
    {P : Set Space} (hP : MeasurableSet P)
    (hsep : ∀ ξ ∈ P, 2 * C * K < H * japaneseBracket ξ)
    (hExtP : ∀ ξ ∈ P, ext ξ = 0)
    {U : Space → ℂ} (hU : Measurable U) (hU₂ : MemLp U 2 volume)
    {V : L₂} (hV : (V : Space → ℂ) =ᵐ[volume] P.indicator U) :
    let u := (𝓕⁻ V : L₂)
    let q := shiftAction (lowShift (levelMidpointDiagonal r) p a) u
    ∃ hq : MemLp q 2 volume, ‖hq.toLp q‖ ≤
      (sourceWeylConstant hS hK hC hd * B + compactFourierDecayConstant d Sf * E *
        (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) * H ^ m * norm₂ U := by
  intro u q
  let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
  let k := lowShift (levelMidpointDiagonal r) p a
  let l := lowShift (fun _ ↦ 1) p a
  let e := fun x z ↦ k x z - l x z
  let w := fun x z ↦ windowSpatialFourier b z (x - (1 / 2 : ℝ) • z)
  have hk : Measurable (Function.uncurry k) := lowShift_measurable (a := a)
    (contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hs).continuous
  have hl : Measurable (Function.uncurry l) := lowShift_measurable (a := a)
    (contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hp hs).continuous
  have he : Measurable (Function.uncurry e) := hk.sub hl
  have heB (x z : Space) : ‖e x z‖ ≤ B₀ z + B₀ z :=
    (norm_sub_le _ _).trans (add_le_add (hProper x z) (hFree x z))
  have hw : Measurable (Function.uncurry w) := measurable_weyl_shift (b := b) hSpace.measurable
  obtain ⟨W, hW, hW₀, hwB⟩ := weyl_shift_majorant hS
    (show 4 ≤ 2 * d by omega) (mul_nonneg hB (zpow_nonneg hH.le _))
    (b := b) hSpace.smooth hSpace.spatial_support hSpace.derivative_bound
  let Q := shiftCLM hk hB₀ hBpos hProper
  let T := shiftCLM he (hB₀.add hB₀) (fun z ↦ add_nonneg (hBpos z) (hBpos z)) heB
  let Z := shiftCLM hw hW hW₀ hwB
  let Mul := mulCLM hData.exterior_continuous.measurable hExt
  have hf (v : L₂) : 𝓕 (Q v) = (Mul (𝓕 v) + Z (𝓕 v)) + 𝓕 (T v) :=
    shiftCLM_fourier_split hk hl hw hB₀ hBpos hW hW₀ hProper hFree hwB
      hData.exterior_continuous.measurable hExt
      (fun f ↦ free_slice_schwartz hp hs hEven hData hB₀ hBpos hFree f) v
  have hu := (Lp.stronglyMeasurable u).measurable
  have hu₂ := Lp.memLp u
  obtain ⟨_, hq, _⟩ := shiftAction_bound hk hB₀ hBpos hProper hu hu₂
  refine ⟨hq, ?_⟩
  have hqEq : Q u = hq.toLp q := Lp.ext
    ((shiftCLM_ae hk hB₀ hBpos hProper u).trans hq.coeFn_toLp.symm)
  have hfV : 𝓕 u = V := (Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply V
  have hmul : Mul V = 0 := by
    apply Lp.ext
    filter_upwards [mulCLM_ae hData.exterior_continuous.measurable hExt V, hV, Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, Pi.zero_apply]
    by_cases hx : ξ ∈ P
    · rw [hExtP ξ hx, zero_mul]
    · rw [indicator_of_notMem hx, mul_zero]
  have hAnn : ∀ x z, z ∉ annularBand H K C → b x z = 0 := by
    simpa only [show 2 * C / 2 = C by ring] using hSpace.frequency_support
  obtain ⟨_, htail⟩ := (memLp_high_input_level_weyl hS hK hC hd).choose_spec
  obtain ⟨hwV, hnW⟩ := htail hH hB hP hsep (b := b) hSpace.measurable hSpace.smooth
    hSpace.spatial_support hAnn hSpace.derivative_bound hU hU₂
  have hZE : Z V = hwV.toLp _ := by
    apply Lp.ext
    have hz : shiftAction w V =ᵐ[volume] weylFourierOp volume (windowSpatialFourier b) (P.indicator U) :=
      .of_forall (congrFun (shiftAction_congr w hV))
    exact (shiftCLM_ae hw hW hW₀ hwB V).trans (hz.trans hwV.coeFn_toLp.symm)
  have hTN : ‖T u‖ ≤ (compactFourierDecayConstant d Sf * E *
      (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) * H ^ m * norm₂ u := by
    change ‖shiftCLM he (hB₀.add hB₀)
      (fun z ↦ add_nonneg (hBpos z) (hBpos z)) heB u‖ ≤ _
    rw [shiftCLM_norm]
    exact truncation_shift_bound hSf (show m + 8 ≤ 2 * d by omega) hH hH₁ hr hE hp hs hEven hFreq hu hu₂
  have huN := norm_invFourier_indicator hU₂ hV
  have hEq := hf u
  rw [hqEq, hfV, hmul, zero_add, hZE] at hEq
  rw [← Lp.norm_fourier_eq (hq.toLp q), hEq]
  have hcoef : 0 ≤ compactFourierDecayConstant d Sf * E *
      (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant := by
    have hw := weylMomentConstant_nonneg
    unfold compactFourierDecayConstant
    positivity
  refine (norm_add_le _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_fourier_eq, toReal_eLpNorm]
  have hWnorm : lpNorm (weylFourierOp volume (windowSpatialFourier b) (P.indicator U))
      2 volume ≤ sourceWeylConstant hS hK hC hd * B * H ^ m * lpNorm U 2 volume := hnW
  exact (add_le_add hWnorm
    (hTN.trans (mul_le_mul_of_nonneg_left huN (mul_nonneg hcoef (pow_nonneg hH.le _))))).trans_eq
    (by ring)


/-- A properly supported low midpoint slice on a separated high input gains
any fixed order `m`. The coefficient of each symbol seminorm is chosen
before the scale, slice time, and activation times. -/
theorem exists_levelMidpoint_low_high_input_bound
    {S Sf : Set Space} (hS : IsCompact S) (hSf : IsCompact Sf)
    {r lo hi c D K C : ℝ} (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hc : 0 < c) (hD : 0 ≤ D) (hK : 0 < K) (hC : 1 ≤ C)
    {m d : ℕ} (hd : m + 5 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {h δ : ℝ} (_hh : 0 < h) (_hδ : |δ| ≤ D)
        (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (_hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
        (a : ℝ) (_hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
        (_hg₁ : ∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D),
      let H := sourceScheduleScale h δ
      let p := physicalLevelMetricComplement H g lo hi
      H a ≤ 1 →
      ∀ {B E : ℝ}, 0 ≤ B → 0 ≤ E →
      ∀ {ext : Space → ℂ} {M : ℝ}, (∀ ξ, ‖ext ξ‖ ≤ M) →
      LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) →
      LevelWeylSymbolBounds S (H a) K (2 * C) B d
        (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) →
      LevelScaledFrequencyBounds Sf (H a) E a d p →
      ∀ {P : Set Space}, MeasurableSet P →
        (∀ ξ ∈ P, 2 * C * K < H a * japaneseBracket ξ) →
        (∀ ξ ∈ P, ext ξ = 0) →
      ∀ {U : Space → ℂ}, Measurable U → MemLp U 2 volume →
      ∀ {V : L₂}, (V : Space → ℂ) =ᵐ[volume] P.indicator U →
      let u := (𝓕⁻ V : L₂)
      let q := fun x ↦ ∫ y, (levelMidpointLowKernel r H g lo hi ((a, x), y) : ℂ) * u y
      ∃ hq : MemLp q 2 volume, ‖hq.toLp q‖ ≤
        (C₁ * B + C₂ * E) * H a ^ m * norm₂ U := by
  let C₁ := sourceWeylConstant hS hK hC hd
  let C₂ := compactFourierDecayConstant d Sf * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant
  have hC₁ : 0 ≤ C₁ := (memLp_high_input_level_weyl hS hK hC hd).choose_spec.1
  have hC₂ : 0 ≤ C₂ := by
    have hw := weylMomentConstant_nonneg
    unfold C₂ compactFourierDecayConstant
    positivity
  obtain ⟨D₀, hD₀, hdecay⟩ := exists_levelMidpoint_kernel_decay hlo hhi hc hD
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro h δ hh hδ g hg hell a hg₀ hg₁ H p hH₁ B E hB hE ext M hExt hData hSpace hFreq
    P hP hsep hExtP U hU hU₂ V hV u q
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (b : ℝ) : 0 < H b := mul_pos hh (Real.exp_pos _)
  have hlog : |deriv H a / H a| ≤ D := by
    have hdH := (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h).deriv
    change |deriv (fun t ↦ h * Real.exp (-δ * t)) a / (h * Real.exp (-δ * a))| ≤ D
    simp only [id_eq, mul_one] at hdH
    rw [hdH, show h * (Real.exp (-δ * a) * -δ) / (h * Real.exp (-δ * a)) = -δ by
      field_simp [hh.ne', (Real.exp_pos (-δ * a)).ne'], abs_neg]
    exact hδ
  have hp := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi
  let B₀ := fun z : Space ↦ D₀ * (H a ^ 3)⁻¹ *
    japaneseBracket ((H a)⁻¹ • z) ^ (-4 : ℤ)
  have hB₀ : Integrable B₀ :=
    (integrable_japaneseBracket_neg_four.comp_smul (inv_ne_zero (hHp a).ne')).const_mul _
  have hBpos (z : Space) : 0 ≤ B₀ z :=
    mul_nonneg (mul_nonneg hD₀ (inv_nonneg.mpr (pow_nonneg (hHp a).le _)))
      (zpow_nonneg (japaneseBracket_pos _).le _)
  have hProper (x z : Space) : ‖lowShift (levelMidpointDiagonal r) p a x z‖ ≤ B₀ z := by
    simpa only [lowShift, p, levelMidpointLowKernel, Complex.norm_real, sub_sub_cancel, B₀]
      using (hdecay r H g hH hHp hg hell a hlog hg₀ hg₁ x (x - z)).1
  have hFree (x z : Space) : ‖lowShift (fun _ ↦ 1) p a x z‖ ≤ B₀ z := by
    let R := 2 * (‖z‖ + 1)
    have hR : 0 < R := by dsimp [R]; positivity
    have hz : ‖z‖ ≤ R / 2 := by dsimp [R]; linarith
    have hEq : lowShift (fun _ ↦ 1) p a x z =
        (levelMidpointLowKernel R H g lo hi ((a, x), x - z) : ℂ) := by
      simp only [lowShift, levelMidpointLowKernel, physicalLevelWeylKernel, physicalLevelMidpointKernel, p, sub_sub_cancel,
        levelMidpointDiagonal_eq_one hR hz]
    rw [hEq, Complex.norm_real]
    simpa only [sub_sub_cancel, B₀] using (hdecay R H g hH hHp hg hell a hlog hg₀ hg₁ x (x - z)).1
  have hEven (z : ST) : Function.Even (fun ξ ↦ p (z, ξ)) :=
    physicalLevelMetricComplement_even H g lo hi z
  have hq : q = shiftAction (lowShift (levelMidpointDiagonal r) p a) u :=
    (funext (lowShift_action _ _ _ _)).symm
  rw [hq]
  obtain ⟨hq₂, hqN⟩ := norm_lowShift_separated hS hSf hd (hHp a) hH₁ hr hK hC hB hE hp hs
    hEven hExt hData hSpace hFreq hB₀ hBpos hProper hFree hP hsep hExtP hU hU₂ hV
  refine ⟨hq₂, hqN.trans_eq ?_⟩
  dsimp only [C₁, C₂]
  ring


/-- The part of a source above the current level exponent in Fourier space. -/
@[expose] def levelComplementSourceSlice (W : Space → ℝ) (F : ℝ)
    (U : Space → ℂ) : Space → ℂ :=
  {ξ | F < Real.log (W ξ)}.indicator U

private theorem norm₂_ae {f g : Space → ℂ} (h : f =ᵐ[volume] g) :
    lpNorm f 2 volume = lpNorm g 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

/-- On the complementary input, both activated high profiles have the same
identity part. The actual proper midpoint difference has a weighted `H^3 Yₐ`
bound at stage (n), including the difference with the level-zero identity.
The compact supports and finite symbol seminorm bounds are the spatial and
scaled-frequency data of the neighboring low symbols. -/
theorem exists_weightedLevel_complement_source_slice_bound
    {n : ℕ} {S Sf : Set Space} (hS : IsCompact S) (hSf : IsCompact Sf)
    {lo hi K : ℕ → ℝ} {r c D C Cb : ℝ}
    (hr : 0 < r) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i)
    (hc : 0 < c) (hD : 0 ≤ D) (hK : ∀ i, 0 < K i) (hKm : Monotone K)
    (hC : 1 ≤ C) (hCb : 2 * C < Cb) :
    ∃ C₁ C₂ : ℕ → ℝ, (∀ j, 0 ≤ C₁ j) ∧ (∀ j, 0 ≤ C₂ j) ∧
      ∀ {A t : ℕ → ℝ} (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (_hA : Monotone A) (_hAp : ∀ i, 0 < A i) (_ht : ∀ i, 0 < t i)
        {h δ : ℝ} (_hh : 0 < h) (_hδ : 0 ≤ δ) (_hδD : |δ| ≤ D)
        (γ : ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
        (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (_hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
        (a : ℝ) (_hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
        (_hg₁ : ∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D),
      let H := sourceScheduleScale h δ
      let J := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart a
      let Δ := fun i ↦ smoothStageIncrement A t δ i a
      H a ≤ Real.exp (-1) → J.card = n →
      (∀ i ∈ J, Δ i ≤ Real.log (H a)⁻¹ / 32) →
      ∀ (j : ℕ) {B E : ℝ}, 0 ≤ B → 0 ≤ E →
      ∀ (ext : ℕ → Space → ℂ) (M : ℕ → ℝ),
      (∀ i ∈ ({j - 1, j} : Finset ℕ), ∀ ξ, ‖ext i ξ‖ ≤ M i) →
      (∀ i ∈ ({j - 1, j} : Finset ℕ), ∀ ξ, Cb * K i ≤ H a * japaneseBracket ξ → ext i ξ = 0) →
      (∀ i ∈ ({j - 1, j} : Finset ℕ),
        let p := physicalLevelMetricComplement H g (lo i) (hi i)
        let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext i ξ
        LevelMidpointFourierData (ext i) b ∧
        LevelWeylSymbolBounds S (H a) (K i) (2 * C) B (n + 11)
          (fun ξ ↦ 1 - ext i ξ) b ∧ LevelScaledFrequencyBounds Sf (H a) E a (n + 11) p) →
      ∀ {U : Space → ℂ}, Measurable U →
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelComplementSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : L₂)
        let Q := levelMidpointActivatedSlice r H g A lo hi a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤
            (C₁ j * B + C₂ j * E) * H a ^ 3 * norm₂ Y := by
  choose B₁ B₂ hB₁ hB₂ hbound using fun i ↦
    exists_levelMidpoint_low_high_input_bound hS hSf hr (hlo i) (hhi i) hc hD (hK i) hC
      (m := n + 5) (d := n + 11) (by omega)
  let C₁ := fun j ↦ 2 * (B₁ (j - 1) + B₁ j)
  let C₂ := fun j ↦ 2 * (B₂ (j - 1) + B₂ j)
  refine ⟨C₁, C₂, fun j ↦ mul_nonneg (by norm_num) (add_nonneg (hB₁ _) (hB₁ _)),
    fun j ↦ mul_nonneg (by norm_num) (add_nonneg (hB₂ _) (hB₂ _)), ?_⟩
  intro A t hstart hA hAp ht h δ hh hδ hδD γ g hg hell a hg₀ hg₁ H J Δ hsmall hn hcap
    j B E hB hE ext M hExt hExtP hData U hU W F Y hY V
  let P : Set Space := {ξ | F < Real.log (W ξ)}
  have hW : Measurable W :=
    (measurable_weightedLevelFrequencyWeight ht hstart K γ h δ Cb).comp
      (measurable_const.prodMk measurable_id)
  have hP : MeasurableSet P := measurableSet_lt measurable_const (Real.measurable_log.comp hW)
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbase : γ * a ≤ F := by
    unfold F smoothLevel
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ levelActivation_nonneg (ht i) _))
  have hz₁ : MemLp (fun ξ : Space ↦ annularTailPlus J K Δ (γ * a) Cb (H a) ξ •
      (japaneseBracket ξ • (0 : ℂ))) 2 volume := by simp
  have hz₂ : MemLp (fun ξ : Space ↦ annularTailVelocity J K Δ (γ * a) Cb (H a) ξ •
      (0 : ℂ)) 2 volume := by simp
  have hy : MemLp (fun ξ ↦ annularTailMinus J K Δ (γ * a) Cb (H a) ξ • U ξ) 2 volume := hY
  obtain ⟨_, _, hU₂, hN⟩ := annular_tail_reweight 3 hHp hsmall hbase hcap hz₁ hz₂ hy
  have hweight : Real.exp (-F) * H a ^ (n + 5) * norm₂ U ≤
      2 * H a ^ 3 * norm₂ Y := by
    have hYn : annularTailY J K Δ (γ * a) Cb (H a) U = lpNorm Y 2 volume := rfl
    rw [hn, show n + 2 + 3 = n + 5 by omega, hYn] at hN
    simpa [annularTailMass, annularTailX] using hN
  have hV : MemLp V 2 volume := hU₂.indicator hP.nullMeasurableSet
  refine ⟨hV, ?_⟩
  intro u Q Tu
  have hPdata (ξ : Space) (hξ : ξ ∈ P) : A j < a ∧ Cb * K j ≤ H a * japaneseBracket ξ :=
    physical_level_source_excess hA ht hKm hδ (by linarith only [hCb, hC])
      γ (H a) a J j ξ hξ
  by_cases ha : A j < a
  · have hramp (i : ℕ) (hi : i ≤ j) :
        Real.smoothTransition ((a - (A i - Real.sqrt (A i))) / Real.sqrt (A i)) = 1 :=
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ (Real.sqrt_pos.mpr (hAp i))).2
        (by linarith only [ha, hA hi]))
    let L (i : ℕ) := fun x ↦ ∫ y,
      (levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) : ℂ) * u y
    have hcut (i : ℕ) (hi : i ≤ j) : Q (i + 1) = u - L i := by
      simp only [Q, levelMidpointActivatedSlice, hramp i hi, one_smul]
      rfl
    have hlow (i : ℕ) (hi : i ∈ ({j - 1, j} : Finset ℕ)) :
        ∃ hL : MemLp (L i) 2 volume, norm₂ (L i) ≤
          (B₁ i * B + B₂ i * E) * H a ^ (n + 5) * norm₂ U := by
      have hij : i ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Nat.sub_le _ _
        · exact le_rfl
      have high (ξ : Space) (hξ : ξ ∈ P) : Cb * K i ≤ H a * japaneseBracket ξ :=
        (mul_le_mul_of_nonneg_left (hKm hij) (by linarith only [hC, hCb])).trans (hPdata ξ hξ).2
      obtain ⟨hd₁, hd₂, hd₃⟩ := hData i hi
      obtain ⟨hL, hLN⟩ := hbound i hh hδD g hg hell a hg₀ hg₁ hH₁ hB hE (hExt i hi)
        hd₁ hd₂ hd₃ hP
        (fun ξ hξ ↦ (mul_lt_mul_of_pos_right hCb (hK i)).trans_le (high ξ hξ))
        (fun ξ hξ ↦ hExtP i hi ξ (high ξ hξ)) hU hU₂ hV.coeFn_toLp
      exact ⟨hL, by rwa [Lp.norm_toLp, toReal_eLpNorm] at hLN⟩
    obtain ⟨hmR, hnR⟩ := hlow j (by simp)
    obtain ⟨hmL, hnL⟩ := hlow (j - 1) (by simp)
    have hcoeff (i : ℕ) : 0 ≤ B₁ i * B + B₂ i * E :=
      add_nonneg (mul_nonneg (hB₁ _) hB) (mul_nonneg (hB₂ _) hE)
    have hsum : MemLp Tu 2 volume ∧ norm₂ Tu ≤
          ((B₁ (j - 1) * B + B₂ (j - 1) * E) +
            (B₁ j * B + B₂ j * E)) * H a ^ (n + 5) * norm₂ U := by
      cases j with
      | zero =>
        have hEq : Tu = L 0 := by
          dsimp only [Tu]
          rw [hcut 0 le_rfl]
          change (u : Space → ℂ) - ((u : Space → ℂ) - L 0) = L 0
          abel
        rw [hEq]
        refine ⟨hmR, hnR.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (hcoeff _)) (pow_nonneg hHp.le _)) lpNorm_nonneg
      | succ i =>
        have hEq : Tu = L (i + 1) - L i := by
          dsimp only [Tu]
          rw [hcut i (Nat.le_succ i), hcut (i + 1) le_rfl]
          abel
        rw [hEq]
        refine ⟨hmR.sub hmL, (lpNorm_sub_le hmR (by norm_num)).trans ?_⟩
        exact (add_le_add hnR hnL).trans_eq (by simp only [Nat.add_sub_cancel]; ring)
    refine ⟨hsum.1, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Lp.norm_fourier_eq,
      Lp.norm_toLp, toReal_eLpNorm]
    calc
      _ ≤ Real.exp (-F) * (((B₁ (j - 1) * B + B₂ (j - 1) * E) +
            (B₁ j * B + B₂ j * E)) * H a ^ (n + 5) * norm₂ U) :=
        mul_le_mul_of_nonneg_left hsum.2 (Real.exp_pos _).le
      _ = ((B₁ (j - 1) * B + B₂ (j - 1) * E) +
            (B₁ j * B + B₂ j * E)) * (Real.exp (-F) * H a ^ (n + 5) * norm₂ U) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hweight (add_nonneg (hcoeff _) (hcoeff _))).trans_eq (by
        dsimp only [C₁, C₂]
        ring)
  · have hV₀ : hV.toLp V = 0 := by
      apply Lp.ext
      filter_upwards [hV.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hξ hz
      rw [hξ, hz, Pi.zero_apply]
      exact indicator_of_notMem (fun hm ↦ ha (hPdata ξ hm).1) U
    have hu₀ : (u : Space → ℂ) =ᵐ[volume] 0 := by
      have huEq : u = 0 := by
        dsimp only [u]
        rw [hV₀]
        exact (Lp.fourierTransformₗᵢ Space ℂ).symm.map_zero
      rw [huEq]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure Space)
    have hQ₀ (i : ℕ) : Q i =ᵐ[volume] 0 := by
      cases i with
      | zero => exact hu₀
      | succ i =>
        filter_upwards [hu₀] with x hx
        have hI : (∫ y, (levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) : ℂ) * u y) = 0 := by
          rw [← integral_zero (α := Space) (G := ℂ) (μ := volume)]
          apply integral_congr_ae
          filter_upwards [hu₀] with y hy
          rw [hy, Pi.zero_apply, mul_zero]
        simp only [Q, levelMidpointActivatedSlice, levelMidpointHighCutoffSlice,
          Pi.smul_apply, hx, Pi.zero_apply, hI, sub_zero, smul_zero]
    have hT₀ : Tu =ᵐ[volume] (0 : Space → ℂ) := by
      filter_upwards [hQ₀ j, hQ₀ (j + 1)] with x hx hy
      simp only [Tu, Pi.sub_apply, hx, hy, sub_self, Pi.zero_apply]
    have hTu : MemLp Tu 2 volume := (MemLp.zero (μ := volume)).ae_eq hT₀.symm
    refine ⟨hTu, ?_⟩
    rw [norm_smul, Lp.norm_fourier_eq, Lp.norm_toLp, toReal_eLpNorm, norm₂_ae hT₀, lpNorm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hB₁ _) (hB₁ _))) hB)
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hB₂ _) (hB₂ _))) hE))
      (pow_nonneg hHp.le _)) lpNorm_nonneg


/-- The two sharp Fourier source restrictions sum to the original slice. -/
theorem levelRestrictedSourceSlice_add_complement (W : Space → ℝ) (F : ℝ)
    (U : Space → ℂ) :
    levelRestrictedSourceSlice W F U + levelComplementSourceSlice W F U = U := by
  funext ξ
  by_cases hx : Real.log (W ξ) ≤ F
  · simp [levelRestrictedSourceSlice, levelComplementSourceSlice, hx, not_lt_of_ge hx]
  · simp [levelRestrictedSourceSlice, levelComplementSourceSlice, hx, lt_of_not_ge hx]

private theorem weightedLevel_source_slice_add
    {lo hi : ℕ → ℝ} {c D : ℝ}
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hc : 0 < c) (hD : 0 ≤ D)
    (A : ℕ → ℝ) (r h δ : ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (hh : 0 < h) (hδ : |δ| ≤ D) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (a : ℝ) (hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
    (hg₁ : ∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D)
    (j : ℕ) (W : Space → ℝ) (F : ℝ) (U : Space → ℂ)
    (hV : MemLp (levelRestrictedSourceSlice W F U) 2 volume)
    (hP : MemLp (levelComplementSourceSlice W F U) 2 volume) :
    let H := sourceScheduleScale h δ
    let S (f : L₂) :=
      let u := (𝓕⁻ f : L₂)
      let Q := levelMidpointActivatedSlice r H g A lo hi a u
      Q j - Q (j + 1)
    let V := hV.toLp (levelRestrictedSourceSlice W F U)
    let P := hP.toLp (levelComplementSourceSlice W F U)
    let hU : MemLp U 2 volume :=
      levelRestrictedSourceSlice_add_complement W F U ▸ hV.add hP
    ∃ hSV : MemLp (S V) 2 volume, ∃ hSP : MemLp (S P) 2 volume,
      ∃ hSU : MemLp (S (hU.toLp U)) 2 volume,
        Real.exp (-F) • 𝓕 (hSU.toLp (S (hU.toLp U))) =
          Real.exp (-F) • 𝓕 (hSV.toLp (S V)) +
          Real.exp (-F) • 𝓕 (hSP.toLp (S P)) := by
  intro H S V P hU
  obtain ⟨_, _, hbound⟩ := exists_levelMidpoint_activatedSlice_bounds hlo hhi hc hD
  have hS (f : L₂) : MemLp (S f) 2 volume := by
    let u := (𝓕⁻ f : L₂)
    have hu := (Lp.stronglyMeasurable u).measurable
    have hu₂ := Lp.memLp u
    exact (hbound A r h δ g hh hδ hg hell a hg₀ hg₁ hu hu₂ j).1.sub
      (hbound A r h δ g hh hδ hg hell a hg₀ hg₁ hu hu₂ (j + 1)).1
  refine ⟨hS V, hS P, hS (hU.toLp U), ?_⟩
  have hUeq : hU.toLp U = V + P := by
    have h := hV.toLp_add hP
    change (hV.add hP).toLp _ = V + P at h
    exact (MemLp.toLp_congr hU _ (.of_forall
      (congrFun (levelRestrictedSourceSlice_add_complement W F U).symm))).trans h
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (b : ℝ) : 0 < H b := mul_pos hh (Real.exp_pos _)
  have hlog : |deriv H a / H a| ≤ D := by
    have hdH := (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h).deriv
    change |deriv (fun t ↦ h * Real.exp (-δ * t)) a / (h * Real.exp (-δ * a))| ≤ D
    simp only [id_eq, mul_one] at hdH
    rw [hdH, show h * (Real.exp (-δ * a) * -δ) / (h * Real.exp (-δ * a)) = -δ by
      field_simp [hh.ne', (Real.exp_pos (-δ * a)).ne'], abs_neg]
    exact hδ
  let u := (𝓕⁻ V : L₂)
  let v := (𝓕⁻ P : L₂)
  have huv : (𝓕⁻ (hU.toLp U) : L₂) = u + v := by
    rw [hUeq]
    exact (Lp.fourierTransformₗᵢ Space ℂ).symm.map_add V P
  have hQ (i : ℕ) :
      levelMidpointActivatedSlice r H g A lo hi a (𝓕⁻ (hU.toLp U) : L₂) i =ᵐ[volume]
      levelMidpointActivatedSlice r H g A lo hi a u i +
        levelMidpointActivatedSlice r H g A lo hi a v i := by
    have hu := (Lp.stronglyMeasurable u).measurable
    have hv := (Lp.stronglyMeasurable v).measurable
    have huv' : ((𝓕⁻ (hU.toLp U) : L₂) : Space → ℂ) =ᵐ[volume]
        (u : Space → ℂ) + (v : Space → ℂ) := huv ▸ Lp.coeFn_add u v
    cases i with
    | zero => exact huv'
    | succ i =>
      let p := physicalLevelMetricComplement H g (lo i) (hi i)
      let k := lowShift (levelMidpointDiagonal r) p a
      obtain ⟨B, hB, hdecay⟩ := exists_levelMidpoint_kernel_decay (hlo i) (hhi i) hc hD
      let G := fun z : Space ↦ B * (H a ^ 3)⁻¹ * japaneseBracket ((H a)⁻¹ • z) ^ (-4 : ℤ)
      have hG : Integrable G :=
        (integrable_japaneseBracket_neg_four.comp_smul (inv_ne_zero (hHp a).ne')).const_mul _
      have hG₀ (z : Space) : 0 ≤ G z :=
        mul_nonneg (mul_nonneg hB (inv_nonneg.mpr (pow_nonneg (hHp a).le _)))
          (zpow_nonneg (japaneseBracket_pos _).le _)
      have hk (x z : Space) : ‖k x z‖ ≤ G z := by
        simpa only [k, lowShift, p, levelMidpointLowKernel, Complex.norm_real, sub_sub_cancel, G]
          using (hdecay r H g hH hHp hg hell a hlog hg₀ hg₁ x (x - z)).1
      have hm : Measurable (Function.uncurry k) :=
        lowShift_measurable (contDiff_levelMidpointLowKernel hH hHp hg hc hell (hlo i) (hhi i)).continuous
      have hui := (shiftAction_bound hm hG hG₀ hk hu (Lp.memLp u)).1
      have hvi := (shiftAction_bound hm hG hG₀ hk hv (Lp.memLp v)).1
      have he := shiftAction_congr k huv'
      filter_upwards [huv', hui, hvi] with x hx hux hvx
      let θ := Real.smoothTransition ((a - (A i - Real.sqrt (A i))) / Real.sqrt (A i))
      have hid (w : Space → ℂ) : levelMidpointActivatedSlice r H g A lo hi a w (i + 1) x =
          θ • (w x - shiftAction k w x) := by
        rw [lowShift_action]
        rfl
      simp only [Pi.add_apply, hid, hx]
      rw [he]
      have ha : shiftAction k ((u : Space → ℂ) + (v : Space → ℂ)) x =
          shiftAction k u x + shiftAction k v x := by
        simp only [shiftAction, Pi.add_apply, mul_add, integral_add hux hvx]
      rw [ha, ← smul_add]
      abel
  have hSu : S (hU.toLp U) =ᵐ[volume] S V + S P := by
    filter_upwards [hQ j, hQ (j + 1)] with x hx hy
    simp only [S, Pi.sub_apply, Pi.add_apply, hx, hy]
    exact (sub_add_sub_comm _ _ _ _).symm
  have hSadd : (hS (hU.toLp U)).toLp _ = (hS V).toLp _ + (hS P).toLp _ :=
    (MemLp.toLp_congr _ ((hS V).add (hS P)) hSu).trans ((hS V).toLp_add (hS P))
  rw [hSadd]
  change Real.exp (-F) • (Lp.fourierTransformₗᵢ Space ℂ)
      ((hS V).toLp _ + (hS P).toLp _) = _
  rw [map_add, smul_add]
  rfl

/-- The weighted norm of the full midpoint source slice is bounded by the
sum of the source norms for its restricted and complementary inputs.
This combines their estimates for every level, including level zero. -/
theorem weightedLevel_source_slice_sum_bound
    {lo hi : ℕ → ℝ} {c D : ℝ}
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hc : 0 < c) (hD : 0 ≤ D)
    (A : ℕ → ℝ) (r h δ : ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (hh : 0 < h) (hδ : |δ| ≤ D) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (a : ℝ) (hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
    (hg₁ : ∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D)
    (j : ℕ) (W : Space → ℝ) (F : ℝ) (U : Space → ℂ)
    (hV : MemLp (levelRestrictedSourceSlice W F U) 2 volume)
    (hP : MemLp (levelComplementSourceSlice W F U) 2 volume) :
    let H := sourceScheduleScale h δ
    let S (f : L₂) :=
      let u := (𝓕⁻ f : L₂)
      let Q := levelMidpointActivatedSlice r H g A lo hi a u
      Q j - Q (j + 1)
    let V := hV.toLp (levelRestrictedSourceSlice W F U)
    let P := hP.toLp (levelComplementSourceSlice W F U)
    let hU : MemLp U 2 volume :=
      levelRestrictedSourceSlice_add_complement W F U ▸ hV.add hP
    ∃ hSV : MemLp (S V) 2 volume, ∃ hSP : MemLp (S P) 2 volume,
      ∃ hSU : MemLp (S (hU.toLp U)) 2 volume,
        ‖Real.exp (-F) • 𝓕 (hSU.toLp (S (hU.toLp U)))‖ ≤
          ‖Real.exp (-F) • 𝓕 (hSV.toLp (S V))‖ +
          ‖Real.exp (-F) • 𝓕 (hSP.toLp (S P))‖ := by
  intro H S V P hU
  obtain ⟨hSV, hSP, hSU, heq⟩ :=
    weightedLevel_source_slice_add hlo hhi hc hD A r h δ g hh hδ hg hell a hg₀ hg₁ j W F U hV hP
  exact ⟨hSV, hSP, hSU, by rw [heq]; exact norm_add_le _ _⟩

end NLW

module

public import NLW.Acoustic.OutwardFoliationHigher
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothing of the coefficients on the time line

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. The coefficients of the linearized
operator have finitely many bounded derivatives on the open cylinder. A spatial dilation followed by
a mollification gives smooth coefficients on a slightly larger closed cylinder, with the same bounds
and close to the dilated coefficients. The same map serves all coefficients, so equal symmetric
entries remain equal.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

local instance outwardFoliationSmoothing_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

private theorem outwardFoliation_integrable_mul {O : Set ST} {h ψ : ST → ℝ}
    (hh : ContinuousOn h O) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ O) : Integrable fun y ↦ h y * ψ y := by
  have h₁ : IntegrableOn (fun y ↦ h y * ψ y) (tsupport ψ) volume :=
    ((hh.mono hs).mul hψ.continuousOn).integrableOn_compact hc.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp h₁
  exact subset_tsupport ψ (right_ne_zero_of_mul hy)

/-- Bounded functions continuous on an open set are locally integrable after
extension by zero. -/
private theorem outwardFoliation_locallyIntegrable {O : Set ST} (hO : IsOpen O) {h : ST → ℝ}
    {M : ℝ} (hh : ContinuousOn h O) (hM : ∀ z ∈ O, |h z| ≤ M) :
    LocallyIntegrable (O.indicator h) := by
  have hm : AEStronglyMeasurable (O.indicator h) volume :=
    (aestronglyMeasurable_indicator_iff hO.measurableSet).mpr
      (hh.aestronglyMeasurable hO.measurableSet)
  have hlp : MemLp (O.indicator h) ⊤ volume := memLp_top_of_bound hm |M| (Eventually.of_forall
    fun z ↦ by
      by_cases hz : z ∈ O
      · rw [indicator_of_mem hz]; exact (hM z hz).trans (le_abs_self M)
      · rw [indicator_of_notMem hz, norm_zero]; exact abs_nonneg M)
  exact hlp.locallyIntegrable le_top

/-- Mollification commutes with a derivative where the translated kernel is
supported in the domain. -/
private theorem outwardFoliation_partial_convolution {O : Set ST} (hO : IsOpen O) {h : ST → ℝ}
    (hh : ContDiffOn ℝ 1 h O) (hl : LocallyIntegrable (O.indicator h)) {ρ : ST → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (i : Fin 4) {z : ST}
    (hz : ∀ y : ST, z - y ∈ tsupport ρ → y ∈ O) :
    ∂ i (O.indicator h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z =
      (O.indicator (∂ i h) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let φ (y : ST) := ρ (z - y)
  have hφ : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hφs : tsupport φ ⊆ O := by
    have hct : Continuous (fun y : ST ↦ z - y) := by fun_prop
    have hpre : tsupport φ ⊆ (fun y : ST ↦ z - y) ⁻¹' tsupport ρ :=
      closure_minimal (fun y hy ↦ subset_tsupport ρ (show z - y ∈ support ρ from hy))
        ((isClosed_tsupport ρ).preimage hct)
    exact fun y hy ↦ hz y (hpre hy)
  have hd (y : ST) : fderiv ℝ φ y (spacetimeBasisDirection i) =
      -(fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) := by
    have hp : HasFDerivAt (fun a : ST ↦ z - a) (-ContinuousLinearMap.id ℝ ST) y :=
      (hasFDerivAt_id y).const_sub z
    have he : fderiv ℝ φ y = (fderiv ℝ ρ (z - y)).comp (-ContinuousLinearMap.id ℝ ST) :=
      ((hρ.differentiable (by simp) (z - y)).hasFDerivAt.comp y hp).fderiv
    rw [he]
    simp
  have hdφ : Continuous fun y ↦ fderiv ℝ φ y (spacetimeBasisDirection i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdh : ContinuousOn (fun y ↦ fderiv ℝ h y (spacetimeBasisDirection i)) O :=
    (hh.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hconv := hc.hasFDerivAt_convolution_right (μ := (volume : Measure ST)) L hl
    (hρ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) z
  change (fderiv ℝ (O.indicator h ⋆[L, volume] ρ) z) (spacetimeBasisDirection i) = _
  rw [hconv.fderiv, convolution_precompR_apply L hl (hc.fderiv ℝ)
    (hρ.continuous_fderiv (by simp)), convolution_def, convolution_def]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
    (μ := (volume : Measure ST)) (f := h) (g := φ) (v := spacetimeBasisDirection i)
    (outwardFoliation_integrable_mul hdh hφ.continuous hcφ hφs)
    (outwardFoliation_integrable_mul hh.continuousOn hdφ
      (hcφ.fderiv_apply ℝ (spacetimeBasisDirection i))
      ((tsupport_fderiv_apply_subset ℝ (spacetimeBasisDirection i)).trans hφs))
    (outwardFoliation_integrable_mul hh.continuousOn hφ.continuous hcφ hφs)
    (fun y hy ↦ (hh.contDiffAt (hO.mem_nhds (hφs hy))).differentiableAt (by simp))
    (fun y _ ↦ hφ.differentiable (by simp) y)
  have hzero (y : ST) (hy : y ∉ O) : φ y = 0 ∧ fderiv ℝ φ y (spacetimeBasisDirection i) = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφs h),
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (spacetimeBasisDirection i))
        fun h ↦ hy (hφs (tsupport_fderiv_apply_subset ℝ _ h))⟩
  have e₁ : (fun y ↦ O.indicator h y * fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) =
      fun y ↦ -(h y * fderiv ℝ φ y (spacetimeBasisDirection i)) := by
    funext y
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy, hd]; ring
    · rw [indicator_of_notMem hy, (hzero y hy).2]; ring
  have e₂ : (fun y ↦ O.indicator (∂ i h) y * φ y) =
      fun y ↦ fderiv ℝ h y (spacetimeBasisDirection i) * φ y := by
    funext y
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem hy, (hzero y hy).1]; ring
  change (∫ y, O.indicator h y * fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) =
    ∫ y, O.indicator (∂ i h) y * φ y
  rw [e₁, e₂, integral_neg, hibp, neg_neg]

/-- Values of a mollification: an average over the kernel support. -/
private theorem outwardFoliation_convolution_sub_le {O : Set ST} {h ρ : ST → ℝ}
    (hl : LocallyIntegrable (O.indicator h)) (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hm : ∫ z, ρ z = 1) {z : ST} (hz : ∀ y : ST, z - y ∈ tsupport ρ → y ∈ O)
    {q B : ℝ} (hB : ∀ y : ST, z - y ∈ tsupport ρ → |h y - q| ≤ B) :
    |(O.indicator h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z - q| ≤ B := by
  have i₁ : Integrable fun y ↦ O.indicator h y * ρ (z - y) :=
    (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hl hρ z).integrable
  have i₀ : Integrable ρ (volume : Measure ST) := hρ.integrable_of_hasCompactSupport hc
  have i₂ : Integrable fun y ↦ ρ (z - y) := i₀.comp_sub_left z
  have hm' : ∫ y, ρ (z - y) = 1 := (integral_sub_left_eq_self ρ volume z).trans hm
  have he : (O.indicator h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z - q =
      ∫ y, (O.indicator h y * ρ (z - y) - q * ρ (z - y)) := by
    rw [integral_sub i₁ (i₂.const_mul q), integral_const_mul, hm', mul_one]
    rfl
  rw [he]
  have hval : ∫ y, B * ρ (z - y) = B := by rw [integral_const_mul, hm', mul_one]
  have i₃ : Integrable fun y ↦ B * ρ (z - y) := i₂.const_mul B
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le i₃ (Eventually.of_forall fun y ↦ ?_)) hval.le
  by_cases hy : z - y ∈ tsupport ρ
  · rw [indicator_of_mem (hz y hy), ← sub_mul, norm_mul, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_right (hB y hy) (hn _)
  · rw [image_eq_zero_of_notMem_tsupport hy]
    simp

private theorem outwardFoliation_word_dilation {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {h : ST → ℝ}
    (hh : ContDiff ℝ ∞ h) (v : List (Fin 4)) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ D v (fun z : ST ↦ h (z.1, q • z.2)) =
      fun z ↦ p * D v h (z.1, q • z.2) := by
  induction v with
  | nil => exact ⟨1, zero_le_one, le_rfl, by simp only [one_mul, outwardFoliation_word_nil]⟩
  | cons i v ih =>
    obtain ⟨p, hp0, hp1, he⟩ := ih
    have hw : ContDiff ℝ (1 : ℕ) (D v h) := contDiff_outwardFoliation_word v
      (hh.of_le (by exact_mod_cast le_top))
    let T : ST →L[ℝ] ST := (ContinuousLinearMap.fst ℝ ℝ Space).prod
      (q • ContinuousLinearMap.snd ℝ ℝ Space)
    have hT0 : T (spacetimeBasisDirection 0) = spacetimeBasisDirection 0 := by
      rw [spacetimeBasisDirection_zero]
      change ((1 : ℝ), q • (0 : Space)) = (1, 0)
      rw [smul_zero]
    have hTs (j : Fin 3) : T (spacetimeBasisDirection j.succ) =
        q • spacetimeBasisDirection j.succ := by
      rw [spacetimeBasisDirection_succ]
      refine Prod.ext ?_ rfl
      change (0 : ℝ) = q • 0
      rw [smul_zero]
    rw [outwardFoliation_word_cons, he]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine ⟨p, hp0, hp1, funext fun z ↦ ?_⟩
      have h₁ : HasFDerivAt (fun z ↦ p * D v h (T z)) _ z :=
        (((hw.differentiable (by simp) (T z)).hasFDerivAt).comp z T.hasFDerivAt).const_mul p
      change ∂ 0 (fun z ↦ p * D v h (T z)) z = p * ∂ 0 (D v h) (T z)
      rw [spacetimeBasisPartial, h₁.fderiv]
      change p * fderiv ℝ (D v h) (T z) (T (spacetimeBasisDirection 0)) = _
      rw [hT0]
      rfl
    · refine ⟨p * q, mul_nonneg hp0 hq0, (mul_le_of_le_one_left hq0 hp1).trans hq1,
        funext fun z ↦ ?_⟩
      have h₁ : HasFDerivAt (fun z ↦ p * D v h (T z)) _ z :=
        (((hw.differentiable (by simp) (T z)).hasFDerivAt).comp z T.hasFDerivAt).const_mul p
      change ∂ j.succ (fun z ↦ p * D v h (T z)) z = p * q * ∂ j.succ (D v h) (T z)
      rw [spacetimeBasisPartial, h₁.fderiv]
      change p * fderiv ℝ (D v h) (T z) (T (spacetimeBasisDirection j.succ)) = _
      rw [hTs, map_smul, smul_eq_mul, mul_assoc]
      rfl

private theorem exists_outwardFoliation_kernel {η : ℝ} (hη0 : 0 < η) :
    ∃ ρ : ST → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧ ∫ z, ρ z = 1 ∧
      tsupport ρ ⊆ Metric.closedBall 0 η := by
  let bump : ContDiffBump (0 : ST) := ⟨η / 2, η, half_pos hη0, half_lt_self hη0⟩
  let m₀ := ∫ z, bump z
  have hm₀ : 0 < m₀ := (integral_pos_iff_support_of_nonneg bump.nonneg'
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)).mpr (by
      rw [bump.support_eq]; exact Metric.measure_ball_pos volume _ hη0)
  have hsup' : tsupport (fun z ↦ bump z / m₀) ⊆ tsupport bump := closure_mono fun z hz ↦
    div_ne_zero_iff.mp hz |>.1
  refine ⟨fun z ↦ bump z / m₀, bump.contDiff.div_const _,
    bump.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsup',
    fun z ↦ div_nonneg bump.nonneg hm₀.le, ?_, hsup'.trans ?_⟩
  · rw [show (∫ z, bump z / m₀) = m₀ / m₀ from integral_div m₀ _]
    exact div_self hm₀.ne'
  · rw [tsupport, bump.support_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

private theorem outwardFoliation_mollify {R η : ℝ} (hη0 : 0 < η) {ρ : ST → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z) (hm : ∫ z, ρ z = 1)
    (hs : tsupport ρ ⊆ Metric.closedBall 0 η) {k : ℕ} {f : ST → ℝ} {M : ℝ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k : ℕ) f (Ω[R]))
    (hM : ∀ v : List (Fin 4), v.length ≤ k → ∀ z ∈ Ω[R], |D v f z| ≤ M)
    (hMf : ∀ z ∈ Ω[R], ‖fderiv ℝ f z‖ ≤ M) {F : ST → ℝ}
    (hF : F = (Ω[R]).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) :
    ContDiff ℝ ∞ F ∧ ∀ z : ST, ‖z.2‖ < R - η →
      (∀ v : List (Fin 4), v.length ≤ k → |D v F z| ≤ M) ∧ |F z - f z| ≤ M * η := by
  have hO : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hker (z : ST) (hz : ‖z.2‖ < R - η) (y : ST) (hy : z - y ∈ tsupport ρ) : y ∈ Ω[R] := by
    replace hy := mem_closedBall_zero_iff.mp (hs hy)
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball_zero_iff]
    have h₁ : ‖y.2‖ ≤ ‖z.2‖ + ‖(z - y).2‖ := by
      have : y.2 = z.2 - (z - y).2 := by rw [Prod.snd_sub, sub_sub_cancel]
      calc ‖y.2‖ = ‖z.2 - (z - y).2‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have h₂ := norm_snd_le (z - y)
    linarith
  have hcword (v : List (Fin 4)) (n : ℕ) (hv : v.length + n ≤ k) :
      ContDiffOn ℝ (n : ℕ) (D v f) (Ω[R]) :=
    contDiffOn_timeLineOutwardContWordDeriv hO v
      (hf.of_le (by exact_mod_cast (show n + v.length ≤ k by omega)))
  have hloc (v : List (Fin 4)) (hv : v.length ≤ k) :
      LocallyIntegrable ((Ω[R]).indicator (D v f)) :=
    outwardFoliation_locallyIntegrable hO (hcword v 0 (by omega)).continuousOn (hM v hv)
  have hrow (v : List (Fin 4)) (hv : v.length ≤ k) : ∀ z : ST, ‖z.2‖ < R - η →
      D v F z = ((Ω[R]).indicator (D v f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z := by
    induction v with
    | nil => exact fun z _ ↦ congrFun hF z
    | cons i v ih =>
      intro z hz
      have hv' : v.length + 1 ≤ k := by simpa using hv
      have he : D v F =ᶠ[𝓝 z]
          (Ω[R]).indicator (D v f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with x hx
        exact ih (by omega) x hx
      rw [outwardFoliation_word_cons, spacetimeBasisPartial, he.fderiv_eq]
      exact outwardFoliation_partial_convolution hO (hcword v 1 hv') (hloc v (by omega)) hρ hc i
        (hker z hz)
  refine ⟨hF ▸ hc.contDiff_convolution_right _ (hloc [] (by simp)) hρ,
    fun z hz ↦ ⟨fun v hv ↦ ?_, ?_⟩⟩
  · rw [hrow v hv z hz]
    have h := outwardFoliation_convolution_sub_le (q := 0) (B := M) (hloc v hv) hρ.continuous hc hn
      hm (hker z hz) fun y hy ↦ by
        rw [sub_zero]; exact hM v hv y (hker z hz y hy)
    rwa [sub_zero] at h
  · have hx : z ∈ Ω[R] := ⟨mem_univ _, by rw [mem_ball_zero_iff]; linarith⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMf _ hx)
    rw [hF]
    refine outwardFoliation_convolution_sub_le (hloc [] (by simp)) hρ.continuous hc hn hm
      (hker z hz) fun y hy ↦ ?_
    have hconv : Convex ℝ (Ω[R]) := convex_univ.prod (convex_ball _ _)
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (fun x hx ↦ (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk))) hMf hx (hker z hz y hy)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    replace hy := mem_closedBall_zero_iff.mp (hs hy)
    rwa [norm_sub_rev] at hy

/-- Section 6.5, Theorem 3(ii): dilation and mollification of the coefficients at scale `σ`. The
smoothed functions are smooth everywhere; on the closed cylinder of radius `R (1 + σ / 2)` they keep
the bounds of the derivatives and differ from the dilated functions by at most `M R σ / 8`. -/
theorem exists_outwardFoliation_coefficient_smoothing {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1) :
    ∃ A : (ST → ℝ) → ST → ℝ, ∀ (k : ℕ) (f : ST → ℝ) (M : ℝ), 1 ≤ k →
      ContDiffOn ℝ (k : ℕ) f (Ω[R]) →
      (∀ v : List (Fin 4), v.length ≤ k → ∀ z ∈ Ω[R], |D v f z| ≤ M) →
      (∀ z ∈ Ω[R], ‖fderiv ℝ f z‖ ≤ M) →
      ContDiff ℝ ∞ (A f) ∧
      (∀ v : List (Fin 4), v.length ≤ k → ∀ z : ST, ‖z.2‖ ≤ R * (1 + σ / 2) →
        |D v (A f) z| ≤ M) ∧
      ∀ z : ST, ‖z.2‖ ≤ R * (1 + σ / 2) →
        ‖(1 + σ)⁻¹ • z.2‖ < R - R * σ / 8 ∧
        |A f z - f (z.1, (1 + σ)⁻¹ • z.2)| ≤ M * (R * σ / 8) := by
  set q : ℝ := (1 + σ)⁻¹ with hq
  set η : ℝ := R * σ / 8 with hη
  have hη0 : 0 < η := by positivity
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨ρ, hρ, hc, hn, hm, hs⟩ := exists_outwardFoliation_kernel hη0
  have hin (z : ST) (hz : ‖z.2‖ ≤ R * (1 + σ / 2)) : ‖q • z.2‖ < R - η := by
    rw [norm_smul, Real.norm_of_nonneg hq0.le, hq, inv_mul_lt_iff₀ (by positivity)]
    refine hz.trans_lt ?_
    rw [hη]
    have : 0 < R * σ := by positivity
    have : R * σ * σ ≤ R * σ * 1 := mul_le_mul_of_nonneg_left hσ₁ this.le
    nlinarith
  obtain ⟨Fm, hFm⟩ : ∃ Fm : (ST → ℝ) → ST → ℝ, ∀ f,
      Fm f = (Ω[R]).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := ⟨_, fun _ ↦ rfl⟩
  refine ⟨fun f z ↦ Fm f (z.1, q • z.2), fun k f M hk hf hM hMf ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ST → ℝ, F = Fm f := ⟨_, rfl⟩
  obtain ⟨hFs, hFb⟩ := outwardFoliation_mollify hη0 hρ hc hn hm hs hk hf hM hMf
    (hF.trans (hFm f))
  simp only [← hF]
  refine ⟨hFs.comp (contDiff_fst.prodMk (contDiff_snd.const_smul q)), fun v hv z hz ↦ ?_,
    fun z hz ↦ ⟨hin z hz, (hFb (z.1, q • z.2) (hin z hz)).2⟩⟩
  · obtain ⟨p, hp0, hp1, he⟩ := outwardFoliation_word_dilation hq0.le hq1 hFs v
    have he' : D v (fun z : ST ↦ F (z.1, q • z.2)) z = p * D v F (z.1, q • z.2) :=
      congrFun he z
    change |D v (fun z : ST ↦ F (z.1, q • z.2)) z| ≤ M
    rw [he', abs_mul, abs_of_nonneg hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
      ((hFb (z.1, q • z.2) (hin z hz)).1 v hv)

end NLW

module

public import NLW.Scalar.AdjointCarrierCycles

import all NLW.Scalar.AdjointPair
import NLW.Scalar.WeylCompose
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Moving low-frequency cutoff in the adjoint carrier estimate -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

noncomputable section

variable {n : ℕ}

local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × Y

/-- The physical spatial Fourier profile of the moving low projection. -/
@[expose] def adjointLowFourier (χ H : ℝ → ℝ) (u : CT → ℂ) (z : FT) : ℂ :=
  χ (H z.1 * scalarBracketFrequency z.2) • scalarSpatialFourier u z

private theorem hasDerivAt_integral_of_compact_dominated
    {F G : ℝ → Y → ℂ} {K : Set Y} {a C : ℝ} (hK : IsCompact K)
    (hF : ∀ t, Continuous (F t)) (hG : Continuous (G a))
    (hf : ∀ y ∈ Function.support (F a), y ∈ K)
    (hbound : ∀ t ∈ Icc (a - 1) (a + 1), ∀ y, ‖G t y‖ ≤ K.indicator (fun _ ↦ C) y)
    (hd : ∀ t y, HasDerivAt (fun s ↦ F s y) (G t y) t) :
    HasDerivAt (fun t ↦ ∫ y, F t y) (∫ y, G a y) a := by
  have hint : Integrable (F a) := (hF a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK hf)
  have hc : IntegrableOn (fun _ : Y ↦ C) K volume := integrableOn_const hK.measure_lt_top.ne
  have hbi := hc.integrable_indicator hK.measurableSet
  have hnh : Icc (a - 1) (a + 1) ∈ 𝓝 a :=
    Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hnh
    (.of_forall fun t ↦ (hF t).aestronglyMeasurable) hint hG.aestronglyMeasurable
    (.of_forall fun y t ht ↦ hbound t ht y) hbi
    (.of_forall fun y t _ ↦ hd t y)).2

/-- The time derivative commutes with spatial Fourier transformation on a smooth compact test. -/
theorem hasDerivAt_scalarSpatialFourier_time {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : ℝ) (ξ : Y) :
    HasDerivAt (fun t ↦ scalarSpatialFourier u (t, ξ))
      (scalarSpatialFourier (scalarTimeDeriv u) (a, ξ)) a := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let k : Y → ℂ := fun y ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ y ξ) : ℂ) * Complex.I)
  let F : ℝ → Y → ℂ := fun t y ↦ k y • u (t, e y)
  let G : ℝ → Y → ℂ := fun t y ↦ k y • scalarTimeDeriv u (t, e y)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hF (t : ℝ) : Continuous (F t) :=
    hk.smul (hu.continuous.comp (continuous_const.prodMk e.continuous))
  have htu : Continuous (scalarTimeDeriv u) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hG (t : ℝ) : Continuous (G t) :=
    hk.smul (htu.comp (continuous_const.prodMk e.continuous))
  have hdiff (t : ℝ) (y : Y) : HasDerivAt (fun s ↦ F s y) (G t y) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s, e y)) ((1, 0) : CT) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (e y))
    exact ((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hlin).const_smul (k y)
  let K : Set Y := e ⁻¹' (Prod.snd '' tsupport u)
  have hK : IsCompact K :=
    e.toHomeomorph.isCompact_preimage.mpr (hc.image continuous_snd)
  have hout (t : ℝ) {y : Y} (hy : y ∉ K) : u (t, e y) = 0 := by
    by_contra hne
    exact hy ⟨(t, e y), subset_tsupport u hne, rfl⟩
  have hGout (t : ℝ) {y : Y} (hy : y ∉ K) : G t y = 0 := by
    have heq : (fun s ↦ F s y) = fun _ ↦ 0 := funext fun s ↦ by
      simp only [F, hout s hy, smul_zero]
    exact (heq ▸ hdiff t y).unique (hasDerivAt_const t (0 : ℂ))
  have hGc : Continuous (fun p : ℝ × Y ↦ ‖G p.1 p.2‖) :=
    ((hk.comp continuous_snd).smul
      (htu.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))).norm
  let I : Set ℝ := Icc (a - 1) (a + 1)
  let N : ℝ × Y → ℝ := fun p ↦ ‖G p.1 p.2‖
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C ∈ upperBounds (N '' (I ×ˢ K)) :=
    ((isCompact_Icc.prod hK).image (show Continuous N from hGc)).bddAbove
  have hb (t : ℝ) (ht : t ∈ Icc (a - 1) (a + 1)) (y : Y) :
      ‖G t y‖ ≤ K.indicator (fun _ ↦ max C 0) y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have hmem : N (t, y) ∈ N '' (I ×ˢ K) := ⟨(t, y), ⟨ht, hy⟩, rfl⟩
      exact (hC hmem).trans (le_max_left C 0)
    · rw [hGout t hy, norm_zero, indicator_of_notMem hy]
  have hd := hasDerivAt_integral_of_compact_dominated hK hF (hG a)
    (fun y hy ↦ by
      by_contra hn
      exact hy (by simp only [F, hout a hn, smul_zero])) hb hdiff
  simpa only [scalarSpatialFourier, Real.fourier_eq', scalarSliceMap, Function.comp_apply,
    F, G, k, e, PiLp.coe_continuousLinearEquiv] using hd

/-- The moving low projection has the product-rule derivative in the original spatial
Fourier coordinates, including the slow derivative of the cutoff. -/
theorem hasDerivAt_adjointLowFourier {χ H : ℝ → ℝ} {u : CT → ℂ}
    (hχ : Differentiable ℝ χ) (hH : Differentiable ℝ H)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : ℝ) (ξ : Y) :
    HasDerivAt (fun t ↦ adjointLowFourier χ H u (t, ξ))
      (adjointLowFourier χ H (scalarTimeDeriv u) (a, ξ) +
        (deriv χ (H a * scalarBracketFrequency ξ) * (deriv H a * scalarBracketFrequency ξ)) •
          scalarSpatialFourier u (a, ξ)) a := by
  have hp := ((hχ (H a * scalarBracketFrequency ξ)).hasDerivAt).comp a
    ((hH a).hasDerivAt.mul_const (scalarBracketFrequency ξ))
  change HasDerivAt (fun t ↦ χ (H t * scalarBracketFrequency ξ)) _ a at hp
  have hd := hp.smul (hasDerivAt_scalarSpatialFourier_time hu hc a ξ)
  change HasDerivAt (fun t ↦ adjointLowFourier χ H u (t, ξ)) (_ + _) a at hd
  simpa only [adjointLowFourier, add_comm] using hd

/-- The spatial (H^1) component of the low projection follows from the saturated
carrier bound, with the physical Fourier normalization. -/
theorem memLp_adjointLowFourier_bracket {χ H : ℝ → ℝ} {u : CT → ℂ} {K : ℝ}
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a)
    (hu : AEStronglyMeasurable (scalarSpatialFourier u) volume)
    (hq : MemLp (fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier u z) 2 volume) :
    MemLp (fun z : FT ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z) 2 volume ∧
      lpNorm (fun z : FT ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z) 2 volume ≤
        Real.sqrt (1 + (2 * K) ^ 2) *
          lpNorm (fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
            scalarSpatialFourier u z) 2 volume := by
  let U := scalarSpatialFourier u
  let m : ℝ → Y → ℝ := fun a ξ ↦ japaneseBracket ξ * carrierP χ (H a) ξ
  let q : ℝ → Y → ℝ := fun a ξ ↦ carrierQ (H a) ξ
  have hU : AEStronglyMeasurable (adjointAngularProfile U) (adjointAngularMeasure n) := by
    rw [adjointAngularMeasure, adjointAngularCoordinates.measurableEmbedding.aestronglyMeasurable_map_iff]
    have he : adjointAngularProfile U ∘ adjointAngularCoordinates = U :=
      funext fun z ↦ congrArg U (adjointAngularCoordinates.symm_apply_apply z)
    rwa [he]
  have hq' := (memLp_adjointAngularProfile_iff U q 2).2 hq
  obtain ⟨hm, hnorm⟩ := memLp_bracket_carrierP_of_carrierQ hK hχ hbounded hzero hH
    (.of_forall fun z ↦ hHp z.1) hU hq'
  have he := (memLp_adjointAngularProfile_iff U m 2).1 hm
  change lpNorm (fun z ↦ m z.1 z.2 • adjointAngularProfile U z) 2 (adjointAngularMeasure n) ≤
    _ * lpNorm (fun z ↦ q z.1 z.2 • adjointAngularProfile U z) 2 (adjointAngularMeasure n) at hnorm
  rw [lpNorm_adjointAngularProfile, lpNorm_adjointAngularProfile] at hnorm
  simpa only [m, q, U, japaneseBracket_adjointAngularFrequency, carrierP, smul_smul,
    adjointLowFourier] using And.intro he hnorm

/-- The low multiplier gains one derivative when it acts on a spatial
negative-order residual with the carrier scale in front. -/
theorem memLp_scale_carrierP_of_inv_bracket {χ H : ℝ → ℝ} {K : ℝ}
    {R : FT → ℂ} (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a)
    (hr : MemLp (fun z : FT ↦ (japaneseBracket z.2)⁻¹ • R z) 2 volume) :
    MemLp (fun z : FT ↦ (H z.1 * carrierP χ (H z.1) z.2) • R z) 2 volume ∧
      lpNorm (fun z : FT ↦ (H z.1 * carrierP χ (H z.1) z.2) • R z) 2 volume ≤
        2 * K * lpNorm (fun z : FT ↦ (japaneseBracket z.2)⁻¹ • R z) 2 volume := by
  let m : FT → ℝ := fun z ↦ japaneseBracket z.2 * (H z.1 * carrierP χ (H z.1) z.2)
  have hb : Measurable (fun z : FT ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hm : Measurable m := hb.mul ((hH.comp measurable_fst).mul
    (hχ.comp ((hH.comp measurable_fst).mul hb)))
  have hm_bound (z : FT) : |m z| ≤ 2 * K := by
    have hp := japaneseBracket_pos z.2
    have hs : 0 ≤ H z.1 * japaneseBracket z.2 := mul_nonneg (hHp _) hp.le
    dsimp only [m]
    rw [abs_mul, abs_mul, abs_of_nonneg hp.le, abs_of_nonneg (hHp _), ← mul_assoc,
      mul_comm (japaneseBracket z.2) (H z.1)]
    by_cases hz : 2 * K ≤ H z.1 * japaneseBracket z.2
    · rw [carrierP, hzero _ hz, abs_zero, mul_zero]
      linarith
    · calc
        _ ≤ (H z.1 * japaneseBracket z.2) * 1 :=
          mul_le_mul_of_nonneg_left (hbounded _) hs
        _ ≤ _ := by rw [mul_one]; exact le_of_not_ge hz
  let G : FT → ℂ := fun z ↦ (japaneseBracket z.2)⁻¹ • R z
  have hg : (fun z ↦ m z • G z) = fun z : FT ↦ (H z.1 * carrierP χ (H z.1) z.2) • R z := by
    funext z
    dsimp only [m, G]
    rw [smul_smul, mul_assoc, mul_comm (H z.1 * carrierP χ (H z.1) z.2),
      ← mul_assoc, mul_inv_cancel₀ (japaneseBracket_pos z.2).ne', one_mul]
  rw [← hg]
  have hzero' : 0 ≤ 2 * K := by linarith
  have hdom (z : FT) : ‖m z • G z‖ ≤ (2 * K) * ‖G z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm_bound z) (norm_nonneg _)
  have hmajor : MemLp (fun z ↦ (2 * K) * ‖G z‖) 2 volume := hr.norm.const_mul _
  have hmem : MemLp (fun z ↦ m z • G z) 2 volume :=
    hmajor.mono' (hm.aestronglyMeasurable.smul hr.aestronglyMeasurable) (.of_forall hdom)
  refine ⟨hmem, (lpNorm_mono_real hmajor hdom).trans_eq ?_⟩
  change lpNorm ((2 * K) • fun z ↦ ‖G z‖) 2 volume = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hzero', lpNorm_norm hr.aestronglyMeasurable]

/-- A radial cutoff with bounded logarithmic derivative has an order-minus-one
spatial derivative, uniformly in the position of its transition. -/
theorem norm_fderiv_carrierP_le {χ : ℝ → ℝ} {C : ℝ}
    (hχ : Differentiable ℝ χ) (hlog : ∀ x, |deriv χ x * x| ≤ C)
    (H : ℝ) (ξ : Y) :
    ‖fderiv ℝ (carrierP χ H) ξ‖ ≤ C * (japaneseBracket ξ)⁻¹ := by
  have hb : DifferentiableAt ℝ (japaneseBracket : Y → ℝ) ξ := by
    unfold japaneseBracket
    exact ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add 1).differentiableAt.sqrt
      (by positivity)
  have hd := ((hχ (H * japaneseBracket ξ)).hasDerivAt).comp_hasFDerivAt ξ
    (hb.hasFDerivAt.const_smul H)
  change HasFDerivAt (carrierP χ H)
    (deriv χ (H * japaneseBracket ξ) • (H • fderiv ℝ japaneseBracket ξ)) ξ at hd
  have hb' := norm_fderiv_le_of_lipschitz (𝕜 := ℝ)
    (x₀ := ξ) (lipschitzWith_japaneseBracket (E := Y))
  have hfactor : |deriv χ (H * japaneseBracket ξ) * H| ≤ C * (japaneseBracket ξ)⁻¹ := by
    have hp := japaneseBracket_pos ξ
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    calc
      _ = |(deriv χ (H * japaneseBracket ξ) * H) * japaneseBracket ξ| := by
        simp only [abs_mul, abs_of_pos hp]
      _ ≤ C := by rw [mul_assoc]; exact hlog _
  rw [hd.fderiv, smul_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans
    (by simpa only [NNReal.coe_one, mul_one] using hfactor)

/-- Integration by parts in time for spacetime Fourier profiles. The spatial
frequency is held fixed when taking the time derivatives. -/
theorem integral_fourier_time_mul_conj_eq_neg {U V Ut Vt : FT → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume)
    (hUt : MemLp Ut 2 volume) (hVt : MemLp Vt 2 volume)
    (dU : ∀ a ξ, HasDerivAt (fun t ↦ U (t, ξ)) (Ut (a, ξ)) a)
    (dV : ∀ a ξ, HasDerivAt (fun t ↦ V (t, ξ)) (Vt (a, ξ)) a) :
    (∫ z, Ut z * star (V z)) = -(∫ z, U z * star (Vt z)) := by
  have hc {F : FT → ℂ} (hf : MemLp F 2 volume) : MemLp (fun z ↦ star (F z)) 2 volume :=
    hf.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun z ↦ (Complex.norm_conj (F z)).symm)
  have h0 := hU.integrable_mul (hc hV)
  have h1 := hUt.integrable_mul (hc hV)
  have h2 := hU.integrable_mul (hc hVt)
  change Integrable (fun z ↦ U z * star (V z)) at h0
  change Integrable (fun z ↦ Ut z * star (V z)) at h1
  change Integrable (fun z ↦ U z * star (Vt z)) at h2
  have hd (a : ℝ) (ξ : Y) :
      HasDerivAt (fun t ↦ U (t, ξ) * star (V (t, ξ)))
        (Ut (a, ξ) * star (V (a, ξ)) + U (a, ξ) * star (Vt (a, ξ))) a := by
    have hv := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a (dV a ξ)
    exact (dU a ξ).mul hv
  rw [Measure.volume_eq_prod ℝ Y] at h0 h1 h2
  rw [← add_eq_zero_iff_eq_neg, Measure.volume_eq_prod ℝ Y, ← integral_add h1 h2]
  have hs : Integrable (fun z ↦ Ut z * star (V z) + U z * star (Vt z))
      ((volume : Measure ℝ).prod (volume : Measure Y)) := h1.add h2
  rw [integral_prod_symm _ hs]
  apply integral_eq_zero_of_ae
  filter_upwards [h0.prod_left_ae, (h1.add h2).prod_left_ae] with ξ hξ hξ'
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun a ↦ hd a ξ) hξ' hξ

/-- The spatial commutator with the moving low cutoff has order zero under
the transport coefficient moment bound. This estimate is uniform in the
choice of measurable carrier scale. -/
theorem memLp_adjointLow_transport_commutator
    {σ : Measure (EuclideanSpace ℝ (Fin 3))} [SFinite σ]
    {q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ}
    {A : EuclideanSpace ℝ (Fin 3) → ℝ} {H χ : ℝ → ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} {C : ℝ}
    (hH : Measurable H) (hχ : Differentiable ℝ χ) (hC : 0 ≤ C)
    (hlog : ∀ x, |deriv χ x * x| ≤ C)
    (hq : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hU : Measurable U) (hU₂ : MemLp U 2 volume) :
    let F := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (carrierP χ (H p.1)))
      (fun x ↦ U (p.1, x)) p.2
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      (C * ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * lpNorm U 2 volume := by
  have hb : Differentiable ℝ (japaneseBracket : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    intro x
    unfold japaneseBracket
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).differentiableAt.sqrt
      (by positivity)
  have hm : Measurable (Function.uncurry fun a (x : EuclideanSpace ℝ (Fin 3)) ↦
      carrierP χ (H a) x) :=
    hχ.continuous.measurable.comp ((hH.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hd (a : ℝ) : Differentiable ℝ (carrierP χ (H a)) :=
    hχ.comp (hb.const_smul (H a))
  simpa only [Nat.zero_add, pow_zero, pow_one, one_smul, Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 3))] using
    memLp_adjoint_multiplier_commutator_spacetime (μ := volume) (σ := σ)
      (q := q) (A := A) (v := U) (m := fun a ↦ carrierP χ (H a)) 0 hC hm hq hA
      (by simpa only [Nat.zero_add, pow_one] using hqA) hI hU
      (by simpa only [pow_zero, one_smul, Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 3))] using hU₂)
      (.of_forall fun a ↦ ⟨hd a, norm_fderiv_carrierP_le hχ hlog (H a)⟩)

/-- Spatial skewness in the localized carrier pairing. The paired profile has
compact frequency support on each time slice, as provided by the low cutoff. -/
theorem integral_weyl_transport_mul_conj_eq_neg {σ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure σ]
    {q : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) → ℂ} {U V : (ℝ × EuclideanSpace ℝ (Fin 3)) → ℂ}
    {C : ℝ} (hC : 0 ≤ C)
    (hσ : σ.map (fun z : (EuclideanSpace ℝ (Fin 3)) ↦ -z) = σ)
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ)
    (hq : ∀ a, Measurable (Function.uncurry (q a)))
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hmoment : Integrable (fun z : (EuclideanSpace ℝ (Fin 3)) ↦ (1 + ‖z‖) ^ 1) σ)
    (hU : ∀ a, Measurable (fun ξ ↦ U (a, ξ)))
    (hUb : ∀ a, ∃ B, ∀ ξ, ‖U (a, ξ)‖ ≤ B)
    (hV : ∀ a, Continuous (fun ξ ↦ V (a, ξ)))
    (hVc : ∀ a, HasCompactSupport (fun ξ ↦ V (a, ξ)))
    (hleft : Integrable (fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) ↦
      weylFourierOp σ (q p.1) (fun ξ ↦ U (p.1, ξ)) p.2 * star (V p)))
    (hright : Integrable (fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ U p *
      star (weylFourierOp σ (q p.1) (fun ξ ↦ V (p.1, ξ)) p.2))) :
    (∫ p : (ℝ × EuclideanSpace ℝ (Fin 3)), weylFourierOp σ (q p.1) (fun ξ ↦ U (p.1, ξ)) p.2 * star (V p)) =
      -(∫ p : (ℝ × EuclideanSpace ℝ (Fin 3)), U p * star (weylFourierOp σ (q p.1) (fun ξ ↦ V (p.1, ξ)) p.2)) := by
  rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 3))] at hleft hright
  rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 3)), integral_prod _ hleft, integral_prod _ hright,
    ← integral_neg]
  apply integral_congr_ae
  refine .of_forall fun a ↦ ?_
  obtain ⟨B, hB⟩ := hUb a
  have hp := weyl_fourier_op_adjoint (hq a) (hU a) (hV a) (hVc a) hC
    (hgrowth a) hB hmoment
  have hq' : (fun z ξ ↦ (starRingEnd ℂ) (q a (-z) ξ)) = fun z ξ ↦ -q a z ξ :=
    funext fun z ↦ funext fun ξ ↦ hskew a z ξ
  rw [hσ, hq'] at hp
  change (∫ ξ, weylFourierOp σ (q a) (fun ξ ↦ U (a, ξ)) ξ * (starRingEnd ℂ) (V (a, ξ))) =
    -(∫ ξ, U (a, ξ) * (starRingEnd ℂ) (weylFourierOp σ (q a) (fun ξ ↦ V (a, ξ)) ξ))
  rw [hp, ← integral_neg]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  have hs : weylFourierOp σ (fun z η ↦ -q a z η) (fun η ↦ V (a, η)) ξ =
      -weylFourierOp σ (q a) (fun η ↦ V (a, η)) ξ := by
    simp only [weylFourierOp, neg_mul, integral_neg]
  change U (a, ξ) * (starRingEnd ℂ) (weylFourierOp σ (fun z η ↦ -q a z η)
    (fun η ↦ V (a, η)) ξ) = -(U (a, ξ) * (starRingEnd ℂ)
      (weylFourierOp σ (q a) (fun η ↦ V (a, η)) ξ))
  rw [hs, map_neg, mul_neg]

/-- Time differentiation of the multiplier itself contributes only an order-zero
term. The estimate applies before using either carrier equation. -/
theorem exists_lpNorm_adjointLow_time_commutator_le {χ : ℝ → ℝ} {K : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hone : ∀ x, x ≤ K → χ x = 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ : ℝ) (U : FT → ℂ), MemLp U 2 volume →
      let T := fun z : FT ↦
        (deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency z.2)) z.1) • U z
      MemLp T 2 volume ∧ lpNorm T 2 volume ≤ C * |δ| * lpNorm U 2 volume := by
  obtain ⟨C, hC, hb⟩ := exists_abs_timeDerivs_carrierP_le (E := Y) hχ hone hzero
  refine ⟨C, hC, fun h δ U hU ↦ ?_⟩
  let m : FT → ℝ := fun z ↦ deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency z.2)) z.1
  have he (z : FT) : m z =
      deriv χ (carrierScale h δ z.1 * scalarBracketFrequency z.2) *
        (-δ * (carrierScale h δ z.1 * scalarBracketFrequency z.2)) := by
    simp only [m, ← japaneseBracket_adjointAngularFrequency z.2]
    exact deriv_carrierP (hχ.differentiable (by norm_num)) h δ z.1 (adjointAngularFrequency z.2)
  have hm : Measurable m := by
    rw [funext he]
    have ha : Continuous (fun z : FT ↦ carrierScale h δ z.1 * scalarBracketFrequency z.2) := by
      unfold carrierScale scalarBracketFrequency
      fun_prop
    exact ((hχ.deriv' : ContDiff ℝ 1 (deriv χ)).continuous.comp ha).measurable.mul
      (ha.const_mul (-δ)).measurable
  have hb' (z : FT) : ‖m z • U z‖ ≤ (C * |δ|) * ‖U z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [m, carrierP, japaneseBracket_adjointAngularFrequency] using
      (hb h δ z.1 (adjointAngularFrequency z.2)).1
  have hmajor : MemLp (fun z ↦ (C * |δ|) * ‖U z‖) 2 volume := hU.norm.const_mul _
  change MemLp (fun z ↦ m z • U z) 2 volume ∧ _
  refine ⟨hmajor.mono' (hm.aestronglyMeasurable.smul hU.aestronglyMeasurable) (.of_forall hb'), ?_⟩
  refine (lpNorm_mono_real hmajor hb').trans_eq ?_
  change lpNorm ((C * |δ|) • fun z ↦ ‖U z‖) 2 volume = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (abs_nonneg δ)), lpNorm_norm hU.aestronglyMeasurable]

/-- The spatial Fourier transform of a smooth compact spacetime test is square
integrable in time and frequency. -/
theorem memLp_scalarSpatialFourier_test {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    MemLp (scalarSpatialFourier u) 2 volume := by
  have hb := (scalarBracketFrequency_plancherel hu hc).1
  have hm : Continuous (fun z : FT ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hp (z : FT) : 1 ≤ scalarBracketFrequency z.2 := by
    rw [← japaneseBracket_adjointAngularFrequency z.2]
    exact one_le_japaneseBracket _
  have hf : AEStronglyMeasurable (scalarSpatialFourier u) volume := by
    have hm' := hm.measurable.inv.aestronglyMeasurable.smul hb.aestronglyMeasurable
    refine hm'.congr (.of_forall fun z ↦ ?_)
    change (scalarBracketFrequency z.2)⁻¹ •
      (scalarBracketFrequency z.2 • scalarSpatialFourier u z) = scalarSpatialFourier u z
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hp z)).ne', one_smul]
  apply hb.mono hf
  refine .of_forall fun z ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hp z))]
  exact le_mul_of_one_le_left (norm_nonneg _) (hp z)

/-- A bounded moving low multiplier acts contractively on the spatial Fourier
profiles of smooth compact spacetime tests. -/
theorem memLp_adjointLowFourier_test {χ H : ℝ → ℝ} {u : CT → ℂ}
    (hχ : Measurable χ) (hH : Measurable H) (hbounded : ∀ x, |χ x| ≤ 1)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    MemLp (adjointLowFourier χ H u) 2 volume := by
  have hf := memLp_scalarSpatialFourier_test hu hc
  have hb : Continuous (fun z : FT ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hχH := hχ.comp ((hH.comp measurable_fst).mul hb.measurable)
  refine hf.mono (hχH.aestronglyMeasurable.smul hf.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [adjointLowFourier, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbounded _)

/-- The low-projection test in the pairing of Lemma 8.2 has its true time derivative, with the
cutoff differentiated at fixed spatial frequency. -/
@[expose] def adjointLowFourierTime (χ : ℝ → ℝ) (h δ : ℝ) (u : CT → ℂ) (z : FT) : ℂ :=
  adjointLowFourier χ (carrierScale h δ) (scalarTimeDeriv u) z +
    (deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency z.2)) z.1) •
      scalarSpatialFourier u z

/-- Time integration by parts for the pairing of a compact test with the
moving cutoff of a compact test. Choosing the square of the cutoff gives
the time contribution of the localized carrier pairing. -/
theorem integral_scalarSpatialFourier_time_mul_adjointLow_conj_eq_neg
    {χ : ℝ → ℝ} {K h δ : ℝ} {u v : CT → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    (∫ z, scalarSpatialFourier (scalarTimeDeriv v) z *
      star (adjointLowFourier χ (carrierScale h δ) u z)) =
      -(∫ z, scalarSpatialFourier v z * star (adjointLowFourierTime χ h δ u z)) := by
  have hH : Differentiable ℝ (carrierScale h δ) := by
    unfold carrierScale
    fun_prop
  have hdu {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scalarTimeDeriv f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc {f : CT → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (scalarTimeDeriv f) :=
    hf.fderiv_apply ℝ (1, 0)
  have hm := memLp_adjointLowFourier_test hχ.continuous.measurable
    hH.continuous.measurable hbounded hu huc
  have hmt := memLp_adjointLowFourier_test hχ.continuous.measurable
    hH.continuous.measurable hbounded (hdu hu) (hdc huc)
  obtain ⟨_, _, hT⟩ := exists_lpNorm_adjointLow_time_commutator_le (n := n) hχ hone hzero
  have hMt : MemLp (adjointLowFourierTime χ h δ u) 2 volume :=
    hmt.add (hT h δ _ (memLp_scalarSpatialFourier_test hu huc)).1
  refine integral_fourier_time_mul_conj_eq_neg (memLp_scalarSpatialFourier_test hv hvc)
    hm (memLp_scalarSpatialFourier_test (hdu hv) (hdc hvc)) hMt
    (hasDerivAt_scalarSpatialFourier_time hv hvc) ?_
  intro a ξ
  have hx := ((hχ.differentiable (by norm_num)) _).hasDerivAt.comp a
    ((hH a).hasDerivAt.mul_const (scalarBracketFrequency ξ))
  have hx' : deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency ξ)) a = _ :=
    hx.deriv
  simpa only [adjointLowFourierTime, hx'] using
    hasDerivAt_adjointLowFourier (hχ.differentiable (by norm_num)) hH hu huc a ξ

private theorem isCompactSupport_scalarSlice {u : CT → ℂ} (hc : HasCompactSupport u) (a : ℝ) :
    HasCompactSupport (u ∘ scalarSliceMap a) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  apply HasCompactSupport.of_support_subset_isCompact
    (K := e ⁻¹' (Prod.snd '' tsupport u))
    (e.toHomeomorph.isCompact_preimage.mpr (hc.image continuous_snd))
  exact fun y hy ↦ ⟨(a, WithLp.ofLp y), subset_tsupport u hy, rfl⟩

/-- Each spatial Fourier slice of a smooth compact test is continuous. -/
theorem continuous_scalarSpatialFourier_slice {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : ℝ) :
    Continuous (fun ξ : Y ↦ scalarSpatialFourier u (a, ξ)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hs : ContDiff ℝ ∞ (scalarSliceMap (n := n) a) := contDiff_const.prodMk e.contDiff
  let f := (isCompactSupport_scalarSlice hc a).toSchwartzMap (hu.comp hs)
  change Continuous (𝓕 (u ∘ scalarSliceMap a))
  rw [show u ∘ scalarSliceMap a = (f : Y → ℂ) from rfl, ← SchwartzMap.fourier_coe]
  exact (𝓕 f).continuous

/-- At a fixed time with positive scale, the low projection is a continuous
Fourier test with compact frequency support. -/
theorem continuous_hasCompactSupport_adjointLowFourier_slice {χ H : ℝ → ℝ} {u : CT → ℂ}
    {K a : ℝ} (hχ : Continuous χ) (hH : 0 < H a)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Continuous (fun ξ : Y ↦ adjointLowFourier χ H u (a, ξ)) ∧
      HasCompactSupport (fun ξ : Y ↦ adjointLowFourier χ H u (a, ξ)) := by
  have hb : Continuous (scalarBracketFrequency (n := n)) := by
    unfold scalarBracketFrequency
    fun_prop
  constructor
  · have hm : Continuous (fun ξ : Y ↦ χ (H a * scalarBracketFrequency ξ)) :=
      hχ.comp (hb.const_mul (H a))
    exact hm.smul (continuous_scalarSpatialFourier_slice hu hc a)
  ·
    let R := 2 * K / (H a * (2 * Real.pi))
    have hpos : 0 < H a * (2 * Real.pi) := mul_pos hH (by positivity)
    refine HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall (0 : Y) R)
      (isCompact_closedBall _ _) ?_
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    have ha : 2 * K ≤ H a * scalarBracketFrequency ξ := calc
      _ ≤ ‖ξ‖ * (H a * (2 * Real.pi)) := (div_le_iff₀ hpos).1 (le_of_lt (lt_of_not_ge hn))
      _ = H a * ‖adjointAngularFrequency ξ‖ := by
        rw [adjointAngularFrequency_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      _ ≤ _ := by
        rw [← japaneseBracket_adjointAngularFrequency ξ]
        exact mul_le_mul_of_nonneg_left (norm_le_japaneseBracket _) hH.le
    have hz : adjointLowFourier χ H u (a, ξ) = 0 := by
      rw [adjointLowFourier, hzero _ ha, zero_smul]
    exact hξ hz

/-- Exact commutation of the moving low cutoff with the time derivative plus
a spatial Weyl drift. The two errors are the differentiation of the cutoff
and the shift of its symbol inside the spatial integral. -/
theorem adjointLowFourier_transport_commutator
    {σ : Measure (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ}
    {χ : ℝ → ℝ} {h δ a : ℝ} (u : ScalarCoordinates 3 → ℂ) (ξ : EuclideanSpace ℝ (Fin 3))
    (hq : Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) *
      scalarSpatialFourier u (a, ξ - z)) σ)
    (hqm : Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) *
      adjointLowFourier χ (carrierScale h δ) u (a, ξ - z)) σ) :
    let m := fun x : EuclideanSpace ℝ (Fin 3) ↦ χ (carrierScale h δ a * scalarBracketFrequency x)
    let U := fun x : EuclideanSpace ℝ (Fin 3) ↦ scalarSpatialFourier u (a, x)
    adjointLowFourierTime χ h δ u (a, ξ) +
      weylFourierOp σ q (fun x ↦ adjointLowFourier χ (carrierScale h δ) u (a, x)) ξ -
        m ξ • (scalarSpatialFourier (scalarTimeDeriv u) (a, ξ) + weylFourierOp σ q U ξ) =
      (deriv (fun t ↦ χ (carrierScale h δ t * scalarBracketFrequency ξ)) a) • U ξ +
        weylFourierOp σ (adjointMultiplierCommutatorAmplitude q m) U ξ := by
  dsimp only
  let m := fun x : EuclideanSpace ℝ (Fin 3) ↦ χ (carrierScale h δ a * scalarBracketFrequency x)
  let U := fun x : EuclideanSpace ℝ (Fin 3) ↦ scalarSpatialFourier u (a, x)
  have hmul (r : ℝ) (v : ℂ) : (r : ℂ) * v = r • v := by
    rw [Complex.real_smul]
  have hq' := weyl_fourier_commutator_multiplier q m U ξ hq
    (by simpa only [hmul, m, U, adjointLowFourier] using hqm)
  simp only [hmul, m, U] at hq'
  simp only [adjointLowFourierTime, smul_add, adjointLowFourier, ← hq']
  abel

private theorem scalarSpatialFourier_deriv_norm_eq {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (i : Fin n) (a : ℝ) (ξ : Y) :
    ‖scalarSpatialFourier (scalarSpatialDeriv i w) (a, ξ)‖ =
      (2 * Real.pi * |ξ i|) * ‖scalarSpatialFourier w (a, ξ)‖ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let f := (isCompactSupport_scalarSlice hc a).toSchwartzMap
    (hw.comp (contDiff_const.prodMk e.contDiff : ContDiff ℝ ∞ (scalarSliceMap a)))
  let d : Y := EuclideanSpace.single i 1
  let L := (0 : Y →L[ℝ] ℝ).prod e.toContinuousLinearMap
  have hd : L d = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  have hslice (y : Y) : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk e.hasFDerivAt
  have hderiv : ((LineDeriv.lineDerivOp d f : 𝓢(Y, ℂ)) : Y → ℂ) =
      scalarSpatialDeriv i w ∘ scalarSliceMap a := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (w ∘ scalarSliceMap a) y d =
      fderiv ℝ w (scalarSliceMap a y) (scalarSpatialDirection i)
    rw [((hw.differentiable (by simp) _).hasFDerivAt.comp y (hslice y)).fderiv,
      ContinuousLinearMap.comp_apply, hd]
  have ht : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  simp only [scalarSpatialFourier]
  rw [← hderiv, ← SchwartzMap.fourier_coe,
    show w ∘ scalarSliceMap a = (f : Y → ℂ) from rfl, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_lineDerivOp_eq, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul]
  simp only [d, EuclideanSpace.inner_single_right, one_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, starRingEnd_apply, star_trivial, mul_assoc]

/-- A Cartesian derivative of a smooth compact flux maps from spatial (L^2)
to spatial (H^{-1}), in the physical bracket convention of the adjoint test. -/
theorem memLp_inv_scalarBracketFrequency_scalarSpatialDeriv {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (i : Fin n) :
    MemLp (fun z : FT ↦ (scalarBracketFrequency z.2)⁻¹ •
      scalarSpatialFourier (scalarSpatialDeriv i w) z) 2 volume ∧
      lpNorm (fun z : FT ↦ (scalarBracketFrequency z.2)⁻¹ •
        scalarSpatialFourier (scalarSpatialDeriv i w) z) 2 volume ≤
      lpNorm (scalarSpatialFourier w) 2 volume := by
  have hf := memLp_scalarSpatialFourier_test hw hc
  have hd := memLp_scalarSpatialFourier_test
    ((hw.fderiv_right (by simp)).clm_apply (contDiff_const (c := scalarSpatialDirection i)))
    (hc.fderiv_apply ℝ (scalarSpatialDirection i))
  have hb : Continuous (fun z : FT ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hm := hb.measurable.inv.aestronglyMeasurable.smul hd.aestronglyMeasurable
  have hh (z : FT) : ‖(scalarBracketFrequency z.2)⁻¹ •
      scalarSpatialFourier (scalarSpatialDeriv i w) z‖ ≤ ‖scalarSpatialFourier w z‖ := by
    obtain ⟨a, ξ⟩ := z
    have hp : 0 < scalarBracketFrequency ξ := by
      rw [← japaneseBracket_adjointAngularFrequency ξ]
      exact japaneseBracket_pos _
    have hξ : 2 * Real.pi * |ξ i| ≤ scalarBracketFrequency ξ := calc
      _ ≤ 2 * Real.pi * ‖ξ‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (by positivity)
      _ = ‖adjointAngularFrequency ξ‖ := by
        rw [adjointAngularFrequency_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by
        rw [← japaneseBracket_adjointAngularFrequency ξ]
        exact norm_le_japaneseBracket _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      scalarSpatialFourier_deriv_norm_eq hw hc i, ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rwa [inv_mul_eq_div, div_le_one hp])
  exact ⟨hf.mono hm (.of_forall hh), (lpNorm_mono_real hf.norm hh).trans_eq
    (lpNorm_norm hf.aestronglyMeasurable 2)⟩

/-- The Fourier-side transport has the localized skew pairing on real time
and spatial frequency. The two integrals on each side are the time and spatial
parts of the same pairing. This applies to the squared cutoff by taking
`χ` to be the square of the cutoff profile. -/
theorem integral_adjointLowFourier_transport_pair
    {σ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure σ]
    {q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ}
    {χ : ℝ → ℝ} {K h δ C : ℝ} {u v : ScalarCoordinates 3 → ℂ}
    (hh : 0 < h) (hχ : ContDiff ℝ 2 χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ)
    (hq : ∀ a, Measurable (Function.uncurry (q a)))
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hmoment : Integrable (fun z ↦ (1 + ‖z‖) ^ 1) σ)
    (hleft : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      weylFourierOp σ (q p.1) (fun ξ ↦ scalarSpatialFourier v (p.1, ξ)) p.2 *
        star (adjointLowFourier χ (carrierScale h δ) u p)))
    (hright : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      scalarSpatialFourier v p * star (weylFourierOp σ (q p.1)
        (fun ξ ↦ adjointLowFourier χ (carrierScale h δ) u (p.1, ξ)) p.2))) :
    (∫ z, scalarSpatialFourier (scalarTimeDeriv v) z *
      star (adjointLowFourier χ (carrierScale h δ) u z)) +
    (∫ p : ℝ × EuclideanSpace ℝ (Fin 3),
      weylFourierOp σ (q p.1) (fun ξ ↦ scalarSpatialFourier v (p.1, ξ)) p.2 *
        star (adjointLowFourier χ (carrierScale h δ) u p)) =
    -((∫ z, scalarSpatialFourier v z * star (adjointLowFourierTime χ h δ u z)) +
      (∫ p : ℝ × EuclideanSpace ℝ (Fin 3),
        scalarSpatialFourier v p * star (weylFourierOp σ (q p.1)
          (fun ξ ↦ adjointLowFourier χ (carrierScale h δ) u (p.1, ξ)) p.2))) := by
  have hvb (a : ℝ) : ∃ B : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖scalarSpatialFourier v (a, ξ)‖ ≤ B :=
    ⟨∫ y, ‖v (scalarSliceMap a y)‖, fun ξ ↦ Real.norm_fourier_le_integral_norm _ ξ⟩
  have hc (a : ℝ) := continuous_hasCompactSupport_adjointLowFourier_slice hχ.continuous
    (show 0 < carrierScale h δ a from mul_pos hh (Real.exp_pos _)) hzero hu huc
  have hs := integral_weyl_transport_mul_conj_eq_neg
    (U := scalarSpatialFourier v) (V := adjointLowFourier χ (carrierScale h δ) u)
    hC hσ hskew hq hgrowth hmoment
    (fun a ↦ (continuous_scalarSpatialFourier_slice hv hvc a).measurable)
    hvb (fun a ↦ (hc a).1) (fun a ↦ (hc a).2) hleft hright
  rw [integral_scalarSpatialFourier_time_mul_adjointLow_conj_eq_neg hχ hbounded hone hzero
    hu huc hv hvc, hs, neg_add]

end

end NLW

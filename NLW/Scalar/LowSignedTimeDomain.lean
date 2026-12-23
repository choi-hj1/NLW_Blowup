module

public import NLW.Scalar.LowSignedWeylEvolution
public import NLW.Scalar.LowDividedDomainTests
public import NLW.Scalar.PositiveSchwartzDisplacement

import all NLW.Scalar.LowCrossTime
import all NLW.Scalar.PositiveSchwartzDisplacement
import NLW.Scalar.LevelGapStrongDerivative
import NLW.Scalar.AdjointJointSchwartz
import NLW.Scalar.NarrowWindowTime
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighSignedIntegratedCurrent
import all NLW.Scalar.HighCrossSchwartzKernels
import all NLW.Scalar.WeylCommutator
import all NLW.Scalar.WeylPairOrder
import NLW.Scalar.PositivePairingCore
import Mathlib.Tactic.Ring

/-! # Time derivatives in the weighted Fourier domain -/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- Move the output weight to the outgoing covector and the inverse input
weight to the incoming covector in a Weyl amplitude. -/
@[expose] noncomputable def weightedTimeWeylAmplitude (k m : ℕ)
    (q : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  (J (ξ + (1 / 2 : ℝ) • z) ^ k / J (ξ - (1 / 2 : ℝ) • z) ^ (k + m)) • q z ξ

private theorem norm_weightedTimeWeylAmplitude_le (k m : ℕ)
    {q : Space → Space → ℂ} {A : Space → ℝ} {z ξ : Space}
    (hq : ‖q z ξ‖ ≤ A z * J ξ ^ m) :
    ‖weightedTimeWeylAmplitude k m q z ξ‖ ≤ A z * (2 * J z) ^ (k + m) := by
  let y := ξ - (1 / 2 : ℝ) • z
  have he : y + z = ξ + (1 / 2 : ℝ) • z := by dsimp only [y]; module
  have he' : y + (1 / 2 : ℝ) • z = ξ := by dsimp only [y]; abel
  have hj : J (ξ + (1 / 2 : ℝ) • z) ≤ (2 * J z) * J y :=
    he ▸ japaneseBracket_add_le_mul y z
  have hj' : J ξ ≤ (2 * J z) * J y := by
    rw [← he']
    simpa only [Real.rpow_one, abs_one] using
      japaneseBracket_add_smul_rpow_le y z (s := 1 / 2) (by norm_num) 1
  have hA : 0 ≤ A z :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hq) (pow_pos (japaneseBracket_pos ξ) m)
  change ‖(J (ξ + (1 / 2 : ℝ) • z) ^ k / J y ^ (k + m)) • q z ξ‖ ≤ _
  have hquot := div_nonneg (pow_nonneg (japaneseBracket_pos (ξ + (1 / 2 : ℝ) • z)).le k)
    (pow_nonneg (japaneseBracket_pos y).le (k + m))
  rw [norm_smul, Real.norm_of_nonneg hquot]
  apply (mul_le_mul_of_nonneg_left hq hquot).trans
  rw [show (J (ξ + (1 / 2 : ℝ) • z) ^ k / J y ^ (k + m)) *
      (A z * J ξ ^ m) = A z *
        (J (ξ + (1 / 2 : ℝ) • z) ^ k * J ξ ^ m) / J y ^ (k + m) by ring]
  apply (div_le_iff₀ (pow_pos (japaneseBracket_pos y) _)).2
  calc
    _ ≤ A z * (((2 * J z) * J y) ^ k * ((2 * J z) * J y) ^ m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos _).le hj _)
          (pow_le_pow_left₀ (japaneseBracket_pos _).le hj' _)
          (pow_nonneg (japaneseBracket_pos _).le _)
          (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
            (japaneseBracket_pos y).le) _)) hA
    _ = _ := by rw [← pow_add, mul_pow]; ring

private theorem measurable_weightedTimeWeylAmplitude (k m : ℕ)
    {q : Space → Space → ℂ} (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (weightedTimeWeylAmplitude k m q)) := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have h₁ : Continuous (fun p : Space × Space ↦ p.2 + (1 / 2 : ℝ) • p.1) := by fun_prop
  have h₂ : Continuous (fun p : Space × Space ↦ p.2 - (1 / 2 : ℝ) • p.1) := by fun_prop
  exact (((hJ.comp h₁).measurable.pow_const k).div
    ((hJ.comp h₂).measurable.pow_const (k + m))).smul hq

/-- Applying the weighted amplitude to the weighted input gives the weighted output. -/
theorem weylFourierOp_weightedTimeWeylAmplitude (k m : ℕ)
    (μ : Measure Space) (q : Space → Space → ℂ) (u : Space → ℂ) (x : Space) :
    weylFourierOp μ (weightedTimeWeylAmplitude k m q)
        (fun y ↦ J y ^ (k + m) • u y) x =
      J x ^ k • weylFourierOp μ q u x := by
  rw [weylFourierOp, weylFourierOp, ← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  have he₁ : x - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = x := by abel
  have he₂ : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x - z := by module
  change ((J (x - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) ^ k /
    J (x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z) ^ (k + m)) •
      q z (x - (1 / 2 : ℝ) • z)) * (J (x - z) ^ (k + m) • u (x - z)) = _
  rw [he₁, he₂, smul_mul_assoc, mul_smul_comm,
    smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ (japaneseBracket_pos _).ne')]

/-- Fixed-covector time jets with integrable absolute shift moments give a
strong operator derivative from k + m input weights to k output weights. -/
theorem exists_weighted_time_weyl_operators
    {μ : Measure Space} [SFinite μ] (k m : ℕ)
    {q qt qtt : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {a r : ℝ} (hr : 0 < r)
    (hA : Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ)
    (hq : ∀ t, Measurable (Function.uncurry (q t)))
    (hqt : ∀ t, Measurable (Function.uncurry (qt t)))
    (hb : ∀ t, ∀ᵐ z ∂μ, ∀ ξ, ‖q t z ξ‖ ≤ A z * J ξ ^ m)
    (hbt : ∀ t, ∀ᵐ z ∂μ, ∀ ξ, ‖qt t z ξ‖ ≤ A z * J ξ ^ m)
    (hd : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
      HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
      HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t ∧
      ‖qtt t z ξ‖ ≤ A z * J ξ ^ m) :
    ∃ S T : ℝ → Op,
      HasDerivAt S (T a) a ∧
      (∀ t (u : L²), S t u =ᵐ[volume]
        weylFourierOp μ (weightedTimeWeylAmplitude k m (q t)) u) ∧
      (∀ t (u : L²), T t u =ᵐ[volume]
        weylFourierOp μ (weightedTimeWeylAmplitude k m (qt t)) u) := by
  have hbound {b : Space → Space → ℂ}
      (h : ∀ᵐ z ∂μ, ∀ ξ, ‖b z ξ‖ ≤ A z * J ξ ^ m) :
      ∀ᵐ z ∂μ, ∀ ξ, ‖weightedTimeWeylAmplitude k m b z ξ‖ ≤ A z * (2 * J z) ^ (k + m) :=
    h.mono fun z hz ξ ↦ norm_weightedTimeWeylAmplitude_le k m (hz ξ)
  choose S hS _ using fun t ↦ exists_weylFourierOp_clm
    (measurable_weightedTimeWeylAmplitude k m (hq t)) hA (hbound (hb t))
  choose T hT _ using fun t ↦ exists_weylFourierOp_clm
    (measurable_weightedTimeWeylAmplitude k m (hqt t)) hA (hbound (hbt t))
  refine ⟨S, T, ?_, hS, hT⟩
  apply hasDerivAt_weylFourierOp_clm (q := fun t ↦ weightedTimeWeylAmplitude k m (q t))
    (qt := fun t ↦ weightedTimeWeylAmplitude k m (qt t))
    (qtt := fun t ↦ weightedTimeWeylAmplitude k m (qtt t)) hr hA
    (fun t ↦ measurable_weightedTimeWeylAmplitude k m (hq t))
    (measurable_weightedTimeWeylAmplitude k m (hqt a))
    (fun t ↦ hbound (hb t)) (hbound (hbt a)) hS (hT a)
  filter_upwards [hd] with z hz t ht ξ
  obtain ⟨h₁, h₂, h₃⟩ := hz t ht ξ
  let c : ℝ := J (ξ + (1 / 2 : ℝ) • z) ^ k / J (ξ - (1 / 2 : ℝ) • z) ^ (k + m)
  exact ⟨h₁.const_smul c, h₂.const_smul c, norm_weightedTimeWeylAmplitude_le k m h₃⟩

private theorem compactPhysicalAngularFourierSlice_eq_profile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (t : ℝ) (x : Space) :
    compactPhysicalAngularFourierSlice hu hc t x = physicalCarrierAngularProfile u (t, x) := by
  rw [compactPhysicalAngularFourierSlice_apply, physicalCarrierAngularProfile,
    adjointAngularProfile, Pi.smul_apply, Function.comp_apply, Complex.real_smul]
  rfl

private theorem continuous_physicalCarrierAngularProfile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Continuous (physicalCarrierAngularProfile u) := by
  let e : (ℝ × Space) ≃L[ℝ] ScalarCoordinates 3 := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (hc.toSchwartzMap hu)
  have he (t : ℝ) (x : Space) :
      jointSpatialFourier f (t, x) = scalarSpatialFourier u (t, x) := by
    rw [jointSpatialFourier_apply]
    rfl
  change Continuous (fun z : ℝ × Space ↦
    Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
      scalarSpatialFourier u (z.1, (2 * Real.pi)⁻¹ • z.2))
  simp_rw [← he]
  exact (jointSpatialFourier f).continuous.comp
    (continuous_fst.prodMk (continuous_snd.const_smul ((2 * Real.pi : ℝ)⁻¹))) |>.const_smul (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

/-- The projected angular profile of a compact physical test is strongly
differentiable with every polynomial Fourier weight. The derivative includes
the moving carrier cutoff. -/
theorem hasDerivAt_weighted_physicalCarrierAngularProfile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {χ H : ℝ → ℝ} {R : ℝ} (hχ : ContDiff ℝ 2 χ) (hH : ContDiff ℝ 2 H)
    (hpos : ∀ t, 0 < H t) (hR : ∀ s, R < s → χ s = 0) (k : ℕ) :
    let V := fun t (x : Space) ↦ J x ^ k •
      (carrierP χ (H t) x • physicalCarrierAngularProfile u (t, x))
    let Vt := fun t (x : Space) ↦ J x ^ k •
      (carrierP χ (H t) x • physicalCarrierAngularProfile (scalarTimeDeriv u) (t, x) +
        (deriv χ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile u (t, x))
    ∃ (hV : ∀ t, MemLp (V t) 2 volume) (hVt : ∀ t, MemLp (Vt t) 2 volume),
      ∀ t, HasDerivAt (fun s ↦ (hV s).toLp (V s)) ((hVt t).toLp (Vt t)) t := by
  intro V Vt
  have hut : ContDiff ℝ ∞ (scalarTimeDeriv u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hct : HasCompactSupport (scalarTimeDeriv u) := hc.fderiv_apply ℝ (1, 0)
  have hd (x : Space) (t : ℝ) : HasDerivAt (fun s ↦ V s x) (Vt t x) t := by
    have hp := ((hχ.differentiable (by norm_num) (H t * J x)).hasDerivAt).comp t
      ((hH.differentiable (by norm_num) t).hasDerivAt.mul_const (J x))
    have hf := hasDerivAt_compactPhysicalAngularFourierSlice hu hc t x
    simp only [compactPhysicalAngularFourierSlice_eq_profile] at hf
    change HasDerivAt (fun t ↦ physicalCarrierAngularProfile u (t, x))
      (physicalCarrierAngularProfile (scalarTimeDeriv u) (t, x)) t at hf
    simpa only [V, Vt, carrierP, Function.comp_def, add_comm] using
      (hp.fun_smul hf).fun_const_smul (J x ^ k)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have harg : Continuous (fun z : ℝ × Space ↦ H z.1 * J z.2) :=
    (hH.continuous.comp continuous_fst).mul (hJ.comp continuous_snd)
  have hv : Continuous (Function.uncurry V) :=
    ((hJ.comp continuous_snd).pow k).smul
      ((hχ.continuous.comp harg).smul (continuous_physicalCarrierAngularProfile hu hc))
  have hvt : Continuous (Function.uncurry Vt) :=
    ((hJ.comp continuous_snd).pow k).smul
      (((hχ.continuous.comp harg).smul (continuous_physicalCarrierAngularProfile hut hct)).add
        ((((hχ.continuous_deriv (by norm_num)).comp harg).mul
          (((hH.continuous_deriv (by norm_num)).comp continuous_fst).mul
            (hJ.comp continuous_snd))).smul (continuous_physicalCarrierAngularProfile hu hc)))
  have hzero (t : ℝ) (x : Space) (hx : R < H t * J x) : V t x = 0 ∧ Vt t x = 0 := by
    have he : χ =ᶠ[𝓝 (H t * J x)] (fun _ ↦ 0) :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun s hs ↦ hR s hs
    have hχ' : deriv χ (H t * J x) = 0 :=
      ((hasDerivAt_const (H t * J x) (0 : ℝ)).congr_of_eventuallyEq he).deriv
    simp only [V, Vt, carrierP, hR _ hx, hχ', zero_mul, zero_smul, zero_add, smul_zero, and_self]
  have hloc (a : ℝ) :
      ∃ B : ℝ, ∀ t ∈ Icc (a - 1) (a + 1), ∀ x ∉ Metric.closedBall (0 : Space) B,
        V t x = 0 ∧ Vt t x = 0 := by
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (a - 1) (a + 1)).Nonempty from ⟨a, by constructor <;> linarith⟩)
      hH.continuous.continuousOn
    refine ⟨R / H s, fun t ht x hx ↦ hzero t x ?_⟩
    have hx' : R / H s < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    exact ((div_lt_iff₀ (hpos s)).mp hx').trans_le
      ((mul_comm ‖x‖ (H s)).le.trans
        (mul_le_mul (hmin ht) (norm_le_japaneseBracket x) (norm_nonneg _) (hpos t).le))
  have hL (a : ℝ) : MemLp (V a) 2 volume ∧ MemLp (Vt a) 2 volume := by
    obtain ⟨B, hB⟩ := hloc a
    have ha : a ∈ Icc (a - 1) (a + 1) := ⟨by linarith, by linarith⟩
    have hs (f : Space → ℂ) (hf : ∀ x ∉ Metric.closedBall (0 : Space) B, f x = 0) :
        HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        fun x hx ↦ by by_contra hn; exact hx (hf x hn)
    exact ⟨(hv.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (hs (V a) fun x hx ↦ (hB a ha x hx).1),
      (hvt.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (hs (Vt a) fun x hx ↦ (hB a ha x hx).2)⟩
  refine ⟨fun t ↦ (hL t).1, fun t ↦ (hL t).2, fun a ↦ ?_⟩
  obtain ⟨B, hB⟩ := hloc a
  let K := Metric.closedBall (0 : Space) B
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod (isCompact_closedBall (0 : Space) B)).image
    hvt.norm : IsCompact ((fun z ↦ ‖Function.uncurry Vt z‖) '' (Icc (a - 1) (a + 1) ×ˢ K))).bddAbove
  have hCmem : MemLp (K.indicator (fun _ ↦ C)) 2 volume :=
    memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet C
      (Or.inr (isCompact_closedBall (0 : Space) B).measure_ne_top)
  refine hasDerivAt_toLp_of_pointwise (fun t ↦ (hL t).1) zero_lt_one (hL a).2
    (fun x t _ ↦ hd x t) hCmem (fun x t ht ↦ ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  · rw [indicator_of_notMem hx, (hB t ht x hx).2, norm_zero]

/-- Strong differentiation of a moving weighted midpoint operator applied to
a moving Fourier input, with representatives for both terms in the product rule. -/
theorem hasDerivAt_weighted_time_weyl_apply
    {μ : Measure Space} [SFinite μ] {k m : ℕ}
    {q qt : ℝ → Space → Space → ℂ} {S T : ℝ → Op}
    {u ut : ℝ → Space → ℂ} {U : ℝ → L²} {Ut : L²} {a : ℝ}
    (hS : HasDerivAt S (T a) a) (hU : HasDerivAt U Ut a)
    (hrep : ∀ᶠ t in 𝓝 a, ∀ v : L², S t v =ᵐ[volume]
      weylFourierOp μ (weightedTimeWeylAmplitude k m (q t)) v)
    (hrept : ∀ v : L², T a v =ᵐ[volume]
      weylFourierOp μ (weightedTimeWeylAmplitude k m (qt a)) v)
    (hu : ∀ᶠ t in 𝓝 a, Measurable (u t) ∧
      U t =ᵐ[volume] (fun x ↦ J x ^ (k + m) • u t x))
    (hut : Measurable (ut a))
    (hUt : Ut =ᵐ[volume] (fun x ↦ J x ^ (k + m) • ut a x)) :
    HasDerivAt (fun t ↦ S t (U t)) (T a (U a) + S a Ut) a ∧
      (∀ᶠ t in 𝓝 a, S t (U t) =ᵐ[volume]
        (fun x ↦ J x ^ k • weylFourierOp μ (q t) (u t) x)) ∧
      (T a (U a) + S a Ut : L²) =ᵐ[volume]
        (fun x ↦ J x ^ k •
          (weylFourierOp μ (qt a) (u a) x + weylFourierOp μ (q a) (ut a) x)) := by
  have hact {s : Op} {b : Space → Space → ℂ} {v : L²} {f : Space → ℂ}
      (hs : s v =ᵐ[volume] weylFourierOp μ (weightedTimeWeylAmplitude k m b) v)
      (hf : Measurable f) (hv : v =ᵐ[volume] (fun x ↦ J x ^ (k + m) • f x)) :
      s v =ᵐ[volume] (fun x ↦ J x ^ k • weylFourierOp μ b f x) := by
    refine hs.trans ((weylFourierOp_congr_ae (q := weightedTimeWeylAmplitude k m b)
      (Lp.stronglyMeasurable v).measurable
      ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).smul hf) hv).trans ?_)
    exact .of_forall (weylFourierOp_weightedTimeWeylAmplitude k m μ b f)
  let R := ContinuousLinearMap.restrictScalarsL ℂ L² L² ℝ ℝ
  have hs := R.hasFDerivAt.comp_hasDerivAt a hS
  refine ⟨hs.clm_apply hU, ?_, ?_⟩
  · filter_upwards [hrep, hu] with t ht h
    exact hact (ht (U t)) h.1 h.2
  · obtain ⟨hua, hUa⟩ := hu.self_of_nhds
    filter_upwards [Lp.coeFn_add (T a (U a)) (S a Ut), hact (hrept (U a)) hua hUa,
      hact (hrep.self_of_nhds Ut) hut hUt] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, smul_add]

/-- The weighted Weyl product rule uses shift envelopes only on a neighborhood
of each time. The representatives are the actual midpoint integrals. -/
theorem hasDerivAt_weighted_weylFourierOp
    {μ : Measure Space} [SFinite μ] (k m : ℕ)
    {q qt qtt : ℝ → Space → Space → ℂ} {u ut : ℝ → Space → ℂ}
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : ∀ t, Measurable (Function.uncurry (qt t)))
    (hum : ∀ t, Measurable (u t)) (hutm : ∀ t, Measurable (ut t))
    (hjet : ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
      Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ ∧
      ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
        ‖q t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖qt t z ξ‖ ≤ A z * J ξ ^ m ∧
        ‖qtt t z ξ‖ ≤ A z * J ξ ^ m ∧
        HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
        HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t)
    {U Ut : ℝ → L²}
    (hU : ∀ t, U t =ᵐ[volume] (fun x ↦ J x ^ (k + m) • u t x))
    (hUt : ∀ t, Ut t =ᵐ[volume] (fun x ↦ J x ^ (k + m) • ut t x))
    (hdu : ∀ t, HasDerivAt U (Ut t) t) :
    ∃ V Vt : ℝ → L²,
      (∀ t, V t =ᵐ[volume] (fun x ↦ J x ^ k • weylFourierOp μ (q t) (u t) x)) ∧
      (∀ t, Vt t =ᵐ[volume] (fun x ↦ J x ^ k •
        (weylFourierOp μ (qt t) (u t) x + weylFourierOp μ (q t) (ut t) x))) ∧
      ∀ t, HasDerivAt V (Vt t) t := by
  classical
  let F (t : ℝ) (x : Space) := J x ^ k • weylFourierOp μ (q t) (u t) x
  let G (t : ℝ) (x : Space) := J x ^ k •
    (weylFourierOp μ (qt t) (u t) x + weylFourierOp μ (q t) (ut t) x)
  have hlocal (a : ℝ) : ∃ V : ℝ → L², ∃ Vt : L², HasDerivAt V Vt a ∧
      (∀ᶠ t in 𝓝 a, V t =ᵐ[volume] F t) ∧ Vt =ᵐ[volume] G a := by
    obtain ⟨r, hr, A, hA, hj⟩ := hjet a
    let I := Metric.ball a r
    let cut (f : ℝ → Space → Space → ℂ) (t : ℝ) :=
      if t ∈ I then f t else 0
    have hcut (f : ℝ → Space → Space → ℂ) {t : ℝ} (ht : t ∈ I) :
        cut f t = f t := ite_eq_left ht
    have hcut₀ (f : ℝ → Space → Space → ℂ) {t : ℝ} (ht : t ∉ I) :
        cut f t = 0 := ite_eq_right ht
    have hm {f : ℝ → Space → Space → ℂ}
        (hf : ∀ t, Measurable (Function.uncurry (f t))) (t : ℝ) :
        Measurable (Function.uncurry (cut f t)) := by
      by_cases ht : t ∈ I
      · rw [hcut f ht]
        exact hf t
      · rw [hcut₀ f ht]
        exact measurable_const
    have hb {f : ℝ → Space → Space → ℂ}
        (hf : ∀ᵐ z ∂μ, ∀ t ∈ I, ∀ ξ, ‖f t z ξ‖ ≤ A z * J ξ ^ m) (t : ℝ) :
        ∀ᵐ z ∂μ, ∀ ξ, ‖cut f t z ξ‖ ≤ A z * J ξ ^ m := by
      filter_upwards [hf] with z hz ξ
      by_cases ht : t ∈ I
      · rw [hcut f ht]
        exact hz t ht ξ
      · simpa only [hcut₀ f ht, Pi.zero_apply, norm_zero] using
          (norm_nonneg _).trans (hz a (Metric.mem_ball_self hr) ξ)
    have hd {f ft : ℝ → Space → Space → ℂ} {z ξ : Space} {t : ℝ} (ht : t ∈ I)
        (hf : HasDerivAt (fun s ↦ f s z ξ) (ft t z ξ) t) :
        HasDerivAt (fun s ↦ cut f s z ξ) (cut ft t z ξ) t := by
      rw [hcut ft ht]
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      rw [hcut f hs]
    obtain ⟨S, T, hS, hrep, hrept⟩ :=
      exists_weighted_time_weyl_operators (μ := μ) k m (q := cut q) (qt := cut qt)
        (qtt := cut qtt) hr hA (hm hqm) (hm hqtm)
        (hb (hj.mono fun z hz t ht ξ ↦ (hz t ht ξ).1))
        (hb (hj.mono fun z hz t ht ξ ↦ (hz t ht ξ).2.1))
        (hj.mono fun z hz t ht ξ ↦ by
          obtain ⟨_, _, h₁, h₂, h₃⟩ := hz t ht ξ
          exact ⟨hd ht h₂, hd ht h₃, by rw [hcut qtt ht]; exact h₁⟩)
    have hrep' : ∀ᶠ t in 𝓝 a, ∀ v : L², S t v =ᵐ[volume]
        weylFourierOp μ (weightedTimeWeylAmplitude k m (q t)) v := by
      filter_upwards [Metric.ball_mem_nhds a hr] with t ht v
      simpa only [hcut q ht] using hrep t v
    have hrept' (v : L²) : T a v =ᵐ[volume]
        weylFourierOp μ (weightedTimeWeylAmplitude k m (qt a)) v := by
      simpa only [hcut qt (Metric.mem_ball_self hr : a ∈ I)] using hrept a v
    exact ⟨fun t ↦ S t (U t), T a (U a) + S a (Ut a),
      hasDerivAt_weighted_time_weyl_apply hS (hdu a) hrep' hrept'
        (.of_forall fun t ↦ ⟨hum t, hU t⟩) (hutm a) (hUt a)⟩
  choose W Wt hd hW hWt using hlocal
  let V (t : ℝ) := W t t
  refine ⟨V, Wt, fun t ↦ (hW t).self_of_nhds, hWt, fun t ↦ ?_⟩
  apply (hd t).congr_of_eventuallyEq
  filter_upwards [hW t] with s hs
  exact Lp.ext (((hW s).self_of_nhds).trans hs.symm)

private theorem measurable_weylFourierOp_timeDomain
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ} {u : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hu : Measurable u) :
    Measurable (weylFourierOp μ q u) := by
  have hp : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_snd.fun_const_smul _))
  have hK := (hq.comp hp).mul (hu.comp (measurable_fst.sub measurable_snd))
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

/-- A weighted representative gives membership of the underlying slice in the
order-one Weyl domain. -/
theorem mem_lowWeylFourierDomain_of_weighted_rep {f : Space → ℂ} {U V : L²}
    (hU : U =ᵐ[volume] f) (hV : V =ᵐ[volume] (fun x ↦ J x • f x)) :
    U ∈ lowWeylFourierDomain := by
  rw [mem_lowWeylFourierDomain_iff]
  exact (Lp.memLp V).ae_eq (hV.trans (hU.symm.mono fun x hx ↦ congrArg (J x • ·) hx))

/-- The actual low signed field satisfies the strong time product rule and
belongs to the order-one Fourier domain under local symbol-jet bounds for
the dispersion and frame. The dispersion costs one input weight and the
frame preserves the output weight. -/
theorem hasDerivAt_lowSignedWeylPhysicalField_of_shift_jets
    {p : ℕ} {P g χ χ₀ θ H : ℝ → ℝ} {b : Fin 3 → ScalarCoordinates 3 → ℝ}
    {c δ R : ℝ} {w : ScalarCoordinates 3 → ℂ}
    {lam : ℝ → Space → Space → ℝ} {ext : ℝ → Space → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ t, 0 < H t) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hχ₀ : ContDiff ℝ 2 χ₀) (hR : ∀ s, R < s → χ₀ s = 0)
    (i : Fin 2) :
    let hPc := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
    let μ := highSignedShiftMeasure
    let L := fun t ↦ highSignedShiftAmplitude (fun x ↦ (ext t x : ℂ))
      (fun y x ↦ ((lam t y x - ext t x : ℝ) : ℂ))
    let Q := fun (j : Fin 2) t ↦ lowSignedWeylFrameAmplitude p hPc hgc χ
      (θ t) (H t) (lam t) (ext t) i j
    let dt := fun (f : ℝ → Space → Space → ℂ) t z x ↦ deriv (fun s ↦ f s z x) t
    (∀ (f : ℝ → Space → Space → ℂ) (m : ℕ),
      (f = L ∧ m = 1) ∨ (f ∈ Set.range Q ∧ m = 0) →
      (∀ t, Measurable (Function.uncurry (f t)) ∧ Measurable (Function.uncurry (dt f t))) ∧
      (∀ k ≤ 1, ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
        Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ ∧
        ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
          ‖f t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖dt f t z ξ‖ ≤ A z * J ξ ^ m ∧
          ‖dt (dt f) t z ξ‖ ≤ A z * J ξ ^ m ∧
          DifferentiableAt ℝ (fun s ↦ f s z ξ) t ∧
          DifferentiableAt ℝ (fun s ↦ dt f s z ξ) t)) →
    let uv := physicalCarrierAmplitudes p P g H θ b c δ w
    let U := fun s t x ↦ carrierP χ₀ (H t) x • physicalCarrierAngularProfile s (t, x)
    let Ut := fun s t x ↦ U (scalarTimeDeriv s) t x +
      (deriv χ₀ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile s (t, x)
    let u := fun y ↦ (uv y).1
    let v := fun y ↦ (uv y).2
    let Z : Fin 2 → ℝ → Space → ℂ := ![fun t ↦ weylFourierOp μ (L t) (U u t), U v]
    let Zt : Fin 2 → ℝ → Space → ℂ := ![fun t x ↦
      weylFourierOp μ (dt L t) (U u t) x + weylFourierOp μ (L t) (Ut u t) x, Ut v]
    ∃ Y Yt : ℝ → L²,
      Continuous Y ∧
      (∀ t, Y t ∈ lowWeylFourierDomain ∧ Yt t ∈ lowWeylFourierDomain) ∧
      (∀ t, Y t =ᵐ[volume] lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t) ∧
      (∀ t, Yt t =ᵐ[volume] (fun x ↦ ∑ j,
        (weylFourierOp μ (dt (Q j) t) (Z j t) x + weylFourierOp μ (Q j t) (Zt j t) x))) ∧
      ∀ t, HasDerivAt Y (Yt t) t := by
  intro hPc hgc μ L Q dt hj uv U Ut u v Z Zt
  let _ : SFinite μ := inferInstanceAs (SFinite highSignedShiftMeasure)
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH
      (fun t ↦ (hpos t).ne') hθ hb hw
  have huc : HasCompactSupport u := hwc.of_isClosed_subset isClosed_closure hus
  have hvc : HasCompactSupport v := hwc.of_isClosed_subset isClosed_closure hvs
  have hproj {s : ScalarCoordinates 3 → ℂ}
      (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s) (k : ℕ) :
      ∃ V Vt : ℝ → L²,
        (∀ t, V t =ᵐ[volume] (fun x ↦ J x ^ k • U s t x)) ∧
        (∀ t, Vt t =ᵐ[volume] (fun x ↦ J x ^ k • Ut s t x)) ∧
        (∀ t, HasDerivAt V (Vt t) t) := by
    obtain ⟨h, ht, hd⟩ := hasDerivAt_weighted_physicalCarrierAngularProfile hs hsc
      hχ₀ (hH.of_le (by simp)) hpos hR k
    exact ⟨fun t ↦ (h t).toLp _, fun t ↦ (ht t).toLp _, fun t ↦ (h t).coeFn_toLp,
      fun t ↦ (ht t).coeFn_toLp, hd⟩
  have hm {s : ScalarCoordinates 3 → ℂ}
      (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s) (t : ℝ) :
      Measurable (U s t) ∧ Measurable (Ut s t) := by
    have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
    have ha : Continuous (fun x : Space ↦ H t * J x) := hJ.const_mul _
    have hc := hχ₀.continuous.comp ha
    have hpair : Continuous (fun x : Space ↦ (t, x)) := continuous_const.prodMk continuous_id
    have hs' := (continuous_physicalCarrierAngularProfile hs hsc).comp hpair
    have hst := (hs.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply
      (contDiff_const (c := ((1, 0) : ScalarCoordinates 3)))
    have hst' := (continuous_physicalCarrierAngularProfile hst (hsc.fderiv_apply ℝ (1, 0))).comp hpair
    exact ⟨(hc.smul hs').measurable,
      ((hc.smul hst').add ((((hχ₀.continuous_deriv (by norm_num)).comp ha).mul
        (hJ.const_mul (deriv H t))).smul hs')).measurable⟩
  have hmid (k m : ℕ) (hk : k ≤ 1) (f : ℝ → Space → Space → ℂ)
      (hf : (f = L ∧ m = 1) ∨ (f ∈ Set.range Q ∧ m = 0))
      {s st : ℝ → Space → ℂ} (hsm : ∀ t, Measurable (s t)) (hstm : ∀ t, Measurable (st t))
      {V Vt : ℝ → L²}
      (hV : ∀ t, V t =ᵐ[volume] (fun x ↦ J x ^ (k + m) • s t x))
      (hVt : ∀ t, Vt t =ᵐ[volume] (fun x ↦ J x ^ (k + m) • st t x))
      (hd : ∀ t, HasDerivAt V (Vt t) t) :
      ∃ W Wt : ℝ → L²,
        (∀ t, W t =ᵐ[volume] (fun x ↦ J x ^ k • weylFourierOp μ (f t) (s t) x)) ∧
        (∀ t, Wt t =ᵐ[volume] (fun x ↦ J x ^ k •
          (weylFourierOp μ (dt f t) (s t) x + weylFourierOp μ (f t) (st t) x))) ∧
        ∀ t, HasDerivAt W (Wt t) t := by
    obtain ⟨hfm, hfj⟩ := hj f m hf
    apply hasDerivAt_weighted_weylFourierOp k m (q := f) (qt := dt f) (qtt := dt (dt f))
      (fun t ↦ (hfm t).1) (fun t ↦ (hfm t).2) hsm hstm _ hV hVt hd
    intro a
    obtain ⟨r, hr, A, hA, hB⟩ := hfj k hk a
    exact ⟨r, hr, A, hA, hB.mono fun z hz t ht ξ ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hz t ht ξ
      exact ⟨h₁, h₂, h₃, h₄.hasDerivAt, h₅.hasDerivAt⟩⟩
  have hZm (j : Fin 2) (t : ℝ) : Measurable (Z j t) ∧ Measurable (Zt j t) := by
    obtain ⟨hL, _⟩ := hj L 1 (Or.inl ⟨rfl, rfl⟩)
    fin_cases j
    · exact ⟨measurable_weylFourierOp_timeDomain (hL t).1 (hm hu huc t).1,
        (measurable_weylFourierOp_timeDomain (hL t).2 (hm hu huc t).1).add
          (measurable_weylFourierOp_timeDomain (hL t).1 (hm hu huc t).2)⟩
    · exact hm hv hvc t
  have hZ (k : ℕ) (hk : k ≤ 1) (j : Fin 2) :
      ∃ V Vt : ℝ → L²,
        (∀ t, V t =ᵐ[volume] (fun x ↦ J x ^ k • Z j t x)) ∧
        (∀ t, Vt t =ᵐ[volume] (fun x ↦ J x ^ k • Zt j t x)) ∧
        ∀ t, HasDerivAt V (Vt t) t := by
    fin_cases j
    · obtain ⟨V, Vt, hV, hVt, hdV⟩ := hproj hu huc (k + 1)
      exact hmid k 1 hk L (Or.inl ⟨rfl, rfl⟩)
        (fun t ↦ (hm hu huc t).1) (fun t ↦ (hm hu huc t).2) hV hVt hdV
    · exact hproj hv hvc k
  have hY (k : ℕ) (hk : k ≤ 1) :
      ∃ Y Yt : ℝ → L²,
        (∀ t, Y t =ᵐ[volume] (fun x ↦ J x ^ k • lowSignedWeylPhysicalField p
          hPc hgc χ χ₀ θ H b c δ w lam ext i t x)) ∧
        (∀ t, Yt t =ᵐ[volume] (fun x ↦ J x ^ k • ∑ j,
          (weylFourierOp μ (dt (Q j) t) (Z j t) x + weylFourierOp μ (Q j t) (Zt j t) x))) ∧
        ∀ t, HasDerivAt Y (Yt t) t := by
    have hrow (j : Fin 2) :
        ∃ W Wt : ℝ → L²,
          (∀ t, W t =ᵐ[volume] (fun x ↦ J x ^ k • weylFourierOp μ (Q j t) (Z j t) x)) ∧
          (∀ t, Wt t =ᵐ[volume] (fun x ↦ J x ^ k •
            (weylFourierOp μ (dt (Q j) t) (Z j t) x + weylFourierOp μ (Q j t) (Zt j t) x))) ∧
          ∀ t, HasDerivAt W (Wt t) t := by
      obtain ⟨V, Vt, hv₁, hv₂, hv₃⟩ := hZ k hk j
      exact hmid k 0 hk (Q j) (Or.inr ⟨⟨j, rfl⟩, rfl⟩)
        (fun t ↦ (hZm j t).1) (fun t ↦ (hZm j t).2) hv₁ hv₂ hv₃
    obtain ⟨W₀, Wt₀, h₀, ht₀, hd₀⟩ := hrow 0
    obtain ⟨W₁, Wt₁, h₁, ht₁, hd₁⟩ := hrow 1
    refine ⟨fun t ↦ W₀ t + W₁ t, fun t ↦ Wt₀ t + Wt₁ t, ?_, ?_,
      fun t ↦ (hd₀ t).add (hd₁ t)⟩
    · intro t
      filter_upwards [Lp.coeFn_add (W₀ t) (W₁ t), h₀ t, h₁ t] with x he h₀x h₁x
      change _ = J x ^ k • ∑ j, weylFourierOp μ (Q j t) (Z j t) x
      rw [he, Pi.add_apply, h₀x, h₁x, Fin.sum_univ_two, smul_add]
    · intro t
      filter_upwards [Lp.coeFn_add (Wt₀ t) (Wt₁ t), ht₀ t, ht₁ t] with x he h₀x h₁x
      rw [he, Pi.add_apply, h₀x, h₁x, Fin.sum_univ_two, ← smul_add]
  obtain ⟨Y, Yt, hY₀, hYt, hd⟩ := hY 0 (by decide)
  obtain ⟨W, Wt, hW, hWt, _⟩ := hY 1 (by decide)
  have hY₀' (t : ℝ) : Y t =ᵐ[volume]
      lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t := by
    simpa only [pow_zero, one_smul] using hY₀ t
  have hdom (t : ℝ) : Y t ∈ lowWeylFourierDomain := by
    apply mem_lowWeylFourierDomain_of_weighted_rep (hY₀' t)
    simpa only [pow_one] using hW t
  have hdomt (t : ℝ) : Yt t ∈ lowWeylFourierDomain := by
    apply mem_lowWeylFourierDomain_of_weighted_rep
      (show Yt t =ᵐ[volume] (fun x ↦ ∑ j,
        (weylFourierOp μ (dt (Q j) t) (Z j t) x + weylFourierOp μ (Q j t) (Zt j t) x)) by
          simpa only [pow_zero, one_smul] using hYt t)
    simpa only [pow_one] using hWt t
  exact ⟨Y, Yt, continuous_iff_continuousAt.mpr (fun t ↦ (hd t).continuousAt),
    fun t ↦ ⟨hdom t, hdomt t⟩, hY₀', fun t ↦ by simpa only [pow_zero, one_smul] using hYt t, hd⟩

/-- The time derivative of the signed shift amplitude differentiates the
exterior multiplier and the compact spatial Fourier transform separately. -/
theorem hasDerivAt_highSignedShiftAmplitude_time {K : Set Space} (hK : IsCompact K)
    {f ft : ℝ → Space → Space → ℂ} {e et : ℝ → Space → ℂ} {a : ℝ}
    (hf : ∀ ξ, ContDiff ℝ 1 (fun p : ℝ × Space ↦ f p.1 p.2 ξ))
    (hs : ∀ t y ξ, y ∉ K → f t y ξ = 0)
    (hft : ∀ y ξ, HasDerivAt (fun t ↦ f t y ξ) (ft a y ξ) a)
    (het : ∀ ξ, HasDerivAt (fun t ↦ e t ξ) (et a ξ) a) (z ξ : Space) :
    HasDerivAt (fun t ↦ highSignedShiftAmplitude (e t) (f t) z ξ)
      (highSignedShiftAmplitude (et a) (ft a) z ξ) a := by
  by_cases hz : z = 0
  · subst z
    simpa [highSignedShiftAmplitude, signedAtomShiftAmplitude, japaneseBracket] using het ξ
  · simpa only [highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_eq_right hz,
      Pi.smul_apply, windowSpatialFourier] using
      (hasDerivAt_compact_spatial_fourier_time hK (f := fun t y ↦ f t y ξ) (hf ξ)
        (fun t y hy ↦ hs t y ξ hy) (fun y ↦ hft y ξ) ((2 * Real.pi : ℝ)⁻¹ • z)).fun_const_smul
          (J z ^ (12 : ℕ))

/-- Twelve spatial derivatives of the compact perturbation control its
polynomially normalized Fourier density, with the same covector order as
the exterior multiplier. -/
theorem exists_norm_highSignedShiftAmplitude_le_of_spatial_jets {K : Set Space}
    (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ {f : Space → Space → ℂ} {e : Space → ℂ} {C : ℝ} (m : ℕ),
      0 ≤ C →
      (∀ ξ, ContDiff ℝ 12 (fun y ↦ f y ξ) ∧ tsupport (fun y ↦ f y ξ) ⊆ K ∧
        ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ f x ξ) y‖ ≤ C * J ξ ^ m) →
      (∀ ξ, ‖e ξ‖ ≤ C * J ξ ^ m) →
      ∀ z ξ, ‖highSignedShiftAmplitude e f z ξ‖ ≤ (D * C) * J ξ ^ m := by
  let B := (2 * Real.pi) ^ (12 : ℕ) * signedFourierConstant K
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg Real.two_pi_pos.le _) (signedFourierConstant_nonneg K)
  refine ⟨1 + B, by linarith, ?_⟩
  intro f e C m hC hf he z ξ
  have hpos : 0 ≤ C * J ξ ^ m := mul_nonneg hC (pow_nonneg (japaneseBracket_pos ξ).le _)
  rw [mul_assoc]
  by_cases hz : z = 0
  · subst z
    have hzero : highSignedShiftAmplitude e f 0 ξ = e ξ := by
      simp [highSignedShiftAmplitude, signedAtomShiftAmplitude, japaneseBracket]
    rw [hzero]
    exact (he ξ).trans (le_mul_of_one_le_left hpos (le_add_of_nonneg_right hB))
  · obtain ⟨hf₁, hf₂, hf₃⟩ := hf ξ
    simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_eq_right hz,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _),
      windowSpatialFourier]
    exact (signedShiftWeight_fourier_bound z (norm_signed_fourier_le hK hf₁ hf₂ hf₃)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos)

/-- On a Schwartz Fourier slice the low order-zero frame commutator has the
exact first bracket and quadratic midpoint remainder. -/
theorem low_signed_weyl_commutator_expansion_schwartz
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d q : Space → Space → ℂ} (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 0)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (f : 𝓢(Space, ℂ)) (x : Space) :
    weylFourierOp μ d (weylFourierOp ν q f) x -
      weylFourierOp ν q (weylFourierOp μ d f) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude d q p y / Complex.I) f x +
        weylCommutatorRemainder μ ν d q f x :=
  weyl_fourier_commutator_expansion_schwartz hd (signedOrderZeroAsOne hq)
    (integrable_signed_order_one_moment hμ) (integrable_signed_order_one_moment hν) f x

/-- Upper Fourier truncation converges in each weighted slice norm in which
the input has finite norm. The cutoff equals one near zero frequency. -/
theorem tendsto_lpNorm_weighted_upper_cutoff
    {χ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hm : Measurable χ)
    (hb : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ : ∀ t ≤ a, χ t = 1)
    {u : Space → ℂ} (k : ℕ) (hu : MemLp (fun x ↦ J x ^ k • u x) 2 volume) :
    Tendsto (fun R : ℝ ↦ lpNorm (fun x ↦ J x ^ k •
      (carrierP χ R⁻¹ x • u x - u x)) 2 volume) atTop (𝓝 0) := by
  have h := tendsto_lpNorm_upper_cutoff_sub ha hm hb hχ (measurable_id (α := Space)) hu
  refine h.congr fun R ↦ congrArg (fun f : Space → ℂ ↦ lpNorm f 2 volume) ?_
  funext x
  rw [id_eq, smul_sub, smul_comm (J x ^ k)]

/-- Time derivatives through order two of a smooth symbol and its exterior
give locally bounded time jets of the signed Fourier amplitude. The input
bounds are on the time and spatial derivatives of the physical symbol. -/
theorem highSignedShiftAmplitude_time_jets_of_symbol
    {K : Set Space} (hK : IsCompact K) {f : ℝ × Space × Space → ℂ} {e : ℝ × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hs : ∀ t y ξ, y ∉ K → f (t, y, ξ) = 0) (m : ℕ) :
    let ft := fun x ↦ fderiv ℝ f x (1, 0, 0)
    let ftt := fun x ↦ fderiv ℝ ft x (1, 0, 0)
    let et := fun x ↦ fderiv ℝ e x (1, 0)
    let ett := fun x ↦ fderiv ℝ et x (1, 0)
    let q := fun t ↦ highSignedShiftAmplitude (fun x ↦ e (t, x)) (fun y x ↦ f (t, y, x))
    let qt := fun t z x ↦ deriv (fun s ↦ q s z x) t
    (∀ a, ∃ r > 0, ∃ C ≥ 0, ∀ t ∈ Metric.ball a r, ∀ ξ,
      (∀ F ∈ ({f, ft, ftt} : Set (ℝ × Space × Space → ℂ)),
        ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ F (t, x, ξ)) y‖ ≤ C * J ξ ^ m) ∧
      (∀ E ∈ ({e, et, ett} : Set (ℝ × Space → ℂ)), ‖E (t, ξ)‖ ≤ C * J ξ ^ m)) →
    (∀ t, Measurable (Function.uncurry (q t)) ∧ Measurable (Function.uncurry (qt t))) ∧
    (∀ k, k + m ≤ 7 → ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
      Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) highSignedShiftMeasure ∧
      ∀ᵐ z ∂highSignedShiftMeasure, ∀ t ∈ Metric.ball a r, ∀ ξ,
        ‖q t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖qt t z ξ‖ ≤ A z * J ξ ^ m ∧
        ‖deriv (fun s ↦ qt s z ξ) t‖ ≤ A z * J ξ ^ m ∧
        DifferentiableAt ℝ (fun s ↦ q s z ξ) t ∧
        DifferentiableAt ℝ (fun s ↦ qt s z ξ) t) := by
  intro ft ftt et ett q qt hC
  let F (G : ℝ × Space × Space → ℂ) (t : ℝ) (y ξ : Space) := G (t, y, ξ)
  let E (G : ℝ × Space → ℂ) (t : ℝ) (ξ : Space) := G (t, ξ)
  let Q (G : ℝ × Space × Space → ℂ) (B : ℝ × Space → ℂ) (t : ℝ) :=
    highSignedShiftAmplitude (E B t) (F G t)
  have hdiff (G : ℝ × Space × Space → ℂ) (hG : ContDiff ℝ ∞ G) (t : ℝ) (y ξ : Space) :
      HasDerivAt (fun s ↦ F G s y ξ) (fderiv ℝ G (t, y, ξ) (1, 0, 0)) t :=
    (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (y, ξ)))
  have hed (B : ℝ × Space → ℂ) (hB : ContDiff ℝ ∞ B) (t : ℝ) (ξ : Space) :
      HasDerivAt (fun s ↦ E B s ξ) (fderiv ℝ B (t, ξ) (1, 0)) t :=
    (hB.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t ξ))
  have hft : ContDiff ℝ ∞ ft := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hftt : ContDiff ℝ ∞ ftt := (hft.fderiv_right (by simp)).clm_apply contDiff_const
  have het : ContDiff ℝ ∞ et := (he.fderiv_right (by simp)).clm_apply contDiff_const
  have hett : ContDiff ℝ ∞ ett := (het.fderiv_right (by simp)).clm_apply contDiff_const
  have hzero {G : ℝ × Space × Space → ℂ} (hG : ContDiff ℝ ∞ G)
      (hG₀ : ∀ t y ξ, y ∉ K → F G t y ξ = 0) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      fderiv ℝ G (t, y, ξ) (1, 0, 0) = 0 := by
    exact (hdiff G hG t y ξ).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ hG₀ s y ξ hy))
  have hft₀ : ∀ t y ξ, y ∉ K → F ft t y ξ = 0 := hzero hf hs
  have hftt₀ : ∀ t y ξ, y ∉ K → F ftt t y ξ = 0 := hzero hft hft₀
  have hQd {G : ℝ × Space × Space → ℂ} {B : ℝ × Space → ℂ}
      (hG : ContDiff ℝ ∞ G) (hB : ContDiff ℝ ∞ B)
      (hG₀ : ∀ t y ξ, y ∉ K → F G t y ξ = 0) (t : ℝ) (z ξ : Space) :
      HasDerivAt (fun s ↦ Q G B s z ξ)
        (Q (fun x ↦ fderiv ℝ G x (1, 0, 0)) (fun x ↦ fderiv ℝ B x (1, 0)) t z ξ) t := by
    apply hasDerivAt_highSignedShiftAmplitude_time hK _ hG₀
      (fun y ξ ↦ hdiff G hG t y ξ) (hed B hB t) z ξ
    intro ξ
    exact (hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hd₁ (t : ℝ) (z ξ : Space) : HasDerivAt (fun s ↦ q s z ξ) (Q ft et t z ξ) t :=
    hQd hf he hs t z ξ
  have hd₂ (t : ℝ) (z ξ : Space) :
      HasDerivAt (fun s ↦ Q ft et s z ξ) (Q ftt ett t z ξ) t :=
    hQd hft het hft₀ t z ξ
  have hqt : qt = Q ft et := funext fun t ↦ funext fun z ↦ funext fun ξ ↦ (hd₁ t z ξ).deriv
  have hm {G : ℝ × Space × Space → ℂ} {B : ℝ × Space → ℂ}
      (hG : ContDiff ℝ ∞ G) (hB : ContDiff ℝ ∞ B) (t : ℝ) :
      Measurable (Function.uncurry (Q G B t)) :=
    measurable_highSignedShiftAmplitude
      (hG.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      (hB.continuous.measurable.comp (measurable_const.prodMk measurable_id))
  refine ⟨fun t ↦ ⟨hm hf he t, by simpa only [hqt] using hm hft het t⟩, fun k hk a ↦ ?_⟩
  obtain ⟨r, hr, C, hC₀, hb⟩ := hC a
  obtain ⟨D, _, hDq⟩ := exists_norm_highSignedShiftAmplitude_le_of_spatial_jets hK
  have hbound {G : ℝ × Space × Space → ℂ} {B : ℝ × Space → ℂ}
      (hG : ContDiff ℝ ∞ G) (hG₀ : ∀ t y ξ, y ∉ K → F G t y ξ = 0)
      (hGm : G ∈ ({f, ft, ftt} : Set (ℝ × Space × Space → ℂ)))
      (hBm : B ∈ ({e, et, ett} : Set (ℝ × Space → ℂ))) (t : ℝ) (ht : t ∈ Metric.ball a r) :
      ∀ z ξ, ‖Q G B t z ξ‖ ≤ D * C * J ξ ^ m :=
    hDq m hC₀ (fun ξ ↦ ⟨(hG.of_le (by simp : (12 : ℕ∞ω) ≤ ∞)).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)),
      closure_minimal (fun y hy ↦ by by_contra hn; exact hy (hG₀ t y ξ hn)) hK.isClosed,
      (hb t ht ξ).1 G hGm⟩) (fun ξ ↦ (hb t ht ξ).2 B hBm)
  refine ⟨r, hr, fun _ ↦ D * C, (integrable_cross_shift_moment hk
    integrable_high_signed_cross_shift_seven).const_mul _, .of_forall fun z t ht ξ ↦ ?_⟩
  rw [hqt, (hd₂ t z ξ).deriv]
  exact ⟨hbound (B := e) hf hs (by simp) (by simp) t ht z ξ,
    hbound (B := et) hft hft₀ (by simp) (by simp) t ht z ξ,
    hbound (B := ett) hftt hftt₀ (by simp) (by simp) t ht z ξ,
    (hd₁ t z ξ).differentiableAt, (hd₂ t z ξ).differentiableAt⟩

private theorem order_one_comp_and_taylor_of_bounded {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q d : Space → Space → ℂ} {v : Space → ℂ} {C : ℝ}
    (hq : WeylAmplitudeBounds q 1) (hd : WeylAmplitudeBounds d 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ C) (x : Space) :
    (weylFourierOp μ q (weylFourierOp ν d v) x =
      weylPairIntegral μ ν (weylPairTaylorAmplitude q d) v x +
        weylPairIntegral μ ν (weylPairRemainderAmplitude q d) v x) ∧
    Integrable (fun p : Space × Space ↦ weylPairTaylorAmplitude q d p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (μ.prod ν) := by
  have hone : (1 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num [Set.mem_Icc]
  have hm : (1 : ℝ) + 1 - 2 = 0 := by norm_num
  have hμ' : Integrable (weylPairMoment 0 (1 + 1 - 2)) μ := hm.symm ▸ hμ
  have hν' : Integrable (weylPairMoment 0 (1 + 1 - 2)) ν := hm.symm ▸ hν
  have hc := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hc' := nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)
  have hq' := amplitude_polynomial_growth hq hone.2
  have hd' := amplitude_polynomial_growth hd hone.2
  have hμ₆ := integrable_norm_moment_of_pair_moment hμ (d := 3 + 3) (by decide)
  have hν₃ := integrable_norm_moment_of_pair_moment hν (d := 3) (by decide)
  have hi := integrable_weyl_compose_integrand (μ := μ) (ν := ν)
    hq.measurable hd.measurable hv hc hc' hq' hd' hb hμ₆ hν₃ x
  have hr := integrable_weyl_midpoint_remainder hq hd hone hone hμ' hν' hv hb x
  have ht := integrable_weyl_taylor_of_integrable q d v x hi hr
  refine ⟨?_, ht⟩
  rw [weyl_fourier_op_comp hq.measurable hd.measurable hv hc hc' hq' hd' hb hμ₆ hν₃ x,
    weylPairIntegral, weylPairIntegral, ← integral_add ht hr]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp only [weylPairRemainderAmplitude]; ring

/-- The Schwartz commutator formula also holds on bounded measurable Fourier
slices, including the untruncated slices of compact tests when bounded. -/
theorem low_signed_weyl_commutator_expansion_of_bounded
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d q : Space → Space → ℂ} (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 0)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    {v : Space → ℂ} {C : ℝ} (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ C) (x : Space) :
    weylFourierOp μ d (weylFourierOp ν q v) x -
      weylFourierOp ν q (weylFourierOp μ d v) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude d q p y / Complex.I) v x +
        weylCommutatorRemainder μ ν d q v x := by
  have hq' := signedOrderZeroAsOne hq
  have hμ' := integrable_signed_order_one_moment hμ
  have hν' := integrable_signed_order_one_moment hν
  obtain ⟨h, hi⟩ := order_one_comp_and_taylor_of_bounded hd hq' hμ' hν' hv hb x
  obtain ⟨h', hi'⟩ := order_one_comp_and_taylor_of_bounded hq' hd hν' hμ' hv hb x
  have hswap := weyl_pair_integral_sub_swap (weylPairTaylorAmplitude d q)
    (weylPairTaylorAmplitude q d) v x hi hi'
  simp_rw [(weyl_pair_taylor_sub_swap d q _ _).2] at hswap
  rw [h, h', ← hswap, weylCommutatorRemainder]
  ring

end NLW

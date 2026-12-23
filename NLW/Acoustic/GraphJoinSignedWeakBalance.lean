module

public import NLW.Acoustic.GraphJoinSignedChartTransport
public import NLW.Scalar.LowSignedTimeDomain

import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.FreeFrequency

/-! # Uncut time balance for the physical signed graph fields -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology NNReal

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket

/-- The uncut midpoint current can use any time support containing the
nonzero states. The observable itself can remain uncut in time. -/
theorem integral_graph_join_uncut_midpoint_balance
    {μ : Measure Space} [SFinite μ]
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f g : FT → ℂ} {R : ℝ} (hR : 0 < R)
    (hzero : ∀ t ∉ Ioo (-R) R, ∀ x, u (t, x) = 0 ∧ v (t, x) = 0)
    (hA : ContDiff ℝ 1 A)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hInt : ∀ t (w : L²), ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ q t z (x - (1 / 2 : ℝ) • z) * w (x - z)) μ ∧
        Integrable (fun z ↦ qt t z (x - (1 / 2 : ℝ) • z) * w (x - z)) μ)
    (hum : Measurable u) (hvm : Measurable v) (hfm : Measurable f) (hgm : Measurable g)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT)
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2 MFT)
    (hg : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2 MFT)
    (hdu : ∀ x t, DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hdv : ∀ x t, DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (heu : ∀ t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ u (s, x)) t = f (t, x))
    (hev : ∀ t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ v (s, x)) t = g (t, x))
    (hT : Integrable (highPhysicalMidpointKernel id qt v u) (μ.prod MFT))
    (hR' : Integrable (highPhysicalMidpointKernel id q g u) (μ.prod MFT))
    (hL : Integrable (highPhysicalMidpointKernel id q v f) (μ.prod MFT)) :
    (∫ p, highPhysicalMidpointKernel id qt v u p ∂(μ.prod MFT)) +
    (∫ p, highPhysicalMidpointKernel id q g u p ∂(μ.prod MFT)) +
    (∫ p, highPhysicalMidpointKernel id q v f p ∂(μ.prod MFT)) = 0 := by
  let η := fun t : ℝ ↦ Real.smoothTransition (t + R + 1) * Real.smoothTransition (R + 1 - t)
  have hη : ContDiff ℝ 1 η := by
    have h := Real.smoothTransition.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact (h.comp ((contDiff_id.add contDiff_const).add contDiff_const)).mul
      (h.comp (contDiff_const.sub contDiff_id))
  have hη₁ : ∀ t ∈ Ioo (-R) R, η t = 1 := by
    intro t ht
    unfold η
    rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
      Real.smoothTransition.one_of_one_le (by linarith only [ht.2]), one_mul]
  have hη₀ : ∀ t ∉ Icc (-R - 1) (R + 1), η t = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · dsimp only [η]
      rw [Real.smoothTransition.zero_of_nonpos (show t + R + 1 ≤ 0 by linarith only [ht]), zero_mul]
    · dsimp only [η]
      rw [Real.smoothTransition.zero_of_nonpos (show R + 1 - t ≤ 0 by linarith only [ht]), mul_zero]
  have hd₁ (t : ℝ) (ht : t ∈ Ioo (-R) R) : deriv η t = 0 := by
    have he : η =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hη₁
    rw [he.deriv_eq, deriv_const]
  have hd₀ (t : ℝ) (ht : t ∉ Icc (-R - 1) (R + 1)) : deriv η t = 0 := by
    have he : η =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ht) hη₀
    rw [he.deriv_eq, deriv_const]
  let Q := fun t ↦ (η t : ℂ) • q t
  let Qt := fun t ↦ (Complex.ofReal (deriv η t)) • q t + (η t : ℂ) • qt t
  let C := fun t ↦ (η t : ℂ) • A t
  have hηc : ContDiff ℝ 1 (fun t ↦ (η t : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  have hC : ContDiff ℝ 1 C := hηc.smul hA
  have hclosed : tsupport C ⊆ Icc (-R - 1) (R + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra he
    apply ht
    change (η t : ℂ) • A t = 0
    rw [hη₀ t he, Complex.ofReal_zero]
    ext1 x
    change (0 : ℂ) • A t x = 0
    exact zero_smul ℂ (A t x)
  have hsub : Icc (-R - 1) (R + 1) ⊆ Ioo (-R - 2) (R + 2) := by
    intro t ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hderiv (t : ℝ) : deriv C t =
      (Complex.ofReal (deriv η t)) • A t + (η t : ℂ) • deriv A t := by
    have hηd : HasDerivAt (fun a ↦ (η a : ℂ)) (Complex.ofReal (deriv η t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hη.differentiable (by simp) t).hasDerivAt)
    rw [add_comm]
    exact (hηd.smul ((hA.differentiable (by simp) t).hasDerivAt)).deriv
  have hop (s : ℂ) (a : Space → Space → ℂ) (w : L²) (x : Space) :
      weylFourierOp μ (s • a) w x = s * weylFourierOp μ a w x := by
    simp only [weylFourierOp, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have hcOp (t : ℝ) (w : L²) : C t w =ᵐ[volume] weylFourierOp μ (Q t) w := by
    filter_upwards [hOp t w, Lp.coeFn_smul (η t : ℂ) (A t w)] with x hx hs
    change ((η t : ℂ) • (A t w) : L²) x = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hx]
    exact (hop _ _ _ _).symm
  have hcOpt (t : ℝ) (w : L²) : deriv C t w =ᵐ[volume]
      fun x ↦ (Complex.ofReal (deriv η t)) * weylFourierOp μ (q t) w x +
        (η t : ℂ) * weylFourierOp μ (qt t) w x := by
    rw [hderiv]
    filter_upwards [hOp t w, hOpt t w,
      Lp.coeFn_add ((Complex.ofReal (deriv η t)) • A t w) ((η t : ℂ) • deriv A t w),
      Lp.coeFn_smul (Complex.ofReal (deriv η t)) (A t w), Lp.coeFn_smul (η t : ℂ) (deriv A t w)]
      with x hq hqt hadd hq' hqt'
    change (((Complex.ofReal (deriv η t)) • A t w + (η t : ℂ) • deriv A t w : L²) : Space → ℂ) x = _
    rw [hadd, Pi.add_apply, hq', hqt', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hq, hqt]
  have hcderiv (t : ℝ) (w : L²) :
      deriv C t w =ᵐ[volume] weylFourierOp μ (Qt t) w := by
    filter_upwards [hcOpt t w, hInt t w] with x hx hi
    simp only [Qt, weylFourierOp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add (hi.1.const_mul _) (hi.2.const_mul _), integral_const_mul, integral_const_mul]
    exact hx
  have hQ₀ (t : ℝ) (ht : t ∉ Ioo (-R - 2) (R + 2)) : Q t = 0 := by
    simp only [Q, hη₀ t (fun h ↦ ht (hsub h)), Complex.ofReal_zero, zero_smul]
  have hQt₀ (t : ℝ) (ht : t ∉ Ioo (-R - 2) (R + 2)) : Qt t = 0 := by
    have hn := fun h ↦ ht (hsub h)
    simp only [Qt, hη₀ t hn, hd₀ t hn, Complex.ofReal_zero, zero_smul, add_zero]
  have hkerT : highPhysicalMidpointKernel id Qt v u = highPhysicalMidpointKernel id qt v u := by
    funext p
    by_cases ht : p.2.1 ∈ Ioo (-R) R
    · simp only [highPhysicalMidpointKernel, Qt, hd₁ _ ht, hη₁ _ ht,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add]
    · simp only [highPhysicalMidpointKernel, (hzero _ ht _).1, map_zero, mul_zero]
  have hkerR : highPhysicalMidpointKernel id Q g u = highPhysicalMidpointKernel id q g u := by
    funext p
    by_cases ht : p.2.1 ∈ Ioo (-R) R
    · simp only [highPhysicalMidpointKernel, Q, hη₁ _ ht, Complex.ofReal_one, one_smul]
    · simp only [highPhysicalMidpointKernel, (hzero _ ht _).1, map_zero, mul_zero]
  have hkerL : highPhysicalMidpointKernel id Q v f = highPhysicalMidpointKernel id q v f := by
    funext p
    by_cases ht : p.2.1 ∈ Ioo (-R) R
    · simp only [highPhysicalMidpointKernel, Q, hη₁ _ ht, Complex.ofReal_one, one_smul]
    · simp only [highPhysicalMidpointKernel, (hzero _ ht _).2, mul_zero, zero_mul]
  let χ := fun x : ℝ ↦ 1 - Real.smoothTransition (x - 1)
  have hχ : Continuous χ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  have hχ₀ : χ 0 = 1 := by
    simp [χ]
  have hχb (x : ℝ) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχz (x : ℝ) (hx : 2 ≤ x) : χ x = 0 := by
    unfold χ
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hx]), sub_self]
  let M := ((volume : Measure ℝ).restrict (Ioo (-R - 3) (R + 3))).prod (volume : Measure Space)
  have hM : M ≤ MFT := Measure.prod_mono (Measure.restrict_le_self) le_rfl
  have hz := integral_high_physical_midpoint_current_eq_zero (B := 2) (by norm_num)
    hχ hχ₀ hχb hχz (show -R - 2 ≤ R + 2 by linarith only [hR])
    (show -R - 3 < -R - 2 by linarith) (show R + 2 < R + 3 by linarith)
    hC (hclosed.trans hsub) hcOp hcderiv hQ₀ hQt₀ hum hvm hfm hgm
    (hu.mono_measure hM) (hv.mono_measure hM) (hf.mono_measure hM) (hg.mono_measure hM)
    (fun x t _ ↦ hdu x t) (fun x t _ ↦ hdv x t) (fun t _ ↦ heu t) (fun t _ ↦ hev t)
    (hkerT ▸ hT) (hkerR ▸ hR') (hkerL ▸ hL)
  simpa only [hkerT, hkerR, hkerL] using hz

private theorem memLp_graph_join_order_zero
    {μ : Measure Space} [SFinite μ] {q : ℝ × Space × Space → ℂ}
    {u : FT → ℂ} {A : Space → ℝ} (hq : Measurable q) (hu : Measurable u) (hu₂ : MemLp u 2 MFT)
    (hA : Integrable A μ) (hbound : ∀ t z x, ‖q (t, z, x)‖ ≤ A z) :
    MemLp (timeWeylShiftIntegral μ q u) 2 MFT ∧
      lpNorm (timeWeylShiftIntegral μ q u) 2 MFT ≤ (∫ z, A z ∂μ) * lpNorm u 2 MFT := by
  have hA₀ : ∀ z, 0 ≤ A z := fun z ↦ (norm_nonneg _).trans (hbound 0 z 0)
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ z ∂μ, ∀ x, ‖q (t, z, x)‖ ≤ A z :=
    .of_forall fun t ↦ .of_forall fun z ↦ hbound t z
  have h := memLp_timeWeylShiftIntegral (ν := μ) (τ := (volume : Measure ℝ)) 0 0 hq hu
    (C := ∫ z, A z ∂μ)
    (by simpa only [Real.rpow_zero, mul_one] using hb)
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
    (integral_nonneg hA₀)
    (by simp only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  simpa only [sub_self, spatialFourierWeight_zero] using h

/-- The full moving-cutoff velocity remainder has a spacetime L² bound.
The input needs only the saturated velocity norm. The scale restriction
is imposed only at times when the input can be nonzero. -/
theorem memLp_graph_join_weak_velocity_cutoff
    {μ : Measure Space} [SFinite μ] {H : ℝ → ℝ} (hH : Measurable H)
    {δ b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hplateau : ∀ t, b ≤ t → χ t = 1)
    {d : ℝ → Space → Space → ℂ}
    (hd : ∀ t, Measurable (Function.uncurry (d t)))
    (hdA : ∀ t z x, ‖d t z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (3 : ℕ)) μ)
    {v : FT → ℂ} (hv : Measurable v)
    (hs : ∀ᵐ t ∂(volume : Measure ℝ), (0 < H t ∧ H t ≤ 1) ∨ ∀ x, v (t, x) = 0) :
    let V := fun p : FT ↦ carrierR (H p.1) p.2 • v p
    let R := fun p : FT ↦ positiveCutoffDrift μ (H p.1) δ χ (d p.1) (fun x ↦ v (p.1, x)) p.2
    Measurable R → MemLp V 2 MFT →
    MemLp R 2 MFT ∧ lpNorm R 2 MFT ≤
      (((L : ℝ) * |δ| * max 1 b * Real.sqrt 2) +
        A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2) * (∫ z, J z ^ (3 : ℕ) ∂μ)) * lpNorm V 2 MFT := by
  intro V R hRm hV
  have hC : 0 ≤ ((L : ℝ) * |δ| * max 1 b * Real.sqrt 2) +
        A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2) * (∫ z, J z ^ (3 : ℕ) ∂μ) := by
    have hmax : 0 ≤ max 1 b := zero_le_one.trans (le_max_left _ _)
    have hi : 0 ≤ ∫ z, J z ^ (3 : ℕ) ∂μ :=
      integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _
    positivity
  have hVm : Measurable V := by
    have hp : Measurable (fun p : FT ↦ carrierR (H p.1) p.2) := by
      unfold carrierR carrierQ
      have hj : Measurable (fun p : FT ↦ J p.2) :=
        (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
      have ht := hH.comp (measurable_fst : Measurable (Prod.fst : FT → ℝ))
      exact ht.mul (hj.div ((measurable_const.add ((ht.mul hj).pow_const 2)).sqrt))
    exact hp.smul hv
  have hVslice := (memLp_slice_two_and_lpNorm_eq_of_prod hVm hV).1
  refine memLp_prod_of_slice_bound (f := V) (g := R) hV hRm.aestronglyMeasurable hC ?_
  filter_upwards [hVslice, hs] with t ht hs'
  rcases hs' with ⟨hH₀, hH₁⟩ | hz
  · change MemLp (fun x ↦ carrierR (H t) x • v (t, x)) 2 volume at ht
    let u := fun x : Space ↦ v (t, x)
    have hum : Measurable u := hv.comp measurable_prodMk_left
    have he := memLp_positiveCutoffDrift_velocity (H := H t) (δ := δ) (v := u) hH₀ hH₁ hb hA hχ
      hplateau (hd t) (hdA t) hM hum ht
    exact he
  · have he : (fun x ↦ R (t, x)) = 0 := by
      funext x
      simp only [R, positiveCutoffDrift, positiveVelocityCommutator, highCutoffCommutatorKernel,
        hz, mul_zero, integral_zero, add_zero, Pi.zero_apply]
    rw [he]
    exact ⟨MemLp.zero, by rw [lpNorm_zero]; exact mul_nonneg hC lpNorm_nonneg⟩

/-- The normalized physical tests have bounded unprojected radian
transport velocity. The same bound controls its saturation in the
moving-cutoff remainder. -/
theorem graph_join_realized_weak_velocity_budget
    (F : AdjointProfiles 3 (2 * Real.pi)) {δ k c₀ c₁ c K : ℝ} (hδ : 0 < δ) (hk : 0 < k)
    (hF : F.EnergyBounds δ 0 1 K) (hc₀ : 0 ≤ c₀) (hc : c ∈ Icc c₀ c₁)
    {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hn : adjointLargeNorm (carrierScale k δ) v = 1)
    (hres : scalarL2Norm (F.operator δ 0 1 k 0 c v) ≤ 1) :
    let u := physicalCarrierAngularProfile (scalarTransport (F.B δ 0 1 k 0) v)
    let V := fun p : FT ↦ carrierR (carrierScale k δ p.1) p.2 • u p
    let M := Real.sqrt (3 * (4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)))
    MemLp u 2 MFT ∧ lpNorm u 2 MFT ≤ M ∧ MemLp V 2 MFT ∧ lpNorm V 2 MFT ≤ M := by
  intro u V M
  let w := scalarTransport (F.B δ 0 1 k 0) v
  let C := 4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)
  have hK := hF.nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs : IsTest w := isTest_transport (hF.smooth_drift k hk 0) ⟨hv, hvc⟩
  have ht := graph_join_large_uniform_time_sq_le F hδ hF hc₀ k hk 0 c hc v hv hvc
  have hB : adjointBracketNorm v ≤ 1 := by
    unfold adjointLargeNorm at hn
    linarith only [hn, scalarL2Norm_nonneg (scalarTimeDeriv v),
      (show 0 ≤ adjointInverseScaleNorm (carrierScale k δ) v from scalarL2Norm_nonneg _)]
  have hI : adjointInverseScaleNorm (carrierScale k δ) v ≤ 1 := by
    unfold adjointLargeNorm at hn
    linarith only [hn, scalarL2Norm_nonneg (scalarTimeDeriv v),
      (show 0 ≤ adjointBracketNorm v from scalarL2Norm_nonneg _)]
  have hnv : scalarL2Norm v ≤ 1 := ((bracket_bounds hv hvc).1).trans hB
  have hb := pow_le_pow_left₀ (show 0 ≤ adjointBracketNorm v from scalarL2Norm_nonneg _) hB 2
  have hi := pow_le_pow_left₀ (show 0 ≤ adjointInverseScaleNorm (carrierScale k δ) v
    from scalarL2Norm_nonneg _) hI 2
  have hp := mul_le_mul hres hnv (scalarL2Norm_nonneg v) zero_le_one
  have hL := mul_le_mul_of_nonneg_left
    (show adjointBracketNorm v ^ 2 + adjointInverseScaleNorm (carrierScale k δ) v ^ 2 +
      scalarL2Norm (F.operator δ 0 1 k 0 c v) * scalarL2Norm v ≤ 3 by linarith only [hb, hi, hp]) hC
  have hM : scalarL2Norm w ≤ M := by
    change scalarL2Norm w ≤ Real.sqrt (3 * C)
    refine (sq_le_sq₀ (scalarL2Norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hC)]
    change scalarL2Norm w ^ 2 + scalarL2Norm (scalarTimeDeriv v) ^ 2 ≤
      C * (adjointBracketNorm v ^ 2 + adjointInverseScaleNorm (carrierScale k δ) v ^ 2 +
        scalarL2Norm (F.operator δ 0 1 k 0 c v) * scalarL2Norm v) at ht
    linarith only [ht, hL, sq_nonneg (scalarL2Norm (scalarTimeDeriv v))]
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have e := physicalCarrierAngularProfile_weight w (fun _ _ ↦ 1)
  simp only [one_smul, hν] at e
  have hu : MemLp u 2 MFT := e.1.mpr (hν ▸ memLp_scalarSpatialFourier_test hs.1 hs.2)
  have huN : lpNorm u 2 MFT ≤ M := e.2.trans_le (by
    rw [← hν]
    change lpNorm (scalarSpatialFourier w) 2 (volume : Measure FT) ≤ M
    exact (carrier_plancherel_lpNorm hs.1 hs.2).trans_le hM)
  have hm : Measurable (carrierScale k δ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hV := memLp_carrierR_of_memLp hm
    (.of_forall fun p : FT ↦ (mul_pos hk (Real.exp_pos (-δ * p.1))).le) hu
  exact ⟨hu, huN, hV.1, hV.2.trans huN⟩

/-- The explicit lower signed rows contain the material rate, the damping
coupling and the transformed physical remainders. The rate requires only
order zero, and neither the rate nor damping contributes to the weak
mixed balance after testing with a reciprocal observable. -/
theorem tendsto_graph_join_weak_signed_lower
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q : ℕ → ℝ → Space → Space → ℂ} {A : Space → ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hA : Integrable (fun z ↦ A z * (2 * J z)) μ)
    (hqB : ∀ n t z x, ‖q n t z x‖ ≤ A z * J x ^ (-1 : ℝ))
    {r : ℕ → ℝ × Space × Space → ℂ} {W : Space → ℝ}
    (hr : ∀ n, Measurable (r n)) (hW : Integrable W ν)
    (hrB : ∀ n t z x, ‖r n (t, z, x)‖ ≤ W z)
    {X Y F₁ F₂ : ℕ → FT → ℂ}
    (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : free_of_bounded_frequencies MFT X) (hY : free_of_bounded_frequencies MFT Y)
    (hF₁m : ∀ n, Measurable (F₁ n)) (hF₂m : ∀ n, Measurable (F₂ n))
    (hF₁ : ∀ n, MemLp (F₁ n) 2 MFT) (hF₂ : ∀ n, MemLp (F₂ n) 2 MFT)
    {C₁ C₂ : ℝ} (hC₁ : ∀ n, lpNorm (F₁ n) 2 MFT ≤ C₁)
    (hC₂ : ∀ n, lpNorm (F₂ n) 2 MFT ≤ C₂) (c : ℝ) :
    let S (other : Bool) (n : ℕ) (x : FT) :=
      (if other then highSignPlus else highSignMinus) (X n x) (Y n x)
    let L (other : Bool) (n : ℕ) (x : FT) :=
      (1 / 2 : ℂ) * timeWeylShiftIntegral ν (r n) (X n) x -
        (c : ℂ) * (S other n x - S (!other) n x) +
        (if other then highSignPlus else highSignMinus) (F₁ n x) (F₂ n x)
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (L true n) (S false n) p ∂(μ.prod MFT))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (S true n) (L false n) p ∂(μ.prod MFT))
      atTop (𝓝 0) := by
  intro S L
  let R := fun n ↦ timeWeylShiftIntegral ν (r n) (X n)
  have hRm (n : ℕ) : Measurable (R n) := measurable_timeWeylShiftIntegral (hr n) (hXm n)
  have hR (n : ℕ) := memLp_graph_join_order_zero (μ := ν) (hr n) (hXm n) (hX.1 n) hW (hrB n)
  have hW₀ : 0 ≤ ∫ z, W z ∂ν := integral_nonneg fun z ↦ (norm_nonneg _).trans (hrB 0 0 z 0)
  obtain ⟨CX, hCX⟩ := hX.2.1
  have hRS (n : ℕ) : lpNorm (R n) 2 MFT ≤ (∫ z, W z ∂ν) * CX :=
    (hR n).2.trans (mul_le_mul_of_nonneg_left (hCX n) hW₀)
  have hS (other : Bool) : free_of_bounded_frequencies MFT (S other) :=
    graph_join_diagonal_signs_free_of_bounded_frequencies hX hY other
  have hSm (other : Bool) (n : ℕ) : Measurable (S other n) := by
    cases other
    · exact ((hXm n).add ((hYm n).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    · exact ((hXm n).sub ((hYm n).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  let G (other : Bool) (n : ℕ) (x : FT) :=
    (if other then highSignPlus else highSignMinus) (F₁ n x) (F₂ n x)
  have hGm (other : Bool) (n : ℕ) : Measurable (G other n) := by
    cases other
    · exact ((hF₁m n).add ((hF₂m n).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    · exact ((hF₁m n).sub ((hF₂m n).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hGe (other : Bool) (n : ℕ) : G other n =
      (1 / 2 : ℂ) • (F₁ n + (if other then -Complex.I else Complex.I) • F₂ n) := by
    funext x
    cases other <;> simp [G, highSignMinus, highSignPlus, sub_eq_add_neg]
  have hG₂ (other : Bool) (n : ℕ) : MemLp (G other n) 2 MFT := by
    rw [hGe]
    exact ((hF₁ n).add ((hF₂ n).const_smul _)).const_smul _
  have hGB (other : Bool) (n : ℕ) : lpNorm (G other n) 2 MFT ≤ ‖(1 / 2 : ℂ)‖ * (C₁ + C₂) := by
    rw [hGe, lpNorm_const_smul, coe_nnNorm]
    refine mul_le_mul_of_nonneg_left ((lpNorm_add_le (hF₁ n) (by norm_num)).trans ?_) (norm_nonneg _)
    rw [lpNorm_const_smul, coe_nnNorm]
    have hI : ‖(if other then -Complex.I else Complex.I)‖ = 1 := by cases other <;> simp
    rw [hI, one_mul]
    exact add_le_add (hC₁ n) (hC₂ n)
  have hLe (other : Bool) (n : ℕ) : L other n =
      (1 / 2 : ℂ) • R n - (c : ℂ) • (S other n - S (!other) n) + G other n := rfl
  have hLm (other : Bool) (n : ℕ) : Measurable (L other n) := by
    rw [hLe]
    exact (((hRm n).const_smul _).sub (((hSm _ n).sub (hSm _ n)).const_smul _)).add (hGm _ n)
  have hL₂ (other : Bool) (n : ℕ) : MemLp (L other n) 2 MFT := by
    rw [hLe]
    exact (((hR n).1.const_smul _).sub ((((hS _).1 n).sub ((hS _).1 n)).const_smul _)).add (hG₂ _ n)
  obtain ⟨Cplus, hCp⟩ := (hS true).2.1
  obtain ⟨Cminus, hCm⟩ := (hS false).2.1
  have hS₀ (other : Bool) (n : ℕ) : lpNorm (S other n) 2 MFT ≤ max Cplus Cminus := by
    cases other
    · exact (hCm n).trans (le_max_right _ _)
    · exact (hCp n).trans (le_max_left _ _)
  have hLB (other : Bool) (n : ℕ) : lpNorm (L other n) 2 MFT ≤
      ‖(1 / 2 : ℂ)‖ * ((∫ z, W z ∂ν) * CX) + ‖(c : ℂ)‖ * (max Cplus Cminus + max Cplus Cminus) +
        ‖(1 / 2 : ℂ)‖ * (C₁ + C₂) := by
    rw [hLe]
    have h₁ := (hR n).1.const_smul (1 / 2 : ℂ)
    have h₂ := (((hS other).1 n).sub ((hS (!other)).1 n)).const_smul (c : ℂ)
    refine (lpNorm_add_le (h₁.sub h₂) (by norm_num)).trans (add_le_add ?_ (hGB _ n))
    refine (lpNorm_sub_le h₁ (by norm_num)).trans ?_
    simp only [lpNorm_const_smul, coe_nnNorm]
    refine add_le_add (mul_le_mul_of_nonneg_left (hRS n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (lpNorm_sub_le ((hS _).1 n) (by norm_num)).trans (add_le_add (hS₀ _ n) (hS₀ _ n))
  exact ⟨tendsto_integral_high_physical_midpoint_neg_one measurable_id hq hA hqB
      (hLm true) (hSm false) false (hS false) (hL₂ true) (hLB true),
    tendsto_integral_high_physical_midpoint_neg_one measurable_id hq hA hqB
      (hSm true) (hLm false) true (hS true) (hL₂ false) (hLB false)⟩

/-- Each realized metric pair is supported in the time projection of the
original compact test. The moving cutoff and Weyl square root preserve
this projection. -/
theorem exists_graph_join_metric_pair_time_support
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    {δ k : ℝ} {v : CT → ℂ} (hvc : HasCompactSupport v) :
    let Z := graphJoinMetricSignedPair b F δ k v
    ∃ R > (0 : ℝ), ∀ t ∉ Ioo (-R) R, ∀ ξ, Z.1 (t, ξ) = 0 ∧ Z.2 (t, ξ) = 0 := by
  intro Z
  obtain ⟨R, hR, hRt⟩ := (hvc.image continuous_fst).isBounded.subset_ball_lt 0 (0 : ℝ)
  refine ⟨R, hR, fun t ht ξ ↦ ?_⟩
  have hball : Metric.ball (0 : ℝ) R = Ioo (-R) R := by
    ext x
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, mem_Ioo, abs_lt]
  have hv₀ (x : Fin 3 → ℝ) : (t, x) ∉ tsupport v := by
    intro hx
    exact ht (hball ▸ hRt ⟨(t, x), hx, rfl⟩)
  have hw₀ (x : Fin 3 → ℝ) : (t, x) ∉ tsupport (scalarTransport (F.B δ 0 1 k 0) v) :=
    fun hx ↦ hv₀ x (tsupport_scalarTransport_subset _ _ hx)
  have hf₀ (a : CT → ℂ) (ha : ∀ x : Fin 3 → ℝ, (t, x) ∉ tsupport a) (x : Space) :
      scalarSpatialFourier a (t, x) = 0 := by
    have hz (y : Space) : a (scalarSliceMap t y) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := a) (ha _)
    simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, hz, smul_zero, integral_zero]
  constructor
  · unfold Z graphJoinMetricSignedPair weylFourierOp
    simp only [hf₀ v hv₀, smul_zero, mul_zero, integral_zero]
  · unfold Z graphJoinMetricSignedPair graphJoinSignedBracketPair
    change graphJoinSignedCutoff (carrierScale k δ t) ξ •
      scalarSpatialFourier (scalarTransport (F.B δ 0 1 k 0) v) (t, ξ) = 0
    rw [hf₀ _ hw₀, smul_zero]

/-- Apply the same unitary radian dilation as the evaluated signed
pairings. The two entries are the metric displacement and transport
velocity of the original rebased test. -/
@[expose] def graphJoinRadianState
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    (δ k : ℝ) (v : CT → ℂ) : (FT → ℂ) × (FT → ℂ) :=
  let Z := graphJoinMetricSignedPair b F δ k v
  let c := 2 * Real.pi
  let d := fun u (x : FT) ↦ Real.sqrt ((c ^ (3 : ℕ))⁻¹) • u (x.1, c⁻¹ • x.2)
  (d Z.1, d Z.2)

/-- The radian state agrees with the slice state in the physical
displacement and velocity rows. -/
theorem graph_join_radian_state_eq_positive_frequency
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    (δ k : ℝ) (v : CT → ℂ) (t : ℝ) (ξ : Space) :
    let Z := graphJoinRadianState b F δ k v
    let Y := positiveFrequencyState highSignedShiftMeasure (graphJoinMetricSignedAmplitude (b t) false)
      (fun a ↦ Real.smoothTransition (a - 1)) (carrierScale k δ t)
      (fun x ↦ physicalCarrierAngularProfile v (t, x))
      (fun x ↦ physicalCarrierAngularProfile (scalarTransport (F.B δ 0 1 k 0) v) (t, x))
    (Z.1 (t, ξ), Z.2 (t, ξ)) = (Y.1 ξ, Y.2 ξ) := by
  intro Z Y
  let c : ℝ := 2 * Real.pi
  let d := Real.sqrt ((c ^ (3 : ℕ))⁻¹)
  let w := fun x : Space ↦ scalarSpatialFourier v (t, c⁻¹ • x)
  let j := fun x : Space ↦ scalarSpatialFourier (scalarTransport (F.B δ 0 1 k 0) v) (t, c⁻¹ • x)
  let Y₀ := positiveFrequencyState highSignedShiftMeasure (graphJoinMetricSignedAmplitude (b t) false)
    (fun a ↦ Real.smoothTransition (a - 1)) (carrierScale k δ t) w j
  have h := graph_join_metric_signed_pair_angular b F δ k v t (c⁻¹ • ξ)
  have hc : c ≠ 0 := Real.two_pi_pos.ne'
  change (Y₀.1 (c • (c⁻¹ • ξ)), Y₀.2 (c • (c⁻¹ • ξ))) =
    ((graphJoinMetricSignedPair b F δ k v).1 (t, c⁻¹ • ξ),
      (graphJoinMetricSignedPair b F δ k v).2 (t, c⁻¹ • ξ)) at h
  rw [smul_inv_smul₀ hc] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change Y₀.1 ξ = (graphJoinMetricSignedPair b F δ k v).1 (t, c⁻¹ • ξ) at h₁
  change Y₀.2 ξ = (graphJoinMetricSignedPair b F δ k v).2 (t, c⁻¹ • ξ) at h₂
  have hu (u : CT → ℂ) (x : Space) :
      physicalCarrierAngularProfile u (t, x) = d • scalarSpatialFourier u (t, c⁻¹ • x) := rfl
  apply Prod.ext
  · change d • (graphJoinMetricSignedPair b F δ k v).1 (t, c⁻¹ • ξ) = Y.1 ξ
    rw [← h₁]
    simp only [Y, Y₀, positiveFrequencyState, weylFourierOp, hu, w, Complex.real_smul]
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  · change d • (graphJoinMetricSignedPair b F δ k v).2 (t, c⁻¹ • ξ) = Y.2 ξ
    rw [← h₂]
    simp only [Y, Y₀, positiveFrequencyState, hu, j, smul_comm d]

/-- The compact spatial symbol of the metric amplitude has the actual
angular-root time derivative. The flat exterior contributes no time jet. -/
theorem hasDerivAt_graph_join_metric_angular_amplitude
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (fun p : FT ↦ b p.1 i j p.2))
    (hext : ∀ t i j y, y ∉ K → b t i j y = if i = j then 1 else 0)
    (hp : ∀ t y ξ, 0 ≤ graphMetricQuadratic (b t) y ξ) (t : ℝ) (z ξ : Space) :
    let lamTime := fun y x ↦
      Complex.ofReal (deriv (fun a ↦ graphMetricRoot (b a) y ((2 * Real.pi : ℝ)⁻¹ • x)) t)
    HasDerivAt (fun a ↦ graphJoinMetricSignedAmplitude (b a) false z ξ)
      (highSignedShiftAmplitude 0 lamTime z ξ) t := by
  intro lamTime
  let c := fun x : Space ↦ (2 * Real.pi : ℝ)⁻¹ • x
  let lam : ℝ → Space → Space → ℝ := fun a y x ↦ graphMetricRoot (b a) y (c x)
  let p : Space → ℂ := fun x ↦ graphMetricExteriorRoot (c x)
  let f : ℝ → Space → Space → ℂ := fun a y x ↦ (lam a y x : ℂ) - p x
  have hl (x : Space) : ContDiff ℝ ∞ (fun w : FT ↦ lam w.1 w.2 x) := by
    have h : ContDiff ℝ ∞ (fun w : FT ↦ graphMetricQuadratic (b w.1) w.2 (c x)) :=
      contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hb i j).mul contDiff_const)
    exact (contDiff_const.add h).sqrt fun w ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (hp w.1 w.2 (c x))).ne'
  have hf (x : Space) : ContDiff ℝ 1 (fun w : FT ↦ f w.1 w.2 x) :=
    ((Complex.ofRealCLM.contDiff.comp (hl x)).sub contDiff_const).of_le (by simp)
  have hzero (a : ℝ) (y x : Space) (hy : y ∉ K) : f a y x = 0 := by
    have hsum : (∑ i, ∑ j, b a i j y * (c x i * c x j)) = ∑ i : Fin 3, (c x i) ^ 2 := by
      simp [hext _ _ _ _ hy, ite_mul, pow_two]
    simp only [f, lam, p, graphMetricRoot, graphMetricExteriorRoot, graphMetricQuadratic, hsum, sub_self]
  have hder (y x : Space) : HasDerivAt (fun a ↦ f a y x) (lamTime y x) t := by
    have hd := ((hl x).comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp) t
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).sub_const _
  have h := hasDerivAt_highSignedShiftAmplitude_time hK (e := fun _ ↦ p) (et := fun _ ↦ 0)
    (ft := fun _ ↦ lamTime) (a := t)
    hf hzero hder (fun _ ↦ hasDerivAt_const _ _) z ξ
  change HasDerivAt (fun a ↦ highSignedShiftAmplitude p (f a) z ξ)
    (highSignedShiftAmplitude (fun _ ↦ 0) lamTime z ξ) t
  exact h

/-- The uncut mixed balance for the two actual radian modes. It uses the
rate of each physical entry before the free-mode change of basis and
requires no upper time bound shared with other tests. -/
theorem integral_graph_join_realized_radian_modes_balance
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    {δ k : ℝ} {v : CT → ℂ} (hvc : HasCompactSupport v)
    {μ : Measure Space} [SFinite μ] {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    (hA : ContDiff ℝ 1 A)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hInt : ∀ t (w : L²), ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ q t z (x - (1 / 2 : ℝ) • z) * w (x - z)) μ ∧
        Integrable (fun z ↦ qt t z (x - (1 / 2 : ℝ) • z) * w (x - z)) μ)
    {W : Space → ℝ} (hW : Integrable (fun z ↦ W z * (2 * J z)) μ)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqt : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    (hqB : ∀ t z x, ‖q t z x‖ ≤ W z * (J x)⁻¹) (hqtB : ∀ t z x, ‖qt t z x‖ ≤ W z * (J x)⁻¹)
    {f₁ f₂ : FT → ℂ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f₁ p) 2 MFT)
    (hf₂₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f₂ p) 2 MFT) :
    let Z := graphJoinRadianState b F δ k v
    let m := fun p ↦ highSignMinus (Z.1 p) (Z.2 p)
    let l := fun p ↦ highSignPlus (Z.1 p) (Z.2 p)
    let f := fun p ↦ highSignMinus (f₁ p) (f₂ p)
    let g := fun p ↦ highSignPlus (f₁ p) (f₂ p)
    Measurable Z.1 → Measurable Z.2 → MemLp Z.1 2 MFT → MemLp Z.2 2 MFT →
    (∀ t x, HasDerivAt (fun s ↦ Z.1 (s, x)) (f₁ (t, x)) t) →
    (∀ t x, HasDerivAt (fun s ↦ Z.2 (s, x)) (f₂ (t, x)) t) →
    (∫ p, highPhysicalMidpointKernel id qt l m p ∂(μ.prod MFT)) +
    (∫ p, highPhysicalMidpointKernel id q g m p ∂(μ.prod MFT)) +
    (∫ p, highPhysicalMidpointKernel id q l f p ∂(μ.prod MFT)) = 0 := by
  intro Z m l f g hXm hYm hX hY hd₁ hd₂
  obtain ⟨R, hR, hz⟩ := exists_graph_join_metric_pair_time_support b F (δ := δ) (k := k) hvc
  have hZ (t : ℝ) (ht : t ∉ Ioo (-R) R) (x : Space) : Z.1 (t, x) = 0 ∧ Z.2 (t, x) = 0 := by
    obtain ⟨h₁, h₂⟩ := hz t ht ((2 * Real.pi)⁻¹ • x)
    simp only [Z, graphJoinRadianState, h₁, h₂, smul_zero, and_self]
  have hzero (t : ℝ) (ht : t ∉ Ioo (-R) R) (x : Space) : m (t, x) = 0 ∧ l (t, x) = 0 := by
    obtain ⟨h₁, h₂⟩ := hZ t ht x
    simp only [m, l, highSignMinus, highSignPlus, h₁, h₂, smul_zero, add_zero, sub_zero, and_self]
  have hm : Measurable m := (hXm.add (hYm.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hl : Measurable l := (hXm.sub (hYm.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hf : Measurable f := (hf₁m.add (hf₂m.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hg : Measurable g := (hf₁m.sub (hf₂m.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hm₂ : MemLp m 2 MFT := (hX.add (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hl₂ : MemLp l 2 MFT := (hX.sub (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hf₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2 MFT := by
    have he : (fun p : FT ↦ (J p.2)⁻¹ • f p) =
        (1 / 2 : ℂ) • ((fun p : FT ↦ (J p.2)⁻¹ • f₁ p) +
          Complex.I • (fun p : FT ↦ (J p.2)⁻¹ • f₂ p)) := by
      funext p
      simp only [f, highSignMinus, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [he]
    exact (hf₁₂.add (hf₂₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hg₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2 MFT := by
    have he : (fun p : FT ↦ (J p.2)⁻¹ • g p) =
        (1 / 2 : ℂ) • ((fun p : FT ↦ (J p.2)⁻¹ • f₁ p) -
          Complex.I • (fun p : FT ↦ (J p.2)⁻¹ • f₂ p)) := by
      funext p
      simp only [g, highSignPlus, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [he]
    exact (hf₁₂.sub (hf₂₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hdm (t : ℝ) (x : Space) : HasDerivAt (fun s ↦ m (s, x)) (f (t, x)) t :=
    ((hd₁ t x).add ((hd₂ t x).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  have hdl (t : ℝ) (x : Space) : HasDerivAt (fun s ↦ l (s, x)) (g (t, x)) t :=
    ((hd₁ t x).sub ((hd₂ t x).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  exact integral_graph_join_uncut_midpoint_balance hR hzero hA hOp hOpt hInt hm hl hf hg
    hm₂ hl₂ hf₂ hg₂ (fun x t ↦ (hdm t x).differentiableAt) (fun x t ↦ (hdl t x).differentiableAt)
    (fun t ↦ .of_forall fun x ↦ (hdm t x).deriv) (fun t ↦ .of_forall fun x ↦ (hdl t x).deriv)
    (integrable_high_physical_midpoint_one_rate hqt hqtB hW hl hm true
      (memLp_high_physical_weight hl₂) (by simpa only [ite_true, one_smul] using hm₂))
    (integrable_high_physical_midpoint_one_rate hq hqB hW hg hm true hg₂
      (by simpa only [ite_true, one_smul] using hm₂))
    (integrable_high_physical_midpoint_one_rate hq hqB hW hl hf false
      (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hl₂) hf₂)

/-- The physical slow potential, including the fixed shift square, gives a
small unprojected L² source whenever the underlying normalized displacement
tends to zero. The same source after the moving high cutoff is therefore
small in the mixed current. -/
theorem tendsto_graph_join_weak_slow_potential
    {μ : Measure Space} [SFinite μ] {q : ℕ → ℝ → Space → Space → ℂ} {A : Space → ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hA : Integrable A μ) (hqB : ∀ n t z x, ‖q n t z x‖ ≤ A z)
    {v : ℕ → CT → ℂ} (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hvc : ∀ n, HasCompactSupport (v n))
    (hv₀ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (W : ℕ → CT → ℝ) (hW : ∀ n, ContDiff ℝ ∞ (W n)) {B c : ℝ}
    (hB : 0 ≤ B) (hWB : ∀ n x, |W n x| ≤ B)
    {k : ℕ → ℝ} (δ : ℝ)
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 MFT)
    {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 MFT ≤ C) :
    let f (n : ℕ) (x : CT) := (W n x + c ^ 2) • v n x
    let g (n : ℕ) (z : FT) :=
      carrierP (fun a ↦ Real.smoothTransition (a - 1)) (carrierScale (k n) δ z.1) z.2 •
        physicalCarrierAngularProfile (f n) z
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (g n) (u n) p ∂(μ.prod MFT))
      atTop (𝓝 0) := by
  intro f g
  have hfs (n : ℕ) : ContDiff ℝ ∞ (f n) := ((hW n).add contDiff_const).smul (hv n)
  have hfc (n : ℕ) : HasCompactSupport (f n) := by
    change HasCompactSupport ((fun x ↦ W n x + c ^ 2) • v n)
    exact (hvc n).smul_left
  have hfn (n : ℕ) : scalarL2Norm (f n) ≤ (B + c ^ 2) * scalarL2Norm (v n) := by
    have hu₂ : MemLp (v n) 2 (volume : Measure CT) :=
      (hv n).continuous.memLp_of_hasCompactSupport (hvc n)
    rw [scalarL2Norm_eq_lpNorm (hfs n).continuous.aestronglyMeasurable,
      scalarL2Norm_eq_lpNorm hu₂.aestronglyMeasurable]
    have hg := lpNorm_mono_real (f := f n) (hu₂.norm.const_smul (B + c ^ 2)) (fun x ↦ by
      change ‖(W n x + c ^ 2) • v n x‖ ≤ (B + c ^ 2) * ‖v n x‖
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (norm_nonneg _)
      rw [abs_of_nonneg (sq_nonneg c)]
      exact add_le_add (hWB n x) le_rfl)
    rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (add_nonneg hB (sq_nonneg c)),
      lpNorm_norm hu₂.aestronglyMeasurable] at hg
  have hf₀ : Tendsto (fun n ↦ scalarL2Norm (f n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ scalarL2Norm_nonneg _) hfn (by
      simpa only [mul_zero] using hv₀.const_mul (B + c ^ 2))
  have hm (n : ℕ) : Measurable (carrierScale (k n) δ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  exact tendsto_graph_join_signed_diagonal_physical_residual hq hA hqB f hfs hfc hf₀
    (Real.smoothTransition.continuous.measurable.comp (measurable_id.sub_const _))
    (fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hm hum hu hC

/-- Rescaling the logarithmic threshold leaves both physical principal
symbols fixed on any separated positive band. -/
theorem graph_join_log_mixed_symbols_on_band
    {K : Set Space} (hK : IsCompact K) {lam : Space × Space → ℝ}
    {p : Space → ℝ} (hext : ∀ y ∉ K, ∀ ξ, lam (y, ξ) = p ξ)
    (hl : ContDiff ℝ ∞ lam) (hl₀ : ∀ w, 0 < lam w)
    {H N V α : ℝ} (hH : 0 < H) (hα : 0 < α) (hN : 10 ≤ α * N)
    {Q : Space → Space → ℂ} (hQ : ∀ ξ, ContDiff ℝ 8 (fun y ↦ Q y ξ))
    (hQc : ∀ ξ, HasCompactSupport (fun y ↦ Q y ξ))
    (hsep : ∀ y ξ, Q y ξ ≠ 0 → α / (1 + α) <
      (twoScaleCoordinates (H * lam (y, ξ)) N).2) :
    let q := graphJoinLogGapAmplitude Q lam
    let f := highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H 0 lam p
    let P := graphJoinLogPotentialGenerator H V lam p
    ∀ y ξ,
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y ξ = Q y ξ ∧
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z x ↦ q z.1 x * P z.2 x) y ξ =
        weylShiftSymbol radianShiftMeasure
          (highCrossPotentialAmplitude (fun a x ↦ H * lam (a, x)) (fun a x ↦ Q a x / 2) V) y ξ := by
  intro q f P
  have hN₁ : 1 ≤ α * N / 10 := by rw [le_div_iff₀ (by norm_num), one_mul]; exact hN
  have hN₀ : 0 < N := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 10).trans_le hN) hα.le
  refine graph_join_log_mixed_symbols hK hext hl hl₀ hH hN₁ hQ hQc (fun y x hy ↦ ?_)
  have h := (graph_join_chart_log_support_iff hH hN₀ (hl₀ (y, x)).le hα.le).mp (hsep y x hy)
  have h' : 10 * (α * N / 10) < H * lam (y, x) := by linarith only [h]
  have h'' := (graph_join_chart_log_support_iff hH (zero_lt_one.trans_le hN₁)
    (hl₀ (y, x)).le (by norm_num : (0 : ℝ) ≤ 10)).mpr h'
  norm_num at h'' ⊢
  exact h''

/-- Every positive compact logarithmic band yields the rapid-potential
gain on the same chart and sequence. The envelope constant changes with
the band, while the extracted radius and the test remain fixed. -/
theorem tendsto_graph_join_weak_rapid_potential_on_band
    {K : Set Space} (hK : IsCompact K) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : η ∈ Ioo (0 : ℝ) 1)
    {k : ℕ → ℝ} (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    {lam : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {B D M : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M)
    (hV : ∀ n t, |V n t| ≤ M)
    (hl : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ lam n t y ξ))
    (hl₀ : ∀ n t y ξ, 0 < lam n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hQ₀ : ∀ n t, t ≤ 0 → Q n t = 0)
    (hj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ carrierScale (k n) δ t * lam n t x ξ) y‖ ≤
        D * (carrierScale (k n) δ t * lam n t y ξ))
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B)
    {u v : ℕ → FT → ℂ} {U V₀ : ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hu₂ : ∀ n, MemLp (u n) 2 MFT) (hv₂ : ∀ n, MemLp (v n) 2 MFT)
    (hU : ∀ n, lpNorm (u n) 2 MFT ≤ U) (hV₀ : ∀ n, lpNorm (v n) 2 MFT ≤ V₀) :
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    let A := fun n t ↦ highCrossPotentialAmplitude (fun y ξ ↦ H n t * lam n t y ξ) (Q n t) (V n t)
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ A n p.1 p.2.1 p.2.2)) →
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ, ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      η < (twoScaleCoordinates (H n t * lam n t y ξ) (N n t)).2) →
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (A n) (u n) (v n) p
      ∂(radianShiftMeasure.prod MFT)) atTop (𝓝 0) := by
  intro H N A hAm hsep
  let α := η / (1 - η)
  let a := 10 / α
  have hα : 0 < α := div_pos hη.1 (sub_pos.mpr hη.2)
  have ha : 0 < a := div_pos (by norm_num) hα
  have he : α / (1 + α) = η := by
    have hd := (sub_pos.mpr hη.2).ne'
    have hden := (add_pos_of_pos_of_nonneg zero_lt_one hα.le).ne'
    apply (div_eq_iff hden).mpr
    dsimp only [α]
    field_simp [hd]
    ring
  have hscale (L : ℝ) : 10 * (L / a) = α * L := by
    dsimp only [a]
    field_simp [hα.ne']
  have hpos (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  obtain ⟨W, hW, hW₀, hA⟩ := exists_high_physical_log_potential_envelope hK
    (k := fun n t y ξ ↦ H n t * lam n t y ξ) ha hδ (.of_forall hk) hk₀ hB hD hM hV
    (fun n t ξ ↦ contDiff_const.mul (hl n t ξ)) (fun n t y ξ ↦ mul_pos (hpos n t) (hl₀ n t y ξ))
    hQ hs hQ₀ hj hQj (by
      filter_upwards [hsep] with n hn
      intro t ht ξ y hy
      have hcut := hn t ht ξ y hy
      rw [← he] at hcut
      have hN : 0 < N n t := zero_lt_one.trans_le (le_max_left _ _)
      have h := (graph_join_chart_log_support_iff (hpos n t) hN (hl₀ n t y ξ).le hα.le).mp hcut
      change 10 * (Real.log (1 / H n t) / a) < H n t * lam n t y ξ
      rw [hscale]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) hα.le).trans_lt h)
  exact tendsto_integral_high_physical_midpoint_small (s := id) measurable_id hAm hW hW₀
    (fun _ ↦ sq_nonneg _)
    (eventually_uniform_high_separated_log_inverse_square ha hδ (.of_forall hk) hk₀).1
    hA hu hv hu₂ hv₂ hU hV₀

end NLW

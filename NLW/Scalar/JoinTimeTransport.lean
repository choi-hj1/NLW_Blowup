module

public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.JoinTimeJets
public import NLW.Scalar.JoinedError

import NLW.Scalar.JoinOrderGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first-order transport term in the time commutator

The time derivative of the joining symbol is supported where the temporal
input weight equals the full exponential. Two spatial Sobolev estimates for
the transport term give the comparison profile and the projected source norm.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "λ₀" => japaneseBracket

private theorem memLp_and_lpNorm_le_of_bound {μ : Measure ST}
    {u v : ST → ℂ} {c : ℝ} (hc : 0 ≤ c) (hu : AEStronglyMeasurable u μ)
    (hv : MemLp v 2 μ) (hle : ∀ᵐ z ∂μ, ‖u z‖ ≤ c * ‖v z‖) :
    MemLp u 2 μ ∧ lpNorm u 2 μ ≤ c * lpNorm v 2 μ := by
  have hm := hv.const_smul c
  have hcmp : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖(c • v) z‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hle
  refine ⟨hm.of_le hu hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • v) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_ae hu hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem timeWeylShiftIntegral_time_smul (ν : Measure Space)
    (q : ℝ × Space × Space → ℂ) (u : ST → ℂ) (b : ℝ → ℝ) (z : ST) :
    timeWeylShiftIntegral ν q (fun y ↦ b y.1 • u y) z =
      b z.1 • timeWeylShiftIntegral ν q u z := by
  simp only [timeWeylShiftIntegral, weylShiftIntegral, mul_smul_comm, integral_smul]

private theorem time_transport_multiplier_bound {h δ aStar a : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (ha : aStar ≤ a)
    (hstar : 1 ≤ Real.log (sourceScheduleScale h δ aStar)⁻¹) {D : ℝ} (hD : 0 ≤ D)
    (hderiv : ∀ ξ : Space, ‖joinSymbolDt h δ (a, ξ)‖ ≤
      D / Real.log (sourceScheduleScale h δ a)⁻¹)
    (f : ℝ → ℝ) (W : ST → ℝ) (w : ST → ℂ)
    (hsat : ∀ ξ : Space, (sourceScheduleScale h δ a ^ 4)⁻¹ ≤ λ₀ ξ →
      λ₀ ξ ≤ (sourceScheduleScale h δ a ^ 5)⁻¹ → W (a, ξ) = Real.exp (f a))
    (ξ : Space) :
    let H := sourceScheduleScale h δ
    let m := (sourceTimeWeight H a * Real.exp (f a)) * joinSymbolDt h δ (a, ξ)
    let c := D * (Real.log (H aStar)⁻¹) ^ (-(3 / 4) : ℝ)
    ‖m • w (a, ξ)‖ ≤ c * ‖W (a, ξ) • w (a, ξ)‖ ∧
    ‖(H a ^ 20 * λ₀ ξ ^ 4) • m • w (a, ξ)‖ ≤ c * ‖W (a, ξ) • w (a, ξ)‖ := by
  dsimp only
  let H := sourceScheduleScale h δ
  let L (t : ℝ) := Real.log (H t)⁻¹
  have hl : L aStar ≤ L a := by
    dsimp only [L, H]
    rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ha hδ) _
  have hp : 0 < L a := zero_lt_one.trans_le (hstar.trans hl)
  have hc : 0 ≤ D * L aStar ^ (-(3 / 4) : ℝ) :=
    mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans hstar) _)
  by_cases hband : (H a ^ 4)⁻¹ ≤ λ₀ ξ ∧ λ₀ ξ ≤ (H a ^ 5)⁻¹
  · have hfactor : sourceTimeWeight H a * ‖joinSymbolDt h δ (a, ξ)‖ ≤
        D * L aStar ^ (-(3 / 4) : ℝ) := calc
      _ ≤ L a ^ (1 / 4 : ℝ) * (D / L a) :=
        mul_le_mul_of_nonneg_left (hderiv ξ) (Real.rpow_nonneg hp.le _)
      _ = D * L a ^ (-(3 / 4) : ℝ) := by
        rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hp, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hstar) hl (by norm_num)) hD
    have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
    have hH₁ : H a ≤ 1 := (one_lt_inv₀ hH).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).mp hp) |>.le
    have hd4 := (join_transition_weight_bounds (h := h) (δ := δ) hH hH₁ hband.1 hband.2).2.2.2
    have hscaled : H a ^ 20 * λ₀ ξ ^ 4 ≤ 1 := by
      unfold d4 at hd4
      calc
        _ = (H a ^ 5 * λ₀ ξ) ^ 4 := by ring
        _ ≤ 1 := by linarith only [hd4]
    have hfirst : ‖(sourceTimeWeight H a * Real.exp (f a) * joinSymbolDt h δ (a, ξ)) •
        w (a, ξ)‖ ≤ D * L aStar ^ (-(3 / 4) : ℝ) * ‖W (a, ξ) • w (a, ξ)‖ := by
      rw [hsat ξ hband.1 hband.2]
      simp only [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (show 0 ≤ sourceTimeWeight H a from Real.rpow_nonneg hp.le _)]
      calc
        _ = (sourceTimeWeight H a * ‖joinSymbolDt h δ (a, ξ)‖) *
            (Real.exp (f a) * ‖w (a, ξ)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (by positivity)
    refine ⟨hfirst, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ H a ^ 20 * λ₀ ξ ^ 4 by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hscaled).trans hfirst
  · have hout : λ₀ ξ ≤ (H a ^ 4)⁻¹ ∨ (H a ^ 5)⁻¹ ≤ λ₀ ξ := by
      by_contra! h
      exact hband ⟨h.1.le, h.2.le⟩
    have hz : joinSymbolDt h δ (a, ξ) = 0 := by
      simpa only [iteratedDeriv_one, joinSymbolDt] using
        iteratedDeriv_joinSymbol_eq_zero_of_outside 1 (by decide) ξ hh hp hout
    rw [hz, mul_zero, zero_smul, smul_zero, norm_zero]
    exact ⟨mul_nonneg hc (norm_nonneg _), mul_nonneg hc (norm_nonneg _)⟩

/-- The first-order transport of the time derivative of the joining multiplier
has the full weighted comparison bound and belongs to both source components.
The spatial Fourier amplitude has order one with second and fourth shift moments.
The input is the localized, undifferentiated weighted field. -/
theorem exists_join_time_transport_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {h aStar : ℝ} (_hh : 0 < h)
      (ν : Measure ℝ) [SFinite ν] (σ : Measure Space) [SFinite σ]
      {A : Space → ℝ} {q : ℝ × Space × Space → ℂ} (_hq : Measurable q)
      (_hA : ∀ᵐ a ∂ν, ∀ᵐ z ∂σ, ∀ ξ, ‖q (a, z, ξ)‖ ≤ A z * λ₀ ξ)
      (_hmoment : ∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ A z * (2 * λ₀ z) ^ n) σ)
      {M : ℝ} (_hM : 0 ≤ M)
      (_hbound : ∀ n ∈ ({2, 4} : Set ℕ), (∫ z, A z * (2 * λ₀ z) ^ n ∂σ) ≤ M)
      {f : ℝ → ℝ} {WIn WOut : ST → ℝ} {w : ST → ℂ}
      (_hf : Measurable f) (_hWout : Measurable WOut)
      (_hw : Measurable w) (_ha : ∀ᵐ a ∂ν, aStar ≤ a)
      (_hstar : 1 ≤ Real.log (sourceScheduleScale h δ aStar)⁻¹)
      (_hsat : ∀ᵐ a ∂ν, ∀ ξ : Space, (sourceScheduleScale h δ a ^ 4)⁻¹ ≤ λ₀ ξ →
        λ₀ ξ ≤ (sourceScheduleScale h δ a ^ 5)⁻¹ → WIn (a, ξ) = Real.exp (f a))
      (_hWle : ∀ᵐ z ∂(ν.prod (volume : Measure Space)), 0 ≤ WOut z ∧ WOut z ≤ Real.exp (f z.1))
      (_hin : MemLp (fun z ↦ WIn z • w z) 2 (ν.prod (volume : Measure Space))),
    let μ := ν.prod (volume : Measure Space)
    let H := sourceScheduleScale h δ
    let F := timeWeylShiftIntegral σ q (fun z ↦ joinSymbolDt h δ z • w z)
    let bound := (2 * M * D * (Real.log (H aStar)⁻¹) ^ (-(3 / 4) : ℝ)) *
      lpNorm (fun z ↦ WIn z • w z) 2 μ
    MemLp (joinedErrorProfile H f F) 2 μ ∧
      lpNorm (joinedErrorProfile H f F) 2 μ ≤ bound ∧
      MemLp (sourceX0Profile H WOut F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ ∧
      sourceX μ H f WOut F ≤ bound := by
  obtain ⟨D, hD, hderiv⟩ := exists_joinSymbol_time_derivative_bounds δ
  refine ⟨D, hD, ?_⟩
  intro h aStar hh ν _ σ _ A q hq hA hmoment M hM hbound f WIn WOut w hf hWout hw
    ha hstar hsat hWle hin
  let μ := ν.prod (volume : Measure Space)
  let H := sourceScheduleScale h δ
  let L (a : ℝ) := Real.log (H a)⁻¹
  let c := D * L aStar ^ (-(3 / 4) : ℝ)
  let b (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let m (z : ST) := (δ / L z.1) * joinTimeProfile 1 (Real.log (λ₀ z.2) / L z.1 - 4)
  let v (z : ST) := m z • w z
  let u₀ (z : ST) := b z.1 • v z
  let u₄ (z : ST) := (H z.1 ^ 20 * b z.1) • v z
  let F := timeWeylShiftIntegral σ q (fun z ↦ joinSymbolDt h δ z • w z)
  let G := timeWeylShiftIntegral σ q v
  have hc : 0 ≤ c := mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans hstar) _)
  have hH : Measurable H :=
    (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hfreq : Measurable (fun z : ST ↦ λ₀ z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hL : Measurable L := Real.measurable_log.comp hH.inv
  have htime : Measurable (sourceTimeWeight H) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp hL
  have hb : Measurable b := htime.mul (Real.continuous_exp.measurable.comp hf)
  have hm : Measurable m := by
    have hl := hL.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
    exact (measurable_const.div hl).mul ((contDiff_joinTimeProfile 1).continuous.measurable.comp
      (((Real.measurable_log.comp hfreq).div hl).sub_const 4))
  have hv : Measurable v := hm.smul hw
  have hu₀ : Measurable u₀ := (hb.comp measurable_fst).smul hv
  have hu₄ : Measurable u₄ := (((hH.pow_const (20 : ℕ)).mul hb).comp measurable_fst).smul hv
  have hlate : ∀ᵐ a ∂ν, 1 ≤ L a := ha.mono fun a hat ↦ hstar.trans (by
    dsimp only [L, H]
    rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hat hδ) _)
  have hsymbol : ∀ᵐ a ∂ν, ∀ ξ : Space, m (a, ξ) = joinSymbolDt h δ (a, ξ) := by
    filter_upwards [hlate] with a hla ξ
    simpa only [m, L, H, iteratedDeriv_one, pow_one, joinSymbolDt] using
      (iteratedDeriv_joinSymbol_eq (h := h) (δ := δ) 1 ξ
        (zero_lt_one.trans_le hla).ne').symm
  have hF : F =ᵐ[μ] G := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae hsymbol] with z hz
    change weylShiftIntegral σ _ _ _ = weylShiftIntegral σ _ _ _
    unfold weylShiftIntegral
    apply integral_congr_ae
    exact Eventually.of_forall fun η ↦ by
      dsimp only [v]
      rw [hz (z.2 - η)]
  have hp₀₄ : ∀ᵐ z ∂μ,
      ‖u₀ z‖ ≤ c * ‖WIn z • w z‖ ∧
      ‖spatialFourierWeight 4 u₄ z‖ ≤ c * ‖WIn z • w z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae
      (ha.and (hsat.and (hsymbol.and hlate)))] with z hz
    obtain ⟨a, ξ⟩ := z
    obtain ⟨ha', hs, hj, hla⟩ := hz
    obtain ⟨h₀, h₄⟩ := time_transport_multiplier_bound hh hδ ha' hstar hD
      (fun x ↦ (hderiv h hh (a, x) hla).1) f WIn w hs ξ
    constructor
    · simpa only [u₀, v, hj, b, smul_smul] using h₀
    · have he : spatialFourierWeight 4 u₄ (a, ξ) =
          (H a ^ 20 * λ₀ ξ ^ 4) • (b a * joinSymbolDt h δ (a, ξ)) • w (a, ξ) := by
        simp only [spatialFourierWeight, u₄, v, hj, Real.rpow_ofNat, smul_smul]
        congr 1
        ring
      rw [he]
      exact h₄
  have h₀ := memLp_and_lpNorm_le_of_bound hc hu₀.aestronglyMeasurable hin
    (hp₀₄.mono fun _ hz ↦ hz.1)
  have h4m : Measurable (spatialFourierWeight 4 u₄) :=
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (4 : ℝ))).measurable.comp hfreq).smul hu₄
  have h₄ := memLp_and_lpNorm_le_of_bound hc h4m.aestronglyMeasurable hin
    (hp₀₄.mono fun _ hz ↦ hz.2)
  have hAm : ∀ᵐ a ∂ν, ∀ᵐ z ∂σ, ∀ ξ, ‖q (a, z, ξ)‖ ≤ A z * λ₀ ξ ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hA
  have hm₂ := hmoment 2 (by simp)
  have hm₄ := hmoment 4 (by simp)
  have hn₂ := hbound 2 (by simp)
  have hn₄ := hbound 4 (by simp)
  have hout₀ := memLp_timeWeylShiftIntegral (τ := ν) (ν := σ) 0 1 hq hu₀ hAm
    (by simpa only [zero_sub, abs_neg, abs_one, one_add_one_eq_two, Real.rpow_two] using hm₂)
    hM (by simpa only [zero_sub, abs_neg, abs_one, one_add_one_eq_two, Real.rpow_two] using hn₂)
    (by simpa only [spatialFourierWeight_zero] using h₀.1)
  have hout₃ := memLp_timeWeylShiftIntegral (τ := ν) (ν := σ) 4 1 hq hu₄ hAm
    (by convert hm₄ using 2; norm_num [Real.rpow_ofNat])
    hM (by convert hn₄ using 2; norm_num [Real.rpow_ofNat]) h₄.1
  let B₀ := sourceX0Profile H (fun z ↦ Real.exp (f z.1)) F
  let B₃ := terminalErrorHighProfile H f F
  have he₀ : B₀ =ᵐ[μ] spatialFourierWeight (0 - 1) (timeWeylShiftIntegral σ q u₀) := by
    filter_upwards [hF] with z hz
    rw [spatialFourierWeight, zero_sub, Real.rpow_neg_one,
      timeWeylShiftIntegral_time_smul σ q v b z]
    simp only [B₀, sourceX0Profile, hz, smul_smul, b]
    congr 1
    ring
  have he₃ : B₃ =ᵐ[μ] spatialFourierWeight (4 - 1) (timeWeylShiftIntegral σ q u₄) := by
    filter_upwards [hF] with z hz
    rw [spatialFourierWeight, show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat,
      timeWeylShiftIntegral_time_smul σ q v (fun a ↦ H a ^ 20 * b a) z]
    simp only [B₃, terminalErrorHighProfile, hz, smul_smul, b]
    congr 1
    ring
  have hm₀ := hout₀.1.ae_eq he₀.symm
  have hm₃ := hout₃.1.ae_eq he₃.symm
  have hn₀ : lpNorm B₀ 2 μ ≤ (M * c) * lpNorm (fun z ↦ WIn z • w z) 2 μ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae he₀, toReal_eLpNorm]
    simpa only [spatialFourierWeight_zero] using hout₀.2.trans
      (by rw [mul_assoc, spatialFourierWeight_zero]; exact mul_le_mul_of_nonneg_left h₀.2 hM)
  have hn₃ : lpNorm B₃ 2 μ ≤ (M * c) * lpNorm (fun z ↦ WIn z • w z) 2 μ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae he₃, toReal_eLpNorm]
    exact hout₃.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₄.2 hM)
  have hsum : joinedErrorProfile H f F = B₀ + B₃ := by
    funext z
    have hd : (λ₀ z.2)⁻¹ * d4 (H z.1) (λ₀ z.2) =
        (λ₀ z.2)⁻¹ + H z.1 ^ 20 * λ₀ z.2 ^ 3 := by
      unfold d4
      field_simp [(japaneseBracket_pos z.2).ne']
    simp only [joinedErrorProfile, B₀, B₃, sourceX0Profile, terminalErrorHighProfile,
      Pi.add_apply, hd, mul_add, add_smul, smul_add]
  have hFmeas : AEStronglyMeasurable F μ :=
    (measurable_timeWeylShiftIntegral (ν := σ) hq hv).aestronglyMeasurable.congr hF.symm
  have hlow : AEStronglyMeasurable (sourceX0Profile H WOut F) μ :=
    (htime.comp measurable_fst).aestronglyMeasurable.smul
      ((hWout.mul hfreq.inv).aestronglyMeasurable.smul hFmeas)
  have hle₀ : ∀ᵐ z ∂μ, ‖sourceX0Profile H WOut F z‖ ≤ ‖B₀ z‖ := by
    filter_upwards [hWle] with z hz
    have hi := inv_nonneg.mpr (japaneseBracket_pos z.2).le
    simp only [sourceX0Profile, B₀, norm_smul, Real.norm_of_nonneg (mul_nonneg hz.1 hi),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hi)]
    gcongr
    exact hz.2
  have hhigh : sourceHighProfile H f F = (sourceHighSet H).indicator B₃ := rfl
  have hmp₃ := hm₃.indicator (measurableSet_sourceHighSet hH).nullMeasurableSet
  have hle₃ : ∀ᵐ z ∂μ, ‖sourceHighProfile H f F z‖ ≤ ‖B₃ z‖ := by
    rw [hhigh]
    exact Eventually.of_forall (norm_indicator_le_norm_self B₃)
  have hX₀ := memLp_and_lpNorm_le_of_bound zero_le_one hlow hm₀
    (by simpa only [one_mul] using hle₀)
  have hX₃ := memLp_and_lpNorm_le_of_bound zero_le_one (hhigh ▸ hmp₃.aestronglyMeasurable) hm₃
    (by simpa only [one_mul] using hle₃)
  have hbnd := add_le_add hn₀ hn₃
  rw [← add_mul, ← two_mul] at hbnd
  change MemLp (joinedErrorProfile H f F) 2 μ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨hsum ▸ hm₀.add hm₃, ?_, hX₀.1, hX₃.1, ?_⟩
  · rw [hsum]
    exact (lpNorm_add_le hm₀ (by norm_num)).trans (hbnd.trans_eq (by dsimp [c]; ring))
  · unfold sourceX sourceX0 sourceXHigh
    exact (add_le_add (by simpa only [one_mul] using hX₀.2)
      (by simpa only [one_mul] using hX₃.2)).trans (hbnd.trans_eq (by dsimp [c]; ring))

/-- The Fourier kernels of a first-order differential operator in the midpoint
representation. The linear kernel includes the Fourier factor of the derivative. -/
@[expose] noncomputable def joinTransportAmplitude (c₀ : ST → ℂ) (c₁ : ST → Space →L[ℝ] ℂ)
    (p : ℝ × Space × Space) : ℂ :=
  c₀ (p.1, p.2.1) + c₁ (p.1, p.2.1) (p.2.2 - (1 / 2 : ℝ) • p.2.1)

/-- The midpoint representation evaluates the first-order kernel at the
input frequency of the convolution. -/
theorem timeWeylShiftIntegral_joinTransportAmplitude (σ : Measure Space)
    (c₀ : ST → ℂ) (c₁ : ST → Space →L[ℝ] ℂ) (v : ST → ℂ) (p : ST) :
    timeWeylShiftIntegral σ (joinTransportAmplitude c₀ c₁) v p =
      ∫ z, (c₀ (p.1, z) + c₁ (p.1, z) (p.2 - z)) * v (p.1, p.2 - z) ∂σ := by
  unfold timeWeylShiftIntegral weylShiftIntegral
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    dsimp only [joinTransportAmplitude]
    rw [sub_sub, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

/-- Jointly measurable Fourier coefficient kernels give a measurable
midpoint amplitude. -/
theorem measurable_joinTransportAmplitude
    {c₀ : ST → ℂ} {c₁ : ST → Space →L[ℝ] ℂ}
    (hc₀ : Measurable c₀) (hc₁ : @Measurable ST (Space →L[ℝ] ℂ) _ (borel _) c₁) :
    Measurable (joinTransportAmplitude c₀ c₁) := by
  let : MeasurableSpace (Space →L[ℝ] ℂ) := borel _
  let : BorelSpace (Space →L[ℝ] ℂ) := ⟨rfl⟩
  have hp : Measurable (fun p : ℝ × Space × Space ↦ (p.1, p.2.1)) := by fun_prop
  have hξ : Measurable (fun p : ℝ × Space × Space ↦ p.2.2 - (1 / 2 : ℝ) • p.2.1) := by
    fun_prop
  have he : Continuous (fun p : (Space →L[ℝ] ℂ) × Space ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc₀.comp hp).add (he.measurable.comp ((hc₁.comp hp).prodMk hξ))

/-- The order-one amplitude envelope costs at most one extra coefficient
shift moment in the midpoint representation. -/
theorem norm_joinTransportAmplitude_le (c₀ : ST → ℂ) (c₁ : ST → Space →L[ℝ] ℂ)
    (a : ℝ) (z ξ : Space) :
    ‖joinTransportAmplitude c₀ c₁ (a, z, ξ)‖ ≤
      (‖c₀ (a, z)‖ + (1 + λ₀ z / 2) * ‖c₁ (a, z)‖) * λ₀ ξ := by
  have hshift : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ (1 + λ₀ z / 2) * λ₀ ξ := calc
    _ ≤ ‖ξ‖ + ‖(1 / 2 : ℝ) • z‖ := norm_sub_le _ _
    _ ≤ λ₀ ξ + λ₀ z / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add (norm_le_japaneseBracket ξ) (by
        linarith only [norm_le_japaneseBracket z])
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add_right
        (le_mul_of_one_le_right (div_nonneg (japaneseBracket_pos z).le (by norm_num : (0 : ℝ) ≤ 2))
          (one_le_japaneseBracket ξ)) _
  calc
    _ ≤ ‖c₀ (a, z)‖ + ‖c₁ (a, z) (ξ - (1 / 2 : ℝ) • z)‖ := norm_add_le _ _
    _ ≤ ‖c₀ (a, z)‖ * λ₀ ξ + ‖c₁ (a, z)‖ * ((1 + λ₀ z / 2) * λ₀ ξ) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_japaneseBracket ξ))
        (((c₁ (a, z)).le_opNorm _).trans (mul_le_mul_of_nonneg_left hshift (norm_nonneg _)))
    _ = _ := by ring

end NLW

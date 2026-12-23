module

public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinedSchedule

import NLW.Scalar.BackwardCoordinates
import all NLW.Scalar.BackwardSlope
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Backward input weights for the smoothing error

The smoothing part of the joining multiplier is controlled by the full-frequency
source profile. Four powers of scale and frequency suffice for the four
backward wave pairs, leaving any additional prescribed power of the scale.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

variable {A t K : ℕ → ℝ} {h δ γ C : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f" => smoothLevelLimit γ (δ / 32) A t
local notation "B" => (fun i ↦ A i - Real.sqrt (A i))
local notation "N[" hB "]" => (fun a ↦ Finset.card (sourceActiveLevels B hB a))
local notation "W[" hB "]" =>
  sourcePlusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C

/-- The actual Fourier cutoff error is jointly measurable in time and frequency. -/
theorem measurable_joinError (χ : 𝓢(Space, ℂ)) (h δ : ℝ) :
    Measurable (fun z : ℝ × Space ↦ joinError χ h δ z.1 z.2) := by
  have hker : Measurable (Function.uncurry (fun _ : ℝ ↦
      ((𝓕 χ : 𝓢(Space, ℂ)) : Space → ℂ))) :=
    (𝓕 χ : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_snd
  have hp : Measurable (Function.uncurry (fun a : ℝ ↦ fun x : Space ↦
      (joinSymbol h δ (a, x) : ℂ))) :=
    Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)
  exact (measurable_complexConvolution hker hp).sub hp

/-- Multiplying the source by a smoothing symbol controlled with the active-level
loss bounds each backward input profile by the full-frequency source profile.
The fourth inverse scale power and fourth frequency power cover all four pairs. -/
theorem norm_terminalInputProfile_mul_le_sourceX0Profile
    {W : ℝ × Space → ℝ} {F : ℝ × Space → ℂ} {z : ℝ × Space} {e : ℂ}
    {D : ℝ} (hD : 0 ≤ D) (R N : ℕ)
    (hH₀ : 0 < H z.1) (hH₁ : H z.1 ≤ 1) (hW₀ : 0 < W z)
    (hW : Real.exp (f z.1) ≤ W z * H z.1 ^ (-((N : ℝ) / 32)))
    (he : H z.1 ^ (-((N : ℝ) / 32)) * ‖e‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹)
    {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) :
    ‖terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun x ↦ e * F x) z‖ ≤
      (D * H z.1 ^ R) * ‖sourceX0Profile H W F z‖ := by
  have ⟨hl, hj⟩ : (-4 : ℤ) ≤ p.2 ∧ p.1 ≤ 4 := by
    simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  let lam := japaneseBracket z.2
  have hL : 0 < lam := japaneseBracket_pos z.2
  have hscale : H z.1 ^ p.2 * H z.1 ^ (R + 4) ≤ H z.1 ^ R := calc
    _ ≤ H z.1 ^ (-4 : ℤ) * H z.1 ^ (R + 4) :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hH₀ hH₁ hl)
        (pow_nonneg hH₀.le _)
    _ = _ := by
      rw [← zpow_natCast, ← zpow_add₀ hH₀.ne']
      push_cast
      rw [show (-4 : ℤ) + (R + 4) = (R : ℤ) by ring, zpow_natCast]
  have hfreq : lam ^ p.1 * (lam ^ (4 : ℕ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hL (4 : ℕ)), ← zpow_natCast]
    exact zpow_le_zpow_right₀ (one_le_japaneseBracket z.2) hj
  have habs : Real.exp (f z.1) * ‖e‖ ≤ W z * (D * H z.1 ^ (R + 4) * (lam ^ (4 : ℕ))⁻¹) :=
    calc
      _ ≤ (W z * H z.1 ^ (-((N : ℝ) / 32))) * ‖e‖ :=
        mul_le_mul_of_nonneg_right hW (norm_nonneg _)
      _ = W z * (H z.1 ^ (-((N : ℝ) / 32)) * ‖e‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he hW₀.le
  have hprod : H z.1 ^ p.2 * lam ^ p.1 * (Real.exp (f z.1) * ‖e‖) ≤
      D * H z.1 ^ R * W z := calc
    _ ≤ H z.1 ^ p.2 * lam ^ p.1 * (W z * (D * H z.1 ^ (R + 4) * (lam ^ (4 : ℕ))⁻¹)) :=
      mul_le_mul_of_nonneg_left habs (mul_nonneg (zpow_pos hH₀ _).le (zpow_pos hL _).le)
    _ = (D * W z) * ((H z.1 ^ p.2 * H z.1 ^ (R + 4)) * (lam ^ p.1 * (lam ^ (4 : ℕ))⁻¹)) := by
      ring
    _ ≤ (D * W z) * (H z.1 ^ R * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hscale hfreq
          (mul_nonneg (zpow_pos hL _).le (inv_nonneg.mpr (pow_nonneg hL.le _)))
          (pow_nonneg hH₀.le _))
        (mul_nonneg hD hW₀.le)
    _ = _ := by ring
  have htime : 0 ≤ sourceTimeWeight H z.1 := Real.rpow_nonneg
    (Real.log_nonneg ((one_le_inv₀ hH₀).2 hH₁)) _
  have hwave : 0 ≤ backwardWaveWeight h δ γ A t p.2 z.1 :=
    mul_nonneg (mul_nonneg htime (Real.exp_nonneg _)) (zpow_pos hH₀ _).le
  have hback : 0 ≤ backwardWaveWeight h δ γ A t p.2 z.1 * lam ^ (p.1 - 1) :=
    mul_nonneg hwave (zpow_pos hL _).le
  have hsource : 0 ≤ W z * lam⁻¹ := mul_nonneg hW₀.le (inv_nonneg.mpr hL.le)
  simp only [terminalInputProfile, one_smul, sourceX0Profile, norm_smul]
  rw [Real.norm_of_nonneg hback, Real.norm_of_nonneg htime, Real.norm_of_nonneg hsource,
    norm_mul e (F z), backwardWaveWeight, zpow_sub₀ hL.ne', zpow_one]
  calc
    _ = (sourceTimeWeight H z.1 * lam⁻¹ * ‖F z‖) *
        (H z.1 ^ p.2 * lam ^ p.1 * (Real.exp (f z.1) * ‖e‖)) := by ring
    _ ≤ (sourceTimeWeight H z.1 * lam⁻¹ * ‖F z‖) * (D * H z.1 ^ R * W z) :=
      mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg htime (inv_nonneg.mpr hL.le)) (norm_nonneg _))
    _ = _ := by ring

/-- The scheduled plus weight is measurable and strictly positive for the smooth increments. -/
private theorem measurable_pos_joined_sourcePlusWeight
    (ht : ∀ i, 0 < t i) (hB : Tendsto B atTop atTop) :
    Measurable W[hB] ∧ ∀ z, 0 < W[hB] z := by
  unfold sourcePlusWeight thresholdWeightPlus
  exact measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C⁻¹

/-- On a positive delayed tail the schedule scale lies strictly between zero and one. -/
private theorem ae_joined_scale_lt_one {μ : Measure (ℝ × Space)} {aStar : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (haStar : 0 ≤ aStar)
    (ha : ∀ᵐ z ∂μ, aStar < z.1) :
    ∀ᵐ z ∂μ, H z.1 < 1 := by
  filter_upwards [ha] with z hz
  have hexp : Real.exp (-δ * z.1) < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul]
    exact neg_neg_of_pos (mul_pos hδ (haStar.trans_lt hz))
  rw [sourceScheduleScale]
  exact (mul_lt_of_lt_one_right hh hexp).trans_le hh₁

/-- Decoding an L² coordinate gives a measurable field with square-integrable X₀ profile. -/
private theorem decoded_sourceX0_memLp
    {S g : ℝ → ℝ} {W : ℝ × Space → ℝ} {μ : Measure (ℝ × Space)}
    (hS : Measurable S) (hg : Measurable g) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < S z.1 ∧ S z.1 < 1 ∧ 0 < W z)
    (u : Lp ℂ 2 μ) :
    AEStronglyMeasurable (sourceDecode S g W u) μ ∧
      MemLp (sourceX0Profile S W (sourceDecode S g W u)) 2 μ :=
  ⟨aestronglyMeasurable_sourceDecode (U := (u : ℝ × Space → ℂ)) hS hg hW
      (Lp.aestronglyMeasurable u),
    (sourceDecode_lp_rep hS hg hW hpos u).1.1⟩

/-- The terminal input weights preserve almost-everywhere strong measurability. -/
private theorem aestronglyMeasurable_terminalInputProfile_one
    {μ : Measure (ℝ × Space)} {G : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hlim : Tendsto A atTop atTop) (p : ℤ × ℤ)
    (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (terminalInputProfile h δ γ A t p (fun _ ↦ 1) G) μ := by
  have hfreq : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  change AEStronglyMeasurable (fun z ↦
    (backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1)) •
      ((1 : ℝ) • G z)) μ
  simp only [one_smul]
  exact (((measurable_backwardWaveWeight ht hlim p.2).comp measurable_fst).mul
    (hfreq.pow_const (p.1 - 1))).aestronglyMeasurable.smul hG

/-- The pointwise estimate applies to a multiplier evaluated at each frequency. -/
private theorem norm_terminalInputProfile_mul_le_tail
    {W : ℝ × Space → ℝ} {F e : ℝ × Space → ℂ} {z : ℝ × Space}
    {aStar D : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (ha : aStar ≤ z.1)
    (hD : 0 ≤ D) (R N : ℕ) (hH : H z.1 ≤ 1) (hW₀ : 0 < W z)
    (hW : Real.exp (f z.1) ≤ W z * H z.1 ^ (-((N : ℝ) / 32)))
    (he : H z.1 ^ (-((N : ℝ) / 32)) * ‖e z‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹)
    {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) :
    ‖terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun x ↦ e x * F x) z‖ ≤
      (D * H aStar ^ R) * ‖sourceX0Profile H W F z‖ := by
  have hscale₀ : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  have hscale_le : H z.1 ≤ H aStar := by
    simp only [sourceScheduleScale]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hδ))) hh.le
  have hprofile :
      terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun x ↦ e x * F x) z =
        terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun x ↦ e z * F x) z := by
    simp only [terminalInputProfile]
  rw [hprofile]
  exact (norm_terminalInputProfile_mul_le_sourceX0Profile
    (A := A) (t := t) (γ := γ) (W := W) (F := F) (e := e z)
    hD R N hscale₀ hH hW₀ hW he hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscale₀.le hscale_le R) hD)
      (norm_nonneg _))

/-- A pointwise bound by a nonnegative multiple of an L² profile yields both L² conclusions. -/
private theorem memLp_and_lpNorm_le_mul_of_ae_norm_le
    {μ : Measure (ℝ × Space)} {P Q : ℝ × Space → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hP : AEStronglyMeasurable P μ) (hQ : MemLp Q 2 μ)
    (hle : ∀ᵐ z ∂μ, ‖P z‖ ≤ c * ‖Q z‖) :
    MemLp P 2 μ ∧ lpNorm P 2 μ ≤ c * lpNorm Q 2 μ := by
  have hmajor : MemLp (c • Q) 2 μ := hQ.const_smul c
  have hcmp : ∀ᵐ z ∂μ, ‖P z‖ ≤ ‖(c • Q) z‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hle
  refine ⟨hmajor.of_le hP hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • Q) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hP hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

/-- The delayed-tail multiplier estimate for a measurable source with finite X₀ norm. -/
private theorem memLp_terminalInputProfile_mul_of_sourceX0
    {μ : Measure (ℝ × Space)} {W : ℝ × Space → ℝ} {F e : ℝ × Space → ℂ}
    {N : ℝ → ℕ} {aStar D : ℝ}
    (ht : ∀ i, 0 < t i) (hlim : Tendsto A atTop atTop)
    (hh : 0 < h) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (R : ℕ)
    (ha : ∀ᵐ z ∂μ, aStar < z.1) (hscale : ∀ᵐ z ∂μ, H z.1 < 1)
    (hW₀ : ∀ z, 0 < W z)
    (hW : ∀ᵐ z ∂μ, Real.exp (f z.1) ≤ W z * H z.1 ^ (-((N z.1 : ℝ) / 32)))
    (he : ∀ᵐ z ∂μ, H z.1 ^ (-((N z.1 : ℝ) / 32)) * ‖e z‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹)
    (heM : AEStronglyMeasurable e μ) (hF : AEStronglyMeasurable F μ)
    (h0 : MemLp (sourceX0Profile H W F) 2 μ) :
    ∀ p ∈ backwardWavePairs,
      MemLp (terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun z ↦ e z * F z)) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p (fun _ ↦ 1) (fun z ↦ e z * F z)) 2 μ ≤
        (D * H aStar ^ R) * sourceX0 μ H W F := by
  intro p hp
  have hc : 0 ≤ D * H aStar ^ R := mul_nonneg hD
    (pow_nonneg (mul_pos hh (Real.exp_pos _)).le R)
  have hG : AEStronglyMeasurable (fun z ↦ e z * F z) μ := heM.mul hF
  unfold sourceX0
  refine memLp_and_lpNorm_le_mul_of_ae_norm_le hc
    (aestronglyMeasurable_terminalInputProfile_one ht hlim p hG) h0 ?_
  filter_upwards [ha, hscale, hW, he] with z haz hsz hWz hez
  exact norm_terminalInputProfile_mul_le_tail hh hδ haz.le hD R (N z.1) hsz.le
    (hW₀ z) hWz hez hp

/-- The multiplier estimate applied to the decoded representative of an L² coordinate. -/
private theorem memLp_terminalInputProfile_mul_decode
    {μ : Measure (ℝ × Space)} {W : ℝ × Space → ℝ} {e : ℝ × Space → ℂ}
    {N : ℝ → ℕ} {aStar D : ℝ}
    (ht : ∀ i, 0 < t i) (hlim : Tendsto A atTop atTop)
    (hh : 0 < h) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (R : ℕ)
    (ha : ∀ᵐ z ∂μ, aStar < z.1) (hscale : ∀ᵐ z ∂μ, H z.1 < 1)
    (hWm : Measurable W) (hW₀ : ∀ z, 0 < W z)
    (hW : ∀ᵐ z ∂μ, Real.exp (f z.1) ≤ W z * H z.1 ^ (-((N z.1 : ℝ) / 32)))
    (he : ∀ᵐ z ∂μ, H z.1 ^ (-((N z.1 : ℝ) / 32)) * ‖e z‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹)
    (heM : AEStronglyMeasurable e μ) (u : Lp ℂ 2 μ) :
    ∀ p ∈ backwardWavePairs,
      MemLp (terminalInputProfile h δ γ A t p (fun _ ↦ 1)
        (fun z ↦ e z * sourceDecode H f W u z)) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p (fun _ ↦ 1)
        (fun z ↦ e z * sourceDecode H f W u z)) 2 μ ≤
        (D * H aStar ^ R) * sourceX0 μ H W (sourceDecode H f W u) := by
  have hH : Measurable H :=
    (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable
  have hf : Measurable f := (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z :=
    hscale.mono fun z hz ↦ ⟨mul_pos hh (Real.exp_pos _), hz, hW₀ z⟩
  have hdec := decoded_sourceX0_memLp hH hf hWm hpos u
  exact memLp_terminalInputProfile_mul_of_sourceX0
    (F := sourceDecode H f W u) ht hlim hh hδ hD R ha hscale hW₀ hW he heM hdec.1 hdec.2

/-- The smoothing multiplier -e_s sends a decoded source into each of the
four backward input spaces for the same smooth schedule. After the delayed
tail estimate at orders 4 and R + 4, the bound retains H(aStar)^R and
uses only the X₀ part of the source norm. -/
theorem memLp_terminalInputProfile_neg_joinError
    {μ : Measure (ℝ × Space)} (χ : 𝓢(Space, ℂ))
    (ht : ∀ i, 0 < t i) (hlim : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    {aStar D : ℝ} (haStar : 0 ≤ aStar) (hD : 0 ≤ D) (R : ℕ)
    (ha : ∀ᵐ z ∂μ, aStar < z.1)
    (hW : ∀ᵐ z ∂μ, Real.exp (f z.1) ≤ W[hB] z * H z.1 ^ (-((N[hB] z.1 : ℝ) / 32)))
    (he : ∀ᵐ z ∂μ, H z.1 ^ (-((N[hB] z.1 : ℝ) / 32)) * ‖joinError χ h δ z.1 z.2‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹)
    (u : Lp ℂ 2 μ) :
    let F := sourceDecode H f W[hB] u
    let G := fun z ↦ -joinError χ h δ z.1 z.2 * F z
    ∀ p ∈ backwardWavePairs,
      MemLp (terminalInputProfile h δ γ A t p (fun _ ↦ 1) G) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p (fun _ ↦ 1) G) 2 μ ≤
        (D * H aStar ^ R) * sourceX0 μ H W[hB] F := by
  dsimp only
  have hweight : Measurable W[hB] ∧ ∀ z, 0 < W[hB] z :=
    measurable_pos_joined_sourcePlusWeight (K := K) (γ := γ) (h := h) (δ := δ) (C := C) ht hB
  have hscale : ∀ᵐ z ∂μ, H z.1 < 1 := ae_joined_scale_lt_one hh hh₁ hδ haStar ha
  have heM := (measurable_joinError χ h δ).neg.aestronglyMeasurable (μ := μ)
  have he' : ∀ᵐ z ∂μ, H z.1 ^ (-((N[hB] z.1 : ℝ) / 32)) * ‖-joinError χ h δ z.1 z.2‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹ := by
    simpa only [norm_neg] using he
  exact memLp_terminalInputProfile_mul_decode
    (W := W[hB]) (N := N[hB]) (e := fun z ↦ -joinError χ h δ z.1 z.2)
    ht hlim hh hδ.le hD R ha hscale hweight.1 hweight.2 hW he' heM u

end NLW

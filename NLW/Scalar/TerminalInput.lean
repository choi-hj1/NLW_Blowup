module

public import NLW.Scalar.BackwardSlope
public import NLW.Scalar.SourceBall

import all NLW.Scalar.BackwardSlope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # High-frequency source input for the backward wave estimate

The cutoff part of the source in Section 9.3 lies in each of the four weighted Fourier spaces needed
by the backward wave inverse.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted Fourier input at wave order `j` and scale exponent `l`,
with the cutoff multiplier applied to the source. -/
@[expose] noncomputable def terminalInputProfile (h δ γ : ℝ) (A t : ℕ → ℝ)
    (p : ℤ × ℤ) (m : ℝ × Space → ℝ) (F : ℝ × Space → E) (z : ℝ × Space) : E :=
  (backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1)) •
    (m z • F z)

private theorem memLp_and_lpNorm_le_of_bounded_smul {μ : Measure (ℝ × Space)}
    {u v : ℝ × Space → E} {q : ℝ × Space → ℝ}
    (hv : MemLp v 2 μ) (hq : Measurable q) (hq₁ : ∀ᵐ z ∂μ, ‖q z‖ ≤ 1)
    (heq : u =ᵐ[μ] fun z ↦ q z • v z) :
    MemLp u 2 μ ∧ lpNorm u 2 μ ≤ lpNorm v 2 μ := by
  have hm := (hq.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr heq.symm
  have hle : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖ := by
    filter_upwards [heq, hq₁] with z hz hqz
    rw [hz, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hqz
  refine ⟨hv.of_le hm hle, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hm hle)

private theorem terminalInputProfile_shift {h δ γ : ℝ} {A t : ℕ → ℝ}
    (m : ℝ × Space → ℝ) (F : ℝ × Space → E) (j l : ℤ) (z : ℝ × Space)
    (hpos : 0 < sourceScheduleScale h δ z.1) :
    terminalInputProfile h δ γ A t (j - 1, l - 4) m F z =
      (sourceScheduleScale h δ z.1 ^ (-4 : ℤ) / japaneseBracket z.2) •
        terminalInputProfile h δ γ A t (j, l) m F z := by
  simp only [terminalInputProfile, backwardWaveWeight, ← mul_smul]
  congr 1
  rw [zpow_sub₀ hpos.ne' l, zpow_neg,
    zpow_sub₀ (japaneseBracket_pos z.2).ne' (j - 1), zpow_one]
  simp only [div_eq_mul_inv]
  ring

/-- A measurable cutoff supported at `λ ≥ H⁻⁴` sends a source with both
square-integrable `X` profiles to all four backward wave input spaces, with
each norm bounded by the source norm with constant one. -/
theorem memLp_terminalInputProfile_and_lpNorm_le_sourceX
    {μ : Measure (ℝ × Space)} {h δ γ : ℝ} {A t : ℕ → ℝ}
    {W m : ℝ × Space → ℝ} {F : ℝ × Space → E}
    (hm : Measurable m) (hm₁ : ∀ᵐ z ∂μ, ‖m z‖ ≤ 1)
    (hscale : ∀ᵐ z ∂μ, 0 < sourceScheduleScale h δ z.1 ∧ sourceScheduleScale h δ z.1 ≤ 1)
    (hsupp : ∀ᵐ z ∂μ, m z ≠ 0 →
      sourceScheduleScale h δ z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2)
    (hW : ∀ᵐ z ∂μ, sourceScheduleScale h δ z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2 →
      W z = Real.exp (smoothLevelLimit γ (δ / 32) A t z.1))
    (h0 : MemLp (sourceX0Profile (sourceScheduleScale h δ) W F) 2 μ)
    (hhigh : MemLp (sourceHighProfile (sourceScheduleScale h δ)
      (smoothLevelLimit γ (δ / 32) A t) F) 2 μ) :
    ∀ p ∈ backwardWavePairs, MemLp (terminalInputProfile h δ γ A t p m F) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p m F) 2 μ ≤
        sourceX μ (sourceScheduleScale h δ) (smoothLevelLimit γ (δ / 32) A t) W F := by
  let H := sourceScheduleScale h δ
  let f := smoothLevelLimit γ (δ / 32) A t
  let r := fun z : ℝ × Space ↦ H z.1 ^ (-4 : ℤ) / japaneseBracket z.2
  have hH : Measurable H :=
    (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hfreq : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hr : Measurable r := ((hH.comp measurable_fst).pow_const (-4 : ℤ)).div hfreq
  have hrm₁ : ∀ᵐ z ∂μ, ‖r z * m z‖ ≤ 1 := by
    filter_upwards [hm₁, hscale, hsupp] with z hmz hz hs
    by_cases hzero : m z = 0
    · simp only [hzero, mul_zero, norm_zero, zero_le_one]
    have hr₀ : 0 ≤ r z := div_nonneg (zpow_pos hz.1 _).le (japaneseBracket_pos z.2).le
    have hr₁ : r z ≤ 1 := (div_le_one (japaneseBracket_pos z.2)).2 (hs hzero)
    rw [norm_mul, Real.norm_of_nonneg hr₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr₁).trans hmz
  have he0 : ∀ᵐ z ∂μ, terminalInputProfile h δ γ A t (0, 0) m F z =
      m z • sourceX0Profile H W F z := by
    filter_upwards [hsupp, hW] with z hs hw
    by_cases hzero : m z = 0
    · simp only [terminalInputProfile, hzero, zero_smul, smul_zero]
    rw [sourceX0Profile, hw (hs hzero)]
    simp only [terminalInputProfile, backwardWaveWeight, zero_sub, zpow_zero, mul_one,
      zpow_neg_one, ← mul_smul]
    congr 1
    ring
  have hehigh : ∀ᵐ z ∂μ, terminalInputProfile h δ γ A t (4, 20) m F z =
      m z • sourceHighProfile H f F z := by
    filter_upwards [hscale, hsupp] with z hz hs
    by_cases hzero : m z = 0
    · simp only [terminalInputProfile, hzero, zero_smul, smul_zero]
    have hcut : z ∈ sourceHighSet H := by
      change (H z.1 ^ 2)⁻¹ ≤ japaneseBracket z.2
      calc
        (H z.1 ^ 2)⁻¹ = (H z.1)⁻¹ ^ (2 : ℕ) := (inv_pow _ _).symm
        _ ≤ (H z.1)⁻¹ ^ (4 : ℕ) :=
          pow_le_pow_right₀ ((one_le_inv₀ hz.1).2 hz.2) (by norm_num)
        _ = H z.1 ^ (-4 : ℤ) := by simp only [zpow_neg, zpow_ofNat, inv_pow]
        _ ≤ _ := hs hzero
    rw [sourceHighProfile, Set.indicator_of_mem hcut]
    norm_num [terminalInputProfile, backwardWaveWeight, ← mul_smul]
    congr 1
    ring
  have hmain (p : ℤ × ℤ) (v : ℝ × Space → E) (hv : MemLp v 2 μ)
      (hvX : lpNorm v 2 μ ≤ sourceX μ H f W F)
      (he : ∀ᵐ z ∂μ, terminalInputProfile h δ γ A t p m F z = m z • v z) :
      (MemLp (terminalInputProfile h δ γ A t p m F) 2 μ ∧
        lpNorm (terminalInputProfile h δ γ A t p m F) 2 μ ≤ sourceX μ H f W F) ∧
      (MemLp (terminalInputProfile h δ γ A t (p.1 - 1, p.2 - 4) m F) 2 μ ∧
        lpNorm (terminalInputProfile h δ γ A t (p.1 - 1, p.2 - 4) m F) 2 μ ≤
          sourceX μ H f W F) := by
    have heshift : ∀ᵐ z ∂μ,
        terminalInputProfile h δ γ A t (p.1 - 1, p.2 - 4) m F z = (r z * m z) • v z := by
      filter_upwards [hscale, he] with z hz hez
      rw [terminalInputProfile_shift m F p.1 p.2 z hz.1, show (p.1, p.2) = p from rfl, hez]
      exact (mul_smul (r z) (m z) (v z)).symm
    obtain ⟨ha, haX⟩ := memLp_and_lpNorm_le_of_bounded_smul hv hm hm₁ he
    obtain ⟨hb, hbX⟩ := memLp_and_lpNorm_le_of_bounded_smul hv (hr.mul hm) hrm₁ heshift
    exact ⟨⟨ha, haX.trans hvX⟩, ⟨hb, hbX.trans hvX⟩⟩
  have hlo := hmain (0, 0) (sourceX0Profile H W F) h0
    (le_add_of_nonneg_right lpNorm_nonneg) he0
  have hhi := hmain (4, 20) (sourceHighProfile H f F) hhigh
    (le_add_of_nonneg_left lpNorm_nonneg) hehigh
  intro p hp
  simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hlo.1
  · exact hhi.1
  · exact hlo.2
  · exact hhi.2

/-- The same four backward input estimates for the Fourier representative decoded from a source
coordinate, bounded by its paper source norm. -/
theorem memLp_terminalInputProfile_and_lpNorm_le_sourceXNorm
    {μ : Measure (ℝ × Space)} {h δ γ : ℝ} {A t : ℕ → ℝ}
    {W m : ℝ × Space → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hWmeas : Measurable W)
    (hpos : ∀ᵐ z ∂μ,
      0 < sourceScheduleScale h δ z.1 ∧ sourceScheduleScale h δ z.1 < 1 ∧ 0 < W z)
    (hm : Measurable m) (hm₁ : ∀ᵐ z ∂μ, ‖m z‖ ≤ 1)
    (hsupp : ∀ᵐ z ∂μ, m z ≠ 0 →
      sourceScheduleScale h δ z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2)
    (hW : ∀ᵐ z ∂μ, sourceScheduleScale h δ z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2 →
      W z = Real.exp (smoothLevelLimit γ (δ / 32) A t z.1))
    (u : Lp ℂ 2 μ) :
    let H := sourceScheduleScale h δ
    let f := smoothLevelLimit γ (δ / 32) A t
    let F := sourceDecode H f W u
    ∀ p ∈ backwardWavePairs, MemLp (terminalInputProfile h δ γ A t p m F) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p m F) 2 μ ≤ sourceXNorm μ H f W u := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (show Continuous (sourceScheduleScale h δ) by unfold sourceScheduleScale; fun_prop).measurable
  have hf := (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous.measurable
  obtain ⟨⟨h0, hhigh⟩, _⟩ := sourceDecode_lp_rep hH hf hWmeas hpos u
  exact memLp_terminalInputProfile_and_lpNorm_le_sourceX hm hm₁
    (hpos.mono fun _ hz ↦ ⟨hz.1, hz.2.1.le⟩) hsupp hW h0 hhigh

end NLW

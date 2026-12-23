module

public import NLW.Scalar.SourceNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Definiteness of the weighted source norms (2.27) -/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

/-- The fourth root of the logarithm of the inverse scale is strictly positive
when the scale lies strictly between zero and one. -/
theorem sourceTimeWeight_pos {H : ℝ → ℝ} {a : ℝ} (hH : 0 < H a) (hH₁ : H a < 1) :
    0 < sourceTimeWeight H a :=
  Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hH).2 hH₁)) _

/-- The exponential scale of the paper gives a strictly positive source time weight at every time
above `Real.log h / δ`. -/
theorem sourceTimeWeight_pos_of_log_div_lt {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ha : Real.log h / δ < a) :
    0 < sourceTimeWeight (fun t ↦ h * Real.exp (-δ * t)) a := by
  have hlate : Real.log h < δ * a := by
    simpa only [mul_comm a δ] using (div_lt_iff₀ hδ).mp ha
  apply sourceTimeWeight_pos (mul_pos hh (Real.exp_pos _))
  change h * Real.exp (-δ * a) < 1
  rw [← Real.exp_log hh, ← Real.exp_add, Real.exp_lt_one_iff, neg_mul, ← sub_eq_add_neg]
  exact sub_neg.mpr hlate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ} {F : ℝ × Space → E}

/-- On its weighted L² domain, `sourceX0` vanishes exactly when the source
vanishes almost everywhere when the scale lies in `(0, 1)` and the weight is
positive almost everywhere. -/
theorem sourceX0_eq_zero_iff
    (hscale : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1) (hW : ∀ᵐ z ∂μ, 0 < W z)
    (h₀ : MemLp (sourceX0Profile H W F) 2 μ) :
    sourceX0 μ H W F = 0 ↔ F =ᵐ[μ] 0 := by
  rw [sourceX0, lpNorm_eq_zero h₀ two_ne_zero]
  constructor
  · intro hzero
    filter_upwards [hscale, hW, hzero] with z hz hw hp
    have ht := sourceTimeWeight_pos hz.1 hz.2
    have hfreq := mul_pos hw (inv_pos.mpr (japaneseBracket_pos z.2))
    change sourceTimeWeight H z.1 • (W z * (japaneseBracket z.2)⁻¹) • F z = 0 at hp
    exact (smul_eq_zero_iff_right hfreq.ne').mp ((smul_eq_zero_iff_right ht.ne').mp hp)
  · intro hzero
    filter_upwards [hzero] with z hz
    change F z = 0 at hz
    change sourceX0Profile H W F z = 0
    simp only [sourceX0Profile, hz, smul_zero]

/-- On the common weighted L² domain, `sourceX` vanishes exactly when the
source vanishes almost everywhere. -/
theorem sourceX_eq_zero_iff
    (hscale : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1) (hW : ∀ᵐ z ∂μ, 0 < W z)
    (h₀ : MemLp (sourceX0Profile H W F) 2 μ)
    (hHigh : MemLp (sourceHighProfile H f F) 2 μ) :
    sourceX μ H f W F = 0 ↔ F =ᵐ[μ] 0 := by
  have h₀_nonneg : 0 ≤ sourceX0 μ H W F := lpNorm_nonneg
  have hHigh_nonneg : 0 ≤ sourceXHigh μ H f F := lpNorm_nonneg
  rw [sourceX, add_eq_zero_iff_of_nonneg h₀_nonneg hHigh_nonneg,
    sourceX0_eq_zero_iff hscale hW h₀]
  refine ⟨And.left, fun hzero ↦ ⟨hzero, ?_⟩⟩
  rw [sourceXHigh, lpNorm_eq_zero hHigh two_ne_zero]
  classical
  filter_upwards [hzero] with z hz
  change F z = 0 at hz
  change sourceHighProfile H f F z = 0
  simp only [sourceHighProfile, Set.indicator_apply, hz, smul_zero, ite_self]

end NLW

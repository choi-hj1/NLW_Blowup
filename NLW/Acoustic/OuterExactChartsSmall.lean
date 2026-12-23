module

public import NLW.Acoustic.OuterExactCharts
import all NLW.Acoustic.OuterExactCharts
import all NLW.Acoustic.OuterExactPoint
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One comparison from local comparisons, in powers of `ε`

Section 6.3. The local comparisons have residual `ε ^ H` and differ by `ε ^ H` on common parts,
while all other quantities are bounded by a fixed power of `ε⁻¹`. The joined comparison then has any
prescribed residual `ε ^ N`, if `H` is large depending on `M`, `N₀`, `p`, `C` and `N`. This is the
form used by the continuation theorems.

The results summarized here hold under the hypotheses of
`eventually_outerExactComparison_of_charts`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The stability constant is a power of `ε⁻¹`, if the bound `Λ` is. -/
private theorem pointConstant_le {M : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    outerExactPointConstant M Λ ≤ mixedCompositionCount M * ((M + 1) * 2 ^ M) * Λ ^ (M + 1) := by
  have h : (Λ + 1) ^ M ≤ 2 ^ M * Λ ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hΛ]) (by linarith only [hΛ]) M
  have hn := mixedCompositionCount_nonneg M
  have h₁ : Λ * (Λ + 1) ^ M ≤ Λ * (2 ^ M * Λ ^ M) :=
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hΛ)
  unfold outerExactPointConstant
  calc _ ≤ mixedCompositionCount M * ((M + 1) * (Λ * (2 ^ M * Λ ^ M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) hn
    _ = _ := by ring

/-- Section 6.3, one comparison from local ones, with powers of `ε`. The word order `M`, the number
`N₀` of supports which meet at a point, the exponent `p`, the constant `C` and the residual exponent
`N` are fixed. Then there is `H` such that for all small `ε` the following holds, for every number
of local comparisons and every `J ≥ 1`. The local comparisons satisfy the bounds of (6.9) over the
supports, with constant `C`, residual `ε ^ H`, and the exponent `p` for all other quantities. Their
pairwise differences on common parts are at most `ε ^ H`, with the words of the scaled two-jets, and
the partition of unity is bounded by `ε ^ (-p)`. Then the joined comparison satisfies
`OuterExactComparison` with the constant `2 C`, the residual `ε ^ N` and the exponent `p + 1`. -/
theorem eventually_outerExactComparison_of_charts (M N₀ p N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ H : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {ι : Type} [Fintype ι]
      {mode : FiniteGraphNormalization} {α L J : ℝ} {Ω : Angles} {height : Phys → ℝ}
      {ref : ι → Phys → ℝ} {χ : ι → Space → ℝ} {n : ℕ} {pole : Fin n → UnitSphere}
      {ρ : Fin n → Space → UnitSphere} {lam tau w a b c s₀ Ctr : ℝ} {m₀ : ℝ → ℝ},
    1 ≤ J → OuterExactNet pole ρ → ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
    (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
    ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 →
    (∀ t ∈ Icc a b, c ≤ m₀ t) → (∀ k, ContDiff ℝ ∞ (χ k)) → (∀ k, ContDiff ℝ ∞ (ref k)) →
    (∀ k, AcousticPhysicalPeriodic (ref k)) →
    (∀ y : Space, 1 / 2 < ‖y‖ → ∑ k, χ k y = 1) →
    (∀ (y : UnitSphere) (s : Finset ι), (∀ k ∈ s, (y : Space) ∈ tsupport (χ k)) → s.card ≤ N₀) →
    (∀ i j, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), (ρ i y : Space) ∈ tsupport (χ j) →
      OuterExactPointBounds mode M C (m₀ t) (ε ^ p)⁻¹ lam tau w (ε ^ p) (ε ^ H) s₀ Ctr ε α L J Ω
        (outerExactCapWord mode ε J Ω height (ref j) (pole i) (ρ i) (t, (θ, (y : Space))))) →
    (∀ i j k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      (ρ i y : Space) ∈ tsupport (χ j) → (ρ i y : Space) ∈ tsupport (χ k) →
      ∀ q : List MixedLetter, q.length ≤ M → ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height
        (pole i) (ρ i) (fun z ↦ ref k z - ref j z)) q (t, (θ, (y : Space)))‖ ≤ ε ^ H) →
    (∀ i k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), (ρ i y : Space) ∈ tsupport (χ k) →
      ∀ q : List MixedLetter, q.length ≤ M → ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height
        (pole i) (ρ i) (fun z ↦ χ k z.2.2)) q (t, (θ, (y : Space)))‖ ≤ (ε ^ p)⁻¹) →
    OuterExactComparison mode M (2 * C) m₀ lam tau w (p + 1) (ε ^ N) ε α L J Ω height
      (outerExactJoin χ ref) a b c s₀ Ctr pole ρ := by
  let K₁ : ℝ := N₀ * (2 ^ M * ‖outerExactLeibniz‖)
  let K₂ : ℝ := mixedCompositionCount M * ((M + 1) * 2 ^ M)
  have hK₁ : 0 ≤ K₁ := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (norm_nonneg outerExactLeibniz))
  have hK₂ : 0 ≤ K₂ := mul_nonneg (mixedCompositionCount_nonneg M) (by positivity)
  -- The exponent leaves one power to absorb the numerical constants.
  let A := p * (M + 2)
  let H := N + p + A + 2
  have hpH : p + p + 1 ≤ H := by
    have hA : p ≤ A := Nat.le_mul_of_pos_right p (Nat.succ_pos _)
    simp only [H]
    omega
  refine ⟨H, ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦ (4 + K₁ + K₂ * K₁) * ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun ε : ℝ ↦
      (4 + K₁ + K₂ * K₁) * ε)
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds (lt_min one_pos hC))),
    nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))]
    with ε hsm hhalf
  intro hε ι _ mode α L J Ω height ref χ n pole ρ lam tau w a b c s₀ Ctr m₀ hJ hnet hh hhp hrate hl hl₁
    hτ hτ₁ hw hw₁ hc hχ href hrefp hsum hcount hlocal hdiff hcut
  have hS : 0 ≤ K₁ + K₂ * K₁ := add_nonneg hK₁ (mul_nonneg hK₂ hK₁)
  have hε₄ : 4 * ε ≤ 1 := by
    have h := hsm.trans_le (min_le_left _ _)
    nlinarith only [h, mul_nonneg hS hε.le]
  have hε₁ : ε ≤ 1 := by linarith only [hε₄, hε]
  have hεp : 0 < ε ^ p := pow_pos hε p
  have hεp₁ : ε ^ p ≤ 1 := pow_le_one₀ hε.le hε₁
  have hΛ : 1 ≤ (ε ^ p)⁻¹ := (one_le_inv₀ hεp).mpr hεp₁
  have hpow {i j : ℕ} (hij : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one hε.le hε₁ hij
  -- The size of the change of the comparison.
  let S := outerExactJoinSize N₀ M (ε ^ p)⁻¹ (ε ^ H)
  have hSe : S = K₁ * ε ^ (H - p) := by
    have h : (ε ^ p)⁻¹ * ε ^ H = ε ^ (H - p) := by
      rw [← pow_sub_mul_pow ε (show p ≤ H by omega), mul_comm, mul_assoc,
        mul_inv_cancel₀ hεp.ne', mul_one]
    simp only [S, outerExactJoinSize, h, K₁]
    ring
  have hS₀ : 0 ≤ S := by
    rw [hSe]
    positivity
  have hK₁ε : K₁ * ε ≤ 1 / 2 := by nlinarith only [hhalf, mul_nonneg (mul_nonneg hK₂ hK₁) hε.le, hε]
  have hSle {i : ℕ} (hi : i + p + 1 ≤ H) : S ≤ ε ^ i / 2 := by
    rw [hSe]
    calc K₁ * ε ^ (H - p) ≤ K₁ * ε ^ (i + 1) := mul_le_mul_of_nonneg_left (hpow (by omega)) hK₁
      _ = (K₁ * ε) * ε ^ i := by ring
      _ ≤ 1 / 2 * ε ^ i := mul_le_mul_of_nonneg_right hK₁ε (pow_nonneg hε.le i)
      _ = _ := by ring
  -- The change of the coefficient words.
  have hD : outerExactPointConstant M (ε ^ p)⁻¹ * S ≤ (K₂ * K₁) * ε ^ (N + p + 2) := by
    have h₁ := mul_le_mul_of_nonneg_right (pointConstant_le (M := M) hΛ) hS₀
    refine h₁.trans ?_
    have h₂ : ((ε ^ p)⁻¹) ^ (M + 1) * ε ^ (H - p) ≤ ε ^ (N + p + 2) := by
      have he : H - p = (N + p + 2) + (p * (M + 1)) := by
        simp only [H, A]
        have : p * (M + 2) = p * (M + 1) + p := by ring
        omega
      rw [he, pow_add ε (N + p + 2), inv_pow, ← pow_mul, mul_left_comm, inv_mul_cancel₀ (pow_pos hε _).ne', mul_one]
    calc _ = (K₂ * K₁) * (((ε ^ p)⁻¹) ^ (M + 1) * ε ^ (H - p)) := by
          rw [hSe]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK₂ hK₁)
  have hKK {x : ℝ} (hx : (4 + K₁ + K₂ * K₁) * ε ≤ x) : (K₂ * K₁) * ε ≤ x := by
    nlinarith only [hx, mul_nonneg hK₁ hε.le, hε]
  have hDC {x : ℝ} (hx : ε ^ p ≤ x) : outerExactPointConstant M (ε ^ p)⁻¹ * S ≤ C * x := by
    refine hD.trans ?_
    calc (K₂ * K₁) * ε ^ (N + p + 2) ≤ (K₂ * K₁) * ε ^ (p + 1) :=
          mul_le_mul_of_nonneg_left (hpow (by omega)) (mul_nonneg hK₂ hK₁)
      _ = (K₂ * K₁) * ε * ε ^ p := by ring
      _ ≤ C * x := mul_le_mul (hKK (hsm.le.trans (min_le_right _ _))) hx hεp.le hC.le
  refine outerExactComparison_of_charts (C := C) (Λ := (ε ^ p)⁻¹) (Λχ := (ε ^ p)⁻¹) (r := ε ^ p)
    (σ := ε ^ H) (η := ε ^ H) hε hε₁ hJ hnet hh hhp hrate hC.le hΛ (hεp.trans_le hl) hl₁
    (hεp.trans_le hτ) hτ₁ (hεp.trans_le hw) hw₁ hc hχ href hrefp hsum (inv_pos.mpr hεp).le
    (pow_pos hε H).le hcount hlocal hdiff hcut ?_ (hSle hpH) (hDC hτ) (hDC hl) (hDC hw) ?_ ?_ ?_
  · have h := hSle (i := 0) (by omega)
    rw [pow_zero] at h
    exact h.trans (by norm_num)
  · rw [pow_succ, mul_inv]
    have h₁ : 2 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith only [hε₄, hε]
    nlinarith only [hΛ, h₁]
  · rw [pow_succ]
    nlinarith only [hεp, hε₄, hε]
  · have h₁ : outerExactPointConstant M (ε ^ p)⁻¹ * S ≤ ε ^ N / 2 := by
      refine hD.trans ?_
      calc (K₂ * K₁) * ε ^ (N + p + 2) ≤ (K₂ * K₁) * ε ^ (N + 1) :=
            mul_le_mul_of_nonneg_left (hpow (by omega)) (mul_nonneg hK₂ hK₁)
        _ = (K₂ * K₁) * ε * ε ^ N := by ring
        _ ≤ 1 / 2 * ε ^ N := mul_le_mul_of_nonneg_right (hKK hhalf.le) (pow_nonneg hε.le N)
        _ = _ := by ring
    have h₂ : ε ^ H ≤ ε ^ N / 2 := by
      calc ε ^ H ≤ ε ^ (N + 1) := hpow (by omega)
        _ = ε * ε ^ N := by ring
        _ ≤ 1 / 2 * ε ^ N := mul_le_mul_of_nonneg_right (by linarith only [hε₄, hε])
            (pow_nonneg hε.le N)
        _ = _ := by ring
    linarith only [h₁, h₂]

end NLW

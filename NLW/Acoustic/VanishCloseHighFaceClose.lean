module

public import NLW.Acoustic.VanishCloseHighFaceConverge
public import NLW.Acoustic.VanishCloseHighFaceFamily
public import NLW.Acoustic.VanishCloseHighFaceLimitChart

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceFamily
import all NLW.Acoustic.VanishCloseHighFaceSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparisons for the limit of symbols on the carrier

Section 8.7, for (8.13) on the face `k = ∞`. This file prepares the convergence of the symbols at
the chart points of the members to their values at the chart points of the carrier. It does not
prove that convergence.

* `highRatio_close`: the comparison of the two ratios of the scales.
* `highDirection_close`: the comparison of the normalized covector and the direction.
* `highCarrierLimit`: the limit function on the carrier.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- The ratio `h ⟨ξ⟩` and the ratio recovered from the slot of the extraction agree up to the inverse
square of the frequency. Here `j = ⟨ξ⟩`, `n = |ξ|`, `K` is the length with the mass term and `k` the
length of the direction. -/
theorem highRatio_close {h j n K k κ : ℝ} (hh : 0 < h) (hj : 0 < j) (hn : 1 ≤ n)
    (hjn : j ^ 2 = 1 + n ^ 2) (hK : 0 < K) (hKn : K ^ 2 = 1 + n ^ 2 * k ^ 2) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hκk : κ ≤ k) :
    |h * j / (1 + h * j) - h * K / k / (1 + h * K / k)| ≤ ((κ ^ 2)⁻¹ + 2) * (j⁻¹ ^ 2) := by
  have hk : 0 < k := hκ.trans_le hκk
  have ha : 0 < h * j := mul_pos hh hj
  have hb : 0 < h * K / k := by positivity
  have e₁ : h * j / (1 + h * j) - h * K / k / (1 + h * K / k) =
      (h * j - h * K / k) / ((1 + h * j) * (1 + h * K / k)) := by
    field_simp
    ring
  have h₁ : |h * j / (1 + h * j) - h * K / k / (1 + h * K / k)| ≤ |h * j - h * K / k| / (h * K / k) := by
    rw [e₁, abs_div, abs_of_pos (by positivity : 0 < (1 + h * j) * (1 + h * K / k))]
    refine div_le_div_of_nonneg_left (abs_nonneg _) hb ?_
    nlinarith only [ha, hb, mul_pos ha hb]
  have e₂ : |h * j - h * K / k| / (h * K / k) = |j * k - K| / K := by
    have : h * j - h * K / k = h / k * (j * k - K) := by field_simp
    rw [this, abs_mul, abs_of_pos (div_pos hh hk)]
    field_simp
  have h₂ : |j * k - K| ≤ (k ^ 2 + 1) / K := by
    rw [le_div_iff₀ hK]
    have hs : (j * k - K) * (j * k + K) = k ^ 2 - 1 := by
      have : (j * k - K) * (j * k + K) = j ^ 2 * k ^ 2 - K ^ 2 := by ring
      rw [this, hjn, hKn]
      ring
    have hjk : 0 < j * k := mul_pos hj hk
    calc |j * k - K| * K ≤ |j * k - K| * (j * k + K) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hjk.le) (abs_nonneg _)
      _ = |k ^ 2 - 1| := by
          rw [← hs, abs_mul, abs_of_pos (by positivity : 0 < j * k + K)]
      _ ≤ k ^ 2 + 1 := by
          rw [abs_le]
          constructor <;> linarith only [sq_nonneg k]
  have hn₂ : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h₃ : k ^ 2 / K ^ 2 ≤ 2 * j⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), hjn, hKn]
    nlinarith only [hn₂, sq_nonneg k, mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hn₂)]
  have h₄ : 1 / K ^ 2 ≤ (κ ^ 2)⁻¹ * j⁻¹ ^ 2 := by
    rw [inv_pow, ← mul_inv, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hκ₂ : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ₁
    have hκ₃ : κ ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hκ.le hκk 2
    rw [hjn, hKn]
    nlinarith only [hκ₂, mul_le_mul_of_nonneg_left hκ₃ (sq_nonneg n)]
  calc _ ≤ |j * k - K| / K := h₁.trans_eq e₂
    _ ≤ (k ^ 2 + 1) / K / K := div_le_div_of_nonneg_right h₂ hK.le
    _ = 1 / K ^ 2 + k ^ 2 / K ^ 2 := by field_simp; ring
    _ ≤ (κ ^ 2)⁻¹ * j⁻¹ ^ 2 + 2 * j⁻¹ ^ 2 := add_le_add h₄ h₃
    _ = _ := by ring

/-- The normalized covector and the direction differ by at most `1 / ⟨ξ⟩`. -/
theorem highDirection_close {ξ : Space} (hξ : ξ ≠ 0) :
    dist ((J ξ)⁻¹ • ξ) (‖ξ‖⁻¹ • ξ) ≤ (J ξ)⁻¹ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hJ := japaneseBracket_pos ξ
  have hle := norm_le_japaneseBracket ξ
  have hle' := japaneseBracket_le_one_add_norm ξ
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h₁ : (J ξ)⁻¹ ≤ ‖ξ‖⁻¹ := inv_anti₀ hn hle
  rw [abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub, sub_mul, inv_mul_cancel₀ hn.ne']
  rw [← mul_le_mul_iff_right₀ hJ, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
  linarith only [hle']

/-- The compact sets of parameters increase with the bound and decrease with the ellipticity. -/
theorem highParameters_mono {R M M' κ κ' : ℝ} (hM : M ≤ M') (hκ : κ' ≤ κ) :
    highParameters R M κ ⊆ highParameters R M' κ' := fun _ hg ↦
  ⟨closedBall_subset_closedBall hM hg.1, fun x ↦
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans (hg.2.1 x), hg.2.2⟩

theorem highParameters_flat {R M κ : ℝ} {g : HighChart} (hg : g ∈ highParameters R M κ) :
    g.flat ∈ highParameters R M κ :=
  ⟨hg.1, hg.2.1, ⟨hg.2.2.1.1, hg.2.2.1.2.1, hg.2.2.1.2.2.1, ⟨le_rfl, zero_le_one⟩,
    hg.2.2.1.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.1, by
      change 1 / 9 ≤ (1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖g.2.2.1‖ ^ 2
      norm_num⟩

/-- The limit of a symbol on the carrier: its value at the chart point, set to zero for `l ≤ l₀`. -/
@[expose] def highCarrierLimit {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (Ψ : HighChart → ℝ) (l₀ : ℝ)
    (w : WeylTestAmbient) : ℝ :=
  open scoped Classical in if w.2.2.2.2 ≤ l₀ then 0 else Ψ (highCarrierChart L δ B w)

private theorem ratio_scaleMul {a k : ℝ} (ha : 0 < a) :
    compactScaleMul (a / (1 + a)) k⁻¹ = a / k / (1 + a / k) := by
  have h₁ : 0 < 1 + a := by positivity
  have h₂ : 1 - a / (1 + a) = 1 / (1 + a) := by
    rw [eq_div_iff h₁.ne', sub_mul, div_mul_cancel₀ _ h₁.ne']
    ring
  unfold compactScaleMul
  rw [h₂, div_mul_eq_mul_div, ← div_eq_mul_inv, ← add_div, div_div_div_cancel_right₀ h₁.ne']

/-- For small `l` the ratio recovered from the slot is small. -/
private theorem scaleMul_small {l l₀ k κ : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hll : l ≤ l₀) (hl₀ : l₀ ≤ 1 / 4)
    (hκ : 0 < κ) (hk : κ ≤ k) : compactScaleMul l k⁻¹ ∈ Ico (0 : ℝ) 1 ∧
      compactScaleMul l k⁻¹ / (1 - compactScaleMul l k⁻¹) ≤ 2 * l₀ / κ := by
  have hk₀ : 0 < k := hκ.trans_le hk
  have h₁ : 0 < 1 - l := by linarith only [hll, hl₀]
  have hd : 0 < 1 - l + l * k⁻¹ := add_pos_of_pos_of_nonneg h₁ (mul_nonneg hl.1 (inv_pos.mpr hk₀).le)
  have h₂ : 1 - compactScaleMul l k⁻¹ = (1 - l) / (1 - l + l * k⁻¹) := by
    unfold compactScaleMul
    rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have h₃ : 0 < 1 - compactScaleMul l k⁻¹ := by rw [h₂]; exact div_pos h₁ hd
  refine ⟨⟨div_nonneg (mul_nonneg hl.1 (inv_pos.mpr hk₀).le) hd.le, sub_pos.mp h₃⟩, ?_⟩
  rw [h₂]
  unfold compactScaleMul
  rw [div_div_div_cancel_right₀ hd.ne', div_le_div_iff₀ h₁ hκ]
  have h₄ : l * k⁻¹ * κ ≤ l := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hl.1 ((inv_mul_le_one₀ hk₀).mpr hk)
  nlinarith only [h₄, hll, hl₀, hl.1]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ : ℝ}

/-- The comparison length with the mass term at a covector, through its direction. -/
private theorem slotLength_sq (m : ℕ) (p : PT) (hξ : p.2.2 ≠ 0)
    (hk : 0 < highCompareLength Bcomp (S.highSlotPoint m p)) :
    let K := √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ)
    0 < K ∧ K ^ 2 = 1 + ‖p.2.2‖ ^ 2 * highCompareLength Bcomp (S.highSlotPoint m p) ^ 2 := by
  intro K
  have hn : 0 < ‖p.2.2‖ := norm_pos_iff.mpr hξ
  let I := ⟪(2 * Real.pi)⁻¹ • ‖p.2.2‖⁻¹ • p.2.2,
    Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • ‖p.2.2‖⁻¹ • p.2.2)⟫_ℝ
  have hI : 0 < I := Real.sqrt_pos.mp hk
  have he : ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ = ‖p.2.2‖ ^ 2 * I := by
    have hx : p.2.2 = ‖p.2.2‖ • ‖p.2.2‖⁻¹ • p.2.2 := (smul_inv_smul₀ hn.ne' _).symm
    conv_lhs => rw [hx]
    rw [smul_comm, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have h₁ : 0 < 1 + ‖p.2.2‖ ^ 2 * I := by positivity
  have hK : K = √(1 + ‖p.2.2‖ ^ 2 * I) := by simp only [K, he]
  have hkI : highCompareLength Bcomp (S.highSlotPoint m p) ^ 2 = I := Real.sq_sqrt hI.le
  rw [hkI, hK]
  exact ⟨Real.sqrt_pos.mpr h₁, Real.sq_sqrt h₁.le⟩

end GraphJoinFailureSequence

end NLW

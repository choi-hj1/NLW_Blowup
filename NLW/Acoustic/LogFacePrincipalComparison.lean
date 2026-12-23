module

public import NLW.Acoustic.LogFaceComparisonBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Principal comparison bounds for the logarithmic band law

Section 8.9, (8.34). This module discharges the limiting-metric ellipticity and upper quadratic-form
hypotheses of `NLW.exists_logBandAngular_comparison_budget` from ellipticity and a uniform
operator-norm bound on the actual metric `B` together with a uniform smallness bound on the metric
discrepancy `ε`.
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- Halving the ellipticity constant preserves the lower quadratic-form bound. -/
theorem inner_metric_lower_bound_half
    {B : Space →L[ℝ] Space} {c₀ : ℝ}
    (hEll : ∀ v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) (v : Space) :
    (c₀ / Real.sqrt 2) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ := by
  have hc2 : (c₀ / Real.sqrt 2) ^ 2 = c₀ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hc2]
  have hhalf : c₀ ^ 2 / 2 * ‖v‖ ^ 2 ≤ c₀ ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg c₀]) (sq_nonneg ‖v‖)
  exact hhalf.trans (hEll v)

/-- Ellipticity of `B` and a small operator-norm discrepancy `‖B - Blim‖ ≤ ε`
imply ellipticity of `Blim` with constant `(c₀ / √2) ^ 2`. -/
theorem inner_limit_metric_lower_bound
    {B Blim : Space →L[ℝ] Space} {c₀ ε : ℝ}
    (hEll : ∀ v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ)
    (hdiff : ‖B - Blim‖ ≤ ε) (hε : ε ≤ c₀ ^ 2 / 2) (v : Space) :
    (c₀ / Real.sqrt 2) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim v⟫_ℝ := by
  have hcs : ⟪v, (B - Blim) v⟫_ℝ ≤ ε * ‖v‖ ^ 2 := by
    calc ⟪v, (B - Blim) v⟫_ℝ
        ≤ ‖v‖ * ‖(B - Blim) v‖ := real_inner_le_norm v ((B - Blim) v)
      _ ≤ ‖v‖ * (‖B - Blim‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (B - Blim) v) (norm_nonneg v)
      _ = ‖B - Blim‖ * ‖v‖ ^ 2 := by ring
      _ ≤ ε * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg ‖v‖)
  have hsub : ⟪v, B v⟫_ℝ - ⟪v, (B - Blim) v⟫_ℝ = ⟪v, Blim v⟫_ℝ := by
    change ⟪v, B v⟫_ℝ - ⟪v, B v - Blim v⟫_ℝ = ⟪v, Blim v⟫_ℝ
    rw [inner_sub_right]
    ring
  have hc2 : (c₀ / Real.sqrt 2) ^ 2 = c₀ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hc2, ← hsub]
  linarith only [hEll v, hcs, mul_le_mul_of_nonneg_right hε (sq_nonneg ‖v‖)]

/-- An operator-norm bound `‖B‖ ≤ B₀` yields the scaled quadratic-form upper
bound used by `exists_logBandAngular_comparison_budget`. -/
theorem inner_two_pi_sq_smul_le_of_opNorm_le
    {B : Space →L[ℝ] Space} {B₀ : ℝ} (hB : ‖B‖ ≤ B₀) (ξ : Space) :
    ⟪ξ, (((2 * Real.pi) ^ 2) • B) ξ⟫_ℝ ≤ ((2 * Real.pi) ^ 2 * B₀) * ‖ξ‖ ^ 2 := by
  change ⟪ξ, ((2 * Real.pi) ^ 2) • B ξ⟫_ℝ ≤ ((2 * Real.pi) ^ 2 * B₀) * ‖ξ‖ ^ 2
  rw [real_inner_smul_right]
  have h1 : ⟪ξ, B ξ⟫_ℝ ≤ B₀ * ‖ξ‖ ^ 2 := by
    calc ⟪ξ, B ξ⟫_ℝ
        ≤ ‖ξ‖ * ‖B ξ‖ := real_inner_le_norm ξ (B ξ)
      _ ≤ ‖ξ‖ * (‖B‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm B ξ) (norm_nonneg ξ)
      _ = ‖B‖ * ‖ξ‖ ^ 2 := by ring
      _ ≤ B₀ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖ξ‖)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (2 * Real.pi))

/-- Section 8.9, (8.34). Restatement of `exists_logBandAngular_comparison_budget` with the
limiting-metric ellipticity (`hEllim`) and the scaled quadratic-form upper bound (`hM`, `hupper`)
discharged from ellipticity of `B`, a uniform operator-norm bound `‖B‖ ≤ B₀`, and `ε m ≤ c₀ ^ 2 /
2`. -/
theorem exists_logBandAngular_comparison_budget_of_metric_bounds
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {L₀ L₁ L₂ Lχ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLχ : 0 ≤ Lχ)
    {n w d : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A Pφ D c₀ B₀ E : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hd : ∀ J, 0 ≤ d J) (hd' : ∀ J, d J ≤ 1 / 2)
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (hdlim : Tendsto d atTop (𝓝 0))
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|) (hPφ : 0 ≤ Pφ)
    (B Blim : P × Space → Space →L[ℝ] Space) (hc₀ : 0 < c₀)
    (p : ℕ → T → P) (H : ℕ → T → ℝ) (Z : ℕ → T → PairL²)
    (hEll : ∀ m t y v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hB₀ : 0 ≤ B₀) (hBnorm : ∀ m t y, ‖B (p m t, y)‖ ≤ B₀)
    (Q : P × Space × Space → Mat₂)
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ m, 0 ≤ h m) (hh₁ : ∀ m, h m < 1)
    (hε : ∀ m, 0 ≤ ε m) (hε_small : ∀ m, ε m ≤ c₀ ^ 2 / 2)
    (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (χ : Space → ℝ) (hχ₀ : χ y₀ = 0)
    (Pχ : PairL² →L[ℂ] PairL²)
    (hPχ : ∀ u v, ⟪v, Pχ u⟫_ℂ =
      narrowWindowWeylPairing y₀ 1 (fun y _ ↦ χ y • (1 : Mat₂)) u v)
    (hχjet : ∀ m t, LogBandAngularJetBound K y₀ (H m t) Lχ (fun y _ ↦ χ y • (1 : Mat₂)))
    (hZ : ∀ m, MemLp (Z m) 2 τ) (hZE : ∀ m, lpNorm (Z m) 2 τ ≤ E)
    (htight : Tendsto (fun m ↦ lpNorm (fun t ↦ Z m t - Pχ (Z m t)) 2 τ) atTop (𝓝 0)) :
    let q₀ J m t y z := logBandMatrixSymbol hn ha J F φ w (H m t)
      (logBandAngularFrequency B (H m t) (p m t, y) z) (p m t, y) z
      (fun u ↦ Q (u.1.1, u.1.2, u.2))
    let q₁ J m t y z := logBandAngularFixedSymbol B F φ a (n J) (w J) (H m t)
      (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₂ J m t y z := logBandAngularNormalizedSymbol B Blim F φ a (n J) (w J) (H m t)
      (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₃ J m t := logBandAngularCompactSymbol B Blim χ F φ a (n J) (w J) Q (p m t) (H m t)
    let I m (q : T → Space → Space → Mat₂) t :=
      narrowWindowWeylPairing y₀ (H m t) (q t) (Z m t) (Z m t)
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₀ (q₀ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₁ (q₁ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₂ (q₂ J m t)) →
    (∀ J m, Integrable (I m (q₀ J m)) τ ∧ Integrable (I m (q₁ J m)) τ ∧
      Integrable (I m (q₂ J m)) τ ∧ Integrable (I m (q₃ J m)) τ) →
    (∀ J m, logBandAngularKernelsIntegrable (τ := τ) B Blim χ logBandFrequencyPlateau F φ
      (a := a) (c := (c₀ / Real.sqrt 2) ^ 2) (n := n J) (w := w J) Q (p m) (H m) (Z m)) →
    let U j m := logBandFourierPolarization
      (fun x : T × Space ↦ (𝓕 (Z m x.1 0) : Lp ℂ 2 volume) x.2)
      (fun x : T × Space ↦ (𝓕 (Z m x.1 1) : Lp ℂ 2 volume) x.2) j
    ∃ (e : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ),
      Tendsto e atTop (𝓝 0) ∧ (∀ J, Tendsto (ρ J) atTop (𝓝 0)) ∧
      ∀ J, ∀ᶠ m in atTop,
        |(∫ t, I m (q₀ J m) t ∂τ).re -
          logBandComparisonPairing τ (fun x ↦ ((2 * Real.pi) ^ 2) • B x) Blim
            χ logBandFrequencyPlateau ((c₀ / Real.sqrt 2) ^ 2) F φ n w (fun x ↦ (Q x).transpose)
            p H (fun m t ↦ Real.log (1 / H m t) / a) U J m| ≤ e J + ρ J m := by
  have hc' : 0 < c₀ / Real.sqrt 2 := div_pos hc₀ (Real.sqrt_pos.mpr (by norm_num))
  have hM' : 0 ≤ (2 * Real.pi) ^ 2 * B₀ := mul_nonneg (sq_nonneg _) hB₀
  have hEll' (m : ℕ) (t : T) (y v : Space) :
      (c₀ / Real.sqrt 2) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ :=
    inner_metric_lower_bound_half (hEll m t y) v
  have hEllim' (m : ℕ) (t : T) (y v : Space) :
      (c₀ / Real.sqrt 2) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim (p m t, y) v⟫_ℝ :=
    inner_limit_metric_lower_bound (hEll m t y) (hbε m t y) (hε_small m) v
  have hupper' (m : ℕ) (t : T) (y ξ : Space) :
      ⟪ξ, (((2 * Real.pi) ^ 2) • B (p m t, y)) ξ⟫_ℝ ≤ ((2 * Real.pi) ^ 2 * B₀) * ‖ξ‖ ^ 2 :=
    inner_two_pi_sq_smul_le_of_opNorm_le (hBnorm m t y) ξ
  exact exists_logBandAngular_comparison_budget hK y₀ hL₀ hL₁ hL₂ hLχ
    hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho hd hd' hg hdlim hb hb' hφr hφ₁ hφLip hPφ
    B Blim hc' p H Z hEll' hEllim' hM' hupper' Q hQ hA hQLip hD hh hh₀ hh₁ hε hH hHh hbε hεlim
    χ hχ₀ Pχ hPχ hχjet hZ hZE htight

end NLW

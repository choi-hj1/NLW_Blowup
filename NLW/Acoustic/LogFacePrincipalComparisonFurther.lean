module

public import NLW.Acoustic.LogFacePrincipalComparisonNext

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Further discharged nonnegativity inputs for the logarithmic band comparison

Section 8.9, (8.34). This module continues `NLW.Acoustic.LogFacePrincipalComparisonNext` by
discharging the redundant nonnegativity hypotheses `hd` (`0 ≤ d J`), `hPφ` (`0 ≤ Pφ`), `hB₀` (`0 ≤
B₀`), `hA` (`0 ≤ A`), `hh₀` (`0 ≤ h m`), and `hε` (`0 ≤ ε m`) directly from the existing window,
Lipschitz, scale, and operator-norm bounds (using `[Nonempty T]` for the pointwise bounds).
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- Nonnegativity of the asymptotic gap sequence `d` follows from window
positivity `hw`, the lower starting bound `hstart`, the non-overlap condition
`ho`, and the upper gap bound `hg`. -/
theorem gap_bound_nonneg_of_overlap
    {n w d : ℕ → ℝ}
    (hw : ∀ j, 0 < w j) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (J : ℕ) : 0 ≤ d J := by
  have hnJ : 0 < n J := by linarith only [hw J, hstart J]
  have hnum : 0 ≤ n (J + 1) - n J + (w J + w (J + 1)) := by
    linarith only [hw J, hw (J + 1), ho J]
  have hmul : 0 ≤ d J * n J := hnum.trans (hg J J le_rfl)
  exact nonneg_of_mul_nonneg_left hmul hnJ

/-- Nonnegativity of a global Lipschitz constant `Pφ` for a real function `φ`. -/
theorem lipschitz_const_nonneg_of_real
    {φ : ℝ → ℝ} {Pφ : ℝ}
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|) : 0 ≤ Pφ := by
  have h := hφLip 1 0
  have hsub : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [hsub, mul_one] at h
  exact (abs_nonneg (φ 1 - φ 0)).trans h

/-- Nonnegativity of the scale upper bound `h` follows from positivity of `H`
and `H m t ≤ h m` on a nonempty parameter domain `T`. -/
theorem scale_bound_nonneg_of_pos_le
    {T : Type*} [Nonempty T] {H : ℕ → T → ℝ} {h : ℕ → ℝ}
    (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m) (m : ℕ) :
    0 ≤ h m := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (hH m t₀).le.trans (hHh m t₀)

/-- Nonnegativity of the metric discrepancy bound `ε` follows from the
operator-norm bound `‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m` on a nonempty
parameter domain `T`. -/
theorem metric_discrepancy_nonneg_of_opNorm_le
    {P T : Type*} [Nonempty T] {B Blim : P × Space → Space →L[ℝ] Space}
    {p : ℕ → T → P} {ε : ℕ → ℝ}
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m) (m : ℕ) :
    0 ≤ ε m := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (norm_nonneg (B (p m t₀, 0) - Blim (p m t₀, 0))).trans (hbε m t₀ 0)

/-- Nonnegativity of a uniform operator-norm bound `B₀` for `B` on a nonempty
parameter domain `T`. -/
theorem operator_norm_bound_nonneg
    {P T : Type*} [Nonempty T] {B : P × Space → Space →L[ℝ] Space}
    {p : ℕ → T → P} {B₀ : ℝ}
    (hBnorm : ∀ m t y, ‖B (p m t, y)‖ ≤ B₀) : 0 ≤ B₀ := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (norm_nonneg (B (p 0 t₀, 0))).trans (hBnorm 0 t₀ 0)

/-- Nonnegativity of a uniform norm bound `A` for the symbol matrix `Q` on a
nonempty parameter domain `T`. -/
theorem matrix_norm_bound_nonneg
    {P T : Type*} [Nonempty T] {Q : P × Space × Space → Mat₂}
    {p : ℕ → T → P} {A : ℝ}
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A) : 0 ≤ A := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (norm_nonneg (Q (p 0 t₀, 0, 0))).trans (hQ 0 t₀ 0 0)

/-- Section 8.9, (8.34). Restatement of
`exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto` with the redundant
nonnegativity hypotheses `hd`, `hPφ`, `hB₀`, `hA`, `hh₀`, and `hε` discharged from the existing
overlap, Lipschitz, scale, and norm bounds. -/
theorem exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto_reduced
    {P T : Type*} [MeasurableSpace T] [Nonempty T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {L₀ L₁ L₂ Lχ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLχ : 0 ≤ Lχ)
    {n w d : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A Pφ D c₀ B₀ E : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hd' : ∀ J, d J ≤ 1 / 2)
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (hdlim : Tendsto d atTop (𝓝 0))
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|)
    (B Blim : P × Space → Space →L[ℝ] Space) (hc₀ : 0 < c₀)
    (p : ℕ → T → P) (H : ℕ → T → ℝ) (Z : ℕ → T → PairL²)
    (hEll : ∀ m t y v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hBnorm : ∀ m t y, ‖B (p m t, y)‖ ≤ B₀)
    (Q : P × Space × Space → Mat₂)
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A)
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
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
    ∃ (M : ℕ) (e : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ),
      Tendsto e atTop (𝓝 0) ∧ (∀ J, Tendsto (ρ J) atTop (𝓝 0)) ∧
      ∀ J, ∀ᶠ m in atTop,
        |(∫ t, I (m + M) (q₀ J (m + M)) t ∂τ).re -
          logBandComparisonPairing τ (fun x ↦ ((2 * Real.pi) ^ 2) • B x) Blim
            χ logBandFrequencyPlateau ((c₀ / Real.sqrt 2) ^ 2) F φ n w (fun x ↦ (Q x).transpose)
            (fun m ↦ p (m + M)) (fun m ↦ H (m + M))
            (fun m t ↦ Real.log (1 / H (m + M) t) / a)
            (fun j m ↦ U j (m + M)) J m| ≤ e J + ρ J m := by
  exact exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto
    hK y₀ hL₀ hL₁ hL₂ hLχ hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho
    (gap_bound_nonneg_of_overlap hw hstart ho hg)
    hd' hg hdlim hb hb' hφr hφ₁ hφLip
    (lipschitz_const_nonneg_of_real hφLip)
    B Blim hc₀ p H Z hEll
    (operator_norm_bound_nonneg hBnorm) hBnorm
    Q hQ (matrix_norm_bound_nonneg hQ) hQLip hD hh
    (scale_bound_nonneg_of_pos_le hH hHh)
    (metric_discrepancy_nonneg_of_opNorm_le hbε)
    hH hHh hbε hεlim χ hχ₀ Pχ hPχ hχjet hZ hZE htight

end NLW

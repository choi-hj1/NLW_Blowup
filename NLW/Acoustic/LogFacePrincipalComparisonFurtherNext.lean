module

public import NLW.Acoustic.LogFacePrincipalComparisonFurther

import Mathlib.Tactic.Linarith

/-! # Further discharged inputs for the logarithmic band comparison

Section 8.9, (8.34). This module continues `NLW.Acoustic.LogFacePrincipalComparisonFurther` by
discharging the remaining redundant nonnegativity hypothesis `hD` (`0 ≤ D`) from the symbol
Lipschitz bound on a nonempty parameter domain `T` and nontrivial spatial domain `Space`, together
with small helper lemmas deriving strict positivity of `h` and `B₀`, the ellipticity-to-norm bound
`c₀ ^ 2 ≤ B₀`, window monotonicity and lower bounds, and pointwise vanishing of the scale and metric
discrepancy.
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- Nonnegativity of a uniform Lipschitz constant `D` for the symbol matrix `Q`
in its frequency variable on a nonempty parameter domain `T`. -/
theorem symbol_lipschitz_const_nonneg
    {P T : Type*} [Nonempty T] {Q : P × Space × Space → Mat₂}
    {p : ℕ → T → P} {D : ℝ}
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖) :
    0 ≤ D := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨v, hv⟩ := exists_ne (0 : Space)
  have h := hQLip 0 t₀ 0 v 0
  rw [sub_zero] at h
  have hmul : 0 ≤ D * ‖v‖ := (norm_nonneg _).trans h
  exact nonneg_of_mul_nonneg_left hmul (norm_pos_iff.mpr hv)

/-- Strict positivity of the scale upper bound `h` follows from positivity of
`H` and `H m t ≤ h m` on a nonempty parameter domain `T`. -/
theorem scale_bound_pos_of_pos_le
    {T : Type*} [Nonempty T] {H : ℕ → T → ℝ} {h : ℕ → ℝ}
    (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m) (m : ℕ) :
    0 < h m := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (hH m t₀).trans_le (hHh m t₀)

/-- The window centers `n` are strictly increasing under window positivity and
the non-overlap condition. -/
theorem window_center_strictMono_of_overlap
    {n w : ℕ → ℝ}
    (hw : ∀ j, 0 < w j) (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    StrictMono n :=
  strictMono_nat_of_lt_succ fun j ↦ by linarith only [hw j, hw (j + 1), ho j]

/-- Every window center satisfies `1 < n j` under window positivity and the
starting lower bound `1 ≤ n j - w j`. -/
theorem window_center_gt_one_of_start
    {n w : ℕ → ℝ}
    (hw : ∀ j, 0 < w j) (hstart : ∀ j, 1 ≤ n j - w j) (j : ℕ) :
    1 < n j := by
  linarith only [hw j, hstart j]

/-- The uniform ellipticity lower bound `c₀ ^ 2` is bounded above by any
uniform operator-norm bound `B₀` for `B` on a nonempty parameter domain `T`. -/
theorem ellipticity_le_operator_norm_bound
    {P T : Type*} [Nonempty T] {B : P × Space → Space →L[ℝ] Space}
    {p : ℕ → T → P} {c₀ B₀ : ℝ}
    (hEll : ∀ m t y v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hBnorm : ∀ m t y, ‖B (p m t, y)‖ ≤ B₀) :
    c₀ ^ 2 ≤ B₀ := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨v, hv⟩ := exists_ne (0 : Space)
  have h1 : c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p 0 t₀, 0) v⟫_ℝ := hEll 0 t₀ 0 v
  have h2 : ⟪v, B (p 0 t₀, 0) v⟫_ℝ ≤ ‖v‖ * ‖B (p 0 t₀, 0) v‖ :=
    real_inner_le_norm v (B (p 0 t₀, 0) v)
  have h3 : ‖B (p 0 t₀, 0) v‖ ≤ ‖B (p 0 t₀, 0)‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm (B (p 0 t₀, 0)) v
  have h4 : ‖B (p 0 t₀, 0)‖ * ‖v‖ ≤ B₀ * ‖v‖ :=
    mul_le_mul_of_nonneg_right (hBnorm 0 t₀ 0) (norm_nonneg v)
  have h5 : ‖v‖ * ‖B (p 0 t₀, 0) v‖ ≤ B₀ * ‖v‖ ^ 2 := by
    calc ‖v‖ * ‖B (p 0 t₀, 0) v‖
        ≤ ‖v‖ * (B₀ * ‖v‖) := mul_le_mul_of_nonneg_left (h3.trans h4) (norm_nonneg v)
      _ = B₀ * ‖v‖ ^ 2 := by rw [mul_left_comm, ← sq]
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h5)) hpos

/-- Strict positivity of a uniform operator-norm bound `B₀` for a uniformly
elliptic family `B` on a nonempty parameter domain `T`. -/
theorem operator_norm_bound_pos_of_elliptic
    {P T : Type*} [Nonempty T] {B : P × Space → Space →L[ℝ] Space}
    {p : ℕ → T → P} {c₀ B₀ : ℝ} (hc₀ : 0 < c₀)
    (hEll : ∀ m t y v, c₀ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hBnorm : ∀ m t y, ‖B (p m t, y)‖ ≤ B₀) :
    0 < B₀ :=
  (sq_pos_of_pos hc₀).trans_le (ellipticity_le_operator_norm_bound hEll hBnorm)

/-- Pointwise convergence `H m t → 0` follows from `0 < H m t ≤ h m` and
`h m → 0`. -/
theorem scale_tendsto_zero_of_le
    {T : Type*} {H : ℕ → T → ℝ} {h : ℕ → ℝ}
    (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hh : Tendsto h atTop (𝓝 0)) (t : T) :
    Tendsto (fun m ↦ H m t) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun m ↦ (hH m t).le) (fun m ↦ hHh m t)

/-- Pointwise operator-norm convergence `B (p m t, y) - Blim (p m t, y) → 0`
follows from the discrepancy bound `hbε` and `ε m → 0`. -/
theorem metric_tendsto_limit_of_opNorm_le
    {P T : Type*} {B Blim : P × Space → Space →L[ℝ] Space}
    {p : ℕ → T → P} {ε : ℕ → ℝ}
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m)
    (hεlim : Tendsto ε atTop (𝓝 0)) (t : T) (y : Space) :
    Tendsto (fun m ↦ B (p m t, y) - Blim (p m t, y)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
      (fun _ ↦ norm_nonneg _) (fun m ↦ hbε m t y)

/-- Section 8.9, (8.34). Restatement of
`exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto_reduced` with the remaining
redundant nonnegativity hypothesis `hD` (`0 ≤ D`) discharged from the symbol Lipschitz bound
`hQLip`. -/
theorem exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto_next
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
    {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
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
  exact exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto_reduced
    hK y₀ hL₀ hL₁ hL₂ hLχ hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho
    hd' hg hdlim hb hb' hφr hφ₁ hφLip
    B Blim hc₀ p H Z hEll hBnorm
    Q hQ hQLip (symbol_lipschitz_const_nonneg hQLip) hh
    hH hHh hbε hεlim χ hχ₀ Pχ hPχ hχjet hZ hZE htight

end NLW

module

public import NLW.Acoustic.LogFacePrincipalComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Further discharged hypotheses for the logarithmic band principal comparison

Section 8.9, (8.34). This module continues `NLW.Acoustic.LogFacePrincipalComparison` by discharging
the uniform smallness hypotheses `hh₁ : ∀ m, h m < 1` and `hε_small : ∀ m, ε m ≤ c₀ ^ 2 / 2` from
the convergence hypotheses `hh : Tendsto h atTop (𝓝 0)`, `hεlim : Tendsto ε atTop (𝓝 0)`, and `hc₀ :
0 < c₀`, via a uniform index shift `m ↦ m + M`.
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- Convergence of the metric discrepancy `ε` to `0` implies that `ε m` falls
below half the squared ellipticity constant `c₀ ^ 2 / 2` for all sufficiently
large `m`. -/
theorem eventually_metric_discrepancy_le_half_ellipticity
    {ε : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ε m ≤ c₀ ^ 2 / 2 :=
  hεlim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c₀ ^ 2 / 2))

/-- Convergence of the scale bound `h` and the metric discrepancy `ε` to `0`
yields a single index threshold `M` beyond which `h m < 1` and
`ε m ≤ c₀ ^ 2 / 2` hold uniformly. -/
theorem exists_index_shift_scale_and_metric_small
    {h ε : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hh : Tendsto h atTop (𝓝 0)) (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∃ M : ℕ, (∀ m ≥ M, h m < 1) ∧ (∀ m ≥ M, ε m ≤ c₀ ^ 2 / 2) := by
  have hh_ev : ∀ᶠ m in atTop, h m < 1 :=
    hh.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hε_ev : ∀ᶠ m in atTop, ε m ≤ c₀ ^ 2 / 2 :=
    eventually_metric_discrepancy_le_half_ellipticity hc₀ hεlim
  obtain ⟨Mh, hMh⟩ := Filter.eventually_atTop.mp hh_ev
  obtain ⟨Mε, hMε⟩ := Filter.eventually_atTop.mp hε_ev
  refine ⟨max Mh Mε, ?_, ?_⟩
  · intro m hm
    exact hMh m (le_trans (le_max_left Mh Mε) hm)
  · intro m hm
    exact hMε m (le_trans (le_max_right Mh Mε) hm)

/-- Section 8.9, (8.34). Restatement of `exists_logBandAngular_comparison_budget_of_metric_bounds`
with the uniform smallness hypotheses `hh₁` (`h m < 1`) and `hε_small` (`ε m ≤ c₀ ^ 2 / 2`)
discharged from `hh`, `hεlim`, and `hc₀` by shifting the sequence index by a threshold `M`. -/
theorem exists_logBandAngular_comparison_budget_of_metric_bounds_of_tendsto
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
    (hh₀ : ∀ m, 0 ≤ h m)
    (hε : ∀ m, 0 ≤ ε m)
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
  intro q₀ q₁ q₂ q₃ I hjet₀ hjet₁ hjet₂ hint hkern U
  obtain ⟨M, hMh, hMε⟩ := exists_index_shift_scale_and_metric_small hc₀ hh hεlim
  have hshift : Tendsto (fun m : ℕ ↦ m + M) atTop atTop := tendsto_add_atTop_nat M
  obtain ⟨e, ρ, he, hρ, hbound⟩ :=
    exists_logBandAngular_comparison_budget_of_metric_bounds
      hK y₀ hL₀ hL₁ hL₂ hLχ hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho hd hd' hg hdlim
      hb hb' hφr hφ₁ hφLip hPφ B Blim hc₀
      (fun m ↦ p (m + M)) (fun m ↦ H (m + M)) (fun m ↦ Z (m + M))
      (fun m t y v ↦ hEll (m + M) t y v)
      hB₀ (fun m t y ↦ hBnorm (m + M) t y)
      Q (fun m t y ζ ↦ hQ (m + M) t y ζ) hA
      (fun m t y ζ ζ' ↦ hQLip (m + M) t y ζ ζ') hD
      (hh.comp hshift) (fun m ↦ hh₀ (m + M))
      (fun m ↦ hMh (m + M) (Nat.le_add_left M m))
      (fun m ↦ hε (m + M))
      (fun m ↦ hMε (m + M) (Nat.le_add_left M m))
      (fun m t ↦ hH (m + M) t) (fun m t ↦ hHh (m + M) t)
      (fun m t y ↦ hbε (m + M) t y) (hεlim.comp hshift)
      χ hχ₀ Pχ hPχ (fun m t ↦ hχjet (m + M) t)
      (fun m ↦ hZ (m + M)) (fun m ↦ hZE (m + M)) (htight.comp hshift)
      (fun J m t ↦ hjet₀ J (m + M) t)
      (fun J m t ↦ hjet₁ J (m + M) t)
      (fun J m t ↦ hjet₂ J (m + M) t)
      (fun J m ↦ hint J (m + M))
      (fun J m ↦ hkern J (m + M))
  exact ⟨M, e, ρ, he, hρ, hbound⟩

end NLW

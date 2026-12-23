module

public import NLW.Acoustic.VanishCloseBandSumTarget
public import NLW.Acoustic.VanishCloseBandSumTransport

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumChart
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The band sums converge uniformly on the carrier

Section 8.9, (8.34): for `J` large and then for the late members the sum over the bands `j ≥ J` of
the symbols on the bands is uniformly close to `χ_J⁺ (k) χ₀ (l)` (`l` is the relative frequency `k̂`
of the paper) times the symbol in the frozen coefficients at relative magnitude one, at the
positions in the ball of radius `outer + 1` and the nonzero covectors, when the cutoff frequency is
above the covectors of the band sum, under the hypotheses of `exists_target_close`.

* `VanishCloseBandSumCoefficients.eventually_small_covector`: bounded covectors have small magnitudes.
* `VanishCloseBandSumCoefficients.exists_target_close`: the uniform closeness.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff
local notation "ω" => logBandWeight graphJoinBandStep

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

/-- At the times of the kind `highTimes` the scale is at most the scale of the member. -/
theorem bandScale_le_of_highTimes (hδ : 0 < δ) {m : ℕ} {t : ℝ} (ht : t ∈ S.highTimes m) :
    S.bandScale m t ≤ S.k (S.σ m) :=
  (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.1.le).2

theorem tendsto_scale : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) :=
  S.tendsto_k.comp S.strictMono.tendsto_atTop

/-- The profile at the point of a member, through the magnitudes. -/
theorem profile_point (L : GraphJoinPlateauLimitSymbols (outer + 1)) (n w : ℕ → ℝ) (τ : ℝ) (j m : ℕ)
    (p : PT) :
    let q := S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p)
    vanishCloseBandSumProfile L Bcomp n w τ j (S.bandSumPoint m p) =
      F₀ ((2 * Real.pi * q - n j) / w j) * φb (τ * (q / S.bandSumLog m p.1)) := by
  intro q
  have hk := S.bandSumCompare_nonneg m p
  have hN : 0 < S.bandSumLog m p.1 := zero_lt_one.trans_le (S.one_le_bandSumLog m p.1)
  have hf := vanishCloseFactor_pos L Bcomp (S.bandSumPoint m p)
  have hq : 0 ≤ q := mul_nonneg hk hf.le
  have h₁ : compactScaleMul (S.bandSumPoint m p).2.2.2.1 (vanishCloseFactor L Bcomp (S.bandSumPoint m p)) =
      q / (1 + q) := compactScaleMul_div_one_add hk hf
  have h₂ : compactScaleMul (S.bandSumPoint m p).2.2.2.2 (vanishCloseFactor L Bcomp (S.bandSumPoint m p)) =
      q / S.bandSumLog m p.1 / (1 + q / S.bandSumLog m p.1) := by
    have h := compactScaleMul_div_one_add (div_nonneg hk hN.le) hf
    rw [div_mul_eq_mul_div] at h
    exact h
  unfold vanishCloseBandSumProfile
  rw [h₁, h₂]
  exact congrArg₂ (· * ·) (compactifyProfile_ratio _ 1 hq)
    (compactifyProfile_ratio _ 0 (div_nonneg hq hN.le))

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} (hL : S.VanishCloseHighSymbols L)

include hS hc hB hEll hL

/-- Bounded covectors have small magnitudes at the late members, in both metrics. -/
theorem eventually_small_covector (R : ℝ) : ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ S.highTimes m →
    p.2.1 ∈ closedBall (0 : Space) (outer + 1) → p.2.2 ≠ 0 → ‖p.2.2‖ ≤ R →
      S.bandSumMagnitude m p < 1 ∧
        2 * Real.pi * (S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p)) < 1 := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) (outer + 1))).exists_bound_of_continuousOn
      (contDiff_lowPreRadianMetric hB).continuous.continuousOn
  let M₁ := max M₀ 0
  obtain ⟨C₀, hC₀⟩ := (isCompact_highUnitCarrier (outer + 1)).exists_bound_of_continuousOn
    (continuousOn_vanishCloseFactor L hL.frozen hB.continuous hc hEll)
  let C₁ := max C₀ 0
  let R' := max R 0
  let A := √(1 + 3 * D) * (1 + R')
  let A' := 2 * Real.pi * (√(1 + M₁ * R' ^ 2) * C₁)
  have hlim : Tendsto (fun m ↦ S.k (S.σ m) * (A + A')) atTop (𝓝 0) := by
    simpa only [zero_mul] using S.tendsto_scale.mul_const (A + A')
  have hA : 0 ≤ A := by positivity
  have hA' : 0 ≤ A' := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with m hm p ht hy hξ hR
  have hHk := S.bandScale_le_of_highTimes hS.damping_pos ht
  have hH := S.bandScale_pos m p.1
  have hR' : ‖p.2.2‖ ≤ R' := hR.trans (le_max_left _ _)
  have hk := S.k_pos (S.σ m)
  constructor
  · rw [bandSumMagnitude_eq_highRoot]
    have h₁ := hS.highRoot_le m p.1 p.2
    have h₂ : J p.2.2 ≤ 1 + R' := (japaneseBracket_le_one_add_norm _).trans (by linarith only [hR'])
    have h₃ : highRootAt (S.metric (S.σ m)) p.1 p.2 ≤ A :=
      h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
    calc _ ≤ S.k (S.σ m) * A := mul_le_mul hHk h₃ (Real.sqrt_nonneg _) hk.le
      _ ≤ S.k (S.σ m) * (A + A') := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA') hk.le
      _ < 1 := hm
  · have hw := S.bandSumPoint_mem m hy hξ
    have h₁ : vanishCloseFactor L Bcomp (S.bandSumPoint m p) ≤ C₁ :=
      (le_abs_self _).trans ((hC₀ _ hw).trans (le_max_left _ _))
    have hf := vanishCloseFactor_pos L Bcomp (S.bandSumPoint m p)
    have h₂ : ⟪p.2.2, lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ ≤
        M₁ * R' ^ 2 := by
      have h₃ := (hM₀ ((S.bandPhase m p.1).1, p.2.1) (mk_mem_prod hw.1 hy)).trans (le_max_left M₀ 0)
      refine (real_inner_le_norm _ _).trans ?_
      have h₄ := (lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1)).le_of_opNorm_le h₃ p.2.2
      calc _ ≤ ‖p.2.2‖ * (M₁ * ‖p.2.2‖) := mul_le_mul_of_nonneg_left h₄ (norm_nonneg _)
        _ = M₁ * ‖p.2.2‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h₅ : S.bandSumCompare m p ≤ S.k (S.σ m) * √(1 + M₁ * R' ^ 2) :=
      mul_le_mul hHk (Real.sqrt_le_sqrt (by linarith only [h₂])) (Real.sqrt_nonneg _) hk.le
    have h₆ := mul_le_mul h₅ h₁ hf.le (by positivity)
    calc _ ≤ 2 * Real.pi * (S.k (S.σ m) * √(1 + M₁ * R' ^ 2) * C₁) :=
          mul_le_mul_of_nonneg_left h₆ Real.two_pi_pos.le
      _ = S.k (S.σ m) * A' := by simp only [A']; ring
      _ ≤ S.k (S.σ m) * (A + A') := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hk.le
      _ < 1 := hm

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c₃ : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c₃ J₀ c' C')

include hA

omit hS hc hB hEll hL in
/-- The closeness of the magnitudes gives the closeness of the profiles. -/
private theorem exists_profile_close (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ (m : ℕ) (p : PT), S.bandScale m p.1 < Real.exp (-1) → ∀ q > 0,
      0 ≤ S.bandSumMagnitude m p → |S.bandSumMagnitude m p / (2 * Real.pi * q) - 1| < σ →
        |F₀ ((S.bandSumMagnitude m p - n j) / w j) * φb (S.bandSumMagnitude m p / S.bandSumLength α m p.1) -
          F₀ ((2 * Real.pi * q - n j) / w j) * φb (2 * Real.pi * α * (q / S.bandSumLog m p.1))| ≤ 2 * ε := by
  have hα := hA.strip_pos
  have hτ : 0 < 2 * Real.pi * α := mul_pos Real.two_pi_pos hα
  have hu {f : ℝ → ℝ} (hf : Continuous f) := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  obtain ⟨σ₁, hσ₁, h₁⟩ := hu (contDiff_vanishCloseStepProfile n (hA.width_pos j)).continuous
  obtain ⟨σ₂, hσ₂, h₂⟩ := hu (contDiff_vanishCloseTopProfile hτ).continuous
  refine ⟨min σ₁ σ₂, lt_min hσ₁ hσ₂, fun m p ht q hq hk h ↦ ?_⟩
  let k := S.bandSumMagnitude m p
  let q' := k / (2 * Real.pi)
  have hq' : 0 ≤ q' := div_nonneg hk Real.two_pi_pos.le
  let l := S.bandSumLog m p.1
  have hlog := one_lt_log_of_scale_lt ht
  have hl : l = Real.log (1 / S.bandScale m p.1) := max_eq_right hlog.le
  have hl₀ : 0 < l := by rw [hl]; exact zero_lt_one.trans hlog
  have hr : q' / q = k / (2 * Real.pi * q) := by
    simp only [q']
    rw [div_div]
  have hr' : q' / l / (q / l) = k / (2 * Real.pi * q) := by
    rw [div_div_div_cancel_right₀ hl₀.ne', hr]
  have hI {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith only)⟩
  have e₁ := h₁ _ (hI hq') _ (hI hq.le) (by
    rw [Real.dist_eq]
    exact (abs_ratio_sub_le hq' hq (by rw [hr])).trans_lt (h.trans_le (min_le_left _ _)))
  have e₂ := h₂ _ (hI (div_nonneg hq' hl₀.le)) _ (hI (div_pos hq hl₀).le) (by
    rw [Real.dist_eq]
    exact (abs_ratio_sub_le (div_nonneg hq' hl₀.le) (div_pos hq hl₀) (by rw [hr'])).trans_lt
      (h.trans_le (min_le_right _ _)))
  unfold vanishCloseStepProfile at e₁
  unfold vanishCloseTopProfile at e₂
  rw [compactifyProfile_ratio _ _ hq', compactifyProfile_ratio _ _ hq.le, Real.dist_eq] at e₁
  rw [compactifyProfile_ratio _ _ (div_nonneg hq' hl₀.le), compactifyProfile_ratio _ _
    (div_pos hq hl₀).le, Real.dist_eq] at e₂
  have hπ := Real.two_pi_pos.ne'
  have hk₁ : 2 * Real.pi * q' = k := mul_div_cancel₀ k hπ
  have hk₂ : 2 * Real.pi * α * (q' / l) = k / S.bandSumLength α m p.1 := by
    unfold bandSumLength
    rw [← hl]
    simp only [q']
    field_simp
  rw [hk₁] at e₁
  rw [hk₂] at e₂
  have hF := graph_join_band_step_spec.2.1 ((2 * Real.pi * q - n j) / w j)
  have hφ := graph_join_log_band_cutoff_spec.2.2.1 (k / S.bandSumLength α m p.1)
  have he (a b a' b' : ℝ) : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hF.1, abs_of_nonneg hφ.1]
  have h₃ := mul_le_mul e₁.le hφ.2 hφ.1 hε.le
  have h₄ := mul_le_mul hF.2 e₂.le (abs_nonneg _) zero_le_one
  linarith only [h₃, h₄]

/-- Section 8.9, (8.34): for `J` large, the band sums of the late members are uniformly close to
`χ_J⁺ (k) χ₀ (l)` times the value in the frozen coefficients at relative magnitude one. The symbols
on the bands are a continuous function `Ψ` of the chart point which does not see the cutoff in the
frequency where it is one, and the cutoff frequency is above the covectors of the band sum. -/
theorem exists_target_close {Ψ : HighChart → ℝ} (hΨ : ∀ x ∈ highChartRegular 1, ContinuousAt Ψ x)
    (hflat : ∀ x : HighChart, 1 < 4 * ((1 - x.2.1.2.2.2.1) ^ 2 / x.cutoffDen) - 1 → Ψ x = Ψ x.flat)
    {ε : ℝ} (hε : 0 < ε) : ∃ j₁ ≥ J₀, ∀ j₀ ≥ j₁, ∀ᶠ m in atTop,
      ∀ (A : ℝ → ℕ → PT → ℝ) (N : ℕ → ℝ), (∀ m, 1 ≤ N m) → (∀ ν, 0 < ν → ∀ t r, 0 < r →
        ∀ v : Space × Space, v.2 ≠ 0 → A ν m (t, v.1, r • v.2) = Ψ (S.bandSumChartPoint N ν m t r v)) →
      ∀ p : PT, p.1 ∈ S.highTimes m → p.2.1 ∈ closedBall (0 : Space) (outer + 1) → p.2.2 ≠ 0 →
        (S.bandSumMagnitude m p ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m p.1 + 1) →
          ‖p.2.2‖ < N m) →
        |S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p -
          vanishCloseBandSumProfile L Bcomp n w (2 * Real.pi * α) j₀ (S.bandSumPoint m p) *
            vanishCloseBandSumValue L δ Ψ (S.bandSumPoint m p)| ≤ ε := by
  have hα := hA.strip_pos
  have hδ := hS.damping_pos
  obtain ⟨C₀, hC₀⟩ := (isCompact_highUnitCarrier (outer + 1)).exists_bound_of_continuousOn
    (continuousOn_vanishCloseBandSumValue L hL.frozen δ hΨ)
  let C := max C₀ 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  have hε₁ : 0 < ε / 4 := by positivity
  obtain ⟨ρ₁, hρ₁, hfrozen⟩ := hS.exists_frozen_close hL hΨ hε₁
  obtain ⟨J₁, hJ₁, hser⟩ := exists_series_close (S := S) hA hε₁ hC
  obtain ⟨J₂, hJ₂, hrat⟩ := hA.exists_ratio_le (η := min 1 (ρ₁ / 2))
    (lt_min one_pos (half_pos hρ₁)) (max 2 (4 / ρ₁))
  refine ⟨max J₁ J₂, hJ₁.trans (le_max_left _ _), fun j₀ hj₀ ↦ ?_⟩
  have hj₁ : J₁ ≤ j₀ := (le_max_left _ _).trans hj₀
  have hj₂ : J₂ ≤ j₀ := (le_max_right _ _).trans hj₀
  have hJj : J₀ ≤ j₀ := hJ₁.trans hj₁
  obtain ⟨Λ, hΛ, hs⟩ := hser j₀ hj₁
  obtain ⟨σ, hσ, hprof⟩ := exists_profile_close (S := S) hA j₀ (ε := ε / (4 * C)) (by positivity)
  obtain ⟨ρ₂, hρ₂, hratio⟩ := hS.exists_ratio_close hc hEll hL (half_pos hσ)
  let R := max ρ₁⁻¹ ρ₂⁻¹
  obtain ⟨T, hT, hTN⟩ := hS.exists_length_bound hα
  have hn₂ : 2 ≤ n j₀ := (le_max_left _ _).trans (hrat j₀ hj₂).2
  filter_upwards [hfrozen, hratio, hS.eventually_small_covector hc hB hEll hL R, S.eventually_scale_lt, hTN,
    hT.eventually (gt_mem_nhds (inv_pos.mpr hΛ))] with m hm₁ hm₂ hm₃ hm₄ hm₅ hm₆
  intro A N hN hQ p ht hy hξ hreg
  have hsmall : S.bandScale m p.1 < Real.exp (-1) := S.bandScale_lt_of_pos hδ hm₄ ht.1
  have hNt := (bandSumLength_inv_lt (S := S) hα hsmall).1
  have hw := S.bandSumPoint_mem m hy hξ
  let r := vanishCloseBandSumValue L δ Ψ (S.bandSumPoint m p)
  have hr : |r| ≤ C := (hC₀ _ hw).trans (le_max_left _ _)
  rw [profile_point]
  by_cases hbig : ‖p.2.2‖ ≤ R
  · -- both sides vanish
    obtain ⟨h₁, h₂⟩ := hm₃ p ht hy hξ hbig
    have h₃ : S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p = 0 := by
      by_contra hne
      have h := series_high hA hJj hne
      linarith only [h, h₁, hn₂]
    have h₄ : F₀ ((2 * Real.pi * (S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p)) -
        n j₀) / w j₀) = 0 := graph_join_band_step_spec.2.2.1 _ ((div_le_iff₀ (hA.width_pos j₀)).mpr (by
      have h := hA.width_le j₀ hJj
      linarith only [h, h₂, hn₂]))
    rw [h₃, h₄, zero_mul, zero_mul, sub_zero, abs_zero]
    exact hε.le
  have hbig' : R < ‖p.2.2‖ := not_le.mp hbig
  have hξ₁ : ρ₁⁻¹ ≤ ‖p.2.2‖ := (le_max_left _ _).trans hbig'.le
  have hξ₂ : ρ₂⁻¹ ≤ ‖p.2.2‖ := (le_max_right _ _).trans hbig'.le
  have hΛN : Λ ≤ S.bandSumLength α m p.1 := by
    have h := (hm₅.2 p.1 ht.1).trans hm₆.le
    exact (inv_le_inv₀ hNt hΛ).mp h
  have hJξ := japaneseBracket_pos p.2.2
  have hlen : 0 < (S.bandSumRadialPoint 0 m p).length := by
    have h := bandSumMagnitude_eq_length (S := S) 0 m p
    have h₁ := hS.magnitude_pos m p
    rw [h] at h₁
    exact pos_of_mul_pos_right h₁ (mul_pos (S.bandScale_pos m p.1) hJξ).le
  -- the symbols on the bands
  have hterm (j : ℕ) (hj : j ≥ j₀) (hne : S.bandSumWeight n α φb 0 (ω n w) j m (p.1, p.2) ≠ 0) :
      |A (n j) m (p.1, p.2) - r| ≤ ε / 4 := by
    have hk := right_ne_zero_of_mul hne
    have hφ : φb (n j / S.bandSumLength α m p.1) ≠ 0 := fun h ↦ hne (by
      change φb (n j / S.bandSumLength α m p.1) * _ * _ = 0
      rw [h, zero_mul, zero_mul])
    obtain ⟨hrj, hnj⟩ := hrat j (hj₂.trans hj)
    have hν₂ : 2 ≤ n j := (le_max_left _ _).trans hnj
    have hν : 0 < n j := zero_lt_two.trans_le hν₂
    have hνρ : 4 / ρ₁ ≤ n j := (le_max_right _ _).trans hnj
    have hcen := hA.abs_sub_center_le (hJj.trans hj) hrj hk
    have hη₁ := mul_le_mul_of_nonneg_right (min_le_left 1 (ρ₁ / 2)) hν.le
    have hη₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (ρ₁ / 2)) hν.le
    change |S.bandSumMagnitude m p - n j| ≤ _ at hcen
    -- the covector is below the cutoff frequency
    have hmag : S.bandSumMagnitude m p ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m p.1 + 1) := by
      have h₁ : n j ≤ narrowWindowB / 5 * S.bandSumLength α m p.1 := by
        rw [← div_le_iff₀ hNt]
        exact (lt_of_not_ge fun h ↦ hφ (graph_join_log_band_cutoff_spec.2.2.2.2.2.1 _ h)).le
      have h₂ := (abs_le.mp hcen).2
      have h₃ : 0 ≤ narrowWindowB * S.bandSumLength α m p.1 :=
        mul_nonneg (by norm_num [narrowWindowB]) hNt.le
      linarith only [h₁, h₂, h₃, hη₁]
    have hNm := hreg hmag
    have hA₁ : A (n j) m (p.1, p.2) =
        Ψ (S.bandSumChartPoint N (n j) m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2)) := by
      have h := hQ (n j) hν p.1 (J p.2.2) hJξ (p.2.1, (J p.2.2)⁻¹ • p.2.2)
        (smul_ne_zero (inv_ne_zero hJξ.ne') hξ)
      simp only [smul_inv_smul₀ hJξ.ne'] at h
      exact h
    have hfl := hflat (S.bandSumChartPoint N (n j) m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2))
      (HighChart.lt_of_frequency (zero_lt_one.trans_le (hN m)) hJξ (by
        change ‖J p.2.2 • (J p.2.2)⁻¹ • p.2.2‖ < N m
        rwa [smul_inv_smul₀ hJξ.ne']))
    let u := S.bandSumMagnitude m p / n j / (1 + S.bandSumMagnitude m p / n j)
    have hk₀ : 0 < S.bandSumMagnitude m p / n j := div_pos (hS.magnitude_pos m p) hν
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith only)⟩
    have hu₁ : |u - 1 / 2| < ρ₁ := by
      have h₁ : |S.bandSumMagnitude m p / n j - 1| ≤ 3 / 4 * ρ₁ := by
        rw [div_sub_one hν.ne', abs_div, abs_of_pos hν, div_le_iff₀ hν]
        rw [div_le_iff₀ hρ₁] at hνρ
        linarith only [hcen, hνρ, hη₂]
      have h₂ := abs_ratio_sub_le (ε := 3 / 4 * ρ₁) hk₀.le one_pos (by rw [div_one]; exact h₁)
      rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h₂
      refine h₂.trans_lt ?_
      linarith only [hρ₁]
    rw [hA₁, hfl, bandSumRadialPoint_flat N hν m p hlen]
    exact (hm₁ p ht hy hξ₁ u hu hu₁).le
  have h₁ := hs A m p.1 p.2 r hsmall hΛN hr hterm
  obtain ⟨hq, hq₁⟩ := hm₂ p ht hy hξ₂
  have hf := vanishCloseFactor_pos L Bcomp (S.bandSumPoint m p)
  have h₂ := hprof m p hsmall _ (mul_pos hq hf) (hS.magnitude_pos m p).le
    (hq₁.trans_lt (half_lt_self hσ))
  have h₃ := mul_le_mul h₂ hr (abs_nonneg _) (by positivity)
  rw [← abs_mul, sub_mul] at h₃
  have h₄ : 2 * (ε / (4 * C)) * C = ε / 2 := by
    field_simp
    norm_num
  rw [h₄] at h₃
  have h₅ := abs_sub_le (S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m
    p) (F₀ ((S.bandSumMagnitude m p - n j₀) / w j₀) *
      φb (S.bandSumMagnitude m p / S.bandSumLength α m p.1) * r) (F₀ ((2 * Real.pi *
        (S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p)) - n j₀) / w j₀) *
          φb (2 * Real.pi * α * (S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p) /
            S.bandSumLog m p.1)) * r)
  refine h₅.trans ?_
  change |S.bandSumSeries _ _ _ _ A m p - _| ≤ 2 * (ε / 4) at h₁
  exact (add_le_add h₁ h₃).trans_eq (by ring)

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW

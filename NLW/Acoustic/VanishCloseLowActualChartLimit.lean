module

public import NLW.Acoustic.VanishCloseLowActualChart
public import NLW.Acoustic.VanishCloseLowActualChartRay

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The charts of the members and the frozen charts

Step 3 of the proof of Lemma 8.11. At high frequencies, and at positions close to the ball of the
tests, the charts of the members of the sequence are close to the charts in the frozen coefficients,
under the hypothesis that the coefficients of the members approach the limiting jets. A continuous
function of the chart which is small on the frozen charts is therefore small on the charts of the
members.

* `lowFrozenCharts`: the compact set of frozen charts.
* `eventually_lowActual_chart_lt`: the comparison.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)

variable {R : ℝ}

/-- The charts in the frozen coefficients at positions of the closed ball of radius `r`. -/
@[expose] def lowFrozenCharts (L : GraphJoinPlateauLimitSymbols R) (δ r : ℝ) : Set HighChart :=
  (fun x : TorusPhase × Space × ℝ × Space ↦ highFrozenChart L δ x.1 x.2.1 x.2.2.1 x.2.2.2) ''
    (torusPhaseSet ×ˢ closedBall (0 : Space) r ×ˢ Icc (0 : ℝ) 1 ×ˢ sphere (0 : Space) 1)

theorem isCompact_lowFrozenCharts (L : GraphJoinPlateauLimitSymbols R) (δ r : ℝ) :
    IsCompact (lowFrozenCharts L δ r) := by
  refine (isCompact_torusPhaseSet.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_sphere _ _)))).image ?_
  have h := (continuous_highSymbolJet L δ).comp (continuous_const (y := (0 : ℝ)) |>.prodMk
    (continuous_fst.prodMk continuous_snd.fst : Continuous fun x : TorusPhase × Space × ℝ × Space ↦
      (x.1, x.2.1)))
  exact h.prodMk ((continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
    continuous_const))).prodMk (continuous_snd.snd.snd.prodMk continuous_const))

/-- The frozen charts are regular. -/
theorem lowFrozenCharts_subset (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0) (δ : ℝ) {r : ℝ}
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    lowFrozenCharts L δ r ⊆ highChartRegular c₀ := by
  rintro _ ⟨⟨θ, y, s, d⟩, ⟨hθ, hy, hs, hd⟩, rfl⟩
  let g := highFrozenChart L δ θ y s d
  have hd₁ : ‖d‖ = 1 := mem_sphere_zero_iff_norm.1 hd
  have hsq : g.lengthSq = ⟪d, L.b (L.p₀, θ, y) d⟫_ℝ := by
    change (0 : ℝ) ^ 2 + HighChart.quad (fun i j ↦ highEntry i j (L.b (0, (θ, y)))) d = _
    rw [quad_highEntry, hp₀]
    ring
  have hl : 0 < g.lengthSq := by
    rw [hsq, real_inner_comm]
    exact hpos θ hθ y hy d hd
  have hlen : 0 < g.length := Real.sqrt_pos.2 hl
  refine ⟨norm_pos_iff.1 (by change 0 < ‖d‖; rw [hd₁]; exact one_pos), hl, ?_, ?_⟩
  · change 0 < 1 - s + s * (c₀ * g.length)
    rcases hs.2.lt_or_eq with h | h
    · have h₁ : 0 ≤ s * (c₀ * g.length) := mul_nonneg hs.1 (mul_pos hc₀ hlen).le
      linarith only [h, h₁]
    · have h₁ := mul_pos hc₀ hlen
      rw [show s = 1 from h, sub_self, zero_add, one_mul]
      exact h₁
  · change 0 < (1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖d‖ ^ 2
    norm_num

/-- A function which is continuous on the regular charts and small on the frozen charts is small
near the frozen charts. -/
theorem exists_lowFrozen_chart_lt (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0) (δ : ℝ) {r : ℝ}
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) {Ψ : HighChart → ℝ}
    (hΨ : ContinuousOn Ψ (highChartRegular c₀)) {ε : ℝ} (h : ∀ g ∈ lowFrozenCharts L δ r, |Ψ g| < ε) :
    ∃ η > 0, ∀ g, ∀ g₀ ∈ lowFrozenCharts L δ r, dist g g₀ < η → |Ψ g| < ε := by
  have ho : IsOpen (highChartRegular c₀ ∩ (fun g ↦ |Ψ g|) ⁻¹' Iio ε) :=
    hΨ.abs.isOpen_inter_preimage (isOpen_highChartRegular c₀) isOpen_Iio
  obtain ⟨η, hη, hsub⟩ := (isCompact_lowFrozenCharts L δ r).exists_thickening_subset_open ho
    fun g hg ↦ ⟨lowFrozenCharts_subset L hp₀ δ hpos hc₀ hg, h g hg⟩
  exact ⟨η, hη, fun g g₀ hg₀ hd ↦ (hsub (mem_thickening_iff.2 ⟨g₀, hg₀, hd⟩)).2⟩

/-- The direction `ξ / ⟨ξ⟩` and `1 / ⟨ξ⟩` at high frequencies. -/
private theorem direction_close {ξ : Space} (hξ : 1 ≤ ‖ξ‖) :
    ‖(J ξ)⁻¹ • ξ - ‖ξ‖⁻¹ • ξ‖ ≤ ‖ξ‖⁻¹ ∧ (J ξ)⁻¹ ≤ ‖ξ‖⁻¹ := by
  have h₀ : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
  have hJ := japaneseBracket_pos ξ
  have h₁ : ‖ξ‖ ≤ J ξ := norm_le_japaneseBracket ξ
  have h₂ : (J ξ)⁻¹ ≤ ‖ξ‖⁻¹ := inv_anti₀ h₀ h₁
  refine ⟨?_, h₂⟩
  have h₃ : J ξ ≤ ‖ξ‖ + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₄ : (‖ξ‖ + 1) ^ 2 = 1 + ‖ξ‖ ^ 2 + 2 * ‖ξ‖ := by ring
    rw [h₄]
    exact le_add_of_nonneg_right (by positivity)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h₂), sub_mul,
    inv_mul_cancel₀ h₀.ne']
  have h₅ : (J ξ)⁻¹ * ‖ξ‖ = 1 - (J ξ)⁻¹ * (J ξ - ‖ξ‖) := by
    rw [mul_sub, inv_mul_cancel₀ hJ.ne']
    ring
  have h₆ : (J ξ)⁻¹ * (J ξ - ‖ξ‖) ≤ (J ξ)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left (by linarith only [h₃]) (inv_nonneg.2 hJ.le)
  rw [h₅]
  linarith only [h₆, h₂]

variable {δ : ℝ} {A : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space} {H : ℕ → ℝ → ℝ}
  {ϑ : ℕ → ℝ → TorusPhase} {L : GraphJoinPlateauLimitSymbols R}

/-- The charts of the members at high frequencies and at positions close to a ball are close to
frozen charts at positions of the ball. -/
private theorem eventually_chart_close {r : ℝ} (hr : 0 < r) (hH : ∀ k t, 0 < H k t)
    (hϑ : ∀ k t, ϑ k t ∈ torusPhaseSet)
    (hcoef : ∀ e > 0, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (r + 1),
      ‖highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) -
        highSymbolJet L δ (0, (ϑ k t, y))‖ ≤ e) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (r + ρ), ∀ ξ, Λ ≤ ‖ξ‖ →
      ∀ N, ∃ g₀ ∈ lowFrozenCharts L δ r, dist (highChartAt (lowChartMetric (A k)) (lowChartDrift (b k))
        (ϑ k t) (H k t) N 0 (J ξ) t (y, (J ξ)⁻¹ • ξ)).flat g₀ < η := by
  -- uniform continuity of the frozen coefficients
  have hcomp : IsCompact (torusPhaseSet ×ˢ closedBall (0 : Space) (r + 1)) :=
    isCompact_torusPhaseSet.prod (isCompact_closedBall _ _)
  have hjet : Continuous fun x : TorusPhase × Space ↦ highSymbolJet L δ (0, x) :=
    (continuous_highSymbolJet L δ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨ρ₀, hρ₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hjet.continuousOn) (η / 2) (half_pos hη)
  let ρ := min 1 (min (ρ₀ / 2) (η / 2))
  have hρ : 0 < ρ := lt_min one_pos (lt_min (half_pos hρ₀) (half_pos hη))
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hρ₂ : ρ < ρ₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₀)
  have hρ₃ : ρ < η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  refine ⟨ρ, hρ, max 1 (2 / η), (hcoef (η / 4) (by positivity)).mono fun k hk t ht y hy ξ hξ N ↦ ?_⟩
  have hξ₁ : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  have hξ₂ : ‖ξ‖⁻¹ < η := by
    have h₁ : 2 / η ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
    have h₂ := inv_anti₀ (by positivity) h₁
    rw [inv_div] at h₂
    exact h₂.trans_lt (half_lt_self hη)
  have hy' : ‖y‖ ≤ r + ρ := mem_closedBall_zero_iff.1 hy
  -- the closest position in the ball
  obtain ⟨y₀, hy₀, hyy⟩ : ∃ y₀ ∈ closedBall (0 : Space) r, dist y y₀ ≤ ρ := by
    rcases le_or_gt ‖y‖ r with h | h
    · exact ⟨y, mem_closedBall_zero_iff.2 h, by rw [dist_self]; exact hρ.le⟩
    · have h₀ : 0 < ‖y‖ := hr.trans h
      refine ⟨(r * ‖y‖⁻¹) • y, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ h₀.ne', mul_one]
      · have h₁ : y - (r * ‖y‖⁻¹) • y = (1 - r * ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
        have h₂ : r * ‖y‖⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h₀]
          exact h.le
        rw [dist_eq_norm, h₁, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h₂), sub_mul, mul_assoc,
          inv_mul_cancel₀ h₀.ne']
        linarith only [hy']
  have hH₀ := hH k t
  have hJ := japaneseBracket_pos ξ
  let s := H k t * J ξ / (1 + H k t * J ξ)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one⟩
  let d := ‖ξ‖⁻¹ • ξ
  have hd : d ∈ sphere (0 : Space) 1 := mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (zero_lt_one.trans_le hξ₁)))
  refine ⟨highFrozenChart L δ (ϑ k t) y₀ s d, ⟨(ϑ k t, y₀, s, d), ⟨hϑ k t, hy₀, hs, hd⟩, rfl⟩, ?_⟩
  obtain ⟨hdir, hinv⟩ := direction_close hξ₁
  have hyR : y ∈ closedBall (0 : Space) (r + 1) := closedBall_subset_closedBall (by linarith only [hρ₁]) hy
  have hcl : dist (highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y))
      (highSymbolJet L δ (0, (ϑ k t, y₀))) < η := by
    have h₁ := hk t ht y hyR
    have h₂ := hunif (ϑ k t, y) ⟨hϑ k t, hyR⟩ (ϑ k t, y₀)
      ⟨hϑ k t, closedBall_subset_closedBall (by linarith only) hy₀⟩ (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hρ₀ (hyy.trans_lt hρ₂))
    rw [← dist_eq_norm] at h₁
    have h₃ := dist_triangle (highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y))
      (highSymbolJet L δ (0, (ϑ k t, y))) (highSymbolJet L δ (0, (ϑ k t, y₀)))
    linarith only [h₁, h₂, h₃, hη]
  change dist ((highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y),
    (ϑ k t, y, s, (0 : ℝ), (0 : ℝ)), ((J ξ)⁻¹ • ξ, (J ξ)⁻¹)) : HighChart)
      (highSymbolJet L δ (0, (ϑ k t, y₀)), (ϑ k t, y₀, s, 0, 0), (d, 0)) < η
  simp only [Prod.dist_eq, dist_self]
  refine max_lt hcl (max_lt (max_lt hη (max_lt (hyy.trans_lt hρ₃) hη))
    (max_lt ?_ ?_))
  · rw [dist_eq_norm]
    exact hdir.trans_lt hξ₂
  · rw [dist_zero_right, Real.norm_of_nonneg (inv_nonneg.2 hJ.le)]
    exact hinv.trans_lt hξ₂

/-- Step 3 of the proof of Lemma 8.11. A continuous function of the chart which is smaller than `ε`
on the frozen charts of the ball of radius `r` is smaller than `ε` on the charts of the members, at
high frequencies, late in the sequence, and at positions close to the ball. -/
theorem eventually_lowActual_chart_lt (hp₀ : L.p₀ = 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) (hH : ∀ k t, 0 < H k t) (hϑ : ∀ k t, ϑ k t ∈ torusPhaseSet)
    (hcoef : ∀ e > 0, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (r + 1),
      ‖highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) -
        highSymbolJet L δ (0, (ϑ k t, y))‖ ≤ e) {c₀ : ℝ} (hc₀ : 0 < c₀) {Ψ : HighChart → ℝ}
    (hΨ : ContinuousOn Ψ (highChartRegular c₀)) {ε : ℝ} (h : ∀ g ∈ lowFrozenCharts L δ r, |Ψ g| < ε) :
    ∃ ρ > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (r + ρ), ∀ ξ, Λ ≤ ‖ξ‖ →
      ∀ N, |Ψ (highChartAt (lowChartMetric (A k)) (lowChartDrift (b k)) (ϑ k t) (H k t) N 0 (J ξ) t
        (y, (J ξ)⁻¹ • ξ)).flat| < ε := by
  obtain ⟨η, hη, hη₁⟩ := exists_lowFrozen_chart_lt L hp₀ δ hpos hc₀ hΨ h
  obtain ⟨ρ, hρ, Λ, hk⟩ := eventually_chart_close (A := A) (b := b) hr hH hϑ hcoef hη
  refine ⟨ρ, hρ, Λ, hk.mono fun k hk t ht y hy ξ hξ N ↦ ?_⟩
  obtain ⟨g₀, hg₀, hd⟩ := hk t ht y hy ξ hξ N
  exact hη₁ _ g₀ hg₀ hd

end NLW

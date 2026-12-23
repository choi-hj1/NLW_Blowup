module

public import NLW.Acoustic.TiltedTimeFoliation
import all NLW.Acoustic.TiltedTimeLevel
import all NLW.Acoustic.TiltedTimeGlue
import NLW.Angular.ConeSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Existence of the tilted foliation

(4.8), Lemma 6.5 and Theorem 3(i). Let `B` be the section height. If the graph with parameter `t₂`
lies inside the region of exactness `‖y‖ < Sx`, and the graphs from `s₁` on stay away from the
center, then the time function satisfies `TiltedRadii` with the ball of the interior solution
strictly inside the region of exactness. Suppose moreover that at all points with `σ₀ ≤ ‖y‖` the
null height lies below the graph with parameter `t₁`. Then points of the unit ball above the initial
level lie on a tilted graph with parameter at least `t₁`. Only the section height enters; there is
no assumption on a profile.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The height at which the interior slab starts lies away from the center. -/
theorem exists_tilted_center {height : Phys → ℝ} {l s₁ : ℝ} (hl : 0 < l)
    (hsm : ContDiff ℝ ∞ height) (hper : AcousticPhysicalPeriodic height)
    (h : ∀ (θ : Angles) (y : UnitSphere), height (s₁, θ, (y : Space)) < 1 / l) :
    ∃ ρ₁ > (0 : ℝ), ∀ z : Slow, ‖z.2‖ < ρ₁ →
      height (s₁, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2 := by
  have hper' : AcousticPhysicalPeriodic fun x ↦ -height x := by
    have hn (i : Fin 2) : Periodic (fun x ↦ -height x) (acousticPhysicalAnglePeriod i) :=
      fun x ↦ congrArg Neg.neg (hper i x)
    exact hn
  obtain ⟨c, hc, hc'⟩ := exists_lt_of_periodic_section hsm.continuous.neg hper'
    (c := -(1 / l)) fun θ y ↦ neg_lt_neg (h θ y)
  have h₀ : tiltedNullHeight l (0 : Space) = 1 / l := by simp [tiltedNullHeight_eq]
  have hN : ∀ᶠ y : Space in 𝓝 0, -c < tiltedNullHeight l y :=
    continuousAt_const.eventually_lt (continuous_tiltedNullHeight hl).continuousAt
      (by rw [h₀]; linarith)
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 hN
  refine ⟨ρ₁, hρ₁, fun z hz ↦ ?_⟩
  have h₁ : c < -height (s₁, z.1, (sphereNormalize z.2 : Space)) := hc' z.1 (sphereNormalize z.2)
  linarith [hb z.2 (by simpa using hz)]

namespace TiltedTimeSetup

variable {height : Phys → ℝ} {l s₁ t₀ t₀' t₁ σ₀ σ : ℝ} {z : Slow}

local notation "s" => tiltedLevel height l s₁
local notation "inn" => tiltedTimeInner height l s₁ t₀ t₀'
local notation "τ" => tiltedTime height l s₁ t₀ t₀' t₁ σ₀ σ

/-- A point whose null height is below the graph with parameter `t` lies on a
graph with a larger parameter. -/
theorem mem_and_lt (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) {t : ℝ}
    (ht : t ∈ Ioo s₁ (3 / 2)) (hz : z.2 ≠ 0) (hz₁ : ‖z.2‖ < 1)
    (hN : tiltedNullHeight l z.2 < height (t, z.1, (sphereNormalize z.2 : Space))) :
    z ∈ tiltedLevelDomain height l s₁ ∧ t < s z := by
  have hlt : height (t, z.1, (sphereNormalize z.2 : Space)) <
      height (s₁, z.1, (sphereNormalize z.2 : Space)) :=
    strictAntiOn_tiltedSection h.smooth h.speed z.1 (sphereNormalize z.2)
      ⟨le_rfl, h.start_le⟩ (Ioo_subset_Icc_self ht) ht.1
  have hD : z ∈ tiltedLevelDomain height l s₁ :=
    ⟨hz, (h.stop _ _).trans (tiltedNullHeight_pos h.l_pos hz₁), hN.trans hlt⟩
  exact ⟨hD, (lt_tiltedLevel_iff h.smooth h.speed hD h.start_le (Ioo_subset_Icc_self ht)).2 hN⟩

/-- Assume that the null height lies below the graph with parameter `t₁` at all
points with `σ₀ ≤ ‖y‖`. Then points of the unit ball above the initial level lie
on a tilted graph with parameter at least `t₁`. -/
theorem mem_of_level_le (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ)
    (hout : ∀ z : Slow, σ₀ ≤ ‖z.2‖ →
      tiltedNullHeight l z.2 < height (t₁, z.1, (sphereNormalize z.2 : Space)))
    (hz : ‖z.2‖ < 1) (ha : σ₀ ^ 2 / 2 ≤ τ z) :
    z ∈ tiltedLevelDomain height l s₁ ∧ t₁ ≤ s z := by
  have ht₁ : t₁ ∈ Ioo s₁ (3 / 2) := ⟨by linarith [h.lt₀, h.lt₁, h.lt₂], h.lt₃⟩
  rcases le_total σ₀ ‖z.2‖ with h₁ | h₁
  · have h₂ := h.mem_and_lt ht₁ (norm_pos_iff.1 (h.σ₀_pos.trans_le h₁)) hz (hout z h₁)
    exact ⟨h₂.1, h₂.2.le⟩
  · have h₂ : t₁ ≤ s z := by
      by_contra hlt
      have h₃ := mul_pos h.slope_pos (sub_pos.2 (h.inner_lt hz (not_le.1 hlt)))
      rw [h.time_eq_inner h₁] at ha
      linarith
    refine ⟨(h.mem_or_eventually hz).resolve_right fun h₃ ↦ ?_, h₂⟩
    linarith [h₃.self_of_nhds, h.lt₁, h.lt₂]

/-- Section 4.1, (4.8): the geometry of the tilted foliation. -/
theorem exists_tiltedRadii (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ)
    (hper : AcousticPhysicalPeriodic height) {t₂ Sx : ℝ} (ht₂ : t₂ ∈ Ioo t₁ (3 / 2))
    (hSx : 0 < Sx) (hSσ : Sx ≤ σ₀)
    (hx : ∀ (θ : Angles) (y : UnitSphere),
      (nullPlaneCoords l 1 Sx).2 < height (t₂, θ, (y : Space))) :
    ∃ r₀ ρ₀ S' S a' : ℝ, S < Sx ∧ TiltedRadii τ r₀ ρ₀ S' S σ (σ₀ ^ 2 / 2) a' := by
  have ht₁ : t₁ ∈ Ioo s₁ (3 / 2) := ⟨by linarith [h.lt₀, h.lt₁, h.lt₂], h.lt₃⟩
  have ht₂' : t₂ ∈ Ioo s₁ (3 / 2) := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hσ1 : σ₀ < 1 := h.σ₀_lt.trans h.σ_lt
  have hM := h.slope_pos
  obtain ⟨c', hc', hcx⟩ := exists_lt_of_periodic_section h.smooth.continuous hper hx
  -- the radius `S'`
  have hcont : ContinuousAt (fun r : ℝ ↦ (nullPlaneCoords l 1 r).2) Sx := by
    have hl := h.l_pos
    change ContinuousAt (fun r : ℝ ↦ (1 - r) / (l * (1 + r))) Sx
    exact (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by positivity)
  obtain ⟨b, hb, hbs⟩ := exists_Ioc_subset_of_mem_nhds
    ((hcont.eventually_lt continuousAt_const hc').and (lt_mem_nhds hSx)) (exists_lt Sx)
  set S' := (max b 0 + Sx) / 2 with hS'
  have hmax : max b 0 < Sx := max_lt hb hSx
  have hS'x : S' < Sx := by linarith
  have hS'b : b < S' := (le_max_left b 0).trans_lt (by linarith)
  have hS'0 : 0 < S' := (le_max_right b 0).trans_lt (by linarith)
  have hS'c : (nullPlaneCoords l 1 S').2 < c' := (hbs ⟨hS'b, hS'x.le⟩).1
  have hNS (z : Slow) (hz : S' ≤ ‖z.2‖) : tiltedNullHeight l z.2 <
      height (t₂, z.1, (sphereNormalize z.2 : Space)) := by
    have hn : ‖S' • (sphereNormalize z.2 : Space)‖ = S' := by
      rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_of_nonneg hS'0.le]
    have h₁ := tiltedNullHeight_le h.l_pos (hn.trans_le hz)
    have h₂ : tiltedNullHeight l (S' • (sphereNormalize z.2 : Space)) =
        (nullPlaneCoords l 1 S').2 := by rw [tiltedNullHeight, hn]
    rw [h₂] at h₁
    exact (h₁.trans_lt hS'c).trans (hcx _ _)
  -- the radius `ρ₀`
  obtain ⟨ρ₁, hρ₁, hcen⟩ := h.center
  have hlow (z : Slow) (hz : ‖z.2‖ < ρ₁) : s z < t₁ := by
    refine tiltedLevel_lt_of_lt h.smooth h.speed (Ioo_subset_Ioc_self ht₁)
      (lt_trans ?_ (hcen z hz))
    exact strictAntiOn_tiltedSection h.smooth h.speed z.1 (sphereNormalize z.2)
      ⟨le_rfl, h.start_le⟩ (Ioo_subset_Icc_self ht₁) ht₁.1
  set ρ₀ := min (ρ₁ / 2) (S' / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (by linarith) (by linarith)
  have hρ₀1 : ρ₀ ≤ ρ₁ / 2 := min_le_left _ _
  have hρ₀S : ρ₀ ≤ S' / 2 := min_le_right _ _
  set a' := σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (t₂ - t₁) with ha'
  have ha'lt : a' < σ₀ ^ 2 := by
    have h₁ := mul_lt_mul_of_pos_left (sub_lt_sub_right ht₂.2 t₁) hM
    rw [div_mul_cancel₀ _ (sub_pos.2 h.lt₃).ne'] at h₁
    linarith
  have haa : σ₀ ^ 2 / 2 < a' := by linarith [mul_pos hM (sub_pos.2 ht₂.1)]
  obtain ⟨hp₁, hp₂⟩ := time_periodic (l := l) (s₁ := s₁) (t₀ := t₀) (t₀' := t₀') (t₁ := t₁)
    (σ₀ := σ₀) (σ := σ) hper
  refine ⟨ρ₀ / 2, ρ₀, S', (S' + Sx) / 2, a', by linarith, ?_, ?_, h.contDiff_time, hp₁, hp₂,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ h.time_eq_radius hz⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      h.σ₀_pos.trans h.σ₀_lt, h.σ_lt⟩
  · exact ⟨by have := pow_pos h.σ₀_pos 2; linarith, haa⟩
  · -- below the initial level
    have hz₁ : ‖z.2‖ < 1 := by linarith
    rw [h.time_eq_inner (by linarith)]
    have h₁ := mul_pos hM (sub_pos.2 (h.inner_lt hz₁ (hlow z (by linarith))))
    linarith
  · -- above the second level
    rcases lt_or_ge ‖z.2‖ 1 with hz₁ | hz₁
    · have h₁ := h.mem_and_lt ht₂' (norm_pos_iff.1 (hS'0.trans_le hz)) hz₁ (hNS z hz)
      have h₂ : inn z = s z := h.inner_eq_level (by linarith [h₁.2, ht₂.1, h.lt₂])
      have h₃ : a' < σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (inn z - t₁) := by
        have := mul_lt_mul_of_pos_left (sub_lt_sub_right h₁.2 t₁) hM
        rw [h₂]
        linarith
      rcases le_total ‖z.2‖ σ₀ with h₄ | h₄
      · rwa [h.time_eq_inner h₄]
      · have h₅ : a' < outwardFoliationRadius z :=
          ha'lt.trans_le (pow_le_pow_left₀ h.σ₀_pos.le h₄ 2)
        have h₆ := tiltedTimeStep_nonneg (a := σ₀ ^ 2) (b := σ ^ 2) (x := outwardFoliationRadius z)
        have h₇ := tiltedTimeStep_le_one (a := σ₀ ^ 2) (b := σ ^ 2) (x := outwardFoliationRadius z)
        unfold tiltedTime
        generalize tiltedTimeStep (σ₀ ^ 2) (σ ^ 2) (outwardFoliationRadius z) = X at h₆ h₇ ⊢
        generalize σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (inn z - t₁) = g at h₃ ⊢
        generalize outwardFoliationRadius z = q at h₅ ⊢
        have h₈ := mul_nonneg (sub_nonneg.2 h₇) (sub_pos.2 h₃).le
        have h₉ := mul_nonneg h₆ (sub_pos.2 h₅).le
        rcases h₇.eq_or_lt with h₇ | h₇
        · rw [h₇]
          linarith
        · have h₈ := mul_pos (sub_pos.2 h₇) (sub_pos.2 h₃)
          linarith
    · rw [h.time_eq_radius (h.σ_lt.le.trans hz₁)]
      have h₁ : σ₀ ^ 2 < 1 := pow_lt_one₀ h.σ₀_pos.le hσ1 two_ne_zero
      have h₂ : 1 ≤ ‖z.2‖ ^ 2 := one_le_pow₀ hz₁
      linarith
  · exact h.time_radial_pos (norm_pos_iff.1 (hρ₀0.trans_le hz))

end TiltedTimeSetup

end NLW

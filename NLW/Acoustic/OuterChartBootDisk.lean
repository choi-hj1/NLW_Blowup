module

public import NLW.Acoustic.OuterChartBootEmbed

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Supremum bounds on the chart disks

Section 4.4, after (4.26): local embedding on the disks of (4.22). The norms on the right have the
weight centered at the evaluation point. The radius of the disk has to be at least a fixed number.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

/-- The disk of smooth radius `ρ` about `o` times the torus. -/
@[expose] def chartDisk (o : ℝ × ℝ) (ρ : ℝ) : Set BootPlane := univ ×ˢ {y | bootRadius o y < ρ}

theorem mem_chartDisk {o : ℝ × ℝ} {ρ : ℝ} {x : BootPlane} :
    x ∈ chartDisk o ρ ↔ bootRadius o x.2 < ρ := by simp [chartDisk]

theorem chartDisk_mono {o : ℝ × ℝ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : chartDisk o ρ ⊆ chartDisk o ρ' :=
  fun _ hx ↦ mem_chartDisk.mpr ((mem_chartDisk.mp hx).trans_le h)

theorem bootSlabDisk_eq (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) :
    bootSlabDisk C ε R₀ r o t = chartDisk o (r - outgoingReach C ε R₀ t) := by
  ext x
  rw [mem_chartDisk]
  change outgoingReach C ε R₀ t - r < -bootRadius o x.2 ↔ _
  constructor <;> intro h <;> linarith only [h]

/-- The closed disk times the torus. -/
@[expose] def chartBall (o : ℝ × ℝ) (ρ : ℝ) : Set BootPlane := univ ×ˢ {y | bootRadius o y ≤ ρ}

private theorem isCompact_slow (o : ℝ × ℝ) (ρ : ℝ) : IsCompact {y | bootRadius o y ≤ ρ} := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (o.1 - ρ) (o.1 + ρ) ×ˢ
    Icc (o.2 - ρ) (o.2 + ρ))).of_isClosed_subset
      (isClosed_le (continuous_bootRadius o) continuous_const) fun y hy ↦ ?_
  have hy' : bootRadius o y ≤ ρ := hy
  have h₁ : |y.1 - o.1| ≤ bootRadius o y := Real.abs_le_sqrt (by
    simp only [planarNormSq, Prod.fst_sub, Prod.snd_sub]; nlinarith only [sq_nonneg (y.2 - o.2)])
  have h₂ : |y.2 - o.2| ≤ bootRadius o y := Real.abs_le_sqrt (by
    simp only [planarNormSq, Prod.fst_sub, Prod.snd_sub]; nlinarith only [sq_nonneg (y.1 - o.1)])
  have h₃ := abs_le.mp (h₁.trans hy')
  have h₄ := abs_le.mp (h₂.trans hy')
  exact ⟨⟨by linarith only [h₃.1], by linarith only [h₃.2]⟩,
    ⟨by linarith only [h₄.1], by linarith only [h₄.2]⟩⟩

theorem isCompact_chartBall (o : ℝ × ℝ) (ρ : ℝ) : IsCompact (chartBall o ρ) :=
  isCompact_univ.prod (isCompact_slow o ρ)

theorem chartDisk_subset_ball (o : ℝ × ℝ) (ρ : ℝ) : chartDisk o ρ ⊆ chartBall o ρ :=
  prod_mono le_rfl fun _ h ↦ (mem_ofPred_eq ▸ h : _ < _).le

theorem isOpen_chartDisk (o : ℝ × ℝ) (ρ : ℝ) : IsOpen (chartDisk o ρ) :=
  isOpen_univ.prod (isOpen_lt (continuous_bootRadius o) continuous_const)

theorem isChartSet_chartDisk (o : ℝ × ℝ) (ρ : ℝ) : IsChartSet (chartDisk o ρ) :=
  ⟨(isOpen_chartDisk o ρ).measurableSet, _, isCompact_chartBall o ρ, chartDisk_subset_ball o ρ⟩

/-- Moving inward along the dominant coordinate keeps the distance. -/
private theorem corner_step {p q a b c : ℝ} (hp : |q| ≤ |p|) (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) (hc : 1 + (p ^ 2 + q ^ 2) < c) (h9 : 9 ≤ c) :
    1 + ((p - SignType.sign p * (a + b)) ^ 2 + (q + (a - b) / 2) ^ 2) < c := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  have hs : (p - SignType.sign p * (a + b)) ^ 2 ≤ (|p| - (a + b)) ^ 2 + if p = 0 then 1 else 0 := by
    rcases lt_trichotomy p 0 with h | h | h
    · rw [sign_neg h, abs_of_neg h, ite_eq_right h.ne]
      simp only [SignType.coe_neg_one]
      nlinarith only
    · rw [h, sign_zero, abs_zero, ite_eq_left rfl]
      simp only [SignType.coe_zero]
      nlinarith only [sq_nonneg (a + b)]
    · rw [sign_pos h, abs_of_pos h, ite_eq_right h.ne']
      simp only [SignType.coe_one]
      nlinarith only
  have hq : q * (a - b) ≤ |p| * (a + b) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hp ?_ (abs_nonneg _) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [ha₀], by linarith only [hb₀]⟩
  have hab : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [mul_nonneg ha₀ hb₀]
  have hab₁ : (a + b) ^ 2 ≤ a + b := by nlinarith only [ha₀, hb₀, ha₁, hb₁]
  have hp₂ := sq_abs p
  rcases le_or_gt (5 / 4) |p| with h | h
  · rw [ite_eq_right (by rintro rfl; rw [abs_zero] at h; norm_num at h)] at hs
    have h' : 5 / 4 * (a + b) ≤ |p| * (a + b) :=
      mul_le_mul_of_nonneg_right h (add_nonneg ha₀ hb₀)
    nlinarith only [hs, hq, hab, hab₁, hp₂, h', hc]
  · have hq₂ : q ^ 2 ≤ p ^ 2 := sq_le_sq.mpr hp
    have hp₃ : p ^ 2 ≤ 25 / 16 := by
      rw [← hp₂]
      nlinarith only [h, abs_nonneg p]
    have hi : (if p = 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    nlinarith only [hs, hq, hab, hab₁, hp₂, hq₂, hp₃, hi, h9, ha₀, hb₀, ha₁, hb₁,
      mul_nonneg (abs_nonneg p) (add_nonneg ha₀ hb₀)]

/-- Disks of radius at least three contain a parallelogram at every point. -/
theorem hasCorners_disk (o : ℝ × ℝ) {ρ : ℝ} (hρ : 3 ≤ ρ) : HasCorners {y | bootRadius o y < ρ} := by
  intro y hy
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  have key (z : ℝ × ℝ) : bootRadius o z < ρ ↔
      1 + ((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2) < ρ ^ 2 := by
    unfold bootRadius
    rw [Real.sqrt_lt' hρ₀]
    rfl
  have h9 : 9 ≤ ρ ^ 2 := by nlinarith only [hρ]
  have hy' := (key y).mp hy
  have hsign (p : ℝ) (hp : p ≠ 0) : |(-(SignType.sign p : ℝ))| = 1 := by
    rcases lt_or_gt_of_ne hp with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  have hsign' (p : ℝ) : |(-(SignType.sign p : ℝ))| ≤ 1 := by
    rcases eq_or_ne p 0 with h | h
    · simp [h]
    · exact (hsign p h).le
  -- A center point is handled with an arbitrary sign.
  have hmain {p q : ℝ} (hpq : |q| ≤ |p|) (hc : 1 + (p ^ 2 + q ^ 2) < ρ ^ 2) :
      ∃ σ : ℝ, |σ| = 1 ∧ ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ b ∈ Icc (0 : ℝ) (1 / 2),
        1 + ((p + σ * (a + b)) ^ 2 + (q + (a - b) / 2) ^ 2) < ρ ^ 2 := by
    rcases eq_or_ne p 0 with h | h
    · refine ⟨1, abs_one, fun a ha b hb ↦ ?_⟩
      have hq : q = 0 := by simpa [h] using hpq
      rw [h, hq]
      obtain ⟨ha₀, ha₁⟩ := ha
      obtain ⟨hb₀, hb₁⟩ := hb
      nlinarith only [h9, ha₀, ha₁, hb₀, hb₁, mul_nonneg ha₀ hb₀]
    · refine ⟨-(SignType.sign p : ℝ), hsign p h, fun a ha b hb ↦ ?_⟩
      have := corner_step hpq ha hb hc h9
      calc
        _ = 1 + ((p - SignType.sign p * (a + b)) ^ 2 + (q + (a - b) / 2) ^ 2) := by ring
        _ < _ := this
  have half : |(1 / 2 : ℝ)| ≤ 1 ∧ |(-(1 / 2) : ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rcases le_total |y.2 - o.2| |y.1 - o.1| with h | h
  · obtain ⟨σ, hσ, hin⟩ := hmain h hy'
    refine ⟨(σ, 1 / 2), (σ, -(1 / 2)), ?_, ⟨hσ.le, half.1⟩, ⟨hσ.le, half.2⟩, fun z hz ↦ ?_⟩
    · rw [show σ * -(1 / 2) - σ * (1 / 2) = -σ by ring, abs_neg, hσ]
    · refine (key _).mpr ((hin z.1 hz.1 z.2 hz.2).trans_eq' ?_)
      simp only [cornerMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · obtain ⟨σ, hσ, hin⟩ := hmain h (by linarith only [hy'])
    refine ⟨(1 / 2, σ), (-(1 / 2), σ), ?_, ⟨half.1, hσ.le⟩, ⟨half.2, hσ.le⟩, fun z hz ↦ ?_⟩
    · rw [show 1 / 2 * σ - -(1 / 2) * σ = σ by ring, hσ]
    · refine (key _).mpr ((hin z.1 hz.1 z.2 hz.2).trans_eq' ?_)
      simp only [cornerMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

/-- The weights about two points at slow distance at most two. -/
theorem bootWeight_near {y y' z : ℝ × ℝ} (h : y' ∈ chartNear y) (θ θ' : OuterTorus) :
    bootWeight z (θ, y) ≤ Real.exp 2 * bootWeight z (θ', y') := by
  have hq : planarNormSq (y' - y) ≤ 4 := h
  have hr : ‖WithLp.toLp 2 (y' - y)‖ ≤ 2 := by
    rw [← sqrt_planarNormSq_eq_norm_toLp]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hq]⟩
  have hb (v : ℝ × ℝ) : bootRadius z v ^ 2 = 1 + ‖WithLp.toLp 2 (v - z)‖ ^ 2 := by
    rw [← sqrt_planarNormSq_eq_norm_toLp, Real.sq_sqrt (by unfold planarNormSq; positivity),
      bootRadius, Real.sq_sqrt (by unfold planarNormSq; positivity)]
  have ht : ‖WithLp.toLp 2 (y' - z)‖ ≤ ‖WithLp.toLp 2 (y - z)‖ + 2 := by
    have e : WithLp.toLp 2 (y' - z) = WithLp.toLp 2 (y' - y) + WithLp.toLp 2 (y - z) := by
      rw [← WithLp.toLp_add]
      congr 1
      abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith only [hr])
  have h₁ : ‖WithLp.toLp 2 (y - z)‖ ≤ bootRadius z y := by
    refine le_of_sq_le_sq ?_ (zero_le_one.trans (one_le_bootRadius z y))
    rw [hb]
    linarith only
  have h₂ : bootRadius z y' ≤ bootRadius z y + 2 := by
    refine le_of_sq_le_sq ?_ (by linarith only [one_le_bootRadius z y])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith only [hb y, hb y', hsq, h₁]
  unfold bootWeight
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h₂])

/-- The weight about a point is bounded below at slow distance two. -/
theorem one_le_bootWeight_near {y y' : ℝ × ℝ} (h : y' ∈ chartNear y) (θ' : OuterTorus) :
    1 ≤ Real.exp 3 * bootWeight y (θ', y') := by
  have hq : planarNormSq (y' - y) ≤ 4 := h
  have hr : bootRadius y y' ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hq]⟩
  unfold bootWeight
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith only [hr])

variable {K : ℕ} {v : Multiset ChartMixed → BootPlane → ℝ} {o : ℝ × ℝ} {ρ : ℝ}

private theorem slow_compact (o : ℝ × ℝ) (ρ : ℝ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ {y | bootRadius o y < ρ} ⊆ K :=
  ⟨_, isCompact_slow o ρ, fun _ h ↦ (mem_ofPred_eq ▸ h : _ < _).le⟩

/-- The square at a point of the disk is controlled by the unweighted
integrals over the points of the disk at slow distance two. -/
theorem IsChartSlice.sq_le_disk (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) (hρ : 3 ≤ ρ) {x : BootPlane} (hx : x ∈ chartDisk o ρ) :
    v s x ^ 2 ≤ 1024 * ∑ σ ∈ chartSpare,
      ∫ x' in univ ×ˢ ({y | bootRadius o y < ρ} ∩ chartNear x.2), v (σ + s) x' ^ 2 ∂bootMeasure :=
  hv.sq_le_local hs (isOpen_lt (continuous_bootRadius o) continuous_const).measurableSet
    (slow_compact o ρ) (hasCorners_disk o hρ) (mem_chartDisk.mp hx)

/-- The numerical constant of the local embedding. -/
@[expose] noncomputable def chartEmbed : ℝ := √(1024 * Real.exp 3)

theorem chartEmbed_nonneg : 0 ≤ chartEmbed := Real.sqrt_nonneg _

/-- Section 4.4, local embedding: at every point of the disk a field is bounded by the weighted
norms centered there, with four spare derivatives. -/
theorem IsChartSlice.abs_le_disk (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) (hρ : 3 ≤ ρ) {x : BootPlane} (hx : x ∈ chartDisk o ρ) :
    |v s x| ≤ chartEmbed * ∑ σ ∈ chartSpare, chartNorm (chartDisk o ρ) x.2 (v (σ + s)) := by
  have hS := isChartSet_chartDisk o ρ
  have h := hv.sq_le_disk hs hρ hx
  have hc {σ : Multiset ChartMixed} (hσ : σ ∈ chartSpare) : Continuous (v (σ + s)) :=
    hv.cont _ (by rw [card_add]; have := (of_mem_chartSpare hσ).2; omega)
  have hle {σ : Multiset ChartMixed} (hσ : σ ∈ chartSpare) :
      (∫ x' in univ ×ˢ ({y | bootRadius o y < ρ} ∩ chartNear x.2), v (σ + s) x' ^ 2 ∂bootMeasure) ≤
        Real.exp 3 * chartNorm (chartDisk o ρ) x.2 (v (σ + s)) ^ 2 := by
    have hsub : (univ ×ˢ ({y | bootRadius o y < ρ} ∩ chartNear x.2) : Set BootPlane) ⊆
        chartDisk o ρ := prod_mono le_rfl inter_subset_left
    have hw : Continuous fun x' ↦ Real.exp 3 * (bootWeight x.2 x' * v (σ + s) x' ^ 2) :=
      continuous_const.mul ((continuous_bootWeight x.2).mul ((hc hσ).pow 2))
    rw [sq_chartNorm, ← integral_const_mul]
    refine (setIntegral_mono_on ((hS.integrableOn ((hc hσ).pow 2)).mono_set hsub)
      ((hS.integrableOn hw).mono_set hsub)
      (MeasurableSet.univ.prod ((isOpen_lt (continuous_bootRadius o)
        continuous_const).measurableSet.inter (isClosed_chartNear _).measurableSet))
      fun x' hx' ↦ ?_).trans (setIntegral_mono_set (hS.integrableOn hw)
        (ae_of_all _ fun x' ↦ ?_) (Filter.Eventually.of_forall fun x' hx' ↦ hsub hx'))
    · have h₁ := one_le_bootWeight_near hx'.2.2 x'.1
      have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v (σ + s) x'))
      rw [one_mul, mul_assoc] at h₂
      exact h₂
    · have := (bootWeight_pos x.2 x').le
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg this (sq_nonneg _))
  set T := ∑ σ ∈ chartSpare, chartNorm (chartDisk o ρ) x.2 (v (σ + s))
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ chartNorm_nonneg _ _ _
  have hsq : ∑ σ ∈ chartSpare, chartNorm (chartDisk o ρ) x.2 (v (σ + s)) ^ 2 ≤ T ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ chartNorm_nonneg _ _ _
  have h₃ := Finset.sum_le_sum fun σ (hσ : σ ∈ chartSpare) ↦ hle hσ
  rw [← Finset.mul_sum] at h₃
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg chartEmbed_nonneg hT)
  have h₄ := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg 3)
  rw [mul_pow, chartEmbed, Real.sq_sqrt (by positivity)]
  linarith only [h, h₃, h₄]

end NLW

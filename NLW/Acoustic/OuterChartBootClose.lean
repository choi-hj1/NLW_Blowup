module

public import NLW.Acoustic.OuterChartBootImprove

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity of the weighted norms on the shrinking disks

Section 4.4, Domains: the norms over the disks at a later time exceed the present one by an
arbitrarily small amount, uniformly in the center of the weight. So half of the bounds (4.26) at one
time gives these bounds on a longer interval.
-/

public section

namespace NLW

open MeasureTheory Set Multiset Filter
open scoped Topology

/-- Monotonicity of the norm in the set. -/
theorem chartNorm_mono_set {V V' : Set BootPlane} (hV : IsChartSet V) (h : V' ⊆ V) (y : ℝ × ℝ)
    {u : BootPlane → ℝ} (hu : Continuous u) : chartNorm V' y u ≤ chartNorm V y u := by
  refine Real.sqrt_le_sqrt (setIntegral_mono_set
    (hV.integrableOn ((continuous_bootWeight y).mul (hu.pow 2))) ?_
    (ae_of_all _ fun _ hx ↦ h hx))
  exact ae_of_all _ fun x ↦ mul_nonneg (bootWeight_pos y x).le (sq_nonneg _)

theorem outgoingReach_mono {C ε R₀ t t' : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀)
    (ht : ε ^ 2 * R₀ ≤ t) (h : t ≤ t') : outgoingReach C ε R₀ t ≤ outgoingReach C ε R₀ t' := by
  have h₀ := mul_pos (sq_pos_of_pos hε) hR
  unfold outgoingReach
  refine mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_right (Real.sqrt_le_sqrt h) _)
    (mul_le_mul_of_nonneg_left ?_ hε.le)) hC
  exact Real.log_le_log (div_pos (h₀.trans_le ht) h₀) (div_le_div_of_nonneg_right h h₀.le)

/-- The disks shrink. -/
theorem bootSlabDisk_antitone {C ε R₀ t t' : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ)
    (o : ℝ × ℝ) (ht : ε ^ 2 * R₀ ≤ t) (h : t ≤ t') :
    bootSlabDisk C ε R₀ r o t' ⊆ bootSlabDisk C ε R₀ r o t := by
  rw [bootSlabDisk_eq, bootSlabDisk_eq]
  exact chartDisk_mono (sub_le_sub_left (outgoingReach_mono hC hε hR ht h) r)

/-- The norms on later disks, uniformly in the center of the weight. -/
theorem eventually_chartNorm_le {C ε R₀ b t η : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ)
    (o : ℝ × ℝ) {φ : ℝ → BootPlane → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × BootPlane ↦ φ z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ))
    (ht : t ∈ Icc (ε ^ 2 * R₀) b) (hη : 0 < η) :
    ∀ᶠ t' in 𝓝[Icc t b] t, ∀ y, chartNorm (bootSlabDisk C ε R₀ r o t') y (φ t') ≤
      chartNorm (bootSlabDisk C ε R₀ r o t) y (φ t) + η := by
  have hd := isBootDisk_chart (s := b) hC hε hR o r
  have huc := (isCompact_Icc.prod hd.compact).uniformContinuousOn_of_continuous
    (hφ.mono (prod_mono le_rfl (subset_univ _)))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with t' ht' hball y
  have hmem : t' ∈ Icc (ε ^ 2 * R₀) b := ⟨ht.1.trans ht'.1, ht'.2⟩
  have hc : Continuous (φ t) := ChartSystem.continuous_time_slice hφ ht
  have hc' : Continuous (φ t') := ChartSystem.continuous_time_slice hφ hmem
  have hV := isChartSet_slab C ε R₀ r o t'
  have hdiff : ∀ x ∈ bootSlabDisk C ε R₀ r o t', |φ t' x - φ t x| ≤ η / 4 := by
    intro x hx
    have hK : x ∈ (univ ×ˢ {y | bootRadius o y ≤ r} : Set BootPlane) := by
      by_contra hn
      exact absurd hx (not_lt.mpr (hd.subset t' hmem x hn))
    have hdist : dist ((t', x) : ℝ × BootPlane) (t, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hball
    have := h (t', x) ⟨hmem, hK⟩ (t, x) ⟨ht, hK⟩ hdist
    rw [Real.dist_eq] at this
    exact this.le
  have hcd : Continuous fun x ↦ φ t' x - φ t x := hc'.sub hc
  have h₁ := chartNorm_add_le hV y hc hcd
  have h₂ := chartNorm_const_le hV y hcd (by positivity) hdiff
  have h₃ := chartNorm_mono_set (isChartSet_slab C ε R₀ r o t)
    (bootSlabDisk_antitone hC hε hR r o ht.1 ht'.1) y hc
  have e : (fun x ↦ φ t x + (φ t' x - φ t x)) = φ t' := funext fun x ↦ add_sub_cancel _ _
  rw [e] at h₁
  linarith only [h₁, h₂, h₃]

/-- Continuous induction. A bound `P` implies `Q`, follows from `Q` at all
earlier times, and gives `Q` for a short time. -/
theorem forall_of_prefix {a b : ℝ} {P Q : ℝ → Prop} (ha : P a) (hPQ : ∀ t ∈ Icc a b, P t → Q t)
    (hclose : ∀ t ∈ Ioc a b, (∀ τ ∈ Ioo a t, Q τ) → P t)
    (hopen : ∀ t ∈ Ico a b, P t → ∀ᶠ t' in 𝓝[Icc t b] t, Q t') : ∀ t ∈ Icc a b, P t := by
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀, hP₀⟩ := hne
  let B := {t ∈ Icc a b | ¬P t}
  have hB : B.Nonempty := ⟨t₀, ht₀, hP₀⟩
  have hbd : BddBelow B := ⟨a, fun t ht ↦ ht.1.1⟩
  set σ := sInf B
  have hσa : a ≤ σ := le_csInf hB fun t ht ↦ ht.1.1
  have hσb : σ ≤ b := (csInf_le hbd ⟨ht₀, hP₀⟩).trans ht₀.2
  have hbefore : ∀ τ ∈ Ico a σ, P τ := by
    intro τ hτ
    by_contra h
    exact absurd (csInf_le hbd ⟨⟨hτ.1, hτ.2.le.trans hσb⟩, h⟩) (not_le.mpr hτ.2)
  have hσ : P σ := by
    rcases hσa.eq_or_lt with h | h
    · exact h ▸ ha
    · exact hclose σ ⟨h, hσb⟩ fun τ hτ ↦
        hPQ τ ⟨hτ.1.le, hτ.2.le.trans hσb⟩ (hbefore τ ⟨hτ.1.le, hτ.2⟩)
  rcases hσb.eq_or_lt with h | hlt
  · have hle : σ ≤ t₀ := csInf_le hbd ⟨ht₀, hP₀⟩
    have : t₀ = σ := le_antisymm (ht₀.2.trans h.ge) hle
    exact hP₀ (this ▸ hσ)
  · obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.mp (hopen σ ⟨hσa, hlt⟩ hσ)
    obtain ⟨t₁, ht₁, h₁⟩ := exists_lt_of_csInf_lt hB (lt_add_of_pos_right σ hδ)
    have hσt : σ ≤ t₁ := csInf_le hbd ht₁
    have hσt' : σ < t₁ := hσt.lt_of_ne fun h ↦ ht₁.2 (h ▸ hσ)
    refine ht₁.2 (hclose t₁ ⟨hσa.trans_lt hσt', ht₁.1.2⟩ fun τ hτ ↦ ?_)
    rcases lt_or_ge τ σ with h | h
    · exact hPQ τ ⟨hτ.1.le, h.le.trans hσb⟩ (hbefore τ ⟨hτ.1.le, h⟩)
    · refine hev ⟨?_, h, hτ.2.le.trans ht₁.1.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hτ.2, h₁]

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j : ℕ}

theorem continuousOn_chartBound (j : ℕ) (hε : 0 < ε) (hR : 0 < R₀) (s : ℝ) (i : ℕ) :
    ContinuousOn (fun t ↦ chartBound ε (outgoingBootstrapCap j ε R₀ t) t i)
      (Icc (ε ^ 2 * R₀) s) := by
  have hc := continuousOn_outgoingCap j hε hR s
  have h₀ := mul_pos (sq_pos_of_pos hε) hR
  unfold chartBound
  split_ifs
  · exact continuousOn_const.mul hc
  · exact (continuousOn_const.mul hc).div Real.continuous_sqrt.continuousOn fun t ht ↦
      (Real.sqrt_pos.mpr (h₀.trans_le ht.1)).ne'

theorem chartBound_pos (j : ℕ) (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t) (i : ℕ) :
    0 < chartBound ε (outgoingBootstrapCap j ε R₀ t) t i := by
  have hc := outgoingCap_pos j hε hR ht
  have h₀ := (mul_pos (sq_pos_of_pos hε) hR).trans_le ht
  unfold chartBound
  split_ifs <;> positivity

theorem IsHalfBound.bound (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t)
    (h : S.IsHalfBound ε C R₀ r o j t) : S.IsBootBound ε C R₀ r o j t := by
  intro y z hz
  have hb := (chartBound_pos j hε hR ht (chartRadial z)).le
  have hb' := mul_nonneg (Real.sqrt_nonneg t) hb
  obtain ⟨h₁, h₂⟩ := h y z hz
  exact ⟨by linarith only [h₁, hb], fun v ↦ by linarith only [h₂ v, hb']⟩

private theorem eventually_size {u : ChartJet} {z : Multiset ChartMixed} {b : ℝ → ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀)
    (hu : ContinuousOn (fun q : ℝ × BootPlane ↦ u z q.1 q.2) (Icc (ε ^ 2 * R₀) s ×ˢ univ))
    (hb : ContinuousOn b (Icc (ε ^ 2 * R₀) s)) (ht : t ∈ Icc (ε ^ 2 * R₀) s) (hpos : 0 < b t)
    (h : ∀ y, chartSize o (chartRadius C ε R₀ r t) t u y z ≤ 1 / 2 * b t) :
    ∀ᶠ t' in 𝓝[Icc t s] t, ∀ y, chartSize o (chartRadius C ε R₀ r t') t' u y z ≤ b t' := by
  have hsub : Icc t s ⊆ Icc (ε ^ 2 * R₀) s := Icc_subset_Icc ht.1 le_rfl
  have hlim := ((hb t ht).mono hsub).eventually_const_lt
    (show 3 / 4 * b t < b t by linarith only [hpos])
  filter_upwards [hlim, eventually_chartNorm_le hC hε hR r o hu ht
    (by positivity : 0 < 1 / 4 * b t)] with t' h₁ h₂ y
  have h₃ := h y
  rw [chartSize_eq_slab] at h₃ ⊢
  linarith only [h₁, h₂ y, h₃]

/-- Half of the bounds at one time gives the bounds for a short time. -/
theorem IsHalfBound.eventually (hS : S.IsBootSolution ε c κ C R₀ r s o k j)
    (ht : t ∈ Icc (ε ^ 2 * R₀) s) (h : S.IsHalfBound ε C R₀ r o j t) :
    ∀ᶠ t' in 𝓝[Icc t s] t, S.IsBootBound ε C R₀ r o j t' := by
  have hε := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hC₀ : 0 ≤ C := by linarith only [hS.reach]
  have hst := Real.sqrt_pos.mpr (hS.initial_pos.trans_le ht.1)
  have hall : ∀ᶠ t' in 𝓝[Icc t s] t, ∀ z ∈ chartWords j,
      (∀ y, chartSize o (chartRadius C ε R₀ r t') t' S.w y z ≤
        chartBound ε (outgoingBootstrapCap j ε R₀ t') t' (chartRadial z)) ∧
      ∀ v y, chartSize o (chartRadius C ε R₀ r t') t' (S.p v) y z ≤
        √t' * chartBound ε (outgoingBootstrapCap j ε R₀ t') t' (chartRadial z) := by
    refine (Filter.eventually_all_finset _).mpr fun z hz ↦ ?_
    have hz' := mem_chartWords.mp hz
    have hb := continuousOn_chartBound j hε hRp s (chartRadial z)
    have hbp := chartBound_pos j hε hRp ht.1 (chartRadial z)
    refine (eventually_size hC₀ hε hRp (hS.system.jet_w.cont z (by omega)) hb ht hbp
      fun y ↦ (h y z hz').1).and (Filter.eventually_all.mpr fun v ↦ ?_)
    exact eventually_size hC₀ hε hRp ((hS.system.jet_p v).cont z (by omega))
      (Real.continuous_sqrt.continuousOn.mul hb) ht (mul_pos hst hbp) fun y ↦ (h y z hz').2 v
  filter_upwards [hall] with t' ht' y z hz
  obtain ⟨h₁, h₂⟩ := ht' z (mem_chartWords.mpr hz)
  exact ⟨h₁ y, fun v ↦ h₂ v y⟩

end ChartSystem

end NLW

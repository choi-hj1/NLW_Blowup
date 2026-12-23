module

public import NLW.Acoustic.OuterChartBootWordEnergy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy estimates for single words with radial derivatives

Section 4.4, second line of (4.31) on the sharp disks, for each word `(ε² ∂ₛ)^m ∂^l` with `m ≥ 1`.
The weight center is fixed in the time integrals.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

private theorem high_component {ε w₀ p₀ a A Q Z J M I : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hw₀ : 0 ≤ w₀) (hp₀ : 0 ≤ p₀) (hQ : 0 ≤ Q) (h₁ : √a * w₀ ≤ A) (h₂ : p₀ ≤ A) (hZ : 0 ≤ Z)
    (hJ : J ≤ Z ^ 2) (hM : 0 ≤ M)
    (h : (ε ^ 3)⁻¹ * (M + √I) ≤ Q * ((ε ^ 3)⁻¹ * √(a * w₀ ^ 2 + p₀ ^ 2)) +
      Q * ((ε ^ 3)⁻¹ * √J)) :
    M ≤ Q * (2 * A + Z) ∧ √I ≤ Q * (2 * A + Z) := by
  have hε3 : 0 < (ε ^ 3)⁻¹ := by positivity
  have k₁ := sqrt_energy_le_two_mul ha hw₀ hp₀ h₁ h₂
  have k₂ : √J ≤ Z := Real.sqrt_le_iff.mpr ⟨hZ, hJ⟩
  have k₃ := mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) hQ
  have k₄ : (ε ^ 3)⁻¹ * (M + √I) ≤ (ε ^ 3)⁻¹ * (Q * (2 * A + Z)) := by
    refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k₃ hε3.le))
    ring
  have k₅ := le_of_mul_le_mul_left k₄ hε3
  exact ⟨by linarith only [k₅, Real.sqrt_nonneg I], by linarith only [k₅, hM]⟩

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j m l : ℕ}

/-- Section 4.4, second line of (4.31), for each word with radial derivatives and each center: the
energy at the end point and the integral of the velocity norm. The constants do not depend on the
number of radial derivatives. -/
theorem exists_high_word_estimate (j l : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) → ∀ {m : ℕ}, 1 ≤ m → m + l ≤ j →
      ∀ {X : ℝ}, 0 ≤ X → S.IsInitialBound ε C R₀ r o m l X → ∀ (y : ℝ × ℝ) {G : ℝ → ℝ} {Z : ℝ},
      IntervalIntegrable G volume (ε ^ 2 * R₀) s → 0 ≤ Z →
      (∫ t in (ε ^ 2 * R₀)..s, G t) ≤ Z ^ 2 →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ z, chartRadial z = m → chartSpatial z = l →
        chartNorm (bootSlabDisk C ε R₀ r o t) y (S.velocityRest ε (bootLift ε k) z t) ^ 2 ≤ G t ∧
          ∀ v, chartNorm (bootSlabDisk C ε R₀ r o t) y
            (S.gradientRest (bootLift ε k) v z t) ^ 2 ≤ G t) →
      ∀ z, chartRadial z = m → chartSpatial z = l →
        √s * chartNorm (bootSlabDisk C ε R₀ r o s) y (S.w z s) ≤ Q * (X + Z) ∧
        (∀ v, chartNorm (bootSlabDisk C ε R₀ r o s) y (S.p v z s) ≤ Q * (X + Z)) ∧
        (∫ t in (ε ^ 2 * R₀)..s, chartNorm (bootSlabDisk C ε R₀ r o t) y (S.w z t) ^ 2) ≤
          (Q * (X + Z)) ^ 2 := by
  obtain ⟨Q, hQ, Rmin, hRmin, ε₁, hε₁, h⟩ := exists_vector_estimates j l hj hc hC hCκ
  refine ⟨Q * (4 * 4 ^ l), by positivity, Rmin, hRmin, ε₁, hε₁, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot m hm hml X hX hinit y G Z hG hZ hGZ hsrc z hzm hzl
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₀ := hS.initial_pos
  have hs : 0 < s := hs₀.trans hS.start
  have hss := Real.sqrt_pos.mpr hs
  have hsol := hS.chart_solution (m := m) (l := l) (by omega) hml
  obtain ⟨hFc, hHc⟩ := hS.system.continuousOn_force (m := m) (l := l) hεp.ne' hml
  have hsm : s ∈ Icc (ε ^ 2 * R₀) s := right_mem_Icc.mpr hS.start.le
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  have hfin (n : ℕ) :
      √s * bootSlabNorm C ε R₀ r o y n s ((S.chart ε (bootLift ε k) m l).W s) ≤
          Q * (4 * 4 ^ l) * (X + Z) ∧
        bootSlabNorm₂ C ε R₀ r o y n s ((S.chart ε (bootLift ε k) m l).P s) ≤
          Q * (4 * 4 ^ l) * (X + Z) ∧
        (∫ t in (ε ^ 2 * R₀)..s,
          bootSlabNorm C ε R₀ r o y n t ((S.chart ε (bootLift ε k) m l).W t) ^ 2) ≤
            (Q * (4 * 4 ^ l) * (X + Z)) ^ 2 := by
    obtain ⟨i₁, i₂⟩ := initial_norm_le hS (by omega) hml hX hinit y n
    set w := fun t ↦ bootSlabNorm C ε R₀ r o y n t ((S.chart ε (bootLift ε k) m l).W t) with hw
    set p := fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t ((S.chart ε (bootLift ε k) m l).P t) with hp
    have hwc : ContinuousOn w (Icc (ε ^ 2 * R₀) s) :=
      continuousOn_bootSlabNorm hC₀ hεp hRp r o y n hsol.cont_W
    have hpc : ContinuousOn p (Icc (ε ^ 2 * R₀) s) :=
      continuousOn_bootSlabNorm₂ hC₀ hεp hRp r o y n hsol.cont_P
    have hf := continuousOn_bootSlabNorm hC₀ hεp hRp r o y n hFc
    have hh := continuousOn_bootSlabNorm₂ hC₀ hεp hRp r o y n hHc
    have hJ : (∫ t in (ε ^ 2 * R₀)..s,
        bootSlabNorm C ε R₀ r o y n t (S.forceVelocity ε (bootLift ε k) m l t) ^ 2 +
          bootSlabNorm₂ C ε R₀ r o y n t (S.forceGradient (bootLift ε k) m l t) ^ 2) ≤
        (4 * 4 ^ l * Z) ^ 2 := by
      have hi : IntervalIntegrable (fun t ↦
          bootSlabNorm C ε R₀ r o y n t (S.forceVelocity ε (bootLift ε k) m l t) ^ 2 +
            bootSlabNorm₂ C ε R₀ r o y n t (S.forceGradient (bootLift ε k) m l t) ^ 2) volume
          (ε ^ 2 * R₀) s := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hS.start.le]
        exact (hf.pow 2).add (hh.pow 2)
      refine (intervalIntegral.integral_mono_on_of_le_Ioo hS.start.le hi
        (hG.const_mul (5 * (4 ^ l) ^ 2)) fun t ht ↦ ?_).trans ?_
      · have hG₀ : 0 ≤ G t := (sq_nonneg _).trans (hsrc t ht z hzm hzl).1
        obtain ⟨f₁, f₂⟩ := force_norm_le (X := √(G t)) hFc hHc ⟨ht.1.le, ht.2.le⟩ y n
          fun z' h₁ h₂ ↦ ⟨Real.le_sqrt_of_sq_le (hsrc t ht z' h₁ h₂).1,
            fun v ↦ Real.le_sqrt_of_sq_le ((hsrc t ht z' h₁ h₂).2 v)⟩
        have k₁ := pow_le_pow_left₀ (bootSlabNorm_nonneg _ _ _ _ _ _ _ _ _) f₁ 2
        have k₂ := pow_le_pow_left₀ (bootSlabNorm₂_nonneg _ _ _ _ _ _ _ _ _) f₂ 2
        rw [mul_pow, Real.sq_sqrt hG₀] at k₁
        rw [mul_pow, mul_pow, Real.sq_sqrt hG₀] at k₂
        linarith only [k₁, k₂]
      · rw [intervalIntegral.integral_const_mul]
        have k₁ := mul_le_mul_of_nonneg_left hGZ (by positivity : 0 ≤ 5 * ((4 : ℝ) ^ l) ^ 2)
        have k₂ : 0 ≤ ((4 : ℝ) ^ l) ^ 2 * Z ^ 2 := by positivity
        have e : (4 * 4 ^ l * Z) ^ 2 = 16 * (((4 : ℝ) ^ l) ^ 2 * Z ^ 2) := by ring
        rw [e]
        linarith only [k₁, k₂]
    have hbdd : BddAbove (range fun t : Icc (ε ^ 2 * R₀) s ↦ √(t.val * w t ^ 2 + p t ^ 2)) := by
      have hcont : ContinuousOn (fun t ↦ √(t * w t ^ 2 + p t ^ 2)) (Icc (ε ^ 2 * R₀) s) :=
        Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_id.mul (hwc.pow 2)).add (hpc.pow 2))
      have := isCompact_Icc.bddAbove_image hcont
      rwa [image_eq_range] at this
    have hsup := le_ciSup hbdd ⟨s, hsm⟩
    obtain ⟨u₁, u₂⟩ := high_component (M := ⨆ t : Icc (ε ^ 2 * R₀) s, √(t.val * w t ^ 2 + p t ^ 2))
      hεp hs₀.le (bootSlabNorm_nonneg _ _ _ _ _ _ _ _ _)
      (bootSlabNorm₂_nonneg _ _ _ _ _ _ _ _ _) hQ i₁ i₂ (by positivity : 0 ≤ 4 * 4 ^ l * Z) hJ
      ((Real.sqrt_nonneg _).trans hsup) ((h hε hR hS hboot hml y n).2 hm)
    have e : Q * (2 * (2 * (4 ^ l * X)) + 4 * 4 ^ l * Z) = Q * (4 * 4 ^ l) * (X + Z) := by ring
    rw [e] at u₁ u₂
    have hsup' : √(s * w s ^ 2 + p s ^ 2) ≤ Q * (4 * 4 ^ l) * (X + Z) := hsup.trans u₁
    refine ⟨le_trans ?_ hsup', le_trans ?_ hsup', ?_⟩
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hs.le]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity))
    · exact (Real.sqrt_le_left (by positivity)).mp u₂
  have hW := continuous_time_slice hsol.cont_W hsm
  have hP := continuous_time_slice hsol.cont_P hsm
  obtain ⟨I, rfl⟩ := exists_index hzm hzl
  refine ⟨?_, fun v ↦ chartNorm_le_of_slabNorm₂ hC₀ hεp hRp hS.start.le
      (fun v I ↦ (continuous_apply I).comp ((continuous_apply v).comp hP))
      (fun n ↦ (hfin n).2.1) v I,
    integral_sq_chartNorm_le hC₀ hεp hRp hS.start.le hsol.cont_W (fun n ↦ (hfin n).2.2) I⟩
  have h₁ := chartNorm_le_of_slabNorm hC₀ hεp hRp hS.start.le
    (fun I ↦ (continuous_apply I).comp hW)
    (fun n ↦ (le_div_iff₀' hss).mpr (hfin n).1) I
  exact (le_div_iff₀' hss).mp h₁

end ChartSystem

end NLW

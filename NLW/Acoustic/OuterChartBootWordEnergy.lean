module

public import NLW.Acoustic.OuterChartBootComponent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy estimates for single words

Section 4.4, (4.31) on the sharp disks, for each word `(ε² ∂ₛ)^m ∂^l` separately and with the weight
center fixed in the integral. The sources enter through a majorant for all words of the same type.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

/-- The energy norm at one time from bounds of its two parts. -/
theorem sqrt_energy_le_two_mul {a w p A : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (h₁ : √a * w ≤ A) (h₂ : p ≤ A) : √(a * w ^ 2 + p ^ 2) ≤ 2 * A := by
  have hA : 0 ≤ A := hp.trans h₂
  refine Real.sqrt_le_iff.mpr ⟨by linarith only [hA], ?_⟩
  have k₁ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg a) hw) h₁ 2
  have k₂ := pow_le_pow_left₀ hp h₂ 2
  rw [mul_pow, Real.sq_sqrt ha] at k₁
  nlinarith only [k₁, k₂, sq_nonneg A]

private theorem low_component {ε a s w p w₀ p₀ A Q J J' : ℝ} (hε : 0 < ε) (ha : 0 < a) (hs : 0 < s)
    (hw₀ : 0 ≤ w₀) (hp₀ : 0 ≤ p₀) (hQ : 0 ≤ Q) (h₁ : √a * w₀ ≤ A)
    (h₂ : p₀ ≤ A) (hJ : J ≤ J')
    (h : outgoingLowSize ε s w p ≤ Q * outgoingLowSize ε a w₀ p₀ + Q * ε⁻¹ ^ 2 * J) :
    w ≤ Q * (2 * A / √a + J') ∧ p ≤ √s * (Q * (2 * A / √a + J')) := by
  have hsa := Real.sqrt_pos.mpr ha
  have hss := Real.sqrt_pos.mpr hs
  have hε2 := sq_pos_of_pos hε
  have k₀ : outgoingLowSize ε a w₀ p₀ ≤ 2 * A / (ε ^ 2 * √a) :=
    div_le_div_of_nonneg_right (sqrt_energy_le_two_mul ha.le hw₀ hp₀ h₁ h₂) (by positivity)
  have k₁ : outgoingLowSize ε s w p ≤ (ε ^ 2)⁻¹ * (Q * (2 * A / √a + J')) := by
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left k₀ hQ) (mul_le_mul_of_nonneg_left hJ
      (by positivity))).trans_eq ?_)
    field_simp
  have k₂ : √(s * w ^ 2 + p ^ 2) ≤ √s * (Q * (2 * A / √a + J')) := by
    unfold outgoingLowSize at k₁
    rw [div_le_iff₀ (by positivity)] at k₁
    refine k₁.trans_eq ?_
    field_simp
  have k₃ : √s * w ≤ √(s * w ^ 2 + p ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hs.le]
    exact le_add_of_nonneg_right (sq_nonneg p)
  have k₄ : p ≤ √(s * w ^ 2 + p ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity))
  exact ⟨le_of_mul_le_mul_left (k₃.trans k₂) hss, k₄.trans k₂⟩

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j m l : ℕ}

/-- A field continuous on the time interval is continuous at each time. -/
theorem continuous_time_slice {E : Type*} [TopologicalSpace E] {f : ℝ → BootPlane → E} {a b : ℝ}
    (hf : ContinuousOn (fun z : ℝ × BootPlane ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    Continuous (f t) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨ht, mem_univ _⟩)

private theorem sum_index_le {f : (Fin l → BootLetter) → ℝ} {X : ℝ} (h : ∀ I, f I ≤ X) :
    ∑ I, f I ≤ 4 ^ l * X := by
  refine (Finset.sum_le_sum fun I _ ↦ h I).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun]
  simp

/-- A vector of words is bounded by a common bound of its entries. -/
theorem bootSlabNorm_le_words {u : BootPlane → (Fin l → BootLetter) → ℝ} {X : ℝ} (y : ℝ × ℝ) (n : ℕ)
    (hu : ∀ I, Continuous fun x ↦ u x I)
    (h : ∀ I, chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ u x I) ≤ X) :
    bootSlabNorm C ε R₀ r o y n t u ≤ 4 ^ l * X :=
  (bootSlabNorm_le_sum n hu).trans (sum_index_le h)

/-- The same bound for the gradient. -/
theorem bootSlabNorm₂_le_words {u : BootPlane → Fin 2 → (Fin l → BootLetter) → ℝ} {X : ℝ} (y : ℝ × ℝ)
    (n : ℕ) (hu : ∀ v I, Continuous fun x ↦ u x v I)
    (h : ∀ v I, chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ u x v I) ≤ X) :
    bootSlabNorm₂ C ε R₀ r o y n t u ≤ 2 * (4 ^ l * X) := by
  refine (bootSlabNorm₂_le_sum n hu).trans ((Finset.sum_le_sum fun v _ ↦
    sum_index_le (h v)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The initial norms of the vectors. -/
theorem initial_norm_le (hS : S.IsBootSolution ε c κ C R₀ r s o k j) (hj : 1 ≤ j)
    (hml : m + l ≤ j) {X : ℝ} (hX : 0 ≤ X) (h : S.IsInitialBound ε C R₀ r o m l X) (y : ℝ × ℝ)
    (n : ℕ) :
    √(ε ^ 2 * R₀) * bootSlabNorm C ε R₀ r o y n (ε ^ 2 * R₀)
        ((S.chart ε (bootLift ε k) m l).W (ε ^ 2 * R₀)) ≤ 2 * (4 ^ l * X) ∧
      bootSlabNorm₂ C ε R₀ r o y n (ε ^ 2 * R₀)
        ((S.chart ε (bootLift ε k) m l).P (ε ^ 2 * R₀)) ≤ 2 * (4 ^ l * X) := by
  have hsol := hS.chart_solution (m := m) (l := l) hj hml
  have hs₀ := hS.initial_pos
  have hm₀ : ε ^ 2 * R₀ ∈ Icc (ε ^ 2 * R₀) s := left_mem_Icc.mpr hS.start.le
  have hW := continuous_time_slice hsol.cont_W hm₀
  have hP := continuous_time_slice hsol.cont_P hm₀
  have ha := Real.sqrt_pos.mpr hs₀
  constructor
  · have k₁ : bootSlabNorm C ε R₀ r o y n (ε ^ 2 * R₀)
        ((S.chart ε (bootLift ε k) m l).W (ε ^ 2 * R₀)) ≤ 4 ^ l * (X / √(ε ^ 2 * R₀)) :=
      bootSlabNorm_le_words y n (fun I ↦ (continuous_apply I).comp hW) fun I ↦ by
        have h' := (h y (chartWord m (chartIndex I)) (radial_index m I).1 (radial_index m I).2).1
        rw [chartSize_eq_slab] at h'
        rw [le_div_iff₀ ha, mul_comm]
        exact h'
    have k₂ := mul_le_mul_of_nonneg_left k₁ ha.le
    have e : √(ε ^ 2 * R₀) * (4 ^ l * (X / √(ε ^ 2 * R₀))) = 4 ^ l * X := by field_simp
    rw [e] at k₂
    have : 0 ≤ 4 ^ l * X := by positivity
    linarith only [k₂, this]
  · refine bootSlabNorm₂_le_words y n (fun v I ↦ (continuous_apply I).comp ((continuous_apply v).comp hP))
      fun v I ↦ ?_
    have h' := (h y (chartWord m (chartIndex I)) (radial_index m I).1 (radial_index m I).2).2 v
    rw [chartSize_eq_slab] at h'
    exact h'

/-- The norms of the sources from a majorant for each word. -/
theorem force_norm_le {η : BootLetter → Fin 2 → ℝ}
    {a b : ℝ} (hF : ContinuousOn (fun z : ℝ × BootPlane ↦ S.forceVelocity ε η m l z.1 z.2)
      (Icc a b ×ˢ univ))
    (hH : ContinuousOn (fun z : ℝ × BootPlane ↦ S.forceGradient η m l z.1 z.2) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (y : ℝ × ℝ) (n : ℕ) {X : ℝ}
    (h : ∀ z, chartRadial z = m → chartSpatial z = l →
      chartNorm (bootSlabDisk C ε R₀ r o t) y (S.velocityRest ε η z t) ≤ X ∧
        ∀ v, chartNorm (bootSlabDisk C ε R₀ r o t) y (S.gradientRest η v z t) ≤ X) :
    bootSlabNorm C ε R₀ r o y n t (S.forceVelocity ε η m l t) ≤ 4 ^ l * X ∧
      bootSlabNorm₂ C ε R₀ r o y n t (S.forceGradient η m l t) ≤ 2 * (4 ^ l * X) := by
  have hF' := continuous_time_slice hF ht
  have hH' := continuous_time_slice hH ht
  exact ⟨bootSlabNorm_le_words y n (fun I ↦ (continuous_apply I).comp hF') fun I ↦
      (h _ (radial_index m I).1 (radial_index m I).2).1,
    bootSlabNorm₂_le_words y n (fun v I ↦ (continuous_apply I).comp ((continuous_apply v).comp hH'))
      fun v I ↦ (h _ (radial_index m I).1 (radial_index m I).2).2 v⟩

/-- Section 4.4, first line of (4.31), for each word without radial derivatives and each center. -/
theorem exists_low_word_estimate (j l : ℕ) (hj : 8 ≤ j) (hl : l ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) → ∀ {X : ℝ}, 0 ≤ X →
      S.IsInitialBound ε C R₀ r o 0 l X → ∀ (y : ℝ × ℝ) {g : ℝ → ℝ},
      IntervalIntegrable (fun t ↦ g t / t) volume (ε ^ 2 * R₀) s →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ z, chartRadial z = 0 → chartSpatial z = l →
        chartNorm (bootSlabDisk C ε R₀ r o t) y (S.velocityRest ε (bootLift ε k) z t) ≤ g t ∧
          ∀ v, chartNorm (bootSlabDisk C ε R₀ r o t) y
            (S.gradientRest (bootLift ε k) v z t) ≤ g t) →
      ∀ z, chartRadial z = 0 → chartSpatial z = l →
        chartNorm (bootSlabDisk C ε R₀ r o s) y (S.w z s) ≤
          Q * (X / √(ε ^ 2 * R₀) + ∫ t in (ε ^ 2 * R₀)..s, g t / t) ∧
        ∀ v, chartNorm (bootSlabDisk C ε R₀ r o s) y (S.p v z s) ≤
          √s * (Q * (X / √(ε ^ 2 * R₀) + ∫ t in (ε ^ 2 * R₀)..s, g t / t)) := by
  obtain ⟨Q, hQ, Rmin, hRmin, ε₁, hε₁, h⟩ := exists_vector_estimates j l hj hc hC hCκ
  refine ⟨Q * (5 * 4 ^ l), by positivity, Rmin, hRmin, ε₁, hε₁, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot X hX hinit y g hg hsrc z hz₀ hzl
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₀ := hS.initial_pos
  have hs : 0 < s := hs₀.trans hS.start
  have hml : 0 + l ≤ j := by omega
  have hsol := hS.chart_solution (m := 0) (l := l) (by omega) hml
  obtain ⟨hFc, hHc⟩ := hS.system.continuousOn_force (m := 0) (l := l) hεp.ne' hml
  set J := ∫ t in (ε ^ 2 * R₀)..s, g t / t
  have hfin (n : ℕ) :
      bootSlabNorm C ε R₀ r o y n s ((S.chart ε (bootLift ε k) 0 l).W s) ≤
          Q * (2 * (2 * (4 ^ l * X)) / √(ε ^ 2 * R₀) + 5 * 4 ^ l * J) ∧
        bootSlabNorm₂ C ε R₀ r o y n s ((S.chart ε (bootLift ε k) 0 l).P s) ≤
          √s * (Q * (2 * (2 * (4 ^ l * X)) / √(ε ^ 2 * R₀) + 5 * 4 ^ l * J)) := by
    obtain ⟨i₁, i₂⟩ := initial_norm_le hS (by omega) hml hX hinit y n
    refine low_component hεp hs₀ hs (bootSlabNorm_nonneg _ _ _ _ _ _ _ _ _)
      (bootSlabNorm₂_nonneg _ _ _ _ _ _ _ _ _) hQ i₁ i₂ ?_ ((h hε hR hS hboot hml y n).1 rfl)
    have hf := continuousOn_bootSlabNorm hC₀ hεp hRp r o y n hFc
    have hh := continuousOn_bootSlabNorm₂ hC₀ hεp hRp r o y n hHc
    have hi : IntervalIntegrable (fun t ↦
        bootSlabNorm C ε R₀ r o y n t (S.forceVelocity ε (bootLift ε k) 0 l t) / t +
          bootSlabNorm₂ C ε R₀ r o y n t (S.forceGradient (bootLift ε k) 0 l t) / √t) volume
        (ε ^ 2 * R₀) s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hS.start.le]
      exact (hf.div continuousOn_id fun t ht ↦ (hs₀.trans_le ht.1).ne').add
        (hh.div Real.continuous_sqrt.continuousOn fun t ht ↦
          (Real.sqrt_pos.mpr (hs₀.trans_le ht.1)).ne')
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hS.start.le hi (hg.const_mul _)
      fun t ht ↦ ?_
    have htp := hs₀.trans ht.1
    have hst := Real.sqrt_pos.mpr htp
    have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht.2, hS.stop]⟩
    obtain ⟨f₁, f₂⟩ := force_norm_le hFc hHc ⟨ht.1.le, ht.2.le⟩ y n (hsrc t ht)
    have hg₀ : 0 ≤ 4 ^ l * g t := (bootSlabNorm_nonneg _ _ _ _ _ _ _ _ _).trans f₁
    have e : 2 * (4 ^ l * g t) / √t = 2 * √t * (4 ^ l * g t) / t := by
      rw [div_eq_div_iff hst.ne' htp.ne']
      linear_combination (-2 * (4 ^ l * g t)) * Real.mul_self_sqrt htp.le
    have k₁ := div_le_div_of_nonneg_right f₁ htp.le
    have k₂ := (div_le_div_of_nonneg_right f₂ hst.le).trans_eq e
    have k₃ : 2 * √t * (4 ^ l * g t) / t ≤ 4 * (4 ^ l * g t) / t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hst2]) hg₀) htp.le
    refine (add_le_add k₁ (k₂.trans k₃)).trans_eq ?_
    ring
  have hJ : 0 ≤ J := by
    have h₀ := intervalIntegral.integral_mono_on_of_le_Ioo hS.start.le
      (intervalIntegrable_const (c := (0 : ℝ))) hg fun t ht ↦ ?_
    · rwa [intervalIntegral.integral_zero] at h₀
    exact div_nonneg ((chartNorm_nonneg _ _ _).trans (hsrc t ht z hz₀ hzl).1) (hs₀.trans ht.1).le
  have hle : Q * (2 * (2 * (4 ^ l * X)) / √(ε ^ 2 * R₀) + 5 * 4 ^ l * J) ≤
      Q * (5 * 4 ^ l) * (X / √(ε ^ 2 * R₀) + J) := by
    have h₁ : 0 ≤ Q * (4 ^ l * (X / √(ε ^ 2 * R₀))) := by positivity
    have e : Q * (5 * 4 ^ l) * (X / √(ε ^ 2 * R₀) + J) -
        Q * (2 * (2 * (4 ^ l * X)) / √(ε ^ 2 * R₀) + 5 * 4 ^ l * J) =
          Q * (4 ^ l * (X / √(ε ^ 2 * R₀))) := by ring
    linarith only [h₁, e]
  have hsm : s ∈ Icc (ε ^ 2 * R₀) s := right_mem_Icc.mpr hS.start.le
  have hW := continuous_time_slice hsol.cont_W hsm
  have hP := continuous_time_slice hsol.cont_P hsm
  obtain ⟨I, rfl⟩ := exists_index hz₀ hzl
  exact ⟨chartNorm_le_of_slabNorm hC₀ hεp hRp hS.start.le
      (fun I ↦ (continuous_apply I).comp hW) (fun n ↦ (hfin n).1.trans hle) I,
    fun v ↦ chartNorm_le_of_slabNorm₂ hC₀ hεp hRp hS.start.le
      (fun v I ↦ (continuous_apply I).comp ((continuous_apply v).comp hP))
      (fun n ↦ (hfin n).2.trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg s))) v I⟩

end ChartSystem

end NLW

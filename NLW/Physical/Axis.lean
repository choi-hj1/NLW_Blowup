module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth on the oscillation axis and its physical endpoint -/

public section

open Filter
open scoped Topology

namespace NLW

/-- The exponential phase hits an exact natural multiple of any positive period
beyond any prescribed logarithmic time. -/
theorem exists_late_phase_multiple {δ h τ : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hτ : 0 < τ) (A : ℝ) :
    ∃ (a : ℝ) (n : ℕ), A < a ∧
      1 / (δ * (h * Real.exp (-δ * a))) = (n : ℝ) * τ := by
  have hden : 0 < δ * h * τ := mul_pos (mul_pos hδ hh) hτ
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (δ * A) / (δ * h * τ))
  have hlarge : Real.exp (δ * A) < δ * h * ((n : ℝ) * τ) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (div_lt_iff₀ hden).mp hn
  have hpos := (Real.exp_pos (δ * A)).trans hlarge
  let a := Real.log (δ * h * ((n : ℝ) * τ)) / δ
  have hexp : Real.exp (δ * a) = δ * h * ((n : ℝ) * τ) := by
    have harg : δ * a = Real.log (δ * h * ((n : ℝ) * τ)) := by
      dsimp [a]
      field_simp [hδ.ne']
    rw [harg, Real.exp_log hpos]
  have harg : δ * A < δ * a := Real.exp_lt_exp.mp (by rwa [hexp])
  refine ⟨a, n, (mul_lt_mul_iff_right₀ hδ).mp harg, ?_⟩
  rw [neg_mul, Real.exp_neg, hexp]
  have hnpos : 0 < (n : ℝ) := (div_pos (Real.exp_pos _) hden).trans hn
  field_simp [hδ.ne', hh.ne', hnpos.ne']

/-- The growing amplitude and a positive phase-zero profile give arbitrarily large
positive values at arbitrarily late times. The error is measured inside the amplitude. -/
theorem exists_late_large_axis_value {δ h α c τ : ℝ} {P m error : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hm : ∀ᶠ a in atTop, c * Real.exp a ≤ m a)
    (herror : Tendsto error atTop (𝓝 0)) (A M : ℝ) :
    ∃ a : ℝ, A < a ∧ M <
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a) := by
  have hdiverges : Tendsto
      (fun a => ((c / h) * Real.exp a) ^ α * (P 0 / 2)) atTop atTop :=
    Tendsto.atTop_mul_const (half_pos hP) <|
      (tendsto_rpow_atTop hα).comp (Real.tendsto_exp_atTop.const_mul_atTop (div_pos hc hh))
  have herror' : ∀ᶠ a in atTop, -(P 0 / 2) < error a :=
    herror.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hP)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hm.and (herror'.and ((hdiverges.eventually_gt_atTop M).and (eventually_ge_atTop (0 : ℝ)))))
  obtain ⟨a, n, ha, hphase⟩ := exists_late_phase_multiple hδ hh hτ (max A B)
  obtain ⟨hma, hea, hlarge, ha₀⟩ := hB a ((le_max_right _ _).trans ha.le)
  have hHpos : 0 < h * Real.exp (-δ * a) := mul_pos hh (Real.exp_pos _)
  have hHle : h * Real.exp (-δ * a) ≤ h := by
    have hExp : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha₀)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp hh.le
  have hnum : 0 ≤ c * Real.exp a := mul_nonneg hc.le (Real.exp_nonneg _)
  have hratio : (c / h) * Real.exp a ≤ m a / (h * Real.exp (-δ * a)) := calc
    (c / h) * Real.exp a = (c * Real.exp a) / h := by ring
    _ ≤ (c * Real.exp a) / (h * Real.exp (-δ * a)) :=
      div_le_div_of_nonneg_left hnum hHpos hHle
    _ ≤ m a / (h * Real.exp (-δ * a)) := div_le_div_of_nonneg_right hma hHpos.le
  have hbase : 0 ≤ (c / h) * Real.exp a := mul_nonneg (div_pos hc hh).le (Real.exp_nonneg _)
  have hprofile : P 0 / 2 ≤ P 0 + error a := by linarith only [hea]
  refine ⟨a, (le_max_left _ _).trans_lt ha, ?_⟩
  rw [hphase, hperiod.nat_mul_eq n]
  refine hlarge.trans_le ?_
  exact mul_le_mul (Real.rpow_le_rpow hbase hratio hα.le) hprofile (half_pos hP).le
    (Real.rpow_nonneg (hbase.trans hratio) _)

/-- Large values at arbitrarily late logarithmic times give large values arbitrarily
close to the physical endpoint from the left. A lower bound on the time change is enough. -/
theorem exists_large_value_near_physical_endpoint {s v u : ℝ → ℝ} {C : ℝ}
    (hs : ∀ᶠ a in atTop, a - C ≤ s a)
    (hu : ∀ᶠ a in atTop, u (-Real.exp (-s a)) = v a)
    (hv : ∀ A M : ℝ, ∃ a, A < a ∧ M < v a)
    (M ε : ℝ) (hε : 0 < ε) : ∃ t, -ε < t ∧ t < 0 ∧ M < u t := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hs.and hu)
  obtain ⟨a, ha, hlarge⟩ := hv (max B (C - Real.log ε)) M
  obtain ⟨hsa, hua⟩ := hB a ((le_max_left _ _).trans ha.le)
  have ht : -s a < Real.log ε := by
    have ha' : C - Real.log ε < a := (le_max_right _ _).trans_lt ha
    linarith only [hsa, ha']
  have htexp : Real.exp (-s a) < ε := by
    rw [← Real.exp_log hε, Real.exp_lt_exp]
    exact ht
  exact ⟨-Real.exp (-s a), neg_lt_neg htexp, neg_lt_zero.mpr (Real.exp_pos _), hua.symm ▸ hlarge⟩

end NLW

end

module

public import NLW.Angular.BandHeat
public import NLW.Angular.BandScale
public import NLW.Angular.DyadicDecay
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds and summability of the zonal heat shells -/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

private noncomputable def positiveSpectralBand (x : ℝ) : ℝ :=
  if x < 0 then 0 else spectralBand x

private theorem positiveSpectralBand_eventually_eq {x : ℝ} (hx : -(1 / 4 : ℝ) < x) :
    positiveSpectralBand =ᶠ[𝓝 x] spectralBand := by
  filter_upwards [lt_mem_nhds hx] with y hy
  by_cases hy' : y < 0
  · have hsmall : |y| ≤ 1 / 4 := by rw [abs_of_neg hy']; linarith only [hy]
    rw [positiveSpectralBand, ite_eq_left hy', spectralBand_eq_zero_of_abs_le hsmall]
  · exact ite_eq_right hy'

private theorem contDiff_positiveSpectralBand : ContDiff ℝ ∞ positiveSpectralBand := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : -(1 / 4 : ℝ) < x
  · exact contDiff_spectralBand.contDiffAt.congr_of_eventuallyEq
      (positiveSpectralBand_eventually_eq hx)
  · have hxneg : x < 0 := by linarith only [le_of_not_gt hx]
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hxneg] with y hy
    exact ite_eq_left hy

private theorem positiveSpectralBand_eq_zero_of_le (x : ℝ) (hx : x ≤ 1 / 4) :
    positiveSpectralBand x = 0 := by
  by_cases h : x < 0
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans
      (spectralBand_eq_zero_of_abs_le (by rwa [abs_of_nonneg (le_of_not_gt h)]))

private theorem positiveSpectralBand_eq_zero_of_ge (x : ℝ) (hx : 2 ≤ x) :
    positiveSpectralBand x = 0 := by
  have hx₀ : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans hx
  exact (ite_eq_right (not_lt_of_ge hx₀)).trans
    (spectralBand_eq_zero_of_abs_ge (by rwa [abs_of_nonneg hx₀]))

private theorem exists_positiveSpectralBand_derivative_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ≥ 0, |positiveSpectralBand x| ≤ B ∧
      |deriv positiveSpectralBand x| ≤ B ∧ |deriv (deriv positiveSpectralBand) x| ≤ B ∧
      |deriv (deriv (deriv positiveSpectralBand)) x| ≤ B ∧
      |deriv (deriv (deriv (deriv positiveSpectralBand))) x| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_spectralBand_derivative_bounds
  refine ⟨B, hB, fun x hx => ?_⟩
  have h := positiveSpectralBand_eventually_eq (x := x) (by linarith only [hx])
  have h₁ := h.iteratedDeriv_eq 1
  have h₂ := h.iteratedDeriv_eq 2
  have h₃ := h.iteratedDeriv_eq 3
  have h₄ := h.iteratedDeriv_eq 4
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h₁ h₂ h₃ h₄
  rw [h.eq_of_nhds, h₁, h₂, h₃, h₄]
  exact hbound x

/-- All dyadic shells have one scale-independent majorant given by the
heat-weighted derivative bounds of the fixed spectral band. -/
theorem exists_heatShell_majorant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      2 ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 3 →
      ∀ {f : UnitSphere → ℝ}, Continuous f → ∀ {M : ℝ}, (∀ z, |f z| ≤ M) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ (j : ℕ) (y : UnitSphere),
        |heatShell L h t j f y| ≤
          (C * M) * ((1 + (4 : ℝ) ^ j * (4 * t)) ^ 4 *
            Real.exp (-((4 : ℝ) ^ j * (4 * t)) / 4)) := by
  obtain ⟨B, hB, hbound⟩ := exists_positiveSpectralBand_derivative_bounds
  refine ⟨30618000000 * 16 * B, by positivity, ?_⟩
  intro L h hh hh₂ hLlo hLhi f hf M hM t ht j y
  let s := (4 : ℝ) ^ j * (4 * t)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have ht' : (4 : ℝ) ^ (j + 1) * t = s := by rw [pow_succ]; exact mul_assoc _ _ _
  obtain ⟨hscale, hscale₂, hcutlo, hcuthi⟩ := dyadic_scale_conditions hh hh₂ hLlo hLhi (j + 1)
  obtain ⟨hsmooth, hsupport, hd⟩ := band_heat_symbol_bounds (contDiff_positiveSpectralBand.of_le (by simp))
    positiveSpectralBand_eq_zero_of_le positiveSpectralBand_eq_zero_of_ge hs hbound
  have happly := abs_zonalApply_compact_symbol_le hsmooth hsupport hd hscale hscale₂
    hcutlo hcuthi hf hM y
  rw [heatShell_eq_zonalApply, ht']
  have hsample : (fun l =>
      let x := zonalEigen (h / (2 : ℝ) ^ (j + 1)) l
      Real.exp (-s * x) * spectralBand x) =
      fun l =>
        let x := zonalEigen (h / (2 : ℝ) ^ (j + 1)) l
        Real.exp (-s * x) * positiveSpectralBand x := by
    funext l
    have hx' : 0 ≤ zonalEigen (h / (2 : ℝ) ^ (j + 1)) l := by unfold zonalEigen; positivity
    simp only [positiveSpectralBand, ite_eq_right (not_lt_of_ge hx')]
  rw [hsample]
  exact happly.trans_eq (by dsimp only [s]; ring)

/-- For each positive time the absolute values of the heat shells are summable. -/
theorem summable_abs_heatShell {L : ℕ} {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2)
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    {t : ℝ} (ht : 0 < t) (y : UnitSphere) :
    Summable (fun j => |heatShell L h t j f y|) := by
  obtain ⟨C, _, hshell⟩ := exists_heatShell_majorant
  obtain ⟨_, _, hdyadic⟩ := summable_dyadic_heat_and_tsum_le_inv_sq
  have hs := (hdyadic (4 * t) (by positivity)).1.mul_left (C * M)
  exact hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun j =>
    hshell hh hh₂ hLlo hLhi hf hM ht.le j y

/-- The heat shell series is summable for every positive time. -/
theorem summable_heatShell {L : ℕ} {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2)
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    {t : ℝ} (ht : 0 < t) (y : UnitSphere) :
    Summable (fun j => heatShell L h t j f y) := by
  apply (summable_abs_heatShell hh hh₂ hLlo hLhi hf hM ht y).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs]

/-- The summed absolute shell contribution decays at every prescribed
polynomial rate for times at least one. -/
theorem exists_tsum_abs_heatShell_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      2 ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 3 →
      ∀ {f : UnitSphere → ℝ}, Continuous f → ∀ {M : ℝ}, (∀ z, |f z| ≤ M) →
      ∀ {t : ℝ}, 1 ≤ t → ∀ y : UnitSphere,
        (∑' j, |heatShell L h t j f y|) ≤ C * M / (1 + t) ^ k := by
  obtain ⟨C, hC, hshell⟩ := exists_heatShell_majorant
  obtain ⟨D, hD, hdyadic⟩ := summable_dyadic_heat_and_tsum_le k
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro L h hh hh₂ hLlo hLhi f hf M hM t ht y
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hCM : 0 ≤ C * M := mul_nonneg hC hM₀
  obtain ⟨hs, hsum⟩ := hdyadic (4 * t) (by linarith only [ht])
  let w := fun j : ℕ => (1 + (4 : ℝ) ^ j * (4 * t)) ^ 4 *
    Real.exp (-((4 : ℝ) ^ j * (4 * t)) / 4)
  have hpoint (j : ℕ) : |heatShell L h t j f y| ≤ (C * M) * w j :=
    hshell hh hh₂ hLlo hLhi hf hM ht₀.le j y
  have hsabs := summable_abs_heatShell hh hh₂ hLlo hLhi hf hM ht₀ y
  calc
    _ ≤ ∑' j, (C * M) * w j := hsabs.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (C * M) * ∑' j, w j := hs.tsum_mul_left _
    _ ≤ (C * M) * (D / (1 + 4 * t) ^ k) := mul_le_mul_of_nonneg_left hsum hCM
    _ ≤ (C * M) * (D / (1 + t) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ hCM
      exact div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [ht₀]) k)
    _ = _ := by ring

end NLW

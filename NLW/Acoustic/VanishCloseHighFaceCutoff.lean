module

public import NLW.Acoustic.VanishCloseHighFaceJets
public import NLW.Acoustic.VanishCloseHighFaceSlices
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cutoff at an arbitrary frequency

Section 8.7, for (8.13) on the face `k = ∞`: a cutoff in the covector at a frequency `R ≥ 1` has
order zero uniformly in `R`. It is a fixed smooth function of `ξ / ⟨ξ⟩` and of the ratio of `⟨ξ⟩`
and `R`, which is compactified.

* `vanishCloseFrequencyCutoff`: the cutoff, equal to one for `|ξ| ≤ R` and to zero for `3 R² ≤ |ξ|²`.
* `exists_frequencyCutoff_jets`: its uniform jets.
* `VanishCloseHighSlices.mul_cutoff`, `VanishCloseHighSlices.mul_time`: products with slice symbols.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- A smooth cutoff at the frequency `R`. -/
@[expose] def vanishCloseFrequencyCutoff (R : ℝ) (ξ : Space) : ℝ :=
  Real.smoothTransition (4 * (R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2)) - 1)

theorem contDiff_vanishCloseFrequencyCutoff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (vanishCloseFrequencyCutoff R) := by
  unfold vanishCloseFrequencyCutoff
  refine Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun ξ ↦ ?_)).sub contDiff_const)
  positivity

theorem vanishCloseFrequencyCutoff_mem (R : ℝ) (ξ : Space) :
    vanishCloseFrequencyCutoff R ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem vanishCloseFrequencyCutoff_one {R : ℝ} (hR : 0 < R) {ξ : Space} (hξ : ‖ξ‖ ≤ R) :
    vanishCloseFrequencyCutoff R ξ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
  have hd : 0 < R ^ 2 + ‖ξ‖ ^ 2 := by positivity
  have h₁ : 1 / 2 ≤ R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2) := by
    rw [div_le_div_iff₀ two_pos hd]
    linarith only [h]
  linarith only [h₁]

theorem vanishCloseFrequencyCutoff_zero {R : ℝ} (hR : 0 < R) {ξ : Space}
    (hξ : 3 * R ^ 2 ≤ ‖ξ‖ ^ 2) : vanishCloseFrequencyCutoff R ξ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hd : 0 < R ^ 2 + ‖ξ‖ ^ 2 := by positivity
  have h₁ : R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hd four_pos]
    linarith only [hξ]
  linarith only [h₁]

/-- The cutoff in the dilated covector, with `s = ⟨ξ⟩ / (⟨ξ⟩ + R)`. -/
private def cutoffChart (p : ℝ × Space) : ℝ :=
  Real.smoothTransition (4 * ((1 - p.1) ^ 2 / ((1 - p.1) ^ 2 + p.1 ^ 2 * ‖p.2‖ ^ 2)) - 1)

private theorem cutoffChart_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (x : Space) :
    vanishCloseFrequencyCutoff R (r • x) = cutoffChart (r / (r + R), x) := by
  have hs : 0 < r + R := add_pos hr hR
  have h₁ : 1 - r / (r + R) = R / (r + R) := by
    field_simp
    ring
  unfold vanishCloseFrequencyCutoff cutoffChart
  rw [h₁, norm_smul, Real.norm_of_nonneg hr.le]
  congr 3
  field_simp

private theorem cutoffChart_mem {R : ℝ} (hR : 1 ≤ R) (ξ : Space) :
    (J ξ / (J ξ + R), (J ξ)⁻¹ • ξ) ∈ {p : ℝ × Space | p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space) 1 ∧
      1 / 9 ≤ (1 - p.1) ^ 2 + p.1 ^ 2 * ‖p.2‖ ^ 2} := by
  have hJ := one_le_japaneseBracket ξ
  have hd : 0 < J ξ + R := by linarith only [hJ, hR]
  have hs₀ : 0 ≤ J ξ / (J ξ + R) := by positivity
  have hs₁ : J ξ / (J ξ + R) ≤ 1 := (div_le_one hd).mpr (by linarith only [hR])
  refine ⟨⟨⟨hs₀, hs₁⟩, highDilated_mem_closedBall ξ⟩, ?_⟩
  change 1 / 9 ≤ (1 - J ξ / (J ξ + R)) ^ 2 + (J ξ / (J ξ + R)) ^ 2 * ‖(J ξ)⁻¹ • ξ‖ ^ 2
  rcases le_total (J ξ / (J ξ + R)) (2 / 3) with h | h
  · have h₁ : (1 / 3 : ℝ) ^ 2 ≤ (1 - J ξ / (J ξ + R)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h]) 2
    have h₂ : 0 ≤ (J ξ / (J ξ + R)) ^ 2 * ‖(J ξ)⁻¹ • ξ‖ ^ 2 := by positivity
    linarith only [h₁, h₂]
  · have h₂ : 2 ≤ J ξ := by
      rw [le_div_iff₀ hd] at h
      linarith only [h, hR]
    have h₃ : (J ξ)⁻¹ ^ 2 ≤ 1 / 4 := by
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      have h := pow_le_pow_left₀ zero_le_two h₂ 2
      linarith only [h]
    have h₄ : 3 / 4 ≤ ‖(J ξ)⁻¹ • ξ‖ ^ 2 := by linarith only [highDilated_sq_add ξ, h₃]
    have h₅ : (2 / 3 : ℝ) ^ 2 ≤ (J ξ / (J ξ + R)) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have h₆ := mul_le_mul h₅ h₄ (by norm_num) (by positivity)
    have h₇ : 0 ≤ (1 - J ξ / (J ξ + R)) ^ 2 := sq_nonneg _
    linarith only [h₆, h₇]

/-- The jets of the cutoff at the frequency `R ≥ 1` in the dilated covector are bounded, uniformly in
`R`. -/
theorem exists_frequencyCutoff_jets : ∃ C ≥ (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∀ n ≤ 14, ∀ y ξ : Space,
    ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ vanishCloseFrequencyCutoff R (J ξ • x.2))
      (y, (J ξ)⁻¹ • ξ)‖ ≤ C := by
  let A := {R : ℝ // 1 ≤ R} × Space
  let y₀ (_ : A) : Space := 0
  let ξ₀ (a : A) : Space := a.2
  let Q : Set (ℝ × Space) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space) 1 ∧
      1 / 9 ≤ (1 - p.1) ^ 2 + p.1 ^ 2 * ‖p.2‖ ^ 2}
  let U : Set (ℝ × Space) := {p | 0 < (1 - p.1) ^ 2 + p.1 ^ 2 * ‖p.2‖ ^ 2}
  have hc : Continuous fun p : ℝ × Space ↦ (1 - p.1) ^ 2 + p.1 ^ 2 * ‖p.2‖ ^ 2 := by fun_prop
  have hQ : IsCompact Q := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) 1)).inter_right
    (isClosed_le continuous_const hc)
  have hU : IsOpen U := isOpen_lt continuous_const hc
  have hy (a : A) : y₀ a ∈ closedBall (0 : Space) 0 := mem_closedBall_self le_rfl
  have hf := (highJet_const (A := A) (y := y₀) (ξ := ξ₀) (b := fun a ↦ J a.2 / (J a.2 + a.1))
    (K := Icc (0 : ℝ) 1) isCompact_Icc fun a ↦ (cutoffChart_mem a.1.2 a.2).1.1).prodMk
      (highJet_covector hy)
  obtain ⟨C, hC, h⟩ := exists_region_jet_bound (Ψ := cutoffChart) hU hQ
    (fun p hp ↦ (by norm_num : (0 : ℝ) < 1 / 9).trans_le hp.2) (fun p hp ↦ by
      unfold cutoffChart
      have hn : ContDiff ℝ ∞ fun p : ℝ × Space ↦ ‖p.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
      have h₁ : ContDiff ℝ ∞ fun p : ℝ × Space ↦ (1 - p.1) ^ 2 :=
        (contDiff_const.sub contDiff_fst).pow 2
      exact Real.smoothTransition.contDiff.contDiffAt.comp p ((contDiffAt_const.mul
        (h₁.contDiffAt.div (h₁.add ((contDiff_fst.pow 2).mul hn)).contDiffAt hp.ne')).sub
          contDiffAt_const)) hf (fun a ↦ cutoffChart_mem a.1.2 a.2)
  refine ⟨C, hC, fun R hR n hn y ξ ↦ ?_⟩
  let G (x : Space × Space) := vanishCloseFrequencyCutoff R (J ξ • x.2)
  have hG : (fun x ↦ G (x + (y, 0))) = G := funext fun x ↦ by
    change vanishCloseFrequencyCutoff R (J ξ • (x.2 + 0)) = _
    rw [add_zero]
  have hs := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) n ((y, 0) : Space × Space)
    ((0 : Space), (J ξ)⁻¹ • ξ)
  rw [hG, Prod.mk_add_mk, zero_add, add_zero] at hs
  change ‖iteratedFDeriv ℝ n G (y, (J ξ)⁻¹ • ξ)‖ ≤ C
  rw [← hs]
  have h' := h (⟨R, hR⟩, ξ) n hn
  have he : (fun x : Space × Space ↦ cutoffChart (J ξ / (J ξ + R), x.2)) = G :=
    funext fun x ↦ (cutoffChart_eq (zero_lt_one.trans_le hR) (japaneseBracket_pos ξ) x.2).symm
  change ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ cutoffChart (J ξ / (J ξ + R), x.2))
    ((0 : Space), (J ξ)⁻¹ • ξ)‖ ≤ C at h'
  rwa [he] at h'

namespace VanishCloseHighSlices

variable {K : Set Space} {f : ℕ → PT → ℝ}

/-- A cutoff at frequencies which depend on the member keeps the uniform jets. -/
theorem mul_cutoff (hf : VanishCloseHighSlices K f) {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n) :
    VanishCloseHighSlices K fun n p ↦ vanishCloseFrequencyCutoff (R n) p.2.2 * f n p := by
  obtain ⟨C, hC, hj⟩ := hf.jets
  obtain ⟨D, hD, hc⟩ := exists_frequencyCutoff_jets
  have hs (n : ℕ) := contDiff_vanishCloseFrequencyCutoff (zero_lt_one.trans_le (hR n))
  refine ⟨fun n ↦ ((hs n).continuous.measurable.comp measurable_snd.snd).mul (hf.measurable n),
    fun n t ↦ ((hs n).comp contDiff_snd).mul (hf.smooth n t), fun n t y ξ hy ↦ ?_,
    2 ^ 14 * (D * C), by positivity, fun n t m hm y ξ ↦ ?_⟩
  · simp only [hf.exterior n t y ξ hy, mul_zero]
  · have hd : ContDiff ℝ ∞ fun x : Space × Space ↦ J ξ • x.2 := contDiff_snd.const_smul _
    exact norm_iteratedFDeriv_mul_le_of_bounds ((hs n).comp hd)
      ((hf.smooth n t).comp (contDiff_fst.prodMk hd)) (fun k hk ↦ hc (R n) (hR n) k hk y ξ)
      (fun k hk ↦ hj n t k hk y ξ) hm

/-- A measurable function of time which is at most one in absolute value keeps the uniform jets. -/
theorem mul_time (hf : VanishCloseHighSlices K f) {χ : ℕ → ℝ → ℝ} (hχm : ∀ n, Measurable (χ n))
    (hχ : ∀ n t, |χ n t| ≤ 1) : VanishCloseHighSlices K fun n p ↦ χ n p.1 * f n p := by
  obtain ⟨C, hC, hj⟩ := hf.jets
  refine ⟨fun n ↦ ((hχm n).comp measurable_fst).mul (hf.measurable n),
    fun n t ↦ (contDiff_const (c := χ n t)).mul (hf.smooth n t), fun n t y ξ hy ↦ ?_, C, hC,
    fun n t m hm y ξ ↦ ?_⟩
  · simp only [hf.exterior n t y ξ hy, mul_zero]
  · have hd : ContDiff ℝ ∞ fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2) :=
      (hf.smooth n t).comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))
    have he : iteratedFDeriv ℝ m (fun x : Space × Space ↦ χ n t * f n (t, x.1, J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ) = χ n t • iteratedFDeriv ℝ m
          (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) :=
      iteratedFDeriv_const_smul_apply (a := χ n t) (hd.contDiffAt.of_le (by simp))
    rw [he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ n t)).trans (hj n t m hm y ξ)

end VanishCloseHighSlices

end NLW

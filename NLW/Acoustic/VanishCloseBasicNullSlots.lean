module

public import NLW.Acoustic.VanishCloseBasicNullPairing

import all NLW.Acoustic.VanishClosePositiveCutoff
import NLW.Acoustic.VanishCloseAssembleFaceSlots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Concentration on the face at infinite magnitude

Sections 8.3 and 8.5: if the part of a sequence of fields with bounded `H ⟨ξ⟩` tends to zero in
`L²`, the limit measure is carried by the face `k = ∞`.

* `basicNull_measure_slots_eq_zero`: there is no mass at magnitude slots less than one.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- Fields whose part with bounded `H ⟨ξ⟩` tends to zero have limit measures without mass at slots less than one. -/
theorem basicNull_measure_slots_eq_zero (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H N : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hHh : ∀ n a, 0 < a → H n a ≤ h n)
    {Y : ℕ → ST → ℂ} (hYm : ∀ n, Measurable (Y n)) (hfree : free_of_bounded_frequencies MST Y)
    (hY₀ : ∀ n (x : ST), Y n x ≠ 0 → 0 < x.1)
    (hlow : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦
      lpNorm ({x : ST | H n x.1 * japaneseBracket x.2 < c}.indicator (Y n)) 2 MST) atTop (𝓝 0))
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ)))
    {a : ℝ} (ha : a < 1) : μ {x : Carrier outer | x.val.2.2.2.1 < a} = 0 := by
  have hs : 0 < √(min 1 κ) := Real.sqrt_pos.mpr (lt_min one_pos hκ)
  let c := 2 * (|a / (1 - a)| + 1) / √(min 1 κ)
  have hc : 0 < c := by positivity
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  obtain ⟨hχs, -, hχK, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, -, -, hρb, -⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := (continuous_const.sub hρs.continuous).measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hχK' : tsupport χ ⊆ closedBall 0 (outer + 1) := hχK.trans ball_subset_closedBall
  have hK := isCompact_closedBall (0 : Space) (outer + 1)
  let Ω (n : ℕ) : Set ST := {x | H n x.1 * japaneseBracket x.2 < c}
  have hΩ (n : ℕ) : MeasurableSet (Ω n) := measurableSet_lt (((hHm n).comp measurable_fst).mul
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)) measurable_const
  let b (n : ℕ) (x : ST) : ℝ := (Ω n)ᶜ.indicator 1 x
  have hbm (n : ℕ) : Measurable (b n) := measurable_one.indicator (hΩ n).compl
  have hbb (n : ℕ) (x : ST) : b n x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ (Ω n)ᶜ
    · simp only [b, indicator_of_mem hx, Pi.one_apply]
      exact ⟨zero_le_one, le_rfl⟩
    · simp only [b, indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  let U (n : ℕ) (x : ST) : ℂ := b n x • Y n x
  let D (n : ℕ) : ST → ℂ := (Ω n).indicator (Y n)
  have hUm (n : ℕ) : Measurable (U n) := (hbm n).smul (hYm n)
  have hDm (n : ℕ) : Measurable (D n) := (hYm n).indicator (hΩ n)
  have hUfree : free_of_bounded_frequencies MST U := vanishClosePositive_free_smul hfree hbm hbb
  have hD₂ (n : ℕ) : MemLp (D n) 2 MST := (hfree.1 n).indicator (hΩ n).nullMeasurableSet
  have hsum (n : ℕ) : Y n = fun x ↦ U n x + D n x := by
    funext x
    by_cases hx : x ∈ Ω n
    · have hx' : x ∉ (Ω n)ᶜ := fun h ↦ h hx
      simp only [U, D, b, indicator_of_notMem hx', indicator_of_mem hx, zero_smul, zero_add]
    · simp only [U, D, b, indicator_of_mem (show x ∈ (Ω n)ᶜ from hx), indicator_of_notMem hx, Pi.one_apply,
        one_smul, add_zero]
  obtain ⟨M, hM⟩ := hUfree.2.1
  -- the pairings of the high part have the same limits
  have hlim' {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (phase n) (H n) (N n) (U n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ)) := by
    obtain ⟨W, hW, hWn⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hq
      hρm hρb' hp hpA hHm hH hNm hN
    let P (n : ℕ) (u : ST → ℂ) := evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (phase n) (H n) (N n) u
    have hW₀ : 0 ≤ ∫ z, ‖W z‖ := integral_nonneg fun z ↦ norm_nonneg (W z)
    have hbound (n : ℕ) : |P n (Y n) - P n (U n)| ≤ (∫ z, ‖W z‖) * (2 * M * lpNorm (D n) 2 MST +
        lpNorm (D n) 2 MST ^ 2) := by
      have h₁ := basicNullForm_sub_le (hWn n).1 hW (hWn n).2 (hUm n) (hUfree.1 n) (hDm n) (hD₂ n)
      have h₂ : |P n (Y n) - P n (U n)| ≤ (∫ z, ‖W z‖) * (2 * lpNorm (U n) 2 MST * lpNorm (D n) 2 MST +
          lpNorm (D n) 2 MST ^ 2) := by
        rw [hsum n]
        exact h₁
      refine h₂.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)
        le_rfl) hW₀)
      exact mul_le_mul_of_nonneg_left (hM n) zero_le_two
    have hzero : Tendsto (fun n ↦ (∫ z, ‖W z‖) * (2 * M * lpNorm (D n) 2 MST + lpNorm (D n) 2 MST ^ 2)) atTop
        (𝓝 0) := by
      have h := (((hlow c hc).const_mul (2 * M)).add ((hlow c hc).pow 2)).const_mul (∫ z, ‖W z‖)
      simpa using h
    have hdiff : Tendsto (fun n ↦ P n (Y n) - P n (U n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hbound n) hzero
    have h := (hlim hq).sub hdiff
    rw [sub_zero] at h
    refine h.congr fun n ↦ ?_
    change P n (Y n) - (P n (Y n) - P n (U n)) = P n (U n)
    exact sub_sub_cancel _ _
  refine assembleFace_measure_slots_eq_zero (ho := ho) hκ hc hB hEll hp hpA hHm hH hNm hN hh hHh hUm hUfree
    (fun n x hx ↦ ?_) hlim' ha ?_
  · refine ⟨hY₀ n x (right_ne_zero_of_smul hx), ?_⟩
    by_contra hlt
    refine left_ne_zero_of_smul hx ?_
    have hx' : x ∉ (Ω n)ᶜ := fun h ↦ h (not_le.mp hlt)
    simp only [b, indicator_of_notMem hx']
  · have he : √(min 1 κ) * c / 2 = |a / (1 - a)| + 1 := by
      simp only [c]
      field_simp
    rw [he]
    linarith only [le_abs_self (a / (1 - a))]

end NLW

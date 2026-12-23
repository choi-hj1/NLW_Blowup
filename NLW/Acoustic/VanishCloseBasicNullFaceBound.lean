module

public import NLW.Acoustic.VanishCloseBasicNullAmplitude

import all NLW.Acoustic.VanishClosePositiveCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The mass at infinite magnitude and the high frequencies

Lemma 8.5: the mass of a limit measure on the face `k = ∞` is seen at arbitrarily large values of `H
⟨ξ⟩`. For every `R` it is at most a constant times the squared norm of the part of the field with `R
≤ H ⟨ξ⟩`, with a constant which does not depend on `R`. The low part is removed by a slowly varying
partition.

* `exists_basicNull_face_le`: the bound.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- The cutoff to `H ⟨ξ⟩ ≥ R`, one for `H ⟨ξ⟩ ≥ R + 1`. -/
private def ramp (R x : ℝ) : ℝ := max 0 (min 1 (x - R))

private theorem ramp_mem (R x : ℝ) : ramp R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem lipschitz_ramp (R : ℝ) : LipschitzWith 1 (ramp R) := by
  have h₁ : LipschitzWith 1 fun x : ℝ ↦ x - R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
  exact (h₁.const_min 1).const_max 0

/-- The mass on the face `k = ∞` against the part of the field with `R ≤ H ⟨ξ⟩`. -/
theorem exists_basicNull_face_le (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H N : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hHh : ∀ n a, 0 < a → H n a ≤ h n) :
    ∃ C, 0 ≤ C ∧ ∀ {Y : ℕ → ST → ℂ}, (∀ n, Measurable (Y n)) → free_of_bounded_frequencies MST Y →
      (∀ n (x : ST), Y n x ≠ 0 → 0 < x.1) → ∀ {μ : Measure (Carrier outer)} [IsFiniteMeasure μ],
      (∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
          (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y n))
          atTop (𝓝 (∫ x : Carrier outer, q x ∂μ))) →
      ∀ R η : ℝ, 0 < η → ∀ᶠ n in atTop, μ.real (graphJoinInfiniteFrequencyFace outer) ≤
        C * lpNorm ({x : ST | R ≤ H n x.1 * japaneseBracket x.2}.indicator (Y n)) 2 MST ^ 2 + η := by
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  obtain ⟨hχs, hχc, hχK, hχb, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, -, hρK, hρb, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  have hχK' : tsupport χ ⊆ closedBall 0 (outer + 1) := hχK.trans ball_subset_closedBall
  have hK := isCompact_closedBall (0 : Space) (outer + 1)
  obtain ⟨W₁, hW₁, hWn₁⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' (Q := fun _ ↦ (1 : ℝ))
    contDiff_const hρs'.continuous.measurable hρb' hp hpA hHm hH hNm hN
  obtain ⟨M₀, hM₀⟩ := (isCompact_weylPhaseTorus.prod hK).exists_bound_of_continuousOn hB.continuous.continuousOn
  let M := max 1 M₀
  have hM (p) (hp : p ∈ weylPhaseTorus) (y : Space) (hy : χ y ≠ 0) : ‖B (p, y)‖ ≤ M :=
    (hM₀ (p, y) ⟨hp, hχK' (subset_tsupport _ hy)⟩).trans (le_max_right _ _)
  refine ⟨∫ z, ‖W₁ z‖, integral_nonneg fun z ↦ norm_nonneg _, ?_⟩
  intro Y hYm hfree hY₀ μ _ hlim R η hη
  -- a test which is one on the face and vanishes at magnitudes at most `k`
  let k := √M * (|R| + 1)
  have hk : 0 ≤ k := by positivity
  let a := k / (1 + k)
  have ha : a < 1 := (div_lt_one (by linarith only [hk])).mpr (by linarith only)
  let q (x : WeylTestAmbient) : ℝ := Real.smoothTransition ((x.2.2.2.1 - a) / (1 - a))
  let r (x : WeylTestAmbient) : ℝ := 1 - q x
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp ((by fun_prop :
    ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.2.1 - a).div_const _)
  have hr : ContDiff ℝ ∞ r := contDiff_const.sub hq
  have hq₀ (x : WeylTestAmbient) (hx : x.2.2.2.1 ≤ k / (1 + k)) : q x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (sub_nonneg.mpr ha.le))
  let P (s : WeylTestAmbient → ℝ) (n : ℕ) (u : ST → ℂ) := evaluatedWeylPairing (volume : Measure ℝ) B χ ρ s
    (phase n) (H n) (N n) u
  let A (s : WeylTestAmbient → ℝ) (n : ℕ) := evaluatedWeylJointAmplitude B χ ρ s (phase n) (H n) (N n)
  -- the partition
  let G (n : ℕ) (t : ℝ) := min (H n t) |h n|
  let m₁ (n : ℕ) (x : ST) : ℝ := ramp |R| (G n x.1 * japaneseBracket x.2)
  let m₂ (n : ℕ) (x : ST) : ℝ := √(1 - m₁ n x ^ 2)
  have hGm (n : ℕ) : Measurable (G n) := (hHm n).min measurable_const
  have hG (n : ℕ) (t : ℝ) : G n t ∈ Icc 0 |h n| := ⟨le_min (hH n t) (abs_nonneg _), min_le_right _ _⟩
  have hGe (n : ℕ) {t : ℝ} (ht : 0 < t) : G n t = H n t := min_eq_left ((hHh n t ht).trans (le_abs_self _))
  have hm₁ (n : ℕ) : Measurable (m₁ n) := (lipschitz_ramp _).continuous.measurable.comp
    (((hGm n).comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hm₂ (n : ℕ) : Measurable (m₂ n) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hm₁ n).pow_const 2))
  have h₁ (n : ℕ) (x : ST) : m₁ n x ∈ Icc (0 : ℝ) 1 := ramp_mem _ _
  have hsub (n : ℕ) (x : ST) : 0 ≤ 1 - m₁ n x ^ 2 := sub_nonneg.mpr (pow_le_one₀ (h₁ n x).1 (h₁ n x).2)
  have h₂ (n : ℕ) (x : ST) : m₂ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))⟩
  have hsum (n : ℕ) (x : ST) : m₁ n x ^ 2 + m₂ n x ^ 2 = 1 := by
    change m₁ n x ^ 2 + √(1 - m₁ n x ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (hsub n x)]
    ring
  obtain ⟨M', hM'⟩ := hfree.2.1
  obtain ⟨W, hW, hWn⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hq
    hρs'.continuous.measurable hρb' hp hpA hHm hH hNm hN
  obtain ⟨W', hW', hWn'⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hr
    hρs'.continuous.measurable hρb' hp hpA hHm hH hNm hN
  have hh' : Tendsto (fun n ↦ |h n|) atTop (𝓝 0) := by simpa using hh.abs
  have hpart := tendsto_vanishClosePositivePair_partition (τ := (volume : Measure ℝ))
    (fun n ↦ (hWn n).1) hW (fun n ↦ (hWn n).2) hm₁ hm₂ h₁ h₂ hsum
    (fun R e he ↦ vanishClosePositive_cutoff_modulus (lipschitz_ramp _) (ramp_mem _) hh' hG R he) hYm hfree.1 hM'
  -- the low part does not see the test
  have hlow (n : ℕ) : P q n (fun x ↦ m₂ n x • Y n x) = 0 := by
    have hz (x : ST) : timeWeylShiftIntegral volume (A q n) (fun x ↦ m₂ n x • Y n x) x *
        (starRingEnd ℂ) (m₂ n x • Y n x) = 0 := by
      have hsup (y : ST) (hy : m₂ n y • Y n y ≠ 0) :
          0 < y.1 ∧ H n y.1 * japaneseBracket y.2 ≤ |R| + 1 := by
        have ht := hY₀ n y (right_ne_zero_of_smul hy)
        refine ⟨ht, ?_⟩
        by_contra hlt
        refine left_ne_zero_of_smul hy ?_
        have : m₁ n y = 1 := by
          change max 0 (min 1 (G n y.1 * japaneseBracket y.2 - |R|)) = 1
          rw [hGe n ht, min_eq_left (by linarith only [not_le.mp hlt]), max_eq_right zero_le_one]
        change √(1 - m₁ n y ^ 2) = 0
        rw [this]
        norm_num
      by_cases hx : m₂ n x • Y n x = 0
      · rw [hx, map_zero, mul_zero]
      have hz : timeWeylShiftIntegral volume (A q n) (fun x ↦ m₂ n x • Y n x) x = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
        change A q n (x.1, z, x.2 - (1 / 2 : ℝ) • z) * (m₂ n (x.1, x.2 - z) • Y n (x.1, x.2 - z)) = 0
        by_cases hy : m₂ n (x.1, x.2 - z) • Y n (x.1, x.2 - z) = 0
        · rw [hy, mul_zero]
        have hb₁ := (hsup x hx).2
        have hb₂ := (hsup _ hy).2
        have hmid : japaneseBracket (x.2 - (1 / 2 : ℝ) • z) ≤
            max (japaneseBracket x.2) (japaneseBracket (x.2 - z)) := by
          have hn : ‖x.2 - (1 / 2 : ℝ) • z‖ ≤ max ‖x.2‖ ‖x.2 - z‖ := by
            have he : x.2 - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • x.2 + (1 / 2 : ℝ) • (x.2 - z) := by module
            rw [he]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            linarith only [le_max_left ‖x.2‖ ‖x.2 - z‖, le_max_right ‖x.2‖ ‖x.2 - z‖]
          have hmono {u v : Space} (huv : ‖u‖ ≤ ‖v‖) : japaneseBracket u ≤ japaneseBracket v := by
            unfold japaneseBracket
            gcongr
          rcases le_total ‖x.2‖ ‖x.2 - z‖ with hle | hle
          · rw [max_eq_right hle] at hn
            exact (hmono hn).trans (le_max_right _ _)
          · rw [max_eq_left hle] at hn
            exact (hmono hn).trans (le_max_left _ _)
        have hb₃ : H n x.1 * japaneseBracket (x.2 - (1 / 2 : ℝ) • z) ≤ |R| + 1 := by
          refine (mul_le_mul_of_nonneg_left hmid (hH n x.1)).trans ?_
          rw [mul_max_of_nonneg _ _ (hH n x.1)]
          exact max_le hb₁ hb₂
        have := basicNull_amplitude_eq_zero (χ := χ) (ρ := ρ) (N := N n) hM (le_max_left _ _) hq₀ (hpA n) (hH n)
          (t := x.1) (z := z) (mul_le_mul_of_nonneg_left hb₃ (Real.sqrt_nonneg M))
        change A q n (x.1, z, x.2 - (1 / 2 : ℝ) • z) = 0 at this
        rw [this, zero_mul]
      rw [hz, zero_mul]
    change (∫ x, timeWeylShiftIntegral volume (A q n) (fun x ↦ m₂ n x • Y n x) x *
      (starRingEnd ℂ) (m₂ n x • Y n x) ∂MST).re = 0
    simp only [hz, integral_zero, Complex.zero_re]
  -- the high part is bounded by its norm, because `1 - q` is nonnegative
  have hhigh : ∀ᶠ n in atTop, P q n (fun x ↦ m₁ n x • Y n x) ≤ (∫ z, ‖W₁ z‖) *
      lpNorm ({x : ST | R ≤ H n x.1 * japaneseBracket x.2}.indicator (Y n)) 2 MST ^ 2 + η / 4 := by
    have hneg := eventually_neg_le_evaluatedWeylPairing_of_memLp (Q := r) isCompact_weylPhaseTorus hK hκ hEll hB
      hχs hχK' hr hρs' hρb' one_pos hlo hhi
      (fun p _ y d _ k _ l _ ↦ mul_nonneg (hχb y).1 (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
      hp hpA hHm hH hNm hN (fun n ↦ (hm₁ n).smul (hYm n)) (vanishClosePositive_free_smul hfree hm₁ h₁)
      (η / 4) (by positivity)
    filter_upwards [hneg] with n hn
    let U := fun x ↦ m₁ n x • Y n x
    have hUm : Measurable U := (hm₁ n).smul (hYm n)
    have hU₂ : MemLp U 2 MST := (vanishClosePositive_free_smul hfree hm₁ h₁).1 n
    have hadd : P (fun _ ↦ 1) n U = P q n U + P r n U := by
      have he : A (fun _ ↦ 1) n = A q n + A r n := by
        funext w
        have hqr : (fun x ↦ q x + r x) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp only [r, add_sub_cancel]
        have h := basicNull_amplitude_add (ρ := ρ) hκ hB hEll hχs hχc hq hr (hpA n) (hH n) (hN n) w
        rw [hqr] at h
        exact h
      have h := vanishClosePositivePair_add (τ := (volume : Measure ℝ)) (hWn n).1 (hWn' n).1 hUm hU₂ hW hW'
        (hWn n).2 (hWn' n).2
      change basicNullForm (A (fun _ ↦ 1) n) U = _
      rw [he]
      exact h
    have hone := (le_abs_self _).trans (basicNullForm_le (hWn₁ n).1 hW₁ (hWn₁ n).2 hUm hU₂)
    have hS : MeasurableSet {x : ST | R ≤ H n x.1 * japaneseBracket x.2} := measurableSet_le measurable_const
      (((hHm n).comp measurable_fst).mul
        (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
    have hle : lpNorm U 2 MST ≤ lpNorm ({x : ST | R ≤ H n x.1 * japaneseBracket x.2}.indicator (Y n)) 2 MST := by
      have hI := (hfree.1 n).indicator hS.nullMeasurableSet
      rw [← lpNorm_norm hI.aestronglyMeasurable]
      refine lpNorm_mono_real hI.norm fun x ↦ ?_
      by_cases hx : x ∈ {x : ST | R ≤ H n x.1 * japaneseBracket x.2}
      · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (h₁ n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h₁ n x).2
      · have hUx : U x = 0 := by
          by_cases hyx : Y n x = 0
          · simp only [U, hyx, smul_zero]
          have ht := hY₀ n x hyx
          have hm : m₁ n x = 0 := by
            change max 0 (min 1 (G n x.1 * japaneseBracket x.2 - |R|)) = 0
            rw [hGe n ht]
            have hx' : H n x.1 * japaneseBracket x.2 < R := not_le.mp hx
            exact max_eq_left ((min_le_right _ _).trans (by linarith only [hx', le_abs_self R]))
          simp only [U, hm, zero_smul]
        rw [hUx, norm_zero]
        exact norm_nonneg _
    have hW₀ : 0 ≤ ∫ z, ‖W₁ z‖ := integral_nonneg fun z ↦ norm_nonneg (W₁ z)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hle 2) hW₀
    have hone' : P (fun _ ↦ 1) n U ≤ (∫ z, ‖W₁ z‖) * lpNorm U 2 MST ^ 2 := hone
    change P q n U ≤ _
    have hn' : -(η / 4) ≤ P r n U := hn
    linarith only [hadd, hone', hsq, hn']
  -- the mass of the face is at most the integral of the test
  have hface : μ.real (graphJoinInfiniteFrequencyFace outer) ≤ ∫ x : Carrier outer, q x ∂μ := by
    have hF : MeasurableSet (graphJoinInfiniteFrequencyFace outer) := measurableSet_graphJoinInfiniteFrequencyFace
    have hqi : Integrable (fun x : Carrier outer ↦ q x) μ :=
      Integrable.of_bound (hq.continuous.comp continuous_subtypeVal).aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
    rw [← integral_indicator_one hF]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hF) hqi fun x ↦ ?_
    by_cases hx : x ∈ graphJoinInfiniteFrequencyFace outer
    · rw [indicator_of_mem hx]
      have hx' : x.val.2.2.2.1 = 1 := hx
      change (1 : ℝ) ≤ Real.smoothTransition ((x.val.2.2.2.1 - a) / (1 - a))
      rw [hx', div_self (sub_pos.mpr ha).ne', Real.smoothTransition.one_of_one_le le_rfl]
    · rw [indicator_of_notMem hx]
      exact Real.smoothTransition.nonneg _
  have hl := (hlim hq).eventually (lt_mem_nhds (show (∫ x : Carrier outer, q x ∂μ) - η / 4 < _ by
    linarith only [hη]))
  filter_upwards [hhigh, hl, hpart.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))] with n h₃ h₄ h₅
  have h₅' : P q n (Y n) - (P q n (fun x ↦ m₁ n x • Y n x) + P q n (fun x ↦ m₂ n x • Y n x)) < η / 4 := h₅
  have h₄' : (∫ x : Carrier outer, q x ∂μ) - η / 4 < P q n (Y n) := h₄
  rw [hlow] at h₅'
  linarith only [hface, h₃, h₄', h₅', hη]

end NLW

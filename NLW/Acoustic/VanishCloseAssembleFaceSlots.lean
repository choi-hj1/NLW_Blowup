module

public import NLW.Acoustic.VanishClosePositiveCutoff

import all NLW.Acoustic.VanishClosePositiveCutoff
import all NLW.Acoustic.VanishCloseGapExtractionFast
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylPolynomialTests
import all NLW.Scalar.WeylCompactLimit
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # No mass on small slots for a field with a lower frequency cutoff

Section 8.5. The statement of `vanishClosePositive_measure_slots_eq_zero` for a field which is
supported at `H ⟨ξ⟩ ≥ c`, with an arbitrary constant `c > 0`. It applies to the cutoff in the
bracket `H Λ`, which is one at `H Λ ≥ 2` and zero at `H Λ ≤ 1`.

* `assembleFace_measure_slots_eq_zero`: the limit measure vanishes on small slots.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap
  Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer κ : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Lemma B.5 and Section 8.5: if `H ⟨ξ⟩ ≥ c > 0` on the support of a field at positive times, its
diagonal limit measure gives no mass to small magnitude slots. The slot is at least `√(min 1 κ) H
⟨ξ⟩`, and the frequencies in the support differ from the midpoint of a symbol at a smaller slot by a
shift which tends to infinity. -/
theorem assembleFace_measure_slots_eq_zero (hκ : 0 < κ) {c : ℝ} (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H N : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hHh : ∀ n a, 0 < a → H n a ≤ h n)
    {Y : ℕ → ST → ℂ} (hYm : ∀ n, Measurable (Y n))
    (hfree : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) Y)
    (hY : ∀ n (x : ST), Y n x ≠ 0 → 0 < x.1 ∧ c ≤ H n x.1 * japaneseBracket x.2)
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ)))
    {a : ℝ} (ha : a < 1) (haκ : a / (1 - a) < √(min 1 κ) * c / 2) :
    μ {x : Carrier outer | x.val.2.2.2.1 < a} = 0 := by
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
  obtain ⟨M, hM⟩ := hfree.2.1
  let q (x : WeylTestAmbient) : ℝ := expNegInvGlue (a - x.2.2.2.1)
  have hq : ContDiff ℝ ∞ q := expNegInvGlue.contDiff.comp (contDiff_const.sub (by fun_prop))
  obtain ⟨W, hW, hWn⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hq
    hρm hρb' hp hpA hHm hH hNm hN
  let A (n : ℕ) := evaluatedWeylJointAmplitude B χ ρ q (phase n) (H n) (N n)
  -- the amplitude vanishes when the midpoint frequency is not small
  have hA (n : ℕ) (t : ℝ) (z ξ : Space) (hξ : c / 2 ≤ H n t * japaneseBracket ξ) :
      A n (t, z, ξ) = 0 := by
    have hf : (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun r ↦ (q r : ℂ)) (phase n t) (H n t) (N n t) ξ) = fun _ ↦ 0 := by
      funext y
      have hell := hEll (phase n t) (hpA n t) y ξ
      let k := H n t * √(1 + ⟪ξ, B (phase n t, y) ξ⟫_ℝ)
      have hmin : 0 ≤ min 1 κ := le_min zero_le_one hκ.le
      have hk : √(min 1 κ) * c / 2 ≤ k := by
        have hsq : √(min 1 κ) * japaneseBracket ξ ≤ √(1 + ⟪ξ, B (phase n t, y) ξ⟫_ℝ) := by
          rw [japaneseBracket, ← Real.sqrt_mul hmin]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_add, mul_one]
          exact add_le_add (min_le_left _ _)
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hell)
        calc
          √(min 1 κ) * c / 2 = √(min 1 κ) * (c / 2) := by ring
          _ ≤ √(min 1 κ) * (H n t * japaneseBracket ξ) :=
            mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg _)
          _ = H n t * (√(min 1 κ) * japaneseBracket ξ) := by ring
          _ ≤ k := mul_le_mul_of_nonneg_left hsq (hH n t)
      have hk₀ : 0 ≤ k := (by positivity : 0 ≤ √(min 1 κ) * c / 2).trans hk
      have hslot : a ≤ k / (1 + k) := by
        rw [le_div_iff₀ (by linarith)]
        have h' := (div_lt_iff₀ (sub_pos.mpr ha)).mp (haκ.trans_le hk)
        linarith
      have hq₀ : q (phase n t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates k (N n t)) = 0 :=
        expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hslot)
      simp only [compactWeylTestWithDirection, compactWeylTest]
      change (ρ ξ : ℂ) ^ 2 * ((χ y : ℂ) *
        ((q (phase n t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates k (N n t)) : ℝ) : ℂ)) = 0
      rw [hq₀, Complex.ofReal_zero, mul_zero, mul_zero]
    change 𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun r ↦ (q r : ℂ)) (phase n t) (H n t) (N n t) ξ) z = 0
    rw [hf, Real.fourier_eq]
    simp
  let Ω (n : ℕ) : Set ST := {x | 0 < x.1 ∧ c ≤ H n x.1 * japaneseBracket x.2}
  have hΩ (n : ℕ) : MeasurableSet (Ω n) :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_const
      (((hHm n).comp measurable_fst).mul
        (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)))
  let m (n : ℕ) : ST → ℝ := (Ω n).indicator 1
  have hmm (n : ℕ) : Measurable (m n) := measurable_one.indicator (hΩ n)
  have hmb (n : ℕ) (x : ST) : m n x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ Ω n <;> simp [m, hx]
  have hYe (n : ℕ) : Y n = fun x ↦ m n x • Y n x := by
    funext x
    by_cases hx : Y n x = 0
    · rw [hx, smul_zero]
    · have hxΩ : x ∈ Ω n := hY n x hx
      simp [m, hxΩ]
  let b (n : ℕ) (w : ℝ × Space × Space) : ℂ := ((m n (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1) *
    m n (w.1, w.2.2 + (1 / 2 : ℝ) • w.2.1) : ℝ) : ℂ) * A n w
  have hbm (n : ℕ) : Measurable (b n) :=
    (Complex.measurable_ofReal.comp (((hmm n).comp (measurable_fst.prodMk (measurable_snd.snd.sub
      (measurable_snd.fst.const_smul (1 / 2 : ℝ))))).mul
      ((hmm n).comp (measurable_fst.prodMk (measurable_snd.snd.add
        (measurable_snd.fst.const_smul (1 / 2 : ℝ))))))).mul (hWn n).1
  have hbW (n : ℕ) (t : ℝ) (z ξ : Space) : ‖b n (t, z, ξ)‖ ≤ W z := by
    change ‖((m n (t, ξ - (1 / 2 : ℝ) • z) * m n (t, ξ + (1 / 2 : ℝ) • z) : ℝ) : ℂ) *
      A n (t, z, ξ)‖ ≤ W z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hmb n _).1 (hmb n _).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (hmb n _).1 (hmb n _).2).trans (hmb n _).2)).trans
        ((hWn n).2 t z ξ)
  have hW₀ (z : Space) : 0 ≤ W z := (norm_nonneg _).trans (hbW 0 0 z 0)
  -- the localized amplitude is supported at shifts of size at least the inverse scale
  have hb₀ (R : ℝ) : ∀ᶠ n in atTop, ∀ t (z ξ : Space), ‖z‖ ≤ R → b n (t, z, ξ) = 0 := by
    have hlim : Tendsto (fun n ↦ h n * |R|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hh.mul_const |R|
    filter_upwards [hlim.eventually_lt_const hc] with n hn t z ξ hz
    change ((m n (t, ξ - (1 / 2 : ℝ) • z) * m n (t, ξ + (1 / 2 : ℝ) • z) : ℝ) : ℂ) *
      A n (t, z, ξ) = 0
    by_cases hx : (t, ξ + (1 / 2 : ℝ) • z) ∈ Ω n
    · rw [hA n t z ξ, mul_zero]
      have hJ := lipschitzWith_japaneseBracket.dist_le_mul (ξ + (1 / 2 : ℝ) • z) ξ
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hJ
      have hJ' := (le_abs_self _).trans hJ
      have h₁ : c ≤ H n t * japaneseBracket (ξ + (1 / 2 : ℝ) • z) := hx.2
      have h₂ : H n t * japaneseBracket (ξ + (1 / 2 : ℝ) • z) ≤
          H n t * (japaneseBracket ξ + 1 / 2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (hH n t)
      have h₃ : H n t * ‖z‖ ≤ h n * |R| :=
        mul_le_mul (hHh n t hx.1) (hz.trans (le_abs_self R)) (norm_nonneg _)
          ((hH n t).trans (hHh n t hx.1))
      rw [mul_add] at h₂
      linarith
    · have : m n (t, ξ + (1 / 2 : ℝ) • z) = 0 := indicator_of_notMem hx _
      rw [this, mul_zero, Complex.ofReal_zero, zero_mul]
  have hzero := tendsto_vanishClosePositivePair_sub (τ := (volume : Measure ℝ)) (a := b)
    (b := fun _ _ ↦ 0) (C := 1) hbm (fun _ ↦ measurable_const) hW zero_le_one hbW
    (fun n t z ξ ↦ by simpa only [Pi.sub_apply, sub_zero, one_mul] using hbW n t z ξ)
    (fun R e he ↦ by
      filter_upwards [hb₀ R] with n hn t z ξ hz
      rw [Pi.sub_apply, hn t z ξ hz, sub_zero, norm_zero]
      exact mul_nonneg he.le (hW₀ z)) hYm hfree.1 hM 0
  have hpair : Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
      (phase n) (H n) (N n) (Y n)) atTop (𝓝 0) := by
    refine hzero.congr fun n ↦ ?_
    have h₀ : vanishClosePositivePair (volume : Measure ℝ) (fun _ ↦ 0) (Y n) = 0 := by
      simp [vanishClosePositivePair, timeWeylShiftIntegral, weylShiftIntegral]
    rw [h₀, sub_zero, ← vanishClosePositivePair_smul, ← hYe n]
    rfl
  have hint : (∫ x : Carrier outer, q x ∂μ) = 0 := tendsto_nhds_unique (hlim hq) hpair
  have hqc : Integrable (fun x : Carrier outer ↦ q x) μ :=
    (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun x : Carrier outer ↦ q x)
    (fun x ↦ expNegInvGlue.nonneg _) hqc).mp hint
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
  exact (expNegInvGlue.pos_of_pos (sub_pos.mpr hx)).ne'

end NLW

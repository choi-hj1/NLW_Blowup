module

public import NLW.Acoustic.VanishCloseFixedRowsCutoffs
public import NLW.Acoustic.VanishCloseFixedRowsRootCompare

import NLW.Acoustic.VanishCloseFixedRowsLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two pairs of fields on a slice

Lemma 8.8. On one time slice, a localized symbol with `m + 1` powers of the metric ratio removed,
applied to the metric root of the cut-off displacement, is close to the symbol with `m` powers
removed, applied to `Λ w`. For the velocities the powers agree and only the cutoffs differ.

* `exists_fixedRows_first_compare`, `exists_fixedRows_second_compare`.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

variable {outer κ β a₀ a b₁ : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ}

theorem contDiffAt_fixedRows_inv_pow (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ t⁻¹ ^ m) t := (contDiffAt_id.inv ht.ne').pow m

/-- One power of the metric ratio. -/
theorem fixedRowsTwist_succ_mul (hκ : 0 < κ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ : WeylTestAmbient → ℝ) (m : ℕ) :
    fixedRowsTwist κ b φ (fun t ↦ t⁻¹ ^ (m + 1) * t) = fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ m := by
  funext x
  have h := (fixedRowsRatio_pos hκ b x).ne'
  rw [fixedRowsTwist, fixedRowsTwist, pow_succ, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- Lemma 8.8: the first components of the two pairs. -/
theorem exists_fixedRows_first_compare (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    (m : ℕ) (r L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
        (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
          ∀ (A : Space → Space →L[ℝ] Space) (ε : ℝ), ContDiff ℝ ∞ A → FixedRowsJets L A →
          (∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) →
          (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) → FixedRowsJets ε (fun y ↦ A y - b (p, y)) →
          ∀ g : Fin 3 → Fin 3 → Space → ℝ,
          (∀ i j y, g i j y = A y (EuclideanSpace.single j 1) i) →
          ∀ (w : Space → ℂ) (D a₁ a₂ a₃ : ℝ), Measurable w → (∀ x, J x * ‖w x‖ ≤ D) →
          FixedRowsLe w a₁ → FixedRowsLe (fun x ↦ Λ x • w x) a₂ →
          FixedRowsLe (fun x ↦ (1 - graphJoinSignedCutoff H x) • (Λ x • w x)) a₃ →
          Measurable (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift g)
            fun x ↦ graphJoinSignedCutoff H x • w x) →
          FixedRowsLe (fun x ↦ weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ (m + 1)) p H)
              (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift g)
                fun x ↦ graphJoinSignedCutoff H x • w x) x -
            weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ m) p H)
              (fun x ↦ Λ x • w x) x) (C * a₁ + (C * ε + C' * H) * a₂ + C * a₃) := by
  have hκ := hB.pos
  have hm := fixedRowsMass_nonneg
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRows_metricRoot_compare hB ha₀ ha hb₁ hφ hφs
    (contDiffAt_fixedRows_inv_pow (m + 1)) r L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsTwist_amp hB hφ (contDiffAt_fixedRows_inv_pow m) L
  refine ⟨C₁ + fixedRowsMass * C₂, by positivity, fun b hb hbL hbκ ↦ ?_⟩
  obtain ⟨C', hC', h₃⟩ := h₁ b hb hbL hbκ
  refine ⟨C', hC', fun H hH p hp A ε hA hAL hAr hAκ hAε g hg w D a₁ a₂ a₃ hw hD ha₁ ha₂ ha₃ hZ ↦ ?_⟩
  let f (x : Space) : ℂ := graphJoinSignedCutoff H x • w x
  have hχm := measurable_graphJoinSignedCutoff H
  have hΛ : Measurable Λ := measurable_fixedRows_bracket
  have hf : Measurable f := hχm.smul hw
  have hn (u : Space → ℂ) (x : Space) : ‖graphJoinSignedCutoff H x • u x‖ ≤ 1 * ‖u x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (graphJoinSignedCutoff_mem_Icc H x).1]
    exact mul_le_mul_of_nonneg_right (graphJoinSignedCutoff_mem_Icc H x).2 (norm_nonneg _)
  have hfw (x : Space) : ‖f x‖ ≤ ‖w x‖ := (hn w x).trans_eq (one_mul _)
  have hfD (x : Space) : J x * ‖f x‖ ≤ D :=
    (mul_le_mul_of_nonneg_left (hfw x) (japaneseBracket_pos x).le).trans (hD x)
  have hf₁ : FixedRowsLe f (1 * a₁) := ha₁.of_norm_le hf.aestronglyMeasurable zero_le_one (hn w)
  have e₁ : (fun x ↦ (Λ x : ℂ) * f x) = fun x ↦ graphJoinSignedCutoff H x • (Λ x • w x) := by
    funext x
    simp only [f, Complex.real_smul]
    ring
  have hXm : Measurable fun x ↦ Λ x • w x := hΛ.smul hw
  have hf₂ : FixedRowsLe (fun x ↦ (Λ x : ℂ) * f x) (1 * a₂) := by
    rw [e₁]
    exact ha₂.of_norm_le (hχm.smul hXm).aestronglyMeasurable zero_le_one (hn _)
  rw [one_mul] at hf₁ hf₂
  have h₄ := h₃ H hH p hp A ε hA hAL hAr hAκ hAε g hg f D a₁ a₂ hf hfD hf₁ hf₂ hZ
  rw [fixedRowsTwist_succ_mul hκ] at h₄
  -- the low frequencies of the displacement
  have hq := h₂ b hb hbL H hH p hp
  have hlm : Measurable fun x ↦ (1 - graphJoinSignedCutoff H x) • (Λ x • w x) :=
    (measurable_const.sub hχm).smul hXm
  have h₅ := hq.op_sub (by rw [e₁]; exact hχm.smul hXm) hXm hf₂ ha₂
  have h₆ := (hq.op_le hlm ha₃).2.neg
  have h₇ := h₄.add h₆
  have hε := hAε.nonneg
  refine (h₇.congr ?_).mono ?_
  · have e₂ : (fun x ↦ (Λ x : ℂ) * f x - Λ x • w x) =
        fun x ↦ (-1 : ℂ) * ((1 - graphJoinSignedCutoff H x) • (Λ x • w x)) := by
      funext x
      simp only [f, Complex.real_smul]
      push_cast
      ring
    rw [e₂] at h₅
    filter_upwards [h₅] with x hx
    have hx' := fixedRows_op_const_mul (fixedRowsAmplitude hB.outer_pos B
      (fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ m) p H) (-1)
      (fun x ↦ (1 - graphJoinSignedCutoff H x) • (Λ x • w x)) x
    rw [hx'] at hx
    linear_combination hx
  · have h₈ := mul_nonneg (mul_nonneg hm hC₂) ha₁.nonneg
    have h₉ := mul_nonneg (mul_nonneg (mul_nonneg hm hC₂) hε) ha₂.nonneg
    have h₁₀ := mul_nonneg hC₁ ha₃.nonneg
    linarith

/-- Lemma 8.8: the second components of the two pairs. -/
theorem exists_fixedRows_second_compare (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    {η : ℝ} (hη : 0 < η) (hηc : 4 * η ≤ a₀ / Real.sqrt β) (m : ℕ) (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
        (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ (T : Space → ℂ) (a₄ a₅ : ℝ), Measurable T → FixedRowsLe T a₄ →
          FixedRowsLe (fun x ↦ fixedRowsGate (a₀ / Real.sqrt β / 4) (H * Λ x) • T x) a₅ →
          FixedRowsLe (fun x ↦ weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ m) p H)
              (fun x ↦ graphJoinSignedCutoff H x • T x) x -
            weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ t⁻¹ ^ m) p H)
              (fun x ↦ carrierP σ₁ (H / η) x • T x) x) (C * a₅ + C * H * a₄) := by
  have hm := fixedRowsMass_nonneg
  have hc₁ : 0 < a₀ / Real.sqrt β := by linarith
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsTwist_amp hB hφ (contDiffAt_fixedRows_inv_pow m) L
  refine ⟨fixedRowsMass * C₂ + fixedRowsMass * (C₂ * (1 / (a₀ / Real.sqrt β))), by positivity,
    fun b hb hbL H hH p hp T a₄ a₅ hT ha₄ ha₅ ↦ ?_⟩
  obtain ⟨C₄, -, h₄⟩ := exists_fixedRowsTwist_sym hB ha₀ ha hb₁ hφ hφs
    (contDiffAt_fixedRows_inv_pow m) hb
  have h := (h₂ b hb hbL H hH p hp).op_cutoff_sub (fun z ξ h ↦ ((h₄ H hH p hp).support z ξ h).1)
    hH.1.le hη hηc hT ha₄ ha₅
  refine h.mono (le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ fixedRowsMass * (C₂ * (1 / (a₀ / Real.sqrt β)))))
      ha₅.nonneg) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ fixedRowsMass * C₂)) hH.1.le) ha₄.nonneg)))
  ring

end NLW

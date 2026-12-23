module

public import NLW.Acoustic.VanishCloseFixedRowsRoot

import NLW.Scalar.LevelAdjointNormComparison
import NLW.Scalar.WeylCompactCovector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols multiplied by a function of the metric ratio

Appendix B.4. A fixed symbol `φ` localized in the slots is multiplied by a function `Θ` of the ratio
`⟨b d, d⟩ ^ (1 / 2)` of a smooth metric `b`. The bounds of the Fourier amplitude depend on `b` only
through its position derivatives through order eight. If the ratio is replaced by the root of
another metric, in the direction of the bracket, the change of the amplitude is controlled by the
change of the metric and by the scale `H`.

* `fixedRowsTwist`: the symbols, and `exists_fixedRowsTwist_amp` their uniform amplitudes.
* `exists_fixedRowsTwist_sub_amp`: the effect of a change of the metric.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The symbol `φ Θ(s)` for the metric ratio `s`. -/
@[expose] def fixedRowsTwist (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ : WeylTestAmbient → ℝ) (Θ : ℝ → ℝ) (x : WeylTestAmbient) : ℝ := φ x * Θ (fixedRowsRatio κ b x)

variable {outer κ β a₀ a b₁ : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {Θ : ℝ → ℝ}

theorem contDiff_fixedRowsTwist (hκ : 0 < κ) (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) : ContDiff ℝ ∞ (fixedRowsTwist κ b φ Θ) :=
  hφ.mul (contDiff_iff_contDiffAt.mpr fun x ↦ (hΘ _ (fixedRowsRatio_pos hκ b x)).comp x
    (contDiff_fixedRowsRatio hκ hb).contDiffAt)

/-- The evaluated symbol, as a product with a function of the position. -/
theorem fixedRowsTest_twist (ho : 0 < outer) (p : WeylPhaseAmbient) (H : ℝ) (ξ y : Space) :
    fixedRowsTest ho B (fixedRowsTwist κ b φ Θ) p H ξ y = fixedRowsTest ho B φ p H ξ y *
      ((Θ (fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y) : ℝ) : ℂ) := by
  rw [fixedRowsTest_apply, fixedRowsTest_apply, fixedRowsTwist, show fixedRowsRatio κ b
    (fixedRowsPoint B p H ξ y) = fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y from rfl]
  push_cast
  ring

/-- The evaluated symbols vanish for positions off a ball. -/
theorem fixedRowsTest_eq_zero (ho : 0 < outer) (F : WeylTestAmbient → ℝ) (p : WeylPhaseAmbient) (H : ℝ)
    (ξ : Space) {y : Space} (hy : outer + 2 ≤ ‖y‖) : fixedRowsTest ho B F p H ξ y = 0 := by
  have hz : (graphSourceCutoff ho (lt_add_one outer) y : ℂ) = 0 := by
    by_contra h
    have := mem_closedBall_zero_iff.mp (tsupport_fixedRowsCutoff ho (subset_tsupport _ h))
    linarith
  rw [fixedRowsTest_apply, Complex.ofReal_eq_zero.mp hz, zero_mul, mul_zero, Complex.ofReal_zero]

/-- Below the slots the evaluated symbols vanish. -/
theorem fixedRowsTest_eq_zero_of_low (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hb₁ : b₁ < 1) {F : WeylTestAmbient → ℝ} (hF : ∀ x, F x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) {H : ℝ} (hH : 0 ≤ H) {ξ : Space}
    (hξ : ¬(a₀ / Real.sqrt β ≤ H * J ξ)) (y : Space) : fixedRowsTest hB.outer_pos B F p H ξ y = 0 := by
  by_contra h
  rw [fixedRowsTest_apply, Complex.ofReal_eq_zero] at h
  have h₁ := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hy : y ∈ closedBall (0 : Space) (outer + 1) :=
    tsupport_fixedRowsCutoff hB.outer_pos (subset_tsupport _ (Complex.ofReal_ne_zero.mpr h₂))
  exact hξ (fixedRowsPoint_frequency hB.pos hB.le_one hB.one_le (hB.lower p hp y) (hB.upper p hp y hy) hH
    ha (ha₀.trans_le ha) hb₁ (hF _ h₁)).1

/-- Position derivatives of the evaluated symbols, uniformly in the phase, the scale and the frequency. -/
theorem exists_fixedRowsTest_jets (hB : FixedRowsFrame outer κ β B) (hφ : ContDiff ℝ ∞ φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ ξ,
      FixedRowsJets D (fixedRowsTest hB.outer_pos B φ p H ξ) := by
  have hjet (j : ℕ) := exists_uniform_mixed_jet_compactWeylTestWithDirection
    isCompact_weylPhaseTorus (isCompact_closedBall (0 : Space) (outer + 1)) hB.pos hB.lower hB.smooth
    (contDiff_fixedRowsCutoff hB.outer_pos) (tsupport_fixedRowsCutoff hB.outer_pos)
    (Complex.ofRealCLM.contDiff.comp hφ) contDiff_fixedRowsLow (zero_lt_one : (0 : ℝ) < 1)
    (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_zero hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_zero, zero_pow two_ne_zero])
    (R := 2) (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_one hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_one, one_pow]) 0 j
  choose D hD hDb using hjet
  refine ⟨∑ j ∈ Finset.range 9, D j, Finset.sum_nonneg fun j _ ↦ hD j, fun H hH p hp ξ ↦
    ⟨((slotCovTest_fixedRowsTest hB.outer_pos hB.pos hB.smooth (hB.lower p hp) hφ hH.1.le).contDiff
      ξ).of_le (by simp), fun j hj y ↦ ?_⟩⟩
  have h := hDb j p hp H hH.1.le (max 1 (Real.log (1 / H))) (zero_lt_one.trans_le (le_max_left _ _)) ξ y
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
  exact h.trans (Finset.single_le_sum (fun j _ ↦ hD j) (Finset.mem_range.mpr (by omega)))

theorem norm_fixedRows_ofRealCLM_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul]

theorem fixedRows_unit_le (ξ : Space) : ‖‖ξ‖⁻¹ • ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · rw [hξ, smul_zero, norm_zero]
    exact zero_le_one
  · exact (fixedRows_direction_norm hξ).le

/-- Appendix B.4, (B.19): the position derivatives through order eight of the evaluated symbols have
a bound which depends on the smooth metric only through the bound of its position derivatives
through order eight. -/
theorem exists_fixedRowsTwist_jets (hB : FixedRowsFrame outer κ β B) (hφ : ContDiff ℝ ∞ φ)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (L : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space,
      (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ ξ,
          FixedRowsJets D (fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ) := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_fixedRowsTest_jets hB hφ
  obtain ⟨D₂, hD₂, h₂⟩ := exists_fixedRowsRoot_jets hB.pos L hΘ
  refine ⟨2 ^ 8 * D₁ * D₂, by positivity, fun b hb H hH p hp ξ ↦ ?_⟩
  have h := (h₁ H hH p hp ξ).mul ((h₂ _ (hb p hp) _ (fixedRows_unit_le ξ)).clm Complex.ofRealCLM
    norm_fixedRows_ofRealCLM_le)
  rw [one_mul] at h
  exact (funext fun y ↦ fixedRowsTest_twist hB.outer_pos p H ξ y :
    fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ = _) ▸ h

/-- Appendix B.4, (B.19): the uniform amplitudes. -/
theorem exists_fixedRowsTwist_amp (hB : FixedRowsFrame outer κ β B) (hφ : ContDiff ℝ ∞ φ)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
      (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
          FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H) := by
  obtain ⟨D, hD, h₁⟩ := exists_fixedRowsTwist_jets hB hφ hΘ L
  obtain ⟨C, hC, h₂⟩ := exists_fixedRows_fourier_decay (outer + 2)
  refine ⟨C * D, by positivity, fun b hb hbL H hH p hp ↦ ?_⟩
  obtain ⟨C₃, -, h₃⟩ := exists_fixedRowsAmplitude_bounds hB.outer_pos hB.pos hB.smooth hB.lower
    (F := fun w ↦ fixedRowsTwist κ b φ Θ w.2)
    ((contDiff_fixedRowsTwist hB.pos hb hφ hΘ).comp contDiff_snd)
  refine ⟨(h₃ H hH p hp).1.measurable, fun z ξ ↦ ?_⟩
  have h := h₁ b hbL H hH p hp ξ
  exact h₂ _ D h.smooth (fun y hy ↦ fixedRowsTest_eq_zero hB.outer_pos _ p H ξ hy) h.bound z

/-- The localized amplitudes, with a constant which may depend on the metric. -/
theorem exists_fixedRowsTwist_sym (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (hb : ContDiff ℝ ∞ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsSym C H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
        (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H) :=
  exists_fixedRowsSym hB.outer_pos hB.pos hB.le_one hB.smooth hB.lower hB.one_le hB.upper ha₀ ha hb₁
    (F := fun w ↦ fixedRowsTwist κ b φ Θ w.2)
    ((contDiff_fixedRowsTwist hB.pos hb hφ hΘ).comp contDiff_snd)
    fun _ hw ↦ hφs _ (left_ne_zero_of_mul hw)

/-- Appendix B.4: the ratio of the smooth metric in the unit direction may be replaced by the root
of a close metric in the direction of the bracket. -/
theorem exists_fixedRowsTwist_sub_amp (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space,
        (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) →
        ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ (A : Space → Space →L[ℝ] Space) (ε : ℝ),
          FixedRowsJets L A → (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) →
          FixedRowsJets ε (fun y ↦ A y - b (p, y)) → ∀ z ξ,
            ‖𝓕 (fun y ↦ fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
              ((fixedRowsRoot κ A (fixedRowsDirection ξ) y -
                fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y : ℝ) : ℂ)) z‖ ≤
                  C * (ε + H) * (J z ^ (8 : ℕ))⁻¹ := by
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  obtain ⟨D, hD, h₁⟩ := exists_fixedRowsTwist_jets hB hφ hΘ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsRoot_sub_jets hκ L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_fixedRows_fourier_decay (outer + 2)
  let c₁ := a₀ / Real.sqrt β
  have hc₁ : 0 < c₁ := div_pos ha₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hB.one_le))
  let M := 1 + 1 / c₁ ^ 2
  have hM : 0 ≤ M := by positivity
  refine ⟨C₃ * (2 ^ 8 * D * (C₂ * M)), by positivity,
    fun b hbL hbκ H hH p hp A ε hA hAκ hε z ξ ↦ ?_⟩
  have hε₀ := hε.nonneg
  have hH₀ := hH.1.le
  have hz := fixedRows_inv_nonneg z 8
  by_cases hξ : c₁ ≤ H * J ξ
  swap
  · have e : (fun y ↦ fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
        ((fixedRowsRoot κ A (fixedRowsDirection ξ) y -
          fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y : ℝ) : ℂ)) = fun _ ↦ 0 :=
      funext fun y ↦ by
        rw [fixedRowsTest_eq_zero_of_low hB ha₀ ha hb₁ (F := fixedRowsTwist κ b φ Θ)
          (fun x hx ↦ hφs x (left_ne_zero_of_mul hx)) hp hH₀ hξ, zero_mul]
    rw [e, Real.fourier_eq]
    simp only [smul_zero, integral_zero, norm_zero]
    positivity
  by_cases hξ₀ : ξ = 0
  · have e : (fun y ↦ fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
        ((fixedRowsRoot κ A (fixedRowsDirection ξ) y -
          fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y : ℝ) : ℂ)) = fun _ ↦ 0 :=
      funext fun y ↦ by
        rw [fixedRowsTest_apply, fixedRowsLow_eq_zero (by rw [hξ₀, norm_zero]; exact zero_lt_one),
          zero_pow two_ne_zero, zero_mul, Complex.ofReal_zero, zero_mul]
    rw [e, Real.fourier_eq]
    simp only [smul_zero, integral_zero, norm_zero]
    positivity
  have hd := h₂ A (fun y ↦ b (p, y)) hA (hbL p hp) ε hε (fixedRowsDirection ξ) (‖ξ‖⁻¹ • ξ)
    (norm_fixedRowsDirection_le ξ) (fixedRows_unit_le ξ)
    (fun y ↦ le_vanishCloseQuad_of_le (by linarith) (norm_fixedRowsDirection_le ξ) (hAκ y _))
    fun y ↦ le_vanishCloseQuad_of_le (by linarith) (fixedRows_unit_le ξ) (hbκ p hp y _)
  have hdir : ‖fixedRowsDirection ξ - ‖ξ‖⁻¹ • ξ‖ ≤ 1 / c₁ ^ 2 * H := by
    refine (norm_fixedRowsDirection_sub_unit_le hξ₀).trans ?_
    have h₄ : c₁ ≤ H * Λ ξ := hξ.trans
      (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency ξ) hH₀)
    have h₅ := fixedRows_bracket_pos ξ
    have h₆ : (Λ ξ)⁻¹ ≤ H / c₁ := by
      rw [inv_le_iff_one_le_mul₀ h₅, div_mul_eq_mul_div, one_le_div hc₁]
      exact h₄
    calc
      _ ≤ (H / c₁) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr h₅.le) h₆ 2
      _ = 1 / c₁ ^ 2 * H * H := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hH.2
  have hd' : FixedRowsJets (C₂ * M * (ε + H)) fun y ↦ fixedRowsRoot κ A (fixedRowsDirection ξ) y -
      fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y := by
    refine hd.mono ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have h₇ : 0 ≤ 1 / c₁ ^ 2 := by positivity
    have : M * (ε + H) = ε + H + (1 / c₁ ^ 2 * ε + 1 / c₁ ^ 2 * H) := by ring
    rw [this]
    have := mul_nonneg h₇ hε₀
    linarith
  have hp' := (h₁ b hbL H hH p hp ξ).mul (hd'.clm Complex.ofRealCLM norm_fixedRows_ofRealCLM_le)
  rw [one_mul] at hp'
  refine (h₃ _ _ hp'.smooth (fun y hy ↦ ?_) hp'.bound z).trans_eq ?_
  · rw [fixedRowsTest_eq_zero hB.outer_pos _ p H ξ hy, zero_mul]
  · ring

end NLW

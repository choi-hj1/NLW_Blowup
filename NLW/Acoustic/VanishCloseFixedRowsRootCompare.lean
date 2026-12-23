module

public import NLW.Acoustic.VanishCloseFixedRowsRootSymbol

import NLW.Acoustic.VanishCloseFixedRowsFrequency
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Acoustic.VanishCloseFixedRowsRootSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A localized symbol applied to the metric root

Lemma 8.8. On one time slice, a localized symbol `φ Θ(s)` applied to the metric root of `f` is the
symbol `φ Θ(s) s` applied to `Λ f`, where `s` is the ratio of a smooth metric close to the actual
one. The error is bounded by the norm of `f`, by the distance of the metrics, and by the scale. The
constant in front of the distance does not depend on the smooth metric beyond the bound of its
derivatives.

* `exists_fixedRows_metricRoot_compare`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The algebra of the comparison, for four amplitudes related on the Fourier side. -/
private theorem compare_of_parts {q s r₀ δ r₁ : Space → Space → ℂ} {C₀ C₁ C₂ C₃ e₂ : ℝ}
    (hq : FixedRowsAmp C₀ q) (hs : FixedRowsAmp C₁ s) (hr : FixedRowsAmp C₂ r₀) (hδ : FixedRowsAmp C₃ δ)
    (hr₁ : ∀ z ξ, r₁ z ξ = r₀ z ξ + δ z ξ - q z ξ) {X Z P : Space → ℂ} (hX : Measurable X)
    (hZ : Measurable Z) {D a' e₁ : ℝ} (hD : ∀ x, ‖X x‖ ≤ D) (hX₂ : FixedRowsLe X a')
    (hE : FixedRowsLe (fun x ↦ Z x - (X x + weylFourierOp volume s X x)) e₁)
    (hP : ∀ x, P x = weylFourierOp volume r₁ X x)
    (hG : FixedRowsLe (fun x ↦ weylFourierOp volume q (weylFourierOp volume s X) x - P x) e₂) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q Z x - weylFourierOp volume r₀ X x)
      (fixedRowsMass * C₀ * e₁ + e₂ + fixedRowsMass * C₃ * a') := by
  have hSm : Measurable (weylFourierOp volume s X) := measurable_fixedRows_op hs.measurable hX
  have hS := (hs.op_le hX hX₂).2
  have hEm : Measurable fun x ↦ Z x - (X x + weylFourierOp volume s X x) := hZ.sub (hX.add hSm)
  have h₁ := hq.op_add hEm (hX.add hSm) hE (hX₂.add hS)
  have h₂ := hq.op_add hX hSm hX₂ hS
  have e : (fun x ↦ Z x - (X x + weylFourierOp volume s X x) + (X + weylFourierOp volume s X) x) = Z :=
    funext fun x ↦ sub_add_cancel _ _
  rw [e] at h₁
  have hP' (x : Space) : P x = weylFourierOp volume r₀ X x + weylFourierOp volume δ X x -
      weylFourierOp volume q X x := by
    have h₃ : r₁ = fun z ξ ↦ (fun z ξ ↦ r₀ z ξ + δ z ξ) z ξ - q z ξ :=
      funext fun z ↦ funext fun ξ ↦ hr₁ z ξ
    have hrδ : FixedRowsAmp (C₂ + C₃) fun z ξ ↦ r₀ z ξ + δ z ξ :=
      ⟨hr.measurable.add hδ.measurable, fun z ξ ↦ (norm_add_le _ _).trans
        ((add_le_add (hr.norm_le z ξ) (hδ.norm_le z ξ)).trans_eq (add_mul _ _ _).symm)⟩
    rw [hP, h₃, fixedRows_op_amp_sub hrδ hq hX hD, fixedRows_op_amp_add hr hδ hX hD]
  refine (((hq.op_le hEm hE).2.add hG).add (hδ.op_le hX hX₂).2).congr ?_
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  have hx₂' : weylFourierOp volume q (X + weylFourierOp volume s X) x =
      weylFourierOp volume q X x + weylFourierOp volume q (weylFourierOp volume s X) x := hx₂
  rw [hx₁, hx₂', hP']
  ring

variable {outer κ β a₀ a b₁ : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {Θ : ℝ → ℝ}

/-- Lemma 8.8: a localized symbol applied to the metric root, on one slice. -/
theorem exists_fixedRows_metricRoot_compare (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (r L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
        (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
          ∀ (A : Space → Space →L[ℝ] Space) (ε : ℝ), ContDiff ℝ ∞ A → FixedRowsJets L A →
          (∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) →
          (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) → FixedRowsJets ε (fun y ↦ A y - b (p, y)) →
          ∀ g : Fin 3 → Fin 3 → Space → ℝ,
          (∀ i j y, g i j y = A y (EuclideanSpace.single j 1) i) →
          ∀ (f : Space → ℂ) (D c c' : ℝ), Measurable f → (∀ x, J x * ‖f x‖ ≤ D) → FixedRowsLe f c →
          FixedRowsLe (fun x ↦ (Λ x : ℂ) * f x) c' →
          Measurable (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift g) f) →
          FixedRowsLe (fun x ↦ weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H)
              (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift g) f) x -
            weylFourierOp volume
              (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ Θ t * t) p H)
              (fun x ↦ (Λ x : ℂ) * f x) x) (C * c + (C * ε + C' * H) * c') := by
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  have hΘ' (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ (fun t ↦ Θ t * t) t := (hΘ t ht).mul contDiffAt_id
  obtain ⟨C₀, hC₀, h₀⟩ := exists_fixedRowsTwist_amp hB hφ hΘ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsTwist_amp hB hφ hΘ' L
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRowsRootShift_bounds hκ hκ₁ r L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_fixedRowsTwist_sub_amp hB ha₀ ha hb₁ hφ hφs hΘ L
  have hm := fixedRowsMass_nonneg
  have hπ := Real.pi_pos
  have hc₁ : 0 < a₀ / Real.sqrt β := div_pos ha₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hB.one_le))
  refine ⟨fixedRowsMass * C₀ * (fixedRowsMass * (Real.pi * C₁)) + fixedRowsMass * C₃, by positivity,
    fun b hb hbL hbκ ↦ ?_⟩
  obtain ⟨C₄, hC₄, h₄⟩ := exists_fixedRowsTwist_sym hB ha₀ ha hb₁ hφ hφs hΘ hb
  refine ⟨fixedRowsMass * (C₄ * C₁ * (1 + 1 / (a₀ / Real.sqrt β))) * fixedRowsMass + fixedRowsMass * C₃,
    by positivity, fun H hH p hp A ε hA hAL hAr hAκ hAε g hg f D c c' hf hD hfc hfc' hZ ↦ ?_⟩
  obtain ⟨hs, hsl⟩ := h₁ A hAL hAr hAκ
  have hq := h₀ b hb hbL H hH p hp
  have hr := h₂ b hb hbL H hH p hp
  have hε := hAε.nonneg
  have hδ : FixedRowsAmp (C₃ * (ε + H)) (fixedRowsRootDefect hB.outer_pos κ B b φ Θ A p H) :=
    ⟨measurable_fixedRowsRootDefect hB.outer_pos hκ hB.smooth.continuous hb hφ hΘ hA.continuous p H,
      h₃ b hbL hbκ H hH p hp A ε hAL hAκ hAε⟩
  have hXm : Measurable fun x ↦ (Λ x : ℂ) * f x := measurable_fixedRows_bracketC.mul hf
  have hXb (x : Space) : ‖(Λ x : ℂ) * f x‖ ≤ 2 * Real.pi * D := by
    rw [norm_mul, norm_fixedRows_bracket]
    refine (mul_le_mul_of_nonneg_right (fixedRows_bracket_le_two_pi x) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD x) Real.two_pi_pos.le
  have hG := (h₄ H hH p hp).op_order_zero hH.1.le hc₁ hs hsl hXm hXb hfc'
  have h := compare_of_parts hq hs hr hδ (fun z ξ ↦ fixedRowsRootDefect_eq hB hb hφ hΘ hp hH.1.le hA z ξ)
    hXm hZ hXb hfc' (fixedRows_metricRoot_sub_le hκ hκ₁ hg hAκ hs hf hD hfc)
    (fun x ↦ fixedRows_product_root hB hb hφ hΘ hp hH.1.le hA hκ₁ hAr hq hs hXm hXb x) hG
  refine h.mono (le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hm hC₃)) hfc.nonneg) (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity) :
        fixedRowsMass * C₃ ≤ _) hε) le_rfl) hfc'.nonneg)))
  ring

end NLW

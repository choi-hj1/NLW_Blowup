module

public import NLW.Acoustic.VanishCloseFixedRowsGenerator
public import NLW.Acoustic.VanishCloseFixedRowsWeight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The rows of the covariance at one time

Lemmas 8.8 and 8.9. At one time, the real pairing of `T U + 2 Q v - L U` with `U` is bounded by the
size of the scale plus the distance of the actual metric from the smooth one, times the norms of the
pair and of the saturated velocity. Here `Q`, `T` and `L` quantize the weight, its fast derivative
and the slot symbol of the smooth metric, and `v` is the actual rate of the pair.

* `exists_fixedRowsBounded`: uniform bounds of the amplitudes.
* `exists_fixedRows_time_bound`: the bound at one time.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "R[" H "]" => fun x : Space ↦ carrierR H (adjointAngularFrequency x)

variable {outer κ β a₀ a b₁ : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ}

/-- The amplitudes of the symbols of the weight are bounded uniformly in the phase and the scale. -/
theorem exists_fixedRowsBounded (hB : FixedRowsFrame outer κ β B) (hs : FixedRowsSmooth κ B b φ) :
    ∃ C : ℝ, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsBounded hB.outer_pos C κ B b φ p H := by
  have h {F : ℕ → WeylTestAmbient → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ 2, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
        FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B (F n) p H) := by
    choose C hC hb using fun n ↦ exists_fixedRowsAmplitude_bounds hB.outer_pos hB.pos hB.smooth
      hB.lower (F := fun w ↦ F n w.2) ((hF n).comp contDiff_snd)
    refine ⟨∑ n ∈ Finset.range 3, C n, Finset.sum_nonneg fun n _ ↦ hC n, fun n hn H hH p hp ↦ ?_⟩
    exact (hb n H hH p hp).1.mono (Finset.single_le_sum (fun n _ ↦ hC n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  obtain ⟨C₁, hC₁, h₁⟩ := h hs.ratio
  obtain ⟨C₂, hC₂, h₂⟩ := h hs.freq
  obtain ⟨C₃, hC₃, h₃⟩ := h hs.inverse
  exact ⟨C₁ + C₂ + C₃, fun H hH p hp ↦
    ⟨fun n hn ↦ (h₁ n hn H hH p hp).mono (by linarith), fun n hn ↦
      (h₂ n hn H hH p hp).mono (by linarith), fun n hn ↦
      (h₃ n (hn.trans one_le_two) H hH p hp).mono (by linarith)⟩⟩

/-- Lemmas 8.8 and 8.9: the rows at one time. The constant `K` depends on the smooth metric; the
constant of the metric defect depends only on `C₀`, `M₀`, `κ` and the slot bound `b₁`. -/
theorem exists_fixedRows_time_bound (hB : FixedRowsFrame outer κ β B) {Cp : ℝ}
    (hb : FixedRowsSmoothMetric κ Cp b) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hab : a ≤ b₁) (hb₁ : b₁ < 1)
    (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) {η D₀ V₁ M₀ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hηc : 4 * η ≤ a₀ / Real.sqrt β) (hD₀ : 0 ≤ D₀) (hV₁ : 0 ≤ V₁)
    (hM₀ : 0 ≤ M₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ {C₀ : ℝ},
      (∀ n ≤ 1, FixedRowsAmp C₀ (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H)) →
      ∀ {k : Space → Space → ℂ} {q : Fin 3 → Fin 3 → Space → ℂ}, FixedRowsDrift D₀ k →
      (∀ z ξ, conj (k (-z) ξ) = -k z ξ) → ∀ {ε V₀ : ℝ}, ε ≤ 1 → |V₀| ≤ V₁ →
      (∀ i j, FixedRowsAmp ε fun z _ ↦ q i j z - fixedRowsPotential b p i j z) →
      ∀ {M : CMat}, M.IsHermitian → (∀ i j, ‖M i j‖ ≤ M₀) → ∀ (M' : CMat) {u Y : Space → ℂ},
      Measurable u → Measurable Y → ∀ {A a₂ : ℝ}, (∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ A) →
      (∀ x, J x ^ 4 * ‖Y x‖ ≤ A) → FixedRowsLe (fun x ↦ (R[H] x : ℂ) * Y x) a₂ →
      ∀ {U v : Pair}, (∀ i, U i =ᵐ[volume] fixedRowsField H η u Y i) →
        (∀ i, v i =ᵐ[volume] fixedRowsRate H η V₀ k q u Y i) →
        let ho := hB.outer_pos
        |(inner ℂ U (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M') U +
            slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v -
            slotCovMatrixOp (fun i j ↦ fixedRowsWeightEntry ho κ B b φ p H M' i j +
              fixedRowsRowEntry ho κ B b φ p H M V₀ i j +
              fixedRowsColEntry ho κ B b φ p H M V₀ i j) U)).re +
          (inner ℂ U (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v)).re| ≤
          2 * (((K * H + 4 * M₀ * (fixedRowsDefect (b₁ / (1 - b₁) / Real.sqrt κ) * (C₀ * ε))) *
            (‖U‖ + a₂) + K * H * ‖U‖) * ‖U‖) := by
  have ha' := ha₀.trans_le ha
  have hc₂ : 0 ≤ b₁ / (1 - b₁) / Real.sqrt κ :=
    div_nonneg (div_nonneg (ha'.le.trans hab) (by linarith)) (Real.sqrt_nonneg _)
  obtain ⟨C, C₁, hC, hC₁, hw⟩ := exists_fixedRowsWeight hB hb ha₀ ha hab hb₁ hφ hφs
  obtain ⟨C₂, hbd⟩ := exists_fixedRowsBounded hB
    (fixedRowsSmooth hB.pos hB.smooth hb.smooth ha' hb₁ hφ hφs)
  obtain ⟨K, hK, hmain⟩ := exists_fixedRows_pairing hη hη₁ hηc hc₂ hC hC₁ hD₀ hV₁ hM₀
  refine ⟨K, hK, ?_⟩
  intro H hH p hp C₀ hC₀ k q hk hks ε V₀ hε hV₀ hq M hM hMb M' u Y hu hY A a₂ hdu hdY hR U v hU hv ho
  have hn (i : Fin 2) : FixedRowsLe (fixedRowsField H η u Y i) ‖U‖ :=
    ((fixedRowsLe_coe (U i)).congr (hU i)).mono (PiLp.norm_apply_le U i)
  have h₁ : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) ‖U‖ := hn 0
  have h := hmain hH.1 hH.2 (hw H hH p hp hC₀) hk hks hε hV₀ hq hM hMb hu hY hdu hdY h₁ hR hn
  rw [re_inner_fixedRows_remainder (hbd H hH p hp) hM M' V₀ hU hv, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left h zero_le_two

end NLW

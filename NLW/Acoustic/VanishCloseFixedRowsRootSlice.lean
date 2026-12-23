module

public import NLW.Acoustic.VanishCloseFixedRowsRoot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric root on one time slice

Appendix B.4. The Weyl action of the metric root on a function `f` of the frequency is `Λ f` plus
the action on `Λ f` of the root of order zero, minus one, up to an error bounded by the norm of `f`
without the bracket.

* `graphMetricRootShift_eq_fixedRows`: the Fourier coefficients away from the zero shift.
* `fixedRows_metricRoot_sub_le`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

variable {κ C : ℝ} {A : Space → Space →L[ℝ] Space} {b : Fin 3 → Fin 3 → Space → ℝ}

/-- Away from the zero shift the Fourier coefficients of the metric root are the bracket times those of
the root of order zero. -/
theorem graphMetricRootShift_eq_fixedRows (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hb : ∀ i j y, b i j y = A y (EuclideanSpace.single j 1) i)
    (hA : ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) {z : Space} (hz : z ≠ 0) (ξ : Space) :
    graphMetricRootShift b z ξ = (Λ ξ : ℂ) * fixedRowsRootShift κ A z ξ := by
  have h₁ : graphMetricRootShift b z ξ =
      𝓕 (fun y ↦ ((graphMetricRoot b y ξ - graphMetricExteriorRoot ξ : ℝ) : ℂ)) z := by
    rw [graphMetricRootShift, compactWeylShiftAmplitude]
    exact ite_eq_right hz
  rw [h₁, fixedRowsRootShift, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [graphMetricRoot_eq_fixedRows hκ hκ₁ (fun i j ↦ hb i j y) (hA y), graphMetricExteriorRoot_eq_bracket,
    Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem graphMetricRootShift_zero (ξ : Space) : graphMetricRootShift b 0 ξ = (Λ ξ : ℂ) := by
  rw [graphMetricRootShift, compactWeylShiftAmplitude, ← graphMetricExteriorRoot_eq_bracket]
  exact ite_eq_left rfl

theorem norm_fixedRows_bracket (x : Space) : ‖(Λ x : ℂ)‖ = Λ x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fixedRows_bracket_pos x).le]

theorem measurable_fixedRows_bracketC : Measurable fun x : Space ↦ (Λ x : ℂ) :=
  Complex.measurable_ofReal.comp measurable_fixedRows_bracket

section Kernels

variable {q : Space → Space → ℂ} {f : Space → ℂ} {B : ℝ}

/-- The kernel of the metric root, with the bracket at the middle of the shift. -/
private def rootKernel (q : Space → Space → ℂ) (f : Space → ℂ) (x z : Space) : ℂ :=
  (Λ (x - (1 / 2 : ℝ) • z) : ℂ) * q z (x - (1 / 2 : ℝ) • z) * f (x - z)

/-- The kernel with the bracket at the input. -/
private def rootKernel' (q : Space → Space → ℂ) (f : Space → ℂ) (x z : Space) : ℂ :=
  q z (x - (1 / 2 : ℝ) • z) * ((Λ (x - z) : ℂ) * f (x - z))

private theorem measurable_rootKernel (hq : FixedRowsAmp C q) (hfm : Measurable f) :
    Measurable (uncurry (rootKernel q f)) ∧ Measurable (uncurry (rootKernel' q f)) := by
  have hmid : Measurable fun w : Space × Space ↦ w.1 - (1 / 2 : ℝ) • w.2 := by fun_prop
  have hq' : Measurable fun w : Space × Space ↦ q w.2 (w.1 - (1 / 2 : ℝ) • w.2) :=
    hq.measurable.comp (measurable_snd.prodMk hmid)
  exact ⟨((measurable_fixedRows_bracketC.comp hmid).mul hq').mul
      (hfm.comp (measurable_fst.sub measurable_snd)),
    hq'.mul ((measurable_fixedRows_bracketC.mul hfm).comp (measurable_fst.sub measurable_snd))⟩

private theorem integrable_rootKernel (hq : FixedRowsAmp C q) (hfm : Measurable f)
    (hB : ∀ x, J x * ‖f x‖ ≤ B) (x : Space) : Integrable (rootKernel q f x) := by
  have hC := hq.nonneg
  have hπ := Real.pi_pos
  have hB₀ : 0 ≤ B := (mul_nonneg (japaneseBracket_pos 0).le (norm_nonneg _)).trans (hB 0)
  refine (integrable_fixedRows_weight.const_mul (4 * Real.pi * C * B)).mono'
    ((measurable_rootKernel hq hfm).1.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h₁ : Λ (x - (1 / 2 : ℝ) • z) ≤ 4 * Real.pi * (J z * J (x - z)) :=
    (fixedRows_bracket_le_two_pi _).trans (by
      have := mul_le_mul_of_nonneg_left (fixedRows_bracket_mid_le x z) Real.two_pi_pos.le
      linarith)
  change ‖(Λ (x - (1 / 2 : ℝ) • z) : ℂ) * _ * _‖ ≤ _
  rw [norm_mul, norm_mul, norm_fixedRows_bracket]
  have hz := japaneseBracket_pos z
  have hxz := japaneseBracket_pos (x - z)
  calc
    _ ≤ 4 * Real.pi * (J z * J (x - z)) * (C * (J z ^ (8 : ℕ))⁻¹) * ‖f (x - z)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ (hq.norm_le _ _) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    _ = 4 * Real.pi * C * (J (x - z) * ‖f (x - z)‖) * (J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) := by ring
    _ ≤ 4 * Real.pi * C * B * (J z ^ (4 : ℕ))⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (by positivity))
        (fixedRows_weight_le (by norm_num)) (by positivity) (by positivity)

private theorem integrable_rootKernel' (hq : FixedRowsAmp C q) (hfm : Measurable f)
    (hB : ∀ x, J x * ‖f x‖ ≤ B) (x : Space) : Integrable (rootKernel' q f x) := by
  have hC := hq.nonneg
  have hπ := Real.pi_pos
  have hB₀ : 0 ≤ B := (mul_nonneg (japaneseBracket_pos 0).le (norm_nonneg _)).trans (hB 0)
  refine (integrable_fixedRows_weight.const_mul (C * (2 * Real.pi * B))).mono'
    ((measurable_rootKernel hq hfm).2.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  change ‖_ * ((Λ (x - z) : ℂ) * f (x - z))‖ ≤ _
  rw [norm_mul, norm_mul, norm_fixedRows_bracket]
  have h₁ : Λ (x - z) * ‖f (x - z)‖ ≤ 2 * Real.pi * B :=
    (mul_le_mul_of_nonneg_right (fixedRows_bracket_le_two_pi _) (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB _) Real.two_pi_pos.le)
  calc
    _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (2 * Real.pi * B) := mul_le_mul (hq.norm_le _ _) h₁
      (mul_nonneg (fixedRows_bracket_pos _).le (norm_nonneg _)) (mul_nonneg hC (fixedRows_inv_nonneg z 8))
    _ = C * (2 * Real.pi * B) * (J z ^ 0 * (J z ^ (8 : ℕ))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fixedRows_weight_le (by norm_num)) (by positivity)

private theorem norm_rootKernel_sub_le (hq : FixedRowsAmp C q) (x z : Space) :
    ‖rootKernel q f x z - rootKernel' q f x z‖ ≤
      Real.pi * C * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ := by
  have hC := hq.nonneg
  have hπ := Real.pi_pos
  have e : rootKernel q f x z - rootKernel' q f x z = q z (x - (1 / 2 : ℝ) • z) *
      ((Λ (x - (1 / 2 : ℝ) • z) - Λ (x - z) : ℝ) : ℂ) * f (x - z) := by
    rw [rootKernel, rootKernel']
    push_cast
    ring
  have h₁ : |Λ (x - (1 / 2 : ℝ) • z) - Λ (x - z)| ≤ Real.pi * J z := by
    have h := abs_fixedRows_bracket_sub_le (x - (1 / 2 : ℝ) • z) (x - z)
    have e : x - (1 / 2 : ℝ) • z - (x - z) = (1 / 2 : ℝ) • z := by module
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    have := mul_le_mul_of_nonneg_left (norm_le_japaneseBracket z) hπ.le
    linarith
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (Real.pi * J z) :=
      mul_le_mul (hq.norm_le _ _) h₁ (abs_nonneg _) (mul_nonneg hC (fixedRows_inv_nonneg z 8))
    _ = Real.pi * C * (J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fixedRows_weight_le (by norm_num)) (by positivity)

end Kernels

/-- The atom at the zero shift gives the bracket. -/
private theorem metricRoot_eq_kernel (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hb : ∀ i j y, b i j y = A y (EuclideanSpace.single j 1) i)
    (hA : ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) {f : Space → ℂ} {x : Space}
    (hi : Integrable (rootKernel (fixedRowsRootShift κ A) f x)) :
    weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift b) f x =
      (Λ x : ℂ) * f x + ∫ z, rootKernel (fixedRowsRootShift κ A) f x z := by
  have hae : (fun z : Space ↦ graphMetricRootShift b z (x - (1 / 2 : ℝ) • z) * f (x - z))
      =ᵐ[volume] rootKernel (fixedRowsRootShift κ A) f x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space))] with z hz
    rw [graphMetricRootShift_eq_fixedRows hκ hκ₁ hb hA hz, rootKernel]
  unfold weylFourierOp
  rw [integral_add_measure (hi.congr hae.symm) (integrable_dirac eNorm_lt_top), integral_dirac,
    integral_congr_ae hae, graphMetricRootShift_zero, smul_zero, sub_zero, add_comm]

/-- Appendix B.4: the Weyl action of the metric root is the bracket followed by the root of order
zero, up to an error of order zero. -/
theorem fixedRows_metricRoot_sub_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hb : ∀ i j y, b i j y = A y (EuclideanSpace.single j 1) i)
    (hA : ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) (hq : FixedRowsAmp C (fixedRowsRootShift κ A))
    {f : Space → ℂ} (hfm : Measurable f) {B a : ℝ} (hB : ∀ x, J x * ‖f x‖ ≤ B) (hf : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift b) f x -
      ((Λ x : ℂ) * f x + weylFourierOp volume (fixedRowsRootShift κ A) (fun y ↦ (Λ y : ℂ) * f y) x))
      (fixedRowsMass * (Real.pi * C) * a) := by
  obtain ⟨hm₁, hm₂⟩ := measurable_rootKernel hq hfm
  refine (fixedRows_kernel (K := fun x z ↦ rootKernel (fixedRowsRootShift κ A) f x z -
    rootKernel' (fixedRowsRootShift κ A) f x z) (hm₁.sub hm₂) hf
    (mul_nonneg Real.pi_pos.le hq.nonneg) (norm_rootKernel_sub_le hq)).2.congr
      (.of_forall fun x ↦ ?_)
  dsimp only
  rw [metricRoot_eq_kernel hκ hκ₁ hb hA (integrable_rootKernel hq hfm hB x),
    integral_sub (integrable_rootKernel hq hfm hB x) (integrable_rootKernel' hq hfm hB x),
    add_sub_add_left_eq_sub]
  rfl

end NLW

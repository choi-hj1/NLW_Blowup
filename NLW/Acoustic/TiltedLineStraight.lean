module

public import NLW.Acoustic.OutwardFoliationSource
import all NLW.Acoustic.GraphCarrierDilationApproximation
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changes of variables on the time line

The continuation in the proof of Theorem 3(ii). The symmetric system is solved on spheres; a
foliation by tilted graphs is brought to spheres by a change of variables of the cylinder over a
ball. This module contains the notion of such a change of variables and its two basic consequences:
derivatives of a composition are bounded by the derivatives of the function at the image point, and
the image of the volume on the cylinder is bounded by a multiple of the volume.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

local instance tiltedLineStraight_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

/-- A Fréchet derivative is bounded by the Cartesian words of the same order. -/
theorem norm_iteratedFDeriv_le_outwardFoliation_words {g : ST → ℝ}
    (hg : ContDiff ℝ ∞ g) (j : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ j g z‖ ≤ ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j *
      ((4 : ℝ) ^ j * ∑ w ∈ outwardFoliationWords j, |D w g z|) := by
  refine (carrier_multilinear_norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hp (p : Fin j → Fin 4) :
      ‖iteratedFDeriv ℝ j g z (fun l ↦ spacetimeBasisDirection (p l))‖ ≤
        ∑ w ∈ outwardFoliationWords j, |D w g z| := by
    have hw := timeLineOutwardContWordDeriv_eq_iteratedFDeriv isOpen_univ
      (n := j) ((hg.of_le (by exact_mod_cast le_top)).contDiffOn) (List.ofFn p)
      (List.length_ofFn).le z (mem_univ z)
    have he : iteratedFDeriv ℝ j g z (fun l ↦ spacetimeBasisDirection (p l)) =
        D (List.ofFn p) g z := by
      rw [hw]
      have key : ∀ (m : ℕ) (hm : m = j), iteratedFDeriv ℝ j g z
          (fun l ↦ spacetimeBasisDirection (p l)) = iteratedFDeriv ℝ m g z
            (fun l ↦ spacetimeBasisDirection (p (Fin.cast hm l))) := by
        rintro m rfl
        rfl
      rw [key _ (List.length_ofFn (f := p))]
      refine congrArg _ (funext fun l ↦ ?_)
      rw [List.get_eq_getElem, List.getElem_ofFn]
      rfl
    rw [he, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun w ↦ |D w g z|) (fun _ _ ↦ abs_nonneg _)
      (mem_outwardFoliationWords.mpr (List.length_ofFn).le)
  refine (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ hp p).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- A smooth change of variables `Φ` of the time line and the space, with
inverse `Ψ`, preserving the cylinder over the ball of radius `R`; on this
cylinder every derivative of positive order of `Φ` and of `Ψ` is bounded. -/
structure TiltedLineStraightening (R : ℝ) (Φ Ψ : ST → ST) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  smooth_symm : ContDiff ℝ ∞ Ψ
  left_inv : ∀ z, Ψ (Φ z) = z
  right_inv : ∀ z, Φ (Ψ z) = z
  maps : MapsTo Φ (Ω[R]) (Ω[R])
  maps_symm : MapsTo Ψ (Ω[R]) (Ω[R])
  bounds : ∀ j, 1 ≤ j → ∃ M, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j Φ z‖ ≤ M
  bounds_symm : ∀ j, 1 ≤ j → ∃ M, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j Ψ z‖ ≤ M

namespace TiltedLineStraightening

variable {R : ℝ} {Φ Ψ : ST → ST}

theorem symm (h : TiltedLineStraightening R Φ Ψ) : TiltedLineStraightening R Ψ Φ :=
  ⟨h.smooth_symm, h.smooth, h.right_inv, h.left_inv, h.maps_symm, h.maps, h.bounds_symm, h.bounds⟩

/-- The derivatives of positive order at most `n` have a common bound. -/
theorem exists_bound (h : TiltedLineStraightening R Φ Ψ) (n : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j Φ z‖ ≤ M := by
  have hb (j : ℕ) : ∃ M, 1 ≤ j → ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j Φ z‖ ≤ M := by
    by_cases hj : 1 ≤ j
    · exact (h.bounds j hj).imp fun M hM _ ↦ hM
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose M hM using hb
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |M j|, le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun j hj hjn z hz ↦ ?_⟩
  have h₁ : |M j| ≤ ∑ j ∈ Finset.range (n + 1), |M j| :=
    Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  linarith [hM j hj z hz, le_abs_self (M j)]

/-- Theorem 3(ii): the derivatives of a composition with a change of variables are bounded by the
derivatives of the function at the image point. -/
theorem exists_word_comp_bound (h : TiltedLineStraightening R Φ Ψ) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ g : ST → ℝ, ContDiff ℝ ∞ g → ∀ z ∈ Ω[R], ∀ v : List (Fin 4),
      v.length ≤ n → |D v (g ∘ Φ) z| ≤ K * ∑ w ∈ outwardFoliationWords n, |D w g (Φ z)| := by
  obtain ⟨M, hM1, hM⟩ := h.exists_bound n
  let B : ℝ := max 1 ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨n.factorial * (B ^ n * 4 ^ n) * M ^ n, by positivity, fun g hg z hz v hv ↦ ?_⟩
  set S := ∑ w ∈ outwardFoliationWords n, |D w g (Φ z)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : ContDiff ℝ ∞ (g ∘ Φ) := hg.comp h.smooth
  have h₁ := norm_timeLineOutwardContWordDeriv_le isOpen_univ (n := v.length)
    ((hc.of_le (by exact_mod_cast le_top)).contDiffOn) v le_rfl (mem_univ z)
  have h₂ := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := v.length) hg h.smooth
    (by exact_mod_cast le_top) z (C := B ^ n * 4 ^ n * S) («D» := M) (fun i hi ↦ ?_)
    fun i hi hiv ↦ (hM i hi (hiv.trans hv) z hz).trans (le_self_pow₀ hM1 (by omega))
  · rw [← Real.norm_eq_abs]
    refine h₁.trans (h₂.trans ?_)
    calc (v.length.factorial : ℝ) * (B ^ n * 4 ^ n * S) * M ^ v.length ≤
          n.factorial * (B ^ n * 4 ^ n * S) * M ^ n := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (pow_le_pow_right₀ hM1 hv) (by positivity) (by positivity)
          exact_mod_cast Nat.factorial_le hv
      _ = _ := by ring
  · refine (norm_iteratedFDeriv_le_outwardFoliation_words hg i (Φ z)).trans ?_
    have hin : i ≤ n := hi.trans hv
    have h₃ : ∑ w ∈ outwardFoliationWords i, |D w g (Φ z)| ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ mem_outwardFoliationWords.mpr
        ((mem_outwardFoliationWords.mp hw).trans hin)) fun _ _ _ ↦ abs_nonneg _
    have h₄ : ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ i ≤ B ^ n :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ hB1 hin)
    have h₅ : (4 : ℝ) ^ i ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hin
    calc _ ≤ B ^ n * (4 ^ n * S) := mul_le_mul h₄ (mul_le_mul h₅ h₃
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (by positivity)
      _ = _ := by ring

private theorem exists_det_bound (M : ℝ) :
    ∃ J : ℝ, ∀ A : ST →L[ℝ] ST, ‖A‖ ≤ M → |A.det| ≤ J := by
  obtain ⟨J, hJ⟩ := (isCompact_closedBall (0 : ST →L[ℝ] ST) M).exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := ST)).continuousOn
  exact ⟨J, fun A hA ↦ hJ A (mem_closedBall_zero_iff.mpr hA)⟩

/-- The image of the volume on the cylinder under a change of variables is
bounded by a multiple of the volume. -/
theorem exists_map_le (h : TiltedLineStraightening R Φ Ψ) :
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ (volume.restrict (Ω[R])).map Φ ≤ J • volume.restrict (Ω[R]) := by
  obtain ⟨M, -, hM⟩ := h.symm.exists_bound 1
  obtain ⟨J, hJ⟩ := exists_det_bound M
  have hΩ : MeasurableSet (Ω[R]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  refine ⟨ENNReal.ofReal J, ENNReal.ofReal_ne_top, Measure.le_iff.mpr fun A hA ↦ ?_⟩
  rw [Measure.map_apply h.smooth.continuous.measurable hA, Measure.restrict_apply
    (h.smooth.continuous.measurable hA), _root_.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have hsub : Φ ⁻¹' A ∩ Ω[R] ⊆ Ψ '' (A ∩ Ω[R]) := fun z hz ↦
    ⟨Φ z, ⟨hz.1, h.maps hz.2⟩, h.left_inv z⟩
  refine (measure_mono hsub).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume
    (hA.inter hΩ) (f' := fderiv ℝ Ψ) fun z _ ↦
      ((h.smooth_symm.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt).trans ?_)
  refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal J) measurable_const fun z hz ↦
    ENNReal.ofReal_le_ofReal (hJ _ ?_)).trans_eq (setLIntegral_const _ _)
  have h₁ := hM 1 le_rfl le_rfl z hz.2
  rwa [norm_iteratedFDeriv_one] at h₁

/-- Composition with a change of variables is bounded on square integrable
functions on the cylinder. -/
theorem exists_eLpNorm_comp_le (h : TiltedLineStraightening R Φ Ψ) :
    ∃ J : ℝ, 0 ≤ J ∧ QuasiMeasurePreserving Φ (volume.restrict (Ω[R])) (volume.restrict (Ω[R])) ∧
      ∀ f : ST → ℝ, MemLp f 2 (volume.restrict (Ω[R])) →
        MemLp (f ∘ Φ) 2 (volume.restrict (Ω[R])) ∧
        eLpNorm (f ∘ Φ) 2 (volume.restrict (Ω[R])) ≤
          ENNReal.ofReal J * eLpNorm f 2 (volume.restrict (Ω[R])) := by
  obtain ⟨J, hJ, hle⟩ := h.exists_map_le
  have hm := h.smooth.continuous.measurable
  have hac : (volume.restrict (Ω[R])).map Φ ≪ volume.restrict (Ω[R]) :=
    (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  have hJ' : (max J 1) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (max_lt hJ.lt_top ENNReal.one_lt_top).ne
  refine ⟨((max J 1) ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg,
    ⟨hm.aemeasurable, hac⟩, fun f hf ↦ ?_⟩
  have hle' : (volume.restrict (Ω[R])).map Φ ≤ max J 1 • volume.restrict (Ω[R]) :=
    hle.trans (Measure.le_iff.mpr fun A _ ↦ by
      simp only [_root_.smul_apply, smul_eq_mul]
      exact mul_le_mul_left (le_max_left _ _) _)
  have hf' : MemLp f 2 ((volume.restrict (Ω[R])).map Φ) :=
    (hf.smul_measure (max_lt hJ.lt_top ENNReal.one_lt_top).ne).mono_measure hle'
  refine ⟨hf'.comp_of_map hm.aemeasurable, ?_⟩
  rw [← eLpNorm_map_measure hf'.aestronglyMeasurable hm.aemeasurable, ENNReal.ofReal_toReal hJ']
  refine (eLpNorm_mono_measure f hle').trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul]
  norm_num [ENNReal.toReal_div]

end TiltedLineStraightening

end NLW

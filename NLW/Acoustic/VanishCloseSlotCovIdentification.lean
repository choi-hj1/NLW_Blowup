module

public import NLW.Acoustic.VanishCloseSlotCovAmplitude
public import NLW.Scalar.FrozenWeylPairings

import all NLW.Scalar.WeylCompactCovector
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen covariance symbol and its Weyl amplitudes

Appendix B.4, (B.19), and Lemma 8.9. The quadratic form of a matrix test `Q` along the positive
system produces the operator products of `Q` with the generator `A` and with its adjoint. Their
principal parts add, together with the fast derivative `Q_θ`, to the quantization of the single
symbol `Q_θ + A^* Q + Q A`. Here this is an identity of Fourier rows, for symbols given by smooth
spatially compact tests: the defect of the two operator products, computed with amplitudes on a
finite shift measure, is the exact row error against the quantization of the evaluated covariance
symbol.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "μw" => slotCovShiftMeasure slotCovWeight

/-- A scalar symbol `a ξ y` with smooth compact spatial slices whose Fourier
amplitude is bounded by a multiple of the density of the shift measure. -/
structure SlotCovTest (a : Space → Space → ℂ) : Prop where
  contDiff : ∀ ξ, ContDiff ℝ ∞ (a ξ)
  hasCompactSupport : ∀ ξ, HasCompactSupport (a ξ)
  measurable : Measurable (Function.uncurry fun z ξ ↦ 𝓕 (a ξ) z)
  bound : ∃ C : ℝ, ∀ z ξ, ‖𝓕 (a ξ) z‖ ≤ C * slotCovWeight z

private theorem slotCov_integrable_weight : Integrable slotCovWeight := by
  have h := isFiniteMeasure_slotCovWeight.measure_univ_lt_top
  refine ⟨measurable_slotCovWeight.aestronglyMeasurable, ?_⟩
  rw [slotCovShiftMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ (slotCovWeight_pos z).le)]
  exact h

/-- The evaluated compact Weyl tests satisfy these conditions. -/
theorem slotCovTest_compactWeylTestWithDirection
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ} {p : P} (hc : 0 < c)
    (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) :
    SlotCovTest (compactWeylTestWithDirection B χ ρ Q p H N) := by
  obtain ⟨C, _, h⟩ := exists_slotCov_test_amplitude_bounds (A := {p}) isCompact_singleton hχc hc
    (fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact hEll) hB hχ subset_rfl hQ hρ hε hlo hhi
  obtain ⟨b, hb, _, _⟩ := h p rfl H hH N hN
  have hs := contDiff_uncurry_slotCov_test (p := p) hB hχ hQ hρ hε hlo hhi hH hN
    fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll y v)
  have he (z ξ : Space) : 𝓕 (compactWeylTestWithDirection B χ ρ Q p H N ξ) z =
      slotCovWeight z • slotCovAmplitude (compactWeylTestWithDirection B χ ρ Q p H N) z ξ :=
    (smul_inv_smul₀ (slotCovWeight_pos z).ne' _).symm
  refine ⟨fun ξ ↦ hs.comp (contDiff_const.prodMk contDiff_id),
    fun ξ ↦ hχc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_evaluated_subset subset_rfl p H N ξ), ?_, C, fun z ξ ↦ ?_⟩
  · simp only [he]
    exact (measurable_slotCovWeight.comp measurable_fst).smul b.measurable
  · rw [he, norm_smul, Real.norm_of_nonneg (slotCovWeight_pos z).le, mul_comm]
    have h₀ := b.norm_le z ξ
    rw [Real.rpow_zero, mul_one, hb] at h₀
    exact mul_le_mul_of_nonneg_right h₀ (slotCovWeight_pos z).le

namespace SlotCovTest

variable {a b : Space → Space → ℂ}

theorem add (ha : SlotCovTest a) (hb : SlotCovTest b) :
    SlotCovTest fun ξ y ↦ a ξ y + b ξ y := by
  have he (z ξ : Space) : 𝓕 (fun y ↦ a ξ y + b ξ y) z = 𝓕 (a ξ) z + 𝓕 (b ξ) z := by
    simp only [Real.fourier_eq, smul_add]
    exact integral_add
      ((Real.fourierIntegral_convergent_iff z).2
        ((ha.contDiff ξ).continuous.integrable_of_hasCompactSupport (ha.hasCompactSupport ξ)))
      ((Real.fourierIntegral_convergent_iff z).2
        ((hb.contDiff ξ).continuous.integrable_of_hasCompactSupport (hb.hasCompactSupport ξ)))
  obtain ⟨C, hC⟩ := ha.bound
  obtain ⟨D, hD⟩ := hb.bound
  refine ⟨fun ξ ↦ (ha.contDiff ξ).add (hb.contDiff ξ),
    fun ξ ↦ (ha.hasCompactSupport ξ).add (hb.hasCompactSupport ξ), ?_, C + D, fun z ξ ↦ ?_⟩
  · simp only [he]
    exact ha.measurable.add hb.measurable
  · rw [he, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC z ξ) (hD z ξ))

theorem fourier_add (ha : SlotCovTest a) (hb : SlotCovTest b) (z ξ : Space) :
    𝓕 (fun y ↦ a ξ y + b ξ y) z = 𝓕 (a ξ) z + 𝓕 (b ξ) z := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add
    ((Real.fourierIntegral_convergent_iff z).2
      ((ha.contDiff ξ).continuous.integrable_of_hasCompactSupport (ha.hasCompactSupport ξ)))
    ((Real.fourierIntegral_convergent_iff z).2
      ((hb.contDiff ξ).continuous.integrable_of_hasCompactSupport (hb.hasCompactSupport ξ)))

/-- The integrand of the Fourier-side action on a bounded measurable input. -/
theorem integrable_action (ha : SlotCovTest a) {u : Space → ℂ} (hu : Measurable u) {D : ℝ}
    (huD : ∀ ξ, ‖u ξ‖ ≤ D) (x : Space) :
    Integrable fun z ↦ 𝓕 (a (x - (1 / 2 : ℝ) • z)) z * u (x - z) := by
  obtain ⟨C, hC⟩ := ha.bound
  have hm : Measurable fun z : Space ↦ (z, x - (1 / 2 : ℝ) • z) := by fun_prop
  refine ((slotCov_integrable_weight.const_mul C).mul_const D).mono'
    ((ha.measurable.comp hm).mul (hu.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hC _ _) (huD _) (norm_nonneg _) ((norm_nonneg _).trans (hC z 0))

/-- The Fourier-side action is additive in the symbol. -/
theorem weylFourierOp_add (ha : SlotCovTest a) (hb : SlotCovTest b) {u : Space → ℂ}
    (hu : Measurable u) {D : ℝ} (huD : ∀ ξ, ‖u ξ‖ ≤ D) (x : Space) :
    weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ a ξ y + b ξ y) z) u x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (a ξ) z) u x +
        weylFourierOp volume (fun z ξ ↦ 𝓕 (b ξ) z) u x := by
  unfold weylFourierOp
  simp only [ha.fourier_add hb, add_mul]
  exact integral_add (ha.integrable_action hu huD x) (hb.integrable_action hu huD x)

/-- The amplitude on the finite shift measure is bounded and measurable. -/
theorem amplitude (ha : SlotCovTest a) :
    Measurable (Function.uncurry (slotCovAmplitude a)) ∧
      ∃ C : ℝ, ∀ z ξ, ‖slotCovAmplitude a z ξ‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.bound
  refine ⟨(measurable_slotCovWeight.inv.comp measurable_fst).smul ha.measurable, C, fun z ξ ↦ ?_⟩
  have hz := slotCovWeight_pos z
  rw [slotCovAmplitude, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le)]
  refine (mul_le_mul_of_nonneg_left (hC z ξ) (inv_nonneg.mpr hz.le)).trans_eq ?_
  rw [mul_comm C, inv_mul_cancel_left₀ hz.ne']

/-- Appendix B.4, (B.19): the principal double-shift action of two amplitudes is the action of the
product symbol. -/
theorem weylPairIntegral_eq (ha : SlotCovTest a) (hb : SlotCovTest b) {u : Space → ℂ}
    (hu : Measurable u) {D : ℝ} (huD : ∀ ξ, ‖u ξ‖ ≤ D) (x : Space) :
    weylPairIntegral μw μw (fun p ξ ↦ slotCovAmplitude a p.1 ξ * slotCovAmplitude b p.2 ξ) u x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ a ξ y * b ξ y) z) u x := by
  obtain ⟨C, hC⟩ := ha.bound
  obtain ⟨C', hC'⟩ := hb.bound
  have he : (fun (p : Space × Space) ξ ↦ slotCovAmplitude a p.1 ξ * slotCovAmplitude b p.2 ξ) =
      fun p ξ ↦ ((slotCovWeight p.1)⁻¹ * (slotCovWeight p.2)⁻¹) •
        (𝓕 (a ξ) p.1 * 𝓕 (b ξ) p.2) := by
    funext p ξ
    exact smul_mul_smul_comm _ _ _ _
  rw [he, weylPairIntegral_slotCovShiftMeasure measurable_slotCovWeight slotCovWeight_pos]
  exact weylPairIntegral_fourier_eq_weylFourierOp_mul ha.contDiff ha.hasCompactSupport
    hb.contDiff hb.hasCompactSupport ha.measurable hb.measurable
    (slotCov_integrable_weight.const_mul C) (slotCov_integrable_weight.const_mul C')
    hC hC' hu huD x

/-- The integrand of the double-shift action is integrable on the finite measures. -/
theorem integrable_pair (ha : SlotCovTest a) (hb : SlotCovTest b) {u : Space → ℂ}
    (hu : Measurable u) {D : ℝ} (huD : ∀ ξ, ‖u ξ‖ ≤ D) (x : Space) :
    Integrable (fun p : Space × Space ↦ slotCovAmplitude a p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      slotCovAmplitude b p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2)))
      (Measure.prod μw μw) := by
  have := isFiniteMeasure_slotCovWeight
  obtain ⟨ham, C, hC⟩ := ha.amplitude
  obtain ⟨hbm, C', hC'⟩ := hb.amplitude
  have h₁ : Measurable fun p : Space × Space ↦ (p.1, x - (1 / 2 : ℝ) • (p.1 + p.2)) := by fun_prop
  have h₂ : Measurable fun p : Space × Space ↦ (p.2, x - (1 / 2 : ℝ) • (p.1 + p.2)) := by fun_prop
  have h₃ : Measurable fun p : Space × Space ↦ x - (p.1 + p.2) := by fun_prop
  refine (integrable_const (C * C' * D)).mono'
    (((ham.comp h₁).mul (hbm.comp h₂)).mul (hu.comp h₃)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hC₀' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0 0)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (hC _ _) (hC' _ _) (norm_nonneg _) hC₀) (huD _) (norm_nonneg _)
    (mul_nonneg hC₀ hC₀')

end SlotCovTest

/-- The matrix of amplitudes on the finite shift measure. -/
@[expose] noncomputable def slotCovMatrixAmplitude (a : Fin 2 → Fin 2 → Space → Space → ℂ)
    (z ξ : Space) : CMat :=
  Matrix.of fun i j ↦ slotCovAmplitude (a i j) z ξ

/-- The matrix of Fourier amplitudes for the volume. -/
@[expose] noncomputable def slotCovFourierMatrix (a : Fin 2 → Fin 2 → Space → Space → ℂ)
    (z ξ : Space) : CMat :=
  Matrix.of fun i j ↦ 𝓕 (a i j ξ) z

/-- The action does not depend on the normalization of the shift measure. -/
theorem frozenWeylMatrixAction_slotCovMatrixAmplitude (a : Fin 2 → Fin 2 → Space → Space → ℂ)
    (u : Fin 2 → Space → ℂ) (i : Fin 2) (x : Space) :
    frozenWeylMatrixAction μw (slotCovMatrixAmplitude a) u i x =
      frozenWeylMatrixAction volume (slotCovFourierMatrix a) u i x :=
  Finset.sum_congr rfl fun j _ ↦ weylFourierOp_slotCovShiftMeasure measurable_slotCovWeight
    slotCovWeight_pos (fun z ξ ↦ 𝓕 (a i j ξ) z) (u j) x

private theorem slotCov_pair_matrix {q f : Fin 2 → Fin 2 → Space → Space → ℂ}
    (hq : ∀ i j, SlotCovTest (q i j)) (hf : ∀ i j, SlotCovTest (f i j)) {u : Space → ℂ}
    (hu : Measurable u) {D : ℝ} (huD : ∀ ξ, ‖u ξ‖ ≤ D) (i l : Fin 2) (x : Space) :
    weylPairIntegral μw μw (fun z ξ ↦
      (slotCovMatrixAmplitude q z.1 ξ * slotCovMatrixAmplitude f z.2 ξ) i l) u x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ q i 0 ξ y * f 0 l ξ y) z) u x +
        weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ q i 1 ξ y * f 1 l ξ y) z) u x := by
  rw [← (hq i 0).weylPairIntegral_eq (hf 0 l) hu huD, ← (hq i 1).weylPairIntegral_eq (hf 1 l) hu huD]
  unfold weylPairIntegral
  rw [← integral_add ((hq i 0).integrable_pair (hf 0 l) hu huD x)
    ((hq i 1).integrable_pair (hf 1 l) hu huD x)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, slotCovMatrixAmplitude, Matrix.of_apply, add_mul]

/-- (B.19) and Lemma 8.9: for tests `q` of the weight `Q`, `qθ` of its fast derivative, `f` and `fs`
of the generator and of its adjoint, let `s` be the test of `Q_θ + A^* Q + Q A`. The defect of the
two operator products, together with the scaled drift `H c`, is the exact error of the row of `Q_θ +
A^* Q + Q A`. -/
theorem frozenWeylCovarianceDefect_eq_slotCov
    {q qθ f fs s : Fin 2 → Fin 2 → Space → Space → ℂ}
    (hq : ∀ i j, SlotCovTest (q i j)) (hqθ : ∀ i j, SlotCovTest (qθ i j))
    (hf : ∀ i j, SlotCovTest (f i j)) (hfs : ∀ i j, SlotCovTest (fs i j))
    (hqf : ∀ i j l, SlotCovTest fun ξ y ↦ q i j ξ y * f j l ξ y)
    (hfq : ∀ i j l, SlotCovTest fun ξ y ↦ fs i j ξ y * q j l ξ y)
    (hs : ∀ i l ξ y, s i l ξ y = qθ i l ξ y +
      ((fs i 0 ξ y * q 0 l ξ y + fs i 1 ξ y * q 1 l ξ y) +
        (q i 0 ξ y * f 0 l ξ y + q i 1 ξ y * f 1 l ξ y)))
    {u : Fin 2 → Space → ℂ} (hu : ∀ l, Measurable (u l)) {D : ℝ} (huD : ∀ l ξ, ‖u l ξ‖ ≤ D)
    (H : ℝ) (c : Space → ℂ) (i : Fin 2) (x : Space) :
    frozenWeylCovarianceDefect μw μw (slotCovMatrixAmplitude q) (slotCovMatrixAmplitude f)
        (slotCovMatrixAmplitude fs) u H c i x =
      frozenWeylMatrixAction volume (slotCovFourierMatrix q)
          (frozenWeylMatrixAction volume (slotCovFourierMatrix f) u) i x +
        frozenWeylMatrixAction volume (slotCovFourierMatrix fs)
          (frozenWeylMatrixAction volume (slotCovFourierMatrix q) u) i x +
        frozenWeylMatrixAction volume (slotCovFourierMatrix qθ) u i x + H • c x -
      frozenWeylMatrixAction volume (slotCovFourierMatrix s) u i x := by
  have := isFiniteMeasure_slotCovWeight
  have hbd {a : Fin 2 → Fin 2 → Space → Space → ℂ} (ha : ∀ i j, SlotCovTest (a i j)) :
      ∃ C : ℝ, ∀ z ξ j l, ‖slotCovMatrixAmplitude a z ξ j l‖ ≤ C := by
    choose C hC using fun k : Fin 2 × Fin 2 ↦ (ha k.1 k.2).amplitude.2
    refine ⟨∑ k, C k, fun z ξ j l ↦ (hC (j, l) z ξ).trans ?_⟩
    exact Finset.single_le_sum (f := C) (fun k _ ↦ (norm_nonneg _).trans (hC k 0 0))
      (Finset.mem_univ (j, l))
  obtain ⟨Cq, hCq⟩ := hbd hq
  obtain ⟨Cf, hCf⟩ := hbd hf
  obtain ⟨Cs, hCs⟩ := hbd hfs
  have hact (a : Fin 2 → Fin 2 → Space → Space → ℂ) (v : Fin 2 → Space → ℂ) :
      frozenWeylMatrixAction μw (slotCovMatrixAmplitude a) v =
        frozenWeylMatrixAction volume (slotCovFourierMatrix a) v :=
    funext fun i ↦ funext fun x ↦ frozenWeylMatrixAction_slotCovMatrixAmplitude a v i x
  rw [frozenWeylCovarianceDefect_eq _ _ _ u H c i x hCq hCf (fun z ξ j ↦ hCs z ξ i j)
    (fun j l ↦ (hq j l).amplitude.1) (fun j l ↦ (hf j l).amplitude.1)
    (fun j ↦ (hfs i j).amplitude.1) hu huD]
  simp only [hact]
  have hsrow (l : Fin 2) : weylFourierOp volume (fun z ξ ↦ 𝓕 (s i l ξ) z) (u l) x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (qθ i l ξ) z) (u l) x +
        (weylPairIntegral μw μw (fun z ξ ↦
            (slotCovMatrixAmplitude fs z.1 ξ * slotCovMatrixAmplitude q z.2 ξ) i l) (u l) x +
          weylPairIntegral μw μw (fun z ξ ↦
            (slotCovMatrixAmplitude q z.1 ξ * slotCovMatrixAmplitude f z.2 ξ) i l) (u l) x) := by
    have h₁ := (hfq i 0 l).add (hfq i 1 l)
    have h₂ := (hqf i 0 l).add (hqf i 1 l)
    have he : (fun z ξ ↦ 𝓕 (s i l ξ) z) = fun z ξ ↦ 𝓕 (fun y ↦ qθ i l ξ y +
        ((fs i 0 ξ y * q 0 l ξ y + fs i 1 ξ y * q 1 l ξ y) +
          (q i 0 ξ y * f 0 l ξ y + q i 1 ξ y * f 1 l ξ y))) z := by
      funext z ξ
      rw [show s i l ξ = _ from funext (hs i l ξ)]
    rw [he, (hqθ i l).weylFourierOp_add (h₁.add h₂) (hu l) (huD l),
      h₁.weylFourierOp_add h₂ (hu l) (huD l),
      (hfq i 0 l).weylFourierOp_add (hfq i 1 l) (hu l) (huD l),
      (hqf i 0 l).weylFourierOp_add (hqf i 1 l) (hu l) (huD l),
      slotCov_pair_matrix hfs hq (hu l) (huD l), slotCov_pair_matrix hq hf (hu l) (huD l)]
  have hS : frozenWeylMatrixAction volume (slotCovFourierMatrix s) u i x =
      ∑ l, weylFourierOp volume (fun z ξ ↦ 𝓕 (s i l ξ) z) (u l) x := rfl
  have hT : frozenWeylMatrixAction volume (slotCovFourierMatrix qθ) u i x =
      ∑ l, weylFourierOp volume (fun z ξ ↦ 𝓕 (qθ i l ξ) z) (u l) x := rfl
  rw [hS, hT]
  simp only [hsrow, Fin.sum_univ_two]
  abel

end NLW

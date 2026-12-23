module

public import NLW.Scalar.LevelGapMatrixDefects
public import NLW.Scalar.LevelGapProjectedTransport
public import NLW.Scalar.LevelGapSymbolCurves
public import NLW.Scalar.LevelTimeCutoff

import all NLW.Scalar.LevelGapStrongDerivative
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical Hill energy on a compact adjoint test

The spacetime rows are the rescaled displacement and the half-density
transport velocity. The ordered matrix defects are compared in the
physical Hilbert pairing through Plancherel.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The time curve of the actual Hill rows vanishes whenever the test
support misses that time slice. -/
theorem physical_gap_rows_eq_zero_of_time
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (h δ a : ℝ) (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (ha : ∀ y, (a, y) ∉ tsupport w) :
    (WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a) : GapL²) = 0 := by
  have hs₁ (y : Space) : p₁ (a, y) = 0 := by
    rw [hp₁, image_eq_zero_of_notMem_tsupport (ha y), mul_zero, Complex.ofReal_zero]
  have hs₂ (y : Space) : p₂ (a, y) = 0 := by
    let e := levelPhysicalCoordinates
    let x := scalarSliceMap a y
    have hx : e x = (a, y) := rfl
    have hns : e x ∉ tsupport w := by rw [hx]; exact ha y
    have hz : w (e x) = 0 := image_eq_zero_of_notMem_tsupport hns
    have hd : fderiv ℝ w (e x) = 0 := fderiv_of_notMem_tsupport ℝ hns
    have hu := (hw.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt
    rw [hd, ContinuousLinearMap.zero_comp] at hu
    rw [hp₂, scalarTransport_apply
      (fun j ↦ ((hB j).comp e.contDiff).differentiable (by simp) x)
      hu.differentiableAt, hu.fderiv]
    simp [Function.comp_apply, hz]
  have hzero (p : 𝓢(ST, ℂ)) (hp : ∀ y, p (a, y) = 0) :
      spacetimeSchwartzSliceL2 p a = 0 := by
    apply Lp.ext
    change ((memLp_spacetimeSchwartz_slice p a).toLp (fun y ↦ p (a, y)) : Space → ℂ)
      =ᵐ[volume] ((0 : L²) : Space → ℂ)
    exact ((memLp_spacetimeSchwartz_slice p a).coeFn_toLp.trans
      (.of_forall hp)).trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)).symm
  rw [hzero p₁ hs₁, hzero p₂ hs₂]
  rfl

/-- A compact physical test permits time endpoints chosen outside the support
of both Hill rows. A strict lower bound for the test support is preserved. -/
theorem exists_physical_gap_time_endpoints
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    {a₀ : ℝ} (hstart : ∀ x ∈ tsupport w, a₀ < x.1)
    (h δ : ℝ) (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) :
    ∃ b > a₀, (∀ x ∈ tsupport w, x.1 < b) ∧
      (∀ a, (a ≤ a₀ ∨ b ≤ a) →
        (WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a) : GapL²) = 0) := by
  obtain ⟨u, hu⟩ := (hwc.image continuous_fst).bddAbove
  refine ⟨max a₀ u + 1, lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one, ?_, ?_⟩
  · intro x hx
    exact (hu ⟨x, hx, rfl⟩).trans_lt (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  · intro a ha
    apply physical_gap_rows_eq_zero_of_time hw h δ a p₁ p₂ hp₁ hp₂ hB
    intro y hy
    rcases ha with ha | ha
    · exact (not_lt_of_ge ha) (hstart (a, y) hy)
    · exact (not_lt_of_ge ha) ((hu ⟨(a, y), hy, rfl⟩).trans_lt
        (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one))

/-- The two physical components indexed by the row of the Hill matrix. -/
@[expose] def physicalGapRow (z : GapL²) : Fin 2 → L² :=
  ![z.fst, z.snd]

private theorem real_gap_inner_as_fourier_sum (z v : GapL²) :
    inner ℝ z v = (∑ i, inner ℂ (T (physicalGapRow z i)) (T (physicalGapRow v i))).re := by
  rw [WithLp.prod_inner_apply, Fin.sum_univ_two]
  change inner ℝ z.fst v.fst + inner ℝ z.snd v.snd =
    (inner ℂ (T z.fst) (T v.fst) + inner ℂ (T z.snd) (T v.snd)).re
  change _ = (inner ℂ (𝓕 z.fst) (𝓕 v.fst) + inner ℂ (𝓕 z.snd) (𝓕 v.snd)).re
  rw [Lp.inner_fourier_eq, Lp.inner_fourier_eq, Complex.add_re]
  have hre (u w : L²) : inner ℝ u w = (inner ℂ u w).re := by
    rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ), ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u w)]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_eq_re_inner ℂ (u x) (w x))
  rw [hre z.fst v.fst, hre z.snd v.snd]

/-- Transfer one ordered composition defect from its Fourier kernel to the
real physical pairing. The two output vectors represent the ordered
composition and the common-midpoint product on the actual input. -/
theorem physical_gap_ordered_defect_pairing
    (a b : GapMatrixShiftKernel) {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (A B : Fin 2 → Fin 2 → Space → ℝ)
    (hA : ∀ i k z, 0 ≤ A i k z) (hB : ∀ k j z, 0 ≤ B k j z)
    (haM : ∀ i k, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i k))
    (hbM : ∀ k j, Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ k j))
    (ha : ∀ i k z x, ‖a.amplitude z x i k‖ ≤ A i k z * (1 + H * ‖x‖) ^ 2)
    (hb : ∀ k j z x, ‖b.amplitude z x k j‖ ≤ B k j z * (1 + H * ‖x‖) ^ 2)
    (hm : ∀ i k j, Integrable (fun p : Space × Space ↦
      A i k p.1 * B k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (a.measure.prod b.measure))
    (f : Fin 2 → S) (z v p : GapL²)
    (hf : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hv : ∀ i, (T (physicalGapRow v i) : L²) =ᵐ[volume] a.action (b.action (fun j ↦ f j)) i)
    (hp : ∀ i, (T (physicalGapRow p i) : L²) =ᵐ[volume]
      a.principalProductAction b (fun j ↦ f j) i)
    (D : Fin 2 → Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hD : ∀ i k j u, (D i k j u : L²) =ᵐ[volume]
      gapOrderedDefect a.measure b.measure (fun s ξ ↦ a.amplitude s ξ i k)
        (fun s ξ ↦ b.amplitude s ξ k j) u) :
    inner ℝ z (v - p) =
      (∑ i, ∑ k, ∑ j, inner ℂ (T (physicalGapRow z i)) (D i k j (T (physicalGapRow z j)))).re := by
  let u : Fin 2 → L² := fun j ↦ T (physicalGapRow z j)
  have hrow (i : Fin 2) : T (physicalGapRow (v - p) i) = ∑ k, ∑ j, D i k j (u j) := by
    have hsub : physicalGapRow (v - p) i = physicalGapRow v i - physicalGapRow p i := by
      fin_cases i <;> rfl
    rw [hsub, map_sub]
    apply Lp.ext
    have he (k j : Fin 2) := (hD i k j (u j)).trans
      (gap_ordered_defect_congr_ae (fun s ξ ↦ a.amplitude s ξ i k)
        (fun s ξ ↦ b.amplitude s ξ k j) (hf j))
    have hsum : (⇑(∑ k, ∑ j, D i k j (u j) : L²)) =ᵐ[volume]
        (fun ξ ↦ ∑ k, ∑ j, gapOrderedDefect a.measure b.measure
          (fun s x ↦ a.amplitude s x i k) (fun s x ↦ b.amplitude s x k j) (f j) ξ) := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have hinner (k : Fin 2) := Lp.coeFn_finsetSum Finset.univ (fun j ↦ D i k j (u j))
      filter_upwards [eventually_all.mpr hinner, eventually_all.mpr fun k ↦
        eventually_all.mpr (he k)] with ξ hinnerξ heξ
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (hinnerξ k).trans (by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ heξ k j)
    filter_upwards [Lp.coeFn_sub (T (physicalGapRow v i)) (T (physicalGapRow p i)),
      hv i, hp i, hsum] with ξ hsubξ hvξ hpξ hsumξ
    rw [hsubξ, Pi.sub_apply, hvξ, hpξ, hsumξ]
    exact gap_matrix_ordered_difference_eq a b hH hH₁ A B hA hB haM hbM ha hb hm f i ξ
  simp only [real_gap_inner_as_fourier_sum, hrow, inner_sum, u]

/-- The four physical ordered errors have the sum of the annular and
separated quadratic costs. Each ordered term is identified with the
difference between its composition and its own principal action. -/
theorem physical_gap_signed_matrix_defects_bound
    (a q c r : GapMatrixShiftKernel) {H K C : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    (A B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ) (n : ℕ) :
    let l := fun t ↦ (gapOrderedFactors a q c r t).1
    let s := fun t ↦ (gapOrderedFactors a q c r t).2
    let μ := fun t ↦ (l t).measure.prod (s t).measure
    let M := fun t i k j (p : Space × Space) ↦
      A t i k p.1 * B t k j p.2 * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
    let P := enlargedThresholdProjection C H K
    (∀ t i k, Measurable (A t i k)) →
    (∀ t k j, Measurable (B t k j)) →
    (∀ t i k z, 0 ≤ A t i k z) →
    (∀ t k j z, 0 ≤ B t k j z) →
    (∀ t i k, Measurable (Function.uncurry fun z η ↦ (l t).amplitude z η i k)) →
    (∀ t k j, Measurable (Function.uncurry fun z η ↦ (s t).amplitude z η k j)) →
    (∀ t i k z x, ‖(l t).amplitude z x i k‖ ≤ A t i k z * (1 + H * ‖x‖) ^ 2) →
    (∀ t k j z x, ‖(s t).amplitude z x k j‖ ≤ B t k j z * (1 + H * ‖x‖) ^ 2) →
    (∀ t i k z x y, ‖(l t).amplitude z x i k - (l t).amplitude z y i k‖ ≤
      H * A t i k z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t k j z x y, ‖(s t).amplitude z x k j - (s t).amplitude z y k j‖ ≤
      H * B t k j z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t i k j, (∀ z x, (l t).amplitude z x i k ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, (s t).amplitude z x k j ≠ 0 → x ∈ annularBand H K C)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (μ t)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n *
        (A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (μ t)) →
    ∀ (f : Fin 2 → S) (z : GapL²) (v p : Fin 4 → GapL²),
      (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
      (∀ t i, (T (physicalGapRow (v t) i) : L²) =ᵐ[volume]
        (l t).action ((s t).action (fun j ↦ f j)) i) →
      (∀ t i, (T (physicalGapRow (p t) i) : L²) =ᵐ[volume]
        (l t).principalProductAction (s t) (fun j ↦ f j) i) →
      H⁻¹ * |gapSignedSum (fun t ↦ inner ℝ z (v t - p t))| ≤
        ∑ t, ∑ i, ∑ k, ∑ j,
          ((∫ o, M t i k j o ∂(μ t)) * (‖P (physicalGapRow z i)‖ ^ 2 +
            ‖P (physicalGapRow z j)‖ ^ 2) / 2 +
          ((K / (2 * C))⁻¹ ^ n * ∫ o, (‖o.1‖ + ‖o.2‖) ^ n * M t i k j o ∂(μ t)) *
            H ^ n * (‖physicalGapRow z i‖ ^ 2 + ‖physicalGapRow z j‖ ^ 2) / 2) := by
  intro l s μ M P hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn f z v p hf hv hp
  obtain ⟨D, hD, hbound⟩ := gap_signed_ordered_defects_quadratic_bound a q c r hH hH₁ hK hC
    A B n hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn
  let d (t : Fin 4) := ∑ i, ∑ k, ∑ j,
    inner ℂ (T (physicalGapRow z i)) (D t i k j (T (physicalGapRow z j)))
  have he (t : Fin 4) : inner ℝ z (v t - p t) = (d t).re :=
    physical_gap_ordered_defect_pairing (l t) (s t) hH.le hH₁ (A t) (B t)
      (hA t) (hB t) (haM t) (hbM t) (ha t) (hb t) (h₀ t)
      f z (v t) (p t) hf (hv t) (hp t) (D t) (hD t)
  have hre : gapSignedSum (fun t ↦ inner ℝ z (v t - p t)) = (gapSignedSum d).re := by
    simp only [he, gapSignedSum, Complex.add_re, Complex.sub_re]
  rw [hre]
  have habs : |(gapSignedSum d).re| ≤ ‖gapSignedSum d‖ := by
    rw [← Real.norm_eq_abs]
    exact RCLike.norm_re_le_norm (gapSignedSum d)
  refine (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hH.le)).trans ?_
  simpa only [levelGapFrequencyProjection_fourierTransform, LinearIsometryEquiv.norm_map]
    using hbound (fun j ↦ T (physicalGapRow z j)) (fun i ↦ T (physicalGapRow z i))

/-- The physical time weight uses the smaller exponent and no reciprocal
ramp. On the common schedule its derivative has a uniform bound in time. -/
theorem exists_level_gap_schedule_weight_derivative_bound
    {A widths : ℕ → ℝ} {h δ γ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {R : ℝ} (hR : 1 ≤ R) (i : ℕ) :
    ∃ D > (0 : ℝ), ∀ a,
      let H := sourceScheduleScale h δ
      let r := levelRamp (A i) R
      let F := smoothLevel γ (δ / 32) A widths i
      |(2 * r a * deriv r a - r a ^ 2 * (2 * deriv F a + δ / 2)) *
          (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ))| ≤
        D * (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hRamp⟩ := level_ramp_deriv_bounds
  let L := |γ| + (i : ℝ) * (δ / 32)
  refine ⟨2 * M + 2 * L + |δ| / 2, by dsimp only [L]; positivity, ?_⟩
  intro a H r F
  have hr : |r a| ≤ 1 := by
    change |Real.smoothTransition ((a - (A i - R)) / R)| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hr' : |deriv r a| ≤ M :=
    (hRamp (A i) R a (zero_lt_one.trans_le hR)).1.trans
      (div_le_self hM.le hR)
  obtain ⟨hl, hu⟩ := deriv_smoothLevel_mem_Icc (show 0 ≤ δ / 32 by positivity) A widths i a
  have hF' : |deriv F a| ≤ L := by
    rw [abs_le]
    change γ ≤ deriv F a at hl
    change deriv F a ≤ γ + (i : ℝ) * (δ / 32) at hu
    dsimp only [L]
    exact ⟨(neg_le_neg (le_add_of_nonneg_right (show 0 ≤ (i : ℝ) * (δ / 32) by positivity))).trans
      ((neg_abs_le γ).trans hl), hu.trans (add_le_add (le_abs_self γ) le_rfl)⟩
  exact abs_level_gap_weight_derivative_le (mul_pos hh (Real.exp_pos _)).le hr hr' hF'

private theorem hasDerivAt_gap_schedule_scale (h δ a : ℝ) :
    HasDerivAt (sourceScheduleScale h δ) (-δ * sourceScheduleScale h δ a) a := by
  have he : -δ * sourceScheduleScale h δ a = h * (Real.exp (-δ * a) * -δ) := by
    unfold sourceScheduleScale
    ring
  rw [he]
  change HasDerivAt (fun t ↦ h * Real.exp (-δ * t)) _ a
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h)

/-- Integrate the physical Hill pairing between the beginning of the test
interval and any later time outside its support. The two adjacent exponents
use the common scale, center and ramp. The four ordered errors remain as
separate differences, with the transport and ramp terms retained. -/
theorem integral_physical_gap_neighboring_squares_le
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ k, ContDiff ℝ ∞ (B k))
    {a b h δ γ R : ℝ} (hab : a ≤ b) (hh : 0 < h) (hδ : 0 ≤ δ)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    (ha : ∀ y, (a, y) ∉ tsupport w) (hb : ∀ y, (b, y) ∉ tsupport w)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Q' Qfast Qslow C Sroot : ℝ → GapL² →L[ℝ] GapL²) :
    let H := sourceScheduleScale h δ
    let z := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) R
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let square (J : ℝ → ℝ) (t : ℝ) :=
      (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2
    let errors (t : ℝ) :=
      (W t * (H t)⁻¹) * (inner ℝ (z t) (AstarQz t - p 0 t) +
        inner ℝ (z t) (Q t (Az t) - p 1 t) -
        inner ℝ (z t) ((C t).adjoint (C t (z t)) - p 2 t) -
        inner ℝ (z t) ((Sroot t).adjoint (Sroot t (z t)) - p 3 t)) +
      W t * (inner ℝ (z t) (BQz t - Q t (Bz t)) + inner ℝ (z t) (Qslow t (z t)) +
        inner ℝ (u t) (Q t (z t)) + inner ℝ (z t) (Q t (u t))) +
      W' t * inner ℝ (z t) (Q t (z t))
    (∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t) →
    (∀ t ∈ uIcc a b, HasDerivAt Q (Q' t) t) →
    (∀ t ∈ uIcc a b, Q' t (z t) = (H t)⁻¹ • Qfast t (z t) + Qslow t (z t)) →
    (∀ t ∈ uIcc a b, inner ℝ (Az t) (Q t (z t)) = inner ℝ (z t) (AstarQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (Bz t) (Q t (z t)) = -inner ℝ (z t) (BQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (z t) (Qfast t (z t) + p 0 t + p 1 t) =
      inner ℝ (z t) (p 2 t + p 3 t)) →
    IntervalIntegrable (fun t ↦ square F t * (‖C t (z t)‖ ^ 2 + ‖Sroot t (z t)‖ ^ 2)) volume a b →
    IntervalIntegrable (fun t ↦ square F t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable (fun t ↦ square G t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable errors volume a b →
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, square J t * ‖C t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  intro H z r F G W W' square errors hz hQ hQ' hA hD hp hboth hleft hright herr
  have hza : z a = 0 := physical_gap_rows_eq_zero_of_time hw h δ a p₁ p₂ hp₁ hp₂ hB ha
  have hzb : z b = 0 := physical_gap_rows_eq_zero_of_time hw h δ b p₁ p₂ hp₁ hp₂ hB hb
  have hFG (t : ℝ) : F t ≤ G t :=
    monotone_smoothLevel (show 0 ≤ δ / 32 by positivity) ht t (Nat.le_succ i)
  have hHd (t : ℝ) : HasDerivAt H (-δ * H t) t := hasDerivAt_gap_schedule_scale h δ t
  have hr (t : ℝ) : HasDerivAt r (deriv r t) t :=
    ((contDiff_levelRamp (A i) R).differentiable (by simp) t).hasDerivAt
  have hF (t : ℝ) : HasDerivAt F (deriv F t) t :=
    ((contDiff_smoothLevel γ (δ / 32) A widths i).differentiable (by simp) t).hasDerivAt
  exact integral_level_gap_neighboring_squares_le hab hza hzb (fun t _ ↦ hFG t)
    (fun t _ ↦ mul_pos hh (Real.exp_pos _)) (fun t _ ↦ hHd t)
    (fun t _ ↦ hr t) (fun t _ ↦ hF t) hz hQ hQ' hA hD hp hboth hleft hright herr

/-- Quantization of the prescribed Hill form gives the fast and slow terms
in the derivative of its quadratic pairing on the actual rows. -/
theorem level_gap_physical_weyl_blocks_derivative_apply
    {H : ℝ → ℝ}
    {Q Qfast Qslow : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²}
    (hd : ∀ t, HasDerivAt (fun s ↦ levelGapWeylBlock (Q s))
      ((H t)⁻¹ • levelGapWeylBlock (Qfast t) + levelGapWeylBlock (Qslow t)) t)
    (t : ℝ) (z : GapL²) :
    HasDerivAt (fun s ↦ levelGapWeylBlock (Q s) z)
      ((H t)⁻¹ • levelGapWeylBlock (Qfast t) z + levelGapWeylBlock (Qslow t) z) t := by
  let L := ContinuousLinearMap.apply ℝ GapL² z
  have he := L.hasFDerivAt.comp_hasDerivAt t (hd t)
  change HasDerivAt (fun s ↦ L (levelGapWeylBlock (Q s))) _ t at he
  rw [map_add, map_smul] at he
  exact he

/-- The displacement and transport velocity of a compact smooth real test
define spacetime Schwartz rows on the common exponential scale. -/
theorem exists_physical_gap_schwartz_rows
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (h δ : ℝ) :
    ∃ p₁ p₂ : 𝓢(ST, ℂ),
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) ∧
      ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ) := by
  let e := levelPhysicalCoordinates
  let v := w ∘ e
  let B' := fun i ↦ B i ∘ e
  let f₁ : ST → ℝ := fun x ↦ (h⁻¹ * Real.exp (δ * x.1)) * w x
  let f₂ : ST → ℝ := scalarTransport B' v ∘ e.symm
  have hv : ContDiff ℝ ∞ v := hw.comp e.contDiff
  have hB' (j : Fin 3) : ContDiff ℝ ∞ (B' j) := (hB j).comp e.contDiff
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).mul hw
  have hc₁ : HasCompactSupport f₁ := hwc.mul_left
  have hf₂ : ContDiff ℝ ∞ f₂ := by
    have hd {f : CT → ℝ} (hf : ContDiff ℝ ∞ f) (d : CT) :
        ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x d) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have he : ContDiff ℝ ∞ (scalarTransport B' v) := by
      unfold scalarTransport scalarSkewDirection
      apply (hd hv _).add
      simp only [show ∀ (F : Fin 3 → CT → ℝ), (∑ j, F j) = (fun x ↦ ∑ j, F j x)
        from fun F ↦ funext fun x ↦ Finset.sum_apply x _ F, Pi.smul_apply, Pi.add_apply]
      exact ContDiff.sum fun j _ ↦ (((hB' j).smul (hd hv (scalarSpatialDirection j))).add
        (hd ((hB' j).smul hv) (scalarSpatialDirection j))).const_smul (1 / 2 : ℝ)
    exact he.comp e.symm.contDiff
  have hc₂ : HasCompactSupport f₂ := by
    refine hwc.of_isClosed_subset (isClosed_tsupport f₂) (closure_minimal ?_ (isClosed_tsupport w))
    intro x hx
    by_contra hns
    have hns' : e (e.symm x) ∉ tsupport w := by rwa [e.apply_symm_apply]
    have hz : (w ∘ e) (e.symm x) = 0 :=
      show w (e (e.symm x)) = 0 from image_eq_zero_of_notMem_tsupport hns'
    have hd : fderiv ℝ w (e (e.symm x)) = 0 := fderiv_of_notMem_tsupport ℝ hns'
    have he := (hw.differentiable (by simp) (e (e.symm x))).hasFDerivAt.comp
      (e.symm x) e.hasFDerivAt
    rw [hd, ContinuousLinearMap.zero_comp] at he
    apply hx
    change scalarTransport B' v (e.symm x) = 0
    rw [scalarTransport_apply (fun j ↦ (hB' j).differentiable (by simp) _) he.differentiableAt,
      he.fderiv, hz]
    simp
  let p₁ := (hc₁.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf₁)
  let p₂ := (hc₂.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf₂)
  refine ⟨p₁, p₂, ?_, ?_⟩
  · intro t y
    change (f₁ (t, y) : ℂ) = _
    simp only [f₁, sourceScheduleScale, mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
  · intro t y
    change (↑(scalarTransport B' v (e.symm (t, y))) : ℂ) = _
    have he : e (scalarSliceMap t y) = (t, y) := rfl
    rw [← he, e.symm_apply_apply]

/-- A kernel supported on the smaller annulus has its enlarged projection
on the same ordinary annulus used for the transport estimate. The stage
radius and the parameter in the source weights stay fixed. -/
theorem enlarged_threshold_projection_half_eq_annular (C H K : ℝ) (u : L²) :
    enlargedThresholdProjection (C / 2) H K u =
      l2FourierProjection (annularBand H K C) (measurableSet_annularBand H K C) u := by
  have he : enlargedThresholdAnnulus (C / 2) H K = annularBand H K C := by
    ext ξ
    simp only [enlargedThresholdAnnulus, annularBand, mem_ofPred_eq,
      show 2 * (C / 2) = C by ring]
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  filter_upwards [fourierTransform_enlargedThresholdProjection_ae (C / 2) H K u,
    fourierTransform_l2FourierProjection_ae _ (measurableSet_annularBand H K C) u]
    with ξ h₁ h₂
  rw [h₁, h₂, he]

/-- The retained displacement, transport velocity and adjoint source on
a compact test slice are controlled by the original weighted slice norms.
The coefficient retains the two Fourier moments of the physical drift. -/
theorem exists_physical_gap_projected_slice_cost
    {A widths K : ℕ → ℝ}
    (ht : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (c : ℝ) (hBc : ∀ j, HasCompactSupport (fun y ↦ B j (a, y))) :
    ∃ (b : Fin 3 → S) (s st U : S),
      (∀ j y, b j y = (B j (a, y) : ℂ)) ∧
      (∀ y, s y = (w (a, y) : ℂ)) ∧
      (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
        (scalarSliceMap a y)) ∧
      (∀ y, U y = (physicalLevelOperator B g V c w (a, y) : ℂ)) ∧
      (∀ y, (st + adjointSpatialDriftSlice b s) y =
        (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) ∧
      let H : ℝ := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let G : L² → L² := l2FourierProjection (annularBand H (K i) C)
        (measurableSet_annularBand H (K i) C)
      let D : S := st + adjointSpatialDriftSlice b s
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
      let N := (K i / (2 * C) / 2)⁻¹ ^ (levels.card + 5) *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (levels.card + 5 + 1))
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
          (H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (D.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖) ^ 2 ≤
        (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  obtain ⟨hv, b, s, st, U, hb, hs, hst, hU, hD⟩ :=
    exists_projectedTransport_compact_test_data hB hg hV hw hwc c a hBc
  refine ⟨b, s, st, U, hb, hs, hst, hU, hD, ?_⟩
  exact (smooth_annular_projected_transport_squared_cost ht hA hsched hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i b s st (U.toLp 2 volume) hB hv hb hs hst).2

/-- The derivative of the actual physical Hill rows with specified
square-integrable representatives for the skew drift, the zeroth-order
physical remainder and the adjoint source. -/
theorem hasDerivAt_physical_gap_rows_of_representatives
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (v z₂ : S) (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (hz₂ : ∀ y, z₂ y = p₂ (a, y)) :
    let H := sourceScheduleScale h δ a
    let Z : ℝ → GapL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let A := annularPhysicalHillAction H (V₀ a) g₀ g₁ (((H⁻¹ : ℝ) : ℂ) • v, z₂)
    let A₂ : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart A.1).toLp 2,
      (annularRealSchwartzPart A.2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : ScalarCoordinates 3 ↦
      (sourceScheduleScale h δ x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let D (y : Space) : ℝ × ℝ :=
      (annularPhysicalDrift B' Z₁ (scalarSliceMap a y),
        annularPhysicalDrift B' Z₂ (scalarSliceMap a y))
    let R (y : Space) : ℝ × ℝ :=
      let x := scalarSliceMap a y
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (a, y))
    ∀ (d u : L² × L²), (d.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).1 : ℂ)) →
      (d.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).2 : ℂ)) →
      (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).1 : ℂ)) →
      (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).2 : ℂ)) →
      HasDerivAt Z (H⁻¹ • A₂ + WithLp.toLp 2 u - WithLp.toLp 2 d) a := by
  intro H Z A A₂ B' Z₁ Z₂ D R d u hd₁ hd₂ hu₁ hu₂
  obtain ⟨v', hv₁, hv₂, hder⟩ := hasDerivAt_physical_gap_separated_drift
    (V := V) (b := b) (δ := δ) hh hB hg hw V₀ a g₀ g₁ v z₂ hsym hg₁ hv
    p₁ p₂ hp₁ hp₂ hz₂ d hd₁ hd₂
  have he : v' = u := Prod.ext (Lp.ext (hv₁.trans hu₁.symm)) (Lp.ext (hv₂.trans hu₂.symm))
  rw [← he]
  exact hder

/-- Combine the local and separated quadratic costs after multiplying
the ordered, transport, and ramp errors by their respective weights. -/
theorem level_gap_weighted_error_le_of_quadratic_bounds
    {H F δ r r' F' M L Q E : ℝ} (hH : 0 < H)
    (hr : |r| ≤ 1) (hr' : |r'| ≤ M) (hF' : |F'| ≤ L)
    (d : Fin 4 → ℝ) {drift slow sourceLeft sourceRight metric : ℝ}
    {D₀ D₁ : Fin 4 → ℝ} {B₀ B₁ S₀ S₁ U₀ U₁ V₀ V₁ P₀ P₁ : ℝ}
    (hd : ∀ i, H⁻¹ * |d i| ≤ D₀ i * Q + D₁ i * E)
    (hb : |drift| ≤ B₀ * Q + B₁ * E)
    (hs : |slow| ≤ S₀ * Q + S₁ * E)
    (hu : |sourceLeft| ≤ U₀ * Q + U₁ * E)
    (hv : |sourceRight| ≤ V₀ * Q + V₁ * E)
    (hq : |metric| ≤ P₀ * Q + P₁ * E) :
    let w := Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)
    let W := r ^ 2 * w
    let W' := (2 * r * r' - r ^ 2 * (2 * F' + δ / 2)) * w
    let J := 2 * M + 2 * L + |δ| / 2;
    -((W * H⁻¹) * gapSignedSum d + W * (drift + slow + sourceLeft + sourceRight) + W' * metric) ≤
      ((∑ i, D₀ i) + B₀ + S₀ + U₀ + V₀ + J * P₀) * (w * Q) +
      ((∑ i, D₁ i) + B₁ + S₁ + U₁ + V₁ + J * P₁) * (w * E) := by
  intro w W W' J
  have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hH.le _)
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) hw
  have hr₂ : r ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hWle : W ≤ w := mul_le_of_le_one_left hw hr₂
  have hJ : 0 ≤ J := by
    have hM := (abs_nonneg r').trans hr'
    have hL := (abs_nonneg F').trans hF'
    dsimp only [J]
    positivity
  have htriangle : |gapSignedSum d| ≤ ∑ i, |d i| := by
    unfold gapSignedSum
    have h₁ := norm_sub_le (d 0 + d 1 - d 2) (d 3)
    have h₂ := norm_sub_le (d 0 + d 1) (d 2)
    have h₃ := abs_add_le (d 0) (d 1)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |d 0 + d 1 - d 2 - d 3| ≤ |d 0| + (|d 1| + (|d 2| + |d 3|))
    simp only [Real.norm_eq_abs] at h₁ h₂
    linarith only [h₁, h₂, h₃]
  have hmatrix : H⁻¹ * |gapSignedSum d| ≤ (∑ i, D₀ i) * Q + (∑ i, D₁ i) * E := by
    refine (mul_le_mul_of_nonneg_left htriangle (inv_nonneg.mpr hH.le)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hd i
  have hd' : -((W * H⁻¹) * gapSignedSum d) ≤ w * ((∑ i, D₀ i) * Q + (∑ i, D₁ i) * E) := by
    have hneg : -(H⁻¹ * gapSignedSum d) ≤ H⁻¹ * |gapSignedSum d| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr hH.le)
    rw [mul_assoc, ← mul_neg]
    exact ((mul_le_mul_of_nonneg_left hneg hW).trans (mul_le_mul_of_nonneg_right hWle
      (mul_nonneg (inv_nonneg.mpr hH.le) (abs_nonneg _)))).trans (mul_le_mul_of_nonneg_left hmatrix hw)
  have hlocal {v x : ℝ} (h : |v| ≤ x) : -(W * v) ≤ w * x := by
    rw [← mul_neg]
    exact ((mul_le_mul_of_nonneg_left (neg_le_abs v) hW).trans
      (mul_le_mul_of_nonneg_right hWle (abs_nonneg v))).trans (mul_le_mul_of_nonneg_left h hw)
  have hweight : |W'| ≤ J * w := abs_level_gap_weight_derivative_le hH.le hr hr' hF'
  have hmetric : -(W' * metric) ≤ (J * w) * (P₀ * Q + P₁ * E) := by
    exact (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul hweight hq (abs_nonneg _) (mul_nonneg hJ hw))
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hd' (hlocal hb)) (hlocal hs))
    (hlocal hu)) (add_le_add (hlocal hv) hmetric)
  calc
    _ = -((W * H⁻¹) * gapSignedSum d) + -(W * drift) + -(W * slow) +
        -(W * sourceLeft) + (-(W * sourceRight) + -(W' * metric)) := by ring
    _ ≤ _ := hsum
    _ = _ := by ring

/-- A separated quadratic form on the original displacement, ordinary
velocity and source pays twice for the active-stage weights. A net scale
power of twice the active count plus six leaves a squared scale gain. -/
theorem level_gap_separated_mass_sq_le
    {H F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {w dw U : Space → ℂ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    {n : ℕ} (hn : 2 * (levels.card + 3) ≤ n) :
    let X := annularTailX levels K Δ F₀ C H w dw
    let Y := annularTailY levels K Δ F₀ C H U
    Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * H ^ n * annularTailMass w dw U ^ 2 ≤
      8 * H ^ 2 * (X ^ 2 + Y ^ 2) := by
  intro X Y
  let mass := annularTailMass w dw U
  have htail : Real.exp (-F) * H ^ (levels.card + 3) * mass ≤ 2 * H * (X + Y) := by
    simpa only [X, Y, mass, pow_one, Nat.add_assoc] using
      (annular_tail_reweight 1 hH hsmall hF hΔ hw hdw hU).2.2.2
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hscale : H ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hH.le hH₁ (by norm_num)
  have hmass : 0 ≤ mass := by
    unfold mass annularTailMass
    exact add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hExp : Real.exp (-2 * F) = Real.exp (-F) ^ 2 := by
    rw [show -2 * F = -F + -F by ring, Real.exp_add, pow_two]
  calc
    _ ≤ Real.exp (-2 * F) * 1 * H ^ (2 * (levels.card + 3)) * mass ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le)
          (pow_le_pow_of_le_one hH.le hH₁ hn) (pow_nonneg hH.le _) (by positivity))
        (sq_nonneg _)
    _ = (Real.exp (-F) * H ^ (levels.card + 3) * mass) ^ 2 := by
      rw [hExp, mul_comm 2 (levels.card + 3), pow_mul]
      ring
    _ ≤ (2 * H * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hH.le _)) hmass)
        htail 2
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left
        (show (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) by nlinarith only [sq_nonneg (X - Y)])
        (sq_nonneg H)]

/-- Both weights in the differentiated physical pairing vanish before the
transition starts. This allows the error integral to be restricted to its
active time set, including when the support meets the start time. -/
theorem level_gap_weights_eq_zero_of_le_ramp_start
    {A R a H F F' δ : ℝ} (hR : 0 < R) (ha : a ≤ A - R) :
    let r := levelRamp A R
    r a ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) = 0 ∧
      (2 * r a * deriv r a - r a ^ 2 * (2 * F' + δ / 2)) *
        (Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) = 0 := by
  intro r
  have hzero : r a = 0 := levelRamp_eq_zero hR ha
  simp only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, sub_zero, and_self]

/-- A high shift moment with a half-power scale loss still pays for the
separated quadratic contribution. The required moment order is explicit
in the number of active levels and the fixed loss. -/
theorem level_gap_separated_moment_sq_le
    {H F₀ F C M D : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {w dw U : Space → ℂ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    {n l : ℕ} (hn : 4 * (levels.card + 3) + l ≤ n)
    (hD : 0 ≤ D) (hM : M ≤ D * H ^ (-((n : ℝ) + l) / 2)) :
    let X := annularTailX levels K Δ F₀ C H w dw
    let Y := annularTailY levels K Δ F₀ C H U
    Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * (H ^ n * M) * annularTailMass w dw U ^ 2 ≤
      8 * D * H ^ 2 * (X ^ 2 + Y ^ 2) := by
  intro X Y
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hn' : (4 : ℝ) * ((levels.card : ℝ) + 3) + l ≤ n := by exact_mod_cast hn
  have he : ((2 * (levels.card + 3) : ℕ) : ℝ) ≤ (n : ℝ) + (-((n : ℝ) + l) / 2) := by
    push_cast
    linarith only [hn']
  have hm : H ^ n * M ≤ D * H ^ (2 * (levels.card + 3)) := by
    calc
      _ ≤ H ^ n * (D * H ^ (-((n : ℝ) + l) / 2)) :=
        mul_le_mul_of_nonneg_left hM (pow_nonneg hH.le _)
      _ = D * H ^ ((n : ℝ) + (-((n : ℝ) + l) / 2)) := by
        rw [Real.rpow_add hH, Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ he) hD
  have h := level_gap_separated_mass_sq_le hH hsmall hF hΔ hw hdw hU
    (n := 2 * (levels.card + 3)) le_rfl
  change Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 3)) *
    annularTailMass w dw U ^ 2 ≤ 8 * H ^ 2 * (X ^ 2 + Y ^ 2) at h
  calc
    _ ≤ Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * (D * H ^ (2 * (levels.card + 3))) *
        annularTailMass w dw U ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (sq_nonneg _)
    _ = D * (Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 3)) *
        annularTailMass w dw U ^ 2) := by ring
    _ ≤ D * (8 * H ^ 2 * (X ^ 2 + Y ^ 2)) := mul_le_mul_of_nonneg_left h hD
    _ = _ := by ring

end NLW

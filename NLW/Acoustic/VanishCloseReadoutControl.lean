module

public import NLW.Acoustic.VanishCloseReadoutBand
import all NLW.Scalar.WeylPolynomialTests
import NLW.Scalar.BoundedCurrent

/-! # Class (i) exclusion with the numerical control bound

(8.13) and Corollary 7.2, class (i), for step 1 of the proof of Proposition 8.1.

At finite magnitude the free term of the two-measure identity acts on the position measure `μ`, the
first diagonal entry of the matrix measure, and the current `ν` satisfies `|ν| ≤ C₀ μ` with a
numerical `C₀ > 2`. It is not bounded by `μ`, and `μ` is not half of the trace: the two diagonal
entries differ by the potential term of (8.23). The controls of (7.2) therefore range over `[-C₀,
C₀]`, as in Proposition 7.1.

* `vanishCloseControlledBoxGeometry`: the class (i) estimates on a box for all
  controls bounded by `C₀`.
* `GraphJoinPlateauLimitSymbols.box_measure_eq_zero_of_control`: exclusion of a
  finite measure transported by the actual field on a box.
* `GraphJoinPlateauLimitSymbols.box_measure_eq_zero_of_signedLaw`: exclusion
  from the two-measure identity and the domination of the current.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

variable {R : ℝ}

/-- Proposition 7.1, class (i), on a box: every complete path of the actual torus field over the box
with a measurable control bounded by `C₀` satisfies the regional estimates. The magnitude normalized
by `lo` is at most `hi / lo`. For `C₀ = 1` this is `vanishCloseBoxGeometry`. -/
@[expose] def vanishCloseControlledBoxGeometry (L : GraphJoinPlateauLimitSymbols R)
    (δ C₀ lo hi : ℝ) : Prop :=
  ∀ (Cp : ℝ) (y : ℝ → TorusRayPhase Space) (v : ℝ → ℝ),
    single_band_admissible_path (logFaceRayToTorus L.k '' vanishCloseRayBox R lo hi)
      (fun q ↦ L.k q / lo) Cp C₀ (torusRayVelocity L.k L.mom L.Ω δ) y v →
    ∃ (n escape P : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ),
      rayPathRegionalEstimates {t | (y t).2.1 = 0} n escape P v n₀ γ c₄ Bescape BP

/-- The estimates for controls bounded by `C₀ ≥ 1` include those for controls
bounded by one, used on the band section. -/
theorem vanishCloseControlledBoxGeometry.toBoxGeometry {L : GraphJoinPlateauLimitSymbols R}
    {δ C₀ lo hi : ℝ} (hC₀ : 1 ≤ C₀) (h : vanishCloseControlledBoxGeometry L δ C₀ lo hi) :
    vanishCloseBoxGeometry L δ lo hi :=
  fun Cp y v hy ↦ h Cp y v ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1,
    hy.2.2.2.2.2.mono fun _ ht ↦ ht.trans hC₀⟩

/-- Corollary 7.2, class (i), for controls bounded by `C₀`: a finite measure on a box with positive
magnitudes, transported by the actual field of the limiting symbols, is zero. The field is used only
on the box, where it is continuous. -/
theorem GraphJoinPlateauLimitSymbols.box_measure_eq_zero_of_control
    (L : GraphJoinPlateauLimitSymbols R) {δ c C₀ lo hi : ℝ} (hlo : 0 < lo) (hc : δ < 2 * c)
    {ν : Measure Ray} [IsFiniteMeasure ν] {u : Ray → ℝ} (hu : AEMeasurable u ν)
    (hsupp : ∀ᵐ x ∂ν, x ∈ vanishCloseRayBox R lo hi ∧ |u x| ≤ C₀)
    (hweak : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, vanishCloseTransport (L.field δ c) f x (u x) ∂ν = 0)
    (hpath : vanishCloseControlledBoxGeometry L δ C₀ lo hi) : ν = 0 := by
  let K := vanishCloseRayBox R lo hi
  let A := L.field δ c
  have hK : IsCompact K := isCompact_vanishCloseRayBox R lo hi
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ A x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
      (L.metric_pos_box hx)).continuousWithinAt
  obtain ⟨A', hA', hAK, hact'⟩ := exists_continuous_affine_control_extension hK.isClosed
    (hcont 0) (hcont 1) (fun x _ ↦ logFaceRayField_action_zero L.k L.mom L.Ω δ c x)
  have hl (x : Ray) (hx : x ∈ K) : 0 < x 10 := hlo.trans_le (vanishCloseRayBox_magnitude hx).1
  let e : Ray → ℝ := fun x ↦ (A' x 1).2 - 2 * c
  have he (x : Ray) (hx : x ∈ K) :
      e x = resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x) := by
    change (A' x 1).2 - 2 * c = _
    rw [hAK x hx, logFaceRayField_action, mul_one, add_sub_cancel_left]
  have hφ (x : Ray) (hx : x ∈ K) : ContDiffAt ℝ 1 (logFaceRayToTorus L.k) x :=
    (contDiffAt_logFaceRayToTorus_graphJoin L.p₀ L.smooth_metric (L.metric_pos_box hx)).of_le
      (by norm_num)
  have hdef (x : Ray) (hx : x ∈ K) (w : ℝ) :
      finiteMagnitudeVelocityDefect (logFaceRayToTorus L.k) A'
        (torusRayVelocity L.k L.mom L.Ω δ) x w = 0 := by
    unfold finiteMagnitudeVelocityDefect
    rw [hAK x hx, fderiv_logFaceRayToTorus_graphJoin L.p₀ L.Ω δ c w
      (L.smooth_metric.of_le (by norm_num)) (L.smooth_drift.of_le (by norm_num))
      (L.metric_pos_box hx) (hl x hx), sub_self]
  refine finiteMagnitude_measure_eq_zero (n := 11) 10 hK hlo
    (fun x hx ↦ (vanishCloseRayBox_magnitude hx).1) hA' (e := e) (δ := δ) (c := c) (C := C₀)
    (by linarith only [hc]) ?_ ?_ hu hsupp ?_ ?_
  · intro x hx w
    rw [hAK x hx, logFaceRayField_magnitude, he x hx]
  · intro x w
    change (A' x w).2 = (2 * c + ((A' x 1).2 - 2 * c)) * w
    rw [hact' x w]
    ring
  · intro f hf
    rw [← hweak f hf]
    refine integral_congr_ae (hsupp.mono fun x hx ↦ ?_)
    simp only [vanishCloseTransport, hAK x hx.1, A]
  · intro C x w hLip hxK hw hd
    let y : ℝ → TorusRayPhase Space := logFaceRayToTorus L.k ∘ x
    have hwb : ∀ᵐ t ∂volume, |w t| ≤ C₀ := hd.mono fun _ ht ↦ ht.1
    have hy : single_band_admissible_path (logFaceRayToTorus L.k '' K)
        (fun q ↦ L.k q / lo) (hi / lo) C₀ (torusRayVelocity L.k L.mom L.Ω δ) y w := by
      refine ⟨fun t _ ↦ mem_image_of_mem _ (hxK (mem_univ t)), fun t ↦ ?_, hw,
        fun a b ↦ finiteMagnitude_ray_ac_of_contDiffAt hK hφ hLip hxK a b, ?_, hwb⟩
      · have hm := vanishCloseRayBox_magnitude (hxK (mem_univ t))
        change L.k (logFaceRayToTorus L.k (x t)) / lo ∈ Icc 1 (hi / lo)
        rw [L.k_logFaceRayToTorus_box hlo (hxK (mem_univ t))]
        exact ⟨(one_le_div hlo).mpr hm.1, div_le_div_of_nonneg_right hm.2 hlo.le⟩
      · filter_upwards [hd] with t ht
        have h := finiteMagnitude_hasDerivAt_eq_add_defect
          (Z := torusRayVelocity L.k L.mom L.Ω δ) (hφ (x t) (hxK (mem_univ t))) ht.2
        rw [hdef (x t) (hxK (mem_univ t)) (w t), add_zero] at h
        exact h
    obtain ⟨n, escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := hpath _ y w hy
    exact hg.positive_oriented_control_liminf hw.aemeasurable hwb

/-- Step 1 of the proof of Proposition 8.1 on one window: let `ν` be a finite measure on a box with
positive magnitudes and let the current `νP - νM`, carried by the same box, satisfy `|νP - νM| ≤ C₀
ν`. The two-measure identity (8.13) for the actual field and the class (i) estimates for controls
bounded by `C₀` give `ν = 0`. -/
theorem GraphJoinPlateauLimitSymbols.box_measure_eq_zero_of_signedLaw
    (L : GraphJoinPlateauLimitSymbols R) {δ c C₀ lo hi : ℝ} (hlo : 0 < lo) (hc : δ < 2 * c)
    (hC₀ : 0 ≤ C₀) {ν νP νM : Measure Ray} [IsFiniteMeasure ν] [IsFiniteMeasure νP]
    [IsFiniteMeasure νM] (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseRayBox R lo hi)
    (hP : ∀ᵐ x ∂νP, x ∈ vanishCloseRayBox R lo hi)
    (hM : ∀ᵐ x ∂νM, x ∈ vanishCloseRayBox R lo hi)
    (hdom : ∀ A, MeasurableSet A → |νP.real A - νM.real A| ≤ C₀ * ν.real A)
    (hlaw : vanishCloseSignedLaw (L.field δ c) ν νP νM)
    (hpath : vanishCloseControlledBoxGeometry L δ C₀ lo hi) : ν = 0 := by
  obtain ⟨u, hu, hub, hcur⟩ := exists_bounded_current_density ν νP νM hC₀ hdom
  refine L.box_measure_eq_zero_of_control hlo hc hu.aemeasurable (hν.mono fun x hx ↦ ⟨hx, hub x⟩)
    (fun f hf ↦ ?_) hpath
  let T (w : ℝ) (x : Ray) := vanishCloseTransport (L.field δ c) f x w
  have hi₀ : Integrable (T 0) ν := L.integrable_transport_box hν hf 0
  have hi₁ : Integrable (T 1) ν := L.integrable_transport_box hν hf 1
  have hiP : Integrable (fun x ↦ T 1 x - T 0 x) νP :=
    (L.integrable_transport_box hP hf 1).sub (L.integrable_transport_box hP hf 0)
  have hiM : Integrable (fun x ↦ T 1 x - T 0 x) νM :=
    (L.integrable_transport_box hM hf 1).sub (L.integrable_transport_box hM hf 0)
  have haff (x : Ray) : vanishCloseTransport (L.field δ c) f x (u x) =
      T 0 x + u x * (T 1 x - T 0 x) := by
    have h := (L.field δ c x).apply_lineMap (0 : ℝ) 1 (u x)
    simp only [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero] at h
    simp only [T, vanishCloseTransport]
    rw [h, AffineMap.lineMap_apply_module']
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hiu : Integrable (fun x ↦ u x * (T 1 x - T 0 x)) ν :=
    (hi₁.sub hi₀).bdd_mul hu.aestronglyMeasurable (.of_forall hub)
  have h := hlaw f hf
  change (∫ x, T 0 x ∂ν) + ((∫ x, (T 1 x - T 0 x) ∂νP) - ∫ x, (T 1 x - T 0 x) ∂νM) = 0 at h
  have hc' : (∫ x, (T 1 x - T 0 x) ∂νP) - ∫ x, (T 1 x - T 0 x) ∂νM =
      ∫ x, u x * (T 1 x - T 0 x) ∂ν := hcur (fun x ↦ T 1 x - T 0 x) (hi₁.sub hi₀) hiP hiM
  rw [hc', ← integral_add hi₀ hiu] at h
  simp only [haff]
  exact h

end NLW

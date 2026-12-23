module

public import NLW.Acoustic.VanishCloseLowActualHarmonic

import all NLW.Acoustic.VanishCloseLowActualHarmonic
import all NLW.Acoustic.VanishCloseLowActualRows
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseLowPreMidpoint
import NLW.Acoustic.VanishCloseLowPreFamily
import NLW.Scalar.LogBandFixedExtraction
import all NLW.Scalar.HighSeparatedPhysicalTransport
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small harmonics of the low fields in smooth metrics near the frozen one

Step 1 of the proof of Lemma 8.11: the orthogonality of the two signed fields. The frozen metric has
finite regularity and the tests are formed with smooth metrics near it. For each of them the
pairings of the harmonics are small in the limit, by an amount which tends to zero with the distance
of the metrics.

* `eventually_norm_vanishCloseLowSesquilinear_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

variable {outer c D δ E : ℝ} {ho : 0 < outer} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {ζ : ℝ → ℝ}
  {G : Bool → ℕ → ℝ → Space → Space → ℂ} {y L : Bool → ℕ → FT → ℂ} {R : ℕ → ℝ}

/-- The midpoint pairing of a sum of two symbols. -/
private theorem lowActual_kernel_split {e s : ℝ → ℂ} {a b : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (ha : ∀ t ξ, Integrable (a t ξ)) (hb : ∀ t ξ, Integrable (b t ξ))
    (hi : Integrable (highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e t * a t ξ y)) u v) (Measure.prod ν₀ MFT))
    (hj : Integrable (highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e t * (s t * b t ξ y))) u v) (Measure.prod ν₀ MFT)) :
    (∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e t * (a t ξ y + s t * b t ξ y))) u v x ∂(Measure.prod ν₀ MFT)) =
      (∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ e t * a t ξ y)) u v x ∂(Measure.prod ν₀ MFT)) +
      ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ e t * (s t * b t ξ y))) u v x ∂(Measure.prod ν₀ MFT) := by
  rw [← integral_add hi hj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [highPhysicalMidpointKernel]
  rw [← add_mul, ← add_mul]
  congr 2
  have h := lowPre_amplitude_add_mul (a := fun y ξ ↦ e x.2.1 * a x.2.1 ξ y)
    (b := fun y ξ ↦ s x.2.1 * b x.2.1 ξ y) (e x.2.1) x.1 (x.2.2 - (1 / 2 : ℝ) • id x.1)
    ((ha _ _).const_mul _) ((hb _ _).const_mul _)
  rw [← lowPre_amplitude_mul (fun y ξ ↦ s x.2.1 * b x.2.1 ξ y)] at h
  rw [← h]
  congr 1
  funext y ξ
  exact mul_add _ _ _

/-- The metric error of a divided test: regularity, support and measurability. -/
private theorem lowActual_gap_spec {B' : Metric₃} (hc : 0 < c) (hS : VanishCloseLowScales δ phase H θ)
    (hA : VanishCloseLowActualMetric outer c D B phase A) (hζ : ContDiff ℝ ∞ ζ)
    (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) {g : Slot → ℂ}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    let W (t : ℝ) := vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
      (fun x ↦ B' (phase k t, x)) (phase k t) (H k t)
    (∀ t ξ, ContDiff ℝ ∞ (W t ξ)) ∧
      (∀ t ξ, tsupport (W t ξ) ⊆ Metric.closedBall (0 : Space) (outer + 1)) ∧
      Measurable fun x : ℝ × Space × Space ↦ W x.1 x.2.1 x.2.2 := by
  intro W
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  have hc' : 0 < (2 * Real.pi)⁻¹ ^ 2 * c := by positivity
  have hpad : ContDiff ℝ ∞ (lowPrePad g) := hg.comp (by fun_prop)
  refine ⟨fun t ξ ↦ ?_, fun t ξ ↦ ?_, ?_⟩
  · dsimp only [W]
    rw [← orderTest_mul_lowActualDiff]
    exact ((contDiff_uncurry_vanishCloseLowOrderTest hc' (contDiff_lowPreRadianMetric hB') hχ
      hpad hρ Real.two_pi_pos hlo hhi (lowPreRadianMetric_lower hEll _ (hS.phase_mem k t))
      (hS.scale_pos k t)).comp (contDiff_const.prodMk contDiff_id)).mul
        (Complex.ofRealCLM.contDiff.comp
          (contDiff_lowActualDiff hA hc hζ hS.phase_mem hB' hEll k t ξ))
  · refine (closure_mono (show support _ ⊆ support (lowPreSpaceCutoff ho) from
      fun x hx hz ↦ hx ?_)).trans hχK
    simp only [W, vanishCloseLowGap, hz, zero_mul, mul_zero]
  · have hEll' (t : ℝ) (y v : Space) := lowPreRadianMetric_lower hEll _ (hS.phase_mem k t) y v
    have h₀ := contDiff_lowPre_orderTest_time (G := lowPrePad g) hc'
      (contDiff_lowPreRadianMetric hB') hχ hpad hρ Real.two_pi_pos hlo (hS.phase_smooth k)
      (hS.scale_smooth k) (hS.scale_pos k) hEll'
    have hm : Measurable fun x : ℝ × Space × Space ↦ (x.1, x.2.2, x.2.1) :=
      measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
    have h₁ := h₀.continuous.measurable.comp hm
    exact h₁.mul (Complex.measurable_ofReal.comp (measurable_lowActualDiff hA hζ
      (fun k ↦ (hS.phase_smooth k).continuous) (fun k ↦ (hS.scale_smooth k).continuous) hB' k))

/-- The amplitude of the metric error in the midpoint pairing. -/
private def lowActualErrorAmplitude (ho : 0 < outer) (B' : Metric₃)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle)
    (A : ℕ → ℝ → Space → Space →L[ℝ] Space) (ζ : ℝ → ℝ) (g : Slot → ℂ) (n : ℤ) (σ : ℂ) (k : ℕ)
    (t : ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ ((θ k t ^ n : Circle) : ℂ) *
    (σ * vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
      (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y))

private theorem lowActual_error_spec {B' : Metric₃} {C₁ : ℝ} (hc : 0 < c)
    (hS : VanishCloseLowScales δ phase H θ) (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hζ : ContDiff ℝ ∞ ζ) (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) {g : Slot → ℂ}
    (hg : ContDiff ℝ ∞ g) (n : ℤ) {σ : ℂ} (hσ : ‖σ‖ ≤ 2)
    (hC₁ : ∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
        (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
          (phase k t) (H k t) ξ y) z ξ‖ ≤ C₁) :
    (∀ k, Measurable fun x : ℝ × Space × Space ↦
      lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k x.1 x.2.1 x.2.2) ∧
    (∀ k t z ξ, ‖lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k t z ξ‖ ≤
      2 * ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
        (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
          (phase k t) (H k t) ξ y) z ξ‖) ∧
    ∀ k t z ξ, ‖lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k t z ξ‖ ≤ 2 * C₁ := by
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hS.angle_smooth k).continuous
  have hz : Continuous fun y : Circle ↦ ((y ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  have hle (k : ℕ) (t : ℝ) (z ξ : Space) :
      ‖lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k t z ξ‖ ≤
        2 * ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
          (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
            (phase k t) (H k t) ξ y) z ξ‖ := by
    rw [lowActualErrorAmplitude, lowPre_amplitude_mul, lowPre_amplitude_mul,
      norm_mul, norm_mul, Circle.norm_coe, one_mul]
    exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
  refine ⟨fun k ↦ ?_, hle, fun k t z ξ ↦
    (hle k t z ξ).trans (mul_le_mul_of_nonneg_left (hC₁ k t z ξ) zero_le_two)⟩
  have hWm := (lowActual_gap_spec (ho := ho) hc hS hA hζ hB' hEll hg k).2.2
  exact measurable_lowPre_amplitude (S := fun t ξ y ↦ ((θ k t ^ n : Circle) : ℂ) *
    (σ * vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
      (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y))
      ((hz.measurable.comp ((hθc k).measurable.comp measurable_fst)).mul (hWm.const_mul σ))

/-- The full pairing is the pairing with the metric error minus the metric error. -/
private theorem lowActual_full_eq {B' : Metric₃} {C₁ : ℝ} (hc : 0 < c)
    (hS : VanishCloseLowScales δ phase H θ) (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hζ : ContDiff ℝ ∞ ζ) (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) {φ g : Slot → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (n : ℤ) {σ : ℂ} (hσ : ‖σ‖ ≤ 2)
    (hC₁ : ∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
        (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
          (phase k t) (H k t) ξ y) z ξ‖ ≤ C₁) (k : ℕ) {u v : FT → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    (∫ x, highPhysicalMidpointKernel id (lowPreFullAmplitude ho B' phase H θ φ n k) u v x
      ∂(Measure.prod ν₀ MFT)) =
      (∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ ((θ k t ^ n : Circle) : ℂ) *
          (compactWeylTestWithDirection (lowPreRadianMetric B') (lowPreSpaceCutoff ho)
            lowPreRadianCutoff (lowPrePad φ) (phase k t) (H k t) (max 1 (Real.log (1 / H k t))) ξ y +
            σ * vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
              (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y))) u v x
                ∂(Measure.prod ν₀ MFT)) -
      ∫ x, highPhysicalMidpointKernel id (lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k) u v x
        ∂(Measure.prod ν₀ MFT) := by
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  obtain ⟨hWs, hWK, -⟩ := lowActual_gap_spec (ho := ho) hc hS hA hζ hB' hEll hg k
  obtain ⟨hqm, -, hqb⟩ := lowActual_error_spec (ho := ho) hc hS hA hζ hB' hEll hg n hσ hC₁
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hS.angle_smooth k).continuous
  have hfull (t : ℝ) (ξ : Space) : Integrable (compactWeylTestWithDirection
      (lowPreRadianMetric B') (lowPreSpaceCutoff ho) lowPreRadianCutoff
        (lowPrePad φ) (phase k t) (H k t) (max 1 (Real.log (1 / H k t))) ξ) := by
    have h := (contDiff_uncurry_slotCov_test (contDiff_lowPreRadianMetric hB') hχ
      (Q := lowPrePad φ) (hφ.comp (by fun_prop)) hρ Real.two_pi_pos hlo hhi
      (hS.scale_pos k t).le (zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H k t))))
      fun y v ↦ le_trans (by positivity)
        (lowPreRadianMetric_lower hEll _ (hS.phase_mem k t) y v)).comp
          (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun y : Space ↦ (ξ, y))
    exact h.continuous.integrable_of_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) ((tsupport_compactWeylTestWithDirection_subset _ _ _ _ _ _ _ _).trans
        hχK))
  have hi := integrable_lowPreFullAmplitude ho hc hEll hB' hφ n k (hθc k).measurable
    (hS.phase_smooth k).continuous (hS.phase_mem k) (hS.scale_smooth k).continuous
    (fun a ↦ (hS.scale_pos k a).le) hum hvm hu hv
  have hj : Integrable (highPhysicalMidpointKernel id
      (lowActualErrorAmplitude ho B' phase H θ A ζ g n σ k) u v) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hqm k) (integrable_const (2 * C₁)) (hqb k)
      hum hvm hu hv
  exact eq_sub_of_add_eq (lowActual_kernel_split (e := fun t ↦ ((θ k t ^ n : Circle) : ℂ))
    (s := fun _ ↦ σ) hfull (fun t ξ ↦ (hWs t ξ).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hWK t ξ))) hi hj).symm

/-- Step 1 of the proof of Lemma 8.11, orthogonality of the low fields, in smooth metrics which
approach the frozen metric of finite regularity. For all harmonics of the cross pairing and the
nonzero harmonics of the diagonal pairings, the pairing in the smooth metric is at most `κ` in the
limit along the sequence, if the smooth metric is close enough. -/
theorem eventually_norm_vanishCloseLowSesquilinear_le (hc : 0 < c) (hE : 0 ≤ E)
    (hB : ContDiff ℝ 8 B) (hS : VanishCloseLowScales δ phase H θ)
    (hA : VanishCloseLowActualMetric outer c D B phase A) (hζ : ContDiff ℝ ∞ ζ)
    (hζ₁ : ∀ κ ∈ Icc (0 : ℝ) (1 / 8), 0 < ζ κ ∧ |2 * (κ * ζ κ)| < 1 / 2)
    (Q : VanishCloseLowActualRows ho c B phase H θ A ζ G y L E R) {B' : ℕ → Metric₃}
    (hB' : ∀ l, ContDiff ℝ ∞ (B' l))
    (hEll : ∀ l, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' l (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ l in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ Metric.closedBall (0 : Space) (outer + 1),
        ‖iteratedFDeriv ℝ j (fun x ↦ B' l (p, x)) y - iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {Y : Bool → ℕ → FT → ℂ} {α : ℂ} (hYm : ∀ j k, Measurable (Y j k))
    (hY₂ : ∀ j k, MemLp (Y j k) 2 MFT)
    (hY : ∀ j k, Y j k =ᵐ[MFT] fun x ↦ α * y j k (x.1, (2 * Real.pi) • x.2))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (n : ℤ) (i j : Bool)
    (hij : n ≠ 0 ∨ i ≠ j) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ l in atTop, ∀ᶠ k in atTop, ‖vanishCloseLowSesquilinear ho (B' l) phase H θ
      (vanishCloseLowTest f) n (Y i) (Y j) k‖ ≤ κ := by
  obtain ⟨u₁, hu₀, hu₁, hφ₀⟩ := exists_vanishCloseLowTest_slot hfc hfs
  have hφ := (lowPreSlotTest_spec hf hfs).1
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  obtain ⟨g, γ, hg, hγ, hg₀, hid₁, hid₂⟩ := exists_lowActual_divided hφ hu₁ hφ₀ hζ hζ₁ n i j hij
  obtain ⟨ε₀, hε₀, hforce⟩ := Q.tendsto_forcing u₁ hu₁
  obtain ⟨C, hC, hamp⟩ := exists_norm_shiftAmplitude_le (isCompact_closedBall (0 : Space) (outer + 1))
  obtain ⟨Mi, hMi⟩ := (Q.escape i).2.1
  obtain ⟨Mj, hMj⟩ := (Q.escape j).2.1
  let M := max Mi Mj
  let Z (z : Space) : ℝ := C * J z ^ (4 : ℕ)
  have hZ₀ (z : Space) : 0 ≤ Z z := mul_nonneg hC (pow_nonneg (japaneseBracket_pos z).le _)
  have hZ : Integrable Z ν₀ := integrable_lowActual_bracket_pow_four.const_mul C
  let I₀ := ∫ z, Z z ∂ν₀
  have hI₀ : 0 ≤ I₀ := integral_nonneg hZ₀
  let C₀ := ‖α * conj α * ((2 * Real.pi) ^ 3 : ℝ)⁻¹‖
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  let κ₂ := κ / (2 * (1 + C₀))
  have hκ₂ : 0 < κ₂ := by positivity
  let ε := κ₂ / (2 * (1 + 2 * I₀ * M ^ 2))
  have hMM : 0 ≤ I₀ * M ^ 2 := mul_nonneg hI₀ (sq_nonneg M)
  have hden : 0 < 2 * (1 + 2 * I₀ * M ^ 2) := by linarith only [hMM]
  have hε : 0 < ε := div_pos hκ₂ hden
  have hεκ : 2 * ε * (∫ z, Z z ∂ν₀) * M * M < κ₂ := by
    have h : ε * (2 * (1 + 2 * I₀ * M ^ 2)) = κ₂ := div_mul_cancel₀ _ hden.ne'
    change 2 * ε * I₀ * M * M < κ₂
    nlinarith only [h, hε, mul_nonneg hε.le hMM]
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hS.angle_smooth k).continuous
  filter_upwards [eventually_vanishCloseLowGap_jets_le hA hc hB
    (hu₁.trans vanishCloseLowSlotEnd_lt_one) hg₀ hχ hχK hg hζ lowActual_cutoff_norm_le hS.phase_mem
    hS.scale_pos hB' hEll hclose hε, hclose 0 (Nat.zero_le _) ε₀ hε₀] with l hl hl₀
  obtain ⟨Λ, hΛ⟩ := hl
  have hnear : ∀ p ∈ weylPhaseTorus, ∀ y ∈ Metric.closedBall (0 : Space) (outer + 1),
      ‖B' l (p, y) - B (p, y)‖ ≤ ε₀ := fun p hp y hy ↦ by
    have h := hl₀ p hp y hy
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at h
    exact h
  obtain ⟨C₁, hC₁, hmid⟩ := tendsto_lowActual_midpoint_with_error hc hE hS hA hζ Q (hB' l) (hEll l)
    hu₁ n i j hφ hg hγ hg₀ hid₁ hid₂ (hforce (B' l) (hB' l) (hEll l) hnear i j n g hg hg₀)
  let σ : ℂ := ((lowSheetSign i - lowSheetSign j : ℝ) : ℂ)
  have hσ : ‖σ‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (lowActual_sheet_sub i j).1
  obtain ⟨hqm, hqW, hqb⟩ := lowActual_error_spec (ho := ho) hc hS hA hζ (hB' l) (hEll l) hg n hσ hC₁
  have herr := eventually_norm_integral_midpoint_le
    (q := lowActualErrorAmplitude ho (B' l) phase H θ A ζ g n σ) (u := y i) (v := y j) (M := M) (Λ := Λ)
    (ε := 2 * ε) (Z := Z) (κ := κ₂) hqm hqb (by
      filter_upwards [hΛ] with k hk t ht z x hx
      obtain ⟨hWs, hWK, -⟩ := lowActual_gap_spec (ho := ho) hc hS hA hζ (hB' l) (hEll l) hg k
      refine (hqW k t z x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hamp (a := vanishCloseLowGap (lowPreSpaceCutoff ho)
        lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' l (phase k t, x)) (phase k t) (H k t))
          (hWs t x) (hWK t x)).1 (hk t ht x hx) z) zero_le_two) (by positivity) hZ₀ hZ (Q.measurable_field i)
    (Q.measurable_field j) (Q.forward i) (Q.escape i) (Q.escape j)
    (fun k ↦ (hMi k).trans (le_max_left _ _)) (fun k ↦ (hMj k).trans (le_max_right _ _)) hεκ
  filter_upwards [herr, (tendsto_zero_iff_norm_tendsto_zero.1 hmid).eventually_le_const hκ₂]
    with k hk₁ hk₂
  rw [vanishCloseLowSesquilinear_eq_midpoint hc (hEll l) (hB' l) (fun k ↦ (hθc k).measurable)
    (fun k ↦ (hS.phase_smooth k).continuous) hS.phase_mem (fun k ↦ (hS.scale_smooth k).continuous)
    (fun k a ↦ (hS.scale_pos k a).le) hf hφ n (Q.measurable_field i) (Q.measurable_field j)
    (Q.escape i).1 (Q.escape j).1 (hYm i) (hYm j) (hY₂ i) (hY₂ j) (hY i) (hY j) k, norm_mul]
  have h₁ : ‖∫ x, highPhysicalMidpointKernel id
      (lowPreFullAmplitude ho (B' l) phase H θ (lowPreSlotTest f) n k) (y i k) (y j k) x
        ∂(Measure.prod ν₀ MFT)‖ ≤ κ₂ + κ₂ := by
    rw [lowActual_full_eq hc hS hA hζ (hB' l) (hEll l) hφ hg n hσ hC₁ k (Q.measurable_field i k)
      (Q.measurable_field j k) ((Q.escape i).1 k) ((Q.escape j).1 k)]
    exact (norm_sub_le _ _).trans (add_le_add hk₂ hk₁)
  calc _ ≤ C₀ * (κ₂ + κ₂) := mul_le_mul_of_nonneg_left h₁ hC₀
    _ ≤ (1 + C₀) * (κ₂ + κ₂) := by gcongr; linarith only
    _ = κ := by
      dsimp only [κ₂]
      field_simp
      ring

end NLW

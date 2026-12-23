module

public import NLW.Scalar.ControlIntervals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import NLW.Scalar.CopyWeights

/-! # Mixing two scalar controls

Each copy contributes to the common affine velocity and rate in proportion to
its density with respect to the sum. At an endpoint of the weight interval only
the corresponding copy needs to satisfy the control constraint.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {n : ℕ} {K : Set (Fin n → ℝ)} {S : Set ((Fin n → ℝ) × ℝ)}
variable {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}

/-- A continuous real function of state and control is integrable along an
almost everywhere admissible control under a finite measure on a compact graph. -/
theorem integrable_of_ae_mem_controlInterval
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {u : (Fin n → ℝ) → ℝ}
    {F : (Fin n → ℝ) × ℝ → ℝ} (hS : IsCompact S) (hF : Continuous F)
    (hu : AEMeasurable u μ) (hμ : ∀ᵐ x ∂μ, u x ∈ controlInterval S x) :
    Integrable (fun x ↦ F (x, u x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_controlIntervalGraph hS).bddAbove_image hF.norm.continuousOn
  refine Integrable.of_bound
    (hF.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hu)).aestronglyMeasurable C ?_
  exact hμ.mono fun x hx ↦ hC ⟨(x, u x), hx, rfl⟩

variable {μ₁ μ₂ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
variable {u₁ u₂ : (Fin n → ℝ) → ℝ}

/-- Given complementary weights that transfer integrals and almost everywhere
properties, blend the two controls and preserve the sum of the weak transport
pairings. Each original and mixed pairing is integrable. -/
theorem exists_control_mix_of_weights
    (hS : IsCompact S)
    (hA : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ A p.1 p.2))
    (hu₁ : Measurable u₁) (hu₂ : Measurable u₂)
    (hμ₁ : ∀ᵐ x ∂μ₁, x ∈ K ∧ u₁ x ∈ controlInterval S x)
    (hμ₂ : ∀ᵐ x ∂μ₂, x ∈ K ∧ u₂ x ∈ controlInterval S x)
    {w : (Fin n → ℝ) → ℝ} (hw : Measurable w)
    (hwI : ∀ᵐ x ∂(μ₁ + μ₂), w x ∈ Icc (0 : ℝ) 1)
    (hae₁ : ∀ p : (Fin n → ℝ) → Prop, (∀ᵐ x ∂μ₁, p x) →
      ∀ᵐ x ∂(μ₁ + μ₂), 0 < w x → p x)
    (hae₂ : ∀ p : (Fin n → ℝ) → Prop, (∀ᵐ x ∂μ₂, p x) →
      ∀ᵐ x ∂(μ₁ + μ₂), 0 < 1 - w x → p x)
    (hweight₁ : ∀ g : (Fin n → ℝ) → ℝ, Integrable g μ₁ →
      Integrable (fun x ↦ w x * g x) (μ₁ + μ₂) ∧
      (∫ x, w x * g x ∂(μ₁ + μ₂)) = ∫ x, g x ∂μ₁)
    (hweight₂ : ∀ g : (Fin n → ℝ) → ℝ, Integrable g μ₂ →
      Integrable (fun x ↦ (1 - w x) * g x) (μ₁ + μ₂) ∧
      (∫ x, (1 - w x) * g x ∂(μ₁ + μ₂)) = ∫ x, g x ∂μ₂) :
    ∃ u : (Fin n → ℝ) → ℝ, Measurable u ∧
      (∀ᵐ x ∂(μ₁ + μ₂), x ∈ K ∧ u x ∈ controlInterval S x) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
        Integrable (fun x ↦ fderiv ℝ f x (A x (u₁ x)).1 + (A x (u₁ x)).2 * f x) μ₁ ∧
        Integrable (fun x ↦ fderiv ℝ f x (A x (u₂ x)).1 + (A x (u₂ x)).2 * f x) μ₂ ∧
        Integrable (fun x ↦ fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x) (μ₁ + μ₂) ∧
        (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂(μ₁ + μ₂)) =
          (∫ x, fderiv ℝ f x (A x (u₁ x)).1 + (A x (u₁ x)).2 * f x ∂μ₁) +
          (∫ x, fderiv ℝ f x (A x (u₂ x)).1 + (A x (u₂ x)).2 * f x ∂μ₂) := by
  let u (x : Fin n → ℝ) := AffineMap.lineMap (u₂ x) (u₁ x) (w x)
  have hu : Measurable u := by
    simp only [u, AffineMap.lineMap_apply_ring]
    fun_prop
  have hK : ∀ᵐ x ∂(μ₁ + μ₂), x ∈ K :=
    ae_add_measure_iff.mpr ⟨hμ₁.mono fun _ hx ↦ hx.1, hμ₂.mono fun _ hx ↦ hx.1⟩
  have hinterval : ∀ᵐ x ∂(μ₁ + μ₂), u x ∈ controlInterval S x := by
    filter_upwards [hwI, hae₁ _ (hμ₁.mono fun _ hx ↦ hx.2),
      hae₂ _ (hμ₂.mono fun _ hx ↦ hx.2)] with x hx h₁ h₂
    rcases eq_or_lt_of_le hx.1 with hzero | hpos
    · simpa only [u, ← hzero, AffineMap.lineMap_apply_zero] using
        h₂ (by rw [← hzero, sub_zero]; exact zero_lt_one)
    rcases eq_or_lt_of_le hx.2 with hone | hlt
    · simpa only [u, hone, AffineMap.lineMap_apply_one] using
        h₁ (by rw [hone]; exact zero_lt_one)
    exact (convex_controlInterval x).segment_subset (h₂ (sub_pos.mpr hlt)) (h₁ hpos)
      (lineMap_mem_segment ℝ _ _ hx)
  refine ⟨u, hu, hK.and hinterval, ?_⟩
  intro f hf
  let F (p : (Fin n → ℝ) × ℝ) := fderiv ℝ f p.1 (A p.1 p.2).1 + (A p.1 p.2).2 * f p.1
  have hF : Continuous F :=
    (((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply hA.fst).add
      (hA.snd.mul (hf.continuous.comp continuous_fst))
  have h₁ : Integrable (fun x ↦ F (x, u₁ x)) μ₁ :=
    integrable_of_ae_mem_controlInterval hS hF hu₁.aemeasurable (hμ₁.mono fun _ hx ↦ hx.2)
  have h₂ : Integrable (fun x ↦ F (x, u₂ x)) μ₂ :=
    integrable_of_ae_mem_controlInterval hS hF hu₂.aemeasurable (hμ₂.mono fun _ hx ↦ hx.2)
  have hmix : Integrable (fun x ↦ F (x, u x)) (μ₁ + μ₂) :=
    integrable_of_ae_mem_controlInterval hS hF hu.aemeasurable hinterval
  obtain ⟨hw₁, heq₁⟩ := hweight₁ _ h₁
  obtain ⟨hw₂, heq₂⟩ := hweight₂ _ h₂
  refine ⟨h₁, h₂, hmix, ?_⟩
  change (∫ x, F (x, u x) ∂(μ₁ + μ₂)) =
    (∫ x, F (x, u₁ x) ∂μ₁) + (∫ x, F (x, u₂ x) ∂μ₂)
  have hblend (x : Fin n → ℝ) :
      F (x, u x) = w x * F (x, u₁ x) + (1 - w x) * F (x, u₂ x) := by
    dsimp only [F, u]
    rw [(A x).apply_lineMap, AffineMap.fst_lineMap, AffineMap.snd_lineMap,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hblend]
  rw [integral_add hw₁ hw₂, heq₁, heq₂]

/-- If the two weak stationarity pairings sum to zero, the sum measure has a
single measurable admissible control satisfying ambient weak stationarity.
The original controls may be only almost everywhere measurable on their own copies. -/
theorem exists_control_mix_of_ambient_weak_stationarity
    (hS : IsCompact S)
    (hA : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ A p.1 p.2))
    (hu₁ : AEMeasurable u₁ μ₁) (hu₂ : AEMeasurable u₂ μ₂)
    (hμ₁ : ∀ᵐ x ∂μ₁, x ∈ K ∧ u₁ x ∈ controlInterval S x)
    (hμ₂ : ∀ᵐ x ∂μ₂, x ∈ K ∧ u₂ x ∈ controlInterval S x)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (A x (u₁ x)).1 + (A x (u₁ x)).2 * f x ∂μ₁) +
      (∫ x, fderiv ℝ f x (A x (u₂ x)).1 + (A x (u₂ x)).2 * f x ∂μ₂) = 0) :
    ∃ u : (Fin n → ℝ) → ℝ, Measurable u ∧
      (∀ᵐ x ∂(μ₁ + μ₂), x ∈ K ∧ u x ∈ controlInterval S x) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
        (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂(μ₁ + μ₂)) = 0 := by
  have hmk₁ : ∀ᵐ x ∂μ₁, x ∈ K ∧ hu₁.mk u₁ x ∈ controlInterval S x := by
    filter_upwards [hμ₁, hu₁.ae_eq_mk] with x hx heq
    simpa only [← heq] using hx
  have hmk₂ : ∀ᵐ x ∂μ₂, x ∈ K ∧ hu₂.mk u₂ x ∈ controlInterval S x := by
    filter_upwards [hμ₂, hu₂.ae_eq_mk] with x hx heq
    simpa only [← heq] using hx
  obtain ⟨u, hu, hμ, hpairing⟩ :=
    exists_control_mix_of_weights hS hA hu₁.measurable_mk hu₂.measurable_mk hmk₁ hmk₂
      (measurable_copyWeight μ₁ μ₂) (ae_of_all _ (copyWeight_mem_Icc μ₁ μ₂))
      (fun _ hp ↦ (ae_copyWeight_pos_iff μ₁ μ₂).mp hp)
      (fun _ hp ↦ (ae_one_sub_copyWeight_pos_iff μ₁ μ₂).mp hp)
      (fun g hg ↦
        ⟨(copyWeight_integrable_integral μ₁ μ₂ g).1.mpr hg,
          (copyWeight_integrable_integral μ₁ μ₂ g).2.symm⟩)
      (fun g hg ↦
        ⟨(one_sub_copyWeight_integrable_integral μ₁ μ₂ g).1.mpr hg,
          (one_sub_copyWeight_integrable_integral μ₁ μ₂ g).2.symm⟩)
  refine ⟨u, hu, hμ, fun f hf ↦ (hpairing f hf).2.2.2.trans ?_⟩
  refine (congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)).trans (hweak f hf)
  · filter_upwards [hu₁.ae_eq_mk] with x hx
    simp only [hx]
  · filter_upwards [hu₂.ae_eq_mk] with x hx
    simp only [hx]

end NLW

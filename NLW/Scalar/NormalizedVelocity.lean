module

public import NLW.Scalar.MollifiedDivergence
public import NLW.Scalar.SmoothPositiveDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Normalization of mollified currents

Adding a smooth nonnegative density makes the denominator positive on the
topological support of the mollified current. The normalized field is locally
zero at every zero of the denominator, and the weighted divergence identity
holds on the entire coordinate space.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {η b : (Fin n → ℝ) → ℝ}
  {K : Set (Fin n → ℝ)} {r τ : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : (Fin n → ℝ) → F}

/-- A mollified density diluted by an auxiliary density of relative mass `τ`. -/
@[expose] noncomputable def mollifiedMixtureDensity (μ : Measure (Fin n → ℝ))
    (η b : (Fin n → ℝ) → ℝ) (τ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (mollifiedDensity μ η x + τ * b x) / (1 + τ)

/-- The mollified weighted current divided by the undivided mixture density.
The inverse of zero gives the zero extension. -/
@[expose] noncomputable def normalizedMollifiedWeighted (μ : Measure (Fin n → ℝ))
    (η b : (Fin n → ℝ) → ℝ) (τ : ℝ) (w : (Fin n → ℝ) → F) (x : Fin n → ℝ) : F :=
  (mollifiedDensity μ η x + τ * b x)⁻¹ • mollifiedWeighted μ η w x

/-- The constant unit weight yields the mollified density. -/
theorem mollifiedWeighted_one_eq_density :
    mollifiedWeighted μ η (fun _ => (1 : ℝ)) = mollifiedDensity μ η := by
  funext x
  simp only [mollifiedWeighted, mollifiedDensity, smul_eq_mul, mul_one]

/-- The mollified density is nonnegative for a nonnegative kernel. -/
theorem mollifiedDensity_nonneg (hη₀ : ∀ x, 0 ≤ η x) (x : Fin n → ℝ) :
    0 ≤ mollifiedDensity μ η x :=
  integral_nonneg fun y => hη₀ (x - y)

/-- The mixture density is smooth when the kernel and auxiliary density are smooth. -/
theorem contDiff_mollifiedMixtureDensity [IsFiniteMeasure μ] (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (mollifiedMixtureDensity μ η b τ) := by
  have hρ := contDiff_mollifiedWeighted (μ := μ) hη hηc (integrable_const (1 : ℝ))
  rw [mollifiedWeighted_one_eq_density] at hρ
  exact (hρ.add (contDiff_const.mul hb)).div_const _

/-- The mixture density has compact support for a compactly carried measure,
a kernel supported in a ball, and a compactly supported auxiliary density. -/
theorem hasCompactSupport_mollifiedMixtureDensity (hK : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r) (hbc : HasCompactSupport b) :
    HasCompactSupport (mollifiedMixtureDensity μ η b τ) := by
  have hρc : HasCompactSupport (mollifiedDensity μ η) :=
    (hK.cthickening (r := r)).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mollifiedDensity_subset_cthickening hμ hηr)
  have h := hρc.add (hbc.smul_left (f := fun _ : Fin n → ℝ => τ))
  rw [show mollifiedMixtureDensity μ η b τ =
    (fun _ : Fin n → ℝ => (1 + τ)⁻¹) •
      (mollifiedDensity μ η + (fun _ : Fin n → ℝ => τ) • b) by
      funext x
      exact div_eq_inv_mul _ _]
  exact h.smul_left

/-- A nonnegative auxiliary density and kernel yield a nonnegative mixture. -/
theorem mollifiedMixtureDensity_nonneg (hη₀ : ∀ x, 0 ≤ η x) (hb₀ : ∀ x, 0 ≤ b x)
    (hτ : 0 ≤ τ) (x : Fin n → ℝ) : 0 ≤ mollifiedMixtureDensity μ η b τ x :=
  div_nonneg (add_nonneg (mollifiedDensity_nonneg hη₀ x) (mul_nonneg hτ (hb₀ x)))
    (add_nonneg zero_le_one hτ)

/-- The mixture has mass one when the input measure, kernel and auxiliary density
all have mass one. -/
theorem integral_mollifiedMixtureDensity [IsProbabilityMeasure μ]
    (hη : Integrable η) (hb : Integrable b) (hηm : (∫ x, η x) = 1)
    (hbm : (∫ x, b x) = 1) (hτ : 0 ≤ τ) :
    (∫ x, mollifiedMixtureDensity μ η b τ x) = 1 := by
  have hconst : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μ := integrable_const _
  have hconv : Integrable
      ((fun _ : Fin n → ℝ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] η) :=
    (hconst.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hη).integral_prod_left
  rw [show mollifiedMixtureDensity μ η b τ =
    (fun x => (mollifiedDensity μ η x + τ * b x) / (1 + τ)) from rfl,
    integral_div, mollifiedDensity_eq_convolution,
    integral_add hconv (hb.const_mul τ), integral_convolution _ hconst hη, hηm,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    ContinuousLinearMap.mul_apply', integral_const_mul, hbm]
  simp only [mul_one]
  exact div_self (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hτ))

/-- The norm of a mollified current is bounded by its mass density times the
almost-everywhere bound of the original weight. -/
theorem norm_mollifiedWeighted_le_density_mul [IsFiniteMeasure μ]
    (hη : Continuous η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hw : Integrable w μ) {M : ℝ} (hwb : ∀ᵐ y ∂μ, ‖w y‖ ≤ M) (x : Fin n → ℝ) :
    ‖mollifiedWeighted μ η w x‖ ≤ M * mollifiedDensity μ η x := by
  have hi : Integrable (fun y => η (x - y)) μ := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_mollifiedWeighted hη hηc (integrable_const (1 : ℝ) (μ := μ)) x
  calc
    _ ≤ ∫ y, ‖η (x - y) • w y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * η (x - y) ∂μ := by
      apply integral_mono_ae (integrable_mollifiedWeighted hη hηc hw x).norm (hi.const_mul M)
      filter_upwards [hwb] with y hy
      rw [norm_smul, Real.norm_of_nonneg (hη₀ _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hy (hη₀ _)
    _ = _ := integral_const_mul M _

/-- Mollified weighted currents vanish outside the open thickening of the support
of the input measure, regardless of the weight. -/
theorem tsupport_mollifiedWeighted_subset_cthickening
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r) :
    tsupport (mollifiedWeighted μ η w) ⊆ cthickening r K := by
  apply (closure_mono (t := thickening r K) ?_).trans (closure_thickening_subset_cthickening r K)
  intro x hx
  by_contra hxt
  apply hx
  unfold mollifiedWeighted
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with y hy
  have hηz : η (x - y) = 0 := by
    by_contra hn
    have hball : x - y ∈ ball (0 : Fin n → ℝ) r := hηr hn
    rw [mem_ball, dist_zero_right, ← dist_eq_norm] at hball
    exact hxt (mem_thickening_iff.mpr ⟨y, hy, hball⟩)
  change η (x - y) • w y = 0
  rw [hηz, zero_smul]

/-- Normalization does not enlarge the topological support of the current. -/
theorem tsupport_normalizedMollifiedWeighted_subset :
    tsupport (normalizedMollifiedWeighted μ η b τ w) ⊆ tsupport (mollifiedWeighted μ η w) :=
  tsupport_smul_subset_right _ _

/-- The normalized current is compactly supported in the closed thickening. -/
theorem hasCompactSupport_normalizedMollifiedWeighted (hK : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r) :
    HasCompactSupport (normalizedMollifiedWeighted μ η b τ w) :=
  (hK.cthickening (r := r)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_normalizedMollifiedWeighted_subset.trans
      (tsupport_mollifiedWeighted_subset_cthickening hμ hηr))

private theorem mixture_pos_on_tsupport (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r)
    (hη₀ : ∀ x, 0 ≤ η x) (hbpos : ∀ x ∈ cthickening r K, 0 < b x)
    (hτ : 0 < τ) {x : Fin n → ℝ} (hx : x ∈ tsupport (mollifiedWeighted μ η w)) :
    0 < mollifiedDensity μ η x + τ * b x :=
  add_pos_of_nonneg_of_pos (mollifiedDensity_nonneg hη₀ x)
    (mul_pos hτ (hbpos x (tsupport_mollifiedWeighted_subset_cthickening hμ hηr hx)))

/-- The normalized mollified current is smooth. At a zero of the denominator,
the numerator vanishes on a neighborhood by the support condition. -/
theorem contDiff_normalizedMollifiedWeighted [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηr : support η ⊆ ball 0 r) (hη₀ : ∀ x, 0 ≤ η x) (hb : ContDiff ℝ ∞ b)
    (hbpos : ∀ x ∈ cthickening r K, 0 < b x) (hτ : 0 < τ) (hw : Integrable w μ) :
    ContDiff ℝ ∞ (normalizedMollifiedWeighted μ η b τ w) := by
  have hρ := contDiff_mollifiedWeighted (μ := μ) hη hηc (integrable_const (1 : ℝ))
  rw [mollifiedWeighted_one_eq_density] at hρ
  have hd : ContDiff ℝ ∞ (fun x => mollifiedDensity μ η x + τ * b x) :=
    hρ.add (contDiff_const.mul hb)
  have hn := contDiff_mollifiedWeighted hη hηc hw
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : mollifiedDensity μ η x + τ * b x = 0
  · have hout : x ∉ tsupport (mollifiedWeighted μ η w) :=
      fun hs => (mixture_pos_on_tsupport hμ hηr hη₀ hbpos hτ hs).ne' hx
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
    change mollifiedWeighted μ η w y = 0 at hy
    rw [normalizedMollifiedWeighted, hy, smul_zero]
  · exact (hd.contDiffAt.inv hx).smul hn.contDiffAt

/-- Diluting by a nonnegative density preserves the global norm bound. -/
theorem norm_normalizedMollifiedWeighted_le [IsFiniteMeasure μ]
    (hη : Continuous η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hb₀ : ∀ x, 0 ≤ b x) (hτ : 0 ≤ τ) (hw : Integrable w μ)
    {M : ℝ} (hM : 0 ≤ M) (hwb : ∀ᵐ y ∂μ, ‖w y‖ ≤ M) (x : Fin n → ℝ) :
    ‖normalizedMollifiedWeighted μ η b τ w x‖ ≤ M := by
  have hle := le_add_of_nonneg_right (a := mollifiedDensity μ η x) (mul_nonneg hτ (hb₀ x))
  have hd := (mollifiedDensity_nonneg hη₀ x).trans hle
  rcases hd.eq_or_lt with hzero | hpos
  · simpa only [normalizedMollifiedWeighted, ← hzero, inv_zero, zero_smul, norm_zero] using hM
  · rw [normalizedMollifiedWeighted, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd),
      ← div_eq_inv_mul]
    exact (div_le_iff₀ hpos).mpr
      ((norm_mollifiedWeighted_le_density_mul hη hηc hη₀ hw hwb x).trans
        (mul_le_mul_of_nonneg_left hle hM))

/-- The mollified weight of one is the original share of the mixture. -/
theorem normalizedMollifiedWeighted_one_apply (x : Fin n → ℝ) :
    normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x =
      mollifiedDensity μ η x / (mollifiedDensity μ η x + τ * b x) := by
  rw [normalizedMollifiedWeighted, mollifiedWeighted_one_eq_density, smul_eq_mul, div_eq_inv_mul]

/-- Normalizing by the mixture multiplies the original normalized current by
the original share. The formula includes points where the convolution density vanishes. -/
theorem normalizedMollifiedWeighted_eq_share_smul [IsFiniteMeasure μ]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hη : Continuous η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (x : Fin n → ℝ) :
    normalizedMollifiedWeighted μ η b τ w x =
      normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x •
        mollifiedVelocity μ η w x := by
  rw [normalizedMollifiedWeighted_one_apply]
  by_cases hx : mollifiedDensity μ η x = 0
  · have hi : Integrable (fun y => η (x - y)) μ := by
      simpa only [smul_eq_mul, mul_one] using
        integrable_mollifiedWeighted hη hηc (integrable_const (1 : ℝ) (μ := μ)) x
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun y => hη₀ (x - y)) hi).mp hx
    have hwz : mollifiedWeighted μ η w x = 0 := by
      unfold mollifiedWeighted
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with y hy
      change η (x - y) = 0 at hy
      change η (x - y) • w y = 0
      rw [hy, zero_smul]
    rw [normalizedMollifiedWeighted, hwz, smul_zero, hx, zero_div, zero_smul]
  · rw [normalizedMollifiedWeighted, mollifiedVelocity, smul_smul, div_eq_inv_mul,
      mul_assoc, mul_inv_cancel₀ hx, mul_one, mollifiedWeighted]

/-- Multiplying by the mixture density recovers the mollified current divided
by the total mass factor, including at zero density. -/
theorem mollifiedMixtureDensity_smul_normalizedMollifiedWeighted
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r) (hη₀ : ∀ x, 0 ≤ η x)
    (hbpos : ∀ x ∈ cthickening r K, 0 < b x) (hτ : 0 < τ) (x : Fin n → ℝ) :
    mollifiedMixtureDensity μ η b τ x • normalizedMollifiedWeighted μ η b τ w x =
      (1 + τ)⁻¹ • mollifiedWeighted μ η w x := by
  by_cases hx : mollifiedDensity μ η x + τ * b x = 0
  · have hout : x ∉ tsupport (mollifiedWeighted μ η w) :=
      fun hs => (mixture_pos_on_tsupport hμ hηr hη₀ hbpos hτ hs).ne' hx
    rw [normalizedMollifiedWeighted, image_eq_zero_of_notMem_tsupport hout, smul_zero,
      smul_zero, smul_zero]
  · rw [mollifiedMixtureDensity, normalizedMollifiedWeighted, smul_smul, div_eq_inv_mul,
      mul_assoc, mul_inv_cancel₀ hx, mul_one]

/-- The normalized velocity and source satisfy the exact divergence equation
with the mixture density, everywhere in the ambient coordinate space. -/
theorem coordinateDivergence_normalizedMollifiedWeighted
    {Z : (Fin n → ℝ) → (Fin n → ℝ)} {q : (Fin n → ℝ) → ℝ}
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηr : support η ⊆ ball 0 r) (hη₀ : ∀ x, 0 ≤ η x)
    (hbpos : ∀ x ∈ cthickening r K, 0 < b x) (hτ : 0 < τ)
    (hZ : Integrable Z μ) (hq : Integrable q μ)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, fderiv ℝ f y (Z y) + q y * f y ∂μ) = 0) (x : Fin n → ℝ) :
    coordinateDivergence
      (fun y => mollifiedMixtureDensity μ η b τ y • normalizedMollifiedWeighted μ η b τ Z y) x =
      mollifiedMixtureDensity μ η b τ x * normalizedMollifiedWeighted μ η b τ q x := by
  have hflux := funext (mollifiedMixtureDensity_smul_normalizedMollifiedWeighted
    (w := Z) hμ hηr hη₀ hbpos hτ)
  have hsource := mollifiedMixtureDensity_smul_normalizedMollifiedWeighted
    (w := q) hμ hηr hη₀ hbpos hτ x
  rw [hflux, ← smul_eq_mul, hsource]
  have hd := (contDiff_mollifiedWeighted hη hηc hZ).differentiable (by simp) x
  have hdiv := coordinateDivergence_mollifiedWeighted hη hηc hZ hq hweak x
  unfold coordinateDivergence at hdiv ⊢
  rw [fderiv_fun_const_smul hd]
  change (∑ i, (1 + τ)⁻¹ * fderiv ℝ (mollifiedWeighted μ η Z) x (Pi.single i 1) i) = _
  rw [← Finset.mul_sum, hdiv, smul_eq_mul]

/-- The coordinate space has a smooth compactly supported probability density
strictly positive on any specified closed thickening of a compact set. -/
theorem exists_smooth_probability_density_pos_on_cthickening_pi (hK : IsCompact K) :
    ∃ b : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x) ∧ (∫ x, b x) = 1 ∧ ∀ x ∈ cthickening r K, 0 < b x := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨g, hg, hgc, hg₀, _, hgpos⟩ :=
    exists_smooth_probability_density_pos_on_cthickening
      (((hK.cthickening (r := r)).image e.continuous).insert (e 0))
  let f : (Fin n → ℝ) → ℝ := g ∘ e
  have hf : ContDiff ℝ ∞ f := hg.comp e.toContinuousLinearMap.contDiff
  have hfc : HasCompactSupport f := hgc.comp_homeomorph e.toHomeomorph
  have hfpos (x : Fin n → ℝ) (hx : x ∈ insert 0 (cthickening r K)) : 0 < f x := by
    apply hgpos _ (self_subset_cthickening _ _)
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hmass : 0 < ∫ x, f x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => hg₀ (e x)) hfi).mpr
    exact hf.continuous.isOpen_support.measure_pos volume
      ⟨0, (hfpos 0 (Set.mem_insert _ _)).ne'⟩
  refine ⟨fun x => f x / ∫ y, f y, hf.div_const _, ?_,
    fun x => div_nonneg (hg₀ (e x)) hmass.le, ?_, ?_⟩
  · rw [show (fun x => f x / ∫ y, f y) =
      (fun _ : Fin n → ℝ => (∫ y, f y)⁻¹) • f by
        funext x
        exact div_eq_inv_mul _ _]
    exact hfc.smul_left
  · rw [integral_div, div_self hmass.ne']
  · exact fun x hx => div_pos (hfpos x (Set.mem_insert_of_mem _ hx)) hmass

end NLW

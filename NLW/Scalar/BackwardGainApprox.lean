module

public import NLW.Scalar.BackwardGain

import NLW.Scalar.BackwardEnergy
import NLW.Scalar.BackwardKernel
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Backward Sobolev gain by approximation

Weighted backward estimates on the approximants give joint square integrability
of their almost everywhere Fourier limits by Fatou's lemma.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal Topology

local notation "timeMeasure" => (fun b : ℝ ↦ Measure.restrict volume (Ioi b))
local notation "spaceTimeMeasure" => (fun b : ℝ ↦ Measure.prod (timeMeasure b) (volume : Measure Space))

private theorem lpNorm_two_prod_eq_slice {b : ℝ} {f : ℝ × Space → ℂ}
    (hf : Measurable f) (hLp : MemLp f 2 (spaceTimeMeasure b)) :
    lpNorm f 2 (spaceTimeMeasure b) = lpNorm (fun t ↦ lpNorm (fun ξ ↦ f (t, ξ)) 2 volume) 2 (timeMeasure b) := by
  have hs (t : ℝ) : Measurable (fun ξ ↦ f (t, ξ)) := hf.comp measurable_prodMk_left
  have htime := (memLp_two_prod_iff_slice hf).mp hLp
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  congr 1
  apply ENNReal.rpow_left_injective (x := 2) (by norm_num)
  calc
    _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂spaceTimeMeasure b :=
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hLp.aestronglyMeasurable
    _ = ∫⁻ t, ∫⁻ ξ, ‖f (t, ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂timeMeasure b :=
      lintegral_prod _ (ENNReal.continuous_rpow_const.measurable.comp hf.eNorm).aemeasurable
    _ = ∫⁻ t, ‖lpNorm (fun ξ ↦ f (t, ξ)) 2 volume‖ₑ ^ (2 : ℝ) ∂timeMeasure b := by
      apply lintegral_congr_ae
      filter_upwards [htime.1] with t ht
      calc
        _ = eLpNorm (fun ξ ↦ f (t, ξ)) 2 volume ^ (2 : ℝ) :=
          (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (hs t).aestronglyMeasurable).symm
        _ = _ := by rw [← ofReal_lpNorm ht, Real.eNorm_eq_ofReal lpNorm_nonneg]
    _ = _ := (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
      htime.2.aestronglyMeasurable).symm

private theorem memLp_two_of_ae_tendsto_of_eventually_lpNorm_le
    {b M : ℝ} {f : ℕ → ℝ × Space → ℂ} {u : ℝ × Space → ℂ}
    (hf : ∀ i, MemLp (f i) 2 (spaceTimeMeasure b)) (hu : Measurable u)
    (hlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ f i x) atTop (𝓝 (u x)))
    (hM : ∀ᶠ i in atTop, lpNorm (f i) 2 (spaceTimeMeasure b) ≤ M) :
    MemLp u 2 (spaceTimeMeasure b) := by
  apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ (hf i).aestronglyMeasurable)
    u hu.aestronglyMeasurable hlim).trans ?_
  apply liminf_le_of_frequently_le'
  refine (hM.mono fun i hi ↦ ?_).frequently
  rw [← ofReal_lpNorm (hf i)]
  exact ENNReal.ofReal_le_ofReal hi

variable {h δ b : ℝ}

local notation "H" => (sourceScheduleScale h δ)
local notation "weight" => (fun (A : ℝ) (k : ℕ) (x : ℝ × Space) ↦
  H (Prod.fst x) ^ (-A) * japaneseBracket (Prod.snd x) ^ k)
local notation "W" => (fun (A : ℝ) (k : ℕ) (u : ℝ × Space → ℂ) (x : ℝ × Space) ↦
  weight A k x • u x)

private theorem measurable_bracket_profile (k : ℕ) {u : ℝ × Space → ℂ}
    (hu : Measurable u) :
    Measurable (fun x ↦ japaneseBracket x.2 ^ k • u x) :=
  ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const k).smul hu

private theorem measurable_sobolev_slice_norm (k : ℕ) {u : ℝ × Space → ℂ}
    (hu : Measurable u) : Measurable (scalarSobolevSliceNorm k u) :=
  measurable_lpNorm_slice (f := fun t ξ ↦ japaneseBracket ξ ^ k • u (t, ξ))
    (measurable_bracket_profile k hu) 2

private theorem measurable_scale_weight (hh : 0 < h) (A : ℝ) :
    Measurable (fun t ↦ H t ^ (-A)) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
    (fun t ↦ Or.inl (mul_pos hh (Real.exp_pos (-δ * t))).ne')).measurable

private theorem measurable_weighted_profile (hh : 0 < h) (A : ℝ) (k : ℕ)
    {u : ℝ × Space → ℂ} (hu : Measurable u) : Measurable (W A k u) := by
  simp only [mul_smul]
  exact ((measurable_scale_weight (δ := δ) hh A).comp measurable_fst).smul
    (measurable_bracket_profile k hu)

private theorem memLp_weighted_profile_iff (hh : 0 < h) (A : ℝ) (k : ℕ)
    {u : ℝ × Space → ℂ} (hu : Measurable u) :
    MemLp (W A k u) 2 (spaceTimeMeasure b) ↔
      (∀ᵐ t ∂timeMeasure b, MemLp (fun ξ ↦ japaneseBracket ξ ^ k • u (t, ξ)) 2 volume) ∧
      MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm k u t) 2 (timeMeasure b) := by
  simpa only [mul_smul, scalarSobolevSliceNorm] using
    memLp_two_prod_smul_iff_slice (μ := timeMeasure b) (w := fun t ↦ H t ^ (-A))
      (measurable_bracket_profile k hu) (measurable_scale_weight hh A)
      (Eventually.of_forall fun t ↦ Real.rpow_pos_of_pos (mul_pos hh (Real.exp_pos (-δ * t))) _)

private theorem lpNorm_weighted_profile_eq (hh : 0 < h) (A : ℝ) (k : ℕ)
    {u : ℝ × Space → ℂ} (hu : Measurable u) (hLp : MemLp (W A k u) 2 (spaceTimeMeasure b)) :
    lpNorm (W A k u) 2 (spaceTimeMeasure b) =
      lpNorm (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm k u t) 2 (timeMeasure b) := by
  rw [lpNorm_two_prod_eq_slice (measurable_weighted_profile hh A k hu) hLp]
  congr 1
  funext t
  simp only [mul_smul]
  change lpNorm (H t ^ (-A) • (fun ξ ↦ japaneseBracket ξ ^ k • u (t, ξ))) 2 volume = _
  have ht : 0 < H t := mul_pos hh (Real.exp_pos _)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  rfl

private theorem hasDerivAt_log_scale_weight (hh : 0 < h) (A t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (H s ^ (-A))) (A * δ) t := by
  have heq : (fun s ↦ Real.log (H s ^ (-A))) =
      fun s ↦ (A * δ) * s + (-A) * Real.log h := by
    funext s
    rw [sourceScheduleScale, Real.log_rpow (mul_pos hh (Real.exp_pos (-δ * s))),
      Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [heq]
  simpa only [mul_one, id_eq] using
    ((hasDerivAt_id t).const_mul (A * δ)).add_const ((-A) * Real.log h)

/-- Above the backward kernel's growth rate plus one, weighted Sobolev
convergence of the sources bounds the approximants uniformly. Fatou's lemma
gives joint weighted square integrability at orders `n + 1` and `n`. -/
theorem weighted_backward_scalar_sobolev_memLp_of_approx
    (hh : 0 < h) {C A : ℝ} (hC : 0 ≤ C) (hslope : C + 1 < A * δ) (n : ℕ)
    {g z dz : ℝ × Space → ℂ} {gSeq zSeq dzSeq : ℕ → ℝ × Space → ℂ}
    (hz : Measurable z) (hdz : Measurable dz)
    (hgSeq : ∀ i, Measurable (gSeq i)) (hzSeq : ∀ i, Measurable (zSeq i))
    (hdzSeq : ∀ i, Measurable (dzSeq i))
    (hzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ zSeq i x) atTop (𝓝 (z x)))
    (hdzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ dzSeq i x) atTop (𝓝 (dz x)))
    (hzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (n + 1) • zSeq i (t, ξ)) 2 volume)
    (hdzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ n • dzSeq i (t, ξ)) 2 volume)
    (hgLp : MemLp (W A n g) 2 (spaceTimeMeasure b))
    (hgdiff : ∀ i, MemLp (W A n (gSeq i - g)) 2 (spaceTimeMeasure b))
    (hgconv : Tendsto (fun i ↦ lpNorm (W A n (gSeq i - g)) 2 (spaceTimeMeasure b)) atTop (𝓝 0))
    (hback : ∀ i, ∀ᵐ t ∂timeMeasure b,
      scalarSobolevSliceNorm (n + 1) (zSeq i) t + scalarSobolevSliceNorm n (dzSeq i) t ≤
        C * ∫ s in Ioi t, Real.exp (C * (s - t)) * scalarSobolevSliceNorm n (gSeq i) s) :
    MemLp (W A (n + 1) z) 2 (spaceTimeMeasure b) ∧ MemLp (W A n dz) 2 (spaceTimeMeasure b) := by
  have hgadd (i : ℕ) : W A n (gSeq i) = W A n g + W A n (gSeq i - g) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, ← smul_add, add_sub_cancel]
  have hsource (i : ℕ) : MemLp (W A n (gSeq i)) 2 (spaceTimeMeasure b) := by
    rw [hgadd i]
    exact hgLp.add (hgdiff i)
  have hsourcenorm : ∀ᶠ i in atTop, lpNorm (W A n (gSeq i)) 2 (spaceTimeMeasure b) ≤
      lpNorm (W A n g) 2 (spaceTimeMeasure b) + 1 := by
    filter_upwards [hgconv.eventually_lt_const zero_lt_one] with i hi
    change lpNorm (W A n (gSeq i)) 2 (spaceTimeMeasure b) ≤ _
    rw [hgadd i]
    exact (lpNorm_add_le hgLp (by norm_num)).trans (add_le_add le_rfl hi.le)
  have hnorm (k : ℕ) (u : ℝ × Space → ℂ) (t : ℝ) :
      ‖scalarSobolevSliceNorm k u t‖ = scalarSobolevSliceNorm k u t :=
    Real.norm_of_nonneg lpNorm_nonneg
  have hest (i : ℕ) :
      MemLp (W A (n + 1) (zSeq i)) 2 (spaceTimeMeasure b) ∧ MemLp (W A n (dzSeq i)) 2 (spaceTimeMeasure b) ∧
      lpNorm (W A (n + 1) (zSeq i)) 2 (spaceTimeMeasure b) + lpNorm (W A n (dzSeq i)) 2 (spaceTimeMeasure b) ≤
        (2 * C) * lpNorm (W A n (gSeq i)) 2 (spaceTimeMeasure b) := by
    obtain ⟨htz, htdz, hbound⟩ := weighted_backward_wave_memLp (U := fun t ↦ H t ^ (-A))
      hC (fun t _ ↦ Real.rpow_pos_of_pos (mul_pos hh (Real.exp_pos (-δ * t))) _)
      (fun t _ ↦ (hasDerivAt_log_scale_weight hh A t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hasDerivAt_log_scale_weight hh A t).deriv]; exact hslope.le)
      (measurable_sobolev_slice_norm (n + 1) (hzSeq i)).aestronglyMeasurable
      (measurable_sobolev_slice_norm n (hdzSeq i)).aestronglyMeasurable
      (measurable_sobolev_slice_norm n (hgSeq i)).aestronglyMeasurable
      ((memLp_weighted_profile_iff hh A n (hgSeq i)).mp (hsource i)).2
      (by simpa only [hnorm] using hback i)
    have hzLp := (memLp_weighted_profile_iff hh A (n + 1) (hzSeq i)).mpr ⟨hzslice i, htz⟩
    have hdzLp := (memLp_weighted_profile_iff hh A n (hdzSeq i)).mpr ⟨hdzslice i, htdz⟩
    refine ⟨hzLp, hdzLp, ?_⟩
    rwa [lpNorm_weighted_profile_eq hh A (n + 1) (hzSeq i) hzLp,
      lpNorm_weighted_profile_eq hh A n (hdzSeq i) hdzLp,
      lpNorm_weighted_profile_eq hh A n (hgSeq i) (hsource i)]
  have hsum : ∀ᶠ i in atTop,
      lpNorm (W A (n + 1) (zSeq i)) 2 (spaceTimeMeasure b) + lpNorm (W A n (dzSeq i)) 2 (spaceTimeMeasure b) ≤
        (2 * C) * (lpNorm (W A n g) 2 (spaceTimeMeasure b) + 1) :=
    hsourcenorm.mono fun i hi ↦ (hest i).2.2.trans
      (mul_le_mul_of_nonneg_left hi (mul_nonneg two_pos.le hC))
  constructor
  · exact memLp_two_of_ae_tendsto_of_eventually_lpNorm_le (fun i ↦ (hest i).1)
      (measurable_weighted_profile hh A (n + 1) hz)
      (hzlim.mono fun x hx ↦ hx.const_smul (weight A (n + 1) x))
      (hsum.mono fun i hi ↦ (le_add_of_nonneg_right lpNorm_nonneg).trans hi)
  · exact memLp_two_of_ae_tendsto_of_eventually_lpNorm_le (fun i ↦ (hest i).2.1)
      (measurable_weighted_profile hh A n hdz)
      (hdzlim.mono fun x hx ↦ hx.const_smul (weight A n x))
      (hsum.mono fun i hi ↦ (le_add_of_nonneg_left lpNorm_nonneg).trans hi)

/-- The backward Sobolev estimate on approximants propagates terminal decay
from source order `n` to field order `n + 1` and derivative order `n`.
Convergence of the weighted sources is needed only at exponents steeper
than the backward kernel. -/
theorem scalar_tail_decay_of_backward_sobolev_approx
    (hh : 0 < h) (hδ : 0 < δ) {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    {g z dz : ℝ × Space → ℂ} {gSeq zSeq dzSeq : ℕ → ℝ × Space → ℂ}
    (hz : Measurable z) (hdz : Measurable dz)
    (hgSeq : ∀ i, Measurable (gSeq i)) (hzSeq : ∀ i, Measurable (zSeq i))
    (hdzSeq : ∀ i, Measurable (dzSeq i))
    (hzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ zSeq i x) atTop (𝓝 (z x)))
    (hdzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ dzSeq i x) atTop (𝓝 (dz x)))
    (hzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (n + 1) • zSeq i (t, ξ)) 2 volume)
    (hdzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ n • dzSeq i (t, ξ)) 2 volume)
    (hg : scalarTailDecay H japaneseBracket n b volume g)
    (hgconv : ∀ A : ℝ, C + 1 < A * δ →
      (∀ i, MemLp (W A n (gSeq i - g)) 2 (spaceTimeMeasure b)) ∧
      Tendsto (fun i ↦ lpNorm (W A n (gSeq i - g)) 2 (spaceTimeMeasure b)) atTop (𝓝 0))
    (hback : ∀ i, ∀ᵐ t ∂timeMeasure b,
      scalarSobolevSliceNorm (n + 1) (zSeq i) t + scalarSobolevSliceNorm n (dzSeq i) t ≤
        C * ∫ s in Ioi t, Real.exp (C * (s - t)) * scalarSobolevSliceNorm n (gSeq i) s) :
    scalarTailDecay H japaneseBracket (n + 1) b volume z ∧
      scalarTailDecay H japaneseBracket n b volume dz := by
  have hall (A : ℝ) (hA : 0 < A) :
      MemLp (W A (n + 1) z) 2 (spaceTimeMeasure b) ∧
      MemLp (W A n dz) 2 (spaceTimeMeasure b) := by
    let B := max A ((C + 2) / δ)
    have hAB : A ≤ B := le_max_left _ _
    have hB : C + 1 < B * δ := by
      have hlo := (div_le_iff₀ hδ).mp (le_max_right A ((C + 2) / δ))
      linarith only [hlo]
    obtain ⟨hgdiff, hglim⟩ := hgconv B hB
    obtain ⟨hzB, hdzB⟩ := weighted_backward_scalar_sobolev_memLp_of_approx hh hC hB n
      hz hdz hgSeq hzSeq hdzSeq hzlim hdzlim hzslice hdzslice
      (hg B (hA.trans_le hAB)) hgdiff hglim hback
    have lower_weight (k : ℕ) {u : ℝ × Space → ℂ} (hu : Measurable u)
        (huB : MemLp (W B k u) 2 (spaceTimeMeasure b)) :
        MemLp (W A k u) 2 (spaceTimeMeasure b) := by
      obtain ⟨hsp, ht⟩ := (memLp_weighted_profile_iff hh B k hu).mp huB
      exact (memLp_weighted_profile_iff hh A k hu).mpr
        ⟨hsp, memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAB
          (measurable_sobolev_slice_norm k hu).aestronglyMeasurable ht⟩
    exact ⟨lower_weight (n + 1) hz hzB, lower_weight n hdz hdzB⟩
  exact ⟨fun A hA ↦ (hall A hA).1, fun A hA ↦ (hall A hA).2⟩

/-- A continuous nonnegative energy for each approximant yields terminal decay
of both Fourier limits. Each energy is zero at its terminal time, obeys the
squared-energy differential inequality before that time, and controls the
two Sobolev slice norms with a constant independent of the terminal time. -/
theorem scalar_tail_decay_of_terminal_zero_energy_approx
    (hh : 0 < h) (hδ : 0 < δ) {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    {g z dz : ℝ × Space → ℂ} {gSeq zSeq dzSeq : ℕ → ℝ × Space → ℂ}
    {T : ℕ → ℝ} {E D : ℕ → ℝ → ℝ}
    (hz : Measurable z) (hdz : Measurable dz)
    (hgSeq : ∀ i, Measurable (gSeq i)) (hzSeq : ∀ i, Measurable (zSeq i))
    (hdzSeq : ∀ i, Measurable (dzSeq i))
    (hzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ zSeq i x) atTop (𝓝 (z x)))
    (hdzlim : ∀ᵐ x ∂spaceTimeMeasure b, Tendsto (fun i ↦ dzSeq i x) atTop (𝓝 (dz x)))
    (hzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (n + 1) • zSeq i (t, ξ)) 2 volume)
    (hdzslice : ∀ i, ∀ᵐ t ∂timeMeasure b,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ n • dzSeq i (t, ξ)) 2 volume)
    (hg : scalarTailDecay H japaneseBracket n b volume g)
    (hgconv : ∀ A : ℝ, C + 1 < A * δ →
      (∀ i, MemLp (W A n (gSeq i - g)) 2 (spaceTimeMeasure b)) ∧
      Tendsto (fun i ↦ lpNorm (W A n (gSeq i - g)) 2 (spaceTimeMeasure b)) atTop (𝓝 0))
    (hsourceZero : ∀ i t, T i < t → ∀ ξ, gSeq i (t, ξ) = 0)
    (hsourceInt : ∀ i, IntervalIntegrable (scalarSobolevSliceNorm n (gSeq i)) volume b (T i))
    (hE : ∀ i, ContinuousOn (E i) (Icc b (T i)))
    (hE₀ : ∀ i t, t ∈ Icc b (T i) → 0 ≤ E i t)
    (hT : ∀ i, E i (T i) = 0)
    (hD : ∀ i t, t ∈ Ioo b (T i) → HasDerivAt (fun s ↦ E i s ^ 2) (D i t) t)
    (henergy : ∀ i t, t ∈ Ioo b (T i) →
      |D i t| ≤ 2 * E i t * (C * E i t + scalarSobolevSliceNorm n (gSeq i) t))
    (hcontrol : ∀ i, ∀ᵐ t ∂timeMeasure b,
      scalarSobolevSliceNorm (n + 1) (zSeq i) t + scalarSobolevSliceNorm n (dzSeq i) t ≤
        C * (Iic (T i)).indicator (E i) t) :
    scalarTailDecay H japaneseBracket (n + 1) b volume z ∧
      scalarTailDecay H japaneseBracket n b volume dz := by
  refine scalar_tail_decay_of_backward_sobolev_approx hh hδ hC n
    hz hdz hgSeq hzSeq hdzSeq hzlim hdzlim hzslice hdzslice hg hgconv ?_
  intro i
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hcontrol i]
    with t ht hc
  have hsrc : (Iic (T i)).indicator (scalarSobolevSliceNorm n (gSeq i)) =
      scalarSobolevSliceNorm n (gSeq i) := by
    funext s
    by_cases hs : s ≤ T i
    · exact indicator_of_mem hs _
    · rw [indicator_of_notMem (show s ∉ Iic (T i) from hs)]
      simp only [scalarSobolevSliceNorm, hsourceZero i s (lt_of_not_ge hs), smul_zero]
      change 0 = lpNorm (0 : Space → ℂ) 2 volume
      rw [lpNorm_zero]
  have he := backward_energy_gronwall_zero_extension
    (g := scalarSobolevSliceNorm n (gSeq i)) (mem_Ioi.mp ht).le
    (hE i) (hE₀ i) (fun _ _ ↦ lpNorm_nonneg) (hsourceInt i) (hT i) (hD i) (henergy i)
  rw [hsrc] at he
  exact hc.trans (mul_le_mul_of_nonneg_left he hC)

end NLW

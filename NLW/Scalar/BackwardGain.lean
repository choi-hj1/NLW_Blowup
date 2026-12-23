module

public import NLW.Scalar.TerminalTail

import NLW.Scalar.BackwardKernel
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Backward gain for terminal Sobolev decay

The backward spatial norm estimate in Section 9.3 gives weighted time square integrability at every
exponent above its kernel growth rate plus one. On the time half-line, these exponents control all
smaller positive exponents.
-/

public section

namespace NLW

open Filter MeasureTheory Set

local notation "timeMeasure" => (fun b : ℝ ↦ volume.restrict (Ioi b))

/-- The spatial Sobolev norm of a Fourier slice, represented by the real
`L²` norm of its Japanese-bracket-weighted Fourier transform. -/
@[expose] noncomputable def scalarSobolevSliceNorm (k : ℕ) (u : ℝ × Space → ℂ) (t : ℝ) : ℝ :=
  lpNorm (fun ξ ↦ japaneseBracket ξ ^ k • u (t, ξ)) 2 volume

private theorem measurable_bracket_smul (k : ℕ) {u : ℝ × Space → ℂ} (hu : Measurable u) :
    Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ k • u z) :=
  ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const k).smul hu

private theorem measurable_scalarSobolevSliceNorm (k : ℕ) {u : ℝ × Space → ℂ} (hu : Measurable u) :
    Measurable (scalarSobolevSliceNorm k u) :=
  measurable_lpNorm_slice (measurable_bracket_smul k hu) 2

private theorem scalarSobolevSliceNorm_nonneg (k : ℕ) (u : ℝ × Space → ℂ) (t : ℝ) :
    0 ≤ scalarSobolevSliceNorm k u t :=
  lpNorm_nonneg

variable {h δ b : ℝ}

local notation "H" => (sourceScheduleScale h δ)

private theorem scale_pos (hh : 0 < h) (t : ℝ) : 0 < H t :=
  mul_pos hh (Real.exp_pos _)

private theorem continuous_scale_rpow (hh : 0 < h) (r : ℝ) :
    Continuous (fun t ↦ H t ^ r) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
    (fun t ↦ Or.inl (scale_pos hh t).ne')

private theorem hasDerivAt_log_inverse_scale_rpow (hh : 0 < h) (A t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (H s ^ (-A))) (A * δ) t := by
  have heq : (fun s ↦ Real.log (H s ^ (-A))) =
      fun s ↦ (A * δ) * s + (-A) * Real.log h := by
    funext s
    rw [Real.log_rpow (scale_pos hh s), sourceScheduleScale,
      Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [heq]
  simpa only [mul_one, id_eq] using
    ((hasDerivAt_id t).const_mul (A * δ)).add_const ((-A) * Real.log h)

/-- At the exponential scale, terminal decay is equivalent to spatial
Sobolev integrability almost everywhere and weighted time square integrability
of the Sobolev norms at every positive exponent. -/
theorem scalar_tail_decay_sourceScheduleScale_iff_slice (hh : 0 < h) (k : ℕ)
    {u : ℝ × Space → ℂ} (hu : Measurable u) :
    scalarTailDecay H japaneseBracket k b volume u ↔
      (∀ᵐ t ∂timeMeasure b, MemLp (fun ξ ↦ japaneseBracket ξ ^ k • u (t, ξ)) 2 volume) ∧
      ∀ A : ℝ, 0 < A →
        MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm k u t) 2 (timeMeasure b) := by
  have hs (A : ℝ) :=
    memLp_two_prod_smul_iff_slice (μ := timeMeasure b) (ν := volume) (w := fun t ↦ H t ^ (-A))
      (measurable_bracket_smul k hu) (continuous_scale_rpow hh (-A)).measurable
      (Eventually.of_forall fun t ↦ Real.rpow_pos_of_pos (scale_pos hh t) (-A))
  constructor
  · intro hd
    refine ⟨((hs 1).mp ?_).1, fun A hA ↦ ((hs A).mp ?_).2⟩
    · simpa only [mul_smul] using hd 1 one_pos
    · simpa only [mul_smul] using hd A hA
  · rintro ⟨hspace, htime⟩ A hA
    simpa only [mul_smul] using (hs A).mpr ⟨hspace, htime A hA⟩

/-- A larger inverse-scale exponent controls a smaller one on a fixed
half-line. The comparison uses the scale at its left endpoint. -/
theorem memLp_sourceScheduleScale_inv_rpow_of_le (hh : 0 < h) (hδ : 0 ≤ δ)
    {A B : ℝ} (hAB : A ≤ B) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (timeMeasure b))
    (hB : MemLp (fun t ↦ H t ^ (-B) * f t) 2 (timeMeasure b)) :
    MemLp (fun t ↦ H t ^ (-A) * f t) 2 (timeMeasure b) := by
  refine (hB.norm.const_smul (H b ^ (B - A))).mono'
    ((continuous_scale_rpow hh (-A)).aestronglyMeasurable.mul hf) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hscale : H t ≤ H b :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show b ≤ t from (mem_Ioi.mp ht).le) (neg_nonpos.mpr hδ))) hh.le
  have hpow := Real.rpow_le_rpow (scale_pos hh t).le hscale (sub_nonneg.mpr hAB)
  have hsplit : H t ^ (-A) = H t ^ (B - A) * H t ^ (-B) := by
    rw [← Real.rpow_add (scale_pos hh t)]
    congr 1
    ring
  change ‖H t ^ (-A) * f t‖ ≤ H b ^ (B - A) * ‖H t ^ (-B) * f t‖
  simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (scale_pos hh t).le _)]
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (Real.rpow_nonneg (scale_pos hh t).le _) (norm_nonneg (f t)))

/-- At each positive exponent with `A * δ > C + 1`, the source's backward
integral is integrable at every time on the half-line, and the backward bound
controls the two weighted time norms. Here `z` and `v` are the Fourier
profiles of the field and its time derivative. -/
theorem weighted_backward_scalar_sobolev_memLp
    (hh : 0 < h) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (hslope : C + 1 < A * δ)
    {n : ℕ} {g z v : ℝ × Space → ℂ} (hg : Measurable g) (hz : Measurable z) (hv : Measurable v)
    (hdecay : scalarTailDecay H japaneseBracket (n - 1) b volume g)
    (hback : ∀ᵐ t ∂timeMeasure b,
      scalarSobolevSliceNorm n z t + scalarSobolevSliceNorm (n - 1) v t ≤
        C * ∫ s in Ioi t, Real.exp (C * (s - t)) * scalarSobolevSliceNorm (n - 1) g s) :
    (∀ t ∈ Ioi b, IntegrableOn
      (fun s ↦ Real.exp (C * (s - t)) * scalarSobolevSliceNorm (n - 1) g s) (Ioi t)) ∧
    MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm n z t) 2 (timeMeasure b) ∧
    MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm (n - 1) v t) 2 (timeMeasure b) ∧
    lpNorm (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm n z t) 2 (timeMeasure b) +
        lpNorm (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm (n - 1) v t) 2 (timeMeasure b) ≤
      (2 * C) * lpNorm (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm (n - 1) g t) 2 (timeMeasure b) := by
  have hU (t : ℝ) (_ : t ∈ Ioi b) : 0 < H t ^ (-A) := Real.rpow_pos_of_pos (scale_pos hh t) _
  have hd : DifferentiableOn ℝ (fun t ↦ Real.log (H t ^ (-A))) (Ioi b) :=
    fun t _ ↦ (hasDerivAt_log_inverse_scale_rpow hh A t).differentiableAt.differentiableWithinAt
  have hs (t : ℝ) (_ : t ∈ Ioi b) : C + 1 ≤ deriv (fun s ↦ Real.log (H s ^ (-A))) t := by
    rw [(hasDerivAt_log_inverse_scale_rpow hh A t).deriv]
    exact hslope.le
  have hgm : AEStronglyMeasurable (scalarSobolevSliceNorm (n - 1) g) (timeMeasure b) :=
    (measurable_scalarSobolevSliceNorm (n - 1) hg).aestronglyMeasurable
  have hsource := ((scalar_tail_decay_sourceScheduleScale_iff_slice hh (n - 1) hg).mp hdecay).2 A hA
  refine ⟨fun t ht ↦ (weighted_backward_integral_le hU hd hs
    (fun s _ ↦ scalarSobolevSliceNorm_nonneg (n - 1) g s) hgm hsource ht).1, ?_⟩
  apply weighted_backward_wave_memLp hC hU hd hs
    (measurable_scalarSobolevSliceNorm n hz).aestronglyMeasurable
    (measurable_scalarSobolevSliceNorm (n - 1) hv).aestronglyMeasurable hgm hsource
  simpa only [Real.norm_of_nonneg (scalarSobolevSliceNorm_nonneg _ _ _)] using hback

/-- The backward spatial norm estimate propagates terminal decay from source
order `n - 1` to solution order `n` and derivative order `n - 1`.
The output spatial slices are required to be in their Sobolev spaces almost
everywhere, so their real-valued norms represent finite spatial integrals. -/
theorem scalar_tail_decay_of_backward_sobolev_bound
    (hh : 0 < h) (hδ : 0 < δ) {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} {g z v : ℝ × Space → ℂ} (hg : Measurable g) (hz : Measurable z) (hv : Measurable v)
    (hdecay : scalarTailDecay H japaneseBracket (n - 1) b volume g)
    (hzslice : ∀ᵐ t ∂timeMeasure b, MemLp (fun ξ ↦ japaneseBracket ξ ^ n • z (t, ξ)) 2 volume)
    (hvslice : ∀ᵐ t ∂timeMeasure b, MemLp (fun ξ ↦ japaneseBracket ξ ^ (n - 1) • v (t, ξ)) 2 volume)
    (hback : ∀ᵐ t ∂timeMeasure b,
      scalarSobolevSliceNorm n z t + scalarSobolevSliceNorm (n - 1) v t ≤
        C * ∫ s in Ioi t, Real.exp (C * (s - t)) * scalarSobolevSliceNorm (n - 1) g s) :
    scalarTailDecay H japaneseBracket n b volume z ∧
      scalarTailDecay H japaneseBracket (n - 1) b volume v := by
  have hweighted (A : ℝ) (hA : 0 < A) :
      MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm n z t) 2 (timeMeasure b) ∧
      MemLp (fun t ↦ H t ^ (-A) * scalarSobolevSliceNorm (n - 1) v t) 2 (timeMeasure b) := by
    let B := max A ((C + 2) / δ)
    have hAB : A ≤ B := le_max_left _ _
    have hB : C + 1 < B * δ := by
      have h := (div_le_iff₀ hδ).mp (le_max_right A ((C + 2) / δ))
      linarith only [h]
    obtain ⟨_, hzB, hvB, _⟩ :=
      weighted_backward_scalar_sobolev_memLp hh hC (hA.trans_le hAB) hB hg hz hv hdecay hback
    exact ⟨memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAB
      (measurable_scalarSobolevSliceNorm n hz).aestronglyMeasurable hzB,
      memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAB
        (measurable_scalarSobolevSliceNorm (n - 1) hv).aestronglyMeasurable hvB⟩
  exact ⟨(scalar_tail_decay_sourceScheduleScale_iff_slice hh n hz).mpr
    ⟨hzslice, fun A hA ↦ (hweighted A hA).1⟩,
    (scalar_tail_decay_sourceScheduleScale_iff_slice hh (n - 1) hv).mpr
      ⟨hvslice, fun A hA ↦ (hweighted A hA).2⟩⟩

end NLW

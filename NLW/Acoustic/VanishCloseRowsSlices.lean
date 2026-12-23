module

public import NLW.Scalar.AdjointLowPair
public import NLW.Scalar.FieldIntegrability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import NLW.Scalar.AdjointJointSchwartz
import NLW.Scalar.FourierField
import NLW.Scalar.HighCrossSchwartzKernels
import NLW.Scalar.LevelGapStrongDerivative
import NLW.Scalar.WeakRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial slices of the positive system as curves in `L²`

Lemma 8.8. The covariance identity is an integration by parts in time for the pair of frequency
profiles `(Op(λ_b) P w, P D w)`. Here such a profile is regarded as a curve with values in `L²`. A
multiplier of order one in the frequency, with a derivative in time of order one, times the spatial
Fourier transform of a smooth compact test is strongly differentiable. This covers the weight `⟨ξ⟩`
without cutoff and the moving cutoff `P`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "J" => japaneseBracket

section Slices

open scoped Classical in
/-- The spatial slice at time `t` of a profile, as an element of `L²`; it is zero when the
slice is not square integrable. -/
@[expose] def rowsSlice (f : ST → ℂ) (t : ℝ) : L² :=
  if h : MemLp (fun x ↦ f (t, x)) 2 volume then h.toLp _ else 0

theorem rowsSlice_ae {f : ST → ℂ} {t : ℝ} (h : MemLp (fun x ↦ f (t, x)) 2 volume) :
    rowsSlice f t =ᵐ[volume] fun x ↦ f (t, x) := by
  rw [rowsSlice, dite_eq_left h]
  exact h.coeFn_toLp

/-- The slice at a time at which the profile vanishes is zero. -/
theorem rowsSlice_eq_zero {f : ST → ℂ} {t : ℝ} (h : ∀ x, f (t, x) = 0) : rowsSlice f t = 0 := by
  have hm : MemLp (fun x ↦ f (t, x)) 2 volume := by
    simp only [h]
    exact MemLp.zero
  refine Lp.ext ((rowsSlice_ae hm).trans ?_)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx
  rw [hx, h, Pi.zero_apply]

/-- The slices of a square integrable profile form a square integrable curve with the same
norm. -/
theorem memLp_rowsSlice {f : ST → ℂ} (hf : Measurable f) (h₂ : MemLp f 2 MST) :
    MemLp (rowsSlice f) 2 volume ∧ lpNorm (rowsSlice f) 2 volume = lpNorm f 2 MST := by
  obtain ⟨hs, hn, he⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hf h₂
  have hrep : ∀ᵐ a ∂(volume : Measure ℝ), rowsSlice f a =ᵐ[volume] fun x ↦ f (a, x) :=
    hs.mono fun a ha ↦ rowsSlice_ae ha
  have heq : (fun a ↦ ‖rowsSlice f a‖) =ᵐ[volume] fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume :=
    hrep.mono fun a ha ↦ (Lp.norm_def (rowsSlice f a)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))
  have hm : AEStronglyMeasurable (rowsSlice f) volume :=
    aestronglyMeasurable_of_ae_fourier_slice (u := curry f) hf hrep
  refine ⟨(memLp_norm_iff hm).1 (hn.ae_eq heq.symm), ?_⟩
  rw [← he, ← lpNorm_norm hm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae heq)

end Slices

section PairCurves

/-- The inclusion of one component in the space of pairs. -/
@[expose] def rowsInclusion (i : Fin 2) : L² →L[ℂ] Pair :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 2 ↦ L²).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ L²) i)

/-- The curve of slices of two profiles. -/
@[expose] def rowsPair (Z Y : ST → ℂ) (t : ℝ) : Pair :=
  rowsInclusion 0 (rowsSlice Z t) + rowsInclusion 1 (rowsSlice Y t)

theorem rowsPair_zero (Z Y : ST → ℂ) (t : ℝ) : rowsPair Z Y t 0 = rowsSlice Z t := by
  simp [rowsPair, rowsInclusion]

theorem rowsPair_one (Z Y : ST → ℂ) (t : ℝ) : rowsPair Z Y t 1 = rowsSlice Y t := by
  simp [rowsPair, rowsInclusion]

/-- The norm of the inclusions. -/
@[expose] def rowsInclusionConstant : ℝ := ‖rowsInclusion 0‖ + ‖rowsInclusion 1‖

/-- A pair of square integrable profiles gives a square integrable curve of pairs. -/
theorem memLp_rowsPair {Z Y : ST → ℂ} (hZ : Measurable Z) (hZ₂ : MemLp Z 2 MST)
    (hY : Measurable Y) (hY₂ : MemLp Y 2 MST) :
    MemLp (rowsPair Z Y) 2 volume ∧ lpNorm (rowsPair Z Y) 2 volume ≤
      rowsInclusionConstant * (lpNorm Z 2 MST + lpNorm Y 2 MST) := by
  have h (i : Fin 2) {f : ST → ℂ} (hf : Measurable f) (h₂ : MemLp f 2 MST) :
      MemLp (fun t ↦ rowsInclusion i (rowsSlice f t)) 2 volume ∧
        lpNorm (fun t ↦ rowsInclusion i (rowsSlice f t)) 2 volume ≤
          ‖rowsInclusion i‖ * lpNorm f 2 MST := by
    obtain ⟨hs, hn⟩ := memLp_rowsSlice hf h₂
    have hm := (rowsInclusion i).comp_memLp' hs
    refine ⟨hm, ?_⟩
    have hb := (hs.norm.const_mul ‖rowsInclusion i‖)
    refine (lpNorm_mono_real hb fun t ↦ (rowsInclusion i).le_opNorm _).trans_eq ?_
    change lpNorm (‖rowsInclusion i‖ • fun t ↦ ‖rowsSlice f t‖) 2 volume = _
    rw [lpNorm_const_smul, coe_nnNorm, norm_norm, lpNorm_norm hs.aestronglyMeasurable, hn]
  obtain ⟨h₀, b₀⟩ := h 0 hZ hZ₂
  obtain ⟨h₁, b₁⟩ := h 1 hY hY₂
  refine ⟨h₀.add h₁, (lpNorm_add_le h₀ (by norm_num)).trans ((add_le_add b₀ b₁).trans ?_)⟩
  have n₀ : 0 ≤ lpNorm Z 2 MST := lpNorm_nonneg
  have n₁ : 0 ≤ lpNorm Y 2 MST := lpNorm_nonneg
  rw [rowsInclusionConstant]
  nlinarith [mul_nonneg (norm_nonneg (rowsInclusion 0)) n₁,
    mul_nonneg (norm_nonneg (rowsInclusion 1)) n₀]

end PairCurves

section Weighted

/-- A real multiplier of order one in the frequency with a time derivative of order one,
locally uniformly in time. -/
structure RowsMultiplier (m m' : ℝ → Space → ℝ) : Prop where
  measurable : Measurable (uncurry m)
  measurable_deriv : Measurable (uncurry m')
  hasDerivAt : ∀ t x, HasDerivAt (fun s ↦ m s x) (m' t x) t
  bound : ∀ a, ∃ C : ℝ, ∀ t ∈ Icc (a - 1) (a + 1), ∀ x, |m t x| ≤ C * J x ∧ |m' t x| ≤ C * J x

/-- The multiplier applied to the spatial Fourier transform of a physical field. -/
@[expose] def rowsWeighted (m : ℝ → Space → ℝ) (u : CT → ℂ) (z : ST) : ℂ :=
  m z.1 z.2 • scalarSpatialFourier u z

/-- The spatial Fourier transform of a smooth compact test decays rapidly, uniformly in time. -/
theorem exists_bracket_pow_norm_scalarSpatialFourier_le {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (k : ℕ) :
    Continuous (scalarSpatialFourier u) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t x, J x ^ k * ‖scalarSpatialFourier u (t, x)‖ ≤ A := by
  let e : ST ≃L[ℝ] CT := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  have hs : ContDiff ℝ ∞ (u ∘ e) := hu.comp e.contDiff
  have hsc : HasCompactSupport (u ∘ e) := hc.comp_homeomorph e.toHomeomorph
  let U := jointSpatialFourier (hsc.toSchwartzMap hs)
  have hU (t : ℝ) (x : Space) : U (t, x) = scalarSpatialFourier u (t, x) :=
    jointSpatialFourier_apply (hsc.toSchwartzMap hs) t x
  have he : scalarSpatialFourier u = U := funext fun z ↦ (hU z.1 z.2).symm
  obtain ⟨A, hA, hb⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U k
  exact ⟨he ▸ U.continuous, A, hA, fun t x ↦ by rw [← hU]; exact hb t x⟩

private theorem norm_weighted_le {m : ℝ → Space → ℝ} {u : CT → ℂ} {C A t : ℝ} {x : Space}
    (hm : |m t x| ≤ C * J x) (hA : J x ^ 3 * ‖scalarSpatialFourier u (t, x)‖ ≤ A) :
    ‖rowsWeighted m u (t, x)‖ ≤ C * A * (J x ^ 2)⁻¹ := by
  have hx := japaneseBracket_pos x
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hm) hx
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2), rowsWeighted, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ C * J x * ‖scalarSpatialFourier u (t, x)‖ * J x ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (by positivity)
    _ = C * (J x ^ 3 * ‖scalarSpatialFourier u (t, x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA hC

theorem measurable_rowsWeighted {m : ℝ → Space → ℝ} (hm : Measurable (uncurry m)) {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : Measurable (rowsWeighted m u) :=
  hm.smul (exists_bracket_pow_norm_scalarSpatialFourier_le hu hc 0).1.measurable

/-- Every slice of a profile of order one is square integrable. -/
theorem memLp_rowsWeighted_slice {m : ℝ → Space → ℝ} (hm : Measurable (uncurry m)) {t C : ℝ}
    (hb : ∀ x, |m t x| ≤ C * J x) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    MemLp (fun x ↦ rowsWeighted m u (t, x)) 2 volume := by
  obtain ⟨-, A, -, hA⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hu hc 3
  refine (memLp_inv_japaneseBracket_sq.const_mul (C * A)).mono'
    ((measurable_rowsWeighted hm hu hc).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun x ↦ norm_weighted_le (hb x) (hA t x))

/-- Lemma 8.8: a moving multiplier of order one times the Fourier transform of a smooth compact test
is strongly differentiable in `L²`, by the product rule. -/
theorem hasDerivAt_rowsSlice_weighted {m m' : ℝ → Space → ℝ} (hm : RowsMultiplier m m')
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : ℝ) :
    HasDerivAt (rowsSlice (rowsWeighted m u))
      (rowsSlice (fun z ↦ rowsWeighted m' u z + rowsWeighted m (scalarTimeDeriv u) z) a) a := by
  have hut : ContDiff ℝ ∞ (scalarTimeDeriv u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hct : HasCompactSupport (scalarTimeDeriv u) := hc.fderiv_apply ℝ (1, 0)
  obtain ⟨-, A, -, hA⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hu hc 3
  obtain ⟨-, B, -, hB⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hut hct 3
  have hself (t : ℝ) : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hf (t : ℝ) : MemLp (fun x ↦ rowsWeighted m u (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := hm.bound t
    exact memLp_rowsWeighted_slice hm.measurable (fun x ↦ (hC t (hself t) x).1) hu hc
  have hd (t : ℝ) : MemLp (fun x ↦ rowsWeighted m' u (t, x) +
      rowsWeighted m (scalarTimeDeriv u) (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := hm.bound t
    exact (memLp_rowsWeighted_slice hm.measurable_deriv (fun x ↦ (hC t (hself t) x).2) hu hc).add
      (memLp_rowsWeighted_slice hm.measurable (fun x ↦ (hC t (hself t) x).1) hut hct)
  obtain ⟨C, hC⟩ := hm.bound a
  have h := hasDerivAt_toLp_of_pointwise (f := fun t x ↦ rowsWeighted m u (t, x))
    (df := fun t x ↦ rowsWeighted m' u (t, x) + rowsWeighted m (scalarTimeDeriv u) (t, x)) hf
    zero_lt_one (hd a) (fun x t _ ↦ ?_)
    (memLp_inv_japaneseBracket_sq.const_mul (C * A + C * B)) (fun x t ht ↦ ?_)
  · have e₁ : rowsSlice (rowsWeighted m u) = fun t ↦ (hf t).toLp _ :=
      funext fun t ↦ dite_eq_left (hf t)
    have e₂ : rowsSlice (fun z ↦ rowsWeighted m' u z + rowsWeighted m (scalarTimeDeriv u) z) a =
        (hd a).toLp _ := dite_eq_left (hd a)
    rw [e₁, e₂]
    exact h
  · refine ((hm.hasDerivAt t x).smul (hasDerivAt_scalarSpatialFourier_time hu hc t x)).congr_deriv ?_
    exact add_comm _ _
  · refine (norm_add_le _ _).trans ((add_le_add (norm_weighted_le (hC t ht x).2 (hA t x))
      (norm_weighted_le (hC t ht x).1 (hB t x))).trans_eq ?_)
    ring

end Weighted

end NLW

module

public import NLW.Scalar.LevelGapIntegratedSquares

import all NLW.Scalar.LevelGapIntegratedSquares
import all NLW.Scalar.AnnularCost
import all NLW.Scalar.LevelGapCommutatorDecomposition
import all NLW.Scalar.LevelGapPhysicalLowerBound
import all NLW.Scalar.LevelGapProjectedTransport
import all NLW.Scalar.LevelGapStrongDerivative
import all NLW.Scalar.LevelScheduleBadOutput
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix Matrix.Norms.Elementwise InnerProductSpace ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem physical_gap_scheduled_slice_toLp (p : 𝓢(ST, ℂ)) (t : ℝ) :
    spacetimeSchwartzSliceL2 p t = (physicalGapSchwartzSlice p t).toLp 2 volume := by
  apply Lp.ext
  have he : ((spacetimeSchwartzSliceL2 p t : L²) : Space → ℂ) =ᵐ[volume]
      fun y ↦ p (t, y) :=
    (memLp_spacetimeSchwartz_slice p t).coeFn_toLp
  exact he.trans (((physicalGapSchwartzSlice p t).coeFn_toLp two_ne_zero volume).trans
    (.of_forall (physicalGapSchwartzSlice_apply p t))).symm

private theorem physical_gap_scheduled_slice_fourier (p : 𝓢(ST, ℂ)) (t : ℝ) :
    (T (spacetimeSchwartzSliceL2 p t) : L²) =ᵐ[volume]
      (𝓕 (physicalGapSchwartzSlice p t) : Sc) := by
  rw [physical_gap_scheduled_slice_toLp]
  change (𝓕 ((physicalGapSchwartzSlice p t).toLp 2 volume) : L²) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  exact (𝓕 (physicalGapSchwartzSlice p t) : Sc).coeFn_toLp two_ne_zero volume

/-- The ordered Fourier rows give the Hill and drift pairings on the
scheduled interval, with a physical realization of the drift after Weyl. -/
theorem exists_physical_gap_scheduled_pairings
    {B : Fin 3 → ST → ℝ} {a b h δ : ℝ} (hh : 0 < h)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (V₀ : ℝ → ℝ) (g₀ : ℝ → Fin 3 → Fin 3 → ℂ)
    (g₁ : ℝ → Fin 3 → Fin 3 → Sc) (q : ℝ → GapMatrixShiftKernel)
    (E : ℝ → Fin 2 → Fin 2 → Space → ℝ) (bs : ℝ → Fin 3 → Sc)
    (Q : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (Az Bz v0 : ℝ → PairL²)
    (Eq : ℝ → Fin 2 → Fin 2 → Space → ℝ) :
    let H := sourceScheduleScale h δ
    let z : ℝ → PairL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let f : ℝ → Fin 2 → Sc := fun t ↦ ![𝓕 (physicalGapSchwartzSlice p₁ t),
      𝓕 (physicalGapSchwartzSlice p₂ t)]
    let K := fun t ↦ annularHillMatrixKernel (H t) (V₀ (levelGapFastPhase h δ t)) (g₀ t) (g₁ t)
    let Qp := fun t ↦ levelGapWeylBlock (Q t)
    (∀ t ∈ uIcc a b, H t ≤ 1) →
    (∀ t i j (x : L²), Q t i j x =ᵐ[volume]
      weylFourierOp (q t).measure (fun z ξ ↦ (q t).amplitude z ξ i j) x) →
    (∀ t i j, Measurable (Function.uncurry fun z ξ ↦ (q t).amplitude z ξ i j)) →
    (∀ t i j, Measurable (E t i j)) →
    (∀ t i j z, 0 ≤ E t i j z) →
    (∀ t i j, Integrable (fun z ↦ E t i j z * (1 + ‖z‖) ^ 2) (K t).measure) →
    (∀ t i j z ξ, ‖(K t).amplitude z ξ i j‖ ≤ E t i j z * (1 + H t * ‖ξ‖) ^ 2) →
    (∀ t i y, bs t i y = (B i (t, y) : ℂ)) →
    (∀ t, Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2)) →
    (∀ t i, (T (physicalGapRow (Az t) i) : L²) =ᵐ[volume]
      (K t).action (fun j ↦ f t j) i) →
    (∀ t i, (T (physicalGapRow (Bz t) i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ f t j) i) →
    (∀ t i, (T (physicalGapRow (v0 t) i) : L²) =ᵐ[volume]
      (K t).adjoint.action ((q t).action (fun j ↦ f t j)) i) →
    (∀ t i j, Integrable (fun z ↦ Eq t i j z * japaneseBracket z ^ (2 : ℝ)) (q t).measure) →
    (∀ t i j z ξ, ‖(q t).amplitude z ξ i j‖ ≤ Eq t i j z) →
    ∃ BQz : ℝ → PairL²,
      (∀ t i, (T (physicalGapRow (BQz t) i) : L²) =ᵐ[volume]
        (levelGapTransportKernel B t).action ((q t).action (fun j ↦ f t j)) i) ∧
      (∀ t i, MemLp ((levelGapTransportKernel B t).action
        ((q t).action (fun j ↦ f t j)) i) 2 volume) ∧
      (∀ t ∈ uIcc a b, inner ℝ (Az t) (Qp t (z t)) = inner ℝ (z t) (v0 t)) ∧
      (∀ t ∈ uIcc a b, inner ℝ (Bz t) (Qp t (z t)) = -inner ℝ (z t) (BQz t)) := by
  intro H z f K Qp hsmall hQ hqM hEm hE hEi hEa hbs hBi hAz hBz hv hEqi hEq
  have hd (t : ℝ) :
      Integrable (fun z ↦ levelGapDriftDensity B t z * japaneseBracket z ^ (2 : ℝ)) := by
    refine (hBi t).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((measurable_level_gap_physical_drift (H := 1) (bs t) (hbs t)).2.mul
        (continuous_japaneseBracket_rpow 2).measurable).aestronglyMeasurable
    · have hpos : 0 ≤ levelGapDriftDensity B t z := by
        unfold levelGapDriftDensity
        positivity
      rw [Real.rpow_two, Real.norm_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hpos
      change (√(1 + ‖z‖ ^ 2)) ^ 2 ≤ _
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [norm_nonneg z]
  have hBQ (t : ℝ) := exists_physical_gap_drift_after_weyl_rows B t (bs t) (hbs t) (hd t)
    (q t) (Eq t) (hqM t) (hEqi t) (hEq t) (f t)
  let BQz (t : ℝ) := (hBQ t).1.choose
  have hBQz (t : ℝ) := (hBQ t).1.choose_spec
  have hf (t : ℝ) (j : Fin 2) : Measurable (f t j : Space → ℂ) :=
    (f t j).continuous.measurable
  have hz (t : ℝ) (j : Fin 2) : (T (physicalGapRow (z t) j) : L²) =ᵐ[volume] f t j := by
    fin_cases j
    · exact physical_gap_scheduled_slice_fourier p₁ t
    · exact physical_gap_scheduled_slice_fourier p₂ t
  have hqz (t : ℝ) := fourier_physical_gap_weyl_block_rows (q t) (Q t) (hQ t) (z t) (hf t) (hz t)
  have hAE (t : ℝ) (ht : t ∈ uIcc a b) :
      inner ℝ (Az t) (Qp t (z t)) = inner ℝ (z t) (v0 t) :=
    physical_gap_hill_pairing_of_ordered_rows (K t) (z t) (Qp t (z t)) (Az t) (v0 t)
      (mul_nonneg hh.le (Real.exp_pos _).le) (hsmall t ht) (E t) (hEm t) (hE t) (hEi t)
      (measurable_level_gap_hill_kernel (H t) (V₀ (levelGapFastPhase h δ t)) (g₀ t) (g₁ t))
      (hEa t) (f t) ((q t).action (fun j ↦ f t j))
      (measurable_gap_matrix_action (q t) (hqM t) (hf t))
      (hz t) (hqz t) (hAz t) (hv t)
  have hDE (t : ℝ) (_ : t ∈ uIcc a b) :
      inner ℝ (Bz t) (Qp t (z t)) = -inner ℝ (z t) (BQz t) :=
    physical_gap_stage_drift_skew B t (z t) (Qp t (z t)) (Bz t) (BQz t) (bs t) (hbs t)
      (f t) ((q t).action (fun j ↦ f t j))
      (measurable_gap_matrix_action (q t) (hqM t) (hf t)) (hz t) (hqz t) (hBz t) (hBQz t) (hBi t)
  exact ⟨BQz, hBQz, fun t ↦ (hBQ t).2, hAE, hDE⟩

end NLW

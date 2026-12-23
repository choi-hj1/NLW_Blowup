module

public import NLW.Acoustic.VanishClosePairingCovariance

import all NLW.Acoustic.VanishCloseGapExtraction
import Mathlib.Tactic.Linarith

/-! # The covariance functional with a weight on the first field

(8.24) with a weight. For the basic sequence the first field is the Euclidean gradient, and the
ratio `r` of the metric root to the Euclidean root enters the identity. The positive functional of
`exists_vanishClosePairing_slab_functional` is constructed here for a continuous weight `r`.

* `assembleFaceMoment`: the slow moment of a constant matrix, with the weight.
* `exists_assembleFace_functional`: the functional, its frozen equation, and its slow moments.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

local instance instVanishCloseAssembleFaceFunctionalFactTwoPi : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

variable {outer : ℝ}

/-- The coefficient of a constant matrix against one polarization measure, for the weight `r`. -/
@[expose] def assembleFaceMoment (A : CMat) (r : ℝ) (j : Fin 4) : ℝ :=
  (Matrix.trace (vanishCloseGapRoot r * A * vanishCloseGapRoot r *
    weylPolarizationMatrix (Pi.single j 1))).re

private theorem continuous_assembleFace_root : Continuous vanishCloseGapRoot := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> fun_prop

/-- (8.24): on the slab of magnitudes `[a, b]`, `0 < a`, a positive matrix measure satisfying this
weak equation with a continuous weight `r` on the first field gives a positive functional which
satisfies the frozen equation on the fast circle. On a slow weight times a constant matrix its value
is a sum of slow integrals of `assembleFaceMoment`. -/
theorem exists_assembleFace_functional {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 0 ≤ b)
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    (hpsd : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) (r : C(Carrier outer, ℝ))
    (hweak : VanishCloseGapWeakCovariance V r ν) :
    ∃ Λ : C(AddCircle (2 * Real.pi) × vanishCloseGapSlab outer a b, CMat) →L[ℝ] ℝ,
      (∀ A, Λ (star A) = Λ A) ∧
      (∀ w : C(AddCircle (2 * Real.pi) × vanishCloseGapSlab outer a b, ℝ), (∀ x, 0 ≤ w x) →
        ∀ z : Fin 2 → ℂ, 0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) ∧
      IsCircleFrozenCovariance Λ.toLinearMap ⟨Prod.fst, continuous_fst⟩
        ⟨Prod.snd, continuous_snd⟩ (vanishCloseGapMagnitude outer a b hb) V
          (vanishCloseGapMagnitude_pos ha hb) hV ∧
      ∀ (A : CMat) (f : C(vanishCloseGapSlab outer a b, ℝ)),
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ A f) =
          ∑ j, ∫ x, f x * assembleFaceMoment A (r x.val) j ∂((ν j).map Prod.snd).comap Subtype.val := by
  let S := vanishCloseGapSlab outer a b
  have hS : MeasurableSet S := (isClosed_vanishCloseGapSlab outer a b).measurableSet
  let e : Circle × S → Circle × Carrier outer := Prod.map id Subtype.val
  have hemb : MeasurableEmbedding e :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hS)
  let ν' (j : Fin 4) : Measure (Circle × S) := (ν j).comap e
  have hfin (j : Fin 4) : IsFiniteMeasure (ν' j) := ⟨by
    change (ν j).comap e univ < ⊤
    rw [hemb.comap_apply]
    exact measure_lt_top _ _⟩
  have hpsd' (s : Set (Circle × S)) (hs : MeasurableSet s) :
      (weylMatrixMeasure ν' s).PosSemidef := by
    have heq : weylMatrixMeasure ν' s = weylMatrixMeasure ν (e '' s) := by
      unfold weylMatrixMeasure
      congr 1
      funext j
      rw [measureReal_def, measureReal_def, hemb.comap_apply]
    rw [heq]
    exact hpsd _ (hemb.measurableSet_image.mpr hs)
  let ρ := vanishCloseGapSlabRoot a b r
  let L : C(AddCircle (2 * Real.pi) × S, CMat) →L[ℝ] ℝ :=
    (vanishCloseGapTrace ν').comp (vanishCloseGapConj ρ (vanishCloseGapLift S))
  have hLstar (A : C(AddCircle (2 * Real.pi) × S, CMat)) : L (star A) = L A := by
    change vanishCloseGapTrace ν' (vanishCloseGapConj ρ (vanishCloseGapLift S) (star A)) = _
    rw [vanishCloseGapConj_star, vanishCloseGapTrace_star]
    rfl
  have hLpos (A : C(AddCircle (2 * Real.pi) × S, CMat)) (hA : ∀ x, (A x).PosSemidef) :
      0 ≤ L A :=
    vanishCloseGapTrace_nonneg ν' hpsd' _ (vanishCloseGapConj_posSemidef ρ _ A hA)
  refine ⟨L, hLstar, fun w hw z ↦ hLpos _ fun x ↦
    (Matrix.posSemidef_vecMulVec_self_star z).smul (hw x), ?_, fun A f ↦ ?_⟩
  · intro w R hR hper
    change L _ = 0
    let k := vanishCloseGapMagnitude outer a b hb
    let slow : C(AddCircle (2 * Real.pi) × S, S) := ⟨Prod.snd, continuous_snd⟩
    let angle : C(AddCircle (2 * Real.pi) × S, AddCircle (2 * Real.pi)) :=
      ⟨Prod.fst, continuous_fst⟩
    let Rh (t : ℝ) : CMat := (1 / 2 : ℝ) • (R t + (R t)ᴴ)
    have hstarR : ContDiff ℝ ∞ fun t ↦ (R t)ᴴ :=
      (starL' ℝ : CMat ≃L[ℝ] CMat).contDiff.comp hR
    have hRh : ContDiff ℝ ∞ Rh := (hR.add hstarR).const_smul _
    have hRhper : Periodic Rh (2 * Real.pi) := fun t ↦ by
      change (1 / 2 : ℝ) • (R _ + (R _)ᴴ) = _
      rw [hper t]
    have hRhh (t : ℝ) : (Rh t).IsHermitian := by
      change ((1 / 2 : ℝ) • (R t + (R t)ᴴ))ᴴ = _
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm]
    have h := vanishCloseGap_slab_weak hV ha hab hb r hweak w Rh hRh hRhper hRhh
    let A := w.comp slow • circleFrozenCovarianceTest angle slow k V
      (vanishCloseGapMagnitude_pos ha hb) hV R hR hper
    have hA : w.comp slow • circleFrozenCovarianceTest angle slow k V
        (vanishCloseGapMagnitude_pos ha hb) hV Rh hRh hRhper = (1 / 2 : ℝ) • (A + star A) := by
      ext x : 1
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (angle x)
      have hd : HasDerivAt Rh ((1 / 2 : ℝ) • (deriv R t + (deriv R t)ᴴ)) t := by
        have h1 := (hR.differentiable (by simp) t).hasDerivAt
        have h2 : HasDerivAt (fun u ↦ (R u)ᴴ) (deriv R t)ᴴ t :=
          (starL' ℝ : CMat ≃L[ℝ] CMat).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
        exact HasDerivAt.const_smul (1 / 2 : ℝ) (h1.add h2)
      change w x.2 • circleFrozenCovarianceTest _ _ _ _ _ _ _ _ _ x = (1 / 2 : ℝ) •
        (w x.2 • circleFrozenCovarianceTest _ _ _ _ _ _ _ _ _ x +
          (w x.2 • circleFrozenCovarianceTest _ _ _ _ _ _ _ _ _ x)ᴴ)
      rw [circleFrozenCovarianceTest_of_coe _ _ _ _ _ _ _ _ _ _ t ht,
        circleFrozenCovarianceTest_of_coe _ _ _ _ _ _ _ _ _ _ t ht, hd.deriv]
      simp only [covarianceOperator, Rh, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      module
    have h' : L ((1 / 2 : ℝ) • (A + star A)) = 0 := by
      rw [← hA]
      exact h
    rw [map_smul, map_add, hLstar, ← two_smul ℝ, smul_smul] at h'
    norm_num at h'
    exact h'
  · change vanishCloseGapTrace ν' _ = _
    rw [vanishCloseGapTrace_apply]
    unfold weylMatrixMeasureTraceIntegral
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap : ((ν j).map Prod.snd).comap (Subtype.val : S → Carrier outer) =
        (ν' j).map Prod.snd := by
      refine Measure.ext fun s hs ↦ ?_
      have hs' : MeasurableSet (Subtype.val '' s : Set (Carrier outer)) :=
        (MeasurableEmbedding.subtypeVal hS).measurableSet_image.mpr hs
      have hset : e '' (Prod.snd ⁻¹' s) = Prod.snd ⁻¹' (Subtype.val '' s) := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, hy, rfl⟩
        · rintro ⟨x, hx, hxz⟩
          exact ⟨(z.1, x), hx, Prod.ext rfl hxz⟩
      rw [(MeasurableEmbedding.subtypeVal hS).comap_apply, Measure.map_apply measurable_snd hs',
        Measure.map_apply measurable_snd hs, hemb.comap_apply, hset]
    have hc : Continuous fun x : S ↦
        vanishCloseGapProbe j (vanishCloseGapRoot (r x.val) * (f x • A) * vanishCloseGapRoot (r x.val)) :=
      (vanishCloseGapProbe j).continuous.comp ((continuous_assembleFace_root.comp
        (r.continuous.comp continuous_subtypeVal)).matrix_mul
          (f.continuous.smul continuous_const) |>.matrix_mul (continuous_assembleFace_root.comp
            (r.continuous.comp continuous_subtypeVal)))
    rw [hmap]
    refine (integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ ?_))
    change vanishCloseGapProbe j (vanishCloseGapRoot (r x.val) * (f x • A) *
      vanishCloseGapRoot (r x.val)) = f x * assembleFaceMoment A (r x.val) j
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_eq_mul]
    rfl

end NLW

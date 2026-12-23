module

public import NLW.Acoustic.VanishCloseGapCovariance
public import NLW.Scalar.FastAngleWeylExtraction
public import NLW.Scalar.FrozenWeylPairings

import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.FastAngleWeylExtraction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Face covariance from a matrix measure on the fast circle

Section 8.5. The matrix measure of the pair `(Op(λ_b) Π₁ w, Π₁ D w)` lives on the fast circle times
the compact phase-space carrier. When the first field of the pair is normalized by another elliptic
length, the matrix is conjugated by `diag (r, 1)`, with `r` the ratio of the two lengths, before it
satisfies (8.24).

* `VanishCloseGapWeakCovariance`: the weak form (8.24) on smooth ambient tests supported at
  magnitudes in a compact part of `(0, ∞)`.
* `vanishCloseGapFaceCovariance_of_weak`: restriction to a magnitude slab gives
  `VanishCloseGapFaceCovariance` for two measures dominated by the slow marginal
  of the trace.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

local instance instVanishCloseGapExtractionFactTwoPi : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The normalization `diag (r, 1)` of the first field of the pair. -/
@[expose] def vanishCloseGapRoot (r : ℝ) : CMat := !![(r : ℂ), 0; 0, 1]

/-- (8.24): the weak frozen equation for a matrix measure on the fast circle times the carrier. The
tests are smooth ambient functions supported at compactified magnitudes in `[a, b]` with `0 < a` and
`b < 1`, times smooth periodic Hermitian profiles of the fast angle. -/
@[expose] def VanishCloseGapWeakCovariance (V : C(ℝ, ℝ)) {outer : ℝ}
    (r : (Carrier outer) → ℝ) (ν : Fin 4 → Measure (Circle × Carrier outer)) : Prop :=
  ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), 0 < a → b < 1 → ContDiff ℝ ∞ φ →
    (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R → Periodic R (2 * Real.pi) →
    (∀ t, (R t).IsHermitian) →
    weylMatrixMeasureTraceIntegral ν (fun z ↦ φ z.2 • (vanishCloseGapRoot (r z.2) *
      covarianceOperator
        (complexScaledHillGenerator (graphJoinCompactMagnitude z.2.val) (V (Complex.arg z.1)))
        (R (Complex.arg z.1)) (deriv R (Complex.arg z.1)) * vanishCloseGapRoot (r z.2))) = 0

section Functional

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private def vanishCloseGapProbe (j : Fin 4) : CMat →L[ℝ] ℝ where
  toFun M := (Matrix.trace (M * weylPolarizationMatrix (Pi.single j 1))).re
  map_add' M N := by rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' c M := by
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rfl
  cont := Complex.continuous_re.comp
    ((continuous_id.matrix_mul continuous_const).matrix_trace)

private def vanishCloseGapIntegral (μ : Measure Y) [IsFiniteMeasure μ] : C(Y, ℝ) →L[ℝ] ℝ where
  toFun := fun f ↦ ∫ y, f y ∂μ
  map_add' f g := integral_add (integrable_test f) (integrable_test g)
  map_smul' c _ := integral_const_mul c _
  cont := continuous_integral_test μ

private def vanishCloseGapTrace (ν : Fin 4 → Measure Y) [∀ j, IsFiniteMeasure (ν j)] :
    C(Y, CMat) →L[ℝ] ℝ :=
  ∑ j, (vanishCloseGapIntegral (ν j)).comp ((vanishCloseGapProbe j).compLeftContinuous ℝ Y)

private theorem vanishCloseGapTrace_apply (ν : Fin 4 → Measure Y) [∀ j, IsFiniteMeasure (ν j)]
    (A : C(Y, CMat)) :
    vanishCloseGapTrace ν A = weylMatrixMeasureTraceIntegral ν A := by
  change (∑ j, (vanishCloseGapIntegral (ν j)).comp
    ((vanishCloseGapProbe j).compLeftContinuous ℝ Y)) A = _
  rw [_root_.sum_apply]
  rfl

private theorem vanishCloseGapProbe_star (j : Fin 4) (M : CMat) :
    vanishCloseGapProbe j (star M) = vanishCloseGapProbe j M := by
  change (Matrix.trace (Mᴴ * weylPolarizationMatrix (Pi.single j 1))).re =
    (Matrix.trace (M * weylPolarizationMatrix (Pi.single j 1))).re
  fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      weylPolarizationMatrix, Matrix.conjTranspose_apply, Complex.mul_re] <;> ring

private theorem vanishCloseGapProbe_outer (j : Fin 4) (z : Fin 2 → ℂ) :
    vanishCloseGapProbe j (Matrix.vecMulVec z (star z)) =
      weylPolarizationWeights (z 0) (z 1) j := by
  change (Matrix.trace (Matrix.vecMulVec z (star z) *
    weylPolarizationMatrix (Pi.single j 1))).re = _
  fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply,
      weylPolarizationMatrix, weylPolarizationWeights, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply] <;> ring

private theorem vanishCloseGapTrace_star (ν : Fin 4 → Measure Y) [∀ j, IsFiniteMeasure (ν j)]
    (A : C(Y, CMat)) : vanishCloseGapTrace ν (star A) = vanishCloseGapTrace ν A := by
  rw [vanishCloseGapTrace_apply, vanishCloseGapTrace_apply]
  unfold weylMatrixMeasureTraceIntegral
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun y ↦ ?_)
  exact vanishCloseGapProbe_star j (A y)

private theorem vanishCloseGapTrace_nonneg [T2Space Y] (ν : Fin 4 → Measure Y)
    [∀ j, IsFiniteMeasure (ν j)]
    (hν : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef)
    (A : C(Y, CMat)) (hA : ∀ y, (A y).PosSemidef) : 0 ≤ vanishCloseGapTrace ν A := by
  refine nonneg_apply_of_nonneg_weighted_outer_products _ (fun w hw z ↦ ?_) A hA
  have h := polarization_integral_nonnegative ν hν (z 0) (z 1) w hw
  refine h.trans_eq ?_
  rw [vanishCloseGapTrace_apply]
  unfold weylMatrixMeasureTraceIntegral
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change _ = vanishCloseGapProbe j (w y • Matrix.vecMulVec z (star z))
  rw [map_smul, vanishCloseGapProbe_outer, smul_eq_mul, mul_comm]

private theorem vanishCloseGapProbe_scalar (j : Fin 4) (r f : ℝ) :
    vanishCloseGapProbe j (vanishCloseGapRoot r * (f • (1 : CMat)) * vanishCloseGapRoot r) =
      ![f * r ^ 2, f, 0, 0] j := by
  change (Matrix.trace (vanishCloseGapRoot r * (f • (1 : CMat)) * vanishCloseGapRoot r *
    weylPolarizationMatrix (Pi.single j 1))).re = _
  fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, vanishCloseGapRoot,
      weylPolarizationMatrix, Complex.mul_re]
  ring

end Functional

section Conj

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]

private def vanishCloseGapConj (r : C(Y, ℝ)) (π : C(Y, X)) :
    C(X, CMat) →L[ℝ] C(Y, CMat) where
  toFun A := ⟨fun y ↦ vanishCloseGapRoot (r y) * A (π y) * vanishCloseGapRoot (r y), by
    have hD : Continuous fun y ↦ vanishCloseGapRoot (r y) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> fun_prop
    exact (hD.matrix_mul (A.continuous.comp π.continuous)).matrix_mul hD⟩
  map_add' A B := by
    ext y : 1
    simp only [ContinuousMap.coe_mk, add_apply, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    ext y : 1
    simp only [ContinuousMap.coe_mk, smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]
  cont := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hD : Continuous fun y ↦ vanishCloseGapRoot (r y) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> fun_prop
    have hA : Continuous fun q : C(X, CMat) × Y ↦ q.1 (π q.2) :=
      continuous_eval.comp (continuous_fst.prodMk (π.continuous.comp continuous_snd))
    exact ((hD.comp continuous_snd).matrix_mul hA).matrix_mul (hD.comp continuous_snd)

private theorem vanishCloseGapConj_apply (r : C(Y, ℝ))
    (π : C(Y, X)) (A : C(X, CMat)) (y : Y) :
    vanishCloseGapConj r π A y =
      vanishCloseGapRoot (r y) * A (π y) * vanishCloseGapRoot (r y) := rfl

private theorem vanishCloseGapRoot_star (r : ℝ) :
    (vanishCloseGapRoot r)ᴴ = vanishCloseGapRoot r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot]

private theorem vanishCloseGapConj_star (r : C(Y, ℝ))
    (π : C(Y, X)) (A : C(X, CMat)) :
    vanishCloseGapConj r π (star A) = star (vanishCloseGapConj r π A) := by
  ext y : 1
  change vanishCloseGapRoot (r y) * (A (π y))ᴴ * vanishCloseGapRoot (r y) =
    (vanishCloseGapRoot (r y) * A (π y) * vanishCloseGapRoot (r y))ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, vanishCloseGapRoot_star,
    Matrix.mul_assoc]

private theorem vanishCloseGapConj_posSemidef (r : C(Y, ℝ))
    (π : C(Y, X)) (A : C(X, CMat)) (hA : ∀ x, (A x).PosSemidef) (y : Y) :
    (vanishCloseGapConj r π A y).PosSemidef := by
  have h := (hA (π y)).conjTranspose_mul_mul_same (vanishCloseGapRoot (r y))
  rwa [vanishCloseGapRoot_star] at h

end Conj

section Weak

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A finite combination of weighted integrals which vanishes for all continuous
slow weights also vanishes on every closed slow set. -/
private theorem vanishCloseGap_restrict_closed (ν : Fin 4 → Measure (Circle × X))
    [∀ j, IsFiniteMeasure (ν j)] (g : Fin 4 → C(Circle × X, ℝ))
    (h : ∀ f : C(X, ℝ), ∑ j, ∫ z, f z.2 * g j z ∂ν j = 0) {S : Set X} (hS : IsClosed S)
    (w : C(S, ℝ)) :
    ∑ j, ∫ y : Circle × S, w y.2 * g j (y.1, y.2.val)
      ∂(ν j).comap (Prod.map id Subtype.val) = 0 := by
  have hemb : MeasurableEmbedding (Prod.map id Subtype.val : Circle × S → Circle × X) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hS.measurableSet)
  have hrange : range (Prod.map id Subtype.val : Circle × S → Circle × X) =
      Prod.snd ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.property
    · intro hz
      exact ⟨(z.1, ⟨z.2, hz⟩), rfl⟩
  obtain ⟨W, hW⟩ := w.exists_restrict_eq hS
  have hSm : MeasurableSet (Prod.snd ⁻¹' S : Set (Circle × X)) := measurable_snd hS.measurableSet
  have hint (j : Fin 4) : (∫ y : Circle × S, w y.2 * g j (y.1, y.2.val)
      ∂(ν j).comap (Prod.map id Subtype.val)) =
      ∫ z, (Prod.snd ⁻¹' S).indicator (fun z ↦ W z.2 * g j z) z ∂ν j := by
    rw [integral_indicator hSm, ← hrange, ← hemb.map_comap, hemb.integral_map]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have := DFunLike.congr_fun hW y.2
    change W y.2.val = w y.2 at this
    change w y.2 * _ = W y.2.val * _
    rw [this]
    rfl
  simp only [hint]
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  let ψ (n : ℕ) : C(X, ℝ) :=
    ⟨fun x ↦ (thickenedIndicator (hδ n) S x : ℝ) * W x,
      (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) S).continuous).mul W.continuous⟩
  have hψ (x : X) : Tendsto (fun n ↦ ψ n x) atTop (𝓝 (S.indicator (fun x ↦ W x) x)) := by
    have ht := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ
      tendsto_one_div_add_atTop_nhds_zero_nat S) x
    rw [hS.closure_eq] at ht
    have ht' := ((NNReal.continuous_coe.tendsto _).comp ht).mul_const (W x)
    refine ht'.congr' (.of_forall fun n ↦ rfl) |>.trans_eq ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hlim (j : Fin 4) : Tendsto (fun n ↦ ∫ z, ψ n z.2 * g j z ∂ν j) atTop
      (𝓝 (∫ z, (Prod.snd ⁻¹' S).indicator (fun z ↦ W z.2 * g j z) z ∂ν j)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖W‖ * ‖g j‖)
      (fun n ↦ (((ψ n).continuous.comp continuous_snd).mul (g j).continuous).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · rw [norm_mul]
      refine mul_le_mul ?_ ((g j).norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _)
      change ‖(thickenedIndicator (hδ n) S z.2 : ℝ) * W z.2‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg NNReal.zero_le_coe]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (NNReal.coe_le_one.mpr (thickenedIndicator_le_one (hδ n) S z.2))).trans
          (W.norm_coe_le_norm z.2)
    · refine ((hψ z.2).mul_const (g j z)).trans_eq ?_
      by_cases hz : z.2 ∈ S <;> simp [hz]
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ hlim j)
    (tendsto_const_nhds.congr fun n ↦ (h (ψ n)).symm)

end Weak

section Angle

variable {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace S]

/-- The descended weak operator is evaluated at any real lift of the angle. -/
private theorem circleFrozenCovarianceTest_of_coe (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (R : ℝ → CMat) (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (x : X) (t : ℝ)
    (ht : ((t : ℝ) : AddCircle (2 * Real.pi)) = angle x) :
    circleFrozenCovarianceTest angle slow k V hk hV R hR hper x =
      covarianceOperator (complexScaledHillGenerator (k (slow x)) (V t)) (R t) (deriv R t) := by
  obtain ⟨z, rfl⟩ := CircleIntervalLift.proj_surjective angle x
  have hd : Periodic (deriv R) (2 * Real.pi) := fun u ↦ by
    exact (deriv_comp_add_const R (2 * Real.pi) u).symm.trans
      (congrFun (congrArg deriv (funext hper)) u)
  let G (u : ℝ) := covarianceOperator
    (complexScaledHillGenerator (k (slow (CircleIntervalLift.proj angle z))) (V u)) (R u)
      (deriv R u)
  have hG : Periodic G (2 * Real.pi) := fun u ↦ by
    change covarianceOperator _ _ _ = covarianceOperator _ _ _
    rw [hV u, hper u, hd u]
  rw [circleFrozenCovarianceTest_proj]
  change G _ = G t
  rw [← hG.lift_coe, ← hG.lift_coe]
  exact congrArg hG.lift ((CircleIntervalLift.coe_repr angle z).trans ht.symm)

end Angle

section Slab

variable {outer : ℝ}

/-- Smooth ambient tests determine a combination of weighted integrals on all
continuous slow weights. -/
private theorem vanishCloseGap_extend_smooth (ν : Fin 4 → Measure (Circle × Carrier outer))
    [∀ j, IsFiniteMeasure (ν j)] (g : Fin 4 → C(Circle × Carrier outer, ℝ))
    (h : ∀ φ : WeylTestAmbient → ℝ, ContDiff ℝ ∞ φ →
      ∑ j, ∫ z, φ z.2.val * g j z ∂ν j = 0) (f : C(Carrier outer, ℝ)) :
    ∑ j, ∫ z, f z.2 * g j z ∂ν j = 0 := by
  let i := polynomialJetRestriction weylTestCoordinates
    (Subset.rfl : (Carrier outer) ⊆ Carrier outer) 0
  have hi : DenseRange i := denseRange_weylPolynomialRestriction Subset.rfl 0
  have hcont (j : Fin 4) : Continuous fun f : C(Carrier outer, ℝ) ↦
      ∫ z, f z.2 * g j z ∂ν j := by
    let P (f : C(Carrier outer, ℝ)) : C(Circle × Carrier outer, ℝ) :=
      ⟨fun z ↦ f z.2 * g j z, (f.continuous.comp continuous_snd).mul (g j).continuous⟩
    have hP : Continuous P := ContinuousMap.continuous_of_continuous_uncurry P
      ((continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
        ((g j).continuous.comp continuous_snd))
    exact (continuous_integral_test (ν j)).comp hP
  refine hi.induction_on (p := fun f : C(Carrier outer, ℝ) ↦
    ∑ j, ∫ z, f z.2 * g j z ∂ν j = 0) f
      (isClosed_eq (continuous_finsetSum _ fun j _ ↦ hcont j) continuous_const) fun v ↦ ?_
  simp only [i, polynomialJetRestriction_apply]
  exact h _ (contDiff_ambientPolynomial _ _)

private def vanishCloseGapLift (S : Type*) [TopologicalSpace S] :
    C(Circle × S, AddCircle (2 * Real.pi) × S) :=
  ⟨fun z ↦ (AddCircle.homeomorphCircle'.symm z.1, z.2),
    (AddCircle.homeomorphCircle'.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem vanishCloseGapLift_angle {S : Type*} [TopologicalSpace S] (z : Circle × S) :
    ((Complex.arg z.1 : ℝ) : AddCircle (2 * Real.pi)) =
      (⟨Prod.fst, continuous_fst⟩ : C(AddCircle (2 * Real.pi) × S, AddCircle (2 * Real.pi)))
        (vanishCloseGapLift S z) := rfl

private def vanishCloseGapSlabRoot (a b : ℝ) (r : C(Carrier outer, ℝ)) :
    C(Circle × vanishCloseGapSlab outer a b, ℝ) :=
  r.comp ⟨fun z : Circle × vanishCloseGapSlab outer a b ↦ z.2.val,
    continuous_subtypeVal.comp continuous_snd⟩

/-- The weak equation for Hermitian profiles, restricted to a magnitude slab. -/
private theorem vanishCloseGap_slab_weak {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 0 ≤ b)
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    [∀ j, IsFiniteMeasure ((ν j).comap (Prod.map id
      (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer)))]
    (r : C(Carrier outer, ℝ)) (hweak : VanishCloseGapWeakCovariance V r ν)
    (w : C(vanishCloseGapSlab outer a b, ℝ)) (R : ℝ → CMat) (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (hherm : ∀ t, (R t).IsHermitian) :
    vanishCloseGapTrace (fun j ↦ (ν j).comap (Prod.map id
      (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer)))
      (vanishCloseGapConj (vanishCloseGapSlabRoot a b r)
        (vanishCloseGapLift (vanishCloseGapSlab outer a b))
        (w.comp (⟨Prod.snd, continuous_snd⟩ : C(AddCircle (2 * Real.pi) ×
          vanishCloseGapSlab outer a b, vanishCloseGapSlab outer a b)) • circleFrozenCovarianceTest
          (X := AddCircle (2 * Real.pi) × vanishCloseGapSlab outer a b)
          ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩
          (vanishCloseGapMagnitude outer a b hb) V (vanishCloseGapMagnitude_pos ha hb) hV
          R hR hper)) = 0 := by
  set a₀ := a / (1 + a) with ha₀
  set b₀ := b / (1 + b) with hb₀
  have h₀ : 0 < a₀ := div_pos ha (by linarith)
  have h₁ : b₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h₂ : a₀ ≤ b₀ := by
    rw [ha₀, hb₀, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < a₀ - 2 * δ ∧ b₀ + 2 * δ < 1 := by
    have hm : 0 < min a₀ (1 - b₀) := lt_min h₀ (by linarith)
    exact ⟨min a₀ (1 - b₀) / 3, by linarith, by linarith [min_le_left a₀ (1 - b₀)],
      by linarith [min_le_right a₀ (1 - b₀)]⟩
  let χ : ContDiffBump ((a₀ + b₀) / 2) :=
    ⟨(b₀ - a₀) / 2 + δ, (b₀ - a₀) / 2 + 2 * δ, by linarith, by linarith⟩
  have hχ₁ (u : ℝ) (hu : u ∈ Icc a₀ b₀) : χ u = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -((b₀ - a₀) / 2 + δ) ≤ _ ∧ _ ≤ (b₀ - a₀) / 2 + δ
    constructor <;> linarith [hu.1, hu.2]
  have hχ₀ (u : ℝ) (hu : χ u ≠ 0) : u ∈ Icc (a₀ - 2 * δ) (b₀ + 2 * δ) := by
    have hm : u ∈ Function.support χ := hu
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at hm
    have h1 : -((b₀ - a₀) / 2 + 2 * δ) < u - (a₀ + b₀) / 2 := hm.1
    have h2 : u - (a₀ + b₀) / 2 < (b₀ - a₀) / 2 + 2 * δ := hm.2
    constructor <;> linarith
  let cl (u : ℝ) : ℝ := max (a₀ - 2 * δ) (min u (b₀ + 2 * δ))
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcl₀ (u : ℝ) : 0 < cl u := hδa.trans_le (le_max_left _ _)
  have hcl₁ (u : ℝ) : cl u < 1 :=
    max_lt (by linarith) ((min_le_right _ _).trans_lt hδb)
  have hclu (u : ℝ) (hu : u ∈ Icc (a₀ - 2 * δ) (b₀ + 2 * δ)) : cl u = u := by
    change max _ (min _ _) = _
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have huc : Continuous fun x : Carrier outer ↦ x.val.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtypeVal)))
  let k : C(Carrier outer, ℝ) := ⟨fun x ↦ cl x.val.2.2.2.1 / (1 - cl x.val.2.2.2.1),
    (hcl.comp huc).div (continuous_const.sub (hcl.comp huc))
      fun x ↦ (sub_pos.mpr (hcl₁ _)).ne'⟩
  have hk (x : Carrier outer) : 0 < k x := div_pos (hcl₀ _) (sub_pos.mpr (hcl₁ _))
  have hkm (x : Carrier outer) (hx : x.val.2.2.2.1 ∈ Icc (a₀ - 2 * δ) (b₀ + 2 * δ)) :
      k x = graphJoinCompactMagnitude x.val := by
    change cl _ / (1 - cl _) = _
    rw [hclu _ hx]
    rfl
  let B := circleFrozenCovarianceTest (X := AddCircle (2 * Real.pi) × Carrier outer)
    ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩ k V hk hV R hR hper
  let M := vanishCloseGapConj ⟨fun z : Circle × Carrier outer ↦ r z.2,
    r.continuous.comp continuous_snd⟩ (vanishCloseGapLift _) B
  have hM (z : Circle × Carrier outer) : M z = vanishCloseGapRoot (r z.2) *
      covarianceOperator (complexScaledHillGenerator (k z.2) (V (Complex.arg z.1)))
        (R (Complex.arg z.1)) (deriv R (Complex.arg z.1)) * vanishCloseGapRoot (r z.2) := by
    change vanishCloseGapRoot (r z.2) * B (vanishCloseGapLift _ z) * vanishCloseGapRoot (r z.2) = _
    rw [circleFrozenCovarianceTest_of_coe _ _ _ _ _ _ _ _ _ _ _ (vanishCloseGapLift_angle z)]
    rfl
  let g (j : Fin 4) : C(Circle × Carrier outer, ℝ) :=
    ⟨fun z ↦ χ z.2.val.2.2.2.1 * vanishCloseGapProbe j (M z),
      (χ.continuous.comp (huc.comp continuous_snd)).mul
        ((vanishCloseGapProbe j).continuous.comp M.continuous)⟩
  have hg (f : C(Carrier outer, ℝ)) : ∑ j, ∫ z, f z.2 * g j z ∂ν j = 0 := by
    refine vanishCloseGap_extend_smooth ν g (fun φ hφ ↦ ?_) f
    have hχs : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ φ x * χ x.2.2.2.1 :=
      hφ.mul (χ.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp
        (contDiff_snd.comp contDiff_snd))))
    have h := hweak (fun x ↦ φ x * χ x.2.2.2.1) (a₀ - 2 * δ) (b₀ + 2 * δ) R hδa hδb hχs
      (fun x hx ↦ hχ₀ _ (right_ne_zero_of_mul hx)) hR hper hherm
    refine Eq.trans ?_ h
    unfold weylMatrixMeasureTraceIntegral
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    change φ z.2.val * (χ z.2.val.2.2.2.1 * vanishCloseGapProbe j (M z)) =
      vanishCloseGapProbe j ((φ z.2.val * χ z.2.val.2.2.2.1) • _)
    rw [map_smul, smul_eq_mul, mul_assoc]
    by_cases hz : χ z.2.val.2.2.2.1 = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hM, hkm _ (hχ₀ _ hz)]
  have h := vanishCloseGap_restrict_closed ν g hg (isClosed_vanishCloseGapSlab outer a b) w
  rw [vanishCloseGapTrace_apply]
  refine Eq.trans ?_ h
  unfold weylMatrixMeasureTraceIntegral
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun y ↦ ?_)
  have hy : y.2.val.val.2.2.2.1 ∈ Icc a₀ b₀ := y.2.property.2
  change vanishCloseGapProbe j (vanishCloseGapRoot (r y.2.val) *
    (w y.2 • circleFrozenCovarianceTest _ _ _ V _ hV R hR hper (vanishCloseGapLift _ y)) *
      vanishCloseGapRoot (r y.2.val)) = w y.2 * (χ y.2.val.val.2.2.2.1 *
        vanishCloseGapProbe j (M (y.1, y.2.val)))
  rw [hχ₁ _ hy, one_mul, hM, hkm _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    circleFrozenCovarianceTest_of_coe _ _ _ _ _ _ _ _ _ _ _ (vanishCloseGapLift_angle y),
    Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_eq_mul]
  rfl

/-- (8.24) on a magnitude slab. A positive matrix measure on the fast circle times the carrier which
satisfies the weak frozen equation after the normalization `diag (r, 1)` represents, on every
compact slab of positive finite magnitudes, each pair of measures dominated by a multiple of the
slow marginal of the trace. -/
theorem vanishCloseGapFaceCovariance_of_weak {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    (hpsd : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef)
    (r : C(Carrier outer, ℝ)) (hr : ∀ x, 0 < r x)
    (hweak : VanishCloseGapWeakCovariance V r ν)
    {p m : Measure (Carrier outer)} {c : ℝ≥0}
    (hdom : p + m ≤ c • ((ν 0).map Prod.snd + (ν 1).map Prod.snd)) :
    VanishCloseGapFaceCovariance V hV p m a b := by
  have hb : 0 ≤ b := ha.le.trans hab
  refine ⟨ha, hb, ?_⟩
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
  have hρ (y : Circle × S) : 0 < ρ y := hr _
  let rinv : C(Circle × S, ℝ) :=
    ⟨fun y ↦ (ρ y ^ 2)⁻¹, (ρ.continuous.pow 2).inv₀ fun y ↦ (pow_pos (hρ y) 2).ne'⟩
  let K : ℝ := 1 + ‖rinv‖
  have hK₁ : 1 ≤ K := le_add_of_nonneg_right (norm_nonneg _)
  have hK₂ (y : Circle × S) : 1 ≤ K * ρ y ^ 2 := by
    have h := (le_abs_self _).trans (rinv.norm_coe_le_norm y)
    change (ρ y ^ 2)⁻¹ ≤ ‖rinv‖ at h
    calc
      1 = (ρ y ^ 2)⁻¹ * ρ y ^ 2 := (inv_mul_cancel₀ (pow_pos (hρ y) 2).ne').symm
      _ ≤ K * ρ y ^ 2 := mul_le_mul_of_nonneg_right (h.trans (by linarith)) (sq_nonneg _)
  let L : C(AddCircle (2 * Real.pi) × S, CMat) →L[ℝ] ℝ :=
    (vanishCloseGapTrace ν').comp (vanishCloseGapConj ρ (vanishCloseGapLift S))
  have hLstar (A : C(AddCircle (2 * Real.pi) × S, CMat)) : L (star A) = L A := by
    change vanishCloseGapTrace ν' (vanishCloseGapConj ρ (vanishCloseGapLift S) (star A)) = _
    rw [vanishCloseGapConj_star, vanishCloseGapTrace_star]
    rfl
  have hLpos (A : C(AddCircle (2 * Real.pi) × S, CMat)) (hA : ∀ x, (A x).PosSemidef) :
      0 ≤ L A :=
    vanishCloseGapTrace_nonneg ν' hpsd' _ (vanishCloseGapConj_posSemidef ρ _ A hA)
  have hcK : 0 ≤ (c : ℝ) * K := mul_nonneg c.coe_nonneg (zero_le_one.trans hK₁)
  refine ⟨((c : ℝ) * K) • L, fun A ↦ ?_, fun w hw z ↦ ?_, ?_, fun f hf ↦ ?_⟩
  · change ((c : ℝ) * K) * L (star A) = ((c : ℝ) * K) * L A
    rw [hLstar]
  · exact mul_nonneg hcK (hLpos _ fun x ↦
      (Matrix.posSemidef_vecMulVec_self_star z).smul (hw x))
  · intro w R hR hper
    change ((c : ℝ) * K) * L _ = 0
    refine mul_eq_zero_of_right _ ?_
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
  · let F : C(Circle × S, ℝ) := f.comp ⟨Prod.snd, continuous_snd⟩
    have hF (y : Circle × S) : 0 ≤ F y := hf _
    let G : C(Circle × S, ℝ) := F * ρ ^ 2
    have hL : L (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ 1 f) =
        (∫ y, G y ∂ν' 0) + ∫ y, F y ∂ν' 1 := by
      change vanishCloseGapTrace ν' _ = _
      rw [vanishCloseGapTrace_apply]
      unfold weylMatrixMeasureTraceIntegral
      have hp (j : Fin 4) (y : Circle × S) :
          (Matrix.trace (vanishCloseGapConj ρ (vanishCloseGapLift S)
            (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ 1 f) y *
              weylPolarizationMatrix (Pi.single j 1))).re = ![G y, F y, 0, 0] j :=
        vanishCloseGapProbe_scalar j (ρ y) (F y)
      have hi (j : Fin 4) := integral_congr_ae (μ := ν' j) (.of_forall (hp j))
      refine (Finset.sum_congr rfl fun j _ ↦ hi j).trans ?_
      rw [Fin.sum_univ_four]
      change (∫ y, G y ∂ν' 0) + (∫ y, F y ∂ν' 1) + (∫ _, (0 : ℝ) ∂ν' 2) +
        (∫ _, (0 : ℝ) ∂ν' 3) = _
      rw [integral_zero, integral_zero, add_zero, add_zero]
    have hσ : (p + m).comap Subtype.val ≤
        c • ((ν' 0).map Prod.snd + (ν' 1).map Prod.snd) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      have hs' : MeasurableSet (Subtype.val '' s : Set (Carrier outer)) :=
        (MeasurableEmbedding.subtypeVal hS).measurableSet_image.mpr hs
      have hset : e '' (Prod.snd ⁻¹' s) = Prod.snd ⁻¹' (Subtype.val '' s) := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, hy, rfl⟩
        · rintro ⟨x, hx, hxz⟩
          exact ⟨(z.1, x), hx, Prod.ext rfl hxz⟩
      have hj (j : Fin 4) : (ν' j).map Prod.snd s = (ν j).map Prod.snd (Subtype.val '' s) := by
        rw [Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs',
          hemb.comap_apply, hset]
      rw [(MeasurableEmbedding.subtypeVal hS).comap_apply]
      refine (hdom _).trans_eq ?_
      rw [smul_apply, smul_apply, add_apply, add_apply, hj, hj]
    have hmap (j : Fin 4) : (∫ x, f x ∂(ν' j).map Prod.snd) = ∫ y, F y ∂ν' j :=
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable
    have h₁ : (∫ x, f x ∂(p + m).comap Subtype.val) ≤
        c * ((∫ y, F y ∂ν' 0) + ∫ y, F y ∂ν' 1) := by
      have hfi (j : Fin 4) : Integrable f ((ν' j).map Prod.snd) := integrable_test f
      refine (integral_mono_measure hσ (.of_forall hf)
        (((hfi 0).add_measure (hfi 1)).smul_measure_nnreal)).trans_eq ?_
      rw [integral_smul_nnreal_measure, integral_add_measure (hfi 0) (hfi 1), hmap, hmap]
      rfl
    have h₂ : (∫ y, F y ∂ν' 0) ≤ K * ∫ y, G y ∂ν' 0 := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_test F) ((integrable_test G).const_mul K) fun y ↦ ?_
      change F y ≤ K * (F y * ρ y ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left (hK₂ y) (hF y)]
    have h₃ : (∫ y, F y ∂ν' 1) ≤ K * ∫ y, F y ∂ν' 1 :=
      le_mul_of_one_le_left (integral_nonneg hF) hK₁
    change _ ≤ ((c : ℝ) * K) * L _
    rw [hL, mul_assoc, mul_add]
    exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) c.coe_nonneg)

end Slab

end NLW

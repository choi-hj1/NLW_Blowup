module

public import NLW.Scalar.WeylEvaluatedPositivity
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-! # Joint extraction of two-component compactified Weyl measures -/

public section

namespace NLW

open Filter Function Set MeasureTheory TopologicalSpace
open scoped ComplexConjugate FourierTransform SchwartzMap ContDiff InnerProductSpace Topology CompactlySupported Matrix ComplexOrder

/-- The coefficients which recover a Hermitian quadratic form at `(a,b)` from its
values at `(1,0)`, `(0,1)`, `(1,1)`, and `(1,I)`, in that order. -/
@[expose] noncomputable def weylPolarizationWeights (a b : ℂ) : Fin 4 → ℝ :=
  ![Complex.normSq a - (conj a * b).re - (conj a * b).im,
    Complex.normSq b - (conj a * b).re - (conj a * b).im,
    (conj a * b).re, (conj a * b).im]

/-- The Hermitian matrix recovered from four real polarization values. -/
@[expose] noncomputable def weylPolarizationMatrix (d : Fin 4 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let r := (d 2 - d 0 - d 1) / 2
  let s := (d 0 + d 1 - d 3) / 2
  !![(d 0 : ℂ), ⟨r, s⟩; ⟨r, -s⟩, (d 1 : ℂ)]

private theorem polarization_quadratic (d : Fin 4 → ℝ) (a b : ℂ) :
    (star (![a, b] : Fin 2 → ℂ) ⬝ᵥ (weylPolarizationMatrix d *ᵥ ![a, b])).re =
      ∑ j, weylPolarizationWeights a b j * d j := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, weylPolarizationMatrix,
    weylPolarizationWeights, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem polarization_quadratic_im (d : Fin 4 → ℝ) (a b : ℂ) :
    (star (![a, b] : Fin 2 → ℂ) ⬝ᵥ (weylPolarizationMatrix d *ᵥ ![a, b])).im = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, weylPolarizationMatrix,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem polarization_posSemidef (d : Fin 4 → ℝ)
    (h : ∀ a b : ℂ, 0 ≤ ∑ j, weylPolarizationWeights a b j * d j) :
    (weylPolarizationMatrix d).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [weylPolarizationMatrix, Matrix.conjTranspose_apply] <;> apply Complex.ext <;> simp
  · intro z
    have hz : (![z 0, z 1] : Fin 2 → ℂ) = z := by
      ext i
      fin_cases i <;> rfl
    rw [← hz]
    exact Complex.nonneg_iff.mpr
      ⟨polarization_quadratic d _ _ ▸ h _ _, (polarization_quadratic_im d _ _).symm⟩

private theorem exists_joint_limits {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]
    (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n j v, ‖L n j v‖ ≤ M * ‖v‖) :
    ∃ (σ : ℕ → ℕ) (Λ : Fin 4 → V →ₗ[ℝ] ℝ), StrictMono σ ∧
      ∀ j v, Tendsto (fun n ↦ L (σ n) j v) atTop (𝓝 (Λ j v)) := by
  let S (n : ℕ) : (Fin 4 → V) →ₗ[ℝ] ℝ := ∑ j, (L n j).comp (LinearMap.proj j)
  have hS (n : ℕ) (v : Fin 4 → V) : ‖S n v‖ ≤ (4 * M) * ‖v‖ := by
    simp only [S, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (hbound n j (v j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) hM)).trans_eq ?_)
    simp [mul_assoc]
  obtain ⟨σ, F, hσ, hF, _⟩ := exists_linearMap_subseq_tendsto S (by positivity) hS
  classical
  let J (j : Fin 4) : V →ₗ[ℝ] (Fin 4 → V) := LinearMap.single ℝ (fun _ : Fin 4 ↦ V) j
  refine ⟨σ, fun j ↦ F.comp (J j), hσ, fun j v ↦ ?_⟩
  simpa [S, J, LinearMap.single_apply, Pi.single_apply, apply_ite] using hF (J j v)

private theorem integrable_test {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : C(X, ℝ))
    {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_integral_test {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [OpensMeasurableSpace X] :
    Continuous (fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real univ, ENNReal.toReal_nonneg⟩)
    (fun f g ↦ ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (integrable_test f) (integrable_test g), mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall fun x ↦ (f - g).norm_coe_le_norm x)

private theorem weighted_measure_apply {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)] (c : Fin 4 → ℝ)
    {s : Set X} :
    (∑ j, ENNReal.ofReal (c j) • μ j).real s =
      ∑ j, max (c j) 0 * (μ j).real s := by
  rw [measureReal_def, _root_.sum_apply Finset.univ (fun j : Fin 4 ↦ ENNReal.ofReal (c j) • μ j) s, ENNReal.toReal_sum]
  · simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
      measureReal_def]
  · intro j _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private theorem weighted_measure_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)] (c : Fin 4 → ℝ)
    (f : C(X, ℝ)) :
    (∫ x, f x ∂(∑ j, ENNReal.ofReal (c j) • μ j)) =
      ∑ j, max (c j) 0 * ∫ x, f x ∂μ j := by
  rw [integral_finsetSum_measure (fun j _ ↦ (integrable_test (μ := μ j) f).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal', smul_eq_mul]

private theorem weighted_measure_nonneg {X V : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddCommGroup V] [Module ℝ V]
    (i : V →ₗ[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V) (hunit : i unit = 1)
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)] (c : Fin 4 → ℝ)
    (hpos : ∀ v, (∀ x, 0 ≤ i v x) → 0 ≤ ∑ j, c j * ∫ x, i v x ∂μ j)
    {s : Set X} (_hs : MeasurableSet s) :
    0 ≤ ∑ j, c j * (μ j).real s := by
  let L : V →ₗ[ℝ] ℝ := ∑ j, c j •
    ({ toFun := fun v ↦ ∫ x, i v x ∂μ j
       map_add' := fun v w ↦ by
         simp only [map_add, add_apply]
         exact integral_add (integrable_test (i v)) (integrable_test (i w))
       map_smul' := fun r v ↦ by
         simp only [map_smul, smul_apply, RingHom.id_apply]
         exact integral_smul r _ } : V →ₗ[ℝ] ℝ)
  have hL (v : V) : L v = ∑ j, c j * ∫ x, i v x ∂μ j := by
    simp [L, smul_eq_mul]
  obtain ⟨ν, hν, _, hrep, _⟩ := exists_measure_of_positive_linearMap i hi unit hunit L
    (fun v hv ↦ hL v ▸ hpos v hv)
  let := hν
  let μplus := ∑ j, ENNReal.ofReal (c j) • μ j
  let μminus := ∑ j, ENNReal.ofReal (-c j) • μ j
  have : IsFiniteMeasure μplus := by
    unfold μplus
    constructor
    rw [_root_.sum_apply Finset.univ _ (univ : Set X)]
    exact ENNReal.sum_lt_top.mpr (fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top (μ j) univ))
  have : IsFiniteMeasure μminus := by
    unfold μminus
    constructor
    rw [_root_.sum_apply Finset.univ _ (univ : Set X)]
    exact ENNReal.sum_lt_top.mpr (fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top (μ j) univ))
  have coeff (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have heq : μplus = μminus + ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ x, f.toContinuousMap x ∂μplus) = ∫ x, f.toContinuousMap x ∂(μminus + ν)
    apply hi.induction_on
      (p := fun g : C(X, ℝ) ↦ (∫ x, g x ∂μplus) = ∫ x, g x ∂(μminus + ν))
      f.toContinuousMap
      (isClosed_eq (continuous_integral_test μplus) (continuous_integral_test (μminus + ν)))
    intro v
    rw [integral_add_measure (integrable_test (i v)) (integrable_test (i v)), hrep, hL,
      weighted_measure_integral μ c, weighted_measure_integral μ (fun j ↦ -c j)]
    apply sub_eq_zero.mp
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← sub_mul, coeff, sub_self]
  have h := congrArg (fun ν : Measure X ↦ ν.real s) heq
  change μplus.real s = (μminus + ν).real s at h
  rw [measureReal_add_apply, weighted_measure_apply μ c,
    weighted_measure_apply μ (fun j ↦ -c j)] at h
  have hh : (∑ j, c j * (μ j).real s) = ν.real s := by
    rw [← add_sub_cancel_left (∑ j, max (-c j) 0 * (μ j).real s) (ν.real s), ← h,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul, coeff]
  rw [hh]
  exact ENNReal.toReal_nonneg

/-- The matrix associated with the four finite measures of the diagonal and polarized tests. -/
@[expose] noncomputable def weylMatrixMeasure {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) (s : Set X) : Matrix (Fin 2) (Fin 2) ℂ :=
  weylPolarizationMatrix fun j ↦ (μ j).real s

/-- The empty set has zero matrix mass. -/
@[simp] theorem weylMatrixMeasure_empty {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) : weylMatrixMeasure μ ∅ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylMatrixMeasure, weylPolarizationMatrix, Complex.ext_iff]

/-- The real trace is the sum of the diagonal measures on each set. -/
theorem trace_re_weylMatrixMeasure {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)] (s : Set X) :
    (Matrix.trace (weylMatrixMeasure μ s)).re = (μ 0 + μ 1).real s := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, weylMatrixMeasure, weylPolarizationMatrix,
    measureReal_add_apply]

/-- The matrix of four finite measures is countably additive on disjoint measurable sets. -/
theorem hasSum_weylMatrixMeasure {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (s : ℕ → Set X) (hm : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) :
    ∀ i j, HasSum (fun n ↦ weylMatrixMeasure μ (s n) i j)
      (weylMatrixMeasure μ (⋃ n, s n) i j) := by
  have h (k : Fin 4) : HasSum (fun n ↦ (μ k).real (s n)) ((μ k).real (⋃ n, s n)) := by
    have he := measure_iUnion (μ := μ k) hd hm
    simp only [measureReal_def, he]
    rw [ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (he ▸ measure_ne_top _ _)
  have hr := (((h 2).sub (h 0)).sub (h 1)).mul_left (1 / 2 : ℝ)
  have hi := (((h 0).add (h 1)).sub (h 3)).mul_left (1 / 2 : ℝ)
  have hri := (Complex.ofRealCLM.hasSum (h 0))
  have hrj := (Complex.ofRealCLM.hasSum (h 1))
  intro i j
  fin_cases i <;> fin_cases j
  · exact hri
  · have ht := (Complex.ofRealCLM.hasSum hr).add
      ((Complex.ofRealCLM.hasSum hi).mul_right Complex.I)
    convert ht using 1
    · funext n
      apply Complex.ext <;> simp [weylMatrixMeasure, weylPolarizationMatrix] <;> ring
    · apply Complex.ext <;> simp [weylMatrixMeasure, weylPolarizationMatrix] <;> ring
  · have ht := (Complex.ofRealCLM.hasSum hr).add
      ((Complex.ofRealCLM.hasSum hi.neg).mul_right Complex.I)
    convert ht using 1
    · funext n
      apply Complex.ext <;> simp [weylMatrixMeasure, weylPolarizationMatrix] <;> ring
    · apply Complex.ext <;> simp [weylMatrixMeasure, weylPolarizationMatrix] <;> ring
  · exact hrj

private noncomputable def rationalComplex (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

private theorem denseRange_rationalComplex : DenseRange rationalComplex :=
  ((Complex.equivRealProdCLM.symm.surjective.denseRange).comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    Complex.equivRealProdCLM.symm.continuous)

/-- A single subsequence of four bounded polarizations represents every quadratic test.
Asymptotic positivity in rational complex directions suffices for positivity of the
matrix on every measurable set. -/
theorem exists_joint_polarized_measure
    {X V : Type*} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeparableSpace V] (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V)
    (hunit : i unit = 1) (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n j v, ‖L n j v‖ ≤ M * ‖v‖)
    (hpos : ∀ (a b : ℚ × ℚ) v, (∀ x, 0 ≤ i v x) → ∀ δ > 0,
      ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L n j v)
    {E : ℝ} (htrace : Tendsto (fun n ↦ L n 0 unit + L n 1 unit) atTop (𝓝 E)) :
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono σ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ j v, Tendsto (fun n ↦ L (σ n) j v) atTop (𝓝 (∫ x, i v x ∂μ j))) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E := by
  obtain ⟨σ, F, hσ, hF⟩ := exists_joint_limits L hM hbound
  have hp (a b : ℚ × ℚ) (v : V) (hv : ∀ x, 0 ≤ i v x) :
      0 ≤ ∑ j, weylPolarizationWeights (rationalComplex a) (rationalComplex b) j * F j v := by
    have ht := tendsto_finsetSum Finset.univ (fun j _ ↦
      (tendsto_const_nhds (x := weylPolarizationWeights (rationalComplex a)
        (rationalComplex b) j)).mul (hF j v))
    by_contra! hn
    have hδ : 0 < -(∑ j, weylPolarizationWeights (rationalComplex a)
        (rationalComplex b) j * F j v) / 2 := by linarith only [hn]
    have he := ge_of_tendsto ht (hσ.tendsto_atTop.eventually (hpos a b v hv _ hδ))
    linarith only [hn, he]
  have hd (j : Fin 4) (v : V) (hv : ∀ x, 0 ≤ i v x) : 0 ≤ F j v := by
    fin_cases j
    · simpa [rationalComplex, weylPolarizationWeights, Fin.sum_univ_succ,
        Complex.normSq_apply] using hp (1, 0) (0, 0) v hv
    · simpa [rationalComplex, weylPolarizationWeights, Fin.sum_univ_succ,
        Complex.normSq_apply] using hp (0, 0) (1, 0) v hv
    · simpa [rationalComplex, weylPolarizationWeights, Fin.sum_univ_succ,
        Complex.normSq_apply] using hp (1, 0) (1, 0) v hv
    · simpa [rationalComplex, weylPolarizationWeights, Fin.sum_univ_succ,
        Complex.normSq_apply] using hp (1, 0) (0, 1) v hv
  have hμ (j : Fin 4) := exists_measure_of_positive_linearMap i.toLinearMap hi unit hunit
    (F j) (hd j)
  choose μ hfin hregular hrep hmass using hμ
  let := hfin
  refine ⟨σ, μ, hσ, hfin, hregular, fun j v ↦ hrep j v ▸ hF j v, ?_, ?_⟩
  · intro s hs
    apply polarization_posSemidef
    intro a b
    refine (denseRange_rationalComplex.prodMap denseRange_rationalComplex).induction_on
      (p := fun z : ℂ × ℂ ↦ 0 ≤ ∑ j, weylPolarizationWeights z.1 z.2 j * (μ j).real s)
      (a, b) (isClosed_le continuous_const ?_) ?_
    · refine continuous_finsetSum _ ?_
      intro j _
      fin_cases j <;> simp [weylPolarizationWeights] <;> fun_prop
    · rintro ⟨a, b⟩
      apply weighted_measure_nonneg i.toLinearMap hi unit hunit μ _ _ hs
      intro v hv
      simp_rw [hrep]
      exact hp a b v hv
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, weylMatrixMeasure, weylPolarizationMatrix]
    rw [hmass, hmass]
    exact tendsto_nhds_unique ((hF 0 unit).add (hF 1 unit)) (htrace.comp hσ.tendsto_atTop)

private theorem free_frequency_linear_combination
    {T : Type*} [MeasurableSpace T] {μ : Measure (T × Space)}
    {u v : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u)
    (hv : free_of_bounded_frequencies μ v) (a b : ℂ) :
    free_of_bounded_frequencies μ (fun n ↦ a • u n + b • v n) := by
  obtain ⟨U, hU⟩ := hu.2.1
  obtain ⟨V, hV⟩ := hv.2.1
  refine ⟨fun n ↦ ((hu.1 n).const_smul a).add ((hv.1 n).const_smul b),
    ⟨‖a‖ * U + ‖b‖ * V, fun n ↦ ?_⟩, fun R ↦ ?_⟩
  · refine (lpNorm_add_le ((hu.1 n).const_smul a) (by norm_num)).trans ?_
    rw [lpNorm_const_smul, lpNorm_const_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hU n) (norm_nonneg a))
      (mul_le_mul_of_nonneg_left (hV n) (norm_nonneg b))
  · let K := {p : T × Space | japaneseBracket p.2 ≤ R}
    have hK : MeasurableSet K := measurableSet_le
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
    have ht := ((tendsto_const_nhds (x := ‖a‖)).mul (hu.2.2 R)).add
      ((tendsto_const_nhds (x := ‖b‖)).mul (hv.2.2 R))
    simp only [mul_zero, add_zero] at ht
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ht
    have he (r : ℂ) (g : T × Space → ℂ) : K.indicator (r • g) = r • K.indicator g := by
      funext x
      exact Set.indicator_const_smul_apply K r g x
    change lpNorm (K.indicator (a • u n + b • v n)) 2 μ ≤ _
    rw [Set.indicator_add', he, he]
    exact (lpNorm_add_le (((hu.1 n).indicator hK.nullMeasurableSet).const_smul a) (by norm_num)).trans_eq
      (by simp only [lpNorm_const_smul, K, coe_nnNorm])

private theorem timeWeyl_integrable_shift {T : Type*} [MeasurableSpace T]
    {q : T × Space × Space → ℂ} {W : Space → ℝ} (hq : Measurable q) (hW : Integrable W)
    (hbound : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ W z) (u : T → 𝓢(Space, ℂ)) (x : T × Space) :
    Integrable (fun z ↦ q (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u x.1 (x.2 - z)) := by
  refine (hW.mul_const (SchwartzMap.seminorm ℝ 0 0 (u x.1))).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((hq.comp (measurable_const.prodMk (measurable_id.prodMk
      (measurable_const.sub (measurable_id.const_smul (1 / 2 : ℝ)))))).mul
      ((u x.1).continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hbound _ _ _) ((u x.1).norm_le_seminorm ℝ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hbound x.1 z (x.2 - (1 / 2 : ℝ) • z)))

private theorem timeWeyl_linear_input {T : Type*} [MeasurableSpace T]
    {q : T × Space × Space → ℂ} {W : Space → ℝ} (hq : Measurable q) (hW : Integrable W)
    (hb : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ W z) (u v : T → 𝓢(Space, ℂ)) (a b : ℂ)
    (x : T × Space) :
    timeWeylShiftIntegral volume q (fun y ↦ (a • u y.1 + b • v y.1) y.2) x =
      a * timeWeylShiftIntegral volume q (fun y ↦ u y.1 y.2) x +
      b * timeWeylShiftIntegral volume q (fun y ↦ v y.1 y.2) x := by
  simp only [timeWeylShiftIntegral, weylShiftIntegral, add_apply,
    smul_apply, smul_eq_mul]
  simp_rw [mul_add, mul_left_comm (_ : ℂ) a, mul_left_comm (_ : ℂ) b]
  rw [integral_add ((timeWeyl_integrable_shift hq hW hb u x).const_mul a)
    ((timeWeyl_integrable_shift hq hW hb v x).const_mul b), integral_const_mul, integral_const_mul]

private theorem re_pair_polarization (A B C D a b : ℂ) :
    (a * conj a * A + b * conj b * B + a * conj b * C + b * conj a * D).re =
      ∑ j, weylPolarizationWeights a b j *
        (![A.re, B.re, (A + B + C + D).re,
          (A + B + (-Complex.I) * C + Complex.I * D).re] : Fin 4 → ℝ) j := by
  simp [Fin.sum_univ_succ, weylPolarizationWeights, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

private theorem memLp_joint_conj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} (hu : MemLp u 2 μ) : MemLp (fun x ↦ conj (u x)) 2 μ :=
  hu.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun x ↦ (Complex.norm_conj (u x)).le)

/-- The four scalar polarizations determine the pairing in every complex direction. -/
private theorem integral_pair_polarization
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {q : T × Space × Space → ℂ} {W : Space → ℝ} (hq : Measurable q) (hW : Integrable W)
    (hb : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ W z)
    (u v : T → 𝓢(Space, ℂ)) (a b : ℂ)
    (hu : MemLp (fun x : T × Space ↦ u x.1 x.2) 2 (τ.prod volume))
    (hv : MemLp (fun x : T × Space ↦ v x.1 x.2) 2 (τ.prod volume))
    (hAu : MemLp (timeWeylShiftIntegral volume q (fun x ↦ u x.1 x.2)) 2 (τ.prod volume))
    (hAv : MemLp (timeWeylShiftIntegral volume q (fun x ↦ v x.1 x.2)) 2 (τ.prod volume)) :
    let J := fun (f : T → 𝓢(Space, ℂ)) ↦ (∫ x, timeWeylShiftIntegral volume q
      (fun y ↦ f y.1 y.2) x * conj (f x.1 x.2) ∂(τ.prod volume)).re
    J (fun t ↦ a • u t + b • v t) =
      ∑ j, weylPolarizationWeights a b j *
        (![J u, J v, J (fun t ↦ (1 : ℂ) • u t + (1 : ℂ) • v t),
          J (fun t ↦ (1 : ℂ) • u t + Complex.I • v t)] : Fin 4 → ℝ) j := by
  intro J
  let U := timeWeylShiftIntegral volume q (fun x ↦ u x.1 x.2)
  let V := timeWeylShiftIntegral volume q (fun x ↦ v x.1 x.2)
  let A (x : T × Space) := U x * conj (u x.1 x.2)
  let B (x : T × Space) := V x * conj (v x.1 x.2)
  let C (x : T × Space) := U x * conj (v x.1 x.2)
  let D (x : T × Space) := V x * conj (u x.1 x.2)
  have hA : Integrable A (τ.prod volume) := hAu.integrable_mul (memLp_joint_conj hu)
  have hB : Integrable B (τ.prod volume) := hAv.integrable_mul (memLp_joint_conj hv)
  have hC : Integrable C (τ.prod volume) := hAu.integrable_mul (memLp_joint_conj hv)
  have hD : Integrable D (τ.prod volume) := hAv.integrable_mul (memLp_joint_conj hu)
  have h (r s : ℂ) : J (fun t ↦ r • u t + s • v t) =
      (r * conj r * (∫ x, A x ∂(τ.prod volume)) +
       s * conj s * (∫ x, B x ∂(τ.prod volume)) +
       r * conj s * (∫ x, C x ∂(τ.prod volume)) +
       s * conj r * (∫ x, D x ∂(τ.prod volume))).re := by
    dsimp only [J]
    simp_rw [timeWeyl_linear_input hq hW hb u v r s, add_apply,
      smul_apply, smul_eq_mul, map_add, map_mul]
    have he (x : T × Space) :
        (r * U x + s * V x) * (conj r * conj (u x.1 x.2) + conj s * conj (v x.1 x.2)) =
          r * conj r * A x + s * conj s * B x + r * conj s * C x + s * conj r * D x := by
      dsimp only [A, B, C, D]
      ring
    change (∫ x, (r * U x + s * V x) *
      (conj r * conj (u x.1 x.2) + conj s * conj (v x.1 x.2)) ∂(τ.prod volume)).re = _
    simp_rw [he]
    rw [integral_add, integral_add, integral_add]
    · simp only [integral_const_mul]
    · exact hA.const_mul _
    · exact hB.const_mul _
    · exact (hA.const_mul _).add (hB.const_mul _)
    · exact hC.const_mul _
    · exact ((hA.const_mul _).add (hB.const_mul _)).add (hC.const_mul _)
    · exact hD.const_mul _
  rw [h a b, re_pair_polarization]
  have h11 := h 1 1
  have h1i := h 1 Complex.I
  simp only [map_one, mul_one, one_mul, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg] at h11 h1i
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k
  · rfl
  · rfl
  · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']
    exact h11.symm
  · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']
    exact h1i.symm

private theorem joint_lpNorm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} (hg : MemLp g 2 μ) :
    lpNorm g 2 μ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem tendsto_plateau_pairing_sub_energy
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (χ : 𝓢(Space, ℂ)) (w : ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun p : T × Space ↦ w n p.1 p.2))
    (hχ : ∀ n, MemLp (fun p : T × Space ↦ (1 - χ p.2) * w n p.1 p.2) 2 (τ.prod volume))
    (hχlim : Tendsto (fun n ↦ lpNorm (fun p : T × Space ↦ (1 - χ p.2) * w n p.1 p.2)
      2 (τ.prod volume)) atTop (𝓝 0))
    {ρ : Space → ℂ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 ≤ R)
    (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hu : free_of_bounded_frequencies (τ.prod volume)
      (fun n ↦ spatialFourierSlices (fun p : T × Space ↦ w n p.1 p.2))) :
    let u := fun n ↦ spatialFourierSlices (fun p : T × Space ↦ w n p.1 p.2)
    Tendsto (fun n ↦ (∫ x, timeWeylShiftIntegral volume
      (fun p : T × Space × Space ↦ ρ p.2.2 * 𝓕 (χ : Space → ℂ) p.2.1)
        (u n) x * conj (u n x) ∂(τ.prod volume)).re -
      lpNorm (u n) 2 (τ.prod volume) ^ 2) atTop (𝓝 0) := by
  intro u
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨B, hB⟩ := hu.2.1
  have he (n : ℕ) : lpNorm (u (ns n)) 2 (τ.prod volume) ^ 2 ∈ Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ lpNorm_nonneg (hB _) _⟩
  obtain ⟨E, _, ms, hms, hE⟩ := isCompact_Icc.tendsto_subseq he
  let j := ns ∘ ms
  have hj : Tendsto j atTop atTop := hns.comp hms.tendsto_atTop
  have hu' : free_of_bounded_frequencies (τ.prod volume) (fun n ↦ u (j n)) :=
    ⟨fun n ↦ hu.1 (j n), ⟨B, fun n ↦ hB (j n)⟩, fun R ↦ (hu.2.2 R).comp hj⟩
  have h := tendsto_re_timeWeyl_spatial_plateau_with_cutoff (τ := τ) χ (fun n ↦ w (j n))
    (fun n ↦ hw (j n)) (fun n ↦ hχ (j n)) (hχlim.comp hj) hρ hR hρ₁ hu' hE
  exact ⟨ms, by simpa only [sub_self, Function.comp_apply, j, u] using h.sub hE⟩

/-- The joint Fourier amplitude of a real evaluated compactified test. -/
@[expose] noncomputable def evaluatedWeylJointAmplitude
    {P T : Type*} (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℝ) (p : T → P) (H N : T → ℝ)
    (q : T × Space × Space) : ℂ :=
  𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
    (fun r ↦ (Q r : ℂ)) (p q.1) (H q.1) (N q.1) q.2.2) q.2.1

private theorem evaluatedWeylJointAmplitude_unit
    {P T : Type*} (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    (p : T → P) (H N : T → ℝ) (q : T × Space × Space) :
    evaluatedWeylJointAmplitude B χ ρ (fun _ ↦ 1) p H N q =
      (ρ q.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) q.2.1 := by
  unfold evaluatedWeylJointAmplitude
  have he : compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
      (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun _ ↦ ((1 : ℝ) : ℂ)) (p q.1) (H q.1) (N q.1) q.2.2 =
        ((ρ q.2.2 : ℂ) ^ 2) • (κ : Space → ℂ) := by
    funext y
    simp only [compactWeylTestWithDirection, compactWeylTest, Complex.ofReal_one, mul_one,
      Pi.smul_apply, smul_eq_mul, hκ]
  rw [he]
  rw [Real.fourier_eq', Real.fourier_eq']
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (_ : ℂ) ((ρ q.2.2 : ℂ) ^ 2)]
  exact integral_const_mul _ _

/-- Extract a positive two-component Weyl matrix measure along a single subsequence.
The test-norm bounds refer to the two diagonals and the real and imaginary
polarizations. The spatial plateau and bounded-frequency escape identify the
trace with the joint physical squared norm. -/
theorem exists_subseq_weyl_matrix_measure
    {P T X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeparableSpace V] {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : V → P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hχ₀ : ∀ y, 0 ≤ χ y) (hQ : ∀ v, ContDiff ℝ ∞ (Q v)) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hR : 0 ≤ R)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ A) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V) (hunit : i unit = 1)
    (hQunit : Q unit = fun _ ↦ 1)
    (hrestrict : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      ∃ x : X, ∀ v, Q v (p, y, d, u, l) = i v x)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    (w : Fin 2 → ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ j n, Measurable (fun x : T × Space ↦ w j n x.1 x.2))
    (hw₂ : ∀ j n, MemLp (fun x : T × Space ↦ w j n x.1 x.2) 2 (τ.prod volume))
    (hκw : ∀ j n, MemLp (fun x : T × Space ↦ (1 - κ x.2) * w j n x.1 x.2)
      2 (τ.prod volume))
    (hκlim : ∀ j, Tendsto (fun n ↦ lpNorm
      (fun x : T × Space ↦ (1 - κ x.2) * w j n x.1 x.2)
      2 (τ.prod volume)) atTop (𝓝 0))
    (hnorm : Tendsto (fun n ↦ lpNorm (fun x : T × Space ↦ w 0 n x.1 x.2) 2
      (τ.prod volume) ^ 2 + lpNorm (fun x : T × Space ↦ w 1 n x.1 x.2) 2
      (τ.prod volume) ^ 2) atTop (𝓝 1))
    (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n j v, ‖L n j v‖ ≤ M * ‖v‖)
    (hamplitude : ∀ n v, Measurable
      (evaluatedWeylJointAmplitude B χ ρ (Q v) (p n) (H n) (N n)))
    (henvelope : ∀ n v, ∃ W : Space → ℝ, Integrable W ∧ ∀ t z ξ,
      ‖evaluatedWeylJointAmplitude B χ ρ (Q v) (p n) (H n) (N n) (t, z, ξ)‖ ≤ W z) :
    let f (j : Fin 2) (n : ℕ) (t : T) := 𝓕 (w j n t)
    let u (j : Fin 2) (n : ℕ) (x : T × Space) := f j n x.1 x.2
    let J (a b : ℂ) (n : ℕ) (v : V) := evaluatedWeylPairing τ B χ ρ (Q v)
      (p n) (H n) (N n) (fun x ↦ (a • f 0 n x.1 + b • f 1 n x.1) x.2)
    (∀ j, free_of_bounded_frequencies (τ.prod volume) (u j)) →
    (∀ n v, (fun j ↦ L n j v) = ![J 1 0 n v, J 0 1 n v, J 1 1 n v, J 1 Complex.I n v]) →
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono σ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ j v, Tendsto (fun n ↦ L (σ n) j v) atTop (𝓝 (∫ x, i v x ∂μ j))) ∧
      (∀ a b v, Tendsto (fun n ↦ J a b (σ n) v) atTop
        (𝓝 ((star (![a,b] : Fin 2 → ℂ) ⬝ᵥ
          (weylPolarizationMatrix (fun j ↦ ∫ x, i v x ∂μ j) *ᵥ ![a,b])).re))) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = 1 := by
  intro f u J hu hL
  have huF (j : Fin 2) (n : ℕ) : u j n =
      spatialFourierSlices (fun x : T × Space ↦ w j n x.1 x.2) := by
    funext x
    simp only [u, f, spatialFourierSlices, SchwartzMap.fourier_coe]
  have hum (j : Fin 2) (n : ℕ) : Measurable (u j n) := by
    rw [huF]
    exact measurable_spatialFourierSlices (hw j n)
  have hdiag0 (n : ℕ) (v : V) : J 1 0 n v =
      evaluatedWeylPairing τ B χ ρ (Q v) (p n) (H n) (N n) (u 0 n) := by
    simp [J, u]
  have hdiag1 (n : ℕ) (v : V) : J 0 1 n v =
      evaluatedWeylPairing τ B χ ρ (Q v) (p n) (H n) (N n) (u 1 n) := by
    simp [J, u]
  have hJ (a b : ℂ) (n : ℕ) (v : V) :
      J a b n v = ∑ j, weylPolarizationWeights a b j * L n j v := by
    let q := evaluatedWeylJointAmplitude B χ ρ (Q v) (p n) (H n) (N n)
    obtain ⟨W, hW, hb⟩ := henvelope n v
    have hW₀ (z : Space) : 0 ≤ ‖W z‖ := norm_nonneg _
    have hmem (j : Fin 2) : MemLp (timeWeylShiftIntegral volume q (u j n)) 2 (τ.prod volume) := by
      have h := memLp_timeWeylShiftIntegral (τ := τ) (ν := volume) (A := fun z ↦ ‖W z‖) 0 0
        (hamplitude n v) (hum j n)
        (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa using (hb t z ξ).trans (le_abs_self _))
        (by simpa using hW.norm) (integral_nonneg (μ := (volume : Measure Space)) hW₀) (by simp) (by simpa using (hu j).1 n)
      simpa using h.1
    have hh := integral_pair_polarization (τ := τ) (q := q) (hamplitude n v) hW hb
      (f 0 n) (f 1 n) a b ((hu 0).1 n) ((hu 1).1 n) (hmem 0) (hmem 1)
    simp_rw [congrFun (hL n v)]
    simpa only [J, evaluatedWeylPairing, ← show (fun q₀ ↦ 𝓕
      (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun r ↦ (Q v r : ℂ)) (p n q₀.1) (H n q₀.1) (N n q₀.1) q₀.2.2) q₀.2.1) = q
        from rfl, one_smul, zero_smul, add_zero, zero_add] using hh
  have htraceDifference (j : Fin 2) :
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ (Q unit) (p n) (H n) (N n) (u j n) -
        lpNorm (fun x : T × Space ↦ w j n x.1 x.2) 2 (τ.prod volume) ^ 2) atTop (𝓝 0) := by
    have hRho : Continuous (fun ξ ↦ (ρ ξ : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp hρ.continuous).pow _
    have hRho₁ (ξ : Space) (hξ : R ≤ ‖ξ‖) : (ρ ξ : ℂ) ^ 2 = 1 := by
      simp [hhi ξ hξ]
    have hh := tendsto_plateau_pairing_sub_energy (τ := τ) κ (w j) (hw j) (hκw j) (hκlim j)
      hRho hR hRho₁ (by simpa only [← huF] using hu j)
    refine hh.congr fun n ↦ ?_
    have hn : lpNorm (u j n) 2 (τ.prod volume) ^ 2 =
        lpNorm (fun x : T × Space ↦ w j n x.1 x.2) 2 (τ.prod volume) ^ 2 := by
      rw [joint_lpNorm_sq ((hu j).1 n), joint_lpNorm_sq (hw₂ j n),
        integral_prod _ (((hu j).1 n).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)),
        integral_prod _ ((hw₂ j n).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
      exact integral_congr_ae (.of_forall fun t ↦ SchwartzMap.integral_norm_sq_fourier (w j n t))
    rw [← hn, huF]
    change _ = (∫ x, timeWeylShiftIntegral volume
      (evaluatedWeylJointAmplitude B χ ρ (Q unit) (p n) (H n) (N n))
      (spatialFourierSlices (fun x : T × Space ↦ w j n x.1 x.2)) x *
      conj (spatialFourierSlices (fun x : T × Space ↦ w j n x.1 x.2) x) ∂(τ.prod volume)).re - _
    rw [hQunit, show evaluatedWeylJointAmplitude B χ ρ (fun _ ↦ 1) (p n) (H n) (N n) =
      (fun q : T × Space × Space ↦ (ρ q.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) q.2.1)
      from funext (evaluatedWeylJointAmplitude_unit B χ ρ κ hκ (p n) (H n) (N n))]
  have ht : Tendsto (fun n ↦ L n 0 unit + L n 1 unit) atTop (𝓝 1) := by
    have hh := ((htraceDifference 0).add (htraceDifference 1)).add hnorm
    rw [zero_add, zero_add] at hh
    refine hh.congr fun n ↦ ?_
    have h0 := congrFun (hL n unit) (0 : Fin 4)
    have h1 := congrFun (hL n unit) (1 : Fin 4)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdiag0, hdiag1] at h0 h1
    rw [h0, h1]
    ring
  have hpos (a b : ℚ × ℚ) (v : V) (hv : ∀ x, 0 ≤ i v x) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1,a.2⟩ ⟨b.1,b.2⟩ j * L n j v := by
    let r := rationalComplex a
    let s := rationalComplex b
    have hQpos (p₀ : P) (hp₀ : p₀ ∈ A) (y d : Space) (hd : ‖d‖ ≤ 1)
        (k : ℝ) (hk : k ∈ Icc 0 1) (l : ℝ) (hl : l ∈ Icc 0 1) :
        0 ≤ χ y * Q v (p₀, y, d, k, l) := by
      by_cases hy : y ∈ K
      · obtain ⟨x, hx⟩ := hrestrict p₀ hp₀ y hy d hd k hk l hl
        rw [hx]
        exact mul_nonneg (hχ₀ y) (hv x)
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h)), zero_mul]
    have hfree := free_frequency_linear_combination (hu 0) (hu 1) r s
    have hsmeas (n : ℕ) : Measurable (fun x : T × Space ↦ (r • f 0 n x.1 + s • f 1 n x.1) x.2) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      exact ((hum 0 n).const_mul r).add ((hum 1 n).const_mul s)
    have hh := eventually_neg_le_evaluatedWeylPairing hA hK hc hEll hB hχ hχK (hQ v)
      hρ hρb hε hlo hhi hQpos hp hpA hHm hH hNm hN
      (fun n t ↦ r • f 0 n t + s • f 1 n t) hsmeas
      (by convert hfree using 1) δ hδ
    exact hh.mono fun n hn ↦ (hJ r s n v) ▸ hn
  obtain ⟨σ, μ, hσ, hmfin, hmreg, hlim, hmpos, hmass⟩ :=
    exists_joint_polarized_measure i hi unit hunit L hM hbound hpos ht
  refine ⟨σ, μ, hσ, hmfin, hmreg, hlim, fun a b v ↦ ?_, hmpos, hmass⟩
  simp only [polarization_quadratic, hJ]
  exact tendsto_finsetSum _ (fun j _ ↦ tendsto_const_nhds.mul (hlim j v))

end NLW

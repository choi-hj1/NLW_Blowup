module

public import NLW.Angular.SphericalGreen
public import NLW.Angular.LowWords
public import NLW.Acoustic.ShiftedTorusContinuation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space

import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Radial.SolidHarmonicDensity
import NLW.Angular.SymmetricLifespan
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Spherical polynomial approximation for the round slow system

Smooth splicing preserves the cap data and the positive mass margin.
Spherical polynomial projections commute with scaled rotation words.
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace NLW

/-- A smooth trace on an open neighborhood of a closed cap can be extended
across the cap by a cutoff, with a prescribed constant off the neighborhood.
The same construction preserves a lower bound by convex interpolation. -/
theorem exists_contDiff_trace_splice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E} (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f K ∧ EqOn g (fun _ => c) Uᶜ ∧
      ∀ x, g x ∈ Icc (min c (f x)) (max c (f x)) := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK hKV
  let g (x : E) := χ x * f x + (1 - χ x) * c
  have hzero (x : E) (hx : x ∉ V) : χ x = 0 := by
    have hh : x ∉ Function.support χ := hχsupp.symm ▸ hx
    simpa only [Function.mem_support, not_not] using hh
  have hgzero (x : E) (hx : x ∉ V) : g x = c := by
    simp only [g, hzero x hx, zero_mul, sub_zero, one_mul, zero_add]
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact (hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))).add
        ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const)
    · apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (closure V)ᶜ from fun hxV => hx (hVU hxV))] with y hy
      exact hgzero y (fun hyV => hy (subset_closure hyV))
  · intro x hx
    simp only [g, (hχone x).mp hx, one_mul, sub_self, zero_mul, add_zero]
  · exact fun x hx => hgzero x (fun hxV => hx (hVU (subset_closure hxV)))
  · intro x
    obtain ⟨h₀, h₁⟩ := hχrange (mem_range_self x)
    have h₂ := sub_nonneg.mpr h₁
    constructor
    · have h := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right c (f x)) h₀)
        (mul_le_mul_of_nonneg_left (min_le_left c (f x)) h₂)
      simpa only [g, ← add_mul, add_sub_cancel, one_mul] using h
    · have h := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right c (f x)) h₀)
        (mul_le_mul_of_nonneg_left (le_max_left c (f x)) h₂)
      simpa only [g, ← add_mul, add_sub_cancel, one_mul] using h

/-- On a closed admissible set, preserve the exact coefficient
`1 / R - 1 + s - c₀` and splice it to a positive constant outside the
open set where the velocity and the coefficient both have a positive margin. -/
theorem exists_contDiff_round_slow_mass_splice {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {c₀ d : ℝ} (hd : 0 < d)
    (hKpos : ∀ q ∈ K, 0 < q.2 ∧ d < 1 / q.2 - 1 + q.1 - c₀) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ q, 0 < A q ∧ d ≤ A q) ∧
      (∀ q ∈ K, A q = 1 / q.2 - 1 + q.1 - c₀) ∧
      ∀ q, (q.2 ≤ 0 ∨ 1 / q.2 - 1 + q.1 - c₀ ≤ d) → A q = d := by
  let a (q : ℝ × ℝ) := 1 / q.2 - 1 + q.1 - c₀
  let U := {q : ℝ × ℝ | 0 < q.2 ∧ d < a q}
  have hV : IsOpen {q : ℝ × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have ha : ContDiffOn ℝ ∞ a {q : ℝ × ℝ | 0 < q.2} :=
    have hInv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => 1 / q.2) {q | 0 < q.2} :=
      (contDiffOn_const (c := (1 : ℝ))).div contDiffOn_snd fun q hq =>
        (show 0 < q.2 from hq).ne'
    ((hInv.sub contDiffOn_const).add contDiffOn_fst).sub contDiffOn_const
  have hU : IsOpen U :=
    ha.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  obtain ⟨A, hA, hAK, hAc, hrange⟩ :=
    exists_contDiff_trace_splice hK hU hKpos (ha.mono fun _ h => h.1) d
  refine ⟨A, hA, fun q => ?_, hAK, fun q h => ?_⟩
  · have hqA : d ≤ A q := by
      by_cases hq : q ∈ U
      · have h := (hrange q).1
        rwa [min_eq_left hq.2.le] at h
      · exact (hAc hq).ge
    exact ⟨hd.trans_le hqA, hqA⟩
  · exact hAc (fun hq => h.elim (fun h' => hq.1.not_ge h') (fun h' => hq.2.not_ge h'))

private noncomputable def roundPolynomialMonomial (k : ℕ) (b : Fin k → Fin 3)
    (x : Space) : ℝ :=
  ∏ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (b j)) x

private theorem contDiff_roundPolynomialMonomial (k : ℕ) (b : Fin k → Fin 3) :
    ContDiff ℝ ∞ (roundPolynomialMonomial k b) :=
  contDiff_prod (t := Finset.univ) fun j _ =>
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (b j))).contDiff

private theorem homogeneous_roundPolynomialMonomial (k : ℕ) (b : Fin k → Fin 3)
    (t : ℝ) (x : Space) :
    roundPolynomialMonomial k b (t • x) = t ^ k * roundPolynomialMonomial k b x := by
  simp only [roundPolynomialMonomial, real_inner_smul_right, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The ambient polynomials of degree at most `n`, as a finite span of
coordinate products of lengths at most `n`. -/
noncomputable def roundPolynomialSpace (n : ℕ) : Submodule ℝ (Space → ℝ) :=
  Submodule.span ℝ (Set.range fun b : Σ k : Fin (n + 1), Fin k.val → Fin 3 =>
    roundPolynomialMonomial b.1 b.2)

private theorem roundPolynomialMonomial_mem {n k : ℕ} (hk : k ≤ n) (b : Fin k → Fin 3) :
    roundPolynomialMonomial k b ∈ roundPolynomialSpace n :=
  Submodule.subset_span ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, b⟩, rfl⟩

/-- Every element of the ambient trial space is smooth. -/
theorem contDiff_of_mem_roundPolynomialSpace {n : ℕ} {f : Space → ℝ}
    (hf : f ∈ roundPolynomialSpace n) : ContDiff ℝ ∞ f := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨k, b⟩, rfl⟩ := h; exact contDiff_roundPolynomialMonomial k b
  | zero => exact contDiff_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul r _ _ h => exact contDiff_const.smul h

private theorem mem_roundPolynomialSpace_of_homogeneous {n k : ℕ} (hk : k ≤ n)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ (t : ℝ) x, f (t • x) = t ^ k * f x) : f ∈ roundPolynomialSpace n := by
  classical
  obtain ⟨a, ha⟩ := exists_coordinate_expansion_of_homogeneous hf hhom
  have hfun : f = ∑ b, a b • roundPolynomialMonomial k b := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, roundPolynomialMonomial] using ha x
  rw [hfun]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (roundPolynomialMonomial_mem hk b)

private theorem homogeneous_angularDerivative {k : ℕ} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ (t : ℝ) x, f (t • x) = t ^ k * f x) (i j : Fin 3) (t : ℝ) (x : Space) :
    angularDerivative i j f (t • x) = t ^ k * angularDerivative i j f x := by
  let L : Space →L[ℝ] Space := t • ContinuousLinearMap.id ℝ Space
  have hfun : f ∘ L = fun y => t ^ k * f y := funext (hhom t)
  have h₁ := (hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have h₂ := (hf.differentiable (by simp) x).hasFDerivAt.const_mul (t ^ k)
  rw [hfun] at h₁
  have h := congrArg (fun F : Space →L[ℝ] ℝ =>
    F (x i • EuclideanSpace.basisFun (Fin 3) ℝ j -
      x j • EuclideanSpace.basisFun (Fin 3) ℝ i)) (h₁.unique h₂)
  simpa only [L, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, angularDerivative, PiLp.smul_apply, smul_eq_mul,
    smul_sub, smul_smul] using h

/-- Every ordered rotation generator preserves the ambient degree bound. -/
theorem angularDerivative_mem_roundPolynomialSpace {n : ℕ} {f : Space → ℝ}
    (hf : f ∈ roundPolynomialSpace n) (i j : Fin 3) :
    angularDerivative i j f ∈ roundPolynomialSpace n := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨k, b⟩, rfl⟩ := h
    exact mem_roundPolynomialSpace_of_homogeneous (Nat.le_of_lt_succ k.isLt)
      (contDiff_angular_derivative (contDiff_roundPolynomialMonomial k b) i j)
      (homogeneous_angularDerivative (contDiff_roundPolynomialMonomial k b)
        (homogeneous_roundPolynomialMonomial k b) i j)
  | zero =>
    convert (roundPolynomialSpace n).zero_mem using 1
    funext x
    simp only [angularDerivative, Pi.zero_def, fderiv_const_apply,
      zero_apply]
  | add f g hf hg h₁ h₂ =>
    convert (roundPolynomialSpace n).add_mem h₁ h₂ using 1
    funext x
    have hfd := (contDiff_of_mem_roundPolynomialSpace hf).differentiable (by simp) x
    have hgd := (contDiff_of_mem_roundPolynomialSpace hg).differentiable (by simp) x
    simp only [angularDerivative, Pi.add_apply, fderiv_add hfd hgd,
      add_apply]
  | smul r f hf h =>
    convert (roundPolynomialSpace n).smul_mem r h using 1
    funext x
    have hfd := (contDiff_of_mem_roundPolynomialSpace hf).differentiable (by simp) x
    simp only [angularDerivative, Pi.smul_apply, smul_eq_mul,
      fderiv_const_smul hfd r, smul_apply]

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The spherical restriction of a continuous ambient field as an element of real `L²`. -/
noncomputable def roundSphereL2 {f : Space → ℝ} (hf : Continuous f) :
    Lp ℝ 2 sphereProb :=
  ContinuousMap.toLp 2 sphereProb ℝ
    ⟨fun x : UnitSphere => f x, hf.comp continuous_subtypeVal⟩

/-- The spherical restriction agrees almost everywhere with the ambient field. -/
theorem coe_roundSphereL2 {f : Space → ℝ} (hf : Continuous f) :
    roundSphereL2 hf =ᵐ[sphereProb] fun x : UnitSphere => f x :=
  ContinuousMap.coeFn_toLp sphereProb _

private noncomputable def roundPolynomialRestriction (n : ℕ) :
    roundPolynomialSpace n →ₗ[ℝ] Lp ℝ 2 sphereProb where
  toFun f := roundSphereL2 (contDiff_of_mem_roundPolynomialSpace f.property).continuous
  map_add' f g := by
    unfold roundSphereL2
    rw [← map_add]
    congr 1
  map_smul' r f := by
    unfold roundSphereL2
    rw [RingHom.id_apply, ← map_smul]
    congr 1

/-- The spherical restrictions of bounded-degree polynomials in real `L²`. -/
noncomputable def roundPolynomialTrial (n : ℕ) : Submodule ℝ (Lp ℝ 2 sphereProb) :=
  (roundPolynomialRestriction n).range

private instance (n : ℕ) : FiniteDimensional ℝ (roundPolynomialSpace n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Each spherical polynomial trial space is finite dimensional. -/
instance (n : ℕ) : FiniteDimensional ℝ (roundPolynomialTrial n) :=
  LinearMap.finiteDimensional_range (roundPolynomialRestriction n)

/-- Membership in the spherical trial space is realized by an ambient polynomial. -/
theorem mem_roundPolynomialTrial_iff {n : ℕ} {v : Lp ℝ 2 sphereProb} :
    v ∈ roundPolynomialTrial n ↔ ∃ (f : Space → ℝ) (hf : f ∈ roundPolynomialSpace n),
      roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hf).continuous = v := by
  change (∃ w : roundPolynomialSpace n, roundPolynomialRestriction n w = v) ↔ _
  exact ⟨fun ⟨w, hw⟩ => ⟨w, w.property, hw⟩, fun ⟨f, hf, hw⟩ => ⟨⟨f, hf⟩, hw⟩⟩

private theorem inner_roundSphereL2 {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (roundSphereL2 hf) (roundSphereL2 hg) =
      ∫ x : UnitSphere, f x * g x ∂sphereProb := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_roundSphereL2 hf, coe_roundSphereL2 hg] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply', RCLike.conj_to_real]

/-- Angular differentiation of a polynomial representative of the orthogonal
projection gives the orthogonal projection of the differentiated field. -/
theorem roundPolynomialTrial_starProjection_angularDerivative {n : ℕ} {f p : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : p ∈ roundPolynomialSpace n)
    (hproj : (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
      roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous)
    (i j : Fin 3) :
    (roundPolynomialTrial n).starProjection
      (roundSphereL2 (contDiff_angular_derivative hf i j).continuous) =
      roundSphereL2 (contDiff_angular_derivative
        (contDiff_of_mem_roundPolynomialSpace hp) i j).continuous := by
  let V := roundPolynomialTrial n
  let pD := roundSphereL2 (contDiff_angular_derivative
    (contDiff_of_mem_roundPolynomialSpace hp) i j).continuous
  let fD := roundSphereL2 (contDiff_angular_derivative hf i j).continuous
  have hpV : pD ∈ V := mem_roundPolynomialTrial_iff.mpr
    ⟨_, angularDerivative_mem_roundPolynomialSpace hp i j, rfl⟩
  change (V.starProjection fD) = pD
  let v : V := ⟨pD, hpV⟩
  suffices hh : V.orthogonalProjectionOnto fD = v by
    exact congrArg Subtype.val hh
  apply ext_inner_left ℝ
  intro w
  obtain ⟨g, hg, hgL⟩ := mem_roundPolynomialTrial_iff.mp w.property
  have hg' := contDiff_of_mem_roundPolynomialSpace hg
  have hgD := contDiff_angular_derivative hg' i j
  let wD : V := ⟨roundSphereL2 hgD.continuous, mem_roundPolynomialTrial_iff.mpr
    ⟨_, angularDerivative_mem_roundPolynomialSpace hg i j, rfl⟩⟩
  have horig : inner ℝ (wD : Lp ℝ 2 sphereProb) (roundSphereL2 hf.continuous) =
      inner ℝ (wD : Lp ℝ 2 sphereProb)
        (roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous) := by
    rw [← hproj]
    exact (V.inner_orthogonalProjectionOnto_eq_of_mem_left wD _).symm
  rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℝ (w : Lp ℝ 2 sphereProb) fD = inner ℝ (w : Lp ℝ 2 sphereProb) pD
  rw [← hgL]
  simp only [pD, fD, inner_roundSphereL2]
  change inner ℝ (roundSphereL2 hgD.continuous) (roundSphereL2 hf.continuous) =
    inner ℝ (roundSphereL2 hgD.continuous)
      (roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous) at horig
  rw [inner_roundSphereL2, inner_roundSphereL2] at horig
  rw [integral_mul_angularDerivative_eq_neg hg' hf,
    integral_mul_angularDerivative_eq_neg hg' (contDiff_of_mem_roundPolynomialSpace hp), horig]

/-- A scaled rotation word preserves the bound on the ambient polynomial degree. -/
theorem scaledAngularWord_mem_roundPolynomialSpace {n : ℕ} {f : Space → ℝ}
    (hf : f ∈ roundPolynomialSpace n) (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    scaledAngularWord J w f ∈ roundPolynomialSpace n := by
  induction w with
  | nil => exact hf
  | cons ij w ih =>
    exact (roundPolynomialSpace n).smul_mem J⁻¹
      (angularDerivative_mem_roundPolynomialSpace ih ij.1 ij.2)

private theorem roundSphereL2_const_mul {f : Space → ℝ} (hf : Continuous f) (c : ℝ) :
    roundSphereL2 (continuous_const.mul hf : Continuous (fun x => c * f x)) =
      c • roundSphereL2 hf := by
  apply Lp.ext
  filter_upwards [coe_roundSphereL2 (continuous_const.mul hf :
    Continuous (fun x => c * f x)), coe_roundSphereL2 hf,
    Lp.coeFn_smul c (roundSphereL2 hf)] with x hx hy hs
  rw [hx, hs, Pi.smul_apply, hy, smul_eq_mul]
  rfl

/-- Orthogonal polynomial projection commutes with every scaled rotation
word on a smooth field, using an ambient polynomial representative. -/
theorem roundPolynomialTrial_starProjection_scaledAngularWord {n : ℕ} {f p : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : p ∈ roundPolynomialSpace n)
    (hproj : (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
      roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous)
    (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    (roundPolynomialTrial n).starProjection
      (roundSphereL2 (contDiff_scaledAngularWord J w hf).continuous) =
      roundSphereL2 (contDiff_scaledAngularWord J w
        (contDiff_of_mem_roundPolynomialSpace hp)).continuous := by
  induction w with
  | nil => exact hproj
  | cons ij w ih =>
    have h :=
      roundPolynomialTrial_starProjection_angularDerivative (contDiff_scaledAngularWord J w hf)
        (scaledAngularWord_mem_roundPolynomialSpace hp J w) ih ij.1 ij.2
    let hfd := (contDiff_angular_derivative (contDiff_scaledAngularWord J w hf) ij.1 ij.2).continuous
    let hpd := (contDiff_angular_derivative
      (contDiff_scaledAngularWord J w (contDiff_of_mem_roundPolynomialSpace hp)) ij.1 ij.2).continuous
    change (roundPolynomialTrial n).starProjection
      (roundSphereL2 (continuous_const.mul hfd : Continuous (fun x => J⁻¹ * _))) =
      roundSphereL2 (continuous_const.mul hpd : Continuous (fun x => J⁻¹ * _))
    rw [roundSphereL2_const_mul hfd, roundSphereL2_const_mul hpd, map_smul, h]

/-- Increasing the degree enlarges the spherical polynomial trial space. -/
theorem monotone_roundPolynomialTrial : Monotone roundPolynomialTrial := by
  intro n m hnm v hv
  obtain ⟨f, hf, heq⟩ := mem_roundPolynomialTrial_iff.mp hv
  have hle : roundPolynomialSpace n ≤ roundPolynomialSpace m :=
    Submodule.span_le.mpr fun _ h => by
      obtain ⟨⟨k, b⟩, heq⟩ := h
      rw [← heq]
      exact roundPolynomialMonomial_mem ((Nat.le_of_lt_succ k.isLt).trans hnm) b
  exact mem_roundPolynomialTrial_iff.mpr ⟨f, hle hf, heq⟩

/-- The union of the spherical polynomial trial spaces is dense in the
spherical energy space. -/
theorem dense_iUnion_roundPolynomialTrial :
    Dense (⋃ n : ℕ, (roundPolynomialTrial n : Set (Lp ℝ 2 sphereProb))) := by
  have hdir := monotone_roundPolynomialTrial.directed_le
  rw [← Submodule.coe_iSup_of_directed roundPolynomialTrial hdir]
  have hle : Submodule.span ℝ {f : Lp ℝ 2 sphereProb |
      ∃ (n : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic n P),
        solidHarmonicRestrictionL2 hP = f} ≤ ⨆ n, roundPolynomialTrial n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, P, hP, rfl⟩
    apply le_iSup roundPolynomialTrial n
    refine mem_roundPolynomialTrial_iff.mpr
      ⟨P, mem_roundPolynomialSpace_of_homogeneous le_rfl hP.contDiff hP.homogeneous, ?_⟩
    apply Lp.ext
    exact (coe_roundSphereL2 hP.contDiff.continuous).trans
      (coe_solidHarmonicRestrictionL2 hP).symm
  have hclosure := Submodule.topologicalClosure_mono hle
  rw [span_solidHarmonicRestrictionL2_closure_eq_top, top_le_iff] at hclosure
  intro v
  rw [← Submodule.topologicalClosure_coe, hclosure]
  exact Submodule.mem_top

/-- Orthogonal projection onto the spherical polynomial spaces converges
strongly to the identity as the degree tends to infinity. -/
theorem tendsto_roundPolynomialTrial_starProjection (v : Lp ℝ 2 sphereProb) :
    Tendsto (fun n => (roundPolynomialTrial n).starProjection v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (dense_iUnion_roundPolynomialTrial v) ε hε
  obtain ⟨m, hm⟩ := mem_iUnion.mp hu
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmem := monotone_roundPolynomialTrial hn hm
  rw [dist_comm, Submodule.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem hmem).trans_lt hdist

local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

/-- Pointwise multiplication by a continuous spherical coefficient, as a
bounded operator on the real spherical energy space. -/
noncomputable def roundSphereMass (A : C(UnitSphere, ℝ)) :
    Lp ℝ 2 sphereProb →L[ℝ] Lp ℝ 2 sphereProb :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL sphereProb ⊤ 2 2
    (ContinuousMap.toLp ⊤ sphereProb ℝ A)

/-- The spherical mass acts by multiplication almost everywhere. -/
theorem coe_roundSphereMass (A : C(UnitSphere, ℝ)) (v : Lp ℝ 2 sphereProb) :
    roundSphereMass A v =ᵐ[sphereProb] fun x => A x * v x := by
  unfold roundSphereMass
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ⊤ sphereProb ℝ A) v,
    ContinuousMap.coeFn_toLp sphereProb (p := ⊤) (𝕜 := ℝ) A] with x hx hA
  rw [hx, hA, ContinuousLinearMap.mul_apply']

/-- Multiplication by a real coefficient is symmetric in the spherical
energy pairing. -/
theorem roundSphereMass_isSymmetric (A : C(UnitSphere, ℝ)) :
    (roundSphereMass A : Lp ℝ 2 sphereProb →ₗ[ℝ] Lp ℝ 2 sphereProb).IsSymmetric := by
  intro u v
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_roundSphereMass A u, coe_roundSphereMass A v] with x hu hv
  change inner ℝ (roundSphereMass A u x) (v x) =
    inner ℝ (u x) (roundSphereMass A v x)
  simp only [hu, hv, RCLike.inner_apply', RCLike.conj_to_real, mul_assoc,
    mul_left_comm (A x) (u x)]

/-- The spherical sup norm of the coefficient bounds its mass operator norm. -/
theorem norm_roundSphereMass_le (A : C(UnitSphere, ℝ)) : ‖roundSphereMass A‖ ≤ ‖A‖ := by
  let L := ContinuousMap.toLp (E := ℝ) ⊤ sphereProb ℝ
  have hL : ‖L‖ ≤ 1 := by
    simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero] using
      (ContinuousMap.toLp_norm_le (p := ⊤) (E := ℝ) (𝕜 := ℝ) sphereProb)
  have hA : ‖L A‖ ≤ ‖A‖ := L.le_of_opNorm_le hL A |>.trans_eq (one_mul _)
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL sphereProb ⊤ 2 2
  have hB : ‖B‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le (p := ⊤) (q := 2) (r := 2)
    (μ := sphereProb) (ContinuousLinearMap.mul ℝ ℝ)).trans
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  exact (B.le_of_opNorm_le hB (L A)).trans ((one_mul _).trans_le hA)

/-- A pointwise lower bound on the mass is a dimension-independent lower
bound on its spherical quadratic form. -/
theorem roundSphereMass_coercive (A : C(UnitSphere, ℝ)) {d : ℝ}
    (hA : ∀ x, d ≤ A x) (v : Lp ℝ 2 sphereProb) :
    d * ‖v‖ ^ 2 ≤ inner ℝ v (roundSphereMass A v) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae
  · exact (L2.integrable_inner v v).const_mul d
  · exact L2.integrable_inner v (roundSphereMass A v)
  filter_upwards [coe_roundSphereMass A v] with x hx
  simp only [hx, RCLike.inner_apply', RCLike.conj_to_real]
  rw [mul_left_comm (v x) (A x)]
  exact mul_le_mul_of_nonneg_right (hA x) (mul_self_nonneg _)

private theorem roundSphereL2_add {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
    roundSphereL2 (hf.add hg) = roundSphereL2 hf + roundSphereL2 hg := by
  apply Lp.ext
  filter_upwards [coe_roundSphereL2 (hf.add hg), coe_roundSphereL2 hf,
    coe_roundSphereL2 hg, Lp.coeFn_add (roundSphereL2 hf) (roundSphereL2 hg)] with x hx hy hz hs
  simp only [hx, hs, Pi.add_apply, hy, hz]

private theorem roundSphereMass_roundSphereL2 {A u : Space → ℝ}
    (hA : Continuous A) (hu : Continuous u) :
    roundSphereMass ⟨fun x : UnitSphere => A x, hA.comp continuous_subtypeVal⟩
      (roundSphereL2 hu) = roundSphereL2 (hA.mul hu) := by
  apply Lp.ext
  filter_upwards [coe_roundSphereMass
    ⟨fun x : UnitSphere => A x, hA.comp continuous_subtypeVal⟩ (roundSphereL2 hu),
    coe_roundSphereL2 hu, coe_roundSphereL2 (hA.mul hu)] with x hx hy hz
  rw [hx, hy, hz]
  rfl

/-- A rotation of the projected mass equation retains the positive mass
on the principal term. The new term uses the undifferentiated unknown. -/
theorem roundPolynomialTrial_commute_mass {n : ℕ} {A u f : Space → ℝ}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (h : (roundPolynomialTrial n).starProjection (roundSphereL2 (hA.mul hu).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (i j : Fin 3) :
    let huD := contDiff_angular_derivative hu i j
    let hAD := contDiff_angular_derivative hA i j
    let hfD := contDiff_angular_derivative hf i j
    (roundPolynomialTrial n).starProjection
        (roundSphereL2 (hA.mul huD).continuous) +
      (roundPolynomialTrial n).starProjection
        (roundSphereL2 (hAD.mul hu).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hfD.continuous) := by
  dsimp only
  let V := roundPolynomialTrial n
  obtain ⟨p, hp, heq⟩ := mem_roundPolynomialTrial_iff.mp
    (V.starProjection_apply_mem (roundSphereL2 hf.continuous))
  have h₁ := roundPolynomialTrial_starProjection_angularDerivative
    (hA.mul hu) hp (h.trans heq.symm) i j
  have h₂ := roundPolynomialTrial_starProjection_angularDerivative hf hp heq.symm i j
  have he : angularDerivative i j (fun x => A x * u x) =
      (fun x => A x * angularDerivative i j u x + angularDerivative i j A x * u x) := by
    funext x
    rw [angularDerivative_mul i j (hA.differentiable (by simp) x)
      (hu.differentiable (by simp) x), mul_comm (u x)]
  have hsplit : roundSphereL2 (contDiff_angular_derivative (hA.mul hu) i j).continuous =
      roundSphereL2 (hA.mul (contDiff_angular_derivative hu i j)).continuous +
        roundSphereL2 ((contDiff_angular_derivative hA i j).mul hu).continuous := by
    rw [← roundSphereL2_add]
    congr 1
  rw [← map_add, ← hsplit]
  exact h₁.trans h₂.symm

/-- In the first commuted equation the projected rotation of the velocity
is bounded by the differentiated forcing and the mass commutator.
The bound is independent of the polynomial degree. -/
theorem roundPolynomialTrial_norm_angularDerivative_le {n : ℕ} {A u f : Space → ℝ}
    (hA : ContDiff ℝ ∞ A) (hu : u ∈ roundPolynomialSpace n) (hf : ContDiff ℝ ∞ f)
    {d : ℝ} (hpos : ∀ x : UnitSphere, d ≤ A x)
    (h : (roundPolynomialTrial n).starProjection
        (roundSphereL2 (hA.mul (contDiff_of_mem_roundPolynomialSpace hu)).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (i j : Fin 3) :
    let huD := contDiff_angular_derivative (contDiff_of_mem_roundPolynomialSpace hu) i j
    let hAD := contDiff_angular_derivative hA i j
    let hfD := contDiff_angular_derivative hf i j
    d * ‖roundSphereL2 huD.continuous‖ ≤ ‖roundSphereL2 hfD.continuous‖ +
      ‖roundSphereL2 (hAD.mul (contDiff_of_mem_roundPolynomialSpace hu)).continuous‖ := by
  intro huD hAD hfD
  let V := roundPolynomialTrial n
  let A₀ : C(UnitSphere, ℝ) := ⟨fun x => A x, hA.continuous.comp continuous_subtypeVal⟩
  let v : V := ⟨roundSphereL2 huD.continuous, mem_roundPolynomialTrial_iff.mpr
    ⟨_, angularDerivative_mem_roundPolynomialSpace hu i j, rfl⟩⟩
  have hv := mul_norm_le_graphGalerkinCompression V (roundSphereMass A₀)
    (fun z => roundSphereMass_coercive A₀ hpos (z : Lp ℝ 2 sphereProb)) v
  change d * ‖roundSphereL2 huD.continuous‖ ≤
    ‖V.starProjection (roundSphereMass A₀ (roundSphereL2 huD.continuous))‖ at hv
  rw [roundSphereMass_roundSphereL2 hA.continuous huD.continuous] at hv
  have he := roundPolynomialTrial_commute_mass hA
    (contDiff_of_mem_roundPolynomialSpace hu) hf h i j
  dsimp only at he
  rw [eq_sub_of_add_eq he] at hv
  exact hv.trans ((norm_sub_le _ _).trans (add_le_add
    (V.norm_starProjection_apply_le _) (V.norm_starProjection_apply_le _)))

/-- Compression of the spherical mass to any degree has an inverse whose
operator norm is bounded by the reciprocal of the pointwise mass margin. -/
theorem roundPolynomialTrial_mass_exists_inverse (n : ℕ) (A : C(UnitSphere, ℝ)) {d : ℝ}
    (hd : 0 < d) (hA : ∀ x, d ≤ A x) :
    let V := roundPolynomialTrial n
    ∃ e : V ≃L[ℝ] V,
      (e : V →L[ℝ] V) = graphGalerkinCompression V (roundSphereMass A) ∧
      ‖(e.symm : V →L[ℝ] V)‖ ≤ d⁻¹ :=
  graphGalerkinCompression_exists_inverse _ _ hd fun v => roundSphereMass_coercive A hA v

private theorem exists_interval_of_contDiff_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {F : ℝ × E → E}
    (hF : ContDiff ℝ 1 F) :
    ∃ T > 0, ∃ u : ℝ → E, u 0 = x₀ ∧
      IsIntervalODESolution (fun t x => F (t, x)) u 0 T := by
  let D := Icc (0 : ℝ) 1 ×ˢ closedBall x₀ 1
  let Ω := ball x₀ 1
  let K := closedBall x₀ (1 / 2)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hD.bddAbove_image hF.continuous.norm.continuousOn
  obtain ⟨L₀, hL⟩ := hD.bddAbove_image (hF.continuous_fderiv (by norm_num)).norm.continuousOn
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  let T : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
  have hT : 0 < T := one_div_pos.mpr hden
  have hT₁ : T ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [M.coe_nonneg]
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) (hx : x ∈ Ω) : (t, x) ∈ D :=
    ⟨⟨ht.1, ht.2.trans hT₁⟩, ball_subset_closedBall hx⟩
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) (hx : x ∈ Ω) : ‖F (t, x)‖ ≤ M :=
    (hB ⟨(t, x), hmem t ht x hx, rfl⟩).trans (le_max_left _ _)
  have hl : IsForwardLocallyLipschitzOn (fun t x => F (t, x)) T Ω := by
    intro t ht x hx
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    let ρ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hρΩ : closedBall x ρ ⊆ Ω := (closedBall_subset_ball (by
      change r / 2 < r
      linarith)).trans hrs
    refine ⟨ρ, by exact half_pos hr, hρΩ, L, fun s hs => ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y hy z hz
    have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have h := ((convex_Icc 0 1).prod (convex_closedBall x₀ 1)).norm_image_sub_le_of_norm_fderiv_le
      (C := (L : ℝ)) (fun q _ => hF.differentiable (by norm_num) q)
      (fun q hq => (hL ⟨q, hq, rfl⟩).trans (le_max_left _ _))
      (hmem s hsT z (hρΩ hz)) (hmem s hsT y (hρΩ hy))
    rw [← dist_eq_norm, ← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
    exact h
  have htrap : ∀ b ∈ Ioc 0 T, ∀ u : ℝ → E, u 0 = x₀ → MapsTo u (Icc 0 b) Ω →
      IsIntervalODESolution (fun t x => F (t, x)) u 0 b → MapsTo u (Icc 0 b) K := by
    intro b hb' u hu huΩ hdu t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hdu
      (fun s hs => hb s ⟨hs.1, hs.2.le.trans hb'.2⟩ _ (huΩ (Ico_subset_Icc_self hs))) t ht
    rw [hu, sub_zero] at h
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖u t - x₀‖ ≤ (M : ℝ) * t := h
      _ ≤ (M : ℝ) * T := mul_le_mul_of_nonneg_left (ht.2.trans hb'.2) M.coe_nonneg
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hden]
        ring_nf
        linarith
  obtain ⟨u, hu, _, hdu⟩ := exists_interval_ode_of_closed_trapping
    (F := fun t x => F (t, x)) (Ω := Ω) (K := K) hT
    (mem_ball_self one_pos) isClosed_closedBall (closedBall_subset_ball (by norm_num))
    (by simpa only [Function.uncurry_def, Prod.mk.eta] using
      (hF.continuous.continuousOn : ContinuousOn F (Icc 0 T ×ˢ Ω))) hl hb htrap
  exact ⟨T, hT, u, hu, hdu⟩

/-- A smooth coefficient-dependent spherical mass and smooth projected
forcing give a local evolution on each polynomial trial space. The auxiliary
finite-dimensional state can carry the projected momentum components. -/
theorem exists_roundPolynomialTrial_mass_evolution (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℝ} (hd : 0 < d) :
    let V := roundPolynomialTrial n
    ∀ (A : ℝ × (V × E) → C(UnitSphere, ℝ)) (f : ℝ × (V × E) → Lp ℝ 2 sphereProb)
      (g : ℝ × (V × E) → E) (v₀ : V × E),
      ContDiff ℝ 1 A → ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ q x, d ≤ A q x) →
      ∃ T > 0, ∃ (v : ℝ → V × E) (w : ℝ → V), v 0 = v₀ ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt v (w t, g (t, v t)) (Icc 0 T) t ∧
        V.orthogonalProjectionOnto (roundSphereMass (A (t, v t)) (w t)) =
          V.orthogonalProjectionOnto (f (t, v t)) := by
  intro V A f g v₀ hA hf hg hpos
  let B (q : ℝ × (V × E)) := graphGalerkinCompression V (roundSphereMass (A q))
  have hB : ContDiff ℝ 1 B := by
    have hMass : ContDiff ℝ 1 (fun q => roundSphereMass (A q)) := by
      unfold roundSphereMass
      let L := ContinuousMap.toLp (E := ℝ) ⊤ sphereProb ℝ
      have hL : ContDiff ℝ 1 (fun q => L (A q)) := L.contDiff.comp hA
      exact ((ContinuousLinearMap.mul ℝ ℝ).holderL sphereProb ⊤ 2 2).contDiff.comp hL
    exact (contDiff_const (c := V.orthogonalProjectionOnto)).clm_comp
      (hMass.clm_comp (contDiff_const (c := V.subtypeL)))
  have hunit (q : ℝ × (V × E)) : IsUnit (B q) := by
    obtain ⟨e, he, _⟩ := roundPolynomialTrial_mass_exists_inverse n (A q) hd (hpos q)
    change (e : V →L[ℝ] V) = B q at he
    rw [← he]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective
  let W (q : ℝ × (V × E)) := Ring.inverse (B q) (V.orthogonalProjectionOnto (f q))
  have hW : ContDiff ℝ 1 W := by
    have hi : ContDiff ℝ 1 (fun q => Ring.inverse (B q)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro q
      obtain ⟨u, hu⟩ := hunit q
      have hh : ContDiffAt ℝ 1 Ring.inverse (B q) := by
        rw [← hu]
        exact contDiffAt_ringInverse ℝ (R := V →L[ℝ] V) u
      exact hh.comp q hB.contDiffAt
    exact hi.clm_apply (V.orthogonalProjectionOnto.contDiff.comp hf)
  obtain ⟨T, hT, v, hv, hvd⟩ :=
    exists_interval_of_contDiff_field v₀ (hW.prodMk hg)
  refine ⟨T, hT, v, fun t => W (t, v t), hv, fun t ht => ⟨hvd t ht, ?_⟩⟩
  let q := (t, v t)
  change B q (Ring.inverse (B q) (V.orthogonalProjectionOnto (f q))) = _
  change (B q * Ring.inverse (B q)) (V.orthogonalProjectionOnto (f q)) = _
  rw [Ring.mul_inverse_cancel _ (hunit q)]
  rfl

private theorem angularDerivative_intervalIntegral {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) {a t : ℝ} (hat : a ≤ t)
    (i j : Fin 3) (x : Space) :
    angularDerivative i j (fun z => ∫ s in a..t, w s z) x =
      ∫ s in a..t, angularDerivative i j (w s) x := by
  have hswap : ContDiff ℝ 1 (Function.uncurry (fun z s => w s z)) :=
    (hw.comp (contDiff_snd.prodMk contDiff_fst)).of_le (by simp)
  have hD := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    (u := univ) (k := Icc a t) (s := Ioc a t) univ_mem isCompact_Icc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    Ioc_subset_Icc_self hswap.contDiffOn
  have hder : Continuous (fun s => fderiv ℝ (w s) x) := by
    have h := ContDiffOn.fderiv_left (n := 0) isOpen_univ
      (f := fun z s => w s z)
      (show ContDiffOn ℝ (0 + 1) (Function.uncurry (fun z s => w s z)) (univ ×ˢ univ) from
        by simpa only [zero_add] using hswap.contDiffOn)
    have hc := h.continuousOn
    rw [univ_prod_univ, continuousOn_univ] at hc
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hint : IntegrableOn (fun s => fderiv ℝ (w s) x) (Ioc a t) :=
    (hder.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [intervalIntegral.integral_of_le hat, angularDerivative, hD.fderiv]
  exact ContinuousLinearMap.integral_apply hint _

/-- Time integration recovers the potential perturbation and all its first
rotations from the velocity perturbation. The rotation equations may hold
with one-sided derivatives at the ends of the time interval. -/
theorem exists_round_slow_perturbation_potential {a b : ℝ} {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (J : ℝ)
    (p : Fin 3 → Fin 3 → ℝ → UnitSphere → ℝ)
    (hinit : ∀ i j x, p i j a x = 0)
    (hp : ∀ i j x t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => p i j s x)
        (-(1 / 2 : ℝ) * (J⁻¹ * angularDerivative i j (w t) x)) (Icc a b) t) :
    ∃ H : ℝ → Space → ℝ, (∀ x, H a x = 0) ∧
      (∀ t x, HasDerivAt (fun s => H s x) (-(1 / 2 : ℝ) * w t x) t) ∧
      ∀ t ∈ Icc a b, ∀ i j (x : UnitSphere), J⁻¹ * angularDerivative i j (H t) x = p i j t x := by
  let H (t : ℝ) (x : Space) := -(1 / 2 : ℝ) * ∫ s in a..t, w s x
  refine ⟨H, fun x => by simp [H], ?_, ?_⟩
  · intro t x
    have hc : Continuous (fun s => w s x) :=
      hw.continuous.comp (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _
  · intro t ht i j x
    let q (s : ℝ) := -(1 / 2 : ℝ) * (J⁻¹ * angularDerivative i j (w s) x)
    have hsubset : Icc a t ⊆ Icc a b := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hq : Continuous q := by
      apply continuous_const.mul (continuous_const.mul ?_)
      exact (contDiff_uncurry_angularDerivative hw i j).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hp i j x s (hsubset hs)).continuousWithinAt.mono hsubset)
      (fun s hs => (hp i j x s (hsubset (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hq.intervalIntegrable a t)
    rw [hinit, sub_zero] at hFTC
    have hswap : ContDiff ℝ 1 (Function.uncurry (fun z s => w s z)) :=
      (hw.comp (contDiff_snd.prodMk contDiff_fst)).of_le (by simp)
    have hD := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := (x : Space))
      (u := univ) (k := Icc a t) (s := Ioc a t) univ_mem isCompact_Icc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      Ioc_subset_Icc_self hswap.contDiffOn
    have hdiff : DifferentiableAt ℝ (fun z => ∫ s in a..t, w s z) (x : Space) := by
      simpa only [intervalIntegral.integral_of_le ht.1] using hD.differentiableAt
    rw [← hFTC]
    change J⁻¹ * angularDerivative i j (fun z => -(1 / 2 : ℝ) * ∫ s in a..t, w s z) x =
      ∫ s in a..t, q s
    have hmul : angularDerivative i j (fun z => -(1 / 2 : ℝ) * ∫ s in a..t, w s z) x =
        -(1 / 2 : ℝ) * angularDerivative i j (fun z => ∫ s in a..t, w s z) x := by
      simp only [angularDerivative, (hdiff.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul]
    rw [hmul, angularDerivative_intervalIntegral hw ht.1]
    simp only [q, intervalIntegral.integral_const_mul, mul_left_comm]

end NLW

module

public import NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Word estimates on projected acoustic sections

Ordered Leibniz expansions keep the coefficient derivatives separate from the
trial-space derivatives. The energy calculation takes place in the trial space.
-/

public section

namespace NLW

open Set MeasureTheory
open scoped BigOperators Topology ContDiff

section Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V : Submodule ℝ H) [V.HasOrthogonalProjection]

/-- The operator norm of a coefficient cannot increase under orthogonal compression. -/
theorem norm_graphGalerkinCompression_le (A : H →L[ℝ] H) :
    ‖graphGalerkinCompression V A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖V.orthogonalProjectionOnto (A (z : H))‖ ≤ ‖A‖ * ‖z‖
  exact (V.norm_orthogonalProjectionOnto_apply_le _).trans (A.le_opNorm _)

/-- Orthogonal compression preserves symmetry on the trial space. -/
theorem isSymmetric_graphGalerkinCompression (A : H →L[ℝ] H)
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) :
    (graphGalerkinCompression V A : V →ₗ[ℝ] V).IsSymmetric := by
  intro x y
  change inner ℝ (V.orthogonalProjectionOnto (A (x : H))) y =
    inner ℝ x (V.orthogonalProjectionOnto (A (y : H)))
  rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right,
    V.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hA (x : H) (y : H)

/-- Normal differentiation commutes with compression onto a fixed trial space. -/
theorem hasDerivWithinAt_graphGalerkinCompression
    {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) :
    HasDerivWithinAt (fun r => graphGalerkinCompression V (A r))
      (graphGalerkinCompression V A') s t := by
  have h := (hasDerivWithinAt_const t s V.orthogonalProjectionOnto).clm_comp
    (hA.clm_comp (hasDerivWithinAt_const t s V.subtypeL))
  simpa only [graphGalerkinCompression, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, add_zero, zero_add] using h

/-- A translation or rotation flow differentiates a compressed multiplier
through its covariance identity on the trial space. -/
theorem graph_projected_leibniz_of_flow
    {flow : ℝ → V → V} {D : V →L[ℝ] V} {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H}
    (hzero : ∀ z, flow 0 z = z)
    (hflow : ∀ z, HasDerivAt (fun r => flow r z) (D z) 0)
    (hA : HasDerivAt A A' 0)
    (hcov : ∀ z : V, ∀ᶠ r in 𝓝 (0 : ℝ),
      flow r (graphGalerkinCompression V (A 0) z) =
        graphGalerkinCompression V (A r) (flow r z)) (z : V) :
    D (graphGalerkinCompression V (A 0) z) =
      graphGalerkinCompression V A' z + graphGalerkinCompression V (A 0) (D z) := by
  have hcomp : HasDerivAt (fun r => graphGalerkinCompression V (A r))
      (graphGalerkinCompression V A') 0 :=
    hasDerivWithinAt_univ.mp (hasDerivWithinAt_graphGalerkinCompression V hA.hasDerivWithinAt)
  have heq : (fun r => flow r (graphGalerkinCompression V (A 0) z)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => graphGalerkinCompression V (A r) (flow r z)) := hcov z
  have h := ((hflow _).congr_of_eventuallyEq heq.symm).unique (hcomp.clm_apply (hflow z))
  simpa only [hzero] using h

/-- A measure-preserving action represented by a linear isometry commutes
with orthogonal projection when it preserves the trial space. -/
theorem graph_starProjection_comp_isometry (e : H ≃ₗᵢ[ℝ] H)
    (hV : V.map (e.toLinearEquiv : H →ₗ[ℝ] H) = V) (x : H) :
    V.starProjection (e x) = e (V.starProjection x) := by
  have h := Submodule.starProjection_map_apply e V (e x)
  rw [e.symm_apply_apply] at h
  simpa only [hV] using h

/-- Orthogonal projection commutes with differentiation along a trial-space
preserving isometric flow. This transfers ambient input derivatives to the
Galerkin trace and projected forcing. -/
theorem graph_projection_tangential_deriv
    (e : ℝ → H ≃ₗᵢ[ℝ] H) (flow : ℝ → V → V) (D : V →L[ℝ] V)
    (hV : ∀ r, V.map ((e r).toLinearEquiv : H →ₗ[ℝ] H) = V)
    (hflow : ∀ r z, (flow r z : H) = e r z)
    (hD : ∀ z, HasDerivAt (fun r => flow r z) (D z) 0)
    {x y : H} (hy : HasDerivAt (fun r => e r x) y 0) :
    D (V.orthogonalProjectionOnto x) = V.orthogonalProjectionOnto y := by
  have h := V.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt 0 hy
  have hpath (r : ℝ) : V.orthogonalProjectionOnto (e r x) =
      flow r (V.orthogonalProjectionOnto x) := by
    apply Subtype.ext
    rw [hflow]
    exact graph_starProjection_comp_isometry V (e r) (hV r) x
  exact (hD _).unique (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (hpath r).symm))

/-- Covariance of an ambient multiplier under a trial-space preserving
isometry gives the compressed Leibniz rule after differentiation. -/
theorem graph_projected_leibniz_of_isometry
    {e : ℝ → H ≃ₗᵢ[ℝ] H} {flow : ℝ → V → V} {D : V →L[ℝ] V}
    {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H}
    (hV : ∀ r, V.map ((e r).toLinearEquiv : H →ₗ[ℝ] H) = V)
    (hflow : ∀ r z, (flow r z : H) = e r z)
    (hzero : ∀ z, flow 0 z = z) (hD : ∀ z, HasDerivAt (fun r => flow r z) (D z) 0)
    (hA : HasDerivAt A A' 0)
    (hcov : ∀ x : H, ∀ᶠ r in 𝓝 (0 : ℝ), e r (A 0 x) = A r (e r x)) (z : V) :
    D (graphGalerkinCompression V (A 0) z) =
      graphGalerkinCompression V A' z + graphGalerkinCompression V (A 0) (D z) := by
  apply graph_projected_leibniz_of_flow V hzero hD hA _ z
  intro x
  filter_upwards [hcov x] with r hr
  apply Subtype.ext
  rw [hflow]
  change e r (V.starProjection (A 0 x)) = V.starProjection (A r (flow r x : H))
  rw [← graph_starProjection_comp_isometry V (e r) (hV r), hflow, hr]

variable {ι : Type*} [Fintype ι]

/-- The energy identity with a compressed differentiated flux. The Leibniz
identity acts on trial vectors, so the ambient multiplier has no invariance
requirement. -/
theorem hasDerivWithinAt_graph_projected_word_energy
    {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H} {S C : ι → H →L[ℝ] H}
    {D : ι → V →L[ℝ] V} {u : ℝ → V} {v g : V} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hu : HasDerivWithinAt u v s t)
    (hmass : (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hflux : ∀ i, (S i : H →ₗ[ℝ] H).IsSymmetric)
    (hskew : ∀ i (x y : V), inner ℝ (D i x) y = -inner ℝ x (D i y))
    (hprod : ∀ i (z : V), D i (graphGalerkinCompression V (S i) z) =
      graphGalerkinCompression V (S i) (D i z) + graphGalerkinCompression V (C i) z)
    (heq : graphGalerkinCompression V (A t) v +
      ∑ i, graphGalerkinCompression V (S i) (D i (u t)) = g) :
    let energy (r : ℝ) := inner ℝ (u r : H) (A r (u r))
    let rate := inner ℝ (u t : H) (A' (u t)) +
      (∑ i, inner ℝ (u t : H) (C i (u t))) + 2 * inner ℝ (u t) g
    HasDerivWithinAt energy rate s t ∧
      |rate| ≤ (‖A'‖ + ∑ i, ‖C i‖) * ‖u t‖ ^ 2 + 2 * ‖g‖ * ‖u t‖ := by
  let topV : Submodule ℝ V := ⊤
  let X (i : ι) : topV →ₗ[ℝ] V := (D i).toLinearMap.comp topV.subtype
  let w : topV := ⟨u t, Submodule.mem_top⟩
  have hend := hasDerivWithinAt_commuted_symmetric_energy
    (hasDerivWithinAt_graphGalerkinCompression V hA) hu
    (isSymmetric_graphGalerkinCompression V _ hmass)
    (fun i => isSymmetric_graphGalerkinCompression V _ (hflux i))
    (D := topV) (X := X) w rfl (fun _ => Submodule.mem_top)
    (fun i x y => hskew i x y) (fun i => hprod i (u t)) heq
    ((graphGalerkinCompression V A').le_of_opNorm_le (norm_graphGalerkinCompression_le V _) _)
    (fun i => (graphGalerkinCompression V (C i)).le_of_opNorm_le
      (norm_graphGalerkinCompression_le V _) _)
  simpa only [inner_graphGalerkinCompression] using hend

end Compression

section Leibniz

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup B] [Module ℝ B]

/-- Ordered splits assign each letter of a word to the coefficient or the
field. Repeated letters at different positions retain their multiplicity. -/
@[expose] def graphWordSplits : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: w => ((graphWordSplits w).map fun p => (i :: p.1, p.2)) ++
      ((graphWordSplits w).map fun p => (p.1, i :: p.2))

/-- The ordered splits with a nonempty coefficient word. -/
@[expose] def graphWordCoefficientSplits : List ι → List (List ι × List ι)
  | [] => []
  | i :: w => ((graphWordSplits w).map fun p => (i :: p.1, p.2)) ++
      ((graphWordCoefficientSplits w).map fun p => (p.1, i :: p.2))

/-- The lengths in a split add to the original word length. -/
theorem graphWordSplits_length {w : List ι} {p : List ι × List ι}
    (hp : p ∈ graphWordSplits w) : p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    have h : p = ([], []) := List.mem_singleton.mp hp
    subst p
    rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [List.length_cons]
      have := ih hq
      omega
    · simp only [List.length_cons]
      have := ih hq
      omega

/-- The commutator expansion acts on strictly shorter field words. -/
theorem graphWordCoefficientSplits_lengths {w : List ι} {p : List ι × List ι}
    (hp : p ∈ graphWordCoefficientSplits w) :
    p.1.length ≤ w.length ∧ p.2.length < w.length := by
  induction w generalizing p with
  | nil => simp [graphWordCoefficientSplits] at hp
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := graphWordSplits_length hq
      simp only [List.length_cons]
      omega
    · have := ih hq
      simp only [List.length_cons]
      omega

/-- Differentiate a coefficient by an ordered word of coefficient derivations. -/
@[expose] def graphCoefficientWord (δ : ι → B →ₗ[ℝ] B) : List ι → B →ₗ[ℝ] B
  | [] => LinearMap.id
  | i :: w => (δ i).comp (graphCoefficientWord δ w)

private theorem graph_word_map_sum (D : E →L[ℝ] E) (l : List (List ι × List ι))
    (f : List ι × List ι → E) :
    D (l.map f).sum = (l.map fun p => D (f p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

/-- Concatenating words composes their actions in the same order. -/
theorem graph_tangentialWord_append_apply (D : ι → E →L[ℝ] E)
    (p q : List ι) (x : E) :
    graphTangentialWord D (p ++ q) x = graphTangentialWord D p (graphTangentialWord D q x) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append, graphTangentialWord, ContinuousLinearMap.comp_apply, ih]

/-- Ordered Leibniz expansion for a coefficient acting on a trial vector. -/
theorem graph_tangential_word_mul_eq
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B) (M : B → E → E)
    (hprod : ∀ i b x, D i (M b x) = M (δ i b) x + M b (D i x))
    (w : List ι) (b : B) (x : E) :
    graphTangentialWord D w (M b x) =
      ((graphWordSplits w).map fun p =>
        M (graphCoefficientWord δ p.1 b) (graphTangentialWord D p.2 x)).sum := by
  induction w with
  | nil => simp [graphTangentialWord, graphWordSplits, graphCoefficientWord]
  | cons i w ih =>
    rw [graphTangentialWord, ContinuousLinearMap.comp_apply, ih, graph_word_map_sum]
    simp only [graphWordSplits, List.map_append, List.map_map, List.sum_append]
    change ((graphWordSplits w).map (fun p =>
      D i (M (graphCoefficientWord δ p.1 b) (graphTangentialWord D p.2 x)))).sum =
      ((graphWordSplits w).map (fun p =>
        M (δ i (graphCoefficientWord δ p.1 b)) (graphTangentialWord D p.2 x))).sum +
      ((graphWordSplits w).map (fun p =>
        M (graphCoefficientWord δ p.1 b) (D i (graphTangentialWord D p.2 x)))).sum
    simp only [hprod, List.sum_map_add]

/-- A word commutator has one or more differentiations on the coefficient. -/
theorem graph_tangential_word_commutator_eq
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B) (M : B → E → E)
    (hprod : ∀ i b x, D i (M b x) = M (δ i b) x + M b (D i x))
    (w : List ι) (b : B) (x : E) :
    graphTangentialWord D w (M b x) - M b (graphTangentialWord D w x) =
      ((graphWordCoefficientSplits w).map fun p =>
        M (graphCoefficientWord δ p.1 b) (graphTangentialWord D p.2 x)).sum := by
  have hsplit (w : List ι) : graphWordSplits w =
      graphWordCoefficientSplits w ++ [([], w)] := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [graphWordSplits, graphWordCoefficientSplits]
      rw [show (graphWordSplits w).map (fun p => (p.1, i :: p.2)) =
        (graphWordCoefficientSplits w).map (fun p => (p.1, i :: p.2)) ++ [([], i :: w)] by
          simp only [ih, List.map_append, List.map_cons, List.map_nil]]
      rw [List.append_assoc]
  rw [graph_tangential_word_mul_eq D δ M hprod, hsplit, List.map_append, List.sum_append]
  simp [graphCoefficientWord]

end Leibniz

section Flux

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup B] [Module ℝ B] [Fintype ι]

/-- Differentiate a first-order flux coefficient, including the constant
structure coefficients of the bracket of two tangential generators. -/
@[expose] def graphFluxDerivation (δ : ι → B →ₗ[ℝ] B) (β : ι → ι → ι → ℝ) (i : ι) :
    (ι → B) →ₗ[ℝ] (ι → B) :=
  LinearMap.pi fun k => (δ i).comp (LinearMap.proj k) +
    ∑ j, β i j k • (LinearMap.proj j : (ι → B) →ₗ[ℝ] B)

/-- On the trial space, taking one commutator with a first-order flux produces
another first-order flux. Central generators, including both torus
translations, have zero bracket coefficients. -/
theorem graph_flux_leibniz
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B)
    (M : B →ₗ[ℝ] E →L[ℝ] E) (β : ι → ι → ι → ℝ)
    (hprod : ∀ i b x, D i (M b x) = M (δ i b) x + M b (D i x))
    (hbracket : ∀ i j x, D i (D j x) =
      D j (D i x) + ∑ k, β i j k • D k x)
    (i : ι) (S : ι → B) (x : E) :
    D i (∑ j, M (S j) (D j x)) =
      (∑ k, M (graphFluxDerivation δ β i S k) (D k x)) +
        ∑ j, M (S j) (D j (D i x)) := by
  have hleft (j : ι) : D i (M (S j) (D j x)) =
      M (δ i (S j)) (D j x) + M (S j) (D j (D i x)) +
        ∑ k, β i j k • M (S j) (D k x) := by
    rw [hprod, hbracket i j x, map_add, map_sum, ← add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun k _ => map_smul (M (S j)) _ _
  have hright (k : ι) : M (graphFluxDerivation δ β i S k) (D k x) =
      M (δ i (S k)) (D k x) + ∑ j, β i j k • M (S j) (D k x) := by
    simp [graphFluxDerivation, map_sum, map_smul, sum_apply]
  simp only [map_sum, hleft, hright, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => β i j k • M (S j) (D k x))]
  abel

/-- Expand the right-hand side of the commuted equation into coefficient
derivatives and ordered trial-space words. -/
theorem graph_commuted_forcing_eq_word_coefficient_splits
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B)
    (M : B →ₗ[ℝ] E →L[ℝ] E) (β : ι → ι → ι → ℝ)
    (hprod : ∀ i b x, D i (M b x) = M (δ i b) x + M b (D i x))
    (hbracket : ∀ i j x, D i (D j x) =
      D j (D i x) + ∑ k, β i j k • D k x)
    (A Q : B) (S : ι → B) (u v f : E)
    (heq : M A v + (∑ k, M (S k) (D k u)) = M Q u + f)
    (w : List ι) :
    graphCommutedForcing D (M A) (fun k => M (S k)) u v (M Q u + f) w =
      graphTangentialWord D w f +
        ((graphWordSplits w).map fun p =>
          M (graphCoefficientWord δ p.1 Q) (graphTangentialWord D p.2 u)).sum -
        ((graphWordCoefficientSplits w).map fun p =>
          M (graphCoefficientWord δ p.1 A) (graphTangentialWord D p.2 v)).sum -
        ((graphWordCoefficientSplits w).map fun p =>
          ∑ k, M (graphCoefficientWord (graphFluxDerivation δ β) p.1 S k)
            (D k (graphTangentialWord D p.2 u))).sum := by
  have hmass := graph_tangential_word_commutator_eq D δ (fun b z => M b z) hprod w A v
  have hflux := graph_tangential_word_commutator_eq D (graphFluxDerivation δ β)
    (fun b z => ∑ k, M (b k) (D k z)) (graph_flux_leibniz D δ M β hprod hbracket) w S u
  have hQ := graph_tangential_word_mul_eq D δ (fun b z => M b z) hprod w Q u
  rw [← hmass, ← hflux, ← hQ, ← graph_commuted_equation D _ _ _ _ _ heq]
  have h := congrArg (graphTangentialWord D w) heq
  rw [map_add, map_add] at h
  calc
    _ = (graphTangentialWord D w) ((M A) v) +
        (graphTangentialWord D w) (∑ k, M (S k) (D k u)) -
        ((graphTangentialWord D w) ((M A) v) - (M A) ((graphTangentialWord D w) v)) -
        ((graphTangentialWord D w) (∑ k, M (S k) (D k u)) -
          ∑ k, M (S k) (D k (graphTangentialWord D w u))) := by abel
    _ = _ := by rw [h]; abel

end Flux

section Bounds

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup B] [Module ℝ B] [Fintype ι]

omit [Fintype ι] in
private theorem length_graphWordSplits (w : List ι) :
    (graphWordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

omit [Fintype ι] in
private theorem length_graphWordCoefficientSplits_le (w : List ι) :
    (graphWordCoefficientSplits w).length ≤ 2 ^ w.length := by
  induction w with
  | nil => simp [graphWordCoefficientSplits]
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, List.length_append, List.length_map,
      List.length_cons, length_graphWordSplits, pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left ih _

omit [NormedSpace ℝ E] in
private theorem norm_list_map_sum_le {α : Type*} (l : List α) (f : α → E) {K : ℝ}
    (h : ∀ p ∈ l, ‖f p‖ ≤ K) : ‖(l.map f).sum‖ ≤ (l.length : ℝ) * K := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add (h p (List.mem_cons_self ..))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).trans_eq (by ring))

/-- Constants for the coercive normal solve, with the initial value indicating
that no normal words have been estimated at order zero. -/
@[expose] noncomputable def graphNormalWordConstant (c L J I : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => graphNormalWordConstant c L J I n +
      (1 + L * (1 + graphNormalWordConstant c L J I n + I) + J) / c

/-- Pointwise forcing and normal-word bounds derived from multiplier jet
norms. The constants depend on word order, coercivity and multiplier bounds. -/
theorem norm_graph_commuted_forcing_and_normal_words_le
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B)
    (M : B →ₗ[ℝ] E →L[ℝ] E) (β : ι → ι → ι → ℝ)
    (hprod : ∀ i b x, D i (M b x) = M (δ i b) x + M b (D i x))
    (hbracket : ∀ i j x, D i (D j x) =
      D j (D i x) + ∑ k, β i j k • D k x)
    (A Q : B) (S : ι → B) (u v f : E) (m : ℕ) {c B₀ R : ℝ}
    (hc : 0 < c) (hB₀ : 0 ≤ B₀) (hR : 0 ≤ R)
    (hA : ∀ z, c * ‖z‖ ≤ ‖M A z‖)
    (heq : M A v + (∑ k, M (S k) (D k u)) = M Q u + f)
    (hcoeff : ∀ w : List ι, w.length ≤ m →
      ‖M (graphCoefficientWord δ w A)‖ ≤ B₀ ∧ ‖M (graphCoefficientWord δ w Q)‖ ≤ B₀ ∧
        ∀ k, ‖M (graphCoefficientWord (graphFluxDerivation δ β) w S k)‖ ≤ B₀)
    (hdata : ∀ w : List ι, w.length ≤ m →
      ‖graphTangentialWord D w u‖ ≤ R ∧ ‖graphTangentialWord D w f‖ ≤ R) :
    let I : ℝ := Fintype.card ι
    let L := (2 : ℝ) ^ m * B₀
    let C := graphNormalWordConstant c L (I * B₀) I
    (∀ w : List ι, w.length ≤ m →
      ‖graphCommutedForcing D (M A) (fun k => M (S k)) u v (M Q u + f) w‖ ≤
        (1 + L * (1 + C m + I)) * R) ∧
    (∀ w : List ι, w.length < m → ‖graphTangentialWord D w v‖ ≤ C m * R) := by
  let I : ℝ := Fintype.card ι
  let L := (2 : ℝ) ^ m * B₀
  let C := graphNormalWordConstant c L (I * B₀) I
  let K (n : ℕ) := 1 + L * (1 + C n + I)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hL : 0 ≤ L := mul_nonneg (pow_nonneg (by norm_num) _) hB₀
  have hC (n : ℕ) : 0 ≤ C n := by
    induction n with
    | zero => exact le_refl 0
    | succ n ih =>
      change 0 ≤ C n + (1 + L * (1 + C n + I) + I * B₀) / c
      positivity
  have hcount (w : List ι) (hw : w.length ≤ m) :
      ((graphWordSplits w).length : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [length_graphWordSplits, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hw
  have hcount' (w : List ι) (hw : w.length ≤ m) :
      ((graphWordCoefficientSplits w).length : ℝ) ≤ (2 : ℝ) ^ m := by
    apply le_trans (Nat.cast_le.mpr (length_graphWordCoefficientSplits_le w))
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hw
  have hforcing (n : ℕ) (hn : n ≤ m)
      (hv : ∀ w : List ι, w.length < n → ‖graphTangentialWord D w v‖ ≤ C n * R)
      (w : List ι) (hw : w.length ≤ n) :
      ‖graphCommutedForcing D (M A) (fun k => M (S k)) u v (M Q u + f) w‖ ≤ K n * R := by
    have hw' := hw.trans hn
    rw [graph_commuted_forcing_eq_word_coefficient_splits D δ M β hprod hbracket A Q S u v f heq]
    have hQ : ‖((graphWordSplits w).map fun p =>
        M (graphCoefficientWord δ p.1 Q) (graphTangentialWord D p.2 u)).sum‖ ≤ L * R := by
      apply (norm_list_map_sum_le _ _ (K := B₀ * R) ?_).trans
        ((mul_le_mul_of_nonneg_right (hcount w hw') (mul_nonneg hB₀ hR)).trans_eq (by
          dsimp only [L]; ring))
      intro p hp
      have hp' := graphWordSplits_length hp
      exact ((M _).le_of_opNorm_le (hcoeff p.1 (by omega)).2.1 _).trans
        (mul_le_mul_of_nonneg_left (hdata p.2 (by omega)).1 hB₀)
    have hm : ‖((graphWordCoefficientSplits w).map fun p =>
        M (graphCoefficientWord δ p.1 A) (graphTangentialWord D p.2 v)).sum‖ ≤ L * (C n * R) := by
      apply (norm_list_map_sum_le _ _ (K := B₀ * (C n * R)) ?_).trans
        ((mul_le_mul_of_nonneg_right (hcount' w hw')
          (mul_nonneg hB₀ (mul_nonneg (hC n) hR))).trans_eq (by dsimp only [L]; ring))
      intro p hp
      have hp' := graphWordCoefficientSplits_lengths hp
      exact ((M _).le_of_opNorm_le (hcoeff p.1 (hp'.1.trans hw')).1 _).trans
        (mul_le_mul_of_nonneg_left (hv p.2 (hp'.2.trans_le hw)) hB₀)
    have hs : ‖((graphWordCoefficientSplits w).map fun p =>
        ∑ k, M (graphCoefficientWord (graphFluxDerivation δ β) p.1 S k)
          (D k (graphTangentialWord D p.2 u))).sum‖ ≤ L * (I * R) := by
      apply (norm_list_map_sum_le _ _ (K := I * (B₀ * R)) ?_).trans
        ((mul_le_mul_of_nonneg_right (hcount' w hw')
          (mul_nonneg hI (mul_nonneg hB₀ hR))).trans_eq (by dsimp only [L]; ring))
      intro p hp
      have hp' := graphWordCoefficientSplits_lengths hp
      apply (norm_sum_le _ _).trans
      rw [show I * (B₀ * R) = ∑ _ : ι, B₀ * R by simp [I]]
      refine Finset.sum_le_sum fun k _ => ?_
      have hvec := (hdata (k :: p.2) (by simp only [List.length_cons]; omega)).1
      exact ((M _).le_of_opNorm_le ((hcoeff p.1 (hp'.1.trans hw')).2.2 k) _).trans
        (mul_le_mul_of_nonneg_left hvec hB₀)
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hdata w hw').2 hQ)) hm)) hs)).trans_eq
      (by dsimp only [K]; ring)
  have hnormal (n : ℕ) (hn : n ≤ m) (w : List ι) (hw : w.length < n) :
      ‖graphTangentialWord D w v‖ ≤ C n * R := by
    induction n generalizing w with
    | zero => exact (Nat.not_lt_zero _ hw).elim
    | succ n ih =>
      have hn' : n ≤ m := (Nat.le_succ n).trans hn
      have hwn : w.length ≤ n := Nat.lt_succ_iff.mp hw
      have h := norm_graph_normal_word_le D (M A) (fun k => M (S k)) u v (M Q u + f)
        hc hA heq w
      have hs : (∑ k, ‖M (S k) (D k (graphTangentialWord D w u))‖) ≤ I * (B₀ * R) := by
        rw [show I * (B₀ * R) = ∑ _ : ι, B₀ * R by simp [I]]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk := (hcoeff [] (Nat.zero_le _)).2.2 k
        have hvec := (hdata (k :: w) (by exact (Nat.succ_le_of_lt hw).trans hn)).1
        exact ((M _).le_of_opNorm_le hk _).trans (mul_le_mul_of_nonneg_left hvec hB₀)
      have hsum := add_le_add (hforcing n hn' (fun p hp => ih hn' p hp) w hwn) hs
      refine (h.trans (div_le_div_of_nonneg_right hsum hc.le)).trans ?_
      calc
        (K n * R + I * (B₀ * R)) / c = ((K n + I * B₀) / c) * R := by ring
        _ ≤ C (n + 1) * R := mul_le_mul_of_nonneg_right (by
          change _ ≤ C n + (K n + I * B₀) / c
          exact le_add_of_nonneg_left (hC n)) hR
  exact ⟨hforcing m le_rfl (hnormal m le_rfl), hnormal m le_rfl⟩

end Bounds

section WordEnergy

variable {H B ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [AddCommGroup B] [Module ℝ B] [Fintype ι]

/-- Real linearity of orthogonal compression in the coefficient. -/
@[expose] noncomputable def graphGalerkinCompressionLinear (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    (H →L[ℝ] H) →ₗ[ℝ] V →L[ℝ] V where
  toFun := graphGalerkinCompression V
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    change V.orthogonalProjectionOnto (A (x : H) + B (x : H)) = _
    exact map_add _ _ _
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro x
    change V.orthogonalProjectionOnto (c • A (x : H)) = _
    exact map_smul _ _ _

/-- Compression as a continuous linear map between coefficient operator spaces. -/
@[expose] noncomputable def graphGalerkinCompressionCLM
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] :
    (H →L[ℝ] H) →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V H V V.orthogonalProjectionOnto).comp
    ((ContinuousLinearMap.compL ℝ V H H).flip V.subtypeL)

/-- Evaluating the continuous linear compression gives the compressed operator. -/
theorem graphGalerkinCompressionCLM_apply (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (A : H →L[ℝ] H) : graphGalerkinCompressionCLM V A = graphGalerkinCompression V A := by
  simp only [graphGalerkinCompressionCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, graphGalerkinCompression]

/-- All words in the generators through a given length. -/
@[expose] noncomputable def graphWordsThrough (ι : Type*) [Fintype ι] : ℕ → Finset (List ι)
  | 0 => {[]}
  | m + 1 => by
    classical
    exact insert [] (Finset.univ.biUnion fun i : ι =>
      (graphWordsThrough ι m).image (List.cons i))

/-- The word family contains every list through the specified length. -/
theorem mem_graphWordsThrough {m : ℕ} {w : List ι} :
    w ∈ graphWordsThrough ι m ↔ w.length ≤ m := by
  classical
  induction m generalizing w with
  | zero =>
    cases w <;> simp [graphWordsThrough]
  | succ m ih =>
    cases w with
    | nil => simp [graphWordsThrough]
    | cons i w =>
      simp only [graphWordsThrough, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq,
        List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨j, z, hz, rfl, rfl⟩
        exact ih.mp hz
      · intro hw
        exact ⟨i, w, ih.mpr hw, rfl, rfl⟩

private theorem norm_word_le_sqrt_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : ι → E →L[ℝ] E) (x : E) {m : ℕ} {w : List ι}
    (hw : w.length ≤ m) :
    ‖graphTangentialWord D w x‖ ≤
      Real.sqrt (∑ p ∈ graphWordsThrough ι m, ‖graphTangentialWord D p x‖ ^ 2) := by
  have hsum := Finset.single_le_sum (f := fun p => ‖graphTangentialWord D p x‖ ^ 2)
    (fun p _ => sq_nonneg _) (mem_graphWordsThrough.mpr hw)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using Real.sqrt_le_sqrt hsum

/-- Tangential word energy for a projected symmetric system. The bounds concern
ambient multiplier jets and remain uniform over trial spaces satisfying the
same coefficient bounds and bracket identities. -/
theorem graph_projected_word_energy_le
    (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (D : ι → V →L[ℝ] V) (δ : ι → B →ₗ[ℝ] B)
    (M : B →ₗ[ℝ] H →L[ℝ] H) (β : ι → ι → ι → ℝ)
    (hprod : ∀ i b (x : V), D i (graphGalerkinCompression V (M b) x) =
      graphGalerkinCompression V (M (δ i b)) x + graphGalerkinCompression V (M b) (D i x))
    (hbracket : ∀ i j x, D i (D j x) = D j (D i x) + ∑ k, β i j k • D k x)
    (hskew : ∀ i (x y : V), inner ℝ (D i x) y = -inner ℝ x (D i y))
    (A Q : ℝ → B) (S : ℝ → ι → B) (A' : ℝ → H →L[ℝ] H)
    (u v f : ℝ → V) (m : ℕ) {a b c B₀ T : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hB₀ : 0 ≤ B₀) (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc a b, HasDerivAt (fun s => M (A s)) (A' t) t)
    (hAt : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t) (hf : ContinuousOn f (Icc a b))
    (hsym : ∀ t ∈ Icc a b, (M (A t) : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ k, (M (S t k) : H →ₗ[ℝ] H).IsSymmetric)
    (hcoer : ∀ t ∈ Icc a b, ∀ z : V, c * ‖z‖ ^ 2 ≤ inner ℝ (z : H) (M (A t) z))
    (heq : ∀ t ∈ Icc a b, graphGalerkinCompression V (M (A t)) (v t) +
      (∑ k, graphGalerkinCompression V (M (S t k)) (D k (u t))) =
        graphGalerkinCompression V (M (Q t)) (u t) + f t)
    (hcoeff : ∀ t ∈ Icc a b, ∀ w : List ι, w.length ≤ m →
      ‖M (graphCoefficientWord δ w (A t))‖ ≤ B₀ ∧
      ‖M (graphCoefficientWord δ w (Q t))‖ ≤ B₀ ∧
        ∀ k, ‖M (graphCoefficientWord (graphFluxDerivation δ β) w (S t) k)‖ ≤ B₀)
    (hdiv : ∀ t ∈ Icc a b, ∀ k, ‖M (δ k (S t k))‖ ≤ B₀) :
    let W := graphWordsThrough ι m
    let I : ℝ := Fintype.card ι
    let L := (2 : ℝ) ^ m * B₀
    let C := graphNormalWordConstant c L (I * B₀) I m
    let J := 2 * (W.card : ℝ) * (1 + L * (1 + C + I)) ^ 2
    let K := (T + I * B₀ + 1 + J) / c
    let energy (t : ℝ) := ∑ w ∈ W, inner ℝ (graphTangentialWord D w (u t) : H)
      (M (A t) (graphTangentialWord D w (u t)))
    let source (t : ℝ) := ∑ w ∈ W, ‖graphTangentialWord D w (f t)‖ ^ 2
    c * (∑ w ∈ W, ‖graphTangentialWord D w (u b)‖ ^ 2) ≤
      Real.exp (K * (b - a)) * (energy a + ∫ t in a..b, J * source t) := by
  let W := graphWordsThrough ι m
  let I : ℝ := Fintype.card ι
  let L := (2 : ℝ) ^ m * B₀
  let C := graphNormalWordConstant c L (I * B₀) I m
  let P := 1 + L * (1 + C + I)
  let J := 2 * (W.card : ℝ) * P ^ 2
  let K := (T + I * B₀ + 1 + J) / c
  let energy (t : ℝ) := ∑ w ∈ W, inner ℝ (graphTangentialWord D w (u t) : H)
    (M (A t) (graphTangentialWord D w (u t)))
  let U (t : ℝ) := ∑ w ∈ W, ‖graphTangentialWord D w (u t)‖ ^ 2
  let F (t : ℝ) := ∑ w ∈ W, ‖graphTangentialWord D w (f t)‖ ^ 2
  let Mc := (graphGalerkinCompressionLinear V).comp M
  let forcing (w : List ι) (t : ℝ) :=
    graphCommutedForcing D (Mc (A t)) (fun k => Mc (S t k)) (u t) (v t)
      (Mc (Q t) (u t) + f t) w
  let rate (w : List ι) (t : ℝ) :=
    let z := graphTangentialWord D w (u t)
    inner ℝ (z : H) (A' t z) +
      (∑ k, inner ℝ (z : H) (M (δ k (S t k)) z)) + 2 * inner ℝ z (forcing w t)
  have hK : 0 ≤ K := by
    dsimp only [K, I, J]
    positivity
  have hU (t : ℝ) (ht : t ∈ Icc a b) : c * U t ≤ energy t := by
    dsimp only [U, energy]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hcoer t ht _
  have hdata (t : ℝ) : 0 ≤ U t ∧ 0 ≤ F t :=
    ⟨Finset.sum_nonneg fun w _ => sq_nonneg _, Finset.sum_nonneg fun w _ => sq_nonneg _⟩
  have hsingle (t : ℝ) (ht : t ∈ Icc a b) (w : List ι) :=
    hasDerivWithinAt_graph_projected_word_energy V (hA t ht).hasDerivWithinAt
      (s := Ioi t) (hasDerivAt_graphTangentialWord D w (hu t ht)).hasDerivWithinAt
      (hsym t ht).1 (hsym t ht).2 hskew (fun k x => (hprod k (S t k) x).trans (add_comm _ _))
      (graph_commuted_equation D (Mc (A t)) (fun k => Mc (S t k)) (u t) (v t)
        (Mc (Q t) (u t) + f t) (heq t ht) w)
  have hforcing (t : ℝ) (ht : t ∈ Icc a b) (w : List ι) (hw : w ∈ W) :
      ‖forcing w t‖ ^ 2 ≤ 2 * P ^ 2 * (U t + F t) := by
    let R := Real.sqrt (U t) + Real.sqrt (F t)
    have hR : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hpoint := (norm_graph_commuted_forcing_and_normal_words_le D δ Mc β hprod hbracket
      (A t) (Q t) (S t) (u t) (v t) (f t) m hc hB₀ hR
      (mul_norm_le_graphGalerkinCompression V _ (hcoer t ht)) (heq t ht)
      (fun p hp => ⟨(norm_graphGalerkinCompression_le V _).trans ((hcoeff t ht p hp).1),
        (norm_graphGalerkinCompression_le V _).trans ((hcoeff t ht p hp).2.1),
        fun k => (norm_graphGalerkinCompression_le V _).trans ((hcoeff t ht p hp).2.2 k)⟩)
      (fun p hp => ⟨le_add_of_le_of_nonneg (norm_word_le_sqrt_sum D _ hp) (Real.sqrt_nonneg _),
        le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (norm_word_le_sqrt_sum D _ hp)⟩)).1
      w (mem_graphWordsThrough.mp hw)
    have hR₂ : R ^ 2 ≤ 2 * (U t + F t) := by
      dsimp only [R]
      nlinarith only [Real.sq_sqrt (hdata t).1, Real.sq_sqrt (hdata t).2,
        sq_nonneg (Real.sqrt (U t) - Real.sqrt (F t))]
    calc
      _ ≤ (P * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
      _ = P ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ P ^ 2 * (2 * (U t + F t)) := mul_le_mul_of_nonneg_left hR₂ (sq_nonneg _)
      _ = _ := by ring
  have hrate (t : ℝ) (ht : t ∈ Icc a b) :
      (∑ w ∈ W, rate w t) ≤ K * energy t + J * F t := by
    have hterm (w : List ι) (hw : w ∈ W) :
        rate w t ≤ (T + I * B₀ + 1) * ‖graphTangentialWord D w (u t)‖ ^ 2 +
          2 * P ^ 2 * (U t + F t) := by
      have hcoeff' : (‖A' t‖ + ∑ k, ‖M (δ k (S t k))‖) ≤ T + I * B₀ := by
        refine add_le_add (hAt t ht) ?_
        rw [show I * B₀ = ∑ _ : ι, B₀ by simp [I]]
        exact Finset.sum_le_sum fun k _ => hdiv t ht k
      have hsq := mul_le_mul_of_nonneg_right hcoeff'
        (sq_nonneg ‖graphTangentialWord D w (u t)‖)
      have hsingle' := (le_abs_self (rate w t)).trans (hsingle t ht w).2
      change rate w t ≤ (‖A' t‖ + ∑ k, ‖M (δ k (S t k))‖) *
        ‖graphTangentialWord D w (u t)‖ ^ 2 +
          2 * ‖forcing w t‖ * ‖graphTangentialWord D w (u t)‖ at hsingle'
      have hyoung : 2 * ‖forcing w t‖ * ‖graphTangentialWord D w (u t)‖ ≤
          ‖graphTangentialWord D w (u t)‖ ^ 2 + ‖forcing w t‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖forcing w t‖ - ‖graphTangentialWord D w (u t)‖)]
      exact (hsingle'.trans (add_le_add hsq (hyoung.trans
        (add_le_add le_rfl (hforcing t ht w hw))))).trans_eq (by ring)
    have hU' := mul_le_mul_of_nonneg_left (hU t ht) hK
    have hKc : K * c = T + I * B₀ + 1 + J := div_mul_cancel₀ _ hc.ne'
    rw [← mul_assoc, hKc] at hU'
    calc
      _ ≤ ∑ w ∈ W, ((T + I * B₀ + 1) * ‖graphTangentialWord D w (u t)‖ ^ 2 +
          2 * P ^ 2 * (U t + F t)) := Finset.sum_le_sum hterm
      _ = (T + I * B₀ + 1 + J) * U t + J * F t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        change (T + I * B₀ + 1) * U t + (W.card : ℝ) * (2 * P ^ 2 * (U t + F t)) = _
        dsimp only [J]
        ring
      _ ≤ _ := add_le_add hU' le_rfl
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt energy (∑ w ∈ W, rate w t) (Ioi t) t :=
    HasDerivWithinAt.fun_sum (u := W) fun w _ => (hsingle t ht w).1
  have hAc : ContinuousOn (fun t => M (A t)) (Icc a b) :=
    fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have he : ContinuousOn energy (Icc a b) := by
    apply continuousOn_finsetSum
    intro w _
    have hw := (V.subtypeL.comp (graphTangentialWord D w)).continuous.comp_continuousOn huc
    exact hw.inner (hAc.clm_apply hw)
  have hF : ContinuousOn (fun t => J * F t) (Icc a b) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun w _ =>
      ((graphTangentialWord D w).continuous.comp_continuousOn hf).norm.pow 2)
  have hprop := le_exp_mul_add_integral_of_hasDerivWithinAt hab hK he
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
    (fun t ht => hrate t (Ioo_subset_Icc_self ht)) hF.integrableOn_Icc
    (fun t _ => mul_nonneg (by dsimp only [J]; positivity) (hdata t).2)
  exact (hU b ⟨hab, le_rfl⟩).trans hprop

end WordEnergy

section Acoustic

local notation "SectionSpace" => L2Array (Fin 6) outerTransverseMeasure
local notation "Directions" => Fin 2 ⊕ Fin 3

/-- The direction of each principal flux among the two torus and three
rotation generators. The untransported torus direction has zero flux. -/
@[expose] def shiftedAcousticFluxDirection : Fin 4 → Directions :=
  Fin.cases (.inl 0) Sum.inr

/-- Extend rotation structure constants by zero whenever a torus generator
occurs. -/
@[expose] def shiftedAcousticTangentialBracket (β : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Directions → Directions → Directions → ℝ
  | .inr i, .inr j, .inr k => β i j k
  | _, _, _ => 0

/-- The projected Galerkin solution has a word energy bound with the same
coefficient constants for either finite graph normalization. The multiplier
realization and its Leibniz identity supply the differentiated coefficients.
The source is projected once, before the tangential words are applied. -/
theorem exists_shifted_acoustic_galerkin_solution_word_energy
    {B : Type*} [AddCommGroup B] [Module ℝ B]
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (N m : ℕ)
    (D : Directions → shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N)
    (δ : Directions → B →ₗ[ℝ] B) (M : B →ₗ[ℝ] SectionSpace →L[ℝ] SectionSpace)
    (β : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (A Q : ℝ → B) (S₀ : ℝ → B) (Srot : ℝ → Fin 3 → B)
    (A' : ℝ → SectionSpace →L[ℝ] SectionSpace) (f : ℝ → SectionSpace) (u₀ : SectionSpace)
    {a b c B₀ T : ℝ} (hab : a ≤ b) (hc : 0 < c) (hB₀ : 0 ≤ B₀) (hT : 0 ≤ T)
    (hM : ∀ t ∈ Icc a b, ∀ x, (P.M t x).IsSymm)
    (hmass : ∀ t ∈ Icc a b, M (A t) = P.mass t)
    (hflux₀ : ∀ t ∈ Icc a b, M (S₀ t) = P.flux 0 t)
    (hfluxrot : ∀ t ∈ Icc a b, ∀ k, M (Srot t k) = P.flux k.succ t)
    (hA : ∀ t ∈ Icc a b, HasDerivAt (fun s => M (A s)) (A' t) t)
    (hAt : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hS : ∀ k, ContinuousOn (P.flux (ν := outerTransverseMeasure) k) (Icc a b))
    (hQ : ContinuousOn (fun t => M (Q t)) (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hcoer : ∀ t ∈ Icc a b, ∀ z : SectionSpace, c * ‖z‖ ^ 2 ≤ inner ℝ z (P.mass t z))
    (hprod : ∀ i d (x : shiftedAcousticTrial N),
      D i (graphGalerkinCompression (shiftedAcousticTrial N) (M d) x) =
        graphGalerkinCompression (shiftedAcousticTrial N) (M (δ i d)) x +
          graphGalerkinCompression (shiftedAcousticTrial N) (M d) (D i x))
    (hbracket : ∀ i j x, D i (D j x) =
      D j (D i x) + ∑ k, shiftedAcousticTangentialBracket β i j k • D k x)
    (hskew : ∀ i (x y : shiftedAcousticTrial N), inner ℝ (D i x) y = -inner ℝ x (D i y))
    (hcoeff : let S (t : ℝ) : Directions → B := Sum.elim (Fin.cases (S₀ t) fun _ => 0) (Srot t)
      ∀ t ∈ Icc a b, ∀ w : List Directions, w.length ≤ m →
        ‖M (graphCoefficientWord δ w (A t))‖ ≤ B₀ ∧
        ‖M (graphCoefficientWord δ w (Q t))‖ ≤ B₀ ∧
          ∀ k, ‖M (graphCoefficientWord
            (graphFluxDerivation δ (shiftedAcousticTangentialBracket β)) w (S t) k)‖ ≤ B₀)
    (hdiv : ∀ t ∈ Icc a b,
      ‖M (δ (.inl 0) (S₀ t))‖ ≤ B₀ ∧ ∀ k, ‖M (δ (.inr k) (Srot t k))‖ ≤ B₀) :
    let V := shiftedAcousticTrial N
    let W := graphWordsThrough Directions m
    let I : ℝ := Fintype.card Directions
    let L := (2 : ℝ) ^ m * B₀
    let C := graphNormalWordConstant c L (I * B₀) I m
    let J := 2 * (W.card : ℝ) * (1 + L * (1 + C + I)) ^ 2
    let K := (T + I * B₀ + 1 + J) / c
    ∃ u v : ℝ → V, u a = V.orthogonalProjectionOnto u₀ ∧
      (∀ t ∈ Icc a b, HasDerivAt u (v t) t ∧
        V.orthogonalProjectionOnto (P.mass t (v t) +
          ∑ k, P.flux k t (D (shiftedAcousticFluxDirection k) (u t))) =
            V.orthogonalProjectionOnto (M (Q t) (u t) + f t)) ∧
      c * (∑ w ∈ W, ‖graphTangentialWord D w (u b)‖ ^ 2) ≤
        Real.exp (K * (b - a)) *
          ((∑ w ∈ W, inner ℝ (graphTangentialWord D w (u a) : SectionSpace)
            (P.mass a (graphTangentialWord D w (u a)))) +
          ∫ t in a..b, J * ∑ w ∈ W, ‖graphTangentialWord D w (V.orthogonalProjectionOnto (f t))‖ ^ 2) := by
  let V := shiftedAcousticTrial N
  let S (t : ℝ) : Directions → B := Sum.elim (Fin.cases (S₀ t) fun _ => 0) (Srot t)
  have hAc' : ContinuousOn (fun t => M (A t)) (Icc a b) :=
    fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc a b) :=
    hAc'.congr (fun t ht => (hmass t ht).symm)
  obtain ⟨u, v, hinit, heq⟩ := exists_shifted_acoustic_galerkin_solution P N
    (show a ∈ Icc a b from ⟨le_rfl, hab⟩) hc
    (fun k => V.subtypeL.comp (D (shiftedAcousticFluxDirection k))) (fun t => M (Q t)) f u₀
    hAc hS hQ hf hcoer
  refine ⟨u, v, hinit, heq, ?_⟩
  have hflux (t : ℝ) (ht : t ∈ Icc a b) (z : V) :
      (∑ k, graphGalerkinCompression V (M (S t k)) (D k z)) =
        ∑ k : Fin 4, V.orthogonalProjectionOnto (P.flux k t (D (shiftedAcousticFluxDirection k) z)) := by
    change (∑ k, V.orthogonalProjectionOnto (M (S t k) (D k z))) = _
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    simp only [S, shiftedAcousticFluxDirection, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero,
      Fin.cases_succ, hflux₀ t ht, hfluxrot t ht, map_zero, zero_apply, add_zero]
  have hsys (t : ℝ) (ht : t ∈ Icc a b) :
      graphGalerkinCompression V (M (A t)) (v t) +
        (∑ k, graphGalerkinCompression V (M (S t k)) (D k (u t))) =
          graphGalerkinCompression V (M (Q t)) (u t) + V.orthogonalProjectionOnto (f t) := by
    rw [hflux t ht, hmass t ht]
    change V.orthogonalProjectionOnto (P.mass t (v t)) + _ =
      V.orthogonalProjectionOnto (M (Q t) (u t)) + _
    rw [← map_sum, ← map_add, ← map_add]
    exact (heq t ht).2
  have hsym (t : ℝ) (ht : t ∈ Icc a b) :
      (M (A t) : SectionSpace →ₗ[ℝ] SectionSpace).IsSymmetric ∧
        ∀ k, (M (S t k) : SectionSpace →ₗ[ℝ] SectionSpace).IsSymmetric := by
    have hp := P.symmetric (ν := outerTransverseMeasure) t (hM t ht)
    refine ⟨by rw [hmass t ht]; exact hp.1, ?_⟩
    intro k
    rcases k with k | k
    · refine Fin.cases ?_ (fun j => ?_) k
      · change (M (S₀ t) : SectionSpace →ₗ[ℝ] SectionSpace).IsSymmetric
        rw [hflux₀ t ht]
        exact hp.2 0
      · change (M 0 : SectionSpace →ₗ[ℝ] SectionSpace).IsSymmetric
        simp
    · change (M (Srot t k) : SectionSpace →ₗ[ℝ] SectionSpace).IsSymmetric
      rw [hfluxrot t ht]
      exact hp.2 k.succ
  have hdiv' (t : ℝ) (ht : t ∈ Icc a b) (k : Directions) : ‖M (δ k (S t k))‖ ≤ B₀ := by
    rcases k with k | k
    · refine Fin.cases (hdiv t ht).1 (fun j => ?_) k
      change ‖M (δ (.inl j.succ) 0)‖ ≤ B₀
      simpa only [map_zero, norm_zero] using hB₀
    · exact (hdiv t ht).2 k
  have h := graph_projected_word_energy_le V D δ M (shiftedAcousticTangentialBracket β)
    hprod hbracket hskew A Q S A' u v (fun t => V.orthogonalProjectionOnto (f t)) m
    hab hc hB₀ hT hA hAt (fun t ht => (heq t ht).1)
    (V.orthogonalProjectionOnto.continuous.comp_continuousOn hf) hsym
    (fun t ht z => by rw [hmass t ht]; exact hcoer t ht z) hsys hcoeff hdiv'
  dsimp only at h ⊢
  rwa [hmass a ⟨le_rfl, hab⟩] at h

end Acoustic

section NormalDerivatives

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

private theorem graph_iteratedDerivWithin_clm_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F) {u : ℝ → E} {s : Set ℝ} {t : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hu : ContDiffWithinAt ℝ n u s t) :
    iteratedDerivWithin n (fun r => D (u r)) s t = D (iteratedDerivWithin n u s t) := by
  change iteratedDerivWithin n (⇑D ∘ u) s t = _
  unfold iteratedDerivWithin
  rw [D.iteratedFDerivWithin_comp_left hu hs ht le_rfl]
  rfl

/-- The normal jets of projected forcing are orthogonal projections of the
normal jets of the ambient forcing. -/
theorem iteratedDerivWithin_graph_projected_source
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {f : ℝ → H} {s : Set ℝ} {t : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ContDiffWithinAt ℝ n f s t) :
    iteratedDerivWithin n (fun r => V.orthogonalProjectionOnto (f r)) s t =
      V.orthogonalProjectionOnto (iteratedDerivWithin n f s t) :=
  graph_iteratedDerivWithin_clm_comp V.orthogonalProjectionOnto hs ht hf

/-- Differentiating an ambient coefficient commutes with compressing it to a
fixed trial space. Coefficient jet bounds therefore pass to the mixed estimates. -/
theorem iteratedDerivWithin_graphGalerkinCompression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {A : ℝ → H →L[ℝ] H} {s : Set ℝ} {t : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hA : ContDiffWithinAt ℝ n A s t) :
    iteratedDerivWithin n (fun r => graphGalerkinCompression V (A r)) s t =
      graphGalerkinCompression V (iteratedDerivWithin n A s t) := by
  simpa only [graphGalerkinCompressionCLM_apply] using
    graph_iteratedDerivWithin_clm_comp (E := H →L[ℝ] H) (F := V →L[ℝ] V)
      (graphGalerkinCompressionCLM V) hs ht hA

private theorem graph_iteratedDerivWithin_clm_apply
    {A : ℝ → E →L[ℝ] E} {v : ℝ → E} {s : Set ℝ} {t : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hA : ContDiffWithinAt ℝ n A s t) (hv : ContDiffWithinAt ℝ n v s t) :
    iteratedDerivWithin n (fun r => A r (v r)) s t =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        iteratedDerivWithin i A s t (iteratedDerivWithin (n - i) v s t) := by
  let : IsBoundedSMul (E →L[ℝ] E) E := IsBoundedSMul.of_norm_smul_le
    fun A v => A.le_opNorm v
  exact iteratedDerivWithin_smul ht hs hA hv

/-- Differentiating the projected mass equation isolates the next normal
derivative. Every additional mass term uses a lower normal order. The term
from the source is the normal derivative of the original projected source. -/
theorem graph_iterated_normal_equation
    (D : ι → E →L[ℝ] E) (A Q : ℝ → E →L[ℝ] E)
    (S : ι → ℝ → E →L[ℝ] E) (u v f : ℝ → E) (n : ℕ)
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hA : ContDiffWithinAt ℝ n A s t) (hQ : ContDiffWithinAt ℝ n Q s t)
    (hS : ∀ k, ContDiffWithinAt ℝ n (S k) s t)
    (hu : ContDiffWithinAt ℝ n u s t) (hv : ContDiffWithinAt ℝ n v s t)
    (hf : ContDiffWithinAt ℝ n f s t)
    (hdu : ∀ r ∈ s, HasDerivWithinAt u (v r) s r)
    (heq : ∀ r ∈ s, A r (v r) + ∑ k, S k r (D k (u r)) = Q r (u r) + f r) :
    let U (j : ℕ) := iteratedDerivWithin j u s t
    let A' (j : ℕ) := iteratedDerivWithin j A s t
    let Q' (j : ℕ) := iteratedDerivWithin j Q s t
    let S' (j : ℕ) (k : ι) := iteratedDerivWithin j (S k) s t
    A t (U (n + 1)) + (∑ k, S k t (D k (U n))) =
      Q t (U n) + (iteratedDerivWithin n f s t +
        ∑ i ∈ Finset.range n, n.choose (i + 1) •
          (Q' (i + 1) (U (n - (i + 1))) - A' (i + 1) (U (n - (i + 1) + 1)) -
            ∑ k, S' (i + 1) k (D k (U (n - (i + 1)))))) := by
  have hdu' (j : ℕ) : iteratedDerivWithin j v s t =
      iteratedDerivWithin (j + 1) u s t := by
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr (fun r hr => ((hdu r hr).derivWithin (hs r hr)).symm) ht
  have hleft : ContDiffWithinAt ℝ n (fun r => A r (v r)) s t := hA.clm_apply hv
  have hright : ContDiffWithinAt ℝ n (fun r => Q r (u r)) s t := hQ.clm_apply hu
  have hflux (k : ι) : ContDiffWithinAt ℝ n (fun r => S k r (D k (u r))) s t :=
    (hS k).clm_apply ((D k).contDiff.contDiffAt.comp_contDiffWithinAt t hu)
  have h := iteratedDerivWithin_congr heq ht (n := n)
  rw [iteratedDerivWithin_fun_add ht hs hleft
    (ContDiffWithinAt.sum fun k _ => hflux k), iteratedDerivWithin_fun_add ht hs hright hf,
    iteratedDerivWithin_fun_sum ht hs (fun k _ => hflux k),
    graph_iteratedDerivWithin_clm_apply hs ht hA hv, graph_iteratedDerivWithin_clm_apply hs ht hQ hu] at h
  have hflux' (k : ι) : iteratedDerivWithin n (fun r => S k r (D k (u r))) s t =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        iteratedDerivWithin i (S k) s t (D k (iteratedDerivWithin (n - i) u s t)) := by
    have hDu : ContDiffWithinAt ℝ n (fun r => D k (u r)) s t :=
      (D k).contDiff.contDiffAt.comp_contDiffWithinAt t hu
    rw [graph_iteratedDerivWithin_clm_apply hs ht (hS k) hDu]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [graph_iteratedDerivWithin_clm_comp (D k) hs ht (hu.of_le (by
      exact_mod_cast Nat.sub_le n i))]
  simp only [hflux', hdu'] at h
  rw [Finset.sum_comm (f := fun k i => n.choose i •
    iteratedDerivWithin i (S k) s t (D k (iteratedDerivWithin (n - i) u s t)))] at h
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, iteratedDerivWithin_zero,
    ← Finset.smul_sum] at h
  dsimp only
  simp only [smul_sub, Finset.sum_sub_distrib]
  let Ma := ∑ i ∈ Finset.range n, n.choose (i + 1) •
    iteratedDerivWithin (i + 1) A s t (iteratedDerivWithin (n - (i + 1) + 1) u s t)
  let Fl := ∑ i ∈ Finset.range n, n.choose (i + 1) •
    ∑ k, iteratedDerivWithin (i + 1) (S k) s t (D k (iteratedDerivWithin (n - (i + 1)) u s t))
  let lhs := A t (iteratedDerivWithin (n + 1) u s t) +
    ∑ k, S k t (D k (iteratedDerivWithin n u s t))
  have hh : lhs + Ma + Fl =
      (∑ i ∈ Finset.range n, n.choose (i + 1) •
        iteratedDerivWithin (i + 1) Q s t (iteratedDerivWithin (n - (i + 1)) u s t)) +
      (Q t (iteratedDerivWithin n u s t) + iteratedDerivWithin n f s t) := by
    calc
      _ = Ma + A t (iteratedDerivWithin (n + 1) u s t) +
        (Fl + ∑ k, S k t (D k (iteratedDerivWithin n u s t))) := by unfold lhs; abel
      _ = _ := by simpa only [add_assoc] using h
  change lhs = _
  calc
    lhs = (lhs + Ma + Fl) - Ma - Fl := by abel
    _ = _ := by rw [hh]; unfold Ma Fl; abel

end NormalDerivatives

section MixedBounds

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup B] [Module ℝ B] [Fintype ι]

omit [Fintype ι] in
/-- The product estimate in the word norm follows from ordered Leibniz splits. -/
theorem norm_graph_tangential_word_mul_le
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B) (M : B →ₗ[ℝ] E →L[ℝ] E)
    (hprod : ∀ i d x, D i (M d x) = M (δ i d) x + M d (D i x))
    (w : List ι) (b : B) (x : E) {m : ℕ} {B₀ X : ℝ}
    (hw : w.length ≤ m) (hB₀ : 0 ≤ B₀) (hX : 0 ≤ X)
    (hb : ∀ p : List ι, p.length ≤ w.length → ‖M (graphCoefficientWord δ p b)‖ ≤ B₀)
    (hx : ∀ p : List ι, p.length ≤ w.length → ‖graphTangentialWord D p x‖ ≤ X) :
    ‖graphTangentialWord D w (M b x)‖ ≤ (2 : ℝ) ^ m * B₀ * X := by
  rw [graph_tangential_word_mul_eq D δ (fun d z => M d z) hprod]
  refine (norm_list_map_sum_le _ _ (K := B₀ * X) ?_).trans ?_
  · intro p hp
    have hlen := graphWordSplits_length hp
    exact ((M _).le_of_opNorm_le (hb p.1 (by omega)) _).trans
      (mul_le_mul_of_nonneg_left (hx p.2 (by omega)) hB₀)
  · rw [length_graphWordSplits, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hB₀ hX)

/-- Constants for mixed bounds at total order (m). The (n)-th entry
controls all normal orders through (n) at their remaining tangential order. -/
@[expose] noncomputable def graphMixedWordConstant (m : ℕ) (c B₀ I : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let K := graphMixedWordConstant m c B₀ I n
    let C := graphNormalWordConstant c ((2 : ℝ) ^ (m - n) * B₀) (I * B₀) I (m - n)
    max K (C * ((1 + (2 : ℝ) ^ n * ((2 : ℝ) ^ m * B₀) * (2 + I)) * K))

/-- Mixed tangential and normal word bounds from tangential data and normal
source jets. The differentiated coefficient inputs are identities for the
actual coefficient jets, and the source is differentiated within the same
equation. -/
theorem norm_graph_iterated_normal_word_le
    (D : ι → E →L[ℝ] E) (δ : ι → B →ₗ[ℝ] B) (M : B →ₗ[ℝ] E →L[ℝ] E)
    (β : ι → ι → ι → ℝ)
    (hprod : ∀ i d x, D i (M d x) = M (δ i d) x + M d (D i x))
    (hbracket : ∀ i j x, D i (D j x) = D j (D i x) + ∑ k, β i j k • D k x)
    (A Q : ℕ → B) (S : ℕ → ι → B)
    (a q : ℝ → E →L[ℝ] E) (σ : ι → ℝ → E →L[ℝ] E)
    (u v f : ℝ → E) (m : ℕ) {s : Set ℝ} {t c B₀ R : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (hc : 0 < c) (hB₀ : 0 ≤ B₀) (hR : 0 ≤ R)
    (ha : ContDiffWithinAt ℝ m a s t) (hq : ContDiffWithinAt ℝ m q s t)
    (hσ : ∀ k, ContDiffWithinAt ℝ m (σ k) s t)
    (hu : ContDiffWithinAt ℝ m u s t) (hv : ContDiffWithinAt ℝ m v s t)
    (hf : ContDiffWithinAt ℝ m f s t)
    (hdu : ∀ r ∈ s, HasDerivWithinAt u (v r) s r)
    (heq : ∀ r ∈ s, a r (v r) + ∑ k, σ k r (D k (u r)) = q r (u r) + f r)
    (hjet : ∀ j ≤ m, iteratedDerivWithin j a s t = M (A j) ∧
      iteratedDerivWithin j q s t = M (Q j) ∧
      ∀ k, iteratedDerivWithin j (σ k) s t = M (S j k))
    (hcoer : ∀ z, c * ‖z‖ ≤ ‖M (A 0) z‖)
    (hcoeff : ∀ j ≤ m, ∀ p : List ι, p.length ≤ m →
      ‖M (graphCoefficientWord δ p (A j))‖ ≤ B₀ ∧
      ‖M (graphCoefficientWord δ p (Q j))‖ ≤ B₀ ∧
      ∀ k, ‖M (graphCoefficientWord δ p (S j k))‖ ≤ B₀)
    (hflux : ∀ p : List ι, p.length ≤ m →
      ∀ k, ‖M (graphCoefficientWord (graphFluxDerivation δ β) p (S 0) k)‖ ≤ B₀)
    (hbase : ∀ w : List ι, w.length ≤ m → ‖graphTangentialWord D w (u t)‖ ≤ R)
    (hsource : ∀ j (w : List ι), w.length + j ≤ m →
      ‖graphTangentialWord D w (iteratedDerivWithin j f s t)‖ ≤ R) :
    ∀ j (w : List ι), w.length + j ≤ m →
      ‖graphTangentialWord D w (iteratedDerivWithin j u s t)‖ ≤
        graphMixedWordConstant m c B₀ (Fintype.card ι) j * R := by
  let I : ℝ := Fintype.card ι
  let L := (2 : ℝ) ^ m * B₀
  let K := graphMixedWordConstant m c B₀ I
  let U (j : ℕ) := iteratedDerivWithin j u s t
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hstep (n : ℕ) : K n ≤ K (n + 1) := le_max_left _ _
  have hmono : Monotone K := monotone_nat_of_le_succ hstep
  have hK (n : ℕ) : 1 ≤ K n := hmono (Nat.zero_le _)
  have hKn (n : ℕ) : 0 ≤ K n := zero_le_one.trans (hK n)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | n
    · intro w hw
      simpa [graphMixedWordConstant] using hbase w (by omega)
    · intro w hw
      have hn : n ≤ m := by omega
      have hna : (n : ℕ∞ω) ≤ m := by exact_mod_cast hn
      let G (i : ℕ) : E := M (Q (i + 1)) (U (n - (i + 1))) -
        M (A (i + 1)) (U (n - (i + 1) + 1)) -
          ∑ k, M (S (i + 1) k) (D k (U (n - (i + 1))))
      let fₙ := iteratedDerivWithin n f s t + ∑ i ∈ Finset.range n, n.choose (i + 1) • G i
      have hEq := graph_iterated_normal_equation D a q σ u v f n hs ht
        (ha.of_le hna) (hq.of_le hna) (fun k => (hσ k).of_le hna)
        (hu.of_le hna) (hv.of_le hna) (hf.of_le hna) hdu heq
      have hzero := hjet 0 (Nat.zero_le m)
      simp only [iteratedDerivWithin_zero] at hzero
      have hG : ∀ i ∈ Finset.range n,
          (iteratedDerivWithin (i + 1) q s t) (U (n - (i + 1))) -
          (iteratedDerivWithin (i + 1) a s t) (U (n - (i + 1) + 1)) -
            ∑ k, (iteratedDerivWithin (i + 1) (σ k) s t) (D k (U (n - (i + 1)))) = G i := by
        intro i hi
        have hj := hjet (i + 1) ((Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hn)
        simp only [G, hj.1, hj.2.1, hj.2.2]
      have heq' : M (A 0) (U (n + 1)) + (∑ k, M (S 0 k) (D k (U n))) =
          M (Q 0) (U n) + fₙ := by
        dsimp only at hEq
        change a t (U (n + 1)) + (∑ k, σ k t (D k (U n))) = _ at hEq
        rw [← hzero.1, ← hzero.2.1]
        simp only [← hzero.2.2]
        refine hEq.trans ?_
        dsimp only [fₙ]
        congr 2
        exact Finset.sum_congr rfl fun i hi => congrArg (fun z : E => n.choose (i + 1) • z) (hG i hi)
      let X := K n * R
      let Rₙ := (1 + (2 : ℝ) ^ n * L * (2 + I)) * X
      have hX : 0 ≤ X := mul_nonneg (hKn n) hR
      have hXR : R ≤ X := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hK n) hR
      have hRₙ : X ≤ Rₙ := by
        apply le_mul_of_one_le_left hX
        exact le_add_of_nonneg_right (by positivity)
      have hprior (i : ℕ) (hi : i ≤ n) (p : List ι) (hp : p.length + i ≤ m) :
          ‖graphTangentialWord D p (U i)‖ ≤ X :=
        (ih i (Nat.lt_succ_of_le hi) p hp).trans (mul_le_mul_of_nonneg_right (hmono hi) hR)
      have hwordG (p : List ι) (hp : p.length ≤ m - n) (i : ℕ) (hi : i ∈ Finset.range n) :
          ‖graphTangentialWord D p (G i)‖ ≤ L * (2 + I) * X := by
        have hi' := Finset.mem_range.mp hi
        have hb (k : ι) : ‖graphTangentialWord D p (M (S (i + 1) k)
              (D k (U (n - (i + 1)))))‖ ≤ L * X :=
          norm_graph_tangential_word_mul_le D δ M hprod p _ _ (m := m)
            (by omega) hB₀ hX (fun z hz => (hcoeff _ (by omega) z (by omega)).2.2 k)
            (fun z hz => by
              have hz' := hprior (n - (i + 1)) (by omega) (z ++ [k]) (by
                simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              simpa only [graph_tangentialWord_append_apply, graphTangentialWord,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hz')
        have hQ' := norm_graph_tangential_word_mul_le D δ M hprod p (Q (i + 1))
          (U (n - (i + 1))) (m := m) (by omega) hB₀ hX
          (fun z hz => (hcoeff _ (by omega) z (by omega)).2.1)
          (fun z hz => hprior _ (by omega) z (by omega))
        have hA' := norm_graph_tangential_word_mul_le D δ M hprod p (A (i + 1))
          (U (n - (i + 1) + 1)) (m := m) (by omega) hB₀ hX
          (fun z hz => (hcoeff _ (by omega) z (by omega)).1)
          (fun z hz => hprior _ (by omega) z (by omega))
        have hsum : ‖∑ k, graphTangentialWord D p (M (S (i + 1) k)
            (D k (U (n - (i + 1)))))‖ ≤ I * (L * X) := by
          apply (norm_sum_le _ _).trans
          rw [show I * (L * X) = ∑ _ : ι, L * X by simp [I]]
          exact Finset.sum_le_sum fun k _ => hb k
        simp only [G, map_sub, map_sum]
        exact ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hQ' hA')) hsum)).trans_eq (by ring)
      have hchoose : (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ)) ≤ (2 : ℝ) ^ n := by
        have h := Nat.sum_range_choose n
        rw [Finset.sum_range_succ'] at h
        exact_mod_cast (show (∑ i ∈ Finset.range n, n.choose (i + 1)) ≤ 2 ^ n by omega)
      have hdata (p : List ι) (hp : p.length ≤ m - n) :
          ‖graphTangentialWord D p (U n)‖ ≤ Rₙ ∧ ‖graphTangentialWord D p fₙ‖ ≤ Rₙ := by
        refine ⟨(hprior n le_rfl p (by omega)).trans hRₙ, ?_⟩
        simp only [fₙ, map_add, map_sum, map_nsmul]
        have hg : ‖∑ i ∈ Finset.range n, n.choose (i + 1) • graphTangentialWord D p (G i)‖ ≤
            (2 : ℝ) ^ n * (L * (2 + I) * X) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * (L * (2 + I) * X) := by
              refine Finset.sum_le_sum fun i hi => (norm_nsmul_le (n := n.choose (i + 1))).trans ?_
              exact mul_le_mul_of_nonneg_left (hwordG p hp i hi) (Nat.cast_nonneg _)
            _ ≤ _ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right hchoose (by positivity)
        exact ((norm_add_le _ _).trans (add_le_add
          ((hsource n p (by omega)).trans hXR) hg)).trans_eq (by dsimp only [Rₙ]; ring)
      have hnorm := (norm_graph_commuted_forcing_and_normal_words_le D δ M β hprod hbracket
        (A 0) (Q 0) (S 0) (U n) (U (n + 1)) fₙ (m - n) hc hB₀ (hX.trans hRₙ)
        hcoer heq' (fun p hp => ⟨(hcoeff 0 (Nat.zero_le _) p (by omega)).1,
          (hcoeff 0 (Nat.zero_le _) p (by omega)).2.1, hflux p (by omega)⟩) hdata).2 w (by omega)
      refine hnorm.trans ?_
      calc
        _ = (graphNormalWordConstant c ((2 : ℝ) ^ (m - n) * B₀) (I * B₀) I (m - n) *
            ((1 + (2 : ℝ) ^ n * L * (2 + I)) * K n)) * R := by dsimp only [Rₙ, X]; ring
        _ ≤ K (n + 1) * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR

end MixedBounds

section SmoothEvolution

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E] [Fintype ι]

/-- Invertible Galerkin mass and smooth coefficients give the regularity
needed to differentiate the projected equation on a closed interval. -/
theorem contDiffOn_graph_projected_solution
    (D : ι → E →L[ℝ] E) (A Q : ℝ → E →L[ℝ] E)
    (S : ι → ℝ → E →L[ℝ] E) (u v f : ℝ → E) (m : ℕ)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hA : ContDiffOn ℝ m A s) (hQ : ContDiffOn ℝ m Q s)
    (hS : ∀ k, ContDiffOn ℝ m (S k) s) (hf : ContDiffOn ℝ m f s)
    (hunit : ∀ t ∈ s, IsUnit (A t))
    (hdu : ∀ t ∈ s, HasDerivWithinAt u (v t) s t)
    (heq : ∀ t ∈ s, A t (v t) + ∑ k, S k t (D k (u t)) = Q t (u t) + f t) :
    ContDiffOn ℝ (m + 1 : ℕ) u s ∧ ContDiffOn ℝ m v s := by
  have hinv : ContDiffOn ℝ m (fun t => Ring.inverse (A t)) s := by
    intro t ht
    obtain ⟨a, ha⟩ := hunit t ht
    have h : ContDiffAt ℝ m Ring.inverse (A t) := by
      rw [← ha]
      exact contDiffAt_ringInverse ℝ a
    exact h.comp_contDiffWithinAt t (hA t ht)
  have hv (n : ℕ) (hn : n ≤ m) (hu : ContDiffOn ℝ n u s) : ContDiffOn ℝ n v s := by
    have hn' : (n : ℕ∞ω) ≤ m := by exact_mod_cast hn
    have hflux : ContDiffOn ℝ n (fun t => ∑ k, S k t (D k (u t))) s :=
      ContDiffOn.sum fun k _ => ((hS k).of_le hn').clm_apply (hu.continuousLinearMap_comp (D k))
    refine ((hinv.of_le hn').clm_apply ((((hQ.of_le hn').clm_apply hu).add
      (hf.of_le hn')).sub hflux)).congr ?_
    intro t ht
    rw [← eq_sub_of_add_eq (heq t ht)]
    change v t = (Ring.inverse (A t) * A t) (v t)
    rw [Ring.inverse_mul_cancel _ (hunit t ht)]
    rfl
  have hu (n : ℕ) (hn : n ≤ m + 1) : ContDiffOn ℝ n u s := by
    induction n with
    | zero => exact contDiffOn_zero.mpr fun t ht => (hdu t ht).continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
      refine ⟨fun t ht => (hdu t ht).differentiableWithinAt, by simp, ?_⟩
      exact (hv n (by omega) (ih (by omega))).congr
        (fun t ht => (hdu t ht).derivWithin (hs t ht))
  exact ⟨hu (m + 1) le_rfl, hv m le_rfl (hu m (Nat.le_succ _))⟩

end SmoothEvolution

/-- Normal jets of the outer continuation source use the same amplitude and
radial prefactor as the physical source identity. -/
theorem iteratedDerivWithin_acousticOuterContinuationSource
    (α L ε : ℝ) (κ d : ℝ → ℝ) (p : ℝ → AcousticOuterFirstJet) (F : ℝ → ℝ)
    {s : Set ℝ} {t : ℝ} (n : ℕ) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hscale : ContDiffWithinAt ℝ n
      (fun r => acousticOuterContinuationSource α L (κ r) (d r) ε (p r) 1) s t)
    (hF : ContDiffWithinAt ℝ n F s t) :
    iteratedDerivWithin n (fun r => acousticOuterContinuationSource α L (κ r) (d r) ε (p r) (F r))
        s t =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDerivWithin i
          (fun r => acousticOuterContinuationSource α L (κ r) (d r) ε (p r) 1) s t *
        iteratedDerivWithin (n - i) F s t := by
  have hsource : (fun r => acousticOuterContinuationSource α L (κ r) (d r) ε (p r) (F r)) =
      (fun r => acousticOuterContinuationSource α L (κ r) (d r) ε (p r) 1) * F := by
    funext r
    simp only [Pi.mul_apply, acousticOuterContinuationSource, mul_one]
  rw [hsource]
  exact iteratedDerivWithin_mul ht hs hscale hF

end NLW

module

public import NLW.Acoustic.JoinedPairedEnergy

import Mathlib.Tactic.Linarith

/-! # Coercivity and perturbation inputs for the paired joined estimate

Section 5.4, (5.40) and Lemma 5.6. `NLW.Acoustic.JoinedPairedEnergy` solves the perturbed joined
problem from four inputs: the coercive paired inequality `hcoer`, the uniform perturbation cost
`hB`, the unperturbed solver, and the norm convergence `hlim` of the tested smoothed perturbations.
Here each input is reduced to a simpler estimate.

* `pairedCoercive_of_denseRange`: the paired estimate assumed on a class
  with dense sources, the assumed solver `G` (with equation `h₀`) and uniqueness of weak solutions of the
  unperturbed problem give `hcoer` for every weak solution.
* `abs_inner_le_of_skew_commutator`, `neg_le_pair_of_skew_commutator`:
  "adding the adjoint leaves only commutators". If the smoothed principal
  operator `A τ` is skew up to `N τ` and its commutator with the symmetric
  multiplier `S` is bounded, the pairing costs at most
  `|κ| (d₁ + d₂) / 2 + δ₀`, uniformly in `τ`, although `‖A τ‖` may blow up.
* `tendsto_testedPerturbation_of_dense`: averaging convergence on a dense
  set with uniform bounds gives `hlim`.
-/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace NLW

/-- Section 5.4, (5.40) for weak solutions: the paired estimate assumed on a class `W` (no
smoothness encoded) with dense sources passes to every weak solution of the unperturbed problem,
given the completed solver `G` and uniqueness. -/
theorem pairedCoercive_of_denseRange {E F Q W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup W] [Module ℝ W]
    (V : Submodule ℝ E) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → F →L[ℝ] ℝ)
    (pair : F →L[ℝ] E →L[ℝ] ℝ) (G : F →L[ℝ] V) (h₀ : ∀ f q, lhs q (G f : E) = rhs q f)
    (source : W →ₗ[ℝ] F) (energy : W →ₗ[ℝ] E) (hGs : ∀ v, (G (source v) : E) = energy v)
    (hdense : DenseRange source) {c : ℝ}
    (hclass : ∀ v, c * ‖energy v‖ ^ 2 ≤ pair (source v) (energy v))
    (huniq : ∀ u ∈ V, (∀ q, lhs q u = 0) → u = 0) :
    ∀ u ∈ V, ∀ g, (∀ q, lhs q u = rhs q g) → c * ‖u‖ ^ 2 ≤ pair g u := by
  intro u hu g hg
  have hug : u = G g := by
    refine sub_eq_zero.mp (huniq (u - G g) (V.sub_mem hu (G g).2) fun q ↦ ?_)
    rw [map_sub, hg q, h₀, sub_self]
  have hGc : Continuous fun f ↦ (G f : E) := continuous_subtypeVal.comp G.continuous
  have hcl : IsClosed {f : F | c * ‖(G f : E)‖ ^ 2 ≤ pair f (G f)} :=
    isClosed_le (continuous_const.mul (hGc.norm.pow 2))
      (pair.continuous₂.comp (continuous_id.prodMk hGc))
  have hsub : Set.range source ⊆ {f : F | c * ‖(G f : E)‖ ^ 2 ≤ pair f (G f)} := by
    rintro _ ⟨v, rfl⟩
    simp only [Set.mem_ofPred_eq, hGs]
    exact hclass v
  have hg' := hcl.closure_subset_iff.mpr hsub (hdense g)
  rw [hug]
  exact hg'

/-- Section 5.4, the symmetrization in the proof of Lemma 5.6: if `A` is skew up to `N` and `S` is
symmetric, then `2 ⟪A x, S x⟫ = -⟪x, [A, S] x⟫ + ⟪N x, S x⟫`, so only the commutator and the defect
`N` are paid, never `‖A‖`. -/
theorem abs_inner_le_of_skew_commutator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A S N : H →L[ℝ] H)
    (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ + ⟪N x, y⟫_ℝ)
    {d₁ d₂ : ℝ} (hcomm : ‖A.comp S - S.comp A‖ ≤ d₁) (hN : ‖N‖ * ‖S‖ ≤ d₂) (x : H) :
    |⟪A x, S x⟫_ℝ| ≤ (d₁ + d₂) / 2 * ‖x‖ ^ 2 := by
  set C := A.comp S - S.comp A
  have h1 := hA x (S x)
  have h2 : ⟪x, A (S x)⟫_ℝ = ⟪x, C x⟫_ℝ + ⟪x, S (A x)⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    simp [C]
  have h3 : ⟪x, S (A x)⟫_ℝ = ⟪A x, S x⟫_ℝ := by
    rw [← hS, real_inner_comm]
  have hid : 2 * ⟪A x, S x⟫_ℝ = -⟪x, C x⟫_ℝ + ⟪N x, S x⟫_ℝ := by linarith
  have hC : |⟪x, C x⟫_ℝ| ≤ d₁ * ‖x‖ ^ 2 := by
    calc |⟪x, C x⟫_ℝ| ≤ ‖x‖ * ‖C x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖C‖ * ‖x‖) := mul_le_mul_of_nonneg_left (C.le_opNorm x) (norm_nonneg _)
      _ = ‖C‖ * ‖x‖ ^ 2 := by ring
      _ ≤ d₁ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcomm (by positivity)
  have hNS : |⟪N x, S x⟫_ℝ| ≤ d₂ * ‖x‖ ^ 2 := by
    calc |⟪N x, S x⟫_ℝ| ≤ ‖N x‖ * ‖S x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖N‖ * ‖x‖) * (‖S‖ * ‖x‖) :=
        mul_le_mul (N.le_opNorm x) (S.le_opNorm x) (norm_nonneg _) (by positivity)
      _ = ‖N‖ * ‖S‖ * ‖x‖ ^ 2 := by ring
      _ ≤ d₂ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hN (by positivity)
  rw [abs_le] at hC hNS ⊢
  constructor <;> nlinarith [hC.1, hC.2, hNS.1, hNS.2]

/-- Lemma 5.6: if each smoothed perturbation pairs, up to `δ₀ ‖u‖²`, as `κ ⟪A τ (J u), S (J u)⟫`
with `A τ` skew up to `N τ`, then `hB` holds with cost `|κ| (d₁ + d₂) / 2 + δ₀`, uniformly in `τ`.
Here `d₁` bounds the commutator `[A τ, S]` and `d₂` bounds `‖N τ‖ ‖S‖` (the derivative of the
coefficient), as in the proof of the lemma. -/
theorem neg_le_pair_of_skew_commutator {ι E F H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Set E) (pair : F →L[ℝ] E →L[ℝ] ℝ) (B : ι → E →L[ℝ] F)
    (J : E →L[ℝ] H) (A N : ι → H →L[ℝ] H) (S : H →L[ℝ] H) {κ d₁ d₂ δ₀ : ℝ}
    (hJ : ‖J‖ ≤ 1) (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (hA : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ + ⟪N i x, y⟫_ℝ)
    (hcomm : ∀ i, ‖(A i).comp S - S.comp (A i)‖ ≤ d₁) (hN : ∀ i, ‖N i‖ * ‖S‖ ≤ d₂)
    (hrep : ∀ i, ∀ u ∈ V, |pair (B i u) u - κ * ⟪A i (J u), S (J u)⟫_ℝ| ≤ δ₀ * ‖u‖ ^ 2)
    (i : ι) {u : E} (hu : u ∈ V) :
    -((|κ| * ((d₁ + d₂) / 2) + δ₀) * ‖u‖ ^ 2) ≤ pair (B i u) u := by
  have hd : 0 ≤ (d₁ + d₂) / 2 := by
    have := (norm_nonneg _).trans (hcomm i)
    have := (mul_nonneg (norm_nonneg (N i)) (norm_nonneg S)).trans (hN i)
    linarith
  have hJu : ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have : ‖J u‖ ≤ ‖u‖ :=
      (J.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hJ)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hin := abs_inner_le_of_skew_commutator (A i) S (N i) hS (hA i) (hcomm i) (hN i) (J u)
  have hk : |κ * ⟪A i (J u), S (J u)⟫_ℝ| ≤ |κ| * ((d₁ + d₂) / 2) * ‖u‖ ^ 2 := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hin.trans ?_) (abs_nonneg κ)
    exact mul_le_mul_of_nonneg_left hJu hd
  have hr := hrep i u hu
  rw [abs_le] at hk hr
  nlinarith [hk.1, hr.1]

/-- Averaging convergence on a dense set, with uniform operator bounds,
holds everywhere. -/
theorem tendsto_apply_of_dense_of_norm_le {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter ι} (T : ι → E →L[ℝ] E) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M)
    {D : Set E} (hD : Dense D) (hconv : ∀ y ∈ D, Tendsto (fun i ↦ T i y) l (𝓝 y)) (y : E) :
    Tendsto (fun i ↦ T i y) l (𝓝 y) := by
  have heq : Equicontinuous ((↑) ∘ T : ι → E → E) :=
    ((NormedSpace.equicontinuous_tfae T).out 2 6).mpr (⟨M, hT⟩ : ∃ C, ∀ i, ‖T i‖ ≤ C)
  have hcl := heq.isClosed_setOfPred_tendsto (l := l) (f := id) continuous_id
  have hsub : D ⊆ {x | Tendsto (fun i ↦ ((↑) ∘ T : ι → E → E) i x) l (𝓝 (id x))} :=
    fun x hx ↦ hconv x hx
  have hy := hcl.closure_subset_iff.mpr hsub (hD y)
  exact hy

/-- Section 5.6, removal of the smoothing (`hlim`): if each tested smoothed perturbation is the
inner product with `T τ (w q)`, where `w q` is the adjoint perturbation applied to the test and `T
τ` are the adjoint averages, uniformly bounded and converging to the identity on a dense set, then
the tested forms converge in norm to the unsmoothed form `⟪w q, ·⟫`. -/
theorem tendsto_testedPerturbation_of_dense {ι Q E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}
    (rhs : Q → F →L[ℝ] ℝ) (B : ι → E →L[ℝ] F) (P₀ : Q → E →L[ℝ] ℝ)
    (T : ι → E →L[ℝ] E) (w : Q → E)
    (hrep : ∀ i q, (rhs q).comp (B i) = innerSL ℝ (T i (w q)))
    (hP₀ : ∀ q, P₀ q = innerSL ℝ (w q)) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M)
    {D : Set E} (hD : Dense D) (hconv : ∀ y ∈ D, Tendsto (fun i ↦ T i y) l (𝓝 y)) (q : Q) :
    Tendsto (fun i ↦ (rhs q).comp (B i)) l (𝓝 (P₀ q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_apply_of_dense_of_norm_le T hT hD hconv (w q))
  refine h.congr fun i ↦ ?_
  rw [hrep, hP₀, ← map_sub, innerSL_apply_norm]

section Joined

variable {R a b S ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Q" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.4, (5.40), Lemma 5.6, and Section 5.6 (removal of the smoothing). The perturbed joined
collar problem has a weak Dirichlet solution with bound `K / (c - δ) * ‖f‖`, where `δ = |κ| (d₁ +
d₂) / 2 + δ₀`, from: the assumed paired estimate on a class with dense sources and uniqueness for
the unperturbed problem; the skew-plus-commutator form of each smoothed perturbation; and adjoint
averages converging on a dense set. The unperturbed solver `G` is assumed, together with its
equation `h₀` (`lhs q (G f) = rhs q f`); it is not constructed here. The class indexed by `W` is
only assumed to have dense sources `source` and to satisfy the paired estimate `hclass`; no
smoothness is encoded. -/
theorem exists_joinedPerturbedSolution_of_commutatorBounds {ι W H : Type*} {l : Filter ι}
    [l.NeBot] [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (source : W →ₗ[ℝ] Src) (energy : W →ₗ[ℝ] Energy)
    (hGs : ∀ v, (G (source v) : Energy) = energy v) (hdense : DenseRange source) {c K : ℝ}
    (hclass : ∀ v, c * ‖energy v‖ ^ 2 ≤ pair (source v) (energy v))
    (huniq : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      (∀ q, lhs q u = 0) → u = 0)
    (hK : ‖pair‖ ≤ K)
    (B : ι → Energy →L[ℝ] Src) (Jm : Energy →L[ℝ] H) (A N : ι → H →L[ℝ] H) (Sm : H →L[ℝ] H)
    {κ d₁ d₂ δ₀ : ℝ} (hJ : ‖Jm‖ ≤ 1) (hS : ∀ x y, ⟪Sm x, y⟫_ℝ = ⟪x, Sm y⟫_ℝ)
    (hA : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ + ⟪N i x, y⟫_ℝ)
    (hcomm : ∀ i, ‖(A i).comp Sm - Sm.comp (A i)‖ ≤ d₁) (hN : ∀ i, ‖N i‖ * ‖Sm‖ ≤ d₂)
    (hrep : ∀ i, ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      |pair (B i u) u - κ * ⟪A i (Jm u), Sm (Jm u)⟫_ℝ| ≤ δ₀ * ‖u‖ ^ 2)
    (hδ₀ : 0 ≤ δ₀) (hsmall : |κ| * ((d₁ + d₂) / 2) + δ₀ < c)
    (P₀ : Q → Energy →L[ℝ] ℝ) (T : ι → Energy →L[ℝ] Energy) (w : Q → Energy)
    (hrepT : ∀ i q, (rhs q).comp (B i) = innerSL ℝ (T i (w q)))
    (hP₀ : ∀ q, P₀ q = innerSL ℝ (w q)) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M)
    {D : Set Energy} (hD : Dense D) (hconv : ∀ y ∈ D, Tendsto (fun i ↦ T i y) l (𝓝 y))
    (f : Src) :
    ∃ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      ‖u‖ ≤ K / (c - (|κ| * ((d₁ + d₂) / 2) + δ₀)) * ‖f‖ ∧
        ∀ q, lhs q u + P₀ q u = rhs q f := by
  have hδ : 0 ≤ |κ| * ((d₁ + d₂) / 2) + δ₀ := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    have h1 := (norm_nonneg _).trans (hcomm i)
    have h2 := (mul_nonneg (norm_nonneg (N i)) (norm_nonneg Sm)).trans (hN i)
    have : 0 ≤ |κ| * ((d₁ + d₂) / 2) := mul_nonneg (abs_nonneg κ) (by linarith)
    linarith
  exact exists_joinedPerturbedSolution_of_pairedEnergy hab test lhs rhs pair G h₀ B P₀
    (pairedCoercive_of_denseRange _ lhs rhs pair G h₀ source energy hGs hdense hclass huniq)
    hK (fun i u hu ↦ neg_le_pair_of_skew_commutator _ pair B Jm A N Sm hJ hS hA hcomm hN
      hrep i hu) hδ hsmall
    (tendsto_testedPerturbation_of_dense rhs B P₀ T w hrepT hP₀ hT hD hconv) f

end Joined

end NLW

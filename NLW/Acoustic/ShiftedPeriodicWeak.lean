module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Equivariant weak solution operator for the shifted periodic problem

This module supplies the abstract Hilbert space part of the tangential regularity step in the proof
of Theorem 3(i), which uses the auxiliary problem of Proposition 5.3 with its Dirichlet condition at
the outer auxiliary boundary.

The energy space `V` stands for the periodic functions on the torus times the
auxiliary domain with the Dirichlet condition at the outer auxiliary boundary;
the base form `B₀` is the coercive energy form of the auxiliary problem; `T η` are the
angle translations, which are linear isometries of `V`; and `B η` is the form with
coefficients translated by `η`, characterised by `B η (T η a) (T η b) = B₀ a b`.

* `coerciveWeakSolve` is the Lax-Milgram solution operator, with the weak equation,
  uniqueness and the energy bound.
* `LinearIsometryEquiv.map_coerciveWeakSolve`: commutation with translations by
  uniqueness.
* `contDiff_coerciveWeakSolve`: the solution depends smoothly on smooth forms and sources.
* `norm_iteratedParamDifferenceQuotient_le`: iterated difference quotients of all
  orders are bounded by the iterated derivative.
* `exists_equivariant_periodic_weak_solution`: the assembled statement.

Not proved here: the construction of the concrete energy space, the coercivity of the concrete form
(Proposition 5.3), the smoothness of the translated coefficients as forms, and normal regularity,
which would turn the weak solution into the classical input `heq` of
`exists_shifted_cartesian_solution_of_hyperboloid_interior`.
-/

public section

open InnerProductSpace Set Function
open scoped ContDiff

namespace NLW

section Solve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem antilipschitz_bilinSharp {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    ∃ C : NNReal, AntilipschitzWith C (continuousLinearMapOfBilin (𝕜 := ℝ) B) := by
  obtain ⟨C, hC, h⟩ := hB
  refine ⟨C⁻¹.toNNReal, ContinuousLinearMap.antilipschitz_of_bound _ fun v ↦ ?_⟩
  rw [Real.coe_toNNReal _ (inv_pos.mpr hC).le]
  rw [← div_eq_inv_mul, le_div_iff₀ hC]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h0
  calc ‖v‖ * C * ‖v‖ = C * ‖v‖ * ‖v‖ := by ring
    _ ≤ B v v := h v
    _ = ⟪continuousLinearMapOfBilin (𝕜 := ℝ) B v, v⟫_ℝ :=
        (continuousLinearMapOfBilin_apply B v v).symm
    _ ≤ ‖continuousLinearMapOfBilin (𝕜 := ℝ) B v‖ * ‖v‖ := real_inner_le_norm _ _

theorem range_bilinSharp_eq_top {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    (continuousLinearMapOfBilin (𝕜 := ℝ) B).range = ⊤ := by
  obtain ⟨_, hA⟩ := antilipschitz_bilinSharp hB
  have hcl : IsClosed ((continuousLinearMapOfBilin (𝕜 := ℝ) B).range : Set V) :=
    hA.isClosed_range (continuousLinearMapOfBilin (𝕜 := ℝ) B).uniformContinuous
  have := hcl.completeSpace_coe
  rw [← (continuousLinearMapOfBilin (𝕜 := ℝ) B).range.orthogonal_orthogonal,
    Submodule.eq_top_iff']
  intro v w hw
  obtain ⟨C, hC, h⟩ := hB
  have h1 : C * ‖w‖ * ‖w‖ ≤ 0 := by
    calc C * ‖w‖ * ‖w‖ ≤ B w w := h w
      _ = ⟪continuousLinearMapOfBilin (𝕜 := ℝ) B w, w⟫_ℝ :=
          (continuousLinearMapOfBilin_apply B w w).symm
      _ = 0 := hw _ ⟨w, rfl⟩
  have h2 : ‖w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    have : 0 < C * ‖w‖ * ‖w‖ := by positivity
    linarith
  rw [norm_eq_zero.mp h2]
  exact inner_zero_left _

/-- The Lax-Milgram equivalence of a coercive form. -/
@[expose] noncomputable def laxMilgramEquiv {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofBijective (continuousLinearMapOfBilin (𝕜 := ℝ) B)
    (LinearMap.ker_eq_bot.mpr ((antilipschitz_bilinSharp hB).choose_spec.injective))
    (range_bilinSharp_eq_top hB)

theorem laxMilgramEquiv_coe {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    (laxMilgramEquiv hB : V →L[ℝ] V) = continuousLinearMapOfBilin (𝕜 := ℝ) B :=
  rfl

/-- The Lax-Milgram weak solution operator of a coercive form: the unique `u`
with `B u w = ⟪f, w⟫` for every `w`. -/
@[expose] noncomputable def coerciveWeakSolve {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (f : V) : V :=
  (laxMilgramEquiv hB).symm f

theorem coerciveWeakSolve_spec {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (f w : V) :
    B (coerciveWeakSolve hB f) w = ⟪f, w⟫_ℝ := by
  rw [← continuousLinearMapOfBilin_apply (𝕜 := ℝ)]
  congr 1
  change (laxMilgramEquiv hB : V →L[ℝ] V) ((laxMilgramEquiv hB).symm f) = f
  exact (laxMilgramEquiv hB).apply_symm_apply f

theorem eq_coerciveWeakSolve {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {u f : V}
    (h : ∀ w, B u w = ⟪f, w⟫_ℝ) : u = coerciveWeakSolve hB f := by
  have hu : continuousLinearMapOfBilin (𝕜 := ℝ) B u = f :=
    (unique_continuousLinearMapOfBilin B fun w ↦ (h w).symm).symm
  rw [coerciveWeakSolve, ← hu]
  exact ((laxMilgramEquiv hB).symm_apply_apply u).symm

/-- Energy bound for the weak solution. -/
theorem mul_norm_coerciveWeakSolve_le {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {C : ℝ}
    (hC : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u) (f : V) :
    C * ‖coerciveWeakSolve hB f‖ ≤ ‖f‖ := by
  set u := coerciveWeakSolve hB f
  have h1 : C * ‖u‖ * ‖u‖ ≤ ‖f‖ * ‖u‖ := by
    calc C * ‖u‖ * ‖u‖ ≤ B u u := hC u
      _ = ⟪f, u⟫_ℝ := coerciveWeakSolve_spec hB f u
      _ ≤ ‖f‖ * ‖u‖ := real_inner_le_norm f u
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg f
  · exact le_of_mul_le_mul_right h1 h0

omit [CompleteSpace V] in
/-- Coercivity is preserved by transport along a linear isometry. -/
theorem isCoercive_of_transport {B B' : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (T : V ≃ₗᵢ[ℝ] V) (hT : ∀ a b, B' (T a) (T b) = B a b) : IsCoercive B' := by
  obtain ⟨C, hC, h⟩ := hB
  refine ⟨C, hC, fun u ↦ ?_⟩
  have := h (T.symm u)
  rw [← hT, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at this
  exact this

/-- **Equivariance by uniqueness.** The solution operator commutes with a linear
isometry which transports the form `B` to `B'`. -/
theorem map_coerciveWeakSolve {B B' : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (hB' : IsCoercive B') (T : V ≃ₗᵢ[ℝ] V)
    (hT : ∀ a b, B' (T a) (T b) = B a b) (f : V) :
    T (coerciveWeakSolve hB f) = coerciveWeakSolve hB' (T f) := by
  apply eq_coerciveWeakSolve
  intro w
  calc B' (T (coerciveWeakSolve hB f)) w
        = B' (T (coerciveWeakSolve hB f)) (T (T.symm w)) := by
          rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪f, T.symm w⟫_ℝ := by rw [hT, coerciveWeakSolve_spec]
    _ = ⟪T f, w⟫_ℝ := by
          rw [← T.inner_map_map f (T.symm w), LinearIsometryEquiv.apply_symm_apply]

/-- The weak solution depends smoothly on a smooth family of coercive forms
and a smooth family of sources. -/
theorem contDiff_coerciveWeakSolve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {B : E → V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ η, IsCoercive (B η)) {f : E → V}
    (hBd : ContDiff ℝ n B) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun η ↦ coerciveWeakSolve (hB η) (f η) := by
  let L : StrongDual ℝ V →L[ℝ] V :=
    (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ContDiff ℝ n fun η ↦ L.comp (B η) := contDiff_const.clm_comp hBd
  have he : ∀ η, (laxMilgramEquiv (hB η) : V →L[ℝ] V) = L.comp (B η) :=
    fun η ↦ rfl
  rw [contDiff_iff_contDiffAt]
  intro η
  have hinv : ContDiffAt ℝ n ContinuousLinearMap.inverse (L.comp (B η)) := by
    rw [← he]
    exact contDiffAt_map_inverse _
  have h2 := (hinv.comp η hS.contDiffAt).clm_apply hf.contDiffAt
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ ?_)
  change coerciveWeakSolve (hB ζ) (f ζ) = ContinuousLinearMap.inverse (L.comp (B ζ)) (f ζ)
  rw [← he, ContinuousLinearMap.inverse_equiv]
  rfl

end Solve

section DifferenceQuotient

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The difference quotient of a map on parameter space in direction `w` with step `h`. -/
@[expose] noncomputable def paramDifferenceQuotient (w : E) (h : ℝ) (g : E → X) (x : E) : X :=
  h⁻¹ • (g (x + h • w) - g x)

/-- Iterated difference quotients along a list of directions and steps. -/
@[expose] noncomputable def iteratedParamDifferenceQuotient : List (E × ℝ) → (E → X) → E → X
  | [], g => g
  | p :: l, g => iteratedParamDifferenceQuotient l (paramDifferenceQuotient p.1 p.2 g)

theorem paramDifferenceQuotient_eq (w : E) (h : ℝ) (g : E → X) :
    paramDifferenceQuotient w h g = h⁻¹ • ((fun z ↦ g (z + h • w)) - g) := by
  funext z
  rfl

theorem contDiff_paramDifferenceQuotient {k : ℕ} {g : E → X} (hg : ContDiff ℝ k g)
    (w : E) (h : ℝ) : ContDiff ℝ k (paramDifferenceQuotient w h g) := by
  have hs : ContDiff ℝ k (fun z ↦ g (z + h • w)) := hg.comp (contDiff_id.add contDiff_const)
  rw [paramDifferenceQuotient_eq]
  exact (hs.sub hg).const_smul h⁻¹

theorem iteratedFDeriv_paramDifferenceQuotient {k : ℕ} {g : E → X} (hg : ContDiff ℝ k g)
    (w : E) (h : ℝ) (x : E) :
    iteratedFDeriv ℝ k (paramDifferenceQuotient w h g) x =
      h⁻¹ • (iteratedFDeriv ℝ k g (x + h • w) - iteratedFDeriv ℝ k g x) := by
  have hs : ContDiff ℝ k (fun z ↦ g (z + h • w)) := hg.comp (contDiff_id.add contDiff_const)
  rw [paramDifferenceQuotient_eq,
    iteratedFDeriv_const_smul_apply (f := (fun z ↦ g (z + h • w)) - g) (hs.sub hg).contDiffAt,
    iteratedFDeriv_sub_apply hs.contDiffAt hg.contDiffAt, iteratedFDeriv_comp_add_right]

/-- One difference quotient costs one derivative. -/
theorem norm_iteratedFDeriv_paramDifferenceQuotient_le {k : ℕ} {g : E → X} {M : ℝ}
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g)
    (hM : ∀ x, ‖iteratedFDeriv ℝ (k + 1) g x‖ ≤ M) (w : E) (h : ℝ) (x : E) :
    ‖iteratedFDeriv ℝ k (paramDifferenceQuotient w h g) x‖ ≤ M * ‖w‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  rw [iteratedFDeriv_paramDifferenceQuotient (hg.of_le (by exact_mod_cast Nat.le_succ k)),
    norm_smul, norm_inv, Real.norm_eq_abs]
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [abs_zero, inv_zero, zero_mul]
    exact mul_nonneg hM0 (norm_nonneg w)
  have hG : Differentiable ℝ (iteratedFDeriv ℝ k g) :=
    hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hG z)
    (fun z _ ↦ (norm_fderiv_iteratedFDeriv (f := g) (x := z)).le.trans (hM z)) convex_univ
    (mem_univ x) (mem_univ (x + h • w))
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmv
  have hpos : 0 < |h| := abs_pos.mpr hh
  calc |h|⁻¹ * ‖iteratedFDeriv ℝ k g (x + h • w) - iteratedFDeriv ℝ k g x‖
      ≤ |h|⁻¹ * (M * (|h| * ‖w‖)) := by gcongr
    _ = M * ‖w‖ := by field_simp

/-- **Difference quotients of all orders.** An iterated difference quotient along
`l` is bounded by a bound on the derivative of order `l.length`, uniformly in the steps. -/
theorem norm_iteratedParamDifferenceQuotient_le (l : List (E × ℝ)) :
    ∀ (g : E → X) (M : ℝ), ContDiff ℝ (l.length : WithTop ℕ∞) g →
      (∀ x, ‖iteratedFDeriv ℝ l.length g x‖ ≤ M) →
      ∀ x, ‖iteratedParamDifferenceQuotient l g x‖ ≤ M * (l.map fun p ↦ ‖p.1‖).prod := by
  induction l with
  | nil =>
    intro g M _ hM x
    simpa [iteratedParamDifferenceQuotient] using hM x
  | cons p l ih =>
    intro g M hg hM x
    rw [List.length_cons] at hg hM
    have key := ih (paramDifferenceQuotient p.1 p.2 g) (M * ‖p.1‖)
      (contDiff_paramDifferenceQuotient (hg.of_le (by exact_mod_cast Nat.le_succ _)) _ _)
      (norm_iteratedFDeriv_paramDifferenceQuotient_le hg hM p.1 p.2) x
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact key

omit [NormedSpace ℝ X] in
/-- A continuous map on the two angles, periodic in both, is bounded. -/
theorem exists_bound_of_periodic {g : ℝ × ℝ → X} (hg : Continuous g) {L₁ L₂ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hp₁ : Periodic g (L₁, 0)) (hp₂ : Periodic g (0, L₂)) :
    ∃ M, ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 L₁ ×ˢ Icc 0 L₂)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun x ↦ ?_⟩
  have hs : Periodic (fun s ↦ g (s, x.2)) L₁ := fun s ↦ by simpa using hp₁ (s, x.2)
  obtain ⟨s, hs', hgs⟩ := hs.exists_mem_Ico₀ h₁ x.1
  have ht : Periodic (fun t ↦ g (s, t)) L₂ := fun t ↦ by simpa using hp₂ (s, t)
  obtain ⟨t, ht', hgt⟩ := ht.exists_mem_Ico₀ h₂ x.2
  have e : g x = g (s, t) := hgs.trans hgt
  rw [e]
  exact hM _ ⟨⟨hs'.1, hs'.2.le⟩, ⟨ht'.1, ht'.2.le⟩⟩

end DifferenceQuotient

section Assembly

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Equivariant periodic weak solution** (Section 6.5, proof of Theorem 3(i), with the auxiliary
problem of Proposition 5.3). For a coercive energy form `B₀` on the energy space with the outer
Dirichlet condition, angle translations `T η` transporting `B₀` to the translated forms `B η`, and a
source `f₀` whose translates are `C^N` in the angles, the Lax-Milgram solution `u` is the unique
weak solution, its translates are `C^N` in the angles, and its iterated angle difference quotients
of every order `k ≤ N` are bounded uniformly in the steps and base angles. -/
theorem exists_equivariant_periodic_weak_solution
    {B₀ : V →L[ℝ] V →L[ℝ] ℝ} (hB₀ : IsCoercive B₀)
    (T : ℝ × ℝ → V ≃ₗᵢ[ℝ] V) (B : ℝ × ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hT : ∀ η a b, B η (T η a) (T η b) = B₀ a b)
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hT₁ : ∀ η, T (η + (L₁, 0)) = T η) (hT₂ : ∀ η, T (η + (0, L₂)) = T η)
    {N : ℕ} (hB : ContDiff ℝ N B) (f₀ : V) (hf : ContDiff ℝ N fun η ↦ T η f₀) :
    ∃ u : V, (∀ w, B₀ u w = ⟪f₀, w⟫_ℝ) ∧ (∀ v, (∀ w, B₀ v w = ⟪f₀, w⟫_ℝ) → v = u) ∧
      ContDiff ℝ N (fun η ↦ T η u) ∧
      ∀ k ≤ N, ∃ M, ∀ l : List ((ℝ × ℝ) × ℝ), l.length = k → ∀ η,
        ‖iteratedParamDifferenceQuotient l (fun η ↦ T η u) η‖ ≤
          M * (l.map fun p ↦ ‖p.1‖).prod := by
  set u := coerciveWeakSolve hB₀ f₀
  have hBη : ∀ η, IsCoercive (B η) := fun η ↦ isCoercive_of_transport hB₀ (T η) (hT η)
  have hsol : (fun η ↦ T η u) = fun η ↦ coerciveWeakSolve (hBη η) (T η f₀) :=
    funext fun η ↦ map_coerciveWeakSolve hB₀ (hBη η) (T η) (hT η) f₀
  have hg : ContDiff ℝ N (fun η ↦ T η u) := by
    rw [hsol]
    exact contDiff_coerciveWeakSolve hBη hB hf
  refine ⟨u, coerciveWeakSolve_spec hB₀ f₀, fun v hv ↦ eq_coerciveWeakSolve hB₀ hv, hg, ?_⟩
  intro k hk
  have hper : ∀ a, (∀ η, T (η + a) = T η) → ∀ η,
      iteratedFDeriv ℝ k (fun η ↦ T η u) (η + a) = iteratedFDeriv ℝ k (fun η ↦ T η u) η := by
    intro a ha η
    have : (fun z ↦ T (z + a) u) = fun z ↦ T z u := funext fun z ↦ by rw [ha]
    rw [← iteratedFDeriv_comp_add_right, this]
  obtain ⟨M, hM⟩ := exists_bound_of_periodic
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hk)) hL₁ hL₂ (hper _ hT₁) (hper _ hT₂)
  refine ⟨M, fun l hl η ↦ ?_⟩
  subst hl
  exact norm_iteratedParamDifferenceQuotient_le l _ M (hg.of_le (by exact_mod_cast hk)) hM η

end Assembly

end NLW

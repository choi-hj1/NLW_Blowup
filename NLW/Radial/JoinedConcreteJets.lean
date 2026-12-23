module

public import NLW.Radial.JoinedJetRecovery
public import NLW.Radial.JoinedHigherRegularity

/-! # Concrete `L²` jet slots and the higher-order source space

The commuted fields of Section 5.5 are bounded slot by slot, and the smooth inverse is completed by
density of smooth sources in the higher source norm, as in Section 5.6. This module provides the two
concrete objects needed to apply `exists_seedJoinedFrozenInverse_of_lowerRecovery`:

* `joinedHigherSource`: the higher-order source space, defined as the closure
  of the smooth source jets in the graph norm. The density hypothesis `hdense`
  holds by construction (`denseRange_joinedHigherSourceOf`).
* `joinedConcreteJet`: the slots of a finite family of continuous
  representatives (tangential and normal derivatives on a compact chart),
  realized in `L²` by `ContinuousMap.toLp`.

Pointwise recovery identities for the representatives (the equation solved for
the highest normal derivative) give almost everywhere identities of the slots,
hence the slot estimate `hrec` (`norm_joinedConcreteJet_le_lower`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NLW

section HigherSource

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The higher-order source space: the closure of the smooth source jets in
the graph norm of `W`. -/
@[expose] def joinedHigherSource (sjet : V →ₗ[ℝ] W) : Submodule ℝ W :=
  (LinearMap.range sjet).topologicalClosure

/-- A smooth source as an element of the higher-order source space. -/
@[expose] noncomputable def joinedHigherSourceOf (sjet : V →ₗ[ℝ] W) :
    V →ₗ[ℝ] joinedHigherSource sjet :=
  sjet.codRestrict _ fun v ↦
    (LinearMap.range sjet).le_topologicalClosure (LinearMap.mem_range_self sjet v)

theorem coe_joinedHigherSourceOf (sjet : V →ₗ[ℝ] W) (v : V) :
    (joinedHigherSourceOf sjet v : W) = sjet v := rfl

theorem norm_joinedHigherSourceOf (sjet : V →ₗ[ℝ] W) (v : V) :
    ‖joinedHigherSourceOf sjet v‖ = ‖sjet v‖ := rfl

/-- Smooth sources are dense in the higher-order source space, by construction. -/
theorem denseRange_joinedHigherSourceOf (sjet : V →ₗ[ℝ] W) :
    DenseRange (joinedHigherSourceOf sjet) := by
  intro w
  rw [closure_subtype]
  have hrange : ((↑) : joinedHigherSource sjet → W) '' range (joinedHigherSourceOf sjet) =
      range sjet := by
    rw [← range_comp]
    rfl
  rw [hrange]
  have hw := w.2
  change (w : W) ∈ ((LinearMap.range sjet).topologicalClosure : Set W) at hw
  rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hw

end HigherSource

section ConcreteSlots

variable {S T V X : Type*} [Fintype S] [Fintype T] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Scalar `L²` slots on one compact chart, indexed by `S`. -/
abbrev JoinedChartSlots (S : Type*) [Fintype S] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) : Type _ :=
  SeedJoinedSlots (X := fun _ : S ↦ X) (fun _ : S ↦ ℝ) (fun _ ↦ μ)

/-- The `L²` slots of a finite family of continuous representatives. -/
@[expose] noncomputable def joinedConcreteJet (μ : Measure X) [IsFiniteMeasure μ]
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) : V →ₗ[ℝ] JoinedChartSlots S μ :=
  (WithLp.linearEquiv 2 ℝ (S → Lp ℝ 2 μ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun j ↦ (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).toLinearMap ∘ₗ rep j

theorem joinedConcreteJet_apply (rep : S → V →ₗ[ℝ] C(X, ℝ)) (v : V) (j : S) :
    joinedConcreteJet μ rep v j = ContinuousMap.toLp (E := ℝ) 2 μ ℝ (rep j v) := rfl

/-- Each concrete slot is almost everywhere its continuous representative. -/
theorem coeFn_joinedConcreteJet (rep : S → V →ₗ[ℝ] C(X, ℝ)) (v : V) (j : S) :
    (joinedConcreteJet μ rep v j : X → ℝ) =ᵐ[μ] rep j v := by
  rw [joinedConcreteJet_apply]
  exact ContinuousMap.coeFn_toLp μ _

/-- Section 5.5, normal recovery for concrete slots: a pointwise identity `P • ∂ⁿu = s - ∑ c •
(lower slots)` for the continuous representatives gives the almost everywhere identity of the slots
and hence the slot estimate. -/
theorem norm_joinedConcreteJet_le_of_pointwise_recovery (order : S → ℕ)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ)) (v : V) (j : S) (t : T)
    {P : X → ℝ} {c : S → X → ℝ} {p₀ M : ℝ} (hp₀ : 0 < p₀) (hM : 0 ≤ M)
    (hP : ∀ x, p₀ ≤ P x) (hc : ∀ k x, |c k x| ≤ M)
    (heq : ∀ x, P x * rep j v x = srcRep t v x -
      ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), c k x * rep k v x) :
    ‖joinedConcreteJet μ rep v j‖ ≤
      p₀⁻¹ * M * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖joinedConcreteJet μ rep v k‖ + p₀⁻¹ * ‖joinedConcreteJet μ srcRep v t‖ := by
  have hae : ∀ᵐ x ∂μ, ∀ k, (joinedConcreteJet μ rep v k : X → ℝ) x = rep k v x :=
    ae_all_iff.2 fun k ↦ coeFn_joinedConcreteJet rep v k
  refine norm_le_lower_of_ae_recovery (p := 2) order (fun k ↦ joinedConcreteJet μ rep v k)
    (joinedConcreteJet μ srcRep v t) j hp₀ hM (ae_of_all _ hP)
    (fun k ↦ ae_of_all _ (hc k)) ?_
  filter_upwards [hae, coeFn_joinedConcreteJet srcRep v t] with x hx hs
  simp only [smul_eq_mul, hx, hs]
  exact heq x

/-- Section 5.5, assembly of `hrec` for concrete slots. Slots of normal order zero are bounded
linear readouts `tan j` of the source jet (the commuted order-zero estimate); slots of positive
normal order satisfy the pointwise recovery identity with the source slot `σ j`. -/
theorem norm_joinedConcreteJet_le_lower (order : S → ℕ)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ))
    (tan : S → JoinedChartSlots T μ →L[ℝ] Lp ℝ 2 μ)
    (htan : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ rep v j = tan j (joinedConcreteJet μ srcRep v))
    (σ : S → T) (P : S → X → ℝ) (c : S → S → X → ℝ) {p₀ M C : ℝ}
    (hp₀ : 0 < p₀) (hM : 0 ≤ M) (hP : ∀ j x, p₀ ≤ P j x) (hc : ∀ j k x, |c j k x| ≤ M)
    (hC : ∀ j, ‖tan j‖ ≤ C)
    (heq : ∀ j, 0 < order j → ∀ v x, P j x * rep j v x = srcRep (σ j) v x -
      ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), c j k x * rep k v x)
    (v : V) (j : S) :
    ‖joinedConcreteJet μ rep v j‖ ≤
      p₀⁻¹ * M * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖joinedConcreteJet μ rep v k‖ + max C p₀⁻¹ * ‖joinedConcreteJet μ srcRep v‖ := by
  have hsum : 0 ≤ p₀⁻¹ * M * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
      ‖joinedConcreteJet μ rep v k‖ :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hp₀.le) hM) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hw := norm_nonneg (joinedConcreteJet μ srcRep v)
  rcases Nat.eq_zero_or_pos (order j) with h0 | hpos
  · rw [htan j h0 v]
    have h1 := (tan j).le_opNorm (joinedConcreteJet μ srcRep v)
    have h2 : ‖tan j‖ * ‖joinedConcreteJet μ srcRep v‖ ≤
        max C p₀⁻¹ * ‖joinedConcreteJet μ srcRep v‖ :=
      mul_le_mul_of_nonneg_right ((hC j).trans (le_max_left _ _)) hw
    linarith
  · have h1 := norm_joinedConcreteJet_le_of_pointwise_recovery (μ := μ) order rep srcRep v j (σ j)
      hp₀ hM (hP j) (hc j) (heq j hpos v)
    have h2 : ‖joinedConcreteJet μ srcRep v (σ j)‖ ≤ ‖joinedConcreteJet μ srcRep v‖ :=
      PiLp.norm_apply_le _ _
    have h3 : p₀⁻¹ * ‖joinedConcreteJet μ srcRep v (σ j)‖ ≤
        max C p₀⁻¹ * ‖joinedConcreteJet μ srcRep v‖ :=
      mul_le_mul (le_max_right _ _) h2 (norm_nonneg _)
        ((inv_nonneg.2 hp₀.le).trans (le_max_right _ _))
    linarith

end ConcreteSlots

section FrozenInverse

variable {S T V X K : Type*} [Fintype S] [Fintype T] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {R a b S₀ ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
  {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Collar" => JoinedCollarEquationTest ε Ω s t

/-- Sections 5.5 and 5.6, concrete form: the frozen inverse of
`exists_seedJoinedFrozenInverse_of_lowerRecovery` on the higher-order source space
`joinedHigherSource` (closure of the smooth source jets `srcRep`), with the jets realized by the
continuous representatives `rep`. The density hypothesis is discharged by construction and the slot
estimate `hrec` by `norm_joinedConcreteJet_le_lower`, for the unweighted center. -/
theorem exists_seedJoinedFrozenInverse_of_concreteJets (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (hweak : ∀ f q, lhs q (H f : Energy) + rhs q (P (H f)) = rhs q f)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ))
    (toSrc : JoinedChartSlots T μ →L[ℝ] Src)
    (forget : JoinedChartSlots S μ →L[ℝ] Energy) (tests : K → JoinedChartSlots S μ →L[ℝ] ℝ)
    (hmatch : ∀ v, forget (joinedConcreteJet μ rep v) =
      (H (toSrc (joinedConcreteJet μ srcRep v)) : Energy))
    (htest : ∀ v k, tests k (joinedConcreteJet μ rep v) = 0)
    (order : S → ℕ) (tan : S → JoinedChartSlots T μ →L[ℝ] Lp ℝ 2 μ)
    (htan : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ rep v j = tan j (joinedConcreteJet μ srcRep v))
    (σ : S → T) (prin : S → X → ℝ) (c : S → S → X → ℝ) {p₀ M C : ℝ}
    (hp₀ : 0 < p₀) (hM : 0 ≤ M) (hprin : ∀ j x, p₀ ≤ prin j x)
    (hc : ∀ j k x, |c j k x| ≤ M) (hC : ∀ j, ‖tan j‖ ≤ C)
    (heq : ∀ j, 0 < order j → ∀ v x, prin j x * rep j v x = srcRep (σ j) v x -
      ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), c j k x * rep k v x)
    (A : JoinedChartSlots S μ →ₗ[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSrc (A u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hsep : Function.Injective
      (fun f : joinedHigherSource (joinedConcreteJet μ srcRep) ↦ fun q ↦ rhs q (toSrc f))) :
    ∃ Gi : joinedHigherSource (joinedConcreteJet μ srcRep) →L[ℝ] JoinedChartSlots S μ,
      ‖Gi‖ ≤ seedJoinedRecoveryConstant order (max C p₀⁻¹) (p₀⁻¹ * M) ∧
      (∀ y, forget (Gi y) = (H (toSrc y) : Energy)) ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) ∧
      (∀ y k, tests k (Gi y) = 0) := by
  obtain ⟨Gi, hn, hm, hA, hd, ht, -⟩ := exists_seedJoinedFrozenInverse_of_lowerRecovery
    (X := fun _ : S ↦ X) (E := fun _ : S ↦ ℝ) (μ := fun _ ↦ μ) (ν := fun (_ : Unit) _ ↦ μ)
    hab test lhs rhs H P hweak
    (toSrc.comp (joinedHigherSource (joinedConcreteJet μ srcRep)).subtypeL)
    forget tests (fun _ _ ↦ ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) () (fun _ _ ↦ rfl)
    (joinedHigherSourceOf (joinedConcreteJet μ srcRep)) (joinedConcreteJet μ rep)
    (denseRange_joinedHigherSourceOf _) hmatch htest order
    (le_max_of_le_right (inv_nonneg.2 hp₀.le)) (mul_nonneg (inv_nonneg.2 hp₀.le) hM)
    (fun _ v j ↦ norm_joinedConcreteJet_le_lower order rep srcRep tan htan σ prin c hp₀ hM
      hprin hc hC heq v j) A hOp hsep
  exact ⟨Gi, hn, hm, hA, hd, ht⟩

end FrozenInverse

end NLW

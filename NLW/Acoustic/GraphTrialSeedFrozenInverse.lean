module

public import NLW.Radial.JoinedCompatibleSpace
public import NLW.Radial.JoinedHigherRegularity

import NLW.Acoustic.ShiftedActualSolver

/-! # Full-domain frozen inverse for the joined seed

The compatible space supplies the boundary condition and the test space.
At positive smoothing width, the radial core and the basic energy estimate
give the weak inverse by compact perturbation. On a dense higher source
core, lower-order recovery gives the center bounds needed to complete the
seed jets. Source separation is used after passing the full-domain weak
identity to the completion.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

section FullDomain

variable {R a b S₀ ε : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
variable (hR : 0 < R) (hab : a < b)

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Compatible" => (joinedCompatibleSpace ε Ω S₀ hR hab)

variable (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
variable (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
variable (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
variable (hq : ContinuousOn c.q (Icc a b))

local notation "BaseForm" =>
  (joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S₀) hR hab α v c hv hden hP hb hq)

/-- Section 5.6. Complete the radial core on the compatible space, then use the full-domain form of
(5.40) in a compact perturbation argument at positive smoothing width.
-/
theorem exists_joinedCompatibleCompactInverse_of_basicB
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    (source : V →ₗ[ℝ] Src) (energy : V →ₗ[ℝ] Compatible)
    (hdense : DenseRange source) {Cbase : ℝ}
    (hbase : ∀ w, ‖energy w‖ ≤ Cbase * ‖source w‖)
    (hcore : ∀ w, BaseForm (energy w) = rhs (source w))
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {C : ℝ} (hC : 0 ≤ C)
    (hbasicB : ∀ f u, (BaseForm + rhs.comp K) u = rhs f → ‖u‖ ≤ C * ‖f‖) :
    ∃ H : Src →L[ℝ] Compatible, ‖H‖ ≤ C ∧
      (∀ f, (BaseForm + rhs.comp K) (H f) = rhs f) ∧
      (∀ f u, (BaseForm + rhs.comp K) u = rhs f → H f = u) := by
  let instCompleteSpaceGraphTrialSeedFrozenInverse : CompleteSpace Compatible :=
    (isClosed_joinedCompatibleSpace (ε := ε) (Ω := Ω) (S := S₀) hR hab).completeSpace_coe
  let G : Src →L[ℝ] Compatible := energy.extendOfNorm source
  have hGcore (w : V) : G (source w) = energy w :=
    LinearMap.extendOfNorm_eq hdense ⟨Cbase, hbase⟩ w
  have hG (f : Src) : BaseForm (G f) = rhs f := by
    refine hdense.induction_on (p := fun g ↦ BaseForm (G g) = rhs g) f
      (isClosed_eq ((BaseForm).continuous.comp G.continuous) rhs.continuous) ?_
    intro w
    rw [hGcore]
    exact hcore w
  have hbound (g : Src) : ‖G g‖ ≤ C * ‖g + K (G g)‖ := by
    apply hbasicB (g + K (G g)) (G g)
    change BaseForm (G g) + rhs (K (G g)) = rhs (g + K (G g))
    rw [hG, map_add]
  obtain ⟨J, hJ, hnorm⟩ :=
    exists_compactRegularizedSourceSolver_of_bound G K hcompact hbound
  let H := G.comp J
  have hweak (f : Src) : (BaseForm + rhs.comp K) (H f) = rhs f := by
    change BaseForm (G (J f)) + rhs (K (G (J f))) = rhs f
    rw [hG, ← map_add, hJ]
  refine ⟨H, H.opNorm_le_bound hC hnorm, hweak, ?_⟩
  intro f u hu
  apply sub_eq_zero.mp
  have he : (BaseForm + rhs.comp K) (H f - u) = rhs 0 := by
    rw [map_sub, hweak, hu, sub_self, map_zero]
  have hz := hbasicB 0 (H f - u) he
  rwa [norm_zero, mul_zero, norm_le_zero_iff] at hz

section Higher

variable {S I T Q V : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

local notation "Slots" => SeedJoinedSlots E μ

/-- Sections 5.6 and 6.1. For each member in the small parameter interval, complete the recovered
jets of a dense source core. `hbasicB` is the full-domain low estimate after comparison with the
native energy norm. The estimate for the frozen operator applies on the compatible derivative graph.
-/
theorem exists_seedJoinedFrozenInverse_of_fullDomain
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p)
    {ε₀ : ℝ} (_hε : ε ∈ Ioo 0 ε₀)
    (P : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    (toSource : Q →L[ℝ] Src)
    (hsep : Function.Injective (rhs.comp toSource))
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots) (energy : V →ₗ[ℝ] Compatible)
    (hdense : DenseRange source)
    (hread : ∀ w, forget (jet w) = (energy w : Energy))
    (htest : ∀ w k, tests k (jet w) = 0)
    (hcore : ∀ w, (BaseForm + P) (energy w) = rhs (toSource (source w)))
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + P) ⟨forget u, hu⟩ = rhs (toSource (A u)))
    {C M : ℝ} (hC : 0 ≤ C) (hM₀ : 0 ≤ M) (N : Energy → ℝ)
    (hM : ∀ z, N z ≤ M * ‖z‖)
    (hbasicB : ∀ f u, (BaseForm + P) u = rhs f → ‖u‖ ≤ C * ‖f‖) :
    ∃ Gi : Q →L[ℝ] Slots,
      ‖Gi‖ ≤ seedJoinedRecoveryConstant order C₀ C₁ ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ Compatible) ∧
      (∀ y k, tests k (Gi y) = 0) ∧
      (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤
        seedJoinedRecoveryConstant order C₀ C₁ * ‖y‖) ∧
      (∀ y, N (forget (Gi y)) ≤ (M * (C * ‖toSource‖)) * ‖y‖) ∧
      (∀ u, forget u ∈ Compatible → (∀ k, tests k u = 0) →
        N (forget u) ≤ (M * (C * ‖toSource‖)) * ‖A u‖) := by
  let D := seedJoinedRecoveryConstant order C₀ C₁
  have hcenter (i : I) (w : V) :
      seedJoinedCenterNorm weight i (jet w) ≤ D * ‖source w‖ :=
    seedJoinedCenterNorm_le_of_lower_recovery weight order hC₀ hC₁
      (norm_nonneg _) i (jet w) (hrec i w)
  have hnorm (w : V) : ‖jet w‖ ≤ D * ‖source w‖ :=
    (norm_le_seedJoinedCenterNorm_of_ref weight ref href _).trans (hcenter ref w)
  let Gi : Q →L[ℝ] Slots := jet.extendOfNorm source
  have hGi (w : V) : Gi (source w) = jet w :=
    LinearMap.extendOfNorm_eq hdense ⟨D, hnorm⟩ w
  have hGdir (y : Q) : forget (Gi y) ∈ Compatible := by
    refine hdense.induction_on (p := fun z ↦ forget (Gi z) ∈ Compatible) y
      ((isClosed_joinedCompatibleSpace (ε := ε) (Ω := Ω) (S := S₀) hR hab).preimage
        (forget.continuous.comp Gi.continuous)) ?_
    intro w
    rw [hGi, hread]
    exact (energy w).property
  have hGtest (y : Q) (k : T) : tests k (Gi y) = 0 := by
    refine hdense.induction_on (p := fun z ↦ tests k (Gi z) = 0) y
      (isClosed_eq ((tests k).continuous.comp Gi.continuous) continuous_const) ?_
    intro w
    rw [hGi]
    exact htest w k
  let low : Q →L[ℝ] Compatible := (forget.comp Gi).codRestrict Compatible hGdir
  have hweak (y : Q) : (BaseForm + P) (low y) = rhs (toSource y) := by
    refine hdense.induction_on (p := fun z ↦ (BaseForm + P) (low z) = rhs (toSource z)) y
      (isClosed_eq ((BaseForm + P).continuous.comp low.continuous)
        (rhs.continuous.comp toSource.continuous)) ?_
    intro w
    have he : low (source w) = energy w := by
      apply Subtype.ext
      change forget (Gi (source w)) = (energy w : Energy)
      rw [hGi]
      exact hread w
    rw [he]
    exact hcore w
  have hlow (y : Q) (u : Compatible) (hu : (BaseForm + P) u = rhs (toSource y)) :
      N (u : Energy) ≤ (M * (C * ‖toSource‖)) * ‖y‖ := by
    calc
      N (u : Energy) ≤ M * ‖u‖ := hM _
      _ ≤ M * (C * ‖toSource y‖) :=
        mul_le_mul_of_nonneg_left (hbasicB (toSource y) u hu) hM₀
      _ ≤ M * (C * (‖toSource‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (toSource.le_opNorm y) hC) hM₀
      _ = (M * (C * ‖toSource‖)) * ‖y‖ := by simp only [mul_assoc]
  refine ⟨Gi, Gi.opNorm_le_bound (seedJoinedRecoveryConstant_nonneg order hC₀ hC₁)
    (LinearMap.norm_extendOfNorm_apply_le hdense D hnorm), ?_, hGdir, hGtest, ?_, ?_, ?_⟩
  · intro y
    apply hsep
    change rhs (toSource (A (Gi y))) = rhs (toSource y)
    exact (hOp (Gi y) (hGdir y) (hGtest y)).symm.trans (hweak y)
  · intro i y
    have hc : Continuous (seedJoinedCenterNorm weight i) :=
      continuous_finsetSum _ fun j _ ↦ ((weight i j).continuous.comp
        (PiLp.proj (𝕜 := ℝ) 2 _ j).continuous).norm
    refine hdense.induction_on
      (p := fun z ↦ seedJoinedCenterNorm weight i (Gi z) ≤ D * ‖z‖) y
      (isClosed_le (hc.comp Gi.continuous) (continuous_const.mul continuous_norm)) ?_
    intro w
    rw [hGi]
    exact hcenter i w
  · intro y
    exact hlow y (low y) (hweak y)
  · intro u hu ht
    exact hlow (A u) ⟨forget u, hu⟩ (hOp u hu ht)

end Higher

end FullDomain

end NLW

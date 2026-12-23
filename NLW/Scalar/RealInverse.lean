module

public import NLW.Scalar.HermitianSubspace
public import NLW.Scalar.WeightedDual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-! # Real structure of a selected inverse

Averaging a solution map with its conjugate preserves the right-inverse equation
and the norm bound. In weighted Hilbert coordinates it also preserves the
closed range of the adjoint tests. For joint Fourier coordinates the fixed
points are the Hermitian subspaces.
-/

public section

open scoped RealInnerProductSpace ComplexConjugate

namespace NLW

section Normed

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Average an inverse with the map obtained by reflecting its input and output. -/
noncomputable def symmetrizedInverse (Jf : E →ₗᵢ[ℝ] E) (Ju : H →ₗᵢ[ℝ] H)
    (S : E →L[ℝ] H) : E →L[ℝ] H :=
  (1 / 2 : ℝ) • (S + Ju.toContinuousLinearMap.comp (S.comp Jf.toContinuousLinearMap))

/-- The symmetrized inverse is the pointwise arithmetic mean of the two solutions. -/
theorem symmetrizedInverse_apply (Jf : E →ₗᵢ[ℝ] E) (Ju : H →ₗᵢ[ℝ] H)
    (S : E →L[ℝ] H) (f : E) :
    symmetrizedInverse Jf Ju S f = (1 / 2 : ℝ) • (S f + Ju (S (Jf f))) := by
  unfold symmetrizedInverse
  rfl

/-- When both reflections are involutions, the symmetrized inverse intertwines them. -/
theorem symmetrizedInverse_commutes {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hf : Function.Involutive Jf) (hu : Function.Involutive Ju) (S : E →L[ℝ] H) (f : E) :
    symmetrizedInverse Jf Ju S (Jf f) = Ju (symmetrizedInverse Jf Ju S f) := by
  rw [symmetrizedInverse_apply, symmetrizedInverse_apply, map_smul, map_add,
    hf f, hu (S (Jf f)), add_comm (S (Jf f))]

private theorem half_smul_add_self {V : Type*} [AddCommMonoid V] [Module ℝ V] (x : V) :
    (1 / 2 : ℝ) • (x + x) = x := by
  rw [← two_smul ℝ x, smul_smul]
  norm_num

private theorem norm_half_smul_add_le {x y : H} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ≤ b := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := (norm_add_le x y).trans (add_le_add hx hy)
  linarith only [h]

private theorem norm_restrict_le (S : E →L[ℝ] H) {p : Submodule ℝ E} {q : Submodule ℝ H}
    (hS : Set.MapsTo S p q) : ‖S.restrict hS‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun f ↦ ?_
  exact S.le_opNorm (f : E)

/-- Symmetrization does not increase the operator norm. -/
theorem norm_symmetrizedInverse_le (Jf : E →ₗᵢ[ℝ] E) (Ju : H →ₗᵢ[ℝ] H)
    (S : E →L[ℝ] H) : ‖symmetrizedInverse Jf Ju S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun f ↦ ?_
  rw [symmetrizedInverse_apply]
  refine norm_half_smul_add_le (S.le_opNorm f) ?_
  simpa only [Ju.norm_map, Jf.norm_map] using S.le_opNorm (Jf f)

/-- Symmetrization also preserves a bound measured after applying linear weights,
provided each induced weighted norm is invariant under its reflection. -/
theorem norm_weight_symmetrizedInverse_le
    {F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Jf : E →ₗᵢ[ℝ] E) (Ju : H →ₗᵢ[ℝ] H) (S : E →L[ℝ] H)
    (Wf : E →ₗ[ℝ] F) (Wu : H →ₗ[ℝ] U) {C : ℝ}
    (hf : ∀ f, ‖Wf (Jf f)‖ = ‖Wf f‖) (hu : ∀ u, ‖Wu (Ju u)‖ = ‖Wu u‖)
    (hS : ∀ f, ‖Wu (S f)‖ ≤ C * ‖Wf f‖) (f : E) :
    ‖Wu (symmetrizedInverse Jf Ju S f)‖ ≤ C * ‖Wf f‖ := by
  rw [symmetrizedInverse_apply, map_smul, map_add]
  refine norm_half_smul_add_le (hS f) ?_
  rw [hu, ← hf f]
  exact hS (Jf f)

/-- The symmetrized map remains a right inverse of an equation operator that intertwines
the two reflections. The equation operator need only be linear. -/
theorem symmetrizedInverse_rightInverse
    {Jf : E →ₗᵢ[ℝ] E} (hf : Function.Involutive Jf) {Ju : H →ₗᵢ[ℝ] H}
    (P : H →ₗ[ℝ] E) (S : E →L[ℝ] H)
    (hP : ∀ u, P (Ju u) = Jf (P u)) (hS : Function.RightInverse S P) :
    Function.RightInverse (symmetrizedInverse Jf Ju S) P := by
  intro f
  rw [symmetrizedInverse_apply, map_smul, map_add, hP, hS, hS, hf f, half_smul_add_self]

end Normed

section Hilbert

variable {T E H : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inner_reflected_solution
    {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hu : Function.Involutive Ju)
    (A : T →ₗ[ℝ] H) (B : T →ₗ[ℝ] E) (τ : T → T) (S : E →L[ℝ] H)
    (hA : ∀ t, A (τ t) = Ju (A t)) (hB : ∀ t, B (τ t) = Jf (B t))
    (hS : ∀ t f, ⟪A t, S f⟫ = ⟪B t, f⟫) (t : T) (f : E) :
    ⟪A t, Ju (S (Jf f))⟫ = ⟪B t, f⟫ := by
  calc
    ⟪A t, Ju (S (Jf f))⟫ = ⟪Ju (A (τ t)), Ju (S (Jf f))⟫ := by
      rw [hA, hu]
    _ = ⟪A (τ t), S (Jf f)⟫ := Ju.inner_map_map _ _
    _ = ⟪B (τ t), Jf f⟫ := hS (τ t) (Jf f)
    _ = ⟪B t, f⟫ := by rw [hB, Jf.inner_map_map]

/-- The weak Hilbert equation is preserved by symmetrization if the adjoint and source
tests transform together under reflection of the test. -/
theorem inner_symmetrizedInverse_eq
    {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hu : Function.Involutive Ju)
    (A : T →ₗ[ℝ] H) (B : T →ₗ[ℝ] E) (τ : T → T) (S : E →L[ℝ] H)
    (hA : ∀ t, A (τ t) = Ju (A t)) (hB : ∀ t, B (τ t) = Jf (B t))
    (hS : ∀ t f, ⟪A t, S f⟫ = ⟪B t, f⟫) (t : T) (f : E) :
    ⟪A t, symmetrizedInverse Jf Ju S f⟫ = ⟪B t, f⟫ := by
  rw [symmetrizedInverse_apply, real_inner_smul_right, inner_add_right, hS,
    inner_reflected_solution hu A B τ S hA hB hS, ← smul_eq_mul, half_smul_add_self]

private theorem reflection_mem_closed_test_range (Ju : H →ₗᵢ[ℝ] H)
    (A : T →ₗ[ℝ] H) (τ : T → T) (hA : ∀ t, A (τ t) = Ju (A t)) {u : H}
    (hu : u ∈ (LinearMap.range A).topologicalClosure) :
    Ju u ∈ (LinearMap.range A).topologicalClosure := by
  change Ju u ∈ closure (LinearMap.range A : Set H)
  apply closure_minimal _ (isClosed_closure.preimage Ju.continuous) hu
  rintro _ ⟨t, rfl⟩
  change Ju (A t) ∈ closure (LinearMap.range A : Set H)
  rw [← hA]
  exact subset_closure (LinearMap.mem_range_self A (τ t))

/-- A Hilbert solution selected in the closed adjoint-test range equals its
symmetrization. The weak equation and the range condition determine each value. -/
theorem symmetrizedInverse_eq_of_mem_closed_test_range
    {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hu : Function.Involutive Ju)
    (A : T →ₗ[ℝ] H) (B : T →ₗ[ℝ] E) (τ : T → T) (S : E →L[ℝ] H)
    (hA : ∀ t, A (τ t) = Ju (A t)) (hB : ∀ t, B (τ t) = Jf (B t))
    (hRange : ∀ f, S f ∈ (LinearMap.range A).topologicalClosure)
    (hS : ∀ t f, ⟪A t, S f⟫ = ⟪B t, f⟫) :
    symmetrizedInverse Jf Ju S = S := by
  have hSymRange (f : E) :
      symmetrizedInverse Jf Ju S f ∈ (LinearMap.range A).topologicalClosure := by
    rw [symmetrizedInverse_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hRange f)
      (reflection_mem_closed_test_range Ju A τ hA (hRange (Jf f))))
  ext f
  exact eq_of_inner_eq_on_range A (hSymRange f) (hRange f) fun t ↦
    (inner_symmetrizedInverse_eq hu A B τ S hA hB hS t f).trans (hS t f).symm

/-- The weighted Hilbert inverse supplied by duality commutes with the reflections
when the weighted adjoint and reciprocal source tests intertwine them. It retains
the adjoint-test range and the original operator-norm and pointwise weighted bounds. -/
theorem exists_weightedDualInverse_commuting [CompleteSpace H]
    {DP : Submodule ℝ H} {Dw : Submodule ℝ E}
    (P : T →ₗ[ℝ] DP) (w : T →ₗ[ℝ] Dw) (A : DP →ₗ[ℝ] H) (B : Dw →ₗ[ℝ] E)
    {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hf : Function.Involutive Jf) (hu : Function.Involutive Ju) (τ : T → T)
    (hA : ∀ t, A (P (τ t)) = Ju (A (P t))) (hB : ∀ t, B (w (τ t)) = Jf (B (w t)))
    {C : ℝ} (hC : 0 ≤ C) (hEstimate : ∀ t, ‖B (w t)‖ ≤ C * ‖A (P t)‖) :
    ∃ S : E →L[ℝ] H, ‖S‖ ≤ C ∧
      (∀ f, ‖S f‖ ≤ C * ‖f‖) ∧
      (∀ f, S f ∈ (LinearMap.range (A.comp P)).topologicalClosure) ∧
      (∀ t f, ⟪A (P t), S f⟫ = ⟪B (w t), f⟫) ∧
      ∀ f, S (Jf f) = Ju (S f) := by
  obtain ⟨S, ⟨hNorm, hRange, hTest⟩, _⟩ :=
    existsUnique_weightedDualInverse P w A B hC hEstimate
  have hSym := symmetrizedInverse_eq_of_mem_closed_test_range hu (A.comp P) (B.comp w)
    τ S hA hB hRange hTest
  have hComm := symmetrizedInverse_commutes hf hu S
  rw [hSym] at hComm
  exact ⟨S, hNorm, fun f ↦ (S.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg f)), hRange, hTest, hComm⟩

/-- If the forward weights intertwine the raw and weighted reflections, decoding
the weighted Hilbert inverse gives a commuting linear solution on raw sources,
with the weak equation and the same weighted bound. -/
theorem exists_weightedDualSolution_commuting [CompleteSpace H]
    {DP Du : Submodule ℝ H} {Dw Df : Submodule ℝ E}
    (P : T →ₗ[ℝ] DP) (w : T →ₗ[ℝ] Dw) (A : DP →ₗ[ℝ] H) (B : Dw →ₗ[ℝ] E)
    (Wu : Du →ₗ[ℝ] H) (Wf : Df →ₗ[ℝ] E)
    (hDense : Dense (DP : Set H)) (hSurj : Function.Surjective Wu)
    (hOutput : ∀ (p : DP) (u : Du), ⟪A p, Wu u⟫ = ⟪(p : H), (u : H)⟫)
    (hSource : ∀ (q : Dw) (f : Df), ⟪B q, Wf f⟫ = ⟪(q : E), (f : E)⟫)
    {Jf : E →ₗᵢ[ℝ] E} {Ju : H →ₗᵢ[ℝ] H}
    (hf : Function.Involutive Jf) (hu : Function.Involutive Ju) (τ : T → T)
    (hA : ∀ t, A (P (τ t)) = Ju (A (P t))) (hB : ∀ t, B (w (τ t)) = Jf (B (w t)))
    (jf : Df →ₗ[ℝ] Df) (ju : Du →ₗ[ℝ] Du)
    (hWf : ∀ f, Wf (jf f) = Jf (Wf f)) (hWu : ∀ u, Wu (ju u) = Ju (Wu u))
    {C : ℝ} (hC : 0 ≤ C) (hEstimate : ∀ t, ‖B (w t)‖ ≤ C * ‖A (P t)‖) :
    ∃ S : Df →ₗ[ℝ] Du,
      (∀ f, ‖Wu (S f)‖ ≤ C * ‖Wf f‖) ∧
      (∀ f, Wu (S f) ∈ (LinearMap.range (A.comp P)).topologicalClosure) ∧
      (∀ t f, ⟪(P t : H), (S f : H)⟫ = ⟪(w t : E), (f : E)⟫) ∧
      ∀ f, S (jf f) = ju (S f) := by
  obtain ⟨V, _, hNorm, hRange, hTest, hComm⟩ :=
    exists_weightedDualInverse_commuting P w A B hf hu τ hA hB hC hEstimate
  have hInj := injective_of_reciprocal_inner Wu A hDense hOutput
  let e := LinearEquiv.ofBijective Wu ⟨hInj, hSurj⟩
  let S := e.symm.toLinearMap.comp (V.toLinearMap.comp Wf)
  have hWeight (f : Df) : Wu (S f) = V (Wf f) := e.apply_symm_apply (V (Wf f))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [hWeight]
    exact hNorm (Wf f)
  · intro f
    rw [hWeight]
    exact hRange (Wf f)
  · intro t f
    rw [← hOutput, hWeight, hTest, hSource]
  · intro f
    apply hInj
    rw [hWu, hWeight, hWeight, hWf, hComm]

end Hilbert

section Joint

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Joint frequency reflection followed by conjugation is an involution on L² classes. -/
theorem jointConjReflection_involutive (μ : Measure X) :
    Function.Involutive (jointConjReflection μ) := by
  intro u
  apply Lp.ext
  have h := (measurePreserving_joint_frequency_neg μ).quasiMeasurePreserving.ae
    (coeFn_jointConjReflection_ae u)
  filter_upwards [coeFn_jointConjReflection_ae (jointConjReflection μ u), h] with z hz hneg
  rw [hz, hneg, neg_neg, Complex.conj_conj]

/-- A commuting map between joint Fourier spaces sends Hermitian data to Hermitian output. -/
theorem mapsTo_jointHermitianSubspace
    (S : Lp ℂ 2 (μ.prod (volume : Measure Space)) →L[ℝ] Lp ℂ 2 (ν.prod (volume : Measure Space)))
    (hS : ∀ f, S (jointConjReflection μ f) = jointConjReflection ν (S f)) :
    Set.MapsTo S (jointHermitianSubspace μ) (jointHermitianSubspace ν) := by
  intro f hf
  have hfix : jointConjReflection μ f = f :=
    (jointConjReflection_eq_self_iff f).mpr ((mem_jointHermitianSubspace_iff f).mp hf)
  exact (mem_jointHermitianSubspace_iff (S f)).mpr
    ((jointConjReflection_eq_self_iff (S f)).mp ((hS f).symm.trans (congrArg S hfix)))

/-- Symmetrization restricts an arbitrary selected map to a continuous real linear map
from the Hermitian data subspace to the Hermitian solution subspace. -/
noncomputable def jointHermitianSymmetrizedInverse
    (S : Lp ℂ 2 (μ.prod (volume : Measure Space)) →L[ℝ] Lp ℂ 2 (ν.prod (volume : Measure Space))) :
    jointHermitianSubspace μ →L[ℝ] jointHermitianSubspace ν :=
  (symmetrizedInverse (jointConjReflection μ) (jointConjReflection ν) S).restrict
    (mapsTo_jointHermitianSubspace _
      (symmetrizedInverse_commutes (jointConjReflection_involutive μ)
        (jointConjReflection_involutive ν) S))

/-- After coercion to the ambient L² space, the restricted map is the symmetrized map. -/
theorem coe_jointHermitianSymmetrizedInverse_apply
    (S : Lp ℂ 2 (μ.prod (volume : Measure Space)) →L[ℝ] Lp ℂ 2 (ν.prod (volume : Measure Space)))
    (f : jointHermitianSubspace μ) :
    (jointHermitianSymmetrizedInverse S f : Lp ℂ 2 (ν.prod volume)) =
      symmetrizedInverse (jointConjReflection μ) (jointConjReflection ν) S f := by
  unfold jointHermitianSymmetrizedInverse
  rfl

/-- The inverse on the Hermitian subspaces retains the ambient norm bound. -/
theorem norm_jointHermitianSymmetrizedInverse_le
    (S : Lp ℂ 2 (μ.prod (volume : Measure Space)) →L[ℝ] Lp ℂ 2 (ν.prod (volume : Measure Space))) :
    ‖jointHermitianSymmetrizedInverse S‖ ≤ ‖S‖ := by
  unfold jointHermitianSymmetrizedInverse
  exact (norm_restrict_le (symmetrizedInverse (jointConjReflection μ) (jointConjReflection ν) S)
    _).trans (norm_symmetrizedInverse_le (jointConjReflection μ) (jointConjReflection ν) S)

/-- Restricting the symmetrized inverse to the Hermitian subspaces still solves
the original equation on Hermitian data. -/
theorem jointHermitianSymmetrizedInverse_rightInverse
    (P : Lp ℂ 2 (ν.prod (volume : Measure Space)) →ₗ[ℝ] Lp ℂ 2 (μ.prod (volume : Measure Space)))
    (S : Lp ℂ 2 (μ.prod (volume : Measure Space)) →L[ℝ] Lp ℂ 2 (ν.prod (volume : Measure Space)))
    (hP : ∀ u, P (jointConjReflection ν u) = jointConjReflection μ (P u))
    (hS : Function.RightInverse S P) (f : jointHermitianSubspace μ) :
    P (jointHermitianSymmetrizedInverse S f) = (f : Lp ℂ 2 (μ.prod volume)) := by
  rw [coe_jointHermitianSymmetrizedInverse_apply]
  exact symmetrizedInverse_rightInverse (jointConjReflection_involutive μ) P S hP hS f

end Joint

end NLW

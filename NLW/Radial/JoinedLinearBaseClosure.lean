module

public import NLW.Radial.BallEllipticCalculus
public import NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation of smooth functions with all derivatives on compact sets

Section 5.6. The density of finite modal sums is needed with all derivatives. The file defines the
closure of a space of smooth functions for the uniform convergence of all derivatives on compact
sets, and the linear maps which are bounded for these norms: multiplications, vector fields and
changes of variables. Such a map which sends a space into a second one sends the closure of the
first into the closure of the second.
-/

public section

open Set
open scoped ContDiff

namespace NLW

variable {E E' E'' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

section Bounds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of a smooth function are bounded on a compact set. -/
theorem exists_joinedLinearBase_jet_bound {g : E → F} (hg : ContDiff ℝ ∞ g) {K : Set E}
    (hK : IsCompact K) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, BallPointJetLe n g x M := by
  have h (i : ℕ) : ∃ M : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ M :=
    hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using h
  refine ⟨∑ i ∈ Finset.range (n + 1), |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x hx i hi => ?_⟩
  exact ((hM i x hx).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

end Bounds

/-- The closure of a space of smooth functions for the uniform convergence of all derivatives
on compact sets. -/
@[expose] def joinedLinearBaseClosure (S : Submodule ℝ (joinedSmoothAlgebra E)) :
    Submodule ℝ (joinedSmoothAlgebra E) where
  carrier := {f | ∀ K : Set E, IsCompact K → ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ s ∈ S, ∀ x ∈ K,
    BallPointJetLe n (fun y => (f : E → ℝ) y - (s : E → ℝ) y) x δ}
  add_mem' {f g} hf hg K hK n δ hδ := by
    obtain ⟨s, hs, h⟩ := hf K hK n (δ / 2) (half_pos hδ)
    obtain ⟨t, ht, h'⟩ := hg K hK n (δ / 2) (half_pos hδ)
    refine ⟨s + t, S.add_mem hs ht, fun x hx => ?_⟩
    have h₁ := (h x hx).add
      ((joinedSmoothAlgebra_contDiff f).sub (joinedSmoothAlgebra_contDiff s))
      ((joinedSmoothAlgebra_contDiff g).sub (joinedSmoothAlgebra_contDiff t)) (h' x hx)
    rw [add_halves] at h₁
    convert h₁ using 2 with y
    exact add_sub_add_comm _ _ _ _
  zero_mem' K _ n δ hδ := by
    refine ⟨0, S.zero_mem, fun x _ => ?_⟩
    have h := (BallPointJetLe.const n x (0 : ℝ)).mono le_rfl (norm_zero.trans_le hδ.le)
    convert h using 2 with y
    exact sub_self _
  smul_mem' c f hf K hK n δ hδ := by
    obtain ⟨s, hs, h⟩ := hf K hK n (δ / (|c| + 1)) (by positivity)
    refine ⟨c • s, S.smul_mem c hs, fun x hx => ?_⟩
    have h₁ := (h x hx).clm
      ((joinedSmoothAlgebra_contDiff f).sub (joinedSmoothAlgebra_contDiff s))
      (c • ContinuousLinearMap.id ℝ ℝ)
    have h₂ : ‖c • ContinuousLinearMap.id ℝ ℝ‖ * (δ / (|c| + 1)) ≤ δ := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
    have h₃ := h₁.mono le_rfl h₂
    convert h₃ using 2 with y
    exact (mul_sub c _ _).symm

section Closure

variable {S S' : Submodule ℝ (joinedSmoothAlgebra E)}

theorem mem_joinedLinearBaseClosure {f : joinedSmoothAlgebra E} : f ∈ joinedLinearBaseClosure S ↔
    ∀ K : Set E, IsCompact K → ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ s ∈ S, ∀ x ∈ K,
      BallPointJetLe n (fun y => (f : E → ℝ) y - (s : E → ℝ) y) x δ := Iff.rfl

theorem le_joinedLinearBaseClosure (S : Submodule ℝ (joinedSmoothAlgebra E)) :
    S ≤ joinedLinearBaseClosure S := fun f hf K _ n δ hδ => by
  refine ⟨f, hf, fun x _ => ?_⟩
  have h := (BallPointJetLe.const n x (0 : ℝ)).mono le_rfl (norm_zero.trans_le hδ.le)
  convert h using 2 with y
  exact sub_self _

/-- The closure is closed. -/
theorem joinedLinearBaseClosure_le (h : S' ≤ joinedLinearBaseClosure S) :
    joinedLinearBaseClosure S' ≤ joinedLinearBaseClosure S := fun f hf K hK n δ hδ => by
  obtain ⟨s, hs, h₁⟩ := hf K hK n (δ / 2) (half_pos hδ)
  obtain ⟨t, ht, h₂⟩ := h hs K hK n (δ / 2) (half_pos hδ)
  refine ⟨t, ht, fun x hx => ?_⟩
  have h₃ := (h₁ x hx).add
    ((joinedSmoothAlgebra_contDiff f).sub (joinedSmoothAlgebra_contDiff s))
    ((joinedSmoothAlgebra_contDiff s).sub (joinedSmoothAlgebra_contDiff t)) (h₂ x hx)
  rw [add_halves] at h₃
  convert h₃ using 2 with y
  exact (sub_add_sub_cancel _ _ _).symm

theorem joinedLinearBaseClosure_mono (h : S' ≤ S) :
    joinedLinearBaseClosure S' ≤ joinedLinearBaseClosure S :=
  joinedLinearBaseClosure_le (h.trans (le_joinedLinearBaseClosure S))

end Closure

/-- A linear map between smooth functions which is bounded for the derivatives on compact
sets. -/
@[expose] def JoinedLinearBaseContinuous
    (T : joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E') : Prop :=
  ∀ K' : Set E', IsCompact K' → ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (f : joinedSmoothAlgebra E) (Λ : ℝ), 0 ≤ Λ →
      (∀ x ∈ K, BallPointJetLe m (f : E → ℝ) x Λ) →
        ∀ y ∈ K', BallPointJetLe n (T f : E' → ℝ) y (C * Λ)

/-- A linear map from smooth functions to a normed space which is bounded for the derivatives
on a compact set. -/
@[expose] def JoinedLinearBaseBounded (T : joinedSmoothAlgebra E →ₗ[ℝ] W) : Prop :=
  ∃ K : Set E, IsCompact K ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (f : joinedSmoothAlgebra E) (Λ : ℝ), 0 ≤ Λ →
      (∀ x ∈ K, BallPointJetLe m (f : E → ℝ) x Λ) → ‖T f‖ ≤ C * Λ

namespace JoinedLinearBaseContinuous

variable {T T' : joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E'}

theorem id : JoinedLinearBaseContinuous (LinearMap.id : joinedSmoothAlgebra E →ₗ[ℝ] _) :=
  fun K hK n => ⟨K, hK, n, 1, zero_le_one, fun f Λ _ h y hy => by
    rw [one_mul]
    exact h y hy⟩

theorem comp {U : joinedSmoothAlgebra E' →ₗ[ℝ] joinedSmoothAlgebra E''}
    (hU : JoinedLinearBaseContinuous U) (hT : JoinedLinearBaseContinuous T) :
    JoinedLinearBaseContinuous (U ∘ₗ T) := fun K'' hK'' n => by
  obtain ⟨K', hK', m', C', hC', h'⟩ := hU K'' hK'' n
  obtain ⟨K, hK, m, C, hC, h⟩ := hT K' hK' m'
  refine ⟨K, hK, m, C' * C, mul_nonneg hC' hC, fun f Λ hΛ hf y hy => ?_⟩
  rw [mul_assoc]
  exact h' (T f) (C * Λ) (mul_nonneg hC hΛ) (h f Λ hΛ hf) y hy

theorem add (hT : JoinedLinearBaseContinuous T) (hT' : JoinedLinearBaseContinuous T') :
    JoinedLinearBaseContinuous (T + T') := fun K' hK' n => by
  obtain ⟨K₁, hK₁, m₁, C₁, hC₁, h₁⟩ := hT K' hK' n
  obtain ⟨K₂, hK₂, m₂, C₂, hC₂, h₂⟩ := hT' K' hK' n
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, max m₁ m₂, C₁ + C₂, add_nonneg hC₁ hC₂,
    fun f Λ hΛ hf y hy => ?_⟩
  have h₃ := h₁ f Λ hΛ (fun x hx => (hf x (Or.inl hx)).mono (le_max_left _ _) le_rfl) y hy
  have h₄ := h₂ f Λ hΛ (fun x hx => (hf x (Or.inr hx)).mono (le_max_right _ _) le_rfl) y hy
  rw [add_mul]
  exact h₃.add (joinedSmoothAlgebra_contDiff _) (joinedSmoothAlgebra_contDiff _) h₄

/-- A combination of a multiplication and a smooth change of variables. -/
theorem of_comp {c : E' → ℝ} {ψ : E' → E} (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ (f : joinedSmoothAlgebra E) y, (T f : E' → ℝ) y = c y * (f : E → ℝ) (ψ y)) :
    JoinedLinearBaseContinuous T := fun K' hK' n => by
  obtain ⟨A, hA, hcA⟩ := exists_joinedLinearBase_jet_bound hc hK' n
  obtain ⟨B, hB, hψB⟩ := exists_joinedLinearBase_jet_bound hψ hK' n
  refine ⟨ψ '' K', hK'.image hψ.continuous, n, 2 ^ n * (A * ((n.factorial : ℝ) * (1 + B) ^ n)),
    by positivity, fun f Λ hΛ hf y hy => ?_⟩
  have hf' := joinedSmoothAlgebra_contDiff f
  have h₁ : BallPointJetLe n (fun y => (f : E → ℝ) (ψ y)) y
      ((n.factorial : ℝ) * Λ * (1 + B) ^ n) := fun i hi => by
    have h₂ := norm_iteratedFDeriv_comp_le (n := i) hf' hψ (by simp) y
      (C := Λ) (D := 1 + B) (fun k hk => hf (ψ y) (mem_image_of_mem ψ hy) k (hk.trans hi))
      (fun k hk hki => ((hψB y hy k (hki.trans hi)).trans (by linarith)).trans
        (le_self_pow₀ (by linarith) (by omega)))
    refine h₂.trans ?_
    have h₃ : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    have h₄ : (1 + B) ^ i ≤ (1 + B) ^ n := pow_le_pow_right₀ (by linarith) hi
    gcongr
  have h₂ := (hcA y hy).mul hc (hf'.comp hψ) h₁
  have h₃ : (T f : E' → ℝ) = fun y => c y * (f : E → ℝ) (ψ y) := funext (h f)
  rw [h₃]
  refine h₂.mono le_rfl (le_of_eq ?_)
  ring

theorem mulLeft (g : joinedSmoothAlgebra E) :
    JoinedLinearBaseContinuous (LinearMap.mulLeft ℝ g) :=
  of_comp (joinedSmoothAlgebra_contDiff g) contDiff_id fun _ _ => rfl

theorem smul (c : ℝ) (hT : JoinedLinearBaseContinuous T) : JoinedLinearBaseContinuous (c • T) := by
  have h : JoinedLinearBaseContinuous (c • (LinearMap.id : joinedSmoothAlgebra E' →ₗ[ℝ] _)) :=
    of_comp (c := fun _ => c) contDiff_const contDiff_id fun _ _ => rfl
  exact h.comp hT

theorem zero : JoinedLinearBaseContinuous (0 : joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E')
    :=
  of_comp (c := fun _ => 0) (ψ := fun _ => 0) contDiff_const contDiff_const fun _ _ =>
    (zero_mul _).symm

theorem sub (hT : JoinedLinearBaseContinuous T) (hT' : JoinedLinearBaseContinuous T') :
    JoinedLinearBaseContinuous (T - T') := by
  have h : T - T' = T + (-1 : ℝ) • T' := LinearMap.ext fun f => by
    change T f - T' f = T f + (-1 : ℝ) • T' f
    module
  rw [h]
  exact hT.add (hT'.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) {T : ι → joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E'}
    (hT : ∀ i, JoinedLinearBaseContinuous (T i)) : JoinedLinearBaseContinuous (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i).add ih

/-- The derivative along a smooth vector field. -/
theorem of_fderiv {T : joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E} {X : E → E}
    (hX : ContDiff ℝ ∞ X)
    (h : ∀ (f : joinedSmoothAlgebra E) z, (T f : E → ℝ) z = fderiv ℝ (f : E → ℝ) z (X z)) :
    JoinedLinearBaseContinuous T := fun K hK n => by
  obtain ⟨B, hB, hXB⟩ := exists_joinedLinearBase_jet_bound hX hK n
  refine ⟨K, hK, n + 1, 2 ^ n * B, by positivity, fun f Λ hΛ hf y hy i hi => ?_⟩
  have hf' := joinedSmoothAlgebra_contDiff f
  have h₃ : (T f : E → ℝ) = fun z => fderiv ℝ (f : E → ℝ) z (X z) := funext (h f)
  rw [h₃]
  refine (norm_iteratedFDeriv_clm_apply (hf'.fderiv_right (m := ∞) (by simp)) hX y (n := i)
    (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Λ * B) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc, norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hf y hy (j + 1) (by omega))
        (hXB y hy (i - j) (by omega)) (norm_nonneg _) hΛ) (Nat.cast_nonneg _)
    _ = 2 ^ i * (Λ * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ 2 ^ n * (Λ * B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi)
      (mul_nonneg hΛ hB)
    _ = _ := by ring

theorem affineDerivation (v : E) (L : E →L[ℝ] E) :
    JoinedLinearBaseContinuous (joinedAffineDerivation v L).toLinearMap :=
  of_fderiv (contDiff_const.add L.contDiff) fun _ _ => rfl

/-- The words of bounded derivations are bounded. -/
theorem word {J : Type*} {D : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : ∀ j, JoinedLinearBaseContinuous (D j).toLinearMap) (b : List J) :
    JoinedLinearBaseContinuous (derivationWord D b) := by
  induction b with
  | nil => exact JoinedLinearBaseContinuous.id
  | cons j b ih => exact (hD j).comp ih

/-- Bounded maps carry closures to closures. -/
theorem map_mem (hT : JoinedLinearBaseContinuous T) {S : Submodule ℝ (joinedSmoothAlgebra E)}
    {S' : Submodule ℝ (joinedSmoothAlgebra E')} (h : ∀ s ∈ S, T s ∈ S') {f : joinedSmoothAlgebra E}
    (hf : f ∈ joinedLinearBaseClosure S) : T f ∈ joinedLinearBaseClosure S' :=
  fun K' hK' n δ hδ => by
    obtain ⟨K, hK, m, C, hC, h₁⟩ := hT K' hK' n
    obtain ⟨s, hs, h₂⟩ := hf K hK m (δ / (C + 1)) (by positivity)
    refine ⟨T s, h s hs, fun y hy => ?_⟩
    have h₃ := h₁ (f - s) (δ / (C + 1)) (by positivity) h₂ y hy
    rw [map_sub] at h₃
    refine h₃.mono le_rfl ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end JoinedLinearBaseContinuous

/-- The closure of a subalgebra is a module over it. -/
theorem mul_mem_joinedLinearBaseClosure {P : Subalgebra ℝ (joinedSmoothAlgebra E)}
    {a f : joinedSmoothAlgebra E} (ha : a ∈ P)
    (hf : f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P)) :
    a * f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) :=
  (JoinedLinearBaseContinuous.mulLeft a).map_mem (fun _ hs => P.mul_mem ha hs) hf

namespace JoinedLinearBaseBounded

theorem comp {U : joinedSmoothAlgebra E' →ₗ[ℝ] W} {T : joinedSmoothAlgebra E →ₗ[ℝ]
    joinedSmoothAlgebra E'}
    (hU : JoinedLinearBaseBounded U) (hT : JoinedLinearBaseContinuous T) :
    JoinedLinearBaseBounded (U ∘ₗ T) := by
  obtain ⟨K', hK', m', C', hC', h'⟩ := hU
  obtain ⟨K, hK, m, C, hC, h⟩ := hT K' hK' m'
  refine ⟨K, hK, m, C' * C, mul_nonneg hC' hC, fun f Λ hΛ hf => ?_⟩
  rw [mul_assoc]
  exact h' (T f) (C * Λ) (mul_nonneg hC hΛ) (h f Λ hΛ hf)

theorem add {T T' : joinedSmoothAlgebra E →ₗ[ℝ] W} (hT : JoinedLinearBaseBounded T)
    (hT' : JoinedLinearBaseBounded T') : JoinedLinearBaseBounded (T + T') := by
  obtain ⟨K₁, hK₁, m₁, C₁, hC₁, h₁⟩ := hT
  obtain ⟨K₂, hK₂, m₂, C₂, hC₂, h₂⟩ := hT'
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, max m₁ m₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun f Λ hΛ hf => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (h₁ f Λ hΛ fun x hx => (hf x (Or.inl hx)).mono (le_max_left _ _) le_rfl)
    (h₂ f Λ hΛ fun x hx => (hf x (Or.inr hx)).mono (le_max_right _ _) le_rfl))

/-- A bounded map carries the closure into the closed subspace generated by the images. -/
theorem map_mem {T : joinedSmoothAlgebra E →ₗ[ℝ] W} (hT : JoinedLinearBaseBounded T)
    {S : Submodule ℝ (joinedSmoothAlgebra E)} {R : Submodule ℝ W} (h : ∀ s ∈ S, T s ∈ R)
    {f : joinedSmoothAlgebra E} (hf : f ∈ joinedLinearBaseClosure S) :
    T f ∈ R.topologicalClosure := by
  obtain ⟨K, hK, m, C, hC, h₁⟩ := hT
  change T f ∈ closure (R : Set W)
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨s, hs, h₂⟩ := hf K hK m (δ / (C + 1)) (by positivity)
  refine ⟨T s, h s hs, ?_⟩
  have h₃ := h₁ (f - s) (δ / (C + 1)) (by positivity) h₂
  rw [dist_eq_norm, ← map_sub]
  refine h₃.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end JoinedLinearBaseBounded

end NLW

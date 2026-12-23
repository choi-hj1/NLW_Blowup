module

public import NLW.Radial.JoinedHighOrderCloseModel
public import NLW.Radial.SmallProductJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operators bounded by derivatives at each point of a compact set

Section 5.1. The qualitative bounds of the joined operators at fixed `ε` are proved at each point.
The derivatives of order at most `k` of a smooth function at a point are measured by `smallJet`. An
operator is tame of order `r` on a set `Q` when its derivatives of order at most `k` at a point `z ∈
Q` are bounded by a quantity `N (k + r) z`, uniformly in `z`. Multiplication by a smooth function is
tame of order zero on a compact set, and a field is tame of order one. The derivatives at a point
depend only on the germ of the function.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- The size of a smooth function at a point. -/
@[expose] noncomputable def joinedLinearPoint (z : E) : Seminorm ℝ (joinedSmoothAlgebra E) :=
  (normSeminorm ℝ ℝ).comp
    ((LinearMap.proj z : (E → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (joinedSmoothAlgebra E).val.toLinearMap)

theorem joinedLinearPoint_apply (z : E) (f : joinedSmoothAlgebra E) :
    joinedLinearPoint z f = |(f : E → ℝ) z| := rfl

theorem joinedLinearPoint_mul_le (z : E) (f g : joinedSmoothAlgebra E) :
    joinedLinearPoint z (f * g) ≤ joinedLinearPoint z f * joinedLinearPoint z g := (abs_mul _ _).le

section Germ

variable [FiniteDimensional ℝ E]

private theorem derivation_eq_zero (D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E))
    {u : joinedSmoothAlgebra E} {z : E} (h : ∀ᶠ y in 𝓝 z, (u : E → ℝ) y = 0) :
    (D u : E → ℝ) z = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : joinedSmoothAlgebra E := ⟨b, mem_joinedSmoothAlgebra b.contDiff⟩
  have h₀ : χ * u = 0 := Subtype.ext <| funext fun y => by
    change b y * (u : E → ℝ) y = 0
    by_cases hy : y ∈ Metric.ball z r
    · rw [hball y hy, mul_zero]
    · rw [b.zero_of_le_dist (not_lt.1 hy), zero_mul]
  have h₁ : (D (χ * u) : E → ℝ) z = 0 := by
    rw [h₀, map_zero]
    rfl
  rw [Derivation.leibniz] at h₁
  change b z * (D u : E → ℝ) z + (u : E → ℝ) z * (D χ : E → ℝ) z = 0 at h₁
  rwa [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_mul,
    h.self_of_nhds, zero_mul, add_zero] at h₁

/-- A derivation of the smooth functions is local. -/
theorem joinedLinearDerivation_congr
    (D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E))
    {f g : joinedSmoothAlgebra E} {z : E} (h : (f : E → ℝ) =ᶠ[𝓝 z] (g : E → ℝ)) :
    (D f : E → ℝ) =ᶠ[𝓝 z] (D g : E → ℝ) := by
  filter_upwards [eventually_eventually_nhds.2 h] with y hy
  have h₁ := derivation_eq_zero D (u := f - g) (hy.mono fun x hx => sub_eq_zero.2 hx)
  rw [map_sub] at h₁
  exact sub_eq_zero.1 h₁

/-- The derivatives at a point depend only on the germ. -/
theorem joinedLinearJet_congr
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (k : ℕ)
    {f g : joinedSmoothAlgebra E} {z : E} (h : (f : E → ℝ) =ᶠ[𝓝 z] (g : E → ℝ)) :
    smallJet (joinedLinearPoint z) D k f = smallJet (joinedLinearPoint z) D k g := by
  have h₀ : joinedLinearPoint z f = joinedLinearPoint z g := congrArg abs h.self_of_nhds
  induction k generalizing f g with
  | zero => exact h₀
  | succ k ih =>
    have h₁ (i : I) := joinedLinearDerivation_congr (D i) h
    exact congrArg₂ (· + ·) h₀ (sum_congr rfl fun i _ => ih (h₁ i) (congrArg abs (h₁ i).self_of_nhds))

end Germ

/-- The derivatives of a smooth function are bounded on a compact set. -/
theorem exists_joinedLinearJet_le {Q : Set E} (hQ : IsCompact Q)
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (k : ℕ)
    (a : joinedSmoothAlgebra E) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ z ∈ Q, smallJet (joinedLinearPoint z) D k a ≤ Λ := by
  have h₀ (a : joinedSmoothAlgebra E) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ z ∈ Q, joinedLinearPoint z a ≤ Λ := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
      (joinedSmoothAlgebra_contDiff a).continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  induction k generalizing a with
  | zero => exact h₀ a
  | succ k ih =>
    obtain ⟨Λ₀, hΛ₀, h⟩ := h₀ a
    choose Λ hΛ h' using fun i => ih (D i a)
    exact ⟨Λ₀ + ∑ i, Λ i, add_nonneg hΛ₀ (sum_nonneg fun i _ => hΛ i), fun z hz =>
      add_le_add (h z hz) (sum_le_sum fun i _ => h' i z hz)⟩

/-- The derivatives of order at most `k` of `T f` at the points `z` of `Q` are bounded by `N z f`,
uniformly in `z` and `f`. -/
@[expose] def JoinedLinearBoundAt {X : Type*} (Q : Set E)
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (k : ℕ) (N : E → X → ℝ)
    (T : X → joinedSmoothAlgebra E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ f, smallJet (joinedLinearPoint z) D k (T f) ≤ C * N z f

namespace JoinedLinearBoundAt

variable {X : Type*} {Q : Set E}
  {D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {N N' : E → X → ℝ}
  {k : ℕ} {T T' : X → joinedSmoothAlgebra E}

theorem of_le (h : JoinedLinearBoundAt Q D k N T)
    (hN : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ f, N z f ≤ C * N' z f) : JoinedLinearBoundAt Q D k N' T := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', hN⟩ := hN
  refine ⟨C * C', mul_nonneg hC hC', fun z hz f => (h z hz f).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hN z hz f) hC

theorem mono (h : JoinedLinearBoundAt Q D k N T) (hN : ∀ z f, N z f ≤ N' z f) :
    JoinedLinearBoundAt Q D k N' T :=
  h.of_le ⟨1, zero_le_one, fun z _ f => (hN z f).trans_eq (one_mul _).symm⟩

theorem subset {Q' : Set E} (h : JoinedLinearBoundAt Q D k N T) (hQ : Q' ⊆ Q) :
    JoinedLinearBoundAt Q' D k N T := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z hz => h z (hQ hz)⟩

theorem zero : JoinedLinearBoundAt Q D k N fun _ : X => (0 : joinedSmoothAlgebra E) :=
  ⟨0, le_rfl, fun z _ f => by rw [smallJet_zero, zero_mul]⟩

theorem add (h : JoinedLinearBoundAt Q D k N T) (h' : JoinedLinearBoundAt Q D k N T') :
    JoinedLinearBoundAt Q D k N fun f => T f + T' f := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  exact ⟨C + C', add_nonneg hC hC', fun z hz f => by
    rw [add_mul]
    exact (smallJet_add_le _ _ _ _ _).trans (add_le_add (h z hz f) (h' z hz f))⟩

theorem sum {ι : Type*} (s : Finset ι) {T : ι → X → joinedSmoothAlgebra E}
    (h : ∀ i ∈ s, JoinedLinearBoundAt Q D k N (T i)) :
    JoinedLinearBoundAt Q D k N fun f => ∑ i ∈ s, T i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem const_smul (c : ℝ) (h : JoinedLinearBoundAt Q D k N T) :
    JoinedLinearBoundAt Q D k N fun f => c • T f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun z hz f => by
    rw [smallJet_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz f) (abs_nonneg c)⟩

theorem neg (h : JoinedLinearBoundAt Q D k N T) : JoinedLinearBoundAt Q D k N fun f => -T f := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1)

theorem sub (h : JoinedLinearBoundAt Q D k N T) (h' : JoinedLinearBoundAt Q D k N T') :
    JoinedLinearBoundAt Q D k N fun f => T f - T' f := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul_left (hQ : IsCompact Q) (a : joinedSmoothAlgebra E) (h : JoinedLinearBoundAt Q D k N T) :
    JoinedLinearBoundAt Q D k N fun f => a * T f := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨Λ, hΛ, ha⟩ := exists_joinedLinearJet_le hQ D k a
  refine ⟨(1 + 2 * Fintype.card I) ^ k * (Λ * C), by positivity, fun z hz f => ?_⟩
  refine (smallJet_mul_le_of_bound (joinedLinearPoint_mul_le z) (ha z hz) _).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z hz f) hΛ) (by positivity)

theorem congr [FiniteDimensional ℝ E] (h : JoinedLinearBoundAt Q D k N T)
    (hT : ∀ z ∈ Q, ∀ f, (T' f : E → ℝ) =ᶠ[𝓝 z] (T f : E → ℝ)) : JoinedLinearBoundAt Q D k N T' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z hz f => (joinedLinearJet_congr D k (hT z hz f)).trans_le (h z hz f)⟩

theorem succ (h₀ : JoinedLinearBoundAt Q D 0 N T)
    (h : ∀ i, JoinedLinearBoundAt Q D k N fun f => D i (T f)) : JoinedLinearBoundAt Q D (k + 1) N T := by
  obtain ⟨C₀, hC₀, h₀⟩ := h₀
  choose C hC h using h
  refine ⟨C₀ + ∑ i, C i, add_nonneg hC₀ (sum_nonneg fun i _ => hC i), fun z hz f => ?_⟩
  rw [add_mul, sum_mul]
  exact add_le_add (h₀ z hz f) (sum_le_sum fun i _ => h i z hz f)

end JoinedLinearBoundAt

/-- An operator whose derivatives of order at most `k` at the points `z` of `Q` are bounded by
`N (k + r) z`. The constant depends on `k`. -/
@[expose] def JoinedLinearTame {X : Type*} (Q : Set E)
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (N : ℕ → E → X → ℝ)
    (r : ℕ) (T : X → joinedSmoothAlgebra E) : Prop :=
  ∀ k, JoinedLinearBoundAt Q D k (N (k + r)) T

namespace JoinedLinearTame

variable {X : Type*} {Q : Set E}
  {D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {N : ℕ → E → X → ℝ}
  {r r' : ℕ} {T T' : X → joinedSmoothAlgebra E}

theorem mono (h : JoinedLinearTame Q D N r T) (hN : ∀ k z f, N k z f ≤ N (k + 1) z f)
    (hr : r ≤ r') : JoinedLinearTame Q D N r' T := fun k => (h k).mono fun z f =>
  monotone_nat_of_le_succ (f := fun k => N k z f) (fun k => hN k z f) (by omega)

theorem subset {Q' : Set E} (h : JoinedLinearTame Q D N r T) (hQ : Q' ⊆ Q) :
    JoinedLinearTame Q' D N r T := fun k => (h k).subset hQ

theorem zero : JoinedLinearTame Q D N r fun _ : X => (0 : joinedSmoothAlgebra E) := fun _ => .zero

theorem add (h : JoinedLinearTame Q D N r T) (h' : JoinedLinearTame Q D N r T') :
    JoinedLinearTame Q D N r fun f => T f + T' f := fun k => (h k).add (h' k)

theorem sum {ι : Type*} (s : Finset ι) {T : ι → X → joinedSmoothAlgebra E}
    (h : ∀ i ∈ s, JoinedLinearTame Q D N r (T i)) :
    JoinedLinearTame Q D N r fun f => ∑ i ∈ s, T i f := fun k => .sum s fun i hi => h i hi k

theorem const_smul (c : ℝ) (h : JoinedLinearTame Q D N r T) :
    JoinedLinearTame Q D N r fun f => c • T f := fun k => (h k).const_smul c

theorem neg (h : JoinedLinearTame Q D N r T) : JoinedLinearTame Q D N r fun f => -T f :=
  fun k => (h k).neg

theorem sub (h : JoinedLinearTame Q D N r T) (h' : JoinedLinearTame Q D N r T') :
    JoinedLinearTame Q D N r fun f => T f - T' f := fun k => (h k).sub (h' k)

theorem mul_left (hQ : IsCompact Q) (a : joinedSmoothAlgebra E) (h : JoinedLinearTame Q D N r T) :
    JoinedLinearTame Q D N r fun f => a * T f := fun k => (h k).mul_left hQ a

/-- A field raises the order by one. -/
theorem field (i : I) (h : JoinedLinearTame Q D N r T) :
    JoinedLinearTame Q D N (r + 1) fun f => D i (T f) := fun k => by
  obtain ⟨C, hC, h⟩ := h (k + 1)
  exact ⟨C, hC, fun z hz f => (smallJet_field_le _ D k i _).trans
    ((h z hz f).trans_eq (by rw [add_right_comm, add_assoc]))⟩

theorem id : JoinedLinearTame Q D (fun k z f => smallJet (joinedLinearPoint z) D k f) 0
    fun f => f := fun _ => ⟨1, zero_le_one, fun _ _ _ => (one_mul _).ge⟩

theorem comp {S : joinedSmoothAlgebra E → joinedSmoothAlgebra E}
    (hS : JoinedLinearTame Q D (fun k z f => smallJet (joinedLinearPoint z) D k f) r' S)
    (h : JoinedLinearTame Q D N r T) : JoinedLinearTame Q D N (r + r') fun f => S (T f) :=
  fun k => by
    obtain ⟨C, hC, hS⟩ := hS k
    obtain ⟨C', hC', h⟩ := h (k + r')
    refine ⟨C * C', mul_nonneg hC hC', fun z hz f => (hS z hz _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h z hz f).trans_eq (by rw [add_assoc, add_comm r'])) hC

theorem comp_right {Y : Type*} (h : JoinedLinearTame Q D N r T) (φ : Y → X) :
    JoinedLinearTame Q D (fun k z f => N k z (φ f)) r fun f => T (φ f) := fun k => by
  obtain ⟨C, hC, h⟩ := h k
  exact ⟨C, hC, fun z hz f => h z hz (φ f)⟩

theorem congr [FiniteDimensional ℝ E] (h : JoinedLinearTame Q D N r T)
    (hT : ∀ z ∈ Q, ∀ f, (T' f : E → ℝ) =ᶠ[𝓝 z] (T f : E → ℝ)) : JoinedLinearTame Q D N r T' :=
  fun k => (h k).congr hT

end JoinedLinearTame

end NLW

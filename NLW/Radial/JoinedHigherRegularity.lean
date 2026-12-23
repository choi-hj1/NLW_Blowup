module

public import NLW.Acoustic.GraphTrialFrozenInverse

/-! # Higher regularity of the joined problem: the recovery induction

The commuted fields (5.42) of Section 5.5 are bounded in two steps. Pure tangential words `Z^b`
(time derivatives and rotations) commute exactly with the unperturbed operator, so their slots are
bounded by the order-zero estimate applied to the commuted source. A slot with normal derivatives is
recovered from the equation: dividing by the principal radial coefficient (in the shell) or by the
interior elliptic estimate (in the ball) expresses it through slots of strictly lower normal order
and the source jet. Iterating this replacement is an induction on the normal order.

This module proves that induction with explicit constants, at every
localization center, and feeds the resulting center estimate into the dense
lift `exists_seedJoinedFrozenInverse_of_denseLift`.

Order-zero boundedness alone does not imply the higher-jet bound; here the
per-slot recovery estimate is a genuine input, one for each slot, in terms of
strictly lower slots only.
-/

public section

open MeasureTheory

namespace NLW

section Induction

variable {S : Type*} [Fintype S]

/-- Iterated normal recovery: if every slot is bounded by `C₁` times the
slots of strictly lower order plus `C₀ s`, then each slot of order `n` is
bounded by `(C₁ · #S + 1)^n C₀ s`. -/
theorem le_pow_mul_of_lower_recovery (w : S → ℝ) (order : S → ℕ) {C₀ C₁ s : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hs : 0 ≤ s)
    (hrec : ∀ j, w j ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), w k + C₀ * s) :
    ∀ j, w j ≤ (C₁ * Fintype.card S + 1) ^ order j * (C₀ * s) := by
  set A : ℝ := C₁ * Fintype.card S + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ C₁ * (Fintype.card S : ℝ) := mul_nonneg hC₁ (Nat.cast_nonneg _)
    linarith
  have hCs : 0 ≤ C₀ * s := mul_nonneg hC₀ hs
  suffices h : ∀ n j, order j = n → w j ≤ A ^ n * (C₀ * s) from fun j ↦ h _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    rcases n with _ | m
    · have h0 : ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), w k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ absurd (Finset.mem_filter.1 hk).2 (by omega)
      have := hrec j
      rw [h0, mul_zero, zero_add] at this
      simpa using this
    · set X : ℝ := A ^ m * (C₀ * s) with hX
      have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg (by linarith) _) hCs
      have hterm : ∀ k ∈ Finset.univ.filter (fun k ↦ order k < order j), w k ≤ X := by
        intro k hk
        have hlt : order k < m + 1 := hj ▸ (Finset.mem_filter.1 hk).2
        refine (ih (order k) hlt k rfl).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) hCs
      have hsum : ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), w k ≤
          Fintype.card S * X := by
        calc
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), X :=
            Finset.sum_le_sum hterm
          _ ≤ ∑ _k : S, X :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ hX0)
          _ = Fintype.card S * X := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hCX : C₀ * s ≤ X := le_mul_of_one_le_left hCs (one_le_pow₀ hA1)
      have hpow : A ^ (m + 1) * (C₀ * s) = C₁ * (Fintype.card S * X) + X := by
        rw [hX, hA, pow_succ]
        ring
      rw [hpow]
      have := hrec j
      have h1 : C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), w k ≤
          C₁ * (Fintype.card S * X) := mul_le_mul_of_nonneg_left hsum hC₁
      linarith

end Induction

section Center

variable {S I : Type*} [Fintype S]
  {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}

/-- The constant of the higher center estimate produced by normal recovery. -/
noncomputable def seedJoinedRecoveryConstant (order : S → ℕ) (C₀ C₁ : ℝ) : ℝ :=
  ∑ j, (C₁ * Fintype.card S + 1) ^ order j * C₀

/-- The recovery constant is nonnegative. -/
theorem seedJoinedRecoveryConstant_nonneg (order : S → ℕ) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) : 0 ≤ seedJoinedRecoveryConstant order C₀ C₁ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (by
    have : 0 ≤ C₁ * (Fintype.card S : ℝ) := mul_nonneg hC₁ (Nat.cast_nonneg _)
    linarith) _) hC₀

/-- Section 5.5, higher derivatives: at one center, slot-wise recovery from strictly lower slots
(tangential slots of order zero being bounded directly by the commuted order-zero estimate) bounds
the whole center norm. -/
theorem seedJoinedCenterNorm_le_of_lower_recovery
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (order : S → ℕ) {C₀ C₁ s : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hs : 0 ≤ s)
    (i : I) (u : SeedJoinedSlots E μ)
    (hrec : ∀ j, ‖weight i j (u j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), ‖weight i k (u k)‖ +
        C₀ * s) :
    seedJoinedCenterNorm weight i u ≤ seedJoinedRecoveryConstant order C₀ C₁ * s := by
  have h := le_pow_mul_of_lower_recovery (fun j ↦ ‖weight i j (u j)‖) order hC₀ hC₁ hs hrec
  rw [seedJoinedCenterNorm, seedJoinedRecoveryConstant, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ (h j).trans_eq (by ring)

end Center

section DenseLift

variable {S I T Q V : Type*} [Fintype S]
  {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]
  {R a b S₀ ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
  {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Slots" => SeedJoinedSlots E μ
local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Collar" => JoinedCollarEquationTest ε Ω s t

/-- Sections 5.5 and 5.6: the dense lift with its center estimate obtained by the normal-recovery
induction instead of being assumed. For each smooth source `v` and center `i`, every slot of the jet
is bounded by strictly lower slots and the source norm (`hrec`); the output is the frozen inverse of
`exists_seedJoinedFrozenInverse_of_denseLift` with constant `seedJoinedRecoveryConstant order C₀
C₁`. -/
theorem exists_seedJoinedFrozenInverse_of_lowerRecovery (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (hweak : ∀ f q, lhs q (H f : Energy) + rhs q (P (H f)) = rhs q f)
    (toSource : Q →L[ℝ] Src)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (u : Lp (E j) 2 (μ j)), ‖weight ref j u‖ = ‖u‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots) (hdense : DenseRange source)
    (hmatch : ∀ v, forget (jet v) = (H (toSource (source v)) : Energy))
    (htest : ∀ v k, tests k (jet v) = 0)
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i v j, ‖weight i j (jet v j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), ‖weight i k (jet v k)‖ +
        C₀ * ‖source v‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSource (A u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hsep : Function.Injective (fun f : Q ↦ fun q ↦ rhs q (toSource f))) :
    ∃ Gi : Q →L[ℝ] Slots, ‖Gi‖ ≤ seedJoinedRecoveryConstant order C₀ C₁ ∧
      (∀ y, forget (Gi y) = (H (toSource y) : Energy)) ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) ∧
      (∀ y k, tests k (Gi y) = 0) ∧
      (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤
        seedJoinedRecoveryConstant order C₀ C₁ * ‖y‖) :=
  exists_seedJoinedFrozenInverse_of_denseLift hab test lhs rhs H P hweak toSource forget
    tests weight ref href source jet hdense hmatch htest
    (seedJoinedRecoveryConstant_nonneg order hC₀ hC₁)
    (fun i v ↦ seedJoinedCenterNorm_le_of_lower_recovery weight order hC₀ hC₁
      (norm_nonneg _) i (jet v) (hrec i v)) A hOp hsep

end DenseLift

end NLW

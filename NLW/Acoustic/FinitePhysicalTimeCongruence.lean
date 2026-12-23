module

public import NLW.Acoustic.FiniteNonlinearLocalSolution

public section

namespace NLW

open Set
open scoped BigOperators Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- A local evolution depends only on its time data on the closed interval. -/
theorem FiniteAcousticLocalEvolution.congr_time
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Fin 6 → ℝ)}
    {G G' : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V V' : ℝ → C(X, Fin 6 → ℝ)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hab : a ≤ b) (hk : 1 ≤ k)
    (hG : ∀ w : List Letter, w.length ≤ k → EqOn (G w) (G' w) (Icc a b))
    (hV : EqOn V V' (Icc a b)) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G' V' := by
  unfold FiniteAcousticLocalEvolution at h ⊢
  rcases h with ⟨hInit, hVcont, hGcont, hFlow, hData⟩
  have hNil : ([] : List Letter).length ≤ k := Nat.zero_le k
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  refine ⟨(hG [] hNil ha).symm.trans hInit, hVcont.congr hV.symm, ?_, ?_, ?_⟩
  · intro w hw
    exact (hGcont w hw).congr (hG w hw).symm
  · intro t ht w hw j s
    have hw' : w.length ≤ k := Nat.le_of_lt hw
    have hjw : (j :: w).length ≤ k := Nat.succ_le_of_lt hw
    rw [← hG w hw' ht, ← hG (j :: w) hjw ht]
    exact hFlow t ht w hw j s
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [← hV ht]
      exact (hData t ht).1.congr (hG [] hNil).symm (hG [] hNil ht).symm
    · intro x
      have hFirst : (fun i : Letter => G [i] t x) = (fun i : Letter => G' [i] t x) := by
        ext i : 1
        exact congrArg (fun f : C(X, Fin 6 → ℝ) => f x) (hG [i] hk ht)
      rw [← hFirst, ← hV ht, ← hG [] hNil ht]
      exact (hData t ht).2 x

/-- A pointwise mass bound on a set containing the range supplies a new mass
constant without changing the evolution equation. -/
theorem FiniteAcousticLocalEvolution.mass_of_compact_range
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c c' : ℝ} {k : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V : ℝ → C(X, Fin 6 → ℝ)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {K : Set FiniteAcousticPoint}
    (hPoint : ∀ t ∈ Icc a b, ∀ x : X, (B t x, G [] t x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c' * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c' k g G V := by
  unfold FiniteAcousticLocalEvolution at h ⊢
  rcases h with ⟨hInit, hVcont, hGcont, hFlow, hData⟩
  refine ⟨hInit, hVcont, hGcont, hFlow, ?_⟩
  intro t ht
  refine ⟨(hData t ht).1, ?_⟩
  intro x
  let p : C(X, FiniteAcousticPoint) := (B t).prodMk (G [] t)
  have hp (y : X) : p y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    ((hData t ht).2 y).1
  let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
  let A := finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)
  have hC : (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) = A :=
    finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x
  have h₁ : C.1 x = A.1 := congrArg Prod.fst hC
  have hOld := (hData t ht).2 x
  refine ⟨hOld.1, ?_, hOld.2.2⟩
  change ∀ z : Fin 6 → ℝ, c' * (∑ i, z i ^ 2) ≤
    z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)
  rw [h₁]
  exact hMass (p x) (hPoint t ht x)

end NLW

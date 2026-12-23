module

public import NLW.Acoustic.FinitePhysicalVelocityContinuity
public import NLW.Acoustic.FiniteNonlinearLocalSolution

public section

namespace NLW

open Set
open scoped BigOperators Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Array6" => Fin 6 → ℝ

theorem continuousOn_finiteAcousticSectionVelocity
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    {S : Set ℝ} {G : List Letter → ℝ → C(X, Array6)}
    {B : ℝ → C(X, FiniteAcousticBackground)} {V : ℝ → C(X, Array6)}
    (hB : ContinuousOn B S) (hG₀ : ContinuousOn (G []) S)
    (hG₁ : ∀ j : Letter, ContinuousOn (G [j]) S)
    (hData : ∀ t ∈ S, ∀ x : X,
      (B t x, G [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
          ((B t).prodMk (G [] t))
        (∀ z : Array6, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
        (Matrix.of (C.1 x) *ᵥ V t x) +
          (∑ j, Matrix.of (C.2.1 j x) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
          (Matrix.of (C.2.2.1 x) *ᵥ G [] t x) + C.2.2.2 x) :
    ContinuousOn V S := by
  have hfst : MapsTo (Prod.fst : ℝ × X → ℝ) (S ×ˢ (univ : Set X)) S :=
    fun _ hy => hy.1
  have hEval {Z : Type} [TopologicalSpace Z] (F : ℝ → C(X, Z))
      (hF : ContinuousOn F S) :
      ContinuousOn (fun y : ℝ × X => F y.1 y.2) (S ×ˢ (univ : Set X)) :=
    (hF.comp continuous_fst.continuousOn hfst).eval continuous_snd.continuousOn
  have hPoint (t : ℝ) (ht : t ∈ S) (x : X) :
      let A := finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)
      (∀ z : Array6, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of A.1 *ᵥ z)) ∧
      (Matrix.of A.1 *ᵥ V t x) +
        (∑ j, Matrix.of (A.2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
        (Matrix.of A.2.2.1 *ᵥ G [] t x) + A.2.2.2 := by
    let p : C(X, FiniteAcousticPoint) := (B t).prodMk (G [] t)
    have hp (y : X) : p y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      (hData t ht y).1
    let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
    let A := finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)
    have hC : (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) = A :=
      finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x
    have h₁ : C.1 x = A.1 := congrArg Prod.fst hC
    have h₂ : (fun j => C.2.1 j x) = A.2.1 := congrArg (fun a => a.2.1) hC
    have h₃ : C.2.2.1 x = A.2.2.1 := congrArg (fun a => a.2.2.1) hC
    have h₄ : C.2.2.2 x = A.2.2.2 := congrArg (fun a => a.2.2.2) hC
    change
      (∀ z : Array6, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of A.1 *ᵥ z)) ∧
      (Matrix.of A.1 *ᵥ V t x) +
        (∑ j, Matrix.of (A.2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
        (Matrix.of A.2.2.1 *ᵥ G [] t x) + A.2.2.2
    rw [← h₁, ← h₂, ← h₃, ← h₄]
    exact (hData t ht x).2
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry V ?_
  refine continuousOn_finiteAcousticPointVelocity
    (Y := ℝ × X) (S := S ×ˢ (univ : Set X)) mode hε α ℓ δ γ Ω hc
    (p := fun y => (B y.1 y.2, G [] y.1 y.2))
    (d := fun y j => G [j] y.1 y.2)
    (V := fun y => V y.1 y.2)
    ((hEval B hB).prodMk (hEval (G []) hG₀)) ?_ ?_ ?_ ?_
  · exact continuousOn_pi.2 (fun j => hEval (G [j]) (hG₁ j))
  · intro y hy
    exact (hData y.1 hy.1 y.2).1
  · intro y hy
    exact (hPoint y.1 hy.1 y.2).1
  · intro y hy
    exact (hPoint y.1 hy.1 y.2).2

end NLW

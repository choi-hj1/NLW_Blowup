module

public import NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.FiniteNonlinearUniqueness

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure

theorem continuousOn_finiteAcoustic_mass
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (G : ℝ → C(X, Fin 6 → ℝ))
    {I : Set ℝ} (hB : ContinuousOn B I) (hG : ContinuousOn G I)
    (hPoint : ∀ t ∈ I, ∀ x : X,
      (B t x, G t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hMass : ∀ t ∈ I, ∀ x : X, ∀ z : Fin 6 → ℝ,
      c * (∑ i, z i ^ 2) ≤ dotProduct z
        ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
          (B t x, G t x)).1).mulVec z)) :
    let M := fun t => continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))).1
    ContinuousOn M I ∧
      (∀ t ∈ I, ∀ v w : H, inner ℝ v (M t w) = inner ℝ w (M t v)) ∧
      ∀ t ∈ I, ∀ v : H, c * ‖v‖ ^ 2 ≤ inner ℝ v (M t v) := by
  intro M
  have hp (t : ℝ) (ht : t ∈ I) (x : X) :
      ((B t).prodMk (G t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    hPoint t ht x
  refine ⟨?_, ?_, ?_⟩
  · have hfst : MapsTo (Prod.fst : ℝ × X → ℝ) (I ×ˢ (univ : Set X)) I :=
      fun _ hy => hy.1
    have hEval {Z : Type} [TopologicalSpace Z] (F : ℝ → C(X, Z))
        (hF : ContinuousOn F I) :
        ContinuousOn (fun y : ℝ × X => F y.1 y.2) (I ×ˢ (univ : Set X)) :=
      (hF.comp continuous_fst.continuousOn hfst).eval continuous_snd.continuousOn
    have hP : ContinuousOn (fun y : ℝ × X => (B y.1 y.2, G y.1 y.2))
        (I ×ˢ (univ : Set X)) :=
      (hEval B hB).prodMk (hEval G hG)
    have hC : ContinuousOn (finiteAcousticPointCoefficients mode ε α ℓ δ γ)
        (finiteAcousticPointDomain mode ε α ℓ γ) := by
      exact (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).continuousOn
    have hPC := hC.comp hP (fun y hy => hPoint y.1 hy.1 y.2)
    let A := fun t : ℝ =>
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))).1
    have hA : ContinuousOn A I := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      refine (continuous_fst.comp_continuousOn hPC).congr ?_
      intro y hy
      have he := congrArg Prod.fst
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
          ((B y.1).prodMk (G y.1)) (hp y.1 hy.1) y.2)
      exact he
    exact (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous.comp_continuousOn hA
  · intro t ht v w
    have hSym := (actual_section_symmetry mode hε α ℓ δ γ (0, 0)
      ((B t).prodMk (G t)) (hp t ht)).1
    calc
      inner ℝ v (M t w) = inner ℝ (M t v) w := (hSym v w).symm
      _ = inner ℝ w (M t v) := real_inner_comm _ _
  · intro t ht v
    exact finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ
      ((B t).prodMk (G t)) (hp t ht) (hMass t ht) v

end NLW

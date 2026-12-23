module

public import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FiniteNonlinearCauchy

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The finite physical solution from periodic scalar data satisfies the gradient identity
on the same time interval and for the same glued solution. -/
theorem exists_finiteAcousticPhysicalGradientSolution_of_periodicScalarData
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (α ℓ δ a : ℝ) (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hfp : AcousticPhysicalPeriodic profile)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hdom : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ ∈
        finiteAcousticPointDomain mode ε α ℓ 0)
    (c : ℝ) (hc : 0 < c)
    (hM : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) → ∀ z : Vec,
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0
          (acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ) y).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ s : Finset UnitSphere,
      ∃ (G : List ShiftedAcousticTangentialLetter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        let I := Icc a (a + T)
        univ ⊆ ⋃ p ∈ s, interior (acousticPhysicalChartCore p (1 / 4)) ∧
        (∀ (θ : ℝ × ℝ) (y : UnitSphere),
          G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
        Continuous V ∧ (∀ w, Continuous (G w)) ∧
        (∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t) ∧
        (∀ t ∈ I, ∀ w : List ShiftedAcousticTangentialLetter, w.length < m - 5 →
          ∀ (j : ShiftedAcousticTangentialLetter) (u : ℝ),
          HasDerivAt (fun r => (G w t).comp (finiteAcousticTangentialFlow J j r))
            ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j u)) u) ∧
        (∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere) (i : Fin 4),
          (finiteGraphWeight ε i)⁻¹ *
            G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
            fderiv ℝ (fun z => finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
              (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) ∧
        ∀ pole ∈ s, ∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
          y ∈ interior (acousticPhysicalChartCore pole (1 / 4)) →
          let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
          let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
          let p : FiniteAcousticPoint := (acousticCapBackground pole y B, G [] t x)
          let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
          p ∈ finiteAcousticPointDomain mode ε α ℓ 0 ∧
          (∀ z : Vec, c' * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
          Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
            Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2 := by
  obtain ⟨T, hT, c', hc', s, G, V, hcover, hinit, hVc, hGc, hV, hG, hlocal⟩ :=
    exists_finiteAcousticPhysicalSolution_of_periodicScalarData
      m hm mode hε Ω hJ α ℓ δ a height profile potential velocity
      hh hf hp hv hhp hfp hpp hvp hrate hdom c hc hM
  refine ⟨T, hT, c', hc', s, G, V, hcover, hinit, hVc, hGc, hV, hG, ?_, hlocal⟩
  have hJ0 : J ≠ 0 := by linarith
  have ha : a ≤ a + T := le_add_of_nonneg_right hT.le
  refine finiteAcousticPhysical_gradient_eq_of_glued hJ0 hε Ω mode α ℓ δ ha
    height profile potential velocity hh hhp hp G V hGc hV ?_ hinit hc' ?_
  · intro t ht w hw j
    have hw' : w.length < m - 5 := by omega
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hG t ht w hw' j 0
  · intro t ht θ y
    have hy : y ∈ ⋃ p ∈ s, interior (acousticPhysicalChartCore p (1 / 4)) :=
      hcover (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨pole, hpole, hy⟩ := hy
    exact ⟨pole, (hlocal pole hpole t ht θ y hy).2⟩

end NLW

module

public import NLW.Acoustic.FinitePhysicalGradientSolution
import all NLW.Acoustic.FinitePhysicalTensorSolution

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The scalar segment margins give initial domain membership, and the
tangential bounds give the uniform initial mass lower bound `min μ (1 / 2)`. -/
theorem exists_finiteAcousticPhysicalGradientSolution_of_periodicScalarMargins
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (α ℓ δ a : ℝ) (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hfp : AcousticPhysicalPeriodic profile)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (d₀ μ C_A C_B ρ : ℝ) (hd₀ : 0 < d₀) (hμ : 0 < μ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (hscalar : ∀ (pole y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      let p := acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity pole y θ
      α * ℓ * p.height < 1 ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          let q := AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s
          let angular := ScaledAcousticJet.angularCoeff α ℓ p.height
          α * (p.height * q.1 ^ 2 + angular * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2)) < 2 * q.1 ∧
          -(α * q.2.1) < 1))
    (htangent : ∀ (pole y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (a, θ, y)
      let p := acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity pole y θ
      let coords := acousticCapRotationCoordinates pole y
      let R := finiteGraphCompletedFrame coords (shiftedRotationKernel (y : Space))
      let D := acousticOuterPhysicalSignedPrincipal mode ε B.speed α ℓ B.height
        (finiteAcousticPointJet mode ε 0 p) B.shear coords
      let g := acousticOuterTangentHeight B.shear coords
      d₀ ≤ B.speed ∧ μ ≤ D.1 ∧ |D.1| ≤ C_A ∧ (∀ i, |g i| ≤ C_B * ε ^ 2) ∧
        (∀ i : Fin 3, |(R *ᵥ D.2.1) i.castSucc -
          Fin.cases (B.speed / ε) (fun j => -(B.speed * g j) / (2 * ε ^ 2)) i| ≤ ρ) ∧
        (∀ i j : Fin 3, |(R * D.2.2 * Rᵀ) i.castSucc j.castSucc -
          (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)) :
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
  have hc : 0 < min μ (1 / 2) :=
    lt_min_iff.mpr ⟨hμ, half_pos (zero_lt_one : (0 : ℝ) < 1)⟩
  refine exists_finiteAcousticPhysicalGradientSolution_of_periodicScalarData
    m hm mode (ne_of_gt hε) Ω hJ α ℓ δ a height profile potential velocity
    hh hf hp hv hhp hfp hpp hvp hrate ?_ (min μ (1 / 2)) hc ?_
  · intro pole y θ hy
    let p := acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity pole y θ
    have hd : d₀ ≤ p.speed := (htangent pole y θ hy).1
    obtain ⟨hκ, hseg⟩ := hscalar pole y θ hy
    exact finiteAcousticPointDomain_of_scalarMargins mode ε α ℓ 0 p
      (ne_of_gt (lt_of_lt_of_le hd₀ hd)) hκ hseg
  · intro pole y θ hy z
    let B := acousticPhysicalTensorBackground mode ε J Ω height profile (a, θ, y)
    let u := acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)
    obtain ⟨hd, hD, hA, hB, hT, hM⟩ := htangent pole y θ hy
    exact finiteAcousticPhysicalMass_lower_from_tangent mode
      (α := α) (ℓ := ℓ) (δ := δ) (γ := 0) (μ := μ) (C_A := C_A) (C_B := C_B) (ρ := ρ)
      hε hε₁ hd₀ pole y hy B u hd hD hA hB hT hM hsmall z

end NLW

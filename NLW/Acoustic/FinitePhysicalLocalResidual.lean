module

public import NLW.Acoustic.FinitePhysicalOrdered
public import NLW.Acoustic.FinitePhysicalArrayResidual
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution

public section

open Filter Set
open scoped BigOperators ContDiff Topology Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem finiteAcousticPhysicalPoint_local_residual
    (mode : FiniteGraphNormalization) {ε J : ℝ} (hε : ε ≠ 0) (hJ : J ≠ 0)
    (α ℓ δ : ℝ) (Ω : ℝ × ℝ)
    (height profile : ℝ × (ℝ × ℝ) × Space → ℝ)
    (g : List Letter → C(X, Vec))
    (hG : ∀ w : List Letter, w.length < 2 → ∀ j : Letter,
      HasDerivAt (fun u => (g w).comp (finiteAcousticTangentialFlow J j u))
        (g (j :: w)) 0)
    (hgrad : ∀ (θ : ℝ × ℝ) (y : UnitSphere) (j : Fin 4),
      (finiteGraphWeight ε j)⁻¹ *
        g [] (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) j.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (g []) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2)
    (t : ℝ) (θ : ℝ × ℝ) (y pole : UnitSphere) (V : Vec)
    {μ : ℝ} (hμ : 0 < μ) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
    let p : FiniteAcousticPoint := (acousticCapBackground pole y B, g [] x)
    let W : Fin 4 → Vec := finiteAcousticClockDirections Ω (fun j => g [j] x)
    let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
    ∀ (hdom : p ∈ finiteAcousticPointDomain mode ε α ℓ 0)
      (hmass : ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w))
      (hsys : Matrix.of C.1 *ᵥ V + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2),
    let η := mode.eta ε
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * p.2 i.succ.succ
    let u := p.2 1 - η * q 0
    let pt : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * V i.succ.succ
    let ut := V 1 - η * pt 0
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => (finiteGraphWeight ε j)⁻¹ * W i j.succ.succ
    let Yu : Fin 4 → ℝ := fun i => W i 1 - η * P i 0
    let b := mode.b ε p.speed
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b u q
    let J := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
    let K := S * J * Sᵀ + Matrix.of fun i j => p.connection i j ⬝ᵥ v
    ∀ (hK : K.IsSymm),
      acousticOuterResidual α ℓ p.height δ (finiteAcousticPointJet mode ε 0 p)
        (p.prevSecond + mode.potentialVariationScale ε •
          ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3,
            K 2 2, K 2 3, K 3 3]) = 0 := by
  intro x B p W C hdom hmass hsys
  change p.speed ≠ 0 ∧
    finiteAcousticPointSecant mode ε 0 p ∈ finiteAcousticSecantDomain α ℓ at hdom
  have hd : p.speed ≠ 0 := hdom.1
  have hsegment : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α ℓ p.height ≠ 0 ∧
      acousticOuterNumerator α ℓ p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 :=
    hdom.2
  have hN : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterNumerator α ℓ p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 :=
    fun s hs => (hsegment s hs).2.1
  have hw : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 :=
    fun s hs => (hsegment s hs).2.2
  have hUndo : p.undoShift = 1 := by rfl
  obtain ⟨_, hP, hn⟩ :=
    finiteAcousticPhysical_ordered_of_gradient_eq hJ Ω g hG hgrad θ y
  exact finiteAcousticPhysicalPoint_array_residual mode hε α ℓ δ p y V W hd hUndo
    hμ hmass hsys hN hw hP hn

end NLW

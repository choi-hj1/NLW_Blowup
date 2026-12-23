module

public import NLW.Acoustic.FinitePhysicalCapHessian
public import NLW.Acoustic.FinitePhysicalCommutation
public import NLW.Acoustic.FinitePhysicalLocalResidual
import all NLW.Acoustic.FinitePhysicalCommutation
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.FinitePhysicalOrdered
import NLW.Acoustic.FinitePhysicalProjection

public section

open Filter Set
open scoped BigOperators ContDiff Topology Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem finiteAcousticPhysicalPoint_local_residual_of_height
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
    {μ : ℝ} (hμ : 0 < μ)
    (hheight : ContDiff ℝ ∞ height)
    (hnz : ∀ x : ℝ × (ℝ × ℝ) × Space, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r) :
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
    acousticOuterResidual α ℓ p.height δ (finiteAcousticPointJet mode ε 0 p)
      (p.prevSecond + mode.potentialVariationScale ε •
        ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3,
          K 2 2, K 2 3, K 3 3]) = 0 := by
  intro x B p W C hdom hmass hsys η q u pt ut P Yu b S v Hjet K
  let z : (ℝ × ℝ) × Space := (θ, (y : Space))
  let h (w : (ℝ × ℝ) × Space) : ℝ := finiteAcousticAmbientLift (g []) w 0
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hz : z.2 ≠ 0 := by
    change (y : Space) ≠ 0
    intro hy0
    rw [hy0, norm_zero] at hy
    exact zero_ne_one hy
  have hlift : ContDiffAt ℝ 2 (finiteAcousticAmbientLift (g [])) z :=
    (contDiffOn_finiteAcousticAmbientLift_of_words (r := 2) hJ g hG).contDiffAt
      (isOpen_ambientDomain.mem_nhds hz)
  have hh : ContDiffAt ℝ 2 h z := by
    let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact L.contDiff.contDiffAt.comp z hlift
  have hq : ∀ i : Fin 4,
      q i = fderiv ℝ h z (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 :=
    hgrad θ y
  have hP : ∀ i j : Fin 4,
      P i j =
        fderiv ℝ (fun w : (ℝ × ℝ) × Space =>
          fderiv ℝ h w (acousticPhysicalSectionGenerators J Ω w.2 j.succ).2)
          z (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 :=
    (finiteAcousticPhysical_ordered_of_gradient_eq (ε := ε) hJ Ω g hG hgrad θ y).1
  have hK : K.IsSymm := by
    refine finiteAcousticPhysical_capHessian_isSymm mode ε J Ω height profile t θ y pole
      (g [] x) h hh b p.weightTime p.weightGrad u ut Yu q P hq hP ?_ ?_ ?_
    · intro k
      exact (differentiable_acousticPhysicalHeightFrameZ J Ω k).differentiableAt
    · intro k
      exact (differentiable_acousticPhysicalHeightFrameW mode hε J Ω height hheight hnz
        k).differentiableAt
    · intro i j
      exact acousticPhysicalSectionVelocity_fderiv_symm mode hε J Ω height hheight hnz
        (t, z) (acousticCapPhysicalDirections pole (y : Space) i)
        (acousticCapPhysicalDirections pole (y : Space) j) hy
        (acousticCapPhysicalDirections_tangent pole y hcap i)
        (acousticCapPhysicalDirections_tangent pole y hcap j)
  exact finiteAcousticPhysicalPoint_local_residual mode hε hJ α ℓ δ Ω height profile
    g hG hgrad t θ y pole V hμ hdom hmass hsys hK

end NLW

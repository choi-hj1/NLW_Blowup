module

public import NLW.Acoustic.FinitePhysicalSkew
public import NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FinitePhysicalBracket

public section

open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

local notation "Vec" => Fin 6 → ℝ

private theorem capSectionVelocity_eq_movingFrameVelocity
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (speed : P → ℝ) (shear : P → Fin 4 → ℝ) (a : AcousticPhysicalDirection) :
    (fun w : P => acousticPhysicalSectionVelocity mode ε J Ω
      (speed w) (shear w) w.2.2 a) =
    acousticMovingFrameVelocity
      (fun k (w : P) => acousticPhysicalSectionGenerators J Ω w.2.2 k)
      (fun k (w : P) =>
        acousticPhysicalSignedColumns mode ε (speed w) (shear w) w.2.2 k) a := by
  funext w
  simp only [acousticPhysicalSectionVelocity, acousticMovingFrameVelocity,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]

theorem finiteAcousticPhysical_capHessian_isSymm
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (height profile : P → ℝ) (t : ℝ) (θ : ℝ × ℝ) (y pole : UnitSphere)
    (g : Vec) (h : E → ℝ) (hh : ContDiffAt ℝ 2 h (θ, (y : Space)))
    (b bt : ℝ) (Yb : Fin 4 → ℝ) (u ut : ℝ) (Yu : Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hq : ∀ i : Fin 4,
      q i = fderiv ℝ h (θ, (y : Space))
        (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2)
    (hM : ∀ i j : Fin 4,
      M i j =
        fderiv ℝ (fun w : E =>
          fderiv ℝ h w (acousticPhysicalSectionGenerators J Ω w.2 j.succ).2)
          (θ, (y : Space))
          (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) :
    let z : E := (θ, (y : Space))
    let x : P := (t, z)
    let speed := acousticPhysicalHeightSpeed mode ε height
    let shear := acousticPhysicalSectionGradient J Ω height
    let Z (k : Fin 5) (w : P) := acousticPhysicalSectionGenerators J Ω w.2.2 k
    let W (k : Fin 5) (w : P) :=
      acousticPhysicalSignedColumns mode ε (speed w) (shear w) w.2.2 k
    let d (i : Fin 4) := acousticCapPhysicalDirections pole (y : Space) i
    let V (a : AcousticPhysicalDirection) (w : P) :=
      acousticPhysicalSectionVelocity mode ε J Ω (speed w) (shear w) w.2.2 a
    ∀ (hZ : ∀ k, DifferentiableAt ℝ (Z k) x)
      (hW : ∀ k, DifferentiableAt ℝ (W k) x)
      (hcomm : ∀ i j : Fin 4,
        fderiv ℝ (V (d j)) x (V (d i) x) =
          fderiv ℝ (V (d i)) x (V (d j) x)),
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole (y : Space)
        (acousticPhysicalTensorBackground mode ε J Ω height profile x), g)
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b u q
    let H := finitePhysicalJetH b bt Yb u ut Yu M
    (S * H * Sᵀ + Matrix.of (fun i j => p.connection i j ⬝ᵥ v)).IsSymm := by
  intro z x speed shear Z W d V hZ hW hcomm p S v H
  have hV (a : AcousticPhysicalDirection) : V a = acousticMovingFrameVelocity Z W a :=
    capSectionVelocity_eq_movingFrameVelocity mode ε J Ω speed shear a
  have hcomm' (i j : Fin 4) :
      fderiv ℝ (acousticMovingFrameVelocity Z W (d j)) x
          (acousticMovingFrameVelocity Z W (d i) x) =
        fderiv ℝ (acousticMovingFrameVelocity Z W (d i)) x
          (acousticMovingFrameVelocity Z W (d j) x) := by
    simpa only [hV (d i), hV (d j)] using hcomm i j
  let S₀ : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i k => W k x (d i)
  have hpSpeed : p.speed = speed x := rfl
  have hpShear : p.shear = shear x := rfl
  have hpFrame : Matrix.of p.frame = acousticCapRotationCoordinates pole (y : Space) := rfl
  have hS : S₀ = S := by
    calc
      S₀ = acousticOuterSignedFrame mode ε (speed x) (shear x)
          (ε⁻¹ • acousticCapRotationCoordinates pole (y : Space)) :=
        acousticPhysicalSignedColumns_cap mode ε (speed x) (shear x) pole (y : Space)
      _ = S := by
        change _ = acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
        rw [hpSpeed, hpShear, hpFrame]
  let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ := fun i j k =>
    fderiv ℝ (W k) x (acousticMovingFrameVelocity Z W (d i) x) (d j)
  have hΓ : Γ = p.connection := by
    funext i j k
    change
      fderiv ℝ (W k) x (acousticMovingFrameVelocity Z W (d i) x) (d j) =
        acousticPhysicalConnection mode ε J Ω speed shear x k (d i) (d j)
    rw [← hV (d i)] <;> rfl
  obtain ⟨df, _, hjetV, hjetH⟩ :=
    finiteAcousticPhysical_jet_skew_of_eq J Ω t z h hh b bt Yb u ut Yu q M hq hM
  let v₀ : Fin 5 → ℝ := fun k => df (Z k x)
  have hv : v₀ = v := funext hjetV
  have hs : (S₀ * H * S₀ᵀ + Matrix.of (fun i j => Γ i j ⬝ᵥ v₀)).IsSymm :=
    acousticMovingFrameBracket_isSymm Z W x df H d hZ hW hjetH hcomm'
  rw [hS, hΓ, hv] at hs
  exact hs

end NLW

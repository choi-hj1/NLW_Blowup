module

public import NLW.Acoustic.OuterDampingRealize
public import NLW.Acoustic.TiltedTimeRadii
import NLW.Acoustic.OuterDampingReadback
import all NLW.Acoustic.OuterDampingRealize
import all NLW.Acoustic.OuterDampingPullback
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin

/-! # The time coefficient along the continued profile

Section 4.1, (4.1), and Section 6.2, (6.9). The coefficient `A' = 𝒜(R)` of the second time
derivative on the graphs is an entry of the time matrix of the finite system. A lower bound of this
matrix along the glued section bounds the coefficient at the jets of a graph which is read from the
section.

The results summarized here hold under the hypotheses of `DampingCaps.Glued.time_lower`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingTimeLower : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
  {f : P → ℝ} {base : ℝ → P → ℝ} {cap η₀ : ℝ} {m r : ℕ} {C : DampingCaps u f base cap η₀ m r}

/-- Section 6.2: along a graph read from the glued section the time coefficient on the moving
section is at least half of the lower bound of the undamped time matrix, at times `a < t < D`, for
`0 ≤ δ ≤ cap`, in the frame of every cap of radius `1 / 4` which contains the point. -/
theorem DampingCaps.Glued.time_lower {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hr : 2 ≤ r) (hf : ContDiff ℝ ∞ f) (hδ : δ ∈ Icc 0 cap)
    (hb : ContDiff ℝ 2 (base δ)) {U : P → ℝ} {t : ℝ} (ht : t ∈ Ioo a D) (θ : ℝ × ℝ)
    (pole y : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4))
    (hU : ∀ᶠ z in 𝓝 ((t, θ, (y : Space)) : P), DampingReads u f G U z) :
    let x : P := (t, θ, (y : Space))
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
      (fun s ↦ U (dampingOrbit ε Ω θ s)) 0 (u.height x) y (acousticCapBasis pole y hy)
    u.mass / 2 ≤ (acousticOuterPhysicalSignedPrincipal .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε u.height x) α ℓ (u.height x)
      (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω u.height x)
      (acousticCapRotationCoordinates pole y)).1 := by
  intro x jet
  have hε := u.eps_pos.ne'
  have hUx : ContDiffAt ℝ 2 U (u.height x, x.2) := hU.self_of_nhds.1
  have hfx : ContDiffAt ℝ 2 f (u.height x, x.2) := (hf.of_le (by simp)).contDiffAt
  obtain ⟨pole', hcap, hdom, hmass, -⟩ :=
    h.equation (by omega) hδ (Ioo_subset_Icc_self ht) θ y
  let B := acousticPhysicalTensorBackground .outgoing ε J Ω u.height f (t, θ, y)
  let A := dampingArray ε J Ω u.height U f x
  have hA : G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = A :=
    (h.array_eq hr hf hδ hb ht θ y hU).symm
  rw [hA] at hdom hmass
  let p : FiniteAcousticPoint := (acousticCapBackground pole y B, A)
  obtain ⟨hiff, hco⟩ := finiteAcousticPointCoefficients_cap_eq (mode := .outgoing) (α := α)
    (ℓ := ℓ) (δ := δ) (γ := 0) (ε := ε) hy hcap B
    (fun v w ↦ acousticPhysicalProfileHessian_symmetric ε J Ω hf (u.height (t, θ, y), θ, y) v w) A
  have hmass' : ∀ z : Vec, u.mass / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients .outgoing ε α ℓ δ 0 p y).1 *ᵥ z) := by
    intro z
    rw [← finiteAcousticPointCoefficients_cap_physical, hco hdom,
      finiteAcousticPointCoefficients_cap_physical]
    exact hmass z
  have hjet : finiteAcousticPointJet .outgoing ε 0 p = acousticOuterFirst jet :=
    finiteAcousticPointJet_dampingArray (J := J) (Ω := Ω) u.height_smooth
      (fun x ↦ (u.height_rate x).ne) pole hUx hfx hε u.radius_eq hy
  have hle := damping_velocity_mass_le hmass'
  rw [hjet] at hle
  exact hle

end NLW

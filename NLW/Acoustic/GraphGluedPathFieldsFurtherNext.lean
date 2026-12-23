module

public import NLW.Acoustic.GraphGluedPathFieldsFurther

/-! # Further path-field specializations along glued outer rays

This module extends `NLW.Acoustic.GraphGluedPathFieldsFurther` with
almost-everywhere Cartesian Hamiltonian equalities along rays spending almost
all times in the strict outer chart, the open matching annulus, or their union,
together with unguarded outer-chart Hamiltonian, radial/spherical derivative,
and orthogonal round cotangent decompositions where radial nondegeneracy and
positive radius are supplied almost everywhere.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space
local notation "Ray" => TorusRayPhase Space

/-- In Section 7.3, along a ray whose spatial projection lies almost everywhere in the union of the
strict outer chart and the open matching annulus, the Cartesian Hamiltonian formed from the glued
slice agrees almost everywhere with that of the outer slice. -/
theorem ae_graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_union
    {α L K ε margin : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ) {path : ℝ → Ray} {a v : ℝ → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hreg : ∀ᵐ s ∂volume,
      interiorSimilarityRadius α L K < ‖(path s).2.1‖ ∨
        (nullPlaneCoords (α * L) 1 ‖(path s).2.1‖).2 ∈ Ioo (K / 2) (2 * K)) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (vs : ℝ) (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        vs * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    ∀ᵐ s ∂volume,
      H (v s) ψ (a s, (path s).2.1, (path s).2.2) =
        H (v s) ψout (a s, (path s).2.1, (path s).2.2) := by
  intro ψ ψout H
  filter_upwards [hreg] with s hs
  exact graphTrialGluedBase_cartesianHamiltonian_eq_outer
    hα hL hK hscale rate θ χ hmatch hs

/-- Strict outer-chart almost-everywhere counterpart of
`graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_strict`. -/
theorem ae_graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_strict
    {α L K ε margin : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ) {path : ℝ → Ray} {a v : ℝ → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hreg : ∀ᵐ s ∂volume, interiorSimilarityRadius α L K < ‖(path s).2.1‖) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (vs : ℝ) (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        vs * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    ∀ᵐ s ∂volume,
      H (v s) ψ (a s, (path s).2.1, (path s).2.2) =
        H (v s) ψout (a s, (path s).2.1, (path s).2.2) := by
  intro ψ ψout H
  filter_upwards [hreg] with s hs
  exact graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_strict
    hα hL hK hscale rate θ χ hmatch hs

/-- Open matching-annulus almost-everywhere counterpart of
`graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_overlap`. -/
theorem ae_graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_overlap
    {α L K ε margin : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ) {path : ℝ → Ray} {a v : ℝ → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hreg : ∀ᵐ s ∂volume,
      (nullPlaneCoords (α * L) 1 ‖(path s).2.1‖).2 ∈ Ioo (K / 2) (2 * K)) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (vs : ℝ) (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        vs * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    ∀ᵐ s ∂volume,
      H (v s) ψ (a s, (path s).2.1, (path s).2.2) =
        H (v s) ψout (a s, (path s).2.1, (path s).2.2) := by
  intro ψ ψout H
  filter_upwards [hreg] with s hs
  exact graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_overlap
    hα hL hK hscale rate θ χ hmatch hs

/-- In Section 7.3, along an admissible ray with globally differentiable `k` and `m`, supplying
positive radius, union-region membership, and radial nondegeneracy almost everywhere yields the
Cartesian Hamiltonian pairings, outer-chart radial/spherical derivatives, and orthogonal round
cotangent decomposition with no remaining pointwise guards. -/
theorem ae_graphTrialGluedBase_round_cotangent_of_union_pos_nondeg
    {α L K ε J δ Cp : ℝ} {rate Ω : Angles}
    {S : Set Ray} {k m : Ray → ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    {F : ℝ × (TorusPhase × Space) → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (D : ℝ → Space →L[ℝ] ℝ)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hJ : 0 < J)
    (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) path v)
    (hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ Gc)
    (hk : Differentiable ℝ k) (hm : Differentiable ℝ m)
    (hlift : ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z)
    (hpos : ∀ᵐ s ∂volume, 0 < ‖(path s).2.1‖)
    (houter : ∀ᵐ s ∂volume,
      interiorSimilarityRadius α L K < ‖(path s).2.1‖ ∨
        (nullPlaneCoords (α * L) 1 ‖(path s).2.1‖).2 ∈ Ioo (K / 2) (2 * K))
    (hD : ∀ᵐ s ∂volume, D s (sphereNormalize (path s).2.1 : Space) ≠ 0) :
    let x := fun s ↦ (path s).2.1
    let ζ := fun s ↦ (path s).2.2
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let r := fun s ↦ 2 * (Real.log (1 + ‖x s‖) - F (0, (path s).1, x s))
    ∀ᵐ s ∂volume,
      (let H := fun q ↦ k q - v s * m q
       ∃ u d : Space,
         HasDerivAt (fun t ↦ (path t).2.1) u s ∧
         HasDerivAt (fun t ↦ (path t).2.2) d s ∧
         (∀ w : Space, ⟪u, w⟫ = fderiv ℝ H (path s) (0, 0, w)) ∧
         ∀ w : Space, ⟪d, w⟫ =
           -fderiv ℝ H (path s) (0, w, 0) + δ * v s * ⟪(path s).2.2, w⟫) ∧
      (let τ := ⟪ζ s, y s⟫ / D s (y s)
       let g := (InnerProductSpace.toDual ℝ Space).symm (D s)
       let η := (‖x s‖ / (J * √α)) • (ζ s - τ • g)
       (∃ θ : Angles,
         let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
         let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
         let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
         HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
           HasDerivAt (fun t ↦ J • y t) (J • dy) s) ∧
       ⟪J • y s, η⟫ = 0 ∧
       ∀ w : Space, ⟪ζ s, w⟫ = τ * D s w +
         √α * ⟪η, fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) (x s) w⟫) := by
  intro x ζ κ y r
  have h := ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_nondeg
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
    (hD.mono fun _ hDs _ _ ↦ hDs)
  filter_upwards [h, hpos, houter] with s hs hposs houters
  exact ⟨hs.1, hs.2 (norm_pos_iff.mp hposs) houters⟩

/-- Strict outer-chart specialization of
`ae_graphTrialGluedBase_round_cotangent_of_strict_nondeg` deriving nonzero
spatial position from positive radius almost everywhere. -/
theorem ae_graphTrialGluedBase_round_cotangent_of_strict_pos_nondeg
    {α L K ε J δ Cp : ℝ} {rate Ω : Angles}
    {S : Set Ray} {k m : Ray → ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    {F : ℝ × (TorusPhase × Space) → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (D : ℝ → Space →L[ℝ] ℝ)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hJ : 0 < J)
    (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) path v)
    (hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ Gc)
    (hk : Differentiable ℝ k) (hm : Differentiable ℝ m)
    (hlift : ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z)
    (hpos : ∀ᵐ s ∂volume, 0 < ‖(path s).2.1‖)
    (hstrict : ∀ᵐ s ∂volume, interiorSimilarityRadius α L K < ‖(path s).2.1‖)
    (hD : ∀ᵐ s ∂volume, D s (sphereNormalize (path s).2.1 : Space) ≠ 0) :
    let x := fun s ↦ (path s).2.1
    let ζ := fun s ↦ (path s).2.2
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let r := fun s ↦ 2 * (Real.log (1 + ‖x s‖) - F (0, (path s).1, x s))
    ∀ᵐ s ∂volume,
      (let H := fun q ↦ k q - v s * m q
       ∃ u d : Space,
         HasDerivAt (fun t ↦ (path t).2.1) u s ∧
         HasDerivAt (fun t ↦ (path t).2.2) d s ∧
         (∀ w : Space, ⟪u, w⟫ = fderiv ℝ H (path s) (0, 0, w)) ∧
         ∀ w : Space, ⟪d, w⟫ =
           -fderiv ℝ H (path s) (0, w, 0) + δ * v s * ⟪(path s).2.2, w⟫) ∧
      (let τ := ⟪ζ s, y s⟫ / D s (y s)
       let g := (InnerProductSpace.toDual ℝ Space).symm (D s)
       let η := (‖x s‖ / (J * √α)) • (ζ s - τ • g)
       (∃ θ : Angles,
         let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
         let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
         let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
         HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
           HasDerivAt (fun t ↦ J • y t) (J • dy) s) ∧
       ⟪J • y s, η⟫ = 0 ∧
       ∀ w : Space, ⟪ζ s, w⟫ = τ * D s w +
         √α * ⟪η, fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) (x s) w⟫) := by
  exact ae_graphTrialGluedBase_round_cotangent_of_strict_nondeg
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
    ((hpos.and hstrict).mono fun _ hp ↦ ⟨norm_pos_iff.mp hp.1, hp.2⟩) hD

/-- Open matching-annulus specialization of
`ae_graphTrialGluedBase_round_cotangent_of_overlap_nondeg` deriving nonzero
spatial position from positive radius almost everywhere. -/
theorem ae_graphTrialGluedBase_round_cotangent_of_overlap_pos_nondeg
    {α L K ε J δ Cp : ℝ} {rate Ω : Angles}
    {S : Set Ray} {k m : Ray → ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    {F : ℝ × (TorusPhase × Space) → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (D : ℝ → Space →L[ℝ] ℝ)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hJ : 0 < J)
    (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) path v)
    (hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ Gc)
    (hk : Differentiable ℝ k) (hm : Differentiable ℝ m)
    (hlift : ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z)
    (hpos : ∀ᵐ s ∂volume, 0 < ‖(path s).2.1‖)
    (hoverlap : ∀ᵐ s ∂volume,
      (nullPlaneCoords (α * L) 1 ‖(path s).2.1‖).2 ∈ Ioo (K / 2) (2 * K))
    (hD : ∀ᵐ s ∂volume, D s (sphereNormalize (path s).2.1 : Space) ≠ 0) :
    let x := fun s ↦ (path s).2.1
    let ζ := fun s ↦ (path s).2.2
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let r := fun s ↦ 2 * (Real.log (1 + ‖x s‖) - F (0, (path s).1, x s))
    ∀ᵐ s ∂volume,
      (let H := fun q ↦ k q - v s * m q
       ∃ u d : Space,
         HasDerivAt (fun t ↦ (path t).2.1) u s ∧
         HasDerivAt (fun t ↦ (path t).2.2) d s ∧
         (∀ w : Space, ⟪u, w⟫ = fderiv ℝ H (path s) (0, 0, w)) ∧
         ∀ w : Space, ⟪d, w⟫ =
           -fderiv ℝ H (path s) (0, w, 0) + δ * v s * ⟪(path s).2.2, w⟫) ∧
      (let τ := ⟪ζ s, y s⟫ / D s (y s)
       let g := (InnerProductSpace.toDual ℝ Space).symm (D s)
       let η := (‖x s‖ / (J * √α)) • (ζ s - τ • g)
       (∃ θ : Angles,
         let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
         let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
         let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
         HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
           HasDerivAt (fun t ↦ J • y t) (J • dy) s) ∧
       ⟪J • y s, η⟫ = 0 ∧
       ∀ w : Space, ⟪ζ s, w⟫ = τ * D s w +
         √α * ⟪η, fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) (x s) w⟫) := by
  exact ae_graphTrialGluedBase_round_cotangent_of_overlap_nondeg
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
    ((hpos.and hoverlap).mono fun _ hp ↦ ⟨norm_pos_iff.mp hp.1, hp.2⟩) hD

end NLW

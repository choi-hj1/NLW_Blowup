module

public import NLW.Acoustic.GraphGluedPathFieldsNext

/-! # Further path field specializations for the glued outer graph

This module extends `NLW.Acoustic.GraphGluedPathFieldsNext` with pointwise
Cartesian Hamiltonian equalities on the strict outer chart, the open matching
annulus, and their union, together with almost-everywhere Hamiltonian,
outer-chart radial/spherical derivative, and orthogonal round cotangent
specializations where the outer-region and radial-nondegeneracy conditions are
supplied almost everywhere.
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

/-- In Section 7.3, the Cartesian Hamiltonian formed from the glued slice agrees pointwise with that
of the outer slice on the union of the strict outer chart and the open matching annulus.
-/
theorem graphTrialGluedBase_cartesianHamiltonian_eq_outer
    {α L K ε a margin v : ℝ} {x ζ : Space} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : interiorSimilarityRadius α L K < ‖x‖ ∨
      (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        v * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    H ψ (a, x, ζ) = H ψout (a, x, ζ) :=
  (graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer
    hα hL hK hscale rate θ χ hmatch hx).self_of_nhds

/-- Strict outer-chart pointwise counterpart of
`graphTrialGluedBase_cartesianHamiltonian_eq_outer`. -/
theorem graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_strict
    {α L K ε a margin v : ℝ} {x ζ : Space} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : interiorSimilarityRadius α L K < ‖x‖) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        v * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    H ψ (a, x, ζ) = H ψout (a, x, ζ) :=
  (graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer
    hα hL hK hscale rate θ χ hmatch (Or.inl hx)).self_of_nhds

/-- Open matching-annulus pointwise counterpart of
`graphTrialGluedBase_cartesianHamiltonian_eq_outer`. -/
theorem graphTrialGluedBase_cartesianHamiltonian_eq_outer_of_overlap
    {α L K ε a margin v : ℝ} {x ζ : Space} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    (χ : Space → ℝ)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    let ψout := outerSimilarityGraph α L (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2))
    let H (f : ST → ℝ) (q : RayPhase Space) :=
      let d := fderiv ℝ f (q.1, q.2.1)
      Real.sqrt ⟪graphHighJetMetric margin χ d q.2.1 q.2.2, q.2.2⟫ -
        v * ⟪graphHighJetDrift margin χ d q.2.1, q.2.2⟫
    H ψ (a, x, ζ) = H ψout (a, x, ζ) :=
  (graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer_of_overlap
    hα hL hK hscale rate θ χ hmatch hx).self_of_nhds

/-- In Section 7.3, along an admissible ray with globally differentiable `k` and `m`, supplying
radial nondegeneracy `D s (y s) ≠ 0` almost everywhere on the outer/overlap region yields the
Cartesian Hamiltonian pairings together with the outer-chart radial/spherical derivatives and
orthogonal round cotangent decomposition without an explicit nondegeneracy guard in the conclusion.
-/
theorem ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_nondeg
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
    (hD : ∀ᵐ s ∂volume,
      (path s).2.1 ≠ 0 →
      (interiorSimilarityRadius α L K < ‖(path s).2.1‖ ∨
        (nullPlaneCoords (α * L) 1 ‖(path s).2.1‖).2 ∈ Ioo (K / 2) (2 * K)) →
      D s (sphereNormalize (path s).2.1 : Space) ≠ 0) :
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
      (x s ≠ 0 →
        (interiorSimilarityRadius α L K < ‖x s‖ ∨ κ s ∈ Ioo (K / 2) (2 * K)) →
        let τ := ⟪ζ s, y s⟫ / D s (y s)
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
  have h := ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
  filter_upwards [h, hD] with s hs hDs
  exact ⟨hs.1, fun hx₀ hreg ↦ hs.2 hx₀ hreg (hDs hx₀ hreg)⟩

/-- Strict outer-chart specialization of
`ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent` discharging
nonzero position, strict outer-chart membership, and radial nondegeneracy
almost everywhere along the ray. -/
theorem ae_graphTrialGluedBase_round_cotangent_of_strict_nondeg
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
    (hreg : ∀ᵐ s ∂volume,
      (path s).2.1 ≠ 0 ∧ interiorSimilarityRadius α L K < ‖(path s).2.1‖)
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
  have h := ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_strict
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
  filter_upwards [h, hreg, hD] with s hs hregs hDs
  exact ⟨hs.1, hs.2 hregs.1 hregs.2 hDs⟩

/-- Open matching-annulus specialization of
`ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent` discharging
nonzero position, overlap-annulus membership, and radial nondegeneracy almost
everywhere along the ray. -/
theorem ae_graphTrialGluedBase_round_cotangent_of_overlap_nondeg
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
    (hreg : ∀ᵐ s ∂volume,
      (path s).2.1 ≠ 0 ∧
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
  have h := ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_overlap
    D hα hL hK hJ hscale hmatch hpath hS hF hG hk hm hlift
  filter_upwards [h, hreg, hD] with s hs hregs hDs
  exact ⟨hs.1, hs.2 hregs.1 hregs.2 hDs⟩

end NLW

module

public import NLW.Acoustic.GraphGluedPathFields

/-! # Further path field combinations for the glued outer graph

This module extends `NLW.Acoustic.GraphGluedPathFields` with the overlap-annulus
counterpart of the outer Cartesian Hamiltonian germ identity, a combined
almost-everywhere theorem uniting the Cartesian Hamiltonian pairings with the
outer-chart radial/spherical derivatives and orthogonal round cotangent
decomposition, and strict-chart and overlap-annulus specializations of those
almost-everywhere statements.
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

/-- In Section 7.3, the Cartesian Hamiltonian formed from the glued slice equals that of the outer
slice on a neighborhood of any point in the open matching annulus `κ ∈ Ioo (K / 2) (2 * K)`.
-/
theorem graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer_of_overlap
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
    H ψ =ᶠ[𝓝 (a, x, ζ)] H ψout :=
  graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer
    hα hL hK hscale rate θ χ hmatch (Or.inr hx)

/-- In Section 7.3, along an admissible ray in the strict outer chart, both the Cartesian
Hamiltonian pairings and the outer-chart radial/spherical position derivatives hold almost
everywhere. -/
theorem ae_graphTrialGluedBase_round_position_and_hamiltonian_of_strict
    {α L K ε J δ Cp : ℝ} {rate Ω : Angles}
    {S : Set Ray} {k m : Ray → ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    {F : ℝ × (TorusPhase × Space) → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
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
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
    let x := fun s ↦ (path s).2.1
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
      (x s ≠ 0 → interiorSimilarityRadius α L K < ‖x s‖ →
        ∃ θ : Angles,
          let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
          let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
          let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
          HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
            HasDerivAt (fun t ↦ J • y t) (J • dy) s) := by
  intro x κ y r
  have h := ae_graphTrialGluedBase_round_position_and_hamiltonian
    (J := J) hα hL hK hscale hmatch hpath hS hF hG hk hm hlift
  filter_upwards [h] with s hs
  exact ⟨hs.1, fun hx₀ hstrict ↦ hs.2 hx₀ (Or.inl hstrict)⟩

/-- In Section 7.3, along an admissible ray in the open matching annulus, both the Cartesian
Hamiltonian pairings and the outer-chart radial/spherical position derivatives hold almost
everywhere. -/
theorem ae_graphTrialGluedBase_round_position_and_hamiltonian_of_overlap
    {α L K ε J δ Cp : ℝ} {rate Ω : Angles}
    {S : Set Ray} {k m : Ray → ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    {F : ℝ × (TorusPhase × Space) → ℝ}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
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
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
    let x := fun s ↦ (path s).2.1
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
      (x s ≠ 0 → κ s ∈ Ioo (K / 2) (2 * K) →
        ∃ θ : Angles,
          let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
          let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
          let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
          HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
            HasDerivAt (fun t ↦ J • y t) (J • dy) s) := by
  intro x κ y r
  have h := ae_graphTrialGluedBase_round_position_and_hamiltonian
    (J := J) hα hL hK hscale hmatch hpath hS hF hG hk hm hlift
  filter_upwards [h] with s hs
  exact ⟨hs.1, fun hx₀ hov ↦ hs.2 hx₀ (Or.inr hov)⟩

/-- In Section 7.3, along an admissible ray with globally differentiable `k` and `m`, the Cartesian
Hamiltonian pairings hold almost everywhere alongside the outer-chart radial/spherical derivatives
and orthogonal round cotangent decomposition with respect to any nondegenerate radial differential
`D`. -/
theorem ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent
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
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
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
        D s (y s) ≠ 0 →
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
  have hham := ae_torus_band_cartesian_hamiltonian_of_differentiable hpath hk hm
  have hrad := ae_graphTrialGluedBase_radial_and_round_cotangent
    D hα hL hK hJ hscale hmatch hpath hS hF hG hlift
  filter_upwards [hham, hrad] with s hs_ham hs_rad
  exact ⟨hs_ham, hs_rad⟩

/-- Strict outer-chart specialization of
`ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent`. -/
theorem ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_strict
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
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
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
      (x s ≠ 0 → interiorSimilarityRadius α L K < ‖x s‖ → D s (y s) ≠ 0 →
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
  filter_upwards [h] with s hs
  exact ⟨hs.1, fun hx₀ hstrict hD ↦ hs.2 hx₀ (Or.inl hstrict) hD⟩

/-- Open matching-annulus specialization of
`ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent`. -/
theorem ae_graphTrialGluedBase_hamiltonian_radial_and_round_cotangent_of_overlap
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
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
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
      (x s ≠ 0 → κ s ∈ Ioo (K / 2) (2 * K) → D s (y s) ≠ 0 →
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
  filter_upwards [h] with s hs
  exact ⟨hs.1, fun hx₀ hov hD ↦ hs.2 hx₀ (Or.inr hov) hD⟩

end NLW

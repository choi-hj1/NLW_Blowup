module

public import NLW.Acoustic.GraphGluedPathGeometry

/-! # Path field reductions for the glued outer graph

This module packages direct corollaries of the outer path geometry in
`NLW.Acoustic.GraphGluedPathGeometry`: region specializations of the outer
germ and Hamiltonian identities, global-differentiability forms of the
admissible Cartesian Hamiltonian pairings, combined radial-position and
round-cotangent decompositions along an admissible ray, and an explicit
small-parameter interval form of the uniform round packet cosine bound.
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

/-- The outer profile supplies the germ of the glued graph on the strict
outer chart `interiorSimilarityRadius α L K < ‖x‖`. -/
theorem graphTrialGluedBase_slice_eventuallyEq_outer_of_strict
    {α L K ε a : ℝ} {x : Space} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : interiorSimilarityRadius α L K < ‖x‖) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L
        (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) :=
  graphTrialGluedBase_slice_eventuallyEq_outer hα hL hK hscale rate θ hmatch (Or.inl hx)

/-- The outer profile supplies the germ of the glued graph throughout the
open matching annulus `κ ∈ Ioo (K / 2) (2 * K)`. -/
theorem graphTrialGluedBase_slice_eventuallyEq_outer_of_overlap
    {α L K ε a : ℝ} {x : Space} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L
        (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) :=
  graphTrialGluedBase_slice_eventuallyEq_outer hα hL hK hscale rate θ hmatch (Or.inr hx)

/-- In Section 7.3, the Cartesian Hamiltonian formed from the glued slice equals that of the outer
slice on a neighborhood of any point in the strict outer chart. -/
theorem graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer_of_strict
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
    H ψ =ᶠ[𝓝 (a, x, ζ)] H ψout :=
  graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer
    hα hL hK hscale rate θ χ hmatch (Or.inl hx)

/-- A Cartesian admissible path satisfies the two spatial Hamiltonian
pairings almost everywhere when `k` and `m` are globally differentiable,
discharging the pointwise differentiability hypotheses of
`ae_torus_band_cartesian_hamiltonian`. -/
theorem ae_torus_band_cartesian_hamiltonian_of_differentiable
    {S : Set Ray} {k m : Ray → ℝ}
    {Ω : Angles} {δ Cp : ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) path v)
    (hk : Differentiable ℝ k) (hm : Differentiable ℝ m) :
    ∀ᵐ s ∂volume,
      let H := fun q ↦ k q - v s * m q
      ∃ u d : Space,
        HasDerivAt (fun t ↦ (path t).2.1) u s ∧
        HasDerivAt (fun t ↦ (path t).2.2) d s ∧
        (∀ w : Space, ⟪u, w⟫ = fderiv ℝ H (path s) (0, 0, w)) ∧
        ∀ w : Space, ⟪d, w⟫ =
          -fderiv ℝ H (path s) (0, w, 0) + δ * v s * ⟪(path s).2.2, w⟫ :=
  ae_torus_band_cartesian_hamiltonian hpath (fun s ↦ hk (path s)) (fun s ↦ hm (path s))

/-- In Section 7.3, an admissible ray simultaneously satisfies the Cartesian Hamiltonian pairings
almost everywhere and, whenever it lies in the outer region away from the origin, the outer-chart
radial and spherical position derivative formulas. -/
theorem ae_graphTrialGluedBase_round_position_and_hamiltonian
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
      (x s ≠ 0 →
        (interiorSimilarityRadius α L K < ‖x s‖ ∨ κ s ∈ Ioo (K / 2) (2 * K)) →
        ∃ θ : Angles,
          let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
          let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
          let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
          HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
            HasDerivAt (fun t ↦ J • y t) (J • dy) s) := by
  intro x κ y r
  have hham := ae_torus_band_cartesian_hamiltonian_of_differentiable hpath hk hm
  have hpos := ae_graphTrialGluedBase_round_position
    (J := J) hα hL hK hscale hmatch hpath hS hF hG hlift
  filter_upwards [hham, hpos] with s hs_ham hs_pos
  exact ⟨hs_ham, hs_pos⟩

/-- In Section 7.3, along an admissible ray in the outer region, combining the outer-chart position
derivatives with `round_cotangent_pairing` yields almost everywhere both the radial/spherical
derivatives and the orthogonal round cotangent decomposition with respect to any nondegenerate
radial differential `D`. -/
theorem ae_graphTrialGluedBase_radial_and_round_cotangent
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
    (hlift : ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
    let x := fun s ↦ (path s).2.1
    let ζ := fun s ↦ (path s).2.2
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let r := fun s ↦ 2 * (Real.log (1 + ‖x s‖) - F (0, (path s).1, x s))
    ∀ᵐ s ∂volume, x s ≠ 0 →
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
        √α * ⟪η, fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) (x s) w⟫ := by
  intro x ζ κ y r
  have hpos := ae_graphTrialGluedBase_round_position
    (J := J) hα hL hK hscale hmatch hpath hS hF hG hlift
  filter_upwards [hpos] with s hs hx₀ hregion hD
  exact ⟨hs hx₀ hregion, round_cotangent_pairing hα hJ hx₀ (D s) hD⟩

/-- For Lemma 7.5, the uniform round packet cosine bound holds for all `ε` in an explicit interval
`Ioo 0 ε₀`. -/
theorem eventually_round_packet_cosine_gt_on_Ioo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}
    {c q B kMax c₁ d cA Λ J Cgrowth A n₀ δ : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hB : 1 ≤ B) (hk : 0 < kMax)
    (hc₁ : 0 < c₁) (hd : 0 < d) (hcA : 0 < cA)
    (hΛ : 0 < Λ) (hJ : 0 < J) (hδ : |δ| ≤ 1) (hA : 2 < A) (hn₀ : n₀ ≤ 1 / 2)
    (hAforce : kMax ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (hangular : (B ^ 3 / (2 * Λ) + (B ^ 2 + 3 * B) * B / J) *
      (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let α := Real.exp (-c / ε ^ q)
      ∃ T > 0,
        ∀ (jet : ℝ → PacketRayJet E) (τ κ v : ℝ → ℝ) (η : ℝ → E)
          (y : ℝ → Metric.sphere (0 : E) J) (center : ι → Metric.sphere (0 : E) J),
        κ 0 ≤ 2 →
        (jet 0).C * (2 * c₁) ^ 2 ≤ 3 / 4 →
        ContinuousOn κ (Icc 0 T) →
        AbsolutelyContinuousOnInterval τ 0 T →
        AbsolutelyContinuousOnInterval η 0 T →
        (∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j)) →
        (∀ s ∈ Icc 0 T, κ s ≤ A →
          let j := jet s
          |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
            1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
            ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
            |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α) →
        (∀ s ∈ Icc 0 T, κ s ≤ A → Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C) →
        (∀ s ∈ Icc 0 T, κ s ≤ A →
          (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) →
          (jet s).Cr ≤ -(cA * ε ^ 2 / α)) →
        (∀ s ∈ Icc 0 T, κ s ≤ A → (jet s).magnitude α (τ s, η s) ∈ Icc 1 kMax) →
        (∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
          let j := jet s
          let p := (τ s, η s)
          ∃ (dy dη : E) (dτ : ℝ),
            HasDerivAt (fun t ↦ (y t : E)) dy s ∧ HasDerivAt τ dτ s ∧
            HasDerivAt η dη s ∧
            (∀ w : E, ⟪dy, w⟫ =
              fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
            (∀ (r : ℝ) (w : E),
              dτ * r + √α * ⟪dη + (⟪dy, η s⟫ / J ^ 2) • (y s : E), w⟫ =
                -deriv (j.baseHamiltonian α (v s) p r w) 0 +
                δ * v s * (τ s * r + √α * ⟪η s, w⟫))) →
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T →
        n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  have h := eventually_round_packet_cosine_gt (E := E) (ι := ι)
    hc hq hB hk hc₁ hd hcA hΛ hJ hδ hA hn₀ hAforce hangular
  obtain ⟨U, hUopen, h0U, hsub⟩ := mem_nhdsWithin.mp h
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  refine ⟨ε₀, hε₀, fun ε hε ↦ hsub ⟨hball ?_, hε.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
  exact hε.2

end NLW

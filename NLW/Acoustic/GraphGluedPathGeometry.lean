module

public import NLW.Acoustic.GraphFrozenRayGeometry
public import NLW.Acoustic.GraphOuterRayIdentification
public import NLW.Acoustic.GraphNullExcursionCap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Outer path geometry of the glued graph

The outer slice gives the Cartesian Hamiltonian germ, including in the
matching annulus. The round position is differentiated along an admissible
ray, and the round cotangent pairing is computed at fixed clock. The
packet window is uniform over round segments satisfying its slab bounds.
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
outer chart and throughout the open matching annulus. -/
theorem graphTrialGluedBase_slice_eventuallyEq_outer
    {α L K ε a : ℝ} {x : Space} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : interiorSimilarityRadius α L K < ‖x‖ ∨
      (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L
        (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) := by
  rcases hx with hx | hx
  · rw [graphTrialGluedBase_slice]
    exact seed_similarity_graph_eventuallyEq_outer hx
  · exact graphTrialGluedBase_slice_eventuallyEq_outer_on_overlap
      hα hL hK hscale rate θ hmatch hx

/-- In Section 7.3, the Cartesian Hamiltonian formed from the glued slice can be differentiated
using the outer slice throughout the open matching annulus. -/
theorem graphTrialGluedBase_cartesianHamiltonian_eventuallyEq_outer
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
    H ψ =ᶠ[𝓝 (a, x, ζ)] H ψout := by
  intro ψ ψout H
  have hg : ψ =ᶠ[𝓝 (a, x)] ψout :=
    graphTrialGluedBase_slice_eventuallyEq_outer hα hL hK hscale rate θ hmatch hx
  let base : RayPhase Space → ST := fun q ↦ (q.1, q.2.1)
  have hbase : Continuous base := continuous_fst.prodMk continuous_snd.fst
  have hj := (hg.fderiv (𝕜 := ℝ)).comp_tendsto
    (hbase.continuousAt (x := (a, x, ζ)))
  filter_upwards [hj] with q hq
  change fderiv ℝ ψ (q.1, q.2.1) = fderiv ℝ ψout (q.1, q.2.1) at hq
  simp only [H, hq]

/-- In Section 7.3, the null radial coordinate and the round position of a Cartesian path are
obtained by differentiating the glued profile and the radial normalization. -/
theorem hasDerivAt_graphTrialGluedBase_round_position
    {α L K ε J t a' : ℝ} {rate θ : Angles}
    {a : ℝ → ℝ} {x : ℝ → Space} {x' : Space}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (ha : HasDerivAt a a' t) (hx : HasDerivAt x x' t) (hx₀ : x t ≠ 0) :
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let κ' := (-2 / (α * L * (1 + ‖x t‖) ^ 2)) * ⟪y t, x'⟫
    let y' := ‖x t‖⁻¹ • (x' - ⟪y t, x'⟫ • y t)
    let z := fun s : ℝ ↦ (a s • rate + θ, κ s, y s)
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    (interiorSimilarityRadius α L K < ‖x t‖ ∨ κ t ∈ Ioo (K / 2) (2 * K)) →
    DifferentiableAt ℝ Gc (z t) →
    HasDerivAt (fun s ↦ 2 * (Real.log (1 + ‖x s‖) - ψ (a s, x s)))
      (-2 * α * fderiv ℝ Gc (z t) (a' • rate, κ', y')) t ∧
    HasDerivAt (fun s ↦ J • y s) (J • y') t := by
  intro κ y κ' y' z ψ hregion hG
  have hn : HasDerivAt (fun s ↦ ‖x s‖) ⟪y t, x'⟫ t :=
    (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx₀).comp_hasDerivAt t hx
  have hn₁ : 1 + ‖x t‖ ≠ 0 := by positivity
  have hκ : HasDerivAt κ κ' t := by
    have h := HasDerivAt.comp_of_eq
      (h := fun s : ℝ ↦ ‖x s‖)
      (h₂ := fun u : ℝ ↦ (nullPlaneCoords (α * L) 1 u).2)
      t (hasDerivAt_nullPlaneCoords_snd_unit (mul_pos hα hL).ne' hn₁) hn rfl
    simpa only [Function.comp_def, κ, κ'] using h
  have hy : HasDerivAt y y' t := by
    apply ((hasFDerivAt_sphereNormalize hx₀).comp_hasDerivAt t hx).congr_deriv
    simp only [y, y', smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hz : HasDerivAt z (a' • rate, κ', y') t :=
    ((ha.smul_const rate).add_const θ).prodMk (hκ.prodMk hy)
  refine ⟨?_, hy.const_smul J⟩
  have hgerm := (graphTrialGluedBase_slice_eventuallyEq_outer
    hα hL hK hscale rate θ hmatch hregion).comp_tendsto (ha.prodMk hx).continuousAt
  have hd := (hG.hasFDerivAt.comp_hasDerivAt t hz).const_mul (-2 * α)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hgerm] with s hs
  change ψ (a s, x s) = α * Gc (z s) + Real.log (1 + ‖x s‖) at hs
  change 2 * (Real.log (1 + ‖x s‖) - ψ (a s, x s)) = -2 * α * Gc (z s)
  rw [hs]
  ring

/-- In Section 7.3, the radial primitive and spherical position of an admissible ray have the outer
chart derivatives almost everywhere in the outer region. The centered orbit through the current
phase suffices to compute these derivatives. -/
theorem ae_graphTrialGluedBase_round_position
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
    (hlift : ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) z) :
    let x := fun s ↦ (path s).2.1
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let r := fun s ↦ 2 * (Real.log (1 + ‖x s‖) - F (0, (path s).1, x s))
    ∀ᵐ s ∂volume, x s ≠ 0 →
      (interiorSimilarityRadius α L K < ‖x s‖ ∨ κ s ∈ Ioo (K / 2) (2 * K)) →
      ∃ θ : Angles,
        let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
        let dκ := (-2 / (α * L * (1 + ‖x s‖) ^ 2)) * ⟪y s, u⟫
        let dy := ‖x s‖⁻¹ • (u - ⟪y s, u⟫ • y s)
        HasDerivAt r (-2 * α * fderiv ℝ Gc (θ, κ s, y s) ((-v s) • rate, dκ, dy)) s ∧
          HasDerivAt (fun t ↦ J • y t) (J • dy) s := by
  intro x κ y r
  filter_upwards [hpath.2.2.2.2.1] with s hs
  intro hx₀ hregion
  rw [torusRayVelocity_apply] at hs
  let u := torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s)
  have hx : HasDerivAt x u s := hs.snd.fst
  obtain ⟨θ, hθ⟩ := hlift (path s).1 (hS (path s) (hpath.1 (mem_univ s)))
  let a := fun t : ℝ ↦ -v s * (t - s)
  have ha₀ : a s = 0 := by simp only [a, sub_self, mul_zero]
  have ha : HasDerivAt a (-v s) s := by
    simpa only [a, mul_one] using ((hasDerivAt_id' s).sub_const s).const_mul (-v s)
  have hh := hasDerivAt_graphTrialGluedBase_round_position (J := J) (θ := θ)
    (rate := rate) hα hL hK hscale hmatch ha hx hx₀ hregion (hG _)
  let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
  let d := fderiv ℝ F (0, (path s).1, x s)
  let w : ℝ × (TorusPhase × Space) :=
    (0, -v s • torusAngularVelocity Ω (path s).1, u)
  have hf : HasFDerivAt F d (0, (path s).1, x s) := (hF _).hasFDerivAt
  have hactual : HasDerivAt (fun t ↦ F (0, (path t).1, x t)) (d w) s :=
    hf.comp_hasDerivAt s ((hasDerivAt_const s (0 : ℝ)).prodMk (hs.fst.prodMk hx))
  have ho := hasDerivAt_graph_signed_torus_orbit Ω (path s).1 0
  rw [graph_signed_torus_orbit_zero] at ho
  have horbit : HasDerivAt (fun t ↦ graphSignedTorusOrbit Ω (path s).1 (a t))
      (-v s • torusAngularVelocity Ω (path s).1) s :=
    ho.scomp_of_eq s ha ha₀.symm
  have hfo : HasFDerivAt F d (0, graphSignedTorusOrbit Ω (path s).1 (a s), x s) := by
    simpa only [ha₀, graph_signed_torus_orbit_zero] using hf
  have hlocal : HasDerivAt (fun t ↦ ψ (a t, x t)) (d w) s := by
    have h := hfo.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : ℝ)).prodMk (horbit.prodMk hx))
    have he : (fun t ↦ F (0, graphSignedTorusOrbit Ω (path s).1 (a t), x t)) =
        fun t ↦ ψ (a t, x t) := funext fun t ↦ hθ (a t, x t)
    rw [← he]
    exact h
  have hn : HasDerivAt (fun t ↦ ‖x t‖) ⟪y s, u⟫ s :=
    (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx₀).comp_hasDerivAt s hx
  have hpos : 1 + ‖x s‖ ≠ 0 := by positivity
  have hlog := (hn.const_add 1).log hpos
  have hderiv := ((hlog.fun_sub hlocal).const_mul (2 : ℝ)).unique hh.1
  have hr := ((hlog.fun_sub hactual).const_mul (2 : ℝ)).congr_deriv hderiv
  refine ⟨θ, ?_, hh.2⟩
  simpa only [r, κ, y, u, ha₀, zero_smul, zero_add] using hr

/-- In Section 7.3, the Cartesian covector separates into a coefficient of the radial differential
and a tangent angular covector in the round metric. Here `D` is the spatial differential of the
radial coordinate at fixed clock. -/
theorem round_cotangent_pairing {α J : ℝ} {x ζ : Space}
    (hα : 0 < α) (hJ : 0 < J) (hx : x ≠ 0) (D : Space →L[ℝ] ℝ) :
    let n := (sphereNormalize x : Space)
    let τ := ⟪ζ, n⟫ / D n
    let g := (InnerProductSpace.toDual ℝ Space).symm D
    let η := (‖x‖ / (J * √α)) • (ζ - τ • g)
    D n ≠ 0 →
    ⟪J • n, η⟫ = 0 ∧
      ∀ w : Space, ⟪ζ, w⟫ = τ * D w +
        √α * ⟪η, fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) x w⟫ := by
  intro n τ g η hD
  let h : Space := ζ - τ • g
  have hgn (w : Space) : ⟪g, w⟫ = D w := InnerProductSpace.toDual_symm_apply
  have htan : ⟪h, n⟫ = 0 := by
    simp only [h, inner_sub_left, real_inner_smul_left, hgn, τ]
    rw [div_mul_cancel₀ _ hD, sub_self]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsqrt : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  refine ⟨?_, ?_⟩
  · change ⟪J • n, (‖x‖ / (J * √α)) • h⟫ = 0
    have hnormal : ⟪n, h⟫ = 0 := (real_inner_comm h n).trans htan
    simp only [real_inner_smul_left, real_inner_smul_right, hnormal, mul_zero]
  · intro w
    have hY : fderiv ℝ (fun z : Space ↦ J • (sphereNormalize z : Space)) x w =
        (J * ‖x‖⁻¹) • (w - ⟪n, w⟫ • n) := by
      have hd := (hasFDerivAt_sphereNormalize hx).const_smul J
      have he : J • (fun z : Space ↦ (sphereNormalize z : Space)) =
          (fun z : Space ↦ J • (sphereNormalize z : Space)) := by
        funext z
        rfl
      rw [he] at hd
      rw [hd.fderiv]
      simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, n, smul_smul]
    rw [hY]
    change ⟪ζ, w⟫ = τ * D w +
      √α * ⟪(‖x‖ / (J * √α)) • h, (J * ‖x‖⁻¹) • (w - ⟪n, w⟫ • n)⟫
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      htan, mul_zero, sub_zero]
    rw [show √α * ((J * ‖x‖⁻¹) * ((‖x‖ / (J * √α)) * ⟪h, w⟫)) = ⟪h, w⟫ by
      field_simp [hJ.ne', hsqrt, hnorm] <;> ring]
    simp only [h, inner_sub_left, real_inner_smul_left, hgn]
    ring

/-- A Cartesian admissible path satisfies the two spatial Hamiltonian
pairings almost everywhere, with the torus phase held fixed in the symbol
derivatives. -/
theorem ae_torus_band_cartesian_hamiltonian
    {S : Set Ray} {k m : Ray → ℝ}
    {Ω : Angles} {δ Cp : ℝ} {path : ℝ → Ray} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) path v)
    (hk : ∀ s, DifferentiableAt ℝ k (path s)) (hm : ∀ s, DifferentiableAt ℝ m (path s)) :
    ∀ᵐ s ∂volume,
      let H := fun q ↦ k q - v s * m q
      ∃ u d : Space,
        HasDerivAt (fun t ↦ (path t).2.1) u s ∧
        HasDerivAt (fun t ↦ (path t).2.2) d s ∧
        (∀ w : Space, ⟪u, w⟫ = fderiv ℝ H (path s) (0, 0, w)) ∧
        ∀ w : Space, ⟪d, w⟫ =
          -fderiv ℝ H (path s) (0, w, 0) + δ * v s * ⟪(path s).2.2, w⟫ := by
  filter_upwards [hpath.2.2.2.2.1] with s hs
  dsimp only
  rw [torusRayVelocity_apply] at hs
  have hd : fderiv ℝ (fun q : Ray ↦ k q - v s * m q) (path s) =
      fderiv ℝ k (path s) - v s • fderiv ℝ m (path s) :=
    ((hk s).hasFDerivAt.sub ((hm s).hasFDerivAt.const_mul (v s))).fderiv
  refine ⟨_, _, hs.snd.fst, hs.snd.snd, ?_, ?_⟩
  · intro w
    change ⟪torusRayFiberGrad k (path s) - v s • torusRayFiberGrad m (path s), w⟫ =
      fderiv ℝ (fun q : Ray ↦ k q - v s * m q) (path s) (0, 0, w)
    rw [hd]
    simp only [inner_sub_left, real_inner_smul_left, torus_ray_inner_fiberGrad,
      sub_apply, smul_apply, smul_eq_mul]
  · intro w
    change ⟪-torusRayBaseGrad k (path s) + v s • torusRayBaseGrad m (path s) +
        (δ * v s) • (path s).2.2, w⟫ =
      -fderiv ℝ (fun q : Ray ↦ k q - v s * m q) (path s) (0, w, 0) +
        δ * v s * ⟪(path s).2.2, w⟫
    rw [hd]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left, torus_ray_inner_baseGrad,
      sub_apply, smul_apply, smul_eq_mul]
    ring

/-- In Section 7.3, the canonical equations transport through a cotangent chart once the Hamiltonian
germs are identified. The chart domain can include the clock coordinate. -/
theorem ae_ray_chart_hamiltonian_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ Ψ : E → E} {HC HR : ℝ → E × StrongDual ℝ E → ℝ}
    {x : ℝ → E} {p : ℝ → StrongDual ℝ E} {u : ℝ → E}
    {dp : ℝ → StrongDual ℝ E} {scale : ℝ → ℝ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval (fun s ↦ (x s, p s)) a b)
    (hΦ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 1 Φ (x s))
    (hΨ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 2 Ψ (Φ (x s)))
    (hinv : ∀ s ∈ uIcc a b, ∀ w, fderiv ℝ Φ (x s) (fderiv ℝ Ψ (Φ (x s)) w) = w) :
    let y := Φ ∘ x
    let q := fun s ↦ (p s).comp (fderiv ℝ Ψ (y s))
    let pull := fun z : E × StrongDual ℝ E ↦ (Φ z.1, z.2.comp (fderiv ℝ Ψ (Φ z.1)))
    (∀ᵐ s ∂volume.restrict (uIcc a b),
      HC s =ᶠ[𝓝 (x s, p s)] HR s ∘ pull) →
    (∀ᵐ s ∂volume.restrict (uIcc a b), HasDerivAt x (u s) s ∧ HasDerivAt p (dp s) s ∧
      DifferentiableAt ℝ (HR s) (y s, q s) ∧
      (∀ ζ : StrongDual ℝ E, ζ (u s) = fderiv ℝ (HC s) (x s, p s) (0, ζ)) ∧
      (∀ w, dp s w = -fderiv ℝ (HC s) (x s, p s) (w, 0) + scale s * p s w)) →
    AbsolutelyContinuousOnInterval (fun s ↦ (y s, q s)) a b ∧
      ∀ᵐ s ∂volume.restrict (uIcc a b), ∃ dy dq, HasDerivAt y dy s ∧ HasDerivAt q dq s ∧
        (∀ ζ : StrongDual ℝ E, ζ dy = fderiv ℝ (HR s) (y s, q s) (0, ζ)) ∧
        ∀ w, dq w = -fderiv ℝ (HR s) (y s, q s) (w, 0) + scale s * q s w := by
  intro y q pull hgerm hcart
  apply ae_ray_chart_hamiltonian (H := HR) (u := u) (p' := dp) (scale := scale)
    hac hΦ hΨ hinv
  filter_upwards [hgerm, hcart] with s hg hs
  obtain ⟨hx, hp, hdiff, hvel, hforce⟩ := hs
  refine ⟨hx, hp, hdiff, ?_, ?_⟩
  · intro ζ
    rw [← hg.fderiv_eq]
    exact hvel ζ
  · intro w
    rw [← hg.fderiv_eq]
    exact hforce w

/-- For Lemma 7.5, the packet window excludes small radial cosine on a round Hamiltonian segment.
The window depends on the slab momentum cap and the packet constants, uniformly over all paths and
independently of the complete path's magnitude bound. -/
theorem eventually_round_packet_cosine_gt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}
    {c q B kMax c₁ d cA Λ J Cgrowth A n₀ δ : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hB : 1 ≤ B) (hk : 0 < kMax)
    (hc₁ : 0 < c₁) (hd : 0 < d) (hcA : 0 < cA)
    (hΛ : 0 < Λ) (hJ : 0 < J) (hδ : |δ| ≤ 1) (hA : 2 < A) (hn₀ : n₀ ≤ 1 / 2)
    (hAforce : kMax ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (hangular : (B ^ 3 / (2 * Λ) + (B ^ 2 + 3 * B) * B / J) *
      (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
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
  have hwindow := eventually_frozen_packet_window
    (Z := 2 * (1 + B ^ 2)) (speedMax := B ^ 2 + 3 * B)
    hc hq (zero_lt_one.trans_le hB) hk hc₁ hd hcA hangular
  filter_upwards [eventually_mem_nhdsWithin, hwindow] with ε hε hw
  intro α
  obtain ⟨T, hT, hlength, hturn, hdrift, hforce, hgap⟩ := hw
  refine ⟨T, hT, ?_⟩
  intro jet τ κ v η y center hκ₀ hsize hκ hτ hη hcenters hcoeff hgrowth hout hmag hham hpos
  have hε₀ : 0 < ε := hε
  have hα : 0 < α := Real.exp_pos _
  have hα₁ : α ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hε₀.le q))
  have hmagnitude (s : ℝ) (hs : s ∈ Icc 0 T) (hAs : κ s ≤ A) :
      0 < (jet s).magnitude α (τ s, η s) ∧ (jet s).magnitude α (τ s, η s) ≤ kMax :=
    ⟨zero_lt_one.trans_le (hmag s hs hAs).1, (hmag s hs hAs).2⟩
  have hstart := (hmag 0 ⟨le_rfl, hT.le⟩ (hκ₀.trans hA.le)).1
  exact packet_ray_cosine_gt_of_round_bounded_momentum
    (c₅ := 1) (Cnear := (jet 0).C) jet τ κ v η y center
    hα hα₁ hΛ hJ hB hδ hc₁ zero_lt_one hk hcA hd hT.le hA hn₀ hκ₀ le_rfl
    (by simpa only [one_pow, mul_one] using hsize) hκ hτ hη hcenters hcoeff hgrowth
    hAforce hout hmagnitude hstart hham hpos hlength hturn hdrift hforce hgap

end NLW

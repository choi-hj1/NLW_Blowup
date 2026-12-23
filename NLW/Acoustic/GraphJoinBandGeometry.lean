module

public import NLW.Acoustic.GraphSignedNullArc
public import NLW.Acoustic.GraphTrialFrozenBase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-! # Ray geometry of the frozen graph

`TorusBandGeometry` has the coordinates `cosine`, `escape`, `primitive`, the
axis data `axisNeighborhood`, `axisDirection`, `axisSpeed`, and constants
`n₀`, `γ`, `c₄`, `escapeLower`, `primitiveBound`, `speedLower`, `coneError`.
Its conditions are `n₀_pos`, `γ_pos`, `speedLower_pos`, `cone_narrow`,
`axis_open`, `axis_mem`, `direction_continuousAt`, `direction_unit`,
`cosine_eq_cartesian`, `axis_cone`, `cosine_smooth`, `escape_smooth`,
`primitive_smooth`, `escape_lower`, `primitive_bound`, `cosine_slope`,
`escape_slope`, and `primitive_slope`.

The fixed-sign comparison uses only timelike and slope margins once the
embedded phase is identified with the frozen base. The axis cone follows
from the negative spatial principal block at the center. The inner radial
coordinate and outer primitive below are not patched.

In Lemma 7.5, the packet-region exclusion is an estimate on complete trajectories, not a pointwise
cosine slope for every control. The pointwise `cosine_slope` on the whole band is not obtained here;
neither are `escape_slope`, `primitive_slope`, or the resolved class (ii) error budgets. The
pathwise interface for using the packet exclusion is `graph_positive_ray_oriented_control_liminf`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Ray" => TorusRayPhase Space

private theorem exists_sin_cos_of_unit_pair {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    ∃ a : ℝ, p = (Real.sin a, Real.cos a) := by
  have hb : p.2 ^ 2 ≤ 1 := by linarith only [hp, sq_nonneg p.1]
  have hlo : -1 ≤ p.2 := by nlinarith only [hb, sq_nonneg (p.2 + 1)]
  have hhi : p.2 ≤ 1 := by nlinarith only [hb, sq_nonneg (p.2 - 1)]
  have hc := Real.cos_arccos hlo hhi
  have hs : Real.sin (Real.arccos p.2) = |p.1| := by
    rw [Real.sin_arccos, show 1 - p.2 ^ 2 = p.1 ^ 2 by linarith only [hp], Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ p.1
  · exact ⟨_, Prod.ext (by rw [hs, abs_of_nonneg h]) hc.symm⟩
  · refine ⟨-Real.arccos p.2, Prod.ext ?_ ?_⟩
    · rw [Real.sin_neg, hs, abs_of_neg (lt_of_not_ge h), neg_neg]
    · rw [Real.cos_neg, hc]

/-- A pointwise identification in sine-cosine coordinates identifies every
centered orbit of the real-angle base. The factors `ν` convert its periods
to `2π`; the embedded frequencies must include the same factors. -/
theorem graph_frozen_base_centered_orbit
    {F : ℝ × (TorusPhase × Space) → ℝ} {base : Angles × Space → ℝ}
    {rate ν : Angles} (hν₁ : ν.1 ≠ 0) (hν₂ : ν.2 ≠ 0)
    (hLift : ∀ θ x, F (0, ((Real.sin (ν.1 * θ.1), Real.cos (ν.1 * θ.1)),
      (Real.sin (ν.2 * θ.2), Real.cos (ν.2 * θ.2))), x) = base (θ, x)) :
    ∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ST,
      F (0, graphSignedTorusOrbit (ν.1 * rate.1, ν.2 * rate.2) p z.1, z.2) =
        graphTrialBallSlowSlice rate θ base z := by
  intro p hp
  obtain ⟨a, ha⟩ := exists_sin_cos_of_unit_pair hp.1
  obtain ⟨b, hb⟩ := exists_sin_cos_of_unit_pair hp.2
  let θ : Angles := (a / ν.1, b / ν.2)
  refine ⟨θ, fun z ↦ ?_⟩
  rw [graphTrialBallSlowSlice, ← hLift]
  have hrot (v n t : ℝ) (hn : n ≠ 0) (x : ℝ) :
      signedGraphCircleRotate (Real.sin x, Real.cos x) ((n * v) * t) =
        (Real.sin (n * (t * v + x / n)), Real.cos (n * (t * v + x / n))) := by
    rw [show n * (t * v + x / n) = x + (n * v) * t by
      rw [mul_add, mul_div_cancel₀ _ hn]; ring]
    simp only [signedGraphCircleRotate, Real.sin_add, Real.cos_add]
  simp only [graphSignedTorusOrbit, ha, hb, θ, hrot _ _ _ hν₁, hrot _ _ _ hν₂]
  rfl

/-- Transfer the endpoint's gap and lower slope to the embedded graph jet.
In particular the normalized principal denominator is at least `η²`. -/
theorem graph_high_geometry_of_centered_slice
    {F : ℝ × (TorusPhase × Space) → ℝ} {base : Angles × Space → ℝ}
    {rate Ω : Angles} {δ η R w₀ : ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F) (hη : 0 < η) (hw₀ : 0 < w₀)
    (hLift : ∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = graphTrialBallSlowSlice rate θ base z)
    (hgeom : ∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, x)) :
    ∀ p ∈ torusPhaseSet, ∀ x ∈ ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ η ^ 2 ≤ graphHighJetPrincipal d x 0 0 := by
  intro p hp x hx d g
  obtain ⟨θ, hθ⟩ := hLift p hp
  let ψ := graphTrialBallSlowSlice rate θ base
  have hjet : HasFDerivAt ψ d (0, x) := by
    have hh := hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0)
      (z := ((0 : ℝ), x))
      (by simpa only [mul_zero, zero_div] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (hasDerivAt_graph_signed_torus_orbit Ω p 0)
      (hF.differentiable (by simp) _)
    rw [graph_signed_torus_orbit_zero] at hh
    rwa [show (fun z : ST ↦ F (0, graphSignedTorusOrbit Ω p z.1, z.2)) = ψ from
      funext hθ] at hh
  have hspace : (fun y ↦ F (0, p, y)) = fun y ↦ ψ (0, y) := by
    funext y
    simpa only [graph_signed_torus_orbit_zero] using hθ (0, y)
  have hspace' : (fun y ↦ ψ (0, y)) = fun y ↦ base (θ, y) := by
    funext y
    simp only [ψ, graphTrialBallSlowSlice, zero_smul, zero_add]
  obtain ⟨hgap, hlo⟩ := hgeom θ x hx
  have hr : η ^ 2 ≤ physicalGraphRadicand ψ (0, x) :=
    sq_le_physicalGraphRadicand_of_timelike_gap hη.le (by simpa only [hspace'] using hgap)
  have hs : phaseGraphSlope 1 ψ (0, x) = 1 + d (1, 0) := by
    rw [phaseGraphSlope, one_mul, hjet.fderiv]
  refine ⟨by simpa only [g, hspace, hspace'] using hgap, hs ▸ hlo, ?_⟩
  rw [← hjet.fderiv, graph_high_jet_time_time_eq_radicand hjet.differentiableAt
    (hw₀.trans_le hlo).ne' ((sq_nonneg η).trans hr)]
  exact hr

/-- For (7.5) and its use in Section 8.10, the endpoint margins give the uniform fixed-sign
comparison on the ball where the spatial cutoff is one. `hLift` identifies the embedded phase with
the real-angle frozen base on each centered orbit. The principal cutoff margin is chosen to be `η²`;
it is not an additional geometric assumption. -/
theorem graphTrialFrozenBase_high_signed_null_arc
    {F : ℝ × (TorusPhase × Space) → ℝ} {α L K ε δ R η : ℝ}
    {Ω₀ Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P U : Angles × ℝ × Space → ℝ} {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ) (hη : 0 < η)
    (hcutoff : ∀ x ∈ ball (0 : Space) R, χ x = 1)
    (hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ ball (0 : Space) R ∧ q.2.2 ≠ 0) :
    let base := graphTrialFrozenBase α L K ε Ω₀ H d Gb gb P U
    let slice := fun θ ↦ graphTrialBallSlowSlice (ε⁻¹ • Ω₀) θ base
    (∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = slice θ z) →
    (∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧
      1 / 2 ≤ phaseGraphSlope 1 (slice θ) (0, x)) →
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let k := graphHamiltonianK b
    let m := graphHamiltonianM B
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ (y : ℝ → Ray) (s t σ : ℝ), s ≠ t →
        (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
        AbsolutelyContinuousOnInterval y s t →
        (∀ᵐ u ∂volume.restrict (uIcc s t),
          HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
        Nonempty (HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀) := by
  intro base slice hLift hgeom
  let w : TorusPhase × Space → ℝ := fun p ↦ 1 + graphHighPhaseJet F δ Ω (0, p) (1, 0)
  have hw : Continuous w := continuous_const.add
    (((contDiff_graphHighPhaseJet (n := 2) hF δ Ω).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  have hcompact := isCompact_torusPhaseSet.prod (isCompact_closedBall (0 : Space) R)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hw.continuousOn
  refine graph_high_signed_null_arc (w₀ := 1 / 2) (w₁ := max 1 B)
    hF hF₀ hχ hη (half_pos zero_lt_one) (zero_lt_one.trans_le (le_max_left _ _))
    (pow_pos hη 2) hcutoff hS ?_
  intro p hp x hx
  obtain ⟨hg, hlo, hP⟩ := graph_high_geometry_of_centered_slice (δ := δ) hF hη
    (half_pos zero_lt_one) hLift hgeom p hp x hx
  refine ⟨hg, hlo, ?_, hP⟩
  have hb := hB (p, x) ⟨hp, ball_subset_closedBall hx⟩
  rw [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans (hb.trans (le_max_right _ _))

/-- Cartesian axis neighborhood, using a radius `r` and omitting the zero
covector. The restriction on the covector is harmless on the positive bands. -/
@[expose] def graphBandAxisNeighborhood (r : ℝ) : Set Ray :=
  {q | ‖q.2.1‖ < r ∧ q.2.2 ≠ 0}

/-- Cartesian covector direction for the axis cone. -/
@[expose] noncomputable def graphBandAxisDirection (q : Ray) : Space :=
  ‖q.2.2‖⁻¹ • q.2.2

/-- Cartesian radial projection, used before patching to the outer frame. -/
@[expose] noncomputable def graphBandCartesianCosine (q : Ray) : ℝ :=
  ⟪graphBandAxisDirection q, q.2.1⟫_ℝ / ‖q.2.1‖

/-- The axis domain is open and contains all center states with nonzero
covector. The Cartesian direction is continuous and unit on this domain. -/
theorem graph_band_axis_coordinates {r : ℝ} (hr : 0 < r) :
    IsOpen (graphBandAxisNeighborhood r) ∧
    (∀ q : Ray, q.2.1 = 0 → q.2.2 ≠ 0 → q ∈ graphBandAxisNeighborhood r) ∧
    ∀ q ∈ graphBandAxisNeighborhood r,
      ContinuousAt graphBandAxisDirection q ∧ ‖graphBandAxisDirection q‖ = 1 := by
  refine ⟨(isOpen_lt continuous_snd.fst.norm continuous_const).inter
    (isOpen_ne.preimage continuous_snd.snd), ?_, ?_⟩
  · intro q hq hξ
    exact ⟨by simpa only [hq, norm_zero] using hr, hξ⟩
  · intro q hq
    have hn : ‖q.2.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq.2
    refine ⟨(continuous_snd.snd.norm.continuousAt.inv₀ hn).smul
      continuous_snd.snd.continuousAt, ?_⟩
    rw [graphBandAxisDirection, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

/-- The Cartesian radial cosine is regular away from the center and the zero
covector. Its Cartesian formula also defines it on the axis neighborhood. -/
theorem contDiffAt_graph_band_cartesian_cosine {q : Ray}
    (hx : q.2.1 ≠ 0) (hξ : q.2.2 ≠ 0) : ContDiffAt ℝ 1 graphBandCartesianCosine q := by
  have hpos : ContDiffAt ℝ 1 (fun q : Ray ↦ q.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
  have hcov : ContDiffAt ℝ 1 (fun q : Ray ↦ q.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
  have hdir : ContDiffAt ℝ 1 graphBandAxisDirection q :=
    (hcov.norm ℝ hξ).inv (norm_ne_zero_iff.mpr hξ) |>.smul hcov
  exact (hdir.inner ℝ hpos).div (hpos.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- An escape coordinate for the inner Cartesian chart. -/
theorem graph_band_radius_regular {q : Ray} (hx : q.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : Ray ↦ ‖q.2.1‖) q ∧ 0 ≤ ‖q.2.1‖ :=
  ⟨(contDiffAt_fst.comp q contDiffAt_snd).norm ℝ hx, norm_nonneg _⟩

/-- In the outer chart, the coordinate `r₊ = 2 (τ + log (T + |x|))` of Section 7.3, written in
Cartesian similarity coordinates. This is the function `F` near the cone in Section 7.6. -/
@[expose] noncomputable def graphBandOuterPrimitive
    (f : TorusPhase × Space → ℝ) (q : Ray) : ℝ :=
  2 * (Real.log (1 + ‖q.2.1‖) - f (q.1, q.2.1))

/-- The outer primitive is regular off the axis and uniformly bounded, even
without a bound on the covector magnitude. -/
theorem graph_band_outer_primitive_regular {f : TorusPhase × Space → ℝ}
    (hf : ContDiff ℝ 1 f) (R : ℝ) :
    (∀ q : Ray, q.2.1 ≠ 0 → ContDiffAt ℝ 1 (graphBandOuterPrimitive f) q) ∧
    ∃ B, ∀ q : Ray, q.1 ∈ torusPhaseSet → q.2.1 ∈ closedBall (0 : Space) R →
      |graphBandOuterPrimitive f q| ≤ B := by
  have hproj : ContDiff ℝ 1 (fun q : Ray ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hp (y : Space) : 1 + ‖y‖ ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)).ne'
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · exact contDiffAt_const.mul (((contDiffAt_const.add (graph_band_radius_regular hq).1).log
      (hp q.2.1)).sub (hf.comp hproj).contDiffAt)
  · let g : TorusPhase × Space → ℝ := fun p ↦ 2 * (Real.log (1 + ‖p.2‖) - f p)
    have hg : Continuous g := continuous_const.mul
      (((continuous_const.add continuous_snd.norm).log (fun p ↦ hp p.2)).sub hf.continuous)
    have hc := isCompact_torusPhaseSet.prod (isCompact_closedBall (0 : Space) R)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨B, fun q ht hx ↦ by simpa only [Real.norm_eq_abs, graphBandOuterPrimitive, g] using hB (q.1, q.2.1) ⟨ht, hx⟩⟩

private theorem graph_high_jet_spatial_center (d : ST →L[ℝ] ℝ) (i j : Fin 3) :
    graphHighJetPrincipal d 0 i.succ j.succ =
      -((1 + d (1, 0)) ^ 2 * (if i = j then 1 else 0)) := by
  let w := 1 + d (1, 0)
  have he (i k : Fin 3) : (EuclideanSpace.basisFun (Fin 3) ℝ k) i =
      if k = i then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hh (i : Fin 3) (v : ST) :
      graphCoordinateComponent i.succ (graphHighJetVector d 0 v) = w * v.2 i := by
    simp [graphCoordinateComponent, graphHighJetVector, w]
  simp only [graphHighJetPrincipal, hh, PiLp.zero_apply, mul_zero, zero_sub, he]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one]
    split <;> ring
  · intro l _ hli
    simp only [ite_eq_right hli, mul_zero, zero_mul]
  · simp

/-- At the Cartesian center the spatial principal block is negative definite. The drift can
therefore not cancel the component of the group velocity along the covector, even at either extreme
control. This is a pointwise precursor of the uniform axis cone for step 5 of the proof of Lemma
7.6. -/
theorem graph_high_jet_abs_momentum_lt_magnitude_at_center
    {d : ST →L[ℝ] ℝ} {margin : ℝ} {χ : Space → ℝ} {ξ : Space}
    (hm : 0 < margin) (hP : margin ≤ graphHighJetPrincipal d 0 0 0)
    (hχ : χ 0 = 1) (hw : 0 < 1 + d (1, 0)) (hξ : ξ ≠ 0) :
    |⟪graphHighJetDrift margin χ d 0, ξ⟫_ℝ| <
      Real.sqrt ⟪graphHighJetMetric margin χ d 0 ξ, ξ⟫_ℝ := by
  let P := fun i j ↦ graphHighJetPrincipal d 0 i j
  let D := (P 0 0)⁻¹
  let W := (1 + d (1, 0)) ^ 2 * D
  let B := fun i : Fin 3 ↦ P i.succ 0 * D
  have hD : 0 < D := inv_pos.mpr (hm.trans_le hP)
  have hW : 0 < W := mul_pos (pow_pos hw 2) hD
  have hDrift : ⟪graphHighJetDrift margin χ d 0, ξ⟫_ℝ = ∑ i : Fin 3, ξ i * B i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, RCLike.inner_apply]
    change χ 0 * (P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) * ξ i = _
    rw [hχ, one_mul, graph_high_principal_inv_eq hm hP]
    exact mul_comm _ _
  have hMetric : ⟪graphHighJetMetric margin χ d 0 ξ, ξ⟫_ℝ =
      (∑ i : Fin 3, ξ i * B i) ^ 2 + W * ∑ i : Fin 3, ξ i ^ 2 := by
    rw [real_inner_comm, graphHighJetMetric, Matrix.inner_toEuclideanCLM]
    change (∑ i : Fin 3, ξ i * ∑ j : Fin 3,
      ((if i = j then 1 else 0) + χ 0 *
        ((P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) *
          (P j.succ 0 * graphHighPrincipalInv margin (P 0 0)) -
            P i.succ j.succ * graphHighPrincipalInv margin (P 0 0) -
              (if i = j then 1 else 0))) * ξ j) = _
    have hInv := graph_high_principal_inv_eq hm (show margin ≤ P 0 0 from hP)
    simp only [hχ, one_mul, hInv, add_sub_cancel]
    change (∑ i : Fin 3, ξ i * ∑ j : Fin 3,
      (B i * B j - P i.succ j.succ * D) * ξ j) = _
    have he (i j : Fin 3) : P i.succ j.succ =
        -((1 + d (1, 0)) ^ 2 * (if i = j then 1 else 0)) :=
      graph_high_jet_spatial_center d i j
    simp only [he, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, mul_one, mul_zero, neg_zero, zero_mul, sub_zero]
    unfold W
    ring
  have hnorm : 0 < ∑ i : Fin 3, ξ i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_pos (norm_pos_iff.mpr hξ) _
  rw [hDrift, hMetric]
  have hsq : 0 ≤ (∑ i : Fin 3, ξ i * B i) ^ 2 + W * ∑ i : Fin 3, ξ i ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_pos hW hnorm).le
  apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt hsq]
  exact lt_add_of_pos_right _ (mul_pos hW hnorm)

private theorem graph_band_euler {f : Ray → ℝ} (hh : torus_ray_pos_homogeneous f)
    {q : Ray} (hd : DifferentiableAt ℝ f q) :
    ⟪torusRayFiberGrad f q, q.2.2⟫_ℝ = f q := by
  rw [torus_ray_inner_fiberGrad]
  let L := (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, q.2.2) : Ray))
  have hL : HasDerivAt (fun s : ℝ ↦ torusRayFiberScale s q) (0, 0, q.2.2) 1 := by
    have h := (L.hasFDerivAt (x := (1 : ℝ))).hasDerivAt.const_add ((q.1, q.2.1, 0) : Ray)
    convert h using 1
    · ext s <;> simp [L]
    · simp [L]
  have hh' : HasFDerivAt f (fderiv ℝ f q) (torusRayFiberScale 1 q) := by
    simpa only [torusRayFiberScale_apply, one_smul, Prod.eta] using hd.hasFDerivAt
  have h := hh'.comp_hasDerivAt (1 : ℝ) hL
  have he : (fun s : ℝ ↦ f (torusRayFiberScale s q)) =ᶠ[𝓝 1] fun s ↦ s * f q := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact hh t ht q
  exact (h.congr_of_eventuallyEq he.symm).unique
    (by simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (f q))

private theorem graph_band_fiberGrad_continuousAt {f : Ray → ℝ} {q : Ray}
    (hf : ContDiffAt ℝ 2 f q) : ContinuousAt (torusRayFiberGrad f) q := by
  unfold torusRayFiberGrad
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.continuousAt.comp
    ((hf.fderiv_right_succ (n := 1)).continuousAt.clm_comp continuousAt_const)

private theorem graph_band_cone_of_projection {V u : Space} {a b : ℝ}
    (ha : 0 < a) (hb : a ≤ b) (hu : ‖u‖ = 1) (hV : ‖V‖ ≤ b)
    (hproj : a ≤ ⟪V, u⟫_ℝ) :
    ‖V - (b ^ 2 / a) • u‖ ≤ Real.sqrt (1 - a / (b ^ 2 / a)) * (b ^ 2 / a) := by
  let s := b ^ 2 / a
  have hs : 0 < s := div_pos (pow_pos (ha.trans_le hb) 2) ha
  have hsa : a ≤ s := (le_div_iff₀ ha).2 (pow_two a ▸ pow_le_pow_left₀ ha.le hb 2)
  have hprod : a * s = b ^ 2 := by dsimp only [s]; field_simp
  have hnorm : ‖V‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have hc : 0 ≤ 1 - a / s := sub_nonneg.mpr ((div_le_iff₀ hs).2 (by simpa only [one_mul] using hsa))
  change ‖V - s • u‖ ≤ Real.sqrt (1 - a / s) * s
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs.le)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, hu, mul_one, mul_pow, Real.sq_sqrt hc]
  have he : (1 - a / s) * s ^ 2 = s ^ 2 - a * s := by field_simp
  rw [he]
  nlinarith only [hnorm, hprod, mul_le_mul_of_nonneg_left hproj hs.le]

/-- Uniform axis cone for positively homogeneous symbols. It only needs strict dominance of the
magnitude over the drift on center covectors: compactness is taken on the unit covectors, not on the
magnitude interval. This gives the axis estimates in step 5 of the proof of Lemma 7.6. -/
theorem graph_band_exists_axis_cone {k m : Ray → ℝ} (Ω : Angles) (δ : ℝ)
    (hk : Continuous k) (hm : Continuous m)
    (hk₂ : ∀ q, 0 < k q → ContDiffAt ℝ 2 k q)
    (hm₂ : ∀ q, 0 < k q → ContDiffAt ℝ 2 m q)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hcenter : ∀ p ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → |m (p, 0, ξ)| < k (p, 0, ξ)) :
    ∃ A : Set Ray, ∃ s e n₀ : ℝ, IsOpen A ∧ 0 < s ∧ 0 < n₀ ∧
      n₀ * (1 + e) < 1 - e ∧
      (∀ q : Ray, q.1 ∈ torusPhaseSet → q.2.1 = 0 → q.2.2 ≠ 0 → q ∈ A) ∧
      ∀ q ∈ A, ContinuousAt graphBandAxisDirection q ∧ ‖graphBandAxisDirection q‖ = 1 ∧
        ∀ w : ℝ, |w| ≤ 1 →
          ‖(torusRayVelocity k m Ω δ q w).2.1 - s • graphBandAxisDirection q‖ ≤ e * s := by
  let D : Set Ray := {q | q.2.2 ≠ 0}
  let N : Ray → Ray := fun q ↦ (q.1, q.2.1, graphBandAxisDirection q)
  let Q : Set Ray := torusPhaseSet ×ˢ ({0} ×ˢ sphere (0 : Space) 1)
  let U : Set Ray := k ⁻¹' Ioi 0
  let g : Ray → ℝ := fun q ↦ k q - |m q|
  let bnd : Ray → ℝ := fun q ↦ ‖torusRayFiberGrad k q‖ + ‖torusRayFiberGrad m q‖
  have hg : Continuous g := hk.sub hm.abs
  have hU : IsOpen U := isOpen_Ioi.preimage hk
  have hQ : IsCompact Q := isCompact_torusPhaseSet.prod (isCompact_singleton.prod (isCompact_sphere _ _))
  have hqg (q : Ray) (hq : q ∈ Q) : 0 < g q := sub_pos.mpr (by
    obtain ⟨hp, hx, hξ⟩ := hq
    have hx' : q.2.1 = 0 := hx
    have hξ' : ‖q.2.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    simpa only [← hx', Prod.eta] using hcenter q.1 hp q.2.2 hξ')
  have hQU : Q ⊆ U := fun q hq ↦ (abs_nonneg (m q)).trans_lt (sub_pos.mp (hqg q hq))
  have hbnd : ContinuousOn bnd U := fun q hq ↦
    ((graph_band_fiberGrad_continuousAt (hk₂ q hq)).norm.add
      (graph_band_fiberGrad_continuousAt (hm₂ q hq)).norm).continuousWithinAt
  have hnon : Q.Nonempty := by
    let ξ := EuclideanSpace.basisFun (Fin 3) ℝ 0
    refine ⟨(((0, 1), (0, 1)), 0, ξ), ?_⟩
    exact ⟨⟨by norm_num, by norm_num⟩, rfl,
      by simpa only [mem_sphere, dist_zero_right] using (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0⟩
  obtain ⟨z, hz, hzmin⟩ := hQ.exists_isMinOn hnon hg.continuousOn
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hbnd.mono hQU)
  let a := g z / 2
  let b := max (a + 1) (B + 1)
  have ha : 0 < a := half_pos (hqg z hz)
  have hab : a ≤ b := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  let s := b ^ 2 / a
  let e := Real.sqrt (1 - a / s)
  have hs : 0 < s := div_pos (pow_pos (ha.trans_le hab) _) ha
  have he : e < 1 := by
    have hlo : 0 ≤ 1 - a / s := sub_nonneg.mpr ((div_le_iff₀ hs).2 (by
      rw [one_mul]
      exact (le_div_iff₀ ha).2 (pow_two a ▸ pow_le_pow_left₀ ha.le hab 2)))
    calc
      e < Real.sqrt 1 := Real.sqrt_lt_sqrt hlo (sub_lt_self _ (div_pos ha hs))
      _ = 1 := Real.sqrt_one
  have hen : 0 ≤ e := Real.sqrt_nonneg _
  let n₀ := (1 - e) / (2 * (1 + e))
  have hn : 0 < n₀ := div_pos (sub_pos.mpr he) (mul_pos zero_lt_two (by positivity))
  have hne : n₀ * (1 + e) < 1 - e := by
    have heq : n₀ * (1 + e) = (1 - e) / 2 := by dsimp only [n₀]; field_simp
    rw [heq]
    linarith only [he]
  let O := (U ∩ g ⁻¹' Ioi a) ∩ (U ∩ bnd ⁻¹' Iio b)
  have hO : IsOpen O := (hU.inter (isOpen_Ioi.preimage hg)).inter
    (hbnd.isOpen_inter_preimage hU isOpen_Iio)
  have hN : ContinuousOn N D := fun q hq ↦
    (continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
      ((continuous_snd.snd.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hq)).smul
        continuous_snd.snd.continuousAt))).continuousWithinAt
  have hD : IsOpen D := isOpen_ne.preimage continuous_snd.snd
  refine ⟨D ∩ N ⁻¹' O, s, e, n₀, hN.isOpen_inter_preimage hD hO, hs, hn, hne, ?_, ?_⟩
  · intro q hp hx hξ
    have hdir := (graph_band_axis_coordinates zero_lt_one).2.2 q
      ((graph_band_axis_coordinates zero_lt_one).2.1 q hx hξ)
    have hNQ : N q ∈ Q := ⟨hp, hx, by simpa only [mem_sphere, dist_zero_right] using hdir.2⟩
    have hNU := hQU hNQ
    exact ⟨hξ, ⟨⟨hNU, (half_lt_self (hqg z hz)).trans_le (hzmin hNQ)⟩,
      ⟨hNU, ((le_abs_self _).trans (hB _ hNQ)).trans_lt
        ((lt_add_of_pos_right B zero_lt_one).trans_le (le_max_right _ _))⟩⟩⟩
  · intro q hq
    rcases hq with ⟨hξ, ⟨⟨hNpos, hga⟩, _, hb⟩⟩
    have hξn := norm_pos_iff.mpr hξ
    let r := ‖q.2.2‖⁻¹
    have hr : 0 < r := inv_pos.mpr hξn
    have hscale : torusRayFiberScale r q = N q := rfl
    have hkp : 0 < k q := by
      change 0 < k (N q) at hNpos
      rwa [← hscale, hkh r hr, mul_pos_iff_of_pos_left hr] at hNpos
    have hdir : ContinuousAt graphBandAxisDirection q ∧ ‖graphBandAxisDirection q‖ = 1 := by
      have ha' : 0 < ‖q.2.1‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
      exact (graph_band_axis_coordinates ha').2.2 q
        ⟨lt_add_of_pos_right _ zero_lt_one, hξ⟩
    refine ⟨hdir.1, hdir.2, fun w hw ↦ ?_⟩
    have hv := (torus_ray_velocity_error_fiberScale Ω δ w q hr hkh hmh
      ((hk₂ q hkp).differentiableAt (by norm_num))
      ((hm₂ q hkp).differentiableAt (by norm_num))).1
    have heq : (torusRayVelocity k m Ω δ q w).2.1 =
        (torusRayVelocity k m Ω δ (N q) w).2.1 := by
      have h := congrArg (fun z : Ray ↦ z.2.1) hv
      exact h.symm
    rw [heq]
    apply graph_band_cone_of_projection ha hab hdir.2
    · rw [torusRayVelocity_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hm' : |w| * ‖torusRayFiberGrad m (N q)‖ ≤ ‖torusRayFiberGrad m (N q)‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hw (norm_nonneg (torusRayFiberGrad m (N q)))
      exact (add_le_add_right hm' _).trans hb.le
    · have h1 := graph_band_euler hkh ((hk₂ (N q) hNpos).differentiableAt (by norm_num))
      have h2 := graph_band_euler hmh ((hm₂ (N q) hNpos).differentiableAt (by norm_num))
      rw [torusRayVelocity_apply]
      change a ≤ ⟪torusRayFiberGrad k (N q) - w • torusRayFiberGrad m (N q), (N q).2.2⟫_ℝ
      rw [inner_sub_left, real_inner_smul_left, h1, h2]
      refine hga.le.trans (sub_le_sub_left ?_ _)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (abs_nonneg (m (N q))))

/-- The axis cone for the actual graph Hamiltonians, for Lemma 7.6. The only center hypotheses
 concern the phase slope and the normalized principal denominator, as supplied by
 `graph_high_geometry_of_centered_slice`. The reference speed can be chosen constant on the open
 axis neighborhood. -/
theorem graph_high_phase_exists_axis_cone
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : Angles} {δ margin : ℝ}
    {χ : Space → ℝ} (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ 0 = 1) (hm : 0 < margin)
    (hcenter : ∀ p ∈ torusPhaseSet,
      let d := graphHighPhaseJet F δ Ω (0, p, 0)
      0 < 1 + d (1, 0) ∧ margin ≤ graphHighJetPrincipal d 0 0 0) :
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let Z := torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ
    ∃ A : Set Ray, ∃ s e n₀ : ℝ, IsOpen A ∧ 0 < s ∧ 0 < n₀ ∧
      n₀ * (1 + e) < 1 - e ∧
      (∀ q : Ray, q.1 ∈ torusPhaseSet → q.2.1 = 0 → q.2.2 ≠ 0 → q ∈ A) ∧
      ∀ q ∈ A, ContinuousAt graphBandAxisDirection q ∧ ‖graphBandAxisDirection q‖ = 1 ∧
        ∀ w : ℝ, |w| ≤ 1 → ‖(Z q w).2.1 - s • graphBandAxisDirection q‖ ≤ e * s := by
  intro b B Z
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet hF δ Ω).comp (contDiff_const.prodMk contDiff_id)
  have hreg : ContDiff ℝ 2 B ∧ ContDiff ℝ 2 b :=
    contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd hχ
  obtain ⟨hB, hb⟩ := hreg
  refine graph_band_exists_axis_cone Ω δ (continuous_graph_hamiltonianK hb.continuous)
    (contDiff_graph_hamiltonianM hB).continuous
    (fun q hq ↦ contDiffAt_graph_hamiltonianK hb.contDiffAt (Real.sqrt_pos.1 hq))
    (fun q _ ↦ (contDiff_graph_hamiltonianM hB).contDiffAt)
    (graph_hamiltonianK_pos_homogeneous _) (graph_hamiltonianM_pos_homogeneous _) ?_
  intro p hp ξ hξ
  have hξ₀ : ξ ≠ 0 := fun he ↦ by rw [he, norm_zero] at hξ; exact zero_ne_one hξ
  obtain ⟨hw, hP⟩ := hcenter p hp
  exact graph_high_jet_abs_momentum_lt_magnitude_at_center hm hP hχ₀ hw hξ₀

/-- The endpoint margins give the Cartesian cone on the frozen base, without using the frozen phase
equation or any bounds on second spatial derivatives beyond the regularity of the phase. See step 5
of the proof of Lemma 7.6. -/
theorem graph_frozen_base_exists_axis_cone
    {F : ℝ × (TorusPhase × Space) → ℝ} {base : Angles × Space → ℝ}
    {rate Ω : Angles} {δ η R : ℝ} {χ : Space → ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F) (hχ : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hη : 0 < η) (hχ₀ : χ 0 = 1)
    (hLift : ∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = graphTrialBallSlowSlice rate θ base z)
    (hgeom : ∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, x)) :
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let Z := torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ
    ∃ A : Set Ray, ∃ s e n₀ : ℝ, IsOpen A ∧ 0 < s ∧ 0 < n₀ ∧
      n₀ * (1 + e) < 1 - e ∧
      (∀ q : Ray, q.1 ∈ torusPhaseSet → q.2.1 = 0 → q.2.2 ≠ 0 → q ∈ A) ∧
      ∀ q ∈ A, ContinuousAt graphBandAxisDirection q ∧ ‖graphBandAxisDirection q‖ = 1 ∧
        ∀ w : ℝ, |w| ≤ 1 → ‖(Z q w).2.1 - s • graphBandAxisDirection q‖ ≤ e * s := by
  refine graph_high_phase_exists_axis_cone hF hχ hχ₀ (pow_pos hη 2) ?_
  intro p hp
  obtain ⟨_, hlo, hP⟩ := graph_high_geometry_of_centered_slice (δ := δ) hF hη
    (half_pos zero_lt_one) hLift hgeom p hp 0 (mem_ball_self hR)
  exact ⟨(half_pos zero_lt_one).trans_le hlo, hP⟩

end NLW

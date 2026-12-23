module

public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Acoustic.GraphLowPairing
public import NLW.Acoustic.GraphShrinkBall
public import NLW.Scalar.JoinRegularCutoff

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith

/-! # Actual spatial cutoffs for regular graph selection

The original graph radius leaves room for a coefficient extension whose identification
ball contains the outer cutoff and its kernel enlargement. The displacement and velocity
use the same spatial cutoff on the intermediate ball.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform Pointwise SchwartzMap Topology

local notation "ST" => ℝ × Space

/-- The complex Schwartz representative of the real graph bump. -/
@[expose] noncomputable def graphJoinSchwartzBump {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    𝓢(Space, ℂ) :=
  ((graph_source_cutoff_spec hp hpq).2.1.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (graph_source_cutoff_spec hp hpq).1)

/-- The Schwartz representative evaluates to the real graph bump. -/
theorem graphJoinSchwartzBump_apply {p q : ℝ} (hp : 0 < p) (hpq : p < q) (x : Space) :
    graphJoinSchwartzBump hp hpq x = (graphSourceCutoff hp hpq x : ℂ) := rfl

/-- The support of the complex bump stays inside the prescribed open ball. -/
theorem graphJoinSchwartzBump_support {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    tsupport (graphJoinSchwartzBump hp hpq : Space → ℂ) ⊆ ball 0 q :=
  (tsupport_comp_subset (g := Complex.ofRealCLM) rfl (graphSourceCutoff hp hpq)).trans
    (graph_source_cutoff_spec hp hpq).2.2.1

/-- The complex bump has compact support. -/
theorem graphJoinSchwartzBump_compact {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    HasCompactSupport (graphJoinSchwartzBump hp hpq : Space → ℂ) :=
  (graph_source_cutoff_spec hp hpq).2.1.comp_left (g := Complex.ofRealCLM) rfl

/-- The complex bump takes real values. -/
theorem graphJoinSchwartzBump_real {p q : ℝ} (hp : 0 < p) (hpq : p < q) (x : Space) :
    (graphJoinSchwartzBump hp hpq x).im = 0 := by
  rw [graphJoinSchwartzBump_apply, Complex.ofReal_im]

/-- The bump is one throughout its prescribed closed plateau ball. -/
theorem graphJoinSchwartzBump_one {p q : ℝ} (hp : 0 < p) (hpq : p < q) {x : Space}
    (hx : x ∈ closedBall 0 p) : graphJoinSchwartzBump hp hpq x = 1 := by
  rw [graphJoinSchwartzBump_apply, (graph_source_cutoff_spec hp hpq).2.2.2.2 x hx,
    Complex.ofReal_one]

/-- The centered bump is even. -/
theorem graphJoinSchwartzBump_even {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    Function.Even (graphJoinSchwartzBump hp hpq) := by
  intro x
  rw [graphJoinSchwartzBump_apply, graphJoinSchwartzBump_apply]
  let b : ContDiffBump (0 : Space) := ⟨p, (p + q) / 2, hp, by linarith⟩
  change (b (-x) : ℂ) = (b x : ℂ)
  rw [b.neg]

/-- A smaller closed ball lies in the interior of the region where the function is one. -/
theorem closedBall_subset_plateau {F : Type*} [One F] {f : Space → F} {s t : ℝ}
    (hst : s < t) (hf : ∀ x ∈ closedBall (0 : Space) t, f x = 1) :
    closedBall (0 : Space) s ⊆ interior {x | f x = 1} :=
  (closedBall_subset_ball hst).trans
    (interior_maximal (fun x hx ↦ hf x (ball_subset_closedBall hx)) isOpen_ball)

/-- Explicit cutoffs inside the coefficient identification ball. The gap above the unit
radius is divided into seven parts. The kernel radius is one twentieth of one part. -/
@[expose] noncomputable def graphJoinGeometryOfRadius {R : ℝ} (hR : 1 < R) :
    GraphJoinCutoffGeometry R := by
  let d := (R - 1) / 7
  have hd : 0 < d := by dsimp [d]; linarith
  have hR' : R = 1 + 7 * d := by dsimp [d]; ring
  have ho : 0 < 1 + 3 * d := by linarith
  have ho' : 1 + 3 * d < 1 + 4 * d := by linarith
  have hi : 0 < 1 + 5 * d := by linarith
  have hi' : 1 + 5 * d < 1 + 6 * d := by linarith
  have hk : 0 < d / 40 := by linarith
  have hk' : d / 40 < d / 20 := by linarith
  have hs : 0 < 1 + 3 * d / 2 := by linarith
  have hs' : 1 + 3 * d / 2 < 1 + 2 * d := by linarith
  refine
    { r₀ := 1 + d
      r₁ := 1 + 2 * d
      r := d / 20
      one_lt_r₀ := by linarith
      r₀_lt_r₁ := by linarith
      r₁_lt_R := by linarith
      r_pos := by linarith
      ψ := graphJoinSchwartzBump ho ho'
      ρ := graphJoinSchwartzBump hk hk'
      χ₁ := graphJoinSchwartzBump hi hi'
      χ₀ := graphSourceCutoff hs hs'
      outer_compact := graphJoinSchwartzBump_compact ho ho'
      outer_real := graphJoinSchwartzBump_real ho ho'
      outer_support := (graphJoinSchwartzBump_support ho ho').trans
        (ball_subset_ball (by linarith))
      outer_plateau := closedBall_subset_plateau (by linarith)
        (fun _ ↦ graphJoinSchwartzBump_one ho ho')
      kernel_compact := graphJoinSchwartzBump_compact hk hk'
      kernel_support := graphJoinSchwartzBump_support hk hk'
      kernel_even := graphJoinSchwartzBump_even hk hk'
      kernel_real := graphJoinSchwartzBump_real hk hk'
      kernel_plateau := mem_of_superset (closedBall_mem_nhds (0 : Space) hk)
        (fun _ hx ↦ graphJoinSchwartzBump_one hk hk' hx)
      kernel_margin := ?_
      input_compact := graphJoinSchwartzBump_compact hi hi'
      input_real := graphJoinSchwartzBump_real hi hi'
      input_support := (graphJoinSchwartzBump_support hi hi').trans
        (ball_subset_ball (by linarith))
      input_plateau := ?_
      source_smooth := (graph_source_cutoff_spec hs hs').1
      source_compact := (graph_source_cutoff_spec hs hs').2.1
      source_support := (graph_source_cutoff_spec hs hs').2.2.1
      source_plateau := closedBall_subset_plateau (by linarith)
        (graph_source_cutoff_spec hs hs').2.2.2.2 }
  · intro x hx y hy
    have hx' := mem_ball.mp (graphJoinSchwartzBump_support ho ho' hx)
    have hy' : R ≤ dist y 0 := le_of_not_gt fun h ↦ hy (mem_ball.mpr h)
    have htri := dist_triangle y x (0 : Space)
    rw [dist_comm y x] at htri
    linarith
  · intro x hx y hy
    apply interior_maximal (t := ball (0 : Space) (1 + 5 * d))
      (fun z hz ↦ graphJoinSchwartzBump_one hi hi' (ball_subset_closedBall hz)) isOpen_ball
    apply mem_ball.mpr
    have hx' := mem_ball.mp (graphJoinSchwartzBump_support ho ho' hx)
    have hy' := mem_closedBall.mp hy
    have htri := dist_triangle y x (0 : Space)
    linarith

/-- An actual Schwartz Fourier transform has uniform polynomial decay for every
frequency derivative and an integrable absolute Fourier moment of each order. -/
theorem graphJoin_fourier_envelopes (χ : 𝓢(Space, ℂ)) :
    (∀ k n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space,
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (𝓕 (χ : Space → ℂ)) ξ‖ ≤ C) ∧
    ∀ m : ℕ, Integrable (fun ξ ↦ japaneseBracket ξ ^ m * ‖𝓕 (χ : Space → ℂ) ξ‖) := by
  refine ⟨fun k n ↦ ?_, integrable_joinRegularCutoff_moment χ⟩
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 χ : 𝓢(Space, ℂ)).decay k n

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

/-- Radius on which the global coefficients are identified with the physical graph.
One eighth of the margin above radius one remains for extending the coefficients. -/
@[expose] noncomputable def joinCoefficientRadius (graph : RegularGraphTrial h δ t₀) : ℝ :=
  graph.r - (graph.r - 1) / 8

/-- The identification ball still contains the closed physical unit ball. -/
theorem one_lt_joinCoefficientRadius (graph : RegularGraphTrial h δ t₀) :
    1 < graph.joinCoefficientRadius := by
  unfold joinCoefficientRadius
  linarith [graph.radius_gt_one]

/-- The closed identification ball lies in the original graph ball. -/
theorem joinCoefficientRadius_lt (graph : RegularGraphTrial h δ t₀) :
    graph.joinCoefficientRadius < graph.r := by
  unfold joinCoefficientRadius
  linarith [graph.radius_gt_one]

/-- Spatial cutoff geometry fixed by the original graph before choosing the time tail. -/
@[expose] noncomputable def joinGeometry (graph : RegularGraphTrial h δ t₀) :
    GraphJoinCutoffGeometry graph.joinCoefficientRadius :=
  graphJoinGeometryOfRadius graph.one_lt_joinCoefficientRadius

/-- The radii are explicit fractions of the original graph margin above one.
The final inequality allows a full kernel-radius shift from the equation ball. -/
theorem joinGeometry_radii (graph : RegularGraphTrial h δ t₀) :
    graph.joinGeometry.r₀ = 1 + (graph.r - 1) / 8 ∧
    graph.joinGeometry.r₁ = 1 + (graph.r - 1) / 4 ∧
    graph.joinGeometry.r = (graph.r - 1) / 160 ∧
    1 < graph.joinGeometry.r₀ ∧
    graph.joinGeometry.r₀ < graph.joinGeometry.r₁ ∧
    graph.joinGeometry.r + graph.joinGeometry.r₁ < graph.joinCoefficientRadius ∧
    graph.joinCoefficientRadius < graph.r := by
  have h₀ : graph.joinGeometry.r₀ = 1 + (graph.joinCoefficientRadius - 1) / 7 := rfl
  have h₁ : graph.joinGeometry.r₁ = 1 + 2 * ((graph.joinCoefficientRadius - 1) / 7) := rfl
  have hk : graph.joinGeometry.r = (graph.joinCoefficientRadius - 1) / 7 / 20 := rfl
  refine ⟨?_, ?_, ?_, graph.joinGeometry.one_lt_r₀, graph.joinGeometry.r₀_lt_r₁, ?_,
    graph.joinCoefficientRadius_lt⟩
  all_goals
    unfold joinCoefficientRadius at *
    linarith [graph.radius_gt_one]

/-- Restrict the trial to the exact equation ball on which the displacement and
velocity cutoff is one in a neighborhood of the closure. -/
@[expose] noncomputable def joinPlateauTrial (graph : RegularGraphTrial h δ t₀) :
    RegularGraphTrial h δ t₀ :=
  graph.restrictBall (graph.joinGeometry.one_lt_r₀.trans graph.joinGeometry.r₀_lt_r₁)
    (graph.joinGeometry.r₁_lt_R.trans graph.joinCoefficientRadius_lt).le

/-- The restricted trial and the join plateau use the same radius. -/
theorem joinPlateauTrial_radius (graph : RegularGraphTrial h δ t₀) :
    graph.joinPlateauTrial.r = graph.joinGeometry.r₁ := rfl

/-- The common displacement and velocity cutoff is normalized at the origin and
is one near the closed equation ball. Its support and its full kernel enlargement
stay within the coefficient identification ball. -/
theorem joinGeometry_outer_spec (graph : RegularGraphTrial h δ t₀) :
    graph.joinGeometry.ψ 0 = 1 ∧
    graph.joinGeometry.ψ ≠ 0 ∧
    closedBall (0 : Space) graph.joinPlateauTrial.r ⊆
      interior {x | graph.joinGeometry.ψ x = 1} ∧
    tsupport (graph.joinGeometry.ψ : Space → ℂ) ⊆ ball 0 graph.joinCoefficientRadius ∧
    closedBall (0 : Space) graph.joinGeometry.r +
        tsupport (graph.joinGeometry.ψ : Space → ℂ) ⊆
      ball 0 graph.joinCoefficientRadius ∩ interior {x | graph.joinGeometry.χ₁ x = 1} := by
  let g := graph.joinGeometry
  have h0 : g.ψ 0 = 1 :=
    interior_subset (g.outer_plateau (mem_closedBall_self
      ((zero_lt_one.trans g.one_lt_r₀).trans g.r₀_lt_r₁).le))
  refine ⟨h0, ?_, g.outer_plateau, g.outer_support, g.expanded_support⟩
  intro hz
  exact one_ne_zero (h0.symm.trans (congrArg (fun f : 𝓢(Space, ℂ) ↦ f 0) hz))

end RegularGraphTrial

/-- The regular Fourier cutoff is physical multiplication on each integrable slice.
In particular the resulting slice vanishes outside the outer cutoff support. -/
theorem GraphJoinCutoffGeometry.fourierInv_regularCutoff {R s : ℝ}
    (g : GraphJoinCutoffGeometry R) {u : ST → ℂ}
    (hu : Integrable (fun ξ ↦ u (s, ξ))) (x : Space) :
    𝓕⁻ (fun ξ ↦ joinRegularCutoff g.ψ u (s, ξ)) x =
      g.ψ x * 𝓕⁻ (fun ξ ↦ u (s, ξ)) x :=
  fourierInv_scalarSpatialCutoffFourier g.ψ hu x

/-- Inverse Fourier transformation of both cutoff profiles recovers their uncut
physical values on the closed equation ball. This uses the same cutoff for the
two components, with Fourier convolution performed separately on each. -/
theorem GraphJoinCutoffGeometry.fourierInv_cutoff_pair_on_plateau {R s : ℝ}
    (g : GraphJoinCutoffGeometry R) {u v : ST → ℂ}
    (hu : Integrable (fun ξ ↦ u (s, ξ))) (hv : Integrable (fun ξ ↦ v (s, ξ)))
    {x : Space} (hx : x ∈ closedBall (0 : Space) g.r₁) :
    𝓕⁻ (fun ξ ↦ joinRegularCutoff g.ψ u (s, ξ)) x = 𝓕⁻ (fun ξ ↦ u (s, ξ)) x ∧
    𝓕⁻ (fun ξ ↦ joinRegularCutoff g.ψ v (s, ξ)) x = 𝓕⁻ (fun ξ ↦ v (s, ξ)) x := by
  have hone : g.ψ x = 1 := interior_subset (g.outer_plateau hx)
  simp only [g.fourierInv_regularCutoff hu x, g.fourierInv_regularCutoff hv x, hone, one_mul,
    and_self]

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "lead[" graph "]" => (fun s ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s)))

/-- The actual coefficient extensions agree with the physical graph throughout the
identification cylinder. It contains the cutoff support and its kernel enlargement. -/
theorem joinGeometry_coefficients_eqOn
    (graph : RegularGraphTrial h δ t₀) (p : ℕ)
    {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H lead[graph]
    let D := Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius
    (∀ i, EqOn (fun z ↦ B z i) (graphTrialDrift graph.ψ i) D) ∧
    (∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) D) ∧
    EqOn W (graphTrialPotential p graph.ψ graph.V H lead[graph]) D := by
  intro hr hrR B d W D
  obtain ⟨hDrift, hMatrix, hPotential⟩ :=
    graph_global_coefficients_eqOn_inner hη hr hrR p graph.ψ graph.V H lead[graph]
  have hlate : D ⊆ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) graph.joinCoefficientRadius :=
    prod_mono (Ioi_subset_Ioi ha) Subset.rfl
  exact ⟨fun i ↦ (hDrift i).mono hlate, fun i j ↦ (hMatrix i j).mono hlate,
    hPotential.mono hlate⟩

/-- For compact tests on the exact intermediate ball, the branch adjoint formed with
the actual extended coefficients and the displacement and velocity cutoff is the
physical transpose with the original phase and trial profile. -/
theorem joinGeometry_cutAdj_eq_graphLinearWaveTranspose
    (graph : RegularGraphTrial h δ t₀) {p : ℕ} (hp : 1 < p) (hh : 0 < h)
    {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a)
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.joinPlateauTrial.r) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H lead[graph]
    (fun x ↦ graph.joinGeometry.ψ x.2 *
      joinWaveSelectionAdjoint B (graphTrialDensityRate p δ) d H
        (fun s ↦ (p : ℝ) * lead[graph] s ^ (p - 1)) W (fun y ↦ (φ y : ℂ)) x) =
      fun x ↦ (graphLinearWaveTranspose p graph.ψ h δ graph.V φ x : ℂ) := by
  intro hr hrR B d W
  obtain ⟨hDrift, hMatrix, hPotential⟩ := graph.joinGeometry_coefficients_eqOn p hη ha
  have htest : Ioi a ×ˢ ball (0 : Space) graph.joinPlateauTrial.r ⊆
      Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius :=
    prod_mono_right (ball_subset_ball graph.joinGeometry.r₁_lt_R.le)
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :
      0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun z hz ↦ graph.slope_pos hz) hrad
  have ht₀ : t₀ ≤ a := by linarith
  exact graph.joinPlateauTrial.cutAdj_eq_graphLinearWaveTranspose graph.joinGeometry ht₀
    (le_of_eq graph.joinPlateauTrial_radius) hp hh hB hd
    (fun i ↦ (hDrift i).mono htest)
    (fun i j ↦ (hMatrix i j).mono htest)
    (hPotential.mono htest) hφ hc hs

end RegularGraphTrial

end NLW

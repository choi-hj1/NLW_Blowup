module

public import NLW.Acoustic.TiltedLineForward
public import NLW.Acoustic.TiltedLineMap
public import NLW.Acoustic.TimeLineOutwardInteriorSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The right inverse on the time line through tilted levels

The continuation in the proof of Theorem 3(ii); Section 4.1, (4.8). The interior solution is exact
only inside a ball on whose boundary the round spheres are not yet spacelike. The continuation
starts on a tilted graph inside this ball. For a time function with the geometry `TiltedRadii`,
whose levels above the initial one are uniformly spacelike, the forward problem is solved for
profiles which are `C²` with bounded first and second differentials, nondegenerate slope and mass
square, satisfy the strict graph condition and have the coefficient bounds
`TimeLineOutwardContCoefficientBounds`. For the undamped base profile these are derived from the
base family hypotheses `hlim` and `hbase`, with `1 < R`, and with the extended reference operator on
the torus one obtains the right inverse on the time line. The existence of such a time function and
the extension of the reference operator are hypotheses here.

The parameter `α` is general in the statements of this module. In the
application it is instantiated with `α = 2 / (p - 1)` for the rounded odd
exponent `p` of the given small `ε`, before `δ` is chosen; this is not part of
the statements. The hypothesis `hext` assumes the uniform interior tube
solvability. The conclusion is bounded weak solvability on the time line. That
`hext` and the spacelike hypothesis `hspace` can be met together is not proved
here: their joint applicability is conditional.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B

variable {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' : ℝ}

/-- The levels used in the continuation are smaller than one, because `τ` is
one on the unit sphere. -/
private theorem TiltedRadii.level_lt_one (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') : a' < 1 := by
  obtain ⟨-, -, -, hS', hS, -, hσ⟩ := H.radii
  have hu : ‖(((0, 0), EuclideanSpace.single 0 1) : Slow).2‖ = 1 := by simp
  have h := H.outside ((0, 0), EuclideanSpace.single 0 1) (by rw [hu]; linarith)
  rwa [H.sphere _ (by rw [hu]; exact hσ.le), hu, one_pow] at h

/-- The continuation in the proof of Theorem 3(ii), and Section 6.2, (6.6): the forward Cauchy
problem on the tilted levels of a time function `τ` with the geometry `TiltedRadii`, read on the
orbit of the time line, for graphs near a nondegenerate profile satisfying the graph condition. It
is assumed that `1 ≤ R`, `0 < μ₀`, and, on the cylinder and uniformly for `δ ∈ [0, δ₀]`, that the
profile is `C²` with bounded first and second differentials, nondegenerate slope and mass square and
the strict graph condition; the coefficient bounds `TimeLineOutwardContCoefficientBounds` are also
assumed. The source has order 40 and the solution order 41; the constant is uniform in small `δ` and
`γ` and in the graphs close to the profile in `C⁴⁸`. The levels are only required to be spacelike,
as stated in `TimeLineOutwardForwardSolve`. -/
theorem timeLineOutwardForwardSolve_of_tiltedRadii {α R μ₀ P₁ P₂ m₁ m₂ s₀ e δ₀ : ℝ}
    {profile : ℝ → ST → ℝ} (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (rate : Angles) (hR : 1 ≤ R)
    (hμ₀ : 0 < μ₀) (hδ₀ : 0 < δ₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hs₀ : 0 < s₀) (he : 0 < e)
    (hreg : ∀ δ ∈ Icc 0 δ₀, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[Metric.ball (0 : Space) R]))
    (hd₁ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hd₂ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hslope : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hmass : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|)
    (hcone : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      OutwardFoliationCone (fderiv ℝ (profile δ) z) z.2 s₀ e)
    (hcoef : TimeLineOutwardContCoefficientBounds α R profile) :
    TimeLineOutwardForwardSolve α r₀ a R μ₀ (fun z ↦ τ (z.1 • rate, z.2)) profile := by
  obtain ⟨Φ, Ψ, hΦ, hlev⟩ := H.exists_straightening rate hR
  obtain ⟨hr₀, hr₀ρ, hρS', hS'S, hS, -, -⟩ := H.radii
  obtain ⟨L, -, hL⟩ := exists_bound_iteratedFDeriv_tiltedLine_orbit H.smooth H.periodic₁
    H.periodic₂ rate R 1
  have ha1 : a < 1 := H.levels.2.trans H.level_lt_one
  refine timeLineOutwardForwardSolve_of_straightening (L := L) hΦ hlev hr₀.le hr₀ρ (by linarith)
    (fun z hz ↦ H.inside (z.1 • rate, z.2) hz.le) (fun z hz ↦ ?_) H.levels.1
    (ha1.trans_le (one_le_pow₀ hR)) hμ₀ hδ₀ hm₁ hm₂ hs₀ he hreg hd₁ hd₂ hslope hmass hcone hcoef
  rw [← norm_iteratedFDeriv_one]
  exact hL z (mem_ball_zero_iff.mp hz.2).le

/-- Theorem 3(ii): the forward solve on the tilted levels for the undamped base profile. It is
assumed that `1 < R`, `0 < μ₀`, the base family hypotheses `hlim` and `hbase`, and the geometry
`TiltedRadii` of `τ`. That the levels are spacelike is a premise inside
`TimeLineOutwardForwardSolve`, not proved here. -/
theorem timeLineOutwardForwardSolve_baseZero_of_tiltedRadii {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε α μ₀ : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀) :
    TimeLineOutwardForwardSolve α r₀ a (conditionalBlowupRadius R) μ₀
      (fun z ↦ τ (z.1 • rate, z.2)) (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨P₁, P₂, m₂, hm₂, hψ, hb⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  have hε : 0 < ε := by
    obtain ⟨δ₁, hδ₁, hin⟩ := hbase
    exact (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  have hcone (z : ST) (hz : z ∈ Ω[Metric.ball (0 : Space) (conditionalBlowupRadius R)]) :=
    outwardFoliationCone_baseZero hR hlim hbase hz
  have hmass (z : ST) (hz : z ∈ Ω[Metric.ball (0 : Space) (conditionalBlowupRadius R)]) :
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦
        fderiv ℝ (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z (spacetimeBasisDirection i))| := by
    refine le_trans ?_ (le_abs_self _)
    rw [unitAcousticMassSq_eq, graphWaveTrace_unitVelocity_sq]
    exact (hb z hz).2.2.2
  exact timeLineOutwardForwardSolve_of_tiltedRadii (δ₀ := 1) H rate
    (one_lt_conditionalBlowupRadius hR).le hμ₀ one_pos (by norm_num : (0 : ℝ) < 1 / 4) hm₂
    one_half_pos hε
    (fun _ _ ↦ (hψ.of_le (by exact_mod_cast (show 2 ≤ 48 by norm_num))).contDiffOn)
    (fun _ _ z hz ↦ (hb z hz).1) (fun _ _ z hz ↦ (hb z hz).2.1)
    (fun _ _ z hz ↦ (hb z hz).2.2.1) (fun _ _ z hz ↦ hmass z hz) (fun _ _ z hz ↦ hcone z hz)
    (timeLineOutwardContCoefficientBounds_baseZero hR hlim hbase)

/-- Theorem 3(ii): the right inverse on the time line for the undamped base profile, with the
continuation across the light cone started on a tilted level. Besides `1 < R` and the base family
hypotheses `hlim` and `hbase`, the hypotheses are: a clock direction `v` with `v.1 ≠ 0` and
irrational slope, a second direction `e` independent of it, `0 < μ₀`, the time function `τ` with the
geometry `TiltedRadii`, the uniform spacelike condition `hspace` for its levels above `a` on the
orbit, and the extension `hext` of the reference operator from the ball of radius `S`, on which the
interior equation is the true one. The parameter `α` is general and not tied to `p`; in the
application it is instantiated with `α = 2 / (p - 1)` for the rounded odd exponent `p` of `ε`,
before `δ` is chosen. `hext` assumes uniform interior tube solvability, and the joint applicability
of `hext` and `hspace` is conditional. The conclusion is a bounded weak right inverse. -/
theorem graphCarrierTimeLineRightInverse_baseZero_of_tiltedExtension {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε α : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {μ₀ : ℝ} (hgeom : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀)
    (hspace : TimeLineOutwardContSpacelike α a (conditionalBlowupRadius R) μ₀
      (fun z ↦ τ (z.1 • rate, z.2)) (fun _ z ↦ base 0 (z.1 • rate, z.2)))
    (hext : TimeLineOutwardInteriorExtension v e α S (conditionalBlowupRadius R)
      (fun z ↦ base 0 (z.1 • rate, z.2))) :
    GraphCarrierTimeLineRightInverse α (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨hr₀, hr₀ρ, hρS', hS'S, hS, -, -⟩ := hgeom.radii
  choose M hM0 hM using fun j : ℕ ↦ exists_bound_iteratedFDeriv_tiltedLine_orbit hgeom.smooth
    hgeom.periodic₁ hgeom.periodic₂ rate (conditionalBlowupRadius R) j
  have hS0 : 0 < S := by linarith
  refine graphCarrierTimeLineRightInverse_of_interior_and_forward
    (Mτ := ∑ j ∈ Finset.range 44, M j) (τ := fun z ↦ τ (z.1 • rate, z.2)) hr₀.le hr₀ρ hρS' hS'S
    (hS.trans (one_lt_conditionalBlowupRadius hR)).le hgeom.levels.2 hμ₀
    (hgeom.smooth.comp (timeLineSlowOrbitCLM rate).contDiff) (fun j _ hj z hz ↦ ?_)
    (fun z hz ↦ hgeom.inside (z.1 • rate, z.2) hz.le)
    (fun z hz _ ↦ hgeom.outside (z.1 • rate, z.2) hz.le)
    (timeLineOutwardInteriorSolve_baseZero_of_extension hR hS0 hlim hbase hv hirr he α hext)
    (timeLineOutwardContCoefficientBounds_baseZero hR hlim hbase) hspace
    (timeLineOutwardForwardSolve_baseZero_of_tiltedRadii hR hlim hbase hgeom hμ₀)
  exact (hM j z (mem_ball_zero_iff.mp hz.2).le).trans (Finset.single_le_sum
    (f := M) (fun i _ ↦ hM0 i) (Finset.mem_range.mpr (by omega)))

end NLW

module

public import NLW.Acoustic.OuterDampingEquivalence
public import NLW.Acoustic.OuterDampingBackground
import all NLW.Acoustic.OuterDampingEquivalence
import all NLW.Acoustic.OuterDampingBackground
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith

/-! # The exact undamped outer solution on tilted graphs

Section 6.3, continuation of the exact phase, and the limit `δ → 0` in Corollary 6.4, on the
continuation intervals. The slab `a ≤ t ≤ D` is foliated by the graphs `κ = height (t, Θ, ω)`. The
first graph lies in the region of the interior solution, the last one beyond the light cone. The
time matrix of the finite system on these graphs is positive along the solution, with no relation
between its size and the parameter `t`. The last field says that signals cross only a small part of
the sphere in the time `D - a`. It is the reason why the system can be solved cap by cap; in the
application the generator radius `J`, which is `J / ε` in the notation of the paper, is
exponentially large in `1/ε`, while the other quantities are powers of `1/ε`.
-/

public section

noncomputable section

open Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

/-- The point of the coefficients at the graph `f` itself, in the frame of the
cap about `pole`. -/
@[expose] def dampingZeroPoint (ε J : ℝ) (Ω : ℝ × ℝ) (height f : P → ℝ) (pole y : UnitSphere)
    (t : ℝ) (θ : ℝ × ℝ) : FiniteAcousticPoint :=
  (acousticCapBackground pole y
    (acousticPhysicalTensorBackground .outgoing ε J Ω height f (t, θ, y)), 0)

/-- The exact undamped outer solution on the slab `a ≤ t ≤ D` of the graphs
`κ = height (t, θ, y)`. The graph is a function of the height, the angles and
the direction, of class `C^k` on the lifted section and periodic in the
angles; it solves the scaled equation at the points of the slab. Along it the
coefficients of the finite system are defined, the time matrix is at least
`mass` and the angular fluxes are at most `flux`. -/
structure OuterDampingUndamped (k : ℕ) (ε α L J a D : ℝ) (Ω : ℝ × ℝ) where
  height : P → ℝ
  graph : P → ℝ
  mass : ℝ
  flux : ℝ
  eps_pos : 0 < ε
  start_pos : 0 < a
  start_lt : a < D
  radius_large : 4 ≤ J
  radius_eq : nullSphereRadius (α * L) = ε * J
  height_smooth : ContDiff ℝ ∞ height
  height_periodic : AcousticPhysicalPeriodic height
  height_rate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0
  graph_smooth : ContDiff ℝ k graph
  graph_periodic : AcousticPhysicalPeriodic graph
  equation : ∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    scaledAcousticGraphRhs α L 0 (fun s ↦ graph (dampingOrbit ε Ω θ s)) 0
      (height (t, θ, (y : Space))) y = 0
  mass_pos : 0 < mass
  flux_pos : 0 < flux
  domain : ∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (pole y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
    dampingZeroPoint ε J Ω height graph pole y t θ ∈ finiteAcousticPointDomain .outgoing ε α L 0
  mass_lower : ∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (pole y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap pole (1 / 2) → ∀ z : Vec, mass * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α L 0 0
        (dampingZeroPoint ε J Ω height graph pole y t θ)).1 *ᵥ z)
  flux_le : ∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (pole y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap pole (1 / 2) → ∀ (i : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPointCoefficients .outgoing ε α L 0 0
        (dampingZeroPoint ε J Ω height graph pole y t θ)).2.1 i.succ l l'| ≤ flux
  reach : 2 ^ 18 * flux * (D - a) ≤ mass * J

/-- The limit `δ → 0` in Corollary 6.4: the interior phases at the dampings `0 ≤ δ ≤ cap` on the
heights `low < κ < high`, which contain the initial graph of the outer solution. They solve the
scaled equation there, the undamped one agrees with the outer solution, and they converge to it with
`k` derivatives, uniformly on compact intervals of heights, as `δ → 0`. -/
structure OuterDampingInterior {k : ℕ} {ε α L J a D : ℝ} {Ω : ℝ × ℝ}
    (u : OuterDampingUndamped k ε α L J a D Ω) (low high cap : ℝ) (base : ℝ → P → ℝ) : Prop where
  cap_pos : 0 < cap
  low_lt : ∀ (θ : ℝ × ℝ) (y : UnitSphere), low < u.height (a, θ, (y : Space))
  lt_high : ∀ (θ : ℝ × ℝ) (y : UnitSphere), u.height (a, θ, (y : Space)) < high
  smooth : ∀ δ ∈ Icc 0 cap, ContDiff ℝ k (base δ)
  periodic : ∀ δ ∈ Icc 0 cap, AcousticPhysicalPeriodic (base δ)
  equation : ∀ δ ∈ Icc 0 cap, ∀ (θ : ℝ × ℝ), ∀ κ ∈ Ioo low high, ∀ y : UnitSphere,
    scaledAcousticGraphRhs α L δ (fun s ↦ base δ (dampingOrbit ε Ω θ s)) 0 κ y = 0
  zero : ∀ (θ : ℝ × ℝ), ∀ κ ∈ Ioo low high, ∀ y : UnitSphere,
    base 0 =ᶠ[𝓝 (κ, θ, (y : Space))] u.graph
  close : ∀ κ₁ κ₂ : ℝ, low < κ₁ → κ₂ < high → ∀ η > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ δ ∈ Icc 0 (min δ₀ cap), ∀ (θ : ℝ × ℝ), ∀ κ ∈ Icc κ₁ κ₂, ∀ y : UnitSphere, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun x ↦ base δ x - base 0 x) (κ, θ, (y : Space))‖ ≤ η

/-- The residual of the comparison jets of a graph is the scaled equation at
the graph, where the coefficients are defined. -/
theorem acousticOuterResidual_dampingZeroPoint {ε J α L δ : ℝ}
    (hJ : nullSphereRadius (α * L) = ε * J) (Ω : ℝ × ℝ) (height : P → ℝ) {f : P → ℝ}
    {pole y : UnitSphere} {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r) (t : ℝ)
    (θ : ℝ × ℝ) (hf : ContDiffAt ℝ 2 f (height (t, θ, (y : Space)), θ, (y : Space)))
    (hdom : dampingZeroPoint ε J Ω height f pole y t θ ∈
      finiteAcousticPointDomain .outgoing ε α L 0) :
    let p := dampingZeroPoint ε J Ω height f pole y t θ
    acousticOuterResidual α L p.height δ p.prevFirst p.prevSecond =
      scaledAcousticGraphRhs α L δ (fun s ↦ f (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y := by
  intro p
  let κ := height (t, θ, (y : Space))
  let G : ℝ × ℝ × Space → ℝ := fun s ↦ f (dampingOrbit ε Ω θ s)
  let jt := scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ y
    (acousticCapBasis pole y hcap)
  have h₁ : p.prevFirst = acousticOuterFirst jt :=
    acousticCapComparisonFirst_eq_scaledAcousticGraphJet hJ Ω θ y pole hcap f
      (hf.differentiableAt (by simp))
  have h₂ : p.prevSecond = acousticOuterSecond jt :=
    acousticCapComparisonSecond_eq_scaledAcousticGraphJet hJ Ω θ y pole hcap f hf
  have hseg : p.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L p.height ≠ 0 ∧
      acousticOuterNumerator α L p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0 := hdom
  have he := hseg.2 0 (left_mem_Icc.mpr zero_le_one)
  rw [AffineMap.lineMap_apply_zero, h₁] at he
  have hG : ContDiffAt ℝ 2 G (0, κ, (y : Space)) := by
    have h₀ : dampingOrbit ε Ω θ (0, κ, (y : Space)) = (κ, θ, (y : Space)) := by
      simp [dampingOrbit]
    refine ContDiffAt.comp (0, κ, (y : Space)) (g := f) ?_ (contDiff_dampingOrbit ε Ω θ).contDiffAt
    rw [h₀]
    exact hf
  rw [h₁, h₂, acousticOuterResidual, acousticOuterJet_split]
  exact scaledAcousticGraphJet_scaledRhs_eq (acousticCapBasis_apply pole y hcap 0) hG he.1 he.2.2

/-- The forcing of the finite system vanishes at an exact solution. -/
theorem damping_forcing_eq_zero {ε J α L : ℝ}
    (hJ : nullSphereRadius (α * L) = ε * J) (Ω : ℝ × ℝ) (height : P → ℝ) {f : P → ℝ}
    {pole y : UnitSphere} {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r) (t : ℝ)
    (θ : ℝ × ℝ) (hf : ContDiffAt ℝ 2 f (height (t, θ, (y : Space)), θ, (y : Space)))
    (hdom : dampingZeroPoint ε J Ω height f pole y t θ ∈
      finiteAcousticPointDomain .outgoing ε α L 0)
    (heq : scaledAcousticGraphRhs α L 0 (fun s ↦ f (dampingOrbit ε Ω θ s)) 0
      (height (t, θ, (y : Space))) y = 0) :
    (finiteAcousticPointCoefficients .outgoing ε α L 0 0
      (dampingZeroPoint ε J Ω height f pole y t θ)).2.2.2 = 0 := by
  have h := acousticOuterResidual_dampingZeroPoint (δ := 0) hJ Ω height hcap t θ hf hdom
  dsimp only at h
  rw [heq] at h
  change acousticOuterSignedComparisonForcing .outgoing ε _ (acousticOuterResidual α L _ 0 _ _) = 0
  rw [h]
  funext i
  refine Fin.cases rfl (fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i) i
  change acousticOuterSignedComparisonSource .outgoing ε _ 0 = 0
  simp only [acousticOuterSignedComparisonSource, mul_zero]

end NLW

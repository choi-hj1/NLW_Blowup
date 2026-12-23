module

public import NLW.Acoustic.OuterDampingZero
public import NLW.Acoustic.OuterDampingJetClose
public import NLW.Acoustic.OuterExactSphere
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingStart
import NLW.Acoustic.OuterExactJets
import NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The bounds of an exact phase from its comparison

Section 6.2, (6.9) and the bootstrap assumption. At the graphs of one of the two evolution intervals
the state of the exact phase relative to the comparison is small. The bounds of
`OuterExactComparison` then give the time matrix, the fluxes and the first jet of the phase itself.
All constants are powers of `ε⁻¹`.

The results summarized here hold under the hypotheses of `OuterExactComparison.point_bounds` and
`OuterExactComparison.phase_point`.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingRow : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {mode : FiniteGraphNormalization} {M p : ℕ} {C : ℝ} {m₀ : ℝ → ℝ}
  {lam tau w σ ε α L J : ℝ} {Ω : ℝ × ℝ} {height ref : P → ℝ} {a b c s₀ Ctr : ℝ} {n : ℕ}
  {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}

/-- Section 6.2, (6.9): the bounds of the comparison at a point near the pole of a cap, for a state
in the tube. -/
theorem OuterExactComparison.point_bounds
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height ref a b c s₀ Ctr pole ρ)
    (hnet : OuterExactNet pole ρ) (hε : 0 < ε) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo a b)
    (θ : ℝ × ℝ) (y : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4))
    {u : Vec} (hu : ‖u‖ ≤ ε ^ p) :
    let q : FiniteAcousticPoint := (acousticCapBackground (pole i) y
      (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y)), u)
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
    (∀ z : Vec, c * (∑ j, z j ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α L 0 0 q).1 *ᵥ z)) ∧
    (∀ (j : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPointCoefficients mode ε α L 0 0 q).2.1 j.succ l l'| ≤ (ε ^ p)⁻¹) ∧
    ‖q.1‖ ≤ (ε ^ p)⁻¹ := by
  intro q
  let F := outerExactCapBackground mode ε J Ω height ref (pole i) (ρ i)
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε.ne' h.height_smooth
    h.reference_smooth h.height_rate (hnet.smooth i) (hnet.mem i)
  have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω h.height_periodic
    h.reference_periodic
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous
    (fun t s y u ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
      (acousticPhysicalPeriodic_firstAngle hper t s (ρ i y : Space) u))
    (fun t u y s ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
      (acousticPhysicalPeriodic_secondAngle hper t u (ρ i y : Space) s))
  obtain ⟨bg, A₀, Rr, S₀, f₀, hE⟩ := h.bounds i B hB
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hx : B t x = acousticCapBackground (pole i) y
      (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y)) := by
    rw [hB t θ y]
    simp only [F, outerExactCapBackground, hnet.eq_self i y hy]
  have hq : ((B t x, u) : FiniteAcousticPoint) = q := by rw [hx]
  obtain ⟨hdom, hmass⟩ := h.tube i t (Ioo_subset_Icc_self ht) θ y
    (acousticSphericalCap_mono (by norm_num) hy) u hu
  refine ⟨hdom, hmass, fun j l l' ↦ ?_, ?_⟩
  · have hd := hE.derivative_le t ht x u hu 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, hq] at hd
    have h₁ := ((norm_fst_le _).trans (norm_snd_le _)).trans hd
    have h₂ := ((norm_le_pi_norm _ (.inr j : ShiftedAcousticTangentialLetter)).trans h₁)
    have he : (outerExactCoefficients mode ε α L 0 0 Ω q).2.1 (.inr j) =
        (finiteAcousticPointCoefficients mode ε α L 0 0 q).2.1 j.succ :=
      finiteAcousticGeneratorFlux_inr Ω _ j
    rw [he] at h₂
    exact (norm_le_pi_norm _ l').trans ((norm_le_pi_norm _ l).trans h₂)
  · have hb := hE.background_le t ht x [] (Nat.zero_le _)
    rw [hE.background_nil t ht x, hx] at hb
    exact hb

/-- Section 6.2: the phase `U` at one point of the evolution interval, with its state relative to
the comparison at most `ε ^ p`. There are a cap and a point of the system in it with the first jet
of the phase, with the time matrix at least `c` and with polynomially bounded fluxes, and the bounds
of the comparison with a gap `ς` pass to the phase with a gap `ς'`, if `ς' + 32 ε⁻³ (1 + ε ^ (-p)) ^
2` times the norm of the state is at most `ς`. -/
theorem OuterExactComparison.phase_point
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height ref a b c s₀ Ctr pole ρ)
    (hnet : OuterExactNet pole ρ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : nullSphereRadius (α * L) = ε * J) (hα : 0 ≤ α) (hα₁ : α ≤ 1) {U : P → ℝ} {t : ℝ}
    (ht : t ∈ Ioo a b) (θ : ℝ × ℝ) (y : UnitSphere)
    (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    (hs : ‖outerExactState mode ε J Ω height U ref (t, θ, (y : Space))‖ ≤ ε ^ p) :
    ∃ i, (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) ∧
      (let q : FiniteAcousticPoint := (acousticCapBackground (pole i) y
        (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y)),
          outerExactState mode ε J Ω height U ref (t, θ, (y : Space)))
      q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      (∀ z : Vec, c * (∑ j, z j ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α L 0 0 q).1 *ᵥ z)) ∧
      ∀ (j : Fin 3) (l l' : Fin 6),
        |(finiteAcousticPointCoefficients mode ε α L 0 0 q).2.1 j.succ l l'| ≤ (ε ^ p)⁻¹) ∧
      ∀ {c₀ C₀ A ς ς' : ℝ},
        ς' + 32 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 *
          ‖outerExactState mode ε J Ω height U ref (t, θ, (y : Space))‖ ≤ ς →
        DampingBudget ε α L c₀ C₀ A ς Ω ref θ (height (t, θ, (y : Space))) y →
        DampingBudget ε α L c₀ C₀ A ς' Ω U θ (height (t, θ, (y : Space))) y := by
  obtain ⟨i, hi⟩ := hnet.net y
  have hcap : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) :=
    mem_cap_quarter_of_dist (lt_trans (mem_ball.mp hi) (by norm_num))
  obtain ⟨hdom, hmass, hflux, hbg⟩ := h.point_bounds hnet hε i ht θ y hcap hs
  refine ⟨i, hcap, ⟨hdom, hmass, hflux⟩, fun {c₀ C₀ A ς ς'} hς hb ↦ ?_⟩
  have href : ContDiffAt ℝ 2 ref (height (t, θ, (y : Space)), θ, (y : Space)) :=
    (h.reference_smooth.of_le (by simp)).contDiffAt
  let q : FiniteAcousticPoint := (acousticCapBackground (pole i) y
    (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y)),
      outerExactState mode ε J Ω height U ref (t, θ, (y : Space)))
  have hd : q.speed ≠ 0 := (show q.speed ≠ 0 ∧ _ from hdom).1
  have hclose := damping_pointJet_close mode hε hε₁ (p := q) hd rfl hbg
  have hj : finiteAcousticPointJet mode ε 0 q = _ :=
    finiteAcousticPointJet_outerExactState (Ω := Ω) h.height_smooth h.height_rate (pole i) hU href
      hε.ne' hR hcap
  have hj₀ : q.prevFirst = _ := acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y
    (pole i) hcap ref (href.differentiableAt (by simp))
  rw [hj, hj₀] at hclose
  refine DampingBudget.of_first_close hα hα₁ hb (hU.differentiableAt (by simp))
    (href.differentiableAt (by simp)) (acousticCapBasis_apply (pole i) y hcap 0) hclose ?_
  refine le_trans (le_of_eq ?_) hς
  change _ + 2 * (16 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 *
    ‖outerExactState mode ε J Ω height U ref (t, θ, (y : Space))‖) = _
  ring

end NLW

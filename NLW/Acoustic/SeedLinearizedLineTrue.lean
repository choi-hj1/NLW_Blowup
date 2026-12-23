module

public import NLW.Acoustic.JoinedLinearLineArtificial
public import NLW.Acoustic.JoinedLinearLineContinuity
public import NLW.Acoustic.SeedTrialOpBallGap
public import NLW.Acoustic.ShiftedWeakToClassical
import all NLW.Acoustic.TimeLineTransference
import NLW.Acoustic.GraphTrialInverseNormalization
import NLW.Acoustic.InteriorCartesianLinearization
import NLW.Acoustic.ShiftedCartesianAssembly
import NLW.Acoustic.ShiftedChartGluing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the true linearization along the orbit of the time

Section 6.5 and (5.10). At a point of the orbit of the time where the graph solves the undamped
equation, the linearization in the hyperboloidal coordinates is `W / w` times the linearization in
the physical coordinates. Hence its values on the functions which are pulled back from the physical
representation are given by the coefficients `graphTrialTimeLineCoefficient`.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The coefficients of the undamped linearization at the graph `φ` at the point `(t, y)`, as constant
coefficients in the physical fields. -/
@[expose] noncomputable def seedLinearizedTrueCoefficients (α : ℝ) (φ : ST → ℝ) (z : ST) :
    LineCoefficients (Fin 4) (Cell → ℝ) where
  two i j _ := graphTrialTimeLineCoefficient α 0 0 φ (some (.inr (i, j))) z
  one i _ := graphTrialTimeLineCoefficient α 0 0 φ (some (.inl i)) z
  zero _ := graphTrialTimeLineCoefficient α 0 0 φ none z

theorem lineSym_seedLinearizedTrueCoefficients (α : ℝ) (φ : ST → ℝ) (z : ST) (a : Q) (p : Cell) :
    lineSym (seedLinearizedTrueCoefficients α φ z) a p =
      lineSymm (graphTrialTimeLineCoefficient α 0 0 φ) a z := by
  rcases a with _ | i | ⟨i, j⟩ <;> rfl

section Orbit

variable (q : JoinedParams)

/-- The orbit of the time through the origin of the torus. -/
private noncomputable def orbit : ST →L[ℝ] Cell :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (q.ε⁻¹ • q.Ω)).prod (ContinuousLinearMap.snd ℝ ℝ Space)

private theorem orbit_apply (z : ST) : orbit q z = (z.1 • (q.ε⁻¹ • q.Ω), z.2) := rfl

private theorem tubeDeriv_orbit (i : Fin 4) (g : Ball) :
    tubeDeriv (spacetimeBasisDirection i) (fun z : ST => (g : Cell → ℝ) (orbit q z)) =
      fun z => (q.linePhys i g : Cell → ℝ) (orbit q z) := by
  funext z
  have h : HasFDerivAt (fun z : ST => (g : Cell → ℝ) (orbit q z))
      ((fderiv ℝ (g : Cell → ℝ) (orbit q z)).comp (orbit q)) z :=
    (((joinedSmoothAlgebra_contDiff g).differentiable (by simp) _).hasFDerivAt).comp z (orbit q).hasFDerivAt
  rw [tubeDeriv, h.fderiv, linePhys_eq_fderiv]
  rfl

/-- The ordered operator with the coefficients of the linearization on the restriction of a function. -/
private theorem tubeOperator_orbit (α : ℝ) (φ : ST → ℝ) (g : Ball) (z : ST) :
    tubeOperator spacetimeBasisDirection (graphTrialTimeLineCoefficient α 0 0 φ)
        (fun z : ST => (g : Cell → ℝ) (orbit q z)) z =
      lineEval q (seedLinearizedTrueCoefficients α φ z) g (orbit q z) := by
  rw [tubeOperator, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [tubeJet, tubeDeriv_orbit]
  rw [lineEval]
  simp only [seedLinearizedTrueCoefficients]
  ring

/-- The restriction of the pullback of a function to the orbit, in the physical coordinates. -/
private theorem pull_orbit_eventuallyEq (g : Ball) {t : ℝ} {y : Space} (hy : ‖y‖ < 1) :
    (fun s : ST => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) 0 (lineBallPull g : Cell → ℝ)
      (s.1, similarityToHyperboloid s.2)) =ᶠ[𝓝 (t, y)] fun s => (g : Cell → ℝ) (orbit q s) := by
  have hc : ContinuousAt (fun s : ST => ‖s.2‖) (t, y) := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hy)] with s hs
  have h₁ : lineBallPoint (lineBallInverse (s.1 • (q.ε⁻¹ • q.Ω) + 0, s.2)) =
      (s.1 • (q.ε⁻¹ • q.Ω) + 0, s.2) := lineBallPoint_inverse hs
  have h₂ : ((s.1 • (q.ε⁻¹ • q.Ω) + 0, s.2) : Cell) = orbit q s := by
    rw [orbit_apply, add_zero]
  exact congrArg (g : Cell → ℝ) (h₁.trans h₂)

end Orbit

section Translate

/-- The jets of a function which is translated in time. -/
private theorem jets_translate (e : OrthonormalBasis (Fin 3) ℝ Space) (F : ST → ℝ) (t : ℝ) (Y : Space) :
    acousticInteriorCartesianFirst e (fun s : ST => F (s.1 + t, s.2)) (0, Y) =
        acousticInteriorCartesianFirst e F (t, Y) ∧
      acousticInteriorCartesianSecond e (fun s : ST => F (s.1 + t, s.2)) (0, Y) =
        acousticInteriorCartesianSecond e F (t, Y) := by
  have h₀ : (fun s : ST => F (s.1 + t, s.2)) = fun s => F (s + (t, 0)) :=
    funext fun s => congrArg F (Prod.ext rfl (add_zero _).symm)
  have h₁ : fderiv ℝ (fun s : ST => F (s + (t, 0))) = fun s => fderiv ℝ F (s + (t, 0)) :=
    funext fun s => fderiv_comp_add_right (t, 0)
  have h₂ : fderiv ℝ (fderiv ℝ fun s : ST => F (s + (t, 0))) = fun s => fderiv ℝ (fderiv ℝ F) (s + (t, 0)) := by
    rw [h₁]
    exact funext fun s => fderiv_comp_add_right (t, 0)
  have h₃ : (((0 : ℝ), Y) + (t, 0) : ST) = (t, Y) := Prod.ext (zero_add _) (add_zero _)
  rw [h₀]
  constructor
  · simp only [acousticInteriorCartesianFirst, h₁, h₃]
  · simp only [acousticInteriorCartesianSecond, h₂, h₃]
    simp only [h₁, h₃]

private theorem centeredVariation_zero (a : ℝ) (u : ST → ℝ) : acousticInteriorCenteredVariation 0 a u = u := by
  funext s
  rw [acousticInteriorCenteredVariation, neg_zero, zero_mul, Real.exp_zero, one_mul]

/-- The slices through the points of the orbit are translations in time of the slice through the origin. -/
private theorem slice_orbit (rate : ℝ × ℝ) (t : ℝ) (f : Cell → ℝ) :
    graphTrialBallSlowSlice rate (t • rate) f = fun s : ST => graphTrialBallSlowSlice rate 0 f (s.1 + t, s.2) := by
  funext s
  change f (s.1 • rate + t • rate, s.2) = f ((s.1 + t) • rate + 0, s.2)
  rw [add_smul, add_zero]

/-- The normalized operator without damping and shift at a point of the orbit. -/
private theorem normalized_orbit (α ε : ℝ) (rate : ℝ × ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space) (G u : Cell → ℝ)
    (t : ℝ) (y : Space) :
    shiftedInteriorNormalizedOperator α 0 0 ε e (graphTrialBallSlowSlice rate (t • rate) G)
        (graphTrialBallSlowSlice rate (t • rate) u) y =
      acousticInteriorVariation α 0
        (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate 0 G) (t, similarityToHyperboloid y))
        ((α * ε / 2) • acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate 0 u)
          (t, similarityToHyperboloid y))
        (acousticInteriorCartesianSecond e (graphTrialBallSlowSlice rate 0 G) (t, similarityToHyperboloid y))
        ((α * ε / 2) • acousticInteriorCartesianSecond e (graphTrialBallSlowSlice rate 0 u)
          (t, similarityToHyperboloid y)) / (α * ε / 2) := by
  obtain ⟨h₁, h₂⟩ := jets_translate e (graphTrialBallSlowSlice rate 0 G) t (similarityToHyperboloid y)
  obtain ⟨h₃, h₄⟩ := jets_translate e (graphTrialBallSlowSlice rate 0 u) t (similarityToHyperboloid y)
  rw [slice_orbit rate t G, slice_orbit rate t u, ← h₁, ← h₂, ← h₃, ← h₄]
  simp only [shiftedInteriorNormalizedOperator, centeredVariation_zero]

end Translate

/-- The comparison for an arbitrary orthonormal basis. -/
private theorem lineEval_true (q : JoinedParams) (e : OrthonormalBasis (Fin 3) ℝ Space) {G : Cell → ℝ} {φ : ST → ℝ} {t : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hφ : φ =ᶠ[𝓝 (t, y)] interiorSimilarityGraph (graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) 0 G))
    (hG : ContDiffAt ℝ 2 G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y))
    (hw : 0 < seedSlope (seedTrialOpBallFirst q.ε q.Ω e G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike
      (seedTrialOpBallFirst q.ε q.Ω e G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)))
    (hzero : graphTrialAcoustic q.α 0 (fun s : ST × ℝ => φ s.1) ((t, y), 0) = 0) (g : Ball) :
    shiftedInteriorChartOperator q.α 0 0 (q.ε⁻¹ • q.Ω) e
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η G) (lineBallPull g)
          (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y) =
      seedSpacelike (seedTrialOpBallFirst q.ε q.Ω e G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)) /
          seedSlope (seedTrialOpBallFirst q.ε q.Ω e G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)) *
        lineEval q (seedLinearizedTrueCoefficients q.α φ (t, y)) g (t • q.ε⁻¹ • q.Ω, y) := by
  have hα := q.alpha_pos
  have hε := q.eps_pos.ne'
  have hLam : q.α * q.L < 1 := by
    have h := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h
  set rate : ℝ × ℝ := q.ε⁻¹ • q.Ω with hrate
  set Y := similarityToHyperboloid y with hY
  let G₀ : ST → ℝ := graphTrialBallSlowSlice rate 0 G
  let u₀ : ST → ℝ := graphTrialBallSlowSlice rate 0 (lineBallPull g)
  have hι : ContDiff ℝ 2 fun s : ST => ((s.1 • rate + 0, s.2) : Cell) := by fun_prop
  have hpt : (((t, Y) : ST).1 • rate + 0, ((t, Y) : ST).2) = ((t • rate, Y) : Cell) := by
    rw [add_zero]
  have hG₀ : ContDiffAt ℝ 2 G₀ (t, Y) := by
    refine ContDiffAt.comp (g := G) (t, Y) ?_ hι.contDiffAt
    rw [hpt]
    exact hG
  have hu : ContDiff ℝ 2 (lineBallPull g : Cell → ℝ) := (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hu₀ : ContDiffAt ℝ 2 u₀ (t, Y) := (hu.comp hι).contDiffAt
  have hF : seedTrialOpBallFirst q.ε q.Ω e G (t • rate, Y) =
      acousticInteriorCartesianFirst e G₀ (t, Y) := by
    change acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate (t • rate) G) (0, Y) = _
    rw [slice_orbit]
    exact (jets_translate e G₀ t Y).1
  have hzero' : graphTrialAcoustic q.α 0 (fun s : ST × ℝ => interiorSimilarityGraph G₀ s.1) ((t, y), 0) = 0 := by
    refine Eq.trans ?_ hzero
    refine graphTrialAcoustic_congr ?_
    exact (continuous_fst.continuousAt (x := (((t, y), 0) : ST × ℝ))).eventually hφ.symm
  have hsource := graphTrialShiftedPhaseLinearization_interiorCartesian_source (δ := 0) (γ := 0) hα q.L_pos hLam hε
    e hy hG₀ hu₀ (by rw [← hF]; exact hw) (by rw [← hF]; exact hW) hzero'
  -- the variation in the physical coordinates
  have hvar : (fun s : ST => u₀ (s.1, similarityToHyperboloid s.2)) =ᶠ[𝓝 (t, y)]
      fun s => (g : Cell → ℝ) (orbit q s) := pull_orbit_eventuallyEq q g hy
  have hgs : ContDiffAt ℝ 2 (fun s : ST => (g : Cell → ℝ) (orbit q s)) (t, y) :=
    (((joinedSmoothAlgebra_contDiff g).comp (orbit q).contDiff).of_le (by simp)).contDiffAt
  have hlin : graphTrialShiftedPhaseLinearization q.α 0 0 (interiorSimilarityGraph G₀)
      (fun s : ST => u₀ (s.1, similarityToHyperboloid s.2)) (t, y) =
        lineEval q (seedLinearizedTrueCoefficients q.α φ (t, y)) g (t • rate, y) := by
    rw [graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq _ _ _ _ hvar,
      ← graphTrialShiftedPhaseLinearization_congr_base _ hφ,
      graphTrialShiftedPhaseLinearization_eq_tubeOperator _ _ _ _ hgs, tubeOperator_orbit]
    rfl
  refine (shiftedInteriorChartOperator_eq_normalized hα.ne' hε rate e _ hu.contDiffAt).trans ?_
  refine (normalized_orbit q.α q.ε rate e G (lineBallPull g : Cell → ℝ) t y).trans ?_
  rw [hF, ← hlin, ← hsource, centeredVariation_zero]

/-- Section 6.5: let `|y| < 1`, let the graph `φ` agree near `(t, y)` with the similarity graph of
the restriction of `G` to the orbit of the time through the origin of the torus, let `G` be of class
`C²` at the corresponding point of the ball, let its denominators be positive there, and let `φ`
solve the undamped equation at `(t, y)`. Then the linearization at `G` without damping and shift, in
the hyperboloidal coordinates, on the pullback of a smooth function `g`, is `W / w` times the
operator with the coefficients of the linearization at `φ`. -/
theorem seedLinearized_lineEval_true (q : JoinedParams) {G : Cell → ℝ} {φ : ST → ℝ} {t : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hφ : φ =ᶠ[𝓝 (t, y)] interiorSimilarityGraph (graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) 0 G))
    (hG : ContDiffAt ℝ 2 G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y))
    (hw : 0 < seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike
      (seedTrialOpBallFirst q.ε q.Ω stdBasis G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)))
    (hzero : graphTrialAcoustic q.α 0 (fun s : ST × ℝ => φ s.1) ((t, y), 0) = 0) (g : Ball) :
    shiftedInteriorChartOperator q.α 0 0 (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η G) (lineBallPull g)
          (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y) =
      seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)) /
          seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis G (t • q.ε⁻¹ • q.Ω, similarityToHyperboloid y)) *
        lineEval q (seedLinearizedTrueCoefficients q.α φ (t, y)) g (t • q.ε⁻¹ • q.Ω, y) :=
  lineEval_true q stdBasis hy hφ hG hw hW hzero g

end NLW

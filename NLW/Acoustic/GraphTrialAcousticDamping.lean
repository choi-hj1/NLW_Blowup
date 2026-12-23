module

public import NLW.Acoustic.ConditionalFiniteTimeBlowup
import Mathlib.Tactic.Ring

/-! # Damping in the frozen acoustic equation

A frozen graph is lifted from spacetime by projection off the independent
scale. Its normalized acoustic coefficient is affine in the damping.
-/

public section

namespace NLW

open Metric

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

private theorem fderiv_graphTrialDamping_lift (f : ST → ℝ) (q w : Point) :
    fderiv ℝ (fun r : Point ↦ f r.1) q w = fderiv ℝ f q.1 w.1 := by
  by_cases hf : DifferentiableAt ℝ f q.1
  · exact DFunLike.congr_fun (hf.hasFDerivAt.comp q hasFDerivAt_fst).fderiv w
  · have hsection : DifferentiableAt ℝ (fun x : ST ↦ (x, q.2)) q.1 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hlift : ¬ DifferentiableAt ℝ (fun r : Point ↦ f r.1) q := by
      intro h
      have hcomp := h.comp (f := fun x : ST ↦ (x, q.2))
        (g := fun r : Point ↦ f r.1) q.1 hsection
      exact hf hcomp
    rw [fderiv_zero_of_not_differentiableAt hlift,
      fderiv_zero_of_not_differentiableAt hf] <;> rfl

private theorem graphTrialVector_fst_damping_lift (δ : ℝ) (ψ : ST → ℝ)
    (v : ST) (q : Point) :
    (graphTrialVector δ (fun r : Point ↦ ψ r.1) v q).1 =
      graphPhysicalVector ψ v q.1 := by
  unfold graphTrialVector graphPhysicalVector phaseGraphSlope acousticFieldDeriv trialClockField
  dsimp only
  rw [fderiv_graphTrialDamping_lift, fderiv_graphTrialDamping_lift, one_mul]

/-- The normalized phase equation (2.3) has damping coefficient `1 + 2 * α` on a fixed frozen graph.
-/
theorem graphTrialAcoustic_eq_add_damping (α δ : ℝ) (ψ : ST → ℝ) (z : Point) :
    graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) z =
      graphTrialAcoustic α 0 (fun q : Point ↦ ψ q.1) z + (1 + 2 * α) * δ := by
  let Ψ : Point → ℝ := fun q ↦ ψ q.1
  let M : ST → ℝ := fun x ↦ graphWaveTrace (fun v ↦ (graphPhysicalVector ψ v x).1 ^ 2)
  have hvec (d : ℝ) (v : ST) (q : Point) :
      (graphTrialVector d Ψ v q).1 = graphPhysicalVector ψ v q.1 :=
    graphTrialVector_fst_damping_lift d ψ v q
  have hder (d : ℝ) (v : ST) (f : ST → ℝ) (q : Point) :
      acousticFieldDeriv (graphTrialVector d Ψ v) (fun r : Point ↦ f r.1) q =
        fderiv ℝ f q.1 (graphPhysicalVector ψ v q.1) := by
    unfold acousticFieldDeriv
    rw [fderiv_graphTrialDamping_lift, hvec]
  have hmass (d : ℝ) : graphTrialMassSq d Ψ = fun q : Point ↦ M q.1 := by
    funext q
    simp only [graphTrialMassSq, hvec, M]
  have hwave :
      graphTrialWave δ Ψ (fun q : Point ↦ q.1.1) z =
        graphTrialWave 0 Ψ (fun q : Point ↦ q.1.1) z := by
    unfold graphTrialWave
    apply congrArg graphWaveTrace
    funext v
    let f : ST → ℝ := fun x ↦ fderiv ℝ (fun y : ST ↦ y.1) x (graphPhysicalVector ψ v x)
    have hi (d : ℝ) :
        acousticFieldDeriv (graphTrialVector d Ψ v) (fun q : Point ↦ q.1.1) =
          fun q : Point ↦ f q.1 :=
      funext (hder d v (fun y : ST ↦ y.1))
    rw [hi δ, hi 0, hder δ v f z, hder 0 v f z]
  have hpair :
      graphTrialPhasePair δ Ψ (fun q ↦ Real.log (graphTrialMassSq δ Ψ q)) z =
        graphTrialPhasePair 0 Ψ (fun q ↦ Real.log (graphTrialMassSq 0 Ψ q)) z := by
    rw [hmass δ, hmass 0]
    unfold graphTrialPhasePair
    apply congrArg graphWaveTrace
    funext v
    rw [hvec δ v z, hvec 0 v z, hder δ v (fun x ↦ Real.log (M x)) z,
      hder 0 v (fun x ↦ Real.log (M x)) z]
  change graphTrialAcoustic α δ Ψ z = graphTrialAcoustic α 0 Ψ z + (1 + 2 * α) * δ
  unfold graphTrialAcoustic
  rw [hwave, hpair, hmass δ, hmass 0]
  simp only [mul_zero, add_zero]

/-- Subtracting two frozen acoustic values isolates the damping increment. -/
theorem graphTrialAcoustic_sub_damping (α δ δ' : ℝ) (ψ : ST → ℝ) (z : Point) :
    graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) z -
      graphTrialAcoustic α δ' (fun q : Point ↦ ψ q.1) z = (δ - δ') * (1 + 2 * α) := by
  rw [graphTrialAcoustic_eq_add_damping α δ ψ z, graphTrialAcoustic_eq_add_damping α δ' ψ z]
  ring

/-- The frozen acoustic equation determines the damping when its coefficient is nonzero. -/
theorem eq_damping_of_graphTrialAcoustic_eq_zero {α δ δ' : ℝ} {ψ : ST → ℝ} {z : Point}
    (hk : 1 + 2 * α ≠ 0)
    (h : graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) z = 0)
    (h' : graphTrialAcoustic α δ' (fun q : Point ↦ ψ q.1) z = 0) :
    δ = δ' := by
  have hmul : (δ - δ') * (1 + 2 * α) = 0 := by
    rw [← graphTrialAcoustic_sub_damping α δ δ' ψ z, h, h', sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk)

/-- The absolute difference of frozen acoustic values is bounded by the
absolute damping increment times the absolute damping coefficient. -/
theorem abs_graphTrialAcoustic_sub_le (α δ δ' : ℝ) (ψ : ST → ℝ) (z : Point) :
    |graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) z -
      graphTrialAcoustic α δ' (fun q : Point ↦ ψ q.1) z| ≤ |δ - δ'| * |1 + 2 * α| :=
  le_of_eq ((congrArg abs (graphTrialAcoustic_sub_damping α δ δ' ψ z)).trans (abs_mul _ _))

/-- The group (A) frozen equation at any one point of the punctured ball
forces two damping parameters for the same base to coincide. -/
theorem GraphJoinBaseInputs.eq_damping {p : ℕ} (_ho : Odd p)
    (_hp : conditionalBlowupThreshold ≤ p) {rate : Angles} {L₁ L₂ δ δ' R ε : ℝ}
    {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (h' : GraphJoinBaseInputs p rate L₁ L₂ δ' R ε base)
    (hk : 1 + 2 * (2 / ((p : ℝ) - 1)) ≠ 0) {θ : Angles} {y : Space}
    (hy : y ∈ ball (0 : Space) R) (hy₀ : y ≠ 0) :
    δ = δ' := by
  obtain ⟨-, -, -, -, -, -, -, -, hsolve⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hsolve'⟩ := h'
  exact eq_damping_of_graphTrialAcoustic_eq_zero hk
    (hsolve θ y hy hy₀) (hsolve' θ y hy hy₀)

end NLW

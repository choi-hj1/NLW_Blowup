module

public import NLW.Acoustic.SeedLinearizedFrame
public import NLW.Acoustic.SeedTrialOpBallDamping
import all NLW.Acoustic.SeedTrialOpGlobalBounds
import NLW.Acoustic.SeedTrialOpCovariance
import NLW.Acoustic.SeedCartesianAxisEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the true linearization on the ball

Section 6.5. On the ball the graph is `g_b + (α ε / 2) v`. The coefficients of its linearization in
the frame `∂_τ, E_1, E_2, E_3` are the values on unit jets. In the chart recentered at a point they
are the values, at the jets in the chart, on unit jets turned by the rotation between the two
frames.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

section Jets

variable {n : ℕ}

/-- The variation of `k W / w` at the endpoint of the segment. -/
@[expose] noncomputable def seedLinearizedChirp (α c : ℝ) (p v q : SeedFirstJet n) : ℝ :=
  let X := seedJetSegment p v c 1
  (1 + 2 * α) * ((seedSpacelikeVariation X q * seedSlope X - seedSpacelike X * q.1) /
    seedSlope X ^ 2)

/-- The variation of the damped equation is the undamped one plus `δ` times the variation of
`k W / w`. -/
theorem acousticInteriorVariation_eq_seedLinearizedValue (α δ c : ℝ) (p v q : SeedFirstJet n)
    (H V K : SeedHessianJet n) :
    acousticInteriorVariation α δ (seedJetSegment p v c 1) q (H + c • V) K =
      seedLinearizedValue α c p v q H V K + δ * seedLinearizedChirp α c p v q := by
  simp only [seedLinearizedValue, seedLinearizedChirp, acousticInteriorVariation]
  ring

theorem seedLinearizedChirp_zero (α c : ℝ) (p v : SeedFirstJet n) :
    seedLinearizedChirp α c p v 0 = 0 := by
  simp [seedLinearizedChirp, seedSpacelikeVariation]

private theorem rotateSecond_add_smul (O : Matrix (Fin n) (Fin n) ℝ) (H V : SeedHessianJet n)
    (c : ℝ) : seedTrialOpRotateSecond O H + c • seedTrialOpRotateSecond O V =
      seedTrialOpRotateSecond O (H + c • V) := by
  have h : Matrix.of (H + c • V).1 = Matrix.of H.1 + c • Matrix.of V.1 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change O * Matrix.of H.1 * Oᵀ + c • (O * Matrix.of V.1 * Oᵀ) = O * Matrix.of (H + c • V).1 * Oᵀ
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · change O *ᵥ H.2.1 + c • (O *ᵥ V.2.1) = O *ᵥ (H.2.1 + c • V.2.1)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]

variable {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
include hO

/-- The value of the linearization does not change under a change of the orthonormal frame. -/
theorem seedLinearizedValue_rotate (α c : ℝ) (p v q : SeedFirstJet n) (H V K : SeedHessianJet n) :
    seedLinearizedValue α c (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O v)
        (seedTrialOpRotateFirst O q) (seedTrialOpRotateSecond O H) (seedTrialOpRotateSecond O V)
          (seedTrialOpRotateSecond O K) = seedLinearizedValue α c p v q H V K := by
  simp only [seedLinearizedValue, acousticInteriorVariation, rotateSecond_add_smul,
    seedJetSegment_rotate, seedContract_seedTensor_rotate hO,
    seedContract_seedTensorVariation_rotate hO, mul_zero, zero_mul]

theorem seedLinearizedChirp_rotate (α c : ℝ) (p v q : SeedFirstJet n) :
    seedLinearizedChirp α c (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O v)
        (seedTrialOpRotateFirst O q) = seedLinearizedChirp α c p v q := by
  simp only [seedLinearizedChirp, seedJetSegment_rotate, seedSpacelike_rotate hO,
    seedSpacelikeVariation_rotate hO]
  rfl

end Jets

section Ball

variable (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ)

/-- The coefficient of `X_k X_l` in the linearization at `g_b + (α ε / 2) v`. -/
@[expose] noncomputable def seedLinearizedBall₂ (k l : Option (Fin 3)) (z : Slow) : ℝ :=
  seedLinearizedValue α (α * ε / 2) (seedTrialOpBallBase g b z) (seedTrialOpBallFirst ε Ω b v z) 0
    (seedTrialOpBallHessian g b z) (seedTrialOpBallSecond ε Ω b v z) (seedTrialOpUnitSecond k l)

/-- The coefficient of `X_k` in the linearization without damping and shift. -/
@[expose] noncomputable def seedLinearizedBall₁ (k : Option (Fin 3)) (z : Slow) : ℝ :=
  seedLinearizedValue α (α * ε / 2) (seedTrialOpBallBase g b z) (seedTrialOpBallFirst ε Ω b v z)
    (seedTrialOpUnitFirst k) (seedTrialOpBallHessian g b z) (seedTrialOpBallSecond ε Ω b v z)
      (seedTrialOpConnection (fun j => seedTrialOpCoordinate b j z.2) k)

/-- The coefficient of `X_k` in the variation of the damping term, without the factor `δ`. -/
@[expose] noncomputable def seedLinearizedBallD (k : Option (Fin 3)) (z : Slow) : ℝ :=
  seedLinearizedChirp α (α * ε / 2) (seedTrialOpBallBase g b z) (seedTrialOpBallFirst ε Ω b v z)
    (seedTrialOpUnitFirst k)

variable {α ε Ω g b v}

/-- The jets of the graph `g_b + (α ε / 2) v` along the clock orbits. -/
theorem seedLinearized_graph_jets (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hv : ContDiff ℝ 2 v) (z : Slow) :
    let G : Slow → ℝ := fun y => hyperboloidReferenceHeight g y.2 + α * ε / 2 * v y
    seedTrialOpBallFirst ε Ω b G z = seedJetSegment (seedTrialOpBallBase g b z)
        (seedTrialOpBallFirst ε Ω b v z) (α * ε / 2) 1 ∧
      seedTrialOpBallSecond ε Ω b G z = seedTrialOpBallHessian g b z +
        (α * ε / 2) • seedTrialOpBallSecond ε Ω b v z := by
  intro G
  have hG : ContDiffAt ℝ 2 (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2) :=
    (((contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd).of_le (by simp)).contDiffAt
  have hV : ContDiffAt ℝ 2 (seedInputsOrbit ε Ω v z.1) (0, z.2) :=
    (hv.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk
      contDiff_snd)).contDiffAt
  constructor
  · have h := acousticInteriorCartesianFirst_seed_segment b (hG.differentiableAt (by simp))
      (hV.differentiableAt (by simp)) (α * ε / 2) 1
    rw [one_mul] at h
    exact h
  · exact acousticInteriorCartesianSecond_seed_add b hG hV (α * ε / 2)

/-- The coefficients of the damped linearization at the graph `g_b + (α ε / 2) v`. -/
theorem seedLinearizedCoeff_graph (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hv : ContDiff ℝ 2 v) (δ : ℝ) (z : Slow) :
    let G : Slow → ℝ := fun y => hyperboloidReferenceHeight g y.2 + α * ε / 2 * v y
    let P := seedTrialOpBallFirst ε Ω b G z
    let H := seedTrialOpBallSecond ε Ω b G z
    (∀ k l, seedLinearizedCoeff₂ α δ P H k l = seedLinearizedBall₂ α ε Ω g b v k l z) ∧
      (∀ k, seedLinearizedCoeff₁ α δ P H (fun j => seedTrialOpCoordinate b j z.2) k =
        seedLinearizedBall₁ α ε Ω g b v k z + δ * seedLinearizedBallD α ε Ω g b v k z) ∧
      seedLinearizedCoeff₁ α δ P H 0 none =
        seedLinearizedBall₁ α ε Ω g b v none z + δ * seedLinearizedBallD α ε Ω g b v none z := by
  intro G P H
  obtain ⟨hP, hH⟩ := seedLinearized_graph_jets (α := α) (ε := ε) (Ω := Ω) (b := b) hg hge hv z
  have hP' : P = _ := hP
  have hH' : H = _ := hH
  rw [hP', hH']
  refine ⟨fun k l => ?_, fun k => ?_, ?_⟩
  · rw [seedLinearizedCoeff₂, acousticInteriorVariation_eq_seedLinearizedValue,
      seedLinearizedChirp_zero, mul_zero, add_zero]
    rfl
  · rw [seedLinearizedCoeff₁, acousticInteriorVariation_eq_seedLinearizedValue]
    rfl
  · rw [seedLinearizedCoeff₁, acousticInteriorVariation_eq_seedLinearizedValue]
    rfl

end Ball

section Turn

variable {g : ℝ → ℝ} {v : Slow → ℝ}

/-- The second jets of a field in the chart recentered at `x` are the rotated second jets in the global
frame at the image point. -/
theorem seedLinearized_second_turn (hv : ContDiff ℝ 2 v) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (z : Slow) :
    seedTrialOpChartSecond ε Ω b x v z = seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2)
      (seedTrialOpBallSecond ε Ω b v (z.1, joinedHyperboloidBoost z.2 (-x))) := by
  obtain ⟨e, hO, he⟩ := exists_basis_turn b x z.2
  have hV : ContDiff ℝ 2 (seedInputsOrbit ε Ω v z.1) :=
    hv.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)
  have h := acousticInteriorCartesianSecond_comp_boost (e := b) (e' := e) (c := -x)
    (z := ((0 : ℝ), z.2)) he hV.contDiffAt
  rw [acousticInteriorCartesianSecond_rotate e b, hO] at h
  exact h

/-- The values of the linearization at an image point in the global frame are the values in the chart
on rotated test jets. -/
theorem seedLinearizedValue_turn (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hv : ContDiff ℝ 2 v) (α ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space)
    (z : Slow) (q : SeedFirstJet 3) (K : SeedHessianJet 3) :
    let y : Slow := (z.1, joinedHyperboloidBoost z.2 (-x))
    let O := seedTrialOpTurnMatrix b x z.2
    let p := acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2)
    seedLinearizedValue α (α * ε / 2) (seedTrialOpBallBase g b y) (seedTrialOpBallFirst ε Ω b v y) q
        (seedTrialOpBallHessian g b y) (seedTrialOpBallSecond ε Ω b v y) K =
      seedLinearizedValue α (α * ε / 2) p (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst O q)
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartSecond ε Ω b x v z) (seedTrialOpRotateSecond O K) ∧
    seedLinearizedChirp α (α * ε / 2) (seedTrialOpBallBase g b y) (seedTrialOpBallFirst ε Ω b v y) q =
      seedLinearizedChirp α (α * ε / 2) p (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst O q) := by
  intro y O p
  obtain ⟨hO, h₁, h₂, h₃⟩ := seedTrialOp_jets_turn hg hge (hv.of_le one_le_two) ε Ω b x z
  have h₄ := seedLinearized_second_turn hv ε Ω b x z
  constructor
  · rw [show p = _ from h₁, h₂, h₃, h₄]
    exact (seedLinearizedValue_rotate hO α (α * ε / 2) _ _ q _ _ K).symm
  · rw [show p = _ from h₁, h₂]
    exact (seedLinearizedChirp_rotate hO α (α * ε / 2) _ _ q).symm

end Turn

end NLW

module

public import NLW.Acoustic.JoinedLinearLineContinuity
import all NLW.Acoustic.JoinedLinearLineContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodic test functions for the coefficients of an operator

Section 6.5. An operator of second order in the physical fields determines its coefficients at a
point, up to symmetrization of the second order part. The functions which are needed can be taken
periodic in the two angles: the coordinate in the direction of the time is replaced by a sine.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {q : JoinedParams}

/-- The first angle. -/
private noncomputable def angle : Cell →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space)

/-- A smooth function of the first angle. -/
private noncomputable def onAngle (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : Ball :=
  ⟨fun y => φ (angle y), mem_joinedSmoothAlgebra (hφ.comp angle.contDiff)⟩

private theorem phys_onAngle {φ φ' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ∀ s, HasDerivAt φ (φ' s) s) (b : Fin 4)
    (y : Cell) : (q.linePhys b (onAngle φ hφ) : Cell → ℝ) y = φ' (angle y) * angle (q.lineStep b) := by
  rw [linePhys_eq_fderiv]
  have h₁ : HasFDerivAt (fun y => φ (angle y)) (φ' (angle y) • angle) y :=
    (h (angle y)).comp_hasFDerivAt y angle.hasFDerivAt
  change fderiv ℝ (fun y => φ (angle y)) y (q.lineStep b) = _
  rw [h₁.fderiv]
  rfl

private theorem angle_step (b : Fin 4) : angle (q.lineStep b) = if (0 : Fin 4) = b then q.ε⁻¹ * q.Ω.1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · rw [ite_eq_left rfl]
    change (1 : ℝ) * (q.ε⁻¹ * q.Ω.1) = _
    rw [one_mul]
  · rw [ite_eq_right (Fin.succ_ne_zero i).symm]
    change (0 : ℝ) * (q.ε⁻¹ * q.Ω.1) = _
    rw [zero_mul]

/-- The jets at a point of functions which replace the coordinates. -/
private structure TestJets (q : JoinedParams) (p : Cell) (c : Fin 4 → Ball) : Prop where
  periodic : ∀ a, c a ∈ joinedLinearBallPeriodic
  value : ∀ a, (c a : Cell → ℝ) p = 0
  first : ∀ a b, (q.linePhys b (c a) : Cell → ℝ) p = if a = b then 1 else 0
  second : ∀ a k l, (q.linePhys k (q.linePhys l (c a)) : Cell → ℝ) p = 0

private theorem exists_testJets (hΩ : q.Ω.1 ≠ 0) (p : Cell) : ∃ c : Fin 4 → Ball, TestJets q p c := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hε := q.eps_pos.ne'
  set r := q.ε / q.Ω.1 with hr
  let φ : ℝ → ℝ := fun s => r * (Real.sin (2 * Real.pi * (s - angle p)) / (2 * Real.pi))
  let φ₁ : ℝ → ℝ := fun s => r * Real.cos (2 * Real.pi * (s - angle p))
  let φ₂ : ℝ → ℝ := fun s => r * (-Real.sin (2 * Real.pi * (s - angle p)) * (2 * Real.pi))
  have hin (s : ℝ) : HasDerivAt (fun s => 2 * Real.pi * (s - angle p)) (2 * Real.pi) s := by
    simpa using ((hasDerivAt_id s).sub_const (angle p)).const_mul (2 * Real.pi)
  have hs : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * (s - angle p) := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul ((Real.contDiff_sin.comp hs).div_const _)
  have hφ₁ : ContDiff ℝ ∞ φ₁ := contDiff_const.mul (Real.contDiff_cos.comp hs)
  have d₀ (s : ℝ) : HasDerivAt φ (φ₁ s) s := by
    have h := (((Real.hasDerivAt_sin _).comp s (hin s)).div_const (2 * Real.pi)).const_mul r
    refine h.congr_deriv ?_
    rw [mul_div_assoc, div_self hπ.ne', mul_one]
  have d₁ (s : ℝ) : HasDerivAt φ₁ (φ₂ s) s := ((Real.hasDerivAt_cos _).comp s (hin s)).const_mul r
  have h0 : 2 * Real.pi * (angle p - angle p) = 0 := by rw [sub_self, mul_zero]
  have hper : onAngle φ hφ ∈ joinedLinearBallPeriodic := fun i y => by
    change φ (angle (y + joinedLinearTorusUnit i)) = φ (angle y)
    rw [map_add]
    have h₁ : angle (joinedLinearTorusUnit i) = if i = 0 then 1 else 0 := by
      fin_cases i <;> rfl
    rw [h₁]
    split
    · change r * (Real.sin (2 * Real.pi * (angle y + 1 - angle p)) / _) = r * (Real.sin _ / _)
      rw [show 2 * Real.pi * (angle y + 1 - angle p) = 2 * Real.pi * (angle y - angle p) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    · rw [add_zero]
  have hphys (b : Fin 4) : q.linePhys b (onAngle φ hφ) = (if (0 : Fin 4) = b then q.ε⁻¹ * q.Ω.1 else 0) •
      onAngle φ₁ hφ₁ := by
    refine Subtype.ext (funext fun y => ?_)
    rw [phys_onAngle hφ d₀, angle_step]
    exact mul_comm _ _
  refine ⟨Fin.cases (onAngle φ hφ) fun i => coord q p i.succ, ?_, ?_, ?_, ?_⟩
  · refine fun a => Fin.cases hper (fun i => ?_) a
    refine fun j y => ?_
    change dual q i.succ (y + joinedLinearTorusUnit j - p) = dual q i.succ (y - p)
    rw [add_sub_right_comm, map_add]
    have h₁ : dual q i.succ (joinedLinearTorusUnit j) = 0 := rfl
    rw [h₁, add_zero]
  · refine fun a => Fin.cases ?_ (fun i => coord_self p i.succ) a
    change φ (angle p) = 0
    change r * (Real.sin (2 * Real.pi * (angle p - angle p)) / _) = 0
    rw [h0, Real.sin_zero, zero_div, mul_zero]
  · refine fun a => Fin.cases (fun b => ?_) (fun i b => ?_) a
    · change (q.linePhys b (onAngle φ hφ) : Cell → ℝ) p = _
      rw [phys_onAngle hφ d₀, angle_step]
      change r * Real.cos (2 * Real.pi * (angle p - angle p)) * _ = _
      rw [h0, Real.cos_zero, mul_one]
      split
      · rw [hr]
        field_simp
      · exact mul_zero _
    · change (q.linePhys b (coord q p i.succ) : Cell → ℝ) p = _
      rw [phys_coord hΩ]
      split <;> rfl
  · refine fun a => Fin.cases (fun k l => ?_) (fun i k l => ?_) a
    · change (q.linePhys k (q.linePhys l (onAngle φ hφ)) : Cell → ℝ) p = 0
      rw [hphys, Derivation.map_smul]
      change _ * (q.linePhys k (onAngle φ₁ hφ₁) : Cell → ℝ) p = 0
      rw [phys_onAngle hφ₁ d₁]
      change _ * (r * (-Real.sin (2 * Real.pi * (angle p - angle p)) * _) * _) = 0
      rw [h0, Real.sin_zero, neg_zero, zero_mul, mul_zero, zero_mul, mul_zero]
    · change (q.linePhys k (q.linePhys l (coord q p i.succ)) : Cell → ℝ) p = 0
      rw [phys_coord hΩ]
      split
      · rw [Derivation.map_one_eq_zero]
        rfl
      · rw [map_zero]
        rfl

/-- For every index and every point there are a periodic smooth function `g` and a number `s` such that the
symmetrized coefficient of every operator at the point is `s` times the value of the operator on `g`. The
first component of `Ω` is not zero. -/
theorem exists_seedLinearized_periodic_lineSym (hΩ : q.Ω.1 ≠ 0) (a : Q) (p : Cell) : ∃ g ∈ joinedLinearBallPeriodic,
    ∃ s : ℝ, ∀ e : LineCoefficients (Fin 4) (Cell → ℝ), lineSym e a p = s * lineEval q e g p := by
  obtain ⟨c, hc⟩ := exists_testJets hΩ p
  rcases a with _ | i | ⟨i, j⟩
  · refine ⟨1, one_mem _, 1, fun e => ?_⟩
    have h₁ (k : Fin 4) : q.linePhys k (1 : Ball) = 0 := Derivation.map_one_eq_zero _
    simp only [lineEval, h₁, map_zero]
    change e.zero p = 1 * (∑ k, ∑ l, e.two k l p * (0 : ℝ) + ∑ k, e.one k p * (0 : ℝ) + e.zero p * 1)
    simp
  · refine ⟨c i, hc.periodic i, 1, fun e => ?_⟩
    simp only [lineEval, hc.second, hc.first, hc.value]
    change e.one i p = _
    simp
  · refine ⟨c i * c j, mul_mem (hc.periodic i) (hc.periodic j), 1 / 2, fun e => ?_⟩
    have hmul (f g : Ball) : ((f * g : Ball) : Cell → ℝ) p = (f : Cell → ℝ) p * (g : Cell → ℝ) p := rfl
    have hadd (f g : Ball) : ((f + g : Ball) : Cell → ℝ) p = (f : Cell → ℝ) p + (g : Cell → ℝ) p := rfl
    have h₁ (l : Fin 4) : (q.linePhys l (c i * c j) : Cell → ℝ) p = 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hadd, hmul, hmul, hc.value, hc.value, zero_mul,
        zero_mul, add_zero]
    have h₂ (k l : Fin 4) : (q.linePhys k (q.linePhys l (c i * c j)) : Cell → ℝ) p =
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if j = k then 1 else 0) * (if i = l then 1 else 0) := by
      rw [Derivation.leibniz, map_add]
      simp only [Derivation.leibniz, smul_eq_mul]
      simp only [hadd, hmul, hc.value, hc.first, hc.second]
      ring
    simp only [lineEval, h₁, h₂, hmul, hc.value, mul_zero, sum_const_zero, add_zero, mul_add, sum_add_distrib]
    change (e.two i j p + e.two j i p) / 2 = _
    simp
    ring

end NLW

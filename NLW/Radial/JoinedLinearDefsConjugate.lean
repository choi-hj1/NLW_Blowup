module

public import NLW.Radial.JoinedLinearDefsTransition
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Radial.Increasing
import NLW.Radial.JoinedLinearBridgeChain
import NLW.Radial.JoinedLinearBridgeOperator
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The outer operator on the outer representation of a field

Section 5.2, (5.14) and (5.3), in the variable `x`. Near the interface and on the unit sphere the
outer operator `L_x` applied to the representation `T f` of a field on the ball is the
representation of the source `L_b f`, that is, `d_b ε² / (4 κ)` times `L_b f` at the corresponding
point. The calculation uses the algebraic identity of `NLW.Radial.JoinedLinearBridgeOperator`.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Rotations

private theorem constant_coordinate (i j : Fin 3) :
    ballConstantField (ballFrame i) (joinedLinearCoordinate j) = if i = j then 1 else 0 :=
  Subtype.ext <| funext fun y => by
    let L : Cell →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space →L[ℝ] ℝ) ∘L
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space
    have h : (ballConstantField (ballFrame i) (joinedLinearCoordinate j) : Cell → ℝ) y =
        L ((0, ballFrame i) + 0) :=
      congrArg (fun T : Cell →L[ℝ] ℝ => T ((0, ballFrame i) + 0)) (L.hasFDerivAt (x := y)).fderiv
    rw [h, add_zero]
    change ballFrame i j = _
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij]
      simp [ballFrame]
    · rw [ite_eq_right hij]
      simp [ballFrame, Ne.symm hij]

private theorem constant_comm (i j : Fin 3) (f : Ball) :
    ballConstantField (ballFrame i) (ballConstantField (ballFrame j) f) =
      ballConstantField (ballFrame j) (ballConstantField (ballFrame i) f) := by
  rw [← sub_eq_zero]
  exact (joinedAffineDerivation_comm _ _ _ _ f).trans
    (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) f)

/-- The squares of the rotations and the flat Laplacian. -/
theorem sum_joinedBallLetter_rotation_sq {S : ℝ} (hS : S ≠ 0) (f : Ball) :
    (S ^ 2) • ∑ i, joinedBallLetter S (Sum.inr i) (joinedBallLetter S (Sum.inr i) f) =
      (∑ i, joinedLinearCoordinate i * joinedLinearCoordinate i) * ballFlatLaplacian f -
        ballEulerField (ballEulerField f) - ballEulerField f := by
  have h (i : Fin 3) (g : Ball) : joinedBallLetter S (Sum.inr i) g = S⁻¹ •
      (joinedLinearCoordinate i * ballConstantField (ballFrame (i + 1)) g -
        joinedLinearCoordinate (i + 1) * ballConstantField (ballFrame i) g) :=
    joinedBallLetter_rotation_eq S i g
  have hsq : S ^ 2 * (S⁻¹ * S⁻¹) = 1 := by field_simp
  simp only [h, ballFlatLaplacian_apply, ballEulerField_eq_constant, Derivation.map_smul, smul_smul,
    mul_smul_comm, ← smul_sub, ← smul_sum, hsq, one_smul, Fin.sum_univ_three, map_add, map_sub,
    Derivation.leibniz, constant_coordinate, smul_eq_mul]
  simp only [Fin.isValue, zero_add, Fin.reduceAdd, Fin.reduceEq, ite_true, ite_false, mul_one,
    mul_zero, add_zero, constant_comm 1 0, constant_comm 2 0, constant_comm 2 1]
  ring

end Rotations

section Algebra

/-- The value of `L_b f` at a point times a constant. -/
private theorem joinedLinear_mul_point (d uL uEE uE uED uDD Q M wc w w' σ k W : ℝ) (c : ℝ) :
    d * (uL + uEE + 2 * uE - Q * (wc ^ 2 * uEE + w * (w' * c - w * σ) * uE) - M * (wc * uE) -
      2 * k * (wc * uED) - k * (W * uDD)) =
    d * uL + d * uEE + 2 * (d * uE) - Q * (wc ^ 2 * (d * uEE) + w * (w' * c - w * σ) * (d * uE)) -
      M * (wc * (d * uE)) - 2 * k * (wc * (d * uED)) - k * (W * (d * uDD)) := by ring

/-- The outer operator in terms of the operator in the clock. The number `F` stands for the
divergence term. -/
private theorem joinedLinear_outer_algebra {A κ S : ℝ} (hA : A ≠ 0) (hκ : κ ≠ 0) (hS : S ≠ 0)
    (ε s B l h c σ sh α F u uE uD uL uEE uED uDD : ℝ) :
    ε ^ 2 / (4 * (κ * A)) * F +
      s * (ε * (-(ε / (2 * κ)) / A * (l * uD - h * uDD + c * A * uED))) -
      ε * B * (-(ε / (2 * κ)) / A * (l * u - h * uD + c * A * uE)) +
      1 / 4 * (S ^ 2 * ε ^ 2 * σ / κ * ((sh * uL - uEE - uE) / S ^ 2)) -
      ε ^ 2 * ((1 - A) * σ + α) / (4 * (κ * A)) * u =
    ε ^ 2 / (4 * κ) * ((F + 2 * B * (l * u - h * uD + c * A * uE) -
      2 * s * (l * uD - h * uDD + c * A * uED) + A * σ * (sh * uL - uEE - uE) -
        ((1 - A) * σ + α) * u) / A) := by
  field_simp
  ring

end Algebra

namespace JoinedParams

variable (q : JoinedParams)

private theorem hasDerivAt_principal (s : ℝ) : HasDerivAt (fun t => radialA q.α (q.v t))
    (-(ballRatioSlope q.α q.v s * q.v s + ballRatio q.α q.v s * q.v s * deriv q.v s)) s := by
  have hv := q.isBallProfile
  have h₁ : HasDerivAt (fun t => ballRatio q.α q.v t * q.v t) (ballRatioSlope q.α q.v s) s :=
    (((contDiff_ballRatio (α := q.α) hv.smooth hv.one_sub_ne).mul hv.smooth).differentiable
      (by simp) s).hasDerivAt
  have h₂ := (h₁.mul ((hv.smooth.differentiable (by simp)) s).hasDerivAt).const_sub 1
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have h := hv.one_sub_ne t
  change radialA q.α (q.v t) = 1 - 2 * q.α / (1 - q.v t ^ 2) * q.v t * q.v t
  rw [radialA]
  field_simp
  ring

section Point

variable {q} {x : ℝ} (hx : x ∈ q.clampInterval)

include hx

/-- The coefficients of the outer operator near the interface in terms of the ball coefficients. -/
private theorem outer_coefficients :
    let A := radialA q.α (q.v (q.xi x))
    let σ := 1 / Real.sinh (q.xi x) ^ 2
    joinedOuterP q.ε q.ℓ q.α q.v x = q.kappa x * A ∧
      joinedOuterB q.ε q.ℓ q.α x = q.S ^ 2 * q.ε ^ 2 * σ / q.kappa x ∧
        joinedOuterQ q.ε q.ℓ q.α q.v x =
          q.ε ^ 2 * ((1 - A) * σ + q.α ^ 2 * (3 - 2 * q.α)) / (4 * (q.kappa x * A)) := by
  intro A σ
  obtain ⟨h₁, h₂⟩ := q.mem_clampInterval.1 hx
  have hK := q.K_pos
  have hκ := q.kappa_pos x
  have hκx := kappa_eq_of_mem hx
  have hle : q.ε * x + 1 ≤ 2 * radialCut q.ε := by
    change q.ε * x + 1 ≤ 2 * q.K
    linarith
  have hge : 1 / 2 ≤ 1 + q.ε * x := by linarith [q.one_le_K]
  have hξ : 0 < radialXi q.α q.L (q.kappa x) := q.xi_pos x
  have hv := q.slope.bounds _ hξ
  have hP := outerPrincipal_eq_mul_radialA (v := q.v) q.alpha_pos q.L_pos hκ hv.1
    (hv.2.trans (sub_lt_self _ q.alpha_pos))
  have hA : 0 < A := (q.coefficient_bounds _).2.1
  have hP₀ : outerPrincipal q.α q.L q.v (q.kappa x) ≠ 0 := hP ▸ (mul_pos hκ hA).ne'
  have hS : q.S * q.ε = Real.sinh (radialXi q.α q.L 1) := div_mul_cancel₀ _ q.eps_pos.ne'
  obtain ⟨e₁, e₂, e₃⟩ := radialOuterCoefficients_eq_physical (ε := q.ε) (ℓ := q.ℓ) (α := q.α)
    (v := q.v) hge
  rw [← hκx] at e₁ e₂ e₃
  have hblend (a : ℝ) (f : ℝ → ℝ) : joinedOuterBlend (radialCut q.ε) a f (q.ε * x + 1) =
      outerBlend a f (1 + q.ε * x) := by
    rw [joinedOuterBlend_eq_outerBlend (K := radialCut q.ε) q.K_pos hle, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · exact (hblend _ _).trans (e₁.trans hP)
  · refine (hblend _ _).trans (e₂.trans ?_)
    change outerAngular q.α q.L (q.kappa x) = _
    rw [outerAngular_eq_radial_ratio q.alpha_pos q.L_pos hκ hξ
      (q.radialXi_pos one_pos (by linarith [q.one_le_K])) hP hP₀, hP, ← hS]
    change A / Real.sinh (q.xi x) ^ 2 * (q.S * q.ε) ^ 2 / (q.kappa x * A) = _
    have := hA.ne'
    have := hκ.ne'
    have := (Real.sinh_pos_iff.2 hξ).ne'
    change Real.sinh (q.xi x) ≠ 0 at this
    simp only [σ]
    field_simp
  · refine (hblend _ _).trans (e₃.trans ?_)
    change outerPotential q.ε q.α q.L q.v (q.kappa x) = _
    rw [outerPotential_eq_radial_ratio q.alpha_pos q.L_pos hκ hξ hP hP₀, hP, radialConjugationQ]
    change q.ε ^ 2 * ((1 - A) / Real.sinh (q.xi x) ^ 2 + _) / _ = _
    rw [div_eq_mul_one_div (1 - A)]
    rfl

/-- The radial derivative of the representation of a field, with the factor `d ξ / d x`. -/
private theorem radial_transition_point (f : Ball) (y : Cell) :
    let A := radialA q.α (q.v (q.xi x))
    let c := Real.cosh (q.xi x) / Real.sinh (q.xi x)
    (joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, y) = -(q.ε / (2 * q.kappa x)) / A *
      ((c - radialConjugationB q.α) * (q.transition f : Outer → ℝ) (x, y) -
        ((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) *
          (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, y) +
        c * A * (q.transition (ballEulerField f) : Outer → ℝ) (x, y)) := by
  intro A c
  have hA : A ≠ 0 := (q.coefficient_bounds _).2.1.ne'
  refine (q.radial_transition_apply f (z := (x, y)) hx).trans ?_
  change -(q.ε / (2 * q.kappa x)) * ((c - radialConjugationB q.α) / A) * _ +
    q.ε / (2 * q.kappa x) * (((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) / A) * _ +
      -(q.ε / (2 * q.kappa x)) * c * _ = _
  have := (q.kappa_pos x).ne'
  field_simp
  ring

/-- The flux `P_b F_x` of the representation of a field. -/
private theorem flux_transition_point (f : Ball) (y : Cell) :
    let c := Real.cosh (q.xi x) / Real.sinh (q.xi x)
    joinedOuterP q.ε q.ℓ q.α q.v x * (joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, y) =
      -(q.ε / 2) * ((c - radialConjugationB q.α) * (q.transition f : Outer → ℝ) (x, y) -
        ((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) *
          (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, y) +
        c * radialA q.α (q.v (q.xi x)) *
          (q.transition (ballEulerField f) : Outer → ℝ) (x, y)) := by
  intro c
  have hA : radialA q.α (q.v (q.xi x)) ≠ 0 := (q.coefficient_bounds _).2.1.ne'
  have := (q.kappa_pos x).ne'
  rw [(outer_coefficients hx).1, radial_transition_point hx f y]
  simp only [c]
  field_simp

private theorem hasDerivAt_transition (f : Ball) (y : Cell) :
    HasDerivAt (fun x => (q.transition f : Outer → ℝ) (x, y))
      (-(q.ε / (2 * q.kappa x)) / radialA q.α (q.v (q.xi x)) *
      ((Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α) *
          (q.transition f : Outer → ℝ) (x, y) -
        ((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) *
          (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, y) +
        Real.cosh (q.xi x) / Real.sinh (q.xi x) * radialA q.α (q.v (q.xi x)) *
          (q.transition (ballEulerField f) : Outer → ℝ) (x, y))) x :=
  (hasDerivAt_joinedSmoothRadial (q.transition f) x y).congr_deriv (radial_transition_point hx f y)

/-- The divergence term of the outer operator on the representation of a field. -/
private theorem divergence_transition_point (f : Ball) (y : Cell) :
    let A := radialA q.α (q.v (q.xi x))
    let c := Real.cosh (q.xi x) / Real.sinh (q.xi x)
    let σ := 1 / Real.sinh (q.xi x) ^ 2
    let w := q.v (q.xi x)
    let w' := deriv q.v (q.xi x)
    let l := c - radialConjugationB q.α
    let h := (1 + 2 * q.α) * w - Real.sqrt (1 + 2 * q.α)
    let Q := ballRatio q.α q.v (q.xi x)
    let M := ballRatioSlope q.α q.v (q.xi x)
    let E := ballEulerField
    let D := ballTimeField q.ε q.Ω
    let T : Ball → ℝ := fun g => (q.transition g : Outer → ℝ) (x, y)
    (joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP *
      joinedSmoothRadial (q.transition f)) : Outer → ℝ) (x, y) =
      q.ε ^ 2 / (4 * (q.kappa x * A)) * ((l ^ 2 - A * σ) * T f + (2 * l * (c * A) +
        (-(σ * A) * A + c * (-(M * w + Q * w * w') * A))) * T (E f) -
          (2 * l * h + (1 + 2 * q.α) * (w' * A)) * T (D f) + (c * A) ^ 2 * T (E (E f)) -
            2 * (c * A) * h * T (E (D f)) + h ^ 2 * T (D (D f))) := by
  intro A c σ w w' l h Q M E D T
  have hA : A ≠ 0 := (q.coefficient_bounds _).2.1.ne'
  have hκ := (q.kappa_pos x).ne'
  have hsinh : Real.sinh (q.xi x) ≠ 0 := (Real.sinh_pos_iff.2 (q.xi_pos x)).ne'
  have hcoth : HasDerivAt (fun t => Real.cosh t / Real.sinh t) (-σ) (q.xi x) := by
    have h₀ := hasDerivAt_coth (q.xi_pos x)
    rw [show Real.coth = fun t => Real.cosh t / Real.sinh t from
      funext fun t => Real.coth_eq_cosh_div_sinh (x := t)] at h₀
    exact h₀.congr_deriv (neg_div _ _)
  have hv := ((q.slope.smooth.differentiable (by simp)) (q.xi x)).hasDerivAt
  have d₁ := (hasDerivAt_comp_xi hx (hcoth.sub_const (radialConjugationB q.α))).mul
    (hasDerivAt_transition hx f y)
  have d₂ := (hasDerivAt_comp_xi hx ((hv.const_mul (1 + 2 * q.α)).sub_const
    (Real.sqrt (1 + 2 * q.α)))).mul (hasDerivAt_transition hx (D f) y)
  have d₃ := (hasDerivAt_comp_xi hx (hcoth.mul (q.hasDerivAt_principal (q.xi x)))).mul
    (hasDerivAt_transition hx (E f) y)
  have hd := ((d₁.sub d₂).add d₃).const_mul (-(q.ε / 2))
  have h₀ := hasDerivAt_joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP *
    joinedSmoothRadial (q.transition f)) x y
  have h₁ := h₀.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [q.isOpen_clampInterval.mem_nhds hx] with t ht
    exact flux_transition_point ht f y))
  have hDE : D (E f) = E (D f) := (ballEuler_time f).symm
  refine h₁.trans ?_
  rw [hDE]
  change -(q.ε / 2) * (-(q.ε / (2 * q.kappa x)) * -σ * T f + l * (-(q.ε / (2 * q.kappa x)) / A *
      (l * T f - h * T (D f) + c * A * T (E f))) -
    (-(q.ε / (2 * q.kappa x)) * ((1 + 2 * q.α) * w') * T (D f) +
      h * (-(q.ε / (2 * q.kappa x)) / A * (l * T (D f) - h * T (D (D f)) + c * A * T (E (D f))))) +
    (-(q.ε / (2 * q.kappa x)) * (-σ * A + c * -(M * w + Q * w * w')) * T (E f) +
      c * A * (-(q.ε / (2 * q.kappa x)) / A * (l * T (E f) - h * T (E (D f)) + c * A * T (E (E f)))))) = _
  field_simp
  ring

end Point

private theorem time_transition (P₁ : Smooth) (τ : ℝ) (f : Ball) :
    (q.calculus P₁ τ).D₀ ((q.calculus P₁ τ).dx (q.transition f)) =
      q.ε • joinedSmoothRadial (q.transition (ballTimeField q.ε q.Ω f)) := by
  have h (j : Letters) : (q.calculus P₁ τ).Y j ((q.calculus P₁ τ).dx (q.transition f)) =
      joinedSmoothRadial (q.transition (joinedBallLetter q.S j f)) := by
    rw [← q.letter_transition]
    exact (joinedSmoothRadial_letter q.S j _).symm
  rw [JoinedOuterCalculus.D₀_apply]
  simp only [h, Fintype.sum_sum_type]
  have ht : ballTimeField q.ε q.Ω f = q.ε⁻¹ • (q.Ω.1 • joinedBallLetter q.S (Sum.inl 0) f +
      q.Ω.2 • joinedBallLetter q.S (Sum.inl 1) f) := by
    rw [ballTimeField_eq_letters, smul_add, smul_smul, smul_smul]
    rfl
  rw [ht, map_smul, Derivation.map_smul, smul_smul, mul_inv_cancel₀ q.eps_pos.ne', one_smul]
  simp [calculus, joinedSmoothCalculus, Fin.sum_univ_two]

private theorem lap_transition (P₁ : Smooth) (τ : ℝ) (f : Ball) {z : Outer} (hy : ‖z.2.2‖ = 1) :
    q.S ^ 2 * ((q.calculus P₁ τ).lap (q.transition f) : Outer → ℝ) z =
      Real.sinh (q.xi z.1) ^ 2 * (q.transition (ballFlatLaplacian f) : Outer → ℝ) z -
        (q.transition (ballEulerField (ballEulerField f)) : Outer → ℝ) z -
          (q.transition (ballEulerField f) : Outer → ℝ) z := by
  have h₁ : (q.calculus P₁ τ).lap (q.transition f) = q.transition
      (∑ i, joinedBallLetter q.S (Sum.inr i) (joinedBallLetter q.S (Sum.inr i) f)) := by
    have h (j : Letters) : (q.calculus P₁ τ).Y j ((q.calculus P₁ τ).Y j (q.transition f)) =
        q.transition (joinedBallLetter q.S j (joinedBallLetter q.S j f)) := by
      rw [← q.letter_transition, ← q.letter_transition]
      rfl
    rw [JoinedOuterCalculus.lap_apply]
    simp only [h, map_sum]
    simp [calculus, joinedSmoothCalculus]
  have h₂ := congrArg (fun g : Ball => (q.transition g : Outer → ℝ) z)
    (sum_joinedBallLetter_rotation_sq q.S_pos.ne' f)
  have h₃ : ((∑ i, joinedLinearCoordinate i * joinedLinearCoordinate i : Ball) : Cell → ℝ)
      (q.outerPoint z) = Real.sinh (q.xi z.1) ^ 2 := by
    rw [Fin.sum_univ_three]
    change (q.radius z.1 • z.2.2) 0 * (q.radius z.1 • z.2.2) 0 +
      (q.radius z.1 • z.2.2) 1 * (q.radius z.1 • z.2.2) 1 +
        (q.radius z.1 • z.2.2) 2 * (q.radius z.1 • z.2.2) 2 = _
    have h := EuclideanSpace.real_norm_sq_eq (q.radius z.1 • z.2.2)
    rw [norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at h
    simp only [← sq]
    exact h.symm
  rw [h₁]
  change (q.transition (q.S ^ 2 • _) : Outer → ℝ) z = _ at h₂
  rw [map_smul, map_sub, map_sub] at h₂
  change q.S ^ 2 * _ = (q.transition (_ * _) : Outer → ℝ) z - _ - _ at h₂
  rw [h₂, transition_eq q ((∑ i, joinedLinearCoordinate i * joinedLinearCoordinate i : Ball) *
    ballFlatLaplacian f)]
  change q.amplitude z.1 * (((∑ i, joinedLinearCoordinate i * joinedLinearCoordinate i : Ball) :
    Cell → ℝ) (q.outerPoint z) * (ballFlatLaplacian f : Cell → ℝ) (q.outerPoint z)) - _ - _ = _
  rw [h₃, transition_eq q (ballFlatLaplacian f), mul_left_comm]

/-- Section 5.2, (5.14) and (5.3): near the interface and on the unit sphere the outer operator on
the representation of a field is the representation of the source `L_b f`. -/
theorem outer_transition (P₁ : Smooth) (τ : ℝ) (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval)
    (hy : ‖z.2.2‖ = 1) : ((q.calculus P₁ τ).L (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.ballOperator f) : Outer → ℝ) z := by
  obtain ⟨x, y⟩ := z
  change x ∈ q.clampInterval at hz
  change ‖y.2‖ = 1 at hy
  have hA : radialA q.α (q.v (q.xi x)) ≠ 0 := (q.coefficient_bounds _).2.1.ne'
  have hκ := (q.kappa_pos x).ne'
  have hS := q.S_pos.ne'
  have hsinh : Real.sinh (q.xi x) ≠ 0 := (Real.sinh_pos_iff.2 (q.xi_pos x)).ne'
  have hv := q.isBallProfile.one_sub_ne (q.xi x)
  have hcoth : Real.coth (q.xi x) = Real.cosh (q.xi x) / Real.sinh (q.xi x) :=
    Real.coth_eq_cosh_div_sinh _
  obtain ⟨-, hB, hQ⟩ := outer_coefficients hz
  have hL := ballActualOperator_point (y.1 + q.phase x • q.Ω) hy q.isBallProfile q.α q.ε q.Ω f
    (q.xi_pos x)
  have hdiv := divergence_transition_point hz f y
  have hrad := radial_transition_point hz f y
  have hradD := radial_transition_point hz (ballTimeField q.ε q.Ω f) y
  have hlap := q.lap_transition P₁ τ f (z := (x, y)) hy
  have hDE : ballTimeField q.ε q.Ω (ballEulerField f) = ballEulerField (ballTimeField q.ε q.Ω f) :=
    (ballEuler_time f).symm
  have hsum : ((q.calculus P₁ τ).L (q.transition f) : Outer → ℝ) (x, y) =
      (joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP *
        joinedSmoothRadial (q.transition f)) : Outer → ℝ) (x, y) +
      Real.sqrt (1 + 2 * q.α) * (q.ε *
        (joinedSmoothRadial (q.transition (ballTimeField q.ε q.Ω f)) : Outer → ℝ) (x, y)) -
      q.ε * radialConjugationB q.α * (joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, y) +
      1 / 4 * (joinedOuterB q.ε q.ℓ q.α x *
        ((q.calculus P₁ τ).lap (q.transition f) : Outer → ℝ) (x, y)) -
      joinedOuterQ q.ε q.ℓ q.α q.v x * (q.transition f : Outer → ℝ) (x, y) := by
    rw [JoinedOuterCalculus.L, time_transition]
    rfl
  have halg := joinedLinear_conjugation_algebra (c := Real.cosh (q.xi x) / Real.sinh (q.xi x))
    (σ := 1 / Real.sinh (q.xi x) ^ 2) (w := q.v (q.xi x)) (w' := deriv q.v (q.xi x))
    (Q := ballRatio q.α q.v (q.xi x)) (M := ballRatioSlope q.α q.v (q.xi x))
    (A := radialA q.α (q.v (q.xi x))) (s := Real.sqrt (1 + 2 * q.α)) (α := q.α)
    (S := Real.sinh (q.xi x))
    (u := (q.transition f : Outer → ℝ) (x, y))
    (uE := (q.transition (ballEulerField f) : Outer → ℝ) (x, y))
    (uD := (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, y))
    (uL := (q.transition (ballFlatLaplacian f) : Outer → ℝ) (x, y))
    (uEE := (q.transition (ballEulerField (ballEulerField f)) : Outer → ℝ) (x, y))
    (uED := (q.transition (ballEulerField (ballTimeField q.ε q.Ω f)) : Outer → ℝ) (x, y))
    (uDD := (q.transition (ballTimeField q.ε q.Ω (ballTimeField q.ε q.Ω f)) : Outer → ℝ) (x, y))
    (by
      have h := Real.cosh_sq_sub_sinh_sq (q.xi x)
      field_simp
      linear_combination h)
    (one_div_mul_cancel (pow_ne_zero 2 hsinh))
    (by
      rw [radialA, ballRatio]
      field_simp
      ring)
    (div_mul_cancel₀ _ hv) (Real.sq_sqrt (by linarith only [q.alpha_pos]))
    (by
      have h := q.slope.ode (q.xi x) (q.xi_pos x)
      rwa [hcoth] at h)
  have hlap' : ((q.calculus P₁ τ).lap (q.transition f) : Outer → ℝ) (x, y) =
      (Real.sinh (q.xi x) ^ 2 * (q.transition (ballFlatLaplacian f) : Outer → ℝ) (x, y) -
        (q.transition (ballEulerField (ballEulerField f)) : Outer → ℝ) (x, y) -
          (q.transition (ballEulerField f) : Outer → ℝ) (x, y)) / q.S ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hS), mul_comm]
    exact hlap
  have hright : (q.sourceTransition (q.ballOperator f) : Outer → ℝ) (x, y) =
      q.ε ^ 2 / (4 * q.kappa x) * (q.amplitude x * (q.ballOperator f : Cell → ℝ)
        (y.1 + q.phase x • q.Ω, Real.sinh (q.xi x) • y.2)) := by
    change q.amplitude x * (q.ε ^ 2 / (4 * q.kappa x)) * _ = _
    exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  have hL' : q.amplitude x * (q.ballOperator f : Cell → ℝ)
      (y.1 + q.phase x • q.Ω, Real.sinh (q.xi x) • y.2) = _ :=
    (congrArg (q.amplitude x * ·) hL).trans (joinedLinear_mul_point (q.amplitude x) _ _ _ _ _ _ _ _
      _ _ _ _ _ _)
  rw [hcoth] at hL'
  have halg' := (eq_div_iff hA).2 ((mul_comm _ _).trans halg.symm)
  rw [hright, hL', hsum, hdiv, hrad, hradD, hlap', hB, hQ]
  refine Eq.trans ?_ (congrArg (q.ε ^ 2 / (4 * q.kappa x) * ·) halg'.symm)
  exact joinedLinear_outer_algebra hA hκ hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end JoinedParams

end NLW

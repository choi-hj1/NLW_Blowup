module

public import NLW.Radial.JoinedLinearBridgeJets
public import NLW.Radial.JoinedLinearBridgeMeasure
public import NLW.Radial.JoinedLinearDefsOperator
import all NLW.Radial.JoinedHighOrderActualCoefficients
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer pairing and the outer energy on smooth functions

(5.3), (5.16), (5.19). For a smooth function `F` of the outer variables, periodic in the angles, the
operator, the multiplier and the energy density of the energy inequality on the torus are the
functions on the torus of `L_x F` (up to the interface, `x ≤ x_c`), `F_x + η D₀ F + ε λ F` (`D₀` is
`∂_Ω` in the paper) and `(7 / 30) F_x² + (λ / (5 K)) (D₀ F)² + (λ / 8) |∇_* F|²`. The gradient is
the one of the scaled rotations of the joined norms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Z" => OuterTorus × UnitSphere
local notation "Pairs" => Fin 3 × Fin 3

section Planes

/-- The rotation field in the plane `(i, i + 1)` is the letter of index `i`. -/
theorem joinedLinearAngular_succ (S : ℝ) (i : Fin 3) (u : Smooth) :
    joinedLinearAngular S (i, i + 1) u = joinedSmoothLetter S (Sum.inr i) u := by
  refine Subtype.ext <| funext fun z => ?_
  change fderiv ℝ (u : Outer → ℝ) z (0 + joinedLinearPlane S (i, i + 1) z) =
    fderiv ℝ (u : Outer → ℝ) z (0 + joinedOuterRotation S i z)
  rw [joinedLinearPlane_apply, joinedOuterRotation_apply]
  simp [joinedRotation]

theorem joinedLinearAngular_swap (S : ℝ) (i j : Fin 3) (u : Smooth) :
    joinedLinearAngular S (j, i) u = -joinedLinearAngular S (i, j) u := by
  refine Subtype.ext <| funext fun z => ?_
  change fderiv ℝ (u : Outer → ℝ) z (0 + joinedLinearPlane S (j, i) z) =
    -fderiv ℝ (u : Outer → ℝ) z (0 + joinedLinearPlane S (i, j) z)
  rw [← map_neg, zero_add, zero_add, joinedLinearPlane_apply, joinedLinearPlane_apply]
  refine congrArg _ (Prod.ext neg_zero.symm (Prod.ext neg_zero.symm ?_))
  change S⁻¹ • _ = -(S⁻¹ • _)
  rw [← smul_neg, neg_sub]

theorem joinedLinearAngular_self (S : ℝ) (i : Fin 3) (u : Smooth) :
    joinedLinearAngular S (i, i) u = 0 := by
  refine Subtype.ext <| funext fun z => ?_
  change fderiv ℝ (u : Outer → ℝ) z (0 + joinedLinearPlane S (i, i) z) = 0
  rw [zero_add, joinedLinearPlane_apply, sub_self, smul_zero]
  exact map_zero _

/-- A sum over ordered planes of a symmetric function which vanishes on the diagonal is twice the
sum over the three letters. -/
private theorem sum_pairs {A : Type*} [AddCommMonoid A] (g : Pairs → A) (h₀ : ∀ i, g (i, i) = 0)
    (h : ∀ i j, g (j, i) = g (i, j)) : ∑ ij, g ij = 2 • ∑ i : Fin 3, g (i, i + 1) := by
  rw [Fintype.sum_prod_type, two_nsmul]
  simp only [Fin.sum_univ_three, Fin.isValue, h₀, zero_add, add_zero, Fin.reduceAdd]
  rw [h 0 1, h 1 2, h 0 2]
  abel

theorem joinedLinearSphere_eq (S : ℝ) (u : Smooth) : joinedLinearSphere S u =
    ∑ i : Fin 3, joinedSmoothLetter S (Sum.inr i) (joinedSmoothLetter S (Sum.inr i) u) := by
  have h := sum_pairs (fun ij => joinedLinearAngular S ij (joinedLinearAngular S ij u))
    (fun i => by simp only [joinedLinearAngular_self])
    (fun i j => by simp only [joinedLinearAngular_swap S i j, map_neg, neg_neg])
  rw [joinedLinearSphere, h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
  exact Finset.sum_congr rfl fun i _ => by rw [joinedLinearAngular_succ, joinedLinearAngular_succ]

/-- The square of the gradient is the sum of the squares of the three letters. -/
theorem norm_sq_gradient_joinedLinearDescent (S x : ℝ) (u : Smooth) (θ : OuterTorus) (y : Space) :
    ‖outerRotationGradient S (joinedLinearDescent u x θ) y‖ ^ 2 =
      ∑ i : Fin 3, joinedLinearDescent (joinedSmoothLetter S (Sum.inr i) u) x θ y ^ 2 := by
  have h₂ : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hneg (w : Smooth) : joinedLinearDescent (-w) x θ y = -joinedLinearDescent w x θ y := rfl
  have h := sum_pairs (fun ij => joinedLinearDescent (joinedLinearAngular S ij u) x θ y ^ 2)
    (fun i => by
      rw [joinedLinearAngular_self]
      exact zero_pow two_ne_zero)
    (fun i j => by rw [joinedLinearAngular_swap S i j, hneg, neg_sq])
  rw [outerRotationGradient_joinedLinearDescent, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, h₂]
  rw [← Finset.mul_sum, h, nsmul_eq_mul, ← mul_assoc]
  norm_num
  exact Finset.sum_congr rfl fun i _ => by rw [joinedLinearAngular_succ]

end Planes

namespace JoinedParams

variable (q : JoinedParams)

/-- The parameter `λ = ε^(3/64)` of the multipliers. -/
@[expose] noncomputable def lam : ℝ := q.ε ^ (3 / 64 : ℝ)

/-- The coefficient `η(x) = -λ (1 + ε (x_c - x) / K)` of the outer multiplier. -/
@[expose] noncomputable def eta (x : ℝ) : ℝ := -q.lam * (1 + q.ε * (q.right - x) / q.K)

theorem contDiff_eta : ContDiff ℝ ∞ q.eta :=
  contDiff_const.mul (contDiff_const.add ((contDiff_const.mul
    (contDiff_const.sub contDiff_id)).div_const _))

/-- The multiplier `F_x + η D₀ F + ε λ F` of (5.16), without the weight. -/
@[expose] noncomputable def outerMultiplier (F : Smooth) : Smooth :=
  joinedSmoothRadial F + joinedSmoothRadialFunction q.eta q.contDiff_eta *
    q.outerField (some none) F + (q.ε * q.lam) • F

/-- The density `(7 / 30) F_x² + (λ / (5 K)) (D₀ F)² + (λ / 8) |∇_* F|²` of the outer energy. -/
@[expose] noncomputable def outerDensity (F : Smooth) : Smooth :=
  (7 / 30 : ℝ) • joinedSmoothRadial F ^ 2 + (q.lam / q.K / 5) • q.outerField (some none) F ^ 2 +
    (q.lam / 8) • ∑ i : Fin 3, q.outerField (some (some i)) F ^ 2

theorem outerField_phase (F : Smooth) :
    joinedLinearPhase q.Ω F = q.outerField (some none) F := by
  refine Subtype.ext <| funext fun z => ?_
  change fderiv ℝ (F : Outer → ℝ) z ((0, q.Ω, 0) + 0) =
    q.Ω.1 * fderiv ℝ (F : Outer → ℝ) z ((0, (if (0 : Fin 2) = 0 then (1, 0) else (0, 1)), 0) + 0) +
      q.Ω.2 * fderiv ℝ (F : Outer → ℝ) z ((0, (if (1 : Fin 2) = 0 then (1, 0) else (0, 1)), 0) + 0)
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  refine congrArg _ ?_
  simp

section Periodic

variable {q} {F : Smooth} (hF : F ∈ smallPeriodic)

include hF

theorem time_mem_smallPeriodic : q.outerField (some none) F ∈ smallPeriodic := by
  rw [← outerField_phase]
  exact phase_mem_smallPeriodic hF q.Ω

theorem outerMultiplier_mem_smallPeriodic : q.outerMultiplier F ∈ smallPeriodic :=
  add_mem (add_mem (radial_mem_smallPeriodic hF)
    (mul_mem (radialFunction_mem_smallPeriodic q.contDiff_eta) (time_mem_smallPeriodic hF)))
      (smallPeriodic.smul_mem hF _)

theorem outerDensity_mem_smallPeriodic : q.outerDensity F ∈ smallPeriodic :=
  add_mem (add_mem (smallPeriodic.smul_mem (pow_mem (radial_mem_smallPeriodic hF) 2) _)
    (smallPeriodic.smul_mem (pow_mem (time_mem_smallPeriodic hF) 2) _))
      (smallPeriodic.smul_mem (sum_mem fun i _ =>
        pow_mem (letter_mem_smallPeriodic q.S (Sum.inr i) hF) 2) _)

theorem outerOperator_mem_smallPeriodic (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).L F ∈ smallPeriodic := by
  have h₁ : (q.calculus P₁ τ).D₀ (joinedSmoothRadial F) ∈ smallPeriodic := by
    have h := congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T (joinedSmoothRadial F))
      (q.calculus_frame P₁ τ (some none))
    change (q.calculus P₁ τ).D₀ (joinedSmoothRadial F) = _ at h
    rw [h]
    exact time_mem_smallPeriodic (radial_mem_smallPeriodic hF)
  have h₂ : (q.calculus P₁ τ).lap F ∈ smallPeriodic := by
    rw [JoinedOuterCalculus.lap_apply]
    exact sum_mem fun j _ => smallPeriodic.smul_mem
      (letter_mem_smallPeriodic q.S j (letter_mem_smallPeriodic q.S j hF)) _
  exact sub_mem (add_mem (sub_mem (add_mem (radial_mem_smallPeriodic
    (mul_mem (radialFunction_mem_smallPeriodic q.contDiff_outerP) (radial_mem_smallPeriodic hF)))
      (smallPeriodic.smul_mem h₁ _)) (smallPeriodic.smul_mem (radial_mem_smallPeriodic hF) _))
        (smallPeriodic.smul_mem (mul_mem (radialFunction_mem_smallPeriodic q.contDiff_outerB) h₂) _))
          (mul_mem (radialFunction_mem_smallPeriodic q.contDiff_outerQ) hF)

end Periodic

section Coefficients

/-- The coefficients of the energy inequality. -/
noncomputable abbrev coefficients : OuterCoefficients := radialOuterCoefficients q.ε q.ℓ q.α q.v

private theorem mem_coefficient {x : ℝ} (hx : x ≤ q.right) : 1 + q.ε * x < 2 * q.K := by
  have h₁ := mul_le_mul_of_nonneg_left hx q.eps_pos.le
  rw [right, mul_div_cancel₀ _ q.eps_pos.ne'] at h₁
  linarith [q.K_pos]

/-- Up to the interface and slightly beyond it the smooth coefficients are the coefficients of the
energy inequality. -/
theorem eventually_coefficients_eq {x : ℝ} (hx : x ≤ q.right) : ∀ᶠ y in 𝓝 x,
    q.coefficients.P y = joinedOuterP q.ε q.ℓ q.α q.v y ∧
      q.coefficients.b y = joinedOuterB q.ε q.ℓ q.α y ∧
        q.coefficients.q y = joinedOuterQ q.ε q.ℓ q.α q.v y := by
  have hc : Continuous fun y => 1 + q.ε * y := continuous_const.add (continuous_const.mul continuous_id)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (q.mem_coefficient hx))] with y hy
  have hK := q.K_pos
  have h (a : ℝ) (f : ℝ → ℝ) : outerBlend a f (1 + q.ε * y) =
      joinedOuterBlend (radialCut q.ε) a f (q.ε * y + 1) := by
    rw [add_comm (q.ε * y)]
    exact (joinedOuterBlend_eq_outerBlend hK hy.le).symm
  exact ⟨h _ _, h _ _, h _ _⟩

theorem differentiableAt_coefficients {x : ℝ} (hx : x ≤ q.right) :
    DifferentiableAt ℝ q.coefficients.P x ∧ DifferentiableAt ℝ q.coefficients.b x ∧
      DifferentiableAt ℝ q.coefficients.q x := by
  have h := q.eventually_coefficients_eq hx
  exact ⟨((q.contDiff_outerP.differentiable (by simp)) x).congr_of_eventuallyEq (h.mono fun _ h => h.1),
    ((q.contDiff_outerB.differentiable (by simp)) x).congr_of_eventuallyEq (h.mono fun _ h => h.2.1),
    ((q.contDiff_outerQ.differentiable (by simp)) x).congr_of_eventuallyEq (h.mono fun _ h => h.2.2)⟩

/-- The fields of the energy inequality of a smooth function of the outer variables. -/
noncomputable abbrev shellFields (F : Smooth) (z : Z) :
    OuterFields (EuclideanSpace ℝ Pairs) :=
  outerOrbitFields q.S q.Ω (joinedLinearDescent F) (joinedLinearDescent (joinedSmoothRadial F))
    (joinedLinearDescent (joinedLinearPhase q.Ω F)) z.1 z.2

/-- Section 5.2: a smooth joined field gives a smooth shell field. -/
theorem isSmoothShellField {z : joinedSmoothAlgebra Cell × Smooth} (hz : z ∈ q.fieldSpace) :
    IsSmoothShellField q.coefficients q.left q.S q.Ω (joinedLinearDescent z.2)
      (joinedLinearDescent (joinedSmoothRadial z.2))
        (joinedLinearDescent (joinedLinearPhase q.Ω z.2)) :=
  isSmoothShellField_descent hz.2.1 q.Ω q.S hz.2.2.1 fun _ hx =>
    q.differentiableAt_coefficients hx.2

variable {q} {F : Smooth} (z : Z)

private theorem shift_zero (θ : OuterTorus) : θ + outerPhaseShift q.Ω 0 = θ := by
  simp [outerPhaseShift]

/-- The outer multiplier on the torus. -/
theorem multiplier_shellFields (x : ℝ) : q.coefficients.multiplier (q.shellFields F z) x 0 =
    joinedLinearDescent (q.outerMultiplier F) x z.1 z.2 := by
  simp only [OuterCoefficients.multiplier, shellFields, outerOrbitFields, shift_zero,
    outerField_phase]
  rfl

/-- The outer energy density on the torus. -/
theorem density_shellFields (x : ℝ) :
    7 / 30 * (q.shellFields F z).U x 0 ^ 2 +
      (q.coefficients.lam / q.coefficients.K / 5) * (q.shellFields F z).V x 0 ^ 2 +
        (q.coefficients.lam / 8) * ‖(q.shellFields F z).G x 0‖ ^ 2 =
      joinedLinearDescent (q.outerDensity F) x z.1 z.2 := by
  simp only [shellFields, outerOrbitFields, shift_zero, outerField_phase,
    norm_sq_gradient_joinedLinearDescent]
  change _ = 7 / 30 * _ ^ 2 + q.lam / q.K / 5 * _ ^ 2 + q.lam / 8 *
    ((∑ i : Fin 3, q.outerField (some (some i)) F ^ 2 : Smooth) : Outer → ℝ) _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

/-- (5.3): the outer operator on the torus is the operator `L_x` of the joined problem. -/
theorem operator_shellFields (hF : F ∈ smallPeriodic) (P₁ : Smooth) (τ : ℝ) {x : ℝ}
    (hx : x ≤ q.right) : q.coefficients.operator (q.shellFields F z) x 0 =
      joinedLinearDescent ((q.calculus P₁ τ).L F) x z.1 z.2 := by
  have hcoef := q.eventually_coefficients_eq hx
  let G : Smooth := joinedSmoothRadialFunction _ q.contDiff_outerP * joinedSmoothRadial F
  have h₁ : deriv (fun y => q.coefficients.P y * (q.shellFields F z).U y 0) x =
      joinedLinearDescent (joinedSmoothRadial G) x z.1 z.2 := by
    refine HasDerivAt.deriv ((hasDerivAt_joinedLinearDescent_radial G x z.1 z.2).congr_of_eventuallyEq ?_)
    filter_upwards [hcoef] with y hy
    simp only [shellFields, outerOrbitFields, shift_zero, hy.1]
    rfl
  have h₂ : deriv ((q.shellFields F z).U x) 0 =
      joinedLinearDescent (q.outerField (some none) (joinedSmoothRadial F)) x z.1 z.2 := by
    have h := (hasDerivAt_joinedLinearDescent_phase (radial_mem_smallPeriodic hF) q.Ω x 0 z.1
      z.2).deriv
    rwa [shift_zero, outerField_phase] at h
  have h₃ : (q.shellFields F z).lap x 0 =
      joinedLinearDescent ((q.calculus P₁ τ).lap F) x z.1 z.2 := by
    have h := sphereLaplacian_joinedLinearDescent F q.S x z.1 z.2
    have h' : (q.calculus P₁ τ).lap F = joinedLinearSphere q.S F := by
      rw [joinedLinearSphere_eq, JoinedOuterCalculus.lap_apply]
      simp [calculus, joinedSmoothCalculus, Fintype.sum_sum_type]
    rw [h', ← h]
    simp only [shellFields, outerOrbitFields, shift_zero]
  have h₄ : (q.calculus P₁ τ).D₀ (joinedSmoothRadial F) =
      q.outerField (some none) (joinedSmoothRadial F) :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T (joinedSmoothRadial F))
      (q.calculus_frame P₁ τ (some none))
  obtain ⟨-, hb, hq⟩ := hcoef.self_of_nhds
  rw [OuterCoefficients.operator, h₁, h₂, h₃, hb, hq, ← h₄, div_mul_eq_mul_div]
  simp only [shellFields, outerOrbitFields, shift_zero]
  change _ = joinedLinearDescent (joinedSmoothRadial G) x z.1 z.2 +
    Real.sqrt (1 + 2 * q.α) * joinedLinearDescent ((q.calculus P₁ τ).D₀ (joinedSmoothRadial F)) x z.1 z.2 -
      q.ε * radialConjugationB q.α * joinedLinearDescent (joinedSmoothRadial F) x z.1 z.2 +
        1 / 4 * (joinedOuterB q.ε q.ℓ q.α x *
          joinedLinearDescent ((q.calculus P₁ τ).lap F) x z.1 z.2) -
            joinedOuterQ q.ε q.ℓ q.α q.v x * joinedLinearDescent F x z.1 z.2
  rw [div_eq_mul_one_div, mul_comm _ (1 / 4 : ℝ)]
  rfl

end Coefficients

section Integrals

variable {q} {F : Smooth} (hF : F ∈ smallPeriodic) (i : Option UnitSphere)

include hF

/-- Section 5.2: the pairing of `L_x F` with the outer multiplier, as an integral in the measure of
the joined norms. -/
theorem integral_shell_pairing (P₁ : Smooth) (τ : ℝ) :
    ∫ z : Z, (∫ x in q.left..q.right, q.outerWeight i (joinedLinearTorusRep z.1, z.2) *
        q.coefficients.multiplier (q.shellFields F z) x 0 *
          q.coefficients.operator (q.shellFields F z) x 0)
            ∂(joinedAngularArea q.S • outerTransverseMeasure) =
      ∫ w, (q.outerMultiplier F : Outer → ℝ) w * ((q.calculus P₁ τ).L F : Outer → ℝ) w
        ∂q.outerMeasure i := by
  have h := q.integral_outerMeasure i (mul_mem (outerMultiplier_mem_smallPeriodic (q := q) hF)
    (outerOperator_mem_smallPeriodic (q := q) hF P₁ τ))
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le q.left_lt_right.le] at hx
  change _ * _ * _ = _ * (joinedLinearDescent (q.outerMultiplier F) x z.1 z.2 *
    joinedLinearDescent ((q.calculus P₁ τ).L F) x z.1 z.2)
  rw [multiplier_shellFields, operator_shellFields z hF P₁ τ hx.2, mul_assoc]

/-- (5.19): the outer energy as an integral in the measure of the joined norms. -/
theorem integral_shell_density :
    ∫ z : Z, (∫ x in q.left..q.right, q.outerWeight i (joinedLinearTorusRep z.1, z.2) *
        (7 / 30 * (q.shellFields F z).U x 0 ^ 2 +
          (q.coefficients.lam / q.coefficients.K / 5) * (q.shellFields F z).V x 0 ^ 2 +
            (q.coefficients.lam / 8) * ‖(q.shellFields F z).G x 0‖ ^ 2))
              ∂(joinedAngularArea q.S • outerTransverseMeasure) =
      ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
  simp only [density_shellFields]
  exact q.integral_outerMeasure i (outerDensity_mem_smallPeriodic hF)

end Integrals

end JoinedParams

end NLW

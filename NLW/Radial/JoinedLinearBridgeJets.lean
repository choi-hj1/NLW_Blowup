module

public import NLW.Radial.BasicBCloseConnectPairing
public import NLW.Radial.JoinedLinearBridgeTorus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodic smooth functions satisfy the hypotheses of the energy inequality

Proposition 5.4. A smooth function `u(x, Θ, y)` of period one in both angles defines on the torus a
field `F` with `U = ∂_x F` and `V = Ω · ∂_Θ F`. If it vanishes at the left endpoint, and the
coefficients are differentiable on the interval, it is a smooth shell field in the sense of
`IsSmoothShellField`, and if it vanishes at `x = 0` it is a smooth ball field in the sense of
`IsSmoothBallField`. The linear bounds at the center follow from the mean value inequality. -/

public section

open Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Z" => OuterTorus × UnitSphere
local notation "Pairs" => Fin 3 × Fin 3

/-- The Laplacian of the sphere of radius `R` on smooth functions of the outer variables. -/
@[expose] noncomputable def joinedLinearSphere (R : ℝ) (u : Smooth) : Smooth :=
  (1 / 2 : ℝ) • ∑ ij : Pairs, joinedLinearAngular R ij (joinedLinearAngular R ij u)

theorem sphere_mem_smallPeriodic {u : Smooth} (hu : u ∈ smallPeriodic) (R : ℝ) :
    joinedLinearSphere R u ∈ smallPeriodic :=
  smallPeriodic.smul_mem (sum_mem fun ij _ =>
    angular_mem_smallPeriodic (angular_mem_smallPeriodic hu R ij) R ij) _

section Formulas

variable (u : Smooth) (R x : ℝ) (θ : OuterTorus)

theorem outerRotationGradient_joinedLinearDescent (y : Space) :
    outerRotationGradient R (joinedLinearDescent u x θ) y =
      WithLp.toLp 2 fun ij => (Real.sqrt 2)⁻¹ *
        joinedLinearDescent (joinedLinearAngular R ij u) x θ y := by
  simp only [outerRotationGradient, scaledAngularWord_joinedLinearDescent]

private theorem angularDerivative_const_mul (i j : Fin 3) (c : ℝ) {g : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (y : Space) :
    angularDerivative i j (fun z => c * g z) y = c * angularDerivative i j g y := by
  unfold angularDerivative
  rw [fderiv_const_mul (hg.differentiable (by simp) y)]
  rfl

theorem sphereLaplacian_joinedLinearDescent (y : UnitSphere) :
    (R ^ 2)⁻¹ * sphereLaplacian (fun z => joinedLinearDescent u x θ z) y =
      joinedLinearDescent (joinedLinearSphere R u) x θ y := by
  have hf := contDiff_joinedLinearDescent u x θ
  have h (ij : Pairs) : (R ^ 2)⁻¹ * sphereAngularDerivative ij.1 ij.2
      (sphereAngularDerivative ij.1 ij.2 fun z : UnitSphere => joinedLinearDescent u x θ z) y =
        joinedLinearDescent (joinedLinearAngular R ij (joinedLinearAngular R ij u)) x θ y := by
    rw [funext (sphereAngularDerivative_restrict hf ij.1 ij.2),
      sphereAngularDerivative_restrict (contDiff_angular_derivative hf ij.1 ij.2),
      ← scaledAngularWord_joinedLinearDescent, ← scaledAngularWord_joinedLinearDescent]
    change _ = R⁻¹ * angularDerivative ij.1 ij.2 (fun z => R⁻¹ *
      angularDerivative ij.1 ij.2 (joinedLinearDescent u x θ) z) y
    rw [angularDerivative_const_mul _ _ _ (contDiff_angular_derivative hf ij.1 ij.2)]
    ring
  have h₁ : joinedLinearDescent (joinedLinearSphere R u) x θ y = (1 / 2 : ℝ) * ∑ ij : Pairs,
      joinedLinearDescent (joinedLinearAngular R ij (joinedLinearAngular R ij u)) x θ y := by
    simp only [joinedLinearDescent, joinedLinearSphere]
    change (1 / 2 : ℝ) * ((∑ ij : Pairs, joinedLinearAngular R ij (joinedLinearAngular R ij u) :
      Smooth) : Outer → ℝ) _ = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [h₁, sphereLaplacian, ← Fintype.sum_prod_type', mul_left_comm, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun ij _ => h ij)

end Formulas

section Regularity

variable {u : Smooth} (hu : u ∈ smallPeriodic) (Ω : ℝ × ℝ) (R : ℝ)

private theorem shift_zero (θ : OuterTorus) : θ + outerPhaseShift Ω 0 = θ := by
  simp [outerPhaseShift]

include hu

private theorem continuous_value : Continuous fun q : ℝ × Z =>
    joinedLinearDescent u q.1 (q.2.1 + outerPhaseShift Ω 0) q.2.2 := by
  simp only [shift_zero]
  exact continuous_joinedLinearDescent hu

private theorem continuous_gradient : Continuous fun q : ℝ × Z =>
    outerRotationGradient R (joinedLinearDescent u q.1 (q.2.1 + outerPhaseShift Ω 0)) q.2.2 := by
  simp only [outerRotationGradient_joinedLinearDescent, shift_zero]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
    (continuous_joinedLinearDescent (angular_mem_smallPeriodic hu R ij)).const_mul _)

private theorem continuous_laplacian : Continuous fun q : ℝ × Z => (R ^ 2)⁻¹ *
    sphereLaplacian (fun z => joinedLinearDescent u q.1 (q.2.1 + outerPhaseShift Ω 0) z) q.2.2 := by
  simp only [sphereLaplacian_joinedLinearDescent, shift_zero]
  exact continuous_joinedLinearDescent (sphere_mem_smallPeriodic hu R)

private theorem continuous_radial_deriv : Continuous fun q : ℝ × Z =>
    deriv (fun x => joinedLinearDescent u x (q.2.1 + outerPhaseShift Ω 0) q.2.2) q.1 := by
  simp only [(hasDerivAt_joinedLinearDescent_radial u _ _ _).deriv]
  exact continuous_value (radial_mem_smallPeriodic hu) Ω

private theorem continuous_phase_deriv : Continuous fun q : ℝ × Z =>
    deriv (fun t => joinedLinearDescent u q.1 (q.2.1 + outerPhaseShift Ω t) q.2.2) 0 := by
  simp only [(hasDerivAt_joinedLinearDescent_phase hu Ω _ _ _ _).deriv]
  exact continuous_value (phase_mem_smallPeriodic hu Ω) Ω

/-- The seven fields along the phase orbit have the derivatives required by the energy
inequality. -/
private theorem hasDerivatives (x : ℝ) (θ : OuterTorus) (y : UnitSphere) :
    BallHasDerivatives (E := EuclideanSpace ℝ Pairs)
      { F := fun x t => joinedLinearDescent u x (θ + outerPhaseShift Ω t) y
        U := fun x t => joinedLinearDescent (joinedSmoothRadial u) x (θ + outerPhaseShift Ω t) y
        V := fun x t => joinedLinearDescent (joinedLinearPhase Ω u) x (θ + outerPhaseShift Ω t) y
        G := fun x t => outerRotationGradient R
          (joinedLinearDescent u x (θ + outerPhaseShift Ω t)) y
        GU := fun x t => outerRotationGradient R
          (joinedLinearDescent (joinedSmoothRadial u) x (θ + outerPhaseShift Ω t)) y
        GV := fun x t => outerRotationGradient R
          (joinedLinearDescent (joinedLinearPhase Ω u) x (θ + outerPhaseShift Ω t)) y
        lap := fun _ _ => 0 } x 0 where
  Fr := hasDerivAt_joinedLinearDescent_radial u x _ _
  Ft := hasDerivAt_joinedLinearDescent_phase hu Ω x 0 θ y
  Ur := (hasDerivAt_joinedLinearDescent_radial (joinedSmoothRadial u) x _ _).differentiableAt
  Ut := (hasDerivAt_joinedLinearDescent_phase (radial_mem_smallPeriodic hu) Ω x 0 θ
    y).differentiableAt
  Vr := by
    refine (hasDerivAt_joinedLinearDescent_radial (joinedLinearPhase Ω u) x _ _).congr_deriv ?_
    rw [joinedSmoothRadial_phase]
    exact (hasDerivAt_joinedLinearDescent_phase (radial_mem_smallPeriodic hu) Ω x 0 θ y).deriv.symm
  Gr := by
    simp only [outerRotationGradient_joinedLinearDescent, ← joinedSmoothRadial_angular]
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Pairs => ℝ).symm.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pi.2 fun ij =>
        (hasDerivAt_joinedLinearDescent_radial (joinedLinearAngular R ij u) x _ _).const_mul _))
  Gt := by
    simp only [outerRotationGradient_joinedLinearDescent, ← joinedLinearPhase_angular]
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Pairs => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.2 fun ij => (hasDerivAt_joinedLinearDescent_phase
        (angular_mem_smallPeriodic hu R ij) Ω x 0 θ y).const_mul _))

/-- Section 5.2: a periodic smooth function which vanishes at the left endpoint `a` is a smooth
shell field with its radial and phase derivatives, for coefficients differentiable on the interval.
-/
theorem isSmoothShellField_descent {c : OuterCoefficients} {a : ℝ}
    (h₀ : ∀ y : Cell, (u : Outer → ℝ) (a, y) = 0)
    (hc : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ DifferentiableAt ℝ c.b x ∧
      DifferentiableAt ℝ c.q x) :
    IsSmoothShellField c a R Ω (joinedLinearDescent u) (joinedLinearDescent (joinedSmoothRadial u))
      (joinedLinearDescent (joinedLinearPhase Ω u)) where
  smooth_F _ _ _ := contDiff_joinedLinearDescent _ _ _
  smooth_U _ _ _ := contDiff_joinedLinearDescent _ _ _
  smooth_V _ _ _ := contDiff_joinedLinearDescent _ _ _
  dirichlet _ _ := h₀ _
  jet x hx θ y := by
    have h := hasDerivatives hu Ω R x θ y
    exact ⟨(hc x hx).1, (hc x hx).2.1, (hc x hx).2.2, h.Fr, h.Ft, h.Ur, h.Ut, h.Vr, h.Gr, h.Gt⟩
  cont_F := (continuous_value hu Ω).continuousOn
  cont_U := (continuous_value (radial_mem_smallPeriodic hu) Ω).continuousOn
  cont_V := (continuous_value (phase_mem_smallPeriodic hu Ω) Ω).continuousOn
  cont_G := (continuous_gradient hu Ω R).continuousOn
  cont_GU := (continuous_gradient (radial_mem_smallPeriodic hu) Ω R).continuousOn
  cont_GV := (continuous_gradient (phase_mem_smallPeriodic hu Ω) Ω R).continuousOn
  cont_lap := (continuous_laplacian hu Ω R).continuousOn
  cont_Ur := (continuous_radial_deriv (radial_mem_smallPeriodic hu) Ω).continuousOn
  cont_Ut := (continuous_phase_deriv (radial_mem_smallPeriodic hu) Ω).continuousOn

end Regularity

section Center

/-- A smooth function which vanishes at `x = 0` is at most a multiple of `x` on bounded sets. -/
private theorem exists_axis_bound {u : Smooth} (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0)
    (rc : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc 0 rc, ∀ z : Z,
      |joinedLinearDescent u r z.1 z.2| ≤ M * r := by
  let K : Set Outer := Icc 0 rc ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : Space) 1
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (joinedSmoothAlgebra_contDiff (joinedSmoothRadial u)).continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r hr z => ?_⟩
  have hmem (s : ℝ) (hs : s ∈ Ico 0 r) : ((s, joinedLinearTorusRep z.1, (z.2 : Space)) : Outer) ∈ K :=
    mem_prod.2 ⟨⟨hs.1, hs.2.le.trans hr.2⟩, mem_prod.2 ⟨joinedLinearTorusRep_mem _, z.2.2⟩⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r) (C := max M 0)
    (f := fun s => joinedLinearDescent u s z.1 z.2)
    (f' := fun s => joinedLinearDescent (joinedSmoothRadial u) s z.1 z.2)
    (fun s _ => (hasDerivAt_joinedLinearDescent_radial u s _ _).hasDerivWithinAt)
    (fun s hs => (hM _ (hmem s hs)).trans (le_max_left _ _)) r ⟨hr.1.le, le_rfl⟩
  have h₁ : joinedLinearDescent u 0 z.1 z.2 = 0 := h₀ _
  rwa [h₁, sub_zero, sub_zero, Real.norm_eq_abs] at h

/-- The affine derivative along a field without radial component vanishes at `x = 0` with the
function. -/
private theorem affine_eq_zero {u : Smooth} (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0)
    {v : Outer} {L : Outer →L[ℝ] Outer} (hL : ∀ z, (v + L z).1 = 0) (y : Cell) :
    (joinedAffineDerivation v L u : Outer → ℝ) (0, y) = 0 := by
  have h₁ := (((joinedSmoothAlgebra_contDiff u).differentiable (by simp)
    ((0 : ℝ), y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)).fderiv
  have h₂ : (u : Outer → ℝ) ∘ (fun y : Cell => ((0 : ℝ), y)) = fun _ => 0 := funext h₀
  rw [h₂, fderiv_const_apply] at h₁
  rw [joinedAffineDerivation_apply]
  have h₃ : v + L (0, y) = ContinuousLinearMap.inr ℝ ℝ Cell (v + L (0, y)).2 :=
    Prod.ext (hL _) rfl
  rw [h₃]
  exact (congrArg (fun T : Cell →L[ℝ] ℝ => T (v + L (0, y)).2) h₁).symm

private theorem phase_eq_zero {u : Smooth} (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0)
    (Ω : ℝ × ℝ) (y : Cell) : (joinedLinearPhase Ω u : Outer → ℝ) (0, y) = 0 :=
  affine_eq_zero h₀ (fun z => by change (0 : ℝ) + 0 = 0; rw [add_zero]) y

private theorem angular_eq_zero {u : Smooth} (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0)
    (R : ℝ) (ij : Pairs) (y : Cell) : (joinedLinearAngular R ij u : Outer → ℝ) (0, y) = 0 :=
  affine_eq_zero h₀ (fun z => by
    rw [zero_add, joinedLinearPlane_apply]) y

private theorem sphere_eq_zero {u : Smooth} (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0)
    (R : ℝ) (y : Cell) : (joinedLinearSphere R u : Outer → ℝ) (0, y) = 0 := by
  change (1 / 2 : ℝ) * ((∑ ij : Pairs, joinedLinearAngular R ij (joinedLinearAngular R ij u) :
    Smooth) : Outer → ℝ) _ = 0
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp only [angular_eq_zero (angular_eq_zero h₀ R _) R _, Finset.sum_const_zero, mul_zero]

/-- The norm of the gradient is at most the sum of its components. -/
private theorem norm_gradient_le {u : Smooth} (R x : ℝ) (θ : OuterTorus) (y : Space) :
    ‖outerRotationGradient R (joinedLinearDescent u x θ) y‖ ≤
      ∑ ij : Pairs, |joinedLinearDescent (joinedLinearAngular R ij u) x θ y| := by
  rw [outerRotationGradient_joinedLinearDescent, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  refine le_trans (Finset.sum_le_sum fun ij _ => ?_) (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) fun ij _ => abs_nonneg (joinedLinearDescent (joinedLinearAngular R ij u) x θ y))
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_mul]
  refine pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (abs_nonneg _) ?_) 2
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)

/-- Section 5.2: a periodic smooth function which vanishes at `r = 0` is a smooth ball field with
its radial and phase derivatives. -/
theorem isSmoothBallField_descent {u : Smooth} (hu : u ∈ smallPeriodic) (Ω : ℝ × ℝ) (rc : ℝ)
    (h₀ : ∀ y : Cell, (u : Outer → ℝ) (0, y) = 0) :
    IsSmoothBallField rc Ω (joinedLinearDescent u) (joinedLinearDescent (joinedSmoothRadial u))
      (joinedLinearDescent (joinedLinearPhase Ω u)) where
  smooth_F _ _ _ := contDiff_joinedLinearDescent _ _ _
  smooth_U _ _ _ := contDiff_joinedLinearDescent _ _ _
  smooth_V _ _ _ := contDiff_joinedLinearDescent _ _ _
  jet r _ θ y := by
    have h := hasDerivatives hu Ω 1 r θ y
    exact ⟨h.Fr, h.Ft, h.Ur, h.Ut, h.Vr, h.Gr, h.Gt⟩
  center_F _ := h₀ _
  center_V _ := phase_eq_zero h₀ Ω _
  axis := by
    obtain ⟨M₁, h₁, hM₁⟩ := exists_axis_bound h₀ rc
    obtain ⟨M₂, h₂, hM₂⟩ := exists_axis_bound (phase_eq_zero h₀ Ω) rc
    choose M₃ h₃ hM₃ using fun ij => exists_axis_bound (angular_eq_zero h₀ 1 ij) rc
    obtain ⟨M₄, h₄, hM₄⟩ := exists_axis_bound (sphere_eq_zero h₀ 1) rc
    have h₅ : 0 ≤ ∑ ij, M₃ ij := Finset.sum_nonneg fun ij _ => h₃ ij
    refine ⟨M₁ + M₂ + ∑ ij, M₃ ij + M₄, by positivity, fun r hr z => ?_⟩
    simp only [ballOrbitFields, shift_zero, Real.norm_eq_abs]
    have hr₀ := hr.1.le
    have hle {a b : ℝ} (h : a ≤ b) : a * r ≤ b * r := mul_le_mul_of_nonneg_right h hr₀
    refine ⟨(hM₁ r hr z).trans (hle (by linarith)), (hM₂ r hr z).trans (hle (by linarith)),
      ((norm_gradient_le 1 r z.1 z.2).trans (Finset.sum_le_sum fun ij _ => hM₃ ij r hr z)).trans ?_,
      ?_⟩
    · rw [← Finset.sum_mul]
      exact hle (by linarith)
    · have h := sphereLaplacian_joinedLinearDescent u 1 r z.1 z.2
      rw [one_pow, inv_one, one_mul] at h
      rw [h]
      exact (hM₄ r hr z).trans (hle (by linarith))
  cont_F := (continuous_value hu Ω).continuousOn
  cont_U := (continuous_value (radial_mem_smallPeriodic hu) Ω).continuousOn
  cont_V := (continuous_value (phase_mem_smallPeriodic hu Ω) Ω).continuousOn
  cont_G := (continuous_gradient hu Ω 1).continuousOn
  cont_GU := (continuous_gradient (radial_mem_smallPeriodic hu) Ω 1).continuousOn
  cont_GV := (continuous_gradient (phase_mem_smallPeriodic hu Ω) Ω 1).continuousOn
  cont_lap := by
    have h := continuous_laplacian hu Ω 1
    simp only [one_pow, inv_one, one_mul] at h
    exact h.continuousOn
  cont_Ur := (continuous_radial_deriv (radial_mem_smallPeriodic hu) Ω).continuousOn
  cont_Ut := (continuous_phase_deriv (radial_mem_smallPeriodic hu) Ω).continuousOn

end Center

end NLW

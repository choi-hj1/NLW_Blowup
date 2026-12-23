module

public import NLW.Acoustic.SeedTrialOpFar
import NLW.Radial.OuterCoefficientExtension
import NLW.Radial.RatioExpansion
import NLW.Radial.LogDerivative
import NLW.Radial.JoinedHighOrderActualCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the frame of the ball in the outer variables

Section 5.1, (5.4). For `3 / 4 < κ < 1.5 K`, where `κ = 1 + ε x` is not clamped, the derivative of
the phase, the logarithmic derivative of the amplitude and the ratio `J / (ε sinh ξ)` have
derivatives in `x` of any fixed order bounded by a power of `ε⁻¹`, under the conditions
`SeedTrialOpFar`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

namespace JoinedParams

variable (q : JoinedParams)

/-- The hyperbolic radius of the point `x` of the outer interval, for all `κ = 1 + ε x > 0`. -/
@[expose] noncomputable def seedXi (x : ℝ) : ℝ := radialXi q.α q.L (seedTrialOpFarHeight q x)

/-- The derivative in `ξ` of the phase `-H_b / ε`, up to the sign. -/
@[expose] noncomputable def seedPhaseRate (x : ℝ) : ℝ :=
  q.ε⁻¹ * (((1 + 2 * q.α) * q.v (q.seedXi x) - √(1 + 2 * q.α)) * (radialA q.α (q.v (q.seedXi x)))⁻¹)

/-- The derivative in `ξ` of the logarithm of the amplitude. -/
@[expose] noncomputable def seedGrowthRate (x : ℝ) : ℝ :=
  (Real.cosh (q.seedXi x) / Real.sinh (q.seedXi x) - radialConjugationB q.α) *
    (radialA q.α (q.v (q.seedXi x)))⁻¹

/-- The ratio of `J / ε` and the radius `sinh ξ`. -/
@[expose] noncomputable def seedSpinRate (x : ℝ) : ℝ := q.S / Real.sinh (q.seedXi x)

/-- The derivative in `ξ` of the outer variable. -/
@[expose] noncomputable def seedStretchRate (x : ℝ) : ℝ := -(2 * seedTrialOpFarHeight q x) * q.ε⁻¹

end JoinedParams

open JoinedParams

section Point

variable {m : ℕ} {q : JoinedParams} {x : ℝ}

/-- The interval `3 / 4 < κ < 1.5 K` is open. -/
private theorem eventually_mem (h : SeedTrialOpFar m q x) :
    ∀ᶠ y in 𝓝 x, 3 / 4 < seedTrialOpFarHeight q y ∧ seedTrialOpFarHeight q y < 3 / 2 * q.K := by
  have hc : ContinuousAt (seedTrialOpFarHeight q) x := by
    unfold seedTrialOpFarHeight
    fun_prop
  exact (hc.eventually (lt_mem_nhds h.lower)).and (hc.eventually (gt_mem_nhds h.upper))

/-- On the interval the coefficient `A_b` is `P_b / κ`. -/
private theorem radialA_seedXi {y : ℝ} (h₁ : 3 / 4 < seedTrialOpFarHeight q y)
    (h₂ : seedTrialOpFarHeight q y < 3 / 2 * q.K) :
    radialA q.α (q.v (q.seedXi y)) = seedTrialOpFarA q y := by
  have hκ : 0 < seedTrialOpFarHeight q y := by linarith only [h₁]
  have h₃ : joinedOuterP q.ε q.ℓ q.α q.v y =
      outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (seedTrialOpFarHeight q y) := by
    have h₄ : joinedOuterP q.ε q.ℓ q.α q.v y = (radialOuterCoefficients q.ε q.ℓ q.α q.v).P y := by
      change joinedOuterBlend q.K _ _ (q.ε * y + 1) = outerBlend _ _ (1 + q.ε * y)
      unfold seedTrialOpFarHeight at h₂
      rw [joinedOuterBlend_eq_outerBlend q.K_pos (by linarith only [h₂, q.K_pos]), add_comm]
    rw [h₄]
    unfold seedTrialOpFarHeight at h₁
    exact (radialOuterCoefficients_eq_physical (by linarith only [h₁])).1
  have hξ : 0 < radialXi q.α q.L (seedTrialOpFarHeight q y) :=
    q.radialXi_pos hκ (by linarith only [h₂, q.K_pos])
  have hv := q.slope.bounds _ hξ
  have h₅ : outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (seedTrialOpFarHeight q y) =
      seedTrialOpFarHeight q y * radialA q.α (q.v (q.seedXi y)) :=
    outerPrincipal_eq_mul_radialA q.alpha_pos q.L_pos hκ hv.1 (hv.2.trans (sub_lt_self _ q.alpha_pos))
  rw [seedTrialOpFarA, h₃, h₅, mul_comm (seedTrialOpFarHeight q y), mul_inv_cancel_right₀ hκ.ne']

private theorem slope_seedXi {y : ℝ} (h₁ : 3 / 4 < seedTrialOpFarHeight q y)
    (h₂ : seedTrialOpFarHeight q y < 3 / 2 * q.K) :
    q.v (q.seedXi y) = seedTrialOpFarSlope q y := by
  have hκ : 0 < seedTrialOpFarHeight q y := by linarith only [h₁]
  have hξ : 0 < q.seedXi y := q.radialXi_pos hκ (by linarith only [h₂, q.K_pos])
  obtain ⟨h₃, h₄, h₅⟩ := q.coefficient_bounds (q.seedXi y)
  have hv := (q.slope.bounds _ hξ).1
  have hα := q.alpha_pos
  rw [seedTrialOpFarSlope, ← radialA_seedXi h₁ h₂]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hv]
  set v := q.v (q.seedXi y)
  set A := radialA q.α v with hA
  have h₆ : A * (1 - v ^ 2) = 1 - (1 + 2 * q.α) * v ^ 2 := by
    rw [hA, radialA, div_mul_cancel₀ _ h₃.ne']
  have h₇ : 1 + 2 * q.α - A ≠ 0 := by linarith only [h₅, hα]
  field_simp
  linear_combination h₆

/-- `exp (-2 ξ) = α L κ`. -/
private theorem exp_seedXi {y : ℝ} (h : 0 < seedTrialOpFarHeight q y) :
    Real.exp (-q.seedXi y) ^ 2 = q.α * q.L * seedTrialOpFarHeight q y := by
  rw [← Real.exp_natCast_mul, JoinedParams.seedXi]
  have h₁ := mul_radial_kappa_eq_exp (ξ := radialXi q.α q.L (seedTrialOpFarHeight q y)) q.alpha_pos.ne'
    q.L_pos.ne'
  rw [radialKappa_radialXi q.alpha_pos q.L_pos h] at h₁
  rw [h₁]
  congr 1
  push_cast
  ring

/-- The hyperbolic functions of `ξ` in terms of `u = α L κ`. -/
private theorem hyperbolic_eq {y : ℝ} (h : 0 < seedTrialOpFarHeight q y) :
    let u := q.α * q.L * seedTrialOpFarHeight q y
    Real.cosh (q.seedXi y) = Real.exp (q.seedXi y) / 2 * (1 + u) ∧
      Real.sinh (q.seedXi y) = Real.exp (q.seedXi y) / 2 * (1 - u) := by
  intro u
  have h₁ : Real.exp (-q.seedXi y) = Real.exp (q.seedXi y) * u := by
    have h₂ : Real.exp (q.seedXi y) * Real.exp (-q.seedXi y) = 1 := by rw [← Real.exp_add]; simp
    change _ = Real.exp (q.seedXi y) * (q.α * q.L * seedTrialOpFarHeight q y)
    rw [← exp_seedXi h, pow_two, ← mul_assoc, h₂, one_mul]
  rw [Real.cosh_eq, Real.sinh_eq, h₁]
  constructor <;> ring

private theorem hasDerivAt_seedXi {y : ℝ} (h : 0 < seedTrialOpFarHeight q y) :
    HasDerivAt q.seedXi (-(q.ε / 2 * (seedTrialOpFarHeight q y)⁻¹)) y := by
  have h₁ : HasDerivAt (seedTrialOpFarHeight q) q.ε y := by
    have h₂ := ((hasDerivAt_id' y).const_mul q.ε).const_add 1
    rw [mul_one] at h₂
    exact h₂
  refine ((hasDerivAt_radial_xi q.alpha_pos q.L_pos h).comp y h₁).congr_deriv ?_
  field_simp

end Point

section Poly

private theorem two_le {k : ℕ} : ∀ q x, SeedTrialOpFar k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

private theorem poly_const (n k : ℕ) {c : JoinedParams → ℝ} (hc : ∀ q, |c q| ≤ 4) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q _ => c q :=
  .const (a := 1) fun q x h => by
    rw [pow_one]
    exact (hc q).trans h.range.four_le_inv

private theorem poly_eps (n k : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q _ => q.ε⁻¹ :=
  .const (a := 1) fun q _ _ => by
    rw [pow_one]
    exact (abs_of_pos (inv_pos.2 q.eps_pos)).le

private theorem abs_const_le (q : JoinedParams) :
    |1 + 2 * q.α| ≤ 4 ∧ |√(1 + 2 * q.α)| ≤ 4 ∧ |radialConjugationB q.α| ≤ 4 := by
  have h₁ : √(1 + 2 * q.α) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [q.alpha_lt]
  have h₀ := Real.sqrt_nonneg (1 + 2 * q.α)
  have h₂ : 0 ≤ 1 - q.α := by linarith only [q.alpha_lt]
  refine ⟨?_, by rw [abs_of_nonneg h₀]; linarith only [h₁], ?_⟩
  · rw [abs_of_pos (by linarith only [q.alpha_pos])]
    linarith only [q.alpha_lt]
  · rw [radialConjugationB, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₂]
    have h₃ := mul_le_of_le_one_right h₀ (sub_le_self 1 q.alpha_pos.le)
    linarith only [h₁, h₃]

/-- The reciprocal of `A_b`. -/
private theorem poly_A_inv (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar n)
    fun q x => (radialA q.α (q.v (q.seedXi x)))⁻¹ := by
  refine ((seedTrialOpFarPoly_height n n).mul two_le (seedTrialOpFarPoly_principal_inv n)).congr
    fun q x h => ?_
  filter_upwards [eventually_mem h] with y hy
  rw [radialA_seedXi hy.1 hy.2, seedTrialOpFarA, mul_inv, inv_inv, mul_comm]

private theorem poly_slope (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1))
    fun q x => q.v (q.seedXi x) :=
  (seedTrialOpFarPoly_slope n).congr fun _ _ h => (eventually_mem h).mono fun _ hy =>
    slope_seedXi hy.1 hy.2

/-- The derivative of the phase has polynomially bounded derivatives. -/
theorem seedPhaseRate_poly (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedPhaseRate :=
  (poly_eps n (n + 1)).mul two_le ((((poly_const n (n + 1) fun q => (abs_const_le q).1).mul two_le
    (poly_slope n)).sub two_le (poly_const n (n + 1) fun q => (abs_const_le q).2.1)).mul two_le
      (poly_A_inv (n + 1)).of_succ)

private theorem poly_scale (n k : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar k)
    fun q x => q.α * q.L * seedTrialOpFarHeight q x :=
  (JoinedLinearOrderPoly.const (c := fun q => q.α * q.L) (a := 0) fun q _ h => by
    have h₂ := mul_pos q.alpha_pos q.L_pos
    rw [abs_of_pos h₂, pow_zero]
    have h₃ := mul_le_mul_of_nonneg_left h.range.four_le_K h₂.le
    linarith only [h.scale, h₃, h₂]).mul two_le (seedTrialOpFarPoly_height n k)

private theorem poly_one_sub_inv (n k : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar k)
    fun q x => (1 - q.α * q.L * seedTrialOpFarHeight q x)⁻¹ :=
  ((poly_const n k (c := fun _ => 1) fun _ => by norm_num).sub two_le (poly_scale n k)).inv two_le
    (b := 1) fun q x h => by
      refine le_trans ?_ (le_abs_self _)
      rw [pow_one]
      linarith only [h.small_scale, h.range.eps_le]

private theorem poly_coth (n k : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar k)
    fun q x => Real.cosh (q.seedXi x) / Real.sinh (q.seedXi x) := by
  refine (((poly_const n k (c := fun _ => 1) fun _ => by norm_num).add two_le (poly_scale n k)).mul
    two_le (poly_one_sub_inv n k)).congr fun q x h => (eventually_mem h).mono fun y hy => ?_
  obtain ⟨h₁, h₂⟩ := hyperbolic_eq (q := q) (y := y) (by linarith only [hy.1])
  dsimp only
  rw [h₁, h₂, mul_div_mul_left _ _ (by positivity), div_eq_mul_inv]

/-- The logarithmic derivative of the amplitude has polynomially bounded derivatives. -/
theorem seedGrowthRate_poly (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedGrowthRate :=
  ((poly_coth n (n + 1)).sub two_le (poly_const n (n + 1) fun q => (abs_const_le q).2.2)).mul two_le
    (poly_A_inv (n + 1)).of_succ

/-- The derivative of the outer variable has polynomially bounded derivatives. -/
theorem seedStretchRate_poly (n k : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) seedStretchRate :=
  (((poly_const n k (c := fun _ => -2) fun _ => by norm_num).mul two_le
    (seedTrialOpFarPoly_height n k)).mul two_le (poly_eps n k)).congr fun q x _ =>
      Eventually.of_forall fun y => by
        dsimp only
        rw [seedStretchRate]
        ring

end Poly

section Spin

variable {k : ℕ} {q : JoinedParams} {x : ℝ}

private theorem spin_le (h : SeedTrialOpFar k q x) :
    2 * q.S * Real.exp (-q.seedXi x) ≤ q.ε⁻¹ ^ 2 := by
  have hε := inv_pos.2 q.eps_pos
  have h₁ : q.S ≤ q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) / 2) := by
    change Real.sinh (radialXi q.α q.L 1) / q.ε ≤ _
    rw [div_eq_mul_inv, mul_comm, Real.sinh_eq]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have := Real.exp_pos (-radialXi q.α q.L 1)
    linarith only [this]
  have h₂ : Real.exp (radialXi q.α q.L 1) * Real.exp (-q.seedXi x) ≤ q.ε⁻¹ := by
    have h₃ : (Real.exp (radialXi q.α q.L 1) * Real.exp (-q.seedXi x)) ^ 2 =
        seedTrialOpFarHeight q x := by
      have h₄ := mul_radial_kappa_eq_exp (ξ := radialXi q.α q.L 1) q.alpha_pos.ne' q.L_pos.ne'
      rw [radialKappa_radialXi q.alpha_pos q.L_pos one_pos, mul_one] at h₄
      have h₅ : Real.exp (radialXi q.α q.L 1) ^ 2 * (q.α * q.L) = 1 := by
        rw [h₄, ← Real.exp_natCast_mul, ← Real.exp_add]
        push_cast
        rw [show 2 * radialXi q.α q.L 1 + -2 * radialXi q.α q.L 1 = 0 by ring, Real.exp_zero]
      rw [mul_pow, exp_seedXi h.height_pos, ← mul_assoc, h₅, one_mul]
    refine le_of_sq_le_sq ?_ hε.le
    rw [h₃]
    exact h.height_le.trans (le_self_pow₀ (one_le_two.trans h.two_le_inv) two_ne_zero)
  have he := Real.exp_pos (-q.seedXi x)
  calc
    _ ≤ 2 * (q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) / 2)) * Real.exp (-q.seedXi x) := by gcongr
    _ = q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) * Real.exp (-q.seedXi x)) := by ring
    _ ≤ q.ε⁻¹ * q.ε⁻¹ := mul_le_mul_of_nonneg_left h₂ hε.le
    _ = _ := (pow_two _).symm

private theorem spin_smooth (h : SeedTrialOpFar k q x) :
    ContDiffAt ℝ ∞ (fun x => 2 * q.S * Real.exp (-q.seedXi x)) x := by
  have h₁ : ContDiffAt ℝ ∞ (seedTrialOpFarHeight q) x := by
    unfold seedTrialOpFarHeight
    fun_prop
  exact contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp x
    ((contDiffAt_radial_xi q.alpha_pos q.L_pos h.height_pos).comp x h₁).neg)

/-- The ratio of `J / ε` and `sinh ξ` has polynomially bounded derivatives. -/
theorem seedSpinRate_poly (n k : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar k) seedSpinRate := by
  have hstep : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      q.ε / 2 * (seedTrialOpFarHeight q x)⁻¹ :=
    (JoinedLinearOrderPoly.const (c := fun q => q.ε / 2) (a := 0) fun q x _ => by
      rw [pow_zero, abs_of_pos (half_pos q.eps_pos)]
      linarith only [q.eps_lt_one, q.eps_pos]).mul two_le (seedTrialOpFarPoly_height_inv n k)
  have hexp : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      2 * q.S * Real.exp (-q.seedXi x) := by
    refine hstep.of_deriv_eq_mul two_le (b := 2) (fun q x h => spin_smooth h) (fun q x h => ?_)
      fun q x h => ?_
    · filter_upwards [eventually_mem h] with y hy
      have h₁ := ((hasDerivAt_seedXi (q := q) (y := y)
        (by linarith only [hy.1])).neg.exp).const_mul (2 * q.S)
      refine h₁.deriv.trans ?_
      change 2 * q.S * (Real.exp (-q.seedXi y) * - -(q.ε / 2 * (seedTrialOpFarHeight q y)⁻¹)) = _
      ring
    · have hS := q.S_pos
      rw [abs_of_pos (by positivity)]
      exact spin_le h
  refine (hexp.mul two_le (poly_one_sub_inv n k)).congr fun q x h => (eventually_mem h).mono
    fun y hy => ?_
  obtain ⟨-, h₂⟩ := hyperbolic_eq (q := q) (y := y) (by linarith only [hy.1])
  dsimp only
  rw [seedSpinRate, h₂, Real.exp_neg]
  have := (Real.exp_pos (q.seedXi y)).ne'
  field_simp

end Spin

end NLW

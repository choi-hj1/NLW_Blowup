module

public import NLW.Radial.JoinedLinearOrderJet
public import NLW.Radial.JoinedLinearOrderAverage
public import NLW.Radial.JoinedLinearDefsRates

import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the change of representation have polynomially bounded derivatives

Proposition 5.8, step 2 of the proof (the two representations on the overlap). For all small `ε` the
conditions `JoinedLinearOrderGood` hold on `0.8 K < κ < 1.7 K`; they include bounds of the
derivatives of `P_b` and its lower bound. Under these conditions the logarithmic derivative of the
amplitude, `ε` times the derivative of the phase of the outer representation, the inverse of the
logarithmic derivative of the radius, the functions `coth ξ` and `J / (ε sinh ξ)` and the factor `4
κ / ε²` are of the class `JoinedLinearOrderPoly`: their derivatives in `x` up to a given order are
at most a power of `ε⁻¹` whose exponent does not depend on the parameters or the point. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The conditions at a point `x` near the interface under which the coefficients of the change of
representation are bounded. -/
structure JoinedLinearOrderGood (m : ℕ) (q : JoinedParams) (x : ℝ) : Prop where
  range : JoinedLinearOrderRange q
  mem : x ∈ q.clampInterval
  two_K_le : 2 * q.K ≤ q.ε⁻¹
  scale : q.α * q.L * (2 * q.K) ≤ 1 / 2
  P_le : ∀ i ≤ m, |iteratedDeriv i (joinedOuterP q.ε q.ℓ q.α q.v) x| ≤ 1 / 2
  P_lower : q.ε ^ 3 ≤ joinedOuterP q.ε q.ℓ q.α q.v x

/-- For all small `ε` the conditions hold at every point with `0.8 K < κ < 1.7 K`. -/
theorem eventually_joinedLinearOrderGood (m : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) →
        ∀ x ∈ q.clampInterval, JoinedLinearOrderGood m q x := by
  have hc : 0 < min 1 (ℓ / 16) := lt_min one_pos (by positivity)
  filter_upwards [eventually_joinedLinearOrderRange hℓ, eventually_joinedActual_rounding hℓ,
    eventually_joinedOuterCoefficientBounds m 3 hℓ (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_mul_radialCut_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    Ioo_mem_nhdsGT hc] with ε hrange hround hcoef hK hLK hεc
  rintro pexp hodd hp q rfl rfl hα x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hround pexp hodd hp
  rw [← hα] at h₁ h₂ h₃ h₄
  have hq := hrange pexp hodd hp q rfl rfl hα
  have hb := hcoef q.α h₁ h₂ h₃ h₄ q.v q.slope
  have hε := q.eps_pos
  refine ⟨hq, hx, ?_, ?_, fun i hi => ?_, ?_⟩
  · have h₅ : q.ε * q.K < 1 / 2 := hK
    rw [← one_div, le_div_iff₀ hε]
    linarith only [h₅, mul_comm q.ε q.K]
  · have h₅ : q.L * q.K < 1 / 2 := hLK
    have h₆ := mul_le_mul q.alpha_lt.le h₅.le (mul_pos q.L_pos q.K_pos).le (by norm_num)
    linarith only [h₆]
  · refine (hb.P_le x i hi).trans (mul_le_of_le_one_right (by norm_num) ?_)
    exact pow_le_one₀ hε.le q.eps_lt_one.le
  · refine le_trans ?_ (hb.P_lower x)
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hεc.2.le (sq_nonneg _)

namespace JoinedLinearOrderGood

variable {m : ℕ} {q : JoinedParams} {x : ℝ} (h : JoinedLinearOrderGood m q x)

include h

theorem two_le_inv : 2 ≤ q.ε⁻¹ := (by norm_num : (2 : ℝ) ≤ 4).trans h.range.four_le_inv

omit h in
theorem of_le {k : ℕ} (h : JoinedLinearOrderGood m q x) (hk : k ≤ m) : JoinedLinearOrderGood k q x :=
  ⟨h.range, h.mem, h.two_K_le, h.scale, fun i hi => h.P_le i (hi.trans hk), h.P_lower⟩

theorem kappa_eventually : q.kappa =ᶠ[𝓝 x] fun y => 1 + q.ε * y := by
  filter_upwards [q.isOpen_clampInterval.mem_nhds h.mem] with y hy
  exact JoinedParams.kappa_eq_of_mem hy

theorem kappa_bounds : 1 ≤ q.kappa x ∧ q.kappa x ≤ 2 * q.K := by
  have h₁ := q.kappa_mem x
  have h₂ := h.range.four_le_K
  constructor <;> linarith only [h₁.1, h₁.2, h₂]

/-- Near `x` the principal coefficient is `κ A_b`. -/
theorem principal_eventually : (fun y => radialA q.α (q.v (q.xi y))) =ᶠ[𝓝 x]
    fun y => joinedOuterP q.ε q.ℓ q.α q.v y * (q.kappa y)⁻¹ := by
  filter_upwards [q.isOpen_clampInterval.mem_nhds h.mem] with y hy
  have h₁ := q.mem_clampInterval.1 hy
  have h₂ := h.range.four_le_K
  have hκ := JoinedParams.kappa_eq_of_mem hy
  have h₃ : joinedOuterP q.ε q.ℓ q.α q.v y = outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (1 + q.ε * y) := by
    have h₄ : joinedOuterP q.ε q.ℓ q.α q.v y = (radialOuterCoefficients q.ε q.ℓ q.α q.v).P y := by
      change joinedOuterBlend q.K _ _ (q.ε * y + 1) = outerBlend _ _ (1 + q.ε * y)
      rw [joinedOuterBlend_eq_outerBlend q.K_pos (by linarith only [h₁.2, q.K_pos]), add_comm]
    rw [h₄]
    exact (radialOuterCoefficients_eq_physical (by linarith only [h₁.1, h₂])).1
  have hv := q.slope.bounds (q.xi y) (q.xi_pos y)
  have h₅ : outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (q.kappa y) =
      q.kappa y * radialA q.α (q.v (q.xi y)) :=
    outerPrincipal_eq_mul_radialA q.alpha_pos q.L_pos (q.kappa_pos y) hv.1
      (hv.2.trans (sub_lt_self _ q.alpha_pos))
  rw [h₃, ← hκ, h₅, mul_comm (q.kappa y), mul_inv_cancel_right₀ (q.kappa_pos y).ne']

theorem radialA_eq : radialA q.α (q.v (q.xi x)) =
    joinedOuterP q.ε q.ℓ q.α q.v x * (q.kappa x)⁻¹ := h.principal_eventually.self_of_nhds

theorem radialA_le : radialA q.α (q.v (q.xi x)) ≤ 1 / 2 := by
  rw [h.radialA_eq]
  have h₁ := h.P_le 0 (Nat.zero_le _)
  rw [iteratedDeriv_zero] at h₁
  have h₂ := (le_abs_self _).trans h₁
  have h₃ := h.kappa_bounds.1
  exact (mul_le_mul_of_nonneg_right h₂ (inv_nonneg.2 (zero_le_one.trans h₃))).trans
    (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ h₃))

omit h in
/-- The slope in terms of `A_b`. -/
theorem slope_eq (q : JoinedParams) (y : ℝ) : q.v (q.xi y) =
    √((1 - radialA q.α (q.v (q.xi y))) * (1 + 2 * q.α - radialA q.α (q.v (q.xi y)))⁻¹) := by
  obtain ⟨h₁, h₂, h₃⟩ := q.coefficient_bounds (q.xi y)
  have hv := (q.slope.bounds (q.xi y) (q.xi_pos y)).1
  have hα := q.alpha_pos
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hv]
  set v := q.v (q.xi y)
  set A := radialA q.α v with hA
  have h₄ : A * (1 - v ^ 2) = 1 - (1 + 2 * q.α) * v ^ 2 := by
    rw [hA, radialA, div_mul_cancel₀ _ h₁.ne']
  have h₅ : 1 + 2 * q.α - A ≠ 0 := by linarith only [h₃, hα]
  field_simp
  linear_combination h₄

omit h in
/-- `exp (-2 ξ) = α L κ`. -/
theorem exp_xi (q : JoinedParams) (y : ℝ) : Real.exp (-q.xi y) ^ 2 = q.α * q.L * q.kappa y := by
  rw [← Real.exp_natCast_mul, JoinedParams.xi]
  have h₁ := mul_radial_kappa_eq_exp (ξ := radialXi q.α q.L (q.kappa y)) q.alpha_pos.ne' q.L_pos.ne'
  rw [radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos y)] at h₁
  rw [h₁]
  congr 1
  push_cast
  ring

theorem small_scale : q.α * q.L * q.kappa x ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left h.kappa_bounds.2 (mul_pos q.alpha_pos q.L_pos).le).trans h.scale

end JoinedLinearOrderGood

/-- The hyperbolic functions of `ξ` in terms of `u = α L κ`. -/
private theorem hyperbolic_eq (q : JoinedParams) (y : ℝ) :
    let u := q.α * q.L * q.kappa y
    Real.cosh (q.xi y) = Real.exp (q.xi y) / 2 * (1 + u) ∧
      Real.sinh (q.xi y) = Real.exp (q.xi y) / 2 * (1 - u) := by
  intro u
  have h₁ : Real.exp (-q.xi y) = Real.exp (q.xi y) * u := by
    have h₂ : Real.exp (q.xi y) * Real.exp (-q.xi y) = 1 := by rw [← Real.exp_add]; simp
    change _ = Real.exp (q.xi y) * (q.α * q.L * q.kappa y)
    rw [← JoinedLinearOrderGood.exp_xi, pow_two, ← mul_assoc, h₂, one_mul]
  rw [Real.cosh_eq, Real.sinh_eq, h₁]
  constructor <;> ring

section Rates

variable (m : ℕ)

local notation "Good" => JoinedLinearOrderGood (m + 1)

private theorem two_le {k : ℕ} : ∀ q x, JoinedLinearOrderGood k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

private theorem poly_kappa (n k : ℕ) :
    JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q x => q.kappa x := by
  refine ⟨1, fun q x h => ?_⟩
  have hid : JoinedJetLe n (fun y => 1 + q.ε * y) x q.ε⁻¹ := by
    refine ⟨contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id), fun i _ => ?_⟩
    have ht := h.two_le_inv
    have hb := h.kappa_bounds
    rw [h.kappa_eventually.self_of_nhds] at hb
    have h₁ : deriv (fun y : ℝ => 1 + q.ε * y) = fun _ => q.ε := by
      funext y
      simp
    rcases i with _ | i
    · rw [iteratedDeriv_zero, abs_of_nonneg (zero_le_one.trans hb.1)]
      exact hb.2.trans h.two_K_le
    · rw [iteratedDeriv_succ', h₁, iteratedDeriv_const]
      split_ifs
      · rw [abs_of_pos q.eps_pos]
        linarith only [q.eps_lt_one, ht]
      · rw [abs_zero]
        exact zero_le_two.trans ht
  rw [pow_one]
  exact hid.congr h.kappa_eventually

private theorem poly_kappa_inv (n k : ℕ) :
    JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q x => (q.kappa x)⁻¹ :=
  (poly_kappa n k).inv two_le (b := 0) fun q x h => by
    rw [pow_zero]
    exact h.kappa_bounds.1.trans (le_abs_self _)

private theorem poly_eps (n k : ℕ) (a : ℕ) :
    JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q _ => q.ε⁻¹ ^ a :=
  .const (a := a) fun q _ _ => (abs_of_nonneg (pow_nonneg (inv_pos.2 q.eps_pos).le a)).le

private theorem poly_const (n k : ℕ) {c : JoinedParams → ℝ} (hc : ∀ q, |c q| ≤ 4) :
    JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q _ => c q :=
  .const (a := 1) fun q x h => by
    rw [pow_one]
    exact (hc q).trans h.range.four_le_inv

private theorem poly_principal (n : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood n)
    fun q x => joinedOuterP q.ε q.ℓ q.α q.v x :=
  ⟨0, fun q x h => ⟨q.contDiff_outerP.contDiffAt, fun i hi => (h.P_le i hi).trans (by
    rw [pow_zero]
    norm_num)⟩⟩

private theorem poly_A (n : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood n)
    fun q x => radialA q.α (q.v (q.xi x)) :=
  ((poly_principal n).mul two_le (poly_kappa_inv n n)).congr fun _ _ h => h.principal_eventually

private theorem poly_A_inv (n : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood n)
    fun q x => (radialA q.α (q.v (q.xi x)))⁻¹ :=
  (poly_A n).inv two_le (b := 4) fun q x h => by
    rw [h.radialA_eq]
    refine le_trans ?_ (le_abs_self _)
    have h₁ : q.ε ≤ (q.kappa x)⁻¹ := by
      rw [le_inv_comm₀ q.eps_pos (q.kappa_pos x)]
      exact h.kappa_bounds.2.trans h.two_K_le
    rw [pow_succ]
    exact mul_le_mul h.P_lower h₁ q.eps_pos.le ((pow_pos q.eps_pos 3).le.trans h.P_lower)

private theorem abs_alpha (q : JoinedParams) : |1 + 2 * q.α| ≤ 4 := by
  rw [abs_of_pos (by linarith only [q.alpha_pos])]
  linarith only [q.alpha_lt]

private theorem poly_slope : JoinedLinearOrderPoly m Good fun q x => q.v (q.xi x) := by
  have h₁ : JoinedLinearOrderPoly (m + 1) Good fun q x =>
      1 - radialA q.α (q.v (q.xi x)) :=
    (poly_const (m + 1) (m + 1) (c := fun _ => 1) fun _ => by norm_num).sub two_le (poly_A (m + 1))
  have h₂ : JoinedLinearOrderPoly (m + 1) Good fun q x =>
      1 + 2 * q.α - radialA q.α (q.v (q.xi x)) :=
    (poly_const (m + 1) (m + 1) abs_alpha).sub two_le (poly_A (m + 1))
  have h₃ := h₂.inv two_le (b := 1) fun q x h => by
    refine le_trans ?_ (le_abs_self _)
    rw [pow_one]
    linarith only [h.radialA_le, h.range.eps_le, q.alpha_pos]
  refine ((h₁.mul two_le h₃).sqrt two_le (b := 1) fun q x h => ?_).congr fun q x _ =>
    Eventually.of_forall fun y => JoinedLinearOrderGood.slope_eq q y
  have h₄ := h.radialA_le
  have h₅ := (q.coefficient_bounds (q.xi x)).2.1
  have h₆ : 0 < 1 + 2 * q.α - radialA q.α (q.v (q.xi x)) := by linarith only [h₄, q.alpha_pos]
  rw [pow_one, ← div_eq_mul_inv, le_div_iff₀ h₆]
  have h₇ := mul_le_mul h.range.eps_le (show 1 + 2 * q.α - radialA q.α (q.v (q.xi x)) ≤ 2 by
    linarith only [h₅, q.alpha_lt]) h₆.le (by norm_num)
  linarith only [h₄, h₇]

private theorem poly_scale (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.α * q.L * q.kappa x :=
  (JoinedLinearOrderPoly.const (c := fun q => q.α * q.L) (a := 0) fun q _ h => by
    have h₁ := h.small_scale
    have h₂ := mul_pos q.alpha_pos q.L_pos
    rw [abs_of_pos h₂, pow_zero]
    have h₃ := mul_le_mul_of_nonneg_left h.kappa_bounds.1 h₂.le
    linarith only [h₁, h₃]).mul two_le (poly_kappa n k)

private theorem poly_one_sub_inv (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => (1 - q.α * q.L * q.kappa x)⁻¹ :=
  ((poly_const n k (c := fun _ => 1) fun _ => by norm_num).sub two_le (poly_scale n k)).inv two_le
    (b := 1) fun q x h => by
      refine le_trans ?_ (le_abs_self _)
      rw [pow_one]
      linarith only [h.small_scale, h.range.eps_le]

/-- `coth ξ` near the interface. -/
theorem joinedLinearOrderPoly_coth (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => Real.cosh (q.xi x) / Real.sinh (q.xi x) := by
  refine (((poly_const n k (c := fun _ => 1) fun _ => by norm_num).add two_le (poly_scale n k)).mul
    two_le (poly_one_sub_inv n k)).congr fun q x _ => Eventually.of_forall fun y => ?_
  obtain ⟨h₁, h₂⟩ := hyperbolic_eq q y
  dsimp only
  rw [h₁, h₂, mul_div_mul_left _ _ (by positivity), div_eq_mul_inv]

private theorem poly_tanh (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => Real.sinh (q.xi x) / Real.cosh (q.xi x) := by
  have h₁ : JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q x =>
      (1 + q.α * q.L * q.kappa x)⁻¹ :=
    ((poly_const n k (c := fun _ => 1) fun _ => by norm_num).add two_le (poly_scale n k)).inv two_le
      (b := 0) fun q x h => by
        refine le_trans ?_ (le_abs_self _)
        rw [pow_zero]
        exact le_add_of_nonneg_right (mul_pos (mul_pos q.alpha_pos q.L_pos) (q.kappa_pos x)).le
  refine (((poly_const n k (c := fun _ => 1) fun _ => by norm_num).sub two_le (poly_scale n k)).mul
    two_le h₁).congr fun q x _ => Eventually.of_forall fun y => ?_
  obtain ⟨h₁, h₂⟩ := hyperbolic_eq q y
  dsimp only
  rw [h₁, h₂, mul_div_mul_left _ _ (by positivity), div_eq_mul_inv]

private theorem poly_step (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.ε / (2 * q.kappa x) :=
  ((JoinedLinearOrderPoly.const (c := fun q => q.ε / 2) (a := 0) fun q x _ => by
    rw [pow_zero, abs_of_pos (half_pos q.eps_pos)]
    linarith only [q.eps_lt_one, q.eps_pos]).mul two_le (poly_kappa_inv n k)).congr fun q x _ =>
      Eventually.of_forall fun y => by
        dsimp only
        rw [div_mul_eq_div_div, div_eq_mul_inv (q.ε / 2)]

private theorem abs_sqrt_le (q : JoinedParams) :
    |√(1 + 2 * q.α)| ≤ 4 ∧ |radialConjugationB q.α| ≤ 4 := by
  have h₁ : √(1 + 2 * q.α) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [q.alpha_lt]
  have h₀ := Real.sqrt_nonneg (1 + 2 * q.α)
  have h₂ : 0 ≤ 1 - q.α := by linarith only [q.alpha_lt]
  refine ⟨by rw [abs_of_nonneg h₀]; linarith only [h₁], ?_⟩
  rw [radialConjugationB, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₂]
  have h₃ := mul_le_of_le_one_right h₀ (sub_le_self 1 q.alpha_pos.le)
  linarith only [h₁, h₃]

/-- The logarithmic derivative of the amplitude. -/
theorem joinedLinearOrderPoly_amplitude : JoinedLinearOrderPoly m Good fun q x =>
    -(q.ε / (2 * q.kappa x)) * ((Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α) /
      radialA q.α (q.v (q.xi x))) := by
  have h₁ := ((joinedLinearOrderPoly_coth m (m + 1)).sub two_le
    (poly_const m (m + 1) fun q => (abs_sqrt_le q).2)).mul two_le (poly_A_inv (m + 1)).of_succ
  exact (((poly_const m (m + 1) (c := fun _ => -1) fun _ => by norm_num).mul two_le
    (poly_step m (m + 1))).mul two_le h₁).congr fun q x _ => Eventually.of_forall fun y => by
      dsimp only
      rw [neg_one_mul, div_eq_mul_inv _ (radialA q.α (q.v (q.xi y)))]

/-- The derivative of the phase in the units of `∂_τ`. -/
theorem joinedLinearOrderPoly_phase : JoinedLinearOrderPoly m Good fun q x =>
    q.ε / (2 * q.kappa x) * (((1 + 2 * q.α) * q.v (q.xi x) - √(1 + 2 * q.α)) /
      radialA q.α (q.v (q.xi x))) := by
  have h₁ := (((poly_const m (m + 1) abs_alpha).mul two_le (poly_slope m)).sub two_le
    (poly_const m (m + 1) fun q => (abs_sqrt_le q).1)).mul two_le (poly_A_inv (m + 1)).of_succ
  exact ((poly_step m (m + 1)).mul two_le h₁).congr fun q x _ => Eventually.of_forall fun y => by
    dsimp only
    rw [div_eq_mul_inv _ (radialA q.α (q.v (q.xi y)))]

/-- The inverse of the logarithmic derivative of the radius. -/
theorem joinedLinearOrderPoly_radius_inv (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => -(2 * q.kappa x / q.ε) * (Real.sinh (q.xi x) / Real.cosh (q.xi x)) := by
  have h₁ := (((poly_const n k (c := fun _ => -2) fun _ => by norm_num).mul two_le
    (poly_kappa n k)).mul two_le (poly_eps n k 1)).mul two_le (poly_tanh n k)
  refine h₁.congr fun q x _ => Eventually.of_forall fun y => ?_
  dsimp only
  rw [pow_one]
  ring

/-- The factor between the outer representations of fields and of sources. -/
theorem joinedLinearOrderPoly_source (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => 4 * q.kappa x / q.ε ^ 2 := by
  refine (((poly_const n k (c := fun _ => 4) fun _ => by norm_num).mul two_le (poly_kappa n k)).mul
    two_le (poly_eps n k 2)).congr fun q x _ => Eventually.of_forall fun y => ?_
  dsimp only
  rw [inv_pow, div_eq_mul_inv]

/-- The ratio of the radius `J / ε` and the radius `sinh ξ`. -/
theorem joinedLinearOrderPoly_ratio (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.S / q.radius x := by
  have hexp : JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q x =>
      2 * q.S * Real.exp (-q.xi x) := by
    refine (poly_step n k).of_deriv_eq_mul two_le (b := 2) (fun q x _ =>
      (contDiff_const.mul (Real.contDiff_exp.comp q.contDiff_xi.neg)).contDiffAt)
      (fun q x h => ?_) fun q x h => ?_
    · filter_upwards [q.isOpen_clampInterval.mem_nhds h.mem] with y hy
      have h₁ := ((JoinedParams.hasDerivAt_xi hy).neg.exp).const_mul (2 * q.S)
      refine h₁.deriv.trans ?_
      change 2 * q.S * (Real.exp (-q.xi y) * - -(q.ε / (2 * q.kappa y))) = _
      ring
    · have hS := q.S_pos
      rw [abs_of_pos (by positivity)]
      have h₁ : q.S ≤ q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) / 2) := by
        change Real.sinh (radialXi q.α q.L 1) / q.ε ≤ _
        rw [div_eq_mul_inv, mul_comm, Real.sinh_eq]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 q.eps_pos).le
        have := Real.exp_pos (-radialXi q.α q.L 1)
        linarith only [this]
      have h₂ : Real.exp (radialXi q.α q.L 1) * Real.exp (-q.xi x) ≤ q.kappa x := by
        have h₃ : (Real.exp (radialXi q.α q.L 1) * Real.exp (-q.xi x)) ^ 2 = q.kappa x := by
          have h₄ := mul_radial_kappa_eq_exp (ξ := radialXi q.α q.L 1) q.alpha_pos.ne' q.L_pos.ne'
          rw [radialKappa_radialXi q.alpha_pos q.L_pos one_pos, mul_one] at h₄
          have h₅ : Real.exp (radialXi q.α q.L 1) ^ 2 * (q.α * q.L) = 1 := by
            rw [h₄, ← Real.exp_natCast_mul, ← Real.exp_add]
            push_cast
            rw [show 2 * radialXi q.α q.L 1 + -2 * radialXi q.α q.L 1 = 0 by ring, Real.exp_zero]
          rw [mul_pow, JoinedLinearOrderGood.exp_xi, ← mul_assoc, h₅, one_mul]
        refine le_of_sq_le_sq ?_ (q.kappa_pos x).le
        rw [h₃]
        exact le_self_pow₀ h.kappa_bounds.1 two_ne_zero
      have h₃ := h.kappa_bounds.2.trans h.two_K_le
      have he := Real.exp_pos (-q.xi x)
      calc
        _ ≤ 2 * (q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) / 2)) * Real.exp (-q.xi x) := by gcongr
        _ = q.ε⁻¹ * (Real.exp (radialXi q.α q.L 1) * Real.exp (-q.xi x)) := by ring
        _ ≤ q.ε⁻¹ * q.ε⁻¹ := mul_le_mul_of_nonneg_left (h₂.trans h₃) (inv_pos.2 q.eps_pos).le
        _ = _ := (pow_two _).symm
  refine (hexp.mul two_le (poly_one_sub_inv n k)).congr fun q x _ => Eventually.of_forall fun y => ?_
  obtain ⟨-, h₂⟩ := hyperbolic_eq q y
  change q.S / Real.sinh (q.xi y) =
    2 * q.S * Real.exp (-q.xi y) * (1 - q.α * q.L * q.kappa y)⁻¹
  rw [h₂, Real.exp_neg]
  have := (Real.exp_pos (q.xi y)).ne'
  field_simp

end Rates

end NLW

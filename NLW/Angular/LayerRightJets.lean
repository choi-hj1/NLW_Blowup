module

public import NLW.Angular.LayerRoot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Right-hand jets of the logarithmic layer

Positive radial derivatives of the defect are given by polynomials in a scaled
reciprocal of the root. This gives uniform decay on the outward half-line.
-/

public section

open Filter Set Polynomial
open scoped Topology Polynomial

namespace NLW

variable {Γ r : ℝ}

private theorem hasDerivAt_layer_reciprocal (hΓ : 0 < Γ) :
    HasDerivAt (fun x ↦ (Γ + layerRoot Γ x)⁻¹)
      (-((Γ + layerRoot Γ r)⁻¹)^2 * (1 - Γ * (Γ + layerRoot Γ r)⁻¹)) r := by
  have hden := (add_pos hΓ (layer_root_pos (r := r) hΓ)).ne'
  apply (((hasDerivAt_layer_root (r := r) hΓ).const_add Γ).inv hden).congr_deriv
  field_simp [hden]
  ring

/-- The universal polynomial for the radial defect derivative of order `n + 1`. -/
noncomputable def layerRightJetPoly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    -(1 - X) * (C ((n : ℝ) + 1) * layerRightJetPoly n + X * (layerRightJetPoly n).derivative)

/-- The radial derivative of order `n + 1` factors as a reciprocal power times a
universal polynomial evaluated at the coefficient times the reciprocal. -/
theorem iteratedDeriv_layer_defect_eq (hΓ : 0 < Γ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x ↦ x - layerRoot Γ x) r =
      Γ * ((Γ + layerRoot Γ r)⁻¹)^(n + 1) *
        (layerRightJetPoly n).eval (Γ * (Γ + layerRoot Γ r)⁻¹) := by
  induction n generalizing r with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    change deriv ((fun x : ℝ ↦ x) - layerRoot Γ) r = _
    rw [((hasDerivAt_id' r).sub (hasDerivAt_layer_root hΓ)).deriv]
    simp only [layerRightJetPoly, eval_one, mul_one, Nat.zero_add, pow_one]
    rw [← div_eq_mul_inv]
    field_simp [(add_pos hΓ (layer_root_pos (r := r) hΓ)).ne']
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, funext (fun x ↦ ih (r := x))]
    let z : ℝ → ℝ := fun x ↦ (Γ + layerRoot Γ x)⁻¹
    let p := layerRightJetPoly n
    have hz : HasDerivAt z (-(z r)^2 * (1 - Γ * z r)) r :=
      hasDerivAt_layer_reciprocal hΓ
    have hp := (p.hasDerivAt (Γ * z r)).comp r (hz.const_mul Γ)
    have hd := ((hz.pow (n + 1)).const_mul Γ).mul hp
    refine hd.deriv.trans ?_
    change _ = Γ * (z r)^(n + 1 + 1) * (layerRightJetPoly (n + 1)).eval (Γ * z r)
    simp only [layerRightJetPoly, eval_mul, eval_add, eval_neg, eval_sub, eval_one,
      eval_X, eval_C, Nat.cast_add, Nat.cast_one]
    change _ = Γ * (z r)^(n + 1 + 1) *
      (-(1 - Γ * z r) * (((n : ℝ) + 1) * p.eval (Γ * z r) +
        Γ * z r * p.derivative.eval (Γ * z r)))
    rw [show n + 1 - 1 = n by omega]
    simp only [Function.comp_apply, Pi.pow_apply, pow_succ]
    ring

private theorem layer_reciprocal_le (hΓ : 0 < Γ) (hr : 1 ≤ r) :
    (Γ + layerRoot Γ r)⁻¹ ≤ (1 + Γ) / r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hΓ₁ := add_pos zero_lt_one hΓ
  have hd : r / (1 + Γ) ≤ Γ + layerRoot Γ r :=
    (layer_root_right_bounds hΓ hr).1.trans (le_add_of_nonneg_left hΓ.le)
  simpa only [inv_div] using (inv_le_inv₀ (add_pos hΓ (layer_root_pos hΓ))
    (div_pos hr₀ hΓ₁)).2 hd

private theorem layer_scaled_reciprocal_mem (hΓ : 0 < Γ) :
    Γ * (Γ + layerRoot Γ r)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hu := layer_root_pos (r := r) hΓ
  rw [← div_eq_mul_inv]
  exact ⟨(div_pos hΓ (add_pos hΓ hu)).le,
    (div_le_one (add_pos hΓ hu)).2 (le_add_of_nonneg_right hu.le)⟩

/-- The layer root grows without bound at the outward end. -/
theorem tendsto_layer_root_atTop (hΓ : 0 < Γ) : Tendsto (layerRoot Γ) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id.atTop_div_const (add_pos zero_lt_one hΓ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (layer_root_right_bounds hΓ hx).1

/-- The outward root is asymptotic to the radius. -/
theorem tendsto_layer_root_div_atTop (hΓ : 0 < Γ) :
    Tendsto (fun x ↦ layerRoot Γ x / x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog' : Tendsto (fun x ↦ Γ * Real.log x / x) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlog.const_mul Γ
  have hdef : Tendsto (fun x ↦ (x - layerRoot Γ x) / x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hlog'
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (layer_root_right_defect hΓ hx).1 (zero_lt_one.trans_le hx).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (layer_root_right_defect hΓ hx).2
        (zero_lt_one.trans_le hx).le
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdef
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  field_simp [(zero_lt_one.trans_le hx).ne']
  ring

/-- The outward defect minus its leading logarithm tends to zero. -/
theorem tendsto_layer_defect_sub_log_atTop (hΓ : 0 < Γ) :
    Tendsto (fun x ↦ x - layerRoot Γ x - Γ * Real.log x) atTop (𝓝 0) := by
  have hlim := ((Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_layer_root_div_atTop hΓ)).const_mul Γ
  rw [Real.log_one, mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  change Γ * Real.log (layerRoot Γ x / x) = _
  rw [Real.log_div (layer_root_pos hΓ).ne' (zero_lt_one.trans_le hx).ne']
  have he := layer_root_add_mul_log (r := x) hΓ
  linarith [mul_sub Γ (Real.log (layerRoot Γ x)) (Real.log x)]

private noncomputable def layerRecip (γ x : ℝ) : ℝ := (γ + layerRoot γ x)⁻¹

private noncomputable def layerLogRecip (γ x : ℝ) : ℝ :=
  layerRecip γ x * Real.log (layerRoot γ x)

private noncomputable def layerRecipRate (γ x : ℝ) : ℝ :=
  (0 - layerRecip γ x) + (1 - γ * layerRecip γ x) * layerLogRecip γ x

private theorem hasDerivAt_layer_log_coeff (hΓ : 0 < Γ) :
    HasDerivAt (fun γ ↦ Real.log (layerRoot γ r)) (-layerLogRecip Γ r) Γ := by
  have hu := layer_root_pos (r := r) hΓ
  have hd := add_pos hΓ hu
  apply ((hasDerivAt_layer_root_coeff (r := r) hΓ).log hu.ne').congr_deriv
  unfold layerLogRecip layerRecip
  field_simp [hu.ne', hd.ne']

private theorem hasDerivAt_layer_recip_coeff (hΓ : 0 < Γ) :
    HasDerivAt (fun γ ↦ layerRecip γ r) (layerRecip Γ r * layerRecipRate Γ r) Γ := by
  have hd := (add_pos hΓ (layer_root_pos (r := r) hΓ)).ne'
  apply (((hasDerivAt_id' Γ).add (hasDerivAt_layer_root_coeff (r := r) hΓ)).inv hd).congr_deriv
  unfold layerRecipRate layerLogRecip layerRecip
  simp only [Pi.add_apply]
  field_simp [hd]
  ring

private theorem hasDerivAt_layer_logRecip_coeff (hΓ : 0 < Γ) :
    HasDerivAt (fun γ ↦ layerLogRecip γ r)
      (layerLogRecip Γ r * layerRecipRate Γ r - layerRecip Γ r * layerLogRecip Γ r) Γ := by
  apply ((hasDerivAt_layer_recip_coeff (r := r) hΓ).mul
    (hasDerivAt_layer_log_coeff (r := r) hΓ)).congr_deriv
  unfold layerLogRecip
  ring

/-- Polynomials in the coefficient, reciprocal, and logarithm times reciprocal. -/
private inductive LayerCoeffExpr : (ℝ → ℝ → ℝ) → Prop
  | const (c : ℝ) : LayerCoeffExpr (fun _ _ ↦ c)
  | coeff : LayerCoeffExpr (fun γ _ ↦ γ)
  | recip : LayerCoeffExpr layerRecip
  | logRecip : LayerCoeffExpr layerLogRecip
  | add {f g} : LayerCoeffExpr f → LayerCoeffExpr g → LayerCoeffExpr (fun γ x ↦ f γ x + g γ x)
  | sub {f g} : LayerCoeffExpr f → LayerCoeffExpr g → LayerCoeffExpr (fun γ x ↦ f γ x - g γ x)
  | mul {f g} : LayerCoeffExpr f → LayerCoeffExpr g → LayerCoeffExpr (fun γ x ↦ f γ x * g γ x)

private theorem layerRecipRate_expr : LayerCoeffExpr layerRecipRate :=
  .add (.sub (.const 0) .recip) (.mul (.sub (.const 1) (.mul .coeff .recip)) .logRecip)

private theorem LayerCoeffExpr.pow {f} (hf : LayerCoeffExpr f) (n : ℕ) :
    LayerCoeffExpr (fun γ x ↦ (f γ x)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const 1
  | succ n ih =>
    simp only [pow_succ]
    exact .mul ih hf

private theorem LayerCoeffExpr.eval {f} (hf : LayerCoeffExpr f) (p : ℝ[X]) :
    LayerCoeffExpr (fun γ x ↦ p.eval (f γ x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact .add hp hq
  | monomial n a =>
    simp only [eval_monomial]
    exact .mul (.const a) (hf.pow n)

private theorem LayerCoeffExpr.deriv_coeff {f} (hf : LayerCoeffExpr f) :
    ∃ g, LayerCoeffExpr g ∧ ∀ γ x, 0 < γ → HasDerivAt (fun t ↦ f t x) (g γ x) γ := by
  induction hf with
  | const c => exact ⟨_, .const 0, fun γ _ _ ↦ hasDerivAt_const γ c⟩
  | coeff => exact ⟨_, .const 1, fun γ _ _ ↦ hasDerivAt_id' γ⟩
  | recip =>
    exact ⟨_, .mul .recip layerRecipRate_expr, fun _ _ hγ ↦ hasDerivAt_layer_recip_coeff hγ⟩
  | logRecip =>
    exact ⟨_, .sub (.mul .logRecip layerRecipRate_expr) (.mul .recip .logRecip),
      fun _ _ hγ ↦ hasDerivAt_layer_logRecip_coeff hγ⟩
  | add _ _ hf hg =>
    obtain ⟨_, hf', hdf⟩ := hf
    obtain ⟨_, hg', hdg⟩ := hg
    exact ⟨_, .add hf' hg', fun γ x hγ ↦ (hdf γ x hγ).add (hdg γ x hγ)⟩
  | sub _ _ hf hg =>
    obtain ⟨_, hf', hdf⟩ := hf
    obtain ⟨_, hg', hdg⟩ := hg
    exact ⟨_, .sub hf' hg', fun γ x hγ ↦ (hdf γ x hγ).sub (hdg γ x hγ)⟩
  | mul hf hg ihf ihg =>
    obtain ⟨_, hf', hdf⟩ := ihf
    obtain ⟨_, hg', hdg⟩ := ihg
    exact ⟨_, .add (.mul hf' hg) (.mul hf hg'), fun γ x hγ ↦ (hdf γ x hγ).mul (hdg γ x hγ)⟩

private theorem abs_layerLogRecip_le_one (hΓ : 0 < Γ) (hr : 1 ≤ r) :
    |layerLogRecip Γ r| ≤ 1 := by
  have hpos := layer_root_pos (r := r) hΓ
  have hu : 1 ≤ layerRoot Γ r := by
    by_contra! h
    have hlog := mul_nonpos_of_nonneg_of_nonpos hΓ.le (Real.log_nonpos hpos.le h.le)
    linarith [layer_root_add_mul_log (r := r) hΓ]
  have hden := add_pos hΓ hpos
  unfold layerLogRecip layerRecip
  rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hden).le (Real.log_nonneg hu)), mul_comm,
    ← div_eq_mul_inv, div_le_one hden]
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

private theorem LayerCoeffExpr.bounded {f} (hf : LayerCoeffExpr f) (Γmax : ℝ) :
    ∃ B ≥ 0, ∀ γ x, 0 < γ → γ ≤ Γmax → 1 ≤ x → |f γ x| ≤ B := by
  induction hf with
  | const c => exact ⟨|c|, abs_nonneg _, fun _ _ _ _ _ ↦ le_rfl⟩
  | coeff => exact ⟨max 0 Γmax, le_max_left _ _, fun γ _ hγ hle _ ↦
      (abs_of_pos hγ).trans_le (hle.trans (le_max_right 0 Γmax))⟩
  | recip =>
    refine ⟨1 + max 0 Γmax, by positivity, fun γ x hγ hle hx ↦ ?_⟩
    rw [layerRecip, abs_of_pos (inv_pos.mpr (add_pos hγ (layer_root_pos hγ)))]
    exact (layer_reciprocal_le hγ hx).trans ((div_le_self (by positivity) hx).trans
      (add_le_add_right (hle.trans (le_max_right 0 Γmax)) 1))
  | logRecip => exact ⟨1, zero_le_one, fun _ _ hγ _ hx ↦ abs_layerLogRecip_le_one hγ hx⟩
  | add _ _ hf hg =>
    obtain ⟨B, hB, hb⟩ := hf
    obtain ⟨D, hD, hd⟩ := hg
    exact ⟨B + D, add_nonneg hB hD, fun γ x hγ hle hx ↦ (abs_add_le _ _).trans
      (add_le_add (hb γ x hγ hle hx) (hd γ x hγ hle hx))⟩
  | sub _ _ hf hg =>
    obtain ⟨B, hB, hb⟩ := hf
    obtain ⟨D, hD, hd⟩ := hg
    exact ⟨B + D, add_nonneg hB hD, fun γ x hγ hle hx ↦ (abs_sub _ _).trans
      (add_le_add (hb γ x hγ hle hx) (hd γ x hγ hle hx))⟩
  | mul _ _ hf hg =>
    obtain ⟨B, hB, hb⟩ := hf
    obtain ⟨D, hD, hd⟩ := hg
    refine ⟨B * D, mul_nonneg hB hD, fun γ x hγ hle hx ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hb γ x hγ hle hx) (hd γ x hγ hle hx) (abs_nonneg _) hB

private theorem iteratedDeriv_layer_defect_coeff_factor (m n : ℕ) :
    ∃ f, LayerCoeffExpr f ∧ ∀ γ x, 0 < γ →
      iteratedDeriv m (fun t ↦ iteratedDeriv (n + 1) (fun y ↦ y - layerRoot t y) x) γ =
        (layerRecip γ x)^(n + 1) * f γ x := by
  induction m with
  | zero =>
    refine ⟨_, .mul .coeff ((LayerCoeffExpr.mul .coeff .recip).eval (layerRightJetPoly n)),
      fun γ x hγ ↦ ?_⟩
    rw [iteratedDeriv_zero, iteratedDeriv_layer_defect_eq hγ]
    unfold layerRecip
    ring
  | succ m ih =>
    obtain ⟨f, hf, heq⟩ := ih
    obtain ⟨g, hg, hdg⟩ := hf.deriv_coeff
    refine ⟨_, .add (.mul (.mul (.const ((n : ℝ) + 1)) layerRecipRate_expr) hf) hg,
      fun γ x hγ ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hz := hasDerivAt_layer_recip_coeff (r := x) hγ
    have hd := (hz.pow (n + 1)).mul (hdg γ x hγ)
    have hd' := hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hγ] with t ht
      exact heq t x ht)
    refine hd'.deriv.trans ?_
    simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, show n + 1 - 1 = n by omega, pow_succ]
    ring

/-- Arbitrarily many coefficient derivatives preserve the uniform decay of each
positive radial order. The logarithm from implicit differentiation is paired
with a reciprocal, so the estimate requires no logarithmic loss. -/
theorem abs_iteratedDeriv_layer_defect_coeff_le_pow (m n : ℕ) {Γmax : ℝ}
    (hmax : 0 < Γmax) :
    ∃ C > 0, ∀ ⦃γ x : ℝ⦄, 0 < γ → γ ≤ Γmax → 1 ≤ x →
      |iteratedDeriv m (fun t ↦ iteratedDeriv (n + 1) (fun y ↦ y - layerRoot t y) x) γ|
        ≤ C / x^(n + 1) := by
  obtain ⟨f, hf, heq⟩ := iteratedDeriv_layer_defect_coeff_factor m n
  obtain ⟨B, _, hb⟩ := hf.bounded Γmax
  have hB : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(1 + Γmax)^(n + 1) * max 1 B, by positivity, fun γ x hγ hle hx ↦ ?_⟩
  have hz : 0 ≤ layerRecip γ x := (inv_pos.mpr (add_pos hγ (layer_root_pos hγ))).le
  have hrec : layerRecip γ x ≤ (1 + Γmax) / x :=
    (layer_reciprocal_le hγ hx).trans (div_le_div_of_nonneg_right
      (add_le_add_right hle 1) (zero_lt_one.trans_le hx).le)
  rw [heq γ x hγ, abs_mul, abs_of_nonneg (pow_nonneg hz _)]
  calc
    _ ≤ ((1 + Γmax) / x)^(n + 1) * max 1 B :=
      mul_le_mul (pow_le_pow_left₀ hz hrec _) ((hb γ x hγ hle hx).trans (le_max_right _ _))
        (abs_nonneg _) (pow_nonneg (hz.trans hrec) _)
    _ = _ := by rw [div_pow]; ring

/-- The order `n + 1` radial defect derivative is uniformly bounded by
a constant times `r⁻¹` to the power `n + 1`. -/
theorem abs_iteratedDeriv_layer_defect_le_pow (n : ℕ) {Γmax : ℝ} (hmax : 0 < Γmax) :
    ∃ C > 0, ∀ ⦃γ x : ℝ⦄, 0 < γ → γ ≤ Γmax → 1 ≤ x →
      |iteratedDeriv (n + 1) (fun t ↦ t - layerRoot γ t) x| ≤ C / x^(n + 1) := by
  simpa only [iteratedDeriv_zero] using abs_iteratedDeriv_layer_defect_coeff_le_pow 0 n hmax

/-- At each positive radial order, all mixed coefficient derivatives satisfy the
uniform inverse-linear estimate on radii at least one. -/
theorem abs_iteratedDeriv_layer_defect_coeff_le (m j : ℕ) (hj : 1 ≤ j) {Γmax : ℝ}
    (hmax : 0 < Γmax) :
    ∃ C > 0, ∀ ⦃γ x : ℝ⦄, 0 < γ → γ ≤ Γmax → 1 ≤ x →
      |iteratedDeriv m (fun t ↦ iteratedDeriv j (fun y ↦ y - layerRoot t y) x) γ| ≤ C / x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_layer_defect_coeff_le_pow m n hmax
  refine ⟨C, hC, fun γ x hγ hγmax hx ↦ ?_⟩
  rw [Nat.add_comm 1 n]
  refine (hbound hγ hγmax hx).trans
    (div_le_div_of_nonneg_left hC.le (zero_lt_one.trans_le hx) ?_)
  simpa only [pow_one] using
    (pow_le_pow_right₀ hx (show 1 ≤ n + 1 by omega))

/-- Every positive radial order satisfies the uniform inverse-linear estimate (4.12), including the
endpoint radius one. -/
theorem abs_iteratedDeriv_layer_defect_le (j : ℕ) (hj : 1 ≤ j) {Γmax : ℝ}
    (hmax : 0 < Γmax) :
    ∃ C > 0, ∀ ⦃γ x : ℝ⦄, 0 < γ → γ ≤ Γmax → 1 ≤ x →
      |iteratedDeriv j (fun t ↦ t - layerRoot γ t) x| ≤ C / x := by
  simpa only [iteratedDeriv_zero] using abs_iteratedDeriv_layer_defect_coeff_le 0 j hj hmax

/-- All mixed defect derivatives with at least one radial differentiation tend
to zero at the outward end. -/
theorem tendsto_iteratedDeriv_layer_defect_coeff_atTop (hΓ : 0 < Γ) (m j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun x ↦ iteratedDeriv m
      (fun t ↦ iteratedDeriv j (fun y ↦ y - layerRoot t y) x) Γ) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := abs_iteratedDeriv_layer_defect_coeff_le m j hj hΓ
  have hlim : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs] using hC hΓ le_rfl hx

/-- Every positive radial derivative of the outward defect tends to zero. -/
theorem tendsto_iteratedDeriv_layer_defect_atTop (hΓ : 0 < Γ) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (iteratedDeriv j (fun x ↦ x - layerRoot Γ x)) atTop (𝓝 0) := by
  simpa only [iteratedDeriv_zero] using tendsto_iteratedDeriv_layer_defect_coeff_atTop hΓ 0 j hj

/-- The outward radial slope of the root tends to one. -/
theorem tendsto_deriv_layer_root_atTop (hΓ : 0 < Γ) :
    Tendsto (deriv (layerRoot Γ)) atTop (𝓝 1) := by
  have hd := tendsto_iteratedDeriv_layer_defect_atTop hΓ 1 le_rfl
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  rw [sub_zero] at hlim
  apply hlim.congr
  intro x
  change 1 - iteratedDeriv 1 (fun y ↦ y - layerRoot Γ y) x = _
  rw [iteratedDeriv_one]
  change 1 - deriv ((fun y : ℝ ↦ y) - layerRoot Γ) x = _
  rw [((hasDerivAt_id' x).sub (hasDerivAt_layer_root hΓ)).deriv, deriv_layer_root hΓ]
  exact sub_sub_cancel _ _

end NLW

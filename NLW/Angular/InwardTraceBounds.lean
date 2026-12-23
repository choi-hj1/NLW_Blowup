module

public import NLW.Angular.InitialProfile
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import NLW.Angular.IncidentTrace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Trace bounds for the truncated inward velocity

The real profiles have independent slow radial and fast axial arguments, with
spatial and torus arguments fixed. The radial background is kept separate so
that the same estimates apply after replacing its polynomial by the exact
radial background. All coefficient bounds are taken before axial composition.
-/

public section

open scoped BigOperators ContDiff Topology

namespace NLW

/-- Real profile evaluation along the physical radial line at fixed spatial and torus arguments. -/
@[expose] noncomputable def inwardTraceEval (ε : ℝ) (f : ℝ × ℝ → ℝ) (κ : ℝ) : ℝ :=
  f (κ, ε⁻¹ * (κ - 1))

/-- Evaluate a Fourier potential coefficient as a real function of the independent
radial variables at fixed spatial and torus arguments, adding the slow background. -/
@[expose] noncomputable def inwardTraceRealCoeff {a : ℝ} (d : ℕ) (F : SlowProfile a)
    (H : ℝ → ℝ) (y θ : ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  H p.1 + (latticeReconstruct d (F.representative (p.1, y)) θ p.2).re

/-- On the slab the real coefficient uses the bundled Fourier coefficients. -/
theorem inwardTraceRealCoeff_apply {a κ : ℝ} (hκ : a ≤ κ) (d : ℕ) (F : SlowProfile a)
    (H : ℝ → ℝ) (y θ : ℝ × ℝ) (x : ℝ) :
    inwardTraceRealCoeff d F H y θ (κ, x) =
      H κ + (latticeReconstruct d (F ⟨(κ, y), hκ, Set.mem_univ _⟩) θ x).re := by
  unfold inwardTraceRealCoeff
  rw [show F.representative (κ, y) = F ⟨(κ, y), hκ, Set.mem_univ _⟩ from
    funext (F.representative_apply ⟨(κ, y), hκ, Set.mem_univ _⟩)]

/-- Twice the fast axial derivative of a potential coefficient. -/
@[expose] noncomputable def inwardTraceFast (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * fderiv ℝ f p (0, 1)

/-- Twice the slow radial derivative of a potential coefficient, holding the axial variable fixed. -/
@[expose] noncomputable def inwardTraceSlow (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * fderiv ℝ f p (1, 0)

/-- The real truncated inward potential, retaining the coefficients of orders two through (M+3). -/
@[expose] noncomputable def inwardTracePotential (M : ℕ) (ε : ℝ) (Gb : ℝ → ℝ)
    (P : ℕ → ℝ × ℝ → ℝ) (κ : ℝ) : ℝ :=
  Gb κ + ∑ j ∈ Finset.range (M + 2), ε ^ (j + 2) * inwardTraceEval ε (P j) κ

/-- The actual velocity obtained by differentiating the truncated potential after composition. -/
@[expose] noncomputable def inwardTraceVelocity (M : ℕ) (ε : ℝ) (Gb : ℝ → ℝ)
    (P : ℕ → ℝ × ℝ → ℝ) (κ : ℝ) : ℝ :=
  2 * deriv (inwardTracePotential M ε Gb P) κ

/-- The actual velocity is local in the evaluated potential, so local smooth
extensions that agree after evaluation give the same velocity and radial jets. -/
theorem inwardTraceVelocity_eventuallyEq {M : ℕ} {ε κ : ℝ}
    {Gb Gb' : ℝ → ℝ} {P P' : ℕ → ℝ × ℝ → ℝ}
    (hb : Gb =ᶠ[𝓝 κ] Gb')
    (hP : ∀ j < M + 2, inwardTraceEval ε (P j) =ᶠ[𝓝 κ] inwardTraceEval ε (P' j)) :
    inwardTraceVelocity M ε Gb P =ᶠ[𝓝 κ] inwardTraceVelocity M ε Gb' P' := by
  have hc := (Finset.eventually_all (Finset.range (M + 2))).2
    (fun j hj ↦ hP j (Finset.mem_range.mp hj))
  have he : inwardTracePotential M ε Gb P =ᶠ[𝓝 κ] inwardTracePotential M ε Gb' P' :=
    (hb.and hc).mono fun t ht ↦ by
      unfold inwardTracePotential
      rw [ht.1]
      exact congrArg (Gb' t + ·) (Finset.sum_congr rfl fun j hj ↦
        congrArg (ε ^ (j + 2) * ·) (ht.2 j hj))
  exact he.deriv.mono fun t ht ↦ congrArg (2 * ·) ht

/-- The chain rule on the physical radial line gives the total radial derivative. -/
theorem deriv_inwardTraceEval {ε κ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (κ, ε⁻¹ * (κ - 1))) :
    deriv (inwardTraceEval ε f) κ =
      fderiv ℝ f (κ, ε⁻¹ * (κ - 1)) (1, 0) +
        ε⁻¹ * fderiv ℝ f (κ, ε⁻¹ * (κ - 1)) (0, 1) := by
  have hline : HasFDerivAt (fun t : ℝ ↦ (t, ε⁻¹ * (t - 1))) _ κ :=
    (hasDerivAt_id' (x := κ)).prodMk
    (((hasDerivAt_id' (x := κ)).sub_const 1).const_mul ε⁻¹)
  have hc := hf.hasFDerivAt.comp_hasDerivAt κ hline.hasDerivAt
  have hv : ((1, ε⁻¹) : ℝ × ℝ) = (1, 0) + ε⁻¹ • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  unfold inwardTraceEval
  rw [show deriv (fun t ↦ f (t, ε⁻¹ * (t - 1))) κ =
    fderiv ℝ f (κ, ε⁻¹ * (κ - 1)) (1, ε⁻¹) by
      simpa only [Function.comp_def, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply_one, mul_one] using hc.deriv, hv,
    map_add, map_smul, smul_eq_mul]

private theorem contDiff_inwardTraceEval {n : ℕ∞ω} {f : ℝ × ℝ → ℝ}
    (ε : ℝ) (hf : ContDiff ℝ n f) : ContDiff ℝ n (inwardTraceEval ε f) :=
  hf.comp (contDiff_id.prodMk (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem contDiff_traceCoeff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) (v : ℝ × ℝ) :
    ContDiff ℝ 2 (fun p ↦ 2 * fderiv ℝ f p v) :=
  contDiff_const.mul ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)

private theorem trace_point_eq {ε κ : ℝ} :
    ((κ, ε⁻¹ * (κ - 1)) : ℝ × ℝ) = (κ - 1) • ((1, ε⁻¹) : ℝ × ℝ) + (1, 0) := by
  ext <;> simp [mul_comm]

/-- A radial derivative of order (r) after composition costs at most `ε⁻¹ ^ r`
in terms of the (r)-th Fréchet derivative before composition. -/
theorem abs_iteratedDeriv_inwardTraceEval_le {ε κ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {r : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (r : ℕ∞ω) f) :
    |iteratedDeriv r (inwardTraceEval ε f) κ| ≤
      ‖iteratedFDeriv ℝ r f (κ, ε⁻¹ * (κ - 1))‖ * ε⁻¹ ^ r := by
  let L : ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prod (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hL (t : ℝ) : L t = (t, ε⁻¹ * t) := by
    simp [L]
  have he : inwardTraceEval ε f = fun t ↦ ((fun p ↦ f (p + (1, 0))) ∘ L) (t - 1) := by
    funext t
    simp only [inwardTraceEval, Function.comp_apply, hL]
    rw [trace_point_eq]
    congr 1
    ext <;> simp [mul_comm]
  rw [he, iteratedDeriv_comp_sub_const]
  dsimp only
  have hf' : ContDiff ℝ (r : ℕ∞ω) (fun p ↦ f (p + (1, 0))) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hf' _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  have hv : ‖L (1 : ℝ)‖ ≤ ε⁻¹ := by
    rw [hL, mul_one, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_of_pos (inv_pos.mpr hε), max_eq_right ((one_le_inv₀ hε).2 hε₁)]
  have hp : L (κ - 1) + (1, 0) = (κ, ε⁻¹ * (κ - 1)) := by
    rw [hL]
    ext <;> simp
  rw [hp, ← Real.norm_eq_abs]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ r f (κ, ε⁻¹ * (κ - 1))).le_opNorm_mul_prod_of_le
      (m := fun _ ↦ L 1) (b := fun _ ↦ ε⁻¹) (fun _ ↦ hv)

/-- The net epsilon exponent of a coefficient of order `n` growing as `D₁ ^ m`. -/
theorem inward_trace_power_mul_scale_eq {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    ε ^ n * (ε ^ (-1 / 128 : ℝ)) ^ m = ε ^ ((n : ℝ) - (m : ℝ) / 128) := by
  rw [← Real.rpow_natCast ε n, ← Real.rpow_natCast (ε ^ (-1 / 128 : ℝ)) m,
    ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
  congr 1
  ring

/-- The scale (D_1=ε^{-1/128}), the square of `d₁` in Section 3.3, leaves at least two powers of
epsilon whenever the coefficient's growth exponent is at most (128(n-2)). -/
theorem inward_trace_power_mul_scale_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {n m : ℕ} (hm : (m : ℝ) ≤ 128 * ((n : ℝ) - 2)) :
    ε ^ n * (ε ^ (-1 / 128 : ℝ)) ^ m ≤ ε ^ (2 : ℕ) := by
  rw [inward_trace_power_mul_scale_eq hε, ← Real.rpow_natCast ε 2]
  apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
  push_cast
  linarith only [hm]

private theorem weighted_trace_jet_le {ε κ w B C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {r : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (r : ℕ∞ω) f) (hw : 0 ≤ w)
    (hB : ‖iteratedFDeriv ℝ r f (κ, ε⁻¹ * (κ - 1))‖ ≤ B)
    (hC : w * B ≤ C) :
    |iteratedDeriv r (fun t ↦ w * inwardTraceEval ε f t) κ| ≤ C * ε⁻¹ ^ r := by
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ w * (B * ε⁻¹ ^ r) := mul_le_mul_of_nonneg_left
      ((abs_iteratedDeriv_inwardTraceEval_le hε hε₁ hf).trans
        (mul_le_mul_of_nonneg_right hB (by positivity))) hw
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC (by positivity)

private theorem weighted_sum_trace_jet_le {ε κ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {r : ℕ} {s : Finset ℕ} {w B C : ℕ → ℝ} {f : ℕ → ℝ × ℝ → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ (r : ℕ∞ω) (f j)) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hB : ∀ j ∈ s, ‖iteratedFDeriv ℝ r (f j) (κ, ε⁻¹ * (κ - 1))‖ ≤ B j)
    (hC : ∀ j ∈ s, w j * B j ≤ C j * ε ^ 2) :
    |iteratedDeriv r (fun t ↦ ∑ j ∈ s, w j * inwardTraceEval ε (f j) t) κ| ≤
      (∑ j ∈ s, C j) * ε ^ 2 * ε⁻¹ ^ r := by
  rw [iteratedDeriv_fun_sum (fun j hj ↦
    (contDiff_const.mul (contDiff_inwardTraceEval ε (hf j hj))).contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦
    weighted_trace_jet_le hε hε₁ (hf j hj) (hw j hj) (hB j hj) (hC j hj)

private theorem trace_weighted_term {ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C) {n m : ℕ} (hm : (m : ℝ) ≤ 128 * ((n : ℝ) - 2)) :
    ε ^ n * (C * (ε ^ (-1 / 128 : ℝ)) ^ m) ≤ C * ε ^ (2 : ℕ) := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (inward_trace_power_mul_scale_le hε hε₁ hm) hC

/-- The order-two coefficient and both higher-order sums of the actual velocity.
The slow sum includes the derivative of the highest retained potential coefficient. -/
@[expose] noncomputable def inwardTraceCorrection (M : ℕ) (ε : ℝ)
    (P : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ε ^ 2 * (inwardTraceFast (P 1) p + inwardTraceSlow (P 0) p) +
    (∑ j ∈ Finset.range M, ε ^ (j + 3) * inwardTraceFast (P (j + 2)) p) +
    ∑ j ∈ Finset.range (M + 1), ε ^ (j + 3) * inwardTraceSlow (P (j + 1)) p

/-- The actual derivative groups into the radial velocity, the incident term,
and the correction of order two and higher. -/
theorem inwardTraceVelocity_eq {M : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {Gb : ℝ → ℝ} {P : ℕ → ℝ × ℝ → ℝ}
    (hGb : Differentiable ℝ Gb) (hP : ∀ j, Differentiable ℝ (P j)) (κ : ℝ) :
    inwardTraceVelocity M ε Gb P κ = 2 * deriv Gb κ +
      ε * inwardTraceEval ε (inwardTraceFast (P 0)) κ +
      inwardTraceEval ε (inwardTraceCorrection M ε P) κ := by
  let p : ℝ × ℝ := (κ, ε⁻¹ * (κ - 1))
  have hterm (j : ℕ) :
      HasDerivAt (fun t ↦ ε ^ (j + 2) * inwardTraceEval ε (P j) t)
        (ε ^ (j + 2) * (fderiv ℝ (P j) p (1, 0) + ε⁻¹ * fderiv ℝ (P j) p (0, 1))) κ := by
    have hd : DifferentiableAt ℝ (inwardTraceEval ε (P j)) κ := by
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, ε⁻¹ * (t - 1))) κ :=
        differentiable_id.differentiableAt.prodMk
          ((differentiable_id.differentiableAt.sub_const 1).const_mul _)
      exact (hP j p).comp κ hline
    exact ((deriv_inwardTraceEval (hP j p)) ▸ hd.hasDerivAt).const_mul _
  have hsum := HasDerivAt.fun_sum (u := Finset.range (M + 2)) (fun j _ ↦ hterm j)
  unfold inwardTraceVelocity
  have htotal :
      HasDerivAt (inwardTracePotential M ε Gb P) (deriv Gb κ +
        ∑ j ∈ Finset.range (M + 2), ε ^ (j + 2) *
          (fderiv ℝ (P j) p (1, 0) + ε⁻¹ * fderiv ℝ (P j) p (0, 1))) κ :=
    (hGb κ).hasDerivAt.add hsum
  rw [htotal.deriv, mul_add, Finset.mul_sum]
  have hsplit (j : ℕ) :
      2 * (ε ^ (j + 2) * (fderiv ℝ (P j) p (1, 0) + ε⁻¹ * fderiv ℝ (P j) p (0, 1))) =
      ε ^ (j + 1) * inwardTraceFast (P j) p + ε ^ (j + 2) * inwardTraceSlow (P j) p := by
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    unfold inwardTraceFast inwardTraceSlow
    field_simp
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  change _ = 2 * deriv Gb κ + ε * inwardTraceFast (P 0) p + inwardTraceCorrection M ε P p
  rw [Finset.sum_range_succ' (fun j ↦ ε ^ (j + 1) * inwardTraceFast (P j) p) (M + 1),
    Finset.sum_range_succ' (fun j ↦ ε ^ (j + 1 + 1) * inwardTraceFast (P (j + 1)) p) M,
    Finset.sum_range_succ' (fun j ↦ ε ^ (j + 2) * inwardTraceSlow (P j) p) (M + 1)]
  unfold inwardTraceCorrection
  simp only [Nat.zero_add, pow_one, Nat.reduceAdd]
  ring

private theorem contDiff_inwardTraceCorrection {M : ℕ} {ε : ℝ}
    {P : ℕ → ℝ × ℝ → ℝ} (hP : ∀ j, ContDiff ℝ 3 (P j)) :
    ContDiff ℝ 2 (inwardTraceCorrection M ε P) := by
  unfold inwardTraceCorrection inwardTraceFast inwardTraceSlow
  exact ((contDiff_const.mul ((contDiff_traceCoeff (hP 1) _).add
    (contDiff_traceCoeff (hP 0) _))).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_traceCoeff (hP (j + 2)) _))).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_traceCoeff (hP (j + 1)) _))

/-- The evaluated correction and its first two total derivatives are bounded
by the second-coefficient and higher-coefficient budgets times `ε² ε⁻ʳ`.
The bounds on the input coefficients are in the independent slow and fast variables. -/
theorem abs_iteratedDeriv_inwardTraceCorrection_le
    {M r : ℕ} (hr : r ≤ 2) {ε κ C₂ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {P : ℕ → ℝ × ℝ → ℝ} (hP : ∀ j, ContDiff ℝ 3 (P j))
    {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (h₂ : ‖iteratedFDeriv ℝ r (inwardTraceFast (P 1) + inwardTraceSlow (P 0))
      (κ, ε⁻¹ * (κ - 1))‖ ≤ C₂)
    (hfast : ∀ j < M, ‖iteratedFDeriv ℝ r (inwardTraceFast (P (j + 2)))
      (κ, ε⁻¹ * (κ - 1))‖ ≤ A j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 2)))
    (hslow : ∀ j < M + 1, ‖iteratedFDeriv ℝ r (inwardTraceSlow (P (j + 1)))
      (κ, ε⁻¹ * (κ - 1))‖ ≤ B j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 1) + 2)) :
    |iteratedDeriv r (inwardTraceEval ε (inwardTraceCorrection M ε P)) κ| ≤
      (C₂ + (∑ j ∈ Finset.range M, A j) + ∑ j ∈ Finset.range (M + 1), B j) *
        ε ^ 2 * ε⁻¹ ^ r := by
  have hr' : (r : ℕ∞ω) ≤ 2 := by exact_mod_cast hr
  have hfa (j : ℕ) : ContDiff ℝ (r : ℕ∞ω) (inwardTraceFast (P j)) :=
    (contDiff_traceCoeff (hP j) _).of_le hr'
  have hsl (j : ℕ) : ContDiff ℝ (r : ℕ∞ω) (inwardTraceSlow (P j)) :=
    (contDiff_traceCoeff (hP j) _).of_le hr'
  let f₂ := fun t ↦ ε ^ 2 *
    inwardTraceEval ε (inwardTraceFast (P 1) + inwardTraceSlow (P 0)) t
  let fs := fun t ↦ ∑ j ∈ Finset.range M, ε ^ (j + 3) *
    inwardTraceEval ε (inwardTraceFast (P (j + 2))) t
  let ss := fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (j + 3) *
    inwardTraceEval ε (inwardTraceSlow (P (j + 1))) t
  have hf₂ : ContDiff ℝ (r : ℕ∞ω) f₂ :=
    contDiff_const.mul (contDiff_inwardTraceEval ε ((hfa 1).add (hsl 0)))
  have hfs : ContDiff ℝ (r : ℕ∞ω) fs :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_inwardTraceEval ε (hfa _))
  have hss : ContDiff ℝ (r : ℕ∞ω) ss :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_inwardTraceEval ε (hsl _))
  change |iteratedDeriv r (fun t ↦ f₂ t + fs t + ss t) κ| ≤ _
  rw [iteratedDeriv_fun_add (hf₂.add hfs).contDiffAt hss.contDiffAt,
    iteratedDeriv_fun_add hf₂.contDiffAt hfs.contDiffAt]
  have h₂' : |iteratedDeriv r f₂ κ| ≤ C₂ * ε ^ 2 * ε⁻¹ ^ r :=
    weighted_trace_jet_le hε hε₁ ((hfa 1).add (hsl 0)) (by positivity) h₂ (le_of_eq (mul_comm _ _))
  have hf' : |iteratedDeriv r fs κ| ≤ (∑ j ∈ Finset.range M, A j) * ε ^ 2 * ε⁻¹ ^ r :=
    weighted_sum_trace_jet_le hε hε₁ (fun j _ ↦ hfa _) (fun _ _ ↦ by positivity)
      (fun j hj ↦ hfast j (Finset.mem_range.mp hj)) (fun j _ ↦ by
        refine trace_weighted_term hε hε₁ (hA j) ?_
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hs' : |iteratedDeriv r ss κ| ≤ (∑ j ∈ Finset.range (M + 1), B j) * ε ^ 2 * ε⁻¹ ^ r :=
    weighted_sum_trace_jet_le hε hε₁ (fun j _ ↦ hsl _) (fun _ _ ↦ by positivity)
      (fun j hj ↦ hslow j (Finset.mem_range.mp hj)) (fun j _ ↦ by
        refine trace_weighted_term hε hε₁ (hB j) ?_
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) j])
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₂' hf')) hs')).trans_eq (by ring)

/-- The trace estimates of Section 3.5 for a finite potential with an exact radial background. The
second bound on radial derivatives applies at every point of the set where the coefficient estimates
hold. The leading trace and phase derivative are those of twice the axial derivative of the leading
potential. -/
theorem inward_trace_velocity_bounds
    {M : ℕ} {ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    {S : Set ℝ} (hS : (1 : ℝ) ∈ S) {Gb : ℝ → ℝ} (hGb : ContDiff ℝ 3 Gb)
    {P : ℕ → ℝ × ℝ → ℝ} (hP : ∀ j, ContDiff ℝ 3 (P j))
    {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hb₀ : |2 * deriv Gb 1 - 1| ≤ C * ε ^ 2)
    (hb₁ : |deriv (fun t ↦ 2 * deriv Gb t) 1 + 1| ≤ C * ε ^ 2)
    (hb₂ : ∀ κ ∈ S, |iteratedDeriv 2 (fun t ↦ 2 * deriv Gb t) κ| ≤ C)
    (hincident : ∀ κ ∈ S, ∀ r ≤ 2, ‖iteratedFDeriv ℝ r (inwardTraceFast (P 0))
      (κ, ε⁻¹ * (κ - 1))‖ ≤ C)
    (hsecond : ∀ κ ∈ S, ∀ r ≤ 2,
      ‖iteratedFDeriv ℝ r (inwardTraceFast (P 1) + inwardTraceSlow (P 0))
        (κ, ε⁻¹ * (κ - 1))‖ ≤ C)
    (hfast : ∀ κ ∈ S, ∀ r ≤ 2, ∀ j < M, ‖iteratedFDeriv ℝ r (inwardTraceFast (P (j + 2)))
      (κ, ε⁻¹ * (κ - 1))‖ ≤ A j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 2)))
    (hslow : ∀ κ ∈ S, ∀ r ≤ 2, ∀ j < M + 1,
      ‖iteratedFDeriv ℝ r (inwardTraceSlow (P (j + 1))) (κ, ε⁻¹ * (κ - 1))‖ ≤
        B j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 1) + 2)) :
    let q := inwardTraceFast (P 0)
    let Z := fderiv ℝ q (1, 0) (0, 1)
    let V := inwardTraceVelocity M ε Gb P
    let K := 3 * C + (∑ j ∈ Finset.range M, A j) + ∑ j ∈ Finset.range (M + 1), B j
    |V 1 - (1 + ε * q (1, 0))| ≤ K * ε ^ 2 ∧
      |deriv V 1 - (-1 + Z)| ≤ K * ε ∧
      ∀ κ ∈ S, |iteratedDeriv 2 V κ| ≤ K * ε⁻¹ := by
  intro q Z V K
  let b := fun t ↦ 2 * deriv Gb t
  let H := inwardTraceEval ε (inwardTraceCorrection M ε P)
  let L := C + (∑ j ∈ Finset.range M, A j) + ∑ j ∈ Finset.range (M + 1), B j
  have hL : 0 ≤ L := add_nonneg
    (add_nonneg hC (Finset.sum_nonneg fun j _ ↦ hA j)) (Finset.sum_nonneg fun j _ ↦ hB j)
  have hK : K = 2 * C + L := by dsimp [K, L]; ring
  have hb : ContDiff ℝ 2 b := contDiff_const.mul (ContDiff.deriv' hGb)
  have hq : ContDiff ℝ 2 q := contDiff_traceCoeff (hP 0) _
  have hH : ContDiff ℝ 2 H := contDiff_inwardTraceEval ε (contDiff_inwardTraceCorrection hP)
  have hqc := contDiff_inwardTraceEval ε hq
  have hV : V = fun t ↦ b t + ε * inwardTraceEval ε q t + H t :=
    funext (inwardTraceVelocity_eq hε.ne' (hGb.differentiable (by norm_num))
      (fun j ↦ (hP j).differentiable (by norm_num)))
  have hjets (κ : ℝ) (r : ℕ) (hr : r ≤ 2) :
      iteratedDeriv r V κ = iteratedDeriv r b κ +
        ε * iteratedDeriv r (inwardTraceEval ε q) κ + iteratedDeriv r H κ := by
    have hr' : (r : ℕ∞ω) ≤ 2 := by exact_mod_cast hr
    have hb' := hb.of_le hr'
    have hq' : ContDiff ℝ (r : ℕ∞ω) (fun t ↦ ε * inwardTraceEval ε q t) :=
      contDiff_const.mul (hqc.of_le hr')
    rw [hV, iteratedDeriv_fun_add (hb'.add hq').contDiffAt (hH.of_le hr').contDiffAt,
      iteratedDeriv_fun_add hb'.contDiffAt hq'.contDiffAt]
    rw [iteratedDeriv_const_mul_field ε (inwardTraceEval ε q)]
  have hcorr (κ : ℝ) (hκ : κ ∈ S) (r : ℕ) (hr : r ≤ 2) :
      |iteratedDeriv r H κ| ≤ L * ε ^ 2 * ε⁻¹ ^ r :=
    abs_iteratedDeriv_inwardTraceCorrection_le hr hε hε₁ hP hA hB
      (hsecond κ hκ r hr) (hfast κ hκ r hr) (hslow κ hκ r hr)
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hcorr₀ : |H 1| ≤ L * ε ^ 2 := by
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hcorr 1 hS 0 (by decide)
  have hcorr₁ : |deriv H 1| ≤ L * ε := by
    have h := hcorr 1 hS 1 (by decide)
    rw [iteratedDeriv_one, pow_one, show L * ε ^ 2 * ε⁻¹ = L * ε by field_simp] at h
    exact h
  have hslowq : |fderiv ℝ q (1, 0) (1, 0)| ≤ C := by
    have h := hincident 1 hS 1 (by decide)
    simp only [sub_self, mul_zero, norm_iteratedFDeriv_one] at h
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ q (1, 0)).unit_le_opNorm (x := (1, 0)) (by simp [Prod.norm_def])).trans h
  have hlead : ε * deriv (inwardTraceEval ε q) 1 = ε * fderiv ℝ q (1, 0) (1, 0) + Z := by
    have hd := deriv_inwardTraceEval (ε := ε) (κ := 1) ((hq.differentiable (by norm_num)) _)
    simp only [sub_self, mul_zero] at hd
    rw [hd]
    dsimp [Z]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h := hjets 1 0 (by decide)
    simp only [iteratedDeriv_zero, inwardTraceEval, sub_self, mul_zero] at h
    rw [h, show b 1 + ε * q (1, 0) + H 1 - (1 + ε * q (1, 0)) =
      (b 1 - 1) + H 1 by ring]
    exact ((abs_add_le _ _).trans (add_le_add hb₀ hcorr₀)).trans (by rw [hK]; nlinarith)
  · have h := hjets 1 1 (by decide)
    simp only [iteratedDeriv_one] at h
    rw [h, hlead, show deriv b 1 + (ε * fderiv ℝ q (1, 0) (1, 0) + Z) + deriv H 1 -
      (-1 + Z) = (deriv b 1 + 1 + ε * fderiv ℝ q (1, 0) (1, 0)) + deriv H 1 by ring]
    have hm : |ε * fderiv ℝ q (1, 0) (1, 0)| ≤ C * ε := by
      rw [abs_mul, abs_of_nonneg hε.le, mul_comm C ε]
      exact mul_le_mul_of_nonneg_left hslowq hε.le
    have hb₁' := hb₁.trans (mul_le_mul_of_nonneg_left hεsq hC)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hb₁' hm)) hcorr₁)).trans_eq (by rw [hK]; ring)
  · intro κ hκ
    rw [hjets κ 2 (by decide)]
    have hqi := (abs_iteratedDeriv_inwardTraceEval_le hε hε₁ hq).trans
      (mul_le_mul_of_nonneg_right (hincident κ hκ 2 (by decide)) (by positivity))
    have hq₂ : |ε * iteratedDeriv 2 (inwardTraceEval ε q) κ| ≤ C * ε⁻¹ := by
      rw [abs_mul, abs_of_nonneg hε.le]
      refine (mul_le_mul_of_nonneg_left hqi hε.le).trans_eq ?_
      calc
        ε * (C * ε⁻¹ ^ 2) = C * ε⁻¹ * (ε * ε⁻¹) := by ring
        _ = C * ε⁻¹ := by rw [mul_inv_cancel₀ hε.ne', mul_one]
    have hH₂ : |iteratedDeriv 2 H κ| ≤ L * ε⁻¹ := by
      have hh := hcorr κ hκ 2 (by decide)
      rw [show L * ε ^ 2 * ε⁻¹ ^ 2 = L by field_simp] at hh
      exact hh.trans (le_mul_of_one_le_right hL hinv)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((hb₂ κ hκ).trans (le_mul_of_one_le_right hC hinv)) hq₂)) hH₂)).trans_eq
        (by rw [hK]; ring)

private theorem deriv_axial_slice {f : ℝ × ℝ → ℝ} {κ x : ℝ}
    (hf : DifferentiableAt ℝ f (κ, x)) :
    deriv (fun t ↦ f (κ, t)) x = fderiv ℝ f (κ, x) (0, 1) := by
  have hline : HasFDerivAt (fun t : ℝ ↦ (κ, t)) _ x :=
    (hasDerivAt_const (x := x) κ).prodMk (hasDerivAt_id' (x := x))
  have h := hf.hasFDerivAt.comp_hasDerivAt x hline.hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one] using h.deriv

/-- Real reconstruction of the leading potential at the matching slice gives the
incident field after twice the axial derivative. The slow potential adds a constant
on this axial slice. -/
theorem inwardTraceFast_one_eq_qIn {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam) (ha : a ≤ 1)
    (y θ : ℝ × ℝ) {f : ℝ × ℝ → ℝ} {H₀ : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f (1, x))
    (hre : ∀ x, f (1, x) = H₀ +
      (latticeReconstruct labels.d (p.F0 ⟨(1, y), ha, Set.mem_univ _⟩) θ x).re) :
    (fun x ↦ inwardTraceFast f (1, x)) = qIn N Λ lam 1 y θ := by
  let z : profileDomain a := ⟨(1, y), ha, Set.mem_univ _⟩
  let g := latticeReconstruct labels.d (p.F0 z) θ
  funext x
  have hg := hasDerivAt_lattice_series_along labels.d θ 0 0 1 x (p.F0 z).rapid_coe
  simp only [smul_zero, add_zero, mul_one, zero_add] at hg
  change HasDerivAt g _ x at hg
  let v := deriv g x
  have hv : HasDerivAt g v x := hg.differentiableAt.hasDerivAt
  have hreal :
      HasDerivAt (fun t ↦ f (1, t)) v.re x := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hv).const_add H₀
    simpa only [funext hre, Function.comp_def, Complex.reCLM_apply, g, z] using h
  have he := congrArg Complex.re (p.two_mul_deriv_reconstruct_F0 z θ x)
  rw [show deriv (latticeReconstruct labels.d (p.F0 z) θ) x = v from hv.deriv] at he
  rw [inwardTraceFast, ← deriv_axial_slice (hf x), hreal.deriv]
  simpa [Complex.mul_re, z] using he

/-- The actual leading velocity coefficient at the matching slice gives the prescribed `q` and its
axial derivative gives the function `q_z = -𝒦²Q/4` of (3.33). -/
theorem inward_trace_incident_value_and_phase {N Λ : ℕ} (hN : 1 ≤ N)
    {a δ : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (ha : a ≤ 1) (y θ : ℝ × ℝ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {H₀ : ℝ}
    (hre : ∀ x, f (1, x) = H₀ +
      (latticeReconstruct labels.d (p.F0 ⟨(1, y), ha, Set.mem_univ _⟩) θ x).re)
    (hw : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i)) :
    let Q := angularPotential N (incidentAmplitude N Λ lam y)
    inwardTraceFast f (1, 0) = fderiv ℝ Q θ (angularTime N) ∧
      fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) =
        -(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4 := by
  intro Q
  have he := inwardTraceFast_one_eq_qIn p ha y θ
    (fun x ↦ (hf.differentiable (by norm_num)) (1, x)) hre
  have hfast₁ : ContDiff ℝ 1 (inwardTraceFast f) :=
    contDiff_const.mul ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hfast : DifferentiableAt ℝ (inwardTraceFast f) (1, 0) :=
    hfast₁.differentiable (by norm_num) _
  refine ⟨(congrFun he 0).trans (qIn_one_zero hN hw y θ), ?_⟩
  rw [← deriv_axial_slice hfast, he]
  exact deriv_qIn_one_zero hw y θ

end NLW

module

public import NLW.Angular.InwardExteriorHeat
public import NLW.Angular.InwardRadialTaper
public import NLW.Angular.InwardRadialReplacement
public import NLW.Angular.NormalExtension

import all NLW.Angular.InwardSpherePatch
import NLW.Angular.InwardRadialExact
import NLW.Angular.MixedLaplacian
import NLW.Angular.TracePropagation
import NLW.Angular.InverseEquation
import all NLW.Angular.NormalExtension
import NLW.Angular.JointJetBound
import NLW.Radial.ScaleLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Logarithmic expansion of the inward slow residual -/

public section

open Set Polynomial Filter
open scoped ContDiff Topology

namespace NLW

noncomputable section

/-- The stationary logarithm used for the radial transport term. -/
@[expose] def inwardStationaryLog (w : ℝ) : ℝ :=
  w - Real.log (1 + w)

/-- The finite stationary logarithm containing powers two through `m + 1`. -/
@[expose] def inwardStationaryLogTaylor (m : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / (i + 2 : ℝ) * w ^ (i + 2)

/-- Differentiating the finite stationary logarithm gives a geometric sum. -/
theorem hasDerivAt_inwardStationaryLogTaylor (m : ℕ) (w : ℝ) :
    HasDerivAt (inwardStationaryLogTaylor m)
      (w * ∑ i ∈ Finset.range m, (-w) ^ i) w := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h := (hasDerivAt_pow (i + 2) w).const_mul ((-1 : ℝ) ^ i / (i + 2 : ℝ))
  convert h using 1
  push_cast
  rw [pow_succ, neg_eq_neg_one_mul, mul_pow]
  have hi : (i : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- The derivative of the omitted logarithm terms has an exact geometric
remainder, with one reciprocal factor. -/
theorem hasDerivAt_inwardStationaryLog_sub_taylor (m : ℕ) {w : ℝ} (hw : 1 + w ≠ 0) :
    HasDerivAt (fun x ↦ inwardStationaryLog x - inwardStationaryLogTaylor m x)
      (w * (-w) ^ m / (1 + w)) w := by
  have hlog := (Real.hasDerivAt_log hw).comp w ((hasDerivAt_id' w).const_add 1)
  have h := ((hasDerivAt_id' w).sub hlog).sub (hasDerivAt_inwardStationaryLogTaylor m w)
  change HasDerivAt (fun x ↦ inwardStationaryLog x - inwardStationaryLogTaylor m x) _ w at h
  apply h.congr_deriv
  change 1 - (1 + w)⁻¹ * 1 - w * (∑ i ∈ Finset.range m, (-w) ^ i) = _
  have hg : (∑ i ∈ Finset.range m, (-w) ^ i) * (1 + w) = 1 - (-w) ^ m := by
    simpa only [sub_neg_eq_add, add_comm 1] using
      (geom_sum_mul_neg (-w) m)
  field_simp
  linear_combination -w * hg

/-- In the logarithmic radial identity the derivative acts on `κ R - 1`,
while the linear residual is `-R + 1 / κ`. -/
theorem derivWithin_inwardStationaryLog_velocity {s : Set ℝ} {κ R' : ℝ} {R : ℝ → ℝ}
    (hs : UniqueDiffWithinAt ℝ s κ) (hR : HasDerivWithinAt R R' s κ)
    (hκ : κ ≠ 0) (hR₀ : R κ ≠ 0) :
    (κ - 1 / R κ) * R' =
      derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1)) s κ - R κ + 1 / κ := by
  have hw := (((hasDerivAt_id' κ).hasDerivWithinAt (s := s)).mul hR).sub_const 1
  have hpos : 1 + (κ * R κ - 1) ≠ 0 := by
    rw [show 1 + (κ * R κ - 1) = κ * R κ by ring]
    exact mul_ne_zero hκ hR₀
  have hlog := (Real.hasDerivAt_log hpos).comp_hasDerivWithinAt κ (hw.const_add 1)
  have hd := (hw.sub hlog).derivWithin hs
  change derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1)) s κ = _ at hd
  rw [hd, show 1 + (κ * R κ - 1) = κ * R κ by ring]
  field_simp
  ring

/-- The real velocity coefficients underlying the complex scalar heat source. -/
@[expose] def inwardRealSlowVelocity {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ) (j : ℕ) (t : ℝ) (y : Y) : ℝ :=
  radialProfileVelocity c ℓ t j +
    if 2 ≤ j then 2 * derivWithin (fun k ↦ H (j - 2) (k, y)) (Ici a) t else 0

/-- The perturbation series omits the leading reciprocal radial speed. -/
theorem inwardRealSlowVelocity_eq_zero_of_lt_two {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ) {j : ℕ} (hj : j < 2)
    (t : ℝ) (y : Y) :
    inwardRealSlowVelocity a c ℓ H j t y = 0 := by
  rw [inwardRealSlowVelocity, radialProfileVelocity_eq_zero_of_lt_two _ _ _ hj,
    ite_eq_right (not_le_of_gt hj), add_zero]

private theorem contDiffOn_inwardRealSlowVelocity_slice {Y : Type*} {a : ℝ} {y : Y}
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun k ↦ H j (k, y)) (Ici a)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun k ↦ inwardRealSlowVelocity a c ℓ H j k y) (Ici a) := by
  unfold inwardRealSlowVelocity
  by_cases hj : 2 ≤ j
  · simp only [ite_eq_left hj]
    exact (contDiff_radialProfileVelocity c ℓ j).contDiffOn.add
      (contDiffOn_const.mul ((hH (j - 2)).derivWithin (uniqueDiffOn_Ici a) (by simp)))
  · simp only [ite_eq_right hj, add_zero]
    exact (contDiff_radialProfileVelocity c ℓ j).contDiffOn

private theorem contDiffOn_logCoeff_real {s : Set ℝ} {R : ℕ → ℝ → ℝ}
    (hR : ∀ j, ContDiffOn ℝ ∞ (R j) s) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ logCoeff t (fun j ↦ R j t) n) s := by
  have hp (l k : ℕ) :
      ContDiffOn ℝ ∞ (fun t ↦ cauchyPowCoeff (fun j ↦ t * R j t) l k) s := by
    induction l generalizing k with
    | zero =>
      simp only [cauchyPowCoeff_zero]
      exact contDiffOn_const
    | succ l ih =>
      simp only [cauchyPowCoeff_succ]
      exact ContDiffOn.sum fun j _ ↦ (contDiffOn_id.mul (hR j)).mul (ih _)
  simp only [logCoeff]
  exact ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hp l n)

private theorem ofReal_derivWithin_eq {s : Set ℝ} {t : ℝ} {f : ℝ → ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hf : DifferentiableWithinAt ℝ f s t) :
    ((derivWithin f s t : ℝ) : ℂ) =
      derivWithin (fun k ↦ (f k : ℂ)) s t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
    hf.hasDerivWithinAt).derivWithin hs).symm

private theorem inwardScalarSlowVelocity_ofReal {Y : Type*} {a t : ℝ} {y : Y}
    (ht : t ∈ Ici a) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun k ↦ H j (k, y)) (Ici a)) (j : ℕ) :
    inwardScalarSlowVelocity a c ℓ (fun j z ↦ (H j z : ℂ)) j t y =
      (inwardRealSlowVelocity a c ℓ H j t y : ℂ) := by
  rw [inwardScalarSlowVelocity, inwardRealSlowVelocity, Complex.ofReal_add]
  by_cases hj : 2 ≤ j
  · rw [ite_eq_left hj, ite_eq_left hj, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ofReal_derivWithin_eq (uniqueDiffOn_Ici a t ht)
        ((hH (j - 2)).differentiableOn (by simp) t ht)]
  · rw [ite_eq_right hj, ite_eq_right hj, Complex.ofReal_zero]

/-- Twice the real scalar heat source is the radial derivative of the
difference of real logarithmic coefficients, without the causal truncations. -/
theorem two_mul_inwardSlowHeatSource_re {Y : Type*} {a t : ℝ} {y : Y}
    (ht : t ∈ Ici a) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun k ↦ H j (k, y)) (Ici a)) (i : ℕ) :
    2 * (inwardSlowHeatSource a c ℓ (fun j z ↦ (H j z : ℂ)) i t y).re =
      derivWithin (fun k ↦ logCoeff k (fun j ↦ inwardRealSlowVelocity a c ℓ H j k y) i -
        logCoeff k (radialProfileVelocity c ℓ k) i) (Ici a) t := by
  let φ : ℝ →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  let g (k : ℝ) := logCoeff k (fun j ↦ inwardRealSlowVelocity a c ℓ H j k y) i -
    logCoeff k (radialProfileVelocity c ℓ k) i
  have hg : ContDiffOn ℝ ∞ g (Ici a) :=
    (contDiffOn_logCoeff_real (contDiffOn_inwardRealSlowVelocity_slice c ℓ H hH) i).sub
      (contDiffOn_logCoeff_real (fun j ↦ (contDiff_radialProfileVelocity c ℓ j).contDiffOn) i)
  have he (k : ℝ) (hk : k ∈ Ici a) :
      logCoeff (k : ℂ) (truncateProfile i
        (fun j ↦ inwardScalarSlowVelocity a c ℓ (fun j z ↦ (H j z : ℂ)) j k y)) i -
        logCoeff (k : ℂ) (truncateProfile i (fun j ↦ (radialProfileVelocity c ℓ k j : ℂ))) i =
      (g k : ℂ) := by
    simp only [inwardScalarSlowVelocity_ofReal hk c ℓ H hH]
    have h₀ := inwardRealSlowVelocity_eq_zero_of_lt_two a c ℓ H (by decide : 0 < 2) k y
    have hb₀ := radialProfileVelocity_eq_zero_of_lt_two c ℓ k (by decide : 0 < 2)
    rw [← logCoeff_eq_truncate _ _ (by rw [h₀, Complex.ofReal_zero]),
      ← logCoeff_eq_truncate _ _ (by rw [hb₀, Complex.ofReal_zero])]
    change _ = φ (g k)
    rw [show g k = _ from rfl, map_sub, map_logCoeff, map_logCoeff]
    rfl
  rw [inwardSlowHeatSource, derivWithin_congr he (he t ht),
    ← ofReal_derivWithin_eq (uniqueDiffOn_Ici a t ht) (hg.differentiableOn (by simp) t ht),
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

/-- Evaluating the formal logarithm polynomial is the same as applying the
scalar finite logarithm to the evaluated velocity perturbation. -/
theorem eval_profileLogPolynomial_eq_inwardStationaryLogTaylor
    (m : ℕ) (u : ℝ[X]) (ε : ℝ) :
    (profileLogPolynomial (m + 1) u).eval ε = inwardStationaryLogTaylor m (u.eval ε) := by
  classical
  rw [profileLogPolynomial, inwardStationaryLogTaylor]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]
  refine Finset.sum_bij (fun l _ ↦ l - 2) ?_ ?_ ?_ ?_
  · intro l hl
    have := Finset.mem_Ico.mp hl
    exact Finset.mem_range.mpr (by omega)
  · intro l hl k hk he
    have := (Finset.mem_Ico.mp hl).1
    have := (Finset.mem_Ico.mp hk).1
    omega
  · intro i hi
    refine ⟨i + 2, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, by omega⟩
    have := Finset.mem_range.mp hi
    omega
  · intro l hl
    have he : l - 2 + 2 = l := Nat.sub_add_cancel (Finset.mem_Ico.mp hl).1
    rw [← he, Nat.add_sub_cancel, pow_add]
    norm_num

/-- Every retained coefficient of the slow logarithm is extracted from the
polynomial in the physical velocity perturbation. This includes the two
vanishing coefficients below the slow potential's first order. -/
theorem coeff_inwardSlowLogPolynomial {Y : Type*} (a : ℝ) (c : ℕ → ℝ)
    (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ) (t : ℝ) (y : Y) {m i : ℕ} (hi : i ≤ m) :
    (profileLogPolynomial m
      (profilePolynomial (m + 1) (fun j ↦ t * inwardRealSlowVelocity a c ℓ H j t y))).coeff i =
      logCoeff t (fun j ↦ inwardRealSlowVelocity a c ℓ H j t y) i := by
  refine coeff_profileLogPolynomial hi t _ ?_ (fun j hj ↦ ?_)
  · exact inwardRealSlowVelocity_eq_zero_of_lt_two a c ℓ H (by decide : 0 < 2) t y
  · rw [coeff_profilePolynomial, ite_eq_left (by omega : j < m + 1)]


/-- The velocity of the radial Taylor potential is the finite even radial
coefficient series plus the leading reciprocal. -/
theorem two_mul_deriv_inwardRadialTaylorPotential_eq_sum {c : ℕ → ℝ} (hc : c 0 = 1)
    (ℓ ε : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    2 * deriv (inwardRadialTaylorPotential c ℓ ε m) t =
      t⁻¹ + ∑ i ∈ Finset.range (2 * m + 1), ε ^ i * radialProfileVelocity c ℓ t i := by
  rw [(hasDerivAt_inwardRadialTaylorPotential c ℓ ε m ht).deriv]
  have he : 2 * (radialTaylorValue c m (ε ^ 2 * ℓ * t) / t / 2) =
      radialTaylorValue c m (ε ^ 2 * ℓ * t) / t := by ring
  rw [he]
  clear he
  induction m with
  | zero =>
    rw [radialTaylorValue, Finset.sum_range_one, hc, Finset.sum_range_one,
      radialProfileVelocity_eq_zero_of_lt_two _ _ _ (by decide : 0 < 2)]
    simp only [pow_zero, mul_one, mul_zero, add_zero, one_div]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, radialProfileVelocity_odd, mul_zero, add_zero,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      radialProfileVelocity_even _ _ _ (Nat.zero_lt_succ m),
      ← add_assoc, ← ih]
    rw [radialTaylorValue, Finset.sum_range_succ, ← radialTaylorValue, add_div,
      Nat.succ_sub_one, mul_pow, mul_pow, ← pow_mul, pow_succ t]
    field_simp

/-- Replacing the radial Taylor potential by the actual radial solution
changes twice its derivative by the same prescribed power, uniformly
through the moving slab. -/
theorem eventually_inwardRadialVelocityReplacement_le {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (m j : ℕ) {A : ℝ} (hA : A ≤ (j : ℝ)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t →
            (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ a ≥ 1 / 2, ∀ κ ∈ Icc a (2 * radialCut ε), ∀ n ≤ m,
            |iteratedDerivWithin n (fun k ↦ 2 * deriv (inwardRadialPotential α L v) k -
              2 * deriv (inwardRadialTaylorPotential c ℓ ε j) k) (Ici a) κ|
              ≤ C * ε ^ A := by
  obtain ⟨C, hC, hrad⟩ := eventually_inwardRadialReplacement_le hc hrec hℓ
    (b := 1 / 2) (by norm_num) (m + 1) j hA
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hrad, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hrad hε
  intro L α hα hα' hround v hv hode hcmp a ha κ hκ n hn
  have hL : 0 < L := mul_pos (sq_pos_of_pos hε) hℓ
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hα' hL hround
  let f := inwardRadialPotential α L v
  let g := inwardRadialTaylorPotential c ℓ ε j
  have he := (hrad α hα hα' hround hlog v hv hode hcmp κ
    ⟨ha.trans hκ.1, hκ.2⟩ (n + 1) (by omega)).1
  have hs (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t :=
    ⟨(contDiffOn_inwardRadialPotential hα hL hv t ht).contDiffAt (Ioi_mem_nhds ht),
      contDiffAt_inwardRadialTaylorPotential c ℓ ε j ht⟩
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans hκ.1)
  have hdiff : ContDiffAt ℝ ∞ (fun k ↦ 2 * deriv f k - 2 * deriv g k) κ :=
    (contDiffAt_const.mul ((hs κ hκ₀).1.derivWithin (by simp))).sub
      (contDiffAt_const.mul ((hs κ hκ₀).2.derivWithin (by simp)))
  have hEq : (fun k ↦ 2 * deriv f k - 2 * deriv g k) =ᶠ[𝓝 κ]
      (fun k ↦ 2 * deriv (fun t ↦ f t - g t) k) := by
    filter_upwards [Ioi_mem_nhds hκ₀] with t ht
    rw [deriv_fun_sub ((hs t ht).1.differentiableAt (by simp))
      ((hs t ht).2.differentiableAt (by simp)), mul_sub]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a) (hdiff.of_le (by simp)) hκ.1,
    hEq.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ',
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)


/-- The logarithm polynomial has a fixed degree cutoff, even when leading
velocity coefficients vanish at some spatial points. -/
theorem natDegree_inwardSlowLogPolynomial_le (m : ℕ) (u : ℝ[X])
    (hu : u.natDegree ≤ m) :
    (profileLogPolynomial m u).natDegree ≤ m * m := by
  unfold profileLogPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow]
  exact Nat.mul_le_mul (by have := (Finset.mem_Ico.mp hl).2; omega) hu

private theorem natDegree_profilePolynomial_le_order (m : ℕ) (R : ℕ → ℝ) :
    (profilePolynomial (m + 1) R).natDegree ≤ m := by
  unfold profilePolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hj)

/-- Splitting an evaluated logarithm at the completed order leaves a finite
sum beginning in degree `m+1`. Its upper limit stays fixed when differentiated
in the radial and spherical variables. -/
theorem eval_inwardSlowLogPolynomial_sub_retained_eq_sum_tail {Y : Type*}
    (a : ℝ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℝ) (t : ℝ) (y : Y)
    (m : ℕ) (ε : ℝ) :
    let p := profileLogPolynomial m
      (profilePolynomial (m + 1) (fun j ↦ t * inwardRealSlowVelocity a c ℓ H j t y))
    p.eval ε - (∑ i ∈ Finset.range (m + 1), ε ^ i *
      logCoeff t (fun j ↦ inwardRealSlowVelocity a c ℓ H j t y) i) =
      ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i * p.coeff i := by
  intro p
  have hp : p.natDegree ≤ m * m :=
    natDegree_inwardSlowLogPolynomial_le m _
      (natDegree_profilePolynomial_le_order m _)
  have hm : m + 1 ≤ m * m + 1 := by
    have h := Nat.le_mul_self m
    omega
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp_rw [mul_comm (_ : ℝ) (ε ^ _)]
  have he : (∑ i ∈ Finset.range (m + 1),
      ε ^ i * logCoeff t (fun j ↦ inwardRealSlowVelocity a c ℓ H j t y) i) =
      ∑ i ∈ Finset.range (m + 1), ε ^ i * p.coeff i := by
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (ε ^ i * ·)
      (coeff_inwardSlowLogPolynomial a c ℓ H t y (Finset.mem_range_succ_iff.mp hi)).symm
  rw [he, Finset.sum_Ico_eq_sub _ hm]


/-- The logarithmic derivative left after the completed coefficient sum
splits into the velocity perturbation, the geometric remainder of the
stationary logarithm, and the derivative of the finite polynomial tail. -/
theorem derivWithin_inwardStationaryLog_sub_retained_eq
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) {U W F Q : ℝ → ℝ}
    (hU : DifferentiableWithinAt ℝ U s t) (hW : DifferentiableWithinAt ℝ W s t)
    (hF : DifferentiableWithinAt ℝ F s t) (hQ : DifferentiableWithinAt ℝ Q s t)
    (hU₀ : 1 + U t ≠ 0) (hW₀ : 1 + W t ≠ 0) (m : ℕ)
    (hTaylor : EqOn (fun k ↦ inwardStationaryLogTaylor m (W k)) (fun k ↦ F k + Q k) s)
    (ht : t ∈ s) :
    derivWithin (fun k ↦ inwardStationaryLog (U k) - F k) s t =
      (U t * derivWithin U s t / (1 + U t) - W t * derivWithin W s t / (1 + W t)) +
      W t * (-W t) ^ m / (1 + W t) * derivWithin W s t + derivWithin Q s t := by
  have hslog (u : ℝ) (hu : 1 + u ≠ 0) :
      HasDerivAt inwardStationaryLog (u / (1 + u)) u := by
    have hd := (hasDerivAt_id' u).sub
      ((Real.hasDerivAt_log hu).comp u ((hasDerivAt_id' u).const_add 1))
    change HasDerivAt inwardStationaryLog _ u at hd
    apply hd.congr_deriv
    change 1 - (1 + u)⁻¹ * 1 = u / (1 + u)
    field_simp
    ring
  have h1 := (hslog (U t) hU₀).comp_hasDerivWithinAt t hU.hasDerivWithinAt
  have h2 := (hslog (W t) hW₀).comp_hasDerivWithinAt t hW.hasDerivWithinAt
  have h3 := HasDerivAt.comp_hasDerivWithinAt t
    (hasDerivAt_inwardStationaryLog_sub_taylor m hW₀) hW.hasDerivWithinAt
  have h4 := (hF.hasDerivWithinAt.add hQ.hasDerivWithinAt).congr
    (fun k hk ↦ hTaylor hk) (hTaylor ht)
  have heq := (h3.add h4).congr (fun k _ ↦
    (sub_add_cancel (inwardStationaryLog (W k)) (inwardStationaryLogTaylor m (W k))).symm)
    (sub_add_cancel (inwardStationaryLog (W t)) (inwardStationaryLogTaylor m (W t))).symm
  have hh := (h1.sub hF.hasDerivWithinAt).derivWithin hs
  change derivWithin (fun k ↦ inwardStationaryLog (U k) - F k) s t = _ at hh
  have hWW : W t / (1 + W t) * derivWithin W s t =
      W t * (-W t) ^ m / (1 + W t) * derivWithin W s t +
        (derivWithin F s t + derivWithin Q s t) :=
    (h2.derivWithin hs).symm.trans (heq.derivWithin hs)
  rw [hh]
  simp only [div_eq_mul_inv] at hWW ⊢
  linarith only [hWW]


section MixedJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact geometric logarithm remainder holds for every direction of a
within Fréchet derivative, including directions at the initial boundary. -/
theorem fderivWithin_inwardStationaryLog_sub_taylor_apply
    {s : Set E} {x : E} {f : E → ℝ} (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (h₀ : 1 + f x ≠ 0) (m : ℕ) (v : E) :
    fderivWithin ℝ (fun z ↦ inwardStationaryLog (f z) - inwardStationaryLogTaylor m (f z))
      s x v = (f x * (-f x) ^ m / (1 + f x)) * fderivWithin ℝ f s x v := by
  let g := fun w ↦ inwardStationaryLog w - inwardStationaryLogTaylor m w
  have hg := (hasDerivAt_inwardStationaryLog_sub_taylor m h₀).hasFDerivAt
  have h := (hg.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).fderivWithin hs
  change fderivWithin ℝ (g ∘ f) s x v = _
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]


private theorem bound_mul_mixed_jets {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E}
    (hx : x ∈ s) {f g : E → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    {B C : ℝ} (hB : 0 ≤ B)
    (hfj : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ B)
    (hgj : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g s x‖ ≤ C)
    {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ f z * g z) s x‖ ≤ 2 ^ n * (B * C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hgj 0 (Nat.zero_le n))
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by exact_mod_cast hk)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B * C) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj i ((Finset.mem_range_succ_iff.mp hi).trans hk))
          (hgj _ ((Nat.sub_le k i).trans hk)) (norm_nonneg _) hB) (by positivity)
    _ = 2 ^ k * (B * C) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ n * (B * C) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hB hC)

private theorem bound_pow_mixed_jets {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E}
    (hx : x ∈ s) {f : E → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f s)
    {B : ℝ} (hB : 0 ≤ B) (hfj : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ B)
    (p : ℕ) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ f z ^ p) s x‖ ≤ ((2 : ℝ) ^ n * B) ^ p := by
  induction p generalizing k with
  | zero =>
    simp only [pow_zero]
    by_cases h : k = 0
    · subst k
      rw [norm_iteratedFDerivWithin_zero, norm_one]
    · rw [iteratedFDerivWithin_const_of_ne h, Pi.zero_apply, norm_zero]
      exact zero_le_one
  | succ p ih =>
    simp only [pow_succ]
    refine (bound_mul_mixed_jets hs hx (hf.pow p) hf (by positivity)
      (fun i hi ↦ ih hi) hfj hk).trans_eq ?_
    ring

private theorem exists_bound_inv_one_add_mixed_jets (n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {W : E → ℝ}, ContDiffOn ℝ n W s → (∀ z ∈ s, |W z| ≤ 1 / 2) →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k W s x‖ ≤ B) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun z ↦ (1 + W z)⁻¹) s x‖ ≤ C := by
  let I := Icc (-(1 / 2) : ℝ) (1 / 2)
  let g (w : ℝ) := (1 + w)⁻¹
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hg : ContDiffOn ℝ ∞ g I :=
    (contDiffOn_const.add contDiffOn_id).inv fun z hz ↦
      have h : -(1 / 2 : ℝ) ≤ z := hz.1
      show 1 + z ≠ 0 from ne_of_gt (by linarith only [h])
  have hjet (k : ℕ) : ∃ b ≥ (0 : ℝ), ∀ z ∈ I,
      ‖iteratedFDerivWithin ℝ k g I z‖ ≤ b := by
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn_iteratedFDerivWithin (by simp : (k : ℕ∞ω) ≤ ∞) hI)
    exact ⟨max 0 b, le_max_left _ _, fun z hz ↦ (hb z hz).trans (le_max_right _ _)⟩
  classical
  choose b hb hjet using hjet
  let D := ∑ i ∈ Finset.range (n + 1), b i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ hb i
  refine ⟨(n.factorial : ℝ) * D * B ^ n, by positivity, ?_⟩
  intro s hs x hx W hW hsmall hWj k hk
  have hmap : MapsTo W s I := fun z hz ↦ abs_le.mp (hsmall z hz)
  refine (norm_iteratedFDerivWithin_comp_le (hg.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    hW (by exact_mod_cast hk) hI hs hmap hx (C := D) (D := B) ?_ ?_).trans ?_
  · intro j hj
    exact (hjet j (W x) (hmap hx)).trans
      (Finset.single_le_sum (fun a _ ↦ hb a)
        (Finset.mem_range_succ_iff.mpr (hj.trans hk)))
  · intro j hj hj'
    exact (hWj j (hj'.trans hk)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hj)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hD)
      (pow_le_pow_right₀ hB hk) (by positivity) (by positivity)

private theorem contDiffOn_inv_one_add_of_abs_le_half {s : Set E} {W : E → ℝ} {n : ℕ}
    (hW : ContDiffOn ℝ n W s) (hsmall : ∀ z ∈ s, |W z| ≤ 1 / 2) :
    ContDiffOn ℝ n (fun z ↦ (1 + W z)⁻¹) s :=
  (contDiffOn_const.add hW).inv fun z hz ↦
    have h := (abs_le.mp (hsmall z hz)).1
    ne_of_gt (by linarith only [h])

/-- The differentiated stationary logarithm tail has an order-`m+1` gain
in any fixed mixed jet norm. The velocity of the argument is supplied
separately, so the estimate also applies after smooth parameter pullbacks. -/
theorem exists_bound_inwardStationaryLog_derivative_tail (m n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {W V : E → ℝ}, ContDiffOn ℝ n W s → ContDiffOn ℝ n V s →
      (∀ z ∈ s, |W z| ≤ 1 / 2) → ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k W s x‖ ≤ B * η) →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k V s x‖ ≤ B) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun z ↦ W z * (-W z) ^ m / (1 + W z) * V z) s x‖ ≤
        C * η ^ (m + 1) := by
  obtain ⟨Q, hQ, hrecip⟩ := exists_bound_inv_one_add_mixed_jets (E := E) n B hB
  refine ⟨2 ^ n * (2 ^ n * ((((2 : ℝ) ^ n * B) ^ (m + 1)) * Q) * B),
    by positivity, ?_⟩
  intro s hs x hx W V hW hV hsmall η hη hη₁ hWj hVj k hk
  let g (w : ℝ) := (1 + w)⁻¹
  have hi : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (g ∘ W) s x‖ ≤ Q :=
    hrecip hs hx hW hsmall (fun j hj ↦ (hWj j hj).trans
      (mul_le_of_le_one_right (zero_le_one.trans hB) hη₁))
  have hgW : ContDiffOn ℝ n (g ∘ W) s := contDiffOn_inv_one_add_of_abs_le_half hW hsmall
  have hpow (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ W z ^ (m + 1)) s x‖ ≤
        ((2 : ℝ) ^ n * B) ^ (m + 1) * η ^ (m + 1) := by
    simpa only [← mul_assoc, mul_pow] using
      bound_pow_mixed_jets hs hx hW (mul_nonneg (zero_le_one.trans hB) hη) hWj (m + 1) hi
  let T := ((2 : ℝ) ^ n * B) ^ (m + 1) * η ^ (m + 1)
  have hprod (i : ℕ) (hi' : i ≤ n) :=
    bound_mul_mixed_jets hs hx (hW.pow (m + 1)) hgW (B := T) (by positivity) hpow hi hi'
  let f := fun z ↦ (W z ^ (m + 1) * (g ∘ W) z) * V z
  have hf : ContDiffOn ℝ n f s := ((hW.pow (m + 1)).mul hgW).mul hV
  have he : (fun z ↦ W z * (-W z) ^ m / (1 + W z) * V z) = (-1 : ℝ) ^ m • f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, f, g, Function.comp_apply]
    rw [neg_eq_neg_one_mul (W z), mul_pow, pow_succ, div_eq_mul_inv]
    ring
  rw [he, iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by exact_mod_cast hk)) hs hx,
    norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (bound_mul_mixed_jets hs hx ((hW.pow (m + 1)).mul hgW) hV
    (by positivity : 0 ≤ 2 ^ n * (T * Q)) hprod hVj hk).trans_eq (by dsimp [T]; ring)


/-- A small perturbation of the argument and its radial derivative gives a
small perturbation of the differentiated stationary logarithm in mixed jets. -/
theorem exists_bound_inwardStationaryLog_derivative_sub (n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {U W P V : E → ℝ},
      ContDiffOn ℝ n U s → ContDiffOn ℝ n W s →
      ContDiffOn ℝ n P s → ContDiffOn ℝ n V s →
      (∀ z ∈ s, |U z| ≤ 1 / 2) → (∀ z ∈ s, |W z| ≤ 1 / 2) →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k U s x‖ ≤ B ∧
        ‖iteratedFDerivWithin ℝ k W s x‖ ≤ B ∧ ‖iteratedFDerivWithin ℝ k P s x‖ ≤ B) →
      ∀ {η : ℝ}, 0 ≤ η →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (U - W) s x‖ ≤ η ∧
        ‖iteratedFDerivWithin ℝ k (P - V) s x‖ ≤ η) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun z ↦
        U z * P z / (1 + U z) - W z * V z / (1 + W z)) s x‖ ≤ C * η := by
  obtain ⟨D, hD, hrecip⟩ := exists_bound_inv_one_add_mixed_jets (E := E) n B hB
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 ≤ N := by positivity
  refine ⟨N ^ 3 * D ^ 2 * B + N ^ 2 * B * D, by positivity, ?_⟩
  intro s hs x hx U W P V hU hW hP hV hUs hWs hj η hη he k hk
  let I (z : E) := (1 + U z)⁻¹
  let J (z : E) := (1 + W z)⁻¹
  have hI : ContDiffOn ℝ n I s := contDiffOn_inv_one_add_of_abs_le_half hU hUs
  have hJ : ContDiffOn ℝ n J s := contDiffOn_inv_one_add_of_abs_le_half hW hWs
  have hIj := hrecip hs hx hU hUs (fun q hq ↦ (hj q hq).1)
  have hJj := hrecip hs hx hW hWs (fun q hq ↦ (hj q hq).2.1)
  let f (z : E) := ((U - W) z * I z * J z) * P z
  let g (z : E) := (W z * J z) * (P - V) z
  have hf : ContDiffOn ℝ n f s := (((hU.sub hW).mul hI).mul hJ).mul hP
  have hg : ContDiffOn ℝ n g s := (hW.mul hJ).mul (hP.sub hV)
  have hf₁ (i : ℕ) (hi : i ≤ n) :=
    bound_mul_mixed_jets hs hx (hU.sub hW) hI hη (fun q hq ↦ (he q hq).1) hIj hi
  have hf₂ (i : ℕ) (hi : i ≤ n) :=
    bound_mul_mixed_jets hs hx ((hU.sub hW).mul hI) hJ
      (by positivity : 0 ≤ N * (η * D)) hf₁ hJj hi
  have hf₃ := bound_mul_mixed_jets hs hx (((hU.sub hW).mul hI).mul hJ) hP
    (by positivity : 0 ≤ N * (N * (η * D) * D)) hf₂ (fun q hq ↦ (hj q hq).2.2) hk
  have hg₁ (i : ℕ) (hi : i ≤ n) :=
    bound_mul_mixed_jets hs hx hW hJ (zero_le_one.trans hB) (fun q hq ↦ (hj q hq).2.1) hJj hi
  have hg₂ := bound_mul_mixed_jets hs hx (hW.mul hJ) (hP.sub hV)
    (by positivity : 0 ≤ N * (B * D)) hg₁ (fun q hq ↦ (he q hq).2) hk
  have hEq : EqOn (fun z ↦ U z * P z / (1 + U z) - W z * V z / (1 + W z))
      (fun z ↦ f z + g z) s := by
    intro z hz
    have hu : 1 + U z ≠ 0 := ne_of_gt (by have := (abs_le.mp (hUs z hz)).1; linarith)
    have hw : 1 + W z ≠ 0 := ne_of_gt (by have := (abs_le.mp (hWs z hz)).1; linarith)
    dsimp only [f, g, I, J, Pi.sub_apply]
    field_simp
    ring
  rw [iteratedFDerivWithin_congr hEq hx,
    fun_iteratedFDerivWithin_add_apply ((hf x hx).of_le (by exact_mod_cast hk))
      ((hg x hx).of_le (by exact_mod_cast hk)) hs hx]
  exact ((norm_add_le _ _).trans (add_le_add hf₃ hg₂)).trans_eq (by dsimp [N]; ring)


private theorem cauchyPowCoeff_contDiffOn {s : Set E} {n : ℕ} {F : ℕ → E → ℝ}
    (hF : ∀ j, ContDiffOn ℝ n (F j) s) (p i : ℕ) :
    ContDiffOn ℝ n (fun z ↦ cauchyPowCoeff (fun j ↦ F j z) p i) s := by
  induction p generalizing i with
  | zero =>
    simp only [cauchyPowCoeff_zero]
    exact contDiffOn_const
  | succ p ih =>
    simp only [cauchyPowCoeff_succ]
    exact ContDiffOn.sum fun j _ ↦ (hF j).mul (ih _)

private theorem bound_cauchyPowCoeff_mixed_jets {s : Set E} (hs : UniqueDiffOn ℝ s)
    {x : E} (hx : x ∈ s) {n d : ℕ} {F : ℕ → E → ℝ}
    (hF : ∀ j, ContDiffOn ℝ n (F j) s) {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hFj : ∀ j ≤ d, ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B * W ^ j)
    (p i : ℕ) (hi : i ≤ d) (k : ℕ) (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ cauchyPowCoeff (fun j ↦ F j z) p i) s x‖ ≤
      ((d + 1 : ℝ) * 2 ^ n * B) ^ p * W ^ i := by
  induction p generalizing i k with
  | zero =>
    simp only [cauchyPowCoeff_zero, pow_zero, one_mul]
    by_cases h : k = 0
    · subst k
      rw [norm_iteratedFDerivWithin_zero]
      by_cases hi₀ : i = 0
      · subst i
        simp
      · rw [ite_eq_right hi₀, norm_zero]
        positivity
    · rw [iteratedFDerivWithin_const_of_ne h, Pi.zero_apply, norm_zero]
      positivity
  | succ p ih =>
    simp only [cauchyPowCoeff_succ]
    have hreg (j : ℕ) := (hF j).mul (cauchyPowCoeff_contDiffOn hF p (i - j))
    rw [iteratedFDerivWithin_fun_sum_apply hs hx
      (fun j _ ↦ (hreg j x hx).of_le (by exact_mod_cast hk))]
    refine (norm_sum_le _ _).trans ?_
    let D := (d + 1 : ℝ) * 2 ^ n * B
    calc
      _ ≤ ∑ _j ∈ Finset.range (i + 1), 2 ^ n * B * D ^ p * W ^ i := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji := Finset.mem_range_succ_iff.mp hj
        have h := bound_mul_mixed_jets hs hx (hF j) (cauchyPowCoeff_contDiffOn hF p (i - j))
          (mul_nonneg hB (pow_nonneg hW j)) (hFj j (hji.trans hi))
          (fun q hq ↦ ih (i - j) ((Nat.sub_le i j).trans hi) q hq) hk
        refine h.trans_eq ?_
        calc
          _ = 2 ^ n * B * D ^ p * (W ^ j * W ^ (i - j)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hji]
      _ = (i + 1 : ℝ) * (2 ^ n * B * D ^ p * W ^ i) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (show (i + 1 : ℝ) ≤ (d + 1 : ℝ) by
          exact_mod_cast Nat.succ_le_succ hi) (by positivity)).trans_eq ?_
        rw [pow_succ D]
        dsimp [D]
        ring

/-- Finite logarithm coefficient extraction preserves the degree weight
of the mixed jet bounds. The input series may be padded with zeroes. -/
theorem exists_bound_profileLogPolynomial_coeff_mixed_jets (m n d : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {F : ℕ → E → ℝ}, (∀ j, ContDiffOn ℝ n (F j) s) → ∀ {W : ℝ}, 0 ≤ W →
      (∀ j ≤ d, ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B * W ^ j) →
      ∀ i ≤ d, ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun z ↦
          (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i) s x‖ ≤
          C * W ^ i := by
  let a (l : ℕ) : ℝ := algebraMap ℚ ℝ ((-1 : ℚ) ^ l / (l : ℚ))
  let D := (d + 1 : ℝ) * 2 ^ n * B
  refine ⟨∑ l ∈ Finset.Ico 2 (m + 1), |a l| * D ^ l,
    Finset.sum_nonneg (fun _ _ ↦ by positivity), ?_⟩
  intro s hs x hx F hF W hW hFj i hi k hk
  let G (j : ℕ) : E → ℝ := if j < m + 1 then F j else (fun _ ↦ (0 : ℝ))
  have hG (j : ℕ) : ContDiffOn ℝ n (G j) s := by
    by_cases hj : j < m + 1
    · simpa only [G, ite_eq_left hj] using hF j
    · simpa only [G, ite_eq_right hj] using (contDiffOn_const (c := (0 : ℝ)))
  have hGj (j : ℕ) (hj : j ≤ d) (q : ℕ) (hq : q ≤ n) :
      ‖iteratedFDerivWithin ℝ q (G j) s x‖ ≤ B * W ^ j := by
    by_cases hj' : j < m + 1
    · simpa only [G, ite_eq_left hj'] using hFj j hj q hq
    · simp only [G, ite_eq_right hj']
      simp only [iteratedFDerivWithin_fun_zero, norm_zero]
      positivity
  have he : (fun z ↦
      (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i) =
      fun z ↦ ∑ l ∈ Finset.Ico 2 (m + 1), a l * cauchyPowCoeff (fun j ↦ G j z) l i := by
    funext z
    simp only [profileLogPolynomial, finsetSum_coeff, coeff_C_mul, coeff_profile_pow]
    have h : (profilePolynomial (m + 1) (fun j ↦ F j z)).coeff = fun j ↦ G j z := by
      funext j
      rw [coeff_profilePolynomial]
      by_cases hj : j < m + 1 <;> simp only [G, hj, ite_true, ite_false]
    rw [h]
  have hf (l : ℕ) := cauchyPowCoeff_contDiffOn hG l i
  rw [he, iteratedFDerivWithin_fun_sum_apply hs hx
    (fun l _ ↦ ((contDiffOn_const.mul (hf l)) x hx).of_le (by exact_mod_cast hk))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  change ‖iteratedFDerivWithin ℝ k
    (a l • fun z ↦ cauchyPowCoeff (fun j ↦ G j z) l i) s x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hf l x hx).of_le (by exact_mod_cast hk)) hs hx,
    norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (bound_cauchyPowCoeff_mixed_jets hs hx hG hB hW hGj l i hi k hk) (abs_nonneg _)


/-- The part of the evaluated logarithm polynomial above the completed degree
inherits the geometric gain of the physical coefficient weights. -/
theorem exists_bound_profileLogPolynomial_tail_mixed_jets (m n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {F : ℕ → E → ℝ}, (∀ j, ContDiffOn ℝ n (F j) s) → ∀ {W ε : ℝ},
      0 ≤ W → 0 ≤ ε → ε * W ≤ 1 →
      (∀ j ≤ m * m, ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B * W ^ j) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun z ↦
        ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i *
          (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i)
        s x‖ ≤ C * (ε * W) ^ (m + 1) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_profileLogPolynomial_coeff_mixed_jets
    (E := E) m n (m * m) B hB
  let I := Finset.Ico (m + 1) (m * m + 1)
  refine ⟨(I.card : ℝ) * C, by positivity, ?_⟩
  intro s hs x hx F hF W ε hW hε hsmall hFj k hk
  let Q (i : ℕ) (z : E) :=
    (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i
  have hQ (i : ℕ) : ContDiffOn ℝ n (Q i) s := by
    let G (j : ℕ) : E → ℝ := if j < m + 1 then F j else (fun _ ↦ (0 : ℝ))
    have hG (j : ℕ) : ContDiffOn ℝ n (G j) s := by
      by_cases hj : j < m + 1
      · simpa only [G, ite_eq_left hj] using hF j
      · simpa only [G, ite_eq_right hj] using (contDiffOn_const (c := (0 : ℝ)))
    have he (z : E) : (profilePolynomial (m + 1) (fun j ↦ F j z)).coeff =
        fun j ↦ G j z := by
      funext j
      rw [coeff_profilePolynomial]
      by_cases hj : j < m + 1 <;> simp only [G, hj, ite_true, ite_false]
    unfold Q
    simp only [profileLogPolynomial, finsetSum_coeff, coeff_C_mul, coeff_profile_pow, he]
    exact ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (cauchyPowCoeff_contDiffOn hG l i)
  change ‖iteratedFDerivWithin ℝ k (fun z ↦ ∑ i ∈ I, ε ^ i * Q i z) s x‖ ≤ _
  rw [iteratedFDerivWithin_fun_sum_apply hs hx
    (fun i _ ↦ ((contDiffOn_const.mul (hQ i)) x hx).of_le (by exact_mod_cast hk))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, C * (ε * W) ^ (m + 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hmem := Finset.mem_Ico.mp hi
      change ‖iteratedFDerivWithin ℝ k (ε ^ i • Q i) s x‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply ((hQ i x hx).of_le (by exact_mod_cast hk)) hs hx,
        norm_smul, Real.norm_of_nonneg (pow_nonneg hε i)]
      calc
        _ ≤ ε ^ i * (C * W ^ i) := mul_le_mul_of_nonneg_left
          (hb hs hx hF hW hFj i (by omega) k hk) (pow_nonneg hε i)
        _ = C * (ε * W) ^ i := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (mul_nonneg hε hW) hsmall hmem.1) hC
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]


/-- Differentiation in a fixed unit direction transfers a mixed jet bound
one order higher to the corresponding derivative. -/
theorem norm_iteratedFDerivWithin_directional_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {x : E} (hx : x ∈ s) {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f s)
    {e : E} (he : ‖e‖ ≤ 1) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ fderivWithin ℝ f s z e) s x‖ ≤
      ‖iteratedFDerivWithin ℝ (k + 1) f s x‖ := by
  have hg : ContDiffOn ℝ k (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs (by rw [Nat.cast_add, Nat.cast_one])
  refine (norm_iteratedFDerivWithin_clm_apply_const (hg x hx) hs hx le_rfl).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hs hx]
  exact mul_le_of_le_one_left (norm_nonneg _) he

/-- The coefficient tail estimate remains valid after a unit directional
derivative, using one extra mixed jet of the velocity coefficients. -/
theorem exists_bound_profileLogPolynomial_tail_directional (m n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {F : ℕ → E → ℝ}, (∀ j, ContDiffOn ℝ (n + 1 : ℕ) (F j) s) → ∀ {W ε : ℝ},
      0 ≤ W → 0 ≤ ε → ε * W ≤ 1 →
      (∀ j ≤ m * m, ∀ k ≤ n + 1, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B * W ^ j) →
      ∀ {e : E}, ‖e‖ ≤ 1 → ∀ k ≤ n,
        let Q (z : E) := ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i *
          (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i
        ‖iteratedFDerivWithin ℝ k (fun z ↦ fderivWithin ℝ Q s z e) s x‖ ≤ C * (ε * W) ^ (m + 1) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_profileLogPolynomial_tail_mixed_jets (E := E) m (n + 1) B hB
  refine ⟨C, hC, ?_⟩
  intro s hs x hx F hF W ε hW hε hsmall hFj e he k hk Q
  have hQ : ContDiffOn ℝ (n + 1 : ℕ) Q s := by
    let G (j : ℕ) : E → ℝ := if j < m + 1 then F j else (fun _ ↦ 0)
    have hG (j : ℕ) : ContDiffOn ℝ (n + 1 : ℕ) (G j) s := by
      by_cases hj : j < m + 1
      · simpa only [G, ite_eq_left hj] using hF j
      · simpa only [G, ite_eq_right hj] using (contDiffOn_const (c := (0 : ℝ)))
    have hcoeff (z : E) : (profilePolynomial (m + 1) (fun j ↦ F j z)).coeff =
        fun j ↦ G j z := by
      funext j
      rw [coeff_profilePolynomial]
      by_cases hj : j < m + 1 <;> simp only [G, hj, ite_true, ite_false]
    unfold Q
    simp only [profileLogPolynomial, finsetSum_coeff, coeff_C_mul, coeff_profile_pow, hcoeff]
    exact ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul
      (ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (cauchyPowCoeff_contDiffOn hG l i))
  exact (norm_iteratedFDerivWithin_directional_le hs hx
    (hQ.of_le (by exact_mod_cast Nat.succ_le_succ hk)) he).trans
    (hb hs hx hF hW hε hsmall hFj (k + 1) (by omega))

end MixedJets


/-- Bounds on radial derivatives of scaled rotation words give full
Fréchet jet bounds at the sphere of radius `J` after normal extension.
The change to physical coordinates cancels the angular scale factors. -/
theorem exists_bound_scaled_normalExtension_mixed_jets (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a J : ℝ}, 1 ≤ J →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
      ContDiffOn ℝ ∞ G (Ici a ×ˢ univ) →
      (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = u t y) →
      ∀ {t : ℝ}, a ≤ t → ∀ (y : UnitSphere) {B : ℝ}, 0 ≤ B →
      (∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        |iteratedDerivWithin l (fun s ↦ scaledSphereWord J w (u s) y) (Ici a) t| ≤ B) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k
        (fun z : ℝ × Space ↦ sphereJointNormalExtension u (z.1, J⁻¹ • z.2))
        (Ici a ×ˢ univ) (t, J • (y : Space))‖ ≤ C * B := by
  classical
  choose C hC hb using exists_norm_iteratedFDeriv_iteratedDerivWithin_sphereJointNormalExtension_le
  let T := ∑ k ∈ Finset.range (n + 1), C k
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ hC k
  refine ⟨(2 : ℝ) ^ n * T, by positivity, ?_⟩
  intro a J hJ u G hG he t ht y B hB hw k hk
  have hJ₀ := zero_lt_one.trans_le hJ
  let L : Space →L[ℝ] Space := J⁻¹ • ContinuousLinearMap.id ℝ Space
  have hL : ‖L‖ ≤ J⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ₀.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hJ₀.le) ContinuousLinearMap.norm_id_le
  let F (z : ℝ × Space) := sphereJointNormalExtension u (z.1, L z.2)
  have hN := contDiffOn_sphereJointNormalExtension hG he
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) :=
    hN.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)).contDiffOn
      (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
  change ‖iteratedFDerivWithin ℝ k F (Ici a ×ˢ univ) (t, J • (y : Space))‖ ≤ _
  refine (norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ ht (mem_univ _) k hF
    (B := T * B) (mul_nonneg hT hB) (fun m l hml ↦ ?_)).trans ?_
  · let f (v : Space) := iteratedDerivWithin m
        (fun s ↦ sphereJointNormalExtension u (s, v)) (Ici a) t
    have hf : ContDiff ℝ ∞ f := by
      have hh := (contDiffOn_timeJet hN m).comp_contDiff
        (contDiff_const.prodMk contDiff_id) (fun z ↦ ⟨ht, mem_univ z⟩)
      convert hh using 1
      funext z
      exact (timeJet_eq hN m ht z).symm
    have hv : L (J • (y : Space)) = (y : Space) := by
      change J⁻¹ • (J • (y : Space)) = _
      rw [smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
    change ‖iteratedFDeriv ℝ l (f ∘ L) (J • (y : Space))‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hf _ (by simp), hv]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (C l * B * J ^ l) * J⁻¹ ^ l := mul_le_mul
        (hb l hJ hG he m ht y hB (fun w hwl ↦ hw m w (by omega)))
        (pow_le_pow_left₀ (norm_nonneg _) hL l) (by positivity)
        (mul_nonneg (mul_nonneg (hC l) hB) (pow_nonneg hJ₀.le _))
      _ = C l * B := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ₀.ne', one_pow, mul_one]
      _ ≤ T * B := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_range_succ_iff.mpr (by omega))) hB
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hT hB)


/-- The half-scaled spherical Laplacian costs two additional rotations
in every mixed jet. -/
theorem abs_iteratedDerivWithin_scaledSphereWord_half_laplacian_le
    {a J : ℝ} {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ))
    (k : ℕ) (w : List (Fin 3 × Fin 3)) {t : ℝ} (ht : a ≤ t) (y : UnitSphere)
    {B : ℝ} (hB : ∀ ij : Fin 3 × Fin 3,
      |iteratedDerivWithin k (fun s ↦ scaledSphereWord J (w ++ [ij, ij])
        (fun x ↦ F (s, (x : Space))) y) (Ici a) t| ≤ B) :
    |iteratedDerivWithin k (fun s ↦ scaledSphereWord J w
      (fun x ↦ (J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ F (s, (z : Space))) x / 2) y)
      (Ici a) t| ≤ (9 / 4 : ℝ) * B := by
  let L (s : ℝ) (y : UnitSphere) := (J ^ 2)⁻¹ *
    sphereLaplacian (fun z ↦ F (s, (z : Space))) y / 2
  let W (ij : Fin 3 × Fin 3) (s : ℝ) :=
    scaledSphereWord J (w ++ [ij, ij]) (fun x ↦ F (s, (x : Space))) y
  have hW (ij : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (W ij) (Ici a) :=
    contDiffOn_inward_scaledSphereWord hF _ y
  have he : EqOn (fun s ↦ scaledSphereWord J w (L s) y)
      (fun s ↦ (1 / 4 : ℝ) * ∑ ij : Fin 3 × Fin 3, W ij s) (Ici a) := by
    intro s hs
    have hFs : ContDiff ℝ ∞ (fun z ↦ F (s, z)) :=
      hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z ↦ ⟨hs, mem_univ z⟩)
    let u : UnitSphere → ℝ := fun x ↦ F (s, x)
    let f (ij : Fin 3 × Fin 3) := scaledAngularWord J [ij, ij] (fun z ↦ F (s, z))
    have hf (ij : Fin 3 × Fin 3) : ContDiff ℝ ∞ (f ij) :=
      contDiff_scaledAngularWord J _ hFs
    have hL : L s = fun x : UnitSphere ↦ (1 / 4 : ℝ) * ∑ ij : Fin 3 × Fin 3, f ij x := by
      funext x
      have hS := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J u) x
      change (J ^ 2)⁻¹ * sphereLaplacian u x / 2 = _
      rw [hS]
      simp_rw [show ∀ ij, scaledSphereWord J [ij, ij] u x = f ij x from
        fun ij ↦ congrFun (scaledSphereWord_restrict J [ij, ij] hFs) x]
      ring
    change scaledSphereWord J w (L s) y = (1 / 4 : ℝ) * ∑ ij, W ij s
    rw [hL, scaledSphereWord_const_mul, scaledSphereWord_restrict J w (ContDiff.sum fun i _ ↦ hf i),
      scaledAngularWord_finset_sum _ J w (fun i _ ↦ hf i)]
    refine congrArg (fun v : ℝ ↦ (1 / 4 : ℝ) * v) (Finset.sum_congr rfl fun ij _ ↦ ?_)
    have hg := congrFun (scaledSphereWord_restrict J w (hf ij)) y
    rw [← hg]
    change scaledSphereWord J w (fun z ↦ f ij z) y = W ij s
    rw [show (fun z : UnitSphere ↦ f ij z) = scaledSphereWord J [ij, ij] u from
      (scaledSphereWord_restrict J [ij, ij] hFs).symm, ← scaledSphereWord_append]
  change |iteratedDerivWithin k (fun s ↦ scaledSphereWord J w (L s) y) (Ici a) t| ≤ _
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_const_mul_field, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Ici a)
      (fun ij _ ↦ (hW ij t ht).of_le (by simp))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦ hB ij) (by norm_num)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring


namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
variable {p : ∀ _ : Unit, ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
variable {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}

/-- The exterior coefficient cancellation with the radial terms restored.
The logarithm now uses the full slow velocity coefficient instead of its
radial subtraction. -/
theorem History.exterior_slow_full_log_coeff_eq_zero
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {j : ℕ} (hj : j ≤ r) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    let H := fun n ↦ ((S r).slow () n).value
    derivWithin (fun k ↦ logCoeff k (fun i ↦
        inwardRealSlowVelocity a c ℓ H i k (y : Space)) (j + 2)) (Ici a) t -
      inwardRealSlowVelocity a c ℓ H (j + 2) t (y : Space) +
      2 * ℓ * (if j = 0 then 1 else 0) +
      (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2 = 0 := by
  intro H
  have hH (i : ℕ) : ContDiffOn ℝ ∞ (fun k ↦ H i (k, (y : Space))) (Ici a) :=
    ((S r).slow () i).smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hk ↦ ⟨hk, mem_univ _⟩)
  have hs := hist.exterior_slow_residual_coeff_eq_zero P hr hfirst hj t y hy
  dsimp only at hs
  rw [two_mul_inwardSlowHeatSource_re t.property c ℓ H hH] at hs
  let b (k : ℝ) := logCoeff k (radialProfileVelocity c ℓ k) (j + 2)
  let f (k : ℝ) := logCoeff k (fun i ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)) (j + 2)
  let db := radialProfileVelocity c ℓ t (j + 2) - 2 * ℓ * (if j = 0 then 1 else 0)
  have hb : HasDerivWithinAt b db (Ici a) t := by
    have hd := (hasDerivAt_logCoeff_radialProfileVelocity_of_log_identity hc hrec ℓ
      (t : ℝ) (j + 2)).hasDerivWithinAt (s := Ici a)
    simpa only [b, db, show (j + 2 = 2) = (j = 0) from propext (by omega)] using hd
  have he : HasDerivWithinAt f
      (derivWithin (fun k ↦ f k - b k) (Ici a) t + db) (Ici a) t := by
    have hv := contDiffOn_inwardRealSlowVelocity_slice c ℓ H hH
    have hf := (contDiffOn_logCoeff_real hv (j + 2)).differentiableOn (by simp) t t.property
    have hdiff := (hf.sub hb.differentiableWithinAt).hasDerivWithinAt
    exact (hdiff.add hb).congr (fun k _ ↦ (sub_add_cancel (f k) (b k)).symm)
      (sub_add_cancel (f t) (b t)).symm
  change derivWithin f (Ici a) t - _ + _ + _ = 0
  rw [he.derivWithin (uniqueDiffOn_Ici a t t.property), inwardRealSlowVelocity,
    ite_eq_left (by omega : 2 ≤ j + 2), Nat.add_sub_cancel]
  change (-2) * _ + _ + derivWithin (fun k ↦ f k - b k) (Ici a) t = 0 at hs
  dsimp only [db]
  linarith only [hs]

/-- The exterior residual after subtraction of the completed slow coefficients.
The logarithm uses the velocity of the actual tapered graph. -/
@[expose] def exteriorSlowLogTail
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ)
    (t : ℝ) (y : UnitSphere) : ℝ :=
  let G : ℝ × ℝ × Space → ℝ := fun z ↦ Gb z.2.1 +
    inwardRadialCutoff (z.2.1 / K) * T.sphereSlow P r ε (z.2.1, z.2.2, 0)
  let R := phaseGraphRadial G
  let H := fun j ↦ (T.slow () j).value
  let V := fun i k ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)
  let F (k : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff k (fun i ↦ V i k) (j + 2)
  derivWithin (fun k ↦ inwardStationaryLog (k * R (0, k, y) - 1) - F k) (Ici a) t -
    (R (0, t, y) - t⁻¹ - ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t) +
    (inwardRadialCutoff (t / K) - 1) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        ((J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2))

/-- The heat equations remove every retained order from the slow model.
The remaining terms are the logarithm tail, the velocity replacement error,
and the radial taper applied to the linear spherical Laplacian. -/
theorem History.exteriorSlowModelRhs_eq_log_tail
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ε K : ℝ) (Gb : ℝ → ℝ) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) (ht : (t : ℝ) ≠ 0) :
    let G : ℝ × ℝ × Space → ℝ := fun z ↦ Gb z.2.1 +
      inwardRadialCutoff (z.2.1 / K) * (S r).sphereSlow P r ε (z.2.1, z.2.2, 0)
    let R := phaseGraphRadial G
    let v : ℝ × ℝ × Space := (0, t, y)
    DifferentiableAt ℝ R v → R v ≠ 0 →
    exteriorSlowModelRhs P (S r) c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb t y =
      exteriorSlowLogTail P (S r) c ℓ r ε K Gb t y := by
  intro G R v hR hR₀
  let H := fun j ↦ ((S r).slow () j).value
  let V := fun i k ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)
  let F (k : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff k (fun i ↦ V i k) (j + 2)
  let Δ (j : ℕ) := (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2
  let Dχ := inwardRadialCutoff ((t : ℝ) / K)
  let U : ℝ → ℝ := fun k ↦ R (0, k, y)
  let line (k : ℝ) : ℝ × ℝ × Space := (0, k, y)
  have hl : HasDerivAt line (0, 1, 0) (t : ℝ) :=
    (hasDerivAt_const (t : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_id' (t : ℝ)).prodMk (hasDerivAt_const (t : ℝ) (y : Space)))
  have hRF : HasFDerivAt R (fderiv ℝ R v) (line t) := hR.hasFDerivAt
  have hU : HasDerivWithinAt U (fderiv ℝ R v (0, 1, 0)) (Ici a) (t : ℝ) :=
    HasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (f := line) hRF hl.hasDerivWithinAt
  have hlog := derivWithin_inwardStationaryLog_velocity (uniqueDiffOn_Ici a t t.property)
    hU ht hR₀
  have hH (i : ℕ) : ContDiffOn ℝ ∞ (fun k ↦ H i (k, (y : Space))) (Ici a) :=
    ((S r).slow () i).smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hk ↦ ⟨hk, mem_univ _⟩)
  have hV : ∀ i, ContDiffOn ℝ ∞ (V i) (Ici a) :=
    contDiffOn_inwardRealSlowVelocity_slice c ℓ H hH
  have hF : HasDerivWithinAt F (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) (Ici a) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (((contDiffOn_logCoeff_real hV (j + 2)).differentiableOn (by simp)
        t t.property).hasDerivWithinAt.const_mul _)
  have hlogDiff : DifferentiableWithinAt ℝ
      (fun k ↦ inwardStationaryLog (k * U k - 1)) (Ici a) t := by
    have hw := (((hasDerivAt_id' (t : ℝ)).hasDerivWithinAt (s := Ici a)).mul hU).sub_const 1
    have hne : 1 + ((t : ℝ) * U t - 1) ≠ 0 := by
      rw [show 1 + ((t : ℝ) * U t - 1) = (t : ℝ) * U t by ring]
      exact mul_ne_zero ht hR₀
    exact (hw.sub ((Real.hasDerivAt_log hne).comp_hasDerivWithinAt (t : ℝ)
      (hw.const_add 1))).differentiableWithinAt
  have hb : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      (2 * derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t -
        2 * (inwardSlowHeatSource a c ℓ (fun j z ↦ (H j z : ℂ)) (j + 2) t y).re) =
      ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg (ε ^ (j + 2) * ·) ?_
    have hh := hist.exterior_slow_residual_coeff_eq_zero P hr hfirst
      (Finset.mem_range_succ_iff.mp hj) t y hy
    change (-2) * derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t + Δ j +
      2 * (inwardSlowHeatSource a c ℓ (fun i z ↦ (H i z : ℂ))
        (j + 2) t (y : Space)).re = 0 at hh
    linarith only [hh]
  have hsub : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t) +
      2 * (ε ^ 2 * ℓ) + ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j = 0 := by
    have hz : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * ℓ * (if j = 0 then 1 else 0)) = 2 * (ε ^ 2 * ℓ) := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ r))]
      · simp only [ite_true, mul_one, Nat.zero_add]; ring
      · intro j _ hj
        rw [ite_eq_right hj, mul_zero, mul_zero]
    rw [← hz, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have he := hist.exterior_slow_full_log_coeff_eq_zero P hr hfirst hc hrec
      (Finset.mem_range_succ_iff.mp hj) t y hy
    change derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t -
      V (j + 2) t + 2 * ℓ * (if j = 0 then 1 else 0) + Δ j = 0 at he
    rw [← mul_sub, ← mul_add, ← mul_add, he, mul_zero]
  unfold exteriorSlowModelRhs exteriorSlowLogTail
  change ((t : ℝ) - 1 / U t) * fderiv ℝ R v (0, 1, 0) + 0 * U t +
    2 * (ε ^ 2 * ℓ) + Dχ * _ =
    derivWithin (fun k ↦ inwardStationaryLog (k * U k - 1) - F k) (Ici a) t -
      (U t - (t : ℝ)⁻¹ - _) + (Dχ - 1) * _
  rw [hb, hlog, derivWithin_fun_sub hlogDiff hF.differentiableWithinAt, hF.derivWithin (uniqueDiffOn_Ici a t t.property),
    one_div]
  linarith only [hsub]

/-- Strict spatial separation gives equality of all pulled-back mixed jets
with the explicit logarithmic remainder on the closed inward slab. -/
theorem History.iteratedFDerivWithin_exteriorSlowModelRhs_eq_log_tail
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    (ε K : ℝ) (Gb : ℝ → ℝ) (κ : E → Ici a) (y : E → UnitSphere)
    (hx : x ∈ s) (ha : 0 < a)
    (hy : ContinuousWithinAt (fun z ↦ (y z : Space)) s x)
    (hsep : ∀ k, 4 * D / J < dist (y x : Space) (P.centers k : Space))
    (n : ℕ) :
    let G : ℝ × ℝ × Space → ℝ := fun z ↦ Gb z.2.1 +
      inwardRadialCutoff (z.2.1 / K) * (S r).sphereSlow P r ε (z.2.1, z.2.2, 0)
    let R := phaseGraphRadial G
    (∀ z ∈ s, DifferentiableAt ℝ R (0, κ z, y z)) →
    (∀ z ∈ s, R (0, κ z, y z) ≠ 0) →
    iteratedFDerivWithin ℝ n
      (fun z ↦ exteriorSlowModelRhs P (S r) c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb (κ z) (y z)) s x =
      iteratedFDerivWithin ℝ n
        (fun z ↦ exteriorSlowLogTail P (S r) c ℓ r ε K Gb (κ z) (y z)) s x := by
  intro G R hR hR₀
  have hloc : ∀ᶠ z in 𝓝[s] x, ∀ k, 4 * D / J < dist (y z : Space) (P.centers k : Space) := by
    rw [Filter.eventually_all]
    intro k
    exact (hy.dist continuousWithinAt_const).eventually (Ioi_mem_nhds (hsep k))
  have he (z : E) (hz : z ∈ s)
      (hz' : ∀ k, 4 * D / J ≤ dist (y z : Space) (P.centers k : Space)) :=
    hist.exteriorSlowModelRhs_eq_log_tail P hr hfirst hc hrec ε K Gb (κ z) (y z)
      (fun k ↦ hz' k) (ha.trans_le (κ z).property).ne' (hR z hz) (hR₀ z hz)
  have hEq : (fun z ↦ exteriorSlowModelRhs P (S r) c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb (κ z) (y z)) =ᶠ[𝓝[s] x]
      (fun z ↦ exteriorSlowLogTail P (S r) c ℓ r ε K Gb (κ z) (y z)) := by
    filter_upwards [hloc, self_mem_nhdsWithin] with z hz hz'
    exact he z hz' (fun k ↦ (hz k).le)
  exact hEq.iteratedFDerivWithin_eq (he x hx (fun k ↦ (hsep k).le)) n

/-- The linear velocity discrepancy in the exterior logarithm identity is
exactly the sum of the radial Taylor replacement and the differentiated taper
error when the highest completed velocity order is even. -/
theorem exteriorSlow_velocity_sub_retained_eq_radial_add_taper
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ ε K : ℝ) {r m : ℕ} (hm : 2 * m = r + 2)
    {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    {t : ℝ} (ht : a ≤ t) (ht₀ : 0 < t) (y : UnitSphere) :
    let H := fun j ↦ (T.slow () j).value
    let U (z : ℝ × Space) := T.sphereSlow P r ε (z.1, z.2, 0)
    let G : ℝ × ℝ × Space → ℝ := fun z ↦ inwardTaperedGraph K Gb U z.2
    DifferentiableAt ℝ G (0, t, y) → DifferentiableAt ℝ Gb t →
    phaseGraphRadial G (0, t, y) - t⁻¹ -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        inwardRealSlowVelocity a c ℓ H (j + 2) t (y : Space)) =
      (2 * deriv Gb t - 2 * deriv (inwardRadialTaylorPotential c ℓ ε m) t) +
        inwardGraphRadial a (fun p ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p) (t, y) := by
  intro H U G hG hGb'
  have hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) :=
    (T.contDiffOn_sphereSlow P r ε).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hq ↦ ⟨hq.1, mem_univ _⟩)
  let F (z : ℝ × Space) := (inwardRadialCutoff (z.1 / K) - 1) * U z
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub
      contDiff_const).contDiffOn.mul hU
  have hGt : ContDiffOn ℝ ∞ (inwardTaperedGraph K Gb U) (Ici a ×ˢ univ) :=
    contDiffOn_inwardTaperedGraph hGb hU
  have hslab : ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × Space) ↦ G (p.2.1, p.1, p.2.2)) (Ici a ×ˢ univ) :=
    hGt.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
  have hline (A : ℝ × Space → ℝ) (hA : ContDiffOn ℝ ∞ A (Ici a ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun s ↦ A (s, (y : Space))) (Ici a) :=
    hA.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs ↦ ⟨hs, mem_univ _⟩)
  have hU' : HasDerivWithinAt (fun s ↦ U (s, (y : Space)))
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t) (Ici a) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ by
      have hd := (hline (H j) (T.slow () j).smooth).differentiableOn (by simp) t ht
      exact hd.hasDerivWithinAt.const_mul _
  have hu : phaseGraphRadial G (0, t, y) =
      2 * deriv Gb t + 2 * derivWithin (fun s ↦ U (s, (y : Space))) (Ici a) t +
      inwardGraphRadial a F (t, y) := by
    rw [← inwardGraphRadial_eq_phaseGraphRadial ht hG hslab,
      inwardGraphRadial_eq_derivWithin hslab ht (0, (y : Space)),
      inwardGraphRadial_eq_derivWithin hF ht (y : Space)]
    have heq : (fun s : ℝ ↦ G (0, s, y)) =
        (fun s : ℝ ↦ Gb s + U (s, y) + F (s, y)) := by
      funext s
      change Gb s + inwardRadialCutoff (s / K) * U (s, y) =
        Gb s + U (s, y) + (inwardRadialCutoff (s / K) - 1) * U (s, y)
      ring
    have hFd := ((hline F hF).differentiableOn (by simp) t ht).hasDerivWithinAt
    have hd := ((hGb'.hasDerivAt.hasDerivWithinAt (s := Ici a)).add hU').add hFd
    change HasDerivWithinAt (fun s : ℝ ↦ Gb s + U (s, y) + F (s, y)) _ (Ici a) t at hd
    rw [heq, hd.derivWithin (uniqueDiffOn_Ici a t ht),
      hU'.derivWithin (uniqueDiffOn_Ici a t ht)]
    ring
  have hrad := two_mul_deriv_inwardRadialTaylorPotential_eq_sum hc ℓ ε m ht₀
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), ε ^ i * radialProfileVelocity c ℓ t i =
      ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * radialProfileVelocity c ℓ t (j + 2) := by
    rw [hm, show r + 2 + 1 = (r + 1) + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ',
      radialProfileVelocity_eq_zero_of_lt_two _ _ _ (by decide : 0 < 2),
      radialProfileVelocity_eq_zero_of_lt_two _ _ _ (by decide : 1 < 2)]
    simp only [mul_zero, add_zero, Nat.add_assoc]
  rw [hsum] at hrad
  rw [hu, hrad, hU'.derivWithin (uniqueDiffOn_Ici a t ht)]
  have hs : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      inwardRealSlowVelocity a c ℓ H (j + 2) t (y : Space) =
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * radialProfileVelocity c ℓ t (j + 2)) +
      2 * ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inwardRealSlowVelocity, ite_eq_left (by omega : 2 ≤ j + 2), Nat.add_sub_cancel]
    ring
  rw [hs]
  ring

/-- The radial taper changes the finite slow potential and its actual radial
velocity by any prescribed power when the history has the corresponding
weighted physical-scale slow jet bound. -/
theorem exists_inwardSlow_radial_taper_error_le (r n : ℕ) (A : ℝ) :
    ∃ h : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {a aStar J D d ε B : ℝ} {N Λ : ℕ}
        (P : InwardPacketData N Λ aStar J D d)
        (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)),
        0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ a →
        (∀ j ≤ r, ∀ i (w : List (Fin 3 × Fin 3)), i + w.length ≤ 2 * n + 1 →
          ∀ t ≥ a, ∀ y : UnitSphere,
          |scaledSphereWord J w (fun x ↦ iteratedDerivWithin i
            (fun s ↦ (T.slow () j).value (s, x)) (Ici a) t) y| ≤
            B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
              (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
        ∀ (w : List (Fin 3 × Fin 3)) (i : ℕ), i + w.length ≤ n →
        ∀ t ≥ a, ∀ y : UnitSphere,
          let F := fun q : ℝ × Space ↦ (inwardRadialCutoff (q.1 / radialCut ε) - 1) *
            T.sphereSlow P r ε (q.1, q.2, 0)
          |iteratedDerivWithin i (fun s ↦ scaledSphereWord J w
            (fun x ↦ F (s, (x : Space))) y) (Ici a) t| ≤ C * B * ε ^ A ∧
          |iteratedDerivWithin i (fun s ↦ scaledSphereWord J w
            (fun x ↦ inwardGraphRadial a F (s, (x : Space))) y) (Ici a) t| ≤ C * B * ε ^ A := by
  let loss : ℝ := ((8 * r + 2 : ℕ) : ℝ) / 128
  obtain ⟨h, C, hC, hcut⟩ := exists_bound_inwardRadialCutoff_scaledSphereWord_errors n loss A
  refine ⟨h, C * (r + 1), by positivity, ?_⟩
  intro a aStar J D d ε B N Λ P T hε hε₁ hB ha hb w i hi t ht y
  let U := fun q : ℝ × Space ↦ T.sphereSlow P r ε (q.1, q.2, 0)
  have hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) :=
    (T.contDiffOn_sphereSlow P r ε).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hq ↦ ⟨hq.1, mem_univ _⟩)
  have hD : 1 ≤ ε ^ (-1 / 128 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hP : (ε ^ (-1 / 128 : ℝ)) ^ (8 * r + 2) = ε ^ (-loss) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    simp only [loss]
    ring
  have hbudget (l : ℕ) (hl : l + w.length ≤ 2 * n + 1) :
      |iteratedDerivWithin l (fun s ↦ scaledSphereWord J w
        (fun x ↦ U (s, (x : Space))) y) (Ici a) t| ≤
        ((r + 1 : ℝ) * B) * ε ^ (-loss) /
          (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h := by
    let G (j : ℕ) := (T.slow () j).value
    let f (j : ℕ) (s : ℝ) := scaledSphereWord J w (fun x ↦ G j (s, (x : Space))) y
    have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) (Ici a) :=
      contDiffOn_inward_scaledSphereWord (T.slow () j).smooth w y
    have he : EqOn (fun s ↦ scaledSphereWord J w
        (fun x ↦ U (s, (x : Space))) y)
        (fun s ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * f j s) (Ici a) := by
      intro s hs
      have hG (j : ℕ) : ContDiff ℝ ∞ (fun x : Space ↦ ε ^ (j + 2) * G j (s, x)) :=
        contDiff_const.mul ((T.slow () j).smooth.comp_contDiff
          (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨hs, mem_univ x⟩))
      change scaledSphereWord J w (fun x ↦
        ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * G j (s, x)) y = _
      rw [scaledSphereWord_restrict J w (ContDiff.sum fun j _ ↦ hG j),
        scaledAngularWord_finset_sum _ J w (fun j _ ↦ hG j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrew := congrFun (scaledSphereWord_restrict J w (hG j)) y
      rw [← hrew, scaledSphereWord_const_mul]
    rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Ici a)
      (fun j _ ↦ ((contDiffOn_const.mul (hf j)) t ht).of_le (by simp))]
    simp only [iteratedDerivWithin_const_mul_field]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (r + 1), B * ε ^ (-loss) /
          (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr := Finset.mem_range_succ_iff.mp hj
        have hh := hb j hjr l w hl t ht y
        rw [scaledSphereWord_iteratedDerivWithin_comm (T.slow () j).smooth
          (fun _ _ _ ↦ rfl) l w ht y] at hh
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hε.le hε₁)).trans
          (hh.trans ?_)
        rw [← hP]
        gcongr
        exact pow_nonneg (by have := le_trans ha ht; positivity) _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add,
          Nat.cast_one]; ring
  have hi' : i ≤ n := by omega
  have hfull (b : ℕ) (hb' : b ≤ n + 1) :
      |iteratedDerivWithin b (fun s ↦ scaledSphereWord J w
        (fun x ↦ U (s, (x : Space))) y) (Ici a) t| ≤
        ((r + 1 : ℝ) * B) * ε ^ (-loss) /
          (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h :=
    hbudget b (by omega)
  have he := hcut (U := U) hε hε₁ (show 0 ≤ (r + 1 : ℝ) * B by positivity)
    hU w y ht (fun _ ↦ hfull) i hi'
  have hK : radialCut ε = ε ^ (-1 / 32 : ℝ) := by
    rw [radialCut, neg_div]
  rw [hK]
  have hCB : C * ((r + 1 : ℝ) * B) = (C * (r + 1)) * B := (mul_assoc _ _ _).symm
  simpa only [hCB, U] using he

/-- The spherical Laplacian term of the radial taper error has arbitrarily
small mixed jets. Two additional angular derivatives suffice before applying
the weighted taper estimate. -/
theorem exists_inwardSlow_radial_taper_laplacian_le (r n : ℕ) (A : ℝ) :
    ∃ h : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {a aStar J D d ε B : ℝ} {N Λ : ℕ}
        (P : InwardPacketData N Λ aStar J D d)
        (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)),
        0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ a →
        (∀ j ≤ r, ∀ i (w : List (Fin 3 × Fin 3)), i + w.length ≤ 2 * (n + 2) + 1 →
          ∀ t ≥ a, ∀ y : UnitSphere,
          |scaledSphereWord J w (fun x ↦ iteratedDerivWithin i
            (fun s ↦ (T.slow () j).value (s, x)) (Ici a) t) y| ≤
            B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
              (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
        ∀ (w : List (Fin 3 × Fin 3)) (i : ℕ), i + w.length ≤ n →
        ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin i (fun s ↦ scaledSphereWord J w
            (fun x ↦ (inwardRadialCutoff (s / radialCut ε) - 1) *
              (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
                ((J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ (T.slow () j).value (s, z)) x / 2))) y)
            (Ici a) t| ≤ C * B * ε ^ A := by
  obtain ⟨h, C, hC, hcut⟩ := exists_inwardSlow_radial_taper_error_le r (n + 2) A
  refine ⟨h, (9 / 4 : ℝ) * C, by positivity, ?_⟩
  intro a aStar J D d ε B N Λ P T hε hε₁ hB ha hb w i hi t ht y
  let F (q : ℝ × Space) := (inwardRadialCutoff (q.1 / radialCut ε) - 1) *
    T.sphereSlow P r ε (q.1, q.2, 0)
  let taperFactor (s : ℝ) := inwardRadialCutoff (s / radialCut ε) - 1
  let H := fun j ↦ (T.slow () j).value
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const _)).sub
      contDiff_const).contDiffOn.mul
      ((T.contDiffOn_sphereSlow P r ε).comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        (fun _ hq ↦ ⟨hq.1, mem_univ _⟩))
  have he (s : ℝ) (hs : a ≤ s) :
      (fun x : UnitSphere ↦ (J ^ 2)⁻¹ *
        sphereLaplacian (fun z ↦ F (s, (z : Space))) x / 2) =
      fun x : UnitSphere ↦ taperFactor s * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        ((J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H j (s, z)) x / 2)) := by
    let u (j : ℕ) (x : Space) := ε ^ (j + 2) * H j (s, x)
    have hu (j : ℕ) : ContDiff ℝ ∞ (fun x : Space ↦ H j (s, x)) :=
      (T.slow () j).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x ↦ ⟨hs, mem_univ x⟩)
    have hf (j : ℕ) : ContDiff ℝ ∞ (u j) := contDiff_const.mul (hu j)
    have hg : ContDiff ℝ ∞ (fun x ↦ ∑ j ∈ Finset.range (r + 1), u j x) :=
      ContDiff.sum fun j _ ↦ hf j
    have hgs : ContDiff ℝ ∞ (fun x : Space ↦ F (s, x)) :=
      hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨hs, mem_univ x⟩)
    funext x
    rw [sphereLaplacian_restrict hgs x]
    change (J ^ 2)⁻¹ * sphericalLaplaceAt
      (fun z ↦ taperFactor s * ∑ j ∈ Finset.range (r + 1), u j z) x / 2 = _
    rw [sphericalLaplaceAt_const_mul _ (hg.contDiffAt.of_le (by simp)),
      sphericalLaplaceAt_finset_sum _ (fun j _ ↦ (hf j).contDiffAt.of_le (by simp))]
    simp only [u]
    simp_rw [sphericalLaplaceAt_const_mul _ ((hu _).contDiffAt.of_le (by simp)),
      ← sphereLaplacian_restrict (hu _) x]
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hw : EqOn
      (fun s ↦ scaledSphereWord J w
        (fun x ↦ taperFactor s * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
          ((J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H j (s, z)) x / 2))) y)
      (fun s ↦ scaledSphereWord J w
        (fun x ↦ (J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ F (s, (z : Space))) x / 2) y)
      (Ici a) := fun s hs ↦ congrArg (fun f ↦ scaledSphereWord J w f y) (he s hs).symm
  change |iteratedDerivWithin i (fun s ↦ scaledSphereWord J w
    (fun x ↦ taperFactor s * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      ((J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H j (s, z)) x / 2))) y) (Ici a) t| ≤ _
  rw [iteratedDerivWithin_congr hw ht]
  refine (abs_iteratedDerivWithin_scaledSphereWord_half_laplacian_le hF i w ht y (B := C * B * ε ^ A) ?_).trans_eq ?_
  · intro ij
    exact (hcut P T hε hε₁ hB ha hb (w ++ [ij, ij]) i
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) t ht y).1
  · ring


end InwardSequenceStage

end

end NLW

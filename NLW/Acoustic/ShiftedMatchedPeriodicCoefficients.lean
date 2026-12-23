module

public import NLW.Acoustic.ShiftedPeriodicPhysicalReadback

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Matched complementary charts and coefficients for shifted periodic solves

Proposition 5.3 and Section 6.5, Theorem 3(i). Constructs explicit complementary physical polar
charts on `BallForcingDomain R` and `ShellForcingDomain a b`, proves their exact radial Jacobian
identities and one-dimensional radial change-of-variables formulas, proves adjoint convergence of
seam-normalized regularizers from operator-norm convergence, constructs a matched `L∞` coefficient
array covering the solver domain with no open dead annulus, and restates
`ShiftedPeriodicPhysicalReadback.exists_orderIndexed_periodicEnergySolvers_of_physicalReadback` with
`hbcov`, `hxcov`, `hbAdj`, `hxAdj`, and `hsplitId` discharged for these objects.

Because `BallForcingDomain R` and `ShellForcingDomain a b` use closed radial
intervals while the consumer requires pointwise inclusion in complementary sets
`s` and `sᶜ`, the shell chart redirects the measure-zero seam `{x = a}` into
`sᶜ`; this preserves measurability and leaves the pushforward measure
unchanged.

Remaining inputs not constructed here are: the setwise/integral Jacobian
identities `hbjac` and `hxjac` (whose one-dimensional radial parts are proved
in `lintegral_matchedBallRadialMap` and `lintegral_matchedShellRadialMap`), the
order-indexed radial solver `G`/`hG`, the paired-test density `hpairDense`, the
dense signed native estimate `hpair`, the left-inverse chart readback `hagree`,
and the ball/shell weak pairing decomposition feeding
`matchedPeriodicCoefficientArray_hsplitId`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space

section RadialCharts

/-- Primitive of `3 * sinh(r)^2`, vanishing at the origin. -/
@[expose] noncomputable def matchedBallRadialPrimitive (r : ℝ) : ℝ :=
  3 * (Real.sinh (2 * r) / 4 - r / 2)

/-- The radial component of the physical ball chart mapping `[0, R]` into
Euclidean radius so that `r ↦ matchedBallRadialMap r` pulls back `s^2 ds` to
`sinh(r)^2 dr`. -/
@[expose] noncomputable def matchedBallRadialMap (r : ℝ) : ℝ :=
  (matchedBallRadialPrimitive r) ^ (1 / 3 : ℝ)

/-- Euclidean radius of the ball/shell seam corresponding to `r = R`. -/
@[expose] noncomputable def matchedBallSeamRadius (R : ℝ) : ℝ :=
  matchedBallRadialMap R

/-- The radial component of the physical shell chart mapping `[a, b]` into
Euclidean radius so that `x ↦ matchedShellRadialMap R a S x` pulls back
`s^2 ds` to `S^2 dx`. -/
@[expose] noncomputable def matchedShellRadialMap (R a S x : ℝ) : ℝ :=
  (matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x - a)) ^ (1 / 3 : ℝ)

/-- Outer Euclidean radius of the matched solver domain corresponding to
`x = b`. -/
@[expose] noncomputable def matchedShellOuterRadius (R a b S : ℝ) : ℝ :=
  matchedShellRadialMap R a S b

/-- Closed inverse of `matchedShellRadialMap R a S` on the shell interval. -/
@[expose] noncomputable def matchedShellRadialInv (R a S t : ℝ) : ℝ :=
  a + (t ^ 3 - matchedBallSeamRadius R ^ 3) / (3 * S ^ 2)

theorem matchedBallRadialPrimitive_zero : matchedBallRadialPrimitive 0 = 0 := by
  simp [matchedBallRadialPrimitive]

theorem hasDerivAt_matchedBallRadialPrimitive (r : ℝ) :
    HasDerivAt matchedBallRadialPrimitive (3 * Real.sinh r ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (Real.cosh (2 * r) * 2) r :=
    (Real.hasDerivAt_sinh (2 * r)).comp r (hasDerivAt_const_mul (2 : ℝ))
  have h2 : HasDerivAt matchedBallRadialPrimitive
      (3 * (Real.cosh (2 * r) * 2 / 4 - 1 / 2)) r :=
    ((h1.div_const 4).sub ((hasDerivAt_id r).div_const 2)).const_mul 3
  refine h2.congr_deriv ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  have he1 : Real.exp (2 * r) = Real.exp r * Real.exp r := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [he1, he2]
  calc
    3 * ((Real.exp r * Real.exp r + Real.exp (-r) * Real.exp (-r)) / 2 * 2 / 4 - 1 / 2)
      = 3 * ((Real.exp r * Real.exp r - 2 * 1 + Real.exp (-r) * Real.exp (-r)) / 4) := by ring
    _ = 3 * ((Real.exp r * Real.exp r - 2 * (Real.exp r * Real.exp (-r)) +
          Real.exp (-r) * Real.exp (-r)) / 4) := by rw [he3]
    _ = 3 * ((Real.exp r - Real.exp (-r)) / 2) ^ 2 := by ring

theorem continuous_matchedBallRadialPrimitive : Continuous matchedBallRadialPrimitive :=
  continuous_const.mul
    (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const 4).sub
      (continuous_id.div_const 2))

theorem strictMonoOn_matchedBallRadialPrimitive :
    StrictMonoOn matchedBallRadialPrimitive (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    continuous_matchedBallRadialPrimitive.continuousOn fun r hr => ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_matchedBallRadialPrimitive r).deriv]
  exact mul_pos (by norm_num) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hr))

theorem matchedBallRadialPrimitive_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ matchedBallRadialPrimitive r := by
  rw [← matchedBallRadialPrimitive_zero]
  exact strictMonoOn_matchedBallRadialPrimitive.monotoneOn (by simp) hr hr

theorem matchedBallRadialPrimitive_pos {r : ℝ} (hr : 0 < r) :
    0 < matchedBallRadialPrimitive r := by
  rw [← matchedBallRadialPrimitive_zero]
  exact strictMonoOn_matchedBallRadialPrimitive (by simp) hr.le hr

theorem matchedBallRadialMap_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ matchedBallRadialMap r :=
  Real.rpow_nonneg (matchedBallRadialPrimitive_nonneg hr) _

theorem matchedBallRadialMap_pos {r : ℝ} (hr : 0 < r) :
    0 < matchedBallRadialMap r :=
  Real.rpow_pos_of_pos (matchedBallRadialPrimitive_pos hr) _

theorem matchedBallRadialMap_zero : matchedBallRadialMap 0 = 0 := by
  simp [matchedBallRadialMap, matchedBallRadialPrimitive_zero]

theorem matchedBallRadialMap_pow_three {r : ℝ} (hr : 0 ≤ r) :
    matchedBallRadialMap r ^ 3 = matchedBallRadialPrimitive r := by
  unfold matchedBallRadialMap
  rw [← Real.rpow_natCast, ← Real.rpow_mul (matchedBallRadialPrimitive_nonneg hr)]
  norm_num

theorem continuous_matchedBallRadialMap : Continuous matchedBallRadialMap :=
  (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
    continuous_matchedBallRadialPrimitive

theorem strictMonoOn_matchedBallRadialMap :
    StrictMonoOn matchedBallRadialMap (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  exact Real.rpow_lt_rpow (matchedBallRadialPrimitive_nonneg hr₁)
    (strictMonoOn_matchedBallRadialPrimitive hr₁ hr₂ hlt) (by norm_num)

theorem hasDerivAt_matchedBallRadialMap {r : ℝ} (hr : 0 < r) :
    HasDerivAt matchedBallRadialMap (Real.sinh r ^ 2 / matchedBallRadialMap r ^ 2) r := by
  have hp : 0 < matchedBallRadialPrimitive r := matchedBallRadialPrimitive_pos hr
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hp.ne')).comp r
    (hasDerivAt_matchedBallRadialPrimitive r)
  refine h.congr_deriv ?_
  have hsq : matchedBallRadialMap r ^ 2 ≠ 0 := (pow_pos (matchedBallRadialMap_pos hr) 2).ne'
  rw [eq_div_iff hsq]
  unfold matchedBallRadialMap
  have hpow : matchedBallRadialPrimitive r ^ ((1 / 3 : ℝ) - 1) *
      (matchedBallRadialPrimitive r ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    norm_num
  calc
    1 / 3 * matchedBallRadialPrimitive r ^ ((1 / 3 : ℝ) - 1) * (3 * Real.sinh r ^ 2) *
        (matchedBallRadialPrimitive r ^ (1 / 3 : ℝ)) ^ 2
      = Real.sinh r ^ 2 * (matchedBallRadialPrimitive r ^ ((1 / 3 : ℝ) - 1) *
          (matchedBallRadialPrimitive r ^ (1 / 3 : ℝ)) ^ 2) := by ring
    _ = Real.sinh r ^ 2 := by rw [hpow, mul_one]

/-- Exact one-dimensional radial Jacobian identity for the ball chart. -/
theorem matchedBallRadialMap_jacobian {r : ℝ} (hr : 0 < r) :
    matchedBallRadialMap r ^ 2 * (Real.sinh r ^ 2 / matchedBallRadialMap r ^ 2) =
      Real.sinh r ^ 2 :=
  mul_div_cancel₀ _ (pow_pos (matchedBallRadialMap_pos hr) 2).ne'

theorem continuous_matchedShellRadialMap (R a S : ℝ) :
    Continuous (matchedShellRadialMap R a S) :=
  (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))

theorem matchedShellRadialMap_nonneg {R a S x : ℝ} (hR : 0 ≤ R) (hx : a ≤ x) :
    0 ≤ matchedShellRadialMap R a S x := by
  refine Real.rpow_nonneg ?_ _
  have h1 : 0 ≤ matchedBallSeamRadius R ^ 3 := pow_nonneg (matchedBallRadialMap_nonneg hR) 3
  have h2 : 0 ≤ 3 * S ^ 2 * (x - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  linarith

theorem matchedShellRadialMap_pos {R a S x : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) (hx : a < x) :
    0 < matchedShellRadialMap R a S x := by
  refine Real.rpow_pos_of_pos ?_ _
  have h1 : 0 ≤ matchedBallSeamRadius R ^ 3 := pow_nonneg (matchedBallRadialMap_nonneg hR) 3
  have h2 : 0 < 3 * S ^ 2 * (x - a) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hS)) (sub_pos.mpr hx)
  linarith

theorem matchedShellRadialMap_pow_three {R a S x : ℝ} (hR : 0 ≤ R) (hx : a ≤ x) :
    matchedShellRadialMap R a S x ^ 3 = matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x - a) := by
  unfold matchedShellRadialMap
  rw [← Real.rpow_natCast, ← Real.rpow_mul]
  · norm_num
  · have h1 : 0 ≤ matchedBallSeamRadius R ^ 3 := pow_nonneg (matchedBallRadialMap_nonneg hR) 3
    have h2 : 0 ≤ 3 * S ^ 2 * (x - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    linarith

theorem matchedShellRadialMap_seam_lt {R a S x : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) (hx : a < x) :
    matchedBallSeamRadius R < matchedShellRadialMap R a S x := by
  have hlt : matchedBallSeamRadius R ^ 3 < matchedShellRadialMap R a S x ^ 3 := by
    rw [matchedShellRadialMap_pow_three hR hx.le]
    have h2 : 0 < 3 * S ^ 2 * (x - a) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hS)) (sub_pos.mpr hx)
    linarith
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (matchedShellRadialMap_nonneg hR hx.le) hle 3
  linarith

theorem strictMonoOn_matchedShellRadialMap {R a S : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) :
    StrictMonoOn (matchedShellRadialMap R a S) (Ici a) := by
  intro x₁ hx₁ x₂ _ hlt
  have h1 : 0 ≤ matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x₁ - a) := by
    have ha : 0 ≤ matchedBallSeamRadius R ^ 3 := pow_nonneg (matchedBallRadialMap_nonneg hR) 3
    have hb : 0 ≤ 3 * S ^ 2 * (x₁ - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hx₁)
    linarith
  have h2 : matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x₁ - a) <
      matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x₂ - a) := by
    have hc : 0 < 3 * S ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hS)
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt a) hc]
  exact Real.rpow_lt_rpow h1 h2 (by norm_num)

theorem hasDerivAt_matchedShellRadialMap {R a S x : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) (hx : a < x) :
    HasDerivAt (matchedShellRadialMap R a S) (S ^ 2 / matchedShellRadialMap R a S x ^ 2) x := by
  set u := matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (x - a)
  have hu : 0 < u := by
    have h1 : 0 ≤ matchedBallSeamRadius R ^ 3 := pow_nonneg (matchedBallRadialMap_nonneg hR) 3
    have h2 : 0 < 3 * S ^ 2 * (x - a) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hS)) (sub_pos.mpr hx)
    linarith
  have hsub : HasDerivAt (fun t : ℝ => t - a) 1 x :=
    (hasDerivAt_id x).sub_const a
  have hmul : HasDerivAt (fun t : ℝ => 3 * S ^ 2 * (t - a)) (3 * S ^ 2) x := by
    simpa only [mul_one] using hsub.const_mul (3 * S ^ 2)
  have hlin : HasDerivAt (fun t : ℝ => matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (t - a))
      (3 * S ^ 2) x :=
    hmul.const_add (matchedBallSeamRadius R ^ 3)
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hu.ne')).comp x hlin
  refine h.congr_deriv ?_
  have hsq : matchedShellRadialMap R a S x ^ 2 ≠ 0 :=
    (pow_pos (matchedShellRadialMap_pos hR hS hx) 2).ne'
  rw [eq_div_iff hsq]
  have hpow : u ^ ((1 / 3 : ℝ) - 1) * (u ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    norm_num
  change 1 / 3 * u ^ ((1 / 3 : ℝ) - 1) * (3 * S ^ 2) * (u ^ (1 / 3 : ℝ)) ^ 2 = S ^ 2
  calc
    1 / 3 * u ^ ((1 / 3 : ℝ) - 1) * (3 * S ^ 2) * (u ^ (1 / 3 : ℝ)) ^ 2
      = S ^ 2 * (u ^ ((1 / 3 : ℝ) - 1) * (u ^ (1 / 3 : ℝ)) ^ 2) := by ring
    _ = S ^ 2 := by rw [hpow, mul_one]

/-- Exact one-dimensional radial Jacobian identity for the shell chart. -/
theorem matchedShellRadialMap_jacobian {R a S x : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) (hx : a < x) :
    matchedShellRadialMap R a S x ^ 2 * (S ^ 2 / matchedShellRadialMap R a S x ^ 2) = S ^ 2 :=
  mul_div_cancel₀ _ (pow_pos (matchedShellRadialMap_pos hR hS hx) 2).ne'

/-- Left inverse identity for the shell radial map. -/
theorem matchedShellRadialInv_leftInverse {R a S x : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0) (hx : a ≤ x) :
    matchedShellRadialInv R a S (matchedShellRadialMap R a S x) = x := by
  rw [matchedShellRadialInv, matchedShellRadialMap_pow_three hR hx]
  have hden : 3 * S ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hS)
  field_simp [hden]
  ring

/-- Right inverse identity for the shell radial map on radii at or above the seam. -/
theorem matchedShellRadialInv_rightInverse {R a S t : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0)
    (ht : matchedBallSeamRadius R ≤ t) :
    matchedShellRadialMap R a S (matchedShellRadialInv R a S t) = t := by
  have ht0 : 0 ≤ t := (matchedBallRadialMap_nonneg hR).trans ht
  have hden : 3 * S ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hS)
  have he : matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (matchedShellRadialInv R a S t - a) = t ^ 3 := by
    rw [matchedShellRadialInv]
    field_simp [hden]
    ring
  unfold matchedShellRadialMap
  rw [he, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht0]
  norm_num

/-- One-dimensional radial change-of-variables for the ball chart. -/
theorem lintegral_matchedBallRadialMap {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ≥0∞} :
    (∫⁻ s in Ioo 0 (matchedBallSeamRadius R), g s * ENNReal.ofReal (s ^ 2) ∂volume) =
      ∫⁻ r in Ioo 0 R, g (matchedBallRadialMap r) * ENNReal.ofReal (Real.sinh r ^ 2) ∂volume := by
  have himg : matchedBallRadialMap '' Ioo 0 R = Ioo 0 (matchedBallSeamRadius R) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨matchedBallRadialMap_pos hr.1,
        strictMonoOn_matchedBallRadialMap hr.1.le hR.le hr.2⟩
    · intro hs
      have hs3 : s ^ 3 ∈ Ioo 0 (matchedBallRadialPrimitive R) := by
        refine ⟨pow_pos hs.1 3, ?_⟩
        rw [← matchedBallRadialMap_pow_three hR.le]
        exact pow_lt_pow_left₀ hs.2 hs.1.le (by decide)
      have hiv := intermediate_value_Ioo hR.le continuous_matchedBallRadialPrimitive.continuousOn
      rw [matchedBallRadialPrimitive_zero] at hiv
      obtain ⟨r, hr, hpr⟩ := hiv hs3
      refine ⟨r, hr, ?_⟩
      unfold matchedBallRadialMap
      rw [hpr, ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.1.le]
      norm_num
  rw [← himg]
  have hderiv : ∀ r ∈ Ioo 0 R,
      HasDerivWithinAt matchedBallRadialMap (Real.sinh r ^ 2 / matchedBallRadialMap r ^ 2)
        (Ioo 0 R) r := fun r hr => (hasDerivAt_matchedBallRadialMap hr.1).hasDerivWithinAt
  have hsub : Ioo (0 : ℝ) R ⊆ Ici 0 := fun _ hr => hr.1.le
  have hinj : InjOn matchedBallRadialMap (Ioo 0 R) :=
    (strictMonoOn_matchedBallRadialMap.mono hsub).injOn
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun s => g s * ENNReal.ofReal (s ^ 2))
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hd : 0 ≤ Real.sinh r ^ 2 / matchedBallRadialMap r ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg hd, mul_comm (ENNReal.ofReal _), mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), matchedBallRadialMap_jacobian hr.1]

/-- One-dimensional radial change-of-variables for the shell chart. -/
theorem lintegral_matchedShellRadialMap {R a b S : ℝ} (hR : 0 ≤ R) (hab : a < b) (hS : S ≠ 0)
    {g : ℝ → ℝ≥0∞} :
    (∫⁻ s in Ioo (matchedBallSeamRadius R) (matchedShellOuterRadius R a b S),
        g s * ENNReal.ofReal (s ^ 2) ∂volume) =
      ∫⁻ x in Ioo a b, g (matchedShellRadialMap R a S x) * ENNReal.ofReal (S ^ 2) ∂volume := by
  have himg : matchedShellRadialMap R a S '' Ioo a b =
      Ioo (matchedBallSeamRadius R) (matchedShellOuterRadius R a b S) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨matchedShellRadialMap_seam_lt hR hS hx.1,
        strictMonoOn_matchedShellRadialMap hR hS hx.1.le hab.le hx.2⟩
    · intro hs
      refine ⟨matchedShellRadialInv R a S s, ?_,
        matchedShellRadialInv_rightInverse hR hS hs.1.le⟩
      have hden : 0 < 3 * S ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hS)
      have hs1 : matchedBallSeamRadius R ^ 3 < s ^ 3 :=
        pow_lt_pow_left₀ hs.1 (matchedBallRadialMap_nonneg hR) (by decide)
      have hs2 : s ^ 3 < matchedBallSeamRadius R ^ 3 + 3 * S ^ 2 * (b - a) := by
        rw [← matchedShellRadialMap_pow_three hR hab.le]
        exact pow_lt_pow_left₀ hs.2
          ((matchedBallRadialMap_nonneg hR).trans hs.1.le) (by decide)
      refine ⟨?_, ?_⟩
      · unfold matchedShellRadialInv
        linarith [div_pos (sub_pos.mpr hs1) hden]
      · unfold matchedShellRadialInv
        have : (s ^ 3 - matchedBallSeamRadius R ^ 3) / (3 * S ^ 2) < b - a :=
          (div_lt_iff₀ hden).mpr (by linarith)
        linarith
  rw [← himg]
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivWithinAt (matchedShellRadialMap R a S) (S ^ 2 / matchedShellRadialMap R a S x ^ 2)
        (Ioo a b) x := fun x hx => (hasDerivAt_matchedShellRadialMap hR hS hx.1).hasDerivWithinAt
  have hsub : Ioo a b ⊆ Ici a := fun _ hx => hx.1.le
  have hinj : InjOn (matchedShellRadialMap R a S) (Ioo a b) :=
    ((strictMonoOn_matchedShellRadialMap hR hS).mono hsub).injOn
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun s => g s * ENNReal.ofReal (s ^ 2))
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hd : 0 ≤ S ^ 2 / matchedShellRadialMap R a S x ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg hd, mul_comm (ENNReal.ofReal _), mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), matchedShellRadialMap_jacobian hR hS hx.1]

end RadialCharts

section ComplementaryCharts

/-- The closed ball region in `OuterTorus × Space` bounded by the seam radius. -/
@[expose] noncomputable def matchedBallRegion (R : ℝ) : Set Domain :=
  {z | ‖z.2‖ ≤ matchedBallSeamRadius R}

theorem measurableSet_matchedBallRegion (R : ℝ) : MeasurableSet (matchedBallRegion R) :=
  measurableSet_le (measurable_norm.comp measurable_snd) measurable_const

/-- Complementary physical ball chart sending polar coordinates `(r, θ, ω)` to
`(θ, matchedBallRadialMap r • ω)`. -/
@[expose] noncomputable def matchedBallChart (R : ℝ) : BallForcingDomain R → Domain :=
  fun z => (z.1.2, matchedBallRadialMap z.1.1.val • z.2.val)

theorem measurable_matchedBallChart (R : ℝ) : Measurable (matchedBallChart R) := by
  have hc : Continuous (matchedBallChart R) :=
    (continuous_snd.comp continuous_fst).prodMk
      ((continuous_matchedBallRadialMap.comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).smul
        (continuous_subtypeVal.comp continuous_snd))
  exact hc.measurable

theorem matchedBallChart_mem_region (R : ℝ) (z : BallForcingDomain R) :
    matchedBallChart R z ∈ matchedBallRegion R := by
  change ‖matchedBallRadialMap z.1.1.val • z.2.val‖ ≤ matchedBallSeamRadius R
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (matchedBallRadialMap_nonneg z.1.1.property.1),
    mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
  exact strictMonoOn_matchedBallRadialMap.monotoneOn
    z.1.1.property.1 (z.1.1.property.1.trans z.1.1.property.2) z.1.1.property.2

/-- Complementary physical shell chart sending `(x, θ, ω)` to
`(θ, matchedShellRadialMap R a S x • ω)` on `{a < x}` and redirecting the
measure-zero seam `{x = a}` strictly outside `matchedBallRegion R` so that
every image point lies in `(matchedBallRegion R)ᶜ`. -/
@[expose] noncomputable def matchedShellChart (R a b S : ℝ) : ShellForcingDomain a b → Domain :=
  fun z =>
    if a < z.1.1.val then (z.1.2, matchedShellRadialMap R a S z.1.1.val • z.2.val)
    else (z.1.2, (matchedBallSeamRadius R + 1) • z.2.val)

theorem measurable_matchedShellChart (R a b S : ℝ) : Measurable (matchedShellChart R a b S) := by
  have h1 : Continuous (fun z : ShellForcingDomain a b =>
      (z.1.2, matchedShellRadialMap R a S z.1.1.val • z.2.val)) :=
    (continuous_snd.comp continuous_fst).prodMk
      (((continuous_matchedShellRadialMap R a S).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).smul
        (continuous_subtypeVal.comp continuous_snd))
  have h2 : Continuous (fun z : ShellForcingDomain a b =>
      (z.1.2, (matchedBallSeamRadius R + 1) • z.2.val)) :=
    (continuous_snd.comp continuous_fst).prodMk
      ((continuous_const (y := matchedBallSeamRadius R + 1)).smul
        (continuous_subtypeVal.comp continuous_snd))
  exact Measurable.ite
    (measurableSet_lt measurable_const
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)))
    h1.measurable h2.measurable

theorem matchedShellChart_mem_compl {R a b S : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0)
    (z : ShellForcingDomain a b) :
    matchedShellChart R a b S z ∈ (matchedBallRegion R)ᶜ := by
  change ¬ ‖(matchedShellChart R a b S z).2‖ ≤ matchedBallSeamRadius R
  push Not
  unfold matchedShellChart
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (matchedShellRadialMap_nonneg hR h.le),
      mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
    exact matchedShellRadialMap_seam_lt hR hS h
  · have hpos : 0 ≤ matchedBallSeamRadius R + 1 :=
      add_nonneg (matchedBallRadialMap_nonneg hR) zero_le_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos,
      mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
    linarith

/-- On the open shell `{a < x}`, the shell chart agrees pointwise with the
polar formula `(θ, matchedShellRadialMap R a S x • ω)`. -/
theorem matchedShellChart_eq_of_lt {R a b S : ℝ} {z : ShellForcingDomain a b}
    (hz : a < z.1.1.val) :
    matchedShellChart R a b S z = (z.1.2, matchedShellRadialMap R a S z.1.1.val • z.2.val) :=
  ite_eq_left hz

end ComplementaryCharts

section RegularizerAdjoint

/-- Operator-norm convergence of a family of bounded operators between real
Hilbert spaces implies strong convergence of their adjoints at every vector. -/
theorem shiftedMatched_tendsto_adjoint_of_opNorm
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (T : ℝ → E →L[ℝ] X) (T₀ : E →L[ℝ] X) (r : X)
    (hT : Tendsto T (𝓝[>] 0) (𝓝 T₀)) :
    Tendsto (fun τ : ℝ => (T τ).adjoint r) (𝓝[>] 0) (𝓝 (T₀.adjoint r)) := by
  have hadj : Tendsto (fun τ : ℝ => (T τ).adjoint) (𝓝[>] 0) (𝓝 T₀.adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto T₀).comp hT
  exact ((ContinuousLinearMap.apply ℝ E r).continuous.tendsto T₀.adjoint).comp hadj

/-- Discharging `hbAdj` and `hxAdj` when the order-indexed native regularizer
converges in operator norm as `τ → 0⁺`. -/
theorem shiftedMatched_hbAdj_hxAdj_of_opNorm
    {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
    {R a b S R₀ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
    {ρb : C(BallForcingDomain R, ℝ)}
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0)
    (Kb Kx : Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ))
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (B₀ : Order → JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedL2Source R a b S ρb 1)
    (hB : ∀ n, Tendsto (fun τ : ℝ =>
      shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)
      (𝓝[>] 0) (𝓝 (B₀ n))) :
    let F₀ := shiftedNativeSourceTest dirs hb hx hμ
    let qb := fun n v =>
      ((WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
        (shiftedPeriodicReadbackBallRiesz (F₀ v))
    let qx := fun n v =>
      ((WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
        (shiftedPeriodicReadbackShellRiesz (F₀ v))
    (∀ n v, Tendsto (fun τ : ℝ =>
      ((WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)).adjoint
        (shiftedPeriodicReadbackBallRiesz (F₀ v)))
      (𝓝[>] 0) (𝓝 (qb n v))) ∧
    (∀ n v, Tendsto (fun τ : ℝ =>
      ((WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)).adjoint
        (shiftedPeriodicReadbackShellRiesz (F₀ v)))
      (𝓝[>] 0) (𝓝 (qx n v))) := by
  intro F₀ qb qx
  constructor
  · intro n v
    have hcomp : Tendsto (fun τ : ℝ =>
        (WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp
          (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
        (𝓝[>] 0) (𝓝 ((WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n))) :=
      (((ContinuousLinearMap.compL ℝ _ _ _
        (WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1)))).continuous).tendsto
        (B₀ n)).comp (hB n)
    exact shiftedMatched_tendsto_adjoint_of_opNorm _ _ _ hcomp
  · intro n v
    have hcomp : Tendsto (fun τ : ℝ =>
        (WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp
          (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
        (𝓝[>] 0) (𝓝 ((WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n))) :=
      (((ContinuousLinearMap.compL ℝ _ _ _
        (WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
          (Lp ℝ 2 (shellForcingMeasure a b S 1)))).continuous).tendsto
        (B₀ n)).comp (hB n)
    exact shiftedMatched_tendsto_adjoint_of_opNorm _ _ _ hcomp

end RegularizerAdjoint

section MatchedCoefficients

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)

/-- Matched `L∞` coefficient array assembled from a ball-region array `Ab` and
a shell-region array `Ax` across `matchedBallRegion R` and its complement,
covering the full solver domain with no open dead annulus. -/
@[expose] noncomputable def matchedPeriodicCoefficientArray
    (Ab Ax : Order → Option I → Option I → Domain → ℝ) (R : ℝ) :
    Order → Option I → Option I → Domain → ℝ :=
  fun n i j z => by
    classical
    exact if z ∈ matchedBallRegion R then Ab n i j z else Ax n i j z

omit [Fintype I] in
/-- The matched coefficient array lies in `L∞(periodicEnergyMeasure R₀)`
whenever its ball and shell pieces do. -/
theorem memLp_matchedPeriodicCoefficientArray
    (Ab Ax : Order → Option I → Option I → Domain → ℝ)
    (hAb : ∀ n i j, MemLp (Ab n i j) ∞ (periodicEnergyMeasure R₀))
    (hAx : ∀ n i j, MemLp (Ax n i j) ∞ (periodicEnergyMeasure R₀)) :
    ∀ n i j, MemLp (matchedPeriodicCoefficientArray Ab Ax R n i j) ∞
      (periodicEnergyMeasure R₀) := by
  intro n i j
  classical
  have hs := measurableSet_matchedBallRegion R
  have he : matchedPeriodicCoefficientArray Ab Ax R n i j =
      (matchedBallRegion R).indicator (Ab n i j) +
      (matchedBallRegion R)ᶜ.indicator (Ax n i j) := by
    ext z
    by_cases hz : z ∈ matchedBallRegion R
    · simp [matchedPeriodicCoefficientArray, hz]
    · simp [matchedPeriodicCoefficientArray, hz]
  rw [he]
  exact ((hAb n i j).indicator hs.nullMeasurableSet).add
    ((hAx n i j).indicator hs.compl.nullMeasurableSet)

omit [Fintype I] in
/-- On the ball chart, the matched coefficient array evaluates identically to
its ball piece `Ab`. -/
theorem matchedPeriodicCoefficientArray_ball
    (Ab Ax : Order → Option I → Option I → Domain → ℝ)
    (n : Order) (i j : Option I) (x : BallForcingDomain R) :
    matchedPeriodicCoefficientArray Ab Ax R n i j (matchedBallChart R x) =
      Ab n i j (matchedBallChart R x) := by
  classical
  simp [matchedPeriodicCoefficientArray, matchedBallChart_mem_region R x]

omit [Fintype I] in
/-- On the shell chart, the matched coefficient array evaluates identically to
its shell piece `Ax`. -/
theorem matchedPeriodicCoefficientArray_shell
    (Ab Ax : Order → Option I → Option I → Domain → ℝ)
    (hR : 0 ≤ R) (hS : S ≠ 0)
    (n : Order) (i j : Option I) (x : ShellForcingDomain a b) :
    matchedPeriodicCoefficientArray Ab Ax R n i j (matchedShellChart R a b S x) =
      Ax n i j (matchedShellChart R a b S x) := by
  classical
  have h : matchedShellChart R a b S x ∉ matchedBallRegion R :=
    matchedShellChart_mem_compl (R := R) (a := a) (b := b) (S := S) hR hS x
  simp [matchedPeriodicCoefficientArray, h]

/-- Discharging `hsplitId` for the matched coefficient array when the weak
operator `L₀ n v + innerSL ℝ (qb n v + qx n v)` realizes the sum of the
pulled-back ball-region and shell-region weak pairings on the smooth core. -/
theorem matchedPeriodicCoefficientArray_hsplitId
    (Ab Ax : Order → Option I → Option I → Domain → ℝ)
    (hR : 0 ≤ R) (hS : S ≠ 0)
    (L₀ : Order → Core → E →L[ℝ] ℝ)
    (qb qx : Order → Core → E)
    (embed : Order → V →L[ℝ] E)
    (hsplitPair : ∀ n (u v : Core),
      (L₀ n v + innerSL ℝ (qb n v + qx n v))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        (∑ i, ∑ j, ∫ x, Ab n i j (matchedBallChart R x) *
          periodicEnergyJet dirs u.val (matchedBallChart R x) i *
          periodicEnergyJet dirs v.val (matchedBallChart R x) j ∂ballForcingMeasure R ρb) +
        (∑ i, ∑ j, ∫ x, Ax n i j (matchedShellChart R a b S x) *
          periodicEnergyJet dirs u.val (matchedShellChart R a b S x) i *
          periodicEnergyJet dirs v.val (matchedShellChart R a b S x) j
            ∂shellForcingMeasure a b S 1)) :
    ∀ n (u v : Core),
      (L₀ n v + innerSL ℝ (qb n v + qx n v))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        (∑ i, ∑ j, ∫ x, matchedPeriodicCoefficientArray Ab Ax R n i j (matchedBallChart R x) *
          periodicEnergyJet dirs u.val (matchedBallChart R x) i *
          periodicEnergyJet dirs v.val (matchedBallChart R x) j ∂ballForcingMeasure R ρb) +
        (∑ i, ∑ j, ∫ x, matchedPeriodicCoefficientArray Ab Ax R n i j (matchedShellChart R a b S x) *
          periodicEnergyJet dirs u.val (matchedShellChart R a b S x) i *
          periodicEnergyJet dirs v.val (matchedShellChart R a b S x) j
            ∂shellForcingMeasure a b S 1) := by
  intro n u v
  rw [hsplitPair n u v]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [matchedPeriodicCoefficientArray_ball Ab Ax n i j x]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [matchedPeriodicCoefficientArray_shell Ab Ax hR hS n i j x]

end MatchedCoefficients

section Consumer

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "R₀" => matchedShellOuterRadius R a b S
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- Section 6.5, Theorem 3(i). Consumer restatement of
`ShiftedPeriodicPhysicalReadback.exists_orderIndexed_periodicEnergySolvers_of_physicalReadback`
instantiated with the complementary polar charts `matchedBallChart R` and `matchedShellChart R a b
S`, the region `matchedBallRegion R`, the operator-norm-convergent regularizer adjoint limits
`qb`/`qx`, and the matched `L∞` coefficient array `matchedPeriodicCoefficientArray Ab Ax R`. -/
theorem exists_orderIndexed_periodicEnergySolvers_of_matchedCoefficients
    {J Q : Type*} (hR : 0 ≤ R) (hab : a < b) (hS : S ≠ 0)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (B₀ : Order → E →L[ℝ] Src)
    (hB : ∀ n, Tendsto (fun τ : ℝ =>
      shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)
      (𝓝[>] 0) (𝓝 (B₀ n)))
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (G : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hG : ∀ n g q, lhs n q (G n g : E) = rhs n q g)
    (hbjac : ∀ A, MeasurableSet A → A ⊆ matchedBallRegion R →
      ballForcingMeasure R ρb (matchedBallChart R ⁻¹' A) = periodicEnergyMeasure R₀ A)
    (hxjac : ∀ A, MeasurableSet A → A ⊆ (matchedBallRegion R)ᶜ →
      shellForcingMeasure a b S 1 (matchedShellChart R a b S ⁻¹' A) = periodicEnergyMeasure R₀ A)
    (L₀ : Order → Core → E →L[ℝ] ℝ)
    (hpairDense : ∀ n v,
      (L₀ n v, shiftedNativeSourceTest dirs
        (measurable_matchedBallChart R) (measurable_matchedShellChart R a b S)
        (shiftedPeriodicForm_measure_add_eq (measurableSet_matchedBallRegion R)
          (shiftedPeriodicReadback_hball (measurable_matchedBallChart R)
            (measurableSet_matchedBallRegion R) (matchedBallChart_mem_region R) hbjac)
          (shiftedPeriodicReadback_hshell (measurable_matchedShellChart R a b S)
            (measurableSet_matchedBallRegion R) (matchedShellChart_mem_compl hR hS) hxjac)) v) ∈
      (Submodule.span ℝ (range fun q => (lhs n q, rhs n q))).topologicalClosure)
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (lam K ρ Cb : Order → ℝ) (hlam : ∀ n, 0 ≤ lam n) (hK : ∀ n, 0 < K n)
    (hρ : ∀ n, 0 < ρ n) (hCb : ∀ n, 0 ≤ Cb n) (S₀ : Order → Hx →L[ℝ] Hx)
    (hpair : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
      let u : E := G n g
      let f := g + B u
      let U := joinedFluxSlot R a b S u
      let h := joinedShellForcingStripIsometry a b S f.snd
      ∃ (Vx F MV : Hx) (Ib A₀ : ℝ) (tb : Lp ℝ 2 (ballForcingMeasure R ρb)),
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        let W := U + (MV + (ε * lam n) • F) +
          ε • joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n) U
        0 ≤ Ib ∧ ‖F‖ ≤ 4 * K n / ε * ‖U‖ ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ε * (‖u‖ / ρ n) ^ 2 ≤ E₀ ∧ ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        (1 / 32) * E₀ ≤ ⟪f.fst, tb⟫_ℝ - ⟪h, W⟫_ℝ)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E)
    (Dread : ∀ n, Set (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)))
    (hDread : ∀ n, Dense (Dread n))
    (hagree : ∀ n u, u ∈ Dread n → embed n (T n u) = u.val)
    (Ab Ax : Order → Option I → Option I → Domain → ℝ)
    (hAb : ∀ n i j, MemLp (Ab n i j) ∞ (periodicEnergyMeasure R₀))
    (hAx : ∀ n i j, MemLp (Ax n i j) ∞ (periodicEnergyMeasure R₀))
    (hsplitPair : ∀ n (u v : Core),
      let hμ := shiftedPeriodicForm_measure_add_eq (measurableSet_matchedBallRegion R)
        (shiftedPeriodicReadback_hball (measurable_matchedBallChart R)
          (measurableSet_matchedBallRegion R) (matchedBallChart_mem_region R) hbjac)
        (shiftedPeriodicReadback_hshell (measurable_matchedShellChart R a b S)
          (measurableSet_matchedBallRegion R) (matchedShellChart_mem_compl hR hS) hxjac)
      let F₀ := shiftedNativeSourceTest dirs
        (measurable_matchedBallChart R) (measurable_matchedShellChart R a b S) hμ
      let qb := ((WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
        (shiftedPeriodicReadbackBallRiesz (F₀ v))
      let qx := ((WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
        (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
        (shiftedPeriodicReadbackShellRiesz (F₀ v))
      (L₀ n v + innerSL ℝ (qb + qx))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        (∑ i, ∑ j, ∫ x, Ab n i j (matchedBallChart R x) *
          periodicEnergyJet dirs u.val (matchedBallChart R x) i *
          periodicEnergyJet dirs v.val (matchedBallChart R x) j ∂ballForcingMeasure R ρb) +
        (∑ i, ∑ j, ∫ x, Ax n i j (matchedShellChart R a b S x) *
          periodicEnergyJet dirs u.val (matchedShellChart R a b S x) i *
          periodicEnergyJet dirs v.val (matchedShellChart R a b S x) j
            ∂shellForcingMeasure a b S 1)) :
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀
          (shiftedPeriodicFormCoefficients (matchedPeriodicCoefficientArray Ab Ax R)
            (memLp_matchedPeriodicCoefficientArray (R := R) Ab Ax hAb hAx) n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  let hb := measurable_matchedBallChart R
  let hx := measurable_matchedShellChart R a b S
  let hs := measurableSet_matchedBallRegion R
  let hbcov := matchedBallChart_mem_region R
  let hxcov := matchedShellChart_mem_compl (R := R) (a := a) (b := b) (S := S) hR hS
  let hball := shiftedPeriodicReadback_hball hb hs hbcov hbjac
  let hshell := shiftedPeriodicReadback_hshell hx hs hxcov hxjac
  let hμ := shiftedPeriodicForm_measure_add_eq hs hball hshell
  let F₀ := shiftedNativeSourceTest dirs hb hx hμ
  let qb := fun n v =>
    ((WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
      (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
      (shiftedPeriodicReadbackBallRiesz (F₀ v))
  let qx := fun n v =>
    ((WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R ρb))
      (Lp ℝ 2 (shellForcingMeasure a b S 1))).comp (B₀ n)).adjoint
      (shiftedPeriodicReadbackShellRiesz (F₀ v))
  obtain ⟨hbAdj, hxAdj⟩ :=
    shiftedMatched_hbAdj_hxAdj_of_opNorm dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ B₀ hB
  let hA := memLp_matchedPeriodicCoefficientArray (R := R) Ab Ax hAb hAx
  let hsplitId := matchedPeriodicCoefficientArray_hsplitId dirs Ab Ax hR hS L₀ qb qx embed
    hsplitPair
  exact exists_orderIndexed_periodicEnergySolvers_of_physicalReadback
    dirs hab hH hε hα hL hδ hd hd₀ Kb Kx test lhs rhs G hG
    hb hx hs hbcov hbjac hxcov hxjac L₀ hpairDense Dsrc hDsrc
    lam K ρ Cb hlam hK hρ hCb S₀ hpair M w qb qx hbAdj hxAdj
    T embed Dread hDread hagree
    (matchedPeriodicCoefficientArray Ab Ax R) hA hsplitId

end Consumer

end NLW

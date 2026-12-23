module

public import NLW.Radial.BallIntegrated
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical norm of the ball multiplier

The physical source is paired with the sum of the two ball tests. The
conjugating factor and radial Jacobian enter the test through the ratio of the
conjugated density to the physical density. The radial cutoff removes the
singular zeroth-order coefficient from the test near the center.
-/

public section

open MeasureTheory
open scoped ENNReal Interval

namespace NLW

/-- The combined ball test (a_1 F_r+t(D_aF-F)). -/
@[expose] noncomputable def ballMultiplier {E : Type*}
    (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  p.a r * f.U r τ + p.w r * (f.V r τ - f.F r τ)

/-- The ball pairing in the joined identity uses the combined test. -/
theorem BallCoefficients.multiplierPairing_eq_ballMultiplier {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) :
    c.multiplierPairing f p r τ = ballMultiplier f p r τ * c.operator f r τ := by
  rw [BallCoefficients.multiplierPairing, ballMultiplier]

/-- The physical ball volume density in the conjugated radial coordinate, relative
to angular area at radius `R`. Here `A` is the Jacobian `dξ/dr`. -/
@[expose] noncomputable def ballPhysicalDensity (R ρ ξ A : ℝ) : ℝ :=
  ρ * Real.sinh ξ ^ 2 * A / R ^ 2

/-- The upper measure comparison (5.26) gives the density bound in the conjugated radial coordinate
after multiplication by the radial Jacobian. -/
theorem ballPhysicalDensity_mul_bound {R ρ ξ A t d J : ℝ}
    (hR : R ≠ 0) (hξ : Real.sinh ξ ≠ 0) (hA : 0 ≤ A)
    (hcomparison : R ^ 2 * t * d ^ 2 / Real.sinh ξ ^ 2 ≤ J * ρ) :
    d ^ 2 * A * t ≤ J * ballPhysicalDensity R ρ ξ A := by
  have h := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sq_pos_of_ne_zero hξ)).mp hcomparison) hA
  unfold ballPhysicalDensity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hR)).mpr
  calc
    d ^ 2 * A * t * R ^ 2 = (R ^ 2 * t * d ^ 2) * A := by ring
    _ ≤ (J * ρ * Real.sinh ξ ^ 2) * A := h
    _ = J * (ρ * Real.sinh ξ ^ 2 * A) := by ring

private theorem ball_multiplier_linear_sq {a b c x y z K : ℝ}
    (hK : 0 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) :
    (a * x + b * y + c * z) ^ 2 ≤ 3 * K ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have bound (u v : ℝ) (hu : |u| ≤ K) : (u * v) ^ 2 ≤ K ^ 2 * v ^ 2 := by
    rw [mul_pow, ← sq_abs u]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg u) hK).mpr hu) (sq_nonneg v)
  calc
    _ ≤ 3 * ((a * x) ^ 2 + (b * y) ^ 2 + (c * z) ^ 2) := by
      nlinarith only [sq_nonneg (a * x - b * y), sq_nonneg (a * x - c * z),
        sq_nonneg (b * y - c * z)]
    _ ≤ _ := by
      rw [mul_add, mul_add, mul_add, mul_add]
      linarith only [bound a x ha, bound b y hb, bound c z hc]

/-- Pointwise control of the combined test by the physical radial derivative,
phase derivative, and field. The bound on the singular coefficient is needed
only where the radial cutoff is nonzero. -/
theorem ballMultiplier_sq_le {E : Type*} {f : BallFields E} {p : BallWeights E}
    {r τ d A drift potential fξ Df u L V H : ℝ}
    (hA : |A| ≤ 1) (hL : 0 ≤ L) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (ht : 0 ≤ p.w r) (ha : |p.a r| ≤ L * p.w r)
    (hd : |drift| ≤ V) (hp : p.a r ≠ 0 → |potential| ≤ H)
    (hU : f.U r τ = d * (A * fξ + drift * Df + potential * u))
    (hD : f.V r τ = d * Df) (hF : f.F r τ = d * u) :
    ballMultiplier f p r τ ^ 2 ≤
      (d * p.w r) ^ 2 * (3 * (L * (1 + V + H) + 1) ^ 2) * (fξ ^ 2 + Df ^ 2 + u ^ 2) := by
  let t := p.w r
  let a := p.a r
  let C := L * (1 + V + H) + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have haA : |a * A| ≤ C * t := calc
    _ = |a| * |A| := abs_mul _ _
    _ ≤ (L * t) * 1 := mul_le_mul ha hA (abs_nonneg _) (mul_nonneg hL ht)
    _ ≤ _ := by dsimp only [C]; nlinarith only [mul_nonneg (mul_nonneg hL ht) (add_nonneg hV hH), ht]
  have haV : |a * drift| ≤ (L * t) * V := by
    rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) (mul_nonneg hL ht)
  have haH : |a * potential| ≤ (L * t) * H := by
    by_cases hz : a = 0
    · rw [hz, zero_mul, abs_zero]
      positivity
    rw [abs_mul]
    exact mul_le_mul ha (hp hz) (abs_nonneg _) (mul_nonneg hL ht)
  have hb : |a * drift + t| ≤ C * t := calc
    _ ≤ |a * drift| + |t| := abs_add_le _ _
    _ ≤ (L * t) * V + t := by rw [abs_of_nonneg ht]; exact add_le_add_left haV _
    _ ≤ _ := by dsimp only [C]; nlinarith only [mul_nonneg (mul_nonneg hL ht) (add_nonneg zero_le_one hH)]
  have hc : |a * potential - t| ≤ C * t := calc
    _ ≤ |a * potential| + |t| := abs_sub _ _
    _ ≤ (L * t) * H + t := by rw [abs_of_nonneg ht]; exact add_le_add_left haH _
    _ ≤ _ := by dsimp only [C]; nlinarith only [mul_nonneg (mul_nonneg hL ht) (add_nonneg zero_le_one hV)]
  have htest : ballMultiplier f p r τ =
      d * (a * A * fξ + (a * drift + t) * Df + (a * potential - t) * u) := by
    rw [ballMultiplier, hU, hD, hF]
    dsimp only [a, t]
    ring
  rw [htest, mul_pow]
  calc
    _ ≤ d ^ 2 * (3 * (C * t) ^ 2 * (fξ ^ 2 + Df ^ 2 + u ^ 2)) :=
      mul_le_mul_of_nonneg_left (ball_multiplier_linear_sq (mul_nonneg hC ht) haA hb hc)
        (sq_nonneg d)
    _ = _ := by dsimp only [C, t]; ring

private theorem ball_integral_cauchy_schwarz {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ z, u z * v z ∂μ| ≤ √(∫ z, u z ^ 2 ∂μ) * √(∫ z, v z ^ 2 ∂μ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (htwo.symm ▸ hu) (htwo.symm ▸ hv)
  calc
    _ ≤ ∫ z, ‖u z * v z‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun z => u z * v z)
    _ ≤ _ := by
      simpa only [norm_mul, ← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        using h

/-- Weighted norm and source pairing for the ball test at phase parameter zero. The variables `u`,
`fξ`, `Df`, and `G` are the physical field, radial derivative, phase derivative, and magnitude of
the angular part of the hyperbolic gradient, all at the inverse translation. The density `ω` pulls
weighted physical volume back to the radial product measure `μ`. The physical test is `d * A *
ballMultiplier / ω`, and its square against `ω` is the square of `test` below. The physical energy
comparison is the estimate (5.20). The source identity identifies the actual conjugated operator
with the physical source times `d * A`. -/
theorem ballMultiplier_norm_and_pairing_le {Y E : Type*} [MeasurableSpace Y]
    {μ : Measure (ℝ × Y)} (c : BallCoefficients)
    {f : Y → BallFields E} {p : Y → BallWeights E}
    {ω d A v ξ u fξ Df G source : ℝ × Y → ℝ}
    {L V H J P Iball : ℝ}
    (hL : 0 ≤ L) (hV : 0 ≤ V) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hP : 0 ≤ P)
    (hω : AEMeasurable ω μ) (hd : AEMeasurable d μ) (hA : AEMeasurable A μ)
    (hsource : AEMeasurable source μ)
    (hm : AEMeasurable (fun z => ballMultiplier (f z.2) (p z.2) z.1 0) μ)
    (hbudget : ∀ᵐ z ∂μ, 0 < ω z ∧ 0 ≤ A z ∧ A z ≤ 1 ∧ 0 ≤ (p z.2).w z.1 ∧
      |(p z.2).a z.1| ≤ L * (p z.2).w z.1 ∧ |c.s - c.s ^ 2 * v z| ≤ V ∧
      ((p z.2).a z.1 ≠ 0 → |Real.coth (ξ z) - c.B| ≤ H) ∧
      d z ^ 2 * A z * (p z.2).w z.1 ≤ J * ω z)
    (hfields : ∀ᵐ z ∂μ,
      (f z.2).U z.1 0 = d z * (A z * fξ z + (c.s - c.s ^ 2 * v z) * Df z +
        (Real.coth (ξ z) - c.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z)
    (hop : ∀ᵐ z ∂μ, c.operator (f z.2) z.1 0 = d z * A z * source z)
    (hs : Integrable (fun z => ω z * source z ^ 2) μ) :
    let energy := fun z => ω z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    let test := fun z => d z * A z * ballMultiplier (f z.2) (p z.2) z.1 0 / √(ω z)
    let physicalTest := fun z => d z * A z * ballMultiplier (f z.2) (p z.2) z.1 0 / ω z
    let C := 3 * (L * (1 + V + H) + 1) ^ 2
    let pairing := fun z => c.multiplierPairing (f z.2) (p z.2) z.1 0
    Integrable energy μ →
    (∫ z, energy z ∂μ) ≤ P ^ 2 * Iball →
    MemLp test 2 μ ∧ Integrable pairing μ ∧
      √(∫ z, ω z * physicalTest z ^ 2 ∂μ) ≤ (J * √C * P) * √Iball ∧
      |∫ z, pairing z ∂μ| ≤ (J * √C * P) * √(∫ z, ω z * source z ^ 2 ∂μ) * √Iball := by
  intro energy test physicalTest C pairing henergy hphys
  let s := fun z => √(ω z) * source z
  have hs_sq : (fun z => s z ^ 2) =ᵐ[μ] fun z => ω z * source z ^ 2 := by
    filter_upwards [hbudget] with z hz
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hz.1.le]
  have hsLp : MemLp s 2 μ :=
    (memLp_two_iff_integrable_sq (hω.sqrt.mul hsource).aestronglyMeasurable).mpr
      (hs.congr hs_sq.symm)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have htest_sq : ∀ᵐ z ∂μ, test z ^ 2 ≤ (J ^ 2 * C) * energy z := by
    filter_upwards [hbudget, hfields] with z hz hf
    rcases hz with ⟨hw, hA₀, hA₁, ht, ha, hdr, hpot, hden⟩
    rcases hf with ⟨hU, hD, hF⟩
    let t := (p z.2).w z.1
    let m := ballMultiplier (f z.2) (p z.2) z.1 0
    let q := fξ z ^ 2 + Df z ^ 2 + u z ^ 2
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hmz : m ^ 2 ≤ (d z * t) ^ 2 * C * q :=
      ballMultiplier_sq_le (by rwa [abs_of_nonneg hA₀]) hL hV hH ht ha hdr hpot hU hD hF
    have hdensq : (d z ^ 2 * A z * t) ^ 2 ≤ (J * ω z) ^ 2 := by
      exact (sq_le_sq₀ (mul_nonneg (mul_nonneg (sq_nonneg _) hA₀) ht)
        (mul_nonneg hJ hw.le)).mpr hden
    change (d z * A z * m / √(ω z)) ^ 2 ≤ (J ^ 2 * C) * energy z
    rw [div_pow, Real.sq_sqrt hw.le]
    apply (div_le_iff₀ hw).mpr
    calc
      (d z * A z * m) ^ 2 ≤ (d z * A z) ^ 2 * ((d z * t) ^ 2 * C * q) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hmz (sq_nonneg _)
      _ = (d z ^ 2 * A z * t) ^ 2 * (C * q) := by ring
      _ ≤ (J * ω z) ^ 2 * (C * q) :=
        mul_le_mul_of_nonneg_right hdensq (mul_nonneg hC hq)
      _ = (J ^ 2 * C) * (ω z * q) * ω z := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hw.le
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg J) hC)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (G z))) hw.le
  have htest_meas : AEMeasurable test μ := ((hd.mul hA).mul hm).div hω.sqrt
  have htest_int : Integrable (fun z => test z ^ 2) μ := by
    apply (henergy.const_mul (J ^ 2 * C)).mono' (htest_meas.pow_const 2).aestronglyMeasurable
    filter_upwards [htest_sq] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg (test z))]
    exact hz
  have htestLp := (memLp_two_iff_integrable_sq htest_meas.aestronglyMeasurable).mpr htest_int
  have hpair : (fun z => test z * s z) =ᵐ[μ] pairing := by
    filter_upwards [hbudget, hop] with z hz hzop
    dsimp only [test, s, pairing]
    rw [c.multiplierPairing_eq_ballMultiplier, hzop]
    field_simp [(Real.sqrt_pos.2 hz.1).ne']
  have hpair_int : Integrable pairing μ :=
    (memLp_one_iff_integrable.mp (htestLp.fun_mul hsLp)).congr hpair
  have hsq := integral_mono_ae htest_int (henergy.const_mul (J ^ 2 * C)) htest_sq
  rw [integral_const_mul] at hsq
  have hnorm := Real.sqrt_le_sqrt
    (hsq.trans (mul_le_mul_of_nonneg_left hphys (mul_nonneg (sq_nonneg J) hC)))
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (mul_nonneg (sq_nonneg J) hC) (sq_nonneg P)),
    Real.sqrt_mul (mul_nonneg (sq_nonneg J) hC), Real.sqrt_mul (sq_nonneg J),
    Real.sqrt_sq hJ, Real.sqrt_sq hP] at hnorm
  have hphysical : (fun z => ω z * physicalTest z ^ 2) =ᵐ[μ] fun z => test z ^ 2 := by
    filter_upwards [hbudget] with z hz
    dsimp only [physicalTest, test]
    rw [div_pow, div_pow, Real.sq_sqrt hz.1.le]
    field_simp [hz.1.ne']
  refine ⟨htestLp, hpair_int, ?_, ?_⟩
  · rw [integral_congr_ae hphysical]
    exact hnorm
  calc
    _ = |∫ z, test z * s z ∂μ| := by rw [integral_congr_ae hpair]
    _ ≤ √(∫ z, test z ^ 2 ∂μ) * √(∫ z, s z ^ 2 ∂μ) :=
      ball_integral_cauchy_schwarz htestLp hsLp
    _ ≤ _ := by
      rw [integral_congr_ae hs_sq]
      exact (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- The product-measure pairing in the norm estimate is the iterated pairing
used in the joined energy identity. The same transverse measure is used in
both expressions. -/
theorem integral_ballMultiplier_pairing_eq_intervalIntegral
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (c : BallCoefficients) {f : Y → BallFields E} {p : Y → BallWeights E}
    {rc : ℝ} (hrc : 0 ≤ rc)
    (hp : Integrable (fun z : ℝ × Y => c.multiplierPairing (f z.2) (p z.2) z.1 0)
      ((volume.restrict (Set.Ioc 0 rc)).prod ν)) :
    (∫ z : ℝ × Y, c.multiplierPairing (f z.2) (p z.2) z.1 0
        ∂((volume.restrict (Set.Ioc 0 rc)).prod ν)) =
      ∫ r in 0..rc, ∫ y, c.multiplierPairing (f y) (p y) r 0 ∂ν := by
  rw [integral_prod _ hp, intervalIntegral.integral_of_le hrc]

end NLW

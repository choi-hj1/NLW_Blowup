module

public import NLW.Radial.BallTestNorm
public import NLW.Radial.HardyBall

import NLW.Angular.MixedLaplacian
import NLW.Angular.WordDecay
import NLW.Radial.BallCoercivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical energy of the conjugated ball field

The lower measure comparison and the first-order conjugation formulas reduce
physical energy to the positive bulk and a center Hardy term.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The normalized zeroth-order coefficient in the first ball bulk. -/
@[expose] noncomputable def BallCoefficients.ballPotential {E : Type*}
    (c : BallCoefficients) (p : BallWeights E) (r : ℝ) : ℝ :=
  (c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r) / p.w r

private theorem ball_bulk_retains_radial_square {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B k γ pot : ℝ} {W Z : E}
    (hγ : 0 < γ) (hγB : γ ≤ 2 * B) (hB : B ≤ 11 / 10) (hk : 9 / 10 ≤ Real.sqrt k)
    (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000)
    (hWγ : 40 * ‖W‖ ^ 2 ≤ γ) (hWpot : 4 * ‖W‖ ^ 2 ≤ pot) (hZ : ‖Z‖ ^ 2 ≤ 1 / 20)
    (G : E) (X Y F : ℝ) :
    3 * X ^ 2 / 40 + γ * Y ^ 2 / 20 + ‖G‖ ^ 2 / 4 + pot * F ^ 2 / 2 ≤
      ballDerivativeForm B k γ X Y + ‖G‖ ^ 2 + pot * F ^ 2 +
        ⟪W, G⟫_ℝ * (F - Y) - ⟪Z, G⟫_ℝ * X := by
  have hCS (A : E) (z : ℝ) : |⟪A, G⟫_ℝ * z| ≤ ‖A‖ * ‖G‖ * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm A G) (abs_nonneg z)
  have hW : |⟪W, G⟫_ℝ * (F - Y)| ≤ ‖G‖ ^ 2 / 4 + ‖W‖ ^ 2 * (F - Y) ^ 2 := by
    have h := two_mul_le_add_sq (‖G‖ / 2) (‖W‖ * |F - Y|)
    rw [mul_pow, sq_abs] at h
    nlinarith only [h, hCS W (F - Y)]
  have hZ' : |⟪Z, G⟫_ℝ * X| ≤ ‖G‖ ^ 2 / 2 + ‖Z‖ ^ 2 * X ^ 2 / 2 := by
    have h := two_mul_le_add_sq ‖G‖ (‖Z‖ * |X|)
    rw [mul_pow, sq_abs] at h
    nlinarith only [h, hCS Z X]
  have hdiff : (F - Y) ^ 2 ≤ 2 * F ^ 2 + 2 * Y ^ 2 := by
    nlinarith only [sq_nonneg (F + Y)]
  have hWd := mul_le_mul_of_nonneg_left hdiff (sq_nonneg ‖W‖)
  have hWY := mul_le_mul_of_nonneg_right hWγ (sq_nonneg Y)
  have hWF := mul_le_mul_of_nonneg_right hWpot (sq_nonneg F)
  have hZX := mul_le_mul_of_nonneg_right hZ (sq_nonneg X)
  linarith only [ball_derivative_form_coercive hγ hγB hB hk hclose X Y,
    hW, hZ', hWd, hWY, hWF, hZX, neg_abs_le (⟪W, G⟫_ℝ * (F - Y)),
    le_abs_self (⟪Z, G⟫_ℝ * X)]

/-- The combined bulk retains a radial square when the cutoff costs at most
one twentieth of the first radial weight. -/
theorem BallCoefficients.multiplierBulk_controls_ball_energy {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ)
    (hw : 0 < p.w r) (hC : 0 ≤ c.C r)
    (hB : c.B ≤ 11 / 10) (hs : 9 / 10 ≤ c.s) :
    let γ := deriv p.w r / p.w r
    let pot := c.ballPotential p r
    let W := (Real.sqrt (c.C r) / p.w r) • p.Gw r
    let Z := (Real.sqrt (c.C r) / p.w r) • p.Ga r
    0 < γ → γ ≤ 2 * c.B → (c.B - c.s) ^ 2 ≤ γ / 1000 →
    40 * ‖W‖ ^ 2 ≤ γ → 4 * ‖W‖ ^ 2 ≤ pot → ‖Z‖ ^ 2 ≤ 1 / 20 →
    -(p.w r / 20) ≤ 2 * c.B * p.a r - deriv p.a r / 2 →
    0 ≤ deriv (fun x => p.a x * c.C x) r →
    0 ≤ deriv (fun x => p.a x * c.Q x) r →
    p.w r * (f.U r τ ^ 2 + γ * f.V r τ ^ 2 +
      c.C r * ‖f.G r τ‖ ^ 2 + pot * f.F r τ ^ 2) ≤ 40 * c.multiplierBulk f p r τ := by
  intro γ pot W Z hγ hγB hclose hWγ hWpot hZ ha hCa hQa
  have hs₀ : 0 ≤ c.s := by linarith only [hs]
  let G := Real.sqrt (c.C r) • f.G r τ
  have h := ball_bulk_retains_radial_square (k := c.s ^ 2) hγ hγB hB
    (by rwa [Real.sqrt_sq hs₀]) (by rwa [Real.sqrt_sq hs₀]) hWγ hWpot hZ
    G (f.U r τ) (f.V r τ) (f.F r τ)
  rw [ballDerivativeForm, Real.sqrt_sq hs₀] at h
  have hscaled := mul_le_mul_of_nonneg_left h hw.le
  have hinner (v : E) :
      p.w r * ⟪(Real.sqrt (c.C r) / p.w r) • v, G⟫_ℝ = c.C r * ⟪v, f.G r τ⟫_ℝ := by
    dsimp only [G]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hw.ne']
    rw [Real.sq_sqrt hC, mul_comm]
  have hW : p.w r * ⟪W, G⟫_ℝ = c.C r * ⟪p.Gw r, f.G r τ⟫_ℝ := hinner _
  have hZeq : p.w r * ⟪Z, G⟫_ℝ = c.C r * ⟪p.Ga r, f.G r τ⟫_ℝ := hinner _
  have hG : ‖G‖ ^ 2 = c.C r * ‖f.G r τ‖ ^ 2 := by
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hC]
  have hγω : p.w r * γ = deriv p.w r := by
    dsimp only [γ]
    field_simp [hw.ne']
  have hpotω : p.w r * pot =
      c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r := by
    dsimp only [pot, BallCoefficients.ballPotential]
    field_simp [hw.ne']
  have hrewrite :
      p.w r * ((f.U r τ ^ 2 + c.s * γ * f.V r τ ^ 2 +
        (2 * c.B - 2 * c.s - γ) * f.U r τ * f.V r τ) + ‖G‖ ^ 2 +
        pot * f.F r τ ^ 2 + ⟪W, G⟫_ℝ * (f.F r τ - f.V r τ) -
        ⟪Z, G⟫_ℝ * f.U r τ) =
      c.temporalBulk f p r τ - c.C r * ⟪p.Ga r, f.G r τ⟫_ℝ * f.U r τ := by
    rw [BallCoefficients.temporalBulk, ← hW, ← hZeq, ← hpotω, ← hγω, hG]
    ring
  rw [hrewrite, hG] at hscaled
  have hrad := mul_le_mul_of_nonneg_right ha (sq_nonneg (f.U r τ))
  have hang := mul_nonneg (div_nonneg hCa zero_le_two) (sq_nonneg ‖f.G r τ‖)
  have hpotential := mul_nonneg (div_nonneg hQa zero_le_two) (sq_nonneg (f.F r τ))
  have htime₀ := mul_nonneg (mul_nonneg hw.le hγ.le) (sq_nonneg (f.V r τ))
  have hang₀ := mul_nonneg (mul_nonneg hw.le hC) (sq_nonneg ‖f.G r τ‖)
  have hpot₀ := mul_nonneg (mul_nonneg hw.le
    ((mul_nonneg (by norm_num) (sq_nonneg _)).trans hWpot)) (sq_nonneg (f.F r τ))
  unfold BallCoefficients.multiplierBulk BallCoefficients.radialBulk
  linarith only [hscaled, hrad, hang, hpotential, htime₀, hang₀, hpot₀]

/-- The lower side of the measure comparison transfers the physical density to
the first multiplier weight, with the Jacobian (A=dξ/dr) retained. -/
theorem ballPhysicalDensity_le_of_measure_lower {R ρ ξ A t d M : ℝ}
    (hR : R ≠ 0) (hξ : 0 < ξ) (hA : 0 ≤ A)
    (hmeasure : ρ ≤ M * (R ^ 2 * t * d ^ 2 / Real.sinh ξ ^ 2)) :
    ballPhysicalDensity R ρ ξ A ≤ M * d ^ 2 * A * t := by
  have hS := sq_pos_of_pos (Real.sinh_pos_iff.mpr hξ)
  rw [← mul_div_assoc, le_div_iff₀ hS] at hmeasure
  unfold ballPhysicalDensity
  apply (div_le_iff₀ (sq_pos_of_ne_zero hR)).mpr
  calc
    _ = (ρ * Real.sinh ξ ^ 2) * A := by ring
    _ ≤ (M * (R ^ 2 * t * d ^ 2)) * A := mul_le_mul_of_nonneg_right hmeasure hA
    _ = _ := by ring

private theorem ball_drift_sq_le {v x M : ℝ} (hM : 0 ≤ M) (hv : |v| ≤ M) :
    (v * x) ^ 2 ≤ M ^ 2 * x ^ 2 := by
  rw [mul_pow, ← sq_abs v]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg v) hM).mpr hv) (sq_nonneg x)

/-- The center term that remains after the pointwise physical energy comparison. -/
@[expose] noncomputable def ballCenterHardyDensity (δ r t F : ℝ) : ℝ :=
  if r ≤ δ then t * (F / r) ^ 2 else 0

/-- Inverse conjugation controls the physical energy density by the weighted
conjugated squares and the center Hardy density. Here `G` is the norm of the
physical angular gradient and `J` is the norm of the unit-sphere gradient
of the conjugated field. The angular coefficient is exactly `A / sinh(ξ)^2`.
The single budget `M` bounds the reciprocal radial coefficient, the inverse
measure comparison, the drift, the logarithmic rate (after multiplication
by radius near zero), and the reciprocal positive bulk coefficients. -/
theorem ball_physical_energy_density_le {R ρ ξ A t d M δ r B s v X Y u G U V F J γ pot : ℝ}
    (hM : 1 ≤ M) (hR : R ≠ 0) (hξ : 0 < ξ) (hr : 0 < r) (hA : 0 < A)
    (hMA : 1 ≤ M * A) (hA₁ : A ≤ 1) (ht : 0 ≤ t)
    (hmeasure : ρ ≤ M * (R ^ 2 * t * d ^ 2 / Real.sinh ξ ^ 2))
    (hγ : 1 ≤ M * γ) (hpot : 0 ≤ pot) (hpotFar : δ < r → 1 ≤ M * pot)
    (hδ : δ ≤ M) (hdrift : |s - s ^ 2 * v| ≤ M)
    (hnear : r ≤ δ → |r * (Real.coth ξ - B)| ≤ M)
    (hfar : δ < r → |Real.coth ξ - B| ≤ M)
    (hU : U = d * (A * X + (s - s ^ 2 * v) * Y + (Real.coth ξ - B) * u))
    (hV : V = d * Y) (hF : F = d * u)
    (hG : J = |d| * Real.sinh ξ * G) :
    ballPhysicalDensity R ρ ξ A * (X ^ 2 + Y ^ 2 + u ^ 2 + G ^ 2) ≤
      5 * M ^ 5 * (t * (U ^ 2 + γ * V ^ 2 +
        (A / Real.sinh ξ ^ 2) * J ^ 2 + pot * F ^ 2) + ballCenterHardyDensity δ r t F) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hS := sq_pos_of_pos (Real.sinh_pos_iff.mpr hξ)
  have hω := ballPhysicalDensity_le_of_measure_lower hR hξ hA.le hmeasure
  have hXid : A * (d * X) = U - (s - s ^ 2 * v) * V - (Real.coth ξ - B) * F := by
    rw [hU, hV, hF]
    ring
  have hX₁ : (A * (d * X)) ^ 2 ≤
      3 * (U ^ 2 + ((s - s ^ 2 * v) * V) ^ 2 + ((Real.coth ξ - B) * F) ^ 2) := by
    rw [hXid]
    nlinarith only [sq_nonneg (U + (s - s ^ 2 * v) * V),
      sq_nonneg (U + (Real.coth ξ - B) * F),
      sq_nonneg ((s - s ^ 2 * v) * V - (Real.coth ξ - B) * F)]
  have hX₂ : A * (d * X) ^ 2 ≤ M * (A * (d * X)) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hMA (mul_nonneg hA.le (sq_nonneg (d * X)))
    calc
      _ ≤ (M * A) * (A * (d * X) ^ 2) := by simpa only [one_mul] using hh
      _ = _ := by ring
  have hGid : (A / Real.sinh ξ ^ 2) * J ^ 2 = A * (d * G) ^ 2 := by
    rw [hG, mul_pow, mul_pow, sq_abs, mul_pow]
    field_simp [hS.ne']
  let q := if r ≤ δ then (F / r) ^ 2 else 0
  let P := pot * F ^ 2 + q
  let K := (A / Real.sinh ξ ^ 2) * J ^ 2
  let L := Real.coth ξ - B
  have hM2 : M ≤ M ^ 2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hM3 : M ^ 2 ≤ M ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hpot (sq_nonneg _))
    (by dsimp only [q]; split <;> positivity)
  have hFP : F ^ 2 ≤ M ^ 3 * P ∧ (L * F) ^ 2 ≤ M ^ 3 * P := by
    by_cases h : r ≤ δ
    · dsimp only [P, q]
      rw [ite_eq_left h]
      have hq : 0 ≤ (F / r) ^ 2 := sq_nonneg _
      have hp : 0 ≤ pot * F ^ 2 := mul_nonneg hpot (sq_nonneg _)
      have hrF : r * (F / r) = F := by field_simp [hr.ne']
      have h₁ : F ^ 2 ≤ M ^ 2 * (F / r) ^ 2 := by
        simpa only [hrF] using ball_drift_sq_le (x := F / r) hM₀
          (show |r| ≤ M by rw [abs_of_pos hr]; exact h.trans hδ)
      have h₂ : (L * F) ^ 2 ≤ M ^ 2 * (F / r) ^ 2 := by
        have heq : (r * (Real.coth ξ - B)) * (F / r) = L * F := by
          rw [mul_comm r (Real.coth ξ - B), mul_assoc, hrF]
        simpa only [heq] using ball_drift_sq_le (x := F / r) hM₀ (hnear h)
      have h₃ : M ^ 2 * (F / r) ^ 2 ≤ M ^ 3 * (pot * F ^ 2 + (F / r) ^ 2) :=
        (mul_le_mul_of_nonneg_right hM3 hq).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) (pow_nonneg hM₀ _))
      exact ⟨h₁.trans h₃, h₂.trans h₃⟩
    · dsimp only [P, q]
      rw [ite_eq_right h, add_zero]
      have hFle : F ^ 2 ≤ M * (pot * F ^ 2) := by
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (hpotFar (lt_of_not_ge h)) (sq_nonneg F)
      have h₁ := mul_le_mul_of_nonneg_left hFle (sq_nonneg M)
      have h₂ : (L * F) ^ 2 ≤ M ^ 2 * F ^ 2 :=
        ball_drift_sq_le hM₀ (hfar (lt_of_not_ge h))
      have h₃ : M ^ 2 * F ^ 2 ≤ M ^ 3 * (pot * F ^ 2) := by
        calc
          _ ≤ M ^ 2 * (M * (pot * F ^ 2)) := h₁
          _ = _ := by ring
      exact ⟨(le_mul_of_one_le_left (sq_nonneg F) (hM.trans hM2)).trans h₃, h₂.trans h₃⟩
  have hVle : V ^ 2 ≤ M * (γ * V ^ 2) := by
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hγ (sq_nonneg V)
  have hγ₀ : 0 ≤ γ := by
    by_contra! hneg
    exact (not_le_of_gt zero_lt_one) (hγ.trans (mul_nonpos_of_nonneg_of_nonpos hM₀ hneg.le))
  have hdV := ball_drift_sq_le (x := V) hM₀ hdrift
  have hX : A * (d * X) ^ 2 ≤ 3 * M ^ 4 * (U ^ 2 + γ * V ^ 2 + P) := by
    have hUs := le_mul_of_one_le_left (sq_nonneg U) ((hM.trans hM2).trans hM3)
    have hVs₀ : M ^ 2 * V ^ 2 ≤ M ^ 3 * (γ * V ^ 2) := by
      calc
        _ ≤ M ^ 2 * (M * (γ * V ^ 2)) := mul_le_mul_of_nonneg_left hVle (sq_nonneg M)
        _ = _ := by ring
    have hsum := add_le_add (add_le_add hUs (hdV.trans hVs₀)) hFP.2
    calc
      _ ≤ M * (A * (d * X)) ^ 2 := hX₂
      _ ≤ M * (3 * (U ^ 2 + ((s - s ^ 2 * v) * V) ^ 2 + (L * F) ^ 2)) :=
        mul_le_mul_of_nonneg_left hX₁ hM₀
      _ ≤ M * (3 * (M ^ 3 * U ^ 2 + M ^ 3 * (γ * V ^ 2) + M ^ 3 * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hM₀
      _ = _ := by ring
  have hM4 : M ^ 3 ≤ M ^ 4 := by
    nlinarith only [mul_nonneg (pow_nonneg hM₀ 3) (sub_nonneg.mpr hM)]
  have hV' : A * (d * Y) ^ 2 ≤ M ^ 4 * (γ * V ^ 2) := by
    rw [← hV]
    exact (mul_le_of_le_one_left (sq_nonneg V) hA₁).trans
      (hVle.trans (mul_le_mul_of_nonneg_right (((hM2.trans hM3).trans hM4))
        (mul_nonneg hγ₀ (sq_nonneg V))))
  have hF' : A * (d * u) ^ 2 ≤ M ^ 4 * P := by
    rw [← hF]
    exact (mul_le_of_le_one_left (sq_nonneg F) hA₁).trans
      (hFP.1.trans (mul_le_mul_of_nonneg_right hM4 hP))
  have hK : 0 ≤ K := mul_nonneg (div_nonneg hA.le hS.le) (sq_nonneg _)
  have h' : A * ((d * X) ^ 2 + (d * Y) ^ 2 + (d * u) ^ 2 + (d * G) ^ 2) ≤
      5 * M ^ 4 * (U ^ 2 + γ * V ^ 2 + K + P) := by
    have hG' : A * (d * G) ^ 2 ≤ M ^ 4 * K := by
      rw [← hGid]
      exact le_mul_of_one_le_left hK (((hM.trans hM2).trans hM3).trans hM4)
    simp only [mul_add]
    linarith only [hX, hV', hF', hG',
      mul_nonneg (pow_nonneg hM₀ 4) (sq_nonneg U),
      mul_nonneg (pow_nonneg hM₀ 4) (mul_nonneg hγ₀ (sq_nonneg V)),
      mul_nonneg (pow_nonneg hM₀ 4) hK, mul_nonneg (pow_nonneg hM₀ 4) hP]
  have hqeq : ballCenterHardyDensity δ r t F = t * q := by
    unfold ballCenterHardyDensity q
    split <;> simp only [mul_zero]
  calc
    _ ≤ (M * d ^ 2 * A * t) * (X ^ 2 + Y ^ 2 + u ^ 2 + G ^ 2) :=
      mul_le_mul_of_nonneg_right hω (by positivity)
    _ = (M * t) * (A * ((d * X) ^ 2 + (d * Y) ^ 2 + (d * u) ^ 2 + (d * G) ^ 2)) := by ring
    _ ≤ (M * t) * (5 * M ^ 4 * (U ^ 2 + γ * V ^ 2 + K + P)) :=
      mul_le_mul_of_nonneg_left h' (mul_nonneg hM₀ ht)
    _ = _ := by rw [hqeq]; dsimp only [K, P]; ring


private theorem ballCenterHardyDensity_nonneg {δ r t F : ℝ} (ht : 0 ≤ t) :
    0 ≤ ballCenterHardyDensity δ r t F := by
  unfold ballCenterHardyDensity
  split <;> positivity

/-- The weighted center term is integrable and costs at most four times the
center weight ratio times the full radial derivative energy. -/
theorem integral_ballCenterHardyDensity_le {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {δ rc M : ℝ}
    {F U w : ℝ → Y → ℝ} {m : Y → ℝ} (hδ : 0 < δ) (hδc : δ ≤ rc)
    (hM : 1 ≤ M)
    (hF : ∀ y, ContDiffOn ℝ 1 (fun r => F r y) (Icc 0 δ))
    (hF0 : ∀ y, F 0 y = 0)
    (hU : ∀ r ∈ Ioo 0 δ, ∀ y, HasDerivAt (fun x => F x y) (U r y) r)
    (hw : ∀ y, ContinuousOn (fun r => w r y) (Icc 0 δ))
    (hm : ∀ y, 0 < m y)
    (hwnear : ∀ r ∈ Icc 0 δ, ∀ y, m y ≤ w r y ∧ w r y ≤ M * m y)
    (hwpos : ∀ r ∈ Ioc 0 rc, ∀ y, 0 ≤ w r y) :
    let ν := (volume.restrict (Ioc 0 rc)).prod μ
    let H := fun z : ℝ × Y => ballCenterHardyDensity δ z.1 (w z.1 z.2) (F z.1 z.2)
    let D := fun z : ℝ × Y => w z.1 z.2 * U z.1 z.2 ^ 2
    AEMeasurable H ν → Integrable D ν →
    Integrable H ν ∧ (∫ z, H z ∂ν) ≤ (4 * M) * (∫ z, D z ∂ν) := by
  intro ν H D hHm hD
  let νr := (volume : Measure ℝ).restrict (Ioc 0 rc)
  have hs : νr.restrict (Iic δ) = volume.restrict (Ioc 0 δ) := by
    dsimp only [νr]
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hδc]
  have hind (y : Y) : (fun r => H (r, y)) =
      (Iic δ).indicator (fun r => w r y * (F r y / r) ^ 2) := by
    funext r
    simp only [H, ballCenterHardyDensity, indicator, mem_Iic]
  have hHslice (y : Y) : Integrable (fun r => H (r, y)) νr := by
    rw [hind, integrable_indicator_iff measurableSet_Iic, IntegrableOn, hs]
    have hq := intervalIntegrable_hardy_ball hδ.le (hF y) (hF0 y)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le] at hq
    have hwm : AEStronglyMeasurable (fun r => w r y) (volume.restrict (Ioc 0 δ)) :=
      ((hw y).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    simp_rw [div_pow]
    apply (hq.const_mul (M * m y)).mono' (hwm.mul hq.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hb := hwnear r (Ioc_subset_Icc_self hr) y
    change ‖w r y * (F r y ^ 2 / r ^ 2)‖ ≤ M * m y * (F r y ^ 2 / r ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((hm y).le.trans hb.1) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hb.2 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hHpos (y : Y) : ∀ᵐ r ∂νr, 0 ≤ H (r, y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 rc) measurableSet_Ioc]
      with r hr
    exact ballCenterHardyDensity_nonneg (hwpos r hr y)
  have hDpos (y : Y) : ∀ᵐ r ∂νr, 0 ≤ D (r, y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 rc) measurableSet_Ioc]
      with r hr
    exact mul_nonneg (hwpos r hr y) (sq_nonneg _)
  have hslice : ∀ᵐ y ∂μ, (∫ r, H (r, y) ∂νr) ≤ (4 * M) * (∫ r, D (r, y) ∂νr) := by
    filter_upwards [hD.prod_left_ae] with y hy
    have hDnear : Integrable (fun r => D (r, y)) (volume.restrict (Ioc 0 δ)) :=
      hy.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hδc))
    have hUint : IntervalIntegrable (fun r => D (r, y)) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr hDnear
    have hwmeas := ((hw y).mono Ioc_subset_Icc_self).aemeasurable
      (μ := volume) measurableSet_Ioc
    have hh := hardy_ball_weighted hδ.le (hF y) (hF0 y) (hm y) hwmeas
      (fun r hr => (hwnear r hr y).1) (fun r hr => (hwnear r hr y).2)
    rw [show 4 * (M * m y) / m y = 4 * M by field_simp [(hm y).ne']] at hh
    have hder : (∫ r in 0..δ, w r y * derivWithin (fun x => F x y) (Icc 0 δ) r ^ 2) =
        ∫ r in 0..δ, D (r, y) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hδ.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [(hU r hr y).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hδ r (Ioo_subset_Icc_self hr))]
    calc
      _ = (∫ r in 0..δ, w r y * (F r y / r) ^ 2) := by
        rw [hind, integral_indicator measurableSet_Iic, hs,
          intervalIntegral.integral_of_le hδ.le]
      _ ≤ (4 * M) * (∫ r in 0..δ, D (r, y)) := by simpa only [div_pow, hder] using hh
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le hδ.le, ← hs]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hy (hDpos y)) (by positivity)
  have hHi : Integrable H ν := by
    apply (integrable_prod_iff' hHm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hHslice, ?_⟩
    apply (hD.integral_norm_prod_right.const_mul (4 * M)).mono'
      hHm.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
    filter_upwards [hslice] with y hy
    have hHeq : (fun r => ‖H (r, y)‖) =ᵐ[νr] fun r => H (r, y) := by
      filter_upwards [hHpos y] with r hr using Real.norm_of_nonneg hr
    have hDeq : (fun r => ‖D (r, y)‖) =ᵐ[νr] fun r => D (r, y) := by
      filter_upwards [hDpos y] with r hr using Real.norm_of_nonneg hr
    change ‖∫ r, ‖H (r, y)‖ ∂νr‖ ≤ (4 * M) * (∫ r, ‖D (r, y)‖ ∂νr)
    rw [integral_congr_ae hHeq, integral_congr_ae hDeq,
      Real.norm_of_nonneg (integral_nonneg_of_ae (hHpos y))]
    exact hy
  refine ⟨hHi, ?_⟩
  rw [integral_prod_symm _ hHi, integral_prod_symm _ hD, ← integral_const_mul]
  exact integral_mono_ae hHi.integral_prod_right (hD.integral_prod_right.const_mul _) hslice


/-- The physical energy comparison used by the joined source estimate and the
ball test norm. All physical jets are evaluated at the inverse phase translation.
The angular identity uses the scale `sinh ξ` between the hyperbolic angular
gradient and the unit-sphere gradient. A common bound `M ≥ 1` on the geometric
and bulk coefficients yields the norm loss `P = 32 * M^3`. -/
theorem integral_ball_physical_energy_le {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Y} [SFinite μ]
    (c : BallCoefficients) (f : Y → BallFields E) (p : Y → BallWeights E)
    {R rc δ M : ℝ} {ρ ξ A d v fξ Df u G : ℝ × Y → ℝ} {m : Y → ℝ}
    (hR : R ≠ 0) (hδ : 0 < δ) (hδc : δ ≤ rc) (hδM : δ ≤ M) (hM : 1 ≤ M)
    (hB : c.B ≤ 11 / 10) (hs : 9 / 10 ≤ c.s)
    (hF : ∀ y, ContDiffOn ℝ 1 (fun r => (f y).F r 0) (Icc 0 δ))
    (hF0 : ∀ y, (f y).F 0 0 = 0)
    (hU : ∀ r ∈ Ioo 0 δ, ∀ y, HasDerivAt (fun x => (f y).F x 0) ((f y).U r 0) r)
    (hw : ∀ y, ContinuousOn (p y).w (Icc 0 δ))
    (hm : ∀ y, 0 < m y)
    (hwnear : ∀ r ∈ Icc 0 δ, ∀ y, m y ≤ (p y).w r ∧ (p y).w r ≤ M * m y)
    (hbudget : ∀ r ∈ Ioc 0 rc, ∀ y,
      let t := (p y).w
      let a := (p y).a
      let γ := deriv t r / t r
      let pot := c.ballPotential (p y) r
      let W := (Real.sqrt (c.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (c.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 ≤ c.C r ∧ 1 ≤ M * γ ∧ γ ≤ 2 * c.B ∧
      (c.B - c.s) ^ 2 ≤ γ / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ γ ∧
      4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
      -(t r / 20) ≤ 2 * c.B * a r - deriv a r / 2 ∧
      0 ≤ deriv (fun x => a x * c.C x) r ∧
      0 ≤ deriv (fun x => a x * c.Q x) r ∧ (δ < r → 1 ≤ M * pot)) :
    let ν := (volume.restrict (Ioc 0 rc)).prod μ
    let bulk := fun r y => c.multiplierBulk (f y) (p y) r 0
    let energy := fun z => ballPhysicalDensity R (ρ z) (ξ z) (A z) *
      (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    (∀ᵐ z ∂ν, 0 < ξ z ∧ 0 < A z ∧ A z ≤ 1 ∧ 1 ≤ M * A z ∧
      ρ z ≤ M * (R ^ 2 * (p z.2).w z.1 * d z ^ 2 / Real.sinh (ξ z) ^ 2) ∧
      |c.s - c.s ^ 2 * v z| ≤ M ∧
      (z.1 ≤ δ → |z.1 * (Real.coth (ξ z) - c.B)| ≤ M) ∧
      (δ < z.1 → |Real.coth (ξ z) - c.B| ≤ M) ∧ c.C z.1 = A z / Real.sinh (ξ z) ^ 2) →
    (∀ᵐ z ∂ν, (f z.2).U z.1 0 = d z * (A z * fξ z +
      (c.s - c.s ^ 2 * v z) * Df z + (Real.coth (ξ z) - c.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z ∧
      ‖(f z.2).G z.1 0‖ = |d z| * Real.sinh (ξ z) * G z) →
    Integrable energy ν → Integrable (Function.uncurry bulk) ν →
    AEMeasurable (fun z => (p z.2).w z.1 * (f z.2).U z.1 0 ^ 2) ν →
    AEMeasurable (fun z => ballCenterHardyDensity δ z.1 ((p z.2).w z.1) ((f z.2).F z.1 0)) ν →
    (∫ z, energy z ∂ν) ≤ (32 * M ^ 3) ^ 2 * (∫ r in 0..rc, ∫ y, bulk r y ∂μ) := by
  intro ν bulk energy hgeometry hfields henergy hbulk hDm hHm
  let D := fun z : ℝ × Y => (p z.2).w z.1 * (f z.2).U z.1 0 ^ 2
  let H := fun z : ℝ × Y => ballCenterHardyDensity δ z.1 ((p z.2).w z.1) ((f z.2).F z.1 0)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hrAE : ∀ᵐ z : ℝ × Y ∂ν, z.1 ∈ Ioc 0 rc := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ae_of_all μ fun _ => hr
  have hbulkBound (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : Y) :
      let t := (p y).w r
      let γ := deriv (p y).w r / t
      let pot := c.ballPotential (p y) r
      t * ((f y).U r 0 ^ 2 + γ * (f y).V r 0 ^ 2 +
        c.C r * ‖(f y).G r 0‖ ^ 2 + pot * (f y).F r 0 ^ 2) ≤ 40 * bulk r y := by
    obtain ⟨ht, hC, hγ, hγB, hclose, hWγ, hWpot, hZ, ha, hCa, hQa, _⟩ := hbudget r hr y
    have hγpos : 0 < deriv (p y).w r / (p y).w r := by
      by_contra! hn
      exact (not_le_of_gt zero_lt_one) (hγ.trans (mul_nonpos_of_nonneg_of_nonpos hM₀ hn))
    exact c.multiplierBulk_controls_ball_energy (f y) (p y) r 0 ht hC hB hs
      hγpos hγB hclose hWγ hWpot hZ ha hCa hQa
  have hD₀ : ∀ᵐ z ∂ν, 0 ≤ D z := by
    filter_upwards [hrAE] with z hr
    exact mul_nonneg (hbudget z.1 hr z.2).1.le (sq_nonneg _)
  have hDbound : ∀ᵐ z ∂ν, D z ≤ 40 * bulk z.1 z.2 := by
    filter_upwards [hrAE] with ⟨r,y⟩ hr
    obtain ⟨ht, hC, hγ, _, _, _, hpot, _, _, _, _, _⟩ := hbudget r hr y
    have hγ₀ : 0 ≤ deriv (p y).w r / (p y).w r := by
      by_contra! hn
      exact (not_le_of_gt zero_lt_one) (hγ.trans (mul_nonpos_of_nonneg_of_nonpos hM₀ hn.le))
    have hp₀ : 0 ≤ c.ballPotential (p y) r := (by positivity : 0 ≤ 4 * ‖_‖ ^ 2).trans hpot
    apply le_trans _ (hbulkBound r hr y)
    apply mul_le_mul_of_nonneg_left _ ht.le
    have hv := mul_nonneg hγ₀ (sq_nonneg ((f y).V r 0))
    have hg := mul_nonneg hC (sq_nonneg ‖(f y).G r 0‖)
    have hf := mul_nonneg hp₀ (sq_nonneg ((f y).F r 0))
    linarith only [hv, hg, hf]
  have hD : Integrable D ν := by
    apply (hbulk.const_mul 40).mono' hDm.aestronglyMeasurable
    filter_upwards [hD₀, hDbound] with z h₀ hb
    change ‖D z‖ ≤ 40 * bulk z.1 z.2
    simpa only [Real.norm_of_nonneg h₀] using hb
  obtain ⟨hH, hHardy⟩ := integral_ballCenterHardyDensity_le (μ := μ) hδ hδc hM
    hF hF0 hU hw hm hwnear (fun r hr y => (hbudget r hr y).1.le) hHm hD
  have hpoint : ∀ᵐ z ∂ν, energy z ≤ 5 * M ^ 5 * (40 * bulk z.1 z.2 + H z) := by
    filter_upwards [hrAE, hgeometry, hfields] with z hr hg hf
    obtain ⟨hξ, hA, hA₁, hMA, hmeasure, hdrift, hnear, hfar, hCeq⟩ := hg
    obtain ⟨hUeq, hVeq, hFeq, hGeq⟩ := hf
    obtain ⟨ht, _, hγ, _, _, _, hpot, _, _, _, _, hpotFar⟩ := hbudget z.1 hr z.2
    have hp₀ : 0 ≤ c.ballPotential (p z.2) z.1 := (by positivity : 0 ≤ 4 * ‖_‖ ^ 2).trans hpot
    have hphysical := ball_physical_energy_density_le hM hR hξ hr.1 hA hMA hA₁ ht.le hmeasure
      hγ hp₀ hpotFar hδM hdrift hnear hfar hUeq hVeq hFeq hGeq
    rw [← hCeq] at hphysical
    exact hphysical.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hbulkBound z.1 hr z.2) (le_refl (H z))) (by positivity))
  have hDb := integral_mono_ae hD (hbulk.const_mul 40) hDbound
  have hb₀ : 0 ≤ ∫ z, Function.uncurry bulk z ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hD₀, hDbound] with z h₀ hb
    change 0 ≤ bulk z.1 z.2
    linarith only [h₀, hb]
  have hmono := integral_mono_ae henergy ((hbulk.const_mul 40).add hH |>.const_mul (5 * M ^ 5))
    hpoint
  change (∫ z, energy z ∂ν) ≤ (∫ z, (5 * M ^ 5) * (40 * Function.uncurry bulk z + H z) ∂ν)
    at hmono
  rw [integral_const_mul, integral_add (hbulk.const_mul 40) hH, integral_const_mul] at hmono
  change (∫ z, D z ∂ν) ≤ (∫ z, 40 * Function.uncurry bulk z ∂ν) at hDb
  rw [integral_const_mul] at hDb
  have hH' := hHardy.trans (mul_le_mul_of_nonneg_left hDb (by positivity))
  have hcoef : 5 * M ^ 5 * (40 + 4 * M * 40) ≤ (32 * M ^ 3) ^ 2 := by
    nlinarith only [mul_nonneg (pow_nonneg hM₀ 5) (sub_nonneg.mpr hM),
      pow_nonneg hM₀ 6]
  have hfubini : (∫ z, Function.uncurry bulk z ∂ν) =
      ∫ r in 0..rc, ∫ y, bulk r y ∂μ := by
    rw [intervalIntegral.integral_of_le (hδ.le.trans hδc)]
    exact integral_prod _ hbulk
  calc
    _ ≤ 5 * M ^ 5 * (40 * (∫ z, Function.uncurry bulk z ∂ν) + ∫ z, H z ∂ν) := hmono
    _ ≤ 5 * M ^ 5 * (40 * (∫ z, Function.uncurry bulk z ∂ν) +
        (4 * M) * (40 * (∫ z, Function.uncurry bulk z ∂ν))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hH') (by positivity)
    _ = (5 * M ^ 5 * (40 + 4 * M * 40)) * (∫ z, Function.uncurry bulk z ∂ν) := by ring
    _ ≤ _ := by rw [← hfubini]; exact mul_le_mul_of_nonneg_right hcoef hb₀


private theorem coth_sub_abs_le (B : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    |Real.coth ξ - B| ≤ 1 + |B| + 1 / ξ := by
  have hS := Real.sinh_pos_iff.mpr hξ
  have hs : ξ ≤ Real.sinh ξ := Real.self_le_sinh_iff.mpr hξ.le
  have he : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hξ.le)
  have h : Real.coth ξ ≤ 1 + 1 / ξ := by
    have he' : Real.exp (-ξ) / Real.sinh ξ ≤ 1 / ξ :=
      (div_le_div_of_nonneg_right he hS.le).trans (one_div_le_one_div_of_le hξ hs)
    have hid : Real.coth ξ = 1 + Real.exp (-ξ) / Real.sinh ξ := by
      rw [Real.coth_eq_cosh_div_sinh, ← Real.cosh_sub_sinh, sub_div, div_self hS.ne']
      ring
    rw [hid]
    exact add_le_add le_rfl he'
  calc
    _ ≤ |Real.coth ξ| + |-B| := by simpa only [sub_eq_add_neg] using abs_add_le (Real.coth ξ) (-B)
    _ = Real.coth ξ + |B| := by rw [abs_of_pos (Real.coth_pos_of_pos hξ), abs_neg]
    _ ≤ _ := by linarith only [h]

/-- The center bound on the logarithmic rate follows from control of the
reciprocal radial Jacobian on the interval from the center to the given radius. -/
theorem ball_center_log_rate_le {ξ A : ℝ → ℝ} {r B L : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hξ₀ : ξ 0 = 0)
    (hcont : ContinuousOn ξ (Icc 0 r))
    (hderiv : ∀ x ∈ Ioo 0 r, HasDerivAt ξ (A x) x)
    (hA : ∀ x ∈ Ioo 0 r, 1 ≤ L * A x) :
    |r * (Real.coth (ξ r) - B)| ≤ r * (1 + |B|) + L := by
  have hder : ∀ x ∈ interior (Icc 0 r), HasDerivAt ξ (A x) x := by
    rw [interior_Icc]
    exact hderiv
  have hdiff : DifferentiableOn ℝ ξ (interior (Icc 0 r)) :=
    fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  have hlower (x : ℝ) (hx : x ∈ interior (Icc 0 r)) : 1 / L ≤ deriv ξ x := by
    rw [(hder x hx).deriv, div_le_iff₀ hL, mul_comm]
    exact hA x (by rwa [interior_Icc] at hx)
  have hgrow := (convex_Icc 0 r).mul_sub_le_image_sub_of_le_deriv hcont hdiff hlower
    0 ⟨le_rfl, hr.le⟩ r ⟨hr.le, le_rfl⟩ hr.le
  rw [sub_zero, hξ₀, sub_zero, one_div_mul_eq_div] at hgrow
  have hξpos : 0 < ξ r := (div_pos hr hL).trans_le hgrow
  have hquot : r * (1 / ξ r) ≤ L := by
    rw [mul_one_div, div_le_iff₀ hξpos, mul_comm L]
    exact (div_le_iff₀ hL).mp hgrow
  rw [abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (1 + |B| + 1 / ξ r) :=
      mul_le_mul_of_nonneg_left (coth_sub_abs_le B hξpos) hr.le
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl hquot

/-- Beyond the center cutoff at hyperbolic radius one half, the logarithmic
rate is bounded uniformly in the radial extent of the ball. -/
theorem ball_far_log_rate_le {ξ B : ℝ} (hξ : (1 : ℝ) / 2 ≤ ξ) :
    |Real.coth ξ - B| ≤ 3 + |B| := by
  have hpos : 0 < (1 : ℝ) / 2 := by norm_num
  have hi := one_div_le_one_div_of_le hpos hξ
  rw [show 1 / ((1 : ℝ) / 2) = 2 by norm_num] at hi
  exact (coth_sub_abs_le B (hpos.trans_le hξ)).trans (by linarith only [hi])


/-- At fixed radius and inverse phase, the conjugating amplitude scales the
unit-sphere rotation gradient. The physical angular gradient has radius
`sinh ξ`, giving the exact angular norm identity used in the comparison. -/
theorem norm_ball_angular_gradient_conjugated {g : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (y : Space) (d : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ‖outerRotationGradient 1 (fun x => d * g x) y‖ =
      |d| * Real.sinh ξ * ‖outerRotationGradient (Real.sinh ξ) g y‖ := by
  have hS := Real.sinh_pos_iff.mpr hξ
  have hgrad : outerRotationGradient 1 (fun x => d * g x) y =
      (d * Real.sinh ξ) • outerRotationGradient (Real.sinh ξ) g y := by
    apply PiLp.ext
    intro ij
    simp only [outerRotationGradient, PiLp.smul_apply, PiLp.toLp_apply,
      scaledAngularWord_const_mul 1 d [ij] hg, scaledAngularWord_one_eq_mul hS [ij] hg,
      List.length_cons, List.length_nil, zero_add, pow_one, smul_eq_mul]
    ring
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hS]


/-- The scalar jet relations at the inverse time translation follow from the
chain rule and the defining derivatives of the radial clock, shift, and
amplitude. The two coordinate jets of `φ` are the physical phase and radial
derivatives. -/
theorem ball_conjugated_scalar_jets {φ : ℝ × ℝ → ℝ} {d H ξ : ℝ → ℝ}
    {r τ A B s v : ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ L (τ - H r, ξ r))
    (hd : HasDerivAt d (d r * (Real.coth (ξ r) - B)) r)
    (hH : HasDerivAt H (s ^ 2 * v - s) r) (hξ : HasDerivAt ξ A r) :
    let F := fun x t => d x * φ (t - H x, ξ x)
    HasDerivAt (fun x => F x τ)
      (d r * (A * L (0, 1) + (s - s ^ 2 * v) * L (1, 0) +
        (Real.coth (ξ r) - B) * φ (τ - H r, ξ r))) r ∧
    HasDerivAt (F r) (d r * L (1, 0)) τ := by
  dsimp only
  have hshift : HasDerivAt (fun x => τ - H x) (s - s ^ 2 * v) r := by
    convert hH.const_sub τ using 1
    ring
  have hrad := hd.fun_mul (hφ.comp_hasDerivAt r (HasDerivAt.prodMk hshift hξ))
  have hpair : (s - s ^ 2 * v, A) =
      (s - s ^ 2 * v) • ((1, 0) : ℝ × ℝ) + A • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hL : L (s - s ^ 2 * v, A) = (s - s ^ 2 * v) * L (1, 0) + A * L (0, 1) := by
    conv_lhs => rw [hpair]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL] at hrad
  simp only [Function.comp_apply] at hrad
  constructor
  · convert hrad using 1
    ring
  · have htime := HasDerivAt.prodMk ((hasDerivAt_id' (x := τ)).sub_const (H r))
      (hasDerivAt_const τ (ξ r))
    exact (hφ.comp_hasDerivAt τ htime).const_mul (d r)

end NLW

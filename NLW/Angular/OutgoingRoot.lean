module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import NLW.Angular.LatticeResonance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import NLW.Angular.Generators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing radial frequency

The rationalized root (4.3) is regular at the transition `κ = 1`. The normalized discriminant
controls its regularity and the coefficients in the outgoing transport equation.
-/

public section

namespace NLW

/-- The normalized discriminant of the outgoing quadratic. -/
@[expose] noncomputable def outgoingDiscriminant (n K κ : ℝ) : ℝ :=
  1 - (κ - 1) * K / n ^ 2

/-- The outgoing radial root, where `n` is the temporal frequency and `K = |k|²`. -/
@[expose] noncomputable def outgoingRoot (n K κ : ℝ) : ℝ :=
  K / (2 * n * (1 + Real.sqrt (outgoingDiscriminant n K κ)))

variable {n K κ : ℝ}

private theorem one_add_sqrt_pos (d : ℝ) : 0 < 1 + Real.sqrt d :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg d)

/-- The outgoing and inward radial frequencies agree at the transition. -/
@[simp] theorem outgoing_root_one (n K : ℝ) : outgoingRoot n K 1 = K / (4 * n) := by
  simp only [outgoingRoot, outgoingDiscriminant, sub_self, zero_mul, zero_div, sub_zero,
    Real.sqrt_one]
  congr 1
  ring

/-- In the variables of (4.3) the discriminant is `1 + 4 b (1 - κ)` with `b = |v_m|²`. -/
theorem outgoing_discriminant_eq_one_add (n K κ : ℝ) :
    outgoingDiscriminant n K κ = 1 + 4 * (K / (4 * n ^ 2)) * (1 - κ) := by
  unfold outgoingDiscriminant
  rw [← mul_div_assoc 4 K (4 * n ^ 2),
    mul_div_mul_left K (n ^ 2) (by norm_num : (4 : ℝ) ≠ 0)]
  ring

/-- The normalized discriminant is at least one on the outgoing half-line. -/
theorem one_le_outgoing_discriminant (hK : 0 ≤ K) (hκ : κ ≤ 1) :
    1 ≤ outgoingDiscriminant n K κ := by
  have h := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ) hK) (sq_nonneg n)
  unfold outgoingDiscriminant
  linarith only [h]

/-- The outgoing root has the sign of its temporal frequency for positive squared length. -/
theorem outgoing_root_pos_iff (hK : 0 < K) :
    0 < outgoingRoot n K κ ↔ 0 < n := by
  rw [outgoingRoot, div_pos_iff]
  simp only [hK, true_and, not_lt.mpr hK.le, false_and, or_false]
  rw [mul_pos_iff_of_pos_right (one_add_sqrt_pos _), mul_pos_iff_of_pos_left (by norm_num)]

/-- A negative temporal frequency gives a negative outgoing root for positive squared length. -/
theorem outgoing_root_neg_iff (hK : 0 < K) :
    outgoingRoot n K κ < 0 ↔ n < 0 := by
  rw [outgoingRoot, div_neg_iff]
  simp only [hK, true_and, not_lt.mpr hK.le, false_and, or_false]
  have hden : 0 < 2 * (1 + Real.sqrt (outgoingDiscriminant n K κ)) :=
    mul_pos (by norm_num) (one_add_sqrt_pos _)
  rw [show 2 * n * (1 + Real.sqrt (outgoingDiscriminant n K κ)) =
    n * (2 * (1 + Real.sqrt (outgoingDiscriminant n K κ))) by ring]
  simpa only [zero_mul] using (mul_lt_mul_iff_of_pos_right hden : n * _ < 0 * _ ↔ n < 0)

/-- The square-root factor is the normalized linearization of the quadratic. -/
theorem outgoing_root_gap (hn : n ≠ 0) (hD : 0 ≤ outgoingDiscriminant n K κ) :
    n - 2 * (κ - 1) * outgoingRoot n K κ =
      n * Real.sqrt (outgoingDiscriminant n K κ) := by
  let z := Real.sqrt (outgoingDiscriminant n K κ)
  have hz : z ^ 2 = 1 - (κ - 1) * K / n ^ 2 := Real.sq_sqrt hD
  have hprod : (κ - 1) * K = n ^ 2 * (1 - z ^ 2) := by
    field_simp [hn] at hz
    nlinarith only [hz]
  change n - 2 * (κ - 1) * (K / (2 * n * (1 + z))) = n * z
  have hz₁ : 1 + z ≠ 0 := (one_add_sqrt_pos _).ne'
  field_simp [hn, hz₁]
  linear_combination -hprod

/-- The outgoing root solves the quadratic, including at a zero discriminant. -/
theorem outgoing_root_quadratic (hn : n ≠ 0) (hD : 0 ≤ outgoingDiscriminant n K κ) :
    (κ - 1) * outgoingRoot n K κ ^ 2 - n * outgoingRoot n K κ + K / 4 = 0 := by
  let z := Real.sqrt (outgoingDiscriminant n K κ)
  have hsum : 2 * (n - (κ - 1) * outgoingRoot n K κ) = n * (1 + z) := by
    nlinarith only [outgoing_root_gap hn hD]
  have hmul : 2 * n * (1 + z) * outgoingRoot n K κ = K := by
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (one_add_sqrt_pos _).ne')
  calc
    _ = (K - (2 * (n - (κ - 1) * outgoingRoot n K κ)) *
        (2 * outgoingRoot n K κ)) / 4 := by ring
    _ = 0 := by rw [hsum, show n * (1 + z) * (2 * outgoingRoot n K κ) = K by
                     linear_combination hmul]; ring

/-- Smoothness in the outgoing time variable at every point of positive discriminant. -/
theorem contDiffAt_outgoing_root {j : WithTop ℕ∞} (hn : n ≠ 0)
    (hD : 0 < outgoingDiscriminant n K κ) :
    ContDiffAt ℝ j (outgoingRoot n K) κ := by
  have hψ : ContDiffAt ℝ j (outgoingDiscriminant n K) κ := by
    unfold outgoingDiscriminant
    exact contDiffAt_const.sub
      (((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const).div_const _)
  unfold outgoingRoot
  exact contDiffAt_const.div
    (contDiffAt_const.mul (contDiffAt_const.add (hψ.sqrt hD.ne')))
    (mul_ne_zero (mul_ne_zero (by norm_num) hn) (one_add_sqrt_pos _).ne')

/-- The time derivative is the quadratic implicit derivative on the smooth branch. -/
theorem hasDerivAt_outgoing_root (hn : n ≠ 0) (hD : 0 < outgoingDiscriminant n K κ) :
    HasDerivAt (outgoingRoot n K)
      (outgoingRoot n K κ ^ 2 / (n - 2 * (κ - 1) * outgoingRoot n K κ)) κ := by
  let z := Real.sqrt (outgoingDiscriminant n K κ)
  have hz : z ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hz₁ : 1 + z ≠ 0 := (one_add_sqrt_pos _).ne'
  have hψ : HasDerivAt (outgoingDiscriminant n K) (-(1 * K / n ^ 2)) κ :=
    HasDerivAt.const_sub 1 (HasDerivAt.div_const
      (HasDerivAt.mul_const (HasDerivAt.sub_const 1 (hasDerivAt_id' κ)) K) (n ^ 2))
  have hden := HasDerivAt.const_mul (2 * n) (HasDerivAt.const_add 1 (hψ.sqrt hD.ne'))
  have h := (hasDerivAt_const κ K).div hden (mul_ne_zero (mul_ne_zero (by norm_num) hn) hz₁)
  rw [outgoing_root_gap hn hD.le]
  convert h using 1
  · rfl
  · change (K / (2 * n * (1 + z))) ^ 2 / (n * z) = _
    field_simp [hn, hz, hz₁]
    ring

/-- The value at one divided by the current value is `(1 + z) / 2`. -/
theorem outgoing_root_one_div (hn : n ≠ 0) (hK : K ≠ 0) :
    outgoingRoot n K 1 / outgoingRoot n K κ =
      (1 + Real.sqrt (outgoingDiscriminant n K κ)) / 2 := by
  rw [outgoing_root_one, outgoingRoot]
  field_simp [hn, hK, (one_add_sqrt_pos (outgoingDiscriminant n K κ)).ne']; ring

/-- On the outgoing half-line the absolute frequency is bounded by its transition value. -/
theorem abs_outgoing_root_le (hK : 0 ≤ K) (hκ : κ ≤ 1) :
    |outgoingRoot n K κ| ≤ |outgoingRoot n K 1| := by
  by_cases hn : n = 0
  · simp only [hn, outgoingRoot, mul_zero, zero_mul, div_zero, abs_zero, le_refl]
  rw [outgoing_root_one, outgoingRoot, abs_div, abs_div, abs_mul, abs_mul,
    abs_of_nonneg hK, abs_of_nonneg (one_add_sqrt_pos _).le, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  apply div_le_div_of_nonneg_left hK
  · exact mul_pos (by norm_num) (abs_pos.mpr hn)
  · have hz := Real.one_le_sqrt.mpr (one_le_outgoing_discriminant (n := n) hK hκ)
    nlinarith only [mul_nonneg (abs_nonneg n) (sub_nonneg.mpr hz)]

/-- The outgoing frequency obeys the incident quadratic scale bound when the normalized
planar vector has squared length at most twenty and the temporal frequency is at least one. -/
theorem outgoing_root_le_five_mul_sq (Λ : ℝ) (v : ℝ × ℝ) (hn : 1 ≤ n)
    (hv : planarNormSq v ≤ 20) (hκ : κ ≤ 1) :
    outgoingRoot n (planarNormSq (Λ • v)) κ ≤ 5 * Λ ^ 2 := by
  have hK : 0 ≤ planarNormSq (Λ • v) := by unfold planarNormSq; positivity
  have hn' : 0 < n := zero_lt_one.trans_le hn
  calc
    _ ≤ |outgoingRoot n (planarNormSq (Λ • v)) κ| := le_abs_self _
    _ ≤ |outgoingRoot n (planarNormSq (Λ • v)) 1| := abs_outgoing_root_le hK hκ
    _ = planarNormSq (Λ • v) / (4 * n) := by
      rw [outgoing_root_one, abs_of_nonneg (div_nonneg hK (by positivity))]
    _ ≤ _ := by
      rw [planar_norm_sq_smul]
      apply (div_le_iff₀ (by positivity : 0 < 4 * n)).2
      have h₁ := mul_le_mul_of_nonneg_left hv (sq_nonneg Λ)
      have h₂ := mul_le_mul_of_nonneg_left hn (sq_nonneg Λ)
      nlinarith only [h₁, h₂]

/-- The spatial coefficient is the temporal-frequency scaling divided by the square root. -/
theorem outgoing_root_spatial_coefficient (hn : n ≠ 0)
    (hD : 0 ≤ outgoingDiscriminant n K κ) (a : ℝ) :
    a / (2 * (n - 2 * (κ - 1) * outgoingRoot n K κ)) =
      a / (2 * n * Real.sqrt (outgoingDiscriminant n K κ)) := by
  rw [outgoing_root_gap hn hD, mul_assoc]

/-- The spatial translation speed is `√b / z`, for either sign of the temporal frequency. -/
theorem outgoing_root_spatial_speed (hn : n ≠ 0) (hK : 0 ≤ K)
    (hD : 0 ≤ outgoingDiscriminant n K κ) :
    |Real.sqrt K / (2 * (n - 2 * (κ - 1) * outgoingRoot n K κ))| =
      Real.sqrt (K / (4 * n ^ 2)) / Real.sqrt (outgoingDiscriminant n K κ) := by
  rw [outgoing_root_spatial_coefficient hn hD, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg K), abs_of_nonneg (Real.sqrt_nonneg (outgoingDiscriminant n K κ)),
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_div hK,
    show 4 * n ^ 2 = (2 * n) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_div]

/-- The linear amplitude coefficient is `b / z²`, with `b = K / (4 n²)`. -/
theorem outgoing_root_amplitude_coefficient (hn : n ≠ 0)
    (hD : 0 < outgoingDiscriminant n K κ) :
    (n - (κ - 1) * outgoingRoot n K κ) * outgoingRoot n K κ /
        (n - 2 * (κ - 1) * outgoingRoot n K κ) ^ 2 =
      (K / (4 * n ^ 2)) / Real.sqrt (outgoingDiscriminant n K κ) ^ 2 := by
  rw [show (n - (κ - 1) * outgoingRoot n K κ) * outgoingRoot n K κ = K / 4 by
    linarith only [outgoing_root_quadratic hn hD.le]]
  rw [outgoing_root_gap hn hD.le]
  field_simp [hn, (Real.sqrt_pos.2 hD).ne']

/-- The nonlinear angular transport coefficient is exactly the time derivative of the root. -/
theorem deriv_outgoing_root (hn : n ≠ 0) (hD : 0 < outgoingDiscriminant n K κ) :
    deriv (outgoingRoot n K) κ =
      outgoingRoot n K κ ^ 2 / (n - 2 * (κ - 1) * outgoingRoot n K κ) :=
  (hasDerivAt_outgoing_root hn hD).deriv

/-- Substituting the differentiated primitive and multiplying by the normalizing factor
gives the four terms of the single-wave outgoing Burgers equation. -/
theorem outgoing_root_burgers_normalization (hn : n ≠ 0) (hK : 0 < K)
    (hD : 0 < outgoingDiscriminant n K κ) (q qκ ky qθ : ℝ) :
    let μ := outgoingRoot n K κ
    let G := n - 2 * (κ - 1) * μ
    (-μ / G) * ((n - (κ - 1) * μ) *
      (-(qκ * μ - q * deriv (outgoingRoot n K) κ) / μ ^ 2) +
      (κ - 1) * qκ - ky / (2 * μ) - μ * q * qθ) =
    qκ + ky / (2 * G) - (n - (κ - 1) * μ) * μ / G ^ 2 * q + μ ^ 2 / G * q * qθ := by
  have hμ : outgoingRoot n K κ ≠ 0 := div_ne_zero hK.ne'
    (mul_ne_zero (mul_ne_zero (by norm_num) hn) (one_add_sqrt_pos _).ne')
  have hG : n - 2 * (κ - 1) * outgoingRoot n K κ ≠ 0 :=
    (outgoing_root_gap hn hD.le).trans_ne (mul_ne_zero hn (Real.sqrt_pos.2 hD).ne')
  dsimp only
  rw [deriv_outgoing_root hn hD]
  generalize outgoingRoot n K κ = μ at hμ hG ⊢
  generalize hgap : n - 2 * (κ - 1) * μ = G at hG ⊢
  field_simp [hμ, hG]
  rw [← hgap]
  ring

/-- The root at `κ = 1` is the radial frequency `λ_m` of (3.22) at the actual angular lattice
scaling. -/
theorem outgoing_root_lattice_one (P Λ : ℕ) (m : ℤ × ℤ) :
    outgoingRoot (quadValue m / P)
      (planarNormSq ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P)) 1 =
    radialFrequency ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P) (quadValue m / P) :=
  outgoing_root_one _ _

/-- A nonzero angular lattice mode is smooth to every order throughout the outgoing
half-line, including at the transition. -/
theorem contDiffAt_outgoing_root_lattice {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {m : ℤ × ℤ} (hm : m ≠ 0) (hκ : κ ≤ 1) {j : WithTop ℕ∞} :
    ContDiffAt ℝ j
      (outgoingRoot (quadValue m / P)
        (planarNormSq ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P))) κ := by
  apply contDiffAt_outgoing_root
  · have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
    exact div_ne_zero (fun h ↦ hm (quad_value_injective (h.trans hzero.symm)))
      (Nat.cast_ne_zero.mpr hP.ne')
  · apply zero_lt_one.trans_le (one_le_outgoing_discriminant _ hκ)
    unfold planarNormSq
    positivity

/-- At an inward resonant lattice mode the root at the transition recovers the radial label. -/
theorem outgoing_root_lattice_one_eq_radial_label {P d Λ : ℕ}
    (hP : 0 < P) {r : WaveLattice} (hr : r.1 ≠ 0)
    (hres : latticeInwardSymbol P d Λ r = 0) :
    outgoingRoot (quadValue r.1 / P)
      (planarNormSq ((Λ : ℝ) * r.1.1 / P, (Λ : ℝ) * r.1.2 / P)) 1 = quadValue r.2 / d :=
  (outgoing_root_lattice_one P Λ r.1).trans
    (quad_value_div_eq_radial_frequency_of_lattice_resonance hP hr hres).symm

end NLW

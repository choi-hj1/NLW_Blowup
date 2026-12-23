module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar model estimate for the scaled acoustic equation

The angular entries are taken in an orthonormal frame on the reference sphere.
The comparison uses real scalar arithmetic and includes both signs of the radial coordinate.
-/

public section

namespace NLW

/-- The pointwise second-order data used by the scaled acoustic right-hand side.
The first three entries are twice the corresponding derivatives of `G`.
The angular entries are components of gradients or of the covariant Hessian of `G`. -/
structure ScaledAcousticJet where
  R : ℝ
  Rκ : ℝ
  Ra : ℝ
  Ga : ℝ
  Gaa : ℝ
  G₁ : ℝ
  G₂ : ℝ
  Gκ₁ : ℝ
  Gκ₂ : ℝ
  Ga₁ : ℝ
  Ga₂ : ℝ
  G₁₁ : ℝ
  G₁₂ : ℝ
  G₂₂ : ℝ

namespace ScaledAcousticJet

/-- A common absolute bound on the entries of the scaled acoustic jet. -/
@[expose] def Bounded (j : ScaledAcousticJet) (B : ℝ) : Prop :=
  |j.R| ≤ B ∧ |j.Rκ| ≤ B ∧ |j.Ra| ≤ B ∧ |j.Ga| ≤ B ∧ |j.Gaa| ≤ B ∧
    |j.G₁| ≤ B ∧ |j.G₂| ≤ B ∧ |j.Gκ₁| ≤ B ∧ |j.Gκ₂| ≤ B ∧
    |j.Ga₁| ≤ B ∧ |j.Ga₂| ≤ B ∧ |j.G₁₁| ≤ B ∧ |j.G₁₂| ≤ B ∧ |j.G₂₂| ≤ B

/-- The scalar chart denominator. -/
@[expose] noncomputable def chartDenom (α L κ : ℝ) : ℝ := 1 - α * L * κ

/-- The ratio of the angular metrics, denoted by `b_J` in the equation. -/
@[expose] noncomputable def angularCoeff (α L κ : ℝ) : ℝ :=
  ((1 - α * L) / chartDenom α L κ) ^ 2

/-- The radial partial of the angular coefficient. -/
@[expose] noncomputable def angularCoeffκ (α L κ : ℝ) : ℝ :=
  2 * (α * L) * (angularCoeff α L κ / chartDenom α L κ)

/-- The squared angular gradient of the profile. -/
@[expose] noncomputable def gradSq (j : ScaledAcousticJet) : ℝ := j.G₁ * j.G₁ + j.G₂ * j.G₂

/-- The angular pairing of the gradients of the profile and its radial partial. -/
@[expose] noncomputable def gradGκ (j : ScaledAcousticJet) : ℝ :=
  j.G₁ * j.Gκ₁ + j.G₂ * j.Gκ₂

/-- The angular pairing of the gradients of the profile and its phase partial. -/
@[expose] noncomputable def gradGa (j : ScaledAcousticJet) : ℝ :=
  j.G₁ * j.Ga₁ + j.G₂ * j.Ga₂

/-- The angular Hessian evaluated twice on the angular gradient of the profile. -/
@[expose] noncomputable def hessGG (j : ScaledAcousticJet) : ℝ :=
  j.G₁ * (j.G₁₁ * j.G₁ + j.G₁₂ * j.G₂) + j.G₂ * (j.G₁₂ * j.G₁ + j.G₂₂ * j.G₂)

/-- The angular Laplacian of the profile. -/
@[expose] noncomputable def lapG (j : ScaledAcousticJet) : ℝ := j.G₁₁ + j.G₂₂

/-- The phase slope `w`. -/
@[expose] noncomputable def slope (j : ScaledAcousticJet) (α : ℝ) : ℝ := 1 + α * j.Ga

/-- The metric numerator `H` in the scaled equation. -/
@[expose] noncomputable def numerator (j : ScaledAcousticJet) (α L κ : ℝ) : ℝ :=
  2 * j.R - α * κ * j.R ^ 2 - α * angularCoeff α L κ * j.gradSq

/-- The radial partial of `H`, including differentiation of the angular coefficient. -/
@[expose] noncomputable def numeratorκ (j : ScaledAcousticJet) (α L κ : ℝ) : ℝ :=
  2 * j.Rκ - α * (j.R ^ 2 + 2 * κ * j.R * j.Rκ +
    angularCoeffκ α L κ * j.gradSq + 2 * angularCoeff α L κ * j.gradGκ)

/-- The phase partial of `H`. The chart factor is independent of phase time. -/
@[expose] noncomputable def numeratorA (j : ScaledAcousticJet) (α L κ : ℝ) : ℝ :=
  2 * j.Ra - α * (2 * κ * j.R * j.Ra + 2 * angularCoeff α L κ * j.gradGa)

/-- The angular contraction of the gradients of `G` and `H`. The angular derivative
of `R` is twice the gradient of `G_κ`, and the derivative of the squared gradient
contributes twice the covariant Hessian evaluated on the gradient of `G`. -/
@[expose] noncomputable def gradGNumerator (j : ScaledAcousticJet) (α L κ : ℝ) : ℝ :=
  2 * (2 * j.gradGκ) - α * (2 * κ * j.R * (2 * j.gradGκ) +
    2 * angularCoeff α L κ * j.hessGG)

/-- The chart coefficient has the stated radial derivative wherever the chart
denominator is nonzero. -/
theorem hasDerivAt_angularCoeff {α L κ : ℝ} (hd : chartDenom α L κ ≠ 0) :
    HasDerivAt (angularCoeff α L) (angularCoeffκ α L κ) κ := by
  have hDen : HasDerivAt (chartDenom α L) (-(α * L)) κ := by
    change HasDerivAt (fun z : ℝ => 1 - α * L * z) (-(α * L)) κ
    simpa only [mul_one] using
      HasDerivAt.const_sub 1 (HasDerivAt.const_mul (α * L) (hasDerivAt_id' κ))
  have h := ((hasDerivAt_const κ (1 - α * L)).fun_div hDen hd).fun_pow 2
  change HasDerivAt (fun z : ℝ => ((1 - α * L) / chartDenom α L z) ^ 2)
    (angularCoeffκ α L κ) κ
  convert h using 1
  simp only [angularCoeffκ, angularCoeff, Nat.cast_ofNat, zero_mul, zero_sub,
    Nat.reduceSub, pow_one]
  field_simp [hd]

private theorem hasDerivAt_numerator_along {α s κ' b' R' u' v' : ℝ}
    {κ b R u v : ℝ → ℝ} (hκ : HasDerivAt κ κ' s) (hb : HasDerivAt b b' s)
    (hR : HasDerivAt R R' s) (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun z => 2 * R z - α * κ z * R z ^ 2 -
      α * b z * (u z * u z + v z * v z))
      (2 * R' - α * (κ' * R s ^ 2 + 2 * κ s * R s * R' +
        b' * (u s * u s + v s * v s) + 2 * b s * (u s * u' + v s * v'))) s := by
  have h := ((HasDerivAt.const_mul 2 hR).fun_sub
    ((HasDerivAt.const_mul α hκ).fun_mul (hR.fun_pow 2))).fun_sub
    ((HasDerivAt.const_mul α hb).fun_mul ((hu.fun_mul hu).fun_add (hv.fun_mul hv)))
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Along a radial coordinate line, the jet entry `numeratorκ` is the actual
derivative of the numerator. -/
theorem hasDerivAt_numeratorκ (j : ℝ → ScaledAcousticJet) {α L κ : ℝ}
    (hd : chartDenom α L κ ≠ 0)
    (hR : HasDerivAt (fun z => (j z).R) (j κ).Rκ κ)
    (h₁ : HasDerivAt (fun z => (j z).G₁) (j κ).Gκ₁ κ)
    (h₂ : HasDerivAt (fun z => (j z).G₂) (j κ).Gκ₂ κ) :
    HasDerivAt (fun z => (j z).numerator α L z) ((j κ).numeratorκ α L κ) κ := by
  simpa only [numerator, numeratorκ, gradSq, gradGκ, id_eq, one_mul] using
    hasDerivAt_numerator_along (hasDerivAt_id' κ) (hasDerivAt_angularCoeff hd) hR h₁ h₂

/-- Along a phase coordinate line, the jet entry `numeratorA` is the actual
derivative of the numerator. -/
theorem hasDerivAt_numeratorA (j : ℝ → ScaledAcousticJet) {α L κ a : ℝ}
    (hR : HasDerivAt (fun z => (j z).R) (j a).Ra a)
    (h₁ : HasDerivAt (fun z => (j z).G₁) (j a).Ga₁ a)
    (h₂ : HasDerivAt (fun z => (j z).G₂) (j a).Ga₂ a) :
    HasDerivAt (fun z => (j z).numerator α L κ) ((j a).numeratorA α L κ) a := by
  simpa only [numerator, numeratorA, gradSq, gradGa, zero_mul, zero_add, add_zero] using
    hasDerivAt_numerator_along (hasDerivAt_const a κ)
      (hasDerivAt_const a (angularCoeff α L κ)) hR h₁ h₂

/-- Along an angular curve tangent to the gradient of the profile, the derivative
of the numerator is the scalar angular contraction. The two gradient components
are differentiated in a frame parallel along the curve at the evaluation point. -/
theorem hasDerivAt_gradGNumerator (j : ℝ → ScaledAcousticJet) {α L κ s : ℝ}
    (hR : HasDerivAt (fun z => (j z).R) (2 * (j s).gradGκ) s)
    (h₁ : HasDerivAt (fun z => (j z).G₁)
      ((j s).G₁₁ * (j s).G₁ + (j s).G₁₂ * (j s).G₂) s)
    (h₂ : HasDerivAt (fun z => (j z).G₂)
      ((j s).G₁₂ * (j s).G₁ + (j s).G₂₂ * (j s).G₂) s) :
    HasDerivAt (fun z => (j z).numerator α L κ) ((j s).gradGNumerator α L κ) s := by
  simpa only [numerator, gradGNumerator, gradSq, hessGG, zero_mul, zero_add, add_zero] using
    hasDerivAt_numerator_along (hasDerivAt_const s κ)
      (hasDerivAt_const s (angularCoeff α L κ)) hR h₁ h₂

/-- The right-hand side of the scaled equation, with all numerator derivatives
evaluated from the scalar jet. -/
@[expose] noncomputable def scaledRhs (j : ScaledAcousticJet) (α L κ δ : ℝ) : ℝ :=
  let d := chartDenom α L κ
  let b := angularCoeff α L κ
  let H := j.numerator α L κ
  let w := j.slope α
  κ * j.Rκ + b / 2 * j.lapG + 2 * L / d + (α - 2 * α * L * κ / d) * j.R -
    (1 - α * κ * j.R) * (j.numeratorκ α L κ / H) +
    α * b / (2 * H) * j.gradGNumerator α L κ +
    (1 + 2 * α) / 2 * (j.numeratorA α L κ / w - H * (α * j.Gaa) / w ^ 2 + δ * (H / w))

/-- The leading scalar expression in the model equation. -/
@[expose] noncomputable def modelRhs (j : ScaledAcousticJet) (L κ δ : ℝ) : ℝ :=
  j.Ra + (κ - 1 / j.R) * j.Rκ + j.lapG / 2 + δ * j.R + 2 * L

/-- The scaled expression at zero scaling parameter is exactly the model. -/
theorem scaledRhs_zero (j : ScaledAcousticJet) (L κ δ : ℝ) (hR : j.R ≠ 0) :
    j.scaledRhs 0 L κ δ = j.modelRhs L κ δ := by
  simp [scaledRhs, modelRhs, chartDenom, angularCoeff, numerator, numeratorκ, numeratorA, slope]
  field_simp [hR]
  ring

end ScaledAcousticJet

private structure ScalarControl (t α : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  left : |x| ≤ t ^ n
  right : |y| ≤ t ^ n
  error : |x - y| ≤ α * t ^ n

namespace ScalarControl

variable {t α x y u v : ℝ} {m n : ℕ}

private theorem const (hα : 0 ≤ α) (hx : |x| ≤ t) : ScalarControl t α 1 x x := by
  rw [← pow_one t] at hx
  exact ⟨hx, hx, by
    rw [sub_self, abs_zero]
    exact mul_nonneg hα ((abs_nonneg x).trans hx)⟩

private theorem parameter (hα : 0 ≤ α) (hα₁ : α ≤ 1) (ht : 2 ≤ t) :
    ScalarControl t α 1 α 0 := by
  have ht₁ : 1 ≤ t := by linarith
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [pow_one, sub_zero, abs_of_nonneg hα, abs_zero]
  · exact hα₁.trans ht₁
  · linarith
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁ hα

private theorem weaken (h : ScalarControl t α m x y) (ht : 2 ≤ t)
    (hα : 0 ≤ α) (hmn : m ≤ n) : ScalarControl t α n x y := by
  have hp := pow_le_pow_right₀ (show 1 ≤ t by linarith) hmn
  exact ⟨h.left.trans hp, h.right.trans hp, h.error.trans (mul_le_mul_of_nonneg_left hp hα)⟩

private theorem add (h : ScalarControl t α m x y) (h' : ScalarControl t α n u v)
    (ht : 2 ≤ t) (hα : 0 ≤ α) : ScalarControl t α (max m n + 1) (x + u) (y + v) := by
  let p := max m n
  have hx := h.weaken ht hα (le_max_left m n)
  have hu := h'.weaken ht hα (le_max_right m n)
  have hp : t ^ p + t ^ p ≤ t ^ (p + 1) := by
    rw [pow_succ, ← two_mul, mul_comm (2 : ℝ) (t ^ p)]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg (by linarith) _)
  refine ⟨(abs_add_le ..).trans ((add_le_add hx.left hu.left).trans hp),
    (abs_add_le ..).trans ((add_le_add hx.right hu.right).trans hp), ?_⟩
  rw [show x + u - (y + v) = (x - y) + (u - v) by ring]
  exact (abs_add_le ..).trans ((add_le_add hx.error hu.error).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hp hα))

private theorem sub (h : ScalarControl t α m x y) (h' : ScalarControl t α n u v)
    (ht : 2 ≤ t) (hα : 0 ≤ α) : ScalarControl t α (max m n + 1) (x - u) (y - v) := by
  have hn : ScalarControl t α n (-u) (-v) := by
    exact ⟨by simpa only [abs_neg] using h'.left, by simpa only [abs_neg] using h'.right,
      by rw [show -u - -v = -(u - v) by ring, abs_neg]; exact h'.error⟩
  simpa only [sub_eq_add_neg] using h.add hn ht hα

private theorem mul (h : ScalarControl t α m x y) (h' : ScalarControl t α n u v)
    (ht : 2 ≤ t) (hα : 0 ≤ α) : ScalarControl t α (m + n + 1) (x * u) (y * v) := by
  have ht₁ : 1 ≤ t := by linarith
  have hp := pow_le_pow_right₀ ht₁ (Nat.le_succ (m + n))
  have habs {a b : ℝ} (ha : |a| ≤ t ^ m) (hb : |b| ≤ t ^ n) :
      |a * b| ≤ t ^ (m + n + 1) := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans
      (by rw [← pow_add]; exact hp)
  refine ⟨habs h.left h'.left, habs h.right h'.right, ?_⟩
  rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  calc
    |x - y| * |u| + |y| * |u - v| ≤
        (α * t ^ m) * t ^ n + t ^ m * (α * t ^ n) :=
      add_le_add (mul_le_mul h.error h'.left (abs_nonneg _) (by positivity))
        (mul_le_mul h.right h'.error (abs_nonneg _) (by positivity))
    _ = α * (t ^ (m + n) * 2) := by rw [pow_add]; ring
    _ ≤ α * t ^ (m + n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hα

private theorem inverse (h : ScalarControl t α n x y) (ht : 2 ≤ t) (hα : 0 ≤ α)
    (hy : 0 < y) (hyi : y⁻¹ ≤ t) (hsmall : α * t ^ n ≤ (2 * t)⁻¹) :
    0 < x ∧ ScalarControl t α (n + 3) x⁻¹ y⁻¹ := by
  have ht₀ : 0 < t := by linarith
  have ht₁ : 1 ≤ t := by linarith
  have ht₂ : 0 < 2 * t := by positivity
  have hhalf : (2 * t)⁻¹ = t⁻¹ / 2 := by rw [mul_inv_rev, div_eq_mul_inv]
  have hminY : t⁻¹ ≤ y := (inv_le_comm₀ hy ht₀).mp hyi
  have hminX : (2 * t)⁻¹ ≤ x := by
    have he := neg_abs_le (x - y)
    rw [hhalf] at hsmall ⊢
    linarith only [he, h.error, hsmall, hminY]
  have hx : 0 < x := (inv_pos.mpr ht₂).trans_le hminX
  have hxi : x⁻¹ ≤ 2 * t := (inv_le_comm₀ hx ht₂).mpr hminX
  have htp : 2 * t ≤ t ^ 2 := by
    rw [pow_two, mul_comm (2 : ℝ) t]
    exact mul_le_mul_of_nonneg_left ht ht₀.le
  have hpower : t ^ 2 ≤ t ^ (n + 3) := pow_le_pow_right₀ ht₁ (by omega)
  refine ⟨hx, ⟨(abs_of_pos (inv_pos.mpr hx)).trans_le (hxi.trans (htp.trans hpower)),
    (abs_of_pos (inv_pos.mpr hy)).trans_le (hyi.trans
      ((by linarith : t ≤ 2 * t).trans (htp.trans hpower))), ?_⟩⟩
  have hdiff : x⁻¹ - y⁻¹ = (y - x) * x⁻¹ * y⁻¹ := by
    field_simp [hx.ne', hy.ne']
  rw [hdiff, abs_mul, abs_mul, abs_sub_comm y x, abs_of_pos (inv_pos.mpr hx),
    abs_of_pos (inv_pos.mpr hy)]
  calc
    |x - y| * x⁻¹ * y⁻¹ ≤ (α * t ^ n) * (2 * t) * t :=
      mul_le_mul (mul_le_mul h.error hxi (inv_pos.mpr hx).le (by positivity)) hyi
        (inv_pos.mpr hy).le (by positivity)
    _ ≤ α * t ^ (n + 3) := by
      rw [pow_add]
      calc
        α * t ^ n * (2 * t) * t = α * t ^ n * ((2 * t) * t) := by ring
        _ ≤ α * t ^ n * (t ^ 2 * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp ht₀.le) (by positivity)
        _ = _ := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ t 2, mul_assoc α]

private theorem div (h : ScalarControl t α m x y) (h' : ScalarControl t α n u⁻¹ v⁻¹)
    (ht : 2 ≤ t) (hα : 0 ≤ α) : ScalarControl t α (m + n + 1) (x / u) (y / v) := by
  simpa only [div_eq_mul_inv] using h.mul h' ht hα

end ScalarControl

namespace ScaledAcousticJet

/-- Uniform scalar comparison of the scaled and model expressions. The smallness
condition also gives positivity of the chart denominator, phase slope, and metric
numerator. The threshold and error exponents are independent of all jet entries. -/
theorem scaledRhs_model_estimate (j : ScaledAcousticJet) {α L κ δ B : ℝ}
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hL : |L| ≤ B) (hκ : |κ| ≤ B) (hδ : |δ| ≤ B)
    (hj : j.Bounded B) (hR : 0 < j.R) (hRi : j.R⁻¹ ≤ B) :
    0 < chartDenom α L κ ∧ 0 < j.slope α ∧ 0 < j.numerator α L κ ∧
      |j.scaledRhs α L κ δ - j.modelRhs L κ δ| ≤ α * (2 * B) ^ 128 := by
  let t := 2 * B
  have ht : 2 ≤ t := by dsimp only [t]; linarith
  have ht₁ : 1 ≤ t := by linarith
  have hBt : B ≤ t := by dsimp only [t]; linarith
  have hα₁ : α ≤ 1 := by
    have hp : 1 ≤ t ^ 64 := one_le_pow₀ ht₁
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hα : α ≤ α * t ^ 64)
      |>.trans hsmall
  have hnear {n : ℕ} (hn : n ≤ 62) : α * t ^ n ≤ (2 * t)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * t)]
    calc
      α * t ^ n * (2 * t) ≤ α * t ^ (n + 2) := by
        rw [pow_add, ← mul_assoc α (t ^ n) (t ^ 2), pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity))
          (by positivity)
      _ ≤ α * t ^ 64 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (by omega)) hα
      _ ≤ 1 := hsmall
  have fixed {x : ℝ} (hx : |x| ≤ B) : ScalarControl t α 1 x x :=
    ScalarControl.const hα (hx.trans hBt)
  have c1 : ScalarControl t α 1 1 1 := ScalarControl.const hα (by simpa using ht₁)
  have c2 : ScalarControl t α 1 2 2 := ScalarControl.const hα (by simpa using ht)
  have cHalf : ScalarControl t α 1 (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ :=
    ScalarControl.const hα ((by norm_num : |(2 : ℝ)⁻¹| ≤ 2).trans ht)
  have ca := ScalarControl.parameter hα hα₁ ht
  rcases hj with ⟨hR₀, hRκ, hRa, hGa, hGaa, hg₁, hg₂, hgκ₁, hgκ₂,
    hga₁, hga₂, hg₁₁, hg₁₂, hg₂₂⟩
  have cL := fixed hL
  have cκ := fixed hκ
  have cδ := fixed hδ
  have cR := fixed hR₀
  have cRκ := fixed hRκ
  have cRa := fixed hRa
  have cGa := fixed hGa
  have cGaa := fixed hGaa
  have cg₁ := fixed hg₁
  have cg₂ := fixed hg₂
  have cgκ₁ := fixed hgκ₁
  have cgκ₂ := fixed hgκ₂
  have cga₁ := fixed hga₁
  have cga₂ := fixed hga₂
  have cg₁₁ := fixed hg₁₁
  have cg₁₂ := fixed hg₁₂
  have cg₂₂ := fixed hg₂₂
  have cq : ScalarControl t α 4 j.gradSq j.gradSq :=
    (cg₁.mul cg₁ ht hα).add (cg₂.mul cg₂ ht hα) ht hα
  have cqκ : ScalarControl t α 4 j.gradGκ j.gradGκ :=
    (cg₁.mul cgκ₁ ht hα).add (cg₂.mul cgκ₂ ht hα) ht hα
  have cqa : ScalarControl t α 4 j.gradGa j.gradGa :=
    (cg₁.mul cga₁ ht hα).add (cg₂.mul cga₂ ht hα) ht hα
  have chess : ScalarControl t α 7 j.hessGG j.hessGG :=
    (cg₁.mul ((cg₁₁.mul cg₁ ht hα).add (cg₁₂.mul cg₂ ht hα) ht hα) ht hα).add
      (cg₂.mul ((cg₁₂.mul cg₁ ht hα).add (cg₂₂.mul cg₂ ht hα) ht hα) ht hα) ht hα
  have clap : ScalarControl t α 2 j.lapG j.lapG := cg₁₁.add cg₂₂ ht hα
  have caL := ca.mul cL ht hα
  have cd : ScalarControl t α 6 (chartDenom α L κ) 1 := by
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      chartDenom, zero_mul, sub_zero] using c1.sub (caL.mul cκ ht hα) ht hα
  have cw : ScalarControl t α 4 (j.slope α) 1 := by
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      slope, zero_mul, add_zero] using c1.add (ca.mul cGa ht hα) ht hα
  have hOneInv : (1 : ℝ)⁻¹ ≤ t := by simpa only [inv_one] using ht₁
  obtain ⟨hd, cdi⟩ := cd.inverse ht hα zero_lt_one hOneInv (hnear (by decide))
  obtain ⟨hw, cwi⟩ := cw.inverse ht hα zero_lt_one hOneInv (hnear (by decide))
  have cbBase := (c1.sub caL ht hα).div cdi ht hα
  have cb : ScalarControl t α 29 (angularCoeff α L κ) 1 := by
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      angularCoeff, pow_two, zero_mul, sub_zero, div_one, one_mul] using
      cbBase.mul cbBase ht hα
  have cbκ : ScalarControl t α 45 (angularCoeffκ α L κ) 0 := by
    simpa only [angularCoeffκ, zero_mul, mul_zero] using
      (c2.mul caL ht hα).mul (cb.div cdi ht hα) ht hα
  have cR₂ := cR.mul cR ht hα
  have cH : ScalarControl t α 37 (j.numerator α L κ) (2 * j.R) := by
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      numerator, pow_two, zero_mul, sub_zero] using
      ((c2.mul cR ht hα).sub ((ca.mul cκ ht hα).mul cR₂ ht hα) ht hα).sub
        ((ca.mul cb ht hα).mul cq ht hα) ht hα
  have hR₂ : 0 < 2 * j.R := by positivity
  have hR₂i : (2 * j.R)⁻¹ ≤ t := by
    apply le_trans _ (hRi.trans hBt)
    apply (inv_le_inv₀ hR₂ hR).mpr
    linarith
  obtain ⟨hH, cHi⟩ := cH.inverse ht hα hR₂ hR₂i (hnear (by decide))
  have c2κR := (c2.mul cκ ht hα).mul cR ht hα
  have c2b := c2.mul cb ht hα
  have cHκ : ScalarControl t α 55 (j.numeratorκ α L κ) (2 * j.Rκ) := by
    have cRadial := cR₂.add (c2κR.mul cRκ ht hα) ht hα
    have cAngular := (cRadial.add (cbκ.mul cq ht hα) ht hα).add
      (c2b.mul cqκ ht hα) ht hα
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      numeratorκ, pow_two, zero_mul, sub_zero] using
      (c2.mul cRκ ht hα).sub (ca.mul cAngular ht hα) ht hα
  have cHa : ScalarControl t α 40 (j.numeratorA α L κ) (2 * j.Ra) := by
    have cParts := (c2κR.mul cRa ht hα).add (c2b.mul cqa ht hα) ht hα
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      numeratorA, zero_mul, sub_zero] using
      (c2.mul cRa ht hα).sub (ca.mul cParts ht hα) ht hα
  have cGradH : ScalarControl t α 43 (j.gradGNumerator α L κ) (2 * (2 * j.gradGκ)) := by
    have cGradR := c2.mul cqκ ht hα
    have cParts := (c2κR.mul cGradR ht hα).add (c2b.mul chess ht hα) ht hα
    simpa +decide only [Nat.max_def, Nat.reduceAdd, ite_true, ite_false,
      gradGNumerator, zero_mul, sub_zero] using
      (c2.mul cGradR ht hα).sub (ca.mul cParts ht hα) ht hα
  have cLap := (cb.mul cHalf ht hα).mul clap ht hα
  have cConst := (c2.mul cL ht hα).div cdi ht hα
  have cTransport := (ca.sub ((((c2.mul ca ht hα).mul cL ht hα).mul cκ ht hα).div
    cdi ht hα) ht hα).mul cR ht hα
  have cLogκ := (c1.sub ((ca.mul cκ ht hα).mul cR ht hα) ht hα).mul
    (cHκ.div cHi ht hα) ht hα
  have c2Hi : ScalarControl t α 42 (2 * j.numerator α L κ)⁻¹ (2 * (2 * j.R))⁻¹ := by
    simpa only [mul_inv_rev, mul_comm] using cHalf.mul cHi ht hα
  have cLogGrad := ((ca.mul cb ht hα).div c2Hi ht hα).mul cGradH ht hα
  have cwSq : ScalarControl t α 15 ((j.slope α) ^ 2)⁻¹ ((1 : ℝ) ^ 2)⁻¹ := by
    simpa only [pow_two, mul_inv_rev] using cwi.mul cwi ht hα
  have cTime := (cHa.div cwi ht hα).sub
    ((cH.mul (ca.mul cGaa ht hα) ht hα).div cwSq ht hα) ht hα
  have cDamped := cTime.add (cδ.mul (cH.div cwi ht hα) ht hα) ht hα
  have cTimeScaled := ((c1.add (c2.mul ca ht hα) ht hα).mul cHalf ht hα).mul cDamped ht hα
  have cSum := ((((((cκ.mul cRκ ht hα).add cLap ht hα).add cConst ht hα).add
    cTransport ht hα).sub cLogκ ht hα).add cLogGrad ht hα).add cTimeScaled ht hα
  have hcomparison : |j.scaledRhs α L κ δ - j.scaledRhs 0 L κ δ| ≤ α * t ^ 128 := by
    have he := (cSum.weaken ht hα (show _ ≤ 128 by decide)).error
    simpa only [scaledRhs, angularCoeff, chartDenom, slope, numerator, numeratorκ, numeratorA,
      gradGNumerator, div_eq_mul_inv, zero_mul, mul_zero, sub_zero, add_zero, div_one, inv_one,
      one_pow, one_mul, mul_one, mul_add] using he
  exact ⟨hd, hw, hH, by simpa only [j.scaledRhs_zero L κ δ hR.ne'] using hcomparison⟩

end ScaledAcousticJet

end NLW

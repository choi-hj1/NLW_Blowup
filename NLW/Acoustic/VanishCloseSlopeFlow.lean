module

public import NLW.Acoustic.VanishCloseSlopeFrame
public import NLW.Acoustic.VanishClosePathEstJet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the core in hyperbolic form and the cosine along a ray

(7.23) and (7.25). In the similarity variable the drift and the inverse metric of the graph are
functions of the pairings of `VanishCloseSlopeBracket` for the differential `a = ∇ψ + y / (1 -
|y|²)` of the graph in the hyperboloid variable.

* `kleinGradient`: this differential.
* `inner_pathJetDrift_klein`, `inner_pathJetMetric_klein`: the symbols.
* `kleinCosine`: the normalized cosine formula for a covector and a Klein-unit
  second differential.
* `hasDerivAt_kleinCosine`: its derivative along a controlled ray is the rate of
  `VanishCloseSlopeRate`.
* `hasDerivAt_kleinHamiltonian`: the base derivative of `k - v m`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

/-- The differential of the graph in the hyperboloid variable, read in the
similarity variable. -/
@[expose] def kleinGradient (g y : Space) : Space := g + (1 - ‖y‖ ^ 2)⁻¹ • y

theorem one_sub_norm_sq_pos {y : Space} (hy : ‖y‖ < 1) : 0 < 1 - ‖y‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg y) hy two_ne_zero)

/-- The radicand, `W` in (7.23), is the hyperbolic gap of the differential. -/
theorem one_sub_kleinPair_kleinGradient {y : Space} (hy : ‖y‖ < 1) (g : Space) :
    1 - kleinPair y (kleinGradient g y) (kleinGradient g y) =
      (1 - ‖y‖ ^ 2) * pathJetRadicand g y := by
  have hs := (one_sub_norm_sq_pos hy).ne'
  simp only [kleinPair, kleinGradient, pathJetRadicand, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm g y]
  simp only [real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem kleinPair_kleinGradient {y : Space} (hy : ‖y‖ < 1) (g ζ : Space) :
    kleinPair y (kleinGradient g y) ζ =
      (1 - ‖y‖ ^ 2) * ((1 - ⟪g, y⟫_ℝ) * ⟪y, ζ⟫_ℝ + ⟪g, ζ⟫_ℝ) := by
  have hs := (one_sub_norm_sq_pos hy).ne'
  simp only [kleinPair, kleinGradient, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g y]
  field_simp
  ring

/-- The drift in hyperbolic form. -/
theorem inner_pathJetDrift_klein {y : Space} (hy : ‖y‖ < 1) (w : ℝ) (g ζ : Space) :
    let a := kleinGradient g y
    ⟪pathJetDrift w g y, ζ⟫_ℝ = w * kleinPair y a ζ / (1 - kleinPair y a a) := by
  intro a
  have hs := (one_sub_norm_sq_pos hy).ne'
  rw [inner_pathJetDrift, one_sub_kleinPair_kleinGradient hy, kleinPair_kleinGradient hy]
  rw [mul_left_comm w, mul_div_mul_left _ _ hs]
  ring

/-- The inverse metric in hyperbolic form. -/
theorem inner_pathJetMetric_klein {y : Space} (hy : ‖y‖ < 1) (w : ℝ) {g : Space}
    (hN : pathJetRadicand g y ≠ 0) (ζ η : Space) :
    let a := kleinGradient g y
    ⟪pathJetMetric w g y ζ, η⟫_ℝ = w ^ 2 * (kleinPair y a ζ * kleinPair y a η +
      (1 - kleinPair y a a) * kleinPair y ζ η) / (1 - kleinPair y a a) ^ 2 := by
  intro a
  have hs := (one_sub_norm_sq_pos hy).ne'
  have hW : 1 - kleinPair y a a = (1 - ‖y‖ ^ 2) * pathJetRadicand g y :=
    one_sub_kleinPair_kleinGradient hy g
  have hW₀ : 1 - kleinPair y a a ≠ 0 := by
    rw [hW]
    exact mul_ne_zero hs hN
  have e : w ^ 2 / pathJetRadicand g y = w ^ 2 * (1 - ‖y‖ ^ 2) / (1 - kleinPair y a a) := by
    rw [hW]
    field_simp
  rw [pathJetMetric, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_pathJetDrift_klein hy, inner_pathJetDrift_klein hy, e]
  change w * kleinPair y a ζ / (1 - kleinPair y a a) *
      (w * kleinPair y a η / (1 - kleinPair y a a)) +
    w ^ 2 * (1 - ‖y‖ ^ 2) / (1 - kleinPair y a a) * (⟪ζ, η⟫_ℝ - ⟪y, ζ⟫_ℝ * ⟪y, η⟫_ℝ) = _
  have h : kleinPair y ζ η = (1 - ‖y‖ ^ 2) * (⟪ζ, η⟫_ℝ - ⟪y, ζ⟫_ℝ * ⟪y, η⟫_ℝ) := rfl
  rw [h]
  generalize 1 - kleinPair y a a = W at hW₀
  field_simp

/-! ### The cosine -/

/-- The normalized cosine formula for the covector `ζ` and the differential `e`.
It is the cosine in the inverse metric of a graph with differential `a` when `e` is
Klein-unit (`kleinPair y e e = 1`) and the gap `1 - kleinPair y a a` is positive.
For other `e` the metric cosine has `V² + W * kleinPair y e e`, with
`V = kleinPair y a e` and `W = 1 - kleinPair y a a`, where this formula has `V² + W`. -/
@[expose] def kleinCosine (y a e ζ : Space) : ℝ :=
  (kleinPair y a ζ * kleinPair y a e + (1 - kleinPair y a a) * kleinPair y e ζ) /
    (Real.sqrt (kleinPair y a e ^ 2 + (1 - kleinPair y a a)) *
      Real.sqrt (kleinPair y a ζ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ ζ))

/-- The cosine does not change under dilation of the covector. -/
theorem kleinCosine_smul {c : ℝ} (hc : 0 < c) (y a e ζ : Space) :
    kleinCosine y a e (c • ζ) = kleinCosine y a e ζ := by
  have h (p : Space) : kleinPair y p (c • ζ) = c * kleinPair y p ζ := by
    rw [kleinPair_comm, kleinPair_smul_left, kleinPair_comm]
  rw [kleinCosine, kleinCosine, h, h, h, kleinPair_smul_left]
  rw [show (c * kleinPair y a ζ) ^ 2 + (1 - kleinPair y a a) * (c * (c * kleinPair y ζ ζ)) =
    c ^ 2 * (kleinPair y a ζ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ ζ) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [show c * kleinPair y a ζ * kleinPair y a e + (1 - kleinPair y a a) * (c * kleinPair y e ζ) =
    c * (kleinPair y a ζ * kleinPair y a e + (1 - kleinPair y a a) * kleinPair y e ζ) by ring,
    mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-- **The derivative of the cosine along a controlled ray.** The base point moves
with the velocity of the Hamiltonian `k - v m`, the time with velocity `-v`; the
covector is normalized by `A² + W B = W²`. The derivative is the rate of
`VanishCloseSlopeRate`. The quantity differentiated is the formula `kleinCosine`;
it is the metric cosine only where `e` is Klein-unit (`kleinPair y e e = 1`) on the
positive-gap locus, and that normalization of `e` is not assumed here. -/
theorem hasDerivAt_kleinCosine {S T : Space →L[ℝ] Space} {y ω ζ' : Space}
    {Y a e Z : ℝ → Space} {w v d : ℝ}
    (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (hy : Y 0 = y)
    (hW : 0 < 1 - kleinPair y (a 0) (a 0))
    (hnorm : kleinPair y (a 0) (Z 0) ^ 2 +
      (1 - kleinPair y (a 0) (a 0)) * kleinPair y (Z 0) (Z 0) =
        (1 - kleinPair y (a 0) (a 0)) ^ 2) :
    let W := 1 - kleinPair y (a 0) (a 0)
    let M := kleinPair y (a 0) (Z 0) / W
    let V := kleinPair y (a 0) (e 0)
    let P := kleinPair y (e 0) (Z 0) / W
    let σ := Real.sqrt (V ^ 2 + W)
    let FA := w * (M - v) / W
    let FB := w / (2 * W)
    let FW := -(w * (1 + M ^ 2 - 2 * v * M) / (2 * W))
    let u := kleinDual y (FA • a 0 + (2 * FB) • Z 0)
    let H := kleinHess S y (a 0)
    let N := kleinHess T y (e 0)
    HasDerivAt Y u 0 → HasDerivAt a (S u - v • ω) 0 → HasDerivAt e (T u) 0 → HasDerivAt Z ζ' 0 →
    (∀ x, ⟪ζ', x⟫_ℝ =
      -(FA * (kleinPair y (S x) (Z 0) + kleinVar y x (a 0) (Z 0)) +
        FB * kleinVar y x (Z 0) (Z 0) +
        FW * -(2 * kleinPair y (S x) (a 0) + kleinVar y x (a 0) (a 0)) +
          (1 - v * M) * ⟪ω, x⟫_ℝ) + d * ⟪Z 0, x⟫_ℝ) →
    kleinCosine y (a 0) (e 0) (Z 0) = (V * M + W * P) / σ ∧
    HasDerivAt (fun s ↦ kleinCosine (Y s) (a s) (e s) (Z s))
      (w * coreRate V M P ((V * M + W * P) / σ) σ W v (H (Z 0) (Z 0)) (H (a 0) (Z 0))
          (H (a 0) (a 0)) (H (e 0) (Z 0)) (H (e 0) (a 0)) (N (Z 0) (Z 0)) (N (a 0) (Z 0))
          (N (a 0) (a 0)) +
        coreTimeRate V M P ((V * M + W * P) / σ) σ W v (kleinPair y ω (Z 0))
          (kleinPair y ω (a 0)) (kleinPair y ω (e 0))) 0 := by
  subst hy
  intro W M V P σ FA FB FW u H N dY da de dZ hζ
  obtain ⟨eA, eB, eE, eW, eV⟩ := klein_ray_evolution (T := T) (e := e 0) (FA := FA) (FB := FB)
    (FW := FW) (Fw := 1 - v * M) (v := v) (d := d) hS hζ
  have hHs := kleinHess_comm hS (Y 0) (a 0)
  have hNs := kleinHess_comm hT (Y 0) (e 0)
  have hσ₀ : 0 < σ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg V) hW)
  have hσ : σ ^ 2 = V ^ 2 + W := Real.sq_sqrt (add_nonneg (sq_nonneg V) hW.le)
  have hWne : W ≠ 0 := hW.ne'
  have hA : kleinPair (Y 0) (a 0) (Z 0) = W * M := by
    change _ = W * (kleinPair (Y 0) (a 0) (Z 0) / W)
    field_simp
  have hE : kleinPair (Y 0) (e 0) (Z 0) = W * P := by
    change _ = W * (kleinPair (Y 0) (e 0) (Z 0) / W)
    field_simp
  have hB : kleinPair (Y 0) (Z 0) (Z 0) = W * (1 - M ^ 2) := by
    have h : (W * M) ^ 2 + W * kleinPair (Y 0) (Z 0) (Z 0) = W ^ 2 := by rw [← hA]; exact hnorm
    refine mul_left_cancel₀ hWne ?_
    linear_combination h
  have dA := hasDerivAt_kleinPair dY da dZ
  have dB := hasDerivAt_kleinPair dY dZ dZ
  have dE := hasDerivAt_kleinPair dY de dZ
  have dW := HasDerivAt.const_sub 1 (hasDerivAt_kleinPair dY da da)
  have dV := hasDerivAt_kleinPair dY da de
  refine hasDerivAt_coreCosine (A := fun s ↦ kleinPair (Y s) (a s) (Z s))
    (B := fun s ↦ kleinPair (Y s) (Z s) (Z s)) (E := fun s ↦ kleinPair (Y s) (e s) (Z s))
    (W := fun s ↦ 1 - kleinPair (Y s) (a s) (a s)) (V := fun s ↦ kleinPair (Y s) (a s) (e s))
    (d := d) hW hσ₀ hσ hA hE hB (div_mul_cancel₀ _ hσ₀.ne')
    (dA.congr_deriv eA) (dB.congr_deriv ?_) (dE.congr_deriv eE) (dW.congr_deriv ?_)
    (dV.congr_deriv ?_)
  · rw [kleinPair_comm _ ζ']
    have e₁ := eB
    rw [hHs (Z 0) (a 0)] at e₁
    rw [← two_mul]
    exact e₁
  · have e₁ := eW
    rw [hHs (Z 0) (a 0)] at e₁
    rw [kleinPair_comm _ (a 0) (S u - v • ω), ← two_mul]
    exact e₁
  · have e₁ := eV
    rw [hHs (Z 0) (e 0), hHs (a 0) (e 0), hNs (Z 0) (a 0)] at e₁
    exact e₁

/-! ### Base derivatives of the symbols -/

/-- The symbol `k` of a graph with slope `w` and differential `a`. -/
@[expose] def kleinLength (w : ℝ) (y a ζ : Space) : ℝ :=
  w * Real.sqrt (kleinPair y a ζ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ ζ) /
    (1 - kleinPair y a a)

/-- The symbol `m` of a graph with slope `w` and differential `a`. -/
@[expose] def kleinSpeed (w : ℝ) (y a ζ : Space) : ℝ :=
  w * kleinPair y a ζ / (1 - kleinPair y a a)

/-- The derivative of `k - v m` in a base direction. The covector is `κ ζ` with
`ζ` normalized by `A² + W B = W²`. -/
theorem hasDerivAt_kleinHamiltonian {y x a₀ a' ζ : Space} {a : ℝ → Space} {w : ℝ → ℝ}
    {w₀ w' κ v : ℝ} (hκ : 0 < κ) (ha₀ : a 0 = a₀) (hw₀ : w 0 = w₀)
    (hW : 0 < 1 - kleinPair y a₀ a₀)
    (hnorm : kleinPair y a₀ ζ ^ 2 + (1 - kleinPair y a₀ a₀) * kleinPair y ζ ζ =
      (1 - kleinPair y a₀ a₀) ^ 2)
    (da : HasDerivAt a a' 0) (dw : HasDerivAt w w' 0) :
    let W := 1 - kleinPair y a₀ a₀
    let M := kleinPair y a₀ ζ / W
    HasDerivAt (fun s : ℝ ↦ kleinLength (w s) (y + s • x) (a s) (κ • ζ) -
        v * kleinSpeed (w s) (y + s • x) (a s) (κ • ζ))
      (κ * (w₀ * (M - v) / W * (kleinPair y a' ζ + kleinVar y x a₀ ζ) +
        w₀ / (2 * W) * kleinVar y x ζ ζ +
        -(w₀ * (1 + M ^ 2 - 2 * v * M) / (2 * W)) *
          -(2 * kleinPair y a' a₀ + kleinVar y x a₀ a₀) + (1 - v * M) * w')) 0 := by
  intro W M
  subst ha₀ hw₀
  have hWne : W ≠ 0 := hW.ne'
  have dY : HasDerivAt (fun s : ℝ ↦ y + s • x) x 0 := by
    have h := HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x)
    rw [one_smul] at h
    exact h
  have hy₀ : y + (0 : ℝ) • x = y := by rw [zero_smul, add_zero]
  have dζ := hasDerivAt_const (0 : ℝ) ζ
  have dA := hasDerivAt_kleinPair dY da dζ
  have dB := hasDerivAt_kleinPair dY dζ dζ
  have dG := hasDerivAt_kleinPair dY da da
  simp only [hy₀] at dA dB dG
  have hz (p : Space) : kleinPair y p 0 = 0 := by simp [kleinPair]
  have hz' (p : Space) : kleinPair y 0 p = 0 := by simp [kleinPair]
  rw [hz, add_zero] at dA
  rw [hz, hz', add_zero, zero_add] at dB
  rw [kleinPair_comm y (a 0) a'] at dG
  have dW := HasDerivAt.const_sub 1 dG
  have hq : kleinPair (y + (0 : ℝ) • x) (a 0) ζ ^ 2 +
      (1 - kleinPair (y + (0 : ℝ) • x) (a 0) (a 0)) *
        kleinPair (y + (0 : ℝ) • x) ζ ζ = W ^ 2 := by
    rw [hy₀]
    exact hnorm
  have hr : Real.sqrt (kleinPair (y + (0 : ℝ) • x) (a 0) ζ ^ 2 +
      (1 - kleinPair (y + (0 : ℝ) • x) (a 0) (a 0)) *
        kleinPair (y + (0 : ℝ) • x) ζ ζ) = W := by
    rw [hq, Real.sqrt_sq hW.le]
  have dD := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dA 2) (HasDerivAt.mul dW dB)) (by
    change kleinPair (y + (0 : ℝ) • x) (a 0) ζ ^ 2 +
      (1 - kleinPair (y + (0 : ℝ) • x) (a 0) (a 0)) * kleinPair (y + (0 : ℝ) • x) ζ ζ ≠ 0
    rw [hq]
    exact (pow_pos hW 2).ne')
  have hW₁ : (1 - kleinPair (y + (0 : ℝ) • x) (a 0) (a 0)) ≠ 0 := by
    rw [hy₀]
    exact hWne
  have d₁ := HasDerivAt.div (HasDerivAt.mul dw dD) dW hW₁
  have d₂ := HasDerivAt.div (HasDerivAt.mul dw dA) dW hW₁
  have d₃ := HasDerivAt.const_mul κ (HasDerivAt.sub d₁ (HasDerivAt.const_mul v d₂))
  have hfun : (fun s : ℝ ↦ kleinLength (w s) (y + s • x) (a s) (κ • ζ) -
      v * kleinSpeed (w s) (y + s • x) (a s) (κ • ζ)) = fun s ↦ κ *
        (w s * Real.sqrt (kleinPair (y + s • x) (a s) ζ ^ 2 +
          (1 - kleinPair (y + s • x) (a s) (a s)) * kleinPair (y + s • x) ζ ζ) /
            (1 - kleinPair (y + s • x) (a s) (a s)) -
          v * (w s * kleinPair (y + s • x) (a s) ζ /
            (1 - kleinPair (y + s • x) (a s) (a s)))) := by
    funext s
    have h (z p : Space) : kleinPair z p (κ • ζ) = κ * kleinPair z p ζ := by
      rw [kleinPair_comm, kleinPair_smul_left, kleinPair_comm]
    rw [kleinLength, kleinSpeed, h, h, kleinPair_smul_left]
    rw [show (κ * kleinPair (y + s • x) (a s) ζ) ^ 2 +
      (1 - kleinPair (y + s • x) (a s) (a s)) * (κ * (κ * kleinPair (y + s • x) ζ ζ)) =
      κ ^ 2 * (kleinPair (y + s • x) (a s) ζ ^ 2 +
        (1 - kleinPair (y + s • x) (a s) (a s)) * kleinPair (y + s • x) ζ ζ) by ring,
      Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]
    ring
  rw [hfun]
  refine d₃.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hr]
  simp only [hy₀]
  have hA : kleinPair y (a 0) ζ = W * M := by
    change _ = W * (kleinPair y (a 0) ζ / W)
    field_simp
  have hB : kleinPair y ζ ζ = W * (1 - M ^ 2) := by
    have h : (W * M) ^ 2 + W * kleinPair y ζ ζ = W ^ 2 := by rw [← hA]; exact hnorm
    refine mul_left_cancel₀ hWne ?_
    linear_combination h
  have hWd : 1 - kleinPair y (a 0) (a 0) = W := rfl
  rw [hWd, hA, hB]
  field_simp
  ring

end NLW

module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Tactic.Ring

/-! # Pairing identities for smoothed divergence terms

The ambient inner product space can be the common invariant domain with its inherited norm.
All products of endomorphisms denote composition in right-to-left order.
-/

public section

namespace NLW

open RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable {D P S A : E →ₗ[𝕜] E}

/-- The doubled real pairing against a symmetric test is the sum of three commutator
pairings. Only the commutator of the two symmetric maps is applied to `D u`. -/
theorem two_re_inner_divergence_symmetric
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hS : S.IsSymmetric) (u : E) :
    2 * re ⟪D (P u), S u⟫ =
      re ⟪(S * P - P * S) (D u), u⟫ +
        re ⟪(D * P - P * D) u, S u⟫ -
        re ⟪(D * S - S * D) u, P u⟫ := by
  have hadjoint : re ⟪P u, D (S u)⟫ = -re ⟪D (P u), S u⟫ := by
    rw [hD (P u) (S u), map_neg, neg_neg]
  calc
    2 * re ⟪D (P u), S u⟫ =
        re ⟪D (P u), S u⟫ - re ⟪P u, D (S u)⟫ := by
          rw [hadjoint]
          ring
    _ = _ := by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, inner_sub_left, map_sub]
      rw [hS (P (D u)) u, hP (S (D u)) u, inner_re_symm (D (S u)) (P u),
        inner_re_symm (S (D u)) (P u)]
      ring

/-- The doubled real pairing against the input is the quadratic form of `D * P - P * D`. -/
theorem two_re_inner_divergence_self
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (u : E) :
    2 * re ⟪D (P u), u⟫ = re ⟪(D * P - P * D) u, u⟫ := by
  have hadjoint : re ⟪P (D u), u⟫ = -re ⟪D (P u), u⟫ := by
    rw [hP (D u) u, inner_re_symm (D u) (P u), hD (P u) u, map_neg, neg_neg]
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_left,
    map_sub, hadjoint]
  ring

private theorem abs_re_inner_le (x y : E) :
    |re ⟪x, y⟫| ≤ ‖x‖ * ‖y‖ :=
  (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm x y)

/-- Cauchy–Schwarz bounds the divergence pairing by the three commutator norms on the input. -/
theorem two_abs_re_inner_divergence_symmetric_le
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hS : S.IsSymmetric) (u : E) :
    2 * |re ⟪D (P u), S u⟫| ≤
      ‖(S * P - P * S) (D u)‖ * ‖u‖ +
        ‖(D * P - P * D) u‖ * ‖S u‖ +
        ‖(D * S - S * D) u‖ * ‖P u‖ := by
  rw [← abs_of_nonneg (zero_le_two (α := ℝ)), ← abs_mul,
    two_re_inner_divergence_symmetric hD hP hS]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_re_inner_le _ _) (abs_re_inner_le _ _)))
    (abs_re_inner_le _ _)

/-- Uniform bounds on the three commutators and the two symmetric factors give a
quadratic estimate, with the input derivative controlled by the composed commutator. -/
theorem two_abs_re_inner_divergence_symmetric_le_mul_norm_sq
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hS : S.IsSymmetric)
    {cSP cDP cDS cP cS : ℝ}
    (hSP : ∀ v, ‖(S * P - P * S) (D v)‖ ≤ cSP * ‖v‖)
    (hDP : ∀ v, ‖(D * P - P * D) v‖ ≤ cDP * ‖v‖)
    (hDS : ∀ v, ‖(D * S - S * D) v‖ ≤ cDS * ‖v‖)
    (hPn : ∀ v, ‖P v‖ ≤ cP * ‖v‖) (hSn : ∀ v, ‖S v‖ ≤ cS * ‖v‖) (u : E) :
    2 * |re ⟪D (P u), S u⟫| ≤ (cSP + cDP * cS + cDS * cP) * ‖u‖ ^ 2 := by
  refine (two_abs_re_inner_divergence_symmetric_le hD hP hS u).trans ?_
  calc
    _ ≤ (cSP * ‖u‖) * ‖u‖ + (cDP * ‖u‖) * (cS * ‖u‖) +
          (cDS * ‖u‖) * (cP * ‖u‖) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right (hSP u) (norm_nonneg u))
          (mul_le_mul (hDP u) (hSn u) (norm_nonneg _) ((norm_nonneg _).trans (hDP u))))
        (mul_le_mul (hDS u) (hPn u) (norm_nonneg _) ((norm_nonneg _).trans (hDS u)))
    _ = _ := by ring

/-- Only the derivative commutator enters the norm bound for the pairing against the input. -/
theorem two_abs_re_inner_divergence_self_le
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (u : E) :
    2 * |re ⟪D (P u), u⟫| ≤ ‖(D * P - P * D) u‖ * ‖u‖ := by
  rw [← abs_of_nonneg (zero_le_two (α := ℝ)), ← abs_mul, two_re_inner_divergence_self hD hP]
  exact abs_re_inner_le _ _

/-- Placing the same symmetric average on both sides preserves symmetry. -/
theorem isSymmetric_sandwich (hA : A.IsSymmetric) (hP : P.IsSymmetric) :
    (A * P * A).IsSymmetric := by
  intro x y
  simp only [mul_apply_eq_comp]
  rw [hA (P (A x)) y, hP (A x) (A y), hA x (P (A y))]

/-- A commuting average passes through the derivative commutator on both sides. -/
theorem commutator_sandwich (hcomm : Commute D A) :
    D * (A * P * A) - (A * P * A) * D = A * (D * P - P * D) * A := by
  have happly (v : E) : D (A v) = A (D v) := LinearMap.congr_fun hcomm.eq v
  ext u
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  rw [happly (P (A u)), happly u, map_sub]

/-- The divergence and the extra differentiated-coefficient term together give the exact
coefficient `j₀ + 1/2` on the quadratic form evaluated at the averaged input. -/
theorem re_inner_averaged_divergence_add
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hA : A.IsSymmetric) (hcomm : Commute D A) (j₀ : ℕ) (u : E) :
    re ⟪D (A (P (A u))) + ((j₀ : ℝ) : 𝕜) • A ((D * P - P * D) (A u)), u⟫ =
      ((j₀ : ℝ) + 1 / 2) * re ⟪(D * P - P * D) (A u), A u⟫ := by
  have h := two_re_inner_divergence_self hD (isSymmetric_sandwich hA hP) u
  rw [commutator_sandwich (P := P) hcomm] at h
  simp only [mul_apply_eq_comp] at h
  rw [hA ((D * P - P * D) (A u)) u] at h
  rw [inner_add_left, inner_smul_real_left, map_add, RCLike.smul_re,
    hA ((D * P - P * D) (A u)) u, ← h]
  ring

/-- For a contractive average, a norm bound on the residual after subtracting the leading
coefficient bounds the error in the averaged energy pairing. -/
theorem abs_re_inner_averaged_divergence_sub_le
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hA : A.IsSymmetric) (hcomm : Commute D A)
    (hAn : ∀ v, ‖A v‖ ≤ ‖v‖) (W : E →ₗ[𝕜] E) (ε : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hR : ∀ v, ‖(D * P - P * D - (ε : 𝕜) • W) v‖ ≤ δ * ‖v‖)
    (j₀ : ℕ) (u : E) :
    |re ⟪D (A (P (A u))) + ((j₀ : ℝ) : 𝕜) • A ((D * P - P * D) (A u)), u⟫ -
        ε * ((j₀ : ℝ) + 1 / 2) * re ⟪W (A u), A u⟫| ≤
      ((j₀ : ℝ) + 1 / 2) * δ * ‖u‖ ^ 2 := by
  have hj : 0 ≤ (j₀ : ℝ) + 1 / 2 :=
    add_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one zero_le_two)
  have herror :
      re ⟪D (A (P (A u))) + ((j₀ : ℝ) : 𝕜) • A ((D * P - P * D) (A u)), u⟫ -
          ε * ((j₀ : ℝ) + 1 / 2) * re ⟪W (A u), A u⟫ =
        ((j₀ : ℝ) + 1 / 2) * re ⟪(D * P - P * D - (ε : 𝕜) • W) (A u), A u⟫ := by
    rw [re_inner_averaged_divergence_add hD hP hA hcomm]
    rw [LinearMap.sub_apply (D * P - P * D) ((ε : 𝕜) • W) (A u),
      LinearMap.smul_apply, inner_sub_left, map_sub,
      inner_smul_real_left, RCLike.smul_re]
    ring
  rw [herror, abs_mul, abs_of_nonneg hj]
  calc
    _ ≤ ((j₀ : ℝ) + 1 / 2) * (‖(D * P - P * D - (ε : 𝕜) • W) (A u)‖ * ‖A u‖) :=
      mul_le_mul_of_nonneg_left (abs_re_inner_le _ _) hj
    _ ≤ ((j₀ : ℝ) + 1 / 2) * ((δ * ‖u‖) * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ hj
      exact mul_le_mul ((hR _).trans (mul_le_mul_of_nonneg_left (hAn u) hδ))
        (hAn u) (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
    _ = _ := by ring

/-- The extra differentiated-coefficient term is bounded against any test vector, including
the output of the smoothed symmetric test. -/
theorem abs_re_inner_averaged_coefficient_le
    (hAn : ∀ v, ‖A v‖ ≤ ‖v‖) {c : ℝ} (hc : 0 ≤ c)
    (hDP : ∀ v, ‖(D * P - P * D) v‖ ≤ c * ‖v‖) (j₀ : ℕ) (u v : E) :
    |re ⟪((j₀ : ℝ) : 𝕜) • A ((D * P - P * D) (A u)), v⟫| ≤
      (j₀ : ℝ) * (c * ‖u‖) * ‖v‖ := by
  rw [inner_smul_real_left, RCLike.smul_re, abs_mul, abs_of_nonneg (Nat.cast_nonneg j₀)]
  have hnorm : ‖A ((D * P - P * D) (A u))‖ ≤ c * ‖u‖ :=
    (hAn _).trans ((hDP _).trans (mul_le_mul_of_nonneg_left (hAn u) hc))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_re_inner_le _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)))
    (Nat.cast_nonneg j₀)

end NLW

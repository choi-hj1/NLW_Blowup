module

public import NLW.Acoustic.GraphHighTransportParameters

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inverse metric and the drift in vector form

(2.14). Where the spatial cutoff is one, the drift and the inverse metric of a graph with first jet
`d(s, u) = σ s + ⟪g, u⟫` at the similarity point `y` are, with `w = 1 + σ` and `N = (1 - ⟪g, y⟫)² -
‖g‖²`,

`B = (w / N) ((1 - ⟪g, y⟫) y + g)`, `b ζ = ⟪B, ζ⟫ B + (w² / N) (ζ - ⟪y, ζ⟫ y)`.

* `graphHighJetDrift_eq_vector`, `graphHighJetMetric_eq_vector`: these formulas.
* `outer_radial_jet_identity`: for `r = 2 (log (1 + ‖y‖) - ψ)` the length of the gradient in the
  inverse metric is `|2 - D r|`, with no restriction on the angular part of the jet.
* `core_radial_jet_identity`: the same for a function with gradient `y / (‖y‖ (1 - ‖y‖²))`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- The normalized radicand of a graph with spatial gradient `g` at `y`. -/
@[expose] def pathJetRadicand (g y : Space) : ℝ := (1 - ⟪g, y⟫_ℝ) ^ 2 - ‖g‖ ^ 2

/-- The drift of a graph with slope `w` and spatial gradient `g` at `y`. -/
@[expose] def pathJetDrift (w : ℝ) (g y : Space) : Space :=
  (w / pathJetRadicand g y) • ((1 - ⟪g, y⟫_ℝ) • y + g)

/-- The inverse metric of a graph with slope `w` and spatial gradient `g` at `y`. -/
@[expose] def pathJetMetric (w : ℝ) (g y ζ : Space) : Space :=
  ⟪pathJetDrift w g y, ζ⟫_ℝ • pathJetDrift w g y +
    (w ^ 2 / pathJetRadicand g y) • (ζ - ⟪y, ζ⟫_ℝ • y)

section Entries

variable {d : ST →L[ℝ] ℝ} {g : Space} (hd : ∀ u : Space, d (0, u) = ⟪g, u⟫_ℝ) (y : Space)

private theorem vcJet_basis (i k : Fin 3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ k) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply]

private theorem vcJet_inner_basis (g : Space) (k : Fin 3) :
    ⟪g, EuclideanSpace.basisFun (Fin 3) ℝ k⟫_ℝ = g k := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

include hd

private theorem vcJet_zero_time :
    graphCoordinateComponent 0 (graphHighJetVector d y (1, 0)) = 1 - ⟪g, y⟫_ℝ := by
  simp [graphCoordinateComponent, graphHighJetVector, hd]

private theorem vcJet_zero_space (k : Fin 3) : graphCoordinateComponent 0
    (graphHighJetVector d y (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) = -g k := by
  rw [← vcJet_inner_basis, ← hd]
  simp [graphCoordinateComponent, graphHighJetVector]

omit hd in
private theorem vcJet_succ_time (i : Fin 3) :
    graphCoordinateComponent i.succ (graphHighJetVector d y (1, 0)) = (1 + d (1, 0)) * y i := by
  simp [graphCoordinateComponent, graphHighJetVector]

omit hd in
private theorem vcJet_succ_space (i k : Fin 3) : graphCoordinateComponent i.succ
    (graphHighJetVector d y (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) =
      (1 + d (1, 0)) * if i = k then 1 else 0 := by
  rw [← vcJet_basis]
  simp [graphCoordinateComponent, graphHighJetVector]

/-- The time principal entry is the radicand. -/
theorem graphHighJetPrincipal_time_eq : graphHighJetPrincipal d y 0 0 = pathJetRadicand g y := by
  simp only [graphHighJetPrincipal, vcJet_zero_time hd, vcJet_zero_space hd, neg_mul_neg,
    pathJetRadicand]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

/-- The mixed principal entries. -/
theorem graphHighJetPrincipal_mixed_eq (i : Fin 3) : graphHighJetPrincipal d y i.succ 0 =
    (1 + d (1, 0)) * ((1 - ⟪g, y⟫_ℝ) * y i + g i) := by
  simp only [graphHighJetPrincipal, vcJet_zero_time hd, vcJet_zero_space hd, vcJet_succ_time,
    vcJet_succ_space]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [ite_true]
  ring

omit hd in
/-- The spatial principal entries. -/
theorem graphHighJetPrincipal_space_eq (i j : Fin 3) : graphHighJetPrincipal d y i.succ j.succ =
    (1 + d (1, 0)) ^ 2 * (y i * y j - if i = j then 1 else 0) := by
  simp only [graphHighJetPrincipal, vcJet_succ_time, vcJet_succ_space]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [ite_true, eq_comm (a := j)]
  ring

variable {y} {margin : ℝ} {χ : Space → ℝ}

/-- The drift where the spatial cutoff is one. -/
theorem graphHighJetDrift_eq_vector (hm : 0 < margin) (hP : margin ≤ pathJetRadicand g y)
    (hχ : χ y = 1) : graphHighJetDrift margin χ d y = pathJetDrift (1 + d (1, 0)) g y := by
  ext i
  change χ y * (graphHighJetPrincipal d y i.succ 0 *
    graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0)) = _
  rw [hχ, one_mul, graphHighJetPrincipal_time_eq hd, graph_high_principal_inv_eq hm hP,
    graphHighJetPrincipal_mixed_eq hd]
  simp only [pathJetDrift, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- The inverse metric where the spatial cutoff is one. -/
theorem graphHighJetMetric_eq_vector (hm : 0 < margin) (hP : margin ≤ pathJetRadicand g y)
    (hχ : χ y = 1) (ζ : Space) :
    graphHighJetMetric margin χ d y ζ = pathJetMetric (1 + d (1, 0)) g y ζ := by
  have hin (a : Space) : ⟪a, ζ⟫_ℝ = ∑ j : Fin 3, a j * ζ j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  ext i
  have h : graphHighJetMetric margin χ d y ζ i = ∑ j : Fin 3,
      ((if i = j then 1 else 0) + χ y *
        ((graphHighJetPrincipal d y i.succ 0 *
            graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0)) *
          (graphHighJetPrincipal d y j.succ 0 *
            graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0)) -
          graphHighJetPrincipal d y i.succ j.succ *
            graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0) -
              (if i = j then 1 else 0))) * ζ j := rfl
  rw [h]
  simp only [hχ, one_mul, add_sub_cancel, graphHighJetPrincipal_time_eq hd,
    graph_high_principal_inv_eq hm hP, graphHighJetPrincipal_mixed_eq hd,
    graphHighJetPrincipal_space_eq]
  simp only [pathJetMetric, pathJetDrift, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_eq_mul, hin]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

end Entries

/-- The inverse metric is symmetric. -/
theorem pathJetMetric_symm (w : ℝ) (g y u v : Space) :
    ⟪pathJetMetric w g y u, v⟫_ℝ = ⟪u, pathJetMetric w g y v⟫_ℝ := by
  simp only [pathJetMetric, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u]
  ring

/-- The quadratic form of the inverse metric. -/
theorem inner_pathJetMetric_self (w : ℝ) (g y u : Space) :
    ⟪pathJetMetric w g y u, u⟫_ℝ = ⟪pathJetDrift w g y, u⟫_ℝ ^ 2 +
      w ^ 2 / pathJetRadicand g y * (‖u‖ ^ 2 - ⟪y, u⟫_ℝ ^ 2) := by
  simp only [pathJetMetric, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- The drift paired with a vector. -/
theorem inner_pathJetDrift (w : ℝ) (g y u : Space) :
    ⟪pathJetDrift w g y, u⟫_ℝ =
      w / pathJetRadicand g y * ((1 - ⟪g, y⟫_ℝ) * ⟪y, u⟫_ℝ + ⟪g, u⟫_ℝ) := by
  simp only [pathJetDrift, inner_add_left, real_inner_smul_left]

/-- The gradient of the outer coordinate `2 (log (1 + ‖y‖) - ψ)`. -/
@[expose] def pathOuterGradient (g y : Space) : Space :=
  (2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹)) • y - (2 : ℝ) • g

/-- The gradient of the hyperbolic radius. -/
@[expose] def pathCoreGradient (y : Space) : Space := ((1 - ‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹) • y

/-- The derivative of the outer coordinate along the unit timelike direction is the function `b`
(`𝐛_r` in the paper) of (7.12). -/
theorem outer_clock_jet_eq {w : ℝ} {g y : Space} (hy : y ≠ 0) (hN : pathJetRadicand g y ≠ 0) :
    -2 * (w - 1) + ⟪pathJetDrift w g y, pathOuterGradient g y⟫_ℝ =
      2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) / ((1 + ‖y‖) * pathJetRadicand g y) := by
  have hρ : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h1 : 1 + ‖y‖ ≠ 0 := by positivity
  rw [inner_pathJetDrift]
  have hN' : pathJetRadicand g y = (1 - ⟪g, y⟫_ℝ) ^ 2 - ‖g‖ ^ 2 := rfl
  simp only [pathOuterGradient, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm g y]
  set a := ⟪g, y⟫_ℝ
  set N := pathJetRadicand g y
  have hG : ‖g‖ ^ 2 = (1 - a) ^ 2 - N := by rw [hN']; ring
  rw [hG]
  field_simp
  ring

/-- The length of the gradient of the outer coordinate in the inverse metric is `|2 - D r|`. This is
the relation `b^{ij} ∂_i r ζ_j = (2 - b) ρ` (`ρ` is `k_r` in the paper) behind (7.12), without any
restriction on the angular part of the jet. -/
theorem outer_radial_jet_identity {w : ℝ} {g y : Space} (hy : y ≠ 0)
    (hN : pathJetRadicand g y ≠ 0) :
    ⟪pathJetMetric w g y (pathOuterGradient g y), pathOuterGradient g y⟫_ℝ =
      (2 - (-2 * (w - 1) + ⟪pathJetDrift w g y, pathOuterGradient g y⟫_ℝ)) ^ 2 := by
  have hρ : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h1 : 1 + ‖y‖ ≠ 0 := by positivity
  have hN' : pathJetRadicand g y = (1 - ⟪g, y⟫_ℝ) ^ 2 - ‖g‖ ^ 2 := rfl
  have hu : ‖pathOuterGradient g y‖ ^ 2 = 4 * ((1 + ‖y‖)⁻¹ ^ 2 -
      2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) * ⟪g, y⟫_ℝ + ‖g‖ ^ 2) := by
    simp only [pathOuterGradient, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_smul_left, real_inner_comm g y]
    field_simp
    ring
  have hyu : ⟪y, pathOuterGradient g y⟫_ℝ = 2 * ((1 + ‖y‖)⁻¹ * ‖y‖) - 2 * ⟪g, y⟫_ℝ := by
    simp only [pathOuterGradient, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm g y]
    field_simp
  have hgu : ⟪g, pathOuterGradient g y⟫_ℝ =
      2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) * ⟪g, y⟫_ℝ - 2 * ‖g‖ ^ 2 := by
    simp only [pathOuterGradient, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [inner_pathJetMetric_self, inner_pathJetDrift, hyu, hgu, hu]
  set a := ⟪g, y⟫_ℝ
  set N := pathJetRadicand g y
  have hG : ‖g‖ ^ 2 = (1 - a) ^ 2 - N := by rw [hN']; ring
  rw [hG]
  field_simp
  ring

/-- The gradient of the hyperbolic radius: the derivative along the unit timelike direction and
the length in the inverse metric. -/
theorem core_radial_jet_identity {w : ℝ} {g y : Space} (hy : y ≠ 0) (hy₁ : ‖y‖ < 1) :
    ⟪pathJetDrift w g y, pathCoreGradient y⟫_ℝ =
        w * ((1 - ⟪g, y⟫_ℝ) * ‖y‖ + ⟪g, y⟫_ℝ / ‖y‖) / (pathJetRadicand g y * (1 - ‖y‖ ^ 2)) ∧
      ⟪pathJetMetric w g y (pathCoreGradient y), pathCoreGradient y⟫_ℝ =
        ⟪pathJetDrift w g y, pathCoreGradient y⟫_ℝ ^ 2 +
          w ^ 2 / (pathJetRadicand g y * (1 - ‖y‖ ^ 2)) := by
  have hρ : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h1 : 1 - ‖y‖ ^ 2 ≠ 0 := by
    have : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg y) hy₁ two_ne_zero
    exact (sub_pos.mpr this).ne'
  constructor
  · rw [inner_pathJetDrift]
    simp only [pathCoreGradient, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      mul_inv]
    field_simp
  · have hu : ‖pathCoreGradient y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ ^ 2 := by
      rw [pathCoreGradient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
    have hyu : ⟪y, pathCoreGradient y⟫_ℝ = (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ := by
      rw [pathCoreGradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [inner_pathJetMetric_self, hu, hyu]
    congr 1
    rw [show (1 - ‖y‖ ^ 2)⁻¹ ^ 2 - ((1 - ‖y‖ ^ 2)⁻¹ * ‖y‖) ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ by
      field_simp]
    rw [div_mul_eq_div_div, ← div_eq_mul_inv]

end NLW

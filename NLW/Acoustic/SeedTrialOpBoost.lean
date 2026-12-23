module

public import NLW.Acoustic.SeedTrialOpRotation
public import NLW.Radial.BallEllipticCovariance
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trial operator in recentered hyperbolic charts

Sections 5.1 and 6.1. The boosts are isometries of the hyperbolic space. They carry the orthonormal
frame at a point to an orthonormal frame at the image point. That they also carry the covariant
second jet to the covariant second jet, so that the operator of a trial field at any point of the
ball is given by the same formula for the fields in the chart recentered at a nearby point, is
proved in `SeedTrialOpCovariance`.
-/

public section

open scoped ContDiff RealInnerProductSpace

namespace NLW

private theorem time_pos (x : Space) : 0 < joinedHyperboloidTime x := by
  unfold joinedHyperboloidTime
  positivity

private theorem time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold joinedHyperboloidTime
  exact Real.sq_sqrt (by positivity)

/-- The pairing of the image point with an image vector. -/
theorem inner_boost_fderiv (y c u : Space) :
    ⟪joinedHyperboloidBoost y c, fderiv ℝ (fun z => joinedHyperboloidBoost z c) y u⟫ =
      (joinedHyperboloidTime y * joinedHyperboloidTime c - ⟪y, c⟫) *
        (joinedHyperboloidTime c * (joinedHyperboloidTime y)⁻¹ * ⟪y, u⟫ - ⟪c, u⟫) := by
  have hT := time_pos y
  have hC := time_pos c
  have hc : ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 := by rw [time_sq]; ring
  rw [fderiv_joinedHyperboloidBoost_apply, joinedHyperboloidBoost]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hc]
  field_simp
  ring

/-- The time coordinate of the image point. -/
theorem one_add_norm_boost_sq (y c : Space) :
    1 + ‖joinedHyperboloidBoost y c‖ ^ 2 =
      (joinedHyperboloidTime y * joinedHyperboloidTime c - ⟪y, c⟫) ^ 2 := by
  have hC := time_pos c
  have hc : ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 := by rw [time_sq]; ring
  have hy : ‖y‖ ^ 2 = joinedHyperboloidTime y ^ 2 - 1 := by rw [time_sq]; ring
  rw [joinedHyperboloidBoost, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hc, hy]
  field_simp
  ring

/-- The boost is an isometry of the hyperbolic metric. -/
theorem interiorHyperbolicMetric_boost (y c u w : Space) :
    interiorHyperbolicMetric (joinedHyperboloidBoost y c)
        (fderiv ℝ (fun z => joinedHyperboloidBoost z c) y u)
        (fderiv ℝ (fun z => joinedHyperboloidBoost z c) y w) =
      interiorHyperbolicMetric y u w := by
  have hT := time_pos y
  have hC := time_pos c
  have hc : ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 := by rw [time_sq]; ring
  have hS : joinedHyperboloidTime y * joinedHyperboloidTime c - ⟪y, c⟫ ≠ 0 := by
    intro h
    have h1 := one_add_norm_boost_sq y c
    rw [h] at h1
    nlinarith [sq_nonneg ‖joinedHyperboloidBoost y c‖]
  rw [interiorHyperbolicMetric, interiorHyperbolicMetric, inner_boost_fderiv, inner_boost_fderiv,
    one_add_norm_boost_sq, ← time_sq y]
  have h1 (a b s : ℝ) (hs : s ≠ 0) : s * a * (s * b) / s ^ 2 = a * b := by field_simp
  rw [h1 _ _ _ hS]
  simp only [fderiv_joinedHyperboloidBoost_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hc,
    real_inner_comm c u]
  field_simp
  ring

/-- The frame map is onto. -/
private theorem exists_frameMap_eq (x w : Space) : ∃ u, interiorHyperbolicFrameMap x u = w := by
  let τ := Real.sqrt (1 + ‖x‖ ^ 2)
  have hτ : 0 < τ := by positivity
  have hx : ‖x‖ ^ 2 = τ ^ 2 - 1 := by rw [Real.sq_sqrt (by positivity)]; ring
  refine ⟨w - (⟪x, w⟫ / (τ * (1 + τ))) • x, ?_⟩
  rw [interiorHyperbolicFrameMap_apply]
  change _ + (_ / (1 + τ)) • x = w
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, sub_add, ← sub_smul,
    sub_eq_self]
  have h : ⟪x, w⟫ / (τ * (1 + τ)) - (⟪x, w⟫ - ⟪x, w⟫ / (τ * (1 + τ)) * (τ ^ 2 - 1)) / (1 + τ) = 0 := by
    field_simp
    ring
  rw [h, zero_smul]

/-- The boost carries the hyperbolic frame of a basis at `y` to the frame of another
orthonormal basis at the image point. -/
theorem exists_basis_boost (e : OrthonormalBasis (Fin 3) ℝ Space) (y c : Space) :
    ∃ e' : OrthonormalBasis (Fin 3) ℝ Space, ∀ i,
      interiorHyperbolicFrameMap (joinedHyperboloidBoost y c) (e' i) =
        fderiv ℝ (fun z => joinedHyperboloidBoost z c) y (interiorHyperbolicFrameMap y (e i)) := by
  choose b hb using fun i => exists_frameMap_eq (joinedHyperboloidBoost y c)
    (fderiv ℝ (fun z => joinedHyperboloidBoost z c) y (interiorHyperbolicFrameMap y (e i)))
  have ho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← interiorHyperbolicMetric_frameMap (joinedHyperboloidBoost y c), hb, hb,
      interiorHyperbolicMetric_boost, interiorHyperbolicMetric_frameMap, e.inner_eq_ite]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp [Space]
  refine ⟨(basisOfOrthonormalOfCardEqFinrank ho hcard).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]
    exact ho), fun i => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank, hb]

end NLW

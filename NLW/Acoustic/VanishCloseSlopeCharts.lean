module

public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Radial.HyperbolicBallOperatorPullback
import NLW.Radial.HyperbolicBallCover
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regular charts for the seed estimates

Proposition 6.1 measures the correction in regular hyperbolic charts on the ball, and in the
coordinate `κ` and the round metric of `S_J` outside. This module fixes such charts and reads the
first-order quantities of the glued seed from them.

* `seedBallChart fb θ x`: translation in the time angles and the Lorentz boost
  carrying the origin to `x`.
* `seedOuterChart J G θ κ ang`: translation in the time angles and in `κ`, and
  the angular displacement of size `J⁻¹` around `ang`.
* `norm_hyperboloidDualVector_le_seedBallChart`: the hyperbolic norm of the
  spatial gradient is bounded by the first jet in the ball chart.
* `norm_phaseGraphAngularGradient_le_seedOuterChart`: the angular gradient of
  `S_J` is bounded by the first jet in the outer chart.
-/

public section

open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- A field on the ball in the time angles and the boosted hyperbolic chart centred at `x`
(Proposition 6.1). -/
@[expose] noncomputable def seedBallChart (f : Slow → ℝ) (θ : Angles) (x : Space)
    (q : Slow) : ℝ :=
  f (θ + q.1, joinedHyperboloidBoost q.2 (-x))

/-- A field on the outer interval in the time angles, `κ` and an angular chart of the sphere of
radius `J` centred at `ang` (Proposition 6.1). -/
@[expose] noncomputable def seedOuterChart (J : ℝ) (G : Angles × ℝ × Space → ℝ)
    (θ : Angles) (κ : ℝ) (ang : UnitSphere) (q : Angles × ℝ × Space) : ℝ :=
  G (θ + q.1, κ + q.2.1, (sphereNormalize ((ang : Space) + J⁻¹ • q.2.2) : Space))

/-- The boost by `-x` carries the origin to `x`. -/
theorem joinedHyperboloidBoost_zero_neg (x : Space) :
    joinedHyperboloidBoost 0 (-x) = x := by
  simp [joinedHyperboloidBoost, joinedHyperboloidTime]

/-- The first jet in the ball chart. -/
theorem fderiv_seedBallChart {f : Slow → ℝ} {θ : Angles} {x : Space}
    (hf : DifferentiableAt ℝ f (θ, x)) (t : Angles) (q : Space) :
    fderiv ℝ (seedBallChart f θ x) 0 (t, q) =
      fderiv ℝ f (θ, x) (t, fderiv ℝ (fun z ↦ joinedHyperboloidBoost z (-x)) 0 q) := by
  have hb : HasFDerivAt (fun z : Space ↦ joinedHyperboloidBoost z (-x))
      (fderiv ℝ (fun z ↦ joinedHyperboloidBoost z (-x)) 0) ((0 : Slow).2) :=
    (((contDiff_joinedHyperboloidBoost_fixed (-x)).differentiable (by simp)) 0).hasFDerivAt
  have hΦ : HasFDerivAt (fun q : Slow ↦ (θ + q.1, joinedHyperboloidBoost q.2 (-x)))
      ((ContinuousLinearMap.fst ℝ Angles Space).prod
        ((fderiv ℝ (fun z ↦ joinedHyperboloidBoost z (-x)) 0).comp
          (ContinuousLinearMap.snd ℝ Angles Space))) 0 :=
    (hasFDerivAt_fst.const_add θ).prodMk (hb.comp (0 : Slow) hasFDerivAt_snd)
  have hf' : HasFDerivAt f (fderiv ℝ f (θ, x))
      ((fun q : Slow ↦ (θ + q.1, joinedHyperboloidBoost q.2 (-x))) 0) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, joinedHyperboloidBoost_zero_neg]
      using hf.hasFDerivAt
  have h := (hf'.comp (0 : Slow) hΦ).fderiv
  change fderiv ℝ (seedBallChart f θ x) 0 = _ at h
  rw [h]
  rfl

/-- The hyperbolic norm of the spatial gradient is at most the first jet in the
ball chart. -/
theorem norm_hyperboloidDualVector_le_seedBallChart {f : Slow → ℝ} {θ : Angles} {x : Space}
    (hf : DifferentiableAt ℝ f (θ, x)) :
    ‖hyperboloidDualVector x (gradient (fun u ↦ f (θ, u)) x)‖ ≤
      ‖fderiv ℝ (seedBallChart f θ x) 0‖ := by
  let p := gradient (fun u ↦ f (θ, u)) x
  let P := boostPullbackCovector 0 (-x) p
  have hs : HasFDerivAt (fun u : Space ↦ f (θ, u))
      ((fderiv ℝ f (θ, x)).comp (ContinuousLinearMap.inr ℝ Angles Space)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right θ x)
  have hp (v : Space) : ⟪v, p⟫ = fderiv ℝ f (θ, x) (0, v) := by
    rw [real_inner_comm]
    change ⟪(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (fun u ↦ f (θ, u)) x), v⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, hs.fderiv]
    rfl
  have hP (q : Space) : ⟪q, P⟫ = fderiv ℝ (seedBallChart f θ x) 0 (0, q) := by
    rw [fderiv_seedBallChart hf, ← hp]
    exact (inner_fderiv_joinedHyperboloidBoost 0 (-x) p q).symm
  have hnorm : ‖P‖ ≤ ‖fderiv ℝ (seedBallChart f θ x) 0‖ := by
    have h := (fderiv ℝ (seedBallChart f θ x) 0).le_opNorm (0, P)
    rw [← hP, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
      Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg P), pow_two] at h
    by_cases h0 : ‖P‖ = 0
    · rw [h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg P) (Ne.symm h0))
  have hm := boostPullbackCovector_cometric 0 (-x) p
  dsimp only at hm
  rw [joinedHyperboloidBoost_zero_neg, inner_zero_left] at hm
  have he : ‖hyperboloidDualVector x p‖ ^ 2 = ‖P‖ ^ 2 := by
    rw [norm_hyperboloidDualVector_sq, real_inner_comm]
    linarith only [hm]
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp he).trans_le hnorm

/-- The derivative along an orbit of the time angles is read in the ball chart. -/
theorem abs_fderiv_orbit_le_seedBallChart {f : Slow → ℝ} {r θ : Angles} {x : Space}
    (hf : DifferentiableAt ℝ f (θ, x)) :
    |fderiv ℝ (fun z : ℝ × Space ↦ f (z.1 • r + θ, z.2)) (0, x) (1, 0)| ≤
      ‖fderiv ℝ (seedBallChart f θ x) 0‖ * ‖r‖ := by
  have hΦ : HasFDerivAt (fun z : ℝ × Space ↦ (z.1 • r + θ, z.2))
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight r).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)) (0, x) :=
    ((hasFDerivAt_fst.smul_const r).add_const θ).prodMk hasFDerivAt_snd
  have hf' : HasFDerivAt f (fderiv ℝ f (θ, x))
      ((fun z : ℝ × Space ↦ (z.1 • r + θ, z.2)) (0, x)) := by
    simpa only [zero_smul, zero_add] using hf.hasFDerivAt
  have h := (hf'.comp ((0 : ℝ), x) hΦ).fderiv
  have he : fderiv ℝ (fun z : ℝ × Space ↦ f (z.1 • r + θ, z.2)) (0, x) (1, 0) =
      fderiv ℝ (seedBallChart f θ x) 0 (r, 0) := by
    rw [fderiv_seedBallChart hf, map_zero]
    change fderiv ℝ (f ∘ fun z : ℝ × Space ↦ (z.1 • r + θ, z.2)) (0, x) (1, 0) = _
    rw [h]
    simp
  rw [he, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (seedBallChart f θ x) 0).le_opNorm (r, 0)).trans_eq ?_
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg r)]

/-- The first jet in the outer chart: angular displacements are projected to the
tangent plane and scaled by `J⁻¹`. -/
theorem fderiv_seedOuterChart {J : ℝ} {G : Angles × ℝ × Space → ℝ} {θ : Angles} {κ : ℝ}
    {ang : UnitSphere} (hG : DifferentiableAt ℝ G (θ, κ, (ang : Space)))
    (t : Angles) (s : ℝ) (v : Space) :
    fderiv ℝ (seedOuterChart J G θ κ ang) 0 (t, s, v) =
      fderiv ℝ G (θ, κ, (ang : Space))
        (t, s, J⁻¹ • (v - ⟪(ang : Space), v⟫ • (ang : Space))) := by
  have hn : ‖(ang : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp ang.property
  have hne : (ang : Space) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let E := Angles × ℝ × Space
  let p₂ : E →L[ℝ] ℝ × Space := ContinuousLinearMap.snd ℝ Angles (ℝ × Space)
  let p₃ : E →L[ℝ] Space := (ContinuousLinearMap.snd ℝ ℝ Space).comp p₂
  have hin : HasFDerivAt (fun q : E ↦ (ang : Space) + J⁻¹ • q.2.2) (J⁻¹ • p₃) 0 :=
    (p₃.hasFDerivAt.const_smul J⁻¹).const_add (ang : Space)
  have hsph := hasFDerivAt_sphereNormalize hne
  rw [sphereNormalize_coe, hn, inv_one, one_smul] at hsph
  have hsph' : HasFDerivAt (fun y : Space ↦ (sphereNormalize y : Space))
      (ContinuousLinearMap.id ℝ Space -
        (innerSL ℝ (ang : Space)).smulRight (ang : Space))
      ((fun q : E ↦ (ang : Space) + J⁻¹ • q.2.2) 0) := by
    simpa only [Prod.snd_zero, smul_zero, add_zero] using hsph
  have hang := hsph'.comp (0 : E) hin
  have hκ : HasFDerivAt (fun q : E ↦ κ + q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp p₂) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ Space).comp p₂).hasFDerivAt.const_add κ
  have hθ : HasFDerivAt (fun q : E ↦ θ + q.1)
      (ContinuousLinearMap.fst ℝ Angles (ℝ × Space)) 0 :=
    hasFDerivAt_fst.const_add θ
  have hΦ := hθ.prodMk (hκ.prodMk hang)
  have hG' : HasFDerivAt G (fderiv ℝ G (θ, κ, (ang : Space)))
      ((fun q : E ↦ (θ + q.1, κ + q.2.1,
        (sphereNormalize ((ang : Space) + J⁻¹ • q.2.2) : Space))) 0) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, sphereNormalize_coe]
      using hG.hasFDerivAt
  have h := (hG'.comp (0 : E) hΦ).fderiv
  change fderiv ℝ (seedOuterChart J G θ κ ang) 0 = _ at h
  rw [h]
  change fderiv ℝ G (θ, κ, (ang : Space))
    (t, s, J⁻¹ • v - ⟪(ang : Space), J⁻¹ • v⟫ • (ang : Space)) = _
  rw [real_inner_smul_right, smul_sub, smul_smul]

/-- The orbit restriction of an outer profile has the expected first jet. -/
theorem fderiv_outer_orbit {G : Angles × ℝ × Space → ℝ} {r θ : Angles} {κ : ℝ} {y : Space}
    (hG : DifferentiableAt ℝ G (θ, κ, y)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × Space ↦ G (q.1 • r + θ, q.2)) (0, κ, y) ∧
    ∀ (t s : ℝ) (v : Space),
      fderiv ℝ (fun q : ℝ × ℝ × Space ↦ G (q.1 • r + θ, q.2)) (0, κ, y) (t, s, v) =
        fderiv ℝ G (θ, κ, y) (t • r, s, v) := by
  have hΦ : HasFDerivAt (fun q : ℝ × ℝ × Space ↦ (q.1 • r + θ, q.2))
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight r).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) (0, κ, y) :=
    ((hasFDerivAt_fst.smul_const r).add_const θ).prodMk hasFDerivAt_snd
  have hG' : HasFDerivAt G (fderiv ℝ G (θ, κ, y))
      ((fun q : ℝ × ℝ × Space ↦ (q.1 • r + θ, q.2)) (0, κ, y)) := by
    simpa only [zero_smul, zero_add] using hG.hasFDerivAt
  have h := hG'.comp ((0 : ℝ), κ, y) hΦ
  refine ⟨h.differentiableAt, fun t s v ↦ ?_⟩
  change fderiv ℝ (G ∘ fun q : ℝ × ℝ × Space ↦ (q.1 • r + θ, q.2)) (0, κ, y) (t, s, v) = _
  rw [h.fderiv]
  rfl

/-- The pairing of the angular gradient on `S_J` with any vector is a first
derivative in the outer chart. -/
theorem inner_phaseGraphAngularGradient_eq_seedOuterChart {J : ℝ}
    {G : Angles × ℝ × Space → ℝ} {r θ : Angles} {κ : ℝ} {ang : UnitSphere}
    (hG : DifferentiableAt ℝ G (θ, κ, (ang : Space))) (v : Space) :
    ⟪phaseGraphAngularGradient J (fun q : ℝ × ℝ × Space ↦ G (q.1 • r + θ, q.2)) 0 κ ang, v⟫ =
      fderiv ℝ (seedOuterChart J G θ κ ang) 0 (0, 0, v) := by
  have hs : HasFDerivAt (fun y : Space ↦ G ((0 : ℝ) • r + θ, κ, y))
      ((fderiv ℝ G (θ, κ, (ang : Space))).comp
        ((ContinuousLinearMap.inr ℝ Angles (ℝ × Space)).comp
          (ContinuousLinearMap.inr ℝ ℝ Space))) (ang : Space) := by
    have h₁ : HasFDerivAt (fun y : Space ↦ (θ, κ, y))
        ((ContinuousLinearMap.inr ℝ Angles (ℝ × Space)).comp
          (ContinuousLinearMap.inr ℝ ℝ Space)) (ang : Space) :=
      (hasFDerivAt_prodMk_right θ (κ, (ang : Space))).comp (ang : Space)
        (hasFDerivAt_prodMk_right κ (ang : Space))
    simp only [zero_smul, zero_add]
    exact hG.hasFDerivAt.comp (ang : Space) h₁
  rw [fderiv_seedOuterChart hG]
  simp only [phaseGraphAngularGradient, sphericalGradientAtRadius]
  rw [real_inner_smul_left, inner_sphericalGradientAt, hs.fderiv]
  change J⁻¹ * fderiv ℝ G (θ, κ, (ang : Space))
    (0, 0, v - ⟪(ang : Space), v⟫ • (ang : Space)) = _
  rw [← smul_eq_mul, ← map_smul]
  simp only [Prod.smul_mk, smul_zero]

/-- The angular gradient on `S_J` is at most the first jet in the outer chart. -/
theorem norm_phaseGraphAngularGradient_le_seedOuterChart {J : ℝ}
    {G : Angles × ℝ × Space → ℝ} {r θ : Angles} {κ : ℝ} {ang : UnitSphere}
    (hG : DifferentiableAt ℝ G (θ, κ, (ang : Space))) :
    ‖phaseGraphAngularGradient J (fun q : ℝ × ℝ × Space ↦ G (q.1 • r + θ, q.2)) 0 κ ang‖ ≤
      ‖fderiv ℝ (seedOuterChart J G θ κ ang) 0‖ := by
  have hin := inner_phaseGraphAngularGradient_eq_seedOuterChart (J := J) (r := r) hG
  revert hin
  generalize phaseGraphAngularGradient J
    (fun q : ℝ × ℝ × Space ↦ G (q.1 • r + θ, q.2)) 0 κ ang = P
  intro hin
  have h := (fderiv ℝ (seedOuterChart J G θ κ ang) 0).le_opNorm (0, 0, P)
  have hP : ‖((0 : Angles), (0 : ℝ), P)‖ = ‖P‖ := by simp [Prod.norm_def]
  rw [← hin, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), hP, pow_two] at h
  by_cases h0 : ‖P‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg P) (Ne.symm h0))

end NLW

module

public import NLW.Acoustic.OuterChartRefMap
public import NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterChartRefMap
import all NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The metric error of a chart

The residual `F` in the proof of Corollary 6.4, the errors from the metric in the charts. The
quadratic form of the three rotations divided by `J` and the sum of their squares, on a function of
the chart, are those of the two fields `ε ∇_ω = 𝒦 + ε ∂_ω`, up to terms with the coefficients `⟨e_v,
x⟩`, the slow coordinates divided by the radius `ε J`.
-/

public section

open Set
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

variable {ε J : ℝ} {e : Fin 2 → Space} {F : OuterFrame} {f : OuterChartPoint → ℝ}

/-- The quadratic form of the rotations on the frame of the chart. -/
theorem outerChartRefCoef_gram {x : Space} (hx : ‖x‖ = 1) (he : ∀ v w, ⟪e v, e w⟫_ℝ = if v = w then 1 else 0)
    (v w : Fin 2) : ∑ j, outerChartRefCoef e j v x * outerChartRefCoef e j w x =
      (if v = w then 1 else 0) - ⟪e v, x⟫_ℝ * ⟪e w, x⟫_ℝ := by
  have h := congrArg (fun u : Space ↦ ⟪e v, u⟫_ℝ) (acoustic_outer_rotation_resolution x (e w))
  simp only [inner_sum, inner_sub_right, real_inner_smul_right, hx, one_pow, one_mul, he] at h
  rw [real_inner_comm (e w) x] at h
  have h₁ : ∑ j, outerChartRefCoef e j v x * outerChartRefCoef e j w x =
      ∑ j, ⟪acousticOuterRotationVector x j, e w⟫_ℝ * ⟪e v, acousticOuterRotationVector x j⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [outerChartRefCoef, outerChartRefCoef, real_inner_comm (acousticOuterRotationVector x j) (e w)]
      ring
  rw [h₁, h]
  ring

/-- The sum of the squares of the rotations on a linear function. -/
theorem outerChartRef_rotation_square (v x : Space) :
    ∑ j, ⟪v, acousticOuterRotationVector (acousticOuterRotationVector x j) j⟫_ℝ = -2 * ⟪v, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, acousticOuterRotationVector]
  simp
  ring

/-- The derivative along the clock on the chart. -/
theorem outerChartRef_clock_map (hε : ε ≠ 0) (hJ : J ≠ 0) (hf : ContDiff ℝ ∞ f) {Ω : Angles}
    (hΩ : F.time = (2 * Real.pi) • Ω) (z : Phys) :
    outerChartRefClock J Ω (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) z =
      outerDir F.D f (outerChartRefMap ε (ε * J) e F z) := by
  have h := (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hf z).2.1
  rw [outerChartRefClock]
  rw [h 0, h 1]
  have h₁ : ((0 : ℝ), F.D) = Ω.1 • ((0 : ℝ), outerChartDirection (.inl 0)) +
      Ω.2 • ((0 : ℝ), outerChartDirection (.inl 1)) := by
    refine Prod.ext (by simp) ?_
    change ((0 : ℝ × ℝ), F.time) = Ω.1 • ((0 : ℝ × ℝ), _) + Ω.2 • ((0 : ℝ × ℝ), _)
    rw [hΩ]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp [mul_comm]
    · simp [mul_comm]
  change _ = fderiv ℝ f _ ((0 : ℝ), F.D)
  rw [h₁, map_add, map_smul, map_smul]
  rfl

/-- The sum of the squares of the first derivatives along the rotations. -/
theorem outerChartRef_gradient_map (hε : ε ≠ 0) (hJ : J ≠ 0) (hf : ContDiff ℝ ∞ f)
    (he : ∀ v w, ⟪e v, e w⟫_ℝ = if v = w then 1 else 0) {z : Phys} (hz : ‖z.2.2‖ = 1) :
    let ζ := outerChartRefMap ε (ε * J) e F z
    ∑ j : Fin 3, dampingAmbientWord J (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) [some (.inr j)] z ^ 2 =
      ∑ v, outerDir (F.Y ε v) f ζ ^ 2 - (∑ v, ⟪e v, z.2.2⟫_ℝ * outerDir (F.Y ε v) f ζ) ^ 2 := by
  intro ζ
  have h := (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hf z).2.2
  have hG := outerChartRefCoef_gram (e := e) hz he
  simp only [h]
  have h₁ : ∑ j : Fin 3, (∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) f ζ) ^ 2 =
      ∑ v, ∑ w, (∑ j, outerChartRefCoef e j v z.2.2 * outerChartRefCoef e j w z.2.2) *
        (outerDir (F.Y ε v) f ζ * outerDir (F.Y ε w) f ζ) := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  refine h₁.trans ?_
  simp only [hG, Fin.sum_univ_two]
  simp
  ring

/-- The sum of the squares of the rotations on a function of the chart. -/
theorem outerChartRef_laplace_map (hε : ε ≠ 0) (hJ : J ≠ 0) (hf : ContDiff ℝ ∞ f)
    (he : ∀ v w, ⟪e v, e w⟫_ℝ = if v = w then 1 else 0) {z : Phys} (hz : ‖z.2.2‖ = 1) :
    let ζ := outerChartRefMap ε (ε * J) e F z
    ∑ j : Fin 3, dampingAmbientWord J (fun z ↦ f (outerChartRefMap ε (ε * J) e F z))
        [some (.inr j), some (.inr j)] z =
      ∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) f) ζ -
        (∑ v, ⟪e v, z.2.2⟫_ℝ * ∑ w, ⟪e w, z.2.2⟫_ℝ * outerDir (F.Y ε w) (outerDir (F.Y ε v) f) ζ +
          2 * J⁻¹ * ∑ v, ⟪e v, z.2.2⟫_ℝ * outerDir (F.Y ε v) f ζ) := by
  intro ζ
  let Ψ := outerChartRefMap ε (ε * J) e F
  have hfirst (j : Fin 3) : dampingAmbientWord J (fun z ↦ f (Ψ z)) [some (.inr j)] = fun z ↦
      ∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) f (Ψ z) :=
    funext fun z ↦ (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hf z).2.2 j
  have hd (v : Fin 2) : ContDiff ℝ ∞ (outerDir (F.Y ε v) f) := contDiff_outerDir hf _
  have hcoef (j : Fin 3) (v : Fin 2) : HasFDerivAt (fun z : Phys ↦ outerChartRefCoef e j v z.2.2)
      (((innerSL ℝ (e v)).comp (rotCLM j)).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))) z :=
    (((innerSL ℝ (e v)).comp (rotCLM j)).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))).hasFDerivAt
  have hsecond (j : Fin 3) : dampingAmbientWord J (fun z ↦ f (Ψ z)) [some (.inr j), some (.inr j)] z =
      ∑ v, (outerChartRefCoef e j v z.2.2 * ∑ w, outerChartRefCoef e j w z.2.2 *
        outerDir (F.Y ε w) (outerDir (F.Y ε v) f) ζ + outerDir (F.Y ε v) f ζ *
          (J⁻¹ * ⟪e v, acousticOuterRotationVector (acousticOuterRotationVector z.2.2 j) j⟫_ℝ)) := by
    change fderiv ℝ (dampingAmbientWord J (fun z ↦ f (Ψ z)) [some (.inr j)]) z
      (dampingVelocity J (some (.inr j)) z) = _
    rw [hfirst]
    have hdΨ (v : Fin 2) : DifferentiableAt ℝ (fun z ↦ outerDir (F.Y ε v) f (Ψ z)) z :=
      ((hd v).comp Ψ.contDiff).contDiffAt.differentiableAt (by simp)
    have h₁ := (HasFDerivAt.fun_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) ↦
      (hcoef j v).mul (hdΨ v).hasFDerivAt).fderiv
    refine (congrArg (fun T : Phys →L[ℝ] ℝ ↦ T (dampingVelocity J (some (.inr j)) z)) h₁).trans ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h₂ : fderiv ℝ (fun z ↦ outerDir (F.Y ε v) f (Ψ z)) z (dampingVelocity J (some (.inr j)) z) =
        ∑ w, outerChartRefCoef e j w z.2.2 * outerDir (F.Y ε w) (outerDir (F.Y ε v) f) ζ :=
      (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ (hd v) z).2.2 j
    rw [h₂]
    refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
    change ⟪e v, rotCLM j (J⁻¹ • acousticOuterRotationVector z.2.2 j)⟫_ℝ = _
    rw [map_smul, real_inner_smul_right, rotCLM_apply]
  have hG := outerChartRefCoef_gram (e := e) hz he
  have hS (v : Fin 2) := outerChartRef_rotation_square (e v) z.2.2
  simp only [Ψ] at hsecond
  rw [Finset.sum_congr rfl fun j _ ↦ hsecond j]
  have h₁ : ∑ j : Fin 3, ∑ v, (outerChartRefCoef e j v z.2.2 * ∑ w, outerChartRefCoef e j w z.2.2 *
        outerDir (F.Y ε w) (outerDir (F.Y ε v) f) ζ + outerDir (F.Y ε v) f ζ *
          (J⁻¹ * ⟪e v, acousticOuterRotationVector (acousticOuterRotationVector z.2.2 j) j⟫_ℝ)) =
      ∑ v, (∑ w, (∑ j, outerChartRefCoef e j v z.2.2 * outerChartRefCoef e j w z.2.2) *
        outerDir (F.Y ε w) (outerDir (F.Y ε v) f) ζ + outerDir (F.Y ε v) f ζ *
          (J⁻¹ * ∑ j, ⟪e v, acousticOuterRotationVector (acousticOuterRotationVector z.2.2 j) j⟫_ℝ)) := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  rw [h₁]
  simp only [hG, hS, Fin.sum_univ_two]
  simp
  ring

end NLW

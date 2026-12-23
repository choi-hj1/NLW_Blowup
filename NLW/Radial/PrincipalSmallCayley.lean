module

public import NLW.Radial.JoinedLinearDefsKernel
public import NLW.Radial.PrincipalSmallRotation

import all NLW.Radial.JoinedLinearDefsKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rotations of the outer average in exponential coordinates

Appendix B.1. The average over the sphere of radius `S` uses the rotations `R(w) = (1 - c [w])⁻¹ (1
+ c [w])` with `c = τ / (5 S)`. The rotation `R(w)` is the exponential of `θ [w]` with `θ = ∫₀ᶜ 2 /
(1 + s² |w|²) ds`, so it is the rotation with vector `τ v / S` where `|v| ≤ 2 |w| / 5`. The law of
`v` is invariant under the isometries. Hence the average over these rotations is one of the averages
of `PrincipalSmallRotation`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

section Angle

/-- The angle of the rotation `(1 - c [w])⁻¹ (1 + c [w])` in units of `|w|`. -/
@[expose] noncomputable def smallCayleyAngle (c : ℝ) (w : Space) : ℝ :=
  ∫ s in (0 : ℝ)..c, 2 / (1 + s ^ 2 * ‖w‖ ^ 2)

private theorem continuous_rate : Continuous fun p : Space × ℝ => 2 / (1 + p.2 ^ 2 * ‖p.1‖ ^ 2) :=
  continuous_const.div (continuous_const.add ((continuous_snd.pow 2).mul (continuous_fst.norm.pow 2)))
    fun p => by positivity

private theorem continuous_rate_right (w : Space) :
    Continuous fun s : ℝ => 2 / (1 + s ^ 2 * ‖w‖ ^ 2) :=
  continuous_rate.comp (continuous_const.prodMk continuous_id)

theorem hasDerivAt_smallCayleyAngle (c : ℝ) (w : Space) :
    HasDerivAt (fun c => smallCayleyAngle c w) (2 / (1 + c ^ 2 * ‖w‖ ^ 2)) c :=
  ((continuous_rate_right w).integral_hasStrictDerivAt 0 c).hasDerivAt

theorem continuous_smallCayleyAngle (c : ℝ) : Continuous (smallCayleyAngle c) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' continuous_rate 0 c

theorem smallCayleyAngle_zero (w : Space) : smallCayleyAngle 0 w = 0 :=
  intervalIntegral.integral_same

theorem abs_smallCayleyAngle_le (c : ℝ) (w : Space) : |smallCayleyAngle c w| ≤ 2 * |c| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c) (C := 2)
    (f := fun s : ℝ => 2 / (1 + s ^ 2 * ‖w‖ ^ 2)) fun s _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self zero_le_two (le_add_of_nonneg_right (by positivity))
  rwa [sub_zero] at h

theorem smallCayleyAngle_isometry (c : ℝ) (e : Space ≃ₗᵢ[ℝ] Space) (w : Space) :
    smallCayleyAngle c (e w) = smallCayleyAngle c w := by
  unfold smallCayleyAngle
  rw [e.norm_map]

end Angle

section Exponential

private theorem cross_eq_smallCross (w y : Space) : joinedLinearCross w y = smallCross w y := by
  obtain ⟨h₀, h₁, h₂⟩ := cross_coord w y
  ext i
  rw [smallCross_apply]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem cross_cube (w y : Space) :
    smallCross w (smallCross w (smallCross w y)) = -(‖w‖ ^ 2) • smallCross w y := by
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := norm_sq_coord w
  rw [hn]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  simp only [smallCross_apply]
  fin_cases i <;> simp <;> ring

/-- A curve whose velocity is a multiple of `z ↦ w × z` is a rotation about `w`. -/
private theorem eq_smallExp {w : Space} {γ : ℝ → Space} {a a' : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (a' t) t) (ha₀ : a 0 = 0)
    (hγ : ∀ t, HasDerivAt γ (a' t • smallCross w (γ t)) t) (t : ℝ) :
    γ t = smallExp (a t • w) (γ 0) := by
  let f : ℝ → ℝ := fun t => ‖γ t - smallExp (a t • w) (γ 0)‖ ^ 2
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h : HasDerivAt (fun t => γ t - smallExp (a t • w) (γ 0))
        (a' t • smallCross w (γ t) - a' t • smallCross w (smallExp (a t • w) (γ 0))) t :=
      (hγ t).sub ((hasDerivAt_smallExp w (γ 0) (a t)).scomp t (ha t))
    refine h.norm_sq.congr_deriv ?_
    rw [← smul_sub, ← map_sub, inner_smul_right, inner_smallCross_self, mul_zero, mul_zero]
  have h : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have h₀ : f 0 = 0 := by
    change ‖γ 0 - smallExp (a 0 • w) (γ 0)‖ ^ 2 = 0
    rw [ha₀, zero_smul, smallExp_zero, sub_self, norm_zero, zero_pow two_ne_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.trans h₀)))

/-- The rotation `(1 - c [w])⁻¹ (1 + c [w])` in exponential coordinates. -/
theorem joinedLinearCayley_eq_smallExp (c : ℝ) (w y : Space) :
    joinedLinearCayley c w y = smallExp (smallCayleyAngle c w • w) y := by
  let u := smallCross w y
  let x := smallCross w u
  let n := ‖w‖ ^ 2
  let γ : ℝ → Space := fun c => y + (2 * c / (1 + c ^ 2 * n)) • u + (2 * c ^ 2 / (1 + c ^ 2 * n)) • x
  have hx : smallCross w x = -n • u := cross_cube w y
  have hγ (c : ℝ) : HasDerivAt γ ((2 / (1 + c ^ 2 * n)) • smallCross w (γ c)) c := by
    have hD : (1 + c ^ 2 * n) ≠ 0 := by positivity
    have hden : HasDerivAt (fun c : ℝ => 1 + c ^ 2 * n) (2 * c * n) c := by
      simpa using ((hasDerivAt_pow 2 c).mul_const n).const_add 1
    have h₁ := ((hasDerivAt_id' c).const_mul 2).div hden hD
    have h₂ := ((hasDerivAt_pow 2 c).const_mul 2).div hden hD
    have h := ((h₁.smul_const u).const_add y).add (h₂.smul_const x)
    refine h.congr_deriv ?_
    change _ = (2 / (1 + c ^ 2 * n)) • smallCross w
      (y + (2 * c / (1 + c ^ 2 * n)) • u + (2 * c ^ 2 / (1 + c ^ 2 * n)) • x)
    rw [map_add, map_add, map_smul, map_smul, hx]
    change _ = (2 / (1 + c ^ 2 * n)) • (u + (2 * c / (1 + c ^ 2 * n)) • x +
      (2 * c ^ 2 / (1 + c ^ 2 * n)) • -n • u)
    have h₃ : (2 * 1 * (1 + c ^ 2 * n) - 2 * c * (2 * c * n)) / (1 + c ^ 2 * n) ^ 2 =
        2 / (1 + c ^ 2 * n) * (1 + 2 * c ^ 2 / (1 + c ^ 2 * n) * -n) := by
      field_simp
      ring
    have h₄ : (2 * (((2 : ℕ) : ℝ) * c ^ (2 - 1)) * (1 + c ^ 2 * n) - 2 * c ^ 2 * (2 * c * n)) /
        (1 + c ^ 2 * n) ^ 2 = 2 / (1 + c ^ 2 * n) * (2 * c / (1 + c ^ 2 * n)) := by
      field_simp
      push_cast
      ring
    rw [h₃, h₄]
    module
  have h := eq_smallExp (hasDerivAt_smallCayleyAngle · w) (smallCayleyAngle_zero w) hγ c
  have h₀ : γ 0 = y := by
    change y + (2 * 0 / (1 + 0 ^ 2 * n)) • u + (2 * 0 ^ 2 / (1 + 0 ^ 2 * n)) • x = y
    simp
  rw [h₀] at h
  rw [← h, joinedLinearCayley_apply, cross_eq_smallCross, cross_eq_smallCross]
  change y + (2 / (1 + c ^ 2 * n)) • (c • u + c ^ 2 • x) = _
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]

end Exponential

section Law

variable {S : ℝ}

/-- The vector `v` for which the rotation `R(w)` with `c = τ / (5 S)` is the rotation with
vector `τ v / S`. -/
@[expose] noncomputable def smallCayleyVector (hS : 0 < S) (τ : ℝ) (w : SmallVector) : SmallVector :=
  ⟨(S / τ * smallCayleyAngle (τ / (5 * S)) w) • (w : Space), by
    have h := abs_smallCayleyAngle_le (τ / (5 * S)) w
    have h₁ : |S / τ * smallCayleyAngle (τ / (5 * S)) w| ≤ 1 := by
      rcases eq_or_ne τ 0 with rfl | hτ
      · rw [div_zero, zero_mul, abs_zero]
        exact zero_le_one
      · have hτ' : 0 < |τ| := abs_pos.2 hτ
        rw [abs_mul, abs_div, abs_of_pos hS]
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
        rw [abs_div, abs_of_pos (by positivity : 0 < 5 * S)]
        have h₂ : S / |τ| * (2 * (|τ| / (5 * S))) = 2 / 5 := by
          field_simp
        rw [h₂]
        norm_num
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul h₁ (mem_closedBall_zero_iff.1 w.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)⟩

theorem continuous_smallCayleyVector (hS : 0 < S) (τ : ℝ) : Continuous (smallCayleyVector hS τ) :=
  Continuous.subtype_mk ((continuous_const.mul ((continuous_smallCayleyAngle _).comp
    continuous_subtypeVal)).smul continuous_subtypeVal) _

theorem smallCayleyVector_isometry (hS : 0 < S) (τ : ℝ) (e : Space ≃ₗᵢ[ℝ] Space) (w : SmallVector) :
    smallCayleyVector hS τ (smallVectorMap e w) = smallVectorMap e (smallCayleyVector hS τ w) := by
  refine Subtype.ext ?_
  change (S / τ * smallCayleyAngle (τ / (5 * S)) (e w)) • e w =
    e ((S / τ * smallCayleyAngle (τ / (5 * S)) w) • (w : Space))
  rw [smallCayleyAngle_isometry, map_smul]

/-- The rotation `R(w)` is the rotation with vector `τ v / S`. -/
theorem joinedLinearCayley_eq_flow (hS : 0 < S) (τ : ℝ) (w : SmallVector) (y : UnitSphere) :
    joinedLinearCayley (τ / (5 * S)) w y =
      ((smallExpFlow S (smallCayleyVector hS τ w)).map τ y : Space) := by
  rw [joinedLinearCayley_eq_smallExp]
  change _ = smallExp ((S⁻¹ * τ) • (S / τ * smallCayleyAngle (τ / (5 * S)) w) • (w : Space)) y
  rw [smul_smul]
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [zero_div, smallCayleyAngle_zero, mul_zero, mul_zero, zero_mul]
  · rw [← mul_assoc, show S⁻¹ * τ * (S / τ) = 1 by field_simp, one_mul]

/-- The law of the vectors `v` of the rotations of the outer average. -/
@[expose] noncomputable def smallCayleyLaw (hS : 0 < S) (τ : ℝ) : Measure SmallVector :=
  joinedLinearKernel.map (smallCayleyVector hS τ)

private theorem measurePreserving_kernel (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (smallVectorMap e) joinedLinearKernel joinedLinearKernel := by
  have hm := (continuous_smallVectorMap e).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  let g : Space → ℝ := (Subtype.val '' s).indicator 1
  have hg (w : SmallVector) : g w = s.indicator 1 w := by
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      exact indicator_of_mem (mem_image_of_mem _ hw) _
    · rw [indicator_of_notMem hw]
      refine indicator_of_notMem ?_ _
      rintro ⟨v, hv, h⟩
      exact hw (Subtype.ext h ▸ hv)
  have h := integral_joinedLinearKernel_isometry e g
  have h₁ : (fun w : SmallVector => g (e w)) = (smallVectorMap e ⁻¹' s).indicator 1 :=
    funext fun w => hg (smallVectorMap e w)
  rw [h₁, funext hg, integral_indicator_one (hm hs), integral_indicator_one hs] at h
  exact (measureReal_eq_measureReal_iff).1 h

/-- The law of the rotations is a probability measure invariant under the isometries. -/
theorem smallRotationLaw_cayley (hS : 0 < S) (τ : ℝ) : SmallRotationLaw (smallCayleyLaw hS τ) where
  mass := (Measure.isProbabilityMeasure_map_iff
    (continuous_smallCayleyVector hS τ).aemeasurable).2 inferInstance
  invariant e := by
    have hm := (continuous_smallVectorMap e).measurable
    have hv := (continuous_smallCayleyVector hS τ).measurable
    refine ⟨hm, ?_⟩
    have h : smallVectorMap e ∘ smallCayleyVector hS τ = smallCayleyVector hS τ ∘ smallVectorMap e :=
      funext fun w => (smallCayleyVector_isometry hS τ e w).symm
    rw [smallCayleyLaw, Measure.map_map hm hv, h, ← Measure.map_map hv hm,
      (measurePreserving_kernel e).map_eq]

end Law

end NLW

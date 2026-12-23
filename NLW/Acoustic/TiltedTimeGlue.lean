module

public import NLW.Acoustic.TiltedTimeLevelSmooth
public import NLW.Acoustic.OutwardFoliationRadial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time function of the tilted foliation

(4.8), Lemma 6.5 and Theorem 3(i). This module defines the time function `τ` under the parameter
ordering of `TiltedTimeSetup`. On the ball of radius `σ₀` it is an increasing affine function of the
inner function `tiltedTimeInner`, which equals the parameter `s` of the tilted graphs `κ = B(s)`
where `s ≥ t₀'`, and it is `‖y‖ ^ 2` outside the ball of radius `σ`, both radii being less than one.
In the shell between them the two functions are interpolated by a cutoff in `‖y‖ ^ 2`. Where `s <
t₀`, in particular near the center, the inner function is `t₀ + ‖y‖ ^ 2 - 2`.

This module proves, inside the unit ball, the smoothness of `tiltedTimeInner`
and the decomposition of its differential into nonnegative multiples of the
differentials of `s` and of `‖y‖ ^ 2`. The corresponding result for `τ` is
proved in `TiltedTimeFoliation`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "dq" => fderiv ℝ (outwardFoliationRadius (E := ℝ × ℝ))

/-- A smooth step; for `a < b` it increases from zero at `a` to one at `b`. -/
def tiltedTimeStep (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

section Step

variable {a b x : ℝ}

theorem contDiff_tiltedTimeStep (a b : ℝ) : ContDiff ℝ ∞ (tiltedTimeStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem tiltedTimeStep_nonneg : 0 ≤ tiltedTimeStep a b x := Real.smoothTransition.nonneg _

theorem tiltedTimeStep_le_one : tiltedTimeStep a b x ≤ 1 := Real.smoothTransition.le_one _

theorem tiltedTimeStep_eq_zero (hab : a < b) (hx : x ≤ a) : tiltedTimeStep a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hab.le))

theorem tiltedTimeStep_eq_one (hab : a < b) (hx : b ≤ x) : tiltedTimeStep a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

theorem hasDerivAt_tiltedTimeStep (a b x : ℝ) :
    HasDerivAt (tiltedTimeStep a b) (deriv (tiltedTimeStep a b) x) x :=
  ((contDiff_tiltedTimeStep a b).differentiable (by simp) x).hasDerivAt

theorem deriv_tiltedTimeStep_nonneg (hab : a < b) : 0 ≤ deriv (tiltedTimeStep a b) x :=
  Monotone.deriv_nonneg fun _ _ h ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_nonneg.2 hab.le))

theorem deriv_tiltedTimeStep_eq_zero (hab : a < b) (hx : x ≤ a) :
    deriv (tiltedTimeStep a b) x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun _ ↦
    (tiltedTimeStep_eq_zero hab hx).trans_le tiltedTimeStep_nonneg)

end Step

/-- For `t₀ < t₀'`: the parameter `s` of the tilted graphs where `s ≥ t₀'`,
continued by `t₀ + ‖y‖ ^ 2 - 2` where `s ≤ t₀`, and interpolated between. -/
def tiltedTimeInner (height : Phys → ℝ) (l s₁ t₀ t₀' : ℝ) (z : Slow) : ℝ :=
  tiltedTimeStep t₀ t₀' (tiltedLevel height l s₁ z) * tiltedLevel height l s₁ z +
    (1 - tiltedTimeStep t₀ t₀' (tiltedLevel height l s₁ z)) *
      (t₀ + outwardFoliationRadius z - 2)

/-- The time function `τ`, under the ordering of `TiltedTimeSetup`: on the ball of radius `σ₀` affine in
`tiltedTimeInner`, hence affine in the parameter `s` of the tilted graphs where
also `s ≥ t₀'`, and `‖y‖ ^ 2` outside the ball of radius `σ`. For `t₀' < t₁` its
value on the portion of the graph with parameter `t₁` inside the ball of radius
`σ₀` is `σ₀ ^ 2 / 2`. -/
def tiltedTime (height : Phys → ℝ) (l s₁ t₀ t₀' t₁ σ₀ σ : ℝ) (z : Slow) : ℝ :=
  (1 - tiltedTimeStep (σ₀ ^ 2) (σ ^ 2) (outwardFoliationRadius z)) *
      (σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (tiltedTimeInner height l s₁ t₀ t₀' z - t₁)) +
    tiltedTimeStep (σ₀ ^ 2) (σ ^ 2) (outwardFoliationRadius z) * outwardFoliationRadius z

/-- The assumptions on the section height and the parameters under which the
time function is constructed: the initial slab stays away from the center. -/
structure TiltedTimeSetup (height : Phys → ℝ) (l s₁ t₀ t₀' t₁ σ₀ σ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ height
  speed : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0
  stop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < 0
  center : ∃ ρ₁ > (0 : ℝ), ∀ z : Slow, ‖z.2‖ < ρ₁ →
    height (s₁, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2
  l_pos : 0 < l
  lt₀ : s₁ < t₀
  lt₁ : t₀ < t₀'
  lt₂ : t₀' < t₁
  lt₃ : t₁ < 3 / 2
  σ₀_pos : 0 < σ₀
  σ₀_lt : σ₀ < σ
  σ_lt : σ < 1

namespace TiltedTimeSetup

variable {height : Phys → ℝ} {l s₁ t₀ t₀' t₁ σ₀ σ : ℝ} {z : Slow}

local notation "s" => tiltedLevel height l s₁
local notation "inn" => tiltedTimeInner height l s₁ t₀ t₀'
local notation "τ" => tiltedTime height l s₁ t₀ t₀' t₁ σ₀ σ

theorem start_le (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) : s₁ ≤ 3 / 2 := by
  linarith [h.lt₀, h.lt₁, h.lt₂, h.lt₃]

theorem sq_lt (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) : σ₀ ^ 2 < σ ^ 2 :=
  pow_lt_pow_left₀ h.σ₀_lt h.σ₀_pos.le two_ne_zero

/-- Inside the unit ball a graph with parameter at least `t₀` passes through
the point, or the parameter is less than `t₀` near the point. -/
theorem mem_or_eventually (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1) :
    z ∈ tiltedLevelDomain height l s₁ ∨ ∀ᶠ x in 𝓝 z, s x < t₀ := by
  have ht₀ : t₀ ∈ Ioc s₁ (3 / 2) := ⟨h.lt₀, by linarith [h.lt₁, h.lt₂, h.lt₃]⟩
  have hlt (x : Slow) : height (t₀, x.1, (sphereNormalize x.2 : Space)) <
      height (s₁, x.1, (sphereNormalize x.2 : Space)) :=
    strictAntiOn_tiltedSection h.smooth h.speed x.1 (sphereNormalize x.2)
      ⟨le_rfl, h.start_le⟩ (Ioc_subset_Icc_self ht₀) h.lt₀
  obtain ⟨ρ₁, hρ₁, hc⟩ := h.center
  by_cases hsmall : ‖z.2‖ < ρ₁
  · right
    filter_upwards [(continuous_snd.norm).continuousAt.eventually_lt continuousAt_const hsmall]
      with x hx
    exact tiltedLevel_lt_of_lt h.smooth h.speed ht₀ ((hlt x).trans (hc x hx))
  have hy : z.2 ≠ 0 := norm_pos_iff.1 (hρ₁.trans_le (not_lt.1 hsmall))
  by_cases hN : height (t₀, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2
  · right
    have hang : ContinuousAt (fun x : Slow ↦ (sphereNormalize x.2 : Space)) z :=
      (contDiffAt_sphereNormalize hy).continuousAt.comp continuousAt_snd
    have hh : ContinuousAt
        (fun x : Slow ↦ height (t₀, x.1, (sphereNormalize x.2 : Space))) z :=
      h.smooth.continuous.continuousAt.comp
        (continuousAt_const.prodMk (continuousAt_fst.prodMk hang))
    filter_upwards [hh.eventually_lt
      ((continuous_tiltedNullHeight h.l_pos).comp continuous_snd).continuousAt hN] with x hx
    exact tiltedLevel_lt_of_lt h.smooth h.speed ht₀ hx
  · left
    exact ⟨hy, (h.stop _ _).trans (tiltedNullHeight_pos h.l_pos hz),
      (not_lt.1 hN).trans_lt (hlt z)⟩

theorem level_le (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1) :
    s z ≤ 3 / 2 := by
  rcases h.mem_or_eventually hz with hD | hD
  · exact (tiltedLevel_spec h.smooth h.start_le hD).1.2.le
  · linarith [hD.self_of_nhds, h.lt₁, h.lt₂, h.lt₃]

theorem radius_lt_one (hz : ‖z.2‖ < 1) : outwardFoliationRadius z < 1 := by
  unfold outwardFoliationRadius
  exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero

theorem inner_eq (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) {x : Slow} (hx : s x < t₀) :
    inn x = t₀ + outwardFoliationRadius x - 2 := by
  rw [tiltedTimeInner, tiltedTimeStep_eq_zero h.lt₁ hx.le]
  ring

theorem inner_eq_level (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) {x : Slow}
    (hx : t₀' ≤ s x) : inn x = s x := by
  rw [tiltedTimeInner, tiltedTimeStep_eq_one h.lt₁ hx]
  ring

theorem inner_le (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1) :
    inn z ≤ 3 / 2 := by
  have h₁ := h.level_le hz
  have h₂ := radius_lt_one hz
  have h₃ := tiltedTimeStep_nonneg (a := t₀) (b := t₀') (x := s z)
  have h₄ := tiltedTimeStep_le_one (a := t₀) (b := t₀') (x := s z)
  have h₅ : t₀ + outwardFoliationRadius z - 2 ≤ 3 / 2 := by linarith [h.lt₁, h.lt₂, h.lt₃]
  unfold tiltedTimeInner
  nlinarith [mul_nonneg h₃ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h₄) (sub_nonneg.2 h₅)]

/-- In the unit ball, `s z < t₁` implies that the inner function is less than `t₁`. -/
theorem inner_lt (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1)
    (hs : s z < t₁) : inn z < t₁ := by
  have h₂ := radius_lt_one hz
  have h₃ := tiltedTimeStep_nonneg (a := t₀) (b := t₀') (x := s z)
  have h₄ := tiltedTimeStep_le_one (a := t₀) (b := t₀') (x := s z)
  have h₅ : t₀ + outwardFoliationRadius z - 2 < t₁ := by linarith [h.lt₁, h.lt₂]
  have key : inn z ≤ max (s z) (t₀ + outwardFoliationRadius z - 2) := by
    have ha := mul_le_mul_of_nonneg_left (le_max_left (s z) (t₀ + outwardFoliationRadius z - 2)) h₃
    have hb := mul_le_mul_of_nonneg_left (le_max_right (s z) (t₀ + outwardFoliationRadius z - 2))
      (sub_nonneg.2 h₄)
    unfold tiltedTimeInner
    linarith
  exact key.trans_lt (max_lt hs h₅)

/-- The differential of the inner function inside the unit ball. -/
theorem hasFDerivAt_inner (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1) :
    ContDiffAt ℝ ∞ inn z ∧ ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 < b₁ + b₂ ∧
      (z ∉ tiltedLevelDomain height l s₁ → b₁ = 0) ∧ (t₀' ≤ s z → b₂ = 0) ∧
        HasFDerivAt inn (b₁ • fderiv ℝ s z + b₂ • dq z) z := by
  have hq : ContDiff ℝ ∞ (outwardFoliationRadius (E := Angles)) := contDiff_outwardFoliationRadius
  have hq' : HasFDerivAt (outwardFoliationRadius (E := Angles)) (dq z) z :=
    (hq.differentiable (by simp) z).hasFDerivAt
  have hflat (hD : ∀ᶠ x in 𝓝 z, s x < t₀) : ContDiffAt ℝ ∞ inn z ∧ ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧
      0 ≤ b₂ ∧ 0 < b₁ + b₂ ∧ (z ∉ tiltedLevelDomain height l s₁ → b₁ = 0) ∧
        (t₀' ≤ s z → b₂ = 0) ∧ HasFDerivAt inn (b₁ • fderiv ℝ s z + b₂ • dq z) z := by
    have he : inn =ᶠ[𝓝 z] fun x ↦ t₀ + outwardFoliationRadius x - 2 := by
      filter_upwards [hD] with x hx
      exact h.inner_eq hx
    refine ⟨((contDiffAt_const.add hq.contDiffAt).sub contDiffAt_const).congr_of_eventuallyEq he,
      0, 1, le_rfl, zero_le_one, by norm_num, fun _ ↦ rfl, fun hs ↦ ?_, ?_⟩
    · exact absurd hs (not_le.2 (hD.self_of_nhds.trans h.lt₁))
    · rw [zero_smul, one_smul, zero_add]
      exact ((hq'.const_add t₀).sub_const 2).congr_of_eventuallyEq he
  rcases h.mem_or_eventually hz with hD | hD
  swap
  · exact hflat hD
  by_cases hlow : s z < t₀
  · exact hflat ((contDiffAt_tiltedLevel h.smooth h.speed h.l_pos h.start_le
      hD).1.continuousAt.eventually_lt continuousAt_const hlow)
  have hs := (contDiffAt_tiltedLevel h.smooth h.speed h.l_pos h.start_le hD).1
  have hs' : HasFDerivAt s (fderiv ℝ s z) z := (hs.differentiableAt (by simp)).hasFDerivAt
  have hB := (contDiff_tiltedTimeStep t₀ t₀').contDiffAt.comp z hs
  have hB' := (hasDerivAt_tiltedTimeStep t₀ t₀' (s z)).comp_hasFDerivAt z hs'
  have hreg : ContDiffAt ℝ ∞ inn z :=
    (hB.mul hs).add ((contDiffAt_const.sub hB).mul
      ((contDiffAt_const.add hq.contDiffAt).sub contDiffAt_const))
  set B := tiltedTimeStep t₀ t₀' (s z) with hBd
  set B' := deriv (tiltedTimeStep t₀ t₀') (s z) with hB'd
  have hB0 : 0 ≤ B := tiltedTimeStep_nonneg
  have hB1 : B ≤ 1 := tiltedTimeStep_le_one
  have hB'0 : 0 ≤ B' := deriv_tiltedTimeStep_nonneg h.lt₁
  have hX : 0 ≤ B' * (s z - (t₀ + outwardFoliationRadius z - 2)) :=
    mul_nonneg hB'0 (by linarith [not_lt.1 hlow, radius_lt_one hz])
  refine ⟨hreg, B + B' * (s z - (t₀ + outwardFoliationRadius z - 2)), 1 - B,
    add_nonneg hB0 hX, sub_nonneg.2 hB1, by linarith, fun hn ↦ absurd hD hn, fun ht ↦ ?_, ?_⟩
  · rw [hBd, tiltedTimeStep_eq_one h.lt₁ ht, sub_self]
  · have hd := (hB'.mul hs').add (((hasFDerivAt_const (1 : ℝ) z).sub hB').mul
      ((hq'.const_add t₀).sub_const 2))
    refine HasFDerivAt.congr_fderiv (f := inn) hd ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change B * fderiv ℝ s z v + s z * (B' * fderiv ℝ s z v) + ((1 - B) * dq z v +
      (t₀ + outwardFoliationRadius z - 2) * (0 - B' * fderiv ℝ s z v)) =
        (B + B' * (s z - (t₀ + outwardFoliationRadius z - 2))) * fderiv ℝ s z v + (1 - B) * dq z v
    ring

end TiltedTimeSetup

end NLW

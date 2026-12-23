module

public import NLW.Acoustic.TiltedTimeGlue
import all NLW.Acoustic.TiltedTimeGlue
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Angular.SphereExtension
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tilted foliation

(4.8), Lemma 6.5 and Theorem 3(i). Under `TiltedTimeSetup` the time function `tiltedTime` is smooth,
its radial derivative is positive off the center, and it equals `‖y‖ ^ 2` outside the ball of radius
`σ < 1`. In the unit ball its differential is a combination with nonnegative coefficients of the
differentials of the parameter of the tilted graphs and of `‖y‖ ^ 2`. It is periodic in the angles
if moreover the height is periodic (`AcousticPhysicalPeriodic height`). The fitting of the balls
between the initial tilted graph and the edge of the region of exactness, and with it the geometric
conditions `TiltedRadii`, are proved in `TiltedTimeExists` under further hypotheses.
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

/-- For a continuous periodic section function and a fixed parameter `t`, a
strict lower bound over the angles and the sphere can be improved. -/
theorem exists_lt_of_periodic_section {f : Phys → ℝ} (hf : Continuous f)
    (hper : AcousticPhysicalPeriodic f) {t c : ℝ}
    (h : ∀ (θ : Angles) (y : UnitSphere), c < f (t, θ, (y : Space))) :
    ∃ c' > c, ∀ (θ : Angles) (y : UnitSphere), c' < f (t, θ, (y : Space)) := by
  let K : Set (Angles × Space) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ sphere 0 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have hne : K.Nonempty := ⟨((0, 0), (sphereNormalize 0 : Space)),
    ⟨⟨by simp, by simp⟩, (sphereNormalize 0).property⟩⟩
  obtain ⟨⟨θ₀, y₀⟩, h₀, hmin⟩ := hK.exists_isMinOn hne
    (hf.comp (continuous_const.prodMk continuous_id) : Continuous fun q : Angles × Space ↦
      f (t, q)).continuousOn
  have hc : c < f (t, θ₀, y₀) := h θ₀ ⟨y₀, h₀.2⟩
  refine ⟨(c + f (t, θ₀, y₀)) / 2, by linarith, fun θ y ↦ ?_⟩
  obtain ⟨a, b⟩ := θ
  have hp₁ : Periodic (fun a' ↦ f (t, (a', b), (y : Space))) 1 := fun a' ↦ by
    simpa [acousticPhysicalAnglePeriod] using hper 0 (t, (a', b), (y : Space))
  obtain ⟨a', ha', hga⟩ := hp₁.exists_mem_Ico₀ one_pos a
  have hp₂ : Periodic (fun b' ↦ f (t, (a', b'), (y : Space))) 1 := fun b' ↦ by
    have h₁ := hper 1 (t, (a', b'), (y : Space))
    change f (t + 0, (a' + 0, b' + 1), (y : Space) + 0) = _ at h₁
    simpa only [add_zero] using h₁
  obtain ⟨b', hb', hgb⟩ := hp₂.exists_mem_Ico₀ one_pos b
  have hle : f (t, θ₀, y₀) ≤ f (t, (a', b'), (y : Space)) :=
    hmin (show ((a', b'), (y : Space)) ∈ K from
      ⟨⟨Ico_subset_Icc_self ha', Ico_subset_Icc_self hb'⟩, y.property⟩)
  have he : f (t, (a, b), (y : Space)) = f (t, (a', b'), (y : Space)) := hga.trans hgb
  rw [he]
  linarith

namespace TiltedTimeSetup

variable {height : Phys → ℝ} {l s₁ t₀ t₀' t₁ σ₀ σ : ℝ} {z : Slow}

local notation "s" => tiltedLevel height l s₁
local notation "inn" => tiltedTimeInner height l s₁ t₀ t₀'
local notation "τ" => tiltedTime height l s₁ t₀ t₀' t₁ σ₀ σ

theorem time_eq_radius (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : σ ≤ ‖z.2‖) :
    τ z = ‖z.2‖ ^ 2 := by
  have h₁ : σ ^ 2 ≤ outwardFoliationRadius z :=
    pow_le_pow_left₀ (h.σ₀_pos.trans h.σ₀_lt).le hz 2
  rw [tiltedTime, tiltedTimeStep_eq_one h.sq_lt h₁, sub_self, zero_mul, zero_add, one_mul]
  rfl

theorem time_eq_inner (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ ≤ σ₀) :
    τ z = σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (inn z - t₁) := by
  have h₁ : outwardFoliationRadius z ≤ σ₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [tiltedTime, tiltedTimeStep_eq_zero h.sq_lt h₁, sub_zero, one_mul, zero_mul, add_zero]

theorem slope_pos (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) :
    0 < σ₀ ^ 2 / 2 / (3 / 2 - t₁) :=
  div_pos (div_pos (pow_pos h.σ₀_pos 2) two_pos) (sub_pos.2 h.lt₃)

theorem affine_le (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) {x : ℝ} (hx : x ≤ 3 / 2) :
    σ₀ ^ 2 / 2 + σ₀ ^ 2 / 2 / (3 / 2 - t₁) * (x - t₁) ≤ σ₀ ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hx t₁) h.slope_pos.le
  rw [div_mul_cancel₀ _ (sub_pos.2 h.lt₃).ne'] at h₁
  linarith

/-- Theorem 3(i): inside the light cone `τ` is smooth and its differential is a nonnegative
combination of the differentials of the parameter of the tilted graphs and of `‖y‖ ^ 2`. The first
coefficient vanishes outside the ball of radius `σ`, the second one at the points of the ball of
radius `σ₀` whose graph parameter is at least `t₀'`. -/
theorem time_hasFDerivAt (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : ‖z.2‖ < 1) :
    ContDiffAt ℝ ∞ τ z ∧ ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧
      (z ∉ tiltedLevelDomain height l s₁ → c₁ = 0) ∧ (σ ≤ ‖z.2‖ → c₁ = 0) ∧
        (t₀' ≤ s z → ‖z.2‖ ≤ σ₀ → c₂ = 0) ∧
          fderiv ℝ τ z = c₁ • fderiv ℝ s z + c₂ • dq z := by
  obtain ⟨hreg, b₁, b₂, hb₁, hb₂, hb, hbD, hbs, hd⟩ := h.hasFDerivAt_inner hz
  have hq : ContDiff ℝ ∞ (outwardFoliationRadius (E := Angles)) := contDiff_outwardFoliationRadius
  have hq' : HasFDerivAt (outwardFoliationRadius (E := Angles)) (dq z) z :=
    (hq.differentiable (by simp) z).hasFDerivAt
  have hC := (contDiff_tiltedTimeStep (σ₀ ^ 2) (σ ^ 2)).contDiffAt.comp z hq.contDiffAt
  have hC' := (hasDerivAt_tiltedTimeStep (σ₀ ^ 2) (σ ^ 2)
    (outwardFoliationRadius z)).comp_hasFDerivAt z hq'
  set M := σ₀ ^ 2 / 2 / (3 / 2 - t₁) with hM
  have hM0 : 0 < M := h.slope_pos
  have hreg' : ContDiffAt ℝ ∞ τ z :=
    ((contDiffAt_const.sub hC).mul (contDiffAt_const.add
      (contDiffAt_const.mul (hreg.sub contDiffAt_const)))).add (hC.mul hq.contDiffAt)
  set q := outwardFoliationRadius z with hqd
  set X := tiltedTimeStep (σ₀ ^ 2) (σ ^ 2) q with hX
  set X' := deriv (tiltedTimeStep (σ₀ ^ 2) (σ ^ 2)) q with hX'
  have hX0 : 0 ≤ X := tiltedTimeStep_nonneg
  have hX1 : X ≤ 1 := tiltedTimeStep_le_one
  have hg : σ₀ ^ 2 / 2 + M * (inn z - t₁) ≤ σ₀ ^ 2 := h.affine_le (h.inner_le hz)
  have hZ : 0 ≤ X' * (q - (σ₀ ^ 2 / 2 + M * (inn z - t₁))) := by
    rcases le_total q (σ₀ ^ 2) with h₁ | h₁
    · rw [hX', deriv_tiltedTimeStep_eq_zero h.sq_lt h₁, zero_mul]
    · exact mul_nonneg (deriv_tiltedTimeStep_nonneg h.sq_lt) (by linarith)
  have hP₁ : 0 ≤ (1 - X) * M := mul_nonneg (sub_nonneg.2 hX1) hM0.le
  refine ⟨hreg', (1 - X) * M * b₁, (1 - X) * M * b₂ + X +
    X' * (q - (σ₀ ^ 2 / 2 + M * (inn z - t₁))), mul_nonneg hP₁ hb₁,
    add_nonneg (add_nonneg (mul_nonneg hP₁ hb₂) hX0) hZ, ?_, fun hn ↦ by rw [hbD hn, mul_zero],
    fun hσ ↦ ?_, fun hs hσ ↦ ?_, ?_⟩
  · have h₁ : 0 < (1 - X) * M * (b₁ + b₂) + X := by
      rcases hX1.eq_or_lt with h₁ | h₁
      · rw [h₁]
        norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (sub_pos.2 h₁) hM0) hb) hX0
    linarith
  · have h₁ : σ ^ 2 ≤ q := pow_le_pow_left₀ (h.σ₀_pos.trans h.σ₀_lt).le hσ 2
    rw [hX, tiltedTimeStep_eq_one h.sq_lt h₁]
    ring
  · have h₁ : q ≤ σ₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hσ 2
    rw [hbs hs, hX, hX', tiltedTimeStep_eq_zero h.sq_lt h₁, deriv_tiltedTimeStep_eq_zero h.sq_lt h₁]
    ring
  · have hsum := (((hasFDerivAt_const (1 : ℝ) z).sub hC').mul (((hd.sub_const t₁).const_mul
      M).const_add (σ₀ ^ 2 / 2))).add (hC'.mul hq')
    refine (HasFDerivAt.congr_fderiv (f := τ) hsum ?_).fderiv
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (1 - X) * (M * (b₁ * fderiv ℝ s z v + b₂ * dq z v)) +
      (σ₀ ^ 2 / 2 + M * (inn z - t₁)) * (0 - X' * dq z v) + (X * dq z v + q * (X' * dq z v)) =
        (1 - X) * M * b₁ * fderiv ℝ s z v + ((1 - X) * M * b₂ + X +
          X' * (q - (σ₀ ^ 2 / 2 + M * (inn z - t₁)))) * dq z v
    ring

/-- Outside the ball of radius `σ` the time function is `‖y‖ ^ 2`. -/
theorem time_eventuallyEq (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : σ < ‖z.2‖) :
    τ =ᶠ[𝓝 z] outwardFoliationRadius := by
  filter_upwards [continuousAt_const.eventually_lt (continuous_snd.norm).continuousAt hz]
    with x hx
  exact h.time_eq_radius (le_of_lt hx)

theorem contDiff_time (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) : ContDiff ℝ ∞ τ := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge ‖z.2‖ 1 with hz | hz
  · exact (h.time_hasFDerivAt hz).1
  · exact contDiff_outwardFoliationRadius.contDiffAt.congr_of_eventuallyEq
      (h.time_eventuallyEq (h.σ_lt.trans_le hz))

/-- If the height is periodic in the angles, so is the time function. -/
theorem time_periodic (hper : AcousticPhysicalPeriodic height) :
    Periodic τ ((1, 0), 0) ∧ Periodic τ ((0, 1), 0) := by
  obtain ⟨h₁, h₂⟩ := tiltedLevel_periodic (l := l) (s₁ := s₁) hper
  constructor <;> intro z
  · simp only [tiltedTime, tiltedTimeInner, h₁ z, periodic_outwardFoliationRadius (1, 0) z]
  · simp only [tiltedTime, tiltedTimeInner, h₂ z, periodic_outwardFoliationRadius (0, 1) z]

/-- The radial derivative of the time function is positive off the center. -/
theorem time_radial_pos (h : TiltedTimeSetup height l s₁ t₀ t₀' t₁ σ₀ σ) (hz : z.2 ≠ 0) :
    0 < fderiv ℝ τ z (0, z.2) := by
  have hn := norm_pos_iff.2 hz
  have hq : 0 < dq z (0, z.2) := by
    rw [fderiv_outwardFoliationRadius, real_inner_self_eq_norm_sq]
    positivity
  rcases lt_or_ge ‖z.2‖ 1 with h₁ | h₁
  · obtain ⟨-, c₁, c₂, hc₁, hc₂, hc, hcD, -, -, hd⟩ := h.time_hasFDerivAt h₁
    rw [hd]
    change 0 < c₁ * fderiv ℝ s z (0, z.2) + c₂ * dq z (0, z.2)
    by_cases hD : z ∈ tiltedLevelDomain height l s₁
    · have hs := fderiv_tiltedLevel_radial_pos h.smooth h.speed h.l_pos h.start_le hD
      rcases hc₁.eq_or_lt with h₂ | h₂
      · rw [← h₂, zero_add] at hc
        have := mul_pos hc hq
        rw [← h₂]
        linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos h₂ hs) (mul_nonneg hc₂ hq.le)
    · rw [hcD hD, zero_add] at hc
      rw [hcD hD, zero_mul, zero_add]
      exact mul_pos hc hq
  · rwa [(h.time_eventuallyEq (h.σ_lt.trans_le h₁)).fderiv_eq]

end TiltedTimeSetup

end NLW

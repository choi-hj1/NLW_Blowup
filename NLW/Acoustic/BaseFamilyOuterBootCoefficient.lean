module

public import NLW.Angular.OutgoingHighEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time coefficient under the outgoing bootstrap bounds

Section 4.4, after (4.26): the coefficient `A = s + ε² a₁ - w₁ / (R^out (R^out + w₁))` of (4.20) and
its derivative `Aₛ` satisfy, when `R₀` is large and then `ε` is small: `s / 2 ≤ A ≤ 2 s`, `1 / 2 ≤
Aₛ`, and one-sided upper bounds for the defects `s - A` and `Aₛ - 1`. The time-dependent bounds on
`w₁` and `∂ₛ w₁` are used as stated in the bootstrap; a bound uniform in time would not suffice near
`s₀ = ε² R₀`.
-/

public section

namespace NLW

open Filter
open scoped Topology

private theorem boot_quotient_eq {U w : ℝ} (hU : U ≠ 0) (hUw : U + w ≠ 0) :
    w / (U * (U + w)) = U⁻¹ - (U + w)⁻¹ := by
  field_simp
  ring

/-- The derivative of the time coefficient of (4.20), with explicit bounds in terms of the velocity
difference and its evolution derivative. -/
theorem hasDerivAt_boot_time_coefficient {ε t c : ℝ} (hc : 0 ≤ c)
    {a U w : ℝ → ℝ} {a' U' w' : ℝ} (ha : HasDerivAt a a' t) (hU : HasDerivAt U U' t)
    (hw : HasDerivAt w w' t) (hε : 0 ≤ ε) (ha' : |ε * a'| ≤ c) (hU₀ : 3 / 4 ≤ U t)
    (hU₂ : U t ≤ 2) (hU' : |U'| ≤ c) (hw₀ : |w t| ≤ 1 / 4) :
    ∃ As : ℝ, HasDerivAt (fun r ↦ r + ε ^ 2 * a r - w r / (U r * (U r + w r))) As t ∧
      |As - 1| ≤ ε * c + 4 * |w'| + 31 * c * |w t| := by
  have hUw : 1 / 2 ≤ U t + w t := by linarith only [hU₀, (abs_le.mp hw₀).1]
  have hUp : 0 < U t := by linarith only [hU₀]
  have hUwp : 0 < U t + w t := by linarith only [hUw]
  have hder := ((hasDerivAt_id t).fun_add (ha.const_mul (ε ^ 2))).fun_sub
    ((hU.fun_inv hUp.ne').fun_sub ((hU.fun_add hw).fun_inv hUwp.ne'))
  have hnear : ∀ᶠ r in 𝓝 t, U r ≠ 0 ∧ U r + w r ≠ 0 :=
    (hU.continuousAt.eventually_ne hUp.ne').and
      ((hU.continuousAt.add hw.continuousAt).eventually_ne hUwp.ne')
  refine ⟨_, hder.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hnear] with r hr
    rw [boot_quotient_eq hr.1 hr.2]
    rfl
  · have e : 1 + ε ^ 2 * a' - (-U' / U t ^ 2 - -(U' + w') / (U t + w t) ^ 2) - 1 =
        ε * (ε * a') + -(w' / (U t + w t) ^ 2) +
          U' * w t * (2 * U t + w t) / (U t ^ 2 * (U t + w t) ^ 2) := by
      field_simp
      ring
    rw [e]
    have d₁ : 1 / 4 ≤ (U t + w t) ^ 2 := by nlinarith only [hUw]
    have d₂ : 9 / 16 ≤ U t ^ 2 := by nlinarith only [hU₀]
    have b₁ : |ε * (ε * a')| ≤ ε * c := by
      rw [abs_mul, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left ha' hε
    have b₂ : |-(w' / (U t + w t) ^ 2)| ≤ 4 * |w'| := by
      rw [abs_neg, abs_div, abs_of_pos (pow_pos hUwp 2), div_le_iff₀ (pow_pos hUwp 2)]
      have := mul_le_mul_of_nonneg_left d₁ (abs_nonneg w')
      linarith only [this]
    have b₃ : |U' * w t * (2 * U t + w t) / (U t ^ 2 * (U t + w t) ^ 2)| ≤ 31 * c * |w t| := by
      have hden : 9 / 64 ≤ U t ^ 2 * (U t + w t) ^ 2 := by
        have := mul_le_mul d₂ d₁ (by norm_num) (sq_nonneg (U t))
        linarith only [this]
      have hnum : |2 * U t + w t| ≤ 17 / 4 := by
        rw [abs_of_nonneg (by linarith only [hUp, hUwp])]
        linarith only [hU₂, (abs_le.mp hw₀).2]
      have hdenp : 0 < U t ^ 2 * (U t + w t) ^ 2 := by linarith only [hden]
      rw [abs_div, abs_of_pos hdenp, div_le_iff₀ hdenp, abs_mul, abs_mul]
      have hcw : 0 ≤ c * |w t| := mul_nonneg hc (abs_nonneg _)
      calc
        _ ≤ c * |w t| * (17 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU' (abs_nonneg _)) hnum (abs_nonneg _) hcw
        _ ≤ 31 * c * |w t| * (9 / 64) := by linarith only [hcw]
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by linarith only [hcw])
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b₁ b₂)) b₃)

/-- Section 4.4, after (4.26): for `R₀` large and then `ε` small, the bootstrap bounds on `w₁` and
`∂ₛ w₁` give a derivative `Aₛ` of `A` with `t / 2 ≤ A t ≤ 2 t`, `1 / 2 ≤ Aₛ`, and the one-sided
defect bounds `t - A t ≤ Q (ε² + M ε² L)` and `Aₛ - 1 ≤ Q (ε + M ε L / √t + M ε² L)`, where `M = R₀
^ (1 / 8)` and `L = (1 + log (t / (ε² R₀))) ^ N`. No two-sided defect bound is stated. The threshold
for `R₀` and the constants depend only on `N`, `B`, `c`, not on `ε`. -/
theorem exists_boot_time_coefficient_bounds (N : ℕ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ t : ℝ}, 0 < ε → ε ≤ ε₁ →
      Rmin ≤ R₀ → ε ^ 2 * R₀ ≤ t → t ≤ 3 / 2 →
      ∀ {a U w : ℝ → ℝ} {a' U' w' : ℝ}, HasDerivAt a a' t → HasDerivAt U U' t →
      HasDerivAt w w' t → |a t| ≤ c → |ε * a'| ≤ c → 3 / 4 ≤ U t → U t ≤ 2 → |U'| ≤ c →
      let L := (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N
      let M := R₀ ^ (1 / 8 : ℝ)
      |w t| ≤ B * (M * ε ^ 2 * L) → |w'| ≤ B * (M * ε * L / √t) →
      let A := fun r ↦ r + ε ^ 2 * a r - w r / (U r * (U r + w r))
      ∃ As : ℝ, HasDerivAt A As t ∧ t / 2 ≤ A t ∧ A t ≤ 2 * t ∧ 1 / 2 ≤ As ∧
        t - A t ≤ Q * (ε ^ 2 + M * ε ^ 2 * L) ∧
        As - 1 ≤ Q * (ε + M * ε * L / √t + M * ε ^ 2 * L) := by
  let k := Real.exp (1 / 2) * 2 ^ N * (N.factorial : ℝ)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let δ := 1 / (512 * (B + 1) * (c + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlim : Tendsto (fun R : ℝ ↦ k * R ^ (-(3 / 8) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).const_mul k
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨c + 4 * B + 31 * c * B + 3 * B, by positivity, max (8 * (c + 1)) R₁, ?_,
    1 / (8 * (c + 1)), by positivity, ?_⟩
  · exact le_max_of_le_left (by linarith only [hc])
  intro ε R₀ t hε hε₁ hR ht ht' a U w a' U' w' ha hU hw ha₀ ha' hU₀ hU₂ hU' L M hw₀ hw' A
  have hR₈ : 8 * (c + 1) ≤ R₀ := (le_max_left _ _).trans hR
  have hRp : 0 < R₀ := by linarith only [hR₈, hc]
  have hR₁' : 1 ≤ R₀ := by linarith only [hR₈, hc]
  have hs₀ : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRp
  have htp : 0 < t := hs₀.trans_le ht
  have hst := Real.sqrt_pos.2 htp
  have hst2 := Real.sq_sqrt htp.le
  have hst₂ : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  have hL : 0 ≤ L := by
    have := Real.log_nonneg ((one_le_div hs₀).mpr ht)
    dsimp only [L]
    positivity
  have hM : 0 ≤ M := Real.rpow_nonneg hRp.le _
  have hε₂ : ε * (8 * (c + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε₁
  have hε₃ : ε ≤ 1 := by nlinarith only [hε₂, hε, mul_nonneg hε.le hc]
  let x := M * ε * L / √t
  have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
  -- The logarithmic loss is absorbed by the decay of `ε / √s`.
  have hx : x ≤ δ := by
    have h := mul_le_mul_of_nonneg_left (outgoing_high_bootstrap_log_bound N hε hRp rfl ht) hM
    have e₁ : M * (k / √R₀) = k * R₀ ^ (-(3 / 8) : ℝ) := by
      have : M / √R₀ = R₀ ^ (-(3 / 8) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hRp]
        norm_num
      rw [← this]
      ring
    calc
      x = M * (ε * L / √t) := by dsimp only [x]; ring
      _ ≤ M * (k / √R₀) := h
      _ = k * R₀ ^ (-(3 / 8) : ℝ) := e₁
      _ ≤ δ := (hR₁ R₀ ((le_max_right _ _).trans hR)).le
  have hδB : (B * (c + 1)) * δ ≤ 1 / 512 := by
    dsimp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hB, hc]
  have hBx : B * x * (c + 1) ≤ 1 / 512 := by
    have h := mul_le_mul_of_nonneg_left hx (mul_nonneg hB (by linarith only [hc] : 0 ≤ c + 1))
    linarith only [h, hδB]
  have hBx₀ : 0 ≤ B * x := mul_nonneg hB hx₀
  have hBxc : 0 ≤ B * x * c := mul_nonneg hBx₀ hc
  have hyx : M * ε ^ 2 * L = x * (ε * √t) := by
    dsimp only [x]
    field_simp
  have hεt : ε ≤ √t := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ ht)
    exact le_mul_of_one_le_right (sq_nonneg ε) hR₁'
  have hyt : M * ε ^ 2 * L ≤ x * t := by
    rw [hyx]
    refine mul_le_mul_of_nonneg_left ?_ hx₀
    have h := mul_le_mul_of_nonneg_right hεt hst.le
    linarith only [h, hst2]
  have hy₂ : M * ε ^ 2 * L ≤ 2 * x := by
    rw [hyx]
    have h := mul_le_mul hε₃ hst₂ hst.le zero_le_one
    have h' := mul_le_mul_of_nonneg_left h hx₀
    linarith only [h']
  have hwx : |w t| ≤ 2 * (B * x) := by
    have := mul_le_mul_of_nonneg_left hy₂ hB
    linarith only [hw₀, this]
  have hwt : |w t| ≤ B * x * t := by
    have := mul_le_mul_of_nonneg_left hyt hB
    linarith only [hw₀, this]
  have hw₄ : |w t| ≤ 1 / 4 := by linarith only [hwx, hBx, hBxc]
  obtain ⟨As, hAs, hAs'⟩ := hasDerivAt_boot_time_coefficient hc ha hU hw hε.le ha' hU₀ hU₂ hU' hw₄
  have hden : 3 / 8 ≤ U t * (U t + w t) := by
    have h₂ : 1 / 2 ≤ U t + w t := by linarith only [hU₀, (abs_le.mp hw₄).1]
    have := mul_le_mul hU₀ h₂ (by norm_num) (by linarith only [hU₀])
    linarith only [this]
  have hdenp : 0 < U t * (U t + w t) := by linarith only [hden]
  have hquot : |w t / (U t * (U t + w t))| ≤ 3 * |w t| := by
    rw [abs_div, abs_of_pos hdenp, div_le_iff₀ hdenp]
    have := mul_le_mul_of_nonneg_left hden (abs_nonneg (w t))
    linarith only [this, abs_nonneg (w t)]
  have hεa : |ε ^ 2 * a t| ≤ ε ^ 2 * c := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left ha₀ (sq_nonneg ε)
  have hεc : ε ^ 2 * c ≤ t / 8 := by
    have h := mul_le_mul_of_nonneg_left hR₈ (sq_nonneg ε)
    linarith only [h, ht, sq_nonneg ε]
  have hBxt : B * x * t ≤ 1 / 512 * t :=
    mul_le_mul_of_nonneg_right (by linarith only [hBx, hBxc]) htp.le
  have hA : A t = t + ε ^ 2 * a t - w t / (U t * (U t + w t)) := rfl
  have q₁ := abs_le.mp hquot
  have q₂ := abs_le.mp hεa
  have q₃ := abs_le.mp hAs'
  have hcw : 31 * c * |w t| ≤ 62 * (B * x * c) := by
    have := mul_le_mul_of_nonneg_left hwx (by positivity : 0 ≤ 31 * c)
    linarith only [this]
  have hw'' : |w'| ≤ B * x := hw'
  have hy₀ : 0 ≤ M * ε ^ 2 * L := by positivity
  have hεc₀ : 0 ≤ ε * c := mul_nonneg hε.le hc
  refine ⟨As, hAs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; linarith only [q₁.2, q₂.1, hεc, hwt, hBxt, htp]
  · rw [hA]; linarith only [q₁.1, q₂.2, hεc, hwt, hBxt, htp]
  · linarith only [q₃.1, hw'', hcw, hBx, hBx₀, hBxc, hε₂, hε]
  · rw [hA]
    have h₁ : 0 ≤ (4 * B + 31 * c * B + 3 * B) * ε ^ 2 := by positivity
    have h₂ : 0 ≤ (c + 4 * B + 31 * c * B) * (M * ε ^ 2 * L) := by positivity
    linarith only [q₁.2, q₂.1, hw₀, h₁, h₂]
  · have h₁ : 0 ≤ (4 * B + 31 * c * B + 3 * B) * ε := by positivity
    have h₂ : 0 ≤ (c + 31 * c * B + 3 * B) * x := by positivity
    have h₃ : 0 ≤ (c + 4 * B + 3 * B) * (M * ε ^ 2 * L) := by positivity
    have h₄ := mul_le_mul_of_nonneg_left hw₀ (by positivity : 0 ≤ 31 * c)
    change As - 1 ≤ (c + 4 * B + 31 * c * B + 3 * B) * (ε + x + M * ε ^ 2 * L)
    linarith only [q₃.2, hw'', h₁, h₂, h₃, h₄]

end NLW

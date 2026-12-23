module

public import NLW.Scalar.JoinSymbol
public import NLW.Scalar.ShiftWeight

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frequency differences of the logarithmic join

The comparison of Japanese brackets gives the logarithmic gain in the near-frequency part of the
joining commutator, in the proof of Lemma 9.7.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Topology

local notation "H" => sourceScheduleScale
local notation "L" => fun h δ a ↦ Real.log (H h δ a)⁻¹

/-- The difference of Japanese brackets is bounded by the frequency shift. -/
theorem abs_japaneseBracket_sub_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    |japaneseBracket x - japaneseBracket y| ≤ ‖x - y‖ := by
  simpa only [add_sub_cancel] using abs_japaneseBracket_add_sub_le y (x - y)

/-- A shift of at most half the input bracket keeps the output bracket
between one half and twice the input bracket. -/
theorem japaneseBracket_comparable_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {x y : E} (hxy : ‖x - y‖ ≤ japaneseBracket y / 2) :
    japaneseBracket y / 2 ≤ japaneseBracket x ∧
      japaneseBracket x ≤ 2 * japaneseBracket y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_japaneseBracket_sub_le x y).trans hxy)
  exact ⟨by linarith only [hlo], by linarith only [hhi, japaneseBracket_pos y]⟩

/-- The logarithm of the Japanese bracket has a relative difference bound when
the first bracket is at least half the second. -/
theorem abs_log_japaneseBracket_sub_le {E : Type*} [NormedAddCommGroup E] {x y : E}
    (hxy : japaneseBracket y / 2 ≤ japaneseBracket x) :
    |Real.log (japaneseBracket x) - Real.log (japaneseBracket y)| ≤
      2 * ‖x - y‖ / japaneseBracket y := by
  let r := japaneseBracket y / 2
  have hr : 0 < r := div_pos (japaneseBracket_pos y) (by norm_num)
  have hy : japaneseBracket y ∈ Ici r :=
    div_le_self (japaneseBracket_pos y).le (by norm_num)
  have hdiff : ∀ t ∈ Ici r, DifferentiableAt ℝ Real.log t :=
    fun t ht ↦ (Real.hasDerivAt_log (hr.trans_le ht).ne').differentiableAt
  have hbound : ∀ t ∈ Ici r, ‖deriv Real.log t‖ ≤ r⁻¹ := by
    intro t ht
    rw [(Real.hasDerivAt_log (hr.trans_le ht).ne').deriv, Real.norm_of_nonneg
      (inv_nonneg.mpr (hr.trans_le ht).le)]
    exact inv_anti₀ hr ht
  have hm := (convex_Ici r).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy hxy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  calc
    _ ≤ r⁻¹ * |japaneseBracket x - japaneseBracket y| := hm
    _ ≤ r⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (abs_japaneseBracket_sub_le x y) (inv_nonneg.mpr hr.le)
    _ = _ := by dsimp only [r]; rw [inv_div]; ring

private theorem exists_abs_sub_le_of_contDiff_of_flat {p : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hleft : ∀ s < 0, p s = c₀)
    (hright : ∀ s > 1, p s = c₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, |p s - p t| ≤ M * |s - t| := by
  have hd : Continuous (deriv p) := (contDiff_infty_iff_deriv.mp hp).2.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hbound (s : ℝ) : ‖deriv p s‖ ≤ M := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact hM s hs
    · have he : ∃ c : ℝ, p =ᶠ[𝓝 s] (fun _ ↦ c) := by
        rcases lt_or_ge s 0 with hl | hl
        · exact ⟨c₀, (gt_mem_nhds hl).mono fun _ ht ↦ hleft _ ht⟩
        · have hu : 1 < s := lt_of_not_ge (fun hs' ↦ hs ⟨hl, hs'⟩)
          exact ⟨c₁, (lt_mem_nhds hu).mono fun _ ht ↦ hright _ ht⟩
      obtain ⟨c, hc⟩ := he
      rw [hc.deriv_eq, deriv_const, norm_zero]
      exact hM0
  refine ⟨M, hM0, fun s t ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hp.differentiable (by simp) u) (fun u _ ↦ hbound u)
      (mem_univ t) (mem_univ s)

private theorem exists_log_profile_difference_bound {p : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hleft : ∀ s < 0, p s = c₀) (hright : ∀ s > 1, p s = c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, 0 < l → ∀ {ξ ξ' : Space},
      japaneseBracket ξ' / 2 ≤ japaneseBracket ξ →
      |p (Real.log (japaneseBracket ξ) / l - 4) -
        p (Real.log (japaneseBracket ξ') / l - 4)| ≤
          C * ‖ξ - ξ'‖ / (l * japaneseBracket ξ') := by
  obtain ⟨M, hM, hdiff⟩ := exists_abs_sub_le_of_contDiff_of_flat hp hleft hright
  refine ⟨2 * M, mul_nonneg (by norm_num) hM, fun {l} hl {ξ ξ'} hξ ↦ ?_⟩
  refine (hdiff _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hl]
  calc
    _ ≤ M * ((2 * ‖ξ - ξ'‖ / japaneseBracket ξ') / l) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_log_japaneseBracket_sub_le hξ) hl.le) hM
    _ = _ := by ring

/-- The difference bound for the actual joining symbol in the proof of Lemma 9.7. The constant is
uniform in both schedule parameters and time. Only the lower bracket ratio bound is needed for the
estimate. -/
theorem exists_joinSymbol_log_lipschitz_of_bracket_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ a : ℝ}, 0 < L h δ a → ∀ {ξ ξ' : Space},
      japaneseBracket ξ' / 2 ≤ japaneseBracket ξ →
      |joinSymbol h δ (a, ξ) - joinSymbol h δ (a, ξ')| ≤
        C * ‖ξ - ξ'‖ / (L h δ a * japaneseBracket ξ') := by
  obtain ⟨C, hC, hdiff⟩ := exists_log_profile_difference_bound contDiff_joinCutoff
    (fun _ hs ↦ joinCutoff_eq_one hs.le)
    (fun _ hs ↦ joinCutoff_eq_zero hs.le)
  exact ⟨C, hC, fun {_ _ _} hL {_ _} hξ ↦ hdiff hL hξ⟩

/-- The difference bound in the proof of Lemma 9.7 on shifts of at most half the input bracket.
-/
theorem exists_joinSymbol_log_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ a : ℝ}, 0 < L h δ a → ∀ {ξ ξ' : Space},
      ‖ξ - ξ'‖ ≤ japaneseBracket ξ' / 2 →
      |joinSymbol h δ (a, ξ) - joinSymbol h δ (a, ξ')| ≤
        C * ‖ξ - ξ'‖ / (L h δ a * japaneseBracket ξ') := by
  obtain ⟨C, hC, hdiff⟩ := exists_joinSymbol_log_lipschitz_of_bracket_le
  exact ⟨C, hC, fun {_ _ _} hL {_ _} hnear ↦
    hdiff hL (japaneseBracket_comparable_of_norm_sub_le hnear).1⟩

private theorem joinSymbol_eq_of_bracket_outside {h δ a : ℝ} (hh : 0 < h)
    (hL : 0 < L h δ a) {ξ ξ' : Space}
    (hlo : japaneseBracket ξ' / 2 ≤ japaneseBracket ξ)
    (hhi : japaneseBracket ξ ≤ 2 * japaneseBracket ξ')
    (hout : japaneseBracket ξ ≤ (H h δ a ^ 4)⁻¹ / 2 ∨
      2 * (H h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ) :
    joinSymbol h δ (a, ξ) = joinSymbol h δ (a, ξ') := by
  rcases hout with hout | hout
  · have hξ' : japaneseBracket ξ' ≤ (H h δ a ^ 4)⁻¹ := by linarith only [hlo, hout]
    have hξ : japaneseBracket ξ ≤ (H h δ a ^ 4)⁻¹ := by
      linarith only [hout, japaneseBracket_pos ξ]
    rw [joinSymbol_eq_one hh (x := (a, ξ)) hL hξ,
      joinSymbol_eq_one hh (x := (a, ξ')) hL hξ']
  · have hξ' : (H h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ' := by linarith only [hhi, hout]
    have hξ : (H h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ := by
      linarith only [hout, japaneseBracket_pos ξ]
    rw [joinSymbol_eq_zero hh (x := (a, ξ)) hL hξ,
      joinSymbol_eq_zero hh (x := (a, ξ')) hL hξ']

/-- For comparable brackets, the joining-symbol difference vanishes if either
frequency lies at or beyond the endpoints of the enlarged transition band. -/
theorem joinSymbol_sub_eq_zero_of_bracket_outside {h δ a : ℝ} (hh : 0 < h)
    (hL : 0 < L h δ a) {ξ ξ' : Space}
    (hlo : japaneseBracket ξ' / 2 ≤ japaneseBracket ξ)
    (hhi : japaneseBracket ξ ≤ 2 * japaneseBracket ξ')
    (hout : (japaneseBracket ξ ≤ (H h δ a ^ 4)⁻¹ / 2 ∨
      2 * (H h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ) ∨
      (japaneseBracket ξ' ≤ (H h δ a ^ 4)⁻¹ / 2 ∨
      2 * (H h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ')) :
    joinSymbol h δ (a, ξ) - joinSymbol h δ (a, ξ') = 0 := by
  apply sub_eq_zero.mpr
  rcases hout with hout | hout
  · exact joinSymbol_eq_of_bracket_outside hh hL hlo hhi hout
  · exact (joinSymbol_eq_of_bracket_outside hh hL
      (by linarith only [hhi]) (by linarith only [hlo]) hout).symm

/-- For comparable brackets, a nonzero joining-symbol difference puts both
frequencies in the enlarged transition band. -/
theorem bracket_mem_enlarged_transition_of_joinSymbol_ne {h δ a : ℝ} (hh : 0 < h)
    (hL : 0 < L h δ a) {ξ ξ' : Space}
    (hlo : japaneseBracket ξ' / 2 ≤ japaneseBracket ξ)
    (hhi : japaneseBracket ξ ≤ 2 * japaneseBracket ξ')
    (hne : joinSymbol h δ (a, ξ) ≠ joinSymbol h δ (a, ξ')) :
    japaneseBracket ξ ∈ Ioo ((H h δ a ^ 4)⁻¹ / 2) (2 * (H h δ a ^ 5)⁻¹) ∧
      japaneseBracket ξ' ∈ Ioo ((H h δ a ^ 4)⁻¹ / 2) (2 * (H h δ a ^ 5)⁻¹) := by
  have hin := fun hout ↦ hne (sub_eq_zero.mp
    (joinSymbol_sub_eq_zero_of_bracket_outside hh hL hlo hhi hout))
  exact ⟨⟨lt_of_not_ge (fun hx ↦ hin (Or.inl (Or.inl hx))),
      lt_of_not_ge (fun hx ↦ hin (Or.inl (Or.inr hx)))⟩,
    ⟨lt_of_not_ge (fun hx ↦ hin (Or.inr (Or.inl hx))),
      lt_of_not_ge (fun hx ↦ hin (Or.inr (Or.inr hx)))⟩⟩
private noncomputable def joinTimeProfile (s : ℝ) : ℝ :=
  -(s + 4) * deriv joinCutoff s

private noncomputable def joinSecondTimeProfile (s : ℝ) : ℝ :=
  (s + 4) ^ 2 * deriv (deriv joinCutoff) s + 2 * (s + 4) * deriv joinCutoff s

private theorem join_time_profiles_zero {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    joinTimeProfile s = 0 ∧ joinSecondTimeProfile s = 0 := by
  have hflat : ∃ c : ℝ, joinCutoff =ᶠ[𝓝 s] fun _ ↦ c := by
    rcases hs with hs | hs
    · exact ⟨1, (gt_mem_nhds hs).mono fun _ ht ↦ joinCutoff_eq_one ht.le⟩
    · exact ⟨0, (lt_mem_nhds hs).mono fun _ ht ↦ joinCutoff_eq_zero ht.le⟩
  obtain ⟨c, hc⟩ := hflat
  have hd := hc.deriv_eq.trans (deriv_const s c)
  have hdd : deriv (deriv joinCutoff) s = 0 :=
    hc.deriv.deriv_eq.trans (by rw [deriv_const', deriv_const])
  simp only [joinTimeProfile, joinSecondTimeProfile, hd, hdd, mul_zero, add_zero, and_self]

private theorem joinSymbol_time_eq_profiles {h δ a : ℝ} (hh : 0 < h)
    (hl : L h δ a ≠ 0) (ξ : Space) :
    joinSymbolDt h δ (a, ξ) =
      δ / L h δ a * joinTimeProfile (Real.log (japaneseBracket ξ) / L h δ a - 4) ∧
    joinSymbolDtt h δ (a, ξ) =
      (δ / L h δ a) ^ 2 *
        joinSecondTimeProfile (Real.log (japaneseBracket ξ) / L h δ a - 4) := by
  rw [joinSymbolDt_eq hh (x := (a, ξ)) hl, joinSymbolDtt_eq hh (x := (a, ξ)) hl]
  simp only [joinTimeProfile, joinSecondTimeProfile, sub_add_cancel]
  generalize Real.log (japaneseBracket ξ) = u
  generalize L h δ a = l at hl ⊢
  constructor <;> field_simp

/-- The first and second actual time derivatives satisfy the same relative
frequency difference estimate, with additional factors |δ / L| and
(δ / L)^2, respectively. One constant works for both derivatives. -/
theorem exists_joinSymbol_time_derivatives_log_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ a : ℝ}, 0 < h → 0 < L h δ a → ∀ {ξ ξ' : Space},
      japaneseBracket ξ' / 2 ≤ japaneseBracket ξ →
      |joinSymbolDt h δ (a, ξ) - joinSymbolDt h δ (a, ξ')| ≤
        |δ / L h δ a| * (C * ‖ξ - ξ'‖ / (L h δ a * japaneseBracket ξ')) ∧
      |joinSymbolDtt h δ (a, ξ) - joinSymbolDtt h δ (a, ξ')| ≤
        (δ / L h δ a) ^ 2 * (C * ‖ξ - ξ'‖ / (L h δ a * japaneseBracket ξ')) := by
  have hd := (contDiff_infty_iff_deriv.mp contDiff_joinCutoff).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have ha : ContDiff ℝ ∞ (fun s : ℝ ↦ s + 4) := contDiff_id.add contDiff_const
  have h₁ : ContDiff ℝ ∞ joinTimeProfile := ha.neg.mul hd
  have h₂ : ContDiff ℝ ∞ joinSecondTimeProfile :=
    (ha.pow 2 |>.mul hdd).add ((contDiff_const.mul ha).mul hd)
  obtain ⟨C₁, hC₁, hdiff₁⟩ := exists_log_profile_difference_bound h₁
    (fun _ hs ↦ (join_time_profiles_zero (Or.inl hs)).1)
    (fun _ hs ↦ (join_time_profiles_zero (Or.inr hs)).1)
  obtain ⟨C₂, _, hdiff₂⟩ := exists_log_profile_difference_bound h₂
    (fun _ hs ↦ (join_time_profiles_zero (Or.inl hs)).2)
    (fun _ hs ↦ (join_time_profiles_zero (Or.inr hs)).2)
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun {h δ a} hh hL {ξ ξ'} hξ ↦ ?_⟩
  obtain ⟨hdt, hdtt⟩ := joinSymbol_time_eq_profiles hh hL.ne' ξ
  obtain ⟨hdt', hdtt'⟩ := joinSymbol_time_eq_profiles hh hL.ne' ξ'
  rw [hdt, hdt', hdtt, hdtt', ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_pow, sq_abs]
  have hw : 0 ≤ L h δ a * japaneseBracket ξ' := mul_nonneg hL.le (japaneseBracket_pos ξ').le
  refine ⟨mul_le_mul_of_nonneg_left ((hdiff₁ hL hξ).trans ?_) (abs_nonneg _),
    mul_le_mul_of_nonneg_left ((hdiff₂ hL hξ).trans ?_) (sq_nonneg _)⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hw
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hw

end NLW

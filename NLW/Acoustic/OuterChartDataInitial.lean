module

public import NLW.Acoustic.OuterChartDataLayer
public import NLW.Acoustic.OuterChartDataBridge

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial velocity on the outgoing chart

(4.16) and (4.24): the velocity bounds at `s₀ = ε² R₀`. Assume that `v` is `O(ε³)` in all words and
that `m` is `ε² (r - R̂₀(r) + β)` up to `O(ε³)` with its derivatives ((4.16)), with `T ε R₀ ≤ 1`.
Then the words of `v + m` are at most `C ε² (1 + log R₀)`, and at most `C ε² / R₀` if they contain
`ε² ∂ₛ`. The gradient bounds are in `OuterChartDataGradient`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

section Words

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : α → E}

/-- The product rule for bounds at one point. -/
theorem abs_outerChartWord_mul_le {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} {z : E} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∀ w : List α, w.length ≤ n → |outerChartWord δ w f z| ≤ A)
    (hgB : ∀ w : List α, w.length ≤ n → |outerChartWord δ w g z| ≤ B)
    {w : List α} (hw : w.length ≤ n) :
    |outerChartWord δ w (fun p ↦ f p * g p) z| ≤ 2 ^ n * (A * B) := by
  rw [outerChartWord_mul hf hg]
  have h₁ : |f z * outerChartWord δ w g z| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (hfA [] (Nat.zero_le n)) (hgB w hw) (abs_nonneg _) hA
  have h₂ := abs_list_sum_le (outerChartSplits w) (C := A * B)
    (g := fun q ↦ outerChartWord δ q.1 f z * outerChartWord δ q.2 g z) fun q hq ↦ by
    have hl := (outerChartSplits_perm hq).1.length_eq
    rw [List.length_append] at hl
    rw [abs_mul]
    exact mul_le_mul (hfA _ (by omega)) (hgB _ (by omega)) (abs_nonneg _) hA
  have h₃ : ((outerChartSplits w).length : ℝ) + 1 ≤ 2 ^ n := by
    rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two hw
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hA hB)
  refine (abs_add_le _ _).trans ?_
  linarith only [h₁, h₂, h₄]

end Words

/-- The words in `ε² ∂ₛ` are the words in `∂_r` for `s = ε² r`. -/
theorem outerChartWord_radius (ε : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List (Option BootLetter)) (q : OuterChartPoint) :
    outerChartWord (outerChartLetter 1) w (fun q ↦ f (ε ^ 2 * q.1, q.2)) q =
      outerChartWord (outerChartLetter ε) w f (ε ^ 2 * q.1, q.2) := by
  let L : OuterChartPoint →L[ℝ] OuterChartPoint :=
    (ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
  have h := inwardTraceWord_comp (w.map (outerChartLetter 1))
    (g := fun q : OuterChartPoint ↦ (ε ^ 2 * q.1, q.2)) (L := L) (fun p ↦ L.hasFDerivAt) hf
  have hl : (fun a ↦ L (outerChartLetter 1 a)) = outerChartLetter ε := by
    funext a
    rcases a with _ | j
    · change (ε ^ 2 * 1 ^ 2, (0 : InwardTraceParameters)) = (ε ^ 2, 0)
      rw [one_pow, mul_one]
    · change (ε ^ 2 * 0, outerChartDirection j) = ((0 : ℝ), outerChartDirection j)
      rw [mul_zero]
  unfold outerChartWord
  change inwardTraceWord _ (f ∘ fun q : OuterChartPoint ↦ (ε ^ 2 * q.1, q.2)) q = _
  rw [h, List.map_map, Function.comp_apply]
  exact congrArg (fun δ ↦ inwardTraceWord (w.map δ) f (ε ^ 2 * q.1, q.2)) hl

/-- Words of spatial letters are taken on the slice. -/
theorem outerChartWord_slice (ε : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : List BootLetter) (s : ℝ) (x : InwardTraceParameters) :
    outerChartWord (outerChartLetter ε) (u.map some) f (s, x) =
      outerChartWord outerChartDirection u (fun y ↦ f (s, y)) x := by
  have h := outerChartWord_mixed hf u 0 s x
  simp only [List.replicate_zero, List.append_nil, iteratedDeriv_zero] at h
  rw [← h]
  unfold outerChartWord
  simp only [List.map_map]
  rfl

theorem norm_outerChartLetter_one_le (a : Option BootLetter) : ‖outerChartLetter 1 a‖ ≤ 8 := by
  rcases a with _ | j
  · change ‖((1 : ℝ) ^ 2, (0 : InwardTraceParameters))‖ ≤ 8
    rw [Prod.norm_def, one_pow, norm_one, norm_zero]
    norm_num
  · change ‖((0 : ℝ), outerChartDirection j)‖ ≤ 8
    rw [Prod.norm_def, norm_zero]
    exact max_le (by norm_num) (norm_outerChartDirection_le j)

/-- Section 4.4, the first and third bounds of (4.24). The difference `v` between the solution and
the layer is assumed `O(ε³)` in all words, and the difference `m` between the layer and the outgoing
profile satisfies (4.16) with its derivatives. The constant `C` does not depend on `R₀`, on `ε`, or
on the constant `T` in the errors. -/
theorem exists_outer_initial_velocity (n : ℕ) {Γmax D : ℝ} (hmax : 0 < Γmax) (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ {Γ C₂ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) →
      ContDiff ℝ ∞ C₂ → ∀ {x : InwardTraceParameters}, Γ x ≤ Γmax →
      (∀ i, 1 ≤ i → i ≤ n + 1 → ‖iteratedFDeriv ℝ i Γ x‖ ≤ D ^ i) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i C₂ x‖ ≤ D) →
      ∀ {ε R₀ T : ℝ}, 0 < ε → 1 ≤ R₀ → 0 ≤ T → T * ε * R₀ ≤ 1 →
      ∀ {v m : OuterChartPoint → ℝ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ m →
      (∀ w : List (Option BootLetter), w.length ≤ n →
        |outerChartWord (outerChartLetter ε) w v (ε ^ 2 * R₀, x)| ≤ T * ε ^ 3) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun q : OuterChartPoint ↦ m (ε ^ 2 * q.1, q.2) -
        ε ^ 2 * (outerLayerDefect Γ q + C₂ q.2)) (R₀, x)‖ ≤ T * ε ^ 3) →
      ∀ w : List (Option BootLetter), w.length ≤ n →
      (none ∈ w → |outerChartWord (outerChartLetter ε) w (fun z ↦ v z + m z)
        (ε ^ 2 * R₀, x)| ≤ C * (ε ^ 2 / R₀)) ∧
      |outerChartWord (outerChartLetter ε) w (fun z ↦ v z + m z) (ε ^ 2 * R₀, x)| ≤
        C * (ε ^ 2 * (1 + Real.log R₀)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_outerLayerDefect_word_le n hmax hD
  refine ⟨1 + 8 ^ n + C + D * 8 ^ n, by positivity, fun {Γ C₂} hΓ hpos hC₂ {x} hx hΓj hCj
    {ε R₀ T} hε hR hT hsmall {v m} hv hm hvb hmb w hw ↦ ?_⟩
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hlog : 0 ≤ Real.log R₀ := Real.log_nonneg hR
  have hs := contDiff_outerLayerDefect hΓ hpos
  have hC₂s : ContDiff ℝ ∞ fun q : OuterChartPoint ↦ C₂ q.2 := hC₂.comp contDiff_snd
  have hrad : ContDiff ℝ ∞ fun q : OuterChartPoint ↦ (ε ^ 2 * q.1, q.2) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  set e : OuterChartPoint → ℝ := fun q ↦ m (ε ^ 2 * q.1, q.2) -
    ε ^ 2 * (outerLayerDefect Γ q + C₂ q.2)
  have he : ContDiff ℝ ∞ e := (hm.comp hrad).sub (contDiff_const.mul (hs.add hC₂s))
  have hsplit : outerChartWord (outerChartLetter ε) w (fun z ↦ v z + m z) (ε ^ 2 * R₀, x) =
      outerChartWord (outerChartLetter ε) w v (ε ^ 2 * R₀, x) +
        (outerChartWord (outerChartLetter 1) w e (R₀, x) +
          ε ^ 2 * (outerChartWord (outerChartLetter 1) w (outerLayerDefect Γ) (R₀, x) +
            outerChartWord (outerChartLetter 1) w (fun q ↦ C₂ q.2) (R₀, x))) := by
    have hme : (fun q : OuterChartPoint ↦ m (ε ^ 2 * q.1, q.2)) =
        fun q ↦ e q + ε ^ 2 * (outerLayerDefect Γ q + C₂ q.2) := by
      funext q
      simp only [e]
      ring
    have h := outerChartWord_radius ε hm w (R₀, x)
    rw [hme, outerChartWord_add he (contDiff_const.mul (hs.add hC₂s)),
      outerChartWord_const_mul _ (hs.add hC₂s), outerChartWord_add hs hC₂s] at h
    rw [outerChartWord_add hv hm]
    exact congrArg (_ + ·) h.symm
  have hbase : T * ε ^ 3 ≤ ε ^ 2 / R₀ := by
    rw [le_div_iff₀ hR₀]
    calc
      _ = ε ^ 2 * (T * ε * R₀) := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg ε)
      _ = _ := mul_one _
  have h8 {k : ℕ} (hk : k ≤ n) : (8 : ℝ) ^ k ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have h₁ := (hvb w hw).trans hbase
  have h₂ : |outerChartWord (outerChartLetter 1) w e (R₀, x)| ≤ ε ^ 2 / R₀ * 8 ^ n := by
    refine (abs_outerChartWord_le_iteratedFDeriv he w norm_outerChartLetter_one_le _).trans ?_
    exact mul_le_mul ((hmb _ hw).trans hbase) (h8 hw) (by positivity) (by positivity)
  have h₃ : (none ∈ w → outerChartWord (outerChartLetter 1) w (fun q ↦ C₂ q.2) (R₀, x) = 0) ∧
      |outerChartWord (outerChartLetter 1) w (fun q ↦ C₂ q.2) (R₀, x)| ≤ D * 8 ^ n := by
    obtain ⟨u, k, hp, hl, hk⟩ := outerChart_letters_perm w
    rw [outerChartWord_perm hC₂s hp, outerChartWord_mixed hC₂s]
    rcases k with - | k
    · refine ⟨fun h ↦ absurd rfl (hk.mp h), ?_⟩
      simp only [iteratedDeriv_zero]
      refine (abs_outerChartWord_le_iteratedFDeriv hC₂ u norm_outerChartDirection_le x).trans ?_
      exact mul_le_mul (hCj _ (by omega)) (h8 (by omega)) (by positivity) hD
    · have hz : (fun y ↦ iteratedDeriv (k + 1) (fun _ : ℝ ↦ C₂ y) R₀) = fun _ ↦ (0 : ℝ) := by
        funext y
        rw [iteratedDeriv_const, ite_eq_right_of_eq_false _ _ (by simp)]
      have h₀ : outerChartWord outerChartDirection u (fun _ ↦ (0 : ℝ)) x = 0 := by
        rcases eq_or_ne u [] with rfl | hu
        · rfl
        · rw [outerChartWord_const 0 hu]
      change (_ → outerChartWord outerChartDirection u
        (fun y ↦ iteratedDeriv (k + 1) (fun _ : ℝ ↦ C₂ y) R₀) x = 0) ∧
        |outerChartWord outerChartDirection u
          (fun y ↦ iteratedDeriv (k + 1) (fun _ : ℝ ↦ C₂ y) R₀) x| ≤ _
      rw [hz, h₀, abs_zero]
      exact ⟨fun _ ↦ rfl, by positivity⟩
  obtain ⟨h₄, h₅⟩ := hb hΓ hpos hx hΓj hR w hw
  have h8₀ : (0 : ℝ) < 8 ^ n := by positivity
  have hq : 0 ≤ ε ^ 2 / R₀ := by positivity
  rw [hsplit]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · rw [h₃.1 hn, add_zero]
    refine (abs_add_three _ _ _ |>.trans' (le_of_eq (by rw [add_assoc]))).trans ?_
    have h₆ : |ε ^ 2 * outerChartWord (outerChartLetter 1) w (outerLayerDefect Γ) (R₀, x)| ≤
        C * (ε ^ 2 / R₀) := by
      rw [abs_mul, abs_of_pos (pow_pos hε 2)]
      refine (mul_le_mul_of_nonneg_left (h₄ hn) (sq_nonneg ε)).trans (le_of_eq ?_)
      ring
    have h₇ : 0 ≤ D * 8 ^ n * (ε ^ 2 / R₀) := by positivity
    linarith only [h₁, h₂, h₆, h₇]
  · have hq' : ε ^ 2 / R₀ ≤ ε ^ 2 * (1 + Real.log R₀) :=
      (div_le_self (sq_nonneg ε) hR).trans (le_mul_of_one_le_right (sq_nonneg ε)
        (le_add_of_nonneg_right hlog))
    refine (abs_add_three _ _ _ |>.trans' (le_of_eq (by rw [add_assoc]))).trans ?_
    have h₆ : |ε ^ 2 * (outerChartWord (outerChartLetter 1) w (outerLayerDefect Γ) (R₀, x) +
        outerChartWord (outerChartLetter 1) w (fun q ↦ C₂ q.2) (R₀, x))| ≤
        (C + D * 8 ^ n) * (ε ^ 2 * (1 + Real.log R₀)) := by
      rw [abs_mul, abs_of_pos (pow_pos hε 2)]
      have h : C * (1 + Real.log R₀) + D * 8 ^ n ≤ (C + D * 8 ^ n) * (1 + Real.log R₀) := by
        have : 0 ≤ D * 8 ^ n * Real.log R₀ := by positivity
        linarith only [this]
      refine (mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans
        (add_le_add h₅ h₃.2)).trans h) (sq_nonneg ε)).trans (le_of_eq ?_)
      ring
    have h₇ := mul_le_mul_of_nonneg_right hq' h8₀.le
    linarith only [h₁, h₂, h₆, h₇, hq']

end NLW

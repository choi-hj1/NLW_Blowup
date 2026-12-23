module

public import NLW.Acoustic.OuterExactInterpolate
public import NLW.Acoustic.OuterExactFootWords
public import NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactModelCurrent
import NLW.Acoustic.OuterExactWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First derivatives of a difference which is small on one graph

Section 6.3 (the comparison on overlaps). A periodic function which on one graph over a disk is at
most a high power of `ε`, together with its height derivative, and whose words of length at most two
are of polynomial size there, has small derivatives in the angles and the rotations at fixed height,
on a smaller disk. This is the interpolation of `exists_outerExact_interpolation` on the graph, and
the chain rule. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The words of a function at one fixed value of the evolution parameter: a word with a derivative in this parameter
vanishes, the other words are those of the function. -/
theorem outerSlowStart_word_fixed (J a : ℝ) {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) (v : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ u (a, z.2)) v = fun z ↦ if none ∈ v then 0 else dampingAmbientWord J u v (a, z.2) := by
  induction v with
  | nil => simp only [List.not_mem_nil, ite_false]; rfl
  | cons j v ih =>
    funext z
    have h₁ : dampingAmbientWord J (fun z ↦ u (a, z.2)) (j :: v) z =
        fderiv ℝ (dampingAmbientWord J (fun z ↦ u (a, z.2)) v) z (dampingVelocity J j z) := rfl
    rw [h₁, ih]
    by_cases hv : none ∈ v
    · have h₂ : none ∈ j :: v := List.mem_cons_of_mem _ hv
      simp only [hv, h₂, ite_true]
      rw [fderiv_const_apply, zero_apply]
    · simp only [hv, ite_false]
      have hw := (contDiff_outerExactWord (J := J) hu v).differentiable (by simp) (a, z.2)
      have hι : HasFDerivAt (fun z : Phys ↦ ((a, z.2) : Phys))
          ((0 : Phys →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
        (hasFDerivAt_const a z).prodMk hasFDerivAt_snd
      have h₃ : fderiv ℝ (fun z : Phys ↦ dampingAmbientWord J u v (a, z.2)) z = _ := (hw.hasFDerivAt.comp z hι).fderiv
      rw [h₃, ContinuousLinearMap.comp_apply]
      cases j with
      | none =>
        have h₄ : (((0 : Phys →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))
            (dampingVelocity J none z) : Phys) = 0 := rfl
        rw [h₄, map_zero, ite_eq_left List.mem_cons_self]
      | some l =>
        have h₂ : none ∉ (some l :: v : List MixedLetter) := by
          rw [List.mem_cons, not_or]
          exact ⟨by simp, hv⟩
        rw [ite_eq_right h₂]
        rfl

/-- Section 6.3: the first derivatives at fixed height on one graph. The exponents `q` of the
polynomial bounds and `A` wanted are fixed. Then there are an exponent `A₀` and a bound for `ε`. On
the graph `s = a` over the disk of slow radius `35 / 2` about `p`, let the nonempty words through
order two of the smooth height be at most `2`, those of `d` at most `ε ^ (-q)`, and let `d` and its
height derivative be at most `ε ^ A₀`. Then all words of `d` of length at most one are at most `ε ^
A` on this graph over the disk of slow radius `17`. Both functions are periodic, and `d` is of class
`C ^ 2`. -/
theorem exists_outerSlowStart_first (q A : ℕ) : ∃ A₀ : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε J a : ℝ} {p : UnitSphere} {height d : Phys → ℝ},
    0 < ε → ε ≤ ε₀ → 0 < J → ContDiff ℝ ∞ height → ContDiff ℝ 2 d → DampingPeriodic height → DampingPeriodic d →
    (∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ 2 → |dampingAmbientWord J height v (a, (θ, (y : Space)))| ≤ 2) ∧
      (∀ v : List MixedLetter, v.length ≤ 2 →
        |dampingAmbientWord J d v (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤ (ε ^ q)⁻¹) ∧
      |d (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤ ε ^ A₀ ∧
      |dampingAmbientWord J d [none] (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤ ε ^ A₀) →
    ∀ v : List MixedLetter, v.length ≤ 1 → ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 17 →
      |dampingAmbientWord J d v (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤ ε ^ A := by
  obtain ⟨K, hK, hrestrict⟩ := exists_outerExactRestrict_allWord_le (W := ℝ) 2
  obtain ⟨A₀, hA₀, hinter⟩ := exists_outerExact_interpolation 1 (q + 1) (A + 2)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨A₀, min (1 / 4) (1 / (4 * K)), by positivity, ?_⟩
  intro ε J a p height d hε hε₀ hJ hh hd hhp hdp hdata v hv θ y hy
  have hε₄ : ε ≤ 1 / 4 := hε₀.trans (min_le_left _ _)
  have hεK : 4 * K * ε ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).mp (hε₀.trans (min_le_right _ _))
    linarith only [this]
  have hε₁ : ε ≤ 1 := hε₄.trans (by norm_num)
  have hy' : ε * J * ‖(y : Space) - p‖ < 35 / 2 := hy.trans (by norm_num)
  have hA₀ε : ε ^ A₀ ≤ ε ^ (A + 2) := pow_le_pow_of_le_one hε.le hε₁ hA₀
  have hA2 : 3 * ε ^ (A + 2) ≤ ε ^ A := by
    have h₁ : ε ^ 2 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hε.le hε₄ 2
      norm_num at this ⊢
      exact this
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos hε A).le
    rw [pow_add]
    linarith only [h₂, pow_pos hε A]
  let h' : Phys → ℝ := fun z ↦ height (a, z.2)
  have hh' : ContDiff ℝ ∞ h' := hh.comp (contDiff_const.prodMk contDiff_snd)
  let F : Phys → ℝ := outerExactRestrict h' d
  have hF : ContDiff ℝ 2 F := hd.comp ((hh'.of_le (by simp)).prodMk contDiff_snd)
  have hFp : DampingPeriodic F := by
    intro t θ y
    constructor
    · change d (height (a, ((θ.1 + 1, θ.2), y)), ((θ.1 + 1, θ.2), y)) = d (height (a, (θ, y)), (θ, y))
      rw [(hhp a θ y).1]
      exact (hdp _ θ y).1
    · change d (height (a, ((θ.1, θ.2 + 1), y)), ((θ.1, θ.2 + 1), y)) = d (height (a, (θ, y)), (θ, y))
      rw [(hhp a θ y).2]
      exact (hdp _ θ y).2
  have hh'w (t : ℝ) (θ : Angles) (y : UnitSphere) (hy : ε * J * ‖(y : Space) - p‖ < 35 / 2) (v : List MixedLetter)
      (hv₀ : 0 < v.length) (hv : v.length ≤ 2) : ‖dampingAmbientWord J h' v (t, (θ, (y : Space)))‖ ≤ 2 := by
    rw [show dampingAmbientWord J h' v = _ from outerSlowStart_word_fixed J a hh v, Real.norm_eq_abs]
    split_ifs
    · rw [abs_zero]
      exact zero_le_two
    · exact (hdata θ y hy).1 v hv₀ hv
  have hFw (w : List MixedLetter) (hw : w.length ≤ 1) := hinter (ε := ε) (J := J) (a := 0) (b := 1) (r := 35 / 2) (F := F) (p := p)
    hε hε₄ hJ (by linarith only [hε₄]) hF hFp (fun t _ θ y hy ↦ (hdata θ y hy).2.2.1) (fun w hw t _ θ y hy ↦ by
      have h₁ := hrestrict (J := J) (H := 2) (height := h') one_le_two hh' (e := (t, (θ, (y : Space))))
        (hh'w t θ y hy) (f := d) (B := (ε ^ q)⁻¹) hd.contDiffAt (fun p hp ↦ (hdata θ y hy).2.1 p hp) w hw
      refine h₁.trans ?_
      have h₂ : 0 < ε ^ q := pow_pos hε q
      rw [pow_succ ε q, mul_inv, mul_comm (ε ^ q)⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr h₂).le
      rw [le_inv_comm₀ (by positivity) hε, ← one_div, le_div_iff₀ (by positivity)]
      linarith only [hεK]) w hw 0 ⟨le_rfl, zero_le_one⟩ θ y (by
        rw [Nat.cast_one, one_mul]
        linarith only [hy, hε₄])
  match v with
  | [] => exact (hdata θ y hy').2.2.1.trans (hA₀ε.trans (by linarith only [hA2, pow_pos hε (A + 2)]))
  | [none] => exact (hdata θ y hy').2.2.2.trans (hA₀ε.trans (by linarith only [hA2, pow_pos hε (A + 2)]))
  | [some l] =>
    have h₁ : dampingAmbientWord J F [some l] (0, (θ, (y : Space))) =
        dampingAmbientWord J d [some l] (height (a, (θ, (y : Space))), (θ, (y : Space))) +
          dampingAmbientWord J h' [some l] (0, (θ, (y : Space))) *
            dampingAmbientWord J d [none] (height (a, (θ, (y : Space))), (θ, (y : Space))) :=
      lift_letter (hh'.of_le (by simp)) (hd.of_le (by simp)) l (0, (θ, (y : Space)))
    have h₂ := hFw [some l] le_rfl
    have h₃ := hh'w 0 θ y hy' [some l] (by simp) (by simp)
    have h₄ := (hdata θ y hy').2.2.2.trans hA₀ε
    have h₅ : dampingAmbientWord J d [some l] (height (a, (θ, (y : Space))), (θ, (y : Space))) =
        dampingAmbientWord J F [some l] (0, (θ, (y : Space))) - dampingAmbientWord J h' [some l] (0, (θ, (y : Space))) *
          dampingAmbientWord J d [none] (height (a, (θ, (y : Space))), (θ, (y : Space))) := by
      rw [h₁]
      ring
    rw [h₅]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₆ := mul_le_mul h₃ h₄ (abs_nonneg _) zero_le_two
    rw [Real.norm_eq_abs] at h₆
    linarith only [h₂, h₆, hA2]
  | _ :: _ :: _ => simp at hv

end NLW

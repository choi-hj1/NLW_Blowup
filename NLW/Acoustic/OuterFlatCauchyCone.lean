module

public import NLW.Acoustic.OuterFlatCauchyModel
public import NLW.Acoustic.OuterFlatCauchyUnique
public import NLW.Angular.OutgoingReach

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cones of dependence for the outgoing difference system

Lemma B.4(iii), shrinking domains: weights on the flat torus which are positive on a shrinking disk
about a given center. Three quarters of the speed in (4.22) is used for the cones, so they are
narrower than the disks. The flux condition is proved in `OuterFlatCauchyFlux`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The cutoff in the two slow variables. -/
@[expose] noncomputable def flatNearSlow (x : FlatPoint) : ℝ := flatNear x.1.1 * flatNear x.1.2

/-- The squared distance to `y₀` in the slow variables, made periodic. -/
@[expose] noncomputable def flatDistance (o : ℝ × ℝ) (L : ℝ) (y₀ : ℝ × ℝ) (B : ℝ) (x : FlatPoint) : ℝ :=
  flatNearSlow x * planarNormSq ((flatChart o L x).1 - y₀) + (1 - flatNearSlow x) * B ^ 2

/-- The smoothed distance to `y₀`. -/
@[expose] noncomputable def coneRadius (θ : ℝ) (y₀ y : ℝ × ℝ) : ℝ := √(θ ^ 2 + planarNormSq (y - y₀))

/-- The level function of a cone. -/
@[expose] noncomputable def coneLevel (o : ℝ × ℝ) (L : ℝ) (y₀ : ℝ × ℝ) (B θ β C ε R₀ : ℝ) (t : ℝ)
    (x : FlatPoint) : ℝ :=
  β - 3 / 4 * outgoingReach C ε R₀ t - √(θ ^ 2 + flatDistance o L y₀ B x)

variable {o : ℝ × ℝ} {L : ℝ} {y₀ : ℝ × ℝ} {B θ β C ε R₀ : ℝ}

theorem planarNormSq_nonneg' (y : ℝ × ℝ) : 0 ≤ planarNormSq y := by
  unfold planarNormSq
  positivity

theorem flatNearSlow_nonneg (x : FlatPoint) : 0 ≤ flatNearSlow x :=
  mul_nonneg (flatNear_nonneg _) (flatNear_nonneg _)

theorem flatNearSlow_le_one (x : FlatPoint) : flatNearSlow x ≤ 1 :=
  (mul_le_of_le_one_left (flatNear_nonneg _) (flatNear_le_one _)).trans (flatNear_le_one _)

theorem flatDistance_nonneg (x : FlatPoint) : 0 ≤ flatDistance o L y₀ B x :=
  add_nonneg (mul_nonneg (flatNearSlow_nonneg x) (planarNormSq_nonneg' _))
    (mul_nonneg (sub_nonneg.mpr (flatNearSlow_le_one x)) (sq_nonneg _))

private theorem flatNearSlow_periodic (l : BootLetter) (x : FlatPoint) :
    flatNearSlow (x + flatDir l) = flatNearSlow x := by
  have h₁ := periodic_flatNear x.1.1
  have h₂ := periodic_flatNear x.1.2
  unfold flatNearSlow
  rcases l with i | i <;> fin_cases i <;> simp [flatDir, h₁, h₂]

private theorem slow_periodic (l : BootLetter) (x : FlatPoint) :
    (flatChart o L (x + flatDir l)).1 = (flatChart o L x).1 := by
  have h₁ := periodic_flatSaw x.1.1
  have h₂ := periodic_flatSaw x.1.2
  unfold flatChart
  rcases l with i | i <;> fin_cases i <;> simp [flatDir, h₁, h₂]

theorem isFlat_distance (o : ℝ × ℝ) (L : ℝ) (y₀ : ℝ × ℝ) (B : ℝ) : IsFlat (flatDistance o L y₀ B) := by
  constructor
  · have h₁ : ContDiff ℝ ∞ fun x : FlatPoint ↦ flatNear x.1.1 := contDiff_flatNear.comp (by fun_prop)
    have h₂ : ContDiff ℝ ∞ fun x : FlatPoint ↦ flatNear x.1.2 := contDiff_flatNear.comp (by fun_prop)
    have h₃ : ContDiff ℝ ∞ fun x : FlatPoint ↦ (flatChart o L x).1 :=
      contDiff_fst.comp (contDiff_flatChart o L)
    have h₄ : ContDiff ℝ ∞ fun x : FlatPoint ↦ planarNormSq ((flatChart o L x).1 - y₀) := by
      unfold planarNormSq
      fun_prop
    unfold flatDistance flatNearSlow
    fun_prop
  · intro l x
    unfold flatDistance
    rw [flatNearSlow_periodic, slow_periodic]

private theorem isFlat_root (o : ℝ × ℝ) (L : ℝ) (y₀ : ℝ × ℝ) (B : ℝ) (hθ : 0 < θ) :
    IsFlat fun x ↦ √(θ ^ 2 + flatDistance o L y₀ B x) := by
  have h := isFlat_distance o L y₀ B
  refine ⟨(contDiff_const.add h.smooth).sqrt fun x ↦ ?_, fun l x ↦ by rw [h.periodic]⟩
  have := flatDistance_nonneg (o := o) (L := L) (y₀ := y₀) (B := B) x
  positivity

/-- The weight of a cone. -/
theorem isFlatWeight_cone (hε : 0 < ε) (hR : 0 < R₀) (hθ : 0 < θ) {J : Set ℝ} (hJ : ∀ t ∈ J, 0 < t) :
    IsFlatWeight J (fun t x ↦ Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x))
      fun t x ↦ deriv Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x) *
        -(3 / 4 * outgoingReachSpeed C ε t) := by
  have hr := isFlat_root o L y₀ B hθ
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hreach : ContinuousOn (outgoingReach C ε R₀) J := fun t ht ↦
    (hasDerivAt_outgoingReach hε hR (hJ t ht)).continuousAt.continuousWithinAt
  have hspeed : ContinuousOn (outgoingReachSpeed C ε) J := by
    unfold outgoingReachSpeed
    refine continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun t ht ↦ ?_).add
        (continuousOn_const.div continuousOn_id fun t ht ↦ (hJ t ht).ne'))
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hJ t ht)).ne'
  have hfst {f : ℝ → ℝ} (hf : ContinuousOn f J) :
      ContinuousOn (fun p : ℝ × FlatPoint ↦ f p.1) (J ×ˢ univ) :=
    hf.comp (f := Prod.fst) (s := J ×ˢ univ) continuousOn_fst fun p hp ↦ hp.1
  have hlevel : ContinuousOn (fun p : ℝ × FlatPoint ↦ coneLevel o L y₀ B θ β C ε R₀ p.1 p.2)
      (J ×ˢ univ) :=
    (continuousOn_const.sub (continuousOn_const.mul (hfst hreach))).sub
      (hr.continuous.comp continuous_snd).continuousOn
  constructor
  · intro t _
    refine ⟨hst.comp (contDiff_const.sub hr.smooth), fun l x ↦ ?_⟩
    unfold coneLevel
    rw [(isFlat_distance o L y₀ B).periodic]
  · exact hst.continuous.comp_continuousOn hlevel
  · exact ((hst.continuous_deriv (by simp)).comp_continuousOn hlevel).mul
      (continuousOn_const.mul (hfst hspeed)).neg
  · intro t ht x
    have h₁ : HasDerivAt (fun t ↦ coneLevel o L y₀ B θ β C ε R₀ t x)
        (-(3 / 4 * outgoingReachSpeed C ε t)) t :=
      (((hasDerivAt_outgoingReach hε hR (hJ t ht)).const_mul (3 / 4)).const_sub β).sub_const _
    exact ((hst.differentiable (by simp) _).hasDerivAt).comp t h₁
  · exact fun t _ x ↦ Real.smoothTransition.nonneg _

/-- Where the level is positive the point lies near the center of the box, and
the level is that of the cone. -/
theorem inner_of_level_pos (hL : 0 < L) (hB : 0 ≤ B) (h₁ : |y₀.1 - o.1| + B ≤ L / 16)
    (h₂ : |y₀.2 - o.2| + B ≤ L / 16) {t : ℝ} (hβ : β - 3 / 4 * outgoingReach C ε R₀ t ≤ B)
    {x : FlatPoint} (hx : x ∈ flatCube) (hpos : 0 < coneLevel o L y₀ B θ β C ε R₀ t x) :
    x ∈ flatInner ∧ flatNearSlow x = 1 ∧
      coneRadius θ y₀ (flatChart o L x).1 < β - 3 / 4 * outgoingReach C ε R₀ t := by
  have hlt : √(θ ^ 2 + flatDistance o L y₀ B x) < B := by
    unfold coneLevel at hpos
    linarith only [hpos, hβ]
  have hsq : flatDistance o L y₀ B x < B ^ 2 := by
    have h₃ := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hlt)).mp hlt
    have := sq_nonneg θ
    linarith only [h₃, this]
  -- The cutoff is not zero.
  have hne : flatNearSlow x ≠ 0 := by
    intro h
    unfold flatDistance at hsq
    rw [h] at hsq
    linarith only [hsq]
  have hin : x ∈ flatInner := by
    unfold flatNearSlow at hne
    exact ⟨abs_sub_half_lt hx.1.1 (left_ne_zero_of_mul hne),
      abs_sub_half_lt hx.1.2 (right_ne_zero_of_mul hne)⟩
  have hfar {a b s : ℝ} (h : |b - a| + B ≤ L / 16) (hs : 1 / 16 < |s - 1 / 2|) :
      B ^ 2 ≤ (a + L * (s - 1 / 2) - b) ^ 2 := by
    have h₃ : L / 16 ≤ |L * (s - 1 / 2)| := by
      rw [abs_mul, abs_of_pos hL]
      have := mul_le_mul_of_nonneg_left hs.le hL.le
      linarith only [this]
    have h₄ : |L * (s - 1 / 2)| ≤ |a + L * (s - 1 / 2) - b| + |b - a| := by
      have := abs_add_le (a + L * (s - 1 / 2) - b) (b - a)
      have e : a + L * (s - 1 / 2) - b + (b - a) = L * (s - 1 / 2) := by ring
      rwa [e] at this
    rw [← sq_abs (a + L * (s - 1 / 2) - b)]
    exact pow_le_pow_left₀ hB (by linarith only [h, h₃, h₄]) 2
  have hc := flatChart_inner (o := o) (L := L) hin
  have hbig (h : B ^ 2 ≤ planarNormSq ((flatChart o L x).1 - y₀)) : False := by
    unfold flatDistance at hsq
    have h₃ := mul_le_mul_of_nonneg_left h (flatNearSlow_nonneg x)
    linarith only [h₃, hsq]
  have c₁ : |x.1.1 - 1 / 2| ≤ 1 / 16 := by
    by_contra h
    push Not at h
    refine hbig ((hfar h₁ h).trans ?_)
    rw [hc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have c₂ : |x.1.2 - 1 / 2| ≤ 1 / 16 := by
    by_contra h
    push Not at h
    refine hbig ((hfar h₂ h).trans ?_)
    rw [hc]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hone : flatNearSlow x = 1 := by
    unfold flatNearSlow
    rw [flatNear_eq_one c₁, flatNear_eq_one c₂, mul_one]
  refine ⟨hin, hone, ?_⟩
  unfold coneLevel flatDistance at hpos
  rw [hone, one_mul, sub_self, zero_mul, add_zero] at hpos
  unfold coneRadius
  linarith only [hpos]

end NLW

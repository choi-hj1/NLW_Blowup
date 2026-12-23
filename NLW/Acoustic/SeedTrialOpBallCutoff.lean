module

public import NLW.Acoustic.SeedTrialOpBallPart
import NLW.Radial.BallEllipticEven
import NLW.Radial.HyperbolicBallCoefficientBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The partition function of the two prescriptions in the charts of the ball

Section 6.1. As a function of the hyperbolic radius the partition function is a fixed function of
`ρ_+ - ρ`. Hence its derivatives in the hyperbolic charts are bounded by constants which do not
depend on the parameters.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

/-- The partition function in the variable `ρ_+ - ξ`. -/
private noncomputable def profile (t : ℝ) : ℝ :=
  Real.smoothTransition (40 * (Real.exp (2 * t) - 91 / 100))

private theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const))

private theorem profile_of_nonneg {t : ℝ} (ht : 0 ≤ t) : profile t = 1 := by
  have h : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem profile_of_le {t : ℝ} (ht : t ≤ -1) : profile t = 0 := by
  have h : Real.exp (2 * t) ≤ 1 / 2 := by
    refine (Real.exp_le_exp.2 (by linarith : 2 * t ≤ -1)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivatives of the profile are bounded. -/
private theorem exists_profile_le (j : ℕ) : ∃ C : ℝ, ∀ t, |iteratedDeriv j profile t| ≤ C := by
  have hc : Continuous (iteratedDeriv j profile) :=
    contDiff_profile.continuous_iteratedDeriv j (cast_le_infty j)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  have hconst {t c : ℝ} (h : profile =ᶠ[𝓝 t] fun _ => c) : |iteratedDeriv j profile t| ≤ |c| := by
    rw [(h.iteratedDeriv_eq j), iteratedDeriv_const]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg c
  refine ⟨max C 1, fun t => ?_⟩
  rcases lt_or_ge t (-1) with h | h
  · have h' : profile =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with s hs
      exact profile_of_le (le_of_lt hs)
    refine (hconst h').trans ?_
    rw [abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · rcases lt_or_ge 0 t with h₁ | h₁
    · have h' : profile =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h₁] with s hs
        exact profile_of_nonneg (le_of_lt hs)
      refine (hconst h').trans ?_
      rw [abs_one]
      exact le_max_right _ _
    · exact (hC t ⟨h, h₁⟩).trans (le_max_left _ _)

/-- The even function of the radius. -/
private noncomputable def even (X t : ℝ) : ℝ := profile (X - |t|)

private theorem even_eventually {X t : ℝ} (hX : 0 < X) (ht : 0 ≤ t) :
    even X =ᶠ[𝓝 t] fun s => profile (X - s) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hX) hX] with s hs
    rw [even, profile_of_nonneg (sub_nonneg.2 (abs_lt.2 hs).le),
      profile_of_nonneg (sub_nonneg.2 hs.2.le)]
  · filter_upwards [lt_mem_nhds h] with s hs
    rw [even, abs_of_pos hs]

private theorem even_even (X : ℝ) : Function.Even (even X) := fun t => by rw [even, even, abs_neg]

private theorem contDiff_even {X : ℝ} (hX : 0 < X) : ContDiff ℝ ∞ (even X) := by
  have h (t : ℝ) (ht : 0 ≤ t) : ContDiffAt ℝ ∞ (even X) t :=
    (contDiff_profile.comp (contDiff_const.sub contDiff_id)).contDiffAt.congr_of_eventuallyEq
      (even_eventually hX ht)
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases le_total 0 t with ht | ht
  · exact h t ht
  · have h₁ : even X = even X ∘ Neg.neg := funext fun s => (even_even X s).symm
    rw [h₁]
    exact (h (-t) (neg_nonneg.2 ht)).comp t contDiff_neg.contDiffAt

private theorem iteratedDeriv_even_le {j : ℕ} {C X s : ℝ} (hX : 0 < X) (hs : 0 ≤ s)
    (hC : ∀ t, |iteratedDeriv j profile t| ≤ C) : |iteratedDeriv j (even X) s| ≤ C := by
  rw [(even_eventually hX hs).iteratedDeriv_eq j, iteratedDeriv_comp_const_sub]
  change |(-1) ^ j * iteratedDeriv j profile (X - s)| ≤ C
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hC _

/-- The partition function as a function of the hyperbolic radius. -/
private theorem blend_eq (q : JoinedParams) {s : ℝ} (hs : 0 ≤ s) :
    seedTrialOpBlend q.K (radialKappa q.α q.L s) = even q.xiCut s := by
  have hκ : radialKappa q.α q.L s / q.K = Real.exp (2 * (q.xiCut - s)) := by
    have h := radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos
    have hK := q.K_pos
    have hA : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
    change radialKappa q.α q.L q.xiCut = q.K at h
    rw [radialKappa, div_eq_iff hA.ne'] at h
    rw [radialKappa, div_div, div_eq_iff (mul_pos hA hK).ne', mul_comm (q.α * q.L), ← h,
      ← Real.exp_add]
    congr 1
    ring
  rw [seedTrialOpBlend, hκ, even, profile, abs_of_nonneg hs]

/-- Section 6.1: the derivatives of the partition function in the chart recentered at any point are
bounded by a constant which depends only on the order. -/
theorem exists_seedTrialOpBlend_jet (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : JoinedParams) (θ : Angles) (x : Space), SeedTrialOpJet m
      (seedBoostField x fun z : Slow => seedTrialOpBlend q.K (q.ballKappa z.2)) (θ, 0) C := by
  obtain ⟨C, hC₀, hC⟩ := exists_iteratedFDeriv_even_chartRadius_le m
  choose A hA using exists_profile_le
  have hA₀ (j : ℕ) : 0 ≤ A j := (abs_nonneg _).trans (hA j 0)
  have hle (j : ℕ) (hj : j ≤ 2 * m) : A j ≤ ∑ j ∈ Finset.range (2 * m + 1), A j :=
    Finset.single_le_sum (fun j _ => hA₀ j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨C * ∑ j ∈ Finset.range (2 * m + 1), A j,
    mul_nonneg hC₀ (Finset.sum_nonneg fun j _ => hA₀ j), fun q θ x => ?_⟩
  have hX := q.xiCut_pos
  have hs : ContDiff ℝ ∞ fun z => even q.xiCut (acousticChartRadius (-x) z) :=
    contDiff_even_comp_acousticChartRadius (contDiff_even hX) (even_even _) (-x)
  have h := hC (even q.xiCut) (contDiff_even hX) (even_even _) 0 (-x) _
    (by rw [norm_zero]; exact zero_le_one)
    fun j hj s hs _ => (iteratedDeriv_even_le hX hs (hA j)).trans (hle j hj)
  have he : (seedBoostField x fun z : Slow => seedTrialOpBlend q.K (q.ballKappa z.2)) =
      fun w : Slow => even q.xiCut (acousticChartRadius (-x) w.2) := funext fun w => by
    have h₀ : 0 ≤ acousticChartRadius (-x) w.2 := Real.arsinh_nonneg_iff.2 (norm_nonneg _)
    rw [← blend_eq q h₀]
    rfl
  rw [he]
  have hsnd : ‖ContinuousLinearMap.snd ℝ Angles Space‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact norm_snd_le z
  exact SeedTrialOpJet.comp_clm hsnd (y := ((θ, 0) : Slow))
    (.of_forall_le (hs.of_le (cast_le_infty m)).contDiffAt h)

end NLW

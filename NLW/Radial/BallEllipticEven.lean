module

public import NLW.Radial.HyperbolicBallCover
public import NLW.Radial.HyperbolicBallOperatorPullback

import all NLW.Radial.JoinedRegularizationCompact
import NLW.Oscillator.LowTransferSmooth
import NLW.Radial.EvenAxis
import all NLW.Radial.EvenAxis
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of radial functions in the boosted charts

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). An even smooth function of the
radius is smooth through the center of the ball. Its derivatives in the unit chart recentered at any
point are bounded by those of the profile on the corresponding radial interval, with constants
independent of the center of the chart. The charts which contain the center of the ball are
included.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

private theorem evenRadialFactor_eq_dslope {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : Function.Even g) : evenRadialFactor g = dslope (deriv g) 0 := by
  have h₀ : deriv g 0 = 0 := (odd_deriv_of_even he).map_zero
  funext r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [evenRadialFactor_zero, dslope_same]
  · rw [evenRadialFactor_eq_div (hg.of_le (by simp)) h₀ hr, dslope_of_ne _ hr, slope_def_field,
      h₀, sub_zero, sub_zero]

private theorem abs_iteratedDeriv_evenRadialFactor_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : Function.Even g) {j : ℕ} {B R : ℝ}
    (hB : ∀ s ∈ Icc 0 R, |iteratedDeriv (j + 2) g s| ≤ B) {r : ℝ} (hr : r ∈ Icc 0 R) :
    |iteratedDeriv j (evenRadialFactor g) r| ≤ B := by
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  rw [evenRadialFactor_eq_dslope hg he, iteratedDeriv_dslope_zero_eq_intervalIntegral hd j]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun t => t ^ j * iteratedDeriv (j + 1) (deriv g) (t * r)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hm : t * r ∈ Icc 0 R := ⟨mul_nonneg ht.1.le hr.1,
        (mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le j), ← iteratedDeriv_succ']
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hB _ hm))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- The derivatives of an even function of the norm on the unit ball are bounded
by those of the profile of twice the order. -/
theorem exists_iteratedFDeriv_even_comp_norm_le (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ g : ℝ → ℝ,
    ContDiff ℝ ∞ g → Function.Even g → ∀ B : ℝ,
    (∀ j ≤ 2 * n, ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv j g s| ≤ B) →
    ∀ x : Space, ‖x‖ ≤ 1 → ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y : Space => g ‖y‖) x‖ ≤ C * B := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun g _ _ B hB x hx i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact hB 0 le_rfl _ ⟨norm_nonneg x, hx⟩
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have hι : ContDiff ℝ ∞ (innerSL ℝ : Space → Space →L[ℝ] ℝ) := (innerSL ℝ).contDiff
    choose K hK using fun j : ℕ => (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
      (hι.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    let S : ℝ := ∑ j ∈ Finset.range (n + 1), |K j|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + 2 ^ n * (C * S), by positivity, fun g hg he B hB x hx i hi => ?_⟩
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _) 0 ⟨le_rfl, zero_le_one⟩)
    rcases i with _ | k
    · rw [norm_iteratedFDeriv_zero]
      refine (hB 0 (Nat.zero_le _) _ ⟨norm_nonneg x, hx⟩).trans ?_
      exact le_mul_of_one_le_left hB₀ (le_add_of_nonneg_right (by positivity))
    have hk : k ≤ n := by omega
    have hh : ContDiff ℝ ∞ (evenRadialFactor g) := by
      rw [evenRadialFactor_eq_dslope hg he]
      exact contDiff_dslope_zero (contDiff_infty_iff_deriv.1 hg).2
    have hhe := even_evenRadialFactor he
    have hj := ih _ hh hhe B (fun j hj s hs => abs_iteratedDeriv_evenRadialFactor_le hg he
      (fun t ht => hB (j + 2) (by omega) t ht) hs) x hx
    have hfd : fderiv ℝ (fun y : Space => g ‖y‖) = fun y =>
        evenRadialFactor g ‖y‖ • innerSL ℝ y :=
      funext fun y => (hasFDerivAt_even_comp_norm (hg.of_le (by simp)) he y).fderiv
    have hhs : ContDiff ℝ ∞ (fun y : Space => evenRadialFactor g ‖y‖) :=
      contDiff_even_comp_norm hh hhe
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    refine (norm_iteratedFDeriv_smul_le hhs hι x (n := k) (by simp)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * B * S) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hj i ?_) ?_ (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
        · have := Finset.mem_range.mp hi
          omega
        · refine (hK (k - i) x (mem_closedBall_zero_iff.mpr hx)).trans ((le_abs_self _).trans ?_)
          exact Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ k * (C * S) * B := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      _ ≤ (1 + 2 ^ n * (C * S)) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB₀
        have h₁ : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hk
        have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hC hS)
        linarith only [h₂]

private theorem exists_boost_jets (n : ℕ) (R : ℝ) : ∃ D ≥ (1 : ℝ), ∀ x y : Space, ‖x‖ ≤ 1 → ‖y‖ ≤ R →
    ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun z => joinedHyperboloidBoost z y) x‖ ≤ D ^ i := by
  have hB : ContDiff ℝ ∞ fun q : Space × Space => joinedHyperboloidBoost q.2 q.1 :=
    contDiff_joinedHyperboloidBoost.comp (contDiff_snd.prodMk contDiff_fst)
  choose A hA₀ hA using fun j : ℕ => exists_norm_iteratedFDeriv_slice_le (P := Space) (E := Space)
    (K := closedBall (0 : Space) R ×ˢ closedBall (0 : Space) 1) isOpen_univ
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (subset_univ _) hB.contDiffOn j
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), A j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA₀ j)
  refine ⟨D, hD, fun x y hx hy i hi hin => ?_⟩
  have h₁ := hA i y x ⟨mem_closedBall_zero_iff.mpr hy, mem_closedBall_zero_iff.mpr hx⟩
  have h₂ : A i ≤ D := (Finset.single_le_sum (fun j _ => hA₀ j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans (le_add_of_nonneg_left zero_le_one)
  exact h₁.trans (h₂.trans (le_self_pow₀ hD (by omega)))

private theorem arsinh_one_lt_one : Real.arsinh 1 < 1 := by
  rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
  exact Real.self_lt_sinh_iff.mpr one_pos

private theorem exists_arsinh_jets (n : ℕ) : ∃ D ≥ (1 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 1 ≤ i → i ≤ n →
    ‖iteratedFDeriv ℝ i Real.arsinh s‖ ≤ D ^ i := by
  choose A hA using fun j : ℕ => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.contDiff_arsinh (n := ∞)).continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |A j|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  refine ⟨D, hD, fun s hs i hi hin => ?_⟩
  have h₂ : |A i| ≤ D := (Finset.single_le_sum (f := fun j => |A j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans (le_add_of_nonneg_left zero_le_one)
  exact (hA i s hs).trans ((le_abs_self _).trans (h₂.trans (le_self_pow₀ hD (by omega))))

/-- The center of a unit chart meeting the unit neighborhood of the center of the
ball is bounded. -/
theorem norm_center_le_of_boost_le_one {x y : Space} (hx : ‖x‖ ≤ 1)
    (h : ‖joinedHyperboloidBoost x y‖ ≤ 1) : ‖y‖ ≤ Real.sinh 2 := by
  have h₀ (z : Space) : joinedHyperboloidBoost z 0 = z := by simp [joinedHyperboloidBoost]
  have h₁ : hyperbolicChartDist x 0 ≤ 1 := by
    rw [hyperbolicChartDist, h₀]
    exact ((Real.arsinh_le_arsinh).mpr hx).trans arsinh_one_lt_one.le
  have h₂ : hyperbolicChartDist x y ≤ 1 :=
    ((Real.arsinh_le_arsinh).mpr h).trans arsinh_one_lt_one.le
  have h₃ := hyperbolicChartDist_triangle y x 0
  rw [hyperbolicChartDist_comm y x] at h₃
  have h₄ : hyperbolicChartDist y 0 ≤ 2 := by linarith only [h₁, h₂, h₃]
  rw [hyperbolicChartDist, h₀] at h₄
  rw [← Real.sinh_arsinh ‖y‖]
  exact Real.sinh_le_sinh.mpr h₄

/-- The derivatives of an even function of the radius in every unit chart, in terms
of the profile on the radial interval of the point. -/
theorem exists_iteratedFDeriv_even_chartRadius_le (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ g : ℝ → ℝ,
    ContDiff ℝ ∞ g → Function.Even g → ∀ (x y : Space) (B : ℝ), ‖x‖ ≤ 1 →
    (∀ j ≤ 2 * n, ∀ s, 0 ≤ s → s ≤ max 1 (acousticChartRadius y x) → |iteratedDeriv j g s| ≤ B) →
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun z => g (acousticChartRadius y z)) x‖ ≤ C * B := by
  have hη : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_iteratedFDeriv_even_comp_norm_le n
  obtain ⟨D, hD, hDb⟩ := exists_boost_jets n (Real.sinh 2)
  obtain ⟨E, hE, hEb⟩ := exists_arsinh_jets (2 * n)
  choose A hA₀ hA using fun j : ℕ => exists_norm_iteratedFDeriv_comp_joinedHyperboloidBoost_radius_le
    j hη
  let F := ((2 * n).factorial : ℝ) * E ^ (2 * n)
  let S := ∑ j ∈ Finset.range (n + 1), A j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hA₀ j
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  refine ⟨S + n.factorial * (C₁ * F) * D ^ n, by positivity, fun g hg he x y B hx hB i hi => ?_⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans
    (hB 0 (Nat.zero_le _) 0 le_rfl (zero_le_one.trans (le_max_left _ _)))
  rcases le_total (Real.arsinh 1) (acousticChartRadius y x) with hr | hr
  · have h := hA i g x y B hg hx hr fun j hj =>
      hB j (by omega) _ (hη.le.trans hr) (le_max_right _ _)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hB₀)
    exact (Finset.single_le_sum (fun j _ => hA₀ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz : ‖joinedHyperboloidBoost x y‖ ≤ 1 := Real.arsinh_le_arsinh.mp hr
    have hy := norm_center_le_of_boost_le_one hx hz
    let G : ℝ → ℝ := g ∘ Real.arsinh
    have hG : ContDiff ℝ ∞ G := hg.comp Real.contDiff_arsinh
    have hGe : Function.Even G := fun s => by
      simp only [G, Function.comp_apply, Real.arsinh_neg, he.eq]
    have hGj : ∀ j ≤ 2 * n, ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv j G s| ≤ F * B := by
      intro j hj s hs
      have hs₁ : Real.arsinh s ≤ 1 := (Real.arsinh_le_arsinh.mpr hs.2).trans arsinh_one_lt_one.le
      have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := j) (N := ∞) hg Real.contDiff_arsinh
        (by simp) s (C := B) (D := E) (fun i hi => by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
          exact hB i (hi.trans hj) _ (Real.arsinh_nonneg_iff.mpr hs.1)
            (hs₁.trans (le_max_left _ _))) (fun i hi hij => hEb s hs i hi (hij.trans hj))
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
      refine h.trans ?_
      have hf : (j.factorial : ℝ) ≤ (2 * n).factorial := by exact_mod_cast Nat.factorial_le hj
      have hp : E ^ j ≤ E ^ (2 * n) := pow_le_pow_right₀ hE hj
      calc
        _ ≤ (2 * n).factorial * B * E ^ (2 * n) := mul_le_mul
          (mul_le_mul_of_nonneg_right hf hB₀) hp (by positivity) (by positivity)
        _ = _ := by ring
    have hGn : ContDiff ℝ ∞ fun z : Space => G ‖z‖ := contDiff_even_comp_norm hG hGe
    have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := ∞) hGn
      (contDiff_joinedHyperboloidBoost_fixed y) (by simp) x (C := C₁ * (F * B)) (D := D)
      (fun k hk => h₁ G hG hGe (F * B) hGj _ hz k (hk.trans hi))
      (fun k hk hki => hDb x y hx hy k hk (hki.trans hi))
    refine h.trans ?_
    have hf : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    have hp : D ^ i ≤ D ^ n := pow_le_pow_right₀ hD hi
    calc
      _ ≤ n.factorial * (C₁ * (F * B)) * D ^ n := mul_le_mul
        (mul_le_mul_of_nonneg_right hf (by positivity)) hp (by positivity) (by positivity)
      _ = n.factorial * (C₁ * F) * D ^ n * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS) hB₀

end NLW

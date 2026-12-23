module

public import NLW.Acoustic.VanishCloseFixedRowsMetric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficients whose metric converges

Appendix B.4, (B.19), and Lemma 8.8. The rows are taken for coefficients whose metrics converge,
with eight position derivatives, to a limiting metric of the phase and the position. This file fixes
the notions of limiting metric and of converging coefficients, and collects the choices of constants
in the proof of the rows at fixed times.

* `FixedRowsLimit`: the limiting metric.
* `FixedRowsCoefficients`: the convergence of the coefficients.
* `exists_fixedRowsFrame`: the constants of the comparison metric.
* `exists_fixedRows_approximation`: the smooth metric for a given accuracy.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "PairOp" => Pair →L[ℂ] Pair
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A limiting metric: eight continuous derivatives, the identity off a ball, and elliptic on the
torus of phases. -/
structure FixedRowsLimit (κ r : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop where
  smooth : ContDiff ℝ 8 b
  exterior : ∀ p y, r ≤ ‖y‖ → b (p, y) = ContinuousLinearMap.id ℝ Space
  lower : ∀ p ∈ weylPhaseTorus, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ

/-- Smooth coefficients at the scales of a sequence. On the sets `S n` of times the Fourier
coefficients of the drift have a uniform decay, and the metric converges to `b` at the phase, with
eight position derivatives. -/
structure FixedRowsCoefficients (r : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (S : ℕ → Set ℝ) (D : ℕ → Fin 3 → CT → ℝ)
    (g : ℕ → Fin 3 → Fin 3 → CT → ℝ) : Prop where
  drift_smooth : ∀ n i, ContDiff ℝ ∞ (D n i)
  metric_smooth : ∀ n i j, ContDiff ℝ ∞ (g n i j)
  drift_support : ∀ n i a, HasCompactSupport (D n i ∘ scalarSliceMap a)
  metric_support : ∀ n i j a,
    HasCompactSupport ((fun x ↦ g n i j x - if i = j then 1 else 0) ∘ scalarSliceMap a)
  drift_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t ∈ S n, ∀ i,
    FixedRowsAmp C fun z _ ↦ scalarSpatialFourier (fun x ↦ (D n i x : ℂ)) (t, z)
  metric_tendsto : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ S n, ∃ G : Space → Space →L[ℝ] Space,
    (∀ i j y, g n i j (scalarSliceMap t y) = G y (EuclideanSpace.single j 1) i) ∧ ContDiff ℝ 8 G ∧
      (∀ y, r ≤ ‖y‖ → G y = ContinuousLinearMap.id ℝ Space) ∧
      ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ G y - b (phase n t, y)) y‖ ≤ ε

/-- A comparison metric which is smooth and elliptic on the torus of phases, with common constants. -/
theorem exists_fixedRowsFrame {outer c : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) :
    ∃ β : ℝ, 1 ≤ β ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 → κ ≤ c → FixedRowsFrame outer κ β B := by
  obtain ⟨β, hβ⟩ := (isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) (outer + 1))).exists_bound_of_continuousOn hB.continuous.continuousOn
  refine ⟨max β 1, le_max_right _ _, fun {κ} hκ hκ₁ hκc ↦ ⟨ho, hκ, hκ₁, le_max_right _ _, hB,
    fun p hp y v ↦ (mul_le_mul_of_nonneg_right hκc (sq_nonneg _)).trans (hEll p hp y v),
    fun p hp y hy v ↦ ?_⟩⟩
  refine (real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖v‖ * (max β 1 * ‖v‖) := mul_le_mul_of_nonneg_left (((B (p, y)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hβ (p, y) ⟨hp, hy⟩).trans (le_max_left _ _)) (norm_nonneg _)))
      (norm_nonneg _)
    _ = max β 1 * ‖v‖ ^ 2 := by ring

/-- A bounded range of a continuous periodic profile of matrices. -/
theorem exists_fixedRows_profile_bound {R : ℝ → CMat} (hR : Continuous R)
    (hper : Periodic R (2 * Real.pi)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t i j, ‖R t i j‖ ≤ C := by
  have h (i j : Fin 2) : ∃ C : ℝ, ∀ t, ‖R t i j‖ ≤ C := by
    have hp : Periodic (fun t ↦ R t i j) (2 * Real.pi) := fun t ↦ congrFun (congrFun (hper t) i) j
    obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne'
      ((continuous_apply j).comp ((continuous_apply i).comp hR))).exists_norm_le
    exact ⟨C, fun t ↦ hC _ (mem_range_self t)⟩
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _,
    fun t i j ↦ (hC i j t).trans ((le_abs_self _).trans ?_)⟩
  exact (Finset.single_le_sum (f := fun j ↦ |C i j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |C i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- A small parameter for finitely many linear conditions. -/
theorem exists_fixedRows_small (c : Fin 4 → ℝ) {e : ℝ} (he : 0 < e) {κ : ℝ} (hκ : 0 < κ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ κ ∧ ∀ i, c i * x ≤ e := by
  have hS : 0 < 1 + ∑ i, |c i| := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  refine ⟨min κ (e / (1 + ∑ i, |c i|)), lt_min hκ (div_pos he hS), min_le_left _ _, fun i ↦ ?_⟩
  have h₁ : |c i| ≤ 1 + ∑ i, |c i| := (Finset.single_le_sum (f := fun i ↦ |c i|)
    (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hx : 0 ≤ min κ (e / (1 + ∑ i, |c i|)) := (lt_min hκ (div_pos he hS)).le
  calc
    _ ≤ |c i| * min κ (e / (1 + ∑ i, |c i|)) := mul_le_mul_of_nonneg_right (le_abs_self _) hx
    _ ≤ (1 + ∑ i, |c i|) * (e / (1 + ∑ i, |c i|)) := mul_le_mul h₁ (min_le_right _ _) hx hS.le
    _ = e := mul_div_cancel₀ e hS.ne'

/-- The norm of a combination of two square integrable functions. -/
theorem fixedRows_lpNorm_combination {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) {c d K : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hfK : lpNorm f 2 μ ≤ K)
    (hgK : lpNorm g 2 μ ≤ K) :
    MemLp (fun t ↦ c * f t + d * g t) 2 μ ∧ lpNorm (fun t ↦ c * f t + d * g t) 2 μ ≤ (c + d) * K := by
  have h {f : ℝ → ℝ} (hf : MemLp f 2 μ) {c : ℝ} (hc : 0 ≤ c) (hfK : lpNorm f 2 μ ≤ K) :
      MemLp (fun t ↦ c * f t) 2 μ ∧ lpNorm (fun t ↦ c * f t) 2 μ ≤ c * K := by
    refine ⟨hf.const_mul c, ?_⟩
    change lpNorm (c • f) 2 μ ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hfK hc
  obtain ⟨h₁, h₂⟩ := h hf hc hfK
  obtain ⟨h₃, h₄⟩ := h hg hd hgK
  exact ⟨h₁.add h₃, (lpNorm_add_le h₁ (by norm_num)).trans ((add_le_add h₂ h₄).trans_eq (add_mul _ _ _).symm)⟩

/-- Position derivatives of a difference. -/
theorem fixedRows_jet_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space → F} (hf : ContDiff ℝ 8 f) (hg : ContDiff ℝ 8 g) {A C : ℝ} {y : Space} {n : ℕ}
    (hn : n ≤ 8) (hA : ‖iteratedFDeriv ℝ n f y‖ ≤ A) (hC : ‖iteratedFDeriv ℝ n g y‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y - g y) y‖ ≤ A + C := by
  have hn' : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
  have h : iteratedFDeriv ℝ n (fun y ↦ f y - g y) y = iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n g y :=
    iteratedFDeriv_sub_apply (hf.of_le hn').contDiffAt (hg.of_le hn').contDiffAt
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add hA hC)

theorem fixedRows_jet_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F)
    (y : Space) (n : ℕ) : ‖iteratedFDeriv ℝ n (fun _ : Space ↦ c) y‖ ≤ ‖c‖ := by
  by_cases hn : n = 0
  · subst hn
    exact (norm_iteratedFDeriv_zero).le
  · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- The smooth metric for a given accuracy. Its position derivatives have a bound `L` which does not
depend on the accuracy. -/
theorem exists_fixedRows_approximation {κ r : ℝ} (hκ₁ : κ ≤ 1)
    {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hb : FixedRowsLimit κ r b) :
    ∃ L : ℝ, ∀ x : ℝ, 0 < x → x ≤ κ / 2 →
      ∃ (b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (C : ℝ), FixedRowsSmoothMetric κ C b' ∧
        (∀ p y, r + 1 ≤ ‖y‖ → b' (p, y) = ContinuousLinearMap.id ℝ Space) ∧
        (∀ p ∈ weylPhaseTorus, ∀ y, ∀ n ≤ 8,
          ‖iteratedFDeriv ℝ n (fun x ↦ b' (p, x) - b (p, x)) y‖ ≤ x) ∧
        ∀ p ∈ weylPhaseTorus, ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n (fun y ↦ b' (p, y)) y‖ ≤ L := by
  let I := ContinuousLinearMap.id ℝ Space
  obtain ⟨L, hL₀, hL⟩ := exists_fixedRows_jet_bound (k := 8) (f := fun x ↦ b x - I)
    (hb.smooth.sub contDiff_const) (r := r) fun p y hy ↦ by rw [hb.exterior p y hy, sub_self]
  refine ⟨1 + (L + ‖-I‖), fun x hx hxκ ↦ ?_⟩
  obtain ⟨b', C, h₁, h₂, h₃⟩ := exists_fixedRowsSmoothMetric hb.smooth hb.exterior hb.lower hx hxκ
  refine ⟨b', C, h₁, h₂, h₃, fun p hp n hn y ↦ ?_⟩
  have hbp : ContDiff ℝ 8 fun y ↦ b (p, y) := hb.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hbp' : ContDiff ℝ 8 fun y ↦ b' (p, y) :=
    (contDiff_infty.mp h₁.smooth 8).comp (contDiff_const.prodMk contDiff_id)
  have hb₁ : ‖iteratedFDeriv ℝ n (fun y ↦ b (p, y)) y‖ ≤ L + ‖-I‖ := by
    have := fixedRows_jet_sub (hbp.sub (contDiff_const (c := I))) (contDiff_const (c := -I)) hn
      (hL p hp n hn y) (fixedRows_jet_const (-I) y n)
    simpa only [sub_neg_eq_add, sub_add_cancel] using this
  have hb₂ : ‖iteratedFDeriv ℝ n (fun y ↦ -b (p, y)) y‖ ≤ L + ‖-I‖ := by
    have e : iteratedFDeriv ℝ n (fun y ↦ -b (p, y)) y = -iteratedFDeriv ℝ n (fun y ↦ b (p, y)) y :=
      iteratedFDeriv_neg_apply
    rwa [e, norm_neg]
  have := fixedRows_jet_sub (hbp'.sub hbp) hbp.neg hn
    ((h₃ p hp y n hn).trans (hxκ.trans (by linarith : κ / 2 ≤ 1))) hb₂
  simpa only [sub_neg_eq_add, sub_add_cancel] using this


end NLW

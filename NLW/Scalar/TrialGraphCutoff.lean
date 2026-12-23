module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Nat.Choose.Sum

/-! # The earlier-time cutoff for the trial graph -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- A smooth time cutoff with a zero collar at the left endpoint of the trial tail. -/
@[expose] noncomputable def trialGraphCutoff (a : ℝ) : ℝ :=
  Real.smoothTransition (2 * a + 1)

/-- The cutoff vanishes on the entire zero collar, including its right endpoint. -/
theorem trialGraphCutoff_eq_zero {a : ℝ} (ha : a ≤ -(1 / 2 : ℝ)) :
    trialGraphCutoff a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [ha])

/-- The cutoff is one at all nonnegative times. -/
theorem trialGraphCutoff_eq_one {a : ℝ} (ha : 0 ≤ a) : trialGraphCutoff a = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ha])

/-- The fixed cutoff is smooth. -/
theorem contDiff_trialGraphCutoff : ContDiff ℝ ∞ trialGraphCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem norm_iteratedFDeriv_trialGraphCutoff_bounded (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ i : ℕ, i ≤ N → ∀ a, ‖iteratedFDeriv ℝ i trialGraphCutoff a‖ ≤ K := by
  have hbounded (i : ℕ) :
      ∃ B : ℝ, 1 ≤ B ∧ ∀ a, ‖iteratedFDeriv ℝ i trialGraphCutoff a‖ ≤ B := by
    obtain ⟨b, hb⟩ := (isCompact_Icc (α := ℝ) (a := -(1 / 2 : ℝ)) (b := 0)).bddAbove_image
      (contDiff_trialGraphCutoff.continuous_iteratedFDeriv (m := i) (by simp)).norm.continuousOn
    refine ⟨max 1 b, le_max_left _ _, fun a => ?_⟩
    by_cases hleft : a < -(1 / 2 : ℝ)
    · have h : trialGraphCutoff =ᶠ[𝓝 a] fun _ => 0 :=
        Filter.Eventually.mono (Iio_mem_nhds hleft) fun _ hx => trialGraphCutoff_eq_zero (le_of_lt hx)
      rw [(h.iteratedFDeriv ℝ i).self_of_nhds]
      cases i with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using
          (zero_le_one.trans (le_max_left (1 : ℝ) b))
      | succ i => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
          (zero_le_one.trans (le_max_left (1 : ℝ) b))
    by_cases hright : 0 < a
    · have h : trialGraphCutoff =ᶠ[𝓝 a] fun _ => 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hright) fun _ hx => trialGraphCutoff_eq_one (le_of_lt hx)
      rw [(h.iteratedFDeriv ℝ i).self_of_nhds]
      cases i with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_one] using le_max_left (1 : ℝ) b
      | succ i => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
          (zero_le_one.trans (le_max_left (1 : ℝ) b))
    exact (hb (mem_image_of_mem _ ⟨le_of_not_gt hleft, le_of_not_gt hright⟩)).trans
      (le_max_right _ _)
  choose B hB hderiv using hbounded
  let K := ∑ i ∈ Finset.range (N + 1), B i
  have hle (i : ℕ) (hi : i ≤ N) : B i ≤ K :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hB j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact ⟨K, (hB 0).trans (hle 0 (Nat.zero_le N)), fun i hi a => (hderiv i a).trans (hle i hi)⟩

/-- The closed time tail on which the original perturbation is specified. -/
@[expose] def trialGraphTail (E : Type*) : Set (ℝ × E) :=
  Ici (-1 : ℝ) ×ˢ univ

section Product

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiply the perturbation by the fixed time cutoff on the tail and patch by zero before it. -/
@[expose] noncomputable def trialGraphPerturbation (f : ℝ × E → F) (x : ℝ × E) : F :=
  if -1 ≤ x.1 then trialGraphCutoff x.1 • f x else 0

/-- The patched perturbation vanishes throughout the zero collar. -/
theorem trialGraphPerturbation_eq_zero (f : ℝ × E → F) {x : ℝ × E}
    (hx : x.1 ≤ -(1 / 2 : ℝ)) : trialGraphPerturbation f x = 0 := by
  rw [trialGraphPerturbation, trialGraphCutoff_eq_zero hx, zero_smul, ite_self]

/-- The patched perturbation agrees with the original one at nonnegative times. -/
theorem trialGraphPerturbation_eq_self (f : ℝ × E → F) {x : ℝ × E}
    (hx : 0 ≤ x.1) : trialGraphPerturbation f x = f x := by
  have htail : -1 ≤ x.1 := by linarith only [hx]
  simp [trialGraphPerturbation, htail, trialGraphCutoff_eq_one hx]

/-- On the closed tail the patch is the product of the cutoff and the perturbation. -/
theorem trialGraphPerturbation_eqOn (f : ℝ × E → F) :
    EqOn (trialGraphPerturbation f) (fun x => trialGraphCutoff x.1 • f x) (trialGraphTail E) := by
  intro x hx
  have htail : -1 ≤ x.1 := hx.1
  simp [trialGraphPerturbation, htail]

/-- The patch depends only on the values of the perturbation on the closed tail. -/
theorem trialGraphPerturbation_congr {f g : ℝ × E → F} (hfg : EqOn f g (trialGraphTail E)) :
    trialGraphPerturbation f = trialGraphPerturbation g := by
  funext x
  by_cases hx : -1 ≤ x.1
  · simp [trialGraphPerturbation, hx, hfg (show x ∈ trialGraphTail E from ⟨hx, mem_univ _⟩)]
  · simp [trialGraphPerturbation, hx]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Within-tail Fréchet derivatives are determined uniquely wherever they exist. -/
theorem uniqueDiffOn_trialGraphTail : UniqueDiffOn ℝ (trialGraphTail E) :=
  (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ

omit [NormedSpace ℝ E] in
private theorem trialGraphPerturbation_eventuallyEq_zero (f : ℝ × E → F) {x : ℝ × E}
    (hx : x.1 < -(1 / 2 : ℝ)) : trialGraphPerturbation f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx)] with y hy
  exact trialGraphPerturbation_eq_zero f (le_of_lt hy)

/-- Smoothness of every finite order is preserved by the zero patch, using only regularity
on the closed tail. The same statement applies to smooth perturbations. -/
theorem contDiff_trialGraphPerturbation {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (trialGraphTail E)) :
    ContDiff ℝ n (trialGraphPerturbation f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : -1 < x.1
  · have ht : trialGraphTail E ∈ 𝓝 x := by
      refine Filter.mem_of_superset
        (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)) ?_
      intro y hy
      exact ⟨le_of_lt hy, mem_univ _⟩
    have hc : ContDiff ℝ n (fun y : ℝ × E => trialGraphCutoff y.1) :=
      (contDiff_trialGraphCutoff.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst
    exact ((hc.contDiffOn.smul hf).congr (trialGraphPerturbation_eqOn f)).contDiffAt ht
  · exact contDiffAt_const.congr_of_eventuallyEq
      (trialGraphPerturbation_eventuallyEq_zero f (by linarith only [le_of_not_gt hx]))

private theorem norm_iteratedFDeriv_trialGraphCutoff_fst_le (i : ℕ) (x : ℝ × E) :
    ‖iteratedFDeriv ℝ i (fun y : ℝ × E => trialGraphCutoff y.1) x‖ ≤
      ‖iteratedFDeriv ℝ i trialGraphCutoff x.1‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  change ‖iteratedFDeriv ℝ i (trialGraphCutoff ∘ L) x‖ ≤
    ‖iteratedFDeriv ℝ i trialGraphCutoff (L x)‖
  rw [L.iteratedFDeriv_comp_right contDiff_trialGraphCutoff x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _ : Fin i, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

end Product

/-- A single constant controls all global derivative norms through order `N` by the
corresponding uniform bound on the closed tail. The constant depends only on `N`. -/
theorem exists_trialGraphPerturbation_derivative_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : ℝ × E → F} {M : ℝ},
        ContDiffOn ℝ N f (trialGraphTail E) →
        (∀ i : ℕ, i ≤ N → ∀ x ∈ trialGraphTail E,
          ‖iteratedFDerivWithin ℝ i f (trialGraphTail E) x‖ ≤ M) →
        ∀ i : ℕ, i ≤ N → ∀ x, ‖iteratedFDeriv ℝ i (trialGraphPerturbation f) x‖ ≤ C * M := by
  obtain ⟨K, hK, hcutoff⟩ := norm_iteratedFDeriv_trialGraphCutoff_bounded N
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨2 ^ N * K, mul_pos (pow_pos zero_lt_two _) (zero_lt_one.trans_le hK), ?_⟩
  intro E F _ _ _ _ f M hf hM i hi x
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le N) (0, 0)
    ⟨neg_nonpos.mpr zero_le_one, mem_univ _⟩)
  by_cases hx : x ∈ trialGraphTail E
  · have hu : UniqueDiffOn ℝ (trialGraphTail E) := uniqueDiffOn_trialGraphTail
    have hi' : (i : ℕ∞ω) ≤ N := by exact_mod_cast hi
    have hc : ContDiff ℝ ∞ (fun y : ℝ × E => trialGraphCutoff y.1) :=
      contDiff_trialGraphCutoff.comp contDiff_fst
    have hpatch : ContDiff ℝ (N : ℕ) (trialGraphPerturbation f) :=
      contDiff_trialGraphPerturbation (n := (N : ℕ∞)) hf
    have hcut (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDerivWithin ℝ j (fun y : ℝ × E => trialGraphCutoff y.1)
          (trialGraphTail E) x‖ ≤ K := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hc.of_le (by simp)).contDiffAt hx]
      exact (norm_iteratedFDeriv_trialGraphCutoff_fst_le j x).trans (hcutoff j hj x.1)
    have hprod := norm_iteratedFDerivWithin_smul_le
      (hc.of_le (show (N : ℕ∞ω) ≤ ∞ by simp)).contDiffOn hf hu hx hi'
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hpatch.of_le hi').contDiffAt hx,
      iteratedFDerivWithin_congr (trialGraphPerturbation_eqOn f) hx i]
    calc
      _ ≤ _ := hprod
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * K * M := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hcut j hjN) (Nat.cast_nonneg _))
          (hM (i - j) ((Nat.sub_le _ _).trans hi) x hx)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK₀)
      _ = 2 ^ i * K * M := by
        simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat]
      _ ≤ 2 ^ N * K * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hK₀) hM₀
  · have hleft : x.1 < -1 := lt_of_not_ge fun ht => hx ⟨ht, mem_univ _⟩
    have heq := trialGraphPerturbation_eventuallyEq_zero f
      (show x.1 < -(1 / 2 : ℝ) by linarith only [hleft])
    rw [(heq.iteratedFDeriv ℝ i).self_of_nhds]
    have hn := mul_nonneg (mul_nonneg (pow_nonneg zero_le_two N) hK₀) hM₀
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hn
    | succ i => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hn

end NLW

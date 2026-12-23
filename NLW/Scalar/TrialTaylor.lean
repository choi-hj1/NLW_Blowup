module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Taylor cancellation for trial-coefficient smoothing

Vanishing scalar moments cancel the polynomial part of a Banach-valued
Taylor expansion. The absolute moment of the kernel controls the remainder.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff BigOperators Nat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedDeriv_trial_affine {f : E → F} {j m : ℕ}
    (hf : ContDiff ℝ j f) (hm : m ≤ j) (x v : E) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ m f (x + t • v) (fun _ => v) := by
  let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hA (s : ℝ) : A s = s • v := rfl
  have hs : ContDiff ℝ j (fun y : E => f (x + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv m ((fun y : E => f (x + y)) ∘ A) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_right hs t (by exact_mod_cast hm : (m : ℕ∞ω) ≤ j),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp only [hA, one_smul]

/-- Taylor expansion along a line segment, with the remainder controlled by the
operator norm of the next total derivative. -/
theorem norm_trial_taylor_remainder_le {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (x v : E) {D : ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • v)‖ ≤ D) :
    ‖f (x + v) - (f x + ∑ m ∈ Finset.range n, ((↑(m + 1)! : ℝ)⁻¹) •
      iteratedFDeriv ℝ (m + 1) f x (fun _ => v))‖ ≤
      D * ‖v‖ ^ (n + 1) / (n ! : ℝ) := by
  let g : ℝ → F := fun t => f (x + t • v)
  have hg : ContDiff ℝ (n + 1 : ℕ) g := hf.comp (by fun_prop)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hder {m : ℕ} (hm : m ≤ n + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin m g (Icc 0 1) t =
        iteratedFDeriv ℝ m f (x + t • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le (by exact_mod_cast hm)).contDiffAt ht]
    exact iteratedDeriv_trial_affine hf hm x v t
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) g (Icc 0 1) t‖ ≤ D * ‖v‖ ^ (n + 1) := by
    rw [hder le_rfl ht]
    have hop := (iteratedFDeriv ℝ (n + 1) f (x + t • v)).le_opNorm (fun _ => v)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hD t ht) (pow_nonneg (norm_nonneg _) _))
  have h := taylor_mean_remainder_bound (n := n) hg.contDiffOn
    (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb
  have htaylor : taylorWithinEval g n (Icc 0 1) 0 1 =
      f x + ∑ m ∈ Finset.range n, ((↑(m + 1)! : ℝ)⁻¹) •
        iteratedFDeriv ℝ (m + 1) f x (fun _ => v) := by
    rw [taylor_within_apply, Finset.sum_range_succ', add_comm]
    simp only [sub_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDerivWithin_zero, one_smul]
    congr 1
    · simp only [g, zero_smul, add_zero]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [hder (Nat.le_succ_of_le (Finset.mem_range.mp hm)) (left_mem_Icc.mpr zero_le_one),
        zero_smul, add_zero]
  simpa only [htaylor, sub_zero, one_pow, mul_one, g, one_smul] using h

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [CompleteSpace F]

/-- Vanishing scalar diagonal moments through degree `n`. -/
@[expose] def HasVanishingTrialMoments (μ : Measure E) (K : E → ℝ) (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n →
    ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ,
      ∫ y, K y * L (fun _ => y) ∂μ = 0

/-- A real kernel integrated against translated values at radius `r`. -/
@[expose] noncomputable def trialSmooth (μ : Measure E) (K : E → ℝ) (r : ℝ)
    (f : E → F) (x : E) : F :=
  ∫ y, K y • f (x - r • y) ∂μ

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
private theorem integrable_trial_moment {K : E → ℝ} {m N : ℕ}
    (hK : Integrable K μ) (hN : Integrable (fun y => ‖K y‖ * ‖y‖ ^ N) μ)
    (hm : m ≤ N) : Integrable (fun y => ‖K y‖ * ‖y‖ ^ m) μ := by
  refine (hK.norm.add hN).mono'
    (hK.norm.aestronglyMeasurable.mul (continuous_norm.pow m).aestronglyMeasurable) ?_
  apply ae_of_all
  intro y
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  change ‖K y‖ * ‖y‖ ^ m ≤ ‖K y‖ + ‖K y‖ * ‖y‖ ^ N
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact (pow_le_one₀ (norm_nonneg _) hy).trans
      (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
  · exact (pow_le_pow_right₀ hy.le hm).trans (le_add_of_nonneg_left zero_le_one)

omit [CompleteSpace F] in
private theorem integrable_trial_diagonal {K : E → ℝ} {m : ℕ}
    (hK : Integrable K μ) (hm : Integrable (fun y => ‖K y‖ * ‖y‖ ^ m) μ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) :
    Integrable (fun y => K y • L (fun _ => y)) μ := by
  refine (hm.const_mul ‖L‖).mono' (hK.aestronglyMeasurable.smul
    (L.coe_continuous.comp (continuous_pi fun _ => continuous_id)).aestronglyMeasurable) ?_
  apply ae_of_all
  intro y
  have hop := L.le_opNorm (fun _ => y)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
  rw [norm_smul, mul_left_comm ‖L‖]
  exact mul_le_mul_of_nonneg_left hop (norm_nonneg _)

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Scalar diagonal cancellation implies cancellation in every real Banach target. -/
theorem HasVanishingTrialMoments.integral_smul_diagonal_eq_zero
    {K : E → ℝ} {n m : ℕ} (hc : HasVanishingTrialMoments μ K n)
    (hm₀ : 0 < m) (hmn : m ≤ n)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (hi : Integrable (fun y => K y • L (fun _ => y)) μ) :
    ∫ y, K y • L (fun _ => y) ∂μ = 0 := by
  obtain ⟨ell, _, hell⟩ := exists_dual_vector'' ℝ (∫ y, K y • L (fun _ => y) ∂μ)
  change ell (∫ y, K y • L (fun _ => y) ∂μ) = ‖∫ y, K y • L (fun _ => y) ∂μ‖ at hell
  apply norm_eq_zero.mp
  rw [← hell, ← ell.integral_comp_comm hi]
  simpa only [map_smul, smul_eq_mul, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    using hc m hm₀ hmn (ell.compContinuousMultilinearMap L)

/-- The smoothing error is bounded by the absolute moment of order `n + 1` times
the total derivative bound and the radius to power `n + 1`. The estimate also
applies to a mass-zero kernel, such as a differentiated smoothing kernel. -/
theorem norm_trialSmooth_sub_mass_smul_le {K : E → ℝ} {f : E → F} {n : ℕ}
    {D a r : ℝ} (hK : Integrable K μ) (ha : ∫ y, K y ∂μ = a)
    (hM : Integrable (fun y => ‖K y‖ * ‖y‖ ^ (n + 1)) μ)
    (hc : HasVanishingTrialMoments μ K n) (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ D) (x : E) :
    ‖trialSmooth μ K r f x - a • f x‖ ≤
      (D / (n ! : ℝ) * (∫ y, ‖K y‖ * ‖y‖ ^ (n + 1) ∂μ)) * ‖r‖ ^ (n + 1) := by
  let L (m : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F :=
    ((↑(m + 1)! : ℝ)⁻¹) • (iteratedFDeriv ℝ (m + 1) f x).compContinuousLinearMap
      (fun _ => (-r) • ContinuousLinearMap.id ℝ E)
  let T (y : E) := f x + ∑ m ∈ Finset.range n, L m (fun _ => y)
  let B := D / (n ! : ℝ) * ‖r‖ ^ (n + 1)
  have herr (y : E) : ‖f (x - r • y) - T y‖ ≤ B * ‖y‖ ^ (n + 1) := by
    have h := norm_trial_taylor_remainder_le hf x ((-r) • y) (fun t _ => hD _)
    rw [neg_smul, ← sub_eq_add_neg, norm_neg, norm_smul, mul_pow] at h
    convert h using 1
    · simp only [T, L, smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.id_apply, neg_smul, neg_apply]
    · unfold B
      ring
  have hdiag (m : ℕ) (hm : m ∈ Finset.range n) :
      Integrable (fun y => K y • L m (fun _ => y)) μ :=
    integrable_trial_diagonal hK
      (integrable_trial_moment hK hM (Nat.le_succ_of_le (Finset.mem_range.mp hm))) (L m)
  have heval (y : E) : K y • T y =
      K y • f x + ∑ m ∈ Finset.range n, K y • L m (fun _ => y) := by
    simp only [T, smul_add, Finset.smul_sum]
  have hconst : Integrable (fun y => K y • f x) μ := hK.smul_const _
  have hTi : Integrable (fun y => K y • T y) μ := by
    simp_rw [heval]
    exact hconst.add (integrable_finsetSum _ hdiag)
  have hTint : ∫ y, K y • T y ∂μ = a • f x := by
    simp_rw [heval]
    rw [integral_add hconst (integrable_finsetSum _ hdiag), integral_finsetSum _ hdiag,
      integral_smul_const, ha]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun m hm => ?_)
    exact hc.integral_smul_diagonal_eq_zero (Nat.succ_pos _) (Finset.mem_range.mp hm)
      (L m) (hdiag m hm)
  have hTc : Continuous T := continuous_const.add
    (continuous_finsetSum _ fun m _ => (L m).coe_continuous.comp (continuous_pi fun _ => continuous_id))
  have hfc : Continuous (fun y => f (x - r • y)) :=
    hf.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id))
  have hbound : ∀ᵐ y ∂μ, ‖K y • (f (x - r • y) - T y)‖ ≤
      B * (‖K y‖ * ‖y‖ ^ (n + 1)) := ae_of_all _ fun y => by
    rw [norm_smul, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (herr y) (norm_nonneg _)
  have hrem := (hM.const_mul B).mono'
    (hK.aestronglyMeasurable.smul (hfc.sub hTc).aestronglyMeasurable) hbound
  have hconv : Integrable (fun y => K y • f (x - r • y)) μ := by
    convert hrem.add hTi using 1
    funext y
    change K y • f (x - r • y) = K y • (f (x - r • y) - T y) + K y • T y
    rw [smul_sub, sub_add_cancel]
  calc
    ‖trialSmooth μ K r f x - a • f x‖ = ‖∫ y, K y • (f (x - r • y) - T y) ∂μ‖ := by
      simp only [trialSmooth, smul_sub, integral_sub hconv hTi, hTint]
    _ ≤ ∫ y, B * (‖K y‖ * ‖y‖ ^ (n + 1)) ∂μ :=
      norm_integral_le_of_norm_le (hM.const_mul B) hbound
    _ = _ := by rw [integral_const_mul]; unfold B; ring

/-- At radius `√H`, a unit-mass kernel with moments through degree `n` canceled
gives an error of order `(√H) ^ (n + 1)`. This holds for volume in particular. -/
theorem norm_trialSmooth_sqrt_sub_le {K : E → ℝ} {f : E → F} {n : ℕ}
    {D H : ℝ} (ha : ∫ y, K y ∂μ = 1)
    (hM : Integrable (fun y => ‖K y‖ * ‖y‖ ^ (n + 1)) μ)
    (hc : HasVanishingTrialMoments μ K n) (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ D) (x : E) :
    ‖trialSmooth μ K (Real.sqrt H) f x - f x‖ ≤
      (D / (n ! : ℝ) * (∫ y, ‖K y‖ * ‖y‖ ^ (n + 1) ∂μ)) * Real.sqrt H ^ (n + 1) := by
  simpa only [one_smul, Real.norm_of_nonneg (Real.sqrt_nonneg H)] using
    norm_trialSmooth_sub_mass_smul_le (r := Real.sqrt H) (integrable_of_integral_eq_one ha) ha hM hc hf hD x

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace F] in
/-- Taking derivatives of the derivative tensor preserves the operator norm
of the corresponding higher total derivative. -/
theorem norm_iteratedFDeriv_iteratedFDeriv_trial (f : E → F) (i j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (i + j) f x‖ := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add, norm_iteratedFDeriv_zero]
  | succ i ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih, Nat.add_right_comm, Nat.add_assoc]

omit [CompleteSpace F] in
/-- For a compactly supported integrable kernel, derivatives in the translated
variable pass through the smoothing integral. -/
theorem iteratedFDeriv_trialSmooth [ProperSpace E]
    {K : E → ℝ} {f : E → F} {j : ℕ} {r : ℝ}
    (hK : Integrable K μ) (hsupp : HasCompactSupport K)
    (hf : ContDiff ℝ j f) (x : E) :
    iteratedFDeriv ℝ j (trialSmooth μ K r f) x =
      trialSmooth μ K r (iteratedFDeriv ℝ j f) x := by
  let s := Metric.ball x 1
  have hx : x ∈ s := Metric.mem_ball_self zero_lt_one
  have hs : IsOpen s := Metric.isOpen_ball
  let g (y : E) (z : E) := K y • f (z - r • y)
  have hg (y : E) : ContDiff ℝ j (g y) :=
    contDiff_const.smul (hf.comp (contDiff_id.sub contDiff_const))
  let p (z y : E) := ftaylorSeries ℝ (g y) z
  have hp (z y : E) (i : ℕ) (hi : i ≤ j) :
      p z y i = K y • iteratedFDeriv ℝ i f (z - r • y) := by
    have hf' : ContDiff ℝ i (fun z : E => f (z - r • y)) :=
      (hf.of_le (by exact_mod_cast hi)).comp (contDiff_id.sub contDiff_const)
    change iteratedFDeriv ℝ i (fun z => K y • f (z - r • y)) z = _
    rw [iteratedFDeriv_const_smul_apply' hf'.contDiffAt, iteratedFDeriv_comp_sub]
  have hcont (i : ℕ) (hi : i ≤ j) : Continuous (iteratedFDeriv ℝ i f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hi)
  have hb (i : ℕ) (hi : i ≤ j) : ∃ C : ℝ, ∀ z ∈ s, ∀ y ∈ tsupport K,
      ‖iteratedFDeriv ℝ i f (z - r • y)‖ ≤ C := by
    let A := Metric.closedBall x 1 ×ˢ tsupport K
    have hA : IsCompact A := (isCompact_closedBall x 1).prod hsupp
    have hq : Continuous (fun w : E × E => ‖iteratedFDeriv ℝ i f (w.1 - r • w.2)‖) :=
        ((hcont i hi).comp (continuous_fst.sub (continuous_const.smul continuous_snd))).norm
    obtain ⟨C, hC⟩ := hA.bddAbove_image hq.continuousOn
    exact ⟨C, fun z hz y hy => hC ⟨(z, y), ⟨Metric.ball_subset_closedBall hz, hy⟩, rfl⟩⟩
  let C (i : ℕ) := if hi : i ≤ j then (hb i hi).choose else 0
  have hseries : HasFTaylorSeriesUpToOn (j : ℕ∞ω)
      (trialSmooth μ K r f) (fun z i => ∫ y, p z y i ∂μ) s := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := fun z y => g y z)
      (bound := fun i y => C i * ‖K y‖) hs
    · intro z _ i hi
      have hi' : i ≤ j := by exact_mod_cast hi
      simp_rw [hp z _ i hi']
      exact hK.aestronglyMeasurable.smul
        ((hcont i hi').comp (continuous_const.sub (continuous_const.smul continuous_id))).aestronglyMeasurable
    · apply ae_of_all
      intro y z hz i hi
      have hi' : i ≤ j := by exact_mod_cast hi
      rw [hp z y i hi', norm_smul, mul_comm (C i)]
      by_cases hy : y ∈ tsupport K
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [C, dite_eq_left hi'] using (hb i hi').choose_spec z hz y hy) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]
    · intro i _
      exact hK.norm.const_mul (C i)
    · apply ae_of_all
      intro y
      exact (hasFTaylorSeriesUpToOn_univ_iff.mpr (hg y).ftaylorSeries).mono (subset_univ _)
  rw [← iteratedFDerivWithin_of_isOpen j hs hx,
    ← hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs.uniqueDiffOn hx]
  simp only [trialSmooth, hp x _ j le_rfl]

/-- The 800 canceled moments give the paper's `H ^ 400` bound when `0 ≤ H ≤ 1`. The constant uses
the absolute moment of order 801. -/
theorem norm_trialSmooth_sqrt_sub_le_H_pow_400 {K : E → ℝ} {f : E → F}
    {D H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (ha : ∫ y, K y ∂μ = 1)
    (hM : Integrable (fun y => ‖K y‖ * ‖y‖ ^ (801 : ℕ)) μ)
    (hc : HasVanishingTrialMoments μ K 800) (hf : ContDiff ℝ (801 : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ 801 f z‖ ≤ D) (x : E) :
    ‖trialSmooth μ K (Real.sqrt H) f x - f x‖ ≤
      (D / (800 ! : ℝ) * (∫ y, ‖K y‖ * ‖y‖ ^ (801 : ℕ) ∂μ)) * H ^ (400 : ℕ) := by
  have hpow : Real.sqrt H ^ (801 : ℕ) ≤ H ^ (400 : ℕ) := by
    calc
      Real.sqrt H ^ (801 : ℕ) ≤ Real.sqrt H ^ (2 * 400 : ℕ) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hH₁) (by decide)
      _ = H ^ (400 : ℕ) := by rw [pow_mul, Real.sq_sqrt hH]
  refine (norm_trialSmooth_sqrt_sub_le ha hM hc hf hD x).trans
    (mul_le_mul_of_nonneg_left hpow ?_)
  exact mul_nonneg (div_nonneg ((norm_nonneg _).trans (hD x)) (Nat.cast_nonneg _))
    (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

/-- The smoothing accuracy in the norm of the `j`-th derivative tensor follows
from a bound on the derivative of order `n + 1 + j` of the original function. -/
theorem norm_iteratedFDeriv_trialSmooth_sqrt_sub_le [ProperSpace E]
    {K : E → ℝ} {f : E → F} {n j : ℕ} {D H : ℝ}
    (hsupp : HasCompactSupport K) (ha : ∫ y, K y ∂μ = 1)
    (hM : Integrable (fun y => ‖K y‖ * ‖y‖ ^ (n + 1)) μ)
    (hc : HasVanishingTrialMoments μ K n) (hf : ContDiff ℝ (n + 1 + j : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (n + 1 + j) f z‖ ≤ D) (x : E) :
    ‖iteratedFDeriv ℝ j (trialSmooth μ K (Real.sqrt H) f) x - iteratedFDeriv ℝ j f x‖ ≤
      (D / (n ! : ℝ) * (∫ y, ‖K y‖ * ‖y‖ ^ (n + 1) ∂μ)) * Real.sqrt H ^ (n + 1) := by
  have hj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_add_left j (n + 1))
  rw [iteratedFDeriv_trialSmooth (integrable_of_integral_eq_one ha) hsupp hj]
  have hf' : ContDiff ℝ (n + 1 : ℕ) (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp only [Nat.cast_add, le_refl])
  exact norm_trialSmooth_sqrt_sub_le ha hM hc hf'
    (fun z => (norm_iteratedFDeriv_iteratedFDeriv_trial f (n + 1) j z).le.trans (hD z)) x

/-- With 800 vanishing moments, the `j`-th spatial derivative tensor has an
`H ^ 400` smoothing error controlled by the derivative of order `801 + j`. -/
theorem norm_iteratedFDeriv_trialSmooth_sqrt_sub_le_H_pow_400 [ProperSpace E]
    {K : E → ℝ} {f : E → F} {j : ℕ} {D H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hsupp : HasCompactSupport K) (ha : ∫ y, K y ∂μ = 1)
    (hM : Integrable (fun y => ‖K y‖ * ‖y‖ ^ (801 : ℕ)) μ)
    (hc : HasVanishingTrialMoments μ K 800) (hf : ContDiff ℝ (801 + j : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (801 + j) f z‖ ≤ D) (x : E) :
    ‖iteratedFDeriv ℝ j (trialSmooth μ K (Real.sqrt H) f) x - iteratedFDeriv ℝ j f x‖ ≤
      (D / (800 ! : ℝ) * (∫ y, ‖K y‖ * ‖y‖ ^ (801 : ℕ) ∂μ)) * H ^ (400 : ℕ) := by
  have hj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_add_left j 801)
  rw [iteratedFDeriv_trialSmooth (integrable_of_integral_eq_one ha) hsupp hj]
  have hf' : ContDiff ℝ (801 : ℕ) (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp only [Nat.cast_add, le_refl])
  exact norm_trialSmooth_sqrt_sub_le_H_pow_400 hH hH₁ ha hM hc hf'
    (fun z => (norm_iteratedFDeriv_iteratedFDeriv_trial f 801 j z).le.trans (hD z)) x

end NLW

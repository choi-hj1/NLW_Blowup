module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compact smooth kernels with vanishing moments

Lagrange interpolation at zero supplies the weights for a signed sum of dilations.
-/

public section

noncomputable section

open scoped BigOperators ContDiff
open Finset MeasureTheory Module

namespace NLW

/-- For any distinct real nodes, Lagrange weights reproduce evaluation at zero
on monomials of degree at most one less than the number of nodes. -/
theorem exists_lagrange_moment_weights {n : ℕ} {s : Fin (n + 1) → ℝ}
    (hs : Function.Injective s) :
    ∃ w : Fin (n + 1) → ℝ, ∀ j ≤ n, (∑ i, w i * s i ^ j) = (0 : ℝ) ^ j := by
  classical
  let basis (i : Fin (n + 1)) : Polynomial ℝ :=
    ∏ k ∈ univ.erase i, Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))
  have hself (i : Fin (n + 1)) : (basis i).eval (s i) = 1 := by
    simp only [basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    apply Finset.prod_eq_one
    intro k hk
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun he ↦ (mem_erase.mp hk).1 (hs he.symm)))
  have hother {i k : Fin (n + 1)} (hki : k ≠ i) : (basis i).eval (s k) = 0 := by
    simp only [basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨hki, mem_univ k⟩) (by rw [sub_self, mul_zero])
  have hdegree (i : Fin (n + 1)) : (basis i).natDegree ≤ n := by
    dsimp only [basis]
    calc
      _ ≤ ∑ k ∈ univ.erase i,
          (Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ ∈ univ.erase i, (1 : ℕ) :=
        Finset.sum_le_sum
          (f := fun k ↦
            (Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))).natDegree)
          (fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _))
      _ = n := by simp [card_erase_of_mem]
  refine ⟨fun i ↦ (basis i).eval 0, fun j hj ↦ ?_⟩
  let p : Polynomial ℝ := Polynomial.X ^ j - ∑ i, Polynomial.C (s i ^ j) * basis i
  have heval (k : Fin (n + 1)) : p.eval (s k) = 0 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single k]
    · rw [hself, mul_one, sub_self]
    · intro i _ hik
      rw [hother hik.symm, mul_zero]
    · simp
  have hpdegree : p.natDegree ≤ n := by
    have hsum : (∑ i, Polynomial.C (s i ^ j) * basis i).natDegree ≤ n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hdegree i)
    simpa only [p, max_self] using
      Polynomial.natDegree_sub_le_of_le ((Polynomial.natDegree_X_pow_le j).trans hj) hsum
  have hp : p = 0 := by
    by_contra hp
    have hc : (univ.image s).card ≤ p.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      change x ∈ univ.image s at hx
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      exact (Polynomial.mem_roots hp).mpr (heval k)
    rw [card_image_of_injective _ hs, card_univ, Fintype.card_fin] at hc
    exact (Nat.not_succ_le_self n) (hc.trans hpdegree)
  have hzero := congrArg (Polynomial.eval 0) hp
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at hzero
  simpa only [mul_comm] using (sub_eq_zero.mp hzero).symm

/-- For any positive bound, choose distinct positive scales at most that bound and weights
of total mass one that cancel all powers from one through the specified order. -/
theorem exists_trial_moment_weights_le (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ s w : Fin (n + 1) → ℝ, Function.Injective s ∧ (∀ i, 0 < s i ∧ s i ≤ b) ∧
      (∑ i, w i) = 1 ∧ ∀ j, 1 ≤ j → j ≤ n → (∑ i, w i * s i ^ j) = 0 := by
  let s (i : Fin (n + 1)) : ℝ := (b / (n + 1 : ℝ)) * (i.val + 1 : ℝ)
  have ha : 0 < b / (n + 1 : ℝ) := div_pos hb (by positivity)
  have hs : Function.Injective s := by
    intro i k hik
    apply Fin.ext
    exact_mod_cast add_right_cancel (mul_left_cancel₀ ha.ne' hik)
  obtain ⟨w, hw⟩ := exists_lagrange_moment_weights hs
  refine ⟨s, w, hs, ?_, ?_, ?_⟩
  · intro i
    refine ⟨mul_pos ha (by positivity), ?_⟩
    calc
      s i ≤ (b / (n + 1 : ℝ)) * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) ha.le
      _ = b := div_mul_cancel₀ _ (by positivity)
  · simpa only [pow_zero, mul_one] using hw 0 (Nat.zero_le n)
  · intro j hj hjn
    simpa only [zero_pow (by omega : j ≠ 0)] using hw j hjn

/-- Distinct scales in the interval `(0, 1]` give a mass-one combination
that cancels all powers from one through the specified order. -/
theorem exists_trial_moment_weights (n : ℕ) :
    ∃ s w : Fin (n + 1) → ℝ, Function.Injective s ∧ (∀ i, 0 < s i ∧ s i ≤ 1) ∧
      (∑ i, w i) = 1 ∧ ∀ j, 1 ≤ j → j ≤ n → (∑ i, w i * s i ^ j) = 0 :=
  exists_trial_moment_weights_le n zero_lt_one

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescale a bump by a scale `s`, with the reciprocal Jacobian as normalization. -/
@[expose] def dilateTrialBump (s : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (s ^ finrank ℝ E)⁻¹ * f (s⁻¹ • x)

/-- The weighted sum of the normalized dilations of a bump. -/
@[expose] def trialMomentKernel {n : ℕ} (s w : Fin (n + 1) → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, w i * dilateTrialBump (s i) f x

/-- Dilation of a smooth bump is smooth. -/
theorem contDiff_dilateTrialBump {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ (dilateTrialBump s f) := by
  unfold dilateTrialBump
  exact contDiff_const.mul (hf.comp (contDiff_id.const_smul _))

/-- A positive dilation multiplies the support radius by its scale. -/
theorem tsupport_dilateTrialBump_subset {f : E → ℝ} {R s : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 R) (hs : 0 < s) :
    tsupport (dilateTrialBump s f) ⊆ Metric.closedBall 0 (s * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change dilateTrialBump s f x ≠ 0 at hx
  have hfx : f (s⁻¹ • x) ≠ 0 := fun h ↦ hx (by simp only [dilateTrialBump, h, mul_zero])
  have hnorm := mem_closedBall_zero_iff.mp (hf (subset_closure hfx))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_eq_div, div_le_iff₀ hs] at hnorm
  exact mem_closedBall_zero_iff.mpr (by simpa only [mul_comm] using hnorm)

/-- The diagonal of a continuous multilinear form is homogeneous of degree equal to its arity. -/
theorem multilinear_diagonal_smul {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ) (s : ℝ) (x : E) :
    A (fun _ ↦ s • x) = s ^ j * A (fun _ ↦ x) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    A.map_smul_univ (fun _ ↦ s) (fun _ ↦ x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A normalized dilation multiplies a moment by the corresponding power of its scale. -/
theorem integral_mul_dilateTrialBump {s : ℝ} (hs : 0 < s) (j : ℕ) (f g : E → ℝ)
    (hg : ∀ x, g (s • x) = s ^ j * g x) :
    (∫ x, g x * dilateTrialBump s f x ∂μ) = s ^ j * ∫ x, g x * f x ∂μ := by
  have hfun (x : E) : g x * dilateTrialBump s f x =
      ((s ^ finrank ℝ E)⁻¹ * s ^ j) * (g (s⁻¹ • x) * f (s⁻¹ • x)) := by
    have he := hg (s⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at he
    rw [dilateTrialBump, he]
    ring
  simp_rw [hfun]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x ↦ g x * f x) hs.le, smul_eq_mul]
  field_simp [pow_ne_zero _ hs.ne']

/-- From an arbitrary compactly supported smooth bump of mass one, construct a signed sum
of distinct positive dilations with topological support in the open unit ball, mass one,
and vanishing diagonal multilinear moments of orders one through `n`. -/
theorem exists_trial_moment_kernel (n : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfm : (∫ x, f x ∂μ) = 1) :
    ∃ s w : Fin (n + 1) → ℝ,
      Function.Injective s ∧ (∀ i, 0 < s i ∧ s i ≤ 1) ∧
      (∑ i, w i) = 1 ∧ (∀ j, 1 ≤ j → j ≤ n → (∑ i, w i * s i ^ j) = 0) ∧
      ContDiff ℝ ∞ (trialMomentKernel s w f) ∧ HasCompactSupport (trialMomentKernel s w f) ∧
      tsupport (trialMomentKernel s w f) ⊆ Metric.ball 0 1 ∧
      (∫ x, trialMomentKernel s w f x ∂μ) = 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ,
        (∫ x, A (fun _ ↦ x) * trialMomentKernel s w f x ∂μ) = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hfc.isBounded
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  have hfr : tsupport f ⊆ Metric.closedBall 0 R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1))
  let b := min 1 ((1 / 2 : ℝ) / R)
  have hb : 0 < b := lt_min zero_lt_one (div_pos (by norm_num) hR)
  obtain ⟨s, w, hs, hsb, hw, hcancel⟩ := exists_trial_moment_weights_le n hb
  have hsupp (i : Fin (n + 1)) :
      tsupport (dilateTrialBump (s i) f) ⊆ Metric.closedBall 0 (1 / 2) :=
    (tsupport_dilateTrialBump_subset hfr (hsb i).1).trans
      (Metric.closedBall_subset_closedBall
        ((le_div_iff₀ hR).mp ((hsb i).2.trans (min_le_right _ _))))
  have hk : ContDiff ℝ ∞ (trialMomentKernel s w f) := by
    unfold trialMomentKernel
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_dilateTrialBump hf (s i))
  have hks : tsupport (trialMomentKernel s w f) ⊆ Metric.closedBall 0 (1 / 2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    have hi : dilateTrialBump (s i) f x = 0 :=
      not_not.mp (fun hi ↦ hn (hsupp i (subset_closure hi)))
    rw [hi, mul_zero]
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcompact : IsCompact (Metric.closedBall (0 : E) (1 / 2)) := isCompact_closedBall _ _
  have hint (j : ℕ) (g : E → ℝ) (hgc : Continuous g)
      (hg : ∀ (a : ℝ) (x : E), g (a • x) = a ^ j * g x) :
      (∫ x, g x * trialMomentKernel s w f x ∂μ) =
        (∑ i, w i * s i ^ j) * (∫ x, g x * f x ∂μ) := by
    have hterms (i : Fin (n + 1)) :
        Integrable (fun x ↦ w i * (g x * dilateTrialBump (s i) f x)) μ := by
      have hc : HasCompactSupport (dilateTrialBump (s i) f) :=
        hcompact.of_isClosed_subset isClosed_closure (hsupp i)
      have hcont : Continuous (fun x ↦ w i * (g x * dilateTrialBump (s i) f x)) :=
        continuous_const.mul (hgc.mul (contDiff_dilateTrialBump hf (s i)).continuous)
      exact hcont.integrable_of_hasCompactSupport hc.mul_left.mul_left
    have hsum (x : E) : g x * trialMomentKernel s w f x =
        ∑ i, w i * (g x * dilateTrialBump (s i) f x) := by
      rw [trialMomentKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun i _ ↦ hterms i), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_mul_dilateTrialBump μ (hsb i).1 j f g (hg (s i)),
      mul_assoc]
  refine ⟨s, w, hs, fun i ↦ ⟨(hsb i).1, (hsb i).2.trans (min_le_left _ _)⟩, hw, hcancel,
    hk, hcompact.of_isClosed_subset isClosed_closure hks,
    hks.trans (Metric.closedBall_subset_ball (by norm_num)), ?_, ?_⟩
  · simpa only [pow_zero, mul_one, one_mul, hw, hfm] using
      hint 0 (fun _ ↦ 1) continuous_const (fun a _ ↦ by rw [pow_zero, mul_one])
  · intro j hj hjn A
    rw [hint j (fun x ↦ A (fun _ ↦ x)) (A.cont.comp (continuous_pi fun _ ↦ continuous_id))
      (multilinear_diagonal_smul A), hcancel j hj hjn, zero_mul]

end Dilation

end NLW

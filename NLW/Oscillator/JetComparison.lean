module

public import NLW.Oscillator.LinearJet
public import NLW.Oscillator.IntegralGrowth

import NLW.Oscillator.LinearComparison
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Integral bounds for parameter jets of linear ODEs

Integrated operator norms control the parameter derivatives of the evolution with
fixed initial data. Integrated differences of the operator jets give Lipschitz
bounds for the corresponding differences of solution jets.
-/

public section

open Set MeasureTheory
open scoped BigOperators

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A uniform growth constant for all parameter derivatives through order `n`,
when each integrated operator jet norm is at most `M`. -/
@[expose] noncomputable def linearJetBound (n : ℕ) (M : ℝ) : ℝ :=
  (1 + Real.exp M * (2 ^ n * M)) ^ n * Real.exp M

/-- A uniform Lipschitz constant for all parameter derivatives through order `n`
with respect to the integrated operator jet norms. -/
@[expose] noncomputable def linearJetComparisonBound (n : ℕ) (M : ℝ) : ℝ :=
  (1 + Real.exp M * (2 ^ n * M)) ^ n *
    (Real.exp M * ((1 + 2 ^ n * M * linearJetBound n M) * Real.exp M +
      2 ^ n * linearJetBound n M))

private theorem norm_integral_mono_endpoint {F : Type*} [NormedAddCommGroup F]
    {a b t : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, ‖f s‖) ≤ ∫ s in a..b, ‖f s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => norm_nonneg (f s))
    (hf.norm.intervalIntegrable_of_Icc (ht.1.trans ht.2))

private theorem integrated_norm_sum_le {ι F : Type*} [NormedAddCommGroup F] {S : Finset ι} {f : ι → ℝ → F}
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ i ∈ S, ContinuousOn (f i) (Icc a b)) :
    (∫ t in a..b, ‖∑ i ∈ S, f i t‖) ≤ ∑ i ∈ S, ∫ t in a..b, ‖f i t‖ := by
  rw [← intervalIntegral.integral_finsetSum
    (fun i hi => (hf i hi).norm.intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab
    ((continuousOn_finsetSum _ hf).norm.intervalIntegrable_of_Icc hab)
    ((continuousOn_finsetSum _ (fun i hi => (hf i hi).norm)).intervalIntegrable_of_Icc hab)
    (fun t _ => norm_sum_le S (fun i => f i t))

private theorem sum_choose_positive_le (j : ℕ) :
    (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ)) ≤ 2 ^ j := by
  have h : (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ)) + 1 = 2 ^ j := by
    have heq := Nat.sum_range_choose j
    rw [Finset.sum_range_succ', Nat.choose_zero_right] at heq
    exact_mod_cast heq
  exact (le_add_of_nonneg_right zero_le_one).trans_eq h

omit [CompleteSpace E] in
private theorem integral_norm_linearJetForcing_le
    {a b u M B : ℝ} (hab : a ≤ b) {L : ℕ → ℝ → ℝ → E →L[ℝ] E}
    {J : ℕ → ℝ → ℝ → E} {j : ℕ}
    (hL : ∀ i ≤ j, ContinuousOn (L i u) (Icc a b))
    (hJ : ∀ i < j, ContinuousOn (J i u) (Icc a b))
    (hM : ∀ i ≤ j, (∫ t in a..b, ‖L i u t‖) ≤ M)
    (hB : 0 ≤ B) (hMB : 0 ≤ M * B)
    (hJB : ∀ i < j, ∀ t ∈ Icc a b, ‖J i u t‖ ≤ B) :
    (∫ t in a..b, ‖linearJetForcing L 0 J j u t‖) ≤ 2 ^ j * (M * B) := by
  let f (i : ℕ) (t : ℝ) :=
    (j.choose (i + 1) : ℝ) • L (i + 1) u t (J (j - (i + 1)) u t)
  have hc (i : ℕ) (hi : i ∈ Finset.range j) : ContinuousOn (f i) (Icc a b) := by
    have hi' := Finset.mem_range.mp hi
    exact ((hL _ (by omega)).clm_apply (hJ _ (by omega))).const_smul _
  simp only [linearJetForcing, Pi.zero_apply, add_zero]
  change (∫ t in a..b, ‖∑ i ∈ Finset.range j, f i t‖) ≤ _
  refine (integrated_norm_sum_le hab hc).trans ?_
  refine (Finset.sum_le_sum (g := fun i => (j.choose (i + 1) : ℝ) * (M * B)) ?_).trans ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hLi := hL (i + 1) (by omega)
    let c : ℝ := j.choose (i + 1)
    have hc₀ : 0 ≤ c := Nat.cast_nonneg _
    calc
      (∫ t in a..b, ‖f i t‖) ≤ ∫ t in a..b, (c * (B * ‖L (i + 1) u t‖)) := by
        apply intervalIntegral.integral_mono_on hab ((hc i hi).norm.intervalIntegrable_of_Icc hab)
          ((continuousOn_const.mul (continuousOn_const.mul hLi.norm)).intervalIntegrable_of_Icc hab)
        intro t ht
        simp only [f, norm_smul, Real.norm_eq_abs, ← show c = (j.choose (i + 1) : ℝ) from rfl,
          abs_of_nonneg hc₀]
        change _ ≤ c * (B * ‖L (i + 1) u t‖)
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left
          ((L (i + 1) u t).le_opNorm_of_le (hJB _ (by omega) t ht)) hc₀
      _ ≤ c * (M * B) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_comm M B]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hM _ (by omega)) hB) hc₀
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_choose_positive_le j) hMB

omit [CompleteSpace E] in
private theorem continuousOn_jetForcing {L : ℕ → ℝ → ℝ → E →L[ℝ] E}
    {J : ℕ → ℝ → ℝ → E} {a b u : ℝ} {j : ℕ}
    (hL : ∀ i ≤ j, ContinuousOn (L i u) (Icc a b))
    (hJ : ∀ i < j, ContinuousOn (J i u) (Icc a b)) :
    ContinuousOn (linearJetForcing L 0 J j u) (Icc a b) := by
  unfold linearJetForcing
  simp only [Pi.zero_apply, add_zero]
  apply continuousOn_finsetSum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact ((hL _ (by omega)).clm_apply (hJ _ (by omega))).const_smul _

private theorem jet_bound_of_step {a b A P : ℝ} {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hstep : ∀ j ≤ n, ∀ B : ℝ, 0 ≤ B →
      (∀ i < j, ∀ t ∈ Icc a b, f i t ≤ B) →
      ∀ t ∈ Icc a b, f j t ≤ A + P * B) :
    ∀ j ≤ n, ∀ t ∈ Icc a b, f j t ≤ (1 + P) ^ n * A := by
  have hbase : 1 ≤ 1 + P := le_add_of_nonneg_right hP
  have hpow (j : ℕ) : 0 ≤ (1 + P) ^ j := pow_nonneg (zero_le_one.trans hbase) _
  have hj (j : ℕ) : j ≤ n → ∀ t ∈ Icc a b, f j t ≤ (1 + P) ^ j * A := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero =>
        intro hj t ht
        simpa only [mul_zero, add_zero, pow_zero, one_mul] using
          hstep 0 hj 0 le_rfl (fun i hi => (Nat.not_lt_zero i hi).elim) t ht
      | succ j =>
        intro hj t ht
        have hlow (i : ℕ) (hi : i < j + 1) (s : ℝ) (hs : s ∈ Icc a b) :
            f i s ≤ (1 + P) ^ j * A :=
          (ih i hi (by omega) s hs).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (by omega)) hA)
        calc
          f (j + 1) t ≤ A + P * ((1 + P) ^ j * A) :=
            hstep _ hj _ (mul_nonneg (hpow j) hA) hlow t ht
          _ ≤ (1 + P) ^ j * A + P * ((1 + P) ^ j * A) :=
            add_le_add_left (le_mul_of_one_le_left hA (one_le_pow₀ hbase)) _
          _ = (1 + P) ^ (j + 1) * A := by rw [pow_succ]; ring
  exact fun j h t ht => (hj j h t ht).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase h) hA)

private theorem norm_linearJet_le
    {a b u M : ℝ} (hab : a ≤ b) (hM₀ : 0 ≤ M) {n : ℕ} {x : E}
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {J : ℕ → ℝ → ℝ → E}
    (hL : ∀ j ≤ n, ContinuousOn (L j u) (Icc a b))
    (hJ : ∀ j ≤ n, ContinuousOn (J j u) (Icc a b))
    (hinit : ∀ j ≤ n, J j u a = if j = 0 then x else 0)
    (hODE : ∀ j ≤ n, ∀ t ∈ Ioo a b, HasDerivAt (J j u)
      (L 0 u t (J j u t) + linearJetForcing L 0 J j u t) t)
    (hM : ∀ j ≤ n, (∫ t in a..b, ‖L j u t‖) ≤ M) :
    ∀ j ≤ n, ∀ t ∈ Icc a b, ‖J j u t‖ ≤ linearJetBound n M * ‖x‖ := by
  have hQ : 0 ≤ (2 : ℝ) ^ n * M := mul_nonneg (by positivity) hM₀
  have hE := (Real.exp_pos M).le
  have h := jet_bound_of_step (a := a) (b := b) (n := n) (f := fun j t => ‖J j u t‖)
    (mul_nonneg hE (norm_nonneg x)) (mul_nonneg hE hQ) ?_
  · simpa only [linearJetBound, mul_assoc] using h
  · intro j hj B hB hlow t ht
    have hLc (i : ℕ) (hi : i ≤ j) := hL i (hi.trans hj)
    have hJc (i : ℕ) (hi : i < j) := hJ i (hi.le.trans hj)
    have hf := continuousOn_jetForcing hLc hJc
    have hF := integral_norm_linearJetForcing_le hab hLc hJc
      (fun i hi => hM i (hi.trans hj)) hB (mul_nonneg hM₀ hB) hlow
    have hF' : (∫ s in a..t, ‖linearJetForcing L 0 J j u s‖) ≤ (2 ^ n * M) * B := by
      refine (norm_integral_mono_endpoint hf ht).trans (hF.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hM₀ hB)
    have hi : ‖J j u a‖ ≤ ‖x‖ := by
      rw [hinit j hj]
      split <;> simp only [le_refl, norm_zero, norm_nonneg]
    have he : Real.exp (∫ s in a..t, ‖L 0 u s‖) ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((norm_integral_mono_endpoint (hL 0 (Nat.zero_le n)) ht).trans
        (hM 0 (Nat.zero_le n)))
    calc
      ‖J j u t‖ ≤ (‖J j u a‖ + ∫ s in a..t, ‖linearJetForcing L 0 J j u s‖) *
          Real.exp (∫ s in a..t, ‖L 0 u s‖) :=
        norm_le_mul_exp_integral_of_hasDerivAt_linear (hJ j hj) (hL 0 (Nat.zero_le n))
          hf (hODE j hj) t ht
      _ ≤ (‖x‖ + (2 ^ n * M) * B) * Real.exp M :=
        mul_le_mul (add_le_add hi hF') he (Real.exp_pos _).le
          (add_nonneg (norm_nonneg _) (mul_nonneg hQ hB))
      _ = _ := by ring

omit [CompleteSpace E] in
private theorem linearJetForcing_sub {L K : ℕ → ℝ → ℝ → E →L[ℝ] E}
    {J Z : ℕ → ℝ → ℝ → E} (j : ℕ) (u t : ℝ) :
    linearJetForcing L 0 J j u t - linearJetForcing K 0 Z j u t =
      linearJetForcing L 0 (J - Z) j u t + linearJetForcing (L - K) 0 Z j u t := by
  simp only [linearJetForcing, Pi.zero_apply, add_zero, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, ← smul_add, map_sub]
  congr 1
  change _ = L (i + 1) u t (J (j - (i + 1)) u t) -
    L (i + 1) u t (Z (j - (i + 1)) u t) +
    (L (i + 1) u t (Z (j - (i + 1)) u t) - K (i + 1) u t (Z (j - (i + 1)) u t))
  abel

omit [CompleteSpace E] in
private theorem integral_norm_linearJetForcing_sub_le
    {a b u M δ B G : ℝ} {j : ℕ} (hab : a ≤ b)
    {L K : ℕ → ℝ → ℝ → E →L[ℝ] E} {J Z : ℕ → ℝ → ℝ → E}
    (hL : ∀ i ≤ j, ContinuousOn (L i u) (Icc a b))
    (hK : ∀ i ≤ j, ContinuousOn (K i u) (Icc a b))
    (hJ : ∀ i < j, ContinuousOn (J i u) (Icc a b))
    (hZ : ∀ i < j, ContinuousOn (Z i u) (Icc a b))
    (hM₀ : 0 ≤ M) (hδ₀ : 0 ≤ δ) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hM : ∀ i ≤ j, (∫ t in a..b, ‖L i u t‖) ≤ M)
    (hδ : ∀ i ≤ j, (∫ t in a..b, ‖L i u t - K i u t‖) ≤ δ)
    (hJZ : ∀ i < j, ∀ t ∈ Icc a b, ‖J i u t - Z i u t‖ ≤ B)
    (hZG : ∀ i < j, ∀ t ∈ Icc a b, ‖Z i u t‖ ≤ G) :
    (∫ t in a..b, ‖linearJetForcing L 0 J j u t - linearJetForcing K 0 Z j u t‖) ≤
      2 ^ j * (M * B) + 2 ^ j * (δ * G) := by
  have hJZc (i : ℕ) (hi : i < j) : ContinuousOn ((J - Z) i u) (Icc a b) :=
    (hJ i hi).sub (hZ i hi)
  have hLKc (i : ℕ) (hi : i ≤ j) : ContinuousOn ((L - K) i u) (Icc a b) :=
    (hL i hi).sub (hK i hi)
  let F := linearJetForcing L 0 (J - Z) j u
  let H := linearJetForcing (L - K) 0 Z j u
  have hFc : ContinuousOn F (Icc a b) := continuousOn_jetForcing hL hJZc
  have hHc : ContinuousOn H (Icc a b) := continuousOn_jetForcing hLKc hZ
  have hF := integral_norm_linearJetForcing_le hab hL hJZc hM hB (mul_nonneg hM₀ hB)
    (fun i hi t ht => hJZ i hi t ht)
  have hH := integral_norm_linearJetForcing_le hab hLKc hZ
    (fun i hi => hδ i hi) hG (mul_nonneg hδ₀ hG) hZG
  simp only [linearJetForcing_sub]
  change (∫ s in a..b, ‖F s + H s‖) ≤ _
  refine (intervalIntegral.integral_mono_on hab
    ((hFc.add hHc).norm.intervalIntegrable_of_Icc hab)
    ((hFc.norm.add hHc.norm).intervalIntegrable_of_Icc hab)
    (fun s _ => norm_add_le (F s) (H s))).trans ?_
  change (∫ s in a..b, ‖F s‖ + ‖H s‖) ≤ _
  rw [intervalIntegral.integral_add (hFc.norm.intervalIntegrable_of_Icc hab)
    (hHc.norm.intervalIntegrable_of_Icc hab)]
  exact add_le_add hF hH

private theorem norm_sub_linearJet_le
    {a b u M δ : ℝ} (hab : a ≤ b) (hM₀ : 0 ≤ M) (hδ₀ : 0 ≤ δ)
    {n : ℕ} {x : E}
    {L K : ℕ → ℝ → ℝ → E →L[ℝ] E} {J Z : ℕ → ℝ → ℝ → E}
    (hL : ∀ j ≤ n, ContinuousOn (L j u) (Icc a b))
    (hK : ∀ j ≤ n, ContinuousOn (K j u) (Icc a b))
    (hJ : ∀ j ≤ n, ContinuousOn (J j u) (Icc a b))
    (hZ : ∀ j ≤ n, ContinuousOn (Z j u) (Icc a b))
    (hinit : ∀ j ≤ n, J j u a = if j = 0 then x else 0)
    (hzinit : ∀ j ≤ n, Z j u a = if j = 0 then x else 0)
    (hODE : ∀ j ≤ n, ∀ t ∈ Ioo a b, HasDerivAt (J j u)
      (L 0 u t (J j u t) + linearJetForcing L 0 J j u t) t)
    (hzODE : ∀ j ≤ n, ∀ t ∈ Ioo a b, HasDerivAt (Z j u)
      (K 0 u t (Z j u t) + linearJetForcing K 0 Z j u t) t)
    (hM : ∀ j ≤ n, (∫ t in a..b, ‖L j u t‖) ≤ M)
    (hKM : ∀ j ≤ n, (∫ t in a..b, ‖K j u t‖) ≤ M)
    (hδ : ∀ j ≤ n, (∫ t in a..b, ‖L j u t - K j u t‖) ≤ δ) :
    ∀ j ≤ n, ∀ t ∈ Icc a b, ‖J j u t - Z j u t‖ ≤
      linearJetComparisonBound n M * ‖x‖ * δ := by
  let G := linearJetBound n M * ‖x‖
  let Q : ℝ := 2 ^ n * M
  let R := (‖x‖ + Q * G) * Real.exp M
  have hexp := (Real.exp_pos M).le
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) hM₀
  have hG : 0 ≤ G := by
    unfold G linearJetBound
    exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hexp) (norm_nonneg _)
  have hR : 0 ≤ R := mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hQ hG)) hexp
  have hZG := norm_linearJet_le hab hM₀ hK hZ hzinit hzODE hKM
  let A := Real.exp M * ((R + 2 ^ n * G) * δ)
  have hA : 0 ≤ A :=
    mul_nonneg hexp (mul_nonneg (add_nonneg hR (mul_nonneg (by positivity) hG)) hδ₀)
  have h := jet_bound_of_step (a := a) (b := b) (n := n)
    (f := fun j t => ‖J j u t - Z j u t‖) hA (mul_nonneg hexp hQ) ?_
  · intro j hj t ht
    refine (h j hj t ht).trans_eq ?_
    dsimp only [A, R, Q, G, linearJetComparisonBound]
    ring
  · intro j hj B hB hlow t ht
    have hLc (i : ℕ) (hi : i ≤ j) := hL i (hi.trans hj)
    have hKc (i : ℕ) (hi : i ≤ j) := hK i (hi.trans hj)
    have hJc (i : ℕ) (hi : i < j) := hJ i (hi.le.trans hj)
    have hZc (i : ℕ) (hi : i < j) := hZ i (hi.le.trans hj)
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
    have hforcing := integral_norm_linearJetForcing_sub_le (L := L) (K := K) (J := J) (Z := Z)
      hab hLc hKc hJc hZc hM₀ hδ₀ hB hG (fun i hi => hM i (hi.trans hj))
      (fun i hi => hδ i (hi.trans hj)) hlow (fun i hi => hZG i (hi.le.trans hj))
    have hforcing' : (∫ s in a..b,
        ‖linearJetForcing L 0 J j u s - linearJetForcing K 0 Z j u s‖) ≤
        Q * B + 2 ^ n * (δ * G) := by
      refine hforcing.trans (add_le_add ?_ ?_)
      · dsimp only [Q]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hM₀ hB)
      · exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hδ₀ hG)
    have hKforce := integral_norm_linearJetForcing_le hab hKc hZc
      (fun i hi => hKM i (hi.trans hj)) hG (mul_nonneg hM₀ hG)
      (fun i hi => hZG i (hi.le.trans hj))
    have hi : ‖Z j u a‖ ≤ ‖x‖ := by
      rw [hzinit j hj]
      split <;> simp only [le_refl, norm_zero, norm_nonneg]
    have hRef : (‖Z j u a‖ + ∫ s in a..b, ‖linearJetForcing K 0 Z j u s‖) *
        Real.exp (∫ s in a..b, ‖K 0 u s‖) ≤ R := by
      apply mul_le_mul (add_le_add hi ?_) (Real.exp_le_exp.mpr (hKM 0 (Nat.zero_le n)))
        (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg hQ hG))
      dsimp only [Q]
      rw [mul_assoc]
      exact hKforce.trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg hM₀ hG))
    have hcmp := norm_sub_le_mul_exp_integral_of_hasDerivAt_linear_inhomogeneous
      (hJ j hj) (hZ j hj) (hL 0 (Nat.zero_le n)) (hK 0 (Nat.zero_le n))
      (continuousOn_jetForcing hLc hJc) (continuousOn_jetForcing hKc hZc)
      (hODE j hj) (hzODE j hj) t ht
    have hzero : J j u a - Z j u a = 0 := by rw [hinit j hj, hzinit j hj, sub_self]
    rw [hzero, norm_zero, zero_add] at hcmp
    refine hcmp.trans ?_
    calc
      _ ≤ (R * δ + (Q * B + 2 ^ n * (δ * G))) * Real.exp M :=
        mul_le_mul (add_le_add
          (mul_le_mul hRef (hδ 0 (Nat.zero_le n))
            (intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)) hR)
          hforcing') (Real.exp_le_exp.mpr (hM 0 (Nat.zero_le n))) (Real.exp_pos _).le
          (add_nonneg (mul_nonneg hR hδ₀)
            (add_nonneg (mul_nonneg hQ hB) (mul_nonneg (by positivity) (mul_nonneg hδ₀ hG))))
      _ = A + (Real.exp M * Q) * B := by dsimp only [A]; ring

private theorem continuousOn_jet_time_slice {F : Type*} [TopologicalSpace F]
    {f : ℝ → ℝ → F} {P T : Set ℝ} {u : ℝ} (hu : u ∈ P)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (P ×ˢ T)) :
    ContinuousOn (f u) T :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hu, ht⟩)

/-- The parameter derivatives of a homogeneous linear evolution with fixed data
are bounded on the whole rectangle by an endpoint-independent constant times the
initial norm. The generator jets must have uniformly bounded integrated norms. -/
theorem norm_iteratedDerivWithin_linear_ode_le
    {a b c d M : ℝ} (hab : a ≤ b) (hcd : c < d) (hM₀ : 0 ≤ M)
    {n : ℕ} {x : E} {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {Y : ℝ → ℝ → E}
    (hL : ∀ j ≤ n, ContinuousOn (fun p : ℝ × ℝ => L j p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ j < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => L j v t) (L (j + 1) u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hinit : ∀ u ∈ Icc c d, Y u a = x)
    (hODE : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b, HasDerivAt (Y u) (L 0 u t (Y u t)) t)
    (hM : ∀ j ≤ n, ∀ u ∈ Icc c d, (∫ t in a..b, ‖L j u t‖) ≤ M) :
    ∀ j ≤ n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin j (fun v => Y v t) (Icc c d) u‖ ≤ linearJetBound n M * ‖x‖ := by
  obtain ⟨_, hJc, hJinit, hJODE⟩ := iteratedDerivWithin_affine_ode hab hcd n
    (g := 0) hL (fun _ _ => continuousOn_const) hL'
    (fun _ _ _ _ _ _ => hasDerivAt_const _ _) hY hinit
    (fun u hu t ht => by simpa only [Pi.zero_apply, add_zero] using hODE u hu t ht)
  intro j hj u hu
  exact norm_linearJet_le (J := fun i v t => iteratedDerivWithin i (fun w => Y w t) (Icc c d) v)
    hab hM₀
    (fun i hi => continuousOn_jet_time_slice hu (hL i hi))
    (fun i hi => continuousOn_jet_time_slice
      (f := fun v t => iteratedDerivWithin i (fun w => Y w t) (Icc c d) v) hu (hJc i hi))
    (fun i hi => hJinit i hi u hu)
    (fun i hi s hs => (hJODE i hi u hu s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)) (fun i hi => hM i hi u hu) j hj

/-- Two homogeneous linear evolutions with common initial data have parameter
derivatives through order `n` differing by at most the initial norm times the
integrated generator discrepancy `δ` and a constant depending only on `n` and `M`. -/
theorem norm_sub_iteratedDerivWithin_linear_ode_le
    {a b c d M δ : ℝ} (hab : a ≤ b) (hcd : c < d) (hM₀ : 0 ≤ M) (hδ₀ : 0 ≤ δ)
    {n : ℕ} {x : E} {L K : ℕ → ℝ → ℝ → E →L[ℝ] E} {Y W : ℝ → ℝ → E}
    (hL : ∀ j ≤ n, ContinuousOn (fun p : ℝ × ℝ => L j p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hK : ∀ j ≤ n, ContinuousOn (fun p : ℝ × ℝ => K j p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ j < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => L j v t) (L (j + 1) u t) u)
    (hK' : ∀ j < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => K j v t) (K (j + 1) u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hW : ∀ u ∈ Icc c d, ContinuousOn (W u) (Icc a b))
    (hinit : ∀ u ∈ Icc c d, Y u a = x)
    (hwinit : ∀ u ∈ Icc c d, W u a = x)
    (hODE : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b, HasDerivAt (Y u) (L 0 u t (Y u t)) t)
    (hwODE : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b, HasDerivAt (W u) (K 0 u t (W u t)) t)
    (hM : ∀ j ≤ n, ∀ u ∈ Icc c d, (∫ t in a..b, ‖L j u t‖) ≤ M)
    (hKM : ∀ j ≤ n, ∀ u ∈ Icc c d, (∫ t in a..b, ‖K j u t‖) ≤ M)
    (hδ : ∀ j ≤ n, ∀ u ∈ Icc c d, (∫ t in a..b, ‖L j u t - K j u t‖) ≤ δ) :
    ∀ j ≤ n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin j (fun v => Y v t) (Icc c d) u -
        iteratedDerivWithin j (fun v => W v t) (Icc c d) u‖ ≤
      linearJetComparisonBound n M * ‖x‖ * δ := by
  obtain ⟨_, hJc, hJinit, hJODE⟩ := iteratedDerivWithin_affine_ode hab hcd n
    (g := 0) hL (fun _ _ => continuousOn_const) hL'
    (fun _ _ _ _ _ _ => hasDerivAt_const _ _) hY hinit
    (fun u hu t ht => by simpa only [Pi.zero_apply, add_zero] using hODE u hu t ht)
  obtain ⟨_, hZc, hZinit, hZODE⟩ := iteratedDerivWithin_affine_ode hab hcd n
    (g := 0) hK (fun _ _ => continuousOn_const) hK'
    (fun _ _ _ _ _ _ => hasDerivAt_const _ _) hW hwinit
    (fun u hu t ht => by simpa only [Pi.zero_apply, add_zero] using hwODE u hu t ht)
  intro j hj u hu
  exact norm_sub_linearJet_le
    (J := fun i v t => iteratedDerivWithin i (fun w => Y w t) (Icc c d) v)
    (Z := fun i v t => iteratedDerivWithin i (fun w => W w t) (Icc c d) v) hab hM₀ hδ₀
    (fun i hi => continuousOn_jet_time_slice hu (hL i hi))
    (fun i hi => continuousOn_jet_time_slice hu (hK i hi))
    (fun i hi => continuousOn_jet_time_slice
      (f := fun v t => iteratedDerivWithin i (fun w => Y w t) (Icc c d) v) hu (hJc i hi))
    (fun i hi => continuousOn_jet_time_slice
      (f := fun v t => iteratedDerivWithin i (fun w => W w t) (Icc c d) v) hu (hZc i hi))
    (fun i hi => hJinit i hi u hu) (fun i hi => hZinit i hi u hu)
    (fun i hi s hs => (hJODE i hi u hu s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
    (fun i hi s hs => (hZODE i hi u hu s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
    (fun i hi => hM i hi u hu) (fun i hi => hKM i hi u hu) (fun i hi => hδ i hi u hu) j hj

end NLW

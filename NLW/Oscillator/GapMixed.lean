module

public import NLW.Oscillator.MixedBackward
public import NLW.Oscillator.PeriodTranslation

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of the periodic Hill form

The backward transfer bounds and the two-variable product rule preserve the
frequency cost of each angle derivative.
The plateau identities extend the estimates across the period seam.
-/

public section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem iteratedDeriv_clm_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun y => L (f y)) x = L (iteratedDeriv n f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun B : ℝ [×n]→L[ℝ] F => B fun _ => 1)
      (L.iteratedFDeriv_comp_left hf (le_refl (n : ℕ∞ω)))

private theorem iteratedDeriv_bilinear
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F} {x : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun y => L (f y) (g y)) x =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        L (iteratedDeriv i f x) (iteratedDeriv (n - i) g x) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf' : ContDiffAt ℝ n (deriv f) x := hf.derivWithin (by simp)
    have hg' : ContDiffAt ℝ n (deriv g) x := hg.derivWithin (by simp)
    have hf₀ : ContDiffAt ℝ n f x := hf.of_le (by simp)
    have hg₀ : ContDiffAt ℝ n g x := hg.of_le (by simp)
    have heq : deriv (fun y => L (f y) (g y)) =ᶠ[𝓝 x]
        fun y => L (f y) (deriv g y) + L (deriv f y) (g y) := by
      filter_upwards [hf.eventually (by simp),
        hg.eventually (by simp)] with y hy hz
      have hfy := (hy.differentiableAt (by simp)).hasDerivAt
      have hgy := (hz.differentiableAt (by simp)).hasDerivAt
      exact ((L.hasFDerivAt.comp_hasDerivAt y hfy).clm_apply hgy).deriv.trans (add_comm _ _)
    have hleft : ContDiffAt ℝ n (fun y => L (f y) (deriv g y)) x :=
      (L.contDiff.contDiffAt.comp x hf₀).clm_apply hg'
    have hright : ContDiffAt ℝ n (fun y => L (deriv f y) (g y)) x :=
      (L.contDiff.contDiffAt.comp x hf').clm_apply hg₀
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n, Finset.sum_range_succ',
      iteratedDeriv_fun_add hleft hright, ih hf₀ hg', Finset.sum_range_succ', ih hf' hg₀]
    simp only [← iteratedDeriv_succ', Nat.choose_succ_succ', Nat.cast_add, add_smul,
      Finset.sum_add_distrib]
    nth_rw 3 [Finset.sum_range_succ]
    have hi : ∀ i ∈ Finset.range n, 1 ≤ n - i := by simp; omega
    have hs (i : ℕ) : n + 1 - (i + 1) = n - i := by omega
    simp +contextual [hs, ← Nat.sub_sub, Nat.sub_add_cancel, hi]
    abel

/-- The mixed derivatives of the backward normalized transfer on a compact
interval cost one power of the frequency per derivative of its variable starting angle. -/
theorem norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_backward_le
    {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {κ a b : ℝ} (hκ : 0 < κ) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ κ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖iteratedDeriv m (fun r =>
        iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous r s) k) t‖ ≤
        C * (1 + k) ^ m :=
  norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_le_backward hV hκ m n

section ProductEstimates

variable {α E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private noncomputable abbrev frequencyJet (U : α → ℝ → ℝ → E) (p : α) (n : ℕ) (k t : ℝ) : E :=
  iteratedDeriv n (fun v => U p v t) k

-- The independent parameter indexes coefficients on which all the bounds are uniform.
private structure MixedEstimates (κ : ℝ) (I : Set ℝ) (U : α → ℝ → ℝ → E) where
  frequency : ∀ p t, ContDiffOn ℝ ∞ (fun k => U p k t) (Ioi 0)
  angle : ∀ p k, 0 < k → ∀ n, ContDiff ℝ ∞ (frequencyJet U p n k)
  bound : ∀ m n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p k, κ ≤ k → ∀ t ∈ I,
    ‖iteratedDeriv m (frequencyJet U p n k) t‖ ≤ C * (1 + k) ^ m

private theorem MixedEstimates.map {κ : ℝ} {I : Set ℝ} {U : α → ℝ → ℝ → E}
    (hκ : 0 < κ) (hU : MixedEstimates κ I U) (L : E →L[ℝ] F) :
    MixedEstimates κ I (fun p k t => L (U p k t)) := by
  have hj p k (hk : 0 < k) n : frequencyJet (fun p k t => L (U p k t)) p n k =
      fun t => L (frequencyJet U p n k t) := by
    funext t
    exact iteratedDeriv_clm_comp L n
      (((hU.frequency p t).contDiffAt (Ioi_mem_nhds hk)).of_le (by simp))
  refine ⟨fun p t => L.contDiff.comp_contDiffOn (hU.frequency p t), ?_, ?_⟩
  · intro p k hk n
    rw [hj p k hk n]
    exact L.contDiff.comp (hU.angle p k hk n)
  · intro m n
    obtain ⟨C, hC, h⟩ := hU.bound m n
    refine ⟨‖L‖ * C, by positivity, fun p k hk t ht => ?_⟩
    have hk₀ := hκ.trans_le hk
    rw [hj p k hk₀ n, iteratedDeriv_clm_comp L m
      ((hU.angle p k hk₀ n).contDiffAt.of_le (by simp))]
    exact (L.le_opNorm _).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h p k hk t ht) (norm_nonneg _))

private theorem MixedEstimates.add {κ : ℝ} {I : Set ℝ} {U W : α → ℝ → ℝ → E}
    (hκ : 0 < κ) (hU : MixedEstimates κ I U) (hW : MixedEstimates κ I W) :
    MixedEstimates κ I (fun p k t => U p k t + W p k t) := by
  have hj p k (hk : 0 < k) n : frequencyJet (fun p k t => U p k t + W p k t) p n k =
      fun t => frequencyJet U p n k t + frequencyJet W p n k t := by
    funext t
    exact iteratedDeriv_fun_add (((hU.frequency p t).contDiffAt (Ioi_mem_nhds hk)).of_le (by simp))
      (((hW.frequency p t).contDiffAt (Ioi_mem_nhds hk)).of_le (by simp))
  refine ⟨fun p t => (hU.frequency p t).add (hW.frequency p t), ?_, ?_⟩
  · intro p k hk n
    rw [hj p k hk n]
    exact (hU.angle p k hk n).add (hW.angle p k hk n)
  · intro m n
    obtain ⟨C, hC, h⟩ := hU.bound m n
    obtain ⟨D, hD, h'⟩ := hW.bound m n
    refine ⟨C + D, add_nonneg hC hD, fun p k hk t ht => ?_⟩
    have hk₀ := hκ.trans_le hk
    rw [hj p k hk₀ n, iteratedDeriv_fun_add ((hU.angle p k hk₀ n).contDiffAt.of_le (by simp))
      ((hW.angle p k hk₀ n).contDiffAt.of_le (by simp)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h p k hk t ht) (h' p k hk t ht))

private theorem MixedEstimates.bilinear {κ : ℝ} {I : Set ℝ}
    {U : α → ℝ → ℝ → E} {W : α → ℝ → ℝ → F}
    (hκ : 0 < κ) (hU : MixedEstimates κ I U) (hW : MixedEstimates κ I W)
    (L : E →L[ℝ] F →L[ℝ] G) :
    MixedEstimates κ I (fun p k t => L (U p k t) (W p k t)) := by
  have hj p k (hk : 0 < k) n :
      frequencyJet (fun p k t => L (U p k t) (W p k t)) p n k =
      fun t => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        L (frequencyJet U p i k t) (frequencyJet W p (n - i) k t) := by
    funext t
    exact iteratedDeriv_bilinear L n
      (((hU.frequency p t).contDiffAt (Ioi_mem_nhds hk)).of_le (by simp))
      (((hW.frequency p t).contDiffAt (Ioi_mem_nhds hk)).of_le (by simp))
  have hterm p k (hk : 0 < k) i j : ContDiff ℝ ∞
      (fun t => L (frequencyJet U p i k t) (frequencyJet W p j k t)) :=
    (L.contDiff.comp (hU.angle p k hk i)).clm_apply (hW.angle p k hk j)
  refine ⟨fun p t => (L.contDiff.comp_contDiffOn (hU.frequency p t)).clm_apply
    (hW.frequency p t), ?_, ?_⟩
  · intro p k hk n
    rw [hj p k hk n]
    exact ContDiff.sum fun i _ => (hterm p k hk i (n - i)).const_smul _
  · intro m n
    choose A hA hAb using hU.bound
    choose B hB hBb using hW.bound
    let D (i j : ℕ) := (m.choose j : ℝ) * (‖L‖ * A j i * B (m - j) (n - i))
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ∑ j ∈ Finset.range (m + 1), D i j, ?_, fun p k hk t ht => ?_⟩
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (norm_nonneg L) (hA j i)) (hB (m - j) (n - i))))
    have hk₀ := hκ.trans_le hk
    have hx : 0 ≤ 1 + k := by positivity
    rw [hj p k hk₀ n, iteratedDeriv_fun_sum (fun i _ =>
      ((hterm p k hk₀ i (n - i)).const_smul (n.choose i : ℝ)).contDiffAt.of_le (by simp)),
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [iteratedDeriv_fun_const_smul ((hterm p k hk₀ i (n - i)).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [iteratedDeriv_bilinear L m ((hU.angle p k hk₀ i).contDiffAt.of_le (by simp))
      ((hW.angle p k hk₀ (n - i)).contDiffAt.of_le (by simp)), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    change _ ≤ (m.choose j : ℝ) * ((‖L‖ * A j i * B (m - j) (n - i)) * (1 + k) ^ m)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hp : (1 + k) ^ j * (1 + k) ^ (m - j) = (1 + k) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    calc
      _ ≤ (‖L‖ * ‖iteratedDeriv j (frequencyJet U p i k) t‖) *
          ‖iteratedDeriv (m - j) (frequencyJet W p (n - i) k) t‖ :=
        ((L _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
      _ ≤ (‖L‖ * (A j i * (1 + k) ^ j)) *
          (B (m - j) (n - i) * (1 + k) ^ (m - j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hAb j i p k hk t ht) (norm_nonneg L))
          (hBb (m - j) (n - i) p k hk t ht) (norm_nonneg _)
          (mul_nonneg (norm_nonneg L) (mul_nonneg (hA j i) (pow_nonneg hx j)))
      _ = _ := by rw [← hp]; ring

end ProductEstimates

private theorem MixedEstimates.of_frequency
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {I : Set ℝ} {U : α → ℝ → E}
    (hc : ∀ p, ContDiffOn ℝ ∞ (U p) (Ioi 0))
    (hb : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p k, κ ≤ k → ‖iteratedDeriv n (U p) k‖ ≤ C) :
    MixedEstimates κ I (fun p k _ => U p k) := by
  refine ⟨fun p _ => hc p, fun _ _ _ _ => contDiff_const, ?_⟩
  intro m n
  obtain ⟨C, hC, h⟩ := hb n
  refine ⟨C, hC, fun p k hk t _ => ?_⟩
  change ‖iteratedDeriv m (fun _ : ℝ => iteratedDeriv n (U p) k) t‖ ≤ _
  cases m with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, mul_one] using h p k hk
  | succ m =>
    rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), norm_zero]
    have hk₀ := hκ.trans_le hk
    positivity

private theorem MixedEstimates.of_angle
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {I : Set ℝ} (hI : IsCompact I) {U : ℝ → E}
    (hc : ContDiff ℝ ∞ U) :
    MixedEstimates κ I (fun (_ : α) _ t => U t) := by
  refine ⟨fun _ _ => contDiffOn_const, ?_, ?_⟩
  · intro p k _ n
    cases n with
    | zero => exact hc
    | succ n =>
      have heq : frequencyJet (fun (_ : α) _ t => U t) p (n + 1) k =
          fun _ => 0 := by
        funext t
        change iteratedDeriv (n + 1) (fun _ : ℝ => U t) k = 0
        rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _)]
      rw [heq]
      exact contDiff_const
  · intro m n
    have hcont : Continuous (fun t => ‖iteratedDeriv m U t‖) :=
      (hc.continuous_iteratedDeriv m (by simp)).norm
    obtain ⟨C, hC⟩ := hI.bddAbove_image hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun p k hk t ht => ?_⟩
    change ‖iteratedDeriv m (fun t => iteratedDeriv n (fun _ : ℝ => U t) k) t‖ ≤ _
    have hk₀ := hκ.trans_le hk
    have hpow : 1 ≤ (1 + k) ^ m := one_le_pow₀ (by linarith only [hk₀])
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact ((hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right (le_max_right _ _) hpow)
    | succ n =>
      simp only [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), ite_self, norm_zero]
      positivity

private theorem MixedEstimates.of_constant
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ C : ℝ} (hκ : 0 < κ) {I : Set ℝ} {U : α → E} (hb : ∀ p, ‖U p‖ ≤ C) :
    MixedEstimates κ I (fun p _ _ => U p) := by
  apply MixedEstimates.of_frequency hκ (U := fun p _ => U p) (fun _ => contDiffOn_const)
  refine fun n => ⟨max C 0, le_max_right _ _, fun p k _ => ?_⟩
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using (hb p).trans (le_max_left C 0)
  | succ n => rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), norm_zero]; exact le_max_right _ _

private noncomputable def multiplyCLM : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ Mat))

private noncomputable def transposeCLM : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap

private abbrev GapParameters :=
  {p : ℝ × ℝ // |p.1| = 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / 10}

private theorem mixedEstimates_hillGapPullback
    {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {κ : ℝ} (hκ : 0 < κ) :
    MixedEstimates κ (Icc 0 Real.pi)
      (fun (p : GapParameters) k t => hillGapPullback k p.val.1 p.val.2 hV.continuous t) := by
  let P : ℝ → ℝ → Mat := fun k t => normalizedHillTransfer k hV.continuous t 0
  let M : ℝ → Mat := fun k => normalizedHillTransfer k hV.continuous 0 Real.pi
  have hP : MixedEstimates κ (Icc 0 Real.pi) (fun (_ : GapParameters) => P) :=
    ⟨fun _ t => contDiffOn_normalizedHillTransfer hV.continuous t 0,
      fun _ _ hk n => contDiff_iteratedDeriv_normalizedHillTransfer_backward hV hk 0 n,
      fun m n => by
        obtain ⟨C, hC, hb⟩ :=
          norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_backward_le
            (a := 0) (b := Real.pi) hV hκ m n
        exact ⟨C, hC, fun _ k hk t ht => hb k hk 0 ⟨le_rfl, Real.pi_pos.le⟩ t ht⟩⟩
  have hM : MixedEstimates κ (Icc 0 Real.pi) (fun (_ : GapParameters) k _ => M k) := by
    apply MixedEstimates.of_frequency hκ (U := fun _ => M)
      (fun _ => contDiffOn_normalizedHillTransfer hV.continuous 0 Real.pi)
    intro n
    let C := hillUniformDerivativeBound
      (Real.exp (hillPotentialSup V 0 Real.pi / κ * (Real.pi - 0)))
      (Real.pi - 0) (hillPotentialSup V 0 Real.pi) κ n
    refine ⟨max C 0, le_max_right _ _, fun _ k hk => ?_⟩
    exact (norm_iteratedDeriv_normalizedHillTransfer_le hV.continuous hκ hk
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ n).trans (le_max_left C 0)
  have hS : MixedEstimates κ (Icc 0 Real.pi)
      (fun (p : GapParameters) _ _ => signedSwap p.val.1) := by
    apply MixedEstimates.of_constant hκ (C := 1)
    intro p
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [signedSwap, Real.norm_eq_abs, p.property.1]
  have hH : MixedEstimates κ (Icc 0 Real.pi)
      (fun (p : GapParameters) _ _ => (p.val.2 / 40) • (1 : Mat)) := by
    apply MixedEstimates.of_constant hκ (C := 1)
    intro p
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity [p.property.2.1])]
    linarith only [p.property.2.2]
  have hχ : MixedEstimates κ (Icc 0 Real.pi)
      (fun (_ : GapParameters) _ t => gapInterpolationCutoff t) :=
    MixedEstimates.of_angle hκ isCompact_Icc contDiff_gapInterpolationCutoff
  have hχ' : MixedEstimates κ (Icc 0 Real.pi)
      (fun (_ : GapParameters) _ t => 1 - gapInterpolationCutoff t) :=
    MixedEstimates.of_angle hκ isCompact_Icc (contDiff_const.sub contDiff_gapInterpolationCutoff)
  have hT : MixedEstimates κ (Icc 0 Real.pi) (fun (_ : GapParameters) _ t => t) :=
    MixedEstimates.of_angle hκ isCompact_Icc contDiff_id
  have hT' : MixedEstimates κ (Icc 0 Real.pi) (fun (_ : GapParameters) _ t => t - Real.pi) :=
    MixedEstimates.of_angle hκ isCompact_Icc (contDiff_id.sub contDiff_const)
  let S : ℝ →L[ℝ] Mat →L[ℝ] Mat := ContinuousLinearMap.lsmul ℝ ℝ
  have hLeft := hS.add hκ (hT.bilinear hκ hH S)
  have hRight := hS.add hκ (hT'.bilinear hκ hH S)
  have hRightPullback :=
    ((hM.map hκ transposeCLM).bilinear hκ hRight multiplyCLM).bilinear hκ hM multiplyCLM
  have hG := (hχ'.bilinear hκ hLeft S).add hκ (hχ.bilinear hκ hRightPullback S)
  have hAll := ((hP.map hκ transposeCLM).bilinear hκ hG multiplyCLM).bilinear hκ hP multiplyCLM
  let U := fun (p : GapParameters) k t => gapPullback (P k t)
    (gapMatrix p.val.1 p.val.2 (M k) t)
  have hU : MixedEstimates κ (Icc 0 Real.pi) U := by
    convert hAll using 1
    funext p k t
    change gapPullback (P k t) (gapMatrix p.val.1 p.val.2 (M k) t) = _
    simp only [gapPullback, gapMatrix]
    change _ = (P k t)ᵀ *
      ((1 - gapInterpolationCutoff t) • (signedSwap p.val.1 + t • ((p.val.2 / 40) • (1 : Mat))) +
        gapInterpolationCutoff t • ((M k)ᵀ *
          (signedSwap p.val.1 + (t - Real.pi) • ((p.val.2 / 40) • (1 : Mat))) * M k)) * P k t
    rw [smul_smul, smul_smul, mul_comm t, mul_comm (t - Real.pi)]
  have heq p t : EqOn (fun k => hillGapPullback k p.val.1 p.val.2 hV.continuous t)
      (fun k => U p k t) (Ioi 0) := by
    intro k hk
    simp only [hillGapPullback, U, P, M, inv_normalized_hill_transfer hV.continuous
      (mem_Ioi.mp hk).ne']
  have hj p k (hk : 0 < k) n : frequencyJet
      (fun (p : GapParameters) k t => hillGapPullback k p.val.1 p.val.2 hV.continuous t) p n k =
      frequencyJet U p n k := funext fun t =>
    (heq p t).iteratedDeriv_of_isOpen isOpen_Ioi n hk
  refine ⟨fun p t => (hU.frequency p t).congr (heq p t), ?_, ?_⟩
  · intro p k hk n
    rw [hj p k hk n]
    exact hU.angle p k hk n
  · intro m n
    obtain ⟨C, hC, hb⟩ := hU.bound m n
    exact ⟨C, hC, fun p k hk t ht => by rw [hj p k (hκ.trans_le hk) n]; exact hb p k hk t ht⟩

/-- On the closed fundamental period, the unextended Hill pullback has mixed
derivative bounds uniform in angle, sign, height and frequency above the cutoff. -/
theorem exists_norm_iteratedDeriv_iteratedDeriv_hillGapPullback_le
    {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {κ : ℝ} (hκ : 0 < κ) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k σ h t : ℝ, κ ≤ k → |σ| = 1 → 0 ≤ h → h ≤ 1 / 10 →
      t ∈ Icc 0 Real.pi →
      ‖iteratedDeriv m (fun r => iteratedDeriv n
        (fun v => hillGapPullback v σ h hV.continuous r) k) t‖ ≤
          C * (1 + k) ^ m := by
  obtain ⟨C, hC, hb⟩ := (mixedEstimates_hillGapPullback hV hκ).bound m n
  exact ⟨C, hC, fun k σ h t hk hσ hh hh' ht =>
    hb ⟨(σ, h), hσ, hh, hh'⟩ k hk t ht⟩

/-- The pullback is unchanged by translation by one period throughout the
overlap of the cutoff plateaus. This interval is independent of frequency. -/
theorem hill_gap_pullback_add_period_on_plateaus {V : ℝ → ℝ} (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) {k t : ℝ} (hk : k ≠ 0)
    (ht₀ : -(Real.pi / 4) ≤ t) (ht₁ : t ≤ Real.pi / 4) (σ h : ℝ) :
    hillGapPullback k σ h hV (t + Real.pi) = hillGapPullback k σ h hV t := by
  let M := normalizedHillTransfer k hV 0 Real.pi
  let P := (normalizedHillTransfer k hV 0 t)⁻¹
  let R := gapMatrix σ h M t
  have hM : IsUnit M.det := by
    rw [show M.det = 1 from det_normalized_hill_transfer hV hk]
    exact isUnit_one
  simp only [hillGapPullback, inv_normalized_hill_transfer_zero_period_shift hV hk hper,
    gap_matrix_seam ht₀ ht₁]
  change gapPullback (M⁻¹ * P) (Mᵀ * R * M) = gapPullback P R
  calc
    _ = gapPullback (M * (M⁻¹ * P)) R := by
      simp only [gapPullback, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- At every angle of the closed period, including its endpoints, the frequency
derivatives of the periodic form have the same angle germ as the original pullback. -/
theorem iteratedDeriv_periodicHillForm_eventuallyEq_pullback
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc 0 Real.pi) (σ h : ℝ) (n : ℕ) :
    (fun r => iteratedDeriv n (fun v => periodicHillForm v σ h hV r) k) =ᶠ[𝓝 t]
      fun r => iteratedDeriv n (fun v => hillGapPullback v σ h hV r) k := by
  let R (r : ℝ) (v : Ioi (0 : ℝ)) := hillGapPullback v σ h hV r
  have hseam : (fun r => R (r + Real.pi)) =ᶠ[𝓝 0] R := by
    have hquarter : 0 < Real.pi / 4 := by positivity
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hquarter) hquarter] with r hr
    exact funext fun v =>
      hill_gap_pullback_add_period_on_plateaus hV hper (mem_Ioi.mp v.property).ne'
        hr.1.le hr.2.le σ h
  have heval (r : ℝ) (v : Ioi (0 : ℝ)) :
      periodicHillForm v σ h hV r = periodicExtension Real.pi_pos R r v := by
    let j := toIcoDiv Real.pi_pos 0 r
    let q := r - j • Real.pi
    have hq : q ∈ Ico 0 Real.pi := by
      dsimp only [q, j]
      rw [self_sub_toIcoDiv_zsmul]
      exact toIcoMod_mem_Ico' Real.pi_pos r
    calc
      _ = periodicHillForm v σ h hV q :=
        ((periodic_periodicHillForm v σ h hV).sub_zsmul_eq j (x := r)).symm
      _ = R q v := eqOn_periodicExtension_Ico Real.pi_pos (hillGapPullback v σ h hV) hq
      _ = periodicExtension Real.pi_pos R q v :=
        congrFun (eqOn_periodicExtension_Ico Real.pi_pos R hq).symm v
      _ = _ := congrFun ((periodic_periodicExtension Real.pi_pos R).sub_zsmul_eq j (x := r)) v
  filter_upwards [periodicExtension_eventuallyEq Real.pi_pos hseam ht] with r hr
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds hk] with v hv
  exact (heval r ⟨v, hv⟩).trans (congrFun hr ⟨v, hv⟩)

private theorem periodic_frequencyJet_periodicHillForm {V : ℝ → ℝ} (hV : Continuous V)
    (k σ h : ℝ) (n : ℕ) :
    Function.Periodic (fun r => iteratedDeriv n (fun v => periodicHillForm v σ h hV r) k)
      Real.pi :=
  fun r => congrArg (fun f : ℝ → Mat => iteratedDeriv n f k)
    (funext fun v => periodic_periodicHillForm v σ h hV r)

private theorem contDiff_frequencyJet_periodicHillForm {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Function.Periodic V Real.pi) {k : ℝ} (hk : 0 < k)
    (p : GapParameters) (n : ℕ) :
    ContDiff ℝ ∞ (fun r => iteratedDeriv n
      (fun v => periodicHillForm v p.val.1 p.val.2 hV.continuous r) k) := by
  let J := fun r => iteratedDeriv n (fun v => periodicHillForm v p.val.1 p.val.2 hV.continuous r) k
  have hJ := periodic_frequencyJet_periodicHillForm hV.continuous k p.val.1 p.val.2 n
  refine contDiff_iff_contDiffAt.mpr fun r => ?_
  let j := toIcoDiv Real.pi_pos 0 r
  let c := j • Real.pi
  have hr : r - c ∈ Icc 0 Real.pi := by
    dsimp only [c, j]
    rw [self_sub_toIcoDiv_zsmul]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos r)
  have hlocal : ContDiffAt ℝ ∞ J (r - c) :=
    ((mixedEstimates_hillGapPullback hV hk).angle p k hk n).contDiffAt.congr_of_eventuallyEq
      (iteratedDeriv_periodicHillForm_eventuallyEq_pullback hV.continuous hper hk hr
        p.val.1 p.val.2 n)
  have hshift : ContDiffAt ℝ ∞ (fun x : ℝ => x - c) r :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hperiod : (fun x => J (x - c)) = J := funext fun x => hJ.sub_zsmul_eq j
  simpa only [Function.comp_def, hperiod] using hlocal.comp r hshift

/-- With a smooth periodic potential, each positive-frequency jet of the
centered Hill form is smooth in the angle, including at the period seam. -/
theorem contDiff_iteratedDeriv_centeredPeriodicHillForm {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Function.Periodic V Real.pi) {k σ h : ℝ}
    (hk : 0 < k) (hσ : |σ| = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 10) (n : ℕ) :
    ContDiff ℝ ∞ (fun θ => iteratedDeriv n
      (fun v => centeredPeriodicHillForm v σ h hV.continuous θ) k) := by
  let a := -(Real.pi / 2)
  have hW : ContDiff ℝ ∞ (fun r => V (r + a)) :=
    hV.comp (contDiff_id.add contDiff_const)
  let p : GapParameters := ⟨(σ, h), hσ, hh, hh'⟩
  exact (contDiff_frequencyJet_periodicHillForm hW (hper.add_const a) hk p n).comp
    (contDiff_id.add contDiff_const)

/-- The mixed derivatives of the actual centered periodic Hill form cost at
most one power of the frequency per angle derivative. The constant is uniform
in angle, frequency above the positive cutoff, sign and allowed height. -/
theorem exists_norm_iteratedDeriv_iteratedDeriv_centeredPeriodicHillForm_le
    {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (hper : Function.Periodic V Real.pi)
    {κ : ℝ} (hκ : 0 < κ) (m n : ℕ) :
    ∃ C > (0 : ℝ), ∀ (k σ h θ : ℝ), κ ≤ k → |σ| = 1 → 0 ≤ h → h ≤ 1 / 10 →
      ‖iteratedDeriv m (fun r => iteratedDeriv n
        (fun v => centeredPeriodicHillForm v σ h hV.continuous r) k) θ‖ ≤
          C * (1 + k) ^ m := by
  let a := -(Real.pi / 2)
  have hW : ContDiff ℝ ∞ (fun r => V (r + a)) :=
    hV.comp (contDiff_id.add contDiff_const)
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedDeriv_iteratedDeriv_hillGapPullback_le hW hκ m n
  refine ⟨C + 1, by positivity, fun k σ h θ hk hσ hh hh' => ?_⟩
  let J := fun r => iteratedDeriv n (fun v => periodicHillForm v σ h hW.continuous r) k
  let u := θ + Real.pi / 2
  let j := toIcoDiv Real.pi_pos 0 u
  let c := j • Real.pi
  have hu : u - c ∈ Icc 0 Real.pi := by
    dsimp only [c, j]
    rw [self_sub_toIcoDiv_zsmul]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos u)
  have hperiod : (fun x => J (x - c)) = J :=
    funext fun x => (periodic_frequencyJet_periodicHillForm hW.continuous k σ h n).sub_zsmul_eq j
  have hj : iteratedDeriv m J u = iteratedDeriv m J (u - c) := by
    rw [← congrFun (iteratedDeriv_comp_sub_const (n := m) (f := J) c) u, hperiod]
  have hk₀ := hκ.trans_le hk
  have hlocal := (iteratedDeriv_periodicHillForm_eventuallyEq_pullback hW.continuous
    (hper.add_const a) hk₀ hu σ h n).iteratedDeriv_eq m
  change ‖iteratedDeriv m (fun r => J (r + Real.pi / 2)) θ‖ ≤ _
  calc
    _ = ‖iteratedDeriv m J u‖ := congrArg (fun B : Mat => ‖B‖)
      (congrFun (iteratedDeriv_comp_add_const (n := m) (f := J) (Real.pi / 2)) θ)
    _ = ‖iteratedDeriv m J (u - c)‖ := congrArg (fun B : Mat => ‖B‖) hj
    _ ≤ C * (1 + k) ^ m := by
      have hz := hb k σ h (u - c) hk hσ hh hh' hu
      exact (congrArg (fun B : Mat => ‖B‖) hlocal).le.trans hz
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end NLW

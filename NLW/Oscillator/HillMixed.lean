module

public import NLW.Oscillator.HillUniform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Oscillator.HillPeriod
import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of normalized Hill evolution

The uniform frequency estimates give the initial bounds for the angular
induction. Each additional angular derivative costs at most one power of
the frequency, through the generator in the equation for the frequency jets.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private abbrev NormedEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

private noncomputable def bilinearCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E →ₗ[ℝ] E) : E →L[ℝ] NormedEnd E :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

private noncomputable def matrixMulCLM := bilinearCLM (LinearMap.mul ℝ Mat)

private theorem map_hasDerivAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {F : ℝ → E} {F' : E}
    {r : ℝ} (hF : HasDerivAt F F' r) : HasDerivAt (fun x => L (F x)) (L F') r :=
  L.hasFDerivAt.comp_hasDerivAt r hF

section JetInduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : E →L[ℝ] E →L[ℝ] E)

private theorem contDiff_bilinear {F G : ℝ → E} {r : ℕ∞ω}
    (hF : ContDiff ℝ r F) (hG : ContDiff ℝ r G) :
    ContDiff ℝ r (fun t => L (F t) (G t)) :=
  (L.contDiff.comp hF).clm_apply hG

private theorem norm_iteratedDeriv_bilinear {F G : ℝ → E} {m : ℕ} {t : ℝ}
    (hF : ContDiff ℝ m F) (hG : ContDiff ℝ m G) :
    ‖iteratedDeriv m (fun t => L (F t) (G t)) t‖ ≤ ‖L‖ *
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedDeriv j F t‖ * ‖iteratedDeriv (m - j) G t‖ := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    L.norm_iteratedFDeriv_le_of_bilinear hF hG t (le_refl (m : ℕ∞ω))

private theorem contDiff_frequency_jet_family
    {A J : ℕ → ℝ → E} (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hJ : ∀ n t, HasDerivAt (J n)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • (L (A i t) (J (n - i) t))) t) :
    ∀ m n : ℕ, ContDiff ℝ m (J n) := by
  intro m
  induction m with
  | zero =>
    exact fun n => contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun t => (hJ n t).continuousAt)
  | succ m ih =>
    intro n
    have hderiv : deriv (J n) = fun t =>
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • (L (A i t) (J (n - i) t)) :=
      funext fun t => (hJ n t).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hderiv]
    refine ⟨fun t => (hJ n t).differentiableAt, by simp, ?_⟩
    exact ContDiff.sum fun i _ =>
      (contDiff_bilinear L ((hA i).of_le (by simp)) (ih (n - i))).const_smul _

private theorem norm_iteratedDeriv_jet_family_le
    {P I : Set ℝ} {A J : ℝ → ℝ → ℕ → ℝ → E}
    (hP : ∀ k ∈ P, 0 ≤ k)
    (hA : ∀ k ∈ P, ∀ s ∈ I, ∀ j, ContDiff ℝ ∞ (A k s j))
    (hJ : ∀ k ∈ P, ∀ s ∈ I, ∀ n t, HasDerivAt (J k s n)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • (L (A k s i t) (J k s (n - i) t))) t)
    (hAn : ∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ P, ∀ s ∈ I, ∀ t ∈ I,
      ‖iteratedDeriv m (A k s j) t‖ ≤ C * (1 + k))
    (hJn : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ P, ∀ s ∈ I, ∀ t ∈ I, ‖J k s n t‖ ≤ C)
    (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ P, ∀ s ∈ I, ∀ t ∈ I,
      ‖iteratedDeriv m (J k s n) t‖ ≤ C * (1 + k) ^ m := by
  classical
  choose D hD hDb using hAn
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    cases m with
    | zero =>
      simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hJn n
    | succ m =>
      have hlow (j i : ℕ) := ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le _ _)) (n - i)
      choose B hB hBb using hlow
      let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (‖L‖ *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * D j i * B j i)
      refine ⟨C, ?_, ?_⟩
      · unfold C
        apply Finset.sum_nonneg
        intro i _
        apply mul_nonneg (Nat.cast_nonneg _) (mul_nonneg L.opNorm_nonneg ?_)
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD j i)) (hB j i)
      intro k hk s hs t ht
      have hbase : 1 ≤ 1 + k := le_add_of_nonneg_right (hP k hk)
      have hbase₀ : 0 ≤ 1 + k := zero_le_one.trans hbase
      have hdiff := contDiff_frequency_jet_family L (hA k hk s hs) (hJ k hk s hs)
      have hprod (i : ℕ) : ContDiff ℝ m (fun q => L (A k s i q) (J k s (n - i) q)) :=
        contDiff_bilinear L ((hA k hk s hs i).of_le (by simp)) (hdiff m (n - i))
      have hderiv : deriv (J k s n) = fun q =>
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • (L (A k s i q) (J k s (n - i) q)) :=
        funext fun q => (hJ k hk s hs n q).deriv
      rw [iteratedDeriv_succ', hderiv,
        iteratedDeriv_fun_sum (fun i _ => ((hprod i).const_smul (n.choose i : ℝ)).contDiffAt)]
      refine (norm_sum_le _ _).trans ?_
      unfold C
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [iteratedDeriv_fun_const_smul (hprod i).contDiffAt, norm_smul, Real.norm_natCast]
      refine (mul_le_mul_of_nonneg_left
        (norm_iteratedDeriv_bilinear L ((hA k hk s hs i).of_le (by simp))
          (hdiff m (n - i))) (Nat.cast_nonneg _)).trans ?_
      rw [mul_assoc, mul_assoc, Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      apply Finset.sum_le_sum
      intro j _
      have hd := hD j i
      have hb := hB j i
      calc
        _ ≤ (m.choose j : ℝ) * (D j i * (1 + k)) * (B j i * (1 + k) ^ (m - j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hDb j i k hk s hs t ht) (Nat.cast_nonneg _))
            (hBb j i k hk s hs t ht) (norm_nonneg _) (by positivity)
        _ = ((m.choose j : ℝ) * D j i * B j i) * (1 + k) ^ (m - j + 1) := by
          rw [pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hbase (Nat.succ_le_succ (Nat.sub_le _ _))) (by positivity)

end JetInduction

private def linearFrequencyJet (j : ℕ) (k : ℝ) : ℝ :=
  match j with
  | 0 => k
  | 1 => 1
  | _ + 2 => 0

private noncomputable def inverseFrequencyJet (j : ℕ) (k : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * (j.factorial : ℝ) * k ^ (-(j : ℤ) - 1)

private noncomputable def rotationMatrix : Mat := !![0, 1; -1, 0]
private noncomputable def potentialMatrix : Mat := !![0, 0; -1, 0]

private noncomputable def mixedGenerator (j : ℕ) (k w : ℝ) : Mat :=
  linearFrequencyJet j k • rotationMatrix + (w * inverseFrequencyJet j k) • potentialMatrix

private theorem mixedGenerator_zero (k w : ℝ) :
    mixedGenerator 0 k w = scaledHillGenerator k w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedGenerator, linearFrequencyJet, inverseFrequencyJet, rotationMatrix, potentialMatrix,
      scaledHillGenerator, div_eq_mul_inv, sub_eq_add_neg]

private theorem hasDerivAt_mixedGenerator (j : ℕ) (w : ℝ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (fun v => mixedGenerator j v w) (mixedGenerator (j + 1) k w) k := by
  have hlin : HasDerivAt (linearFrequencyJet j) (linearFrequencyJet (j + 1) k) k := by
    rcases j with _ | _ | j
    · exact hasDerivAt_id k
    · exact hasDerivAt_const k 1
    · exact hasDerivAt_const k 0
  have hinv : HasDerivAt (inverseFrequencyJet j) (inverseFrequencyJet (j + 1) k) k := by
    unfold inverseFrequencyJet
    refine ((hasDerivAt_zpow (-(j : ℤ) - 1) k (Or.inl hk)).const_mul _).congr_deriv ?_
    push_cast
    rw [show -(j : ℤ) - 1 - 1 = -((j : ℤ) + 1) - 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring
  exact (hlin.smul_const _).add ((hinv.const_mul w).smul_const _)

private theorem norm_inverseFrequencyJet_le (j : ℕ) {κ k : ℝ} (hκ : 0 < κ) (hk : κ ≤ k) :
    ‖inverseFrequencyJet j k‖ ≤ (j.factorial : ℝ) / κ ^ (j + 1) := by
  have hk₀ := hκ.trans_le hk
  have hcast : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [inverseFrequencyJet, hcast, zpow_neg, zpow_natCast, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast, norm_inv, norm_pow,
    Real.norm_eq_abs, abs_of_pos hk₀, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hκ _)
    (pow_le_pow_left₀ hκ.le hk _)

variable {W : ℝ → ℝ} {a b κ k s t : ℝ}

private theorem contDiff_mixedGenerator (hW : ContDiff ℝ ∞ W) (j : ℕ) (k : ℝ) :
    ContDiff ℝ ∞ (fun t => mixedGenerator j k (W t)) :=
  contDiff_const.add ((hW.mul contDiff_const).smul contDiff_const)

private theorem norm_iteratedDeriv_mixedGenerator_le (hW : ContDiff ℝ ∞ W)
    (hκ : 0 < κ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ κ, ∀ t ∈ Icc a b,
      ‖iteratedDeriv m (fun r => mixedGenerator j k (W r)) t‖ ≤ C * (1 + k) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hW.continuous_iteratedDeriv m (by simp)).continuousOn
  let D := (j.factorial : ℝ) / κ ^ (j + 1)
  have hD : 0 ≤ D := by positivity
  refine ⟨‖rotationMatrix‖ + max M 0 * D * ‖potentialMatrix‖, by positivity, ?_⟩
  intro k hk t ht
  have hk₀ := (hκ.trans_le hk).le
  have hbase : 1 ≤ 1 + k := le_add_of_nonneg_right hk₀
  have hpot :
      ‖iteratedDeriv m (fun r => (W r * inverseFrequencyJet j k) • potentialMatrix) t‖ ≤
        max M 0 * D * ‖potentialMatrix‖ := by
    rw [iteratedDeriv_smul_const ((hW.mul contDiff_const).contDiffAt.of_le (by simp)),
      iteratedDeriv_mul_const_field, norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((hM t ht).trans (le_max_left _ _)) (norm_inverseFrequencyJet_le j hκ hk)
        (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
  have hlin : ‖linearFrequencyJet j k‖ ≤ 1 + k := by
    rcases j with _ | _ | j
    · change ‖k‖ ≤ 1 + k
      rw [Real.norm_of_nonneg hk₀]
      exact le_add_of_nonneg_left zero_le_one
    · simpa only [linearFrequencyJet, norm_one] using hbase
    · simp only [linearFrequencyJet, norm_zero]
      exact zero_le_one.trans hbase
  cases m with
  | zero =>
    simp only [iteratedDeriv_zero] at hpot ⊢
    calc
      _ ≤ ‖linearFrequencyJet j k‖ * ‖rotationMatrix‖ +
          ‖(W t * inverseFrequencyJet j k) • potentialMatrix‖ := by
        simpa only [mixedGenerator, norm_smul] using
          norm_add_le (linearFrequencyJet j k • rotationMatrix)
            ((W t * inverseFrequencyJet j k) • potentialMatrix)
      _ ≤ (1 + k) * ‖rotationMatrix‖ + max M 0 * D * ‖potentialMatrix‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hlin (norm_nonneg _)) hpot
      _ ≤ (‖rotationMatrix‖ + max M 0 * D * ‖potentialMatrix‖) * (1 + k) := by
        rw [show (‖rotationMatrix‖ + max M 0 * D * ‖potentialMatrix‖) * (1 + k) =
          (1 + k) * ‖rotationMatrix‖ + (max M 0 * D * ‖potentialMatrix‖) * (1 + k) by ring]
        have hcoef : 0 ≤ max M 0 * D * ‖potentialMatrix‖ := by positivity
        exact add_le_add_right (le_mul_of_one_le_right hcoef hbase) _
  | succ m =>
    unfold mixedGenerator
    rw [iteratedDeriv_const_add (Nat.succ_pos m)]
    exact hpot.trans (le_mul_of_one_le_right (by positivity) hbase |>.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
        (zero_le_one.trans hbase)))

private theorem hasDerivWithinAt_frequency_jet_along_ray (hW : Continuous W)
    (hk : 0 < k) (s d : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun q =>
      iteratedDeriv n (fun v => normalizedHillTransfer v hW s (s + d * q)) k)
      (d • ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        (mixedGenerator i k (W (s + d * r)) *
          iteratedDeriv (n - i) (fun v => normalizedHillTransfer v hW s (s + d * r)) k))
      (Ici 0) r := by
  let τ (q : ℝ) := s + d * q
  let Y (u q : ℝ) := normalizedHillTransfer u hW s (τ q)
  let A (j : ℕ) (u q : ℝ) := d • mixedGenerator j u (W (τ q))
  let L (j : ℕ) (u q : ℝ) := matrixMulCLM (A j u q)
  let P := Icc (k / 2) (k + 1)
  let T := Icc (0 : ℝ) (r + 1)
  let J (j : ℕ) (u q : ℝ) := iteratedDerivWithin j (fun v => Y v q) P u
  have hkl : k / 2 < k := by linarith
  have hkr : k < k + 1 := lt_add_of_pos_right k zero_lt_one
  have hbox := hkl.trans hkr
  have hkP : k ∈ P := ⟨hkl.le, hkr.le⟩
  have hvpos (v : ℝ) (hv : v ∈ P) : 0 < v := (half_pos hk).trans_le hv.1
  have hT : (0 : ℝ) ≤ r + 1 := hr.trans (le_add_of_nonneg_right zero_le_one)
  have hrT : r ∈ T := ⟨hr, le_add_of_nonneg_right zero_le_one⟩
  have hτ (q : ℝ) : HasDerivAt τ d q := by
    simpa only [mul_one] using (((hasDerivAt_id' q).const_mul d).const_add s)
  have hY (v : ℝ) (hv : v ∈ P) (q : ℝ) :
      HasDerivAt (Y v) (L 0 v q (Y v q)) q := by
    apply ((hasDerivAt_normalizedHillTransfer (a := s) hW (hvpos v hv).ne'
      (τ q)).scomp q (hτ q)).congr_deriv
    change _ = A 0 v q * Y v q
    rw [show A 0 v q = d • mixedGenerator 0 v (W (τ q)) from rfl,
      mixedGenerator_zero, smul_mul_assoc]
  have hL (j : ℕ) : ContinuousOn (fun p : ℝ × ℝ => L j p.1 p.2) (P ×ˢ T) := by
    have hlin : Continuous (linearFrequencyJet j) := by
      rcases j with _ | _ | j
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    have hi : ContinuousOn (fun p : ℝ × ℝ => inverseFrequencyJet j p.1) (P ×ˢ T) := by
      intro p hp
      have hneg : p.1 ≠ 0 := (hvpos _ hp.1).ne'
      unfold inverseFrequencyJet
      exact (continuousAt_const.mul (continuous_fst.continuousAt.zpow₀ (-(j : ℤ) - 1) (Or.inl hneg))).continuousWithinAt
    have hw : Continuous (fun p : ℝ × ℝ => W (τ p.2)) :=
      hW.comp ((continuous_iff_continuousAt.mpr fun r => (hτ r).continuousAt).comp continuous_snd)
    exact matrixMulCLM.continuous.comp_continuousOn
      (((((hlin.comp continuous_fst).continuousOn.smul continuousOn_const).add
        ((hw.continuousOn.mul hi).smul continuousOn_const))).const_smul d)
  have hL' (j : ℕ) (u : ℝ) (hu : u ∈ Ioo (k / 2) (k + 1)) (q : ℝ) :
      HasDerivAt (fun v => L j v q) (L (j + 1) u q) u := by
    have h : HasDerivAt (fun v => A j v q) (A (j + 1) u q) u :=
      (hasDerivAt_mixedGenerator j (W (τ q)) (hvpos u (Ioo_subset_Icc_self hu)).ne').const_smul d
    exact map_hasDerivAt (E := Mat) (G := NormedEnd Mat) matrixMulCLM h
  obtain ⟨_, _, _, hJ⟩ :=
    iteratedDerivWithin_affine_ode hT hbox n (Y := Y) (L := L)
      (g := fun _ _ _ => 0) (x₀ := (1 : Mat)) (fun j _ => hL j)
      (fun _ _ => continuousOn_const) (fun j _ u hu q _ => hL' j u hu q)
      (fun _ _ u _ _ _ => hasDerivAt_const u 0)
      (fun v hv => (continuous_iff_continuousAt.mpr fun q => (hY v hv q).continuousAt).continuousOn)
      (fun v hv => by simpa only [Y, τ, mul_zero, add_zero] using
        normalized_hill_transfer_initial (a := s) hW (hvpos v hv).ne')
      (fun v hv q _ => (hY v hv q).congr_deriv (add_zero _).symm)
  have heq (j : ℕ) (q : ℝ) :
      J j k q = iteratedDeriv j (fun v => normalizedHillTransfer v hW s (τ q)) k :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hbox)
      ((contDiffAt_normalizedHillTransfer hW hk.ne').of_le (by simp)) hkP
  have hj := hJ n le_rfl k hkP r hrT
  change HasDerivWithinAt (J n k)
    (L 0 k r (J n k r) + linearJetForcing L (fun _ _ _ => 0) J n k r) T r at hj
  erw [add_linearJetForcing_eq_sum (E := Mat) L (fun _ _ _ => 0) J n k r, add_zero] at hj
  have hjfun : J n k =
      fun q => iteratedDeriv n (fun v => normalizedHillTransfer v hW s (τ q)) k :=
    funext (heq n)
  rw [hjfun] at hj
  simp only [heq] at hj
  have hsets : T =ᶠ[𝓝 r] Ici 0 := by
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right r zero_lt_one)] with q hq
    exact ⟨fun h => h.1, fun h => ⟨h, hq.le⟩⟩
  apply (hasDerivWithinAt_congr_set hsets).mp
  apply hj.congr_deriv
  change (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
      ((d • mixedGenerator i k (W (τ r))) *
        iteratedDeriv (n - i) (fun v => Y v r) k)) = _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, smul_comm]

private theorem hasDerivWithinAt_frequency_jet (hW : Continuous W) (hk : 0 < k)
    (n : ℕ) {d : ℝ} (hd : d ≠ 0) (ht : 0 ≤ (t - s) / d) :
    HasDerivWithinAt (fun q => iteratedDeriv n (fun v => normalizedHillTransfer v hW s q) k)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        (mixedGenerator i k (W t) *
          iteratedDeriv (n - i) (fun v => normalizedHillTransfer v hW s t) k))
      {q | 0 ≤ (q - s) / d} t := by
  let ρ (q : ℝ) := (q - s) / d
  have hρ : HasDerivAt ρ d⁻¹ t := by
    simpa only [one_div] using (((hasDerivAt_id' t).sub_const s).div_const d)
  have hcancel (q : ℝ) : s + d * ρ q = q := by
    dsimp [ρ]
    field_simp [hd]
    ring
  have hmaps : MapsTo ρ {q | 0 ≤ (q - s) / d} (Ici 0) := fun _ hq => hq
  have h := (hasDerivWithinAt_frequency_jet_along_ray hW hk s d n ht).scomp
    t hρ.hasDerivWithinAt hmaps
  have ht' : s + d * ((t - s) / d) = t := hcancel t
  simp only [Function.comp_def, hcancel, ht', smul_smul, inv_mul_cancel₀ hd, one_smul] at h
  exact h

private theorem hasDerivAt_frequency_jet (hW : Continuous W) (hk : 0 < k) (n : ℕ) :
    HasDerivAt (fun q => iteratedDeriv n (fun v => normalizedHillTransfer v hW s q) k)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        (mixedGenerator i k (W t) *
          iteratedDeriv (n - i) (fun v => normalizedHillTransfer v hW s t) k)) t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have h := hasDerivWithinAt_frequency_jet hW hk n (d := 1) one_ne_zero
        (by simpa only [div_one, sub_nonneg] using hlt.le)
    apply h.hasDerivAt
    simpa only [div_one, sub_nonneg, Ici] using (Ici_mem_nhds hlt)
  · have hr := hasDerivWithinAt_frequency_jet (s := s) (t := s) hW hk n
        (d := 1) one_ne_zero (by simp)
    have hl := hasDerivWithinAt_frequency_jet (s := s) (t := s) hW hk n
        (d := -1) (neg_ne_zero.mpr one_ne_zero) (by simp)
    have hr' : _ := hr
    change HasDerivWithinAt _ _ {q | 0 ≤ (q - s) / 1} s at hr'
    simp only [div_one, sub_nonneg] at hr'
    simp only [div_neg, div_one, neg_nonneg, sub_nonpos] at hl
    have h := hr'.union hl
    rwa [show {q | s ≤ q} ∪ {q | q ≤ s} = (univ : Set ℝ) from Ici_union_Iic,
      hasDerivWithinAt_univ] at h
  · have h := hasDerivWithinAt_frequency_jet hW hk n (d := -1) (neg_ne_zero.mpr one_ne_zero)
        (by simpa only [div_neg, div_one, neg_nonneg, sub_nonpos] using hgt.le)
    apply h.hasDerivAt
    simpa only [div_neg, div_one, neg_nonneg, sub_nonpos, Iic] using (Iic_mem_nhds hgt)


/-- For a smooth potential and positive frequency, each frequency derivative of
the normalized Hill transfer is smooth in the final angle. -/
theorem contDiff_iteratedDeriv_normalizedHillTransfer (hW : ContDiff ℝ ∞ W) (hk : 0 < k)
    (s : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun t => iteratedDeriv n (fun v => normalizedHillTransfer v hW.continuous s t) k) := by
  apply contDiff_infty.mpr
  intro m
  exact contDiff_frequency_jet_family matrixMulCLM (contDiff_mixedGenerator hW · k)
    (fun i t => hasDerivAt_frequency_jet (s := s) (t := t) hW.continuous hk i) m n

/-- With the potential and interval fixed, the angular derivative of order m
of the frequency derivative of order n grows at most as (1 + k)^m.
The bound is uniform over both endpoints in the interval and over k ≥ κ. -/
theorem norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_le
    (hW : ContDiff ℝ ∞ W) (hκ : 0 < κ) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ κ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖iteratedDeriv m (fun r =>
        iteratedDeriv n (fun v => normalizedHillTransfer v hW.continuous s r) k) t‖ ≤
        C * (1 + k) ^ m := by
  let J (k s : ℝ) (n : ℕ) (t : ℝ) :=
    iteratedDeriv n (fun v => normalizedHillTransfer v hW.continuous s t) k
  refine norm_iteratedDeriv_jet_family_le matrixMulCLM (P := Ici κ) (I := Icc a b)
    (A := fun k _ j t => mixedGenerator j k (W t)) (J := J)
    (fun k hk => hκ.le.trans hk) (fun k _ _ _ j => contDiff_mixedGenerator hW j k)
    (fun k hk s _ j t => hasDerivAt_frequency_jet (s := s) (t := t) hW.continuous (hκ.trans_le hk) j)
    ?_ ?_ m n
  · intro m j
    obtain ⟨C, hC, h⟩ := norm_iteratedDeriv_mixedGenerator_le (a := a) (b := b) hW hκ m j
    exact ⟨C, hC, fun k hk _ _ t ht => h k hk t ht⟩
  · intro j
    let C := hillUniformDerivativeBound
      (Real.exp (hillPotentialSup W a b / κ * (b - a))) (b - a) (hillPotentialSup W a b) κ j
    exact ⟨max C 0, le_max_right _ _, fun k hk s hs t ht =>
      (norm_iteratedDeriv_normalizedHillTransfer_le hW.continuous hκ hk hs ht j).trans
        (le_max_left _ _)⟩

end NLW

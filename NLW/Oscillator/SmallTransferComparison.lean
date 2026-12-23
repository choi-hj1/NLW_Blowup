module

public import NLW.Oscillator.JetComparison
public import NLW.Oscillator.SmallGeneratorBounds
public import NLW.Oscillator.SmallSmooth

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NLW.Oscillator.LinearJet

/-!
# Small-frequency Hill transfer comparison

The actual identity-normalized Hill transfer and its ordinary frequency derivative
are uniformly close to rotation. Uniqueness identifies the comparison evolution
with the canonical one on a frequency neighborhood of the entire closed band.
-/

public section

open Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- An explicit universal constant for the small Hill transfer and its frequency derivative. -/
@[expose] noncomputable def smallHillTransferComparisonConstant : ℝ :=
  12 * linearJetComparisonBound 1 16

/-- The universal comparison constant is positive. -/
theorem smallHillTransferComparisonConstant_pos : 0 < smallHillTransferComparisonConstant := by
  unfold smallHillTransferComparisonConstant linearJetComparisonBound linearJetBound
  positivity

private theorem hasDerivAt_matrix_entry {F : ℝ → Mat₂} {A : Mat₂} {k : ℝ}
    (h : HasDerivAt F A k) (i j : Fin 2) :
    HasDerivAt (fun u => F u i j) (A i j) k := by
  change HasDerivAt (fun u i j => F u i j) (fun i j => A i j) k at h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

private theorem hasDerivAt_smallHillTransfer_frequency {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (α E k t : ℝ) :
    HasDerivAt (fun u => smallHillTransfer hP hg α E u t)
      (deriv (fun u => smallHillTransfer hP hg α E u t) k) k := by
  let F (u : ℝ) := smallHillTransfer hP hg α E u t
  suffices DifferentiableAt ℝ F k from this.hasDerivAt
  change DifferentiableAt ℝ (fun u i j => F u i j) k
  exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
    (contDiff_smallHillTransfer_entry hP hg α E t i j).differentiable
      (by simp) k

private noncomputable def hillComparisonOperator (D D₁ : ℝ → ℝ → Mat₂)
    (j : ℕ) (u s : ℝ) :=
  let mul := ContinuousLinearMap.mul ℝ Mat₂
  if j = 0 then mul (u • (rotationGenerator + D u s))
  else mul (rotationGenerator + (D u s + u • D₁ u s))

private noncomputable def freeComparisonOperator (j : ℕ) (u _ : ℝ) :=
  let mul := ContinuousLinearMap.mul ℝ Mat₂
  if j = 0 then mul (u • rotationGenerator) else mul rotationGenerator

private theorem integral_bounds_comparisonOperator {α : ℝ} {D D₁ : ℝ → ℝ → Mat₂}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hD : Continuous (fun x : ℝ × ℝ => D x.1 x.2))
    (hD₁ : Continuous (fun x : ℝ × ℝ => D₁ x.1 x.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) (1 / 8),
      (∫ s in 0..Real.pi, ‖D u s‖) ≤ 10 * α ∧ (∫ s in 0..Real.pi, ‖D₁ u s‖) ≤ 12 * α) :
    let I := Icc (0 : ℝ) (1 / 8)
    let L := hillComparisonOperator D D₁
    let K := freeComparisonOperator
    (∀ j u, u ∈ I → (∫ s in 0..Real.pi, ‖K j u s‖) ≤ 4) ∧
      (∀ j u, u ∈ I → (∫ s in 0..Real.pi, ‖L j u s - K j u s‖) ≤ 12 * α) ∧
      (∀ j u, u ∈ I → (∫ s in 0..Real.pi, ‖L j u s‖) ≤ 16) := by
  intro I L K
  have hπ := Real.pi_pos.le
  have hKbd (j : ℕ) (u : ℝ) (hu : u ∈ I) : (∫ s in 0..Real.pi, ‖K j u s‖) ≤ 4 := by
    by_cases hj : j = 0
    · simp only [K, freeComparisonOperator, ite_eq_left hj, ContinuousLinearMap.opNorm_mul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hu.1, norm_rotationGenerator, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact (mul_le_of_le_one_right hπ (hu.2.trans (by norm_num))).trans Real.pi_le_four
    · simpa [K, freeComparisonOperator, hj, ContinuousLinearMap.opNorm_mul_apply] using Real.pi_le_four
  have hdiff (j : ℕ) (u : ℝ) (hu : u ∈ I) :
      (∫ s in 0..Real.pi, ‖L j u s - K j u s‖) ≤ 12 * α := by
    obtain ⟨hd, hd₁⟩ := hbound u hu
    have hscaled := mul_le_mul_of_nonneg_left hd₁ hu.1
    by_cases hj : j = 0
    · simp only [L, K, hillComparisonOperator, freeComparisonOperator, ite_eq_left hj,
        ← map_sub, smul_add, add_sub_cancel_left,
        ContinuousLinearMap.opNorm_mul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hu.1, intervalIntegral.integral_const_mul]
      have hsmall := mul_le_of_le_one_left (show 0 ≤ 10 * α by positivity)
        (hu.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
      linarith only [mul_le_mul_of_nonneg_left hd hu.1, hsmall, hα]
    · simp only [L, K, hillComparisonOperator, freeComparisonOperator, ite_eq_right hj,
        ← map_sub, add_sub_cancel_left,
        ContinuousLinearMap.opNorm_mul_apply]
      have hc : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
      have hc₁ : Continuous (D₁ u) := hD₁.comp (continuous_const.prodMk continuous_id)
      calc
        _ ≤ ∫ s in 0..Real.pi, (‖D u s‖ + u * ‖D₁ u s‖) := by
          apply intervalIntegral.integral_mono_on hπ
            ((hc.add (hc₁.const_smul u)).norm.intervalIntegrable _ _)
            ((hc.norm.add (hc₁.norm.const_mul u)).intervalIntegrable _ _)
          intro s _
          change ‖D u s + u • D₁ u s‖ ≤ ‖D u s‖ + u * ‖D₁ u s‖
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1] using
            norm_add_le (D u s) (u • D₁ u s)
        _ ≤ 12 * α := by
          rw [intervalIntegral.integral_add (hc.norm.intervalIntegrable _ _)
            ((hc₁.norm.const_mul u).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
          have hsmall := mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ 12 * α by positivity)
          linarith only [hd, hscaled, hsmall, hα]
  have hLbd (j : ℕ) (u : ℝ) (hu : u ∈ I) : (∫ s in 0..Real.pi, ‖L j u s‖) ≤ 16 := by
    have hc : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
    have hc₁ : Continuous (D₁ u) := hD₁.comp (continuous_const.prodMk continuous_id)
    have hl : Continuous (L j u) := by
      change Continuous (fun s => L j u s)
      by_cases hj : j = 0
      · simp only [L, hillComparisonOperator, ite_eq_left hj]
        exact (ContinuousLinearMap.mul ℝ Mat₂).continuous.comp
          ((continuous_const.add hc).const_smul u)
      · simp only [L, hillComparisonOperator, ite_eq_right hj]
        exact (ContinuousLinearMap.mul ℝ Mat₂).continuous.comp
          (continuous_const.add (hc.add (hc₁.const_smul u)))
    have hh : Continuous (K j u) := continuous_const
    have hdiffI : IntervalIntegrable (fun s => ‖L j u s - K j u s‖) volume 0 Real.pi :=
      (hl.sub hh).norm.intervalIntegrable 0 Real.pi
    have hhI : IntervalIntegrable (fun s => ‖K j u s‖) volume 0 Real.pi :=
      hh.norm.intervalIntegrable 0 Real.pi
    calc
      _ ≤ ∫ s in 0..Real.pi, (‖L j u s - K j u s‖ + ‖K j u s‖) := by
        apply intervalIntegral.integral_mono_on hπ (hl.norm.intervalIntegrable _ _) (hdiffI.add hhI)
        intro s _
        change ‖L j u s‖ ≤ ‖L j u s - K j u s‖ + ‖K j u s‖
        simpa only [sub_add_cancel] using norm_add_le (L j u s - K j u s) (K j u s)
      _ ≤ 16 := by
        rw [intervalIntegral.integral_add hdiffI hhI]
        linarith only [hdiff j u hu, hKbd j u hu, hα₁]
  exact ⟨hKbd, hdiff, hLbd⟩

/-- On the full closed small-frequency band, the canonical Hill transfer differs from
rotation by at most `C * α * k` and its ordinary frequency derivative differs by at
most `C * α`, in maximum absolute row sum norm, throughout the period. -/
theorem norm_smallHillTransfer_sub_rotation_le {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    {k t : ℝ} (hk : k ∈ Icc 0 (1 / 8)) (ht : t ∈ Icc 0 Real.pi) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let S := smallHillTransfer hPc hgc α E
    ‖S k t - rotationTransfer (k * t)‖ ≤ smallHillTransferComparisonConstant * α * k ∧
      ‖deriv (fun u => S u t) k - deriv (fun u => rotationTransfer (u * t)) k‖ ≤
        smallHillTransferComparisonConstant * α := by
  intro α E hPc hgc S
  let T := Icc (0 : ℝ) Real.pi
  let I := Icc (0 : ℝ) (1 / 8)
  let R := Icc (-1 : ℝ) 1
  have hα : 0 ≤ α := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    exact div_nonneg zero_le_two (sub_nonneg.mpr hp'.le)
  have hα₁ : α ≤ 1 := by
    have hp₃ : 3 ≤ p := by obtain ⟨n, hn⟩ := hodd; omega
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
    apply (div_le_iff₀ (show (0 : ℝ) < (p : ℝ) - 1 by linarith)).2
    linarith only [hp']
  have hI {u : ℝ} (hu : u ∈ I) : u ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hπ := Real.pi_pos.le
  let D := smallHillGeneratorDefect P g α E
  let D₁ (u s : ℝ) : Mat₂ :=
    !![(α * P s) * g s / E, 2 * u * (α * P s) ^ 2 / E; 0, -((α * P s) * g s / E)]
  have hD : Continuous (fun x : ℝ × ℝ => D x.1 x.2) :=
    continuous_smallHillGeneratorDefect hPc hgc α E
  have hD₁ : Continuous (fun x : ℝ × ℝ => D₁ x.1 x.2) := by
    change Continuous (fun (x : ℝ × ℝ) i j => D₁ x.1 x.2 i j)
    simp only [continuous_pi_iff, Fin.forall_fin_two, D₁, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by fun_prop, by fun_prop⟩, ⟨continuous_const, by fun_prop⟩⟩
  have hD' (u s : ℝ) : HasDerivAt (fun v => D v s) (D₁ u s) u :=
    hasDerivAt_smallHillGeneratorDefect P g α E u s
  have hdef (u s : ℝ) :
      smallHillGenerator P g α E u s = u • (rotationGenerator + D u s) := by
    rw [smallHillGenerator, ← smallHillGeneratorDefect_add_rotation, add_comm]
    rfl
  let L := hillComparisonOperator D D₁
  let K := freeComparisonOperator
  let mul := ContinuousLinearMap.mul ℝ Mat₂
  let W (u s : ℝ) := rotationTransfer (u * s)
  have hL (j : ℕ) : Continuous (fun x : ℝ × ℝ => L j x.1 x.2) := by
    by_cases hj : j = 0
    · simp only [L, hillComparisonOperator, ite_eq_left hj]
      exact mul.continuous.comp (continuous_fst.smul (continuous_const.add hD))
    · simp only [L, hillComparisonOperator, ite_eq_right hj]
      exact mul.continuous.comp (continuous_const.add (hD.add (continuous_fst.smul hD₁)))
  have hK (j : ℕ) : Continuous (fun x : ℝ × ℝ => K j x.1 x.2) := by
    by_cases hj : j = 0
    · simp only [K, freeComparisonOperator, ite_eq_left hj]
      exact mul.continuous.comp (continuous_fst.smul continuous_const)
    · simp only [K, freeComparisonOperator, ite_eq_right hj]
      exact continuous_const
  have hL' (j : ℕ) (hj : j < 1) (u s : ℝ) :
      HasDerivAt (fun v => L j v s) (L (j + 1) u s) u := by
    obtain rfl := Nat.lt_one_iff.mp hj
    have h := mul.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).smul ((hD' u s).const_add rotationGenerator))
    change HasDerivAt (fun v => mul (v • (rotationGenerator + D v s)))
      (mul (u • D₁ u s + 1 • (rotationGenerator + D u s))) u at h
    simp only [L, hillComparisonOperator, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero]
    simp only [one_smul, add_comm (u • D₁ u s), add_assoc] at h
    exact h
  have hK' (j : ℕ) (hj : j < 1) (u s : ℝ) :
      HasDerivAt (fun v => K j v s) (K (j + 1) u s) u := by
    obtain rfl := Nat.lt_one_iff.mp hj
    simp only [K, freeComparisonOperator, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero]
    have h := mul.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).smul_const rotationGenerator)
    simp only [one_smul] at h
    exact h
  obtain ⟨Y, _, hY₀, hY'⟩ := exists_continuousOn_prod_hasDerivAt_affine_ode
    (c := -1) (d := 1) (L := L 0) (g := 0) hπ (hL 0).continuousOn continuousOn_const 1
  have hYt (u : ℝ) (hu : u ∈ R) (s : ℝ) (hs : s ∈ T) :
      HasDerivAt (Y u) (L 0 u s (Y u s)) s := by
    have h := hY' u hu s hs
    simp only [Pi.zero_apply, add_zero] at h
    exact h
  have hWt (u s : ℝ) : HasDerivAt (W u) (K 0 u s (W u s)) s :=
    hasDerivAt_rotationTransfer u s
  have hId (u : ℝ) (hu : u ∈ R) : EqOn (Y u) (S u) T := by
    refine eqOn_small_rotation_transfer (k := u) (D := D u) ?_ ((hY₀ u hu).trans
      (smallHillTransfer_initial hPc hgc α E u).symm) ?_ ?_
    · exact (hD.comp (continuous_const.prodMk continuous_id)).continuousOn
    · exact fun s hs => (hYt u hu s hs).hasDerivWithinAt
    · intro s _
      rw [← hdef]
      exact (hasDerivAt_smallHillTransfer hPc hgc α E u s).hasDerivWithinAt
  obtain ⟨hKbd, hdiff, hLbd⟩ := integral_bounds_comparisonOperator hα hα₁ hD hD₁
    (fun u hu => by
      obtain ⟨hd, hd₁⟩ := integral_norm_smallHillGeneratorDefect_le hp hodd hP hg h₀ heven hanti hu
      change (∫ s in 0..Real.pi, ‖D u s‖) ≤ 10 * α at hd
      change (∫ s in 0..Real.pi, ‖deriv (fun v => D v s) u‖) ≤ 12 * α at hd₁
      simp only [(hD' u _).deriv] at hd₁
      exact ⟨hd, hd₁⟩)
  have hwidth : (0 : ℝ) < 1 / 8 := by norm_num
  have hcomp := norm_sub_iteratedDerivWithin_linear_ode_le hπ hwidth
    (M := 16) (δ := 12 * α) (by norm_num) (mul_nonneg (by norm_num) hα)
    (n := 1) (x := (1 : Mat₂)) (Y := Y) (W := W)
    (fun j _ => (hL j).continuousOn) (fun j _ => (hK j).continuousOn)
    (fun j hj u _ s _ => hL' j hj u s) (fun j hj u _ s _ => hK' j hj u s)
    (fun u hu => HasDerivAt.continuousOn (hYt u (Ioo_subset_Icc_self (hI hu))))
    (fun u _ => HasDerivAt.continuousOn (fun s _ => hWt u s))
    (fun u hu => hY₀ u (Ioo_subset_Icc_self (hI hu))) (fun u _ => by simp [W])
    (fun u hu s hs => hYt u (Ioo_subset_Icc_self (hI hu)) s (Ioo_subset_Icc_self hs))
    (fun u _ s _ => hWt u s) (fun j _ => hLbd j)
    (fun j _ u hu => (hKbd j u hu).trans (by norm_num)) (fun j _ => hdiff j)
  have hSfreq (u : ℝ) := hasDerivAt_smallHillTransfer_frequency hPc hgc α E u t
  have hWfreq (u : ℝ) : HasDerivAt (fun v => W v t) (deriv (fun v => W v t) u) u := by
    have h := hasDerivAt_rotationTransfer t u
    simp only [mul_comm t] at h
    exact h.differentiableAt.hasDerivAt
  have hd (u : ℝ) (hu : u ∈ I) :
      ‖deriv (fun v => S v t) u - deriv (fun v => W v t) u‖ ≤
        smallHillTransferComparisonConstant * α := by
    have heq : (fun v => Y v t) =ᶠ[𝓝 u] (fun v => S v t) := by
      filter_upwards [Ioo_mem_nhds (hI hu).1 (hI hu).2] with v hv
      exact hId v (Ioo_subset_Icc_self hv) ht
    have hYfreq := (hSfreq u).congr_of_eventuallyEq heq
    have huni := uniqueDiffOn_Icc hwidth u hu
    have h := hcomp 1 le_rfl u hu t ht
    simp only [iteratedDerivWithin_one, norm_one, mul_one] at h
    have hYeq : derivWithin (fun v => Y v t) I u = deriv (fun v => S v t) u :=
      hYfreq.hasDerivWithinAt.derivWithin huni
    have hWeq : derivWithin (fun v => W v t) I u = deriv (fun v => W v t) u :=
      (hWfreq u).hasDerivWithinAt.derivWithin huni
    have hb : ‖derivWithin (fun v => Y v t) I u - derivWithin (fun v => W v t) I u‖ ≤
        linearJetComparisonBound 1 16 * (12 * α) := h
    rw [hYeq, hWeq] at hb
    convert hb using 1
    unfold smallHillTransferComparisonConstant
    ring
  refine ⟨?_, hd k hk⟩
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl, hwidth.le⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => ((hSfreq u).sub (hWfreq u)).hasDerivWithinAt)
    hd (convex_Icc _ _) hz hk
  simpa only [Pi.sub_apply, S, W, smallHillTransfer_zero, zero_mul, rotationTransfer_zero, sub_self,
    sub_zero, Real.norm_eq_abs, abs_of_nonneg hk.1] using h

/-- The period matrix of the transformed oscillator, based at the symmetry center. -/
@[expose] noncomputable def smallHillPeriodMatrix (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (k : ℝ) : Mat₂ :=
  smallHillTransfer hP hg (oscillatorAlpha p) (smallHillEnergy p P g) k Real.pi

/-- Every entry of the period matrix is smooth on the full real frequency line. -/
theorem contDiff_smallHillPeriodMatrix_entry (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun k => smallHillPeriodMatrix p hP hg k i j) :=
  contDiff_smallHillTransfer_entry hP hg (oscillatorAlpha p) (smallHillEnergy p P g) Real.pi i j

/-- The entries of the period matrix and their ordinary frequency derivatives differ from
those of rotation through `π * k` by at most `C * α * k` and `C * α`, respectively.
The estimates include zero and the right endpoint of the band. -/
theorem abs_smallHillPeriodMatrix_entry_sub_rotation_le {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    {k : ℝ} (hk : k ∈ Icc 0 (1 / 8)) (i j : Fin 2) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
    let M := smallHillPeriodMatrix p hPc hgc
    |M k i j - rotationTransfer (k * Real.pi) i j| ≤
        smallHillTransferComparisonConstant * oscillatorAlpha p * k ∧
      |deriv (fun u => M u i j) k - deriv (fun u => rotationTransfer (u * Real.pi) i j) k| ≤
        smallHillTransferComparisonConstant * oscillatorAlpha p := by
  intro hPc hgc M
  have hR : HasDerivAt (fun u => rotationTransfer (u * Real.pi))
      (deriv (fun u => rotationTransfer (u * Real.pi)) k) k := by
    have h := hasDerivAt_rotationTransfer Real.pi k
    have hd : DifferentiableAt ℝ (fun u => rotationTransfer (u * Real.pi)) k := by
      simpa only [mul_comm Real.pi] using h.differentiableAt
    exact hd.hasDerivAt
  have hM : HasDerivAt M (deriv M k) k :=
    hasDerivAt_smallHillTransfer_frequency hPc hgc (oscillatorAlpha p)
      (smallHillEnergy p P g) k Real.pi
  obtain ⟨hv, hd⟩ := norm_smallHillTransfer_sub_rotation_le hp hodd hP hg h₀ heven hanti hk
    (t := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
  constructor
  · rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_linfty_opNorm (M k - rotationTransfer (k * Real.pi)) i j).trans hv
  · rw [(hasDerivAt_matrix_entry hM i j).deriv, (hasDerivAt_matrix_entry hR i j).deriv,
      ← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_linfty_opNorm
      (deriv M k - deriv (fun u => rotationTransfer (u * Real.pi)) k) i j).trans hd

end NLW

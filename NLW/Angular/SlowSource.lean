module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The incident mean source in slow chart variables -/

public section

open scoped ContDiff

namespace NLW

variable {ι : Type*}

/-- The time derivative of the weighted diagonal incident mean, scaled by (1/4). -/
@[expose] noncomputable def slowIncidentSource (s : Finset ι)
    (a : ι → ℝ × ℝ → ℝ) (v : ι → ℝ × ℝ) (b : ι → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ :=
  (1 / 4) * deriv (fun r : ℝ => (r ^ 2 *
    (∑ i ∈ s, (a i (y - (r - 1) • v i) * Real.exp (-b i * (r - 1))) ^ 2)) / 2) t

/-- The diagonal mean contribution differentiated in time, with separate damping
and transport terms. The identity holds even without positivity of the damping. -/
theorem slowIncidentSource_eq_sum {s : Finset ι} {a : ι → ℝ × ℝ → ℝ}
    (ha : ∀ i ∈ s, Differentiable ℝ (a i)) (v : ι → ℝ × ℝ) (b : ι → ℝ)
    (t : ℝ) (y : ℝ × ℝ) :
    slowIncidentSource s a v b t y = (1 / 4) * ∑ i ∈ s,
      Real.exp (-2 * b i * (t - 1)) *
        ((t - b i * t ^ 2) * a i (y - (t - 1) • v i) ^ 2 -
          t ^ 2 * a i (y - (t - 1) • v i) * fderiv ℝ (a i) (y - (t - 1) • v i) (v i)) := by
  let A (i : ι) := a i (y - (t - 1) • v i)
  let D (i : ι) := fderiv ℝ (a i) (y - (t - 1) • v i) (v i)
  let E (i : ι) := Real.exp (-b i * (t - 1))
  have hmode (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun r : ℝ => (a i (y - (r - 1) • v i) *
        Real.exp (-b i * (r - 1))) ^ 2)
        (2 * (A i * E i) * (-(D i) * E i + A i * (-b i * E i))) t := by
    have hshift : HasDerivAt (fun r : ℝ => y - (r - 1) • v i) (-v i) t := by
      simpa only [one_smul, zero_sub] using
        (hasDerivAt_const t y).fun_sub (((hasDerivAt_id' t).sub_const 1).smul_const (v i))
    have hprofile : HasDerivAt (fun r : ℝ => a i (y - (r - 1) • v i)) (-(D i)) t := by
      simpa only [Function.comp_def, map_neg, D] using
        (ha i hi _).hasFDerivAt.comp_hasDerivAt t hshift
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-b i * (r - 1))) (-b i * E i) t := by
      simpa only [mul_one, E, mul_comm] using
        (((hasDerivAt_id' t).sub_const 1).const_mul (-b i)).exp
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, A, E] using
      (hprofile.fun_mul hexp).fun_pow 2
  have htotal := (((hasDerivAt_id' t).fun_pow 2).fun_mul
    (HasDerivAt.fun_sum hmode)).div_const 2
  unfold slowIncidentSource
  rw [htotal.deriv]
  congr 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (2 * t * (A i * E i) ^ 2 +
    t ^ 2 * (2 * (A i * E i) * (-D i * E i + A i * (-b i * E i)))) * (2 : ℝ)⁻¹ = _
  rw [show -2 * b i * (t - 1) = -b i * (t - 1) + -b i * (t - 1) by ring, Real.exp_add]
  change _ = E i * E i * ((t - b i * t ^ 2) * A i ^ 2 - t ^ 2 * A i * D i)
  ring

/-- The slow incident source is jointly smooth in time and chart position. -/
theorem contDiff_slowIncidentSource {s : Finset ι} {a : ι → ℝ × ℝ → ℝ}
    (ha : ∀ i ∈ s, ContDiff ℝ ∞ (a i)) (v : ι → ℝ × ℝ) (b : ι → ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => slowIncidentSource s a v b p.1 p.2) := by
  simp only [slowIncidentSource_eq_sum (fun i hi => (ha i hi).differentiable (by simp))]
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i hi
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2 - (p.1 - 1) • v i) :=
    contDiff_snd.sub ((contDiff_fst.sub contDiff_const).smul contDiff_const)
  have hA := (ha i hi).comp hshift
  have hD := (((ha i hi).fderiv_right (m := ∞) (by simp)).comp hshift).clm_apply
    (contDiff_const (c := v i))
  exact ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp).mul
    (((contDiff_fst.sub (contDiff_const.mul (contDiff_fst.pow 2))).mul (hA.pow 2)).sub
      (((contDiff_fst.pow 2).mul hA).mul hD))

private theorem norm_iteratedFDeriv_affine_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (L : E →L[ℝ] F) (c : F) (n : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ n (fun q => g (L q + c)) p‖ ≤
      ‖iteratedFDeriv ℝ n g (L p + c)‖ * ‖L‖ ^ n := by
  have hc : ContDiff ℝ ∞ (fun q => g (q + c)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [show (fun q => g (L q + c)) = (fun q => g (q + c)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hc p (by simp),
    iteratedFDeriv_comp_add_right]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n g (L p + c)).norm_compContinuousLinearMap_le (fun _ => L)

private theorem norm_iteratedFDeriv_mul_le_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {x : E} {n N : ℕ} {A B : ℝ} (hn : n ≤ N)
    (hA : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g x‖ ≤ A)
    (hB : ∀ j ≤ N, ‖iteratedFDeriv ℝ j h x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun p => g p * h p) x‖ ≤
      (2 : ℝ) ^ N * (A * B) := by
  have hA₀ := (norm_nonneg _).trans (hA 0 (Nat.zero_le N))
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le N))
  have hchoose : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_iteratedFDeriv_mul_le hg hh x (by simp)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA₀ hB₀)))
  rw [← hchoose, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hA j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn))
      (hB (n - j) ((Nat.sub_le ..).trans hn)) (norm_nonneg _) hA₀) (Nat.cast_nonneg _)

private theorem norm_iteratedFDeriv_exp (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := congr_fun (iteratedDeriv_exp_const_mul n (1 : ℝ)) t
  simp only [one_mul, one_pow] at h
  rw [h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem pow_mul_exp_neg_le (n : ℕ) {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    (1 + t) ^ n * Real.exp (-d * t) ≤ Real.exp d * (n.factorial : ℝ) / d ^ n := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (d * (1 + t)) (mul_nonneg hd.le (by positivity : 0 ≤ 1 + t)) n)
  rw [mul_pow, show d * (1 + t) = d + d * t by ring, Real.exp_add] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * t)).le
  rw [show -d * t = -(d * t) by ring, Real.exp_neg] at h' ⊢
  apply (le_div_iff₀ (pow_pos hd _)).mpr
  calc
    _ = d ^ n * (1 + t) ^ n * (Real.exp (d * t))⁻¹ := by ring
    _ ≤ _ := h'.trans_eq (by field_simp [Real.exp_ne_zero (d * t)])

private noncomputable def incidentModeEnergy (a : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (b : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℝ :=
  (p.1 * p.1) * ((a (p.2 - (p.1 - 1) • v) * a (p.2 - (p.1 - 1) • v)) *
    Real.exp (-2 * b * (p.1 - 1)))

private theorem contDiff_incidentModeEnergy {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (v : ℝ × ℝ) (b : ℝ) : ContDiff ℝ ∞ (incidentModeEnergy a v b) := by
  unfold incidentModeEnergy
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2 - (p.1 - 1) • v) :=
    contDiff_snd.sub ((contDiff_fst.sub contDiff_const).smul contDiff_const)
  have hA := ha.comp hshift
  exact (contDiff_fst.mul contDiff_fst).mul
    ((hA.mul hA).mul ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp))

private theorem exists_bound_incidentModeEnergy {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (v : ℝ × ℝ) {b d : ℝ} (hd : d < 2 * b) (n k : ℕ)
    (hjet : ∃ M, ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ M) :
    ∃ C ≥ 0, ∀ p : ℝ × (ℝ × ℝ), 0 ≤ p.1 →
      (1 + p.1) ^ k * ‖iteratedFDeriv ℝ n (incidentModeEnergy a v b) p‖ ≤
        C * Real.exp (-d * p.1) := by
  obtain ⟨M, hM⟩ := hjet
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  let T := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) - T.smulRight v
  let S : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := (-2 * b) • T
  let A := fun p => a (L p + v)
  let E := fun p => Real.exp (S p + 2 * b)
  have hA : ContDiff ℝ ∞ A := ha.comp (L.contDiff.add contDiff_const)
  have hE : ContDiff ℝ ∞ E := (S.contDiff.add contDiff_const).exp
  have hS (p : ℝ × (ℝ × ℝ)) : S p + 2 * b = -2 * b * (p.1 - 1) := by
    change (-2 * b) * p.1 + 2 * b = _
    ring
  have hMode : incidentModeEnergy a v b = fun p => (T p * T p) * ((A p * A p) * E p) := by
    funext p
    have hL : L p + v = p.2 - (p.1 - 1) • v := by
      change p.2 - p.1 • v + v = _
      rw [sub_smul, one_smul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    simp only [incidentModeEnergy, A, E, hL, hS]
    rfl
  let P := (2 : ℝ) ^ n
  let U := M * (1 + ‖L‖) ^ n
  let V := (1 + ‖S‖) ^ n
  let K := P * (P * (P * (P * (U * U) * V)))
  let c := 2 * b - d
  have hc : 0 < c := sub_pos.mpr hd
  let W := Real.exp c * ((k + 2).factorial : ℝ) / c ^ (k + 2)
  refine ⟨K * Real.exp (2 * b) * W, by dsimp [K, U, P, V, W]; positivity, ?_⟩
  intro p hp
  have hTnorm : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun q => ?_
    change ‖q.1‖ ≤ 1 * max ‖q.1‖ ‖q.2‖
    rw [one_mul]
    exact le_max_left _ _
  have hT' (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j (fun q => T q) p‖ ≤ 1 + p.1 := by
    have h := norm_iteratedFDeriv_affine_le
      (g := id) contDiff_id T 0 j p
    simp only [id_eq, add_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_id] at h
    refine h.trans ?_
    cases j with
    | zero => simp [T, Real.norm_eq_abs, abs_of_nonneg hp]
    | succ j =>
      cases j with
      | zero =>
        simpa using hTnorm.trans (le_add_of_nonneg_right hp)
      | succ j => simpa using (show 0 ≤ 1 + p.1 by positivity)
  have hA' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j A p‖ ≤ U := by
    refine (norm_iteratedFDeriv_affine_le ha L v j p).trans ?_
    refine mul_le_mul (hM j hj _) ?_ (pow_nonneg (norm_nonneg _) _) hM₀
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)
  have hE' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j E p‖ ≤
      V * Real.exp (-2 * b * (p.1 - 1)) := by
    refine (norm_iteratedFDeriv_affine_le Real.contDiff_exp S (2 * b) j p).trans ?_
    rw [norm_iteratedFDeriv_exp, mul_comm (Real.exp _)]
    rw [hS]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj))
      (Real.exp_pos _).le
  have hfT : ContDiff ℝ ∞ (fun q => T q) := T.contDiff
  have hTT (j) (hj : j ≤ n) := norm_iteratedFDeriv_mul_le_bounds hfT hfT hj hT' hT'
  have hAA (j) (hj : j ≤ n) := norm_iteratedFDeriv_mul_le_bounds hA hA hj hA' hA'
  have hAAE (j) (hj : j ≤ n) :=
    norm_iteratedFDeriv_mul_le_bounds (hA.mul hA) hE hj hAA hE'
  have hbound : ‖iteratedFDeriv ℝ n (incidentModeEnergy a v b) p‖ ≤
      K * ((1 + p.1) ^ 2 * Real.exp (-2 * b * (p.1 - 1))) := by
    rw [hMode]
    refine (norm_iteratedFDeriv_mul_le_bounds (hfT.mul hfT) ((hA.mul hA).mul hE)
      (le_refl n) hTT hAAE).trans_eq ?_
    dsimp only [K, P]
    ring
  calc
    _ ≤ (1 + p.1) ^ k * (K * ((1 + p.1) ^ 2 * Real.exp (-2 * b * (p.1 - 1)))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (K * Real.exp (2 * b)) *
        ((1 + p.1) ^ (k + 2) * Real.exp (-c * p.1)) * Real.exp (-d * p.1) := by
      rw [show -2 * b * (p.1 - 1) = 2 * b + (-c * p.1) + (-d * p.1) by dsimp [c]; ring,
        Real.exp_add, Real.exp_add, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (k + 2) hc hp) (by
        dsimp [K, U, P, V]; positivity)) (Real.exp_pos _).le

/-- A polynomial time weight preserves uniform exponential decay of each joint
Fréchet derivative, at every rate strictly below the doubled modal damping rates.
A derivative of order `n` uses uniform spatial profile bounds through order `n + 1`. -/
theorem exists_bound_iteratedFDeriv_slowIncidentSource {s : Finset ι}
    {a : ι → ℝ × ℝ → ℝ} (ha : ∀ i ∈ s, ContDiff ℝ ∞ (a i))
    (v : ι → ℝ × ℝ) (b : ι → ℝ) {d : ℝ} (hd : ∀ i ∈ s, d < 2 * b i) (n k : ℕ)
    (hjet : ∀ i ∈ s, ∃ M, ∀ j ≤ n + 1, ∀ y, ‖iteratedFDeriv ℝ j (a i) y‖ ≤ M) :
    ∃ C ≥ 0, ∀ p : ℝ × (ℝ × ℝ), 0 ≤ p.1 →
      (1 + p.1) ^ k *
        ‖iteratedFDeriv ℝ n (fun q : ℝ × (ℝ × ℝ) =>
          slowIncidentSource s a v b q.1 q.2) p‖ ≤ C * Real.exp (-d * p.1) := by
  classical
  let G := fun p => ∑ i ∈ s, incidentModeEnergy (a i) (v i) (b i) p
  have hmode (i : ι) (hi : i ∈ s) := contDiff_incidentModeEnergy (ha i hi) (v i) (b i)
  have hG : ContDiff ℝ ∞ G := ContDiff.sum hmode
  let u : ℝ × (ℝ × ℝ) := (1, 0)
  let D := fun p => fderiv ℝ G p u
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hD : ContDiff ℝ ∞ D := hDG.clm_apply contDiff_const
  have hsrc : (fun q : ℝ × (ℝ × ℝ) => slowIncidentSource s a v b q.1 q.2) =
      fun q => (1 / 8 : ℝ) • D q := by
    funext p
    have hs : (fun r : ℝ => (r ^ 2 *
        (∑ i ∈ s, (a i (p.2 - (r - 1) • v i) * Real.exp (-b i * (r - 1))) ^ 2)) / 2) =
        fun r => (1 / 2) * G (r, p.2) := by
      funext r
      dsimp only [G]
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [incidentModeEnergy, show -2 * b i * ((r, p.2).1 - 1) =
        -b i * (r - 1) + -b i * (r - 1) by dsimp; ring, Real.exp_add]
      dsimp
      ring
    have hp : HasDerivAt (fun r : ℝ => (r, p.2)) u p.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have hGp := (hG.differentiable (by simp) (p.1, p.2)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ => G (r, p.2)) (D p) p.1 := by
      simpa only [D, Function.comp_def, Prod.eta] using hGp.comp_hasDerivAt p.1 hp
    rw [slowIncidentSource, hs, deriv_const_mul_field, hline.deriv, smul_eq_mul]
    ring
  have hbound (i : ι) (hi : i ∈ s) :=
    exists_bound_incidentModeEnergy (ha i hi) (v i) (hd i hi) (n + 1) k (hjet i hi)
  choose C hC₀ hC using hbound
  let Csum := ∑ i ∈ s.attach, C i i.property
  refine ⟨Csum, Finset.sum_nonneg (fun i _ => hC₀ i i.property), ?_⟩
  intro p hp
  have hDle : ‖iteratedFDeriv ℝ n D p‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G p‖ := by
    have hu : ‖u‖ = 1 := by
      simp only [u, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    simpa only [hu, one_mul, norm_iteratedFDeriv_fderiv] using
      norm_iteratedFDeriv_clm_apply_const (c := u) (x := p)
        hDG.contDiffAt (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hsrcle : ‖iteratedFDeriv ℝ n (fun q : ℝ × (ℝ × ℝ) =>
      slowIncidentSource s a v b q.1 q.2) p‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G p‖ := by
    rw [hsrc, iteratedFDeriv_const_smul_apply' (hD.of_le (by simp)).contDiffAt, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hDle
  have hsum : ‖iteratedFDeriv ℝ (n + 1) G p‖ ≤
      ∑ i ∈ s.attach, ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖ := by
    unfold G
    rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((hmode i hi).of_le (by simp)).contDiffAt),
      Finset.sum_attach s (fun i =>
        ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖)]
    exact norm_sum_le _ _
  calc
    _ ≤ (1 + p.1) ^ k *
        (∑ i ∈ s.attach, ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖) :=
      mul_le_mul_of_nonneg_left (hsrcle.trans hsum) (by positivity)
    _ ≤ _ := by
      dsimp only [Csum]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hC i i.property p hp

/-- Weighted decay of the source value uses only uniform bounds on each profile
and on its first spatial derivative. -/
theorem exists_bound_slowIncidentSource {s : Finset ι}
    {a : ι → ℝ × ℝ → ℝ} (ha : ∀ i ∈ s, ContDiff ℝ ∞ (a i))
    (v : ι → ℝ × ℝ) (b : ι → ℝ) {d : ℝ} (hd : ∀ i ∈ s, d < 2 * b i) (k : ℕ)
    (hbound : ∀ i ∈ s, ∃ A B : ℝ, ∀ y, |a i y| ≤ A ∧ ‖fderiv ℝ (a i) y‖ ≤ B) :
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ y, (1 + t) ^ k * |slowIncidentSource s a v b t y| ≤
      C * Real.exp (-d * t) := by
  have hjet (i : ι) (hi : i ∈ s) : ∃ M, ∀ j ≤ 0 + 1, ∀ y,
      ‖iteratedFDeriv ℝ j (a i) y‖ ≤ M := by
    obtain ⟨A, B, h⟩ := hbound i hi
    refine ⟨max A B, fun j hj y => ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (h y).1.trans (le_max_left ..)
    · rw [norm_iteratedFDeriv_one]
      exact (h y).2.trans (le_max_right ..)
  obtain ⟨C, hC₀, hC⟩ := exists_bound_iteratedFDeriv_slowIncidentSource ha v b hd 0 k hjet
  exact ⟨C, hC₀, fun t ht y => by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC (t, y) ht⟩

end NLW

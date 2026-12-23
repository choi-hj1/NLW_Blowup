module

public import NLW.Oscillator.GapMixed

import NLW.Oscillator.RegularJoint
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint smoothness of the periodic gap forms

Section 8.9, proof of Lemma 8.14: the forms `S_j(k, θ)` of Theorem 4 enter the test `S_*` at the
frequency `k` of the metric and at the rapid phase `θ`, and the test is differentiated along both.
They are smooth in the two variables together for `k > 0`, including at the period seam.

* `contDiffOn_backwardHillTransfer_joint`: the backward normalized transfer.
* `contDiffOn_centeredPeriodicHillForm_joint`: the centered periodic form.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Ent" => Fin 2 → Fin 2 → ℝ

/-- Right multiplication by a fixed matrix. -/
private def rightMul (A : Mat) : Ent →L[ℝ] Ent :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y i j ↦ ∑ l, Y i l * A l j
      map_add' := fun Y Z ↦ by
        funext i j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by
        funext i j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }

private theorem rightMul_apply (A : Mat) (Y : Ent) (i j : Fin 2) :
    rightMul A Y i j = ∑ l, Y i l * A l j := rfl

variable {V : ℝ → ℝ}

/-- The backward normalized transfer is smooth jointly in the frequency and the initial time. -/
theorem contDiffOn_backwardHillTransfer_joint (hV : ContDiff ℝ ∞ V) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ normalizedHillTransfer p.1 hV.continuous p.2 0 i j)
      (Ioi 0 ×ˢ univ) := by
  rintro ⟨k, t⟩ ⟨hk, -⟩
  have hk : 0 < k := hk
  refine ContDiffAt.contDiffWithinAt ?_
  let a := t - 1
  let b := t + 1
  let κ := Real.log k
  let A₁ : Mat := !![0, 1; -1, 0]
  let A₂ : Mat := !![0, 0; -1, 0]
  let L (x s : ℝ) : Ent →L[ℝ] Ent :=
    -(Real.exp x • rightMul A₁ + (V s * Real.exp (-x)) • rightMul A₂)
  have hL : ContDiff ℝ ∞ (uncurry L) := by
    have h₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp p.1) := Real.contDiff_exp.comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ V p.2 * Real.exp (-p.1)) :=
      (hV.comp contDiff_snd).mul (Real.contDiff_exp.comp contDiff_fst.neg)
    exact ((h₁.smul contDiff_const).add (h₂.smul contDiff_const)).neg
  let Y (x s : ℝ) : Ent := normalizedHillTransfer (Real.exp x) hV.continuous s a
  have h₀ (x : ℝ) : Y x a = (1 : Mat) :=
    normalized_hill_transfer_initial hV.continuous (Real.exp_pos x).ne'
  have hY (x s : ℝ) : HasDerivAt (Y x) (L x s (Y x s)) s := by
    have hx := (Real.exp_pos x).ne'
    have h := hasDerivAt_inv_normalizedHillTransfer (a := a) hV.continuous hx s
    simp only [inv_normalized_hill_transfer hV.continuous hx] at h
    refine HasDerivAt.congr_deriv (show HasDerivAt (Y x) _ s from h) ?_
    funext i j
    change -(∑ l, Y x s i l * scaledHillGenerator (Real.exp x) (V s) l j) =
      -(Real.exp x * rightMul A₁ (Y x s) i j + V s * Real.exp (-x) * rightMul A₂ (Y x s) i j)
    rw [rightMul_apply, rightMul_apply, Real.exp_neg]
    fin_cases j <;> simp [Fin.sum_univ_two, scaledHillGenerator, A₁, A₂] <;> ring
  have hs := contDiffOn_uncurry_of_hasDerivAt_homogeneous_ode (c := κ - 1) (d := κ + 1) (a := a)
    (b := b) (by simp only [a, b]; linarith only) hL (fun x _ ↦ h₀ x) (fun x _ s ↦ hY x s)
  have hloc : ContDiffAt ℝ ∞ (uncurry Y) (κ, t) := hs.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨sub_one_lt κ, lt_add_one κ⟩, ⟨sub_one_lt t, lt_add_one t⟩⟩)
  have hlog : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2)) (k, t) :=
    ((Real.contDiffAt_log.mpr hk.ne').comp (k, t) contDiffAt_fst).prodMk contDiffAt_snd
  have hc := ContDiffAt.comp (k, t) (g := uncurry Y) hloc hlog
  have hc' (l m : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Y (Real.log p.1) p.2 l m) (k, t) :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hc l) m
  have hE (l m : Fin 2) : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ ↦ normalizedHillTransfer p.1 hV.continuous a 0 l m) (k, t) :=
    ContDiffAt.comp (k, t) (g := fun u ↦ normalizedHillTransfer u hV.continuous a 0 l m)
      (contDiffAt_pi.mp (contDiffAt_pi.mp
        (contDiffAt_normalizedHillTransfer hV.continuous hk.ne') l) m) contDiffAt_fst
  have hsum : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      ∑ l, normalizedHillTransfer p.1 hV.continuous a 0 i l * Y (Real.log p.1) p.2 l j) (k, t) :=
    ContDiffAt.sum fun l _ ↦ (hE i l).mul (hc' l j)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := (k, t))).eventually (Ioi_mem_nhds hk)] with p hp
  have hp : 0 < p.1 := hp
  rw [← normalized_hill_transfer_mul hV.continuous hp.ne' p.2 a 0, Matrix.mul_apply]
  simp only [Y, Real.exp_log hp]

/-- The unextended pullback is smooth jointly in the frequency and the angle. -/
private theorem contDiffOn_hillGapPullback_joint (hV : ContDiff ℝ ∞ V) (σ h : ℝ) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ hillGapPullback p.1 σ h hV.continuous p.2 i j)
      (Ioi 0 ×ˢ univ) := by
  have hP := contDiffOn_backwardHillTransfer_joint hV
  have hM (l m : Fin 2) : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ normalizedHillTransfer p.1 hV.continuous 0 Real.pi l m) (Ioi 0 ×ˢ univ) := by
    have h := contDiffOn_normalizedHillTransfer hV.continuous 0 Real.pi
    exact ContDiffOn.comp (g := fun u ↦ normalizedHillTransfer u hV.continuous 0 Real.pi l m)
      (contDiffOn_pi.mp (contDiffOn_pi.mp h l) m) contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hR (l m : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      gapMatrix σ h (normalizedHillTransfer p.1 hV.continuous 0 Real.pi) p.2 l m)
        (Ioi 0 ×ˢ univ) := by
    have hχ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gapInterpolationCutoff p.2) (Ioi 0 ×ˢ univ) :=
      (contDiff_gapInterpolationCutoff.comp contDiff_snd).contDiffOn
    have hb (N : Mat) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
        gapPullback (normalizedHillTransfer p.1 hV.continuous 0 Real.pi) N l m)
          (Ioi 0 ×ˢ univ) := by
      simp only [gapPullback, Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun r _ ↦ (ContDiffOn.sum fun q _ ↦
        (hM q l).mul contDiffOn_const).mul (hM r m)
    simp only [gap_matrix_apply, gapInterpolation]
    have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) (Ioi 0 ×ˢ univ) := contDiff_snd.contDiffOn
    exact ((contDiffOn_const.sub hχ).mul (contDiffOn_const.add
      ((contDiffOn_const.mul ht).mul contDiffOn_const))).add
        (hχ.mul ((hb _).add ((contDiffOn_const.mul (ht.sub contDiffOn_const)).mul (hb _))))
  have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∑ r, (∑ q,
      normalizedHillTransfer p.1 hV.continuous p.2 0 q i *
        gapMatrix σ h (normalizedHillTransfer p.1 hV.continuous 0 Real.pi) p.2 q r) *
          normalizedHillTransfer p.1 hV.continuous p.2 0 r j) (Ioi 0 ×ˢ univ) :=
    ContDiffOn.sum fun r _ ↦ (ContDiffOn.sum fun q _ ↦ (hP q i).mul (hR q r)).mul (hP r j)
  refine hsum.congr fun p hp ↦ ?_
  have hk : p.1 ≠ 0 := (mem_Ioi.mp hp.1).ne'
  simp only [hillGapPullback, gapPullback, inv_normalized_hill_transfer hV.continuous hk,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- The periodic form agrees with the pullback in a neighbourhood of the closed period which does
not depend on the frequency. -/
private theorem periodicHillForm_eq_pullback (hV : Continuous V) (hper : Periodic V Real.pi)
    {k : ℝ} (hk : k ≠ 0) (σ h : ℝ) {t : ℝ} (ht : t ∈ Ioo (-(Real.pi / 4)) (Real.pi + Real.pi / 4)) :
    periodicHillForm k σ h hV t = hillGapPullback k σ h hV t := by
  have hp := periodic_periodicHillForm k σ h hV
  have hI := eqOn_periodicExtension_Ico Real.pi_pos (hillGapPullback k σ h hV)
  have hpi := Real.pi_pos
  rcases lt_or_ge t 0 with h₀ | h₀
  · rw [← hp t, ← hill_gap_pullback_add_period_on_plateaus hV hper hk ht.1.le (by linarith) σ h]
    exact hI ⟨by linarith only [ht.1, hpi], by linarith only [h₀]⟩
  rcases lt_or_ge t Real.pi with h₁ | h₁
  · exact hI ⟨h₀, h₁⟩
  · have hs : t - Real.pi + Real.pi = t := sub_add_cancel _ _
    rw [← hp.sub_eq t]
    have h₂ := hill_gap_pullback_add_period_on_plateaus hV hper hk
      (t := t - Real.pi) (by linarith only [h₁, hpi]) (by linarith only [ht.2]) σ h
    rw [hs] at h₂
    rw [h₂]
    exact hI ⟨sub_nonneg.mpr h₁, by linarith only [ht.2, hpi]⟩

/-- Theorem 4: the centered periodic form of a smooth `π`-periodic potential is smooth in the
frequency `k > 0` and the angle together. -/
theorem contDiffOn_centeredPeriodicHillForm_joint (hV : ContDiff ℝ ∞ V)
    (hper : Periodic V Real.pi) (σ h : ℝ) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ centeredPeriodicHillForm p.1 σ h hV.continuous p.2 i j)
      (Ioi 0 ×ˢ univ) := by
  have hW : ContDiff ℝ ∞ (fun r ↦ V (r + -(Real.pi / 2))) := hV.comp (contDiff_id.add contDiff_const)
  have hWp : Periodic (fun r ↦ V (r + -(Real.pi / 2))) Real.pi := hper.add_const _
  have hpi := Real.pi_pos
  rintro ⟨k, θ⟩ ⟨hk, -⟩
  have hk : 0 < k := hk
  let u := θ + Real.pi / 2
  let q := toIcoDiv Real.pi_pos 0 u
  have hu : u - q • Real.pi ∈ Ico 0 Real.pi := by
    rw [self_sub_toIcoDiv_zsmul]
    exact toIcoMod_mem_Ico' Real.pi_pos u
  have hF := contDiffOn_hillGapPullback_joint hW σ h i j
  let T (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + Real.pi / 2 - q • Real.pi)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).sub
    contDiff_const)
  have hat : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      hillGapPullback p.1 σ h hW.continuous p.2 i j) (T (k, θ)) :=
    hF.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hk, mem_univ _⟩)
  refine ContDiffAt.contDiffWithinAt ((ContDiffAt.comp (k, θ)
    (g := fun p : ℝ × ℝ ↦ hillGapPullback p.1 σ h hW.continuous p.2 i j) hat
      hT.contDiffAt).congr_of_eventuallyEq ?_)
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧
      (T p).2 ∈ Ioo (-(Real.pi / 4)) (Real.pi + Real.pi / 4)} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_snd.comp hT.continuous))
  filter_upwards [hopen.mem_nhds ⟨hk, by linarith only [hu.1, hpi], by linarith only [hu.2, hpi]⟩]
    with p hp
  have h₁ := periodicHillForm_eq_pullback hW.continuous hWp hp.1.ne' σ h hp.2
  have h₂ := (periodic_periodicHillForm p.1 σ h hW.continuous).sub_zsmul_eq q
    (x := p.2 + Real.pi / 2)
  exact congrFun (congrFun (h₂.symm.trans h₁) i) j

end NLW

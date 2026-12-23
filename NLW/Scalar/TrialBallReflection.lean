module

public import NLW.Scalar.TrialReflectionStrip
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite reflection across a spatial sphere

The extension changes only the spatial variable, so it preserves every
parameter translation period.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

variable {P Y F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The joint domain of coefficients defined on the closed spatial ball. -/
@[expose] def trialBallDomain (P : Type*) {Y : Type*} [NormedAddCommGroup Y]
    (R : ℝ) : Set (P × Y) := univ ×ˢ Metric.closedBall 0 R

private def ballCutoff (R r : ℝ) (y : Y) : ℝ :=
  Real.smoothTransition (2 - 4 * ((‖y‖ - R) / r))

private def ballSample {k : ℕ} (R : ℝ) (i : Fin (k + 1)) (x : P × Y) : P × Y :=
  (x.1, ((R - trialReflectionTime 0 i (R - ‖x.2‖)) / ‖x.2‖) • x.2)

private def ballExterior (k : ℕ) (R r : ℝ) (f : P × Y → F) (x : P × Y) : F :=
  ballCutoff R r x.2 • ∑ i : Fin (k + 1), trialReflectionWeight i • f (ballSample R i x)

/-- Reflect radially near the sphere and cut off before the outer edge of the collar. -/
def trialBallReflection (k : ℕ) (R r : ℝ) (f : P × Y → F) (x : P × Y) : F :=
  if ‖x.2‖ ≤ R then f x else if ‖x.2‖ < R + r then ballExterior k R r f x else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [InnerProductSpace ℝ Y] in
private theorem mem_ballDomain {R : ℝ} {x : P × Y} :
    x ∈ trialBallDomain P R ↔ ‖x.2‖ ≤ R := by
  simp [trialBallDomain, Metric.mem_closedBall, dist_zero_right]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The finite reflection agrees exactly with the data on the entire closed ball. -/
theorem eqOn_trialBallReflection (k : ℕ) (R r : ℝ) (f : P × Y → F) :
    EqOn (trialBallReflection k R r f) f (trialBallDomain P R) := by
  intro x hx
  simp only [trialBallReflection, ite_eq_left (mem_ballDomain.mp hx)]

omit [InnerProductSpace ℝ Y] in
private theorem cutoff_one {R r : ℝ} (hr : 0 < r) {y : Y} (hy : ‖y‖ ≤ R + r / 4) :
    ballCutoff R r y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : (‖y‖ - R) / r ≤ 1 / 4 := (div_le_iff₀ hr).2 (by linarith)
  linarith

omit [InnerProductSpace ℝ Y] in
private theorem cutoff_zero {R r : ℝ} (hr : 0 < r) {y : Y} (hy : R + r / 2 ≤ ‖y‖) :
    ballCutoff R r y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 1 / 2 ≤ (‖y‖ - R) / r := (le_div_iff₀ hr).2 (by linarith)
  linarith

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The extension vanishes from the midpoint of the exterior collar onwards. -/
theorem trialBallReflection_eq_zero {k : ℕ} {R r : ℝ} (hr : 0 < r)
    {f : P × Y → F} {x : P × Y} (hx : R + r / 2 ≤ ‖x.2‖) :
    trialBallReflection k R r f x = 0 := by
  have hR : ¬ ‖x.2‖ ≤ R := by linarith
  simp only [trialBallReflection, ite_eq_right hR, ballExterior, cutoff_zero hr hx, zero_smul, ite_self]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem sample_mem {k : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((k : ℝ) + 1) * r ≤ R / 2) {x : P × Y}
    (hx : R ≤ ‖x.2‖) (hx' : ‖x.2‖ ≤ R + r) (i : Fin (k + 1)) :
    ballSample R i x ∈ trialBallDomain P R := by
  have ht := trialReflectionTime_mem_Icc i (a := 0) (r := r) (t := R - ‖x.2‖)
    ⟨by linarith, by linarith⟩
  simp only [mem_Icc, zero_add] at ht
  have hp : 0 < ‖x.2‖ := hR.trans_le hx
  have hn : 0 ≤ R - trialReflectionTime 0 i (R - ‖x.2‖) := by linarith [ht.2]
  rw [mem_ballDomain]
  change ‖((R - trialReflectionTime 0 i (R - ‖x.2‖)) / ‖x.2‖) • x.2‖ ≤ R
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hp.le),
    div_mul_cancel₀ _ hp.ne']
  linarith [ht.1]

omit [NormedSpace ℝ P] in
/-- Any parameter period on the closed ball is preserved on every spatial slice.
This applies to each slow angle period and to the independent oscillator period. -/
theorem periodic_trialBallReflection {k : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((k : ℝ) + 1) * r ≤ R / 2) {f : P × Y → F} {p : P}
    (hf : ∀ y ∈ Metric.closedBall (0 : Y) R, Function.Periodic (fun a ↦ f (a, y)) p)
    (y : Y) : Function.Periodic (fun a ↦ trialBallReflection k R r f (a, y)) p := by
  intro a
  by_cases hy : ‖y‖ ≤ R
  · simp only [trialBallReflection, ite_eq_left hy]
    exact hf y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) a
  · by_cases hy' : ‖y‖ < R + r
    · simp only [trialBallReflection, ite_eq_right hy, ite_eq_left hy', ballExterior]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (trialReflectionWeight i • ·)
      exact hf _ (sample_mem hR hb (x := (a, y)) (le_of_not_ge hy) hy'.le i).2 a
    · simp only [trialBallReflection, ite_eq_right hy, ite_eq_right hy']

omit [NormedSpace ℝ P] in
/-- The preserved parameter period as a translation of the full joint
argument, in the form used by periodic convolution. -/
theorem periodic_trialBallReflection_joint {k : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((k : ℝ) + 1) * r ≤ R / 2) {f : P × Y → F} {p : P}
    (hf : ∀ y ∈ Metric.closedBall (0 : Y) R, Function.Periodic (fun a ↦ f (a, y)) p) :
    Function.Periodic (trialBallReflection k R r f) (p, 0) := by
  rintro ⟨a, y⟩
  simpa only [Prod.mk_add_mk, add_zero] using periodic_trialBallReflection hR hb hf y a

/-- A smooth map to the unit ball which fixes every unit vector. -/
private def ballDirection (y : Y) : Y := (2 / (1 + ‖y‖ ^ 2)) • y

private theorem norm_ballDirection_le (y : Y) : ‖ballDirection y‖ ≤ 1 := by
  have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [ballDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith [sq_nonneg (‖y‖ - 1)]

private theorem ballDirection_eq {y : Y} (hy : ‖y‖ = 1) : ballDirection y = y := by
  norm_num [ballDirection, hy]

/-- Reconstruct a spatial point from inward distance and direction. The
direction argument ranges over the ambient spatial space and is mapped into
the unit ball, fixing unit vectors. -/
def trialBallPolarIn (R : ℝ) (z : ℝ × (P × Y)) : P × Y :=
  (z.2.1, (R - z.1) • ballDirection z.2.2)

/-- Near the sphere, take inward distance and the unit spatial direction,
keeping all parameter coordinates. -/
def trialBallPolarOut (R : ℝ) (x : P × Y) : ℝ × (P × Y) :=
  (R - ‖x.2‖, x.1, ‖x.2‖⁻¹ • x.2)

private theorem contDiff_trialBallPolarIn {n : ℕ∞ω} (R : ℝ) :
    ContDiff ℝ n (trialBallPolarIn (P := P) (Y := Y) R) := by
  have hnorm : ContDiff ℝ n (fun y : Y ↦ 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hdir : ContDiff ℝ n (ballDirection (Y := Y)) :=
    (contDiff_const.div hnorm (fun _ ↦ by positivity)).smul contDiff_id
  exact contDiff_snd.fst.prodMk ((contDiff_const.sub contDiff_fst).smul
    (hdir.comp contDiff_snd.snd))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem mapsTo_trialBallPolarIn {R : ℝ} (hR : 0 < R) :
    MapsTo (trialBallPolarIn (P := P) (Y := Y) R)
      (trialReflectionStrip (P × Y) 0 (R / 2)) (trialBallDomain P R) := by
  intro z hz
  obtain ⟨ha, hb⟩ := mem_trialReflectionStrip.mp hz
  change 0 ≤ z.1 at ha
  change z.1 ≤ R / 2 at hb
  have hh : 0 ≤ R - z.1 := by linarith
  rw [mem_ballDomain]
  change ‖(R - z.1) • ballDirection z.2.2‖ ≤ R
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  exact (mul_le_of_le_one_right hh (norm_ballDirection_le _)).trans (by linarith)

private theorem contDiffAt_trialBallPolarOut {n : ℕ∞ω} (R : ℝ) {x : P × Y} (hx : 0 < ‖x.2‖) :
    ContDiffAt ℝ n (trialBallPolarOut R) x := by
  have hn : ContDiffAt ℝ n (fun x : P × Y ↦ ‖x.2‖) x :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hx)
  exact (contDiffAt_const.sub hn).prodMk
    (contDiffAt_fst.prodMk ((hn.inv hx.ne').smul contDiffAt_snd))

private theorem norm_ballUnit {y : Y} (hy : 0 < ‖y‖) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hy.le), inv_mul_cancel₀ hy.ne']

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem trialBallPolarIn_sample {k : ℕ} (R : ℝ) {x : P × Y} (hx : 0 < ‖x.2‖)
    (i : Fin (k + 1)) :
    trialBallPolarIn R (trialReflectionTime 0 i (trialBallPolarOut R x).1, (trialBallPolarOut R x).2) =
      ballSample R i x := by
  simp only [trialBallPolarIn, trialBallPolarOut, ballSample, ballDirection_eq (norm_ballUnit hx),
    smul_smul, div_eq_mul_inv]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem trialBallPolarIn_out (R : ℝ) {x : P × Y} (hx : 0 < ‖x.2‖) :
    trialBallPolarIn R (trialBallPolarOut R x) = x := by
  simp only [trialBallPolarIn, trialBallPolarOut, ballDirection_eq (norm_ballUnit hx), sub_sub_cancel,
    smul_smul, mul_inv_cancel₀ hx.ne', one_smul, Prod.mk.eta]

/-- Near the sphere the radial extension is the product reflection in the
inward distance coordinate. -/
theorem trialBallReflection_eq_polar {k : ℕ} {R r : ℝ} (hr : 0 < r)
    {f : P × Y → F} {x : P × Y} (hx : 0 < ‖x.2‖) (hx' : ‖x.2‖ < R + r / 4) :
    trialBallReflection k R r f x =
      trialReflectionProduct k 0 (f ∘ trialBallPolarIn R) (trialBallPolarOut R x) := by
  by_cases hy : ‖x.2‖ ≤ R
  · rw [trialReflectionProduct_eq_of_le (x := trialBallPolarOut R x) (sub_nonneg.mpr hy)]
    simp only [trialBallReflection, ite_eq_left hy, Function.comp_apply, trialBallPolarIn_out R hx]
  · have hRr : ‖x.2‖ < R + r := by linarith
    rw [trialReflectionProduct_eq_sum_of_le (x := trialBallPolarOut R x) (sub_nonpos.mpr (le_of_not_ge hy))]
    simp only [trialBallReflection, ite_eq_right hy, ite_eq_left hRr, ballExterior, cutoff_one hr hx'.le,
      one_smul, Function.comp_apply, trialBallPolarIn_sample R hx]

/-- At zero inward distance, all mixed jets of the reflected polar coefficient
are the original polar jets on the closed input strip. -/
theorem iteratedFDerivWithin_trialBallPolar_boundary {k j : ℕ} (hj : j ≤ k)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hb : ((k : ℝ) + 1) * r ≤ R / 2)
    {f : P × Y → F} (hf : ContDiffOn ℝ k f (trialBallDomain P R)) (e : P × Y) :
    iteratedFDerivWithin ℝ j (trialReflectionProduct k 0 (f ∘ trialBallPolarIn R))
      (trialReflectionStrip (P × Y) (0 - r) (R / 2)) (0, e) =
    iteratedFDerivWithin ℝ j (f ∘ trialBallPolarIn R)
      (trialReflectionStrip (P × Y) 0 (R / 2)) (0, e) := by
  have hp := hf.comp (contDiff_trialBallPolarIn R).contDiffOn (mapsTo_trialBallPolarIn hR)
  have hx : (0, e) ∈ trialReflectionStrip (P × Y) (0 - r) 0 :=
    mem_trialReflectionStrip.mpr ⟨by linarith, le_rfl⟩
  rw [iteratedFDerivWithin_trialReflectionProduct_strip_left hj hr
    (by simpa only [zero_add] using hb) hp hx]
  have hnear : trialReflectionStrip (P × Y) 0 (R / 2) =ᶠ[𝓝 (0, e)]
      trialReflectionHalfspace (P × Y) 0 := by
    have hn : Prod.fst ⁻¹' Iio (R / 2) ∈ 𝓝 ((0 : ℝ), e) :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < R / 2 by positivity))
    filter_upwards [hn] with z hz
    change z.1 < R / 2 at hz
    simp only [mem_trialReflectionStrip, mem_Icc, trialReflectionHalfspace, mem_prod,
      mem_Ici, mem_univ, and_true, hz.le]
  have he := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := f ∘ trialBallPolarIn R) hnear j
  simp only [trialReflectionTime, sub_zero, mul_zero, add_zero] at he ⊢
  rw [he]
  simpa only [trialReflectionTime, sub_zero, mul_zero, add_zero] using
    (trialReflectionProduct_boundary_jets hj (a := 0) (f := f ∘ trialBallPolarIn R) e)

private theorem contDiffAt_cutoff {n : ℕ∞} {R r : ℝ} {x : P × Y} (hx : 0 < ‖x.2‖) :
    ContDiffAt ℝ n (fun x : P × Y ↦ ballCutoff R r x.2) x := by
  have hn : ContDiffAt ℝ n (fun x : P × Y ↦ ‖x.2‖) x :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hx)
  have harg : ContDiffAt ℝ (n : ℕ∞ω) (fun z : P × Y ↦ 2 - 4 * ((‖z.2‖ - R) / r)) x :=
    contDiffAt_const.sub (contDiffAt_const.mul ((hn.sub contDiffAt_const).div_const r))
  exact (Real.smoothTransition.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt.comp x harg

private theorem contDiffAt_ballSample {k : ℕ} {n : ℕ∞ω}
    (R : ℝ) (i : Fin (k + 1)) {x : P × Y} (hx : 0 < ‖x.2‖) :
    ContDiffAt ℝ n (ballSample R i) x := by
  have hn : ContDiffAt ℝ n (fun x : P × Y ↦ ‖x.2‖) x :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hx)
  unfold ballSample trialReflectionTime
  exact contDiffAt_fst.prodMk (((contDiffAt_const.sub
    (contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.sub hn).sub
      contDiffAt_const)))).div hn hx.ne').smul contDiffAt_snd)

omit [NormedSpace ℝ P] [InnerProductSpace ℝ Y] in
private theorem isOpen_ballAnnulus (a b : ℝ) :
    IsOpen {x : P × Y | a < ‖x.2‖ ∧ ‖x.2‖ < b} :=
  isOpen_Ioo.preimage (continuous_norm.comp continuous_snd)

private theorem contDiffOn_ballExterior {k : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((k : ℝ) + 1) * r ≤ R / 2) {f : P × Y → F}
    (hf : ContDiffOn ℝ k f (trialBallDomain P R)) :
    ContDiffOn ℝ k (ballExterior k R r f) {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r} := by
  have hi (i : Fin (k + 1)) :
      ContDiffOn ℝ k (f ∘ ballSample R i) {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r} :=
    hf.comp (fun _ hx ↦ (contDiffAt_ballSample R i (hR.trans hx.1)).contDiffWithinAt)
      (fun _ hx ↦ sample_mem hR hb hx.1.le hx.2.le i)
  have hc : ContDiffOn ℝ k (fun x : P × Y ↦ ballCutoff R r x.2)
      {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r} :=
    fun _ hx ↦ (contDiffAt_cutoff (n := k) (hR.trans hx.1)).contDiffWithinAt
  exact hc.smul (ContDiffOn.sum fun i _ ↦ (hi i).const_smul _)

/-- The collar extension is jointly differentiable through order k on the full space. -/
theorem contDiff_trialBallReflection {k : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hb : ((k : ℝ) + 1) * r ≤ R / 2)
    {f : P × Y → F} (hf : ContDiffOn ℝ k f (trialBallDomain P R)) :
    ContDiff ℝ k (trialBallReflection k R r f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hnrm : Continuous (fun z : P × Y ↦ ‖z.2‖) := continuous_norm.comp continuous_snd
  rcases lt_trichotomy ‖x.2‖ R with hx | hx | hx
  · have hn := (isOpen_lt hnrm continuous_const).mem_nhds hx
    exact ((hf x (mem_ballDomain.mpr hx.le)).contDiffAt
      (mem_of_superset hn fun _ hy ↦ mem_ballDomain.mpr (le_of_lt hy))).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn fun _ hy ↦ eqOn_trialBallReflection k R r f (mem_ballDomain.mpr (le_of_lt hy)))
  · have hp := hf.comp (contDiff_trialBallPolarIn R).contDiffOn (mapsTo_trialBallPolarIn hR)
    have hs : (trialBallPolarOut R x).1 ∈ Ioo (0 - r) (R / 2) := by
      change 0 - r < R - ‖x.2‖ ∧ R - ‖x.2‖ < R / 2
      rw [hx]
      constructor <;> linarith
    have hg := (contDiffAt_trialReflectionProduct_strip hr (by simpa only [zero_add] using hb)
      hp hs).comp x (contDiffAt_trialBallPolarOut R (hx ▸ hR))
    have hn : x ∈ {z : P × Y | 0 < ‖z.2‖ ∧ ‖z.2‖ < R + r / 4} := by
      change 0 < ‖x.2‖ ∧ ‖x.2‖ < R + r / 4
      rw [hx]
      exact ⟨hR, by linarith⟩
    exact hg.congr_of_eventuallyEq (eventuallyEq_of_mem
      ((isOpen_ballAnnulus 0 (R + r / 4)).mem_nhds hn) fun _ hy ↦ trialBallReflection_eq_polar hr hy.1 hy.2)
  · by_cases hx' : ‖x.2‖ < R + r
    · have hxn : x ∈ {z : P × Y | R < ‖z.2‖ ∧ ‖z.2‖ < R + r} := ⟨hx, hx'⟩
      have hn := (isOpen_ballAnnulus R (R + r)).mem_nhds hxn
      exact ((contDiffOn_ballExterior hR hb hf x hxn).contDiffAt hn).congr_of_eventuallyEq
        (eventuallyEq_of_mem hn fun y hy ↦ by
          change R < ‖y.2‖ ∧ ‖y.2‖ < R + r at hy
          simp only [trialBallReflection, ite_eq_right hy.1.not_ge, ite_eq_left hy.2])
    · have h : R + r / 2 < ‖x.2‖ := by linarith [le_of_not_gt hx']
      have hn := (isOpen_lt continuous_const hnrm).mem_nhds h
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem hn fun _ hy ↦ trialBallReflection_eq_zero hr (le_of_lt hy))

private theorem uniqueDiffOn_trialBallDomain {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (trialBallDomain P (Y := Y) R) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Y) R)
    ((Metric.nonempty_ball.mpr hR).mono Metric.ball_subset_interior_closedBall))

/-- All joint jets of the extension agree with the within-ball jets, including
at the sphere. -/
theorem iteratedFDeriv_trialBallReflection_eq {k j : ℕ} (hj : j ≤ k) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hb : ((k : ℝ) + 1) * r ≤ R / 2)
    {f : P × Y → F} (hf : ContDiffOn ℝ k f (trialBallDomain P R))
    {x : P × Y} (hx : x ∈ trialBallDomain P R) :
    iteratedFDeriv ℝ j (trialBallReflection k R r f) x =
      iteratedFDerivWithin ℝ j f (trialBallDomain P R) x := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_trialBallDomain hR)
    (((contDiff_trialBallReflection hR hr hb hf).of_le (Nat.cast_le.mpr hj)).contDiffAt) hx]
  exact iteratedFDerivWithin_congr (eqOn_trialBallReflection k R r f) hx j

private theorem exists_annularJetBound [ProperSpace Y] {R r : ℝ} (hR : 0 < R)
    (j : ℕ) {g : P × Y → F}
    (hg : ∀ x : P × Y, 0 < ‖x.2‖ → ContDiffAt ℝ j g x)
    (htrans : ∀ p y, iteratedFDeriv ℝ j g (p, y) = iteratedFDeriv ℝ j g (0, y)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : P × Y, R ≤ ‖x.2‖ → ‖x.2‖ ≤ R + r →
      ‖iteratedFDeriv ℝ j g x‖ ≤ B := by
  let U : Set (P × Y) := {x | 0 < ‖x.2‖}
  let K : Set (P × Y) := ({0} : Set P) ×ˢ
    (Metric.closedBall (0 : Y) (R + r) ∩ {y | R ≤ ‖y‖})
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have hKU : K ⊆ U := fun _ hx ↦ hR.trans_le hx.2.2
  have hk : IsCompact K := isCompact_singleton.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hgu : ContDiffOn ℝ j g U := fun x hx ↦ (hg x hx).contDiffWithinAt
  have hc := (hgu.continuousOn_iteratedFDerivWithin (m := j) le_rfl hU.uniqueDiffOn).norm
  have he := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) j hU
  obtain ⟨b, hb⟩ := hk.bddAbove_image ((hc.congr fun x hx ↦ congrArg norm (he hx).symm).mono hKU)
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  rintro ⟨p, y⟩ hy hy'
  rw [htrans p y]
  exact (hb (mem_image_of_mem _ (show (0, y) ∈ K from
    ⟨rfl, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy', hy⟩⟩))).trans
    (le_max_right _ _)

private theorem exists_cutoffJetBound [ProperSpace Y] (N : ℕ) {R r : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ N, ∀ x : P × Y, R ≤ ‖x.2‖ → ‖x.2‖ ≤ R + r →
      ‖iteratedFDeriv ℝ j (fun z : P × Y ↦ ballCutoff R r z.2) x‖ ≤ B := by
  have hb (j : ℕ) := exists_annularJetBound (r := r) hR j
    (g := fun z : P × Y ↦ ballCutoff R r z.2)
    (fun _ hx ↦ contDiffAt_cutoff (n := j) hx) (by
      intro p y
      have h : (fun z : P × Y ↦ ballCutoff R r ((p, 0) + z).2) =
          (fun z : P × Y ↦ ballCutoff R r z.2) := by
        funext z
        simp
      simpa only [h, Prod.mk_add_mk, add_zero, zero_add] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z : P × Y ↦ ballCutoff R r z.2)
          j (p, 0) (0, y)).symm)
  choose B hB hjet using hb
  let C := ∑ j ∈ Finset.range (N + 1), B j
  have hle (j : ℕ) (hj : j ≤ N) : B j ≤ C :=
    Finset.single_le_sum (fun l _ ↦ zero_le_one.trans (hB l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact ⟨C, (hB 0).trans (hle 0 (Nat.zero_le _)),
    fun j hj x hx hx' ↦ (hjet j x hx hx').trans (hle j hj)⟩

private theorem exists_sampleJetBound [ProperSpace Y] {k : ℕ} (i : Fin (k + 1))
    {R r : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ x : P × Y, R ≤ ‖x.2‖ → ‖x.2‖ ≤ R + r →
      ‖iteratedFDeriv ℝ j (ballSample R i) x‖ ≤ D ^ j := by
  have hb (j : ℕ) (hj : 1 ≤ j) := exists_annularJetBound (r := r) hR j
    (g := ballSample (P := P) (Y := Y) R i)
    (fun _ hx ↦ contDiffAt_ballSample R i hx) (by
      intro p y
      have h : (fun z : P × Y ↦ ballSample R i ((p, 0) + z)) =
          (fun z : P × Y ↦ ballSample R i z + (p, 0)) := by
        funext z
        rcases z with ⟨a, w⟩
        simp [ballSample, add_comm p a]
      simpa only [h, iteratedFDeriv_add_const hj, Prod.mk_add_mk, add_zero, zero_add] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := ballSample R i)
          j (p, 0) (0, y)).symm)
  have hb' (j : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ (1 ≤ j → ∀ x : P × Y,
      R ≤ ‖x.2‖ → ‖x.2‖ ≤ R + r → ‖iteratedFDeriv ℝ j (ballSample R i) x‖ ≤ B) := by
    by_cases hj : 1 ≤ j
    · obtain ⟨B, hB, hb⟩ := hb j hj
      exact ⟨B, hB, fun _ ↦ hb⟩
    · exact ⟨1, le_rfl, fun h ↦ (hj h).elim⟩
  choose B hB hjet using hb'
  let D := ∑ j ∈ Finset.range (k + 1), B j
  have hle (j : ℕ) (hj : j ≤ k) : B j ≤ D :=
    Finset.single_le_sum (fun l _ ↦ zero_le_one.trans (hB l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hD := (hB 0).trans (hle 0 (Nat.zero_le _))
  exact ⟨D, hD, fun j hj hj' x hx hx' ↦ ((hjet j hj x hx hx').trans (hle j hj')).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hD hj)⟩

/-- The norm of each joint jet is bounded by a geometric constant times a common
input budget through that order. The constant is independent of the coefficient,
its periods, and its input budget. -/
theorem exists_norm_iteratedFDeriv_trialBallReflection_le [ProperSpace Y]
    {k j : ℕ} (hj : j ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hb : ((k : ℝ) + 1) * r ≤ R / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : P × Y → F) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ k f (trialBallDomain P R) →
      (∀ l ≤ j, ∀ x ∈ trialBallDomain P R,
        ‖iteratedFDerivWithin ℝ l f (trialBallDomain P R) x‖ ≤ M) →
      ∀ x, ‖iteratedFDeriv ℝ j (trialBallReflection k R r f) x‖ ≤ C * M := by
  obtain ⟨B, hB, hcut⟩ := exists_cutoffJetBound (P := P) (Y := Y) (r := r) j hR
  choose D hD hsample using fun i : Fin (k + 1) ↦
    exists_sampleJetBound (P := P) (Y := Y) (r := r) i hR
  let A (l : ℕ) := ∑ i : Fin (k + 1), |trialReflectionWeight i| * (l.factorial * D i ^ l)
  have hA (l : ℕ) : 0 ≤ A l := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (hD i)) _))
  let C := 1 + ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B * A (j - l)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB)) (hA _))
  refine ⟨C, hC, fun f M hM hf hbudget x ↦ ?_⟩
  by_cases hball : ‖x.2‖ ≤ R
  · rw [iteratedFDeriv_trialBallReflection_eq hj hR hr hb hf (mem_ballDomain.mpr hball)]
    exact (hbudget j le_rfl x (mem_ballDomain.mpr hball)).trans (le_mul_of_one_le_left hM hC)
  by_cases hout : ‖x.2‖ < R + r
  · let s : Set (P × Y) := {z | R < ‖z.2‖ ∧ ‖z.2‖ < R + r}
    have hs : IsOpen s := isOpen_ballAnnulus R (R + r)
    have hx : x ∈ s := ⟨lt_of_not_ge hball, hout⟩
    have he : trialBallReflection k R r f =ᶠ[𝓝 x] ballExterior k R r f :=
      eventuallyEq_of_mem (hs.mem_nhds hx) fun z hz ↦ by
        change R < ‖z.2‖ ∧ ‖z.2‖ < R + r at hz
        simp only [trialBallReflection, ite_eq_right hz.1.not_ge, ite_eq_left hz.2]
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds,
      ← iteratedFDerivWithin_of_isOpen j hs hx]
    have hm (i : Fin (k + 1)) : MapsTo (ballSample R i) s (trialBallDomain P R) :=
      fun _ hz ↦ sample_mem hR hb hz.1.le hz.2.le i
    have hd (i : Fin (k + 1)) : ContDiffOn ℝ k (ballSample R i) s :=
      fun _ hz ↦ (contDiffAt_ballSample R i (hR.trans hz.1)).contDiffWithinAt
    have hc : ContDiffOn ℝ k (fun z : P × Y ↦ ballCutoff R r z.2) s :=
      fun _ hz ↦ (contDiffAt_cutoff (n := k) (hR.trans hz.1)).contDiffWithinAt
    let g (i : Fin (k + 1)) := f ∘ ballSample R i
    have hg (i : Fin (k + 1)) : ContDiffOn ℝ k (g i) s := hf.comp (hd i) (hm i)
    let S (z : P × Y) := ∑ i : Fin (k + 1), trialReflectionWeight i • g i z
    have hS : ContDiffOn ℝ k S s := ContDiffOn.sum fun i _ ↦ (hg i).const_smul _
    have hcomp (l : ℕ) (hl : l ≤ j) (i : Fin (k + 1)) :
        ‖iteratedFDerivWithin ℝ l (g i) s x‖ ≤ (l.factorial * D i ^ l) * M := by
      have h := norm_iteratedFDerivWithin_comp_le hf (hd i) (Nat.cast_le.mpr (hl.trans hj))
        (uniqueDiffOn_trialBallDomain hR) hs.uniqueDiffOn (hm i) hx
        (fun a ha ↦ hbudget a (ha.trans hl) _ (hm i hx))
        (D := D i) (fun a ha ha' ↦ by
          rw [iteratedFDerivWithin_of_isOpen a hs hx]
          exact hsample i a ha (ha'.trans (hl.trans hj)) x hx.1.le hx.2.le)
      simpa only [mul_right_comm (l.factorial : ℝ) M] using h
    have hsum (l : ℕ) (hl : l ≤ j) : ‖iteratedFDerivWithin ℝ l S s x‖ ≤ A l * M := by
      have hreg (i : Fin (k + 1)) := ((hg i).of_le (Nat.cast_le.mpr (hl.trans hj))) x hx
      change ‖iteratedFDerivWithin ℝ l (fun z ↦ ∑ i : Fin (k + 1),
        trialReflectionWeight i • g i z) s x‖ ≤
        (∑ i : Fin (k + 1), |trialReflectionWeight i| * (l.factorial * D i ^ l)) * M
      rw [iteratedFDerivWithin_fun_sum_apply hs.uniqueDiffOn hx
        (fun i _ ↦ (hreg i).const_smul (trialReflectionWeight i)), Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      change ‖iteratedFDerivWithin ℝ l (trialReflectionWeight i • g i) s x‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply (hreg i) hs.uniqueDiffOn hx,
        norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcomp l hl i) (abs_nonneg _)
    change ‖iteratedFDerivWithin ℝ j (fun z ↦ ballCutoff R r z.2 • S z) s x‖ ≤ _
    refine (norm_iteratedFDerivWithin_smul_le hc hS hs.uniqueDiffOn hx
      (Nat.cast_le.mpr hj)).trans ?_
    have ht : ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
          ‖iteratedFDerivWithin ℝ l (fun z : P × Y ↦ ballCutoff R r z.2) s x‖ *
          ‖iteratedFDerivWithin ℝ (j - l) S s x‖ ≤
        ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B * A (j - l) * M := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      rw [iteratedFDerivWithin_of_isOpen l hs hx, mul_assoc ((j.choose l : ℝ) * B) (A (j - l)) M]
      exact mul_le_mul_of_nonneg'
        (mul_le_mul_of_nonneg_left (hcut l hl' x hx.1.le hx.2.le) (Nat.cast_nonneg _))
        (hsum _ (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB))
    rw [← Finset.sum_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)
  · have hn : Continuous (fun z : P × Y ↦ ‖z.2‖) := continuous_norm.comp continuous_snd
    have hx : R + r / 2 < ‖x.2‖ := by linarith [le_of_not_gt hout]
    have he : trialBallReflection k R r f =ᶠ[𝓝 x] fun _ ↦ 0 :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const hn).mem_nhds hx)
        fun _ hz ↦ trialBallReflection_eq_zero hr (le_of_lt hz)
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    have hzero : 0 ≤ C * M := mul_nonneg (zero_le_one.trans hC) hM
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hzero
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hzero

end NLW

module

public import NLW.Acoustic.SeedLinearizedLeading
import NLW.Radial.JoinedLinearOrderTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer prescription depends on the base only on the unit sphere

Section 6.1. The coefficients of the small operator `seedTrialOpFarE q A V` are extended from the
unit sphere, and the derivatives of the base `A` which occur in them are along the sphere. So the
operator does not change if `A` is changed off the unit sphere, or on it outside `0.85 < κ < K`.
Therefore the identity `smallOuter_seedTrialOpFarE_eq` for the leading part holds if `A` vanishes on
the unit sphere for `K / 2 < κ < K`; values off the sphere are not restricted.
-/

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

variable {q : JoinedParams}

/-- The points of the unit sphere with `0.85 < κ < K`. -/
private noncomputable def farLocus (q : JoinedParams) : Set Outer :=
    joinedLinearOrderLocus (seedTrialOpFarSet q)

section Congr

variable {u u' : Smooth} (h : ∀ w ∈ farLocus q, (u : Outer → ℝ) w = (u' : Outer → ℝ) w)

include h

private theorem outerField_congr (n : Frame) : ∀ w ∈ farLocus q,
    (q.outerField n u : Outer → ℝ) w = (q.outerField n u' : Outer → ℝ) w := fun w hw => by
  have hl (j : Option (Fin 2 ⊕ Fin 3)) : (joinedLinearOrderLetter q.S j u : Outer → ℝ) w =
      (joinedLinearOrderLetter q.S j u' : Outer → ℝ) w := by
    have h₁ := joinedLinearOrder_letter_eq_zero (S := q.S) (isOpen_Ioo) (u := u - u')
      (fun w hw => sub_eq_zero.2 (h w hw)) j w hw
    rw [map_sub] at h₁
    exact sub_eq_zero.1 h₁
  match n with
  | none => exact hl none
  | some none =>
    change q.Ω.1 * (joinedLinearOrderLetter q.S (some (Sum.inl 0)) u : Outer → ℝ) w +
      q.Ω.2 * (joinedLinearOrderLetter q.S (some (Sum.inl 1)) u : Outer → ℝ) w = _
    rw [hl, hl]
    rfl
  | some (some i) => exact hl (some (Sum.inr i))

private theorem hat_congr (n : Frame) : ∀ w ∈ farLocus q,
    (seedTrialOpHat q n u : Outer → ℝ) w = (seedTrialOpHat q n u' : Outer → ℝ) w := fun w hw => by
  match n with
  | none =>
    change (q.outerField none u : Outer → ℝ) w - (seedTrialOpTurnField q : Outer → ℝ) w *
      (q.outerField (some none) u : Outer → ℝ) w = _
    rw [outerField_congr h none w hw, outerField_congr h (some none) w hw]
    rfl
  | some n => exact outerField_congr h (some n) w hw

end Congr

section Base

variable {A A' : Smooth} (h : ∀ w ∈ farLocus q, (A : Outer → ℝ) w = (A' : Outer → ℝ) w)

include h

private theorem shellFirst_congr (n : Frame) : ∀ w ∈ farLocus q,
    (seedTrialOpShellFirst q A n : Outer → ℝ) w = (seedTrialOpShellFirst q A' n : Outer → ℝ) w :=
  fun w hw => by
    change _ + q.ε⁻¹ * (seedTrialOpHat q n A : Outer → ℝ) w = _ + q.ε⁻¹ * _
    rw [hat_congr h n w hw]

private theorem firstAt_congr {w : Outer} (hw : w ∈ farLocus q) :
    seedTrialOpFirstAt q A w = seedTrialOpFirstAt q A' w := funext fun n =>
        shellFirst_congr h n w hw

private theorem secondAt_congr {w : Outer} (hw : w ∈ farLocus q) :
    seedTrialOpSecondAt q A w = seedTrialOpSecondAt q A' w := funext fun k => funext fun n => by
  change q.ε⁻¹ * (seedTrialOpHat q k (seedTrialOpShellFirst q A n) : Outer → ℝ) w = q.ε⁻¹ * _
  rw [hat_congr (shellFirst_congr h n) k w hw]

private theorem coeff_congr (α : ℝ) (V : Smooth) {w : Outer} (hw : w ∈ farLocus q) :
    (∀ k n, seedTrialOpFarC₂ q α A V k n w = seedTrialOpFarC₂ q α A' V k n w) ∧
      ∀ k, seedTrialOpFarC₁ q α A V k w = seedTrialOpFarC₁ q α A' V k w := by
  refine ⟨fun k n => ?_, fun k => ?_⟩
  · rw [seedTrialOpFarC₂, seedTrialOpFarC₂, firstAt_congr h hw]
  · rw [seedTrialOpFarC₁, seedTrialOpFarC₁, firstAt_congr h hw, secondAt_congr h hw]

/-- The normalized operator of the outer prescription at a point of the unit sphere. -/
private theorem far_congr (V F : Smooth) {w : Outer} (hw : w ∈ farLocus q) :
    seedLinearizedFar q A V F w = seedLinearizedFar q A' V F w := by
  obtain ⟨h₂, h₁⟩ := coeff_congr h q.α V hw
  simp only [seedLinearizedFar, h₂, h₁]

end Base

section Spread

variable {c c' : Outer → ℝ} (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20) (h : ∀ w ∈ farLocus q, c w = c' w)

include h

/-- The projection of a point with `y ≠ 0` to the unit sphere lies over the same height. -/
private theorem proj_mem {w : Outer} (hx : w.1 ∈ seedTrialOpFarSet q) (hy : w.2.2 ≠ 0) :
    c (seedTrialOpProj w) = c' (seedTrialOpProj w) :=
  h _ ⟨hx, norm_seedTrialOpProj hy⟩

include hed in
private theorem spread_congr :
    seedTrialOpSpread (seedTrialOpFarWeight q) c =
        seedTrialOpSpread (seedTrialOpFarWeight q) c' := by
  refine congrArg seedTrialOpSmooth (funext fun w => ?_)
  rcases seedTrialOpFarWeight_support hed w.1 with hx | hx
  · by_cases hy : w.2.2 = 0
    · have h₁ : Real.smoothTransition (4 * ‖w.2.2‖ ^ 2 - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by rw [hy, norm_zero]; norm_num)
      rw [h₁, zero_mul, zero_mul]
    · rw [proj_mem h hx hy]
  · rw [show seedTrialOpFarWeight q w.1 = 0 from hx.self_of_nhds, zero_mul, zero_mul]

private theorem spreadable_congr
    (hc : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) c) :
    SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) c' where
  cutoff := hc.cutoff
  support := hc.support
  smooth z hz hy := by
    refine (hc.smooth z hz hy).congr_of_eventuallyEq ?_
    have hx : ∀ᶠ w : Outer in 𝓝 z, w.1 ∈ seedTrialOpFarSet q :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
    filter_upwards [hx, isOpen_seedTrialOpPunctured.mem_nhds (mem_seedTrialOpPunctured hy)]
        with w h₁ h₂
    exact (proj_mem h h₁ h₂).symm

end Spread

section Operator

variable {A A' : Smooth} (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)
  (h : ∀ w ∈ farLocus q, (A : Outer → ℝ) w = (A' : Outer → ℝ) w) (V : Smooth)

include h

private theorem farD_congr : (∀ k n, ∀ w ∈ farLocus q, seedTrialOpFarD₂ q A V k n w =
      seedTrialOpFarD₂ q A' V k n w) ∧
    (∀ k, ∀ w ∈ farLocus q, seedTrialOpFarD₁ q A V k w = seedTrialOpFarD₁ q A' V k w) ∧
    (∀ w ∈ farLocus q, seedTrialOpFarGap q A w = seedTrialOpFarGap q A' w) ∧
    ∀ w ∈ farLocus q, seedTrialOpFarGapRate q A w = seedTrialOpFarGapRate q A' w := by
  refine ⟨fun k n w hw => ?_, fun k w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [seedTrialOpFarD₂, seedTrialOpFarD₂, (coeff_congr h q.α V hw).1, (coeff_congr h 0 0 hw).1]
  · rw [seedTrialOpFarD₁, seedTrialOpFarD₁, (coeff_congr h q.α V hw).2, (coeff_congr h 0 0 hw).2]
  · rw [seedTrialOpFarGap, seedTrialOpFarGap, (coeff_congr h 0 0 hw).1]
  · rw [seedTrialOpFarGapRate, seedTrialOpFarGapRate, (coeff_congr h 0 0 hw).2]

include hed

private theorem wave_congr : seedTrialOpWave q A = seedTrialOpWave q A' ∧
    seedTrialOpWaveRate q A = seedTrialOpWaveRate q A' :=
  ⟨spread_congr hed (farD_congr h 0).2.2.1, spread_congr hed (farD_congr h 0).2.2.2⟩

private theorem farE_congr : seedTrialOpFarE q A V = seedTrialOpFarE q A' V := by
  obtain ⟨d₂, d₁, -, -⟩ := farD_congr h V
  have h₂ : seedTrialOpHat₂ q A V = seedTrialOpHat₂ q A' V :=
    funext fun k => funext fun n => spread_congr hed (d₂ k n)
  have h₁ : seedTrialOpHat₁ q A V = seedTrialOpHat₁ q A' V := funext fun k =>
      spread_congr hed (d₁ k)
  obtain ⟨w₁, w₂⟩ := wave_congr hed h
  have l₂ : seedTrialOpLead₂ q A = seedTrialOpLead₂ q A' := funext fun n => funext fun p => by
    rw [seedTrialOpLead₂, seedTrialOpLead₂, w₁]
  have l₁ : seedTrialOpLead₁ q A = seedTrialOpLead₁ q A' := funext fun p => by
    rw [seedTrialOpLead₁, seedTrialOpLead₁, w₁, w₂]
  have l₀ : seedTrialOpLead₀ q A = seedTrialOpLead₀ q A' := by
    rw [seedTrialOpLead₀, seedTrialOpLead₀, w₁, w₂]
  rw [seedTrialOpFarE, seedTrialOpFarE, h₂, h₁, l₂, l₁, l₀]

end Operator

/-- A cutoff which is one for `κ ≤ 0.7 K` and zero for `κ ≥ 0.8 K`. -/
private noncomputable def cut (q : JoinedParams) (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (10 * ((1 + q.ε * x) / q.K) - 7)

private theorem contDiff_cut (q : JoinedParams) : ContDiff ℝ ∞ (cut q) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _)).sub contDiff_const))

/-- Section 6.1: the identity `smallOuter_seedTrialOpFarE_eq` for a base `A` which vanishes on the
unit sphere for `K / 2 < κ < K`. At a point of the unit sphere with `0.85 < κ < K` to the right of
the left cutoff, the small operator of the outer prescription is the cutoff times the operator of
the trial field minus the one of the radial background, minus `∂_x (P ∂_x F)` with `P =
seedTrialOpWave q A`. The derivatives of the bases along `∂_κ` are assumed nonzero at the point. -/
public theorem seedResidual_farE_eq (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20) {A V : Smooth}
    (hA : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K →
      (A : Outer → ℝ) w = 0)
    (h₂ : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₂ q A V k n))
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₁ q A V k))
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
        (seedTrialOpFarGap q A))
    (hR : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGapRate q A)) {z : Outer} (hz : ‖z.2.2‖ = 1) (hl : 17 / 20 < 1 + q.ε * z.1)
    (hu : 1 + q.ε * z.1 < q.K) (hc : 1 - q.ε ^ (1 / 8 : ℝ) / 2 < 1 + q.ε * z.1)
    (hs : seedTrialOpFirstAt q A z none ≠ 0) (hr : seedTrialOpFirstAt q 0 z none ≠ 0) (F : Smooth) :
    (q.smallOuter (seedTrialOpFarE q A V) F : Outer → ℝ) z = seedTrialOpFarWeight q z.1 *
        (seedLinearizedFar q A V F z - seedLinearizedFar q 0 0 F z) -
      (q.outerField none (seedTrialOpWave q A * q.outerField none F) : Outer → ℝ) z := by
  have hK := q.K_pos
  let A' : Smooth := joinedSmoothRadialFunction (cut q) (contDiff_cut q) * A
  have hval (w : Outer) : (A' : Outer → ℝ) w = cut q w.1 * (A : Outer → ℝ) w := rfl
  have h : ∀ w ∈ farLocus q, (A : Outer → ℝ) w = (A' : Outer → ℝ) w := fun w hw => by
    obtain ⟨-, h₄⟩ := mem_seedTrialOpFarSet.1 hw.1
    rw [hval]
    rcases le_or_gt (1 + q.ε * w.1) (7 / 10 * q.K) with h₅ | h₅
    · have h₆ : (1 + q.ε * w.1) / q.K ≤ 7 / 10 := (div_le_iff₀ hK).2 h₅
      rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith only [h₆]), sub_zero, one_mul]
    · rw [hA w hw.2 (by linarith only [h₅, hK]) h₄, mul_zero]
  have hzl : z ∈ farLocus q := ⟨mem_seedTrialOpFarSet.2 ⟨hl, hu⟩, hz⟩
  obtain ⟨d₂, d₁, dg, dr⟩ := farD_congr h V
  have hcont : ContinuousAt (fun x : ℝ => 1 + q.ε * x) z.1 := by fun_prop
  have hlead : SeedLinearizedLeadingAt q A' z := by
    refine ⟨hz, ?_, by rwa [← firstAt_congr h hzl], hr⟩
    rcases lt_or_ge (1 + q.ε * z.1) (91 / 100 * q.K) with h₃ | h₃
    · refine Or.inl ?_
      filter_upwards [hcont.eventually (lt_mem_nhds hc), hcont.eventually (gt_mem_nhds h₃)]
          with x h₄ h₅
      exact seedTrialOpFarWeight_eq_one h₄.le h₅.le
    · refine Or.inr ?_
      have hcz : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
      filter_upwards [hcz.continuousAt.eventually (lt_mem_nhds
        (show 8 / 10 * q.K < 1 + q.ε * z.1 by linarith only [h₃, hK]))] with v hv
      have h₆ : 8 / 10 ≤ (1 + q.ε * v.1) / q.K := (le_div_iff₀ hK).2 hv.le
      rw [hval, cut, Real.smoothTransition.one_of_one_le (by linarith only [h₆]), sub_self,
          zero_mul]
      rfl
  have key := smallOuter_seedTrialOpFarE_eq hlead (spreadable_congr dg hW) (spreadable_congr dr hR)
    (V := V) (fun k n => spreadable_congr (d₂ k n) (h₂ k n)) (fun k =>
        spreadable_congr (d₁ k) (h₁ k)) F
  rw [farE_congr hed h V, (wave_congr hed h).1, far_congr h V F hzl]
  exact key

end NLW

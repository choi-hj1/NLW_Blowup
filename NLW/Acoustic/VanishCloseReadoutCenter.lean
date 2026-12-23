module

public import NLW.Acoustic.VanishCloseReadoutAxis
public import NLW.Acoustic.VanishCloseSymbolsFrozen

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cone at the center for the frozen base

Section 7.5. For the symbols of the joined graph the drift and the deviation of the metric from the
identity at the center are bounded by the slow time derivative and the spatial gradient of the base
there. This gives the cone used for the passage through the axis, for every control bounded by `C₀`.

* `graphHighJet_center_bounds`: the bounds in terms of the phase jet.
* `graphJoinFrozenSymbols_center_cone`: the cone for the actual frozen symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- The time principal entry at the center is one minus the square of the spatial jet. -/
theorem graphHighJetPrincipal_center_time {d : ST →L[ℝ] ℝ} {g : Space}
    (hd : ∀ w : Space, d (0, w) = ⟪g, w⟫_ℝ) :
    graphHighJetPrincipal d 0 0 0 = 1 - ‖g‖ ^ 2 := by
  have hb (i : Fin 3) : ⟪g, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = g i := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have h (v : ST) : graphCoordinateComponent 0 (graphHighJetVector d 0 v) = v.1 - ⟪g, v.2⟫_ℝ := by
    rw [← hd]
    simp [graphCoordinateComponent, graphHighJetVector]
  simp only [graphHighJetPrincipal, h, hb, inner_zero_right, sub_zero, mul_one, zero_sub,
    neg_mul_neg]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

/-- At the center the drift and the deviation of the metric factor from one are at most
four times the size of the phase jet. -/
theorem graphHighJet_center_bounds {d : ST →L[ℝ] ℝ} {g : Space} {margin β : ℝ} {χ : Space → ℝ}
    (hd : ∀ w : Space, d (0, w) = ⟪g, w⟫_ℝ) (hm : 0 < margin) (hP : margin ≤ 1 - ‖g‖ ^ 2)
    (hχ : χ 0 = 1) (hβ : β ≤ 1 / 16) (hg : ‖g‖ ≤ β) (hs : |d (1, 0)| ≤ β) :
    ‖graphHighJetDrift margin χ d 0‖ ≤ 4 * β ∧
      |(1 + d (1, 0)) ^ 2 / graphHighJetPrincipal d 0 0 0 - 1| ≤ 4 * β := by
  have hβ₀ : 0 ≤ β := (norm_nonneg g).trans hg
  have hPe := graphHighJetPrincipal_center_time hd
  have hB : graphHighJetDrift margin χ d 0 = ((1 + d (1, 0)) / (1 - ‖g‖ ^ 2)) • g := by
    ext i
    rw [graphHighJetDrift_center_apply hm (hP.trans_eq hPe.symm) hχ, hPe, hd, PiLp.smul_apply,
      smul_eq_mul]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial]
    ring
  have hs' := abs_le.mp hs
  have hg₂ : ‖g‖ ^ 2 ≤ β * (1 / 16) := by
    rw [pow_two]
    exact mul_le_mul hg (hg.trans hβ) (norm_nonneg _) hβ₀
  have hP₁ : 1 / 2 ≤ 1 - ‖g‖ ^ 2 := by linarith only [hg₂, hβ]
  have hP₀ : 0 < 1 - ‖g‖ ^ 2 := one_half_pos.trans_le hP₁
  have hd₂ : d (1, 0) ^ 2 ≤ β * (1 / 16) := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hs (hs.trans hβ) (abs_nonneg _) hβ₀
  constructor
  · rw [hB, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hP₀]
    have h1 : |1 + d (1, 0)| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hs'.1, hβ], by linarith only [hs'.2, hβ]⟩
    have h2 : |1 + d (1, 0)| / (1 - ‖g‖ ^ 2) ≤ 4 :=
      (div_le_iff₀ hP₀).mpr (by linarith only [h1, hP₁])
    exact mul_le_mul h2 hg (norm_nonneg _) (by norm_num)
  · rw [hPe]
    have e : (1 + d (1, 0)) ^ 2 / (1 - ‖g‖ ^ 2) - 1 =
        (2 * d (1, 0) + d (1, 0) ^ 2 + ‖g‖ ^ 2) / (1 - ‖g‖ ^ 2) := by
      field_simp
      ring
    have h3 : β * (15 / 16) ≤ β * (1 - ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hg₂, hβ]) hβ₀
    rw [e, abs_div, abs_of_pos hP₀, div_le_iff₀ hP₀]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hs'.1, sq_nonneg (d (1, 0)), sq_nonneg ‖g‖, h3, hβ₀]
    · linarith only [hs'.2, hd₂, hg₂, h3, hβ₀]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- Lemma 7.6, step 5 of the proof, for the frozen joined graph: if the slow time derivative and the
spatial gradient of the base at the center are at most `β`, the spatial velocity at the center is
within `4 (4 + C₀) β` of the unit covector, for every control bounded by `C₀`. -/
theorem graphJoinFrozenSymbols_center_cone (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ)
    {L₁ L₂ : ℝ} (δ : ℝ) {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hq : 0 < q) (hqr : q < r) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ}
    (hm : 0 < margin) (hε : 0 ≤ ε) (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
      (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
       ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
    {R : ℝ} (hR : 0 ≤ R) {β C₀ : ℝ} (hβ : β ≤ 1 / 16)
    (hgrad : ∀ θ, ‖gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) 0‖ ≤ β)
    (hslow : ∀ θ,
      |fderiv ℝ (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, 0) (1, 0)| ≤ β) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    ∀ (δ' : ℝ), ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity L.k L.mom L.Ω δ' (θ, 0, ξ) v).2.1 - ξ‖ ≤ (4 + C₀) * (4 * β) := by
  intro L δ' θ hθ ξ hξ v hv
  let d : TorusPhase → ST →L[ℝ] ℝ := fun p ↦ graphHighPhaseJet
    (graphJoinTorusPhase eG L₁ L₂ base corr) δ (graphJoinTorusRate rate L₁ L₂) (0, p, 0)
  have hχ : graphSourceCutoff hq hqr 0 = 1 :=
    (graph_source_cutoff_spec hq hqr).2.2.2.2 0 (mem_closedBall_self hq.le)
  have hjet (p : TorusPhase) (hp : p ∈ torusPhaseSet) :
      ∃ g : Space, (∀ w : Space, d p (0, w) = ⟪g, w⟫_ℝ) ∧ margin ≤ 1 - ‖g‖ ^ 2 ∧
        ‖g‖ ≤ β ∧ |d p (1, 0)| ≤ β := by
    obtain ⟨t, ht⟩ := exists_graphHighPhaseJet_eq_slice (rate := rate) (δ := δ) hL₁ hL₂
      (fun i hi ↦ (hf i hi).of_le (by norm_num)) h₁ h₂ hp
    have hd : HasFDerivAt (graphTrialBallSlowSlice rate t (base ∘ eG.symm)) (d p) (0, 0) := ht 0
    have hx : HasFDerivAt (fun x : Space ↦ (base ∘ eG.symm) (t, x))
        ((d p).comp (ContinuousLinearMap.inr ℝ ℝ Space)) 0 := by
      have h := hd.comp (0 : Space) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : Space))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add]
    let g := gradient (fun x : Space ↦ (base ∘ eG.symm) (t, x)) 0
    have hgap : ‖g‖ + ε ≤ 1 := by
      have h := (hgeom t 0 (mem_ball_self (hq.trans hqr))).1
      simpa only [inner_zero_right, sub_zero] using h
    refine ⟨g, fun w ↦ ?_, ?_, hgrad t, ?_⟩
    · change _ = ⟪(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ _ 0), w⟫_ℝ
      rw [InnerProductSpace.toDual_symm_apply, hx.fderiv]
      rfl
    · have h1 : ε ^ 2 ≤ (1 - ‖g‖) ^ 2 := pow_le_pow_left₀ hε (by linarith only [hgap]) 2
      have h2 : ‖g‖ ^ 2 ≤ ‖g‖ * 1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith only [hgap, hε]) (norm_nonneg g)
      linarith only [h1, h2, hmε]
    · rw [← hd.fderiv]
      exact hslow t
  refine L.center_velocity_sub_le hR (W := fun p ↦
    (1 + d p (1, 0)) ^ 2 / graphHighJetPrincipal (d p) 0 0 0) (by linarith only [hβ])
    (fun p hp ζ ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hθ hξ hv
  all_goals obtain ⟨g, h1, h2, h3, h4⟩ := hjet p hp
  · exact graphHighJetMetric_center_apply hm
      (h2.trans_eq (graphHighJetPrincipal_center_time h1).symm) hχ ζ
  · exact (graphHighJet_center_bounds h1 hm h2 hχ hβ h3 h4).1
  · exact (graphHighJet_center_bounds h1 hm h2 hχ hβ h3 h4).2

end NLW

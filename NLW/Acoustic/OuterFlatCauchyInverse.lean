module

public import NLW.Acoustic.OuterFlatCauchyFlat
public import NLW.Acoustic.OuterFlatCauchyPrimitive

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact potential from a solution of the difference system

Section 4.4, (4.19): the graphs `κ = B(s)` are strictly decreasing in `s` where `d_B > 0`, so they
give smooth coordinates near themselves. This file contains the smooth inverse of the graph map. The
potential in the physical variables is constructed from it in `OuterFlatCauchyPotential`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- An injective smooth map with invertible derivatives on an open set has an open image
and a smooth inverse. -/
theorem exists_smooth_inverse {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nonempty E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Φ : E → E'} {S : Set E}
    (hS : IsOpen S) (hΦ : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z) (hinj : InjOn Φ S)
    (hd : ∀ z ∈ S, ∃ e : E ≃L[ℝ] E', HasFDerivAt Φ (e : E →L[ℝ] E') z) :
    IsOpen (Φ '' S) ∧ ∃ Ψ : E' → E, ContDiffOn ℝ ∞ Ψ (Φ '' S) ∧ ∀ z ∈ S, Ψ (Φ z) = z := by
  have hone : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : ∀ z ∈ S, ∃ l : E' → E, ContDiffAt ℝ ∞ l (Φ z) ∧ ∀ᶠ q in 𝓝 (Φ z), l q ∈ S ∧ Φ (l q) = q := by
    intro z hz
    obtain ⟨e, he⟩ := hd z hz
    refine ⟨(hΦ z hz).localInverse he hone, (hΦ z hz).to_localInverse he hone, ?_⟩
    have h₁ : (hΦ z hz).localInverse he hone (Φ z) = z := (hΦ z hz).localInverse_apply_image he hone
    have hc := ((hΦ z hz).to_localInverse he hone).continuousAt
    have h₂ : ∀ᶠ q in 𝓝 (Φ z), (hΦ z hz).localInverse he hone q ∈ S :=
      hc.eventually_mem (hS.mem_nhds (by rwa [h₁]))
    exact h₂.and (((hΦ z hz).hasStrictFDerivAt he hone).eventually_right_inverse)
  have hopen : IsOpen (Φ '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l, -, hl⟩ := key z hz
    filter_upwards [hl] with q hq
    exact ⟨l q, hq.1, hq.2⟩
  have hinv (z : E) (hz : z ∈ S) : Function.invFunOn Φ S (Φ z) = z :=
    hinj.leftInvOn_invFunOn hz
  refine ⟨hopen, Function.invFunOn Φ S, ?_, hinv⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨l, hl, hl'⟩ := key z hz
  refine (hl.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hl'] with q hq
  rw [← hinv (l q) hq.1, hq.2]

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

/-- The graph map is a diffeomorphism over an open set of slow points where `d_B > 0`, if the
section at each slow position is an interval. -/
theorem exists_graph_inverse (hO : O.Smooth) {U₁ : Set (ℝ × (ℝ × ℝ))} (hU₁ : IsOpen U₁)
    (hord : ∀ y, OrdConnected {t | (t, y) ∈ U₁})
    (hd : ∀ z, outerChartSlowPoint z ∈ U₁ → 0 < O.d ε z) :
    IsOpen (O.graphPoint ε '' (outerChartSlowPoint ⁻¹' U₁)) ∧ ∃ Ψ : OuterChartPoint → OuterChartPoint,
      ContDiffOn ℝ ∞ Ψ (O.graphPoint ε '' (outerChartSlowPoint ⁻¹' U₁)) ∧
        ∀ z, outerChartSlowPoint z ∈ U₁ → Ψ (O.graphPoint ε z) = z := by
  have hP := contDiff_graphPoint (ε := ε) hO.Q
  have hB := contDiff_height (ε := ε) hO.Q
  refine exists_smooth_inverse (hU₁.preimage contDiff_outerChartSlowPoint.continuous)
    (fun z _ ↦ hP.contDiffAt) ?_ fun z hz ↦ ?_
  · -- Injectivity from the monotonicity in the evolution variable.
    have hlt {t t' : ℝ} {Y : InwardTraceParameters} (ht : (t, Y.1) ∈ U₁) (ht' : (t', Y.1) ∈ U₁)
        (h : t < t') : O.height ε (t', Y) < O.height ε (t, Y) := by
      have hanti : StrictAntiOn (fun τ ↦ O.height ε (τ, Y)) (Icc t t') := by
        refine strictAntiOn_of_deriv_neg (convex_Icc t t')
          (fun τ _ ↦ (time_height hO.Q (τ, Y)).continuousAt.continuousWithinAt) fun τ hτ ↦ ?_
        rw [interior_Icc] at hτ
        rw [(time_height hO.Q (τ, Y)).deriv]
        exact neg_neg_of_pos (hd (τ, Y) ((hord Y.1).out ht ht' (Ioo_subset_Icc_self hτ)))
      exact hanti (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rintro ⟨t, Y⟩ hz ⟨t', Y'⟩ hz' he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    change Y = Y' at h₂
    subst h₂
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd h₁ (hlt hz hz' h).ne'
    · rw [h]
    · exact absurd h₁ (hlt hz' hz h).ne
  · -- The derivative is triangular.
    have hdz := (hd z hz).ne'
    let β : OuterChartPoint →L[ℝ] ℝ := fderiv ℝ (O.height ε) z
    let b : InwardTraceParameters →L[ℝ] ℝ := β.comp (ContinuousLinearMap.inr ℝ ℝ _)
    have hβ (v : OuterChartPoint) : β v = -(O.d ε z * v.1) + b v.2 := by
      have h₁ : β (1, 0) = -O.d ε z :=
        (hasDerivAt_outerChartTime hB z).unique (time_height hO.Q z)
      have h₂ : v = v.1 • ((1 : ℝ), (0 : InwardTraceParameters)) + (0, v.2) := by
        refine Prod.ext ?_ ?_ <;> simp
      have h₃ : β v = v.1 • β (1, 0) + β (0, v.2) := by
        rw [← map_smul, ← map_add, ← h₂]
      rw [h₃, h₁, smul_eq_mul]
      change v.1 * -O.d ε z + β (0, v.2) = -(O.d ε z * v.1) + β (0, v.2)
      ring
    let A : OuterChartPoint →L[ℝ] OuterChartPoint := β.prod (ContinuousLinearMap.snd ℝ ℝ _)
    let A' : OuterChartPoint →L[ℝ] OuterChartPoint :=
      ((O.d ε z)⁻¹ • (b.comp (ContinuousLinearMap.snd ℝ ℝ _) - ContinuousLinearMap.fst ℝ ℝ _)).prod
        (ContinuousLinearMap.snd ℝ ℝ _)
    have h₁ : Function.LeftInverse A' A := fun v ↦ by
      refine Prod.ext ?_ rfl
      change (O.d ε z)⁻¹ * (b v.2 - β v) = v.1
      rw [hβ]
      field_simp
      ring
    have h₂ : Function.RightInverse A' A := fun v ↦ by
      refine Prod.ext ?_ rfl
      change β ((O.d ε z)⁻¹ * (b v.2 - v.1), v.2) = v.1
      rw [hβ]
      field_simp
      ring
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap A A'
      (ContinuousLinearMap.ext h₂) (ContinuousLinearMap.ext h₁), ?_⟩
    exact ((hB.differentiable (by simp) z).hasFDerivAt).prodMk hasFDerivAt_snd

end OuterProfile

end NLW

module

public import NLW.Acoustic.VanishCloseHighFaceFamily
public import NLW.Acoustic.VanishCloseHighFaceSlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two symbols of the signed equation at the members

Section 8.7, (8.13) on the face `k = ∞`: the bracket of the root of the metric with the test, and
the slow derivative of the test with the damping, at the members of the failure sequence. Under the
hypotheses of the section they are, for `r > 0` and a nonzero covector, the fixed functions
`highChartRoot` and `highChartSlow` of the chart point (the second at positive times and small
scales).

* `highRootSym`, `highSlowSym`: the symbols.
* `exists_highTest_slices`, `exists_highRoot_slices`, `exists_highSlow_slices`: after multiplication
  by time cutoffs `χ m`, under the hypotheses of the section, the tests and the two symbols are
  smooth and have order zero uniformly in the member. -/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The bracket of the root of the metric with the test. -/
@[expose] def highRootSym (c : ℝ) (f : RayR → ℝ) (N : ℕ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  vanishCloseHighPoisson (highRootAt (S.metric (S.σ m)) p.1) (S.highTestAt c f N m p.1) p.2

/-- The slow derivative of the test with the damping. -/
@[expose] def highSlowSym (c : ℝ) (f : RayR → ℝ) (N : ℕ → ℝ) (d : ℝ) (m : ℕ) (p : PT) : ℝ :=
  deriv (fun s ↦ S.highTestAt c f N m s p.2) p.1 +
    vanishCloseHighPoisson (highMomentumAt (S.drift (S.σ m)) p.1) (S.highTestAt c f N m p.1) p.2 +
      vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) d p *
        S.highTestAt c f N m p.1 p.2

variable {S} {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {M κ : ℝ}

/-- Where the test is zero nearby, its derivatives are zero nearby. -/
private theorem germ_zero {c : ℝ} {f : RayR → ℝ} {N : ℕ → ℝ} {m : ℕ} {p : PT}
    (h : ∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f N m p'.1 p'.2 = 0) :
    ∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f N m p'.1 p'.2 = 0 ∧
      (∀ H, vanishCloseHighPoisson H (S.highTestAt c f N m p'.1) p'.2 = 0) ∧
        deriv (fun s ↦ S.highTestAt c f N m s p'.2) p'.1 = 0 := by
  filter_upwards [h.eventually_nhds] with p' hp'
  have h₁ : S.highTestAt c f N m p'.1 =ᶠ[𝓝 p'.2] fun _ ↦ 0 :=
    (continuous_const.prodMk continuous_id : Continuous fun w : Space × Space ↦
      (p'.1, w)).continuousAt.eventually hp'
  have h₂ : (fun s ↦ S.highTestAt c f N m s p'.2) =ᶠ[𝓝 p'.1] fun _ ↦ 0 :=
    (continuous_id.prodMk continuous_const : Continuous fun s : ℝ ↦
      (s, p'.2)).continuousAt.eventually hp'
  refine ⟨hp'.self_of_nhds, fun H ↦ ?_, ?_⟩
  · have hd : fderiv ℝ (S.highTestAt c f N m p'.1) p'.2 = 0 := by
      rw [h₁.fderiv_eq]
      exact fderiv_const_apply 0
    unfold vanishCloseHighPoisson
    simp only [hd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change _ * (0 : ℝ) - _ * (0 : ℝ) = 0
    rw [mul_zero, mul_zero, sub_zero]
  · rw [h₂.deriv_eq, deriv_const]

section Chart

variable (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ) {c r₀ : ℝ}
  (hc : 0 < c) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {m : ℕ}

include hN in
theorem highTestAt_chart {t r : ℝ} (hr : 0 < r) (w : Space × Space) :
    S.highTestAt c f N m t (w.1, r • w.2) = highChartTest c f (S.highChartPoint N m t r w) :=
  (highChartAt_test (S.highScale_pos m t) (one_pos.trans_le (hN m)) hr c f w).symm

include hL hκ hc hf hN in
theorem highRootSym_chart {t r : ℝ} (hr : 0 < r) {w : Space × Space} (hw : w.2 ≠ 0) :
    S.highRootSym c f N m (t, w.1, r • w.2) = highChartRoot c f (S.highChartPoint N m t r w) :=
  highPoisson_root_test (fun i j ↦ (hL.smooth_metric m i j).differentiable (by simp))
    (S.highScale_pos m t) (one_pos.trans_le (hN m)) hr hc (hf.differentiable (by simp)) hw
    (hL.radicand_pos hκ m t (w.1, r • w.2))

include hL hδ hκ hc hf hN in
theorem highSlowSym_chart (d : ℝ) (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) {w : Space × Space} (hw : w.2 ≠ 0) :
    S.highSlowSym c f N d m (t, w.1, r • w.2) =
      highChartSlow c L.Ω δ d f (S.highChartPoint N m t r w) := by
  obtain ⟨D, hD, h⟩ := highSlow_test (b := S.metric (S.σ m)) (B := S.drift (S.σ m))
    (ν := S.highRate m t) (hL.symbols.hasDerivAt_highPhase m t) (hasDerivAt_highScale hδ m hm ht)
    (S.highScale_pos m t) (fun i j ↦ (hL.smooth_metric m i j).differentiable (by simp))
    ((hL.smooth_drift m).differentiable (by simp)) (fun i j z ↦ hL.symmetric m z i j)
    (one_pos.trans_le (hN m)) hr hc (hf.differentiable (by simp)) d hw
    (hL.radicand_pos hκ m t (w.1, r • w.2))
  unfold highSlowSym
  rw [show deriv (fun s ↦ S.highTestAt c f N m s (t, w.1, r • w.2).2) (t, w.1, r • w.2).1 = D from
    hD.deriv]
  exact h

end Chart

section Slices

variable (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ) {c r₀ R₁ : ℝ}
  (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
  (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
  (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) {N : ℕ → ℝ}
  (hN : ∀ m, 1 ≤ N m) {χ : ℕ → ℝ → ℝ} (hχs : ∀ m, ContDiff ℝ ∞ (χ m))
  (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  (hχk : ∀ m, highSmall δ c r₀ M < S.k (S.σ m) → χ m = 0)

include hL hδ hκ hc hr₀ hf hfr hfy hN hχs hχ hχ₁ hχk

/-- The tests of the members, times the cutoffs `χ m`, are smooth and have order zero, uniformly in
the member, for positions in the ball of radius `R₁`. -/
theorem exists_highTest_slices :
    VanishCloseHighSlices (closedBall (0 : Space) R₁)
      (fun m p ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) ∧
        ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2 :=
  hL.exists_highFamily hδ hκ hc hr₀ hfr hfy hN (Ψ := highChartTest c f)
    (fun _ hx ↦ contDiffAt_highChartTest hx hf)
    (fun _ _ _ _ _ hr w _ ↦ highTestAt_chart hN hr w)
    (fun _ _ _ _ h ↦ h) hχs hχ hχ₁ hχk

/-- The brackets with the root of the metric, times `χ m`, are smooth and have order zero, uniformly
in the member, for positions in the ball of radius `R₁`. -/
theorem exists_highRoot_slices :
    VanishCloseHighSlices (closedBall (0 : Space) R₁)
      (fun m p ↦ χ m p.1 * S.highRootSym c f N m p) ∧
        ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * S.highRootSym c f N m p :=
  hL.exists_highFamily hδ hκ hc hr₀ hfr hfy hN (Ψ := highChartRoot c f)
    (fun _ hx ↦ contDiffAt_highChartRoot hx hf)
    (fun _ _ _ _ _ hr _ hw ↦ highRootSym_chart hL hκ hc hf hN hr hw)
    (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ hp.2.1 _) hχs hχ hχ₁ hχk

/-- The slow symbols, times `χ m`, are smooth and have order zero, uniformly in the member, for
positions in the ball of radius `R₁`. -/
theorem exists_highSlow_slices (d : ℝ) :
    VanishCloseHighSlices (closedBall (0 : Space) R₁)
      (fun m p ↦ χ m p.1 * S.highSlowSym c f N d m p) ∧
        ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * S.highSlowSym c f N d m p :=
  hL.exists_highFamily hδ hκ hc hr₀ hfr hfy hN (Ψ := highChartSlow c L.Ω δ d f)
    (fun _ hx ↦ contDiffAt_highChartSlow hx hf L.Ω δ d)
    (fun _ hm _ ht _ hr _ hw ↦ highSlowSym_chart hL hδ hκ hc hf hN d hm ht hr hw)
    (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ by
      simp only [highSlowSym, hp.1, hp.2.1, hp.2.2, mul_zero, add_zero]) hχs hχ hχ₁ hχk

end Slices

end GraphJoinFailureSequence

end NLW

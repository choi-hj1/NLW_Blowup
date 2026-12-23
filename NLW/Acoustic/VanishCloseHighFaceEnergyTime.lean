module

public import NLW.Acoustic.VanishCloseBandSumCalculus
public import NLW.Acoustic.VanishCloseHighFaceActual

import all NLW.Acoustic.VanishCloseHighFaceActual
import all NLW.Acoustic.VanishCloseHighFaceFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of the tests at a fixed covector

Section 8.8, Lemma 8.13: the slow time derivative at fixed `θ, ξ`. The time derivative of a test at
the members, at a fixed radian covector, is a fixed smooth function of the chart point: it is the
slow derivative for zero drift, without the damping. The derivative multiplied by a cutoff `χ` in
time, supported at positive times and zero at the members with a large scale, has order zero,
uniformly in the member and the time, under the hypotheses of `exists_highTime_slices`.

* `highChartTime`: the function of the chart point.
* `GraphJoinFailureSequence.exists_highTime_slices`: `χ` times the time derivatives is of order
  zero.
* `VanishCloseHighSlices.symbol`: collects the supplied bounds of smooth slices with compact
  supports as a symbol of order zero.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "J" => japaneseBracket

/-- Slices which are jointly smooth with compact support are symbols of order zero. This only
collects the supplied bounds. -/
theorem VanishCloseHighSlices.symbol {K : Set Space} {f : ℕ → PT → ℝ}
    (hf : VanishCloseHighSlices K f) (hs : ∀ m, ContDiff ℝ ∞ (f m)) (hc : ∀ m, HasCompactSupport (f m)) :
    VanishCloseBandSumSymbol K 0 f := by
  obtain ⟨C, hC, hj⟩ := hf.jets
  exact ⟨hs, hc, hf.exterior, C, hC, fun n t m hm y ξ ↦ by
    rw [Real.rpow_zero, mul_one]
    exact hj n t m hm y ξ⟩

/-- The chart point with zero drift. -/
private def dropDrift (g : HighChart) : HighChart := ((g.1.1, g.1.2.1, g.1.2.2.1, 0, 0), g.2)

private theorem contDiff_dropDrift : ContDiff ℝ ∞ dropDrift :=
  (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.fst.prodMk
    (contDiff_const.prodMk contDiff_const)))).prodMk contDiff_snd

/-- The derivative of the test in time at a fixed covector, in the chart. -/
@[expose] def highChartTime (c : ℝ) (Ω : ℝ × ℝ) (δ : ℝ) (f : RayR → ℝ) (g : HighChart) : ℝ :=
  let g₀ : HighChart := ((g.1.1, g.1.2.1, g.1.2.2.1, 0, 0), g.2)
  highChartSlow c Ω δ 0 f g₀ - g₀.rate * highChartTest c f g₀

/-- The time derivative is smooth at the regular points. -/
theorem contDiffAt_highChartTime {c : ℝ} {g : HighChart} (hg : g ∈ highChartRegular c) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (Ω : ℝ × ℝ) (δ : ℝ) : ContDiffAt ℝ ∞ (highChartTime c Ω δ f) g := by
  have hg₀ : dropDrift g ∈ highChartRegular c := hg
  have h : ContDiffAt ℝ ∞ (fun g₀ ↦ highChartSlow c Ω δ 0 f g₀ - g₀.rate * highChartTest c f g₀)
      (dropDrift g) := (contDiffAt_highChartSlow hg₀ hf Ω δ 0).sub
    ((contDiffAt_rate hg₀).mul (contDiffAt_highChartTest hg₀ hf))
  exact h.comp g contDiff_dropDrift.contDiffAt

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The time derivative of a test at a fixed radian covector. -/
@[expose] def highTimeSym (c : ℝ) (f : RayR → ℝ) (N : ℕ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  deriv (fun s ↦ S.highTestAt c f N m s p.2) p.1

variable {S} {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {M κ : ℝ}

theorem highTimeSym_chart (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ)
    {c r₀ : ℝ} (hc : 0 < c) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {m : ℕ}
    (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {w : Space × Space}
    (hw : w.2 ≠ 0) : S.highTimeSym c f N m (t, w.1, r • w.2) =
      highChartTime c L.Ω δ f (S.highChartPoint N m t r w) := by
  have hrad := hL.radicand_pos hκ m t (w.1, r • w.2)
  obtain ⟨D, hD, h⟩ := highSlow_test (b := S.metric (S.σ m)) (B := fun _ ↦ 0)
    (ν := S.highRate m t) (hL.symbols.hasDerivAt_highPhase m t) (hasDerivAt_highScale hδ m hm ht)
    (S.highScale_pos m t) (fun i j ↦ (hL.smooth_metric m i j).differentiable (by simp))
    (differentiable_const 0) (fun i j z ↦ hL.symmetric m z i j)
    (one_pos.trans_le (hN m)) hr hc (hf.differentiable (by simp)) 0 hw hrad
  have hP : ∀ G : Space × Space → ℝ,
      vanishCloseHighPoisson (highMomentumAt (fun _ : FT ↦ (0 : Space)) t) G (w.1, r • w.2) = 0 := by
    intro G
    have hz : highMomentumAt (fun _ : FT ↦ (0 : Space)) t = fun _ ↦ 0 := by
      funext v
      simp [highMomentumAt]
    have hd : fderiv ℝ (highMomentumAt (fun _ : FT ↦ (0 : Space)) t) (w.1, r • w.2) = 0 := by
      rw [hz]
      exact fderiv_const_apply 0
    unfold vanishCloseHighPoisson
    simp only [hd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (0 : ℝ) * _ - (0 : ℝ) * _ = 0
    rw [zero_mul, zero_mul, sub_zero]
  have he : highChartAt (S.metric (S.σ m)) (fun _ ↦ 0) (S.highPhase m t) (S.highScale m t) (N m)
      (S.highRate m t) r t w = dropDrift (S.highChartPoint N m t r w) := by
    have hz : highCoeffAt (S.metric (S.σ m)) (fun _ ↦ 0) (t, w.1) =
        (dropDrift (S.highChartPoint N m t r w)).1 := by
      have hf₀ : (fun k ↦ fderiv ℝ (fun _ : FT ↦ (0 : Space)) (t, w.1)
          (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) = 0 := by
        funext k
        rw [fderiv_const_apply]
        rfl
      unfold highCoeffAt
      rw [hf₀]
      rfl
    exact congrArg (fun G : HighCoeff ↦ (G, (S.highChartPoint N m t r w).2)) hz
  rw [hP, vanishCloseDampingSymbol_eq (θ := S.highPhase m t) (h := S.highScale m t) (R := N m)
    (ν := S.highRate m t) (fun i j z ↦ hL.symmetric m z i j) hr 0 hrad, he, add_zero, mul_zero,
    sub_zero] at h
  have ht' : S.highTestAt c f N m t (w.1, r • w.2) =
      highChartTest c f (dropDrift (S.highChartPoint N m t r w)) := highTestAt_chart hN hr w
  change D + _ * S.highTestAt c f N m t (w.1, r • w.2) = _ at h
  rw [ht'] at h
  exact hD.deriv.trans (eq_sub_of_add_eq h)

/-- Section 8.8, Lemma 8.13: the time derivatives of the tests at a fixed radian covector, times the
cutoffs `χ m`, are smooth and have order zero, uniformly in the member. -/
theorem exists_highTime_slices (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ)
    {c r₀ R₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) {N : ℕ → ℝ}
    (hN : ∀ m, 1 ≤ N m) {χ : ℕ → ℝ → ℝ} (hχs : ∀ m, ContDiff ℝ ∞ (χ m))
    (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
    (hχk : ∀ m, highSmall δ c r₀ M < S.k (S.σ m) → χ m = 0) :
    VanishCloseHighSlices (closedBall (0 : Space) R₁)
      (fun m p ↦ χ m p.1 * S.highTimeSym c f N m p) ∧
        ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * S.highTimeSym c f N m p :=
  hL.exists_highFamily hδ hκ hc hr₀ hfr hfy hN (Ψ := highChartTime c L.Ω δ f)
    (fun _ hx ↦ contDiffAt_highChartTime hx hf L.Ω δ)
    (fun _ hm _ ht _ hr _ hw ↦ highTimeSym_chart hL hδ hκ hc hf hN hm ht hr hw)
    (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ hp.2.2) hχs hχ hχ₁ hχk

end GraphJoinFailureSequence

end NLW

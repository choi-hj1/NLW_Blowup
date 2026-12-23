module

public import NLW.Acoustic.VanishCloseBandSumRows
public import NLW.Acoustic.VanishCloseHighFaceCoefficients

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumChart
import all NLW.Acoustic.VanishCloseHighFaceDerivative
import all NLW.Acoustic.VanishCloseHighFaceFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the balance on one band

Section 8.9, (8.14): on one band the derivatives of the test along the Hamilton field of the root of
the metric, and along the slow flow with the damping, are fixed smooth functions of the chart point.
The magnitude is constant along the first field, and its logarithmic rate along the second is also a
function of the chart point.

* `vanishCloseHamiltonVector`: the Hamilton field in the position and the covector.
* `GraphJoinFailureSequence.bandSumRootSymbol`, `bandSumSlowSymbol`, `bandSumRateSymbol`.
* `VanishCloseBandSumCoefficients.magnitude_flow`: the derivatives of the magnitude.
* `VanishCloseBandSumCoefficients.exists_uniform_symbols`: the symbols have order zero uniformly.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The Hamilton field of a function of the position and the covector. -/
@[expose] def vanishCloseHamiltonVector (H : Space × Space → ℝ) (w : Space × Space) : Space × Space :=
  (vanishCloseFiberVector (fderiv ℝ H w), -vanishCloseBaseVector (fderiv ℝ H w))

/-- The bracket is the derivative along the Hamilton field. -/
theorem vanishCloseHighPoisson_eq_fderiv (H F : Space × Space → ℝ) (w : Space × Space) :
    vanishCloseHighPoisson H F w = fderiv ℝ F w (vanishCloseHamiltonVector H w) := by
  let D := fderiv ℝ F w
  have h₁ (a : Fin 3 → ℝ) : D ((∑ i, a i • eb i : Space), 0) = ∑ i, a i * D (eb i, 0) := by
    have h := map_sum (D.comp (ContinuousLinearMap.inl ℝ Space Space)) (fun i ↦ a i • eb i) Finset.univ
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact (D.comp (ContinuousLinearMap.inl ℝ Space Space)).map_smul (a i) (eb i)
  have h₂ (a : Fin 3 → ℝ) : D (0, (∑ i, a i • eb i : Space)) = ∑ i, a i * D (0, eb i) := by
    have h := map_sum (D.comp (ContinuousLinearMap.inr ℝ Space Space)) (fun i ↦ a i • eb i) Finset.univ
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact (D.comp (ContinuousLinearMap.inr ℝ Space Space)).map_smul (a i) (eb i)
  have hs : vanishCloseHamiltonVector H w =
      (vanishCloseFiberVector (fderiv ℝ H w), 0) - (0, vanishCloseBaseVector (fderiv ℝ H w)) := by
    rw [Prod.mk_sub_mk, sub_zero, zero_sub]
    rfl
  change _ = D (vanishCloseHamiltonVector H w)
  rw [hs, map_sub]
  unfold vanishCloseFiberVector vanishCloseBaseVector
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  rfl

/-- The derivative of a slice at a fixed time. -/
theorem fderiv_slice_apply {F : PT → ℝ} {t : ℝ} {w : Space × Space}
    (hF : DifferentiableAt ℝ F (t, w)) (v : Space × Space) :
    fderiv ℝ (fun w ↦ F (t, w)) w v = fderiv ℝ F (t, w) (0, v) := by
  have h := hF.hasFDerivAt.comp w ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
  have h' : fderiv ℝ (fun w ↦ F (t, w)) w = _ := h.fderiv
  rw [h']
  rfl

theorem fderiv_time_apply {F : PT → ℝ} {t : ℝ} {w : Space × Space}
    (hF : DifferentiableAt ℝ F (t, w)) : HasDerivAt (fun r ↦ F (r, w)) (fderiv ℝ F (t, w) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt t (show HasFDerivAt F _ ((fun r : ℝ ↦ ((r, w) : PT)) t) from hF.hasFDerivAt)
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The Hamilton field of the root of the metric, at a fixed time. -/
@[expose] def bandSumRootField (m : ℕ) (p : PT) : PT :=
  (0, vanishCloseHamiltonVector (highRootAt (S.metric (S.σ m)) p.1) p.2)

/-- The slow flow: the time and the Hamilton field of the momentum. -/
@[expose] def bandSumSlowField (m : ℕ) (p : PT) : PT :=
  (1, vanishCloseHamiltonVector (highMomentumAt (S.drift (S.σ m)) p.1) p.2)

/-- The damping symbol of the member. -/
@[expose] def bandSumDamping (m : ℕ) (p : PT) : ℝ :=
  vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar p

/-- The derivative of the test on a band along the field of the root. -/
@[expose] def bandSumRootSymbol (f : RayR → ℝ) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ) (p : PT) : ℝ :=
  fderiv ℝ (S.bandSumLocal f N ν m) p (S.bandSumRootField m p)

/-- The derivative of the test on a band along the slow flow, with the damping. -/
@[expose] def bandSumSlowSymbol (f : RayR → ℝ) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ) (p : PT) : ℝ :=
  fderiv ℝ (S.bandSumLocal f N ν m) p (S.bandSumSlowField m p) +
    S.bandSumDamping m p * S.bandSumLocal f N ν m p

/-- The logarithmic rate of the magnitude along the slow flow, times the test on a band. -/
@[expose] def bandSumRateSymbol (f : RayR → ℝ) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ) (p : PT) : ℝ :=
  (S.bandSumDamping m p + 2 * S.cStar - δ) * S.bandSumLocal f N ν m p

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Chart points of nonzero covectors are regular. -/
theorem bandSumChartPoint_regular {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν) (m : ℕ)
    (t : ℝ) {r : ℝ} (hr : 0 < r) {w : Space × Space} (hw : w.2 ≠ 0) :
    S.bandSumChartPoint N ν m t r w ∈ highChartRegular 1 := by
  have hH := S.bandScale_pos m t
  have hN₀ := zero_lt_one.trans_le (hN m)
  have hx : 0 < ‖w.2‖ := norm_pos_iff.mpr hw
  have hl : 0 < (S.bandSumChartPoint N ν m t r w).lengthSq :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) ((mul_pos hS.elliptic_pos (pow_pos hx 2)).trans_le
      (hS.metric_elliptic m (t, w.1) w.2))
  have hh : 0 < S.bandScale m t / ν * r := by positivity
  have hs : 0 < 1 - S.bandScale m t / ν * r / (1 + S.bandScale m t / ν * r) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith only
  refine ⟨hw, hl, ?_, ?_⟩
  · refine add_pos hs (mul_pos (div_pos hh (by positivity)) (mul_pos one_pos (Real.sqrt_pos.mpr hl)))
  · refine add_pos_of_pos_of_nonneg (pow_pos ?_ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    change 0 < 1 - r / (r + N m)
    rw [sub_pos, div_lt_one (by positivity)]
    linarith only [hN₀]

omit hS in
/-- The test on a band is the chart function of its chart point. -/
theorem bandSumLocal_eq {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν) (f : RayR → ℝ) (m : ℕ)
    (t : ℝ) {r : ℝ} (hr : 0 < r) (w : Space × Space) :
    S.bandSumLocal f N ν m (t, w.1, r • w.2) = highChartTest 1 f (S.bandSumChartPoint N ν m t r w) :=
  (highChartAt_test (div_pos (S.bandScale_pos m t) hν) (zero_lt_one.trans_le (hN m)) hr 1 f w).symm

/-- The test on a band is smooth at nonzero covectors. -/
theorem contDiffAt_bandSumLocal {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) {p : PT} (hp : p.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (S.bandSumLocal f N ν m) p := by
  have h₁ := hS.contDiffAt_bandSumChartPoint (N := N) hν m one_pos p
  have hreg := hS.bandSumChartPoint_regular hN hν m p.1 one_pos (w := (p.2.1, (1 : ℝ)⁻¹ • p.2.2))
    (smul_ne_zero (inv_ne_zero one_ne_zero) hp)
  refine ((contDiffAt_highChartTest hreg hf).comp p h₁).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  have h := bandSumLocal_eq (S := S) hN hν f m q.1 one_pos (q.2.1, (1 : ℝ)⁻¹ • q.2.2)
  simp only [smul_inv_smul₀ (one_ne_zero (α := ℝ))] at h
  exact h

/-- The damping symbol and the rate of the chart. -/
theorem bandSumDamping_eq {N : ℕ → ℝ} {ν : ℝ} (m : ℕ) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (w : Space × Space) : S.bandSumDamping m (t, w.1, r • w.2) =
      (S.bandSumChartPoint N ν m t r w).rate - 2 * S.cStar :=
  vanishCloseDampingSymbol_eq (fun i j z ↦ hS.metric_symm m z i j) hr S.cStar
    (hS.radicand_pos m t (w.1, r • w.2))

/-- (8.14): the derivative of the test along the field of the root is the bracket of the chart. -/
theorem bandSumRootSymbol_eq {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (t : ℝ) {r : ℝ} (hr : 0 < r) {w : Space × Space} (hw : w.2 ≠ 0) :
    S.bandSumRootSymbol f N ν m (t, w.1, r • w.2) =
      highChartRoot 1 f (S.bandSumChartPoint N ν m t r w) := by
  have hd := (hS.contDiffAt_bandSumLocal hN hν hf m (p := (t, w.1, r • w.2))
    (smul_ne_zero hr.ne' hw)).differentiableAt (by simp)
  have h := highPoisson_root_test (B := S.drift (S.σ m)) (θ := S.highPhase m t) (ν := 0)
    (fun i j ↦ (hS.metric_smooth m i j).differentiable (by simp))
    (div_pos (S.bandScale_pos m t) hν) (zero_lt_one.trans_le (hN m)) hr one_pos
    (hf.differentiable (by simp)) hw (hS.radicand_pos m t (w.1, r • w.2))
  rw [vanishCloseHighPoisson_eq_fderiv] at h
  refine Eq.trans ?_ h
  exact (fderiv_slice_apply (F := S.bandSumLocal f N ν m) hd _).symm

/-- (8.14): the derivative of the test along the slow flow with the damping is the slow symbol of
the chart. -/
theorem bandSumSlowSymbol_eq {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hL : S.VanishCloseHighSymbols L) {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν)
    {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (t : ℝ) {r : ℝ} (hr : 0 < r) {w : Space × Space}
    (hw : w.2 ≠ 0) : S.bandSumSlowSymbol f N ν m (t, w.1, r • w.2) =
      highChartSlow 1 L.Ω δ S.cStar f (S.bandSumChartPoint N ν m t r w) := by
  have hd := (hS.contDiffAt_bandSumLocal hN hν hf m (p := (t, w.1, r • w.2))
    (smul_ne_zero hr.ne' hw)).differentiableAt (by simp)
  have hη : HasDerivAt (fun t ↦ S.bandScale m t / ν) ((-δ - 0) * (S.bandScale m t / ν)) t :=
    ((hasDerivAt_bandScale m t).div_const ν).congr_deriv (by ring)
  obtain ⟨D₁, hD₁, h⟩ := highSlow_test (B := S.drift (S.σ m)) (ν := 0) (hL.hasDerivAt_highPhase m t) hη
    (div_pos (S.bandScale_pos m t) hν) (fun i j ↦ (hS.metric_smooth m i j).differentiable (by simp))
    ((hS.drift_smooth m).differentiable (by simp)) (fun i j z ↦ hS.metric_symm m z i j)
    (zero_lt_one.trans_le (hN m)) hr one_pos (hf.differentiable (by simp)) S.cStar hw
    (hS.radicand_pos m t (w.1, r • w.2))
  rw [vanishCloseHighPoisson_eq_fderiv] at h
  refine Eq.trans ?_ h
  have h₁ : D₁ = fderiv ℝ (S.bandSumLocal f N ν m) (t, w.1, r • w.2) (1, 0) :=
    hD₁.unique (fderiv_time_apply hd)
  have h₂ := fderiv_slice_apply hd
    (vanishCloseHamiltonVector (highMomentumAt (S.drift (S.σ m)) t) (w.1, r • w.2))
  have h₃ : S.bandSumSlowField m (t, w.1, r • w.2) = (1, 0) + (0,
      vanishCloseHamiltonVector (highMomentumAt (S.drift (S.σ m)) t) (w.1, r • w.2)) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  unfold bandSumSlowSymbol
  rw [h₃, map_add, ← h₁, ← h₂]
  rfl

/-- The derivatives of the magnitude: it is constant along the field of the root, and its logarithmic
rate along the slow flow is the damping symbol with the shift removed, minus `δ`. -/
theorem magnitude_flow (m : ℕ) (p : PT) :
    fderiv ℝ (S.bandSumMagnitude m) p (S.bandSumRootField m p) = 0 ∧
      fderiv ℝ (S.bandSumMagnitude m) p (S.bandSumSlowField m p) =
        S.bandSumMagnitude m p * (S.bandSumDamping m p + 2 * S.cStar - δ) := by
  obtain ⟨t, y, ξ⟩ := p
  let b := S.metric (S.σ m)
  have hb (i j : Fin 3) := (hS.metric_smooth m i j).differentiable (by simp)
  have hrad := hS.radicand_pos m t (y, (1 : ℝ) • ξ)
  let G := S.bandSumChartPoint (fun _ ↦ 1) 1 m t 1 (y, ξ)
  let Λ (p : PT) := highRootAt b p.1 p.2
  have hΛs : ContDiff ℝ ∞ Λ := by
    have h := hS.contDiff_root m
    have he : S.bandSumRoot m = Λ := funext fun p ↦ vanishCloseRootSymbol_eq p
    rwa [he] at h
  have hΛd := hΛs.differentiable (by simp) (t, y, ξ)
  have hk : S.bandSumMagnitude m = fun p ↦ S.bandScale m p.1 * Λ p :=
    funext fun p ↦ S.bandSumMagnitude_eq_highRoot m p
  have hH : HasFDerivAt (fun p : PT ↦ S.bandScale m p.1)
      ((-δ * S.bandScale m t) • ContinuousLinearMap.fst ℝ ℝ (Space × Space)) (t, y, ξ) :=
    HasDerivAt.comp_hasFDerivAt (t, y, ξ) (h₂ := S.bandScale m) (hasDerivAt_bandScale m t)
      hasFDerivAt_fst
  have hD (v : PT) : fderiv ℝ (S.bandSumMagnitude m) (t, y, ξ) v =
      S.bandScale m t * fderiv ℝ Λ (t, y, ξ) v + Λ (t, y, ξ) * (-δ * S.bandScale m t * v.1) := by
    rw [hk, (hH.fun_mul hΛd.hasFDerivAt).fderiv]
    rfl
  have hlen : highRootAt b t (y, (1 : ℝ) • ξ) = 1 * G.length := highRootAt_eq one_pos (y, ξ)
  rw [one_smul, one_mul] at hlen
  obtain ⟨-, hf₁, hb₁⟩ := highRootAt_gradients (B := S.drift (S.σ m)) (θ := S.highPhase m t)
    (h := S.bandScale m t / 1) (R := 1) (ν := 0) (w := (y, ξ)) hb hrad one_pos
  obtain ⟨-, hf₂, hb₂⟩ := highMomentumAt_gradients (b := b) (θ := S.highPhase m t)
    (h := S.bandScale m t / 1) (R := 1) (ν := 0) (r := 1) (t := t)
    ((hS.drift_smooth m).differentiable (by simp)) (y, ξ)
  have hslice (v : Space × Space) : fderiv ℝ Λ (t, y, ξ) (0, v) =
      fderiv ℝ (highRootAt b t) (y, ξ) v := (fderiv_slice_apply hΛd v).symm
  constructor
  · change fderiv ℝ (S.bandSumMagnitude m) (t, y, ξ) (0, _) = 0
    rw [hD, hslice, ← vanishCloseHighPoisson_eq_fderiv, highPoisson_eq_inner, real_inner_comm, sub_self]
    ring
  · have hv : S.bandSumSlowField m (t, y, ξ) = (1, 0) + (0,
        vanishCloseHamiltonVector (highMomentumAt (S.drift (S.σ m)) t) (y, ξ)) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    have ht := hasDerivAt_highRootAt (B := S.drift (S.σ m)) (θ := S.highPhase m t)
      (h := S.bandScale m t / 1) (R := 1) (ν := 0) hb one_pos (w := (y, ξ)) hrad
    simp only [one_smul, one_mul] at ht hf₁ hb₁ hf₂ hb₂
    have ht' : fderiv ℝ Λ (t, y, ξ) (1, 0) = _ := (fderiv_time_apply hΛd).unique ht
    have hdamp := hS.bandSumDamping_eq (N := fun _ ↦ 1) (ν := 1) m t one_pos (y, ξ)
    simp only [one_smul] at hdamp
    have hl₀ : 0 < G.length := by
      rw [← hlen]
      exact Real.sqrt_pos.mpr (hS.radicand_pos m t (y, ξ))
    rw [hD, hv, map_add, ht', hslice, ← vanishCloseHighPoisson_eq_fderiv, highPoisson_eq_inner, hf₁,
      hb₁, hf₂, hb₂, hdamp, bandSumMagnitude_eq_highRoot]
    change S.bandScale m t * (HighChart.quad G.1.2.2.1 ξ / (2 * G.length) +
        (⟪S.drift (S.σ m) (t, y), G.base⟫_ℝ - ⟪G.momentum, G.fiber⟫_ℝ)) +
        highRootAt b t (y, ξ) * (-δ * S.bandScale m t * (1 + 0)) =
      S.bandScale m t * highRootAt b t (y, ξ) * (G.rate - 2 * S.cStar + 2 * S.cStar - δ)
    have hrate : G.rate = (HighChart.quad G.1.2.2.1 ξ / (2 * G.length) +
        ⟪S.drift (S.σ m) (t, y), G.base⟫_ℝ - ⟪G.momentum, G.fiber⟫_ℝ) / G.length := rfl
    rw [hrate, hlen]
    generalize HighChart.quad G.1.2.2.1 ξ / (2 * G.length) = q
    field_simp
    ring

/-- Section 8.9: the test on the bands, its derivative along the field of the root, its derivative
along the slow flow with the damping, and its product with the rate of the magnitude have order
zero, uniformly in the member, the time and the band, for the bands with large centers. The bounds
of the values do not depend on the cutoff frequencies. -/
theorem exists_uniform_symbols {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hL : S.VanishCloseHighSymbols L) {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {r₀ R₁ : ℝ}
    (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) :
    ∃ (J₂ : ℕ) (C : ℝ), ∀ N : ℕ → ℝ, (∀ m, 1 ≤ N m) → (∀ j ≥ J₂, ∀ m t,
        S.bandScale m t < Real.exp (-1) → ∀ x, |S.bandSumLocal f N (n j) m (t, x)| ≤ C ∧
          |S.bandSumRootSymbol f N (n j) m (t, x)| ≤ C ∧
            |S.bandSumSlowSymbol f N (n j) m (t, x)| ≤ C) ∧ ∀ J ≥ J₂,
      S.VanishCloseBandSumUniform n J (S.bandSumLocal f N) ∧
      S.VanishCloseBandSumUniform n J (S.bandSumRootSymbol f N) ∧
      S.VanishCloseBandSumUniform n J (S.bandSumSlowSymbol f N) ∧
      S.VanishCloseBandSumUniform n J (S.bandSumRateSymbol f N) := by
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hn.eventually_ge_atTop (4 * √(1 + 3 * D) / r₀))
  have huse {Ψ : HighChart → ℝ} (hΨ : ∀ x ∈ highChartRegular 1, ContDiffAt ℝ ∞ Ψ x)
      {Q : (ℕ → ℝ) → ℝ → ℕ → PT → ℝ} (hQ : ∀ N : ℕ → ℝ, (∀ m, 1 ≤ N m) → ∀ ν, 0 < ν → ∀ m t r,
        0 < r → ∀ w : Space × Space, w.2 ≠ 0 →
          Q N ν m (t, w.1, r • w.2) = Ψ (S.bandSumChartPoint N ν m t r w))
      (hQ₀ : ∀ N ν m p, (∀ᶠ p' : PT in 𝓝 p, S.bandSumLocal f N ν m p' = 0) →
        ∀ᶠ p' : PT in 𝓝 p, Q N ν m p' = 0) : ∃ C : ℝ, ∀ N : ℕ → ℝ, (∀ m, 1 ≤ N m) →
          (∀ j ≥ J₂, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, |Q N (n j) m (t, x)| ≤ C) ∧
            ∀ J ≥ J₂, S.VanishCloseBandSumUniform n J (Q N) := by
    obtain ⟨C, hC⟩ := hS.exists_chart_family hr₀ hfr hfy hΨ hQ hQ₀
    refine ⟨C, fun N hN ↦ ⟨fun j hj m t ht x ↦ ?_, fun J hJ ↦
      ⟨fun j hj m t ht ↦ (hC N hN _ (hJ₂ j (hJ.trans hj)) m t ht).1,
        C, fun j hj m t ht ↦ (hC N hN _ (hJ₂ j (hJ.trans hj)) m t ht).2⟩⟩⟩
    have h := (hC N hN _ (hJ₂ j hj) m t ht).2.abs_le x.1 x.2
    rwa [Real.rpow_zero, mul_one] at h
  have hzero {N : ℕ → ℝ} {ν : ℝ} {m : ℕ} {p : PT} (h : ∀ᶠ p' : PT in 𝓝 p, S.bandSumLocal f N ν m p' = 0) :
      ∀ᶠ p' : PT in 𝓝 p, S.bandSumLocal f N ν m p' = 0 ∧
        fderiv ℝ (S.bandSumLocal f N ν m) p' = 0 := by
    filter_upwards [h, h.eventually_nhds] with p' h₁ h₂
    have he : S.bandSumLocal f N ν m =ᶠ[𝓝 p'] fun _ ↦ 0 := h₂
    exact ⟨h₁, by rw [he.fderiv_eq]; exact fderiv_const_apply 0⟩
  obtain ⟨C₁, h₁⟩ := huse (fun x hx ↦ contDiffAt_highChartTest hx hf) (Q := fun N ↦ S.bandSumLocal f N)
    (fun N hN ν hν m t r hr w _ ↦ bandSumLocal_eq (S := S) hN hν f m t hr w) (fun N ν m p h ↦ h)
  obtain ⟨C₂, h₂⟩ := huse (fun x hx ↦ contDiffAt_highChartRoot hx hf)
    (Q := fun N ↦ S.bandSumRootSymbol f N)
    (fun N hN ν hν m t r hr w hw ↦ hS.bandSumRootSymbol_eq hN hν hf m t hr hw) (fun N ν m p h ↦ by
      filter_upwards [hzero h] with p' hp'
      rw [bandSumRootSymbol, hp'.2]
      rfl)
  obtain ⟨C₃, h₃⟩ := huse (fun x hx ↦ contDiffAt_highChartSlow hx hf L.Ω δ S.cStar)
    (Q := fun N ↦ S.bandSumSlowSymbol f N)
    (fun N hN ν hν m t r hr w hw ↦ hS.bandSumSlowSymbol_eq hL hN hν hf m t hr hw) (fun N ν m p h ↦ by
      filter_upwards [hzero h] with p' hp'
      rw [bandSumSlowSymbol, hp'.1, hp'.2, mul_zero, add_zero]
      rfl)
  obtain ⟨C₄, h₄⟩ := huse (Ψ := fun x ↦ (x.rate - δ) * highChartTest 1 f x)
    (fun x hx ↦ ((contDiffAt_rate hx).sub contDiffAt_const).mul (contDiffAt_highChartTest hx hf))
    (Q := fun N ↦ S.bandSumRateSymbol f N) (fun N hN ν hν m t r hr w _ ↦ by
      rw [bandSumRateSymbol, bandSumLocal_eq (S := S) hN hν f m t hr w,
        hS.bandSumDamping_eq (N := N) (ν := ν) m t hr w, sub_add_cancel]) (fun N ν m p h ↦ by
      filter_upwards [h] with p' hp'
      rw [bandSumRateSymbol, hp', mul_zero])
  refine ⟨J₂, max C₁ (max C₂ C₃), fun N hN ↦ ⟨fun j hj m t ht x ↦
    ⟨((h₁ N hN).1 j hj m t ht x).trans (le_max_left _ _),
      ((h₂ N hN).1 j hj m t ht x).trans ((le_max_left _ _).trans (le_max_right _ _)),
        ((h₃ N hN).1 j hj m t ht x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩,
    fun J hJ ↦ ⟨(h₁ N hN).2 J hJ, (h₂ N hN).2 J hJ, (h₃ N hN).2 J hJ, (h₄ N hN).2 J hJ⟩⟩⟩

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW

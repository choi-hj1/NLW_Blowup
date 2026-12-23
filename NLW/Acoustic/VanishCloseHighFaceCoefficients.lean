module

public import NLW.Acoustic.VanishCloseHighFaceBalance
public import NLW.Acoustic.VanishCloseHighFaceIdentity
public import NLW.Acoustic.VanishCloseSignedSlices

import all NLW.Acoustic.GraphJoinSignedChartTransport
import all NLW.Acoustic.LogFaceActualBalance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the failure sequence as values of the limiting symbols

Section 8.7, (8.13) on the face `k = ∞`, and Section 6.6: the metric and the drift of a member are
the symbols of the graph at the slow parameter `√H` (`H` is the scale `h` of the paper), at the
phases of the member. The graph has finite regularity: only two derivatives of the symbols are used.
The one-jet of the coefficients is therefore a continuous function of `√H`, the phases and the
position.

* `VanishCloseHighSymbols`: the hypothesis that the coefficients are values of the symbols.
* `highSymbolJet`: the one-jet of the symbols along the slow flow.
* `VanishCloseHighSymbols.coeff_eq`: under that hypothesis, at the times `highTimes`, it is the
  one-jet of the coefficients. -/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- An entry of a linear map in the standard coordinates. -/
@[expose] def highEntry (i j : Fin 3) (T : Space →L[ℝ] Space) : ℝ := ⟪eb i, T (eb j)⟫_ℝ

/-- The entry as a continuous linear functional. -/
private def entryCLM (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (innerSL ℝ (eb i)).comp (ContinuousLinearMap.apply ℝ Space (eb j))

private theorem entryCLM_apply (i j : Fin 3) (T : Space →L[ℝ] Space) :
    entryCLM i j T = highEntry i j T := rfl

/-- The one-jet of the symbols at the slow parameter `p`, the phases `θ` and the position `y`. The time
derivative is taken along the rotation of the phases, with `p` decaying at the rate `δ / 2`. -/
@[expose] def highSymbolJet {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ)
    (q : ℝ × (TorusPhase × Space)) : HighCoeff :=
  (fun i j ↦ highEntry i j (L.b q),
    fun k i j ↦ highEntry i j (fderiv ℝ L.b q (0, (0, eb k))),
    fun i j ↦ highEntry i j (fderiv ℝ L.b q (-(δ / 2) * q.1, (torusAngularVelocity L.Ω q.2.1, 0))),
    L.B q, fun k ↦ fderiv ℝ L.B q (0, (0, eb k)))

/-- The one-jet of the symbols is continuous. -/
theorem continuous_highSymbolJet {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ) :
    Continuous (highSymbolJet L δ) := by
  have hb := L.smooth_metric.continuous
  have hB := L.smooth_drift.continuous
  have hDb := L.smooth_metric.continuous_fderiv (by simp)
  have hDB := L.smooth_drift.continuous_fderiv (by simp)
  have hω : Continuous (torusAngularVelocity L.Ω) := by
    unfold torusAngularVelocity
    fun_prop
  refine (continuous_pi fun i ↦ continuous_pi fun j ↦ (entryCLM i j).continuous.comp hb).prodMk
    ((continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
      (entryCLM i j).continuous.comp (hDb.clm_apply continuous_const)).prodMk
    ((continuous_pi fun i ↦ continuous_pi fun j ↦ (entryCLM i j).continuous.comp
      (hDb.clm_apply ((continuous_const.mul continuous_fst).prodMk
        ((hω.comp continuous_snd.fst).prodMk continuous_const)))).prodMk
    (hB.prodMk (continuous_pi fun k ↦ hDB.clm_apply continuous_const))))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The time phases of a member, in the coordinates of the symbols. -/
@[expose] def highPhase (m : ℕ) (t : ℝ) : TorusPhase := graphJoinChartPhase (S.bandPhase m t).1

/-- The slow parameter `√H` of a member. -/
@[expose] def highSlow (m : ℕ) (t : ℝ) : ℝ := √(S.bandScale m t)

/-- The positive times of a member at which the original time exceeds the start `a₀` of the supports of
the tests. The times of the member are of this kind, and there the coefficients are those of the graph. -/
@[expose] def highTimes (m : ℕ) : Set ℝ := {t | 0 < t ∧ a₀ < t + S.s (S.σ m)}

theorem isOpen_highTimes (m : ℕ) : IsOpen (S.highTimes m) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_id.add continuous_const))

/-- The hypothesis that the coefficients of the members are the values of the symbols at the slow
parameter `√H` and at the
phases of the member, at the times `highTimes`. The frozen parameter is zero, and the symbols rotate with the
rates of the phases. For the realized trial this is `graphJoinTrialSymbols_eq_physical`. -/
structure VanishCloseHighSymbols {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) : Prop where
  frozen : L.p₀ = 0
  rates : L.Ω = (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)
  metric : ∀ m, ∀ t ∈ S.highTimes m, ∀ y i j,
    S.metric (S.σ m) i j (t, y) = highEntry i j (L.b (S.highSlow m t, (S.highPhase m t, y)))
  drift : ∀ m, ∀ t ∈ S.highTimes m, ∀ y,
    S.drift (S.σ m) (t, y) = L.B (S.highSlow m t, (S.highPhase m t, y))

variable {S}

/-- The curve of the slow parameter and of the phases. -/
theorem hasDerivAt_highSlow (m : ℕ) (t : ℝ) :
    HasDerivAt (S.highSlow m) (-(δ / 2) * S.highSlow m t) t := by
  have hH : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t := by
    have h := ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul (S.k (S.σ m)))
    refine h.congr_deriv ?_
    change S.k (S.σ m) * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (S.k (S.σ m) * Real.exp (-δ * t))
    ring
  have hp : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  refine (hH.sqrt hp.ne').congr_deriv ?_
  have hs := Real.sqrt_pos.mpr hp
  have hq := Real.mul_self_sqrt hp.le
  change -δ * S.bandScale m t / (2 * √(S.bandScale m t)) = -(δ / 2) * √(S.bandScale m t)
  rw [div_eq_iff (by positivity)]
  nth_rewrite 1 [← hq]
  ring

theorem VanishCloseHighSymbols.hasDerivAt_highPhase {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hL : S.VanishCloseHighSymbols L) (m : ℕ) (t : ℝ) :
    HasDerivAt (S.highPhase m) (torusAngularVelocity L.Ω (S.highPhase m t)) t := by
  rw [hL.rates]
  exact hasDerivAt_graph_join_chart_phase rate L₁ L₂ (S.s (S.σ m)) t

/-- Given `VanishCloseHighSymbols`, the one-jet of the coefficients of a member is the one-jet of
the symbols, at the times `highTimes`. -/
theorem VanishCloseHighSymbols.coeff_eq {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hL : S.VanishCloseHighSymbols L) (m : ℕ) {t : ℝ} (ht : t ∈ S.highTimes m) (y : Space) :
    highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (t, y) =
      highSymbolJet L δ (S.highSlow m t, (S.highPhase m t, y)) := by
  let c (z : FT) : ℝ × (TorusPhase × Space) := (S.highSlow m z.1, (S.highPhase m z.1, z.2))
  let C : FT →L[ℝ] ℝ × (TorusPhase × Space) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (-(δ / 2) * S.highSlow m t)).comp
      (ContinuousLinearMap.fst ℝ ℝ Space)).prod
      (((ContinuousLinearMap.toSpanSingleton ℝ (torusAngularVelocity L.Ω (S.highPhase m t))).comp
        (ContinuousLinearMap.fst ℝ ℝ Space)).prod (ContinuousLinearMap.snd ℝ ℝ Space))
  have hc : HasFDerivAt c C (t, y) :=
    ((hasDerivAt_highSlow m t).hasFDerivAt.comp (t, y) hasFDerivAt_fst).prodMk
      (((hL.hasDerivAt_highPhase m t).hasFDerivAt.comp (t, y) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd)
  have hC₁ : C (1, 0) = (-(δ / 2) * S.highSlow m t,
      (torusAngularVelocity L.Ω (S.highPhase m t), 0)) := by
    change ((1 : ℝ) • (-(δ / 2) * S.highSlow m t),
      ((1 : ℝ) • torusAngularVelocity L.Ω (S.highPhase m t), (0 : Space))) = _
    rw [one_smul, one_smul]
  have hC₂ (v : Space) : C (0, v) = (0, (0, v)) := by
    change ((0 : ℝ) • (-(δ / 2) * S.highSlow m t),
      ((0 : ℝ) • torusAngularVelocity L.Ω (S.highPhase m t), v)) = _
    rw [zero_smul, zero_smul]
  have hnear : ∀ᶠ z : FT in 𝓝 (t, y), z.1 ∈ S.highTimes m :=
    continuous_fst.continuousAt.eventually ((S.isOpen_highTimes m).mem_nhds ht)
  have hbd : HasFDerivAt L.b (fderiv ℝ L.b (c (t, y))) (c (t, y)) :=
    (L.smooth_metric.differentiable (by simp) _).hasFDerivAt
  have hBd : HasFDerivAt L.B (fderiv ℝ L.B (c (t, y))) (c (t, y)) :=
    (L.smooth_drift.differentiable (by simp) _).hasFDerivAt
  have hb (i j : Fin 3) : fderiv ℝ (S.metric (S.σ m) i j) (t, y) =
      (entryCLM i j).comp ((fderiv ℝ L.b (c (t, y))).comp C) := by
    have h := ((entryCLM i j).hasFDerivAt.comp (t, y) (hbd.comp (t, y) hc)).congr_of_eventuallyEq
      (f₁ := S.metric (S.σ m) i j) (hnear.mono fun z hz ↦ hL.metric m z.1 hz z.2 i j)
    exact h.fderiv
  have hB : fderiv ℝ (S.drift (S.σ m)) (t, y) = (fderiv ℝ L.B (c (t, y))).comp C :=
    ((hBd.comp (t, y) hc).congr_of_eventuallyEq (f₁ := S.drift (S.σ m))
      (hnear.mono fun z hz ↦ hL.drift m z.1 hz z.2)).fderiv
  unfold highCoeffAt highSymbolJet
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun i ↦ funext fun j ↦ hL.metric m t ht y i j
  · funext k i j
    change fderiv ℝ (S.metric (S.σ m) i j) (t, y) (0, eb k) = _
    rw [hb]
    change highEntry i j (fderiv ℝ L.b (c (t, y)) (C (0, eb k))) = _
    rw [hC₂]
  · funext i j
    change fderiv ℝ (S.metric (S.σ m) i j) (t, y) (1, 0) = _
    rw [hb]
    change highEntry i j (fderiv ℝ L.b (c (t, y)) (C (1, 0))) = _
    rw [hC₁]
  · exact hL.drift m t ht y
  · funext k
    change fderiv ℝ (S.drift (S.σ m)) (t, y) (0, eb k) = _
    rw [hB]
    change fderiv ℝ L.B (c (t, y)) (C (0, eb k)) = _
    rw [hC₂]

end GraphJoinFailureSequence

end NLW

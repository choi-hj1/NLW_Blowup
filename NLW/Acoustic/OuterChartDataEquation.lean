module

public import NLW.Acoustic.OuterChartDataProfile

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The difference equations on the outgoing graphs

Section 4.4, (4.19): for an exact solution `G`, `R` of the flat equation and an outgoing
approximation `G^out`, `R^out` on the graphs `κ = B(s)`, the differences `w₁ = R - R^out` and `p₁ =
∇_ω (G - G^out)` solve the difference system. Here the trace of `R^out` and the residual of the
approximation on the graphs are assumed, and the two velocities do not vanish.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

section Slices

variable {f : OuterChartPoint → ℝ}

/-- Differentiation at a fixed evolution variable. -/
theorem outerDir_slice (hf : ContDiff ℝ ∞ f) (V : InwardTraceParameters) (z : OuterChartPoint) :
    fderiv ℝ (fun y ↦ f (z.1, y)) z.2 V = outerDir V f z := by
  have h := ((hf.differentiable (by simp) z).hasFDerivAt).comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg (fun D : InwardTraceParameters →L[ℝ] ℝ ↦ D V) h.fderiv

/-- The second derivative at a fixed evolution variable. -/
theorem outerDir_slice_second (hf : ContDiff ℝ ∞ f) (V : InwardTraceParameters)
    (z : OuterChartPoint) :
    graphSecond (fun y ↦ f (z.1, y)) z.2 V = outerDir V (outerDir V f) z := by
  have h : (fun y ↦ fderiv ℝ (fun y ↦ f (z.1, y)) y V) = fun y ↦ outerDir V f (z.1, y) :=
    funext fun y ↦ outerDir_slice hf V (z.1, y)
  unfold graphSecond
  rw [h]
  exact outerDir_slice (contDiff_outerDir hf V) V z

/-- Differentiation in the evolution variable at a fixed chart point. -/
theorem hasDerivAt_outerChartTime (hf : ContDiff ℝ ∞ f) (z : OuterChartPoint) :
    HasDerivAt (fun t ↦ f (t, z.2)) (outerChartTime f z) z.1 :=
  ((hf.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))

end Slices

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

theorem contDiff_height (hQ : ContDiff ℝ ∞ O.Q) : ContDiff ℝ ∞ (O.height ε) :=
  (contDiff_const.sub contDiff_fst).add (contDiff_const.mul hQ)

/-- Derivatives of the graph at a fixed evolution variable. -/
theorem outerDir_height (hQ : ContDiff ℝ ∞ O.Q) (V : InwardTraceParameters) :
    outerDir V (O.height ε) = fun z ↦ ε ^ 2 * outerDir V O.Q z := by
  funext z
  have h : HasFDerivAt (O.height ε) (-(ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters) +
      ε ^ 2 • fderiv ℝ O.Q z) z :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub 1).add
      ((hQ.differentiable (by simp) z).hasFDerivAt.const_mul (ε ^ 2))
  have h' := congrArg (fun D : OuterChartPoint →L[ℝ] ℝ ↦ D (0, V)) h.fderiv
  refine h'.trans ?_
  change -(0 : ℝ) + ε ^ 2 * fderiv ℝ O.Q z (0, V) = _
  rw [neg_zero, zero_add]
  rfl

/-- The graph speed is `d_B = -∂_s B`. -/
theorem time_height (hQ : ContDiff ℝ ∞ O.Q) (z : OuterChartPoint) :
    HasDerivAt (fun t ↦ O.height ε (t, z.2)) (-O.d ε z) z.1 := by
  have h := ((hasDerivAt_id z.1).const_sub 1).add
    ((hasDerivAt_outerChartTime hQ z).const_mul (ε ^ 2))
  refine h.congr_deriv ?_
  unfold d d₁
  ring

private theorem mul_dir {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (V : InwardTraceParameters) : outerDir V (fun z ↦ c * f z) = fun z ↦ c * outerDir V f z := by
  unfold outerDir
  rw [outerChartDirectional_mul' contDiff_const hf, outerChartDirectional_const']
  simp only [zero_mul, zero_add]

/-- The printed form of (4.19) gives a solution of the system. Here `V` is the radial derivative of
`R^out` on the graph. -/
theorem solves_of_difference (hε : ε ≠ 0) (hO : O.Smooth) (hU : ∀ z, O.speed F ε z ≠ 0)
    {w V : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (hUw : ∀ z, O.speed F ε z + w z ≠ 0) {Ω : Set OuterChartPoint}
    (hV : ∀ z ∈ Ω, outerChartTime (O.speed F ε) z = -(O.d ε z * V z))
    (h₁ : ∀ z ∈ Ω, outgoingTimeCoeff ε (O.height ε z) (O.speed F ε z + w z)
          (outerDir F.D (O.height ε) z)
          (outerDir (F.Y ε 0) (O.height ε) z, outerDir (F.Y ε 1) (O.height ε) z) *
        outerChartTime w z +
      O.d ε z * (outerDir F.D w z / ε -
        planarDot (outerDir (F.Y ε 0) (O.height ε) z, outerDir (F.Y ε 1) (O.height ε) z)
          (outerDir (F.Y ε 0) w z, outerDir (F.Y ε 1) w z) / (2 * ε ^ 2)) +
      O.d ε z / (2 * ε) * (outerDir (F.Y ε 0) (p 0) z + outerDir (F.Y ε 1) (p 1) z) +
      outgoingReaction ε (O.d ε z)
        (outerDir (F.Y ε 0) (outerDir (F.Y ε 0) (O.height ε)) z +
          outerDir (F.Y ε 1) (outerDir (F.Y ε 1) (O.height ε)) z)
        (O.speed F ε z) (O.speed F ε z + w z) (V z) * w z =
      -O.d ε z * (ε ^ 2 * O.e z))
    (h₂ : ∀ z ∈ Ω, ∀ v, outerChartTime (p v) z =
      -(outerDir (F.Y ε v) (fun q ↦ O.d ε q * w q) z) / (2 * ε)) :
    (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) Ω := by
  constructor
  · intro z hz
    have h := h₁ z hz
    have hc := reaction_eq (O := O) (F := F) (p := p) hε hU z (hUw z) (hV z hz)
    have ht := transport_eq (O := O) (F := F) (p := p) (w := w) hε w z
    have hA := time_eq (O := O) (F := F) (p := p) hε hU z (hUw z)
    have hY (v : Fin 2) : outerDir (F.Y ε v) (outerDir (F.Y ε v) (O.height ε)) z =
        ε ^ 2 * outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) z := by
      rw [outerDir_height hO.Q, mul_dir (contDiff_outerDir hO.Q _)]
    have hP : ∑ j, ∑ v, outerCoeff (F.Y ε v) j *
        outerChartSpace j ((O.system F ε w p).p v) z =
        outerDir (F.Y ε 0) (p 0) z + outerDir (F.Y ε 1) (p 1) z := by
      rw [Finset.sum_comm, Fin.sum_univ_two, outerDir_eq_sum, outerDir_eq_sum]
      rfl
    rw [hY, hY, outerDir_height hO.Q, outerDir_height hO.Q, outerDir_height hO.Q,
      ← mul_add] at h
    rw [Fin.sum_univ_two] at hc
    rw [← hc, ← ht, ← hA, ← hP] at h
    change _ = -(ε ^ 2 * (O.d ε z * O.e z))
    refine h.trans ?_
    ring
  · intro z hz v
    have h := h₂ z hz v
    have e : ∑ j, outerCoeff (F.Y ε v) j * outerChartSpace j
        (fun q ↦ (O.system F ε w p).d q * (O.system F ε w p).w q) z =
        outerDir (F.Y ε v) (fun q ↦ O.d ε q * w q) z := (outerDir_eq_sum _ _ z).symm
    rw [e]
    change outerChartTime (p v) z + _ = 0
    rw [h]
    ring

/-- An exact solution of the flat equation gives a solution of the difference system on the graphs
`B = 1 - s + ε² Q`. The outgoing pair is arbitrary, with trace `R^out = 1 + ε ∂_Ω Q + ε² r` and flat
residual `ε² e` on the graphs. The function `L` is the common lower-order term of the flat equation.
-/
theorem solves_of_flat (hε : ε ≠ 0) (hO : O.Smooth) (hU : ∀ z, O.speed F ε z ≠ 0)
    {G Gout R Rout L : OuterChartPoint → ℝ} (hG : ContDiff ℝ ∞ G) (hGout : ContDiff ℝ ∞ Gout)
    (hR : ContDiff ℝ ∞ R) (hRout : ContDiff ℝ ∞ Rout)
    (hGR : ∀ q, R q = 2 * fderiv ℝ G q (1, 0))
    (hGoutRout : ∀ q, Rout q = 2 * fderiv ℝ Gout q (1, 0))
    (htrace : ∀ z, Rout (O.height ε z, z.2) = O.speed F ε z)
    (hne : ∀ z, R (O.height ε z, z.2) ≠ 0) {Ω : Set OuterChartPoint}
    (hflat : ∀ z ∈ Ω, flatGraphResidual ε (O.height ε z) (R (O.height ε z, z.2))
      (fderiv ℝ R (O.height ε z, z.2) (1, 0)) (L z)
      (fderiv ℝ R (O.height ε z, z.2) (0, F.D))
      (graphSecond G (O.height ε z, z.2) (0, F.Y ε 0) +
        graphSecond G (O.height ε z, z.2) (0, F.Y ε 1)) = 0)
    (hout : ∀ z ∈ Ω, flatGraphResidual ε (O.height ε z) (Rout (O.height ε z, z.2))
      (fderiv ℝ Rout (O.height ε z, z.2) (1, 0)) (L z)
      (fderiv ℝ Rout (O.height ε z, z.2) (0, F.D))
      (graphSecond Gout (O.height ε z, z.2) (0, F.Y ε 0) +
        graphSecond Gout (O.height ε z, z.2) (0, F.Y ε 1)) = ε ^ 2 * O.e z) :
    let w := outgoingGraphDifference (O.height ε) R Rout
    let H := outgoingGraphDifference (O.height ε) G Gout
    (O.system F ε w fun v z ↦ outerDir (F.Y ε v) H z / ε).Solves ε
      (fun j v ↦ outerCoeff (F.Y ε v) j) Ω := by
  intro w H
  have hB := contDiff_height (ε := ε) hO.Q
  have hP : ContDiff ℝ ∞ fun z : OuterChartPoint ↦ (O.height ε z, z.2) := hB.prodMk contDiff_snd
  have hw : ContDiff ℝ ∞ w := (hR.comp hP).sub (hRout.comp hP)
  have hH : ContDiff ℝ ∞ H := (hG.comp hP).sub (hGout.comp hP)
  have hsum (z) : O.speed F ε z + w z = R (O.height ε z, z.2) := by
    rw [← htrace z]
    exact add_sub_cancel _ _
  have hslice (z : OuterChartPoint) : ContDiff ℝ 2 fun y ↦ O.height ε (z.1, y) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hp (v : Fin 2) (s : ℝ) : (fun y ↦ outgoingGradient ε H s y (F.Y ε v)) =
      fun y ↦ (fun z ↦ outerDir (F.Y ε v) H z / ε) (s, y) := by
    funext y
    unfold outgoingGradient
    rw [outerDir_slice hH (F.Y ε v) (s, y)]
  have hps (v : Fin 2) : ContDiff ℝ ∞ fun z ↦ outerDir (F.Y ε v) H z / ε :=
    (contDiff_outerDir hH _).div_const ε
  refine solves_of_difference (V := fun z ↦ fderiv ℝ Rout (O.height ε z, z.2) (1, 0)) hε hO hU
    (fun z ↦ by rw [hsum]; exact hne z) (fun z _ ↦ ?_) (fun z hz ↦ ?_) fun z _ v ↦ ?_
  · have h := (hasDerivAt_outerChartTime hO.speed z).unique
      (f := fun t ↦ O.speed F ε (t, z.2)) (((hRout.differentiable (by simp)
        (O.height ε z, z.2)).hasFDerivAt.comp_hasDerivAt z.1 ((time_height hO.Q z).prodMk
          (hasDerivAt_const z.1 z.2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (htrace (t, z.2)).symm))
    rw [h]
    have hv : ((-O.d ε z, 0) : OuterChartPoint) = (-O.d ε z) • ((1 : ℝ), (0 : _)) := by simp
    rw [hv, map_smul, smul_eq_mul, neg_mul]
  · have h := flat_graph_outgoing_difference (B := O.height ε) (hG.of_le (by simp))
      (hGout.of_le (by simp)) (hR.of_le (by simp)) (hRout.of_le (by simp)) hGR hGoutRout
      (ε := ε) (s := z.1) (dB := O.d ε z) (L z) z.2 F.D (F.Y ε 0) (F.Y ε 1) (hslice z)
      (time_height hO.Q z) hε (hne z) (by rw [htrace]; exact hU z) (hflat z hz)
    dsimp only at h
    rw [hout z hz] at h
    have h₁ (V : InwardTraceParameters) : fderiv ℝ (fun y ↦ outgoingGraphDifference
        (O.height ε) R Rout (z.1, y)) z.2 V = outerDir V w z := outerDir_slice hw V z
    have h₂ : deriv (fun t ↦ outgoingGraphDifference (O.height ε) R Rout (t, z.2)) z.1 =
        outerChartTime w z := (hasDerivAt_outerChartTime hw z).deriv
    have h₃ (v : Fin 2) : fderiv ℝ (fun y ↦ outgoingGradient ε (outgoingGraphDifference
        (O.height ε) G Gout) z.1 y (F.Y ε v)) z.2 (F.Y ε v) =
        outerDir (F.Y ε v) (fun z ↦ outerDir (F.Y ε v) H z / ε) z := by
      have e : (fun y ↦ outgoingGradient ε (outgoingGraphDifference (O.height ε) G Gout) z.1 y
        (F.Y ε v)) = _ := hp v z.1
      rw [e]
      exact outerDir_slice (hps v) _ z
    simp only [outerDir_slice hB, outerDir_slice_second hB, h₁, h₂, h₃] at h
    have hs := hsum z
    rw [hs]
    have ht := htrace z
    rw [← ht]
    exact h
  · have h := hasDerivAt_outgoing_graph_gradient (B := O.height ε) (G := G) (Gout := Gout)
      (R := R) (Rout := Rout) (ε := ε) (s := z.1) (dB := fun y ↦ O.d ε (z.1, y))
      (hB.of_le (by simp)) (hG.of_le (by simp)) (hGout.of_le (by simp))
      (fun y ↦ time_height hO.Q (z.1, y)) hGR hGoutRout z.2 (F.Y ε v)
    have e₁ : (fun t ↦ outgoingGradient ε (outgoingGraphDifference (O.height ε) G Gout) t z.2
        (F.Y ε v)) = fun t ↦ (fun z ↦ outerDir (F.Y ε v) H z / ε) (t, z.2) :=
      funext fun t ↦ congrFun (hp v t) z.2
    rw [e₁] at h
    rw [(hasDerivAt_outerChartTime (hps v) z).unique h]
    rw [← outerDir_slice (f := fun q ↦ O.d ε q * w q) (hO.d.mul hw)]

end OuterProfile

end NLW

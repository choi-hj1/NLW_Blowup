module

public import NLW.Angular.GraphIdentity
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Outgoing differences on a moving graph

The exact velocity equation and angular constraint in (4.19) follow from the flat graph identity and
the radial potential relation. The coefficient estimates are pointwise and use explicit bounds on
the background and on the velocity difference.
-/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference of two fields pulled back to the same moving graph. -/
@[expose] def outgoingGraphDifference (B : ℝ × E → ℝ) (F Fout : ℝ × E → ℝ)
    (p : ℝ × E) : ℝ :=
  F (B p, p.2) - Fout (B p, p.2)

/-- A component of the scaled angular gradient, with graph time held fixed. -/
@[expose] noncomputable def outgoingGradient (ε : ℝ) (H : ℝ × E → ℝ)
    (s : ℝ) (x Y : E) : ℝ :=
  fderiv ℝ (fun y => H (s, y)) x Y / ε

/-- The velocity time coefficient, equal to the negative tilt of the actual field. -/
@[expose] noncomputable def outgoingTimeCoeff (ε B U d0B : ℝ) (yB : ℝ × ℝ) : ℝ :=
  -graphTilt ε B U d0B yB

/-- The zeroth order coefficient on the velocity difference, with its curvature
term and outgoing radial derivative evaluated on the same graph. -/
@[expose] noncomputable def outgoingReaction (ε dB y2B Uout U Rκout : ℝ) : ℝ :=
  dB * (-y2B / (4 * ε ^ 2) + Rκout / (Uout * U))

/-- The exact background subtraction for the time coefficient. -/
theorem outgoing_time_coeff_sub {ε B Uout w d0B : ℝ} (yB : ℝ × ℝ)
    (hOut : Uout ≠ 0) (hU : Uout + w ≠ 0) :
    outgoingTimeCoeff ε B (Uout + w) d0B yB =
      outgoingTimeCoeff ε B Uout d0B yB - w / (Uout * (Uout + w)) := by
  have h : 1 / (Uout + w) = 1 / Uout - w / (Uout * (Uout + w)) := by
    field_simp
    ring
  unfold outgoingTimeCoeff graphTilt
  rw [h]
  ring

/-- The exact background subtraction for the reaction coefficient. The multiplier
of the velocity difference has denominator `Uout² (Uout + w)`. -/
theorem outgoing_reaction_sub {ε dB y2B Uout w Rκout : ℝ}
    (hOut : Uout ≠ 0) (hU : Uout + w ≠ 0) :
    outgoingReaction ε dB y2B Uout (Uout + w) Rκout =
      outgoingReaction ε dB y2B Uout Uout Rκout +
        w * (-(dB * Rκout) / (Uout ^ 2 * (Uout + w))) := by
  have h : Rκout / (Uout * (Uout + w)) =
      Rκout / (Uout * Uout) - w * Rκout / (Uout ^ 2 * (Uout + w)) := by
    field_simp
    ring
  unfold outgoingReaction
  rw [h]
  ring

private theorem outgoing_trace_deriv {F : ℝ × E → ℝ} {b : ℝ → ℝ} {s β : ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (b s, x)) (hb : HasDerivAt b β s) :
    HasDerivAt (fun t => F (b t, x)) (β * fderiv ℝ F (b s, x) (1, 0)) s := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt s (hb.prodMk (hasDerivAt_const s x))
  have hv : ((β, 0) : ℝ × E) = β • ((1, 0) : ℝ × E) := by simp
  rwa [hv, map_smul, smul_eq_mul] at hd

private theorem outgoing_fderiv_sub_div {F Fout : E → ℝ} {x : E} (Y : E) (ε : ℝ)
    (hF : DifferentiableAt ℝ F x) (hFout : DifferentiableAt ℝ Fout x) :
    fderiv ℝ (fun y => (F y - Fout y) / ε) x Y =
      (fderiv ℝ F x Y - fderiv ℝ Fout x Y) / ε := by
  rw [show (fun y => (F y - Fout y) / ε) = fun y => (F y - Fout y) * ε⁻¹ by
        funext y; exact div_eq_mul_inv _ _,
    fderiv_mul_const (c := fun y => F y - Fout y) (hF.sub hFout), fderiv_fun_sub hF hFout]
  change ε⁻¹ * (fderiv ℝ F x Y - fderiv ℝ Fout x Y) = _
  rw [div_eq_mul_inv, mul_comm]

/-- Subtract the exact and outgoing flat residuals on one graph section.
For a solution of the flat equation, the right side is the negative outgoing
residual multiplied by the graph speed. The angular divergence is the sum of
the derivatives of the two scaled gradient components. -/
theorem flat_graph_outgoing_difference
    {B G Gout R Rout : ℝ × E → ℝ}
    (hG : ContDiff ℝ 2 G) (hGout : ContDiff ℝ 2 Gout)
    (hR : ContDiff ℝ 1 R) (hRout : ContDiff ℝ 1 Rout)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGoutRout : ∀ p, Rout p = 2 * fderiv ℝ Gout p (1, 0))
    {ε s dB : ℝ} (L : ℝ) (x D0 Y1 Y2 : E)
    (hB : ContDiff ℝ 2 (fun y => B (s, y)))
    (hBs : HasDerivAt (fun t => B (t, x)) (-dB) s)
    (hε : ε ≠ 0) (hU : R (B (s, x), x) ≠ 0) (hOut : Rout (B (s, x), x) ≠ 0)
    (hflat : flatGraphResidual ε (B (s, x)) (R (B (s, x), x))
      (fderiv ℝ R (B (s, x), x) (1, 0)) L (fderiv ℝ R (B (s, x), x) (0, D0))
      (graphSecond G (B (s, x), x) (0, Y1) + graphSecond G (B (s, x), x) (0, Y2)) = 0) :
    let w := outgoingGraphDifference B R Rout
    let H := outgoingGraphDifference B G Gout
    let P := fun y => (B (s, y), y)
    let yB := (fderiv ℝ (fun y => B (s, y)) x Y1, fderiv ℝ (fun y => B (s, y)) x Y2)
    let y2B := graphSecond (fun y => B (s, y)) x Y1 + graphSecond (fun y => B (s, y)) x Y2
    let A := outgoingTimeCoeff ε (B (s, x)) (R (P x))
      (fderiv ℝ (fun y => B (s, y)) x D0) yB
    let Tw := dB * (fderiv ℝ (fun y => w (s, y)) x D0 / ε -
      planarDot yB (fderiv ℝ (fun y => w (s, y)) x Y1, fderiv ℝ (fun y => w (s, y)) x Y2) /
        (2 * ε ^ 2))
    let c := outgoingReaction ε dB y2B (Rout (P x)) (R (P x)) (fderiv ℝ Rout (P x) (1, 0))
    A * deriv (fun t => w (t, x)) s + Tw +
      dB / (2 * ε) * (fderiv ℝ (fun y => outgoingGradient ε H s y Y1) x Y1 +
        fderiv ℝ (fun y => outgoingGradient ε H s y Y2) x Y2) + c * w (s, x) =
      -dB * flatGraphResidual ε (B (s, x)) (Rout (P x)) (fderiv ℝ Rout (P x) (1, 0))
        L (fderiv ℝ Rout (P x) (0, D0))
        (graphSecond Gout (P x) (0, Y1) + graphSecond Gout (P x) (0, Y2)) := by
  intro w H P yB y2B A Tw c
  let b := fun y => B (s, y)
  let U := R ∘ P
  let Uout := Rout ∘ P
  let Uκ := fderiv ℝ R (P x) (1, 0)
  let Uκout := fderiv ℝ Rout (P x) (1, 0)
  let Et := graphTilt ε (b x) (U x) (fderiv ℝ b x D0) yB
  let Etout := graphTilt ε (b x) (Uout x) (fderiv ℝ b x D0) yB
  have hP : ContDiff ℝ 2 P := hB.prodMk contDiff_id
  have hUd := (hR.comp (hP.of_le (by simp))).differentiable (by simp) x
  have hOutd := (hRout.comp (hP.of_le (by simp))).differentiable (by simp) x
  have hw (Y : E) : fderiv ℝ (fun y => w (s, y)) x Y =
      fderiv ℝ U x Y - fderiv ℝ Uout x Y := by
    change fderiv ℝ (fun y => U y - Uout y) x Y = _
    rw [fderiv_fun_sub hUd hOutd]
    rfl
  have hd (Y : E) : fderiv ℝ (fun y => outgoingGradient ε H s y Y) x Y =
      (graphSecond (G ∘ P) x Y - graphSecond (Gout ∘ P) x Y) / ε := by
    have hg (y : E) : fderiv ℝ (fun z => H (s, z)) y Y =
        fderiv ℝ (G ∘ P) y Y - fderiv ℝ (Gout ∘ P) y Y := by
      change fderiv ℝ (fun z => (G ∘ P) z - (Gout ∘ P) z) y Y = _
      rw [fderiv_fun_sub ((hG.comp hP).differentiable (by simp) y)
        ((hGout.comp hP).differentiable (by simp) y)]
      rfl
    have hdiff {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
        DifferentiableAt ℝ (fun y => fderiv ℝ F y Y) x :=
      (hF.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const Y)
    unfold outgoingGradient graphSecond
    simp only [hg]
    exact outgoing_fderiv_sub_div Y ε (hdiff (hG.comp hP)) (hdiff (hGout.comp hP))
  have hRad : deriv (fun t => w (t, x)) s = -dB * (Uκ - Uκout) := by
    have hh := ((outgoing_trace_deriv (hR.differentiable (by simp) (B (s, x), x)) hBs).sub
      (outgoing_trace_deriv (hRout.differentiable (by simp) (B (s, x), x)) hBs)).deriv
    change deriv (fun t => w (t, x)) s = -dB * Uκ - -dB * Uκout at hh
    rw [hh, mul_sub]
  have hTilt : Et - Etout = w (s, x) / (Uout x * U x) := by
    change Et - Etout = (U x - Uout x) / (Uout x * U x)
    unfold Et Etout graphTilt
    have h1 : U x ≠ 0 := hU
    have h2 : Uout x ≠ 0 := hOut
    field_simp
    ring
  have hsub := congrArg₂ (· - ·)
    (flat_graph_identity hG hR hB hGR ε L hε x D0 Y1 Y2)
    (flat_graph_identity hGout hRout hB hGoutRout ε L hε x D0 Y1 Y2)
  simp only [Function.comp_apply] at hsub
  rw [hflat, zero_sub] at hsub
  change _ =
    (Et * Uκ + fderiv ℝ U x D0 / ε + 2 * L +
      (graphSecond (G ∘ P) x Y1 + graphSecond (G ∘ P) x Y2) / (2 * ε ^ 2) -
      U x * y2B / (4 * ε ^ 2) -
      planarDot yB (fderiv ℝ U x Y1, fderiv ℝ U x Y2) / (2 * ε ^ 2)) -
    (Etout * Uκout + fderiv ℝ Uout x D0 / ε + 2 * L +
      (graphSecond (Gout ∘ P) x Y1 + graphSecond (Gout ∘ P) x Y2) / (2 * ε ^ 2) -
      Uout x * y2B / (4 * ε ^ 2) -
      planarDot yB (fderiv ℝ Uout x Y1, fderiv ℝ Uout x Y2) / (2 * ε ^ 2)) at hsub
  rw [neg_mul, ← mul_neg, hsub, hRad, hd Y1, hd Y2]
  dsimp only [A, outgoingTimeCoeff, Tw, c, outgoingReaction]
  rw [hw D0, hw Y1, hw Y2]
  change (-Et) * (-dB * (Uκ - Uκout)) + _ + _ +
    dB * (-y2B / (4 * ε ^ 2) + Uκout / (Uout x * U x)) * w (s, x) = _
  have hEtout : Etout = Et - w (s, x) / (Uout x * U x) := by linarith only [hTilt]
  rw [hEtout]
  have hvel : U x = Uout x + w (s, x) := by
    change U x = Uout x + (U x - Uout x)
    ring
  rw [hvel]
  simp only [planarDot]
  field_simp
  ring

/-- The outgoing potential difference has time derivative `-dB * w / 2`
by the vertical potential relation and the chain rule. -/
theorem hasDerivAt_outgoing_potential_difference {B G Gout R Rout : ℝ × E → ℝ}
    {s dB : ℝ} {x : E}
    (hB : HasDerivAt (fun t => B (t, x)) (-dB) s)
    (hG : DifferentiableAt ℝ G (B (s, x), x))
    (hGout : DifferentiableAt ℝ Gout (B (s, x), x))
    (hR : R (B (s, x), x) = 2 * fderiv ℝ G (B (s, x), x) (1, 0))
    (hRout : Rout (B (s, x), x) = 2 * fderiv ℝ Gout (B (s, x), x) (1, 0)) :
    HasDerivAt (fun t => outgoingGraphDifference B G Gout (t, x))
      (-dB * outgoingGraphDifference B R Rout (s, x) / 2) s := by
  have hd : HasDerivAt (fun t => outgoingGraphDifference B G Gout (t, x))
      (-dB * fderiv ℝ G (B (s, x), x) (1, 0) -
        -dB * fderiv ℝ Gout (B (s, x), x) (1, 0)) s :=
    (outgoing_trace_deriv hG hB).sub (outgoing_trace_deriv hGout hB)
  convert hd using 1
  change -dB * (R (B (s, x), x) - Rout (B (s, x), x)) / 2 = _
  rw [hR, hRout]
  ring

private theorem outgoing_space_slice {H : ℝ × E → ℝ} {s : ℝ} {x : E}
    (hH : DifferentiableAt ℝ H (s, x)) (Y : E) :
    fderiv ℝ (fun y => H (s, y)) x Y = fderiv ℝ H (s, x) (0, Y) := by
  have hd := hH.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, Function.comp_def] using
    congrArg (fun D : E →L[ℝ] ℝ => D Y) hd.fderiv

private theorem outgoing_time_slice {H : ℝ × E → ℝ} {s : ℝ} {x : E}
    (hH : DifferentiableAt ℝ H (s, x)) :
    HasDerivAt (fun t => H (t, x)) (fderiv ℝ H (s, x) (1, 0)) s :=
  hH.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

private theorem outgoing_fderiv_eval {F : ℝ × E → (ℝ × E →L[ℝ] ℝ)} {p : ℝ × E}
    (hF : DifferentiableAt ℝ F p) (v w : ℝ × E) :
    fderiv ℝ (fun q => F q w) p v = fderiv ℝ F p v w := by
  have hd := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hF.hasFDerivAt
  exact congrArg (fun D : (ℝ × E) →L[ℝ] ℝ => D v) hd.fderiv

private theorem hasDerivAt_outgoingGradient {H : ℝ × E → ℝ}
    (hH : ContDiff ℝ 2 H) (ε s : ℝ) (x Y : E) :
    HasDerivAt (fun t => outgoingGradient ε H t x Y)
      (fderiv ℝ (fun y => deriv (fun t => H (t, y)) s) x Y / ε) s := by
  have hd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) le_rfl
  have hspace : (fun t => outgoingGradient ε H t x Y) =
      fun t => fderiv ℝ H (t, x) (0, Y) / ε := by
    funext t
    unfold outgoingGradient
    rw [outgoing_space_slice (hH.differentiable (by simp) (t, x)) Y]
  have htime : (fun y => deriv (fun t => H (t, y)) s) =
      fun y => fderiv ℝ H (s, y) (1, 0) := by
    funext y
    exact (outgoing_time_slice (hH.differentiable (by simp) (s, y))).deriv
  have heval (v : ℝ × E) : DifferentiableAt ℝ (fun q => fderiv ℝ H q v) (s, x) :=
    (hd.clm_apply contDiff_const).differentiable (by simp) (s, x)
  rw [hspace, htime, outgoing_space_slice (heval (1, 0)) Y,
    outgoing_fderiv_eval (hd.differentiable (by simp) (s, x))]
  have hsym := (hH.contDiffAt.isSymmSndFDerivAt (x := (s, x)) (by simp)).eq
    (1, 0) (0, Y)
  rw [← hsym, ← outgoing_fderiv_eval (hd.differentiable (by simp) (s, x))]
  exact (outgoing_time_slice (heval (0, Y))).div_const ε

/-- The gradient equation follows by commuting the graph time derivative
with each fixed angular direction. The graph speed stays inside the derivative. -/
theorem hasDerivAt_outgoing_gradient {H : ℝ × E → ℝ} {dB w : E → ℝ}
    (hH : ContDiff ℝ 2 H) (ε s : ℝ) (x Y : E)
    (hpotential : ∀ y, HasDerivAt (fun t => H (t, y)) (-(dB y * w y) / 2) s) :
    HasDerivAt (fun t => outgoingGradient ε H t x Y)
      (-(fderiv ℝ (fun y => dB y * w y) x Y) / (2 * ε)) s := by
  have hd := hasDerivAt_outgoingGradient hH ε s x Y
  have heq : (fun y => deriv (fun t => H (t, y)) s) =
      fun y => (0 - dB y * w y) / 2 := by
    funext y
    rw [(hpotential y).deriv, zero_sub]
  have hprod : DifferentiableAt ℝ (fun y => dB y * w y) x := by
    have heq' : (fun y => dB y * w y) = fun y => -2 * fderiv ℝ H (s, y) (1, 0) := by
      funext y
      have hy := (hpotential y).deriv
      rw [(outgoing_time_slice (hH.differentiable (by simp) (s, y))).deriv] at hy
      linarith only [hy]
    rw [heq']
    have hf : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) le_rfl
    have hslice : ContDiff ℝ 1 (fun y : E => (s, y)) := contDiff_const.prodMk contDiff_id
    exact ((hf.comp hslice).clm_apply contDiff_const).differentiable (by simp) x |>.const_mul (-2)
  rw [heq, outgoing_fderiv_sub_div Y 2 (differentiableAt_const (0 : ℝ)) hprod,
    fderiv_const_apply, zero_apply, zero_sub] at hd
  convert hd using 1
  ring

/-- For the actual graph traces, the second outgoing equation holds componentwise
in every fixed angular direction. -/
theorem hasDerivAt_outgoing_graph_gradient {B G Gout R Rout : ℝ × E → ℝ}
    {ε s : ℝ} {dB : E → ℝ}
    (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 2 G) (hGout : ContDiff ℝ 2 Gout)
    (hBs : ∀ y, HasDerivAt (fun t => B (t, y)) (-dB y) s)
    (hR : ∀ q, R q = 2 * fderiv ℝ G q (1, 0))
    (hRout : ∀ q, Rout q = 2 * fderiv ℝ Gout q (1, 0)) (x Y : E) :
    HasDerivAt (fun t => outgoingGradient ε (outgoingGraphDifference B G Gout) t x Y)
      (-(fderiv ℝ (fun y => dB y * outgoingGraphDifference B R Rout (s, y)) x Y) /
        (2 * ε)) s := by
  have hP : ContDiff ℝ 2 (fun p : ℝ × E => (B p, p.2)) := hB.prodMk contDiff_snd
  have hH : ContDiff ℝ 2 (outgoingGraphDifference B G Gout) := (hG.comp hP).sub (hGout.comp hP)
  apply hasDerivAt_outgoing_gradient hH ε s x Y
  intro y
  have hp := hasDerivAt_outgoing_potential_difference (hBs y)
    (hG.differentiable (by simp) _) (hGout.differentiable (by simp) _) (hR _) (hRout _)
  simpa only [neg_mul] using hp

/-- If the potential and an independently evolved angular component satisfy
their time equations and agree at the initial time, the component remains
the scaled angular gradient throughout the closed interval. -/
theorem outgoing_gradient_constraint {H : ℝ × E → ℝ} {p : ℝ → ℝ}
    {dB w : ℝ → E → ℝ} (hH : ContDiff ℝ 2 H)
    {ε a b : ℝ} (x Y : E)
    (hpotential : ∀ t ∈ Set.Ico a b, ∀ y,
      HasDerivAt (fun u => H (u, y)) (-(dB t y * w t y) / 2) t)
    (hp : ∀ t ∈ Set.Ico a b,
      HasDerivAt p (-(fderiv ℝ (fun y => dB t y * w t y) x Y) / (2 * ε)) t)
    (hpc : ContinuousOn p (Set.Icc a b))
    (hinit : p a = outgoingGradient ε H a x Y) :
    ∀ t ∈ Set.Icc a b, p t = outgoingGradient ε H t x Y := by
  apply eq_of_has_deriv_right_eq (fun t ht => (hp t ht).hasDerivWithinAt)
    (fun t ht => (hasDerivAt_outgoing_gradient hH ε t x Y (hpotential t ht)).hasDerivWithinAt)
    hpc _ hinit
  exact continuousOn_of_forall_continuousAt fun t _ =>
    (hasDerivAt_outgoingGradient hH ε t x Y).continuousAt

/-- Inverting the outgoing velocity profile gives an exact remainder of order
`ε²`, with the outgoing velocity as denominator. -/
theorem outgoing_inverse_velocity_decomposition {ε Uout q r : ℝ}
    (hOut : Uout ≠ 0) (hProfile : Uout = 1 + ε * q + ε ^ 2 * r) :
    1 / Uout = 1 - ε * q + ε ^ 2 * ((q ^ 2 + ε * q * r - r) / Uout) := by
  field_simp
  rw [hProfile]
  ring

/-- The order-`ε` terms in the background tilt cancel exactly when the same
first-order profile occurs in the inverse outgoing velocity and the fast graph slope. -/
theorem outgoing_time_coeff_decomposition
    {ε s B Uout w d0B Q q a b : ℝ} {YB : ℝ × ℝ}
    (hε : ε ≠ 0) (hOut : Uout ≠ 0) (hU : Uout + w ≠ 0)
    (hB : B = 1 - s + ε ^ 2 * Q)
    (hInv : 1 / Uout = 1 - ε * q + ε ^ 2 * a)
    (hD : d0B = ε ^ 2 * q + ε ^ 3 * b) :
    outgoingTimeCoeff ε B (Uout + w) d0B (ε ^ 2 * YB.1, ε ^ 2 * YB.2) =
      s + ε ^ 2 * (a + b - Q - planarNormSq YB / 4) -
        w / (Uout * (Uout + w)) := by
  have hD' : d0B / ε = ε * q + ε ^ 2 * b := by
    apply (div_eq_iff hε).2
    rw [hD]
    ring
  rw [outgoing_time_coeff_sub _ hOut hU]
  unfold outgoingTimeCoeff graphTilt planarNormSq
  rw [hB, hInv, hD']
  field_simp
  ring

/-- The graph transport is the fast derivative divided by `ε` plus a correction
with normalized graph speed and angular slopes. -/
theorem outgoing_transport_decomposition {ε d1 D : ℝ} (YB Yw : ℝ × ℝ) (hε : ε ≠ 0) :
    (1 + ε * d1) * (D / ε -
      planarDot (ε ^ 2 * YB.1, ε ^ 2 * YB.2) Yw / (2 * ε ^ 2)) =
      D / ε + (d1 * D - (1 + ε * d1) * planarDot YB Yw / 2) := by
  unfold planarDot
  field_simp
  ring

/-- Small velocity deviations give positive denominators and the time-matrix
bounds used on the outgoing interval. -/
theorem outgoing_time_matrix_bounds {ε s a Uout w dB : ℝ}
    (hs : 0 < s) (hOut : 3 / 4 ≤ Uout) (hw : |w| ≤ 1 / 4)
    (hws : |w| ≤ s / 8) (ha : |ε ^ 2 * a| ≤ s / 3)
    (hdB : |dB - 1| ≤ 1 / 2) :
    1 / 2 ≤ Uout + w ∧
      s / 3 ≤ s + ε ^ 2 * a - w / (Uout * (Uout + w)) ∧
      s + ε ^ 2 * a - w / (Uout * (Uout + w)) ≤ 3 * s ∧
      1 / 2 ≤ dB ∧ dB ≤ 2 := by
  have hU : 1 / 2 ≤ Uout + w := by linarith only [hOut, (abs_le.mp hw).1]
  have hden : 3 / 8 ≤ Uout * (Uout + w) := by
    calc
      3 / 8 = (3 / 4 : ℝ) * (1 / 2) := by norm_num
      _ ≤ Uout * (Uout + w) :=
        mul_le_mul hOut hU (by norm_num) (by linarith only [hOut])
  have hpos : 0 < Uout * (Uout + w) := by linarith only [hden]
  have hpert : |w / (Uout * (Uout + w))| ≤ s / 3 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |w| ≤ s / 8 := hws
      _ = s / 3 * (3 / 8) := by ring
      _ ≤ s / 3 * (Uout * (Uout + w)) :=
        mul_le_mul_of_nonneg_left hden (by linarith only [hs])
  exact ⟨hU, by linarith only [(abs_le.mp ha).1, (abs_le.mp hpert).2],
    by linarith only [hs, (abs_le.mp ha).2, (abs_le.mp hpert).1],
    by linarith only [(abs_le.mp hdB).1], by linarith only [(abs_le.mp hdB).2]⟩

/-- On the same positive velocity branch, the correction to the reaction
coefficient is bounded linearly by the velocity difference. -/
theorem abs_outgoing_reaction_sub_le {ε dB y2B Uout w Rκout : ℝ}
    (hOut : 3 / 4 ≤ Uout) (hw : |w| ≤ 1 / 4) :
    |outgoingReaction ε dB y2B Uout (Uout + w) Rκout -
        outgoingReaction ε dB y2B Uout Uout Rκout| ≤ 4 * |dB * Rκout| * |w| := by
  have hU : 1 / 2 ≤ Uout + w := by linarith only [hOut, (abs_le.mp hw).1]
  have hden : 1 / 4 ≤ Uout ^ 2 * (Uout + w) := by
    calc
      1 / 4 ≤ (3 / 4 : ℝ) ^ 2 * (1 / 2) := by norm_num
      _ ≤ Uout ^ 2 * (Uout + w) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hOut 2) hU
          (by norm_num) (sq_nonneg Uout)
  have hpos : 0 < Uout ^ 2 * (Uout + w) := by linarith only [hden]
  rw [outgoing_reaction_sub (by linarith only [hOut]) (by linarith only [hU]),
    add_sub_cancel_left, abs_mul, abs_div, abs_neg, abs_of_pos hpos]
  have hm : |dB * Rκout| / (Uout ^ 2 * (Uout + w)) ≤ 4 * |dB * Rκout| := by
    rw [div_le_iff₀ hpos]
    calc
      |dB * Rκout| = (4 * |dB * Rκout|) * (1 / 4) := by ring
      _ ≤ (4 * |dB * Rκout|) * (Uout ^ 2 * (Uout + w)) :=
        mul_le_mul_of_nonneg_left hden (mul_nonneg (by norm_num) (abs_nonneg _))
  rw [mul_comm (4 * |dB * Rκout|)]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

end NLW

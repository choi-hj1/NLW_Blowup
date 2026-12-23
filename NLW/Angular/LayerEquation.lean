module

public import NLW.Angular.GraphIdentity
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact layer equation on the moving graph

Subtract the flat equations at the same graph point, before any asymptotic expansion.
-/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_layer_trace {F : ℝ × E → ℝ} {b : ℝ → ℝ} {r β : ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (b r, x)) (hb : HasDerivAt b β r) :
    HasDerivAt (fun t => F (b t, x)) (β * fderiv ℝ F (b r, x) (1, 0)) r := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk hb (hasDerivAt_const r x))
  have hv : ((β, 0) : ℝ × E) = β • ((1, 0) : ℝ × E) := by simp
  rwa [hv, map_smul, smul_eq_mul] at hd

/-- For the scaled velocity difference, the chain rule gives
`Rκ - Rinκ = uᵣ / dB` along a moving section with `Bᵣ = -ε² dB`. -/
theorem layer_radial_velocity_difference {R Rin : ℝ × E → ℝ} {b : ℝ → ℝ}
    {r ε dB : ℝ} {x : E} (hb : HasDerivAt b (-(ε ^ 2) * dB) r)
    (hR : DifferentiableAt ℝ R (b r, x)) (hRin : DifferentiableAt ℝ Rin (b r, x))
    (hε : ε ≠ 0) (hdB : dB ≠ 0) :
    fderiv ℝ R (b r, x) (1, 0) - fderiv ℝ Rin (b r, x) (1, 0) =
      deriv (fun t => (Rin (b t, x) - R (b t, x)) / ε ^ 2) r / dB := by
  have hd : HasDerivAt (fun t => (Rin (b t, x) - R (b t, x)) / ε ^ 2)
      ((-(ε ^ 2) * dB * fderiv ℝ Rin (b r, x) (1, 0) -
        -(ε ^ 2) * dB * fderiv ℝ R (b r, x) (1, 0)) / ε ^ 2) r :=
    (HasDerivAt.sub (hasDerivAt_layer_trace hRin hb)
      (hasDerivAt_layer_trace hR hb)).div_const (ε ^ 2)
  rw [hd.deriv]
  field_simp
  ring

/-- The scaled potential difference has radial derivative `dB * u / 2`. -/
theorem hasDerivAt_layer_potential_difference {G Gin : ℝ × E → ℝ} {b : ℝ → ℝ}
    {r ε dB : ℝ} {x : E} (hb : HasDerivAt b (-(ε ^ 2) * dB) r)
    (hG : DifferentiableAt ℝ G (b r, x)) (hGin : DifferentiableAt ℝ Gin (b r, x))
    (hε : ε ≠ 0) :
    HasDerivAt (fun t => (G (b t, x) - Gin (b t, x)) / ε ^ 4)
      (dB * ((2 * fderiv ℝ Gin (b r, x) (1, 0) -
        2 * fderiv ℝ G (b r, x) (1, 0)) / ε ^ 2) / 2) r := by
  convert ((HasDerivAt.sub (hasDerivAt_layer_trace hG hb)
    (hasDerivAt_layer_trace hGin hb)).div_const (ε ^ 4)) using 1
  field_simp
  ring

/-- The common graph terms cancel in the two tilts, leaving the exact reciprocal
difference for `U = Uin - ε² u`. -/
theorem graph_tilt_layer_difference {ε B U Uin u d0B : ℝ} {yB : ℝ × ℝ}
    (hU : U ≠ 0) (hUin : Uin ≠ 0) (hu : Uin - U = ε ^ 2 * u) :
    graphTilt ε B U d0B yB - graphTilt ε B Uin d0B yB =
      -(ε ^ 2) * u / (Uin * U) := by
  calc
    _ = Uin⁻¹ - U⁻¹ := by
      unfold graphTilt
      simp only [one_div]
      ring
    _ = _ := by rw [inv_sub_inv hUin hU, ← neg_sub Uin U, hu, neg_mul]

private theorem layer_fderiv_div_sub {f g : E → ℝ} {x : E} (z : E) {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hc : c ≠ 0) :
    fderiv ℝ f x z - fderiv ℝ g x z =
      c * fderiv ℝ (fun y => (f y - g y) / c) x z := by
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (c := fun y => f y - g y) (hf.sub hg), fderiv_fun_sub hf hg]
  change _ = c * (c⁻¹ * (fderiv ℝ f x z - fderiv ℝ g x z))
  field_simp

private theorem layer_graphSecond_div_sub {f g : E → ℝ} {x : E} (z : E) {c : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hc : c ≠ 0) :
    graphSecond f x z - graphSecond g x z =
      c * graphSecond (fun y => (f y - g y) / c) x z := by
  have htrace : (fun y => fderiv ℝ (fun w => (f w - g w) / c) y z) =
      fun y => (fderiv ℝ f y z - fderiv ℝ g y z) / c := by
    funext y
    exact (eq_div_iff hc).2
      (by rw [mul_comm, ← layer_fderiv_div_sub z
        (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) hc])
  have hdiff {k : E → ℝ} (hk : ContDiff ℝ 2 k) :
      DifferentiableAt ℝ (fun y => fderiv ℝ k y z) x :=
    (hk.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
      (differentiableAt_const z)
  unfold graphSecond
  rw [htrace]
  exact layer_fderiv_div_sub z (hdiff hf) (hdiff hg) hc

/-- The layer equation (4.10), written with both flat graph residuals. If the corrected profile
solves the flat equation at the graph point, its residual vanishes and the inward residual has
prefactor `dB / ε²`. All tangential derivatives are taken with the section parameter `r` fixed.
-/
theorem flat_graph_layer_equation {G Gin R Rin : ℝ × E → ℝ} {B : ℝ → E → ℝ}
    (hG : ContDiff ℝ 2 G) (hGin : ContDiff ℝ 2 Gin)
    (hR : ContDiff ℝ 1 R) (hRin : ContDiff ℝ 1 Rin)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGinRin : ∀ p, Rin p = 2 * fderiv ℝ Gin p (1, 0))
    {ε r dB : ℝ} (L : ℝ) (x D0 Y1 Y2 : E)
    (hB : ContDiff ℝ 2 (B r))
    (hBr : HasDerivAt (fun t => B t x) (-(ε ^ 2) * dB) r)
    (hε : ε ≠ 0) (hdB : dB ≠ 0) (hU : R (B r x, x) ≠ 0)
    (hUin : Rin (B r x, x) ≠ 0) :
    let P := fun y => (B r y, y)
    let U := R ∘ P
    let Uin := Rin ∘ P
    let u := fun y => (Uin y - U y) / ε ^ 2
    let h := fun y => (G (P y) - Gin (P y)) / ε ^ 4
    let ur := deriv (fun t => (Rin (B t x, x) - R (B t x, x)) / ε ^ 2) r
    let yB := (fderiv ℝ (B r) x Y1, fderiv ℝ (B r) x Y2)
    let y2B := graphSecond (B r) x Y1 + graphSecond (B r) x Y2
    let Ein := graphTilt ε (B r x) (Uin x) (fderiv ℝ (B r) x D0) yB
    let A := -Ein / ε ^ 2 + u x / (Uin x * U x)
    let V := fderiv ℝ u x D0 / ε -
      planarDot yB (fderiv ℝ u x Y1, fderiv ℝ u x Y2) / (2 * ε ^ 2)
    let c := dB * (-y2B / (4 * ε ^ 2) +
      fderiv ℝ Rin (P x) (1, 0) / (Uin x * U x))
    let residual := fun (F S : ℝ × E → ℝ) =>
      flatGraphResidual ε (B r x) (S (P x)) (fderiv ℝ S (P x) (1, 0)) L
        (fderiv ℝ S (P x) (0, D0))
        (graphSecond F (P x) (0, Y1) + graphSecond F (P x) (0, Y2))
    A * ur + dB * V - dB / 2 * (graphSecond h x Y1 + graphSecond h x Y2) + c * u x =
      dB / ε ^ 2 * residual Gin Rin - dB / ε ^ 2 * residual G R := by
  intro P U Uin u h ur yB y2B Ein A V c residual
  have hP : ContDiff ℝ 2 P := hB.prodMk contDiff_id
  have hUd : DifferentiableAt ℝ U x :=
    (hR.comp (hP.of_le (by simp))).differentiable (by simp) x
  have hUind : DifferentiableAt ℝ Uin x :=
    (hRin.comp (hP.of_le (by simp))).differentiable (by simp) x
  have hu : Uin x - U x = ε ^ 2 * u x :=
    ((eq_div_iff (pow_ne_zero 2 hε)).1 (rfl : u x = _)).symm.trans (mul_comm _ _)
  have hdu (z : E) : fderiv ℝ Uin x z - fderiv ℝ U x z = ε ^ 2 * fderiv ℝ u x z :=
    layer_fderiv_div_sub z hUind hUd (pow_ne_zero 2 hε)
  have hdh (z : E) : graphSecond (G ∘ P) x z - graphSecond (Gin ∘ P) x z =
      ε ^ 4 * graphSecond h x z :=
    layer_graphSecond_div_sub z (hG.comp hP) (hGin.comp hP) (pow_ne_zero 4 hε)
  have hrad : fderiv ℝ R (P x) (1, 0) - fderiv ℝ Rin (P x) (1, 0) = ur / dB :=
    layer_radial_velocity_difference hBr (hR.differentiable (by simp) _)
      (hRin.differentiable (by simp) _) hε hdB
  let Et := graphTilt ε (B r x) (U x) (fderiv ℝ (B r) x D0) yB
  have htilt : Et - Ein = -(ε ^ 2) * u x / (Uin x * U x) :=
    graph_tilt_layer_difference hU hUin hu
  have hsub := congrArg₂ (· - ·)
    (flat_graph_identity hGin hRin hB hGinRin ε L hε x D0 Y1 Y2)
    (flat_graph_identity hG hR hB hGR ε L hε x D0 Y1 Y2)
  change residual Gin Rin - residual G R =
    (Ein * fderiv ℝ Rin (P x) (1, 0) + fderiv ℝ Uin x D0 / ε + 2 * L +
      (graphSecond (Gin ∘ P) x Y1 + graphSecond (Gin ∘ P) x Y2) / (2 * ε ^ 2) -
      Uin x * y2B / (4 * ε ^ 2) -
      planarDot yB (fderiv ℝ Uin x Y1, fderiv ℝ Uin x Y2) / (2 * ε ^ 2)) -
    (Et * fderiv ℝ R (P x) (1, 0) + fderiv ℝ U x D0 / ε + 2 * L +
      (graphSecond (G ∘ P) x Y1 + graphSecond (G ∘ P) x Y2) / (2 * ε ^ 2) -
      U x * y2B / (4 * ε ^ 2) -
      planarDot yB (fderiv ℝ U x Y1, fderiv ℝ U x Y2) / (2 * ε ^ 2)) at hsub
  rw [← mul_sub, hsub]
  have hin (z : E) := eq_add_of_sub_eq (hdu z)
  have hg (z : E) := eq_add_of_sub_eq (hdh z)
  change ((-Ein / ε ^ 2 + u x / (Uin x * U x)) * ur + dB *
      (fderiv ℝ u x D0 / ε -
        planarDot yB (fderiv ℝ u x Y1, fderiv ℝ u x Y2) / (2 * ε ^ 2)) -
      dB / 2 * (graphSecond h x Y1 + graphSecond h x Y2) +
      dB * (-y2B / (4 * ε ^ 2) + fderiv ℝ Rin (P x) (1, 0) / (Uin x * U x)) * u x) = _
  rw [eq_add_of_sub_eq htilt, eq_add_of_sub_eq hrad, hin D0, hin Y1, hin Y2, hg Y1, hg Y2,
    eq_add_of_sub_eq hu]
  simp only [planarDot]
  field_simp
  ring

/-- On the branch where the scaled decrement is smaller than the positive
inward velocity, both velocities are positive. -/
theorem layer_velocities_pos {ε U Uin u : ℝ}
    (hu : Uin - U = ε ^ 2 * u) (hUin : 0 < Uin) (hsmall : ε ^ 2 * u < Uin) :
    0 < Uin ∧ 0 < U := by
  refine ⟨hUin, ?_⟩
  rw [← hu] at hsmall
  simpa only [sub_sub_cancel] using sub_pos.mpr hsmall

/-- With fast direction `D0` and angular directions `(Ki, ε • Si)`, the
transport `dB * V` is the leading fast derivative divided by `ε`, a fast
correction, and `ε` times a slow derivative. The coefficients are the
normalized graph speed and slopes at the section. -/
theorem layer_transport_decomposition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B u : E × F → ℝ) (x : E × F) (D0 K1 K2 : E) (S1 S2 : F)
    {ε : ℝ} (dB : ℝ) (hε : ε ≠ 0) :
    let Y1 := (K1, ε • S1)
    let Y2 := (K2, ε • S2)
    let q1 := dB * fderiv ℝ B x Y1 / (2 * ε ^ 2)
    let q2 := dB * fderiv ℝ B x Y2 / (2 * ε ^ 2)
    dB * (fderiv ℝ u x (D0, 0) / ε -
        planarDot (fderiv ℝ B x Y1, fderiv ℝ B x Y2)
          (fderiv ℝ u x Y1, fderiv ℝ u x Y2) / (2 * ε ^ 2)) =
      fderiv ℝ u x (D0, 0) / ε +
        ((dB - 1) / ε * fderiv ℝ u x (D0, 0) -
          q1 * fderiv ℝ u x (K1, 0) - q2 * fderiv ℝ u x (K2, 0)) +
        ε * (-q1 * fderiv ℝ u x (0, S1) - q2 * fderiv ℝ u x (0, S2)) := by
  intro Y1 Y2 q1 q2
  have hsplit (K : E) (S : F) :
      fderiv ℝ u x (K, ε • S) =
        fderiv ℝ u x (K, 0) + ε * fderiv ℝ u x (0, S) := by
    rw [show (K, ε • S) = (K, 0) + ε • ((0, S) : E × F) by simp,
      map_add, map_smul, smul_eq_mul]
  change dB * (fderiv ℝ u x (D0, 0) / ε -
      planarDot (fderiv ℝ B x Y1, fderiv ℝ B x Y2)
        (fderiv ℝ u x (K1, ε • S1), fderiv ℝ u x (K2, ε • S2)) / (2 * ε ^ 2)) = _
  rw [hsplit K1 S1, hsplit K2 S2]
  dsimp only [q1, q2, planarDot]
  field_simp
  ring

end NLW

module

public import NLW.Angular.GraphIdentity
public import NLW.Angular.SlowSecond

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averaging the pointwise graph identity over the angular variables -/

public section

namespace NLW

private theorem angularMean_div_const (f : ℝ × ℝ → ℝ) (a : ℝ) :
    angularMean (fun θ => f θ / a) = angularMean f / a := by
  simpa only [div_eq_mul_inv, mul_comm _ a⁻¹] using angularMean_const_mul a⁻¹ f

private theorem contDiff_graph_flux {U B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hU : ContDiff ℝ 1 U) (hB : ContDiff ℝ 2 B) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContDiff ℝ 1 (fun y => U y * fderiv ℝ B y z) :=
  hU.mul ((hB.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)

private theorem angularMean_fderiv_graph_flux_eq {U B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hU : ContDiff ℝ 1 U) (hB : ContDiff ℝ 2 B)
    (hU₁ : Function.Periodic U ((2 * Real.pi, 0), 0))
    (hU₂ : Function.Periodic U ((0, 2 * Real.pi), 0))
    (hB₁ : Function.Periodic B ((2 * Real.pi, 0), 0))
    (hB₂ : Function.Periodic B ((0, 2 * Real.pi), 0))
    (ε : ℝ) (x v w : ℝ × ℝ) :
    let Y := (v, ε • w)
    let V := fun y => U y * fderiv ℝ B y Y
    angularMean (fun θ => fderiv ℝ V (θ, x) Y) =
      ε * fderiv ℝ (fun y => angularMean (fun θ => V (θ, y))) x w := by
  intro Y V
  have hV₁ : Function.Periodic V ((2 * Real.pi, 0), 0) := hU₁.mul (periodic_fderiv_apply hB₁ Y)
  have hV₂ : Function.Periodic V ((0, 2 * Real.pi), 0) := hU₂.mul (periodic_fderiv_apply hB₂ Y)
  rw [angularMean_fderiv_eq_fderiv_angularMean (contDiff_graph_flux hU hB Y)
    (fun a b y => by simpa only [Prod.mk_add_mk, add_zero] using hV₁ ((a, b), y))
    (fun a b y => by simpa only [Prod.mk_add_mk, add_zero] using hV₂ ((a, b), y))
    x v (ε • w), map_smul, smul_eq_mul]

/-- The angular mean of the right-hand side of the divergence form of the flat
graph identity. Fast derivatives disappear, the second derivative of the graph
trace leaves the slow second derivatives, and the flux leaves the slow divergence. -/
theorem angularMean_flat_graph_identity_div_rhs
    {P U H B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hP : Continuous P) (hU : ContDiff ℝ 1 U) (hH : ContDiff ℝ 2 H) (hB : ContDiff ℝ 2 B)
    (hU₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), U ((a + 2 * Real.pi, b), y) = U ((a, b), y))
    (hU₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), U ((a, b + 2 * Real.pi), y) = U ((a, b), y))
    (hH₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), H ((a + 2 * Real.pi, b), y) = H ((a, b), y))
    (hH₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), H ((a, b + 2 * Real.pi), y) = H ((a, b), y))
    (hB₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), B ((a + 2 * Real.pi, b), y) = B ((a, b), y))
    (hB₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), B ((a, b + 2 * Real.pi), y) = B ((a, b), y))
    (ε L : ℝ) (hε : ε ≠ 0) (x v₀ v₁ v₂ w₁ w₂ : ℝ × ℝ) :
    let Y₁ := (v₁, ε • w₁)
    let Y₂ := (v₂, ε • w₂)
    let V₁ := fun y => U y * fderiv ℝ B y Y₁
    let V₂ := fun y => U y * fderiv ℝ B y Y₂
    angularMean (fun θ =>
      P (θ, x) + fderiv ℝ U (θ, x) (v₀, 0) / ε + 2 * L +
        (graphSecond H (θ, x) Y₁ + graphSecond H (θ, x) Y₂) / (2 * ε ^ 2) +
        U (θ, x) * (graphSecond B (θ, x) Y₁ + graphSecond B (θ, x) Y₂) / (4 * ε ^ 2) -
        (fderiv ℝ V₁ (θ, x) Y₁ + fderiv ℝ V₂ (θ, x) Y₂) / (2 * ε ^ 2)) =
      angularMean (fun θ => P (θ, x)) + 2 * L +
        angularMean (fun θ => U (θ, x) * (graphSecond B (θ, x) Y₁ + graphSecond B (θ, x) Y₂)) /
          (4 * ε ^ 2) +
        (graphSecond (fun y => angularMean (fun θ => H (θ, y))) x w₁ +
          graphSecond (fun y => angularMean (fun θ => H (θ, y))) x w₂) / 2 -
        (fderiv ℝ (fun y => angularMean (fun θ => V₁ (θ, y))) x w₁ +
          fderiv ℝ (fun y => angularMean (fun θ => V₂ (θ, y))) x w₂) / (2 * ε) := by
  intro Y₁ Y₂ V₁ V₂
  have hperiod₁ {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
      (h : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a + 2 * Real.pi, b), y) = f ((a, b), y)) :
      Function.Periodic f ((2 * Real.pi, 0), 0) := by
    rintro ⟨⟨a, b⟩, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using h a b y
  have hperiod₂ {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
      (h : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a, b + 2 * Real.pi), y) = f ((a, b), y)) :
      Function.Periodic f ((0, 2 * Real.pi), 0) := by
    rintro ⟨⟨a, b⟩, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using h a b y
  have hdir {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
      (z : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (fun θ => fderiv ℝ f (θ, x) z) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hsecond {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
      (z : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (fun θ => graphSecond f (θ, x) z) :=
    hdir ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const) z
  have hslice : Continuous (fun θ : ℝ × ℝ => (θ, x)) := continuous_id.prodMk continuous_const
  have hPθ : Continuous (fun θ => P (θ, x)) := hP.comp hslice
  have htime := hdir hU (v₀, 0)
  have hHsum := (hsecond hH Y₁).add (hsecond hH Y₂)
  have hBsum := (hU.continuous.comp hslice).mul
    ((hsecond hB Y₁).add (hsecond hB Y₂))
  have hV₁ : Continuous (fun θ => fderiv ℝ V₁ (θ, x) Y₁) := hdir (contDiff_graph_flux hU hB Y₁) Y₁
  have hV₂ : Continuous (fun θ => fderiv ℝ V₂ (θ, x) Y₂) := hdir (contDiff_graph_flux hU hB Y₂) Y₂
  have h₀ : angularMean (fun θ => fderiv ℝ U (θ, x) (v₀, 0)) = 0 := by
    rw [angularMean_fderiv_eq_fderiv_angularMean hU hU₁ hU₂ x v₀ 0, map_zero]
  have hflux₁ := angularMean_fderiv_graph_flux_eq hU hB (hperiod₁ hU₁) (hperiod₂ hU₂)
    (hperiod₁ hB₁) (hperiod₂ hB₂) ε x v₁ w₁
  have hflux₂ := angularMean_fderiv_graph_flux_eq hU hB (hperiod₁ hU₁) (hperiod₂ hU₂)
    (hperiod₁ hB₁) (hperiod₂ hB₂) ε x v₂ w₂
  have hp₀ := hPθ.add (htime.div_const ε)
  have hp₁ := hp₀.add (continuous_const (y := 2 * L))
  have hp₂ := hp₁.add (hHsum.div_const (2 * ε ^ 2))
  have hp₃ := hp₂.add (hBsum.div_const (4 * ε ^ 2))
  have hmean₄ := angularMean_sub hp₃ ((hV₁.add hV₂).div_const (2 * ε ^ 2))
  have hmean₃ := angularMean_add hp₂ (hBsum.div_const (4 * ε ^ 2))
  have hmean₂ := angularMean_add hp₁ (hHsum.div_const (2 * ε ^ 2))
  have hmean₁ := angularMean_add hp₀ (continuous_const (y := 2 * L))
  have hmean₀ := angularMean_add hPθ (htime.div_const ε)
  have hadd (f g : ℝ × ℝ → ℝ) : f + g = fun θ => f θ + g θ := rfl
  have hmul (f g : ℝ × ℝ → ℝ) : f * g = fun θ => f θ * g θ := rfl
  simp only [hadd, hmul, Function.comp_apply] at hmean₄ hmean₃ hmean₂ hmean₁ hmean₀
  rw [hmean₄, hmean₃, hmean₂, hmean₁, hmean₀]
  simp only [angularMean_const, angularMean_div_const, h₀, zero_div, add_zero,
    angularMean_add (hsecond hH Y₁) (hsecond hH Y₂), angularMean_add hV₁ hV₂]
  rw [show angularMean (fun θ => graphSecond H (θ, x) Y₁) = _ from
        angularMean_graphSecond_eq hH hH₁ hH₂ x v₁ w₁ ε,
      show angularMean (fun θ => graphSecond H (θ, x) Y₂) = _ from
        angularMean_graphSecond_eq hH hH₁ hH₂ x v₂ w₂ ε,
      show angularMean (fun θ => fderiv ℝ V₁ (θ, x) Y₁) = _ from hflux₁,
      show angularMean (fun θ => fderiv ℝ V₂ (θ, x) Y₂) = _ from hflux₂]
  field_simp [hε]
  ring

end NLW

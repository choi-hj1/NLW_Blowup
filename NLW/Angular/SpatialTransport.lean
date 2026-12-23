module

public import NLW.Angular.DampedTransport

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Damped transport with constant spatial velocity -/

public section

open scoped ContDiff
open MeasureTheory

namespace NLW

/-- The solution with zero initial data obtained by integrating the source along the
backward characteristic of velocity `v`. -/
@[expose] noncomputable def dampedTransport (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  dampedIntegral b κ₀ (fun t => f (t, p.2 - (p.1 - t) • v)) p.1

/-- Damped transport vanishes on the initial time slice. -/
@[simp] theorem dampedTransport_initial (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ℝ × (ℝ × ℝ) → ℝ) (y : ℝ × ℝ) :
    dampedTransport b κ₀ v f (κ₀, y) = 0 :=
  dampedIntegral_self _ _ _

/-- Damped transport preserves joint time and space regularity, including smoothness. -/
theorem contDiff_dampedTransport (b κ₀ : ℝ) (v : ℝ × ℝ)
    {n : ℕ∞} {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (dampedTransport b κ₀ v f) := by
  let F (p : ℝ × (ℝ × ℝ)) (s : ℝ) : ℝ :=
    Real.exp (-b * (p.1 - (κ₀ + (p.1 - κ₀) * s))) *
      f (κ₀ + (p.1 - κ₀) * s, p.2 - (p.1 - (κ₀ + (p.1 - κ₀) * s)) • v)
  have hF : ContDiff ℝ n (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    fun_prop
  have hInt : ContDiff ℝ n (fun p => ∫ s in (0 : ℝ)..1, F p s) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hF.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
      (measure_Ioc_lt_top (μ := volume)).ne
  have hEq : dampedTransport b κ₀ v f =
      fun p => (p.1 - κ₀) • ∫ s in (0 : ℝ)..1, F p s := by
    funext p
    unfold dampedTransport dampedIntegral
    simpa only [F, mul_zero, add_zero, mul_one, add_sub_cancel] using
      (intervalIntegral.smul_integral_comp_add_mul
        (a := 0) (b := 1)
        (fun t => Real.exp (-b * (p.1 - t)) * f (t, p.2 - (p.1 - t) • v))
        (p.1 - κ₀) κ₀).symm
  rw [hEq]
  exact (contDiff_fst.sub contDiff_const).smul hInt

/-- Moving along a characteristic changes the upper endpoint of the scalar integral while
leaving its source as a function of the integration time unchanged. -/
theorem dampedTransport_characteristic (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) (s : ℝ) :
    dampedTransport b κ₀ v f (s, p.2 + (s - p.1) • v) =
      dampedIntegral b κ₀ (fun t => f (t, p.2 - (p.1 - t) • v)) s := by
  unfold dampedTransport
  congr 1
  funext t
  change f (t, p.2 + (s - p.1) • v - (s - t) • v) = f (t, p.2 - (p.1 - t) • v)
  rw [add_sub_assoc, ← sub_smul, show s - p.1 - (s - t) = -(p.1 - t) by ring,
    neg_smul, ← sub_eq_add_neg]

/-- Along the characteristic through `p`, the time derivative is the source minus damping. -/
theorem hasDerivAt_dampedTransport_characteristic (b κ₀ : ℝ) (v : ℝ × ℝ)
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : Continuous f) (p : ℝ × (ℝ × ℝ)) :
    HasDerivAt (fun s => dampedTransport b κ₀ v f (s, p.2 + (s - p.1) • v))
      (f p - b * dampedTransport b κ₀ v f p) p.1 := by
  have hg : Continuous (fun t => f (t, p.2 - (p.1 - t) • v)) := by fun_prop
  simp only [dampedTransport_characteristic]
  simpa only [sub_self, zero_smul, sub_zero, Prod.mk.eta, dampedTransport] using
    hasDerivAt_dampedIntegral b κ₀ hg p.1

/-- The Fréchet derivative in the direction `(1, v)` satisfies the damped transport equation. -/
theorem fderiv_dampedTransport (b κ₀ : ℝ) (v : ℝ × ℝ)
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (dampedTransport b κ₀ v f) p (1, v) =
      f p - b * dampedTransport b κ₀ v f p := by
  have hp : (p.1, p.2 + (p.1 - p.1) • v) = p := by
    simp only [sub_self, zero_smul, add_zero, Prod.mk.eta]
  have hcurve : HasDerivAt (fun s => (s, p.2 + (s - p.1) • v)) (1, v) p.1 := by
    simpa only [one_smul] using
      (hasDerivAt_id' p.1).prodMk
        ((((hasDerivAt_id' p.1).sub_const p.1).smul_const v).const_add p.2)
  have hdiff := (contDiff_dampedTransport b κ₀ v (n := 1) hf).differentiable one_ne_zero
  have hcomp := (hdiff p).hasFDerivAt.comp_hasDerivAt_of_eq p.1 hcurve hp.symm
  exact hcomp.unique (hasDerivAt_dampedTransport_characteristic b κ₀ v hf.continuous p)

/-- Positive damping bounds the absolute value uniformly on a forward time slab whenever
the source has a uniform bound there. -/
theorem abs_dampedTransport_le {b κ₀ κ₁ M : ℝ} (v : ℝ × ℝ)
    {f : ℝ × (ℝ × ℝ) → ℝ} (hb : 0 < b)
    (hf : ∀ t ∈ Set.Icc κ₀ κ₁, ∀ y, |f (t, y)| ≤ M)
    (p : ℝ × (ℝ × ℝ)) (hp : p.1 ∈ Set.Icc κ₀ κ₁) :
    |dampedTransport b κ₀ v f p| ≤ M / b :=
  abs_dampedIntegral_le hb hp.1 (fun t ht => hf t ⟨ht.1, ht.2.trans hp.2⟩ _)

end NLW

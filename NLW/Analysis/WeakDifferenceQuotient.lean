module

public import NLW.Acoustic.AcousticCylinderAction
public import Mathlib.MeasureTheory.Function.L2Space

import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Weak angular derivatives from bounded difference quotients

A weak cluster point of the difference quotients inherits their norm bound.
The inverse translation moves each quotient onto the test function and gives
the sign in the integration-by-parts identity.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped InnerProductSpace Topology

private theorem exists_weak_deriv_of_isometric_difference_quotient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ℝ → H →ₗᵢ[ℝ] H)
    (hzero : ∀ u, T 0 u = u) (hinv : ∀ t u, T t (T (-t) u) = u)
    {f : H} {M : ℝ} (hM : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (T t f - f)‖ ≤ M) :
    ∃ g : H, ‖g‖ ≤ M ∧ ∀ φ dφ : H,
      HasDerivAt (fun t : ℝ ↦ T t φ) dφ 0 → ⟪φ, g⟫_ℝ = -⟪dφ, f⟫_ℝ := by
  obtain ⟨l, g, hl, hle, hgn, hg⟩ := exists_weak_limit_of_eventually_norm_le hM
  have : l.NeBot := hl
  refine ⟨g, hgn, fun φ dφ hd ↦ ?_⟩
  have hreverse : HasDerivAt (fun t : ℝ ↦ T (-t) φ) (-dφ) 0 := by
    simpa only [Function.comp_def, neg_one_smul] using
      hd.scomp_of_eq 0 (hasDerivAt_neg' (0 : ℝ)) (by rw [neg_zero])
  have hquot : Tendsto (fun t : ℝ ↦ t⁻¹ • (T (-t) φ - φ)) l (𝓝 (-dφ)) := by
    apply Tendsto.mono_left _ hle
    simpa only [zero_add, neg_zero, hzero φ] using hreverse.tendsto_slope_zero
  have hpair : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (T (-t) φ - φ), f⟫_ℝ)
      l (𝓝 ⟪-dφ, f⟫_ℝ) :=
    hquot.inner tendsto_const_nhds
  have hshift (t : ℝ) : ⟪T (-t) φ, f⟫_ℝ = ⟪φ, T t f⟫_ℝ := by
    calc
      ⟪T (-t) φ, f⟫_ℝ = ⟪T t (T (-t) φ), T t f⟫_ℝ :=
        ((T t).inner_map_map _ _).symm
      _ = ⟪φ, T t f⟫_ℝ := by rw [hinv]
  have hlimit : Tendsto (fun t : ℝ ↦ ⟪φ, t⁻¹ • (T t f - f)⟫_ℝ)
      l (𝓝 ⟪-dφ, f⟫_ℝ) :=
    hpair.congr fun t ↦ by
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        inner_sub_right, hshift]
  simpa only [inner_neg_left] using
    tendsto_nhds_unique (tendsto_weakSpace_iff_inner.mp hg φ) hlimit

section Product

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
  [AddCommGroup G] [MeasurableAdd G]
variable (μ : Measure X) (ν : Measure G) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]

/-- Translation in the periodic factor preserves the product measure. -/
theorem measurePreserving_periodicL2Shift (a : G) :
    MeasurePreserving (fun z : X × G ↦ (z.1, z.2 + a)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right ν a)

/-- Pullback by a translation of the periodic factor of a product measure. -/
@[expose] noncomputable def periodicL2Translate (a : G) :
    Lp ℝ 2 (μ.prod ν) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_periodicL2Shift μ ν a)

private theorem periodicL2Translate_zero (u : Lp ℝ 2 (μ.prod ν)) :
    periodicL2Translate μ ν 0 u = u := by
  change Lp.compMeasurePreserving (fun z : X × G ↦ (z.1, z.2 + 0))
    (measurePreserving_periodicL2Shift μ ν 0) u = u
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    (measurePreserving_periodicL2Shift μ ν 0)] with z hz
  exact hz.trans (congrArg (fun w : X × G ↦ u w) (Prod.ext rfl (add_zero z.2)))

private theorem periodicL2Translate_add_neg (a : G) (u : Lp ℝ 2 (μ.prod ν)) :
    periodicL2Translate μ ν a (periodicL2Translate μ ν (-a) u) = u := by
  change Lp.compMeasurePreserving (fun z : X × G ↦ (z.1, z.2 + a))
    (measurePreserving_periodicL2Shift μ ν a)
    (Lp.compMeasurePreserving (fun z : X × G ↦ (z.1, z.2 + -a))
      (measurePreserving_periodicL2Shift μ ν (-a)) u) = u
  rw [← Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_periodicL2Shift μ ν (-a)) (measurePreserving_periodicL2Shift μ ν a)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    ((measurePreserving_periodicL2Shift μ ν (-a)).comp
      (measurePreserving_periodicL2Shift μ ν a))] with z hz
  exact hz.trans (congrArg (fun w : X × G ↦ u w)
    (Prod.ext rfl (add_neg_cancel_right z.2 a)))

/-- The weak derivative step for periodic translations, used for Theorem 3(i). A local uniform bound
on the difference quotients gives a weak derivative with the same bound, tested against every
norm-differentiable test orbit. -/
theorem exists_weak_periodic_deriv_of_norm_difference_quotient_le
    (direction : ℝ →+ G) {f : Lp ℝ 2 (μ.prod ν)} {M : ℝ}
    (hM : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ • (periodicL2Translate μ ν (direction t) f - f)‖ ≤ M) :
    ∃ g : Lp ℝ 2 (μ.prod ν), ‖g‖ ≤ M ∧
      ∀ φ dφ : Lp ℝ 2 (μ.prod ν),
        HasDerivAt (fun t : ℝ ↦ periodicL2Translate μ ν (direction t) φ) dφ 0 →
        (∫ z, g z * φ z ∂(μ.prod ν)) = -(∫ z, f z * dφ z ∂(μ.prod ν)) := by
  obtain ⟨g, hg, hweak⟩ := exists_weak_deriv_of_isometric_difference_quotient
    (fun t ↦ periodicL2Translate μ ν (direction t))
    (fun u ↦ by simpa only [map_zero] using periodicL2Translate_zero μ ν u)
    (fun t u ↦ by simpa only [map_neg] using
      periodicL2Translate_add_neg μ ν (direction t) u) hM
  refine ⟨g, hg, fun φ dφ hd ↦ ?_⟩
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using hweak φ dφ hd

end Product

private theorem inner_acousticCylinderTest {p : ℝ} [Fact (0 < p)]
    (φ : acousticCylinderTestFunctions p) (u : AcousticCylinderL2 p) :
    ⟪acousticCylinderTestToL2 p φ, u⟫_ℝ =
      ∫ z, u z * (φ : AcousticCylinder p → ℝ) z ∂(acousticCylinderMeasure p) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [acousticCylinderTestToL2_ae φ] with z hz
  simp only [hz, RCLike.inner_apply, conj_trivial]

/-- In the periodic cylinder which is used for Theorem 3(i), a uniform angular difference-quotient
bound gives the same bound for the weak angular derivative against every smooth compactly supported
cylinder test. -/
theorem exists_weak_acousticCylinder_angular_deriv_of_norm_difference_quotient_le
    {p : ℝ} [Fact (0 < p)] (v : ℝ × ℝ) {f : AcousticCylinderL2 p} {M : ℝ}
    (hM : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ • (((acousticCylinderTranslations p).angular v).act t f - f)‖ ≤ M) :
    ∃ g : AcousticCylinderL2 p, ‖g‖ ≤ M ∧ ∀ φ : acousticCylinderTestFunctions p,
      (∫ z, g z * (φ : AcousticCylinder p → ℝ) z ∂(acousticCylinderMeasure p)) =
        -(∫ z, f z * (acousticCylinderDirectionalTest (0, v) φ :
            AcousticCylinder p → ℝ) z ∂(acousticCylinderMeasure p)) := by
  let T := (acousticCylinderTranslations p).angular v
  have hinv (t : ℝ) (u : AcousticCylinderL2 p) : T.act t (T.act (-t) u) = u := by
    rw [← T.act_add, add_neg_cancel, T.act_zero]
  obtain ⟨g, hg, hweak⟩ :=
    exists_weak_deriv_of_isometric_difference_quotient T.act T.act_zero hinv hM
  refine ⟨g, hg, fun φ ↦ ?_⟩
  rw [← inner_acousticCylinderTest φ g,
    ← inner_acousticCylinderTest (acousticCylinderDirectionalTest (0, v) φ) f]
  have hd := (acousticCylinderAngularGenerator p v).hasDerivAt_zero
    (⟨acousticCylinderTestToL2 p φ, ⟨φ, rfl⟩⟩ : acousticCylinderSmoothCore p)
  rw [acousticCylinderAngularGenerator_toL2] at hd
  exact hweak _ _ hd

end NLW

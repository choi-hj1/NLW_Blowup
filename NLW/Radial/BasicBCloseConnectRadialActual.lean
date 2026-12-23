module

public import NLW.Radial.BasicBCloseConnectRadial
public import NLW.Radial.BasicBCloseConnectActualClock
public import NLW.Acoustic.OddExponentParameter

import NLW.Radial.OuterCoefficientExtension
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The radial operator for the actual principal coefficient

Section 5.4, (5.41). The extended coefficient `P_b` of the actual radial solution is smooth near the
closed shell. We cut it off outside a neighbourhood of the shell, which does not change `∂ₓ (P_b U)`
on the shell, and record the bounds `|P_b| ≤ ε` and `|∂ₓ P_b| ≤ ε` used in the commutator estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace NLW

/-- A function smooth at every point of a compact interval agrees near the
interval with a smooth compactly supported function. -/
theorem exists_contDiff_hasCompactSupport_eventuallyEq {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ x ∈ Icc a b, g =ᶠ[𝓝 x] f := by
  let O := {x | ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y} ∩ Ioo (a - 1) (b + 1)
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds.inter isOpen_Ioo
  have hsub : Icc a b ⊆ O := fun x hx =>
    ⟨(hf x hx).eventually (by simp), by linarith only [hx.1], by linarith only [hx.2]⟩
  obtain ⟨χ, h₀, h₁, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ)
    (n := (⊤ : ℕ∞)) hO.isClosed_compl isClosed_Icc (disjoint_compl_left_iff_subset.mpr hsub)
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff.of_le (by simp)
  refine ⟨fun x => χ x * f x, ?_, ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.mul hx.1.self_of_nhds
    · have h : (fun y => χ y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [mem_nhdsSet_iff_forall.mp h₀ x hx] with y hy
        rw [show χ y = 0 from hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h
  · refine HasCompactSupport.intro (isCompact_Icc (a := a - 1) (b := b + 1)) fun x hx => ?_
    have hxO : x ∈ Oᶜ := fun h => hx ⟨h.2.1.le, h.2.2.le⟩
    rw [show χ x = 0 from h₀.self_of_nhdsSet x hxO, zero_mul]
  · filter_upwards [mem_nhdsSet_iff_forall.mp h₁ x hx] with y hy
    rw [show χ y = 1 from hy, one_mul]

/-- Section 5.4, (5.41): a compactly supported version of the extended principal coefficient `P_b`
near the closed shell. -/
structure IsRadialPrincipalCutoff (ε ℓ α : ℝ) (v pb : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 pb
  support : HasCompactSupport pb
  eq_near : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc,
    pb =ᶠ[𝓝 x] (radialOuterCoefficients ε ℓ α v).P
  abs_le : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc, |pb x| ≤ ε
  abs_deriv_le : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc,
    |deriv pb x| ≤ ε

private theorem eventually_principal_scale_le (ℓ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, max 1 (3 * ℓ) * ε ^ (31 / 16 : ℝ) ≤ ε := by
  have h : Tendsto (fun ε : ℝ => max 1 (3 * ℓ) * ε ^ (15 / 16 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (show (0 : ℝ) ≤ 15 / 16 by norm_num)).tendsto
      0).const_mul (max 1 (3 * ℓ))
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds one_pos)] with ε hε h
  have hε : 0 < ε := hε
  have hsplit : ε ^ (31 / 16 : ℝ) = ε ^ (15 / 16 : ℝ) * ε := by
    rw [show (31 / 16 : ℝ) = 15 / 16 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]
  rw [hsplit, ← mul_assoc]
  exact mul_le_of_le_one_left hε.le h.le

/-- Section 5.4, (5.41): for all small `ε`, every rounded parameter and the actual radial solution,
the cut off principal coefficient exists. -/
theorem eventually_exists_radialPrincipalCutoff {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
        ∃ pb : ℝ → ℝ, IsRadialPrincipalCutoff ε ℓ α v pb := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_radialOuterCoefficients hℓ, eventually_abs_radialOuterCoefficients_P_le hℓ,
    eventually_principal_scale_le ℓ] with ε hε hε₁ houter hbound hscale
  intro α hα hαsmall hround v hv
  have hε : 0 < ε := hε
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁.2.le
    linarith only [hαsmall, h5]
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf (mul_pos (pow_pos hε 2) hℓ) hround
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
    houter α hα hαhalf hround hlog v hv.smooth hv.equation hv.compare
  obtain ⟨pb, hpb, hpbc, heq⟩ := exists_contDiff_hasCompactSupport_eventuallyEq
    fun x hx => (hcoeff x hx).1.of_le (by simp)
  have hb := hbound α hα hαhalf hround hlog v hv.smooth hv.equation hv.compare
  refine ⟨pb, hpb, hpbc, heq, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(heq x hx).self_of_nhds]
    exact (hb x hx).1.trans hscale
  · rw [(heq x hx).deriv_eq]
    exact (hb x hx).2.trans (by linarith only [hε])

/-- Section 5.4, (5.41): on the shell the radial operator of the cut off coefficient is the radial
part `∂ₓ (P_b U)` of the actual outer operator. -/
theorem IsRadialPrincipalCutoff.joinedRadialField_ae {ε ℓ α : ℝ} {v pb : ℝ → ℝ}
    (h : IsRadialPrincipalCutoff ε ℓ α v pb) (S : ℝ) (w : C(OuterTorus × UnitSphere, ℝ))
    {u : ℝ → C(OuterTorus × UnitSphere, ℝ)} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    let c := radialOuterCoefficients ε ℓ α v
    ∀ᵐ x ∂shellIntervalMeasure (-3 * radialCut ε / ε) c.xc,
      joinedRadialField (-3 * radialCut ε / ε) c.xc S w h.smooth hu huc x
        =ᵐ[joinedAngularArea S • outerTransverseMeasure]
          fun z => w z * deriv (fun s => c.P s * u s z) x := by
  intro c
  filter_upwards [NLW.joinedRadialField_ae (S := S) (a := -3 * radialCut ε / ε) (b := c.xc) w
    h.smooth hu huc, ae_restrict_mem measurableSet_Ioc] with x hx hxs
  filter_upwards [hx] with z hz
  rw [hz]
  have hd : HasDerivAt (fun s => pb s • u s) (deriv (fun s => pb s • u s) x) x :=
    (((h.smooth.smul hu).differentiable (by norm_num)) x).hasDerivAt
  have he := (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) z).hasFDerivAt.comp_hasDerivAt x hd
  have heq : (fun s => c.P s * u s z) =ᶠ[𝓝 x] fun s => (pb s • u s) z :=
    (h.eq_near x ⟨hxs.1.le, hxs.2⟩).mono fun s hs => by
      change c.P s * u s z = pb s * u s z
      rw [hs]
  rw [heq.deriv_eq]
  exact congrArg (fun r => w z * r) he.deriv.symm

end NLW

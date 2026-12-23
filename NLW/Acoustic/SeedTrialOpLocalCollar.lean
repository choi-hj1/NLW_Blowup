module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearOrderCollar
public import NLW.Radial.JoinedLinearOrderFrame
public import NLW.Radial.JoinedLinearDefsSpace
import NLW.Acoustic.SeedTrialOpLocalOuter
import NLW.Radial.SmallProductTransferWindow
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function on the ball of a joined field over the collar of the outer interval

Lemma 5.2(i). Let the norms `𝒳_m` of a smooth joined field with the weights of all centers be at
most `r`. The weighted square integral over `b K ≤ κ ≤ K`, `0.9 < b ≤ 1`, of the derivatives of
order at most `m` in the centered charts of the function on the ball and of its first derivatives,
taken at the corresponding points of the ball, is at most `6 (ε ^ (-n) r) ^ 2`.
-/

public section

open Finset hiding univ
open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Lemma 5.2(i): the function on the ball over the collar `b K ≤ κ ≤ K` of the outer interval. The
exponent depends only on `m`. -/
theorem exists_lintegral_collar_centerFrameJet_le (m : ℕ) : ∃ a : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ {b : ℝ}, 9 / 10 < b → ∀ (i₀ : Option UnitSphere)
      (z : q.fieldSpace) (y : UnitSphere) {r : ℝ}, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r →
        ∫⁻ w in Icc (q.orderPoint b) q.right ×ˢ univ, ENNReal.ofReal (q.outerWeight (some y) w.2) *
          ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1
            (q.outerPoint w) ^ 2) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
              ENNReal.ofReal (6 * (q.ε⁻¹ ^ a * r) ^ 2) := by
  obtain ⟨a, ha⟩ := exists_smallCenterFrameJet_le_outer m
  refine ⟨a, fun {Ω₀ q} hq {b} hb i₀ z y {r} hr => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  set F := (z : Ball × Smooth).2 with hF
  have hN₀ : 0 ≤ q.fieldNorm (some y) (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have hwo : Measurable fun w : Outer => q.outerWeight (some y) w.2 :=
    ((q.continuous_outerWeight (some y)).comp continuous_snd).measurable
  have hK := q.K_pos
  have hε := q.eps_pos
  have hright : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ hε.ne'
  have hpoint : q.ε * q.orderPoint b = b * q.K - 1 := mul_div_cancel₀ _ hε.ne'
  have hleft : q.left ≤ q.orderPoint b := by
    refine div_le_div_of_nonneg_right ?_ hε.le
    nlinarith only [hK, hb, hq.range.four_le_K]
  have hsub : Icc (q.orderPoint b) q.right ×ˢ univ ⊆ (Icc q.left q.right ×ˢ univ : Set Outer) :=
    prod_mono (Icc_subset_Icc_left hleft) subset_rfl
  have hbound : ∫⁻ w in Icc (q.orderPoint b) q.right ×ˢ univ, ENNReal.ofReal
      (q.outerWeight (some y) w.2) * ENNReal.ofReal (smallCenterFrameJet smallCoordinates
          q.Ω m f (q.outerPoint w) ^ 2) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
      ENNReal.ofReal ((q.ε⁻¹ ^ a) ^ 2) * ∫⁻ w, ENNReal.ofReal (seedTrialOpFieldJet q m F w ^ 2)
        ∂q.outerMeasure (some y) := by
    have hm : Measurable fun w : Outer => ENNReal.ofReal (q.outerWeight (some y) w.2) *
        ENNReal.ofReal (seedTrialOpFieldJet q m F w ^ 2) :=
      hwo.ennreal_ofReal.mul (measurable_seedTrialOpFieldJet_sq q m F)
    rw [JoinedParams.outerMeasure, lintegral_joinedOuterMeasure _ _ hwo
      (measurable_seedTrialOpFieldJet_sq q m F), ← lintegral_const_mul _ hm]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono_ae' (measurableSet_Icc.prod .univ) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)] with w hw hwx
    have hx : w.1 ∈ Icc (q.orderPoint b) q.right := hwx.1
    have hx₁ : b * q.K - 1 ≤ q.ε * w.1 := hpoint.symm.le.trans (mul_le_mul_of_nonneg_left hx.1 hε.le)
    have hx₂ : q.ε * w.1 ≤ q.K - 1 := (mul_le_mul_of_nonneg_left hx.2 hε.le).trans hright.le
    have hov : w.1 ∈ q.overlap := q.mem_overlap.2
      ⟨by nlinarith only [hx₁, hK, hb], by linarith only [hx₂, hK]⟩
    have hcl := q.overlap_subset_clampInterval hov
    have hnorm : ‖w.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hw.2
    have hxi : q.xiCut ≤ q.xi w.1 :=
      JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hx.2)
    have h := ha q q.isOpen_overlap q.overlap_subset_clampInterval w ⟨hov, hnorm⟩
      ⟨hq.good _ hcl, hq.omega.trans hq.omega_le, hnorm⟩ hxi f F
        fun v hv => (q.fieldSpace_eventuallyEq z hv.1).self_of_nhds
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallCenterFrameJet_nonneg _ _ _ _ _) h 2)
  refine hbound.trans ((mul_le_mul_right (lintegral_seedTrialOpFieldJet_le q m i₀ (some y) z) _).trans ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := pow_le_pow_left₀ hN₀ hr 2
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (q.ε⁻¹ ^ a))]

end NLW

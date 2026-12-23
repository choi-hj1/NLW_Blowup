module

public import NLW.Acoustic.VanishCloseLowActualData
public import NLW.Acoustic.VanishCloseLowActualEscape

import all NLW.Acoustic.VanishCloseLowActualQuantize
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.AdjointEnergy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Weighted norms of the transforms of physical fields

Lemma 8.2 and Corollary 8.4, and Lemma 8.7. Bounds in the weighted norms of the angular frequency
variable from norms in the cycle variable. They are used for the data of the signed rows in
`VanishCloseLowActualBasicData`.

* `vanishCloseLowActualLe_bracket`: the norm with one derivative is at most the bracket norm.
* `vanishCloseLowActualLe_carrier`: the cut field, from a bound of its cycle transform.
* `vanishCloseLowActualLe_negative`: the norm of order `-1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "J" => japaneseBracket
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

section Transfer

variable {u : CT → ℂ}

/-- The norm of order one of the transform of a displacement is at most its bracket norm. -/
theorem vanishCloseLowActualLe_bracket {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : Le 1 (𝓟 w) (adjointBracketNorm w) := by
  have h₁ := physicalCarrierAngularProfile_weight w fun _ ξ ↦ J ξ ^ (1 : ℝ)
  have h₂ : (fun x : FT ↦ J (adjointAngularFrequency x.2) ^ (1 : ℝ) • scalarSpatialFourier w x) =
      fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier w x := by
    funext x
    rw [japaneseBracket_adjointAngularFrequency, Real.rpow_one]
  have h₃ := (scalarBracketFrequency_plancherel hw hc).1
  dsimp only at h₁
  rw [h₂] at h₁
  refine ⟨(physicalCarrierAngularProfile_le hw.continuous hc).measurable, h₁.1.2 h₃, h₁.2.le.trans ?_⟩
  rw [adjointBracketNorm, scalarL2Norm_eq_lpNorm h₃.aestronglyMeasurable]

/-- The cut first amplitude has the weighted norm of the carrier estimate. -/
theorem vanishCloseLowActualLe_carrier {χ H : ℝ → ℝ} {C : ℝ} (hχ : Measurable χ) (hH : Measurable H)
    (hu : Continuous u) (hc : HasCompactSupport u)
    (h : MemLp (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ H u x) 2 volume)
    (hC : lpNorm (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ H u x) 2 volume ≤ C) :
    Le 1 (vanishCloseLowActualCarrier χ H u) C := by
  have h₁ := physicalCarrierAngularProfile_weight u fun t ξ ↦ J ξ * χ (H t * J ξ)
  have h₂ : (fun x : FT ↦ (J (adjointAngularFrequency x.2) *
      χ (H x.1 * J (adjointAngularFrequency x.2))) • scalarSpatialFourier u x) =
      fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ H u x := by
    funext x
    rw [japaneseBracket_adjointAngularFrequency, adjointLowFourier, smul_smul]
  have h₃ : (fun x : FT ↦ (J x.2 * χ (H x.1 * J x.2)) • 𝓟 u x) =
      spatialFourierWeight 1 (vanishCloseLowActualCarrier χ H u) := by
    funext x
    rw [spatialFourierWeight, Real.rpow_one, vanishCloseLowActualCarrier, vanishCloseLowActualBand,
      ← Complex.real_smul, smul_smul]
  dsimp only at h₁
  rw [h₂, h₃] at h₁
  refine ⟨?_, h₁.1.2 h, h₁.2.le.trans hC⟩
  exact (Complex.measurable_ofReal.comp (hχ.comp ((hH.comp measurable_fst).mul
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)))).mul
      (physicalCarrierAngularProfile_le hu hc).measurable

/-- The norm of order `-1` of the transform in the radian variable is at most the norm with weight
of order `-1` of the transform in the cycle variable. -/
theorem vanishCloseLowActualLe_negative {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Le (-1) (𝓟 v) (lpNorm (spatialFourierWeight (-1) (scalarSpatialFourier v)) 2 volume) := by
  have h₀ : MemLp (scalarSpatialFourier v) 2 (volume : Measure FT) :=
    memLp_scalarSpatialFourier_test hv hc
  have h₁ := physicalCarrierAngularProfile_weight v fun _ ξ ↦ J ξ ^ (-1 : ℝ)
  have h₂ := (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) h₀).1
  have hle (x : FT) : J x.2 ≤ scalarBracketFrequency x.2 := by
    rw [japaneseBracket, scalarBracketFrequency]
    refine Real.sqrt_le_sqrt (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) ?_))
    exact one_le_pow₀ (by linarith [Real.two_le_pi])
  have h₃ (x : FT) : ‖J (adjointAngularFrequency x.2) ^ (-1 : ℝ) • scalarSpatialFourier v x‖ ≤
      ‖spatialFourierWeight (-1) (scalarSpatialFourier v) x‖ := by
    rw [spatialFourierWeight, norm_smul, norm_smul, japaneseBracket_adjointAngularFrequency,
      Real.rpow_neg_one, Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hJ := japaneseBracket_pos x.2
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hJ.le.trans (hle x))), Real.norm_of_nonneg (inv_nonneg.2 hJ.le)]
    exact inv_anti₀ hJ (hle x)
  have hm : Measurable fun x : FT ↦ J (adjointAngularFrequency x.2) ^ (-1 : ℝ) •
      scalarSpatialFourier v x :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp
      (adjointAngularFrequency.measurable.comp measurable_snd)).pow_const _).smul
      (measurable_scalarSpatialFourier hv.continuous)
  have h₄ := h₂.of_le hm.aestronglyMeasurable (.of_forall h₃)
  refine ⟨(physicalCarrierAngularProfile_le hv.continuous hc).measurable, h₁.1.2 h₄, h₁.2.le.trans ?_⟩
  rw [← lpNorm_norm h₂.aestronglyMeasurable]
  exact lpNorm_mono_real h₂.norm h₃

end Transfer

end NLW

module

public import NLW.Acoustic.VanishCloseLowCopyFast
public import NLW.Acoustic.VanishClosePairingLaw

import NLW.Scalar.CurrentDomination
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The joined two-measure identity through zero magnitude

Lemmas 8.11 and 8.10: on `0 ≤ k < k_-` the current is defined by the formula of Lemma 8.11, also at
zero. The two separate equations there sum to (8.13), with the same measures on the overlap. A
partition in `k` therefore gives this identity for all tests with bounded `k` support, including at
zero.

The magnitude slot is the graph length of `ξ`, so `k` is `2 π` times the slot.

* `GraphJoinPlateauLimitSymbols.joined_law_of_overlap`: the identity for the current which is the
  difference of the two low copies below the threshold and the positive-frequency current from the
  threshold on. The inputs are the mass identity and the laws of the two copies, the positive
  frequency identity above some magnitude `b` below the threshold, and equality of the two currents
  between `b` and the threshold.
* `exists_vanishCloseLowFast_joined_law`: the same with the fast-angle limits of the low system, so
  that only the last two inputs remain.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

section Transport

variable {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}

private theorem lowLimit_transport_congr {f g : Ray → ℝ} {x : Ray} (h : f =ᶠ[𝓝 x] g) (v : ℝ) :
    vanishCloseTransport A f x v = vanishCloseTransport A g x v := by
  rw [vanishCloseTransport, vanishCloseTransport, h.fderiv_eq, h.eq_of_nhds]

private theorem lowLimit_transport_zero {f : Ray → ℝ} {U : Set Ray} (hU : IsOpen U)
    (hf : ∀ y ∈ U, f y = 0) {x : Ray} (hx : x ∈ U) (v : ℝ) : vanishCloseTransport A f x v = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.mem_of_superset (hU.mem_nhds hx) hf
  rw [lowLimit_transport_congr h, vanishCloseTransport]
  simp

private theorem lowLimit_transport_add {f g₁ g₂ : Ray → ℝ} (h₁ : ContDiff ℝ ∞ g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (hf : ∀ y, f y = g₁ y + g₂ y) (x : Ray) (v : ℝ) :
    vanishCloseTransport A f x v = vanishCloseTransport A g₁ x v + vanishCloseTransport A g₂ x v := by
  have h : HasFDerivAt f (fderiv ℝ g₁ x + fderiv ℝ g₂ x) x :=
    (((h₁.differentiable (by simp)) x).hasFDerivAt.add
      ((h₂.differentiable (by simp)) x).hasFDerivAt).congr_of_eventuallyEq (.of_forall hf)
  rw [vanishCloseTransport, vanishCloseTransport, vanishCloseTransport, h.fderiv, hf x, add_apply]
  ring

end Transport

section Law

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) {δ c : ℝ}

private theorem lowLimit_integrable {μ : Measure Ray} [IsFiniteMeasure μ]
    (hμ : ∀ d, ∀ᵐ x ∂μ, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) {d : ℝ} (hd : ∀ x, d < x 10 → f x = 0) (v : ℝ) :
    Integrable (fun x ↦ vanishCloseTransport (L.field δ c) f x v) μ := by
  have hK := isCompact_vanishCloseRayBox R 0 d
  have hcont : ContinuousOn (fun x ↦ vanishCloseTransport (L.field δ c) f x v)
      (vanishCloseRayBox R 0 d) := fun x hx ↦ by
    have hA := continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric
      L.smooth_drift (L.metric_pos_box hx)
    exact ((((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hA.fst)).add
      (hA.snd.mul hf.continuous.continuousAt)).continuousWithinAt
  have hint : Integrable ((vanishCloseRayBox R 0 d).indicator
      fun x ↦ vanishCloseTransport (L.field δ c) f x v) μ :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr (hcont.integrableOn_compact hK)
  refine hint.congr ((hμ d).mono fun x hx ↦ ?_)
  by_cases hxd : x 10 ≤ d
  · exact indicator_of_mem (hx hxd) _
  · have hn : x ∉ vanishCloseRayBox R 0 d := fun h ↦ hxd (vanishCloseRayBox_magnitude h).2
    rw [indicator_of_notMem hn]
    exact (lowLimit_transport_zero (isOpen_lt continuous_const (continuous_apply 10)) hd
      (not_le.mp hxd) v).symm

variable {ν : Measure Ray} {Y J : Bool → Measure Ray} [IsFiniteMeasure ν]
  [∀ s, IsFiniteMeasure (Y s)] [∀ s, IsFiniteMeasure (J s)] {b : ℝ} {β : ℝ → ℝ}

/-- The two low laws and the mass identity give the joined identity for tests below the threshold. -/
private theorem lowLimit_low_part
    (hν : ∀ d, ∀ᵐ x ∂ν, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d)
    (hY : ∀ s d, ∀ᵐ x ∂Y s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d)
    (hβ : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (hmass : lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y true)
        (deriv β ∘ fun x : Ray ↦ 2 * Real.pi * x 10) +
      lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y false)
        (deriv β ∘ fun x : Ray ↦ 2 * Real.pi * x 10) =
          ν.restrict {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hlow : ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
      (∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0 +
        lowSheetSign s * deriv β (2 * Real.pi * x 10) * vanishCloseTransport (L.field δ c) f x 0)
          ∂lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y s) = 0)
    {g : Ray → ℝ} (hg : ContDiff ℝ ∞ g) {b₂ : ℝ} (hb₂ : 2 * Real.pi * b₂ < classTwoThreshold)
    (hg₀ : ∀ x, b₂ < x 10 → g x = 0) :
    (∫ x, vanishCloseTransport (L.field δ c) g x 0 ∂ν) +
      ((∫ x, (vanishCloseTransport (L.field δ c) g x 1 - vanishCloseTransport (L.field δ c) g x 0)
          ∂lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y true) -
        (∫ x, (vanishCloseTransport (L.field δ c) g x 1 -
          vanishCloseTransport (L.field δ c) g x 0)
            ∂lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y false)) = 0 := by
  have hπ := Real.two_pi_pos
  let k : Ray → ℝ := fun x ↦ 2 * Real.pi * x 10
  let S : Set Ray := {x | k x < classTwoThreshold}
  let D (s : Bool) : Measure Ray := lowSheetDiagonal k Y s
  let T (f : Ray → ℝ) (v : ℝ) (x : Ray) : ℝ := vanishCloseTransport (L.field δ c) f x v
  have hkc : Continuous k := by fun_prop
  have hSm : MeasurableSet S := measurableSet_lt hkc.measurable measurable_const
  have hDf (s : Bool) : IsFiniteMeasure (D s) :=
    show IsFiniteMeasure ((Y s).restrict S) from inferInstance
  have hDb (s : Bool) (d : ℝ) : ∀ᵐ x ∂D s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d :=
    ae_restrict_of_ae (hY s d)
  have hle {x : Ray} (hx : x ∈ S) : x 10 ≤ classTwoThreshold / (2 * Real.pi) :=
    (le_div_iff₀' hπ).mpr (show k x < classTwoThreshold from hx).le
  have hDS (s : Bool) : ∀ᵐ x ∂D s, x ∈ S ∧
      x ∈ vanishCloseRayBox R 0 (classTwoThreshold / (2 * Real.pi)) := by
    filter_upwards [ae_restrict_mem hSm, hDb s (classTwoThreshold / (2 * Real.pi))] with x h₁ h₂
    exact ⟨h₁, h₂ (hle h₁)⟩
  have hband (s : Bool) : ∀ᵐ x ∂D s, 3 / 4 < deriv β (k x) ∧ deriv β (k x) < 5 / 4 :=
    (hDS s).mono fun x hx ↦ hβ _
      ⟨mul_nonneg hπ.le (vanishCloseRayBox_magnitude hx.2).1, (show k x < _ from hx.1).le⟩
  have hβm : Measurable (deriv β ∘ k) := (measurable_deriv β).comp hkc.measurable
  have hiT (s : Bool) (v : ℝ) : Integrable (T g v) (D s) := lowLimit_integrable L (hDb s) hg hg₀ v
  have hiβ (s : Bool) : Integrable (fun x ↦ deriv β (k x) * T g 0 x) (D s) :=
    (hiT s 0).bdd_mul (c := 5 / 4) hβm.aestronglyMeasurable ((hband s).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hx.1], hx.2.le⟩)
  -- a compactly supported test with the same transport on the box
  obtain ⟨r, hr₀, hr⟩ := (isCompact_vanishCloseRayBox R 0
    (classTwoThreshold / (2 * Real.pi))).isBounded.subset_ball_lt 0 (0 : Ray)
  let φ : ContDiffBump (0 : Ray) := ⟨r, r + 1, hr₀, lt_add_one r⟩
  let g' : Ray → ℝ := fun y ↦ φ y * g y
  have hg' : ContDiff ℝ ∞ g' := φ.contDiff.mul hg
  have hgc : HasCompactSupport g' := φ.hasCompactSupport.mul_right
  have hgS : tsupport g' ⊆ S := by
    have hcl : IsClosed {x : Ray | x 10 ≤ b₂} := isClosed_le (continuous_apply 10) continuous_const
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
    · by_contra hn
      exact hx (show φ x * g x = 0 by rw [hg₀ x (not_le.mp hn), mul_zero])
    · exact (mul_le_mul_of_nonneg_left (show x 10 ≤ b₂ from hx) hπ.le).trans_lt hb₂
  have hTg (s : Bool) : ∀ᵐ x ∂D s, ∀ v, T g' v x = T g v x := by
    filter_upwards [hDS s] with x hx v
    refine lowLimit_transport_congr ?_ v
    filter_upwards [isOpen_ball.mem_nhds (hr hx.2)] with y hy
    change φ y * g y = g y
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have hs (s : Bool) : (∫ x, (T g 1 x - T g 0 x) ∂D s) =
      -(lowSheetSign s * ∫ x, deriv β (k x) * T g 0 x ∂D s) := by
    have h := hlow s g' hg' hgc hgS
    have h' : ∫ x, ((T g 1 x - T g 0 x) + lowSheetSign s * (deriv β (k x) * T g 0 x)) ∂D s = 0 := by
      refine (integral_congr_ae ((hTg s).mono fun x hx ↦ ?_)).trans h
      change _ = T g' 1 x - T g' 0 x + lowSheetSign s * deriv β (k x) * T g' 0 x
      rw [hx, hx, mul_assoc]
    have hi : Integrable (fun x ↦ T g 1 x - T g 0 x) (D s) := (hiT s 1).sub (hiT s 0)
    rw [integral_add hi ((hiβ s).const_mul _), integral_const_mul] at h'
    exact eq_neg_of_add_eq_zero_left h'
  -- the mass identity on the test
  have hdens (s : Bool) : ∫ x, T g 0 x ∂lowTransportMeasure (D s) (deriv β ∘ k) =
      ∫ x, deriv β (k x) * T g 0 x ∂D s := by
    rw [lowTransportMeasure, integral_withDensity_eq_integral_toReal_smul hβm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ((hband s).mono fun x hx ↦ ?_)
    change (ENNReal.ofReal (deriv β (k x))).toReal • T g 0 x = _
    rw [ENNReal.toReal_ofReal (by linarith only [hx.1]), smul_eq_mul]
  have hiν : Integrable (T g 0) (ν.restrict S) := (lowLimit_integrable L hν hg hg₀ 0).restrict
  have hm : ∫ x, T g 0 x ∂ν = (∫ x, deriv β (k x) * T g 0 x ∂D true) +
      ∫ x, deriv β (k x) * T g 0 x ∂D false := by
    have hoff : ∫ x in S, T g 0 x ∂ν = ∫ x, T g 0 x ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        lowLimit_transport_zero (isOpen_lt continuous_const (continuous_apply 10)) hg₀
          (lt_of_not_ge fun h ↦ hx ((mul_le_mul_of_nonneg_left h hπ.le).trans_lt hb₂)) 0
    rw [← hdens, ← hdens, ← hoff]
    have hmass' : lowTransportMeasure (D true) (deriv β ∘ k) +
        lowTransportMeasure (D false) (deriv β ∘ k) = ν.restrict S := hmass
    rw [← hmass'] at hiν ⊢
    exact integral_add_measure (integrable_add_measure.mp hiν).1 (integrable_add_measure.mp hiν).2
  change (∫ x, T g 0 x ∂ν) + ((∫ x, (T g 1 x - T g 0 x) ∂D true) -
    ∫ x, (T g 1 x - T g 0 x) ∂D false) = 0
  rw [hs, hs, hm]
  simp only [lowSheetSign, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- Lemmas 8.11 and 8.10, (8.13) for all tests with bounded magnitude, including at `k = 0`. Below
the threshold the current is the difference of the two low copies. The positive-frequency current is
needed only above the magnitude `b`. -/
theorem GraphJoinPlateauLimitSymbols.joined_law_of_overlap
    (hν : ∀ d, ∀ᵐ x ∂ν, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d)
    (hY : ∀ s d, ∀ᵐ x ∂Y s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d)
    (hJ : ∀ s d, ∀ᵐ x ∂J s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d)
    (hb : 2 * Real.pi * b < classTwoThreshold)
    (hβ : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (hmass : lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y true)
        (deriv β ∘ fun x : Ray ↦ 2 * Real.pi * x 10) +
      lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y false)
        (deriv β ∘ fun x : Ray ↦ 2 * Real.pi * x 10) =
          ν.restrict {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hlow : ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
      (∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0 +
        lowSheetSign s * deriv β (2 * Real.pi * x 10) * vanishCloseTransport (L.field δ c) f x 0)
          ∂lowSheetDiagonal (fun x : Ray ↦ 2 * Real.pi * x 10) Y s) = 0)
    (hover : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | b < x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
      (∫ x, f x ∂J true) - ∫ x, f x ∂J false = (∫ x, f x ∂Y true) - ∫ x, f x ∂Y false)
    (hlaw : vanishCloseWindowSignedLawAbove b (L.field δ c) ν (J true) (J false))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∃ d, ∀ x, d < x 10 → f x = 0) :
    (∫ x, vanishCloseTransport (L.field δ c) f x 0 ∂ν) +
      ((∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0)
          ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10) Y J true) -
        (∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
          vanishCloseTransport (L.field δ c) f x 0)
            ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10) Y J false)) = 0 := by
  obtain ⟨d, hd⟩ := hfd
  have hπ := Real.two_pi_pos
  let k : Ray → ℝ := fun x ↦ 2 * Real.pi * x 10
  let S : Set Ray := {x | k x < classTwoThreshold}
  let H : Set Ray := {x | classTwoThreshold ≤ k x}
  let D (s : Bool) : Measure Ray := lowSheetDiagonal k Y s
  let T (f : Ray → ℝ) (v : ℝ) (x : Ray) : ℝ := vanishCloseTransport (L.field δ c) f x v
  let I (f : Ray → ℝ) (x : Ray) : ℝ := T f 1 x - T f 0 x
  have hkc : Continuous k := by fun_prop
  have hSm : MeasurableSet S := measurableSet_lt hkc.measurable measurable_const
  have hHm : MeasurableSet H := measurableSet_le measurable_const hkc.measurable
  have hHS : H = Sᶜ := by
    ext x
    exact (not_lt (a := k x) (b := classTwoThreshold)).symm
  have hDf (s : Bool) : IsFiniteMeasure (D s) :=
    show IsFiniteMeasure ((Y s).restrict S) from inferInstance
  -- the partition in `k`
  obtain ⟨b₁, hb₁, h₁⟩ := exists_between ((lt_div_iff₀' hπ).mpr hb)
  obtain ⟨b₂, h₁₂, h₂⟩ := exists_between h₁
  have hb₂ : 2 * Real.pi * b₂ < classTwoThreshold := (lt_div_iff₀' hπ).mp h₂
  have hw : 0 < b₂ - b₁ := sub_pos.mpr h₁₂
  let χ (t : ℝ) : ℝ := Real.smoothTransition ((b₂ - t) / (b₂ - b₁))
  have hχ : ContDiff ℝ ∞ fun x : Ray ↦ χ (x 10) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).comp
      (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10)
  have hχ₁ {t : ℝ} (ht : t < b₁) : χ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div hw).mpr (by linarith only [ht]))
  have hχ₀ {t : ℝ} (ht : b₂ < t) : χ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hw.le)
  let g₁ : Ray → ℝ := fun y ↦ χ (y 10) * f y
  let g₂ : Ray → ℝ := fun y ↦ (1 - χ (y 10)) * f y
  have hg₁ : ContDiff ℝ ∞ g₁ := hχ.mul hf
  have hg₂ : ContDiff ℝ ∞ g₂ := (contDiff_const.sub hχ).mul hf
  have hz₁ (x : Ray) (hx : b₂ < x 10) : g₁ x = 0 := by simp only [g₁, hχ₀ hx, zero_mul]
  have hz₂ (x : Ray) (hx : x 10 < b₁) : g₂ x = 0 := by simp only [g₂, hχ₁ hx, sub_self, zero_mul]
  have hzd (x : Ray) (hx : d < x 10) : g₂ x = 0 := by simp only [g₂, hd x hx, mul_zero]
  have hTf (v : ℝ) (x : Ray) : T f v x = T g₁ v x + T g₂ v x :=
    lowLimit_transport_add hg₁ hg₂ (fun y ↦ by simp only [g₁, g₂]; ring) x v
  have hIf (x : Ray) : I f x = I g₁ x + I g₂ x := by
    simp only [I, hTf]
    ring
  have hI₁ (x : Ray) (hx : b₂ < x 10) : I g₁ x = 0 := by
    have h (v : ℝ) : T g₁ v x = 0 :=
      lowLimit_transport_zero (isOpen_lt continuous_const (continuous_apply 10)) hz₁ hx v
    simp only [I, h, sub_self]
  have hI₂ (x : Ray) (hx : x 10 < b₁) : I g₂ x = 0 := by
    have h (v : ℝ) : T g₂ v x = 0 :=
      lowLimit_transport_zero (isOpen_lt (continuous_apply 10) continuous_const) hz₂ hx v
    simp only [I, h, sub_self]
  -- integrability
  have hi₁ {μ : Measure Ray} [IsFiniteMeasure μ]
      (hμ : ∀ d, ∀ᵐ x ∂μ, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d) : Integrable (I g₁) μ :=
    (lowLimit_integrable L hμ hg₁ hz₁ 1).sub (lowLimit_integrable L hμ hg₁ hz₁ 0)
  have hi₂ {μ : Measure Ray} [IsFiniteMeasure μ]
      (hμ : ∀ d, ∀ᵐ x ∂μ, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d) : Integrable (I g₂) μ :=
    (lowLimit_integrable L hμ hg₂ hzd 1).sub (lowLimit_integrable L hμ hg₂ hzd 0)
  have hDb (s : Bool) (d : ℝ) : ∀ᵐ x ∂D s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d :=
    ae_restrict_of_ae (hY s d)
  have hHb (s : Bool) (d : ℝ) : ∀ᵐ x ∂(J s).restrict H, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d :=
    ae_restrict_of_ae (hJ s d)
  -- the low part
  have hlo : (∫ x, T g₁ 0 x ∂ν) + ((∫ x, I g₁ x ∂D true) - ∫ x, I g₁ x ∂D false) = 0 :=
    lowLimit_low_part L hν hY hβ hmass hlow hg₁ hb₂ hz₁
  have hlo' (s : Bool) : ∫ x in H, I g₁ x ∂J s = 0 := by
    refine (setIntegral_congr_fun hHm (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ hI₁ x ?_).trans
      (integral_zero _ _)
    exact lt_of_not_ge fun h ↦ (((mul_le_mul_of_nonneg_left h hπ.le).trans_lt hb₂).not_ge
      (show classTwoThreshold ≤ k x from hx))
  -- the positive part
  have hhi : (∫ x, T g₂ 0 x ∂ν) + ((∫ x, I g₂ x ∂J true) - ∫ x, I g₂ x ∂J false) = 0 :=
    hlaw b d le_rfl g₂ hg₂ fun x hx ↦ by
      by_cases h : x 10 < b₁
      · exact hz₂ x h
      · exact hzd x (lt_of_not_ge fun h' ↦ hx ⟨hb₁.le.trans (not_lt.mp h), h'⟩)
  -- equality of the currents on the overlap
  let U : Set Ray := {x | b < x 10 ∧ k x < classTwoThreshold}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 10)).inter (isOpen_lt hkc continuous_const)
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUeq : (J true + Y false).restrict U = (J false + Y true).restrict U := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    have h := abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff (μ := ν)
      (ν₁ := J true + Y false) (ν₂ := J false + Y true) hUo le_rfl
      (fun f hf hfc hfU _ ↦ by
        have hi (μ : Measure Ray) [IsFiniteMeasure μ] : Integrable f μ :=
          hf.continuous.integrable_of_hasCompactSupport hfc
        rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _), zero_mul,
          abs_nonpos_iff]
        linarith only [hover f hf hfc hfU]) (hB.inter hUm) inter_subset_right
    rw [zero_mul] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  have hSU {μ : Measure Ray} : ∫ x in S, I g₂ x ∂μ = ∫ x in U, I g₂ x ∂μ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm (fun x hx ↦ hx.2) fun x hx ↦ ?_)
    refine hI₂ x (lt_of_not_ge fun h ↦ hx.2 ⟨hb₁.trans_le h, hx.1⟩)
  have hcur : (∫ x in S, I g₂ x ∂J true) - ∫ x in S, I g₂ x ∂J false =
      (∫ x, I g₂ x ∂D true) - ∫ x, I g₂ x ∂D false := by
    have h := congrArg (fun μ : Measure Ray ↦ ∫ x, I g₂ x ∂μ) hUeq
    simp only [Measure.restrict_add] at h
    rw [integral_add_measure (hi₂ (hJ true)).restrict (hi₂ (hY false)).restrict,
      integral_add_measure (hi₂ (hJ false)).restrict (hi₂ (hY true)).restrict] at h
    change _ = (∫ x in S, I g₂ x ∂Y true) - ∫ x in S, I g₂ x ∂Y false
    rw [hSU, hSU, hSU, hSU]
    linarith only [h]
  have hJsplit (s : Bool) : ∫ x, I g₂ x ∂J s = (∫ x in S, I g₂ x ∂J s) + ∫ x in H, I g₂ x ∂J s := by
    rw [hHS]
    exact (integral_add_compl hSm (hi₂ (hJ s))).symm
  -- the joined current
  have hjoin (s : Bool) : ∫ x, I f x ∂lowSignJoinCurrent k Y J s =
      (∫ x, I g₁ x ∂D s) + ((∫ x, I g₂ x ∂D s) + ∫ x in H, I g₂ x ∂J s) := by
    have hi : Integrable (fun x ↦ I g₁ x + I g₂ x) (D s) := (hi₁ (hDb s)).add (hi₂ (hDb s))
    have hi' : Integrable (fun x ↦ I g₁ x + I g₂ x) ((J s).restrict H) :=
      (hi₁ (hHb s)).add (hi₂ (hHb s))
    simp only [hIf]
    change ∫ x, (I g₁ x + I g₂ x) ∂(D s + (J s).restrict H) = _
    rw [integral_add_measure hi hi', integral_add (hi₁ (hDb s)) (hi₂ (hDb s)),
      integral_add (hi₁ (hHb s)) (hi₂ (hHb s)), hlo' s, zero_add, add_assoc]
  have hfree : ∫ x, T f 0 x ∂ν = (∫ x, T g₁ 0 x ∂ν) + ∫ x, T g₂ 0 x ∂ν := by
    simp only [hTf]
    exact integral_add (lowLimit_integrable L hν hg₁ hz₁ 0) (lowLimit_integrable L hν hg₂ hzd 0)
  change (∫ x, T f 0 x ∂ν) + ((∫ x, I f x ∂lowSignJoinCurrent k Y J true) -
    ∫ x, I f x ∂lowSignJoinCurrent k Y J false) = 0
  rw [hfree, hjoin, hjoin]
  rw [hJsplit, hJsplit] at hhi
  linarith only [hlo, hhi, hcur]

end Law

/-- Lemmas 8.11 and 8.10, with the fast-angle limits of (8.17): for exponents above a numerical
bound, the joined identity through zero magnitude follows from the positive-frequency identity above
some `b < k_- / (2 π)` and from equality of the two currents between `b` and the threshold. This is
the form of the joined law in `GraphJoinPlateauLowCopyFaceData`. -/
theorem exists_vanishCloseLowFast_joined_law :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {δ c N b : ℝ} {ν : Measure Ray}
        {J : Bool → Measure Ray}, IsFiniteMeasure ν → (∀ s, IsFiniteMeasure (J s)) →
        ∀ F : VanishCloseLowFast L p hPc hgc δ c N ν,
        (∀ d, ∀ᵐ x ∂ν, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d) →
        (∀ s d, ∀ᵐ x ∂J s, x 10 ≤ d → x ∈ vanishCloseRayBox R 0 d) →
        2 * Real.pi * b < classTwoThreshold →
        (∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | b < x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
          (∫ x, f x ∂J true) - ∫ x, f x ∂J false =
            (∫ x, f x ∂vanishCloseLowCopies F.η true) -
              ∫ x, f x ∂vanishCloseLowCopies F.η false) →
        vanishCloseWindowSignedLawAbove b (L.field δ c) ν (J true) (J false) →
        ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∃ d, ∀ x, d < x 10 → f x = 0) →
          (∫ x, vanishCloseTransport (L.field δ c) f x 0 ∂ν) +
            ((∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
                vanishCloseTransport (L.field δ c) f x 0)
                ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10)
                  (vanishCloseLowCopies F.η) J true) -
              (∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
                vanishCloseTransport (L.field δ c) f x 0)
                ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10)
                  (vanishCloseLowCopies F.η) J false)) = 0 := by
  obtain ⟨n₁, hlaws⟩ := exists_vanishCloseLowFast_laws
  obtain ⟨n₂, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n₁ n₂, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc R L δ c N b ν J hν hJ F hνb hJb hb hover hlaw f hf hfd
  obtain ⟨_, _, _, _, ⟨a, u, ha, hu, _, _, hβb⟩, _⟩ :=
    hband ((le_max_right _ _).trans hp) ho hP hg h₀.ne' heven hanti
  obtain ⟨hmass, hlow⟩ := hlaws ((le_max_left _ _).trans hp) ho hP hg h₀ heven hanti hν F
  have := isFiniteMeasure_vanishCloseLowCopies F.finite
  have hYbox (s : Bool) : ∀ᵐ x ∂vanishCloseLowCopies F.η s, x ∈ vanishCloseRayBox R 0 N := by
    refine (ae_map_iff measurable_fst.aemeasurable
      (isCompact_vanishCloseRayBox R 0 N).isClosed.measurableSet).mpr ?_
    cases s
    · exact F.mem 1
    · exact F.mem 0
  refine L.joined_law_of_overlap hνb (fun s d ↦ (hYbox s).mono fun x hx hxd ↦ ?_) hJb hb
    (fun r hr ↦ (hβb r ⟨ha.trans_le hr.1, (show r ≤ 1 / 8 from hr.2).trans_lt hu⟩).2.1)
    hmass hlow hover hlaw hf hfd
  have h := mem_vanishCloseRayBox.mp hx
  exact mem_vanishCloseRayBox.mpr ⟨h.1, h.2.1, ⟨h.2.2.1.1, hxd⟩, h.2.2.2⟩

end NLW

module

public import NLW.Scalar.WeightedLowTemporal
public import NLW.Scalar.JoinUniformTemporal
public import NLW.Scalar.TemporalJetMoments

import NLW.Scalar.TemporalAssembled
import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.WeightedSourceLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized temporal bounds for the weighted level inverse

Physical coefficient jets determine the moment budgets before the schedule
is fixed. The contraction bound and compact-test pairing of one inverse on
each late tail control both the localized field and its weak time derivative.
-/

public section

noncomputable section

open Filter FourierTransform LineDeriv MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "S" => 𝓢(Space, ℂ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile (f))
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

private def measurableSlice (p : ℝ → TemporalCoefficientSlice) : Prop :=
  Measurable (fun a ↦ (p a).constant) ∧ Measurable (fun z : ST ↦ (p z.1).profile z.2)

private theorem continuous_schwartz_eval (ξ : Space) {p : ℝ → S} (hp : Continuous p) :
    Continuous (fun a ↦ p a ξ) := by
  exact (BoundedContinuousFunction.evalCLM ℝ ξ).continuous.comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℂ).continuous.comp hp)

private theorem measurableSlice_family (p : BackwardBesselCoefficientFamily) :
    measurableSlice (TemporalCoefficientSlice.ofFamily p) :=
  ⟨(continuous_iff_continuousAt.mpr fun a ↦ (p.hasDerivAt_constant a).continuousAt).measurable,
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ ↦ continuous_iff_continuousAt.mpr fun a ↦ (p.hasDerivAt_profile ξ a).continuousAt)
      (fun a ↦ (p.profile a).continuous.measurable)⟩

private theorem measurableSlice_family_deriv (p : BackwardBesselCoefficientFamily) :
    measurableSlice (TemporalCoefficientSlice.ofFamilyDeriv p) :=
  ⟨p.continuous_constantDeriv.measurable,
    measurable_uncurry_of_continuous_of_measurable
      (u := fun a ξ ↦ p.profileDeriv a ξ)
      (fun ξ ↦ continuous_schwartz_eval ξ p.continuous_profileDeriv)
      (fun a ↦ (p.profileDeriv a).continuous.measurable)⟩

private theorem measurableSlice_const (c : ℂ) :
    measurableSlice (fun _ ↦ TemporalCoefficientSlice.const c) := by
  exact ⟨measurable_const, by simp only [TemporalCoefficientSlice.const, zero_apply]; exact measurable_const⟩

private theorem measurableSlice_add {p q : ℝ → TemporalCoefficientSlice}
    (hp : measurableSlice p) (hq : measurableSlice q) :
    measurableSlice (fun a ↦ (p a).add (q a)) :=
  ⟨hp.1.add hq.1, hp.2.add hq.2⟩

private theorem measurableSlice_scale {p : ℝ → TemporalCoefficientSlice}
    (hp : measurableSlice p) (c : ℂ) :
    measurableSlice (fun a ↦ (p a).scale c) :=
  ⟨hp.1.const_mul c, measurable_const.smul hp.2⟩

private theorem measurableSlice_sum {p : Fin 3 → ℝ → TemporalCoefficientSlice}
    (hp : ∀ i, measurableSlice (p i)) :
    measurableSlice (fun a ↦ TemporalCoefficientSlice.sum (fun i ↦ p i a)) := by
  refine ⟨Finset.measurable_sum Finset.univ (fun i _ ↦ (hp i).1), ?_⟩
  simpa only [TemporalCoefficientSlice.sum, sum_apply] using
    (Finset.measurable_sum Finset.univ (fun i _ ↦ (hp i).2))

private theorem measurableSlice_partial {p : ℝ → TemporalCoefficientSlice}
    (hp : measurableSlice p) (i : Fin 3) :
    measurableSlice (fun a ↦ (p a).spatialPartial i) := by
  refine ⟨measurable_const, ?_⟩
  have h :
      (fun ξ : Space ↦ inner ℝ ξ (e[i])).HasTemperateGrowth :=
    ((innerSL ℝ (E := Space)).flip (e[i])).hasTemperateGrowth
  change Measurable (fun z : ST ↦ (𝓕 (∂_{e[i]} (𝓕⁻ (p z.1).profile : S)) : S) z.2)
  simp_rw [SchwartzMap.fourier_lineDerivOp_eq, fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h]
  exact ((((innerSL ℝ (E := Space)).flip (e[i])).continuous.measurable.comp measurable_snd).smul hp.2).const_smul
    (2 * (Real.pi : ℂ) * Complex.I)

private theorem measurableSlice_mul {p q : ℝ → TemporalCoefficientSlice}
    (hp : measurableSlice p) (hq : measurableSlice q) :
    measurableSlice (fun a ↦ (p a).mul (q a)) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  let P (a : ℝ) : S := 𝓕⁻ (p a).profile
  let Q (a : ℝ) : S := 𝓕⁻ (q a).profile
  have hP : Measurable (fun z : ST ↦ P z.1 z.2) := by
    simpa only [P, SchwartzMap.fourierInv_coe] using
      (measurable_fourierInv_spatial_slices (u := fun a ξ ↦ (p a).profile ξ) hp.2)
  have hQ : Measurable (fun z : ST ↦ Q z.1 z.2) := by
    simpa only [Q, SchwartzMap.fourierInv_coe] using
      (measurable_fourierInv_spatial_slices (u := fun a ξ ↦ (q a).profile ξ) hq.2)
  have hm : Measurable (fun z : ST ↦
      (p z.1).constant • Q z.1 z.2 + (q z.1).constant • P z.1 z.2 + P z.1 z.2 • Q z.1 z.2) :=
    (((hp.1.comp measurable_fst).smul hQ).add ((hq.1.comp measurable_fst).smul hP)).add (hP.smul hQ)
  have he (a : ℝ) : ⇑((p a).constant • Q a + (q a).constant • P a +
      SchwartzMap.smulLeftCLM ℂ (P a : Space → ℂ) (Q a)) =
      fun x ↦ (p a).constant • Q a x + (q a).constant • P a x + P a x • Q a x := by
    funext x
    simp only [add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (P a).hasTemperateGrowth]
  change Measurable (fun z : ST ↦ (𝓕 ((p z.1).constant • Q z.1 + (q z.1).constant • P z.1 +
    SchwartzMap.smulLeftCLM ℂ (P z.1 : Space → ℂ) (Q z.1)) : S) z.2)
  simp_rw [SchwartzMap.fourier_coe, he]
  exact measurable_fourier_spatial_slices
    (u := fun a x ↦ (p a).constant • Q a x + (q a).constant • P a x + P a x • Q a x) hm

private theorem measurableSlice_t1 (b : ℝ) {p : Fin 3 → ℝ → TemporalCoefficientSlice}
    (hp : ∀ i, measurableSlice (p i)) (j : TemporalT1Index) :
    measurableSlice (fun a ↦ temporalT1Coefficients b (fun i ↦ p i a) j) := by
  cases j with
  | none =>
    exact measurableSlice_add (measurableSlice_sum fun i ↦ measurableSlice_partial (hp i) i)
      (measurableSlice_const _)
  | some i => exact measurableSlice_scale (hp i) _

private theorem measurableSlice_dt1 {p : Fin 3 → ℝ → TemporalCoefficientSlice}
    (hp : ∀ i, measurableSlice (p i)) (j : TemporalT1Index) :
    measurableSlice (fun a ↦ temporalDtT1Coefficients (fun i ↦ p i a) j) := by
  cases j with
  | none => exact measurableSlice_sum fun i ↦ measurableSlice_partial (hp i) i
  | some i => exact measurableSlice_scale (hp i) _

private theorem measurableSlice_t2 (b : ℝ) {p pt : Fin 3 → ℝ → TemporalCoefficientSlice}
    {g : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice} {w : ℝ → TemporalCoefficientSlice}
    (hp : ∀ i, measurableSlice (p i)) (hpt : ∀ i, measurableSlice (pt i))
    (hg : ∀ i j, measurableSlice (g i j)) (hw : measurableSlice w) (j : TemporalT2Index) :
    measurableSlice (fun a ↦ temporalT2Coefficients b (fun i ↦ p i a)
      (fun i ↦ pt i a) (fun i j ↦ g i j a) (w a) j) := by
  have hc : measurableSlice (fun a ↦ temporalTransportShift b (fun i ↦ p i a)) :=
    measurableSlice_add
      (measurableSlice_scale (measurableSlice_sum fun i ↦ measurableSlice_partial (hp i) i) _)
      (measurableSlice_const _)
  rcases j with ⟨i, j⟩ | (_ | j)
  · exact measurableSlice_add (measurableSlice_mul (hp i) (hp j)) (measurableSlice_scale (hg i j) _)
  · exact measurableSlice_add
      (measurableSlice_add
        (measurableSlice_scale (measurableSlice_sum fun i ↦ measurableSlice_partial (hpt i) i) _)
        (measurableSlice_sum fun i ↦ measurableSlice_mul (hp i) (measurableSlice_partial hc i)))
      (measurableSlice_add (measurableSlice_mul hc hc) hw)
  · exact measurableSlice_add
      (measurableSlice_add (hpt j) (measurableSlice_sum fun i ↦ measurableSlice_add
        (measurableSlice_mul (hp i) (measurableSlice_partial (hp j) i))
        (measurableSlice_scale (measurableSlice_partial (hg i j) i) _)))
      (measurableSlice_add (measurableSlice_mul (hp j) hc) (measurableSlice_mul hc (hp j)))

private theorem momentBounds_congr {c d : TemporalFourierCoefficient}
    {μ : Measure ℝ} {H : ℝ → ℝ} {levels : ℝ → Finset ℕ} {m : ℕ} {r B M R : ℝ}
    (he : ∀ᵐ a ∂μ, c.constant a = d.constant a ∧ ∀ ξ, c.kernel (a, ξ) = d.kernel (a, ξ))
    (hc : c.MomentBounds μ H levels m r B M R) :
    d.MomentBounds μ H levels m r B M R := by
  unfold TemporalFourierCoefficient.MomentBounds at *
  filter_upwards [he, hc] with a ha hca
  rw [← ha.1]
  simp_rw [← ha.2]
  exact hca

private theorem exactTerm_momentBounds {H : ℝ → ℝ} {T : Set ℝ}
    (u : TemporalPhysicalCoefficient H T) (is : List (Fin 3))
    (p : ℝ → TemporalCoefficientSlice) (hp : measurableSlice p)
    {μ : Measure ℝ} {levels : ℝ → Finset ℕ} {r B M R : ℝ}
    (ha : ∀ᵐ a ∂μ, a ∈ T)
    (he : ∀ a ∈ T, (p a).physical = u.value a)
    (hm : (u.toFourier is.length).MomentBounds μ H levels is.length r B M R) :
    (temporalExactFourierTerm is (fun a ↦ (p a).constant) (fun a ↦ (p a).profile) hp.1 hp.2).toTemporalFourierCoefficient.MomentBounds
      μ H levels is.length r B M R := by
  apply momentBounds_congr _ hm
  exact ha.mono fun a h ↦ u.toFourier_eq_slice h (p a) (he a h) is.length

private theorem cutoff_chart_ae (χ : S) {a : ℝ} {w : ℝ → L²} {wF : ST → ℂ}
    (hwF : ∀ᵐ t ∂ν[a], ⇑(w t) =ᵐ[dx] fun ξ ↦ wF (t, ξ)) :
    (∀ᵐ t ∂ν[a], ⇑(temporalPDECutoff 0 χ (w t)) =ᵐ[dx] fun ξ ↦
        (temporalPhysicalCutoffCoefficient χ).applyCutoff wF (t, ξ)) ∧
    chart[(temporalPhysicalCutoffCoefficient χ).applyCutoff wF] =ᵐ[ν[a]]
      fun t ↦ backwardBesselLower 2 (temporalPDECutoff 0 χ (w t)) := by
  have hfield := hwF.mono fun t ht ↦ by
    have hu : ⇑(w t) =ᵐ[dx] fun ξ ↦ ((japaneseBracket ξ ^ (0 : ℤ) : ℝ) : ℂ) * wF (t, ξ) := by
      simpa only [zpow_zero, Complex.ofReal_one, one_mul] using ht
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using
      temporalPDECutoff_fourier_profile 0 χ hu
  refine ⟨hfield, hfield.mono fun t ht ↦ ?_⟩
  have hl := (backwardBesselLower_ae 2 (temporalPDECutoff 0 χ (w t))).trans
    (ht.mono fun ξ hξ ↦ congrArg _ hξ)
  change ⇑(backwardBesselLower 2 (temporalPDECutoff 0 χ (w t))) =ᵐ[dx]
    (fun ξ ↦ temporalHnegTwoProfile ((temporalPhysicalCutoffCoefficient χ).applyCutoff wF) (t, ξ)) at hl
  exact Lp.ext ((jointSpatialSlice_ae ((Lp.memLp _).ae_eq hl)).trans hl.symm)


/-- The physical jet budget, start time, and temporal constant are uniform
over the schedules and over the late tails. On each tail the weighted level
inverse's contraction, reflection symmetry, and compact-test identity give the
localized field and velocity for a Hermitian source. The field is physical
multiplication by the cutoff, and both Fourier profiles use threshold `2 * C_b`. -/
theorem exists_weighted_level_temporal_estimate
    {h δ C_b b a₀ B₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hCb : 1 ≤ C_b) (ha₀ : 0 ≤ a₀)
    {Ksp Ω : Set Space} (hKsp : IsCompact Ksp)
    {B : ST → Space} {c W₀ : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → S} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : Measurable W₀)
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x e[i]) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {βInf βtInf : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hβ : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 2
      (fun a x ↦ B (a, x) i) (βInf i))
    (hβt : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hD : ∀ i j, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ d i j (a, x)) (dInf i j))
    (hPot : JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 0
      (fun a x ↦ W₀ (a, x)) WInf) :
    let H : ℝ → ℝ := sourceScheduleScale h δ
    let χC : Space → ℂ := fun x ↦ (χ x : ℂ)
    let χ₁ : S := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ (ε : ℕ → ℝ) (aMoment T Ctemporal : ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ aMoment ≤ T ∧ 0 ≤ Ctemporal ∧
      (∀ x, T < x → 1 < levelDelayLog h δ x) ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      (∀ x > aMoment,
        0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card →
        H x ≤ ε (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card) →
      ∀ a : ℝ, T ≤ a →
        ∀ (inverse : E[a] →L[ℝ] E[a]), ‖inverse‖ ≤ 1 →
        (∀ f : E[a], inverse (jointConjReflection ν[a] f) = jointConjReflection ν[a] (inverse f)) →
        (∀ (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)) (f : E[a]),
          let lhs : ST → ℂ := fun z ↦ ((weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b z)⁻¹ • inverse f z) *
            conj (weightedLevelTestFourier (weightedLevelWaveAdjoint (Ioi a ×ˢ Ω)
              (V := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1) hB hc hd p) z)
          let rhs : ST → ℂ := fun z ↦
            (weightedFourierSourceReciprocal (levelDelayLog h δ) (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹) z • f z) *
              conj (weightedLevelTestFourier (p : ST → ℝ) z)
          Integrable lhs (sourceTailMeasure a) ∧ Integrable rhs (sourceTailMeasure a) ∧
            (∫ z, (lhs z).re ∂sourceTailMeasure a) = ∫ z, (rhs z).re ∂sourceTailMeasure a) →
        ∀ {FF : ST → ℂ} (hF : MemLp (sourceX0Profile H
          (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹) FF) 2 (sourceTailMeasure a)),
        joint_hermitian_ae (sourceTailMeasure a) FF →
        let wF : ST → ℂ := fun z ↦ (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b z)⁻¹ •
          inverse (hF.toLp (sourceX0Profile H
            (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹) FF)) z
        let w : ℝ → L² := jointSpatialSlice wF
        let g : ℝ → L² := fun x ↦ temporalPDECutoff 0 χ₁ (w x)
        let gF : ST → ℂ := (temporalPhysicalCutoffCoefficient χ₁).applyCutoff wF
        ∃ (G u U : ℝ → L²) (V : ST → ℂ),
          Measurable V ∧
          (∀ᵐ x ∂ν[a], ⇑(g x) =ᵐ[dx] fun ξ ↦ gF (x, ξ)) ∧
          (∀ x, backwardBesselReconstruct 0 (g x) =
            TemperedDistribution.smulLeftCLM ℂ χC (backwardBesselReconstruct 0 (w x))) ∧
          (∀ x (p : S), Disjoint (tsupport (p : Space → ℂ)) (tsupport χ) →
            backwardBesselReconstruct 0 (g x) p = 0) ∧
          G =ᵐ[ν[a]] (fun x ↦ backwardBesselLower 2 (g x)) ∧
          (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
          (∀ᵐ x ∂ν[a], HasDerivAt G (u x) x) ∧
          (∀ᵐ x ∂ν[a], ⇑(u x) =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) ∧
          (∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r)) ∧
            MemLp U 2 (volume.restrict (Ioo a r))) ∧
          (∀ᵐ x ∂ν[a], ⇑(U x) =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ)⁻¹ • V (x, ξ)) ∧
          (∀ᵐ x ∂ν[a], backwardBesselLower 1 (U x) = u x) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • backwardBesselLower 2 (g x)) = -(∫ x, φ x • u x)) ∧
          MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 gF) 2 (sourceTailMeasure a) ∧
          MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 1 V) 2 (sourceTailMeasure a) ∧
          lpNorm (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 gF) 2 (sourceTailMeasure a) +
            lpNorm (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 1 V) 2 (sourceTailMeasure a) ≤
              Ctemporal * sourceX0 (sourceTailMeasure a) H (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹) FF := by
  intro H χC χ₁
  have hχeq : (χ₁ : Space → ℂ) = χC := rfl
  have hχΩ' : tsupport (χ₁ : Space → ℂ) ⊆ Ω := by
    rw [hχeq]
    apply (closure_mono (s := Function.support χC) (t := Function.support χ) ?_).trans hχΩ
    intro x hx hz
    exact hx (by simp only [χC, hz, Complex.ofReal_zero])
  have hH (x) (hx : x ∈ Ioi a₀) : H x ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hh (Real.exp_pos _), ?_⟩
    calc
      H x ≤ h * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (ha₀.trans hx.le))) hh.le
      _ ≤ 1 := by rwa [mul_one]
  have hsMid : C_b < C_b + C_b / 4 := lt_add_of_pos_right _ (by positivity)
  have hsOut : C_b + C_b / 4 < C_b + C_b / 4 + C_b / 4 :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨u₁, ud, u₂, D, M, ε, hDn, hMn, hε, _, hrepresent, hmom⟩ :=
    exists_temporalJet_momentBounds hKsp measurableSet_Ioi hH b hB.continuous.measurable
      (fun i j ↦ (hd i j).continuous.measurable) (W := fun a x ↦ W₀ (a, x))
      hW₀ hβ hβt hD hPot χ hχ hχc
      hsMid hsOut zero_lt_one 1 (fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
  have hHcont : Continuous H := by
    unfold H sourceScheduleScale
    fun_prop
  have hU : Continuous (fun x ↦ (H x ^ (2 : ℕ))⁻¹ * V₀ x) :=
    ((hHcont.pow 2).inv₀ (fun x ↦ pow_ne_zero 2 (mul_pos hh (Real.exp_pos _)).ne')).mul hV₀
  let aMoment := max a₀ (-Real.log (ε 0 / h) / δ)
  have haMoment : a₀ ≤ aMoment := le_max_left _ _
  have hstageZero (x : ℝ) (hx : aMoment < x) : H x ≤ ε 0 := by
    exact sourceScheduleScale_le_of_time_ge hh hδ (hε 0).1 ((le_max_right _ _).trans hx.le)
  let p := fun i a ↦ TemporalCoefficientSlice.ofFamily (v i) a
  let pt := fun i a ↦ TemporalCoefficientSlice.ofFamilyDeriv (v i) a
  let q := fun i j a ↦ TemporalCoefficientSlice.ofFamily (m i j) a
  let z := fun a ↦ TemporalCoefficientSlice.mk (Wconst a) (Vprofile a)
  let C₁ := fun j a ↦ temporalT1Coefficients b (fun i ↦ p i a) j
  let Cd := fun j a ↦ temporalDtT1Coefficients (fun i ↦ pt i a) j
  let C₂ := fun j a ↦ temporalT2Coefficients b (fun i ↦ p i a)
    (fun i ↦ pt i a) (fun i j ↦ q i j a) (z a) j
  have hm₁ (j) : measurableSlice (C₁ j) :=
    measurableSlice_t1 b (fun i ↦ measurableSlice_family (v i)) j
  have hmd (j) : measurableSlice (Cd j) :=
    measurableSlice_dt1 (fun i ↦ measurableSlice_family_deriv (v i)) j
  have hm₂ (j) : measurableSlice (C₂ j) :=
    measurableSlice_t2 b (fun i ↦ measurableSlice_family (v i))
      (fun i ↦ measurableSlice_family_deriv (v i)) (fun i j ↦ measurableSlice_family (m i j))
      ⟨hWconst.measurable, measurable_uncurry_of_continuous_of_measurable
        (u := fun a ξ ↦ Vprofile a ξ) (fun ξ ↦ continuous_schwartz_eval ξ hVprofile)
        (fun a ↦ (Vprofile a).continuous.measurable)⟩ j
  let T₁ := fun j ↦ temporalExactFourierTerm (temporalT1Derivatives j)
    (fun a ↦ (C₁ j a).constant) (fun a ↦ (C₁ j a).profile) (hm₁ j).1 (hm₁ j).2
  let Td := fun j ↦ temporalExactFourierTerm (temporalT1Derivatives j)
    (fun a ↦ (Cd j a).constant) (fun a ↦ (Cd j a).profile) (hmd j).1 (hmd j).2
  let T₂ := fun j ↦ temporalExactFourierTerm (temporalT2Derivatives j)
    (fun a ↦ (C₂ j a).constant) (fun a ↦ (C₂ j a).profile) (hm₂ j).1 (hm₂ j).2
  obtain ⟨hC, T₀, hT₀, hMomT, hest⟩ :=
    exists_temporal_scheduled_estimate_uniform (b := aMoment) Finset.univ Finset.univ Finset.univ
      T₁ Td T₂ (temporalPhysicalCutoffCoefficient χ₁) V₀ hh hh₁ hδ hCb hDn hMn zero_le_one
      hV₀.measurable hB₀ hVbound
      (fun j _ ↦ temporalT1Derivatives_length_le j) (fun j _ ↦ temporalT1Derivatives_length_le j)
      (fun j _ ↦ temporalT2Derivatives_length_le j)
  let T := max T₀ ((1 - Real.log h⁻¹) / δ)
  refine ⟨ε, aMoment, T, _, hε, haMoment, hMomT.trans (le_max_left _ _), hC, ?_, ?_⟩
  · intro x hx
    have hlog := (div_lt_iff₀ hδ).mp ((le_max_right T₀ _).trans_lt hx)
    rw [levelDelayLog_eq hh]
    linarith only [hlog]
  intro A t K hSchedule ht hA hgap hK₀ hK hcap hbudget
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule
  have hscale (x : ℝ) (hx : aMoment < x) : H x ≤ ε (levels x).card := by
    by_cases hcount : 0 < (levels x).card
    · exact hbudget x hx hcount
    · rw [Nat.eq_zero_of_not_pos hcount]
      exact hstageZero x hx
  have haet : ∀ᵐ a ∂ν[aMoment], a ∈ Ioi a₀ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ haMoment.trans_lt ha
  obtain ⟨h₁, hdt, h₂, hcut⟩ := hmom ν[aMoment] levels (R := 1)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦
      ⟨haMoment.trans_lt ha, hscale a ha, by simpa only [pow_one] using (hH a (haMoment.trans_lt ha)).2⟩)
  have hrep (a) (ha : a ∈ Ioi a₀) :=
    hrepresent a ha (fun i ↦ p i a) (fun i ↦ pt i a) (fun i j ↦ q i j a) (z a)
      (fun i ↦ funext (hmatch a i)) (fun i ↦ funext (hmatchDeriv a i))
      (fun i j ↦ funext (hmetric a j i)) (funext (hW a))
  have hr₁ : (C_b + C_b / 4 - C_b) * 1 = C_b / 4 := by ring
  have hr₂ : (C_b + C_b / 4 + C_b / 4 - (C_b + C_b / 4)) * 1 = C_b / 4 := by ring
  simp only [hr₁] at h₁ hdt h₂
  simp only [hr₂] at hcut
  have hcut' : (temporalPhysicalCutoffCoefficient χ₁).MomentBounds
      ν[aMoment] H levels 0 (C_b / 4) D M 1 := by
    refine momentBounds_congr (.of_forall fun a ↦ ⟨?_, fun ξ ↦ ?_⟩) hcut
    · exact (TemporalPhysicalCoefficient.ofCutoff_toFourier χ hχ hχc hH a 0).1
    · rw [(TemporalPhysicalCoefficient.ofCutoff_toFourier χ hχ hχc hH a ξ).2]
      simp only [temporalPhysicalCutoffCoefficient, SchwartzMap.fourier_coe, hχeq, χC]
  have hscheduled := hest hSchedule ht hA hgap hK₀ hK hcap
    (fun j _ ↦ exactTerm_momentBounds (u₁ j) _ (C₁ j) (hm₁ j) haet
      (fun a ha ↦ (hrep a ha).1 j) (h₁ j))
    (fun j _ ↦ exactTerm_momentBounds (ud j) _ (Cd j) (hmd j) haet
      (fun a ha ↦ (hrep a ha).2.1 j) (hdt j))
    (fun j _ ↦ exactTerm_momentBounds (u₂ j) _ (C₂ j) (hm₂ j) haet
      (fun a ha ↦ (hrep a ha).2.2 j) (h₂ j)) hcut'
  intro a ha inverse hInv hComm hPair FF hF hReal wF w g gF
  let f := hF.toLp (sourceX0Profile H
    (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹) FF)
  have haNonneg : 0 ≤ a := hT₀.trans ((le_max_left _ _).trans ha)
  have hLate (x : ℝ) (hx : a < x) : 1 ≤ levelDelayLog h δ x := by
    have hlog := (div_lt_iff₀ hδ).mp ((le_max_right T₀ _).trans_lt (ha.trans_lt hx))
    rw [levelDelayLog_eq hh]
    linarith only [hlog]
  obtain ⟨_, hw, hwNorm⟩ := weighted_level_temporal_input hSchedule
    (fun x hx ↦ zero_lt_one.trans_le (hLate x hx)) inverse hInv hF
  rw [one_mul] at hwNorm
  have heq := weighted_level_temporal_weak_second hSchedule ht hA hδ haNonneg hLate
    v m χ₁ hχΩ' V₀ hWconst hVprofile hU hB hc hd hmatch hmatchDeriv hhalf hhalfDeriv hmetric hW
    (fun j ↦ (hm₁ j).1) (fun j ↦ (hm₁ j).2)
    (fun j ↦ (hmd j).1) (fun j ↦ (hmd j).2)
    (fun j ↦ (hm₂ j).1) (fun j ↦ (hm₂ j).2) hV inverse hComm hF hReal
    (fun p ↦ hPair p f)
  obtain ⟨_, G, V, hVm, hu, huloc, hdu, hG, hGac, hGd, hgm, hvm, hnorm'⟩ :=
    hscheduled a ((le_max_left _ _).trans ha) hF hw hwNorm heq
  have hwLp : MemLp wF 2 (sourceTailMeasure a) :=
    (memLp_sourceMinusWeight_decode (K := K) (C := C_b) (h := h) ht hA hSchedule
      (show 0 ≤ 100 * δ by positivity) hδ.le haNonneg (inverse f)).1
  have hwF := (memLp_jointSpatialSlice hwLp).2.1
  have hPhysical (x : ℝ) : backwardBesselReconstruct 0 (g x) =
      TemperedDistribution.smulLeftCLM ℂ χC (backwardBesselReconstruct 0 (w x)) := by
    simpa only [g, hχeq, Int.cast_zero] using
      backwardBesselReconstruct_temporalPDECutoff 0 χ₁ (w x)
  have hSupport (x : ℝ) (p : S)
      (hp : Disjoint (tsupport (p : Space → ℂ)) (tsupport χ)) :
      backwardBesselReconstruct 0 (g x) p = 0 := by
    rw [hPhysical, TemperedDistribution.smulLeftCLM_apply_apply]
    have hz : SchwartzMap.smulLeftCLM ℂ χC p = 0 := by
      ext y
      have hχgrowth : χC.HasTemperateGrowth := hχeq ▸ χ₁.hasTemperateGrowth
      rw [SchwartzMap.smulLeftCLM_apply_apply hχgrowth, zero_apply]
      by_cases hy : y ∈ tsupport (p : Space → ℂ)
      · have hny : y ∉ tsupport χ := fun hc ↦ Set.disjoint_left.mp hp hy hc
        simp only [χC, image_eq_zero_of_notMem_tsupport hny, Complex.ofReal_zero, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
    rw [hz, map_zero]
  obtain ⟨hgF, hg⟩ := cutoff_chart_ae χ₁ hwF
  obtain ⟨U, hUloc, hUF, hUlower⟩ := temporal_hneg_one_velocity_of_weighted hSchedule ht hh
    (show 0 ≤ 100 * δ by positivity) hδ.le haNonneg hVm hvm hu
  refine ⟨G, _, U, V, hVm, hgF, hPhysical, hSupport, hG.trans hg,
    hGac, hGd, hu, fun r hr ↦ ⟨huloc r hr, hUloc r hr⟩, hUF, hUlower, ?_, hgm, hvm, hnorm'⟩
  intro φ hφ hφc hφs
  have htest := hdu φ hφ hφc hφs
  have he : (fun x ↦ deriv φ x • chart[gF] x) =ᵐ[volume]
      fun x ↦ deriv φ x • backwardBesselLower 2 (g x) := by
    have hg' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioi a →
        chart[gF] x = backwardBesselLower 2 (g x) :=
      (ae_restrict_iff' measurableSet_Ioi).mp hg
    filter_upwards [hg'] with x hx
    by_cases hxa : x ∈ Ioi a
    · rw [hx hxa]
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hx' ↦ hxa (hφs (tsupport_deriv_subset hx'))), zero_smul, zero_smul]
  rwa [← integral_congr_ae he]


end NLW

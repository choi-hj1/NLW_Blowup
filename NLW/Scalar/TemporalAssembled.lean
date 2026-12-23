module

public import NLW.Scalar.TemporalPhysicalEquation
public import NLW.Scalar.TemporalScheduledEstimate
public import NLW.Scalar.TemporalJetMoments
public import NLW.Scalar.JoinLowVelocity

import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.BackwardTestCoordinates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The localized temporal estimate from the physical equation

The coefficient budget is chosen before the activation schedule. The same
estimate then applies to every late start on a schedule meeting that budget.
-/

public section

noncomputable section

open Filter FourierTransform LineDeriv MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "S" => 𝓢(Space, ℂ)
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


/-- The moving velocity weight controls the order-minus-one Fourier
coordinates on each bounded interval of the late tail. Lowering these
coordinates once gives the same velocity as the order-minus-two chart. -/
theorem temporal_hneg_one_velocity_of_weighted
    {A t K : ℕ → ℝ} {γ h δ s a : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {V : ST → ℂ} (hV : Measurable V)
    (hbound : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s 1 V) 2 (sourceTailMeasure a))
    {u : ℝ → L²}
    (hu : ∀ᵐ x ∂ν[a], ⇑(u x) =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) :
    ∃ U : ℝ → L²,
      (∀ r, a < r → MemLp U 2 (volume.restrict (Ioo a r))) ∧
      (∀ᵐ x ∂ν[a], ⇑(U x) =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ)⁻¹ • V (x, ξ)) ∧
      (∀ᵐ x ∂ν[a], backwardBesselLower 1 (U x) = u x) := by
  let P := fun z : ST ↦ (japaneseBracket z.2)⁻¹ • V z
  have hP : Measurable P :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv.smul hV
  let U := jointSpatialSlice P
  have hloc (r : ℝ) :
      MemLp U 2 (volume.restrict (Ioo a r)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a r), ⇑(U x) =ᵐ[dx] fun ξ ↦ P (x, ξ)) := by
    let ν := (volume : Measure ℝ).restrict (Ioo a r)
    let C := 1 + (sourceScheduleScale h δ r)⁻¹
    have hμ : ν.prod dx ≤ sourceTailMeasure a :=
      Measure.prod_mono (Measure.restrict_mono_set volume Ioo_subset_Ioi_self) le_rfl
    have hM := (hbound.mono_measure hμ).const_smul C
    have hPL : MemLp P 2 (ν.prod dx) := by
      refine hM.mono hP.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := a) (b := r)))]
        with z hz
      let freq := japaneseBracket z.2
      let M := sourceTemporalMultiplier h δ z.1 freq
      let W := smoothScheduleWeight hB t K γ h δ s z.1 freq
      have hH (x : ℝ) : 0 < sourceScheduleScale h δ x := mul_pos hh (Real.exp_pos _)
      have hfreq : 0 < freq := japaneseBracket_pos z.2
      have hMpos : 0 < M := add_pos hfreq (inv_pos.mpr (hH _))
      have hC : 0 ≤ C := add_nonneg zero_le_one (inv_nonneg.mpr (hH _).le)
      have hHle : sourceScheduleScale h δ r ≤ sourceScheduleScale h δ z.1 :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp_of_le (mul_le_mul_of_nonpos_left hz.2.le (neg_nonpos.mpr hδ))) hh.le
      have hInv := (inv_le_inv₀ (hH z.1) (hH r)).mpr hHle
      have hMle : M ≤ freq * C := by
        change freq + (sourceScheduleScale h δ z.1)⁻¹ ≤ freq * C
        rw [show freq * C = freq + freq * (sourceScheduleScale h δ r)⁻¹ by dsimp only [C]; ring]
        exact add_le_add_right (hInv.trans (le_mul_of_one_le_left
          (inv_nonneg.mpr (hH r).le) (one_le_japaneseBracket z.2))) _
      have hW : 1 ≤ W := (smoothScheduleWeight_mem_Icc hB ht hγ hδ (ha.trans hz.1.le)).1
      have hratio : freq⁻¹ ≤ C * (W * M⁻¹) := by
        calc
          freq⁻¹ ≤ C * M⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hMpos,
              mul_comm, ← div_eq_mul_inv, div_le_iff₀ hfreq, mul_comm]
            exact hMle
          _ ≤ C * (W * M⁻¹) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_nonneg.mpr hMpos.le) hW) hC
      change ‖freq⁻¹ • V z‖ ≤ ‖C • ((W * M⁻¹ ^ (1 : ℕ)) • V z)‖
      rw [pow_one, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hfreq.le), Real.norm_of_nonneg hC,
        Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hW) (inv_nonneg.mpr hMpos.le)),
        ← mul_assoc C]
      exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    obtain ⟨hU, hslice, _⟩ := memLp_jointSpatialSlice hPL
    exact ⟨hU, hslice⟩
  have hslice : ∀ᵐ x ∂ν[a], ⇑(U x) =ᵐ[dx] fun ξ ↦ P (x, ξ) := by
    have hUnion : (⋃ n : ℕ, Ioo a (a + (n : ℝ) + 1)) = Ioi a := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact hn.1
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
        exact mem_iUnion.mpr ⟨n, hx, by linarith⟩
    rw [← hUnion, ae_restrict_iUnion_iff]
    exact fun n ↦ (hloc (a + (n : ℝ) + 1)).2
  refine ⟨U, fun r _ ↦ (hloc r).1, hslice, ?_⟩
  filter_upwards [hslice, hu] with x hx hux
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae 1 (U x), hx, hux] with ξ hξ hUξ huξ
  rw [hξ, huξ]
  change (japaneseBracket ξ ^ (- (1 : ℤ))) • U x ξ =
    (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)
  rw [hUξ]
  simp only [P, zpow_neg, zpow_one, smul_smul, pow_two, mul_inv]

/-- The physical adjoint wave identity and the global weighted bound give the
localized field and weak velocity estimate at threshold `2 * C_b`. A scale
budget is chosen from the physical spatial jets before any schedule is fixed.
For every schedule satisfying that budget the bound holds uniformly over all
sufficiently late starts. The absolutely continuous curve represents the
actual cutoff of the input wave in the order-minus-two chart. -/
theorem exists_temporal_assembled_estimate
    {h δ C_b Cw b a₀ B₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hCb : 1 ≤ C_b) (hCw : 0 ≤ Cw) (ha₀ : 0 ≤ a₀)
    {Ksp Ω : Set Space} (hKsp : IsCompact Ksp)
    {B : ST → Space} {c W₀ : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → S} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : Measurable W₀)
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
    let H := sourceScheduleScale h δ
    let χC : Space → ℂ := fun x ↦ (χ x : ℂ)
    let χ₁ : S := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      ∀ aₛ, a₀ ≤ aₛ →
      (∀ x, aₛ < x → H x ≤ ε (sourceActiveLevels
        (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card) →
      let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ
      let Wplus := fun z : ST ↦
        smoothScheduleWeight hSchedule t K (100 * δ) h δ C_b⁻¹ z.1 (japaneseBracket z.2)
      ∃ T C : ℝ, aₛ ≤ T ∧ 0 ≤ C ∧ (∀ x, T < x → 1 < Real.log (H x)⁻¹) ∧
      ∀ a, T ≤ a →
      ∀ {w F : ℝ → L²} {wF FF : ST → ℂ},
        LocallyIntegrable w ν[a] → LocallyIntegrable F ν[a] →
        (∀ᵐ t ∂ν[a], ⇑(w t) =ᵐ[dx] fun ξ ↦ wF (t, ξ)) →
        (∀ᵐ t ∂ν[a], ⇑(F t) =ᵐ[dx] fun ξ ↦ ((japaneseBracket ξ ^ (-1 : ℤ) : ℝ) : ℂ) * FF (t, ξ)) →
        MemLp (sourceX0Profile H Wplus FF) 2 (sourceTailMeasure a) →
        MemLp (W C_b 0 wF) 2 (sourceTailMeasure a) →
        lpNorm (W C_b 0 wF) 2 (sourceTailMeasure a) ≤ Cw * sourceX0 (sourceTailMeasure a) H Wplus FF →
        (∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
          tsupport p ⊆ Ioi a ×ˢ Ω →
          (∫ t in Ioi a, backwardBesselReconstruct 0 (w t)
            (backwardTestWave_schwartzSlice hB hc hd hp hpc t)) =
          ∫ t in Ioi a,
            physicalHnegOneSlice (F t) (weightedPhysicalTestSlice p hp hpc t) -
              backwardBesselReconstruct (-2)
                (backwardBesselCoefficient (-2) (Wconst t + ((H t ^ (2 : ℕ))⁻¹ * V₀ t : ℝ))
                  (Vprofile t) (backwardBesselLower 2 (w t))) (weightedPhysicalTestSlice p hp hpc t)) →
        let g := fun x ↦ temporalPDECutoff 0 χ₁ (w x)
        let gF := (temporalPhysicalCutoffCoefficient χ₁).applyCutoff wF
        ∃ (G u U : ℝ → L²) (V : ST → ℂ),
          Measurable V ∧
          (∀ᵐ x ∂ν[a], ⇑(g x) =ᵐ[dx] fun ξ ↦ gF (x, ξ)) ∧
          (∀ᵐ x ∂ν[a], backwardBesselReconstruct 0 (g x) =
            TemperedDistribution.smulLeftCLM ℂ χC (backwardBesselReconstruct 0 (w x))) ∧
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
          MemLp (W (2 * C_b) 0 gF) 2 (sourceTailMeasure a) ∧
          MemLp (W (2 * C_b) 1 V) 2 (sourceTailMeasure a) ∧
          lpNorm (W (2 * C_b) 0 gF) 2 (sourceTailMeasure a) +
            lpNorm (W (2 * C_b) 1 V) 2 (sourceTailMeasure a) ≤
              C * sourceX0 (sourceTailMeasure a) H Wplus FF := by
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
  refine ⟨ε, hε, ?_⟩
  intro A t K hSchedule ht hA hgap hK₀ hK hcap aₛ haₛ hbudget W Wplus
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
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule
  have haet : ∀ᵐ a ∂ν[aₛ], a ∈ Ioi a₀ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ haₛ.trans_lt ha
  obtain ⟨h₁, hdt, h₂, hcut⟩ := hmom ν[aₛ] levels (R := 1)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦
      ⟨haₛ.trans_lt ha, hbudget a ha, by simpa only [pow_one] using (hH a (haₛ.trans_lt ha)).2⟩)
  have hrep (a) (ha : a ∈ Ioi a₀) :=
    hrepresent a ha (fun i ↦ p i a) (fun i ↦ pt i a) (fun i j ↦ q i j a) (z a)
      (fun i ↦ funext (hmatch a i)) (fun i ↦ funext (hmatchDeriv a i))
      (fun i j ↦ funext (hmetric a j i)) (funext (hW a))
  have hr₁ : (C_b + C_b / 4 - C_b) * 1 = C_b / 4 := by ring
  have hr₂ : (C_b + C_b / 4 + C_b / 4 - (C_b + C_b / 4)) * 1 = C_b / 4 := by ring
  simp only [hr₁] at h₁ hdt h₂
  simp only [hr₂] at hcut
  have hcut' : (temporalPhysicalCutoffCoefficient χ₁).MomentBounds
      ν[aₛ] H levels 0 (C_b / 4) D M 1 := by
    refine momentBounds_congr (.of_forall fun a ↦ ⟨?_, fun ξ ↦ ?_⟩) hcut
    · exact (TemporalPhysicalCoefficient.ofCutoff_toFourier χ hχ hχc hH a 0).1
    · rw [(TemporalPhysicalCoefficient.ofCutoff_toFourier χ hχ hχc hH a ξ).2]
      simp only [temporalPhysicalCutoffCoefficient, SchwartzMap.fourier_coe, hχeq, χC]
  obtain ⟨T, C, _, hT, hC, hest⟩ :=
    exists_temporal_scheduled_estimate Finset.univ Finset.univ Finset.univ
      T₁ Td T₂ (temporalPhysicalCutoffCoefficient χ₁) V₀ hSchedule ht hA hgap hK₀ hK hcap
      hh hh₁ hδ hCb hDn hMn zero_le_one hV₀.measurable hB₀ hVbound
      (fun j _ ↦ temporalT1Derivatives_length_le j) (fun j _ ↦ temporalT1Derivatives_length_le j)
      (fun j _ ↦ temporalT2Derivatives_length_le j) hCw
      (fun j _ ↦ exactTerm_momentBounds (u₁ j) _ (C₁ j) (hm₁ j) haet
        (fun a ha ↦ (hrep a ha).1 j) (h₁ j))
      (fun j _ ↦ exactTerm_momentBounds (ud j) _ (Cd j) (hmd j) haet
        (fun a ha ↦ (hrep a ha).2.1 j) (hdt j))
      (fun j _ ↦ exactTerm_momentBounds (u₂ j) _ (C₂ j) (hm₂ j) haet
        (fun a ha ↦ (hrep a ha).2.2 j) (h₂ j)) hcut'
  let Tlate := max T ((1 - Real.log h⁻¹) / δ)
  refine ⟨Tlate, C, hT.trans (le_max_left _ _), hC, ?_, ?_⟩
  · intro x hx
    have hlog := (div_lt_iff₀ hδ).mp ((le_max_right T _).trans_lt hx)
    change 1 < Real.log (sourceScheduleScale h δ x)⁻¹
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hlog]
  intro a ha w F wF FF hw hF hwF hFF hfm hwm hnorm hweak g gF
  have hTa : T ≤ a := (le_max_left _ _).trans ha
  have hHcont : Continuous H := by
    unfold H sourceScheduleScale
    fun_prop
  have hU : Continuous (fun x ↦ (H x ^ (2 : ℕ))⁻¹ * V₀ x) :=
    ((hHcont.pow 2).inv₀ (fun x ↦ pow_ne_zero 2 (mul_pos hh (Real.exp_pos _)).ne')).mul hV₀
  have heq := temporal_physical_weak_second v m χ₁ hχΩ' H V₀ hWconst hVprofile hU
    hB hc hd hmatch hmatchDeriv hhalf hhalfDeriv hmetric hW
    (fun j ↦ (hm₁ j).1) (fun j ↦ (hm₁ j).2)
    (fun j ↦ (hmd j).1) (fun j ↦ (hmd j).2)
    (fun j ↦ (hm₂ j).1) (fun j ↦ (hm₂ j).2) hw hF hwF hFF hweak
  obtain ⟨k, G, V, hVm, hu, huloc, hdu, hG, hGac, hGd, hgm, hvm, hnorm'⟩ :=
    hest a hTa hfm hwm hnorm heq
  obtain ⟨hgF, hg⟩ := cutoff_chart_ae χ₁ hwF
  obtain ⟨U, hUloc, hUF, hUlower⟩ := temporal_hneg_one_velocity_of_weighted hSchedule ht hh
    (show 0 ≤ 100 * δ by positivity) hδ.le (ha₀.trans (haₛ.trans (hT.trans hTa))) hVm hvm hu
  refine ⟨G, _, U, V, hVm, hgF, .of_forall (fun x ↦ ?_), hG.trans hg,
    hGac, hGd, hu, fun r hr ↦ ⟨huloc r hr, hUloc r hr⟩, hUF, hUlower, ?_, hgm, hvm, hnorm'⟩
  · simpa only [g, hχeq, Int.cast_zero] using
      backwardBesselReconstruct_temporalPDECutoff 0 χ₁ (w x)
  · intro φ hφ hφc hφs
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


section JoinVelocity

open scoped ComplexConjugate Topology

local notation "Tests" => spacetimeTests Space
local notation "S'" => 𝓢'(Space, ℂ)
local notation "⟪" x ", " y "⟫" => inner ℂ x y

private theorem reconstruct_zero_distribution (w : L²) :
    backwardBesselReconstruct 0 w = 𝓕⁻ (w : S') := by
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
    ← Lp.fourierInv_toTemperedDistribution_eq] using besselPotential_backwardBesselReconstruct 0 w

private theorem inverse_fourier_conj (f : Space → ℂ) (ξ : Space) :
    𝓕⁻ (fun x ↦ conj (f x)) ξ = conj (𝓕 f ξ) := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

private theorem reconstruct_pair_eq_inner {p q : ST → ℂ}
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q)
    (hpq : ∀ z, p z = conj (q z)) (t : ℝ) (u : L²) (φ : S)
    (hφ : ∀ x, φ x = p (t, x)) :
    backwardBesselReconstruct (-2) u φ = ⟪backwardTestCoordinates 2 hq hqc t, u⟫ := by
  have hrec : backwardBesselReconstruct (-2) u =
      TemperedDistribution.besselPotential Space ℂ (-(-2 : ℝ)) (𝓕⁻ (u : S')) := by
    symm
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff (-2 : ℝ) _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  rw [hrec, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, L2.inner_def]
  have hweight : (fun ξ : Space ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have he : (fun ξ : Space ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(-2 : ℝ) / 2) : ℝ) : ℂ)) =
      fun ξ : Space ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [neg_neg, div_self (show (2 : ℝ) ≠ 0 by norm_num), Real.rpow_one]
  rw [he]
  apply integral_congr_ae
  filter_upwards [backwardTestCoordinates_ae 2 hq hqc t] with ξ hξ
  have hφeq : (φ : Space → ℂ) = fun x ↦ conj (backwardTestSlice hq hqc t x) := by
    funext x
    rw [hφ, hpq, backwardTestSlice_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hweight, RCLike.inner_apply, hξ, smul_eq_mul,
    SchwartzMap.fourierInv_coe, hφeq, inverse_fourier_conj, ← SchwartzMap.fourier_coe,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hj : japaneseBracket ξ ^ (2 : ℤ) = 1 + ‖ξ‖ ^ 2 := by
    simp only [japaneseBracket, zpow_ofNat]
    exact Real.sq_sqrt (show 0 ≤ (1 : ℝ) + ‖ξ‖ ^ 2 from add_nonneg zero_le_one (sq_nonneg _))
  rw [hj, smul_eq_mul, mul_comm]

private theorem absolutelyContinuous_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ℝ → E} {g : ℝ → F} {a r : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a r) (hg : AbsolutelyContinuousOnInterval g a r) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a r := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (by simpa only [add_zero] using hf.add hg)
  exact .of_forall fun I ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem absolutelyContinuous_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X Y : ℝ → E} {a r : ℝ}
    (hY : AbsolutelyContinuousOnInterval Y a r) (hX : AbsolutelyContinuousOnInterval X a r) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪Y t, X t⟫) a r := by
  have hYX := absolutelyContinuous_prod hY hX
  obtain ⟨M, hM⟩ := hYX.exists_bound
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a left_mem_uIcc)
  have hlip : LipschitzOnWith ⟨M + M, add_nonneg hM₀ hM₀⟩
      (fun p : E × E ↦ ⟪p.1, p.2⟫) (Metric.closedBall 0 M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : ‖x‖ ≤ M := mem_closedBall_zero_iff.mp hx
    have hy' : ‖y‖ ≤ M := mem_closedBall_zero_iff.mp hy
    have hx1 : ‖x.1‖ ≤ M := (norm_fst_le x).trans hx'
    have hy2 : ‖y.2‖ ≤ M := (norm_snd_le y).trans hy'
    have he : ⟪x.1, x.2⟫ - ⟪y.1, y.2⟫ =
        ⟪x.1, x.2 - y.2⟫ + ⟪x.1 - y.1, y.2⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    change _ ≤ (M + M) * ‖x - y‖
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul hx1 (norm_snd_le (x - y)) (norm_nonneg _) hM₀))
      ((norm_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul hy2 (norm_fst_le (x - y)) (norm_nonneg _) hM₀)))
  have hmap : MapsTo (fun t ↦ (Y t, X t)) (uIcc a r) (Metric.closedBall 0 M) :=
    fun t ht ↦ mem_closedBall_zero_iff.mpr (hM t ht)
  exact hlip.comp_absolutelyContinuousOnInterval (g := fun t ↦ (Y t, X t)) hmap hYX

private theorem integral_inner_deriv_eq_zero {X Y X' Y' : ℝ → L²} {a r : ℝ} (har : a < r)
    (hX : AbsolutelyContinuousOnInterval X a r) (hY : AbsolutelyContinuousOnInterval Y a r)
    (hXd : ∀ᵐ t ∂(volume.restrict (Ioo a r)), HasDerivAt X (X' t) t)
    (hYd : ∀ t, HasDerivAt Y (Y' t) t)
    (hleft : Y a = 0) (hright : Y r = 0)
    (hi₁ : IntegrableOn (fun t ↦ ⟪Y t, X' t⟫) (Ioo a r))
    (hi₂ : IntegrableOn (fun t ↦ ⟪Y' t, X t⟫) (Ioo a r)) :
    (∫ t in Ioo a r, ⟪Y' t, X t⟫) = -(∫ t in Ioo a r, ⟪Y t, X' t⟫) := by
  let P : ℝ → ℂ := fun t ↦ ⟪Y t, X t⟫
  let D : ℝ → ℂ := fun t ↦ ⟪Y t, X' t⟫ + ⟪Y' t, X t⟫
  have hPac : AbsolutelyContinuousOnInterval P a r := absolutelyContinuous_inner hY hX
  have hpd : ∀ᵐ t ∂(volume.restrict (Ioo a r)), HasDerivAt P (D t) t :=
    hXd.mono fun t h ↦ (hYd t).inner ℂ h
  have hd : IntegrableOn D (Ioo a r) := hi₁.add hi₂
  have hz : (∫ t in Ioo a r, D t) = 0 := by
    apply Complex.ext
    · have hac : AbsolutelyContinuousOnInterval (fun t ↦ (P t).re) a r :=
        Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hPac
      have he : (fun t ↦ deriv (fun s ↦ (P s).re) t) =ᵐ[volume.restrict (Ioo a r)]
          (fun t ↦ (D t).re) :=
        hpd.mono fun t ht ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv
      have h := hac.integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le har.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae he] at h
      calc
        _ = ∫ t in Ioo a r, (D t).re := (integral_re (𝕜 := ℂ) hd).symm
        _ = _ := by simpa only [P, hleft, hright, inner_zero_left, Complex.zero_re, sub_zero] using h
    · have hac : AbsolutelyContinuousOnInterval (fun t ↦ (P t).im) a r :=
        Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hPac
      have he : (fun t ↦ deriv (fun s ↦ (P s).im) t) =ᵐ[volume.restrict (Ioo a r)]
          (fun t ↦ (D t).im) :=
        hpd.mono fun t ht ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv
      have h := hac.integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le har.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae he] at h
      calc
        _ = ∫ t in Ioo a r, (D t).im := (integral_im (𝕜 := ℂ) hd).symm
        _ = _ := by simpa only [P, hleft, hright, inner_zero_left, Complex.zero_im, sub_zero] using h
  dsimp only [D] at hz
  rw [integral_add hi₁ hi₂] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)


/-- A velocity in the order-minus-one Fourier chart yields the spacetime test
identity and integrability required by `joinLowVelocity_weak_test_identity`.
The field is represented in order zero and differentiation takes place in
the order-minus-two chart. -/
theorem temporal_velocity_join_tests {a : ℝ} {g G u U : ℝ → L²}
    (hG : G =ᵐ[ν[a]] fun t ↦ backwardBesselLower 2 (g t))
    (hac : ∀ r, a < r → AbsolutelyContinuousOnInterval G a r)
    (hder : ∀ᵐ t ∂ν[a], HasDerivAt G (u t) t)
    (huloc : ∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r)))
    (hU : ∀ᵐ t ∂ν[a], backwardBesselLower 1 (U t) = u t)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    let P := fun t ↦ (𝓕⁻ (g t : S')) (joinSpatialTestSlice f t)
    let Q := fun t ↦ physicalHnegOneSlice (U t) (joinSpatialTestSlice f t)
    let Pd := fun t ↦ (𝓕⁻ (g t : S')) (joinSpatialTestSlice (spacetimeTestDt f) t)
    Integrable P ν[a] ∧ Integrable Q ν[a] ∧ (∫ t in Ioi a, Pd t) = -(∫ t in Ioi a, Q t) := by
  intro P Q Pd
  let q : ST → ℂ := fun z ↦ conj (f.val z)
  have hq : ContDiff ℝ ∞ q := Complex.conjCLE.contDiff.comp f.property.1
  have hqc : HasCompactSupport q := f.property.2.comp_left (map_zero _)
  have hsupp : tsupport q ⊆ tsupport (f : ST → ℂ) :=
    closure_mono (fun z hz hn ↦ hz (by dsimp only [q]; rw [hn, map_zero]))
  have hsupportD : tsupport (backwardTestTimeDeriv q) ⊆ tsupport q :=
    tsupport_fderiv_apply_subset ℝ (1, 0)
  obtain ⟨r₀, hr₀⟩ := (f.property.2.image continuous_fst).bddAbove
  let r := max a r₀ + 1
  have har : a < r := (le_max_left a r₀).trans_lt (lt_add_one _)
  have hs : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioo a r :=
    fun t ht ↦ ⟨hf ht, (hr₀ ht).trans_lt ((le_max_right a r₀).trans_lt (lt_add_one _))⟩
  let Y := backwardTestCoordinates 2 hq hqc
  let Yd := backwardTestCoordinates 2 (contDiff_backwardTestTimeDeriv hq)
    (hasCompactSupport_backwardTestTimeDeriv hqc)
  have hY : Continuous Y := continuous_backwardTestCoordinates 2 hq hqc
  have hYd : Continuous Yd := continuous_backwardTestCoordinates 2 _ _
  have hYs : tsupport Y ⊆ Ioo a r :=
    (tsupport_backwardTestCoordinates_subset 2 hq hqc).trans ((image_mono hsupp).trans hs)
  have hYds : tsupport Yd ⊆ Ioo a r :=
    (tsupport_backwardTestCoordinates_subset 2 _ _).trans
      ((image_mono (hsupportD.trans hsupp)).trans hs)
  have hqdt (z : ST) : (spacetimeTestDt f).val z = conj (backwardTestTimeDeriv q z) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      ((f.property.1.differentiable (by simp) z).hasFDerivAt)).fderiv
    change fderiv ℝ f.val z (1, 0) = conj (fderiv ℝ q z (1, 0))
    have hqeq : q = (⇑Complex.conjCLE.toContinuousLinearMap) ∘ f.val := rfl
    rw [hqeq, h, ContinuousLinearMap.comp_apply]
    exact (Complex.conj_conj _).symm
  have hpair (t : ℝ) (w : L²) :
      backwardBesselReconstruct (-2) w (joinSpatialTestSlice f t) = ⟪Y t, w⟫ :=
    reconstruct_pair_eq_inner hq hqc (fun z ↦ (Complex.conj_conj _).symm) t w _
      (joinSpatialTestSlice_apply f t)
  have hpairD (t : ℝ) (w : L²) :
      backwardBesselReconstruct (-2) w (joinSpatialTestSlice (spacetimeTestDt f) t) = ⟪Yd t, w⟫ :=
    reconstruct_pair_eq_inner _ _ hqdt t w _ (joinSpatialTestSlice_apply _ t)
  have hreconstruct (w : L²) :
      backwardBesselReconstruct (-2) (backwardBesselLower 2 w) = 𝓕⁻ (w : S') := by
    rw [← reconstruct_zero_distribution]
    simpa only [Nat.cast_ofNat, zero_sub] using backwardBesselReconstruct_lower 0 2 w
  have hP : P =ᵐ[ν[a]] fun t ↦ ⟪Y t, G t⟫ := hG.mono fun t ht ↦ by
    change P t = ⟪Y t, G t⟫
    rw [ht, ← hpair, hreconstruct]
  have hPd : Pd =ᵐ[ν[a]] fun t ↦ ⟪Yd t, G t⟫ := hG.mono fun t ht ↦ by
    change Pd t = ⟪Yd t, G t⟫
    rw [ht, ← hpairD, hreconstruct]
  have hQ : Q =ᵐ[ν[a]] fun t ↦ ⟪Y t, u t⟫ := hU.mono fun t ht ↦ by
    change Q t = ⟪Y t, u t⟫
    rw [← ht, ← hpair, temporal_reconstruct_lower_source, temporal_reconstruct_source_eq_physical]
  have hGc : ContinuousOn G (Icc a r) :=
    uIcc_of_le har.le ▸ (hac r har).continuousOn
  have hcontPair {Z : ℝ → L²} (hZ : Continuous Z) :
      IntegrableOn (fun t ↦ ⟪Z t, G t⟫) (Ioo a r) := by
    have hcont : ContinuousOn (fun t ↦ ⟪Z t, G t⟫) (Icc a r) :=
      continuous_inner.comp_continuousOn (hZ.continuousOn.prodMk hGc)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hpairU : IntegrableOn (fun t ↦ ⟪Y t, u t⟫) (Ioo a r) := by
    have hui : IntegrableOn u (Ioo a r) := (huloc r har).integrable (by norm_num)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY.continuousOn
    refine (hui.norm.const_mul M).mono' ?_ ?_
    · exact continuous_inner.comp_aestronglyMeasurable
        (hY.aestronglyMeasurable.prodMk hui.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
  have hzero {Z L : ℝ → L²} (hZ : tsupport Z ⊆ Ioo a r) (t : ℝ) (ht : t ∉ Ioo a r) :
      ⟪Z t, L t⟫ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hz ↦ ht (hZ hz)), inner_zero_left]
  have hex {l : ℝ → ℂ} (hl : IntegrableOn l (Ioo a r))
      (hz : ∀ t ∉ Ioo a r, l t = 0) : Integrable l ν[a] :=
    ((integrableOn_iff_integrable_of_support_subset (fun t ht ↦ by
      by_contra hn
      exact ht (hz t hn))).mp hl).mono_measure Measure.restrict_le_self
  refine ⟨(hex (hcontPair hY) (hzero hYs)).congr hP.symm,
    (hex hpairU (hzero hYs)).congr hQ.symm, ?_⟩
  rw [integral_congr_ae hPd, integral_congr_ae hQ,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      (fun t ht ↦ hzero hYds t ht.2),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      (fun t ht ↦ hzero hYs t ht.2)]
  exact integral_inner_deriv_eq_zero har (hac r har)
    ((contDiff_one_backwardTestCoordinates 2 hq hqc).contDiffOn.absolutelyContinuousOnInterval)
    (ae_mono (Measure.restrict_mono_set volume Ioo_subset_Ioi_self) hder)
    (hasDerivAt_backwardTestCoordinates 2 hq hqc)
    (image_eq_zero_of_notMem_tsupport (fun hz ↦ (lt_irrefl a) (hYs hz).1))
    (image_eq_zero_of_notMem_tsupport (fun hz ↦ (lt_irrefl r) (hYs hz).2))
    hpairU (hcontPair hYd)

/-- On the logarithmic tail, the low join of the actual localized field uses
the order-minus-one velocity from the temporal estimate and the first time
jet of the join multiplier. -/
theorem joinLowVelocity_of_temporal_velocity {h δ a : ℝ} (hh : 0 < h)
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (ρ ψ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {g G u U : ℝ → L²}
    (hG : G =ᵐ[ν[a]] fun t ↦ backwardBesselLower 2 (g t))
    (hac : ∀ r, a < r → AbsolutelyContinuousOnInterval G a r)
    (hder : ∀ᵐ t ∂ν[a], HasDerivAt G (u t) t)
    (huloc : ∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r)))
    (hU : ∀ᵐ t ∂ν[a], backwardBesselLower 1 (U t) = u t)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    let M := joinTestMul (ψ.smooth'.comp contDiff_snd)
    let L := joinLowFourierTestPair (joinLowSymbol ρ h δ) g (M (spacetimeTestDt f))
    let V := joinLowFourierTestPair
      (fun z ↦ joinLowSymbol ρ h δ z * (japaneseBracket z.2 : ℂ)) U (M f)
    let J := joinLowFourierTestPair (joinLowSymbolDt ρ h δ) g (M f)
    Integrable L ν[a] ∧ Integrable V ν[a] ∧ Integrable J ν[a] ∧
      (∫ t in Ioi a, L t) = -(∫ t in Ioi a, V t + J t) := by
  have ht := temporal_velocity_join_tests hG hac hder huloc hU
  exact joinLowVelocity_weak_test_identity hh ρ ψ hρ hlate g U
    (fun p hp ↦ (ht p hp).1) (fun p hp ↦ (ht p hp).2.1) (fun p hp ↦ (ht p hp).2.2) f hf

end JoinVelocity

end NLW

module

public import NLW.Radial.PrincipalSmallFullAverage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial support of the averaged operator

Section 5.4, (5.37). The averages on the torus and over the rotations preserve the radial support,
and the average in `x` enlarges it by at most its width. Let `J` and `J'` be measurable sets of
radial values with `x + t ∈ J` for `x ∈ J'` and `|t| ≤ |τ|`. If the coefficients of `E` vanish on
`J`, then the average of `E` applied to the averaged field vanishes on `J'`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {S : ℝ}

/-- The function vanishes at almost every point with radial variable in `J`. -/
@[expose] def SmallOff (J : Set ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) : Prop :=
  ∀ᵐ z ∂smallLineMeasure S, z.1 ∈ J → u z = 0

variable {J J' : Set ℝ}

private theorem cut_bounded (hJ : MeasurableSet J) :
    SmallBounded (indicator (Prod.fst ⁻¹' J) (1 : SmallLine → ℝ)) 1 := by
  refine ⟨measurable_one.indicator (measurable_fst hJ), fun z => ?_⟩
  by_cases hz : z ∈ (Prod.fst ⁻¹' J : Set SmallLine)
  · rw [indicator_of_mem hz, Pi.one_apply, abs_one]
  · rw [indicator_of_notMem hz, abs_zero]
    exact zero_le_one

private noncomputable def cut (S : ℝ) (hJ : MeasurableSet J) :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  smallMul (smallLineMeasure S) (cut_bounded hJ)

private theorem cut_eq_zero (hJ : MeasurableSet J) (u : Lp ℝ 2 (smallLineMeasure S)) :
    cut S hJ u = 0 ↔ SmallOff J u := by
  have h₁ : cut S hJ u =ᵐ[smallLineMeasure S]
      fun z => indicator (Prod.fst ⁻¹' J) (1 : SmallLine → ℝ) z * u z :=
    smallMul_ae (cut_bounded hJ) u
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h, h₁] with z hz hz₁ hzJ
    have hm : z ∈ (Prod.fst ⁻¹' J : Set SmallLine) := hzJ
    rw [hz₁, indicator_of_mem hm, Pi.one_apply, one_mul] at hz
    exact hz
  · intro h
    filter_upwards [h, h₁] with z hz hz₁
    rw [hz₁]
    by_cases hm : z ∈ (Prod.fst ⁻¹' J : Set SmallLine)
    · rw [hz hm, mul_zero, Pi.zero_apply]
    · rw [indicator_of_notMem hm, zero_mul, Pi.zero_apply]

theorem SmallOff.mono {u : Lp ℝ 2 (smallLineMeasure S)} (h : SmallOff J u) (hJ : J' ⊆ J) :
    SmallOff J' u :=
  Filter.Eventually.mono h fun _ hz hz' => hz (hJ hz')

theorem SmallOff.add {u v : Lp ℝ 2 (smallLineMeasure S)} (hu : SmallOff J u)
    (hv : SmallOff J v) : SmallOff J (u + v) := by
  filter_upwards [hu, hv, Lp.coeFn_add u v] with z h₁ h₂ h₃ hz
  rw [h₃, Pi.add_apply, h₁ hz, h₂ hz, add_zero]

theorem smallOff_sum {ι : Type*} (s : Finset ι) {u : ι → Lp ℝ 2 (smallLineMeasure S)}
    (hu : ∀ i ∈ s, SmallOff J (u i)) : SmallOff J (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (smallLineMeasure S)] with z h _
    exact h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem SmallOff.smallMul {a : SmallLine → ℝ} {C : ℝ} (ha : SmallBounded a C)
    {u : Lp ℝ 2 (smallLineMeasure S)} (hu : SmallOff J u) :
    SmallOff J (smallMul (smallLineMeasure S) ha u) := by
  filter_upwards [hu, smallMul_ae ha u] with z h₁ h₂ hz
  rw [h₂, h₁ hz, mul_zero]

theorem smallOff_smallMul {a : SmallLine → ℝ} {C : ℝ} (ha : SmallBounded a C)
    (h : ∀ z : SmallLine, z.1 ∈ J → a z = 0) (u : Lp ℝ 2 (smallLineMeasure S)) :
    SmallOff J (NLW.smallMul (smallLineMeasure S) ha u) := by
  filter_upwards [smallMul_ae ha u] with z h₂ hz
  rw [h₂, h z hz, zero_mul]

theorem SmallOff.act {φ : SmallPointFlow SmallLine (smallLineMeasure S)} {t : ℝ}
    (hφ : ∀ z : SmallLine, z.1 ∈ J' → (φ.map t z).1 ∈ J) {u : Lp ℝ 2 (smallLineMeasure S)}
    (hu : SmallOff J u) : SmallOff J' (φ.lpFlow.act t u) := by
  filter_upwards [φ.lpFlow_ae t u, (φ.measurePreserving t).quasiMeasurePreserving.ae hu]
    with z h₁ h₂ hz
  rw [h₁, h₂ (hφ z hz)]

variable (k : AcousticAverageProfile)

theorem SmallOff.average (hJ' : MeasurableSet J') {φ : SmallPointFlow SmallLine (smallLineMeasure S)}
    {τ : ℝ} (hφ : ∀ t, |t| ≤ |τ| → ∀ z : SmallLine, z.1 ∈ J' → (φ.map t z).1 ∈ J)
    {u : Lp ℝ 2 (smallLineMeasure S)} (hu : SmallOff J u) :
    SmallOff J' (φ.lpFlow.average k τ u) := by
  rw [← cut_eq_zero hJ']
  have hi : IntervalIntegrable (fun r => k.toFun r • φ.lpFlow.act (τ * r) u) volume (-1) 1 :=
    (k.contDiff.continuous.smul (φ.lpFlow.continuous_act.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))).intervalIntegrable _ _
  rw [AcousticTranslationFlow.average_apply, ← (cut S hJ').intervalIntegral_comp_comm hi]
  refine (intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le (by norm_num)] at hr
  have h₁ : |τ * r| ≤ |τ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg τ) (abs_le.2 hr)
  change cut S hJ' (k.toFun r • φ.lpFlow.act (τ * r) u) = 0
  rw [map_smul, (cut_eq_zero hJ' _).2 (hu.act (hφ _ h₁)), smul_zero]

theorem SmallOff.rotationMean (hJ : MeasurableSet J) {Ω' : ℝ × ℝ} {τ : ℝ}
    {ν : Measure SmallVector} [IsProbabilityMeasure ν] {u : Lp ℝ 2 (smallLineMeasure S)}
    (hu : SmallOff J u) : SmallOff J (smallRotationMean S Ω' τ ν u) := by
  rw [← cut_eq_zero hJ]
  refine (map_smallFamilyAverage ν (continuous_smallRotationMember S Ω' τ) (cut S hJ) u).trans ?_
  refine (integral_congr_ae (ae_of_all _ fun v => ?_)).trans (integral_zero _ _)
  exact (cut_eq_zero hJ _).2 (hu.act (φ := smallAuxFlow S Ω' (some v)) fun _ hz => hz)

variable {Ω Ω' : ℝ × ℝ} {τ : ℝ} {ν : Measure SmallVector} [IsProbabilityMeasure ν]
  {ρ : Space → ℝ}

/-- The full average enlarges the radial support by at most its width. -/
theorem SmallOff.weightedAverage (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)
    (hJ : MeasurableSet J) (hJ' : MeasurableSet J') (h : ∀ x ∈ J', ∀ t, |t| ≤ |τ| → x + t ∈ J)
    {u : Lp ℝ 2 (smallLineMeasure S)} (hu : SmallOff J u) :
    SmallOff J' (smallWeightedAverage k S Ω Ω' τ ν hρ hpos u) := by
  have h₁ : SmallOff J (smallWeightInv S hρ hpos u) := by
    filter_upwards [hu, smallWeightInv_ae hρ hpos u] with z h₁ h₂ hz
    rw [h₂, h₁ hz, mul_zero]
  have h₂ : SmallOff J (((smallAuxFlow S Ω' none).lpFlow.average k τ)
      (smallRotationMean S Ω' τ ν (smallWeightInv S hρ hpos u))) :=
    (h₁.rotationMean hJ).average k hJ fun _ _ _ hz => hz
  have h₃ : SmallOff J' (smallFullAverage k S Ω Ω' τ ν (smallWeightInv S hρ hpos u)) :=
    (h₂.average k (φ := smallOuterFlow S Ω (some none)) hJ fun _ _ _ hz => hz).average k
      (φ := smallOuterFlow S Ω none) hJ' fun t ht z hz => h z.1 hz t ht
  filter_upwards [h₃, smallWeightMul_ae hρ hpos
    (smallFullAverage k S Ω Ω' τ ν (smallWeightInv S hρ hpos u))] with z h₄ h₅ hz
  exact h₅.trans (by rw [h₄ hz, mul_zero])

variable {hρ : ContDiff ℝ ∞ ρ} {hpos : ∀ y, 0 < ρ y} {Λ : ℝ}
  {hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ}
  {e : SmallDirection → SmallDirection → SmallLine → ℝ} {b : SmallDirection → SmallLine → ℝ}
  {c₀ : SmallLine → ℝ} {δ : ℝ} {f : SmallLine → ℝ} {u : SmallDirection → SmallLine → ℝ}
  {w : SmallDirection → SmallDirection → SmallLine → ℝ}

/-- The averaged operator vanishes where the coefficients vanish on a neighborhood of
size `|τ|`. -/
theorem SmallCoefficientField.averaged_off
    (he : SmallCoefficientField (smallOuterGeometry S Ω hρ hpos hΛ) e b c₀ δ)
    (hf : SmallField (smallOuterGeometry S Ω hρ hpos hΛ) f u w)
    (hJ : MeasurableSet J) (hJ' : MeasurableSet J') (h : ∀ x ∈ J', ∀ t, |t| ≤ |τ| → x + t ∈ J)
    (he₂ : ∀ i j, ∀ z : SmallLine, z.1 ∈ J → e i j z = 0)
    (hb : ∀ i, ∀ z : SmallLine, z.1 ∈ J → b i z = 0) (hc : ∀ z : SmallLine, z.1 ∈ J → c₀ z = 0) :
    SmallOff J' (he.averaged (smallWeightedAverage k S Ω Ω' τ ν hρ.continuous hpos) hf) := by
  refine SmallOff.weightedAverage k hρ.continuous hpos hJ hJ' h ?_
  unfold smallOperator
  exact ((smallOff_sum _ fun i _ => smallOff_sum _ fun j _ =>
    smallOff_smallMul _ (he₂ i j) _).add (smallOff_sum _ fun i _ =>
      smallOff_smallMul _ (hb i) _)).add (smallOff_smallMul _ hc _)

end NLW

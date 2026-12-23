module

public import NLW.Radial.JoinedLinearBasicWave

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged large term against the additional test

Proposition 5.7, step 3 of the proof. For the cut-off field `u = √ρ χ F_x` and the averaged test
`S_τ = Π_τ S₀ Π_τ` of (5.41), this file proves the properties of `S_τ`, the change of the average by
the weight, and a bound of the averaged large term of a coefficient with bounded derivatives,
supported in `1/2 ≤ κ ≤ K/2`, paired with `S_τ u`: it is at most a constant times the bound of the
coefficient times the size of `S₀` times the squared weighted norm of `F_x`. The bound assumes
`JoinedLinearOrderRange q`, the properties of `S₀` and small logarithmic gradient of the weight; its
constant does not depend on the width `|τ| ≤ 1`. The pairings of the divergence term and of `∂_Ω (χ
F_x)` with `S_τ u` are treated in `JoinedLinearBasicRest`; for the latter the bound is `(s / 2) ‖√ρ
χ F_x‖²`, where `s` is the size of `S₀` (from the commutator of `S_τ` with `∂_Ω`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- A derivative along a flow without correction. -/
theorem flowDeriv_zero_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : AcousticTranslationFlow H) :
    flowDeriv T 0 = fun u u' => HasDerivAt (fun t => T.act t u) u' 0 := by
  funext u u'
  change HasDerivAt _ (u' + (0 : H →L[ℝ] H) u) 0 = _
  rw [show (0 : H →L[ℝ] H) u = 0 from rfl, add_zero]

theorem smallSkew_flowDeriv_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : AcousticTranslationFlow H) : SmallSkew (flowDeriv T 0) 0 := by
  have h := smallSkew_flowDeriv T (0 : H →L[ℝ] H)
  rwa [norm_zero, mul_zero] at h

namespace JoinedParams

variable {q : JoinedParams} {s b τ : ℝ}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

/-- The operator `S₀` with the derivatives along the flows of the outer interval. -/
theorem BasicWaveOperator.smallTest (h : q.BasicWaveOperator s S₀) :
    SmallTest (fun l : SmallDirection => flowDeriv (smallOuterFlow q.S q.Ω l).lpFlow 0) S₀ s where
  norm_le := h.test.norm_le
  symm := h.test.symm
  comm l := by
    rw [flowDeriv_zero_eq]
    exact SmallLip.smallComm_zero (h.test.lip l)

theorem BasicWaveOperator.nonneg (h : q.BasicWaveOperator s S₀) : 0 ≤ s :=
  (norm_nonneg _).trans h.test.norm_le

/-- The test operator with the average of the joined operator. -/
@[expose] noncomputable def averagedTest (q : JoinedParams) (τ : ℝ)
    (S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)) :
    Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S) :=
  haveI := (smallRotationLaw_cayley q.S_pos τ).mass
  joinedBasicTest (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)) S₀

/-- Proposition 5.7, (5.41): the averaged test is symmetric of size `s`, and its commutators with
the derivatives along the flows of the outer interval are at most `s`. -/
theorem BasicWaveOperator.averagedTest (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤ 1) :
    SmallTest (fun l : SmallDirection => flowDeriv (smallOuterFlow q.S q.Ω l).lpFlow 0)
      (q.averagedTest τ S₀) s := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hQ (l) := joinedBasicAverage_unit (S := q.S) smallShellProfile q.Ω
    (smallRotationLaw_cayley q.S_pos τ) hτ l
  exact smallTest_joinedBasicTest hQ h.smallTest (hQ none).norm_le (hQ none).symm

/-- The constant of the averages. -/
noncomputable abbrev averageConstant (q : JoinedParams) : ℝ := smallUnitConstant smallShellProfile q.Ω

private theorem gain_average_test (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤ 1) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0)
      (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)) S₀
        (q.averageConstant * s) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro u u' hu
  exact (smallRegularizer_unitAverage (S := q.S) smallShellProfile q.Ω
    (smallRotationLaw_cayley q.S_pos τ) hτ).gain h.test none (by simp)
      ((joinedBasicGeometry_deriv q.Ω none u u').2 hu)

private theorem gain_average_coefficient {c : Smooth} (h : q.BasicTame c b)
    (hc : SmallBounded (smallLineFun c) (q.basicFlowSize * b)) (hτ : |τ| ≤ 1) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0)
      (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ))
        (smallMul (smallLineMeasure q.S) hc) (q.averageConstant * (q.basicFlowSize * b)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro u u' hu
  exact (smallRegularizer_unitAverage (S := q.S) smallShellProfile q.Ω
    (smallRotationLaw_cayley q.S_pos τ) hτ).gain (h.smallTestOperator hc) none (by simp)
      ((joinedBasicGeometry_deriv q.Ω none u u').2 hu)

/-- Proposition 5.7, step 1 of the proof: the change of the average by the weight of a center, with
the bound `δ` for a multiple of the logarithmic gradient of the weight. -/
theorem norm_average_change_le {i : Option UnitSphere} (hτ : |τ| ≤ 1) {Λ δ : ℝ} (hΛ₀ : 0 ≤ Λ)
    (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    let A := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
      (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
    ‖A‖ ≤ 2 ∧ (∀ v, ‖A v - Q v‖ ≤ δ * ‖v‖) ∧
      ∀ ⦃v v'⦄, flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 v v' → ‖A v' - Q v'‖ ≤ δ * ‖v‖ := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro Q A
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hm := smallShellProfile.radialDerivativeMass_nonneg
  have hd := norm_smallUnitWeighted_sub_le smallShellProfile q.Ω
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i) hν (q.contDiff_basicRho i) hΛ hΛ₀
      ((mul_le_of_le_one_right (by positivity) hτ).trans hΛ₁)
  have hΛδ : 6 * Λ ≤ δ := by nlinarith [mul_nonneg hΛ₀ hm]
  have hΛδ' : 6 * Λ * smallShellProfile.radialDerivativeMass ≤ δ := by nlinarith
  have hA₁ (v) : ‖A v - Q v‖ ≤ δ * ‖v‖ := (hd.1 v).trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) hτ).trans hΛδ) (norm_nonneg v))
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_, hA₁, fun v v' hv =>
    (hd.2 hv).trans (mul_le_mul_of_nonneg_right hΛδ' (norm_nonneg v))⟩
  have h₁ : A v = (A v - Q v) + Q v := (sub_add_cancel _ _).symm
  rw [h₁]
  refine (norm_add_le _ _).trans ((add_le_add (hA₁ v)
    (norm_smallUnitAverage_apply_le smallShellProfile v)).trans ?_)
  nlinarith [norm_nonneg v]

/-- The conjugated average commutes with `∂ₓ`. -/
theorem average_change_deriv {i : Option UnitSphere} (hτ : |τ| ≤ 1) {Λ : ℝ} (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    {v v' : Lp ℝ 2 (smallLineMeasure q.S)}
    (hv : flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 v v') :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    let A := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
      (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
    flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 (A v) (A v') := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro A
  have hr := smallRegularizer_unit (S := q.S) (τ := τ) smallShellProfile q.Ω
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i) (q.contDiff_basicRho i)
      (fun y => (hΛ y).trans (by linarith)) (smallRotationLaw_cayley q.S_pos τ) hτ
  have hz : (smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i)
      (fun y => (hΛ y).trans (by linarith : Λ ≤ 1 / 3))).frame.weight none = 0 :=
    smallOuterGeometry_central_radial.frame.weight_eq_zero
  have h₁ := hr.deriv none v v'
  unfold SmallFrame.deriv at h₁
  rw [hz] at h₁
  exact h₁ hv

/-- A coefficient with bounded derivatives, supported in `1/2 ≤ κ ≤ K/2`, satisfies the bounds of the
large coefficient. -/
theorem BasicTame.basicLarge {P₁ : Smooth} (h : q.BasicTame P₁ b)
    (hs : JoinedRadialSupport q.largeSupport P₁) : q.BasicLarge P₁ (q.basicFlowSize * b) := by
  have hb := h.nonneg
  have h₁ : b ≤ q.basicFlowSize * b := le_mul_of_one_le_left hb one_le_basicFlowSize
  refine ⟨h.1, hs, hb.trans h₁, fun z hz => (h.value hz).trans h₁, fun z hz =>
    (h.radial hz).trans h₁, fun z hz => (h.time hz).trans (mul_le_mul_of_nonneg_right ?_ hb)⟩
  unfold basicFlowSize
  linarith

variable {i : Option UnitSphere} {F : Smooth}

/-- The element `√ρ χ F_x`. -/
noncomputable abbrev cutRadial (q : JoinedParams) (i : Option UnitSphere) (hF : F ∈ smallPeriodic) :
    Lp ℝ 2 (smallLineMeasure q.S) :=
  q.lineVec i (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small

/-- Proposition 5.7, step 3 of the proof: the averaged large term against the additional test.
-/
theorem abs_large_averagedTest_le (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1) {P₁ : Smooth}
    (h : q.BasicTame P₁ b) (hs : JoinedRadialSupport q.largeSupport P₁)
    (hS : q.BasicWaveOperator s S₀) {Λ δ : ℝ} (hΛ₀ : 0 ≤ Λ) (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1) (j : ℕ)
    (hF : F ∈ smallPeriodic) (hT : SmallInside ((q.calculus P₁ τ).T j F)) :
    |⟪q.lineVec i hT, q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      (9 + 4 * j + 2 * q.averageConstant) * (q.basicFlowSize * b * s) *
        joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ^ 2 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hL := h.basicLarge hs
  let X := flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0
  let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
  let A := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
  let hu := (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small
  let u := q.cutRadial i hF
  let u' := q.lineVec i (q.small_outerField_inside hu none)
  let P := smallMul (smallLineMeasure q.S) hL.smallBounded
  let P' := smallMul (smallLineMeasure q.S) hL.smallBounded_radial
  let p := q.basicFlowSize * b
  have hp : 0 ≤ p := hL.nonneg
  have hs₀ := hS.nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hbp : b ≤ p := le_mul_of_one_le_left h.nonneg one_le_basicFlowSize
  have hQX : JoinedBasicAverage X Q := joinedBasicAverage_unit _ q.Ω hν hτ none
  have hPX : JoinedBasicCoefficient X P P' p p := q.basicCoefficient_line hL.inside none hp hp
    hL.smallBounded.bound hL.smallBounded_radial.bound
  have hXu : X u u' := flowDeriv_lineVec hu (Or.inl rfl)
  have hSX : SmallTest (fun _ : Unit => X) S₀ s :=
    ⟨hS.smallTest.norm_le, hS.smallTest.symm, fun _ => hS.smallTest.comm none⟩
  have e₁ := abs_inner_joinedBasicLarge_test_le (smallSkew_flowDeriv_zero _) hQX hPX hSX
    (hS.gain hL.smallBounded h) (mul_nonneg hs₀ h.nonneg)
      (gain_average_coefficient h hL.smallBounded hτ) (by positivity) (gain_average_test hS hτ)
        (by positivity) hj hXu
  obtain ⟨d₀, d₁, d₂⟩ := norm_average_change_le (τ := τ) hτ hΛ₀ hΛ₁ hΛ hδ hδ₁
  have e₀ := norm_joinedBasicLarge_sub_le hQX hPX d₀ (fun v v' hv => average_change_deriv hτ hΛ₁ hΛ hv)
    d₁ d₂ (le_trans (by have := smallShellProfile.radialDerivativeMass_nonneg; positivity) hδ) hj hXu
  have hT' : (q.calculus P₁ τ).T j F = q.largeTerm P₁ τ j (q.cut * joinedSmoothRadial F) := by
    rw [calculus_T_eq, largeTerm_cut hq hτ hs]
  have hTin := (largeTerm_outerInside (j := j) hq hτ hs h.1 hu).small
  rw [lineVec_congr hT hTin hT', lineVec_largeTerm hτ h.1 j hu hL.smallBounded hL.smallBounded_radial]
  change |⟪joinedBasicLarge A P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ| ≤ _
  have nu : ‖u‖ ≤ joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) :=
    norm_lineVec_cut_le (radial_mem_smallPeriodic hF)
  have nS : ‖joinedBasicTest Q S₀ u‖ ≤ s * ‖u‖ :=
    (joinedBasicTest Q S₀).le_of_opNorm_le (hS.averagedTest hτ).norm_le u
  have hsum : ⟪joinedBasicLarge A P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ =
      ⟪joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ +
        ⟪joinedBasicLarge Q P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ := by
    rw [inner_sub_left]
    ring
  have b₀ : |⟪joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u',
      joinedBasicTest Q S₀ u⟫_ℝ| ≤ (4 + 3 * j) * (p * s) * ‖u‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul e₀ nS (norm_nonneg _)
      ((norm_nonneg _).trans e₀)).trans ?_)
    have h₁ : δ * p ≤ p := mul_le_of_le_one_left hp hδ₁
    have h₂ : (2 + 2 + j * (2 + 1)) * (δ * p) * ‖u‖ * (s * ‖u‖) =
        (4 + 3 * j) * (δ * p) * (s * ‖u‖ ^ 2) := by ring
    rw [h₂]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (by positivity)).trans_eq (by ring)
  have b₁ : ((4 + j) * (p * s) + s * (q.averageConstant * p) + s * b + p * (q.averageConstant * s)) *
      ‖u‖ ^ 2 ≤ (5 + j + 2 * q.averageConstant) * (p * s) * ‖u‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hbp hs₀]
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add b₀ (e₁.trans b₁)).trans ?_)
  have h₃ : (4 + 3 * j) * (p * s) * ‖u‖ ^ 2 + (5 + j + 2 * q.averageConstant) * (p * s) * ‖u‖ ^ 2 =
      (9 + 4 * j + 2 * q.averageConstant) * (p * s) * ‖u‖ ^ 2 := by ring
  rw [h₃]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) nu 2) (by positivity)

end JoinedParams

end NLW

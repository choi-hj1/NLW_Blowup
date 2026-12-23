module

public import NLW.Radial.JoinedLinearBasicForm

import all NLW.Radial.JoinedLinearBasicTest
import all NLW.Radial.JoinedLinearBasicExtra
import NLW.Radial.PrincipalSmallMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unperturbed outer operator against the additional test

Proposition 5.7, step 3 of the proof. The pairing of the cut-off operator `χ L_x F` with the
averaged test is the pairing of the leading terms `∂_Ω (χ F_x) + (1/4) Σ X_k² (χ F)` up to three
kinds of errors: the size `b` of `P_b` with its derivatives and the damping `ε B_b`, times `‖F_x‖²`,
and the size `κ` of the small numbers `√k - 1`, `b_J - 1`, `q_b`, times the square of the norms of
the field and its first derivatives.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

/-- The sizes of the coefficients of the unperturbed outer operator near the support of the cutoff:
`b` for `P_b`, and the small number `κ` for `b_J - 1`, `q_b` and `√k - 1`. -/
structure BasicRadialBounds (q : JoinedParams) (b κ : ℝ) : Prop where
  principal : q.BasicTame q.wideP b
  angular : q.BasicTame q.wideB κ
  potential : ∀ z : Outer, |(q.wideQ : Outer → ℝ) z| ≤ κ
  speed : |(q.calculus 0 0).k - 1| ≤ κ
  damping : |(q.calculus 0 0).e| ≤ 2 * q.ε

variable {q : JoinedParams} {s τ b κ : ℝ}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

theorem wide_inside {a : Smooth} (ha : a ∈ smallPeriodic) : SmallInside (q.wide * a) := by
  have hK := q.K_pos
  refine ⟨mul_mem (q.basicCut_periodic _ _) ha, (3 * q.K + 1) / q.ε, fun z hz => ?_⟩
  change q.basicProfile _ _ z.1 * _ = 0
  rw [div_lt_iff₀ q.eps_pos] at hz
  rw [q.basicProfile_eq_zero ?_, zero_mul]
  rcases le_total 0 z.1 with h | h
  · rw [abs_of_nonneg h] at hz
    exact Or.inr (by linarith)
  · rw [abs_of_nonpos h] at hz
    exact Or.inl (by linarith)

private theorem wideP_inside : SmallInside q.wideP :=
  wide_inside (radialFunction_mem_smallPeriodic q.contDiff_outerP)

private theorem wideQ_inside : SmallInside q.wideQ :=
  wide_inside (radialFunction_mem_smallPeriodic q.contDiff_outerQ)

theorem lineVec_sub {i : Option UnitSphere} {g h : Smooth} (hg : SmallInside g) (hh : SmallInside h)
    (hgh : SmallInside (g - h)) : q.lineVec i hgh = q.lineVec i hg - q.lineVec i hh := by
  have h₁ := lineVec_add (q := q) (i := i) hgh hh
  rw [lineVec_congr (hgh.add hh) hg (sub_add_cancel g h)] at h₁
  rw [h₁, add_sub_cancel_right]

variable {i : Option UnitSphere} {F : Smooth} {Λ : ℝ}

/-- A second angular derivative of the cut-off field with the coefficient `b_J - 1`. -/
private theorem abs_angular_rest_le (hτ : |τ| ≤ 1)
    (hB : q.BasicTame q.wideB κ) (hS : q.BasicWaveOperator s S₀) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD : ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hΛ₁ : Λ ≤ 1) (hF : F ∈ smallPeriodic) {N : ℝ}
    (hU : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ≤ N) (k : Fin 3)
    (hG : D * joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some (some k)) F) ≤ N)
    (hb : SmallBounded (smallLineFun q.wideB) (q.basicFlowSize * κ)) :
    |⟪smallMul (smallLineMeasure q.S) hb (q.lineVec i (smallInside_angular q
        (basicCut_mul_outerInside q hF).small k)), q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      (11 + q.averageConstant) * (q.basicFlowSize * κ * s) * N ^ 2 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hs₀ := hS.nonneg
  have hκ := hB.nonneg
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hm : 1 ≤ q.basicFlowSize := one_le_basicFlowSize
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hκ' : κ ≤ q.basicFlowSize * κ := le_mul_of_one_le_left hκ hm
  let p := q.basicFlowSize * κ
  have hp : 0 ≤ p := hκ.trans hκ'
  have hεK : q.ε / q.K ≤ 1 := (div_le_one q.K_pos).2 (q.eps_lt_one.le.trans q.one_le_K)
  let hf := (basicCut_mul_outerInside q hF).small
  let hu := (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small
  let X := flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0
  let W := rotationWeight hΛ k
  let R := flowDeriv (smallOuterFlow q.S q.Ω (some (some k))).lpFlow W
  let B := smallMul (smallLineMeasure q.S) hb
  have hT := hS.averagedTest hτ
  have hQX : JoinedBasicAverage X (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)) :=
    joinedBasicAverage_unit _ q.Ω hν hτ none
  have hBn : ‖B‖ ≤ p := norm_smallMul_le _ hp
  have hBt := hB.smallTestOperator hb
  have hBX : SmallComm X B p := by
    change SmallComm (flowDeriv _ 0) B p
    rw [flowDeriv_zero_eq]
    exact SmallLip.smallComm_zero (hBt.lip none)
  -- the coefficient is radial, so it commutes with the rotation and with the weight
  have hBR : SmallComm R B p := by
    intro v v' hv
    refine ⟨B v', ?_, by
      rw [sub_self, norm_zero]
      positivity⟩
    have hc := smallMul_lpFlow_comm (smallOuterFlow q.S q.Ω (some (some k))) hb fun t z => by
      rfl
    have h₁ : HasDerivAt (fun t : ℝ => (smallOuterFlow q.S q.Ω (some (some k))).lpFlow.act t v)
      (v' + W v) 0 := hv
    have h₂ := (B.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hc t v)
    refine h₂.congr_deriv ?_
    rw [map_add]
    refine congrArg (B v' + ·) ?_
    exact smallMul_comm hb ((smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i)
      hΛ).bounded (some (some k))) v
  have hW : ‖W‖ ≤ Λ := norm_rotationWeight_le hΛ hΛ₀ k
  have hRs : SmallSkew R (2 * Λ) := fun v v' z z' hv hz =>
    (smallSkew_flowDeriv _ W hv hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW zero_le_two) (by positivity))
  have hSR := (hT.comm (some (some k))).weight hT.norm_le hW
  have hgain := gain_test_coefficient hQX hBn hS.smallTest.norm_le (hS.smallTest.comm none)
    (hS.gain hb hB) (mul_nonneg hs₀ hκ) (gain_average_coefficient hB hb hτ) (by positivity)
  have h := abs_inner_second_test_remainder_le (smallSkew_flowDeriv_zero _) hRs (by positivity) hBn
    (smallMul_symm hb) hBX hBR hT.norm_le hT.symm (hT.comm none) hSR (by positivity) hgain
      (by positivity) (rotation_lineVec hΛ (q.small_outerField_inside hf (some (some k))) k)
        (rotation_lineVec hΛ hu k) (radial_cutRotation hF k) (N := N)
          ((norm_cutRotation_le hF k).trans ((le_mul_of_one_le_left (apply_nonneg _ _) hD₁).trans hG))
            ((norm_lineVec_cut_le (radial_mem_smallPeriodic hF)).trans hU)
              ((norm_radialCut_mul_le hD (q.small_outerField_periodic hF (some (some k)))).trans
                ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD₀ hεK)
                  (apply_nonneg _ _)).trans hG))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg N))
  have h₁ : Λ * (p * s) ≤ p * s := mul_le_of_le_one_left (by positivity) hΛ₁
  have h₂ : s * κ ≤ p * s := by
    rw [mul_comm s]
    exact mul_le_mul_of_nonneg_right hκ' hs₀
  change (3 + 2 * Λ) * (p * s) + p * ((1 + 2 * Λ) * s) + (2 * (q.averageConstant * p * s) + s * κ +
    2 * (p * s)) / 2 ≤ (11 + q.averageConstant) * (p * s)
  linarith [mul_nonneg hp hs₀]

/-- Proposition 5.7, step 3 of the proof: the unperturbed outer operator against the additional
test, minus its leading terms. The bound with `N` carries the small number `κ`; the bound with `U`
carries the size of `P_b` and the damping. -/
theorem abs_operator_averagedTest_sub_le (hτ : |τ| ≤ 1)
    (hc : q.BasicRadialBounds b κ) (hS : q.BasicWaveOperator s S₀) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD : ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hΛ₁ : Λ ≤ 1) (hF : F ∈ smallPeriodic) {P₁ : Smooth} {U N : ℝ}
    (hU : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ≤ U) (hUN : U ≤ N)
    (hΦ : joinedWeightedSeminorm (q.outerMeasure_memLp i) F ≤ N)
    (hG : ∀ k : Fin 3, D * joinedWeightedSeminorm (q.outerMeasure_memLp i)
      (q.outerField (some (some k)) F) ≤ N)
    (hL : SmallInside (q.cut * (q.calculus P₁ τ).L F)) :
    |⟪q.lineVec i hL, q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ -
        q.leadPairing i hF (q.averagedTest τ S₀ (q.cutRadial i hF))| ≤
      ((6 + q.averageConstant + D) * (q.basicFlowSize * b) + 2 * q.ε) * s * U ^ 2 +
        (13 + q.averageConstant) * (q.basicFlowSize * κ) * s * N ^ 2 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hs₀ := hS.nonneg
  have hb₀ := hc.principal.nonneg
  have hκ := hc.angular.nonneg
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hm : 1 ≤ q.basicFlowSize := one_le_basicFlowSize
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hU₀ : 0 ≤ U := (apply_nonneg _ _).trans hU
  have hN₀ : 0 ≤ N := hU₀.trans hUN
  have hεK : q.ε / q.K ≤ 1 := (div_le_one q.K_pos).2 (q.eps_lt_one.le.trans q.one_le_K)
  have hFx := radial_mem_smallPeriodic hF
  let p := q.basicFlowSize * b
  have hbp : b ≤ p := le_mul_of_one_le_left hb₀ hm
  have hp : 0 ≤ p := hb₀.trans hbp
  have hκ' : κ ≤ q.basicFlowSize * κ := le_mul_of_one_le_left hκ hm
  let hf := (basicCut_mul_outerInside q hF).small
  let hu := (basicCut_mul_outerInside q hFx).small
  let u := q.cutRadial i hF
  let z := q.averagedTest τ S₀ u
  have hT := hS.averagedTest hτ
  have nu : ‖u‖ ≤ U := (norm_lineVec_cut_le hFx).trans hU
  have nz : ‖z‖ ≤ s * U := (ContinuousLinearMap.le_of_opNorm_le _ hT.norm_le u).trans
    (mul_le_mul_of_nonneg_left nu hs₀)
  have hinner {v : Lp ℝ 2 (smallLineMeasure q.S)} {a : ℝ} (hv : ‖v‖ ≤ a) :
      |⟪v, z⟫_ℝ| ≤ a * (s * U) := (abs_real_inner_le_norm v z).trans
    (mul_le_mul hv nz (norm_nonneg _) ((norm_nonneg _).trans hv))
  -- the divergence term
  let hP := wideP_inside (q := q)
  have hPb : SmallBounded (smallLineFun q.wideP) p := smallBounded_line hP.1
    (abs_smallLineFun_le fun w hw => (hc.principal.value hw).trans hbp)
  have hPb' : SmallBounded (smallLineFun (joinedSmoothRadial q.wideP)) p :=
    smallBounded_line (radial_mem_smallPeriodic hP.1)
      (abs_smallLineFun_le fun w hw => (hc.principal.radial hw).trans hbp)
  have h₁in : SmallInside (joinedSmoothRadial (q.wideP * (q.cut * joinedSmoothRadial F))) :=
    q.small_outerField_inside (hu.mul_left hP.1) none
  have hPX := q.basicCoefficient_line hP none hp hp hPb.bound hPb'.bound
  have hu' := flowDeriv_lineVec (q := q) (i := i) hu (Or.inl rfl)
  have b₁ : |⟪q.lineVec i h₁in, z⟫_ℝ| ≤ (6 + q.averageConstant) * (p * s) * U ^ 2 := by
    have e : q.lineVec i h₁in = smallMul (smallLineMeasure q.S) hPb (q.lineVec i
        (q.small_outerField_inside hu none)) + smallMul (smallLineMeasure q.S) hPb' u := by
      rw [smallMul_lineVec hPb hP.1, smallMul_lineVec hPb' (radial_mem_smallPeriodic hP.1),
        ← lineVec_add ((q.small_outerField_inside hu none).mul_left hP.1)
          (hu.mul_left (radial_mem_smallPeriodic hP.1))]
      refine lineVec_congr _ _ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (q.cut * joinedSmoothRadial F)]
      rfl
    have h := abs_inner_divergence_test_le (smallSkew_flowDeriv_zero _)
      (joinedBasicAverage_unit _ q.Ω hν hτ none) hPX
        ⟨hS.smallTest.norm_le, hS.smallTest.symm, fun _ => hS.smallTest.comm none⟩
          (hS.gain hPb hc.principal) (mul_nonneg hs₀ hb₀) (gain_average_coefficient hc.principal hPb hτ)
            (by positivity) hu'
    rw [e]
    refine h.trans ?_
    have h₂ : 5 * (p * s) + q.averageConstant * p * s + s * b ≤ (6 + q.averageConstant) * (p * s) := by
      linarith [mul_le_mul_of_nonneg_left hbp hs₀]
    exact mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg u) nu 2) (sq_nonneg _) (by positivity)
  -- the derivative of the cutoff
  have hPF : q.wideP * joinedSmoothRadial F ∈ smallPeriodic := mul_mem hP.1 hFx
  have b₂ : |⟪q.lineVec i (radialCut_mul_inside q hPF), z⟫_ℝ| ≤ D * (p * s) * U ^ 2 := by
    have hmem : ∀ᵐ w ∂q.outerMeasure i, w ∈ Icc q.left q.right ×ˢ smallCellSet :=
      joinedOuterMeasure_ae_mem (ae_smallCellMeasure q.S)
    have h₁ : joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.wideP * joinedSmoothRadial F) ≤
        p * U := (joinedWeightedSeminorm_mul_le _ _ _ (hmem.mono fun w hw =>
      (hc.principal.value (mem_sphere_zero_iff_norm.1 hw.2.2)).trans hbp)).trans
        (mul_le_mul_of_nonneg_left hU hp)
    refine (hinner ((norm_radialCut_mul_le hD hPF).trans (mul_le_mul
      (mul_le_of_le_one_right hD₀ hεK) h₁ (apply_nonneg _ _) hD₀))).trans_eq (by ring)
  -- the leading term, the speed, the damping and the potential
  have ht := q.small_outerField_inside hu (some none)
  have b₄ : |⟪q.lineVec i ht, z⟫_ℝ| ≤ s / 2 * U ^ 2 := by
    refine (abs_inner_time_test_le (smallSkew_flowDeriv_zero _) hT.symm (hT.comm (some none))
      (flowDeriv_lineVec hu (Or.inr rfl))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg u) nu 2) (by positivity))
  have hQin : SmallInside (q.wideQ * (q.cut * F)) := hf.mul_left wideQ_inside.1
  have b₇ : |⟪q.lineVec i hQin, z⟫_ℝ| ≤ κ * s * N ^ 2 := by
    have hQb : SmallBounded (smallLineFun q.wideQ) κ := smallBounded_line wideQ_inside.1
      fun w => hc.potential _
    rw [← smallMul_lineVec hQb wideQ_inside.1 hf]
    refine (hinner ((ContinuousLinearMap.le_of_opNorm_le _ (norm_smallMul_le hQb hκ) _).trans
      (mul_le_mul_of_nonneg_left ((norm_lineVec_cut_le hF).trans hΦ) hκ))).trans ?_
    calc
      κ * N * (s * U) ≤ κ * N * (s * N) := by gcongr
      _ = _ := by ring
  -- the angular terms
  have hBper : q.wideB ∈ smallPeriodic := hc.angular.1
  have hBb : SmallBounded (smallLineFun q.wideB) (q.basicFlowSize * κ) := smallBounded_line hBper
    (abs_smallLineFun_le fun w hw => (hc.angular.value hw).trans hκ')
  have hAin (k : Fin 3) := smallInside_angular q hf k
  have hA : SmallInside (q.angularTerm (q.cut * F)) := SmallInside.sum _ fun k _ => hAin k
  have eA {a : Lp ℝ 2 (smallLineMeasure q.S)} : ⟪q.lineVec i hA, a⟫_ℝ =
      ∑ k, ⟪q.lineVec i (hAin k), a⟫_ℝ := by
    have h₂ := (hAin 0).add (hAin 1)
    have e : q.angularTerm (q.cut * F) = _ + _ + _ := Fin.sum_univ_three _
    rw [lineVec_congr hA (h₂.add (hAin 2)) e, lineVec_add h₂ (hAin 2), lineVec_add (hAin 0) (hAin 1),
      inner_add_left, inner_add_left, Fin.sum_univ_three]
  have hBA := hA.mul_left hBper
  have b₆ : |⟪q.lineVec i hBA, z⟫_ℝ| ≤
      3 * ((11 + q.averageConstant) * (q.basicFlowSize * κ * s) * N ^ 2) := by
    have hk (k : Fin 3) : |⟪q.lineVec i (hAin k), smallMul (smallLineMeasure q.S) hBb z⟫_ℝ| ≤
        (11 + q.averageConstant) * (q.basicFlowSize * κ * s) * N ^ 2 := by
      rw [← smallMul_symm hBb]
      exact abs_angular_rest_le hτ hc.angular hS hD₁ hD hΛ hΛ₀ hΛ₁ hF (hU.trans hUN) k (hG k) hBb
    rw [← smallMul_lineVec hBb hBper hA, smallMul_symm hBb, eA, Fin.sum_univ_three]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hk 0, hk 1, hk 2]
  -- the sum
  have h₂in := radialCut_mul_inside q hPF
  have hlead := ht.add (smallInside_smul (1 / 4 : ℝ) hA)
  have hk := smallInside_smul ((q.calculus 0 0).k - 1) ht
  have he := smallInside_smul (q.calculus 0 0).e hu
  have hB4 := smallInside_smul (1 / 4 : ℝ) hBA
  have hsm (c : ℝ) {g : Smooth} (hg : SmallInside g) : SmallInside (-g) := by
    have h := smallInside_smul (-1 : ℝ) hg
    rwa [neg_one_smul] at h
  have hsb {g h : Smooth} (hg : SmallInside g) (hh : SmallInside h) : SmallInside (g - h) := by
    rw [sub_eq_add_neg]
    exact hg.add (hsm 1 hh)
  have g₁ := hsb h₁in h₂in
  have g₂ := g₁.add hlead
  have g₃ := g₂.add hk
  have g₄ := hsb g₃ he
  have g₅ := g₄.add hB4
  have hsum : ⟪q.lineVec i hL, z⟫_ℝ - q.leadPairing i hF z =
      ⟪q.lineVec i h₁in, z⟫_ℝ - ⟪q.lineVec i h₂in, z⟫_ℝ +
        ((q.calculus 0 0).k - 1) * ⟪q.lineVec i ht, z⟫_ℝ - (q.calculus 0 0).e * ⟪u, z⟫_ℝ +
          1 / 4 * ⟪q.lineVec i hBA, z⟫_ℝ - ⟪q.lineVec i hQin, z⟫_ℝ := by
    rw [lineVec_congr hL (hsb g₅ hQin) (cut_mul_operator P₁ τ F), lineVec_sub g₅ hQin,
      lineVec_add g₄ hB4, lineVec_sub g₃ he, lineVec_add g₂ hk, lineVec_add g₁ hlead,
      lineVec_sub h₁in h₂in, lineVec_add ht (smallInside_smul (1 / 4 : ℝ) hA),
      lineVec_smul (1 / 4 : ℝ) hA, lineVec_smul ((q.calculus 0 0).k - 1) ht,
      lineVec_smul (q.calculus 0 0).e hu, lineVec_smul (1 / 4 : ℝ) hBA]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [eA, leadPairing]
    ring
  rw [hsum]
  have c₄ : |((q.calculus 0 0).k - 1) * ⟪q.lineVec i ht, z⟫_ℝ| ≤ κ * (s / 2 * U ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hc.speed b₄ (abs_nonneg _) hκ
  have c₅ : |(q.calculus 0 0).e * ⟪u, z⟫_ℝ| ≤ 2 * q.ε * (U * (s * U)) := by
    rw [abs_mul]
    exact mul_le_mul hc.damping (hinner nu) (abs_nonneg _) (by linarith [q.eps_pos])
  have c₆ : |1 / 4 * ⟪q.lineVec i hBA, z⟫_ℝ| ≤
      1 / 4 * (3 * ((11 + q.averageConstant) * (q.basicFlowSize * κ * s) * N ^ 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left b₆ (by norm_num)
  have hUN₂ : U ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hU₀ hUN 2
  have d₄ : κ * (s / 2 * U ^ 2) ≤ q.basicFlowSize * κ * s * N ^ 2 := by
    calc
      κ * (s / 2 * U ^ 2) ≤ (q.basicFlowSize * κ) * (s * N ^ 2) := by
        refine mul_le_mul hκ' (mul_le_mul (by linarith) hUN₂ (sq_nonneg _) hs₀) (by positivity)
          (by positivity)
      _ = _ := by ring
  have d₇ : κ * s * N ^ 2 ≤ q.basicFlowSize * κ * s * N ^ 2 := by gcongr
  have d₈ : 0 ≤ (11 + q.averageConstant) * (q.basicFlowSize * κ * s) * N ^ 2 := by positivity
  rw [abs_le] at b₁ b₂ b₇ c₄ c₅ c₆ ⊢
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, b₇.1, b₇.2, c₄.1, c₄.2, c₅.1, c₅.2, c₆.1, c₆.2]

end JoinedParams

end NLW

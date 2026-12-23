module

public import NLW.Radial.JoinedLinearBasicBudget
public import NLW.Radial.JoinedLinearBasicRest
public import NLW.Radial.JoinedLinearBridgeBasic

import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The errors on the outer interval

Proposition 5.7, step 5 of the proof (the errors on the outer interval). Assuming bounds of the
coefficients and the weight, the properties of `S₀` and its form bound, for a field which vanishes
at `x_-` the pairing of the averaged large term with the outer multiplier, plus `ε` times the
pairing of the unperturbed operator and of the large term with the additional test, is at most `ε β`
times the outer energy. Here `S₀` is the operator `𝒬` of the paper. The number `β` is explicit
(`outerBudget`). It contains the error `θ` of Lemma 5.5. It also contains a term proportional to `b
s`, where `b` bounds `P_b` and `s` is the size of `S₀`; this term does not shrink with `ε` and is
small only if `b` is chosen small after `s`. The gradient bound `Λ` of the weight and the radial
bound `κ` enter as `(K / ε)² Λ` and `(K / ε)² κ`. No scales are chosen in this file. The theorem
`exists_outerBudget_le` in `JoinedLinearBasicSmallness` takes `Λ = ε⁴ / 1000`, `δ = 6 Λ (1 + m₁)`
with `m₁` the radial derivative mass of the shell profile, and `κ = ε⁴`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

/-- The coefficient `β` of the errors on the outer interval. The arguments are the numerical constant
`D` of the cutoffs, the size `s` of `S₀`, the bound `θ` of the form, the bound `Λ` of the logarithmic
gradient of the weight and the resulting change `δ` of the averages, the number `r = √(λ K)`, the
bound `C₁ ε` of the large coefficient, the bounds `b, κ` of the radial coefficients, and `j`. -/
@[expose] noncomputable def outerBudget (q : JoinedParams) (D s θ Λ δ r C₁ b κ j : ℝ) : ℝ :=
  q.basicFlowSize * C₁ * radialBudget D q.averageConstant δ r j + 5 * (1 + 4 * D) ^ 2 * θ +
    720 * D ^ 2 * (q.K / q.ε) ^ 2 * (Λ * s) +
      5 * ((6 + q.averageConstant + D) * (q.basicFlowSize * b) + 2 * q.ε) * s +
        144 * D ^ 2 * (q.K / q.ε) ^ 2 * ((13 + q.averageConstant) * (q.basicFlowSize * κ) * s) +
          5 * (9 + 4 * j + 2 * q.averageConstant) * (q.basicFlowSize * C₁ * q.ε * s)

variable {q : JoinedParams} {s τ : ℝ} {i : Option UnitSphere}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

/-- The numerical constants of the cutoffs. -/
structure BasicCutBounds (D : ℝ) : Prop where
  one_le : 1 ≤ D
  eta : ∀ t, |basicEtaProfile t| ≤ D
  eta_deriv : ∀ t, |deriv basicEtaProfile t| ≤ D
  cut_deriv : ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D

theorem exists_basicCutBounds : ∃ D : ℝ, BasicCutBounds D := by
  obtain ⟨D, h₁, h₂, h₃, h₄⟩ := exists_basicProfile_bound
  exact ⟨D, h₁, h₂, h₃, h₄⟩

/-- The first-order norm of a field with the constant `12 D K / ε`. -/
@[expose] noncomputable def firstOrderNorm (q : JoinedParams) (i : Option UnitSphere) (D : ℝ)
    (F : Smooth) : ℝ :=
  12 * D * (q.K / q.ε) * √(∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i)

/-- The norms of a field which vanishes at `x_-` in terms of its outer energy. -/
theorem outer_norm_bounds {D : ℝ} (hD : 1 ≤ D) (hel : q.ε ≤ q.lam) {F : Smooth}
    (h₀ : ∀ y : (ℝ × ℝ) × Space, (F : Outer → ℝ) (q.left, y) = 0) :
    let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
    let X := ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i
    7 / 30 * N (joinedSmoothRadial F) ^ 2 + q.lam / q.K / 5 * N (q.outerField (some none) F) ^ 2 ≤ X ∧
      q.ε * N F ≤ 4 * q.K * N (joinedSmoothRadial F) ∧
        N (joinedSmoothRadial F) + D * N F ≤ q.firstOrderNorm i D F ∧
          ∀ k : Fin 3, D * N (q.outerField (some (some k)) F) ≤ q.firstOrderNorm i D F := by
  intro N X
  have hX : 0 ≤ X := q.integral_outerDensity_nonneg i F
  have hU : 0 ≤ N (joinedSmoothRadial F) := apply_nonneg N _
  have hK := q.K_pos
  have hl := q.lam_pos
  have hXe : X = _ := q.integral_outerDensity i F
  have hsum : 0 ≤ ∑ k : Fin 3, N (q.outerField (some (some k)) F) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ q.lam / q.K / 5 * N (q.outerField (some none) F) ^ 2 := by positivity
  have hUX : 7 / 30 * N (joinedSmoothRadial F) ^ 2 +
      q.lam / q.K / 5 * N (q.outerField (some none) F) ^ 2 ≤ X := by
    rw [hXe]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hsum)
  have hGX (k : Fin 3) : q.lam / 8 * N (q.outerField (some (some k)) F) ^ 2 ≤ X := by
    have h₁ := Finset.single_le_sum (f := fun k : Fin 3 => N (q.outerField (some (some k)) F) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ q.lam / 8 by positivity)
    rw [hXe]
    refine h₂.trans (le_add_of_nonneg_left (add_nonneg ?_ hV))
    positivity
  have hΦ : q.ε * N F ≤ 4 * q.K * N (joinedSmoothRadial F) := by
    have h₁ := mul_le_mul_of_nonneg_left (seminorm_le_radial (i := i) h₀) q.eps_pos.le
    rw [← mul_assoc, q.eps_mul_length] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
  have hfirst (k : Fin 3) := q.firstOrder_bounds hD hU (Real.sqrt_nonneg X) (Real.sq_sqrt hX) hUX
    (hGX k) hel hΦ
  exact ⟨hUX, hΦ, (hfirst 0).1, fun k => (hfirst k).2⟩

/-- The sum of the four groups of errors. -/
private theorem errors_scalar {ε P w A B T X U Y n D s θ Λ M f C₁ b κ β j k : ℝ} (hε : 0 < ε)
    (hs : 0 ≤ s) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hf : 0 ≤ f) (hD : 0 ≤ D) (hb : 0 ≤ b) (hC₁ : 0 ≤ C₁ * ε)
    (hj : 0 ≤ j) (hU : U ^ 2 ≤ 5 * X) (hY : Y ^ 2 ≤ 5 * (1 + 4 * D) ^ 2 * X)
    (hn : n ^ 2 = 144 * D ^ 2 * k ^ 2 * X) (e₁ : |P - w| ≤ f * (C₁ * ε) * (β * X))
    (e₂ : |ε * B + w| ≤ ε * θ * Y ^ 2 + ε * (5 * (Λ * s) * n ^ 2))
    (e₃ : |A - B| ≤ ((6 + M + D) * (f * b) + 2 * ε) * s * U ^ 2 + (13 + M) * (f * κ) * s * n ^ 2)
    (e₄ : |T| ≤ (9 + 4 * j + 2 * M) * (f * (C₁ * ε) * s) * U ^ 2) :
    |P + ε * A + ε * T| ≤ ε * ((f * C₁ * β + 5 * (1 + 4 * D) ^ 2 * θ + 720 * D ^ 2 * k ^ 2 * (Λ * s) +
      5 * ((6 + M + D) * (f * b) + 2 * ε) * s + 144 * D ^ 2 * k ^ 2 * ((13 + M) * (f * κ) * s) +
        5 * (9 + 4 * j + 2 * M) * (f * C₁ * ε * s)) * X) := by
  rw [hn] at e₂ e₃
  have c₂ := e₂.trans (add_le_add (mul_le_mul_of_nonneg_left hY (mul_nonneg hε.le hθ)) le_rfl)
  have c₃ := e₃.trans (add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) le_rfl)
  have c₄ := e₄.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hmul {a c : ℝ} (h : |a| ≤ c) : |ε * a| ≤ ε * c := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h hε.le
  have d₃ := hmul c₃
  have d₄ := hmul c₄
  have h : P + ε * A + ε * T = (P - w) + (ε * B + w) + ε * (A - B) + ε * T := by ring
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add e₁ c₂)) d₃)) d₄).trans (le_of_eq ?_))
  ring

private theorem radial_plus_le {ε K D U Φ X : ℝ} (hε : 0 < ε) (hK : 0 < K) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hΦ₀ : 0 ≤ Φ) (hU₂ : U ^ 2 ≤ 5 * X) (hΦ : ε * Φ ≤ 4 * K * U) :
    (U + D * (ε / K) * Φ) ^ 2 ≤ 5 * (1 + 4 * D) ^ 2 * X := by
  have h₁ : D * (ε / K) * Φ ≤ 4 * D * U := by
    have h₂ : ε / K * Φ ≤ 4 * U := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK]
      linarith
    calc
      _ = D * (ε / K * Φ) := by ring
      _ ≤ D * (4 * U) := mul_le_mul_of_nonneg_left h₂ hD
      _ = _ := by ring
  have h₂ : 0 ≤ D * (ε / K) * Φ := by positivity
  calc
    _ ≤ ((1 + 4 * D) * U) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = (1 + 4 * D) ^ 2 * U ^ 2 := by ring
    _ ≤ (1 + 4 * D) ^ 2 * (5 * X) := mul_le_mul_of_nonneg_left hU₂ (sq_nonneg _)
    _ = _ := by ring

/-- Proposition 5.7, step 5 of the proof: the sum of the errors on the outer interval. -/
theorem abs_outer_errors_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    {D : ℝ} (hD : BasicCutBounds D) {P₁ : Smooth} {C₁ : ℝ} (hP : q.BasicTame P₁ (C₁ * q.ε))
    (hs : JoinedRadialSupport q.largeSupport P₁) (hS : q.BasicWaveOperator s S₀) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : ℕ) (hform : ∀ {p : ℝ} (hb : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p),
      q.BasicWaveForm hb ((j : ℝ) + 1 / 2) θ S₀) {b κ : ℝ} (hc : q.BasicRadialBounds b κ) {Λ δ r : ℝ}
    (hΛ₀ : 0 ≤ Λ) (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrl : r ^ 2 = q.lam * q.K) (hel : q.ε ≤ q.lam) {F : Smooth}
    (hF : F ∈ smallPeriodic) (h₀ : ∀ y : (ℝ × ℝ) × Space, (F : Outer → ℝ) (q.left, y) = 0)
    (hL : SmallInside (q.cut * (q.calculus P₁ τ).L F)) (hT : SmallInside ((q.calculus P₁ τ).T j F)) :
    |(∫ w, (q.outerMultiplier F : Outer → ℝ) w * ((q.calculus P₁ τ).T j F : Outer → ℝ) w
        ∂q.outerMeasure i) + q.ε * ⟪q.lineVec i hL, q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ +
          q.ε * ⟪q.lineVec i hT, q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      q.ε * (q.outerBudget D s θ Λ δ r C₁ b κ j *
        ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hlarge := hP.basicLarge hs
  have hD₁ := hD.one_le
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hM₀ : 0 ≤ q.averageConstant := zero_le_one.trans hM
  have hf₀ : 0 ≤ q.basicFlowSize := zero_le_one.trans one_le_basicFlowSize
  have hδ₀ : 0 ≤ δ := le_trans (by
    have := smallShellProfile.radialDerivativeMass_nonneg
    positivity) hδ
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨hUX, hΦ, hUN, hGN⟩ := outer_norm_bounds (i := i) hD₁ hel h₀
  have hU : 0 ≤ joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) :=
    apply_nonneg _ _
  have hΦ₀ : 0 ≤ joinedWeightedSeminorm (q.outerMeasure_memLp i) F := apply_nonneg _ _
  have hX := q.integral_outerDensity_nonneg i F
  have hV : 0 ≤ q.lam / q.K / 5 *
      joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some none) F) ^ 2 := by
    have := q.lam_pos
    have := q.K_pos
    positivity
  have hU₂ : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ^ 2 ≤
      5 * ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
    linarith [sq_nonneg (joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F))]
  have hDΦ := mul_nonneg hD₀ hΦ₀
  have e₁ := (abs_largePairing_sub_le (i := i) hq hτ hlarge hD₁ hD.eta hD.eta_deriv hΛ₀ hΛ₁ hΛ hδ hδ₁ j
    hF).trans (basicRadialError_le q hD₁ hM₀ hδ₀ hlarge.nonneg hj hr hr₁ hrl hU hUX hΦ)
  have e₂ := abs_leadPairing_add_form_le (i := i) hq hε hτ hP.1 hs hlarge.smallBounded_radial hS
    (hform hlarge.smallBounded_radial) hθ hD₁ hD.cut_deriv hΛ hΛ₀ (by linarith) hF le_rfl le_rfl hUN hGN
  have e₃ := abs_operator_averagedTest_sub_le (i := i) hτ hc hS hD₁ hD.cut_deriv hΛ hΛ₀ (by linarith) hF
    le_rfl (le_trans (le_add_of_nonneg_right hDΦ) hUN) (le_trans ((le_mul_of_one_le_left hΦ₀ hD₁).trans
      (le_add_of_nonneg_left hU)) hUN) hGN hL
  have e₄ := abs_large_averagedTest_le (i := i) hq hτ hP hs hS hΛ₀ hΛ₁ hΛ hδ hδ₁ j hF hT
  exact errors_scalar q.eps_pos hS.nonneg hθ hM₀ hf₀ hD₀ hc.principal.nonneg hP.nonneg hj hU₂
    (radial_plus_le q.eps_pos q.K_pos hD₀ hU hΦ₀ hU₂ hΦ) (by
      rw [firstOrderNorm, mul_pow, Real.sq_sqrt hX]
      ring) e₁ e₂ e₃ e₄

end JoinedParams

end NLW

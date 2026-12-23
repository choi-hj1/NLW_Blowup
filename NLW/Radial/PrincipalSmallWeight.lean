module

public import NLW.Radial.PrincipalSmallClock
public import NLW.Radial.BasicBCloseConnectPairing
public import NLW.Radial.OuterWeightGradient

import NLW.Radial.PrincipalSmallOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball weight on the overlap, divided by the interface density

(5.29), and step 4 of the proof of Proposition 5.7 (the interface). Assume a clock of the ball with
`0 < ε ≤ 1`, an angular cutoff `ψ` with `IsBallAngularCutoff ψ`, which is one for `ξ(r) ≥ 2`, and a
time `r ≤ r_c` with `ξ(r) ≥ 2` and `ξ(r_c) - ξ(r) ≤ 1 / 2`, so that the cutoff in the weight `t` of
the ball test equals one. The quotient `t / ρ_c` is then nonnegative and at most `2 ε ^ 2`. If
moreover the slope is that of an actual clock and `ξ(r) > 2`, the clock derivative of the quotient
is at most `10 ε ^ 2`. The bound along the scaled rotations is proved in
`NLW.Radial.PrincipalSmallWeightRotation`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {N : ℕ} {ystar : UnitSphere}

local notation "Ξ" => radialXi α (ε ^ 2 * ℓ)
local notation "γ" => joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))
local notation "wt" => localizedBallWeight ε rc N ψ ξ γ ystar

/-- For two radii at distance at most one half the interface densities are
comparable. -/
theorem ballInterfaceRho_div_le (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (N : ℕ) {s ξc : ℝ}
    (hd : ξc - s ≤ 1 / 2) (y ystar : Space) :
    0 < ballInterfaceRho ε N s y ystar ∧ 0 < ballInterfaceRho ε N ξc y ystar ∧
      ballInterfaceRho ε N s y ystar / ballInterfaceRho ε N ξc y ystar ≤ 3 := by
  let d := ‖y - ystar‖ ^ 2
  let H := (ε ^ N * Real.exp ((1 - ε ^ 3) * s)) ^ 2 * d
  let Hc := (ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 * d
  have hH : 0 ≤ H := by positivity
  have hHc : 0 ≤ Hc := by positivity
  have h₁ : 0 < 1 + H := by linarith only [hH]
  have h₂ : 0 < 1 + Hc := by linarith only [hHc]
  refine ⟨inv_pos.2 h₁, inv_pos.2 h₂, ?_⟩
  change (1 + H)⁻¹ / (1 + Hc)⁻¹ ≤ 3
  rw [div_inv_eq_mul, inv_mul_le_iff₀ h₁]
  have he : Real.exp ((1 - ε ^ 3) * ξc) ^ 2 ≤ 3 * Real.exp ((1 - ε ^ 3) * s) ^ 2 := by
    have h3 : Real.exp 1 ≤ 3 := by
      have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1) (by rw [abs_one]))).2
      linarith only [h]
    have hp : ε ^ 3 ≤ 1 := pow_le_one₀ hε hε₁
    have hexp : (1 - ε ^ 3) * ξc + (1 - ε ^ 3) * ξc ≤
        1 + ((1 - ε ^ 3) * s + (1 - ε ^ 3) * s) := by
      have h := mul_le_mul_of_nonneg_left hd (sub_nonneg.2 hp)
      have h' := pow_nonneg hε 3
      linarith only [h, h']
    rw [pow_two, pow_two, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_le_exp.2 hexp).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hc : Hc ≤ 3 * H := by
    calc
      _ = ((ε ^ N) ^ 2 * d) * Real.exp ((1 - ε ^ 3) * ξc) ^ 2 := by
        simp only [Hc]
        ring
      _ ≤ ((ε ^ N) ^ 2 * d) * (3 * Real.exp ((1 - ε ^ 3) * s) ^ 2) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by
        simp only [H]
        ring
  linarith only [hc]

private theorem rate_bounds (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {r : ℝ} (hr : 1 / 2 ≤ ξ r) : 0 ≤ γ r ∧ γ r ≤ 3 := by
  obtain ⟨-, hA, hA₁⟩ := h.coefficient (ξ r)
  have h₃ : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε₁
  have h₅ : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
  rw [joinedClockRate_of_ge hr]
  constructor
  · have h₁ := mul_nonneg (by linarith only [h₃] : 0 ≤ 2 - ε ^ 3) hA.le
    have h₂ := pow_nonneg hε.le 5
    linarith only [h₁, h₂]
  · have h₁ := mul_nonneg (pow_nonneg hε.le 3) hA.le
    linarith only [h₁, h₅, hA₁]

/-- The value of the ball weight where the angular cutoff is one. -/
theorem localizedBallWeight_eq_interface (hψ : IsBallAngularCutoff ψ) {r : ℝ} (hr : 2 ≤ ξ r)
    (y : Space) : wt r y = ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 * ballInterfaceRho ε N (ξ r) y ystar *
      Real.exp (-(∫ u in r..rc, γ u)) := by
  rw [localizedBallWeight, radialWeight, ballInterfaceRho_eq_radialWeightRho ε r N y ystar
    (hψ.one _ hr)]

/-- The factor in front of the ball weight. -/
theorem smallWeight_scale_le (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 ∧ ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 ≤ ε ^ 2 / 2 := by
  have h : ε ^ (3 / 64 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have h' := Real.rpow_pos_of_pos hε (3 / 64 : ℝ)
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_right h (sq_nonneg ε)
  linarith only [this]

/-- The exponential factor of the ball weight is at most one. -/
theorem smallWeight_exp_le (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {r : ℝ} (hr : r ≤ rc) (hξ : 1 / 2 ≤ ξ r) :
    Real.exp (-(∫ u in r..rc, γ u)) ≤ 1 := by
  refine Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hr fun u hu => ?_))
  exact (rate_bounds h hε hε₁ (hξ.trans (h.strictMono.monotone hu.1))).1

/-- On the overlap the quotient `t / ρ_c` is nonnegative and at most `2 ε ^ 2`. -/
theorem localizedBallWeight_div_mem (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsBallAngularCutoff ψ) (hε : 0 < ε) (hε₁ : ε ≤ 1) {r : ℝ} (hr : r ≤ rc)
    (hξ : 2 ≤ ξ r) (hd : ξ rc - ξ r ≤ 1 / 2) (y : Space) :
    wt r y / ballInterfaceRho ε N (ξ rc) y ystar ∈ Icc 0 (2 * ε ^ 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := ballInterfaceRho_div_le hε.le hε₁ N hd y ystar
  obtain ⟨hc, hc'⟩ := smallWeight_scale_le hε hε₁
  have he := smallWeight_exp_le h hε hε₁ hr (by linarith only [hξ])
  have he₀ := Real.exp_pos (-(∫ u in r..rc, γ u))
  have heq : wt r y / ballInterfaceRho ε N (ξ rc) y ystar =
      ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 *
        (ballInterfaceRho ε N (ξ r) y ystar / ballInterfaceRho ε N (ξ rc) y ystar) *
          Real.exp (-(∫ u in r..rc, γ u)) := by
    rw [localizedBallWeight_eq_interface hψ hξ]
    ring
  have hq := div_pos h₁ h₂
  rw [heq]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (ε ^ 2 / 2 * 3) * 1 :=
      mul_le_mul (mul_le_mul hc' h₃ hq.le (by positivity)) he he₀.le (by positivity)
    _ ≤ _ := by linarith only [sq_nonneg ε]

/-- On the overlap the clock derivative of `t / ρ_c` is at most `10 ε ^ 2`. -/
theorem exists_hasDerivAt_localizedBallWeight (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : IsActualRadialSlope α v) (hψ : IsBallAngularCutoff ψ) (hε : 0 < ε) (hε₁ : ε ≤ 1) {r : ℝ}
    (hr : r ≤ rc) (hξ : 2 < ξ r) (hd : ξ rc - ξ r ≤ 1 / 2) (y : Space) :
    ∃ t', HasDerivAt (fun r => wt r y) t' r ∧
      |t' / ballInterfaceRho ε N (ξ rc) y ystar| ≤ 10 * ε ^ 2 := by
  obtain ⟨-, hA, hA₁⟩ := h.coefficient (ξ r)
  have hp3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hp3' := pow_nonneg hε.le 3
  let p : ℝ := ε ^ (2 * N) * ‖y - ystar‖ ^ 2
  have hp : 0 ≤ p := by positivity
  let z : ℝ → ℝ := radialWeightCutoff p ε ψ ξ
  have hzr : z r = p * Real.exp ((2 - 2 * ε ^ 3) * ξ r) := by
    simp only [z, radialWeightCutoff, hψ.one _ hξ.le, one_mul]
  have hz₀ : 0 ≤ z r := by rw [hzr]; positivity
  let z₁ : ℝ := z r * ((2 - 2 * ε ^ 3) * radialA α (v (ξ r)))
  have hz : HasDerivAt z z₁ r := by
    have h₁ : HasDerivAt (fun s => p * Real.exp ((2 - 2 * ε ^ 3) * ξ s)) z₁ r := by
      refine ((((h.hasDerivAt r).const_mul (2 - 2 * ε ^ 3)).exp).const_mul p).congr_deriv ?_
      simp only [z₁, hzr]
      ring
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [h.smooth.continuous.continuousAt.eventually (lt_mem_nhds hξ)] with s hs
    simp only [z, radialWeightCutoff, hψ.one _ hs.le, one_mul]
  have hAc : Continuous fun s => radialA α (v (ξ s)) := by
    unfold radialA
    have hvξ := hv.smooth.continuous.comp h.smooth.continuous
    exact (continuous_const.sub (continuous_const.mul (hvξ.pow 2))).div
      (continuous_const.sub (hvξ.pow 2)) fun s => (h.coefficient (ξ s)).1.ne'
  have hγ : Continuous γ := (contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) (n := 0)
    (contDiff_zero.2 h.smooth.continuous) (contDiff_zero.2 hAc)).continuous
  have hden : 0 < 1 + z r := by linarith only [hz₀]
  have hI := intervalIntegral.integral_hasDerivAt_left (hγ.intervalIntegrable r rc)
    (hγ.stronglyMeasurableAtFilter _ _) hγ.continuousAt
  let T := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2
  have ht : HasDerivAt (fun r => wt r y) (wt r y * (γ r - z₁ / (1 + z r))) r := by
    have h₁ := (((hz.const_add 1).inv hden.ne').const_mul T).mul hI.neg.exp
    refine h₁.congr_deriv ?_
    simp only [localizedBallWeight, radialWeight, radialWeightRho, Pi.inv_apply, Pi.neg_apply,
      neg_neg]
    change _ = T * (1 + z r)⁻¹ * _ * _
    field_simp [hden.ne']
    ring
  refine ⟨_, ht, ?_⟩
  obtain ⟨hq₀, hq⟩ := localizedBallWeight_div_mem (N := N) (ystar := ystar) h hψ hε hε₁ hr hξ.le
    hd y
  have hγb := rate_bounds h hε hε₁ (r := r) (by linarith only [hξ])
  have hzb : z₁ / (1 + z r) ∈ Icc 0 2 := by
    have h₁ : 0 ≤ (2 - 2 * ε ^ 3) * radialA α (v (ξ r)) :=
      mul_nonneg (by linarith only [hp3]) hA.le
    have h₂ : (2 - 2 * ε ^ 3) * radialA α (v (ξ r)) ≤ 2 := by
      have := mul_nonneg hp3' hA.le
      linarith only [this, hA₁]
    refine ⟨div_nonneg (mul_nonneg hz₀ h₁) hden.le, (div_le_iff₀ hden).2 ?_⟩
    have := mul_le_mul_of_nonneg_left h₂ hz₀
    linarith only [this]
  rw [mul_div_right_comm, abs_mul, abs_of_nonneg hq₀]
  have hdiff : |γ r - z₁ / (1 + z r)| ≤ 5 :=
    abs_le.2 ⟨by linarith only [hγb.1, hzb.2], by linarith only [hγb.2, hzb.1]⟩
  exact (mul_le_mul hq hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)

end NLW

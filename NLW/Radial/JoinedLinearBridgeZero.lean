module

public import NLW.Radial.JoinedLinearBridgeBasic
public import NLW.Radial.JoinedLinearBridgeNorm
import NLW.Radial.CutScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of order zero in the joined norms, without perturbation

Proposition 5.4, the last assertion, which is Proposition 5.3 at order zero with `P₁ = 0` and `E =
0`. For every smooth joined field `z = (f, F)` and every weight, `𝒳_0(z) ≤ ε ^ (-55) 𝒴_0(L_b f, L_x
F)`. This holds for `N₀ ≥ 5`, `ℓ > 0`, all small `ε` and every odd `p` within one of the exponent
parameter, with `α = 2 / (p - 1)`. The loss exponent is numerical. This is an a priori bound;
existence of solutions is not treated here.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

theorem K_le_inv : q.K ≤ q.ε⁻¹ := by
  rw [K, radialCut, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le (by norm_num)

theorem eps_le_lam : q.ε ≤ q.lam := by
  have h := Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le
    (show (3 / 64 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at h

variable {q}

private theorem le_of_mul_sq_le {c e n T X : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hT : 0 ≤ T)
    (h : c * n ^ 2 ≤ X) (hX : X ≤ T ^ 2) (hce : 1 ≤ c * e ^ 2) : n ≤ e * T := by
  refine le_of_not_gt fun hlt => ?_
  have h₁ : (e * T) ^ 2 < n ^ 2 := pow_lt_pow_left₀ hlt (mul_nonneg he hT) two_ne_zero
  have h₂ : T ^ 2 ≤ c * (e * T) ^ 2 := by
    rw [mul_pow, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg T) hce
  have h₃ := mul_lt_mul_of_pos_left h₁ hc
  linarith

/-- The outer slots of order zero are bounded by the square root of the outer energy. -/
private theorem sum_outer_le (i : Option UnitSphere) {F : Smooth} {T : ℝ} (hT : 0 ≤ T)
    (h₀ : ∀ y : Cell, (F : Outer → ℝ) (q.left, y) = 0)
    (h : ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i ≤ T ^ 2) :
    ∑ b, joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerComponent b F) ≤
      27 * q.ε⁻¹ ^ 2 * T := by
  let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
  have hε := q.eps_pos
  have hl := q.lam_pos
  have hK := q.K_pos
  have he : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  have hle : q.ε⁻¹ ≤ q.ε⁻¹ ^ 2 := le_self_pow₀ he two_ne_zero
  have hle₁ : 1 ≤ q.ε⁻¹ ^ 2 := he.trans hle
  have hlinv : q.lam⁻¹ ≤ q.ε⁻¹ := inv_anti₀ hε q.eps_le_lam
  rw [q.integral_outerDensity i F] at h
  have hx₀ : 0 ≤ 7 / 30 * N (joinedSmoothRadial F) ^ 2 := by positivity
  have ht₀ : 0 ≤ q.lam / q.K / 5 * N (q.outerField (some none) F) ^ 2 := by positivity
  have hr₀ (k : Fin 3) : 0 ≤ q.lam / 8 * N (q.outerField (some (some k)) F) ^ 2 := by positivity
  rw [Finset.mul_sum, Fin.sum_univ_three] at h
  have hr₀' := hr₀ 0
  have hr₁' := hr₀ 1
  have hr₂' := hr₀ 2
  have hx : N (joinedSmoothRadial F) ≤ 3 * T :=
    le_of_mul_sq_le (c := 7 / 30) (by norm_num) (by norm_num) hT (by linarith) h (by norm_num)
  have ht : N (q.outerField (some none) F) ≤ 3 * q.ε⁻¹ * T := by
    refine le_of_mul_sq_le (c := q.lam / q.K / 5) (by positivity) (by positivity) hT
      (by linarith) h ?_
    have h₁ : q.K * q.lam⁻¹ ≤ q.ε⁻¹ ^ 2 := by
      rw [sq]
      exact mul_le_mul q.K_le_inv hlinv (inv_nonneg.2 hl.le) (inv_nonneg.2 hε.le)
    have h₂ : q.lam / q.K / 5 * (3 * q.ε⁻¹) ^ 2 = 9 / 5 * (q.ε⁻¹ ^ 2 / (q.K * q.lam⁻¹)) := by
      field_simp
      norm_num
    have h₃ : 1 ≤ q.ε⁻¹ ^ 2 / (q.K * q.lam⁻¹) := (one_le_div (by positivity)).2 h₁
    rw [h₂]
    linarith
  have hr (k : Fin 3) : N (q.outerField (some (some k)) F) ≤ 3 * q.ε⁻¹ * T := by
    refine le_of_mul_sq_le (c := q.lam / 8) (by positivity) (by positivity) hT ?_ h ?_
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · have h₁ : 1 ≤ q.lam * q.ε⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_le_div hε).2 q.eps_le_lam
      have h₂ : q.lam / 8 * (3 * q.ε⁻¹) ^ 2 = 9 / 8 * (q.lam * q.ε⁻¹ * q.ε⁻¹) := by ring
      have h₃ := one_le_mul_of_one_le_of_one_le h₁ he
      rw [h₂]
      linarith
  have hF : N F ≤ 12 * q.ε⁻¹ ^ 2 * T := by
    have h₁ : q.right - q.left ≤ 4 * q.ε⁻¹ ^ 2 := by
      have h₂ : q.right - q.left = q.ε⁻¹ * (4 * q.K - 1) := by
        rw [← q.eps_mul_length, inv_mul_cancel_left₀ hε.ne']
      rw [h₂, sq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [q.K_le_inv]) (inv_nonneg.2 hε.le)
    refine (seminorm_le_radial h₀).trans ((mul_le_mul h₁ hx (apply_nonneg _ _)
      (by positivity)).trans_eq (by ring))
  have hsum : ∑ b, N (q.outerComponent b F) = N F + (N (joinedSmoothRadial F) +
      (N (q.outerField (some none) F) + (N (q.outerField (some (some 0)) F) +
        N (q.outerField (some (some 1)) F) + N (q.outerField (some (some 2)) F)))) := by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_three]
    rfl
  have h₁ : q.ε⁻¹ * T ≤ q.ε⁻¹ ^ 2 * T := mul_le_mul_of_nonneg_right hle hT
  have h₂ : T ≤ q.ε⁻¹ ^ 2 * T := le_mul_of_one_le_left hT hle₁
  change ∑ b, N (q.outerComponent b F) ≤ _
  rw [hsum]
  linarith [hr 0, hr 1, hr 2]

/-- The ball slots of order zero are bounded by the square root of the physical ball energy. -/
private theorem sum_ball_le (i : Option UnitSphere) (f : Ball) {T : ℝ} (hT : 0 ≤ T)
    (h : ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i ≤ T ^ 2) :
    ∑ a, joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.ballComponent a f) ≤ 5 * T := by
  let N := joinedWeightedSeminorm (q.ballMeasure_memLp i)
  have h₁ : ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i = ∑ a, N (q.ballComponent a f) ^ 2 := by
    simp only [N, joinedWeightedSeminorm_sq, ballEnergyDensity]
    exact integral_finsetSum _ fun a _ => integrable_joinedSmooth_sq (q.ballMeasure_memLp i) _
  have h₂ (a : Option (Option (Fin 3))) : N (q.ballComponent a f) ≤ T := by
    refine le_of_sq_le_sq ?_ hT
    refine le_trans ?_ (h₁ ▸ h)
    exact Finset.single_le_sum (f := fun a => N (q.ballComponent a f) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  refine (Finset.sum_le_card_nsmul _ _ T fun a _ => h₂ a).trans_eq ?_
  simp [Fintype.card_option]

/-- Proposition 5.4, the last assertion, which is the a priori bound of order zero in Proposition
5.3 with `P₁ = 0` and `E = 0`. For every localization exponent `N₀ ≥ 5`, every `ℓ > 0`, all small
`ε`, every odd `p` within one of the exponent parameter and all parameters `q` with these data,
every smooth joined field `z = (f, F)` and every weight satisfy `𝒳_0(z) ≤ ε ^ (-55) 𝒴_0(L_b f, L_x
F)`. The slots are stored in the measure of any center `i₀`. -/
theorem eventually_joinedLinear_zero {N₀ : ℕ} (hN₀ : 5 ≤ N₀) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∀ (i₀ i : Option UnitSphere) (P₁ : Smooth) (τ : ℝ) (z : q.fieldSpace),
        q.fieldNorm i (q.fieldJet 0 i₀ z) ≤ q.ε⁻¹ ^ 55 *
          q.sourceNorm i (q.sourceJet 0 i₀ (q.ballOperator z.1.1, (q.calculus P₁ τ).L z.1.2)) := by
  obtain ⟨Cρ, -, hbasic⟩ := exists_eventually_joinedLinear_basic
  filter_upwards [hbasic N₀ hN₀ ℓ hℓ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 128 by norm_num)]
    with ε hbasic hε
  intro p hp hpε q hqε hqℓ hqα hqN i₀ i P₁ τ z
  obtain ⟨rc, ξ, ϱ, H, hH⟩ := hbasic p hp hpε q hqε hqℓ hqα hqN
  obtain ⟨hIb, henergy, hmain⟩ := hH i P₁ τ z.1 z.2
  have hε₀ := q.eps_pos
  have he : 128 ≤ q.ε⁻¹ := by
    rw [hqε, le_inv_comm₀ (by norm_num) hε.1, ← one_div]
    exact hε.2.le
  set e := q.ε⁻¹ with hedef
  have he₁ : 1 ≤ e := by linarith
  have he₀ : 0 ≤ e := by linarith
  have hee : e * q.ε = 1 := inv_mul_cancel₀ hε₀.ne'
  set T := basicEnergy H i z.1 with hTdef
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hX := q.integral_outerDensity_nonneg i z.1.2
  have hi : 0 ≤ e * ballBulk H i z.1.1 := mul_nonneg he₀ hIb
  have hT₂ : T ^ 2 = (∫ w, (q.outerDensity z.1.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      e * ballBulk H i z.1.1 := Real.sq_sqrt (add_nonneg hX hi)
  have h₁ := sum_outer_le i hT z.2.2.2.1 (by rw [hT₂]; exact le_add_of_nonneg_right hi)
  have h₂ : ∫ y, q.ballEnergyDensity z.1.1 y ∂q.ballMeasure i ≤ (e ^ 25 * T) ^ 2 := by
    have h₃ : ∫ y, q.ballEnergyDensity z.1.1 y ∂q.ballMeasure i ≤ e ^ 49 * ballBulk H i z.1.1 := by
      have h₄ := mul_le_mul_of_nonneg_left henergy (pow_nonneg he₀ 49)
      rwa [← mul_assoc, ← mul_pow, hee, one_pow, one_mul] at h₄
    have h₅ : ballBulk H i z.1.1 ≤ e * ballBulk H i z.1.1 := le_mul_of_one_le_left hIb he₁
    have h₆ : ballBulk H i z.1.1 ≤ e * T ^ 2 := by
      have h₇ : T ^ 2 ≤ e * T ^ 2 := le_mul_of_one_le_left (sq_nonneg T) he₁
      linarith
    calc
      _ ≤ e ^ 49 * ballBulk H i z.1.1 := h₃
      _ ≤ e ^ 49 * (e * T ^ 2) := mul_le_mul_of_nonneg_left h₆ (pow_nonneg he₀ 49)
      _ = _ := by ring
  have h₃ := sum_ball_le i z.1.1 (mul_nonneg (pow_nonneg he₀ 25) hT) h₂
  rw [q.fieldNorm_fieldJet_zero, q.sourceNorm_sourceJet_zero]
  let Nx := joinedWeightedSeminorm (q.outerMeasure_memLp i) ((q.calculus P₁ τ).L z.1.2)
  let Nb := joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.ballOperator z.1.1)
  have hx : 0 ≤ Nx := apply_nonneg _ _
  have hb : 0 ≤ Nb := apply_nonneg _ _
  have h₄ : T ≤ 4 * e ^ 29 * (Nb + Nx) := by
    have h₅ : T ≤ e * (4 * Nx + e ^ 28 * Nb) := by
      have h₆ := mul_le_mul_of_nonneg_left hmain he₀
      rwa [← mul_assoc, hee, one_mul] at h₆
    have h₇ : e * Nx ≤ e ^ 29 * Nx :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ he₁ (by norm_num)) hx
    have h₈ : 0 ≤ e ^ 29 * Nb := by positivity
    calc
      T ≤ e * (4 * Nx + e ^ 28 * Nb) := h₅
      _ = 4 * (e * Nx) + e ^ 29 * Nb := by ring
      _ ≤ 4 * (e ^ 29 * Nx) + 4 * (e ^ 29 * Nb) := by linarith
      _ = _ := by ring
  have h₅ : e ^ 2 * T ≤ e ^ 25 * T :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he₁ (by norm_num)) hT
  have hS : 0 ≤ e ^ 54 * (Nb + Nx) := by positivity
  calc
    _ ≤ 5 * (e ^ 25 * T) + 27 * e ^ 2 * T := add_le_add h₃ h₁
    _ ≤ 32 * e ^ 25 * T := by linarith
    _ ≤ 32 * e ^ 25 * (4 * e ^ 29 * (Nb + Nx)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = 128 * (e ^ 54 * (Nb + Nx)) := by ring
    _ ≤ e * (e ^ 54 * (Nb + Nx)) := mul_le_mul_of_nonneg_right he hS
    _ = e ^ 55 * (Nb + Nx) := by ring

end JoinedParams

end NLW

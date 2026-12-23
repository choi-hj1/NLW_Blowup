module

public import NLW.Radial.PrincipalSmallEnergyOuter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first-order norm of the outer field up to the interface

Proposition 5.7, step 4 of the proof (the square of the first-order norm is absorbed with a
polynomial loss). Let `F` vanish at `x_-` and let `χ` be the radial cutoff which is one for `1/8 ≤ κ
≤ 1.4 K` and zero for `κ ≤ 1/16` and `κ ≥ 1.45 K`. The square integrals over the part `κ ≤ K` of the
outer line, with the weight `ρ_c` of a center, of `χ F`, of its derivatives `∂ₓ`, `∂_Ω` and of its
scaled rotations are at most a constant times `ε ^ (-6)` times the outer energy of `F`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams}

private theorem eps_le_rpow {s : ℝ} (hs : s ≤ 1) : q.ε ≤ q.ε ^ s := by
  have h := Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le hs
  rwa [Real.rpow_one] at h

private theorem lam_inv_le : q.lam⁻¹ ≤ q.ε⁻¹ :=
  inv_anti₀ q.eps_pos (eps_le_rpow (by norm_num))

private theorem K_le_inv : q.K ≤ q.ε⁻¹ := by
  rw [K, radialCut, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le (by norm_num)

private theorem component_scalar {l K t a b r X : ℝ} (hl : 0 < l) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hlt : l⁻¹ ≤ t) (hKt : K ≤ t) (hr : 0 ≤ r)
    (h : 7 / 30 * a ^ 2 + l / K / 5 * b ^ 2 + l / 8 * r = X) :
    a ^ 2 ≤ 8 * t ^ 2 * X ∧ b ^ 2 ≤ 8 * t ^ 2 * X ∧ r ≤ 8 * t ^ 2 * X := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hb : 0 ≤ l / K / 5 * b ^ 2 := by positivity
  have hr' : 0 ≤ l / 8 * r := by positivity
  have hX : 0 ≤ X := by rw [← h]; positivity
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have htt : t ≤ t ^ 2 := le_self_pow₀ ht two_ne_zero
  have hgo {u v : ℝ} (hv : v ≤ 8 * t ^ 2) (hu : u ≤ v * X) : u ≤ 8 * t ^ 2 * X :=
    hu.trans (mul_le_mul_of_nonneg_right hv hX)
  refine ⟨hgo (v := 5) (by linarith) (by nlinarith only [h, hb, hr', sq_nonneg a]),
    hgo (v := 5 * (K * l⁻¹)) ?_ ?_, hgo (v := 8 * l⁻¹) (by linarith) ?_⟩
  · have h₁ : K * l⁻¹ ≤ t * t := mul_le_mul hKt hlt (inv_pos.2 hl).le (by positivity)
    nlinarith only [h₁, ht₂]
  · have h₂ : l / K / 5 * b ^ 2 ≤ X := by nlinarith only [h, hr', sq_nonneg a]
    calc
      b ^ 2 = 5 * (K * l⁻¹) * (l / K / 5 * b ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  · have h₂ : l / 8 * r ≤ X := by nlinarith only [h, hb, sq_nonneg a]
    calc
      r = 8 * l⁻¹ * (l / 8 * r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- The components of a field which vanishes at `x_-` in the outer energy. -/
theorem small_seminorm_component_sq_le (i : Option UnitSphere) {F : Smooth}
    (h₀ : ∀ y : Cell, (F : Outer → ℝ) (q.left, y) = 0) (a : Option SmallDirection) :
    joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.smallComponent a F) ^ 2 ≤
      128 * q.ε⁻¹ ^ 6 * ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
  let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
  set X := ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i
  have hX : 0 ≤ X := by
    have hl := q.lam_pos
    have hK := q.K_pos
    change 0 ≤ ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i
    rw [q.integral_outerDensity i F]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hsum : 0 ≤ ∑ k : Fin 3, N (q.outerField (some (some k)) F) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨h₁, h₂, h₃⟩ := component_scalar q.lam_pos q.one_le_K ht lam_inv_le K_le_inv hsum
    (q.integral_outerDensity i F).symm
  have ht₂ : q.ε⁻¹ ^ 2 ≤ q.ε⁻¹ ^ 6 := pow_le_pow_right₀ ht (by norm_num)
  have hgo {u : ℝ} (hu : u ≤ 8 * q.ε⁻¹ ^ 2 * X) : u ≤ 128 * q.ε⁻¹ ^ 6 * X := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ hX)
    have h₄ : 0 ≤ q.ε⁻¹ ^ 6 := pow_nonneg (zero_le_one.trans ht) _
    linarith
  rcases a with - | - | - | r
  · have h₄ : N F ≤ (q.right - q.left) * N (joinedSmoothRadial F) := seminorm_le_radial h₀
    have h₅ : q.right - q.left ≤ 4 * q.ε⁻¹ ^ 2 := by
      have h₆ : q.right - q.left = (4 * q.K - 1) * q.ε⁻¹ := by
        rw [← q.eps_mul_length]
        field_simp [q.eps_pos.ne']
      rw [h₆, pow_two, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans ht)
      linarith [K_le_inv (q := q)]
    have h₇ : N F ≤ 4 * q.ε⁻¹ ^ 2 * N (joinedSmoothRadial F) :=
      h₄.trans (mul_le_mul_of_nonneg_right h₅ (apply_nonneg N _))
    calc
      N F ^ 2 ≤ (4 * q.ε⁻¹ ^ 2 * N (joinedSmoothRadial F)) ^ 2 :=
        pow_le_pow_left₀ (apply_nonneg N _) h₇ 2
      _ = 16 * q.ε⁻¹ ^ 4 * N (joinedSmoothRadial F) ^ 2 := by ring
      _ ≤ 16 * q.ε⁻¹ ^ 4 * (8 * q.ε⁻¹ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · exact hgo h₁
  · exact hgo h₂
  · exact hgo ((Finset.single_le_sum (f := fun k : Fin 3 => N (q.outerField (some (some k)) F) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans h₃)

/-- Proposition 5.7, step 4 of the proof. The part `κ ≤ K` of the weighted square integral of a
component of the cut-off field. The field `F` has period one in both angles and vanishes at `x_-`,
and `M` bounds the derivative of the smooth transition function. -/
theorem small_integral_component_outer_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (i : Option UnitSphere) {F : Smooth} (hF : F ∈ smallPeriodic)
    (h₀ : ∀ y : Cell, (F : Outer → ℝ) (q.left, y) = 0) (a : Option SmallDirection) :
    ∫ z in Iic q.right ×ˢ univ, q.smallWeight i z.2.2 *
        smallLineFun (q.smallComponent a (q.smallPlateau * F)) z ^ 2 ∂smallLineMeasure q.S ≤
      (2 + 2 * (36 * M) ^ 2) * (128 * q.ε⁻¹ ^ 6 *
        ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i) := by
  let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
  let g := q.smallComponent a (q.smallPlateau * F)
  have hg : SmallInside g := by
    rcases a with - | k
    · exact q.smallPlateau_inside hF
    · exact q.small_outerField_inside (q.smallPlateau_inside hF) k
  have hφ := hg.mul_left hg.1
  have hr : Continuous fun z : SmallLine => q.smallWeight i z.2.2 :=
    (q.contDiff_smallWeight i).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hi : Integrable (fun z => q.smallWeight i z.2.2 * smallLineFun (g * g) z)
      (smallLineMeasure q.S) :=
    (hr.mul (continuous_smallLineFun hφ.1)).integrable_of_hasCompactSupport
      hφ.hasCompactSupport.mul_left
  have hleft : ∀ w : Outer, w.1 ≤ q.left → ((g * g : Smooth) : Outer → ℝ) w = 0 := fun w hw => by
    have h₁ : (g : Outer → ℝ) w = 0 := by
      refine small_component_plateau_eq_zero a F (Or.inl ?_)
      have h₂ := mul_le_mul_of_nonneg_left hw q.eps_pos.le
      rw [left, mul_div_cancel₀ _ q.eps_pos.ne'] at h₂
      linarith [q.one_le_K]
    change (g : Outer → ℝ) w * (g : Outer → ℝ) w = 0
    rw [h₁, zero_mul]
  have h₁ := small_integral_weight_outer i hφ.1 hleft hi
  have h₂ : ∫ z in Iic q.right ×ˢ univ, q.smallWeight i z.2.2 * smallLineFun g z ^ 2
      ∂smallLineMeasure q.S = ∫ w, ((g * g : Smooth) : Outer → ℝ) w ∂q.outerMeasure i := by
    rw [← h₁]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg (_ * ·) (pow_two _)
  have hsq (u : Smooth) := integrable_joinedSmooth_sq (q.outerMeasure_memLp i) u
  have h₃ : ∫ w, ((g * g : Smooth) : Outer → ℝ) w ∂q.outerMeasure i ≤
      2 * N (q.smallComponent a F) ^ 2 + 2 * (36 * M) ^ 2 * N F ^ 2 := by
    rw [joinedWeightedSeminorm_sq, joinedWeightedSeminorm_sq, ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((hsq _).const_mul _) ((hsq _).const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => mul_self_nonneg _)
      (((hsq _).const_mul _).add ((hsq _).const_mul _)) (Eventually.of_forall fun w => ?_)
    have h₄ := small_abs_component_plateau_le (q := q) hM a F w
    change (g : Outer → ℝ) w * (g : Outer → ℝ) w ≤ 2 * (q.smallComponent a F : Outer → ℝ) w ^ 2 +
      2 * (36 * M) ^ 2 * (F : Outer → ℝ) w ^ 2
    have h₅ := mul_self_le_mul_self (abs_nonneg _) h₄
    rw [abs_mul_abs_self] at h₅
    refine h₅.trans ?_
    have h₆ := two_mul_le_add_sq |(q.smallComponent a F : Outer → ℝ) w|
      (36 * M * |(F : Outer → ℝ) w|)
    rw [mul_pow, sq_abs, sq_abs] at h₆
    have h₇ := sq_abs ((q.smallComponent a F : Outer → ℝ) w)
    have h₈ := sq_abs ((F : Outer → ℝ) w)
    calc
      _ = |(q.smallComponent a F : Outer → ℝ) w| ^ 2 + 2 * |(q.smallComponent a F : Outer → ℝ) w| *
          (36 * M * |(F : Outer → ℝ) w|) + (36 * M) ^ 2 * |(F : Outer → ℝ) w| ^ 2 := by ring
      _ ≤ _ := by
        rw [h₇, h₈]
        linarith only [h₆]
  refine (h₂.trans_le h₃).trans ?_
  have h₄ := small_seminorm_component_sq_le i h₀ a
  have h₅ := small_seminorm_component_sq_le i h₀ none
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2 * (36 * M) ^ 2 by positivity)
  change 2 * (36 * M) ^ 2 * N F ^ 2 ≤ _ at h₆
  linarith

end JoinedParams

end NLW

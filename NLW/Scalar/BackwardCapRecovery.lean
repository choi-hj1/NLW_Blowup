module

public import NLW.Scalar.BackwardCap
public import NLW.Scalar.BackwardCapSystem
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.BackwardEnergyUniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical velocity recovery after backward cap estimates

The drift is applied to the leading capped displacement. Its commutator
contributes a preceding-order displacement term whose coefficient can grow
as a power of the inverse time scale.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "S" => 𝓢(Space, ℂ)
local notation "κ" => (2 * Real.pi)
local notation "J" => backwardBesselLower 1

/-- The zeroth cap is the identity at every radius. -/
theorem backwardCapMap_zero (R : ℝ) : backwardCapMap R 0 = ContinuousLinearMap.id ℂ L² := by
  ext1 u
  apply Lp.ext
  filter_upwards [backwardCapMap_ae R 0 u] with ξ hξ
  simpa only [ContinuousLinearMap.id_apply, backwardCap, pow_zero, Complex.ofReal_one, one_mul]
    using hξ

private theorem norm_recovery_lower_le (u : L²) : ‖J u‖ ≤ ‖u‖ :=
  ((J).le_opNorm u).trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (norm_backwardBesselLower_le 1) (norm_nonneg u))

/-- The order-one drift is bounded using the same drift moments as the capped
energy estimate. -/
theorem norm_backwardBesselDrift_one_le_moments
    (c : Fin 3 → ℂ) (a : Fin 3 → S) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i, ‖c i‖ ≤ M) (ha : ∀ i, backwardBesselMoment 2 (a i) ≤ M) :
    ‖backwardBesselDrift 1 c a‖ ≤ 15 * κ * M := by
  have hcoeff (s : ℤ) (hs : s.natAbs ≤ 2) (i : Fin 3) :
      ‖backwardBesselCoefficient s (c i) (a i)‖ ≤ 5 * M := by
    have hm : backwardBesselMoment s (a i) ≤ M := by
      refine (integral_mono (integrable_backwardBesselMoment_schwartz s (a i))
        (integrable_backwardBesselMoment_schwartz 2 (a i)) fun ξ ↦ ?_).trans (ha i)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hs)
        (norm_nonneg _)
    calc
      _ ≤ ‖c i‖ + (2 : ℝ) ^ s.natAbs * backwardBesselMoment s (a i) :=
        norm_backwardBesselCoefficient_le_moment _ _ _
      _ ≤ M + (2 : ℝ) ^ 2 * M := add_le_add (hc i)
        ((mul_le_mul_of_nonneg_left hm (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hM))
      _ = _ := by ring
  let A (i : Fin 3) : Op :=
    (backwardBesselCoefficient (1 - 1) (c i) (a i)).comp (backwardBesselDeriv i) +
      (backwardBesselDeriv i).comp (backwardBesselCoefficient 1 (c i) (a i))
  have hA (i : Fin 3) : ‖A i‖ ≤ (5 * M) * κ + κ * (5 * M) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hcoeff (1 - 1) (by decide) i) (norm_backwardBesselDeriv_le i)
          (norm_nonneg _) (by positivity))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_backwardBesselDeriv_le i) (hcoeff 1 (by decide) i)
          (norm_nonneg _) (by positivity))
  have hsum : ‖∑ i, A i‖ ≤ 3 * ((5 * M) * κ + κ * (5 * M)) := by
    calc
      _ ≤ ∑ i, ‖A i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, ((5 * M) * κ + κ * (5 * M)) := Finset.sum_le_sum fun i _ ↦ hA i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
  change ‖(1 / 2 : ℂ) • ∑ i, A i‖ ≤ _
  rw [norm_smul, norm_div, norm_one, Complex.norm_two]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)

/-- The capped physical velocity is the capped shifted velocity minus the
order-one drift of the capped displacement, plus the lowered displacement
remainder of the cap system. -/
theorem backwardCap_physicalVelocity_eq (P : Op) (hP : Function.Commute P J)
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (Z Zt : ℝ → L²) (t : ℝ) :
    P (J (Zt t)) =
      P (J (backwardTestVelocityLift 1 b β Z Zt t)) -
        backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
          (P (J (Z t))) +
        J (backwardCapDisplacementRemainder P b
          (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t)) := by
  rw [hP (Z t), ← backwardBesselDrift_order_two_lift]
  simp only [backwardTestVelocityLift, show (1 : ℤ) + 1 = 2 by decide, backwardBesselDriftShift,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, Complex.ofReal_neg,
    neg_smul, Pi.neg_apply, backwardCapDisplacementRemainder, backwardCapCommutator_apply,
    map_add, map_sub, map_neg, map_smul]
  rw [hP (backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t)),
    hP (J (Z t))]
  abel

/-- For multipliers commuting with Bessel lowering and normalized derivatives,
the leading recovery constant uses a uniform coefficient moment and the
leading commutator constant. Only the preceding cap pays the growing cost. -/
theorem norm_backwardCap_physicalVelocity_le (P Q : Op)
    (hPlower : Function.Commute P J)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (Z Zt : ℝ → L²) (t : ℝ) {M L B : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hβ : ∀ i, ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M)
    (hcomm : ∀ s : ℤ, 1 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator P (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound P Q L B x) :
    ‖P (J (Zt t))‖ ≤
      (1 + 15 * κ * M + |b| + 3 * κ * L) *
        (‖P (J (Z t))‖ + ‖P (J (backwardTestVelocityLift 1 b β Z Zt t))‖) +
      (3 * κ * B) * ‖Q (J (Z t))‖ := by
  let c : Fin 3 → ℂ := fun i ↦ (β i).constant t
  let a : Fin 3 → S := fun i ↦ (β i).profile t
  let u := P (J (Z t))
  let v := P (J (backwardTestVelocityLift 1 b β Z Zt t))
  let z := Q (J (Z t))
  let r := backwardCapDisplacementRemainder P b c a (Z t)
  let T := backwardBesselDrift 1 c a
  let K := 15 * κ * M
  let A := 3 * κ * L
  let D := 3 * κ * B
  change ‖P (J (Zt t))‖ ≤ (1 + K + |b| + A) * (‖u‖ + ‖v‖) + D * ‖z‖
  have hd : ‖T‖ ≤ K := norm_backwardBesselDrift_one_le_moments c a hM
    (fun i ↦ (hβ i).1) (fun i ↦ (hβ i).2)
  have hTu : ‖T u‖ ≤ K * ‖u‖ :=
    (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg u))
  have hlo := hcomm 1 (by decide) (by decide)
  have hhi := hcomm 2 (by decide) (by decide)
  let e := backwardCapCommutator P (backwardBesselDrift 2 c a) (Z t)
  have he : ‖e‖ ≤ (3 * κ) * backwardCapInputBound P Q L B (Z t) :=
    norm_backwardCapCommutator_drift_le P Q hP hQ hL hB 2 c a hlo hhi (Z t)
  have he' : ‖e‖ ≤ A * ‖u‖ + D * ‖z‖ := by
    refine he.trans_eq ?_
    dsimp only [backwardCapInputBound, u, z, A, D]
    ring
  have hb : ‖(b : ℂ) • u‖ = |b| * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hr : ‖J r‖ ≤ (A * ‖u‖ + D * ‖z‖) + |b| * ‖u‖ := by
    apply (norm_recovery_lower_le r).trans
    change ‖e + (b : ℂ) • u‖ ≤ _
    exact (norm_add_le e ((b : ℂ) • u)).trans (add_le_add he' hb.le)
  have hrec : P (J (Zt t)) = v - T u + J r :=
    backwardCap_physicalVelocity_eq P hPlower b β Z Zt t
  have hnonneg : 0 ≤ (K + |b| + A) * ‖v‖ + ‖u‖ := by
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    positivity
  rw [hrec]
  calc
    _ ≤ (‖v‖ + ‖T u‖) + ‖J r‖ :=
      (norm_add_le (v - T u) (J r)).trans (add_le_add (norm_sub_le v (T u)) le_rfl)
    _ ≤ (‖v‖ + K * ‖u‖) + ((A * ‖u‖ + D * ‖z‖) + |b| * ‖u‖) :=
      add_le_add (add_le_add le_rfl hTu) hr
    _ ≤ _ := (le_add_of_nonneg_right hnonneg).trans_eq (by ring)

/-- The pointwise recovery bound for successive Fourier caps, with
constants independent of their common radius. -/
theorem norm_backwardCap_physicalVelocity_succ_le
    (R b : ℝ) (k : ℕ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (Z Zt : ℝ → L²) (t : ℝ) {M L B : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hβ : ∀ i, ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M)
    (hcomm : ∀ s : ℤ, 1 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap R (k + 1))
        (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k) L B x) :
    let P := backwardCapMap R (k + 1)
    let Q := backwardCapMap R k
    ‖P (J (Zt t))‖ ≤
      (1 + 15 * κ * M + |b| + 3 * κ * L) *
        (‖P (J (Z t))‖ + ‖P (J (backwardTestVelocityLift 1 b β Z Zt t))‖) +
      (3 * κ * B) * ‖Q (J (Z t))‖ :=
  norm_backwardCap_physicalVelocity_le (backwardCapMap R (k + 1)) (backwardCapMap R k)
    (backwardCapMap_commute_lower R (k + 1) 1) (backwardCapMap_commute_deriv R (k + 1))
    (backwardCapMap_commute_deriv R k) b β Z Zt t hM hL hB hβ hcomm

/-- At order zero the identity cap introduces no commutator loss. -/
theorem norm_backwardCap_physicalVelocity_zero_le
    (R b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (Z Zt : ℝ → L²) (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ i, ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M) :
    ‖backwardCapMap R 0 (J (Zt t))‖ ≤ (1 + 15 * κ * M + |b|) *
      (‖J (Z t)‖ + ‖J (backwardTestVelocityLift 1 b β Z Zt t)‖) := by
  have h := norm_backwardCap_physicalVelocity_le (backwardCapMap R 0) (backwardCapMap R 0)
    (backwardCapMap_commute_lower R 0 1) (backwardCapMap_commute_deriv R 0)
    (backwardCapMap_commute_deriv R 0) b β Z Zt t hM (L := 0) (B := 0) le_rfl le_rfl hβ
    (fun s _ _ i x ↦ by
      simp only [backwardCapMap_zero, backwardCapCommutator_apply, ContinuousLinearMap.id_apply,
        sub_self, norm_zero, backwardCapInputBound, zero_mul, add_zero, le_refl])
  simpa only [backwardCapMap_zero, ContinuousLinearMap.id_apply, mul_zero, zero_mul, add_zero] using h

private theorem lpNorm_two_const_mul_recovery {μ : Measure ℝ} (f : ℝ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun t ↦ c * f t) 2 μ = c * lpNorm f 2 μ := by
  change lpNorm (c • f) 2 μ = c * lpNorm f 2 μ
  simpa only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hc] using
    lpNorm_const_smul (p := 2) c f μ

/-- If a slice bound pays a preceding-order cost of `H ^ (-d)`, then
weighting the output by `U * H ^ (-A)` requires the preceding order with
weight `U * H ^ (-(A + d))`. The two constants are preserved in the time norm. -/
theorem memLp_lpNorm_backwardCap_of_weighted_le
    {μ : Measure ℝ} {H U v e u : ℝ → ℝ} {A d C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hH : ∀ᵐ t ∂μ, 0 < H t) (hU : ∀ᵐ t ∂μ, 0 ≤ U t)
    (hv : ∀ᵐ t ∂μ, 0 ≤ v t)
    (hle : ∀ᵐ t ∂μ, v t ≤ C * e t + (D * H t ^ (-d)) * u t)
    (hm : AEStronglyMeasurable (fun t ↦ (U t * H t ^ (-A)) * v t) μ)
    (he : MemLp (fun t ↦ (U t * H t ^ (-A)) * e t) 2 μ)
    (hu : MemLp (fun t ↦ (U t * H t ^ (-(A + d))) * u t) 2 μ) :
    MemLp (fun t ↦ (U t * H t ^ (-A)) * v t) 2 μ ∧
      lpNorm (fun t ↦ (U t * H t ^ (-A)) * v t) 2 μ ≤
        C * lpNorm (fun t ↦ (U t * H t ^ (-A)) * e t) 2 μ +
          D * lpNorm (fun t ↦ (U t * H t ^ (-(A + d))) * u t) 2 μ := by
  let F (t : ℝ) := (U t * H t ^ (-A)) * v t
  let E (t : ℝ) := (U t * H t ^ (-A)) * e t
  let G (t : ℝ) := (U t * H t ^ (-(A + d))) * u t
  have hE : MemLp (fun t ↦ C * E t) 2 μ := he.const_mul C
  have hG : MemLp (fun t ↦ D * G t) 2 μ := hu.const_mul D
  have hsum : MemLp ((fun t ↦ C * E t) + (fun t ↦ D * G t)) 2 μ := hE.add hG
  have hnorm : ∀ᵐ t ∂μ, ‖F t‖ ≤ C * E t + D * G t := by
    filter_upwards [hH, hU, hv, hle] with t hHt hUt hvt hlet
    have hw : 0 ≤ U t * H t ^ (-A) := mul_nonneg hUt (Real.rpow_nonneg hHt.le _)
    rw [show ‖F t‖ = F t from Real.norm_of_nonneg (mul_nonneg hw hvt)]
    calc
      _ ≤ (U t * H t ^ (-A)) * (C * e t + (D * H t ^ (-d)) * u t) :=
        mul_le_mul_of_nonneg_left hlet hw
      _ = _ := by
        dsimp only [E, G]
        rw [show -(A + d) = -A + -d by ring, Real.rpow_add hHt]
        ring
  refine ⟨hsum.mono' hm hnorm, ?_⟩
  calc
    lpNorm F 2 μ ≤ lpNorm ((fun t ↦ C * E t) + (fun t ↦ D * G t)) 2 μ :=
      ENNReal.toReal_mono hsum.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hnorm)
    _ ≤ lpNorm (fun t ↦ C * E t) 2 μ + lpNorm (fun t ↦ D * G t) 2 μ :=
      lpNorm_add_le hE (by norm_num)
    _ = _ := by rw [lpNorm_two_const_mul_recovery E hC, lpNorm_two_const_mul_recovery G hD]

/-- The successor cap estimate recovers the physical velocity in weighted
time L². A commutator cost `B * H ^ (-d)` uses the displacement at cap
order `k` and exponent `A + d`, while the shifted energy at order `k + 1`
stays at exponent `A`. The constants are independent of the cap radius. -/
theorem memLp_lpNorm_backwardCap_physicalVelocity_succ
    {μ : Measure ℝ} {H U : ℝ → ℝ} (R b : ℝ) (k : ℕ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (Z Zt : ℝ → L²)
    {A d M L B : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hH : ∀ᵐ t ∂μ, 0 < H t) (hU : ∀ᵐ t ∂μ, 0 ≤ U t)
    (hβ : ∀ᵐ t ∂μ, ∀ i, ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M)
    (hcomm : ∀ᵐ t ∂μ, ∀ s : ℤ, 1 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap R (k + 1))
        (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k) L
          (B * H t ^ (-d)) x) :
    let P := backwardCapMap R (k + 1)
    let Q := backwardCapMap R k
    let W := backwardTestVelocityLift 1 b β Z Zt
    let V (t : ℝ) := (U t * H t ^ (-A)) * ‖P (J (Zt t))‖
    let E (t : ℝ) := (U t * H t ^ (-A)) * (‖P (J (Z t))‖ + ‖P (J (W t))‖)
    let G (t : ℝ) := (U t * H t ^ (-(A + d))) * ‖Q (J (Z t))‖
    AEStronglyMeasurable V μ → MemLp E 2 μ → MemLp G 2 μ →
      MemLp V 2 μ ∧ lpNorm V 2 μ ≤
        (1 + 15 * κ * M + |b| + 3 * κ * L) * lpNorm E 2 μ +
          (3 * κ * B) * lpNorm G 2 μ := by
  dsimp only
  intro hm he hu
  refine memLp_lpNorm_backwardCap_of_weighted_le (by positivity) (by positivity) hH hU
    (ae_of_all _ fun _ ↦ norm_nonneg _) ?_ hm he hu
  filter_upwards [hH, hβ, hcomm] with t hHt hβt hcommt
  have hBt := mul_nonneg hB (Real.rpow_nonneg hHt.le (-d))
  have h := norm_backwardCap_physicalVelocity_succ_le R b k β Z Zt t hM hL hBt hβt hcommt
  simpa only [mul_assoc] using h

/-- At cap order zero the weighted physical velocity uses the same exponent
as the shifted energy, with no preceding-order integrability hypothesis. -/
theorem memLp_lpNorm_backwardCap_physicalVelocity_zero
    {μ : Measure ℝ} {H U : ℝ → ℝ} (R b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (Z Zt : ℝ → L²)
    {A M : ℝ} (hM : 0 ≤ M) (hH : ∀ᵐ t ∂μ, 0 < H t) (hU : ∀ᵐ t ∂μ, 0 ≤ U t)
    (hβ : ∀ᵐ t ∂μ, ∀ i, ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M) :
    let V (t : ℝ) := (U t * H t ^ (-A)) * ‖backwardCapMap R 0 (J (Zt t))‖
    let E (t : ℝ) := (U t * H t ^ (-A)) *
      (‖J (Z t)‖ + ‖J (backwardTestVelocityLift 1 b β Z Zt t)‖)
    AEStronglyMeasurable V μ → MemLp E 2 μ →
      MemLp V 2 μ ∧ lpNorm V 2 μ ≤ (1 + 15 * κ * M + |b|) * lpNorm E 2 μ := by
  dsimp only
  intro hm he
  have hc : 0 ≤ 1 + 15 * κ * M + |b| := by positivity
  have hu : MemLp (fun t ↦ (U t * H t ^ (-(A + 0))) * (0 : ℝ)) 2 μ := by
    simp only [mul_zero]
    exact MemLp.zero (μ := μ) (p := 2) (ε := ℝ)
  have hle : ∀ᵐ t ∂μ, ‖backwardCapMap R 0 (J (Zt t))‖ ≤
      (1 + 15 * κ * M + |b|) * (‖J (Z t)‖ + ‖J (backwardTestVelocityLift 1 b β Z Zt t)‖) +
        (0 * H t ^ (-(0 : ℝ))) * 0 := by
    filter_upwards [hβ] with t hβt
    simpa only [zero_mul, add_zero] using norm_backwardCap_physicalVelocity_zero_le R b β Z Zt t hM hβt
  have h := memLp_lpNorm_backwardCap_of_weighted_le hc (D := 0) le_rfl hH hU
    (ae_of_all _ fun _ ↦ norm_nonneg _) hle hm he hu
  simpa only [zero_mul, add_zero] using h

end NLW

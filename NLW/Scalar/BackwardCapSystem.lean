module

public import NLW.Scalar.BackwardTestSystem
public import NLW.Scalar.BackwardBesselPair

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The capped first-order test system

A bounded spatial Fourier multiplier can be applied to the two-domain wave
system in the order-two and order-one charts. The resulting errors are spatial
coefficient commutators, and the source is acted on by the same multiplier.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "Op" => L² →L[ℂ] L²
local notation "κ" => (2 * Real.pi)

/-- The commutator with the sign that appears after applying the cap to the
negative spatial terms of the first-order equation. -/
@[expose] noncomputable def backwardCapCommutator (P A : Op) : Op :=
  A.comp P - P.comp A

/-- The commutator acts by the spatial operator after the cap minus the
cap after the spatial operator. -/
theorem backwardCapCommutator_apply (P A : Op) (x : L²) :
    backwardCapCommutator P A x = A (P x) - P (A x) := by
  simp only [backwardCapCommutator, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]

/-- Constant coefficient multiplication commutes with the cap. Only the
Schwartz Fourier coefficient contributes to the commutator. -/
theorem backwardCapCommutator_coefficient_eq_zero_constant (P : Op)
    (s : ℤ) (c : ℂ) (a : S) :
    backwardCapCommutator P (backwardBesselCoefficient s c a) =
      backwardCapCommutator P (backwardBesselCoefficient s 0 a) := by
  ext1 x
  simp only [backwardCapCommutator_apply, backwardBesselCoefficient,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, add_sub_add_left_eq_sub]

/-- Capped displacement remainder in the order-one form domain. -/
@[expose] noncomputable def backwardCapDisplacementRemainder (P : Op) (b : ℝ)
    (c : Fin 3 → ℂ) (a : Fin 3 → S) (Z : L²) : L² :=
  backwardCapCommutator P (backwardBesselDrift 2 c a) Z +
    (b : ℂ) • P (backwardBesselLower 1 Z)

/-- Capped velocity remainder in the ambient order-zero chart. -/
@[expose] noncomputable def backwardCapVelocityRemainder (P : Op) (b : ℝ)
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → S) (Z w : L²) : L² :=
  backwardCapCommutator P (backwardBesselDrift 1 c a) w +
    backwardCapCommutator P (backwardBesselDivergence 2 d f) Z +
    (b : ℂ) • P (backwardBesselLower 1 w)

/-- Applying a bounded cap which commutes with lowering gives the exact
two-domain forced wave equations. The stiffness and drift are evaluated on
the capped fields, with all cap errors in the displayed remainders. -/
theorem hasDerivAt_backwardCapEnergy_system (P : Op)
    (hP : Function.Commute P (backwardBesselLower 1))
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Z W : ℝ → L²} {source : L²} {t : ℝ}
    (hZ : HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s))
      (W t - backwardBesselDriftShift 2 (-b) β t (Z t)) t)
    (hW : HasDerivAt (fun s ↦ backwardBesselLower 1 (W s))
      (source - backwardBesselDriftShift 1 (-b) β t (W t) -
        backwardBesselDivergence 2 (fun i k ↦ (g i k).constant t)
          (fun i k ↦ (g i k).profile t) (Z t)) t) :
    HasDerivAt (fun s ↦ backwardBesselLower 1 (P (Z s)))
      (P (W t) - backwardBesselDrift 2 (fun i ↦ (β i).constant t)
        (fun i ↦ (β i).profile t) (P (Z t)) +
        backwardCapDisplacementRemainder P b (fun i ↦ (β i).constant t)
          (fun i ↦ (β i).profile t) (Z t)) t ∧
    HasDerivAt (fun s ↦ backwardBesselLower 1 (P (W s)))
      (-backwardBesselDrift 1 (fun i ↦ (β i).constant t)
        (fun i ↦ (β i).profile t) (P (W t)) -
        backwardBesselDivergence 2 (fun i k ↦ (g i k).constant t)
          (fun i k ↦ (g i k).profile t) (P (Z t)) +
        backwardCapVelocityRemainder P b (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
          (fun i k ↦ (g i k).constant t) (fun i k ↦ (g i k).profile t) (Z t) (W t) + P source) t := by
  have hZ' := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hZ
  have hW' := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hW
  have hcurve (U : ℝ → L²) :
      (⇑P ∘ fun s ↦ backwardBesselLower 1 (U s)) =
        fun s ↦ backwardBesselLower 1 (P (U s)) := funext fun s ↦ hP (U s)
  simp only [ContinuousLinearMap.coe_restrictScalars', hcurve] at hZ' hW'
  constructor
  · refine hZ'.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, Complex.ofReal_neg, neg_smul, Pi.neg_apply, backwardCapDisplacementRemainder,
      backwardCapCommutator_apply, map_add, map_sub, map_neg, map_smul]
    abel
  · refine hW'.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, Complex.ofReal_neg, neg_smul, Pi.neg_apply, backwardCapVelocityRemainder,
      backwardCapCommutator_apply, map_add, map_sub, map_neg, map_smul]
    abel

/-- The drift commutator is a sum of coefficient commutators. The cap only
needs to commute with the normalized coordinate derivatives. -/
theorem backwardCapCommutator_drift (P : Op)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S) (x : L²) :
    backwardCapCommutator P (backwardBesselDrift s c a) x =
      (1 / 2 : ℂ) • ∑ i : Fin 3,
        (backwardCapCommutator P (backwardBesselCoefficient (s - 1) (c i) (a i))
            (backwardBesselDeriv i x) +
          backwardBesselDeriv i (backwardCapCommutator P (backwardBesselCoefficient s (c i) (a i)) x)) := by
  simp only [backwardCapCommutator_apply, backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    map_smul, map_sum, map_add, map_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  repeat rw [hP i]
  abel

/-- Each divergence-form commutator has a normalized derivative on each side
of the coefficient commutator. -/
theorem backwardCapCommutator_divergence (P : Op)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (s : ℤ) (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S) (x : L²) :
    backwardCapCommutator P (backwardBesselDivergence s c a) x =
      - ∑ i : Fin 3, ∑ k : Fin 3,
        backwardBesselDeriv i
          (backwardCapCommutator P (backwardBesselCoefficient (s - 1) (c i k) (a i k))
            (backwardBesselDeriv k x)) := by
  simp only [backwardCapCommutator_apply, backwardBesselDivergence, FunLike.coe_neg, Pi.neg_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_neg, map_sum, map_sub]
  rw [show ∀ u v : L², -u - -v = -(u - v) by intro u v; abel]
  simp only [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hP i, hP k]

private theorem cap_norm_deriv_le (i : Fin 3) (x : L²) :
    ‖backwardBesselDeriv i x‖ ≤ κ * ‖x‖ :=
  ((backwardBesselDeriv i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_backwardBesselDeriv_le i) (norm_nonneg _))

/-- A bound on a coefficient commutator can keep the leading capped input
and the preceding capped input separate. For cap orders `k` and `k-1` the
same lower input chart is used for both terms. -/
@[expose] noncomputable def backwardCapInputBound (P Q : Op) (L H : ℝ) (x : L²) : ℝ :=
  L * ‖P (backwardBesselLower 1 x)‖ + H * ‖Q (backwardBesselLower 1 x)‖

private theorem cap_inputBound_deriv (P Q : Op)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (i : Fin 3) (x : L²) :
    backwardCapInputBound P Q L H (backwardBesselDeriv i x) ≤
      κ * backwardCapInputBound P Q L H x := by
  unfold backwardCapInputBound
  rw [backwardBesselLower_deriv, hP i, hQ i]
  calc
    _ ≤ L * (κ * ‖P (backwardBesselLower 1 x)‖) + H * (κ * ‖Q (backwardBesselLower 1 x)‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (cap_norm_deriv_le _ _) hL)
        (mul_le_mul_of_nonneg_left (cap_norm_deriv_le _ _) hH)
    _ = _ := by ring

/-- Bounds on the two coefficient orders imply the drift bound without
merging the leading and lower-order constants. -/
theorem norm_backwardCapCommutator_drift_le (P Q : Op)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (hlo : ∀ i x, ‖backwardCapCommutator P (backwardBesselCoefficient (s - 1) 0 (a i)) x‖ ≤
      backwardCapInputBound P Q L H x)
    (hhi : ∀ i x, ‖backwardCapCommutator P (backwardBesselCoefficient s 0 (a i)) x‖ ≤
      backwardCapInputBound P Q L H x)
    (x : L²) :
    ‖backwardCapCommutator P (backwardBesselDrift s c a) x‖ ≤
      (3 * κ) * backwardCapInputBound P Q L H x := by
  let p (i : Fin 3) := backwardCapCommutator P (backwardBesselCoefficient (s - 1) (c i) (a i))
    (backwardBesselDeriv i x)
  let q (i : Fin 3) := backwardBesselDeriv i
    (backwardCapCommutator P (backwardBesselCoefficient s (c i) (a i)) x)
  have hp (i : Fin 3) : ‖p i‖ ≤ κ * backwardCapInputBound P Q L H x := by
    dsimp only [p]
    rw [backwardCapCommutator_coefficient_eq_zero_constant]
    exact (hlo i _).trans (cap_inputBound_deriv P Q hP hQ hL hH i x)
  have hq (i : Fin 3) : ‖q i‖ ≤ κ * backwardCapInputBound P Q L H x := by
    dsimp only [q]
    rw [backwardCapCommutator_coefficient_eq_zero_constant]
    exact (cap_norm_deriv_le i _).trans (mul_le_mul_of_nonneg_left (hhi i x) (by positivity))
  have hsum : ‖∑ i : Fin 3, (p i + q i)‖ ≤ 3 * (κ * backwardCapInputBound P Q L H x +
      κ * backwardCapInputBound P Q L H x) := by
    calc
      _ ≤ ∑ i : Fin 3, ‖p i + q i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, (κ * backwardCapInputBound P Q L H x +
          κ * backwardCapInputBound P Q L H x) :=
        Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans (add_le_add (hp i) (hq i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
  rw [backwardCapCommutator_drift P hP, norm_smul, norm_div, norm_one, Complex.norm_two]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)

/-- A bound at the intermediate coefficient order gives the stiffness
commutator bound, with the two normalized derivatives paid separately. -/
theorem norm_backwardCapCommutator_divergence_le (P Q : Op)
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (s : ℤ) (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S)
    (hcoeff : ∀ i k x, ‖backwardCapCommutator P (backwardBesselCoefficient (s - 1) 0 (a i k)) x‖ ≤
      backwardCapInputBound P Q L H x)
    (x : L²) :
    ‖backwardCapCommutator P (backwardBesselDivergence s c a) x‖ ≤
      (9 * κ ^ 2) * backwardCapInputBound P Q L H x := by
  let p (i k : Fin 3) := backwardBesselDeriv i
    (backwardCapCommutator P (backwardBesselCoefficient (s - 1) (c i k) (a i k))
      (backwardBesselDeriv k x))
  have hp (i k : Fin 3) : ‖p i k‖ ≤ κ * (κ * backwardCapInputBound P Q L H x) := by
    dsimp only [p]
    rw [backwardCapCommutator_coefficient_eq_zero_constant]
    exact (cap_norm_deriv_le i _).trans (mul_le_mul_of_nonneg_left
      ((hcoeff i k _).trans (cap_inputBound_deriv P Q hP hQ hL hH k x)) (by positivity))
  rw [backwardCapCommutator_divergence P hP, norm_neg]
  change ‖∑ i : Fin 3, ∑ k : Fin 3, p i k‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 3, ‖∑ k : Fin 3, p i k‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, ‖p i k‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, κ * (κ * backwardCapInputBound P Q L H x) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hp i k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- The leading remainder constant only uses the leading coefficient
commutator constants and the constant shift. -/
@[expose] noncomputable def backwardCapLeadingRemainderBound (b Lβ Lg : ℝ) : ℝ :=
  |b| + 3 * κ * Lβ + 9 * κ ^ 2 * Lg

/-- The coefficient cost at the preceding cap order is separated from the
leading remainder constant. -/
@[expose] noncomputable def backwardCapLowerRemainderBound (Hβ Hg : ℝ) : ℝ :=
  3 * κ * Hβ + 9 * κ ^ 2 * Hg

/-- Coefficient commutators at drift orders zero, one and two, and stiffness
order one, give both form remainders. The preceding-order capped energy
enters as a separate added term, with no contribution to the leading rate. -/
theorem norm_backwardCapEnergy_remainders (P Q : Op)
    (hPlower : Function.Commute P (backwardBesselLower 1))
    (hQlower : Function.Commute Q (backwardBesselLower 1))
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    (b : ℝ) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → S)
    {Lβ Hβ Lg Hg : ℝ} (hLβ : 0 ≤ Lβ) (hHβ : 0 ≤ Hβ) (hLg : 0 ≤ Lg) (hHg : 0 ≤ Hg)
    (hβ : ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator P (backwardBesselCoefficient s 0 (a i)) x‖ ≤
        backwardCapInputBound P Q Lβ Hβ x)
    (hg : ∀ i k x, ‖backwardCapCommutator P (backwardBesselCoefficient 1 0 (f i k)) x‖ ≤
      backwardCapInputBound P Q Lg Hg x)
    (Z w : L²) :
    let E := ‖backwardBesselLower 1 (P Z)‖ + ‖backwardBesselLower 1 (P w)‖
    let Eprev := ‖backwardBesselLower 1 (Q Z)‖ + ‖backwardBesselLower 1 (Q w)‖
    let bound := backwardCapLeadingRemainderBound b Lβ Lg * E +
      backwardCapLowerRemainderBound Hβ Hg * Eprev
    ‖backwardCapDisplacementRemainder P b c a Z‖ ≤ bound ∧
      ‖backwardCapVelocityRemainder P b c a d f Z w‖ ≤ bound := by
  dsimp only
  let E := ‖backwardBesselLower 1 (P Z)‖ + ‖backwardBesselLower 1 (P w)‖
  let Eprev := ‖backwardBesselLower 1 (Q Z)‖ + ‖backwardBesselLower 1 (Q w)‖
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEprev : 0 ≤ Eprev := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) :
      backwardCapInputBound P Q L H Z ≤ L * E + H * Eprev := by
    rw [backwardCapInputBound, hPlower Z, hQlower Z]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hL)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hH)
  have hw {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) :
      backwardCapInputBound P Q L H w ≤ L * E + H * Eprev := by
    rw [backwardCapInputBound, hPlower w, hQlower w]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hL)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hH)
  have hdZ := (norm_backwardCapCommutator_drift_le P Q hP hQ hLβ hHβ 2 c a
    (hβ 1 (by norm_num) (by norm_num)) (hβ 2 (by norm_num) (by norm_num)) Z).trans
      (mul_le_mul_of_nonneg_left (hZ hLβ hHβ) (by positivity))
  have hdw := (norm_backwardCapCommutator_drift_le P Q hP hQ hLβ hHβ 1 c a
    (hβ 0 (by norm_num) (by norm_num)) (hβ 1 (by norm_num) (by norm_num)) w).trans
      (mul_le_mul_of_nonneg_left (hw hLβ hHβ) (by positivity))
  have hm := (norm_backwardCapCommutator_divergence_le P Q hP hQ hLg hHg 2 d f hg Z).trans
    (mul_le_mul_of_nonneg_left (hZ hLg hHg) (by positivity))
  have hb (x : L²) : ‖(b : ℂ) • P (backwardBesselLower 1 x)‖ =
      |b| * ‖backwardBesselLower 1 (P x)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hPlower x]
  have hKb : 0 ≤ (9 * κ ^ 2) * (Lg * E + Hg * Eprev) := by positivity
  have heq : (3 * κ) * (Lβ * E + Hβ * Eprev) + (9 * κ ^ 2) * (Lg * E + Hg * Eprev) + |b| * E =
      backwardCapLeadingRemainderBound b Lβ Lg * E + backwardCapLowerRemainderBound Hβ Hg * Eprev := by
    unfold backwardCapLeadingRemainderBound backwardCapLowerRemainderBound
    ring
  constructor
  · unfold backwardCapDisplacementRemainder
    rw [← heq]
    exact (norm_add_le _ _).trans (add_le_add (hdZ.trans (le_add_of_nonneg_right hKb))
      ((hb Z).trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (abs_nonneg _))))
  · unfold backwardCapVelocityRemainder
    rw [← heq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdw hm))
      ((hb w).trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (abs_nonneg _))))

end NLW

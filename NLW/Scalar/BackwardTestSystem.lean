module

public import NLW.Scalar.BackwardBesselConjugate
public import NLW.Scalar.BackwardBesselTestRemainder

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The forced test equations in Bessel coordinates

The displacement and shifted velocity start in the order-`j+1` and order-`j`
charts. Lowering each by one gives the energy variables after Bessel
conjugation. The source remains in order `j-1`.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

/-- In the energy chart the displacement remainder is the drift difference
plus the zeroth-order shift. -/
@[expose] noncomputable def backwardTestDisplacementRemainder (j : ℤ) (b : ℝ)
    (c : Fin 3 → ℂ) (a : Fin 3 → S) (Z : L²) : L² :=
  backwardBesselDrift 2 c a Z - backwardBesselDrift (j + 1) c a Z +
    (b : ℂ) • backwardBesselLower 1 Z

/-- The velocity remainder contains the drift and stiffness differences plus
the zeroth-order shift. The external forcing is separate. -/
@[expose] noncomputable def backwardTestVelocityRemainder (j : ℤ) (b : ℝ)
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → S) (Z w : L²) : L² :=
  backwardBesselDrift 1 c a w - backwardBesselDrift j c a w +
    (backwardBesselDivergence 2 d f Z - backwardBesselDivergence (j + 1) d f Z) +
    (b : ℂ) • backwardBesselLower 1 w

variable (j : ℤ) (b : ℝ)
variable (β : Fin 3 → BackwardBesselCoefficientFamily)
variable (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)

/-- The order-`j` coordinates of `(D - b)z`, built from the order-`j+1`
displacement and the order-`j` time derivative. -/
@[expose] noncomputable def backwardTestVelocityLift (Z Zt : ℝ → L²) (t : ℝ) : L² :=
  Zt t + backwardBesselDriftShift (j + 1) (-b) β t (Z t)

/-- The exact spatially weighted expansion of `((D-b)^2+M)z` in order `j-1`,
given the order-`j-1` coordinates of the second time derivative. -/
@[expose] noncomputable def backwardTestSource (Z Zt : ℝ → L²) (Ztt : L²) (t : ℝ) : L² :=
  Ztt + (2 : ℂ) • backwardBesselDriftShift j (-b) β t (Zt t) +
    backwardBesselLower 1
      (backwardBesselDrift (j + 1) (fun i ↦ (β i).constantDeriv t)
        (fun i ↦ (β i).profileDeriv t) (Z t)) +
    backwardBesselDriftShift j (-b) β t (backwardBesselDriftShift (j + 1) (-b) β t (Z t)) +
    backwardBesselDivergence (j + 1) (fun i k ↦ (g i k).constant t)
      (fun i k ↦ (g i k).profile t) (Z t)

private theorem lower_test_shift (t : ℝ) (x : L²) :
    backwardBesselLower 1 (backwardBesselDriftShift (j + 1) (-b) β t x) =
      backwardBesselDriftShift j (-b) β t (backwardBesselLower 1 x) := by
  simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, map_add, map_smul, backwardBesselLower_drift,
    Nat.cast_one, add_sub_cancel_right]

private theorem hasDerivAt_of_lower_one {f : ℝ → L²} {x : L²} {t : ℝ}
    (hf : DifferentiableAt ℝ f t)
    (hx : HasDerivAt (fun s ↦ backwardBesselLower 1 (f s)) (backwardBesselLower 1 x) t) :
    HasDerivAt f x t := by
  have h := ((backwardBesselLower 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  have heq : backwardBesselLower 1 (deriv f t) = backwardBesselLower 1 x :=
    h.deriv.symm.trans hx.deriv
  exact hf.hasDerivAt.congr_deriv (backwardBesselLower_injective 1 heq)

private theorem hasDerivAt_lower_test_shift_apply {Z : ℝ → L²} {t : ℝ} {x : L²}
    (hZ : HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u)) x t) :
    HasDerivAt (fun u ↦ backwardBesselLower 1 (backwardBesselDriftShift (j + 1) (-b) β u (Z u)))
      (backwardBesselLower 1 (backwardBesselDrift (j + 1)
        (fun i ↦ (β i).constantDeriv t) (fun i ↦ (β i).profileDeriv t) (Z t)) +
        backwardBesselDriftShift j (-b) β t x) t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ L² L² ℝ ℝ).toContinuousLinearMap
  have hQ := restrict.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_backwardBesselDriftShift j (-b) β t)
  have h := hQ.clm_apply hZ
  simpa only [Function.comp_apply, restrict, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.coe_restrictScalarsIsometry, ContinuousLinearMap.coe_restrictScalars',
    lower_test_shift, backwardBesselLower_drift, Nat.cast_one, add_sub_cancel_right] using h

/-- From the order-`j-1` source identity and the two displacement derivatives,
the lowered shifted velocity solves the exact forced first-order equation. -/
theorem hasDerivAt_backwardTestVelocityLift {Z Zt : ℝ → L²} {Ztt source : L²} {t : ℝ}
    (hZ : HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s)) (Zt t) t)
    (hZt : HasDerivAt (fun s ↦ backwardBesselLower 1 (Zt s)) Ztt t)
    (hsource : backwardTestSource j b β g Z Zt Ztt t = source) :
    HasDerivAt (fun s ↦ backwardBesselLower 1 (backwardTestVelocityLift j b β Z Zt s))
      (source - backwardBesselDriftShift j (-b) β t (backwardTestVelocityLift j b β Z Zt t) -
        backwardBesselDivergence (j + 1) (fun i k ↦ (g i k).constant t)
          (fun i k ↦ (g i k).profile t) (Z t)) t := by
  have h := hZt.add (hasDerivAt_lower_test_shift_apply j b β hZ)
  simp only [backwardTestVelocityLift, map_add]
  refine h.congr_deriv ?_
  rw [← hsource, backwardTestSource]
  simp only [two_smul]
  abel

/-- The first-order equations in the original charts give the forced wave
energy equations after conjugation. The source is already in the required
order-`j-1` coordinates. -/
theorem hasDerivAt_backwardTestEnergy_system {Z W : ℝ → L²} {source : L²} {t : ℝ}
    (hZ : HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s))
      (W t - backwardBesselDriftShift (j + 1) (-b) β t (Z t)) t)
    (hW : HasDerivAt (fun s ↦ backwardBesselLower 1 (W s))
      (source - backwardBesselDriftShift j (-b) β t (W t) -
        backwardBesselDivergence (j + 1) (fun i k ↦ (g i k).constant t)
          (fun i k ↦ (g i k).profile t) (Z t)) t) :
    HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s))
      (W t - backwardBesselDrift 2 (fun i ↦ (β i).constant t)
        (fun i ↦ (β i).profile t) (Z t) +
        backwardTestDisplacementRemainder j b (fun i ↦ (β i).constant t)
          (fun i ↦ (β i).profile t) (Z t)) t ∧
    HasDerivAt (fun s ↦ backwardBesselLower 1 (W s))
      (-backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (W t) -
        backwardBesselDivergence 2 (fun i k ↦ (g i k).constant t) (fun i k ↦ (g i k).profile t) (Z t) +
        backwardTestVelocityRemainder j b (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
          (fun i k ↦ (g i k).constant t) (fun i k ↦ (g i k).profile t) (Z t) (W t) + source) t := by
  constructor
  · refine hZ.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofReal_neg, neg_smul, Pi.neg_apply,
      backwardTestDisplacementRemainder]
    abel
  · refine hW.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofReal_neg, neg_smul, Pi.neg_apply, backwardTestVelocityRemainder]
    abel

/-- For a differentiable displacement, the kinematic equation may be supplied
only in order `j-1`. Injectivity of lowering recovers the exact equation in order `j`. -/
theorem hasDerivAt_backwardTestDisplacement_of_lowered {Z W : ℝ → L²} {t : ℝ}
    (hreg : DifferentiableAt ℝ (fun s ↦ backwardBesselLower 1 (Z s)) t)
    (hkin : HasDerivAt (fun s ↦ backwardBesselLower 1 (backwardBesselLower 1 (Z s)))
      (backwardBesselLower 1 (W t) - backwardBesselDriftShift j (-b) β t (backwardBesselLower 1 (Z t)))
      t) :
    HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s))
      (W t - backwardBesselDriftShift (j + 1) (-b) β t (Z t)) t := by
  apply hasDerivAt_of_lower_one hreg
  simpa only [map_sub, lower_test_shift] using hkin

/-- The kinematic order-`j` equation holds when the shifted velocity is
constructed from the displacement time derivative. -/
theorem hasDerivAt_backwardTestDisplacement {Z Zt : ℝ → L²} {t : ℝ}
    (hZ : HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s)) (Zt t) t) :
    HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s))
      (backwardTestVelocityLift j b β Z Zt t -
        backwardBesselDriftShift (j + 1) (-b) β t (Z t)) t := by
  simpa only [backwardTestVelocityLift, add_sub_cancel_right] using hZ

/-- The order-one and order-zero reconstructions of the energy variables are
the Bessel conjugates of the physical displacement and shifted velocity. -/
theorem backwardTestEnergy_reconstruct (Z W : L²) :
    backwardBesselReconstruct 1 (backwardBesselLower 1 Z) =
      TemperedDistribution.besselPotential Space ℂ ((j : ℝ) - 1)
        (backwardBesselReconstruct ((j : ℝ) + 1) Z) ∧
    backwardBesselReconstruct 0 (backwardBesselLower 1 W) =
      TemperedDistribution.besselPotential Space ℂ ((j : ℝ) - 1)
        (backwardBesselReconstruct (j : ℝ) W) := by
  have hj₁ : (j : ℝ) + 1 - (1 : ℕ) = j := by norm_num
  have hj₂ : (j : ℝ) + (1 - (j : ℝ)) = 1 := by ring
  have hj₃ : (j : ℝ) - 1 + (1 - (j : ℝ)) = 0 := by ring
  have hj₄ : -(1 - (j : ℝ)) = (j : ℝ) - 1 := by ring
  have hz := backwardBesselReconstruct_lower ((j : ℝ) + 1) 1 Z
  have hw := backwardBesselReconstruct_lower (j : ℝ) 1 W
  constructor
  · rw [← hz, hj₁]
    simpa only [hj₂, hj₄] using backwardBesselReconstruct_shift (j : ℝ) (1 - (j : ℝ))
      (backwardBesselLower 1 Z)
  · rw [← hw, Nat.cast_one]
    simpa only [hj₃, hj₄] using backwardBesselReconstruct_shift ((j : ℝ) - 1) (1 - (j : ℝ))
      (backwardBesselLower 1 W)

/-- A common coefficient-dependent bound for the two forward test remainders. -/
@[expose] noncomputable def backwardTestEnergyRemainderBound (b : ℝ)
    (a : Fin 3 → S) (f : Fin 3 → Fin 3 → S) : ℝ :=
  |b| + ((2 * Real.pi) * 192) * (∑ i, backwardBesselMoment 5 (a i)) +
    ((2 * Real.pi) * 96) * (∑ i, backwardBesselMoment 4 (a i)) +
    ((2 * Real.pi) ^ 2 * 48) * (∑ i, ∑ k, backwardBesselMoment 4 (f i k))

private theorem backwardTestMoment_nonneg (s : ℤ) (a : S) :
    0 ≤ backwardBesselMoment s a :=
  integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)

/-- The same explicit bound controls the two spatial remainders uniformly in
the forward test order. Adding the source costs its order-`j-1` norm with
coefficient one. -/
theorem norm_backwardTestEnergy_remainders
    (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → S) (Z w source : L²) :
    let R := backwardTestEnergyRemainderBound b a f
    let E := ‖backwardBesselLower 1 Z‖ + ‖backwardBesselLower 1 w‖
    0 ≤ R ∧
      ‖backwardTestDisplacementRemainder j b c a Z‖ ≤ R * E ∧
      ‖backwardTestVelocityRemainder j b c a d f Z w‖ ≤ R * E ∧
      ‖backwardTestVelocityRemainder j b c a d f Z w + source‖ ≤ R * E + ‖source‖ := by
  dsimp only
  let A := ((2 * Real.pi) * 192) * (∑ i, backwardBesselMoment 5 (a i))
  let B := ((2 * Real.pi) * 96) * (∑ i, backwardBesselMoment 4 (a i))
  let C := ((2 * Real.pi) ^ 2 * 48) * (∑ i, ∑ k, backwardBesselMoment 4 (f i k))
  let R := backwardTestEnergyRemainderBound b a f
  let u := ‖backwardBesselLower 1 Z‖
  let v := ‖backwardBesselLower 1 w‖
  have hA : 0 ≤ A := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ backwardTestMoment_nonneg 5 (a i))
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ backwardTestMoment_nonneg 4 (a i))
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ backwardTestMoment_nonneg 4 (f i k))
  have hR : R = |b| + A + B + C := rfl
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hcoeff (x : L²) : ‖(b : ℂ) • x‖ = |b| * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hdriftZ, hdriftw, hdiv⟩ := norm_backwardBesselTest_remainders j hj₀ hj₁ c a d f Z w
  have hr : ‖backwardTestDisplacementRemainder j b c a Z‖ ≤ R * (u + v) := by
    rw [backwardTestDisplacementRemainder]
    refine (norm_add_le _ _).trans ((add_le_add hdriftZ (le_of_eq (hcoeff _))).trans ?_)
    change A * u + |b| * u ≤ R * (u + v)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (by rw [hR]; linarith) hu).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hR₀)
  have hg : ‖backwardTestVelocityRemainder j b c a d f Z w‖ ≤ R * (u + v) := by
    rw [backwardTestVelocityRemainder]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hdriftw hdiv)) (le_of_eq (hcoeff _))).trans ?_)
    change B * v + C * u + |b| * v ≤ R * (u + v)
    calc
      _ = C * u + (B + |b|) * v := by ring
      _ ≤ R * u + R * v := add_le_add
        (mul_le_mul_of_nonneg_right (by rw [hR]; linarith [abs_nonneg b]) hu)
        (mul_le_mul_of_nonneg_right (by rw [hR]; linarith) hv)
      _ = _ := by rw [mul_add]
  exact ⟨hR₀, hr, hg, (norm_add_le _ _).trans (add_le_add hg le_rfl)⟩

end NLW

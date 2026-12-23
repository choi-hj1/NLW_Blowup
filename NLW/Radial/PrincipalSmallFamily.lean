module

public import NLW.Radial.PrincipalSmallFactor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages over a compact family of isometries, conjugated by the density

Lemma 5.6 (the averages on the two sides of `E`), and Lemma B.1(iii). An average over small
rotations is an integral of a family of isometries of `L²`. On weighted fields it is conjugated by
the density `ω`. When the family moves points by at most the width, the conjugation changes each
isometry by at most a constant times the width. The conjugated average and its adjoint are a factor
of the average `Π_τ`. The transverse average on the torus commutes with the density and is also such
a factor.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace NLW

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Average

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] {T : K → H →ₗᵢ[ℝ] H}

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure ν] in
private theorem integrable_family [IsFiniteMeasure ν] {f : K → H} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The average of a strongly continuous family of isometries. -/
@[expose] noncomputable def smallFamilyAverage (hT : ∀ u, Continuous fun k => T k u) :
    H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ k, T k u ∂ν
      map_add' := fun u v => by
        simp only [map_add]
        exact integral_add (integrable_family ν (hT u)) (integrable_family ν (hT v))
      map_smul' := fun r u => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul r _ } 1 fun u => by
      rw [one_mul]
      exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun k =>
        ((T k).norm_map u).le)).trans_eq (by rw [probReal_univ, mul_one])

theorem smallFamilyAverage_apply (hT : ∀ u, Continuous fun k => T k u) (u : H) :
    smallFamilyAverage ν hT u = ∫ k, T k u ∂ν := rfl

variable [CompleteSpace H]

/-- A bounded operator maps the average to the average of the values. -/
theorem map_smallFamilyAverage (hT : ∀ u, Continuous fun k => T k u) (B : H →L[ℝ] H) (u : H) :
    B (smallFamilyAverage ν hT u) = ∫ k, B (T k u) ∂ν :=
  (B.integral_comp_comm (integrable_family ν (hT u))).symm

/-- A linear combination of values of the family inside bounded operators is bounded
by the bound for each member. -/
theorem norm_smallFamilyAverage_sub_le (hT : ∀ u, Continuous fun k => T k u)
    (B₁ B₂ : H →L[ℝ] H) (u₁ u₂ : H) {C : ℝ} (hC : ∀ k, ‖B₁ (T k u₁) - B₂ (T k u₂)‖ ≤ C) :
    ‖B₁ (smallFamilyAverage ν hT u₁) - B₂ (smallFamilyAverage ν hT u₂)‖ ≤ C := by
  have h₁ : Integrable (fun k => B₁ (T k u₁)) ν :=
    integrable_family ν (B₁.continuous.comp (hT u₁))
  have h₂ : Integrable (fun k => B₂ (T k u₂)) ν :=
    integrable_family ν (B₂.continuous.comp (hT u₂))
  rw [map_smallFamilyAverage, map_smallFamilyAverage, ← integral_sub h₁ h₂]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hC)).trans_eq
    (by rw [probReal_univ, mul_one])

end Average

variable {Y : SmallFrame ι H} {Z : κ → AcousticTranslationFlow H} {τ L Λ : ℝ}

/-- Multiplication by the density `ω` and by `ω⁻¹`: two symmetric operators whose
derivatives along the flows are given by the logarithmic derivatives. -/
structure SmallDensity (Y : SmallFrame ι H) (W W' : H →L[ℝ] H) : Prop where
  /-- The multiplication by the density is symmetric. -/
  symm : ∀ x y, ⟪W x, y⟫_ℝ = ⟪x, W y⟫_ℝ
  /-- The multiplication by the inverse density is symmetric. -/
  symm' : ∀ x y, ⟪W' x, y⟫_ℝ = ⟪x, W' y⟫_ℝ
  /-- The derivative of the product with the density. -/
  deriv : ∀ i u v, HasDerivAt (fun t => (Y.flow i).act t u) v 0 →
    HasDerivAt (fun t => (Y.flow i).act t (W u)) (W v + Y.weight i (W u)) 0
  /-- The derivative of the product with the inverse density. -/
  deriv' : ∀ i u v, HasDerivAt (fun t => (Y.flow i).act t u) v 0 →
    HasDerivAt (fun t => (Y.flow i).act t (W' u)) (W' v - Y.weight i (W' u)) 0
  /-- The density commutes with its logarithmic derivatives. -/
  comm : ∀ i u, W (Y.weight i u) = Y.weight i (W u)
  /-- The inverse density commutes with the logarithmic derivatives. -/
  comm' : ∀ i u, W' (Y.weight i u) = Y.weight i (W' u)

variable {W W' A : H →L[ℝ] H}

/-- An operator commuting with the flows preserves the derivatives. -/
private theorem deriv_of_comm {i : ι} (hA : ∀ t u, (Y.flow i).act t (A u) = A ((Y.flow i).act t u))
    {u v : H} (h : HasDerivAt (fun t => (Y.flow i).act t u) v 0) :
    HasDerivAt (fun t => (Y.flow i).act t (A u)) (A v) 0 := by
  simp only [hA]
  exact A.hasFDerivAt.comp_hasDerivAt 0 h

/-- Conjugation by the density of an operator commuting with the flows commutes with
the corrected derivatives. -/
theorem SmallDensity.deriv_conj (h : SmallDensity Y W W')
    (hA : ∀ i t u, (Y.flow i).act t (A u) = A ((Y.flow i).act t u)) (i : ι) {u u' : H}
    (hu : Y.deriv i u u') : Y.deriv i (W (A (W' u))) (W (A (W' u'))) := by
  have h₁ : HasDerivAt (fun t => (Y.flow i).act t (W' u)) (W' u') 0 := by
    refine (h.deriv' i u _ hu).congr_deriv ?_
    rw [map_add, h.comm', add_sub_cancel_right]
  exact h.deriv i _ _ (deriv_of_comm (hA i) h₁)

/-- The conjugation by the inverse density has a bounded commutator with the
corrected derivatives. -/
theorem SmallDensity.comm_conj (h : SmallDensity Y W W')
    (hA : ∀ i t u, (Y.flow i).act t (A u) = A ((Y.flow i).act t u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) {M : ℝ} (hM : 0 ≤ M) (hn : ∀ u, ‖W' (A (W u))‖ ≤ M * ‖u‖)
    (i : ι) : SmallComm (Y.deriv i) (W'.comp (A.comp W)) (4 * Λ * M) := by
  intro u u' hu
  let B := W'.comp (A.comp W)
  let L := Y.weight i
  have h₁ : HasDerivAt (fun t => (Y.flow i).act t (W u)) (W (u' + (2 : ℝ) • L u)) 0 := by
    refine (h.deriv i u _ hu).congr_deriv ?_
    rw [map_add, map_add, map_smul, h.comm, two_smul, add_assoc]
  have h₂ := h.deriv' i _ _ (deriv_of_comm (hA i) h₁)
  refine ⟨B (u' + (2 : ℝ) • L u) - (2 : ℝ) • L (B u), ?_, ?_⟩
  · change HasDerivAt _ (B (u' + (2 : ℝ) • L u) - (2 : ℝ) • L (B u) + L (B u)) 0
    refine h₂.congr_deriv ?_
    change B (u' + (2 : ℝ) • L u) - L (B u) = _
    rw [two_smul ℝ (L (B u))]
    abel
  · have h₃ : B (u' + (2 : ℝ) • L u) - (2 : ℝ) • L (B u) - B u' =
        (2 : ℝ) • (B (L u) - L (B u)) := by
      rw [map_add, map_smul, smul_sub]
      abel
    change ‖B (u' + (2 : ℝ) • L u) - (2 : ℝ) • L (B u) - B u'‖ ≤ _
    rw [h₃, norm_smul, Real.norm_of_nonneg two_pos.le]
    have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hΛ i)
    have h₄ : ‖B (L u)‖ ≤ M * (Λ * ‖u‖) :=
      (hn _).trans (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le (hΛ i) u) hM)
    have h₅ : ‖L (B u)‖ ≤ Λ * (M * ‖u‖) :=
      (L.le_of_opNorm_le (hΛ i) _).trans (mul_le_mul_of_nonneg_left (hn u) hΛ₀)
    have h₆ := (norm_sub_le (B (L u)) (L (B u))).trans (add_le_add h₄ h₅)
    linarith only [h₆]

variable [CompleteSpace H] {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] {T : K → H →ₗᵢ[ℝ] H}

/-- The constant of an average over a family conjugated by the density. -/
@[expose] noncomputable def smallFamilyConstant (Λ L : ℝ) : ℝ :=
  2 * (1 + 4 * Λ) * (1 + L) + 2 * L + 2

private theorem family_norm {hT : ∀ u, Continuous fun k => T k u} {V V' : H →L[ℝ] H} (hL : 0 ≤ L)
    (hτ : |τ| ≤ 1) (hnear : ∀ k u, ‖V (T k (V' u)) - T k u‖ ≤ L * |τ| * ‖u‖) (u : H) :
    ‖V (smallFamilyAverage ν hT (V' u))‖ ≤ (1 + L) * ‖u‖ := by
  have h (k : K) : ‖V (T k (V' u)) - (0 : H →L[ℝ] H) (T k u)‖ ≤ (1 + L) * ‖u‖ := by
    rw [zero_apply, sub_zero]
    have h₁ := (norm_le_norm_add_norm_sub' (V (T k (V' u))) (T k u)).trans
      (add_le_add ((T k).norm_map u).le (hnear k u))
    have h₂ : L * |τ| * ‖u‖ ≤ L * 1 * ‖u‖ := by gcongr
    linarith only [h₁, h₂]
  have h₁ := norm_smallFamilyAverage_sub_le ν hT V 0 (V' u) u h
  rwa [zero_apply, sub_zero] at h₁

/-- Lemma B.1(iii): the average over a compact family of isometries which move points by at most the
width, conjugated by the density, is a factor of width `τ`. The average is symmetric and commutes
with the flows. Each member of the family changes by at most `L |τ|` under the conjugation, and its
commutator with a test operator of size `P` is at most `2 P |τ|`. -/
theorem smallRegularFactor_family (hW : SmallDensity Y W W')
    (hT : ∀ u, Continuous fun k => T k u)
    (hsymm : ∀ x y, ⟪smallFamilyAverage ν hT x, y⟫_ℝ = ⟪x, smallFamilyAverage ν hT y⟫_ℝ)
    (hflow : ∀ i t u, (Y.flow i).act t (smallFamilyAverage ν hT u) =
      smallFamilyAverage ν hT ((Y.flow i).act t u))
    (hnear : ∀ k u, ‖W (T k (W' u)) - T k u‖ ≤ L * |τ| * ‖u‖)
    (hnear' : ∀ k u, ‖W' (T k (W u)) - T k u‖ ≤ L * |τ| * ‖u‖)
    (hcomm : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P →
      ∀ k u, ‖T k (S u) - S (T k u)‖ ≤ 2 * P * |τ| * ‖u‖)
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hL : 0 ≤ L) (hτ : |τ| ≤ 1) :
    SmallRegularFactor Y Z τ (smallFamilyConstant Λ L)
      (W.comp ((smallFamilyAverage ν hT).comp W')) (W'.comp ((smallFamilyAverage ν hT).comp W)) := by
  let A := smallFamilyAverage ν hT
  let B := W.comp (A.comp W')
  let B' := W'.comp (A.comp W)
  have hL₁ : 0 ≤ 1 + L := by positivity
  have hB (u : H) : ‖B u‖ ≤ (1 + L) * ‖u‖ := family_norm (hT := hT) hL hτ hnear u
  have hB' (u : H) : ‖B' u‖ ≤ (1 + L) * ‖u‖ := family_norm (hT := hT) hL hτ hnear' u
  have hBn : ‖B‖ ≤ 1 + L := B.opNorm_le_bound hL₁ hB
  have hBn' : ‖B'‖ ≤ 1 + L := B'.opNorm_le_bound hL₁ hB'
  have h₀ : 0 ≤ Λ * (1 + L) := by positivity
  have hle : 1 + L ≤ smallFamilyConstant Λ L := by
    unfold smallFamilyConstant
    linarith only [h₀, hL]
  have hd := hW.deriv_conj hflow
  have hd' := hW.comm_conj hflow hΛ hL₁ hB'
  refine ⟨hBn.trans hle, hBn'.trans hle, fun x y => ?_, fun i _ _ hu => hd i hu, fun i =>
    (hd' i).mono ?_, fun S P hS => ?_, fun S P hS i => ?_⟩
  · change ⟪W (A (W' x)), y⟫_ℝ = ⟪x, W' (A (W y))⟫_ℝ
    rw [hW.symm, hsymm, hW.symm']
  · unfold smallFamilyConstant
    linarith only [h₀, hL]
  · have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    have hτ₀ := abs_nonneg τ
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (hL₁.trans hle) hP) hτ₀)
      fun u => ?_
    change ‖W' (A (W (S u))) - (S.comp W) (A (W' u))‖ ≤ _
    refine norm_smallFamilyAverage_sub_le ν hT W' (S.comp W) _ _ fun k => ?_
    have h₁ : ‖W' (T k (W (S u))) - T k (S u)‖ ≤ L * |τ| * (P * ‖u‖) :=
      (hnear' k (S u)).trans
        (mul_le_mul_of_nonneg_left (S.le_of_opNorm_le hS.norm_le u) (by positivity))
    have h₂ := hcomm hS k u
    have h₃ : ‖S (T k u - W (T k (W' u)))‖ ≤ P * (L * |τ| * ‖u‖) := by
      refine (S.le_of_opNorm_le hS.norm_le _).trans (mul_le_mul_of_nonneg_left ?_ hP)
      rw [norm_sub_rev]
      exact hnear k u
    have he : W' (T k (W (S u))) - (S.comp W) (T k (W' u)) =
        (W' (T k (W (S u))) - T k (S u)) + (T k (S u) - S (T k u)) +
          S (T k u - W (T k (W' u))) := by
      change _ - S (W (T k (W' u))) = _
      rw [map_sub]
      abel
    rw [he]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      h₃)).trans ?_
    have h₄ : 0 ≤ P * |τ| * ‖u‖ := by positivity
    have h₅ := mul_nonneg h₀ h₄
    have h₆ := mul_nonneg hL h₄
    unfold smallFamilyConstant
    linarith only [h₅, h₆, h₄]
  · have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    have hSc := (hS.toSmallMultiplier.smallTest hΛ le_rfl
      (le_add_of_nonneg_right (by positivity))).comm i
    refine (((hd' i).comp hSc (by positivity)).sub (hSc.comp
      (smallComm_of_deriv fun u u' hu => hd i hu) (by positivity))).mono ?_
    have h₂ : ‖B'‖ * (P + 2 * Λ * P) ≤ (1 + L) * (P + 2 * Λ * P) :=
      mul_le_mul_of_nonneg_right hBn' (by positivity)
    have h₃ : (P + 2 * Λ * P) * ‖B‖ ≤ (P + 2 * Λ * P) * (1 + L) :=
      mul_le_mul_of_nonneg_left hBn (by positivity)
    have h₄ : 4 * Λ * (1 + L) * ‖S‖ ≤ 4 * Λ * (1 + L) * P :=
      mul_le_mul_of_nonneg_left hS.norm_le (by positivity)
    have h₅ := mul_nonneg hL hP
    unfold smallFamilyConstant
    linarith only [h₂, h₃, h₄, h₅, hP]

/-- The average along an additional flow that commutes with the flows of the
derivatives and with the density, as the transverse translation of the torus. -/
theorem smallRegularFactor_aux (k : AcousticAverageProfile) {j : κ}
    (hflow : ∀ i s t u, (Z j).act s ((Y.flow i).act t u) = (Y.flow i).act t ((Z j).act s u))
    (hweight : ∀ i s u, (Z j).act s (Y.weight i u) = Y.weight i ((Z j).act s u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (τ : ℝ) :
    SmallRegularFactor Y Z τ (3 + 4 * Λ) ((Z j).average k τ) ((Z j).average k τ) := by
  have h := smallRegularFactor_of_comm (Z := Z) (τ := τ) (M₀ := 1)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]
      exact (Z j).norm_average_apply_le k τ u) (average_symm k (Z j) τ)
    (fun i t u => (average_apply_comm k (A := ((Y.flow i).act t).toContinuousLinearMap)
      (fun s v => hflow i s t v) τ u).symm) (fun i u => average_apply_comm k (hweight i) τ u)
    (fun S P hS u => by
      rw [one_mul]
      exact norm_average_comm_le k (hS.lip_aux j) ((norm_nonneg _).trans hS.norm_le) τ u)
    hΛ hΛ₀ zero_le_one
  rwa [show 2 + 4 * Λ + 1 = 3 + 4 * Λ by ring] at h

end NLW

module

public import NLW.Radial.JoinedLinearBasicAverage

import all NLW.Radial.PrincipalSmallFull
import all NLW.Radial.PrincipalSmallFullAverage
import all NLW.Radial.PrincipalSmallFamily
import all NLW.Radial.PrincipalSmallRotation
import all NLW.Radial.JoinedLinearBasicAverage
import NLW.Radial.PrincipalSmallExpCommute
import NLW.Radial.PrincipalSmallKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional average on `L²` of the extended outer interval

Section 5.4, the averages. The average is taken along `∂ₓ`, along `∂_Ω` and over the rotations.
There is no average transverse to `Ω` on the torus. It is the average of `PrincipalSmallFullAverage`
for the second velocity zero, so it is a regularizer for `∂ₓ` and `∂_Ω`, uniformly in the width. The
additional flows are the rotations only, and no derivative transverse to `Ω` enters. Its conjugation
by `√ρ` differs from it by an operator of the size of the logarithmic gradient of `ρ`, also after
one derivative `∂ₓ` of the argument.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

variable (k : AcousticAverageProfile) (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) (ν : Measure SmallVector)
  [IsProbabilityMeasure ν]

/-- The average along `∂ₓ`, `∂_Ω` and the rotations. -/
@[expose] noncomputable def directionalLineAverage :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  ((smallOuterFlow S Ω none).lpFlow.average k τ).comp
    (((smallOuterFlow S Ω (some none)).lpFlow.average k τ).comp (smallRotationMean S 0 τ ν))

/-- The translation of the torus with velocity zero is the identity. -/
private theorem aux_zero_act (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallAuxFlow S 0 none).lpFlow.act t u = u := by
  apply Lp.ext
  filter_upwards [(smallAuxFlow S 0 none).lpFlow_ae t u] with z hz
  rw [hz]
  refine congrArg u (Prod.ext rfl (Prod.ext ?_ rfl))
  change z.2.1 + outerPhaseShift 0 t = z.2.1
  simp [outerPhaseShift]

private theorem aux_zero_average (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallAuxFlow S 0 none).lpFlow.average k τ u = u := by
  have h : (smallAuxFlow S 0 none).lpFlow.average k τ u =
      (smallAuxFlow S 0 none).lpFlow.average k 0 u := by
    rw [AcousticTranslationFlow.average_apply, AcousticTranslationFlow.average_apply]
    simp only [aux_zero_act]
  rw [h, average_width_zero]
  rfl

/-- The directional average is the full average for the second velocity zero. -/
theorem directionalLineAverage_eq :
    smallFullAverage k S Ω 0 τ ν = directionalLineAverage k S Ω τ ν := by
  ext1 u
  change (smallOuterFlow S Ω none).lpFlow.average k τ
    ((smallOuterFlow S Ω (some none)).lpFlow.average k τ
      ((smallAuxFlow S 0 none).lpFlow.average k τ (smallRotationMean S 0 τ ν u))) = _
  rw [aux_zero_average]
  rfl

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

/-- The directional average on fields multiplied by `√ρ`. -/
@[expose] noncomputable def directionalLineWeighted :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightMul S hρ hpos).comp
    ((directionalLineAverage k S Ω τ ν).comp (smallWeightInv S hρ hpos))

/-- The adjoint of the directional average on fields multiplied by `√ρ`. -/
@[expose] noncomputable def directionalLineAdjoint :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallWeightInv S hρ hpos).comp
    ((directionalLineAverage k S Ω τ ν).comp (smallWeightMul S hρ hpos))

variable {S τ ν}

theorem smallFullConstant_le_unit : smallFullConstant k ≤ smallUnitConstant k Ω := by
  have h₁ := k.radialDerivativeMass_nonneg
  have h₂ := k.one_le_radialCommutatorConstant
  have h₃ : (0 : ℝ) ≤ smallFamilyConstant (1 / 3) (6 * (1 / 3)) := by
    unfold smallFamilyConstant
    norm_num
  have h₄ : smallFullConstant k ≤
      smallThreeConstant k (1 / 3) (2 * smallFamilyConstant (1 / 3) (6 * (1 / 3))) := by
    unfold smallFullConstant smallThreeConstant smallFactorConstant
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [h₁, h₂])
    linarith only [h₃]
  have h₅ := (zero_le_one.trans (one_le_smallFullConstant k)).trans h₄
  exact h₄.trans (le_mul_of_one_le_left h₅ (by linarith only [abs_nonneg Ω.1, abs_nonneg Ω.2]))

/-- A regularizer with a larger constant. -/
theorem SmallRegularizer.directional_mono {ι κ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Y : SmallFrame ι H} {Z : κ → AcousticTranslationFlow H} {D : Set ι}
    {M M' : ℝ} {Q Q' : H →L[ℝ] H} (h : SmallRegularizer Y Z D M Q Q') (hM : M ≤ M') :
    SmallRegularizer Y Z D M' Q Q' where
  norm_le := h.norm_le.trans hM
  norm_adj_le := h.norm_adj_le.trans hM
  adj := h.adj
  deriv := h.deriv
  comm _ _ hS i := (h.comm hS i).mono
    (mul_le_mul_of_nonneg_right hM ((norm_nonneg _).trans hS.norm_le))
  gain _ _ hS i hi _ _ hu := (h.gain hS i hi hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM ((norm_nonneg _).trans hS.norm_le)) (norm_nonneg _))

/-- Section 5.4, (5.36), for the directional average: with its adjoint it is a regularizer for the
derivatives `∂ₓ` and `∂_Ω`, uniformly in the width `|τ| ≤ 1`, with zero included, when the
logarithmic gradient of `ρ` is at most `1/3`. The additional flows are the translation with velocity
zero and the rotations. The constant is the one of the average with two velocities. -/
theorem smallRegularizer_directional (hρ' : ContDiff ℝ ∞ ρ)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ 1 / 3) (hν : SmallRotationLaw ν)
    (hτ : |τ| ≤ 1) :
    SmallRegularizer (smallOuterGeometry S Ω hρ' hpos hΛ).frame
      (fun j => (smallAuxFlow S 0 j).lpFlow) {none, some none} (smallUnitConstant k Ω)
      (directionalLineWeighted k S Ω τ ν hρ hpos) (directionalLineAdjoint k S Ω τ ν hρ hpos) := by
  have h := smallRegularizer_weightedAverage (S := S) (Ω := Ω) (τ := τ) k 0 hρ hpos hρ' hΛ hν hτ
  unfold smallWeightedAverage smallWeightedAdjoint at h
  rw [directionalLineAverage_eq] at h
  exact h.directional_mono (smallFullConstant_le_unit k Ω)

/-- The directional average is a regularizer for the weight one. -/
theorem smallRegularizer_directionalAverage (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1) :
    SmallRegularizer (joinedBasicGeometry S Ω).frame (fun j => (smallAuxFlow S 0 j).lpFlow)
      {none, some none} (smallUnitConstant k Ω) (directionalLineAverage k S Ω τ ν)
      (directionalLineAverage k S Ω τ ν) := by
  have h := smallRegularizer_directional (S := S) k Ω (ρ := fun _ => 1) continuous_const
    (fun _ => one_pos) contDiff_const norm_outerLogWeightGradient_one_le hν hτ
  have h₁ : directionalLineWeighted k S Ω τ ν (ρ := fun _ => 1) continuous_const
      (fun _ => one_pos) = directionalLineAverage k S Ω τ ν := by
    ext1 u
    change smallWeightMul S (ρ := fun _ => 1) continuous_const (fun _ => one_pos)
      (directionalLineAverage k S Ω τ ν (smallWeightInv S (ρ := fun _ => 1) continuous_const
        (fun _ => one_pos) u)) = _
    rw [(weight_one u).2, (weight_one _).1]
  have h₂ : directionalLineAdjoint k S Ω τ ν (ρ := fun _ => 1) continuous_const
      (fun _ => one_pos) = directionalLineAverage k S Ω τ ν := by
    ext1 u
    change smallWeightInv S (ρ := fun _ => 1) continuous_const (fun _ => one_pos)
      (directionalLineAverage k S Ω τ ν (smallWeightMul S (ρ := fun _ => 1) continuous_const
        (fun _ => one_pos) u)) = _
    rw [(weight_one u).1, (weight_one _).2]
  rwa [h₁, h₂] at h

theorem norm_directionalLineAverage_apply_le (u : Lp ℝ 2 (smallLineMeasure S)) :
    ‖directionalLineAverage k S Ω τ ν u‖ ≤ ‖u‖ := by
  have hR : ‖smallRotationMean S 0 τ ν u‖ ≤ ‖u‖ := by
    have h := norm_smallFamilyAverage_sub_le (ν := ν) (continuous_smallRotationMember S 0 τ)
      (ContinuousLinearMap.id ℝ _) 0 u u (C := ‖u‖) fun v =>
        (congrArg norm (sub_zero (smallRotationMember S 0 τ v u))).trans_le
          ((smallRotationMember S 0 τ v).norm_map u).le
    exact (congrArg norm (sub_zero (smallRotationMean S 0 τ ν u))).symm.trans_le h
  have h₁ := AcousticTranslationFlow.norm_average_apply_le
    (smallOuterFlow S Ω (some none)).lpFlow k τ (smallRotationMean S 0 τ ν u)
  exact (AcousticTranslationFlow.norm_average_apply_le (smallOuterFlow S Ω none).lpFlow k τ _).trans
    (h₁.trans hR)

/-- For `|τ| ≤ 1` and a rotation law `ν`, on `L²` the directional average is a symmetric contraction
which commutes with `∂ₓ`, `∂_Ω` and the scaled rotations. -/
theorem joinedBasicAverage_directional (hν : SmallRotationLaw ν) (hτ : |τ| ≤ 1)
    (i : SmallDirection) : JoinedBasicAverage (flowDeriv (smallOuterFlow S Ω i).lpFlow 0)
      (directionalLineAverage k S Ω τ ν) := by
  have h := smallRegularizer_directionalAverage (S := S) k Ω hν hτ
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_, h.adj, fun u u' hu => ?_⟩
  · rw [one_mul]
    exact norm_directionalLineAverage_apply_le k Ω u
  · exact (joinedBasicGeometry_deriv Ω i _ _).1
      (h.deriv i u u' ((joinedBasicGeometry_deriv Ω i u u').2 hu))

section Flows

private theorem directional_flow_comm (T : AcousticTranslationFlow (Lp ℝ 2 (smallLineMeasure S)))
    {B : Lp ℝ 2 (smallLineMeasure S) →ₗᵢ[ℝ] Lp ℝ 2 (smallLineMeasure S)}
    (hB : ∀ s u, T.act s (B u) = B (T.act s u)) (u : Lp ℝ 2 (smallLineMeasure S)) :
    B (T.average k τ u) = T.average k τ (B u) :=
  (average_comm k T (B := B.toContinuousLinearMap) hB u).symm

/-- A flow which commutes with the averaging flows and with the average over the rotations
commutes with the directional average. -/
private theorem directional_flow {φ : SmallPointFlow SmallLine (smallLineMeasure S)} {t : ℝ}
    (h₀ : ∀ s u, (smallOuterFlow S Ω none).lpFlow.act s (φ.lpFlow.act t u) =
      φ.lpFlow.act t ((smallOuterFlow S Ω none).lpFlow.act s u))
    (h₁ : ∀ s u, (smallOuterFlow S Ω (some none)).lpFlow.act s (φ.lpFlow.act t u) =
      φ.lpFlow.act t ((smallOuterFlow S Ω (some none)).lpFlow.act s u))
    (hR : ∀ u, φ.lpFlow.act t (smallRotationMean S 0 τ ν u) =
      smallRotationMean S 0 τ ν (φ.lpFlow.act t u)) (u : Lp ℝ 2 (smallLineMeasure S)) :
    φ.lpFlow.act t (directionalLineAverage k S Ω τ ν u) =
      directionalLineAverage k S Ω τ ν (φ.lpFlow.act t u) := by
  refine (directional_flow_comm k _ h₀ _).trans (congrArg _ ?_)
  exact (directional_flow_comm k _ h₁ _).trans (congrArg _ (hR u))

/-- The directional average commutes with the flows of `∂ₓ`, `∂_Ω` and the scaled rotations. -/
theorem directionalLineAverage_outerFlow (hν : SmallRotationLaw ν) (l : SmallDirection) (t : ℝ)
    (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallOuterFlow S Ω l).lpFlow.act t (directionalLineAverage k S Ω τ ν u) =
      directionalLineAverage k S Ω τ ν ((smallOuterFlow S Ω l).lpFlow.act t u) := by
  refine directional_flow k Ω (fun s u => ?_) (fun s u => ?_)
    (fun u => smallRotationMean_flow hν Ω l t u) u
  · rcases l with _ | _ | l
    · exact SmallPointFlow.lpFlow_comm _ _ (fun s t z =>
        Prod.ext (add_right_comm _ _ _) rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  · rcases l with _ | _ | l
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun s t z =>
        Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u

/-- The directional average commutes with the flows of all rotation vectors. -/
theorem directionalLineAverage_auxFlow (hν : SmallRotationLaw ν) (j : Option SmallVector) (t : ℝ)
    (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallAuxFlow S 0 j).lpFlow.act t (directionalLineAverage k S Ω τ ν u) =
      directionalLineAverage k S Ω τ ν ((smallAuxFlow S 0 j).lpFlow.act t u) := by
  rcases j with _ | v
  · rw [aux_zero_act, aux_zero_act]
  · refine directional_flow k Ω (fun s u => ?_) (fun s u => ?_)
      (fun u => smallRotationMean_vector (Ω := 0) hν v t u) u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u

end Flows

section Difference

variable {Λ : ℝ}

/-- The factors of the weighted average. -/
private theorem directional_weighted_eq (u : Lp ℝ 2 (smallLineMeasure S)) :
    directionalLineWeighted k S Ω τ ν hρ hpos u =
      (smallOuterFlow S Ω none).lpFlow.average k τ
        ((smallOuterFlow S Ω (some none)).lpFlow.average k τ
          (smallWeightMul S hρ hpos (smallRotationMean S 0 τ ν (smallWeightInv S hρ hpos u)))) := by
  have h₁ := average_weight k (τ := τ) hρ hpos (smallOuterFlow S Ω none) fun _ _ => rfl
  have h₂ := average_weight k (τ := τ) hρ hpos (smallOuterFlow S Ω (some none)) fun _ _ => rfl
  exact ((congrArg _ (h₂ _).1).trans (h₁ _).1).symm

/-- Section 5.4, for the directional average: the conjugation by `√ρ` changes it by an operator of
the size of the logarithmic gradient `Λ` of `ρ`, also after one derivative `∂ₓ` of the argument. The
bounds hold for `3 Λ |τ| ≤ 1`, with zero width included. -/
theorem norm_directionalLineWeighted_sub_le (hν : SmallRotationLaw ν) (hρ' : ContDiff ℝ ∞ ρ)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hτ : 3 * Λ * |τ| ≤ 1) :
    (∀ u, ‖directionalLineWeighted k S Ω τ ν hρ hpos u - directionalLineAverage k S Ω τ ν u‖ ≤
      6 * Λ * |τ| * ‖u‖) ∧
    ∀ ⦃u u' : Lp ℝ 2 (smallLineMeasure S)⦄, flowDeriv (smallOuterFlow S Ω none).lpFlow 0 u u' →
      ‖directionalLineWeighted k S Ω τ ν hρ hpos u' - directionalLineAverage k S Ω τ ν u'‖ ≤
        6 * Λ * k.radialDerivativeMass * ‖u‖ := by
  let X := (smallOuterFlow S Ω none).lpFlow
  let T := (smallOuterFlow S Ω (some none)).lpFlow
  let R := smallRotationMean S 0 τ ν
  let W := smallWeightMul S hρ hpos
  let W' := smallWeightInv S hρ hpos
  let D := W.comp (R.comp W') - R
  have hD (u) : ‖D u‖ ≤ 6 * Λ * |τ| * ‖u‖ := norm_rotation_difference_le hρ hpos hρ' hΛ hτ u
  have hsplit (u) : directionalLineWeighted k S Ω τ ν hρ hpos u -
      directionalLineAverage k S Ω τ ν u = X.average k τ (T.average k τ (D u)) := by
    rw [directional_weighted_eq]
    change X.average k τ (T.average k τ (W (R (W' u)))) - X.average k τ (T.average k τ (R u)) = _
    rw [← map_sub, ← map_sub]
    rfl
  have hle (u) : ‖T.average k τ (D u)‖ ≤ 6 * Λ * |τ| * ‖u‖ :=
    (AcousticTranslationFlow.norm_average_apply_le _ k τ _).trans (hD u)
  refine ⟨fun u => ?_, fun u u' hu => ?_⟩
  · rw [hsplit]
    exact (AcousticTranslationFlow.norm_average_apply_le _ k τ _).trans (hle u)
  · have hXT (s t : ℝ) (w) : X.act s (T.act t w) = T.act t (X.act s w) :=
      SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t w
    have hXD (s : ℝ) (w) : X.act s (D w) = D (X.act s w) := by
      have h₁ := weight_flow hρ hpos (smallOuterFlow S Ω none) (fun _ _ => rfl) s
      have h₂ (w) : X.act s (R w) = R (X.act s w) :=
        smallRotationMean_flow (Ω' := 0) (τ := τ) hν Ω none s w
      change X.act s (W (R (W' w)) - R w) = W (R (W' (X.act s w))) - R (X.act s w)
      rw [map_sub, h₂]
      exact congrArg (· - _) ((h₁ _).1.trans (congrArg W ((h₂ _).trans (congrArg R (h₁ w).2))))
    let B := (T.average k τ).comp D
    have hB (s : ℝ) (w) : X.act s (B w) = B (X.act s w) := by
      have h₀ := average_comm k (τ := τ) T (B := (X.act s).toContinuousLinearMap)
        (fun t u => (hXT s t u).symm) (D w)
      change X.act s (T.average k τ (D w)) = T.average k τ (D (X.act s w))
      rw [← hXD]
      exact h₀.symm
    rw [hsplit]
    change ‖X.average k τ (B u')‖ ≤ _
    rw [average_comm k X hB]
    rcases eq_or_ne τ 0 with rfl | hτ₀
    · refine (hle _).trans ?_
      rw [abs_zero, mul_zero, zero_mul]
      have := k.radialDerivativeMass_nonneg
      positivity
    · have hu' : HasDerivAt (fun t => X.act t u) u' 0 := by
        have h : HasDerivAt (fun t => X.act t u)
          (u' + (0 : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)) u) 0 := hu
        rwa [show (0 : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)) u = 0
          from rfl, add_zero] at h
      refine (hle _).trans ((mul_le_mul_of_nonneg_left (norm_average_deriv_le (k := k) hτ₀ hu')
        (by positivity)).trans_eq ?_)
      field_simp [abs_ne_zero.2 hτ₀]

end Difference

end NLW

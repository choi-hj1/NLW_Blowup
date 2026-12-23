module

public import NLW.Radial.WavePacketActualCompress
public import NLW.Radial.JoinedHighOrderCloseModel

import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the outer calculus in a chart

Lemma 5.5, step 4 of the proof. A smooth function of the outer variables is composed with the smooth
map of the space of a chart into the line times the sphere, at a fixed phase. The derivative of the
composition is a combination of the derivatives `∂ₓ` and of the three rotations divided by `R`. The
coefficients have derivatives of every order bounded uniformly in the chart, in `M ≥ 1` and in `R ≥
1`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

/-- The point of the outer variables over a point of the space of a chart. -/
@[expose] noncomputable def wavePacketCutPoint (p : UnitSphere) (R M : ℝ) (Θ : ℝ × ℝ) (y : Space) :
    ℝ × (ℝ × ℝ) × Space := (wavePacketCutRadial M y, Θ, wavePacketCutDirection p R y)

variable {p : UnitSphere} {R M : ℝ} {Θ : ℝ × ℝ}

/-- The coefficient of the cross product with a basis vector in the frame of a chart. -/
private noncomputable def crossEntry (p : UnitSphere) (k : Fin 3) (q : Fin 3 × Fin 3) : ℝ :=
  ⟪smallCross b[k + 2] ((sphereFrame p).symm b[q.1]), (sphereFrame p).symm b[q.2]⟫_ℝ

private theorem abs_crossEntry_le (p : UnitSphere) (k : Fin 3) (q : Fin 3 × Fin 3) :
    |crossEntry p k q| ≤ 1 := by
  have h := norm_smallCross_le b[k + 2] ((sphereFrame p).symm b[q.1])
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, one_mul, LinearIsometryEquiv.norm_map,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one] at h
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one]
  exact h

private theorem sum_components (w : Space) : ∑ j, w j • b[j] = w := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

private theorem sum_crossEntry (p : UnitSphere) (k : Fin 3) (v w : Space) :
    ∑ q : Fin 3 × Fin 3, crossEntry p k q * (v q.1 * w q.2) =
      ⟪smallCross b[k + 2] ((sphereFrame p).symm v), (sphereFrame p).symm w⟫_ℝ := by
  conv_rhs => rw [← sum_components v, ← sum_components w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [crossEntry]
    ring

/-- The products of the components of the graph and of its derivative. -/
private noncomputable def graphForm (ζ : Plane) (q : Fin 3 × Fin 3) : Plane →L[ℝ] ℝ :=
  wavePacketCutGraph ζ q.1 •
    (EuclideanSpace.proj q.2 : Space →L[ℝ] ℝ).comp (fderiv ℝ wavePacketCutGraph ζ)

private theorem contDiff_graphForm : ContDiff ℝ ∞ graphForm := by
  refine contDiff_pi.2 fun q => ?_
  have h₁ : ContDiff ℝ ∞ fun ζ => wavePacketCutGraph ζ q.1 :=
    (EuclideanSpace.proj q.1 : Space →L[ℝ] ℝ).contDiff.comp contDiff_wavePacketCutGraph
  exact h₁.smul (contDiff_const.clm_comp
    (contDiff_wavePacketCutGraph.fderiv_right (m := ∞) (by simp)))

private theorem hasCompactSupport_graphForm : HasCompactSupport graphForm := by
  refine hasCompactSupport_fderiv_wavePacketCutGraph.mono fun ζ hζ h => hζ ?_
  funext q
  rw [graphForm, h, ContinuousLinearMap.comp_zero, smul_zero, Pi.zero_apply]

private noncomputable def graphRead (p : UnitSphere) (k : Fin 3) :
    (Fin 3 × Fin 3 → Plane →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ Space Plane ℝ).flip wavePacketAngular).comp
    (∑ q, crossEntry p k q • ContinuousLinearMap.proj q)

private theorem graphRead_apply (p : UnitSphere) (k : Fin 3) (T : Fin 3 × Fin 3 → Plane →L[ℝ] ℝ)
    (h : Space) : graphRead p k T h = ∑ q, crossEntry p k q * T q (wavePacketAngular h) := by
  change ((∑ q, crossEntry p k q • ContinuousLinearMap.proj q :
    (Fin 3 × Fin 3 → Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ)) T) (wavePacketAngular h) = _
  rw [sum_apply, sum_apply]
  rfl

private theorem norm_graphRead_le (p : UnitSphere) (k : Fin 3) : ‖graphRead p k‖ ≤ 9 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun T => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [graphRead_apply]
  have hq (q : Fin 3 × Fin 3) : ‖crossEntry p k q * T q (wavePacketAngular h)‖ ≤ ‖T‖ * ‖h‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_crossEntry_le p k q)).trans ?_
    refine ((T q).le_opNorm _).trans (mul_le_mul (norm_le_pi_norm T q) ?_ (norm_nonneg _)
      (norm_nonneg _))
    exact (wavePacketAngular.le_opNorm h).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_wavePacketAngular_le)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun q _ => hq q).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- The coefficients of the derivative in the frame of `∂ₓ` and the scaled rotations. -/
noncomputable def wavePacketFrameCoefficient (p : UnitSphere) (R M : ℝ) :
    Option (Fin 3) → Space → Space →L[ℝ] ℝ
  | none => fun y => ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)
        (deriv wavePacketLineCut ((M⁻¹ • (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)) y))
  | some k => fun y => graphRead p k (graphForm (R⁻¹ • wavePacketAngular y))

private theorem contDiff_deriv_lineCut : ContDiff ℝ ∞ (deriv wavePacketLineCut) :=
  (contDiff_infty_iff_deriv.1 contDiff_wavePacketLineCut).2

theorem contDiff_wavePacketFrameCoefficient (j : Option (Fin 3)) :
    ContDiff ℝ ∞ (wavePacketFrameCoefficient p R M j) := by
  cases j with
  | none =>
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)).contDiff.comp
        (contDiff_deriv_lineCut.comp (M⁻¹ • (EuclideanSpace.proj (0 : Fin 3) :
          Space →L[ℝ] ℝ)).contDiff)
  | some k =>
    exact (graphRead p k).contDiff.comp
      (contDiff_graphForm.comp (R⁻¹ • wavePacketAngular : Space →L[ℝ] Plane).contDiff)

private theorem norm_coord_le : ‖(EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    exact PiLp.norm_apply_le y 0

/-- The derivatives of the coefficients are bounded uniformly in the chart, in `M` and `R`. -/
theorem exists_wavePacketFrameCoefficient_jets (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ {p : UnitSphere}
    {R M : ℝ}, 1 ≤ R → 1 ≤ M → ∀ j y,
      ‖iteratedFDeriv ℝ n (wavePacketFrameCoefficient p R M j) y‖ ≤ B := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_wavePacket_comp_jets contDiff_deriv_lineCut
    hasCompactSupport_wavePacketLineCut.deriv n
  obtain ⟨B₂, hB₂, h₂⟩ := exists_wavePacket_scaled_jets contDiff_graphForm
    hasCompactSupport_graphForm n
  refine ⟨max B₁ (9 * B₂), le_max_of_le_left hB₁, fun {p R M} hR hM j y => ?_⟩
  cases j with
  | none =>
    refine (h₁ (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)) ?_ n le_rfl y).trans
        (le_max_of_le_left (mul_le_of_le_one_left hB₁ ?_))
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hM))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hM)).trans norm_coord_le
    · rw [ContinuousLinearMap.norm_toSpanSingleton]
      exact norm_coord_le
  | some k =>
    exact (h₂ (graphRead p k) hR n le_rfl y).trans
      (le_max_of_le_right (mul_le_mul_of_nonneg_right (norm_graphRead_le p k) hB₂))

private theorem joinedRotation_apply (k : Fin 3) (w : Space) :
    joinedRotation k w = w k • b[k + 1] - w (k + 1) • b[k] := by
  unfold joinedRotation
  rfl

private theorem sum_rotation {w τ : Space} (hw : ‖w‖ = 1) (hτ : ⟪w, τ⟫_ℝ = 0) :
    ∑ k : Fin 3, ⟪smallCross b[k + 2] w, τ⟫_ℝ • joinedRotation k w = τ := by
  have h₁ : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => w i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have h₂ : w 0 * τ 0 + w 1 * τ 1 + w 2 * τ 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hτ
    simpa only [Real.inner_apply] using hτ
  ext i
  simp only [PiLp.inner_apply, Real.inner_apply, smallCross_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [joinedRotation_apply]
  · linear_combination τ 0 * h₁ - w 0 * h₂
  · linear_combination τ 1 * h₁ - w 1 * h₂
  · linear_combination τ 2 * h₁ - w 2 * h₂

/-- The derivations of the outer calculus which are used at a fixed phase. -/
@[expose] noncomputable def wavePacketLetter (R : ℝ) :
    Option (Fin 3) → Derivation ℝ (joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space))
      (joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space))
  | none => joinedSmoothRadial
  | some k => joinedSmoothLetter R (Sum.inr k)

/-- Lemma 5.5, step 4 of the proof: the derivative of a function of the outer variables in a chart
is a combination of the derivative `∂ₓ` and the scaled rotations. -/
theorem hasFDerivAt_wavePacketCutPoint (hM : 0 < M) (f : Smooth) (y : Space) :
    HasFDerivAt (fun y => (f : Outer → ℝ) (wavePacketCutPoint p R M Θ y))
      (∑ j, (wavePacketLetter R j f : Outer → ℝ) (wavePacketCutPoint p R M Θ y) •
        wavePacketFrameCoefficient p R M j y) y := by
  let w := wavePacketCutDirection p R y
  have hγ := (hasFDerivAt_wavePacketCutRadial hM y).prodMk
    ((hasFDerivAt_const Θ y).prodMk (hasFDerivAt_wavePacketCutDirection p R y))
  have hf := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (wavePacketCutPoint p R M Θ y)).hasFDerivAt
  refine (hf.comp y hγ).congr_fderiv ?_
  ext h
  let τ : Space := (sphereFrame p).symm
    (fderiv ℝ wavePacketCutGraph (R⁻¹ • wavePacketAngular y) (wavePacketAngular h))
  have hτ : ⟪w, τ⟫_ℝ = 0 := by
    refine ((sphereFrame p).symm.inner_map_map _ _).trans ?_
    exact inner_fderiv_wavePacketCutGraph _ _
  have hs := sum_rotation (norm_wavePacketCutDirection p R y) hτ
  let F := fderiv ℝ (f : Outer → ℝ) (wavePacketCutPoint p R M Θ y)
  have h₁ : (sphereFrame p).symm (fderiv ℝ wavePacketCutGraph (R⁻¹ • wavePacketAngular y)
      (R⁻¹ • wavePacketAngular h)) = R⁻¹ • τ := by rw [map_smul, map_smul]
  change F (deriv wavePacketLineCut (M⁻¹ * y 0) • h 0, 0, (sphereFrame p).symm
    (fderiv ℝ wavePacketCutGraph (R⁻¹ • wavePacketAngular y) (R⁻¹ • wavePacketAngular h))) = _
  have h₂ (k : Fin 3) : (wavePacketLetter R (some k) f : Outer → ℝ) (wavePacketCutPoint p R M Θ y) =
      F (0, 0, R⁻¹ • joinedRotation k w) := by
    change (joinedAffineDerivation 0 (joinedOuterRotation R k) f : Outer → ℝ) _ = _
    rw [joinedAffineDerivation_apply, zero_add, joinedOuterRotation_apply]
    rfl
  have h₃ : (wavePacketLetter R none f : Outer → ℝ) (wavePacketCutPoint p R M Θ y) =
      F (1, 0, 0) := by
    change (joinedAffineDerivation (1, 0, 0) 0 f : Outer → ℝ) _ = _
    rw [joinedAffineDerivation_apply, show (0 : Outer →L[ℝ] Outer) _ = 0 from rfl, add_zero]
  have h₄ (k : Fin 3) : wavePacketFrameCoefficient p R M (some k) y h =
      ⟪smallCross b[k + 2] w, τ⟫_ℝ :=
    (graphRead_apply p k _ h).trans (sum_crossEntry p k _ _)
  have h₅ : wavePacketFrameCoefficient p R M none y h = deriv wavePacketLineCut (M⁻¹ * y 0) * h 0 :=
    rfl
  rw [sum_apply, Fintype.sum_option]
  have h₇ (c : ℝ) (L : Space →L[ℝ] ℝ) : (c • L) h = c * L h := rfl
  simp only [h₇, h₂, h₃, h₄, h₅, h₁, smul_eq_mul]
  have h₆ : ((deriv wavePacketLineCut (M⁻¹ * y 0) * h 0, 0, R⁻¹ • τ) : Outer) =
      (deriv wavePacketLineCut (M⁻¹ * y 0) * h 0) • ((1, 0, 0) : Outer) +
        ∑ k : Fin 3, ⟪smallCross b[k + 2] w, τ⟫_ℝ • ((0, 0, R⁻¹ • joinedRotation k w) : Outer) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum, Prod.snd_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add]
      conv_lhs => rw [← hs, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [h₆, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

end NLW

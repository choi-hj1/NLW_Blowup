module

public import NLW.Acoustic.AcousticMultiplierAveraging
public import NLW.Angular.PerturbedAverage
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import NLW.Angular.SymmetricPerturbation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # Order-zero pairings for the split regularized error -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace NLW

/-- The outer factor of the radial partition for the order-zero error. -/
@[expose] noncomputable def joinedErrorOuterCutoff (K κ : ℝ) : ℝ :=
  1 - Real.smoothTransition ((κ - 11 * K / 10) / (K / 5))

/-- The physical factor of the radial partition for the order-zero error. -/
@[expose] noncomputable def joinedErrorPhysicalCutoff (K κ : ℝ) : ℝ :=
  Real.smoothTransition ((κ - 11 * K / 10) / (K / 5))

/-- The chart factors sum to one before applying the two chart averages. -/
theorem joined_error_cutoffs_add (K κ : ℝ) :
    joinedErrorOuterCutoff K κ + joinedErrorPhysicalCutoff K κ = 1 := by
  unfold joinedErrorOuterCutoff joinedErrorPhysicalCutoff
  ring

/-- The outer factor vanishes at and beyond the upper partition radius. -/
theorem joined_error_outer_cutoff_eq_zero {K κ : ℝ} (hK : 0 < K)
    (hκ : 13 * K / 10 ≤ κ) : joinedErrorOuterCutoff K κ = 0 := by
  rw [joinedErrorOuterCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  exact (le_div_iff₀ (by positivity)).2 (by linarith only [hκ])

/-- The physical factor vanishes up to the lower partition radius. -/
theorem joined_error_physical_cutoff_eq_zero {K κ : ℝ} (hK : 0 < K)
    (hκ : κ ≤ 11 * K / 10) : joinedErrorPhysicalCutoff K κ = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hκ) (by positivity))

/-- Both radial partition factors are smooth on the common radial line. -/
theorem contDiff_joined_error_cutoffs (K : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (joinedErrorOuterCutoff K) ∧
      ContDiff ℝ n (joinedErrorPhysicalCutoff K) := by
  have h : ContDiff ℝ n (fun κ : ℝ ↦ (κ - 11 * K / 10) / (K / 5)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp h),
    Real.smoothTransition.contDiff.comp h⟩

/-- Splitting any coefficient by the radial partition recovers it pointwise. -/
theorem joined_error_split_coefficient (K κ a : ℝ) :
    joinedErrorOuterCutoff K κ * a + joinedErrorPhysicalCutoff K κ * a = a := by
  rw [← add_mul, joined_error_cutoffs_add, one_mul]

section Principal

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The chart error in divergence form, including the lower-order part. -/
@[expose] def joinedChartError (Y : ι → Module.End ℝ H)
    (e : ι → ι → Module.End ℝ H) (L : Module.End ℝ H) : Module.End ℝ H :=
  (∑ i, ∑ j, Y j * e i j * Y i) + L

/-- Inserting one partition multiplier into the tensor produces a first-order
term when the divergence differentiates the cutoff. -/
theorem mul_joined_chart_error_eq
    (Y : ι → Module.End ℝ H) (e : ι → ι → Module.End ℝ H) (C L : Module.End ℝ H) :
    C * joinedChartError Y e L =
      joinedChartError Y (fun i j ↦ C * e i j)
        (C * L - ∑ i, ∑ j, endCommutator (Y j) C * e i j * Y i) := by
  have h (i j : ι) : C * (Y j * e i j * Y i) =
      (Y j * (C * e i j) * Y i) - endCommutator (Y j) C * e i j * Y i := by
    unfold endCommutator
    noncomm_ring
  simp only [joinedChartError, mul_add, Finset.mul_sum, h, Finset.sum_sub_distrib]
  abel

/-- Integration by parts in the principal tensor. The skew identities encode
integration on a common chart core after transferring density derivatives to
the lower-order term. -/
theorem inner_joined_chart_error_eq
    (Y : ι → Module.End ℝ H) (e : ι → ι → Module.End ℝ H) (L : Module.End ℝ H)
    (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ) (f g : H) :
    ⟪joinedChartError Y e L f, g⟫_ℝ =
      -(∑ i, ∑ j, ⟪e i j (Y i f), Y j g⟫_ℝ) + ⟪L f, g⟫_ℝ := by
  simp only [joinedChartError, LinearMap.add_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, inner_add_left, sum_inner, hY, Finset.sum_neg_distrib]

/-- Summing the adjoint identity over a symmetric tensor cancels the two-derivative
term of the correction. The remaining operators act on individual first derivatives. -/
theorem two_sum_inner_symmetric_tensor_eq
    {D S : Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = -⟪u, D v⟫_ℝ)
    (hS : S.IsSymmetric) (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    (u : ι → H) :
    2 * (∑ i, ∑ j, ⟪e i j (u i), S (D (u j))⟫_ℝ) =
      ∑ i, ∑ j, ⟪u i, ((endCommutator (e i j) S * D -
        endCommutator D S * e i j - S * endCommutator D (e i j)) : Module.End ℝ H) (u j)⟫_ℝ := by
  simpa only [RCLike.re_to_real, endCommutator] using
    two_re_sum_inner_symmetric_perturbation he hsym hS hD u

/-- Move the exterior symmetric average onto the multiplier and integrate the tensor once. -/
theorem inner_regularized_joined_chart_error_eq
    {Q : Module.End ℝ H} (hQ : Q.IsSymmetric)
    (Y : ι → Module.End ℝ H) (e : ι → ι → Module.End ℝ H) (L : Module.End ℝ H)
    (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ) (f g : H) :
    ⟪Q (joinedChartError Y e L (Q f)), g⟫_ℝ =
      -(∑ i, ∑ j, ⟪e i j (Y i (Q f)), Y j (Q g)⟫_ℝ) + ⟪L (Q f), Q g⟫_ℝ := by
  rw [hQ, inner_joined_chart_error_eq Y e L hY]

end Principal

/-- The multiplication commutator on the acoustic chart retains the relative
width multiplying the transverse Lipschitz constant, in the ordinary real norm. -/
theorem exists_lpNorm_acoustic_error_commutator_radial_le
    (k : AcousticAverageProfile) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ},
      0 < τ → 0 < η → ∀ {Lx Ll Lt : NNReal} {b f fx : AcousticCylinder p → ℝ},
      Continuous b → (∃ M : ℝ, ∀ z, |b z| ≤ M) → Continuous f → Continuous fx →
      MemLp f 2 (acousticCylinderMeasure p) →
      IsAcousticRadialDerivative f fx → AcousticDirectionalLipschitz v w Lx Ll Lt b →
      lpNorm (acousticAverageCommutator k v w τ η b fx) 2 (acousticCylinderMeasure p) ≤
        (C * ((Lx : ℝ) + Ll + η * Lt)) * lpNorm f 2 (acousticCylinderMeasure p) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_acoustic_average_commutator_radial_le_of_lipschitz k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη Lx Ll Lt b f fx hb hbB hf hfx hmem hD hL
  have hbound := h v w hτ hη hb hbB hf hfx hD hL
  have hfinite : ENNReal.ofReal (C * ((Lx : ℝ) + Ll + η * Lt)) *
      eLpNorm f 2 (acousticCylinderMeasure p) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top
  have hcoef : 0 ≤ C * ((Lx : ℝ) + Ll + η * Lt) := by positivity
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hcoef, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfinite hbound

section Correction

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

private theorem abs_joined_tensor_sum_le (a : ι → ι → ℝ) {B : ℝ}
    (h : ∀ i j, |a i j| ≤ B) :
    |∑ i, ∑ j, a i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  calc
    _ ≤ ∑ i, ∑ j, |a i j| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : ι, ∑ _ : ι, B := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ h i j
    _ = _ := by simp [pow_two, mul_assoc]

/-- The symmetric-tensor correction after integration by parts, quantified by
the entrywise bounds on the three commutators in the adjoint identity. -/
theorem two_abs_sum_inner_symmetric_tensor_le
    {D S : Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = -⟪u, D v⟫_ℝ)
    (hS : S.IsSymmetric) (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    {δ P : ℝ} (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hEn : ∀ i j v, ‖e i j v‖ ≤ δ * ‖v‖)
    (hSn : ∀ v, ‖S v‖ ≤ P * ‖v‖)
    (hES : ∀ i j v, ‖(endCommutator (e i j) S * D) v‖ ≤ δ * P * ‖v‖)
    (hDS : ∀ v, ‖endCommutator D S v‖ ≤ P * ‖v‖)
    (hDE : ∀ i j v, ‖endCommutator D (e i j) v‖ ≤ δ * ‖v‖)
    (u : ι → H) {N : ℝ} (hN : 0 ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) :
    2 * |∑ i, ∑ j, ⟪e i j (u i), S (D (u j))⟫_ℝ| ≤
      (Fintype.card ι : ℝ) ^ 2 * (3 * δ * P * N ^ 2) := by
  rw [← abs_of_nonneg (zero_le_two (α := ℝ)), ← abs_mul,
    two_sum_inner_symmetric_tensor_eq hD hS he hsym]
  apply abs_joined_tensor_sum_le
  intro i j
  have hcom :
      ‖(endCommutator (e i j) S * D - endCommutator D S * e i j -
        S * endCommutator D (e i j)) (u j)‖ ≤ 3 * δ * P * N := by
    have h₁ := (hES i j (u j)).trans
      (mul_le_mul_of_nonneg_left (hu j) (mul_nonneg hδ hP))
    have h₂ := (hDS (e i j (u j))).trans
      (mul_le_mul_of_nonneg_left ((hEn i j (u j)).trans
        (mul_le_mul_of_nonneg_left (hu j) hδ)) hP)
    have h₃ := (hSn (endCommutator D (e i j) (u j))).trans
      (mul_le_mul_of_nonneg_left ((hDE i j (u j)).trans
        (mul_le_mul_of_nonneg_left (hu j) hδ)) hP)
    calc
      _ ≤ δ * P * N + P * (δ * N) + P * (δ * N) := by
        simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h₁ ⊢
        exact (norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)
      _ = _ := by ring
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hu i) hcom (norm_nonneg _) hN).trans_eq (by ring))

/-- A first-order bound for the error made when the exterior average is moved
through the differentiated correction. -/
theorem norm_mul_acoustic_average_correction_commutator_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ} (T : AcousticCylinderTranslations p E)
    {K : Submodule ℝ E} (hK : Dense (K : Set E)) (v w : ℝ × ℝ)
    (DX : AcousticTranslationGenerator K T.radial)
    (DY : AcousticTranslationGenerator K (T.angular v))
    (DZ : AcousticTranslationGenerator K (T.angular w))
    (S : E →L[ℝ] E) (hS : ∀ u : K, S u ∈ K)
    {Lx Ly Lz c : ℝ} (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (hz : 0 ≤ Lz) (hc : 0 ≤ c)
    (hX : ∀ u : K, ‖endCommutator DX.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Lx * ‖u‖)
    (hY : ∀ u : K, ‖endCommutator DY.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Ly * ‖u‖)
    (hZ : ∀ u : K, ‖endCommutator DZ.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Lz * ‖u‖)
    (k : AcousticAverageProfile) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hQ : ∀ u : K, acousticOperatorAverage k T.radial (T.angular v) (T.angular w) τ η u ∈ K)
    (Y : Module.End ℝ K) :
    let q := (acousticOperatorAverage k T.radial (T.angular v) (T.angular w) τ η).toLinearMap.restrict
      (fun z hz' ↦ hQ ⟨z, hz'⟩)
    let s := S.toLinearMap.restrict (fun z hz' ↦ hS ⟨z, hz'⟩)
    Commute q DX.deriv → Commute Y q → Commute Y DX.deriv →
    (∀ u : K, ‖q u‖ ≤ ‖u‖) → (∀ u : K, ‖endCommutator Y s u‖ ≤ c * ‖u‖) →
    ∀ f : K,
      ‖(Y * endCommutator q (q * s * q) * DX.deriv) f‖ ≤
        (k.radialCommutatorConstant * Lx + k.radialDerivativeMass * (Ly + Lz)) * ‖Y f‖ +
          (2 * c) * ‖DX.deriv f‖ := by
  dsimp only
  intro hqd hyq hyd hqn hys f
  have hb := add_nonneg (mul_nonneg (le_trans zero_le_one k.one_le_radialCommutatorConstant) hx)
    (mul_nonneg k.radialDerivativeMass_nonneg (add_nonneg hy hz))
  exact norm_mul_endCommutator_average_sandwich_mul_apply_le hb hc hyq hyd hqd hqn
    (T.norm_endCommutator_acoustic_operator_average_mul_apply_le hK v w DX DY DZ S hS
      hy hz hX hY hZ k hτ hη hη₁ hQ) hys f

end Correction

section ChartEstimate

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The pairing against the actual sandwiched correction on one chart. The
constant is polynomial in the separate multiplier and commutator budgets.
The derivative bound on the bracket allows noncommuting frame fields. -/
theorem abs_inner_regularized_joined_chart_correction_le
    {Q S D L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hQ : Q.IsSymmetric) (hS : S.IsSymmetric)
    (hQn : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ)
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = -⟪u, D v⟫_ℝ)
    (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    (hQD : Commute Q D) (hYQ : ∀ j, Commute (Y j) Q)
    {δ P b d : ℝ} (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hEn : ∀ i j v, ‖e i j v‖ ≤ δ * ‖v‖)
    (hSn : ∀ v, ‖S v‖ ≤ P * ‖v‖)
    (hES : ∀ i j v, ‖(endCommutator S (e i j) * D) v‖ ≤ δ * P * ‖v‖)
    (hDE : ∀ i j v, ‖endCommutator D (e i j) v‖ ≤ δ * ‖v‖)
    (hDS : ∀ v, ‖endCommutator D S v‖ ≤ P * ‖v‖)
    (hYS : ∀ j v, ‖endCommutator (Y j) S v‖ ≤ P * ‖v‖)
    (hQE : ∀ i j v, ‖(endCommutator Q (e i j) * D) v‖ ≤ δ * b * ‖v‖)
    (hQS : ∀ v, ‖(endCommutator Q S * D) v‖ ≤ b * ‖v‖)
    (f : H) {N : ℝ} (hN : 0 ≤ N)
    (hYf : ∀ j, ‖Y j f‖ ≤ N) (hDf : ‖D f‖ ≤ N)
    (hBf : ∀ j, ‖endCommutator (Y j) D f‖ ≤ d * N)
    (hL : ‖L (Q f)‖ ≤ δ * N) :
    let T := Q * S * Q
    |⟪Q (joinedChartError Y e L (Q f)), T (D f)⟫_ℝ| ≤
      δ * ((Fintype.card ι : ℝ) ^ 2 *
        (3 * (2 * P * b + 3 * P) / 2 + b + 3 * P + 3 * P * d) + P) * N ^ 2 := by
  let T := Q * S * Q
  let u := fun j ↦ Y j (Q f)
  have hu (j : ι) : ‖u j‖ ≤ N := by
    change ‖Y j (Q f)‖ ≤ N
    rw [show Y j (Q f) = Q (Y j f) from LinearMap.congr_fun (hYQ j).eq f]
    exact (hQn _).trans (hYf j)
  have hDq : ‖D (Q f)‖ ≤ N := by
    rw [show D (Q f) = Q (D f) from LinearMap.congr_fun hQD.symm.eq f]
    exact (hQn _).trans hDf
  have hTn (v : H) : ‖T v‖ ≤ P * ‖v‖ :=
    (hQn _).trans ((hSn _).trans (mul_le_mul_of_nonneg_left (hQn v) hP))
  have hDT := norm_endCommutator_derivative_smoothed_apply_le hP hQD.eq hQn hDS
  have hYT (j : ι) := norm_endCommutator_derivative_smoothed_apply_le
    hP (hYQ j).symm.eq hQn (hYS j)
  have hcommQ (i j : ι) (v : H) :
      ‖endCommutator Q (e i j) v‖ ≤ (2 * δ) * ‖v‖ := by
    rw [endCommutator_apply]
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ δ * ‖v‖ + δ * ‖v‖ :=
        add_le_add ((hQn _).trans (hEn i j v))
          ((hEn i j _).trans (mul_le_mul_of_nonneg_left (hQn v) hδ))
      _ = _ := by ring
  have hET (i j : ι) (v : H) :
      ‖(endCommutator (e i j) T * D) v‖ ≤ (δ * (2 * P * b + 3 * P)) * ‖v‖ := by
    change ‖endCommutator (e i j) T (D v)‖ ≤ _
    rw [endCommutator_apply, norm_sub_rev, ← endCommutator_apply]
    exact (norm_endCommutator_sandwich_mul_apply_le hP (mul_nonneg hδ hb)
      (mul_nonneg hδ hP) (mul_nonneg zero_le_two hδ) hP hQD.eq hQn hSn
      (hQE i j) (hES i j) (hcommQ i j) hDS v).trans_eq (by ring)
  have hlead := two_abs_sum_inner_symmetric_tensor_le hD (isSymmetric_sandwich hQ hS)
    he hsym hδ (show 0 ≤ 2 * P * b + 3 * P by positivity) hEn
    (fun v ↦ (hTn v).trans (by gcongr; nlinarith only [hP, hb, mul_nonneg hP hb]))
    hET
    (fun v ↦ (hDT v).trans (by gcongr; nlinarith only [hP, hb, mul_nonneg hP hb]))
    hDE u hN hu
  have hlead' :
      |∑ i, ∑ j, ⟪e i j (u i), T (D (u j))⟫_ℝ| ≤
        (Fintype.card ι : ℝ) ^ 2 * (3 * δ * (2 * P * b + 3 * P) * N ^ 2) / 2 := by
    linarith only [hlead]
  have hMove (j : ι) :
      ‖Y j (Q (T (D f))) - T (D (u j))‖ ≤ (b + 3 * P + 3 * P * d) * N := by
    have hbr : ‖endCommutator (Y j) D (Q f)‖ ≤ d * N := by
      have hcomm : Commute (endCommutator (Y j) D) Q := by
        unfold endCommutator
        exact ((hYQ j).mul_left hQD.symm).sub_left (hQD.symm.mul_left (hYQ j))
      rw [show endCommutator (Y j) D (Q f) = Q (endCommutator (Y j) D f) from
        LinearMap.congr_fun hcomm.eq f]
      exact (hQn _).trans (hBf j)
    have hAlg : (Y j * Q * T * D - T * D * Y j * Q : Module.End ℝ H) =
        endCommutator (Y j) T * D * Q + T * endCommutator (Y j) D * Q +
          endCommutator Q T * D * Y j +
          endCommutator Q (endCommutator (Y j) T) * D +
          endCommutator Q T * endCommutator (Y j) D := by
      have hswap :
          Y j * endCommutator Q T =
            endCommutator Q T * Y j + endCommutator Q (endCommutator (Y j) T) := by
        calc
          _ = endCommutator Q T * Y j + endCommutator Q (endCommutator (Y j) T) +
                endCommutator (endCommutator (Y j) Q) T := by unfold endCommutator; noncomm_ring
          _ = _ := by rw [show endCommutator (Y j) Q = 0 by simp [endCommutator, (hYQ j).eq]]
                      simp [endCommutator]
      calc
        _ = Y j * endCommutator Q T * D +
            endCommutator (Y j) T * (Q * D) + T * (Y j * (Q * D) - D * Y j * Q) := by
          unfold endCommutator
          noncomm_ring
        _ = _ := by
          rw [hQD.eq, hswap, add_mul]
          unfold endCommutator
          noncomm_ring
    have hv₁ := (hYT j (D (Q f))).trans (mul_le_mul_of_nonneg_left hDq hP)
    have hv₂ := (hTn _).trans (mul_le_mul_of_nonneg_left hbr hP)
    have hv₃ := (norm_endCommutator_average_sandwich_mul_apply_le hb hQD hQn hQS
      (Y j f)).trans (mul_le_mul_of_nonneg_left (hYf j) hb)
    have hv₄ := (norm_endCommutator_average_derivative_sandwich_apply_le hP (hYQ j) hQn
      (hYS j) (D f)).trans (mul_le_mul_of_nonneg_left hDf (mul_nonneg zero_le_two hP))
    have hv₅ : ‖endCommutator Q T (endCommutator (Y j) D f)‖ ≤ 2 * P * (d * N) := by
      have hv : ‖endCommutator (Y j) D f‖ ≤ d * N := hBf j
      rw [endCommutator_apply]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add ((hQn _).trans ((hTn _).trans (mul_le_mul_of_nonneg_left hv hP)))
        ((hTn _).trans (mul_le_mul_of_nonneg_left ((hQn _).trans hv) hP))).trans_eq (by ring)
    change ‖(Y j * Q * T * D - T * D * Y j * Q) f‖ ≤ _
    rw [hAlg]
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at hv₃ ⊢
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv₁ hv₂)) hv₃))
      hv₄)) hv₅)).trans_eq (by ring)
  have hrem := abs_joined_tensor_sum_le
    (fun i j ↦ ⟪e i j (u i), Y j (Q (T (D f))) - T (D (u j))⟫_ℝ)
    (fun i j ↦ (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hEn i j _).trans (mul_le_mul_of_nonneg_left (hu i) hδ))
        (hMove j) (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq
          (show δ * N * ((b + 3 * P + 3 * P * d) * N) =
            δ * (b + 3 * P + 3 * P * d) * N ^ 2 by ring)))
  have hLow : |⟪L (Q f), Q (T (D f))⟫_ℝ| ≤ δ * P * N ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hL
      ((hQn _).trans ((hTn _).trans (mul_le_mul_of_nonneg_left hDf hP)))
      (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq (by ring))
  have hsplit : (∑ i, ∑ j, ⟪e i j (u i), Y j (Q (T (D f)))⟫_ℝ) =
      (∑ i, ∑ j, ⟪e i j (u i), T (D (u j))⟫_ℝ) +
        ∑ i, ∑ j, ⟪e i j (u i), Y j (Q (T (D f))) - T (D (u j))⟫_ℝ := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, add_sub_cancel]
  change |⟪Q (joinedChartError Y e L (Q f)), T (D f)⟫_ℝ| ≤ _
  rw [inner_regularized_joined_chart_error_eq hQ Y e L hY, hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hlead' hrem)) hLow).trans_eq (by
    ring)

end ChartEstimate

section PhysicalChart

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- On the support of the physical tensor, the local multiplier is the time
derivative minus the field, up to the overall sign of the physical pairing.
The symmetric average commutes with that time derivative. -/
theorem abs_inner_regularized_joined_physical_error_le
    {Q D L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hQ : Q.IsSymmetric) (hQD : Commute Q D)
    (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ)
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = -⟪u, D v⟫_ℝ)
    (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    {δ d N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    (hEn : ∀ i j v, ‖e i j v‖ ≤ δ * ‖v‖)
    (hDE : ∀ i j v, ‖endCommutator D (e i j) v‖ ≤ δ * ‖v‖)
    (f : H) (hYf : ∀ j, ‖Y j (Q f)‖ ≤ N)
    (hDf : ‖D (Q f)‖ ≤ N) (hf : ‖Q f‖ ≤ N)
    (hBf : ∀ j, ‖endCommutator (Y j) D (Q f)‖ ≤ d * N)
    (hL : ‖L (Q f)‖ ≤ δ * N) :
    |⟪Q (joinedChartError Y e L (Q f)), D f - f⟫_ℝ| ≤
      δ * ((Fintype.card ι : ℝ) ^ 2 * (3 / 2 + d + 1) + 2) * N ^ 2 := by
  let u := fun j ↦ Y j (Q f)
  have hprincipal := two_abs_sum_inner_symmetric_tensor_le (S := 1) hD
    (fun x y ↦ show ⟪x, y⟫_ℝ = ⟪x, y⟫_ℝ by rfl)
    he hsym hδ zero_le_one hEn
    (fun v ↦ by simp only [one_apply_eq_self, one_mul, le_refl])
    (fun i j v ↦ by simp [endCommutator, mul_nonneg hδ (norm_nonneg v)])
    (fun v ↦ by simp [endCommutator, norm_nonneg])
    hDE u hN hYf
  simp only [one_apply_eq_self, mul_one] at hprincipal
  have hprincipal' :
      |∑ i, ∑ j, ⟪e i j (u i), D (u j)⟫_ℝ| ≤
        (Fintype.card ι : ℝ) ^ 2 * (3 * δ * N ^ 2) / 2 := by
    linarith only [hprincipal]
  have htest : Q (D f - f) = D (Q f) - Q f := by
    rw [map_sub, show Q (D f) = D (Q f) from LinearMap.congr_fun hQD.eq f]
  have hsplit (j : ι) : Y j (D (Q f) - Q f) =
      D (u j) + (endCommutator (Y j) D (Q f) - u j) := by
    simp only [map_sub, endCommutator_apply, u]
    abel
  have hrem := abs_joined_tensor_sum_le
    (fun i j ↦ ⟪e i j (u i), endCommutator (Y j) D (Q f) - u j⟫_ℝ)
    (fun i j ↦ (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hEn i j _).trans (mul_le_mul_of_nonneg_left (hYf i) hδ))
        ((norm_sub_le _ _).trans (add_le_add (hBf j) (hYf j)))
        (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq
          (show δ * N * (d * N + N) = δ * (d + 1) * N ^ 2 by ring)))
  have hLow : |⟪L (Q f), D (Q f) - Q f⟫_ℝ| ≤ 2 * δ * N ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hL
      ((norm_sub_le _ _).trans (add_le_add hDf hf)) (norm_nonneg _)
      (mul_nonneg hδ hN)).trans_eq (by ring))
  rw [inner_regularized_joined_chart_error_eq hQ Y e L hY, htest]
  simp only [hsplit, inner_add_right, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hprincipal' hrem)) hLow).trans_eq (by ring)

end PhysicalChart

section LocalMultiplier

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- A first-order bound for the differentiated commutator of a local multiplier
coefficient and the exterior average. The kernel budget enters only via the
commutator followed by the derivative in the multiplier. -/
theorem norm_mul_joined_local_average_commutator_le {Q A D Y : Module.End ℝ H}
    {b c : ℝ} (hc : 0 ≤ c) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hYQ : Commute Y Q) (hYD : Commute Y D)
    (hQA : ∀ u, ‖(endCommutator Q A * D) u‖ ≤ b * ‖u‖)
    (hYA : ∀ u, ‖endCommutator Y A u‖ ≤ c * ‖u‖) (f : H) :
    ‖(Y * endCommutator Q A * D) f‖ ≤ b * ‖Y f‖ + 2 * c * ‖D f‖ := by
  rw [mul_endCommutator_mul_of_commute hYQ hYD]
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  refine (norm_add_le _ _).trans (add_le_add (hQA (Y f)) ?_)
  rw [endCommutator_apply]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((hQ _).trans (hYA (D f)))
    ((hYA _).trans (mul_le_mul_of_nonneg_left (hQ (D f)) hc))).trans_eq (by ring)

/-- A test with one controlled first derivative, including a local
zeroth-order part or an averaging remainder, costs only the squared
first-order energy after integrating the chart tensor once. -/
theorem abs_inner_regularized_joined_chart_error_le_of_test
    {Q L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hQ : Q.IsSymmetric) (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ)
    {δ P N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    (hEn : ∀ i j v, ‖e i j v‖ ≤ δ * ‖v‖) (f g : H)
    (hYf : ∀ i, ‖Y i (Q f)‖ ≤ N) (hL : ‖L (Q f)‖ ≤ δ * N)
    (hYg : ∀ j, ‖Y j (Q g)‖ ≤ P * N) (hg : ‖Q g‖ ≤ P * N) :
    |⟪Q (joinedChartError Y e L (Q f)), g⟫_ℝ| ≤
      δ * ((Fintype.card ι : ℝ) ^ 2 + 1) * P * N ^ 2 := by
  have hentry (i j : ι) :
      |⟪e i j (Y i (Q f)), Y j (Q g)⟫_ℝ| ≤ δ * P * N ^ 2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hEn i j _).trans (mul_le_mul_of_nonneg_left (hYf i) hδ))
        (hYg j) (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq (by ring))
  rw [inner_regularized_joined_chart_error_eq hQ Y e L hY]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (abs_joined_tensor_sum_le _ hentry)
    ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hL hg (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq
        (show δ * N * (P * N) = δ * P * N ^ 2 by ring)))).trans_eq (by ring)

end LocalMultiplier

/-- Sum the two chart contributions with the sign of the physical test and
with the factor on the correction from the joined multiplier. Width-uniform
polynomial bounds on the three contributions give the same type of bound on
their sum. -/
theorem abs_joined_error_pairing_le
    {ε δ N C₁ C₂ C₃ a b c : ℝ} {m₁ m₂ m₃ : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ha : |a| ≤ δ * C₁ * (1 + ε⁻¹) ^ m₁ * N ^ 2)
    (hb : |b| ≤ δ * C₂ * (1 + ε⁻¹) ^ m₂ * N ^ 2)
    (hc : |c| ≤ δ * C₃ * (1 + ε⁻¹) ^ m₃ * N ^ 2) :
    |a - b + ε * c| ≤
      δ * (C₁ + C₂ + C₃) * (1 + ε⁻¹) ^ (max m₁ (max m₂ m₃)) * N ^ 2 := by
  let m := max m₁ (max m₂ m₃)
  have hbase : 1 ≤ 1 + ε⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  have hterm {p : ℕ} {C x : ℝ} (hp : p ≤ m) (hC : 0 ≤ C)
      (hx : |x| ≤ δ * C * (1 + ε⁻¹) ^ p * N ^ 2) :
      |x| ≤ δ * C * (1 + ε⁻¹) ^ m * N ^ 2 :=
    hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hbase hp) (mul_nonneg hδ hC)) (sq_nonneg _))
  have ha' := hterm (le_max_left m₁ (max m₂ m₃)) hC₁ ha
  have hb' := hterm ((le_max_left m₂ m₃).trans (le_max_right m₁ (max m₂ m₃))) hC₂ hb
  have hc' := hterm ((le_max_right m₂ m₃).trans (le_max_right m₁ (max m₂ m₃))) hC₃ hc
  calc
    _ ≤ |a| + |b| + |c| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul, abs_of_nonneg hε.le]
      exact mul_le_of_le_one_left (abs_nonneg _) hε₁
    _ ≤ _ := (add_le_add (add_le_add ha' hb') hc').trans_eq (by change _ = δ * _ * _ ^ m * _; ring)

section OuterLocal

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The outer joined test after density conjugation. The operator eta multiplies
by the continued local temporal coefficient. -/
@[expose] def joinedOuterErrorTest
    (ε lam : ℝ) (Dx D₀ eta Q S₀ : Module.End ℝ H) (f : H) : H :=
  Dx f + eta (D₀ f) + (ε * lam) • f + ε • ((Q * S₀ * Q) (Dx f))

/-- Decompose the corrected outer test in the source pairing. The physical
contribution is subtracted separately in the joined pairing. -/
theorem inner_joined_outer_error_test
    (ε lam : ℝ) (Dx D₀ eta Q S₀ : Module.End ℝ H) (e f : H) :
    ⟪e, joinedOuterErrorTest ε lam Dx D₀ eta Q S₀ f⟫_ℝ =
      ⟪e, Dx f⟫_ℝ + ⟪e, eta (D₀ f)⟫_ℝ + ε * lam * ⟪e, f⟫_ℝ +
        ε * ⟪e, (Q * S₀ * Q) (Dx f)⟫_ℝ := by
  simp only [joinedOuterErrorTest, inner_add_right, real_inner_smul_right]

/-- A local first-order outer test with a multiplication coefficient. The
exterior average is moved through that coefficient. Symmetry handles the
leading differentiated term, while the kernel commutator handles the
difference between the averaged test and the test of the averaged field. -/
theorem abs_inner_regularized_joined_outer_local_le
    {Q A D L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hQ : Q.IsSymmetric) (hA : A.IsSymmetric) (hQn : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (hY : ∀ j u v, ⟪Y j u, v⟫_ℝ = -⟪u, Y j v⟫_ℝ)
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = -⟪u, D v⟫_ℝ)
    (hQD : Commute Q D) (hYQ : ∀ j, Commute (Y j) Q) (hYD : ∀ j, Commute (Y j) D)
    (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    (hEA : ∀ i j, Commute (e i j) A)
    {δ P N : ℝ} (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hEn : ∀ i j v, ‖e i j v‖ ≤ δ * ‖v‖)
    (hDE : ∀ i j v, ‖endCommutator D (e i j) v‖ ≤ δ * ‖v‖)
    (hAn : ∀ v, ‖A v‖ ≤ P * ‖v‖)
    (hDA : ∀ v, ‖endCommutator D A v‖ ≤ P * ‖v‖)
    (hYA : ∀ j v, ‖endCommutator (Y j) A v‖ ≤ P * ‖v‖)
    (hQA : ∀ v, ‖(endCommutator Q A * D) v‖ ≤ P * ‖v‖)
    (f : H) (hYf : ∀ j, ‖Y j f‖ ≤ N) (hDf : ‖D f‖ ≤ N)
    (hL : ‖L (Q f)‖ ≤ δ * N) :
    |⟪Q (joinedChartError Y e L (Q f)), A (D f)⟫_ℝ| ≤
      δ * ((Fintype.card ι : ℝ) ^ 2 * (11 / 2) + 1) * P * N ^ 2 := by
  let u := fun j ↦ Y j (Q f)
  have hu (j : ι) : ‖u j‖ ≤ N := by
    change ‖Y j (Q f)‖ ≤ N
    rw [show Y j (Q f) = Q (Y j f) from LinearMap.congr_fun (hYQ j).eq f]
    exact (hQn _).trans (hYf j)
  have hDq : ‖D (Q f)‖ ≤ N := by
    rw [show D (Q f) = Q (D f) from LinearMap.congr_fun hQD.symm.eq f]
    exact (hQn _).trans hDf
  have hEA₀ (i j : ι) (v : H) :
      ‖(endCommutator (e i j) A * D) v‖ ≤ δ * P * ‖v‖ := by
    rw [show endCommutator (e i j) A = 0 by simp [endCommutator, (hEA i j).eq],
      zero_mul, LinearMap.zero_apply, norm_zero]
    positivity
  have hLead := two_abs_sum_inner_symmetric_tensor_le hD hA he hsym hδ hP hEn hAn hEA₀ hDA hDE
    u hN hu
  have hLead' : |∑ i, ∑ j, ⟪e i j (u i), A (D (u j))⟫_ℝ| ≤
      (Fintype.card ι : ℝ) ^ 2 * (3 * δ * P * N ^ 2) / 2 := by
    linarith only [hLead]
  have hsplit (j : ι) :
      Y j (Q (A (D f))) = A (D (u j)) +
        endCommutator (Y j) A (D (Q f)) + (Y j * endCommutator Q A * D) f := by
    have halg : Y j * Q * A * D =
        A * (D * Y j) * Q + endCommutator (Y j) A * (D * Q) +
          Y j * endCommutator Q A * D := by
      rw [(hYD j).symm.eq, mul_assoc A (Y j * D) Q, mul_assoc (Y j) D Q, hQD.symm.eq]
      unfold endCommutator
      noncomm_ring
    exact LinearMap.congr_fun halg f
  have hMove (j : ι) : ‖endCommutator (Y j) A (D (Q f)) +
      (Y j * endCommutator Q A * D) f‖ ≤ 4 * P * N := by
    have h₁ := (hYA j _).trans (mul_le_mul_of_nonneg_left hDq hP)
    have h₂ := (norm_mul_joined_local_average_commutator_le hP hQn (hYQ j) (hYD j) hQA
      (hYA j) f).trans (add_le_add (mul_le_mul_of_nonneg_left (hYf j) hP)
        (mul_le_mul_of_nonneg_left hDf (mul_nonneg zero_le_two hP)))
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  have hrem := abs_joined_tensor_sum_le
    (fun i j ↦ ⟪e i j (u i), endCommutator (Y j) A (D (Q f)) +
      (Y j * endCommutator Q A * D) f⟫_ℝ)
    (fun i j ↦ (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hEn i j _).trans (mul_le_mul_of_nonneg_left (hu i) hδ))
        (hMove j) (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq
          (show δ * N * (4 * P * N) = 4 * δ * P * N ^ 2 by ring)))
  have hLow : |⟪L (Q f), Q (A (D f))⟫_ℝ| ≤ δ * P * N ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hL
      ((hQn _).trans ((hAn _).trans (mul_le_mul_of_nonneg_left hDf hP)))
      (norm_nonneg _) (mul_nonneg hδ hN)).trans_eq (by ring))
  rw [inner_regularized_joined_chart_error_eq hQ Y e L hY]
  have heq (j : ι) : Y j (Q (A (D f))) = A (D (u j)) +
      (endCommutator (Y j) A (D (Q f)) + (Y j * endCommutator Q A * D) f) := by
    rw [hsplit j, add_assoc]
  have hsum : (∑ i, ∑ j, ⟪e i j (u i), Y j (Q (A (D f)))⟫_ℝ) =
      (∑ i, ∑ j, ⟪e i j (u i), A (D (u j))⟫_ℝ) +
        ∑ i, ∑ j, ⟪e i j (u i), endCommutator (Y j) A (D (Q f)) +
          (Y j * endCommutator Q A * D) f⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heq, inner_add_right]
  change |-(∑ i, ∑ j, ⟪e i j (u i), Y j (Q (A (D f)))⟫_ℝ) +
    ⟪L (Q f), Q (A (D f))⟫_ℝ| ≤ _
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hLead' hrem)) hLow).trans_eq (by ring)

end OuterLocal

end NLW

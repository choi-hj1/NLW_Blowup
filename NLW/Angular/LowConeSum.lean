module

public import NLW.Angular.ConeCounting
public import NLW.Angular.LowModulation

/-! # Sandwiched cone sums from low-frequency commutators -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace NLW

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "L²" => Lp F 2 (volume : Measure X)
local notation "Op" => L² →L[ℂ] L²

/-- A bounded real Fourier cutoff acting as a continuous complex-linear operator on L². -/
noncomputable def l2FourierCutoffCLM (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ x, |j x| ≤ 1) : Op :=
  LinearMap.mkContinuous
    { toFun := l2FourierCutoff j hj hb
      map_add' := l2FourierCutoff_add j hj hb
      map_smul' := by
        intro c U
        let T := Lp.fourierTransformₗᵢ X F
        apply T.injective
        rw [T.map_smul]
        apply Lp.ext
        filter_upwards [fourierTransform_l2FourierCutoff_ae j hj hb (c • U),
          fourierTransform_l2FourierCutoff_ae j hj hb U,
          Lp.coeFn_smul c (T U), Lp.coeFn_smul c (T (l2FourierCutoff j hj hb U))]
          with x hcut hU hinput hout
        rw [hcut]
        change (j x : ℂ) • T (c • U) x = (c • T (l2FourierCutoff j hj hb U)) x
        rw [T.map_smul, hinput, hout]
        change (j x : ℂ) • (c • T U x) = c • T (l2FourierCutoff j hj hb U) x
        change T (l2FourierCutoff j hj hb U) x = (j x : ℂ) • T U x at hU
        rw [hU, smul_comm] } 1
    (fun U => by
      change ‖l2FourierCutoff j hj hb U‖ ≤ 1 * ‖U‖
      simpa only [one_mul] using norm_l2FourierCutoff_le j hj hb U)

/-- The continuous linear cutoff evaluates to the Fourier multiplier on L². -/
theorem l2FourierCutoffCLM_apply (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U : L²) : l2FourierCutoffCLM j hj hb U = l2FourierCutoff j hj hb U := by
  rw [l2FourierCutoffCLM, LinearMap.mkContinuous_apply]
  rfl

/-- The continuous linear cutoff has operator norm at most one. -/
theorem norm_l2FourierCutoffCLM_le (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1) :
    ‖(l2FourierCutoffCLM j hj hb : Op)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  rw [l2FourierCutoffCLM_apply, one_mul]
  exact norm_l2FourierCutoff_le j hj hb U

private theorem l2FourierCutoff_indicator_one_eq_projection {B : Set X}
    (hB : MeasurableSet B) (U : L²) :
    l2FourierCutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
      (abs_indicator_le_one fun _ => abs_one.le) U = l2FourierProjection B hB U := by
  apply (Lp.fourierTransformₗᵢ X F).injective
  apply Lp.ext
  exact (fourierTransform_l2FourierCutoff_ae _ _ _ U).trans
    (fourierTransform_l2FourierProjection_ae B hB U).symm

/-- The subspace of L² vectors fixed by the sharp Fourier cutoff to `B`. -/
noncomputable def l2FourierBand (B : Set X) (hB : MeasurableSet B) : Submodule ℂ L² :=
  (l2FourierCutoffCLM (B.indicator fun _ => 1) (measurable_const.indicator hB)
    (abs_indicator_le_one fun _ => abs_one.le)).toLinearMap.eqLocus
      (ContinuousLinearMap.id ℂ L²).toLinearMap

/-- A vector belongs to the Fourier band exactly when the sharp cutoff fixes it. -/
theorem mem_l2FourierBand_iff {B : Set X} (hB : MeasurableSet B) (U : L²) :
    U ∈ l2FourierBand B hB ↔ l2FourierProjection B hB U = U := by
  rw [l2FourierBand, LinearMap.mem_eqLocus]
  change l2FourierCutoffCLM (B.indicator fun _ => 1) _ _ U = U ↔ _
  rw [l2FourierCutoffCLM_apply, l2FourierCutoff_indicator_one_eq_projection]

/-- The Fourier band is a complete subspace, so it has an orthogonal projection. -/
noncomputable instance (B : Set X) (hB : MeasurableSet B) :
    CompleteSpace (l2FourierBand (F := F) B hB) := by
  rw [l2FourierBand]
  infer_instance

/-- The orthogonal projection onto the Fourier band is the sharp Fourier multiplier. -/
theorem starProjection_l2FourierBand_apply {B : Set X} (hB : MeasurableSet B) (U : L²) :
    (l2FourierBand B hB).starProjection U = l2FourierProjection B hB U := by
  have hfix : l2FourierProjection B hB (l2FourierProjection B hB U) =
      l2FourierProjection B hB U := by
    let T := Lp.fourierTransformₗᵢ X F
    apply T.injective
    apply Lp.ext
    filter_upwards [fourierTransform_l2FourierProjection_ae B hB (l2FourierProjection B hB U),
      fourierTransform_l2FourierProjection_ae B hB U] with x htwice honce
    rw [htwice]
    change ((B.indicator (fun _ => 1) x : ℝ) : ℂ) • T (l2FourierProjection B hB U) x =
      T (l2FourierProjection B hB U) x
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Complex.ofReal_one, one_smul]
    · rw [honce]
      simp only [Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_smul]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_l2FourierBand_iff hB _).2 hfix) ?_
  intro V hV
  have hfixed := (mem_l2FourierBand_iff hB V).1 hV
  have hself :
      ⟪l2FourierProjection B hB U, V⟫_ℂ = ⟪U, l2FourierProjection B hB V⟫_ℂ := by
    simp only [← l2FourierCutoff_indicator_one_eq_projection hB, inner_l2FourierCutoff_left]
  rw [inner_sub_left, hself, hfixed, sub_self]

private theorem low_modulation_budget {κ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {χ : H →L[ℂ] H} {a E : κ → H →L[ℂ] H}
    (hE : ∀ k, ‖E k‖ ≤ 1) (hχ : K.starProjection * χ = K.starProjection)
    (hshift : ∀ k, χ * E k * K.starProjection = 0)
    (ha : Summable fun k => ‖a k‖) {e : ℝ}
    (he : (∑' k, ‖χ * a k - a k * χ‖) ≤ e) :
    0 ≤ e ∧ ∀ V : H, K.starProjection V = V →
      ‖⟪(∑' k, a k * E k) V, V⟫_ℂ‖ ≤ e * ‖V‖ ^ 2 := by
  refine ⟨(tsum_nonneg fun k => norm_nonneg (χ * a k - a k * χ)).trans he, ?_⟩
  intro V hV
  exact (norm_inner_tsum_low_modulation_le K hE hχ hshift ha hV).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

/-- A finite family of sandwiched cone operators is controlled by the uniform operator
bound and the sum of its low-cutoff commutator budgets. Each operator is an absolutely
summable series of amplitudes followed by contractive modulations. The sharp projection
and the outer cutoffs act on L² through the Fourier isometry. -/
theorem norm_sum_inner_l2FourierCutoff_tsum_modulation_le {ι κ : Type*}
    (s : Finset ι) (N : ℕ) (hcard : s.card ≤ 4 * N) {B : Set X} (hB : MeasurableSet B)
    (J : ι → X → ℝ) (hJ : ∀ i, Measurable (J i)) (hb : ∀ i x, |J i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i => Function.support (J i) ∩ Bᶜ))
    (χ : Op) (a E : ι → κ → Op)
    (hE : ∀ i ∈ s, ∀ k, ‖E i k‖ ≤ 1)
    (hχ : (l2FourierBand B hB).starProjection * χ = (l2FourierBand B hB).starProjection)
    (hshift : ∀ i ∈ s, ∀ k, χ * E i k * (l2FourierBand B hB).starProjection = 0)
    (ha : ∀ i ∈ s, Summable fun k => ‖a i k‖)
    (U : L²) (M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ i ∈ s, ‖∑' k, a i k * E i k‖ ≤ M)
    (e : ι → ℝ)
    (hcomm : ∀ i ∈ s, (∑' k, ‖χ * a i k - a i k * χ‖) ≤ e i) :
    ‖∑ i ∈ s, ⟪l2FourierCutoff (J i) (hJ i) (hb i)
      ((∑' k, a i k * E i k) (l2FourierCutoff (J i) (hJ i) (hb i) U)), U⟫_ℂ‖ ≤
      ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M + ∑ i ∈ s, e i) * ‖U‖ ^ 2 := by
  have hbudget (i : ι) (hi : i ∈ s) :
      0 ≤ e i ∧ ∀ V : L², (l2FourierBand B hB).starProjection V = V →
        ‖⟪(∑' k, a i k * E i k) V, V⟫_ℂ‖ ≤ e i * ‖V‖ ^ 2 :=
    low_modulation_budget (H := L²) (l2FourierBand (F := F) B hB)
      (χ := χ) (a := a i) (E := E i) (e := e i) (hE i hi) hχ (hshift i hi) (ha i hi) (hcomm i hi)
  refine norm_sum_inner_l2FourierCutoff_le s N hcard hB J hJ hb hdisj
    (fun i => ∑' k, a i k * E i k) U M hM hW e (fun i hi => (hbudget i hi).1) ?_
  intro i hi V hV
  exact (hbudget i hi).2 V ((starProjection_l2FourierBand_apply hB V).trans hV)

end NLW

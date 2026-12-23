module

public import NLW.Angular.LowBudget
public import NLW.Angular.ModulationL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith

/-! # Quadratic bounds for cone-filtered modulated coefficients

A Schwartz cutoff separates the common low ball from its modulated translates.
Its inverse Fourier kernel controls the low contribution through the first
spatial derivatives of the amplitudes.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "B[" r "]" => Metric.closedBall (0 : Space) r
local notation "P[" r "]" => Submodule.starProjection
  (l2FourierBand (F := ℂ) B[r] (IsClosed.measurableSet Metric.isClosed_closedBall))
local notation "A[" χ "]" => boundedFourierMultiplierL2 (χ : 𝓢(Space, ℂ))
  (Continuous.measurable (SchwartzMap.continuous χ)) (SchwartzMap.norm_le_seminorm ℝ χ)

/-- Every positive common-ball radius has a Schwartz cutoff equal to one on the
ball and zero outside the ball of twice its radius. -/
theorem exists_schwartz_cutoff_commonBall {r : ℝ} (hr : 0 < r) :
    ∃ χ : 𝓢(Space, ℂ), (∀ ξ ∈ B[r], χ ξ = 1) ∧ (∀ ξ ∉ B[2 * r], χ ξ = 0) := by
  let g : ContDiffBump (0 : Space) := ⟨r, 2 * r, hr, by linarith only [hr]⟩
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ (g : Space → ℝ)) :=
    g.hasCompactSupport.comp_left rfl
  have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (g : Space → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp g.contDiff
  refine ⟨hgc.toSchwartzMap hgd, ?_, ?_⟩
  · intro ξ hξ
    change Complex.ofRealCLM (g ξ) = 1
    rw [g.one_of_mem_closedBall hξ, Complex.ofRealCLM_apply, Complex.ofReal_one]
  · intro ξ hξ
    change Complex.ofRealCLM (g ξ) = 0
    have hdist : g.rOut ≤ dist ξ 0 :=
      le_of_lt (lt_of_not_ge fun h ↦ hξ (Metric.mem_closedBall.mpr h))
    rw [g.zero_of_le_dist hdist, map_zero]

/-- Separation for the fundamental frequency implies separation for every
nonzero integer harmonic in the same Fourier convention. -/
theorem three_mul_lt_norm_zsmul_of_lt {r : ℝ} {w : Space}
    (hw : 3 * r < ‖w‖) {l : ℤ} (hl : l ≠ 0) : 3 * r < ‖l • w‖ := by
  have hlabs : (1 : ℝ) ≤ |(l : ℝ)| := by
    exact_mod_cast Int.one_le_abs hl
  rw [norm_zsmul ℝ, Real.norm_eq_abs]
  exact hw.trans_le (le_mul_of_one_le_left (norm_nonneg w) hlabs)

/-- A Schwartz cutoff equal to one on the common ball is preserved by the left
sharp projection. -/
theorem commonBall_mul_schwartzCutoff {r : ℝ} (χ : 𝓢(Space, ℂ))
    (hone : ∀ ξ ∈ B[r], χ ξ = 1) : P[r] * A[χ] = P[r] := by
  ext u : 1
  change P[r] (A[χ] u) = P[r] u
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  have hB : MeasurableSet B[r] := Metric.isClosed_closedBall.measurableSet
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae hB (A[χ] u),
    fourierTransform_starProjection_l2FourierBand_ae hB u,
    coeFn_fourier_boundedFourierMultiplierL2 χ χ.continuous.measurable
      (χ.norm_le_seminorm ℝ) u] with ξ hleft hright hcut
  change (𝓕 (P[r] (A[χ] u)) : L²) ξ = (𝓕 (P[r] u) : L²) ξ
  change (𝓕 (P[r] (A[χ] u)) : L²) ξ = Set.indicator B[r] (𝓕 (A[χ] u) : L²) ξ at hleft
  change (𝓕 (P[r] u) : L²) ξ = Set.indicator B[r] (𝓕 u : L²) ξ at hright
  rw [hleft, hright]
  by_cases hξ : ξ ∈ B[r]
  · simp only [Set.indicator_of_mem hξ, hcut, hone ξ hξ, one_mul]
  · simp only [Set.indicator_of_notMem hξ]

/-- The enlarged Schwartz cutoff kills the translated common ball when the
Fourier shift has norm greater than three times the ball radius. -/
theorem schwartzCutoff_mul_l2Modulation_mul_commonBall_eq_zero {r : ℝ}
    (χ : 𝓢(Space, ℂ)) (hzero : ∀ ξ ∉ B[2 * r], χ ξ = 0)
    {w : Space} (hw : 3 * r < ‖w‖) : A[χ] * l2Modulation w * P[r] = 0 := by
  ext u : 1
  change A[χ] (l2Modulation w (P[r] u)) = 0
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  rw [map_zero]
  apply Lp.ext
  have hB : MeasurableSet B[r] := Metric.isClosed_closedBall.measurableSet
  have ht : MeasurePreserving (fun ξ : Space ↦ ξ - w) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Space) (-w)
  filter_upwards [coeFn_fourier_boundedFourierMultiplierL2 χ χ.continuous.measurable
      (χ.norm_le_seminorm ℝ) (l2Modulation w (P[r] u)),
    fourierTransform_l2Modulation_ae w (P[r] u),
    ht.quasiMeasurePreserving.ae_eq_comp (fourierTransform_starProjection_l2FourierBand_ae hB u),
    Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hcut hmod hproj hz
  change (𝓕 (A[χ] (l2Modulation w (P[r] u))) : L²) ξ = (0 : L²) ξ
  change (𝓕 (P[r] u) : L²) (ξ - w) = Set.indicator B[r] (𝓕 u : L²) (ξ - w) at hproj
  change (𝓕 (l2Modulation w (P[r] u)) : L²) ξ = (𝓕 (P[r] u) : L²) (ξ - w) at hmod
  change (0 : L²) ξ = (0 : ℂ) at hz
  rw [hcut, hmod, hproj, hz]
  by_cases hξ : ξ - w ∈ B[r]
  · have hnear := mem_closedBall_zero_iff.mp hξ
    have htri : ‖w‖ ≤ ‖ξ‖ + ‖ξ - w‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le ξ (ξ - w)
    have hfar : 2 * r < ‖ξ‖ := by linarith only [hw, hnear, htri]
    rw [hzero ξ (fun h ↦ (not_le_of_gt hfar) (mem_closedBall_zero_iff.mp h)), zero_mul]
  · rw [Set.indicator_of_notMem hξ, mul_zero]

private theorem norm_mulCoefficientL2CLM_le (a : Space → ℂ) (ha : Measurable a)
    {b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b) : ‖mulCoefficientL2CLM a ha hb‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (a 0)).trans (hb 0))
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulCoefficientL2 a ha hb u] with x hx
  change ‖mulCoefficientL2 a ha hb u x‖ ≤ b * ‖u x‖
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- A bounded spatial amplitude multiplying the plane wave with Fourier shift
w, as a continuous linear operator on spatial L². -/
@[expose] noncomputable def modulatedCoefficientL2 (w : Space) (a : Space → ℂ)
    (ha : Measurable a) {b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b) : Op :=
  mulCoefficientL2CLM a ha hb * l2Modulation w

/-- The modulated multiplication operator costs at most the amplitude's bound. -/
theorem norm_modulatedCoefficientL2_le (w : Space) (a : Space → ℂ)
    (ha : Measurable a) {b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b) :
    ‖modulatedCoefficientL2 w a ha hb‖ ≤ b :=
  (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_l2Modulation_le w)).trans
      (norm_mulCoefficientL2CLM_le a ha hb))

/-- Summable amplitude bounds give absolute convergence in operator norm. -/
theorem summable_norm_modulatedCoefficientL2 {κ : Type*} (w : κ → Space)
    (a : κ → Space → ℂ) (ha : ∀ k, Measurable (a k)) (b : κ → ℝ≥0)
    (hb : ∀ k x, ‖a k x‖ ≤ b k) (hsb : Summable fun k ↦ (b k : ℝ)) :
    Summable fun k ↦ ‖modulatedCoefficientL2 (w k) (a k) (ha k) (hb k)‖ :=
  hsb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
    norm_modulatedCoefficientL2_le (w k) (a k) (ha k) (hb k)

/-- A modulated coefficient acts by the product of its amplitude and plane wave
almost everywhere. -/
theorem coe_modulatedCoefficientL2_ae (w : Space) (a : Space → ℂ)
    (ha : Measurable a) {b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b) (u : L²) :
    (modulatedCoefficientL2 w a ha hb u : Space → ℂ) =ᵐ[volume]
      fun x ↦ (a x * l2ModulationPhase w x) * u x := by
  change (mulCoefficientL2 a ha hb (l2Modulation w u) : Space → ℂ) =ᵐ[volume] _
  filter_upwards [coeFn_mulCoefficientL2 a ha hb (l2Modulation w u),
    coe_l2Modulation_ae w u] with x hmul hmod
  rw [hmul, hmod, smul_eq_mul, mul_assoc]

/-- A pointwise bound on the full physical amplitude bounds the operator-norm
sum. The bound applies to the sum after cancellation among the modes. -/
theorem norm_tsum_modulatedCoefficientL2_le_of_pointwise {κ : Type*}
    (w : κ → Space) (a : κ → Space → ℂ) (ha : ∀ k, Measurable (a k))
    (b : κ → ℝ≥0) (hb : ∀ k x, ‖a k x‖ ≤ b k)
    (hsb : Summable fun k ↦ (b k : ℝ)) {M : ℝ}
    (hM : ∀ x, ‖∑' k, a k x * l2ModulationPhase (w k) x‖ ≤ M) :
    ‖∑' k, modulatedCoefficientL2 (w k) (a k) (ha k) (hb k)‖ ≤ M := by
  let T (k : κ) := modulatedCoefficientL2 (w k) (a k) (ha k) (hb k)
  let f (k : κ) (x : Space) := a k x * l2ModulationPhase (w k) x
  have hT : Summable T := (summable_norm_modulatedCoefficientL2 w a ha b hb hsb).of_norm
  have hf (k : κ) (x : Space) : ‖f k x‖ ≤ (b k : ℝ) := by
    change ‖a k x * l2ModulationPhase (w k) x‖ ≤ (b k : ℝ)
    rw [norm_mul, norm_l2ModulationPhase, mul_one]
    exact hb k x
  have hunif := tendstoUniformlyOn_tsum (s := Set.univ) hsb (fun k x _ ↦ hf k x)
  apply le_of_forall_pos_le_add
  intro δ hδ
  apply le_of_tendsto hT.hasSum.norm
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ] with t ht
  change ‖∑ k ∈ t, T k‖ ≤ M + δ
  have hfinite (x : Space) : ‖∑ k ∈ t, f k x‖ ≤ M + δ := by
    have hdist : dist (∑' k, f k x) (∑ k ∈ t, f k x) < δ :=
      ht x (Set.mem_univ x)
    calc
      ‖∑ k ∈ t, f k x‖ ≤ ‖∑' k, f k x‖ + ‖(∑ k ∈ t, f k x) - ∑' k, f k x‖ :=
        norm_le_insert' _ _
      _ ≤ M + δ := add_le_add (hM x) (by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact hdist.le)
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    linarith only [hδ, (norm_nonneg _).trans (hM (0 : Space))])
  intro u
  change ‖ContinuousLinearMap.apply ℂ L² u (∑ k ∈ t, T k)‖ ≤ _
  rw [map_sum]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hcoe : (∑ k ∈ t, (T k u : Space → ℂ)) =ᵐ[volume]
      ∑ k ∈ t, (fun x ↦ f k x * u x) :=
    eventuallyEq_sum fun k _ ↦ coe_modulatedCoefficientL2_ae (w k) (a k) (ha k) (hb k) u
  filter_upwards [(Lp.coeFn_finsetSum t (fun k ↦ T k u)).trans hcoe] with x hx
  change ‖(∑ k ∈ t, T k u : L²) x‖ ≤ (M + δ) * ‖u x‖
  rw [hx, Finset.sum_apply, ← Finset.sum_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hfinite x) (norm_nonneg _)

/-- A differentiable amplitude gives an explicit operator-norm commutator budget
for the Schwartz cutoff in terms of its inverse kernel's absolute first moment. -/
theorem norm_tsum_schwartzCutoff_commutator_le {κ : Type*}
    (χ : 𝓢(Space, ℂ)) {ε : ℝ} (hε : 0 ≤ ε)
    (a : κ → Space → ℂ) (b d : κ → ℝ≥0) (hd : Summable fun k ↦ (d k : ℝ))
    (ha : ∀ k, Differentiable ℝ (a k))
    (hDa : ∀ k x, ‖fderiv ℝ (a k) x‖ ≤ ε ^ (7 / 8 : ℝ) * (d k : ℝ))
    (hb : ∀ k x, ‖a k x‖ ≤ b k) :
    let C (k : κ) := mulCoefficientL2CLM (a k) (ha k).continuous.measurable (hb k)
    (∑' k, ‖A[χ] * C k - C k * A[χ]‖) ≤
      (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
        ε ^ (7 / 8 : ℝ) * ∑' k, (d k : ℝ) := by
  dsimp only
  have heq (k : κ) :
      coefficientCommutatorL2CLM A[χ] (a k) (ha k).continuous.measurable (hb k) =
        A[χ] * mulCoefficientL2CLM (a k) (ha k).continuous.measurable (hb k) -
          mulCoefficientL2CLM (a k) (ha k).continuous.measurable (hb k) * A[χ] := by
    ext u : 1
    rw [coefficientCommutatorL2CLM_apply, coefficientCommutatorL2]
    rfl
  simp_rw [← heq]
  exact (summable_norm_schwartz_multiplier_commutator_le_of_fderiv χ
    (χ.norm_le_seminorm ℝ) hε a b d hd ha hDa hb).2

/-- The cone-filtered quadratic form for operator-norm sums of modulated spatial
multiplications. The off-ball counting term uses the full operator budget M.
The low-ball term uses only the amplitude derivatives and the cutoff moment. -/
theorem norm_sum_inner_filtered_modulations_le {ι κ : Type*}
    (s : Finset ι) (N : ℕ) (hcard : s.card ≤ 4 * N) {r ε : ℝ} (hε : 0 ≤ ε)
    (J : ι → Space → ℝ) (hJ : ∀ i, Measurable (J i)) (hJb : ∀ i ξ, |J i ξ| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Function.support (J i) ∩ B[r]ᶜ))
    (χ : 𝓢(Space, ℂ)) (hone : ∀ ξ ∈ B[r], χ ξ = 1)
    (hzero : ∀ ξ ∉ B[2 * r], χ ξ = 0)
    (w : ι → κ → Space) (hw : ∀ i ∈ s, ∀ k, 3 * r < ‖w i k‖)
    (a : ι → κ → Space → ℂ) (b d : ι → κ → ℝ≥0)
    (ha : ∀ i k, Differentiable ℝ (a i k))
    (hb : ∀ i k x, ‖a i k x‖ ≤ b i k)
    (hsb : ∀ i ∈ s, Summable fun k ↦ (b i k : ℝ))
    (hsd : ∀ i ∈ s, Summable fun k ↦ (d i k : ℝ))
    (hDa : ∀ i ∈ s, ∀ k x, ‖fderiv ℝ (a i k) x‖ ≤ ε ^ (7 / 8 : ℝ) * (d i k : ℝ))
    (U : L²) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ i ∈ s, ‖∑' k, modulatedCoefficientL2 (w i k) (a i k)
      (ha i k).continuous.measurable (hb i k)‖ ≤ M) :
    let W (i : ι) := ∑' k, modulatedCoefficientL2 (w i k) (a i k)
      (ha i k).continuous.measurable (hb i k)
    ‖∑ i ∈ s, ⟪l2FourierCutoff (J i) (hJ i) (hJb i)
      (W i (l2FourierCutoff (J i) (hJ i) (hJb i) U)), U⟫_ℂ‖ ≤
      ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M +
        ∑ i ∈ s, (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
          ε ^ (7 / 8 : ℝ) * ∑' k, (d i k : ℝ)) * ‖U‖ ^ 2 := by
  dsimp only
  let C (i : ι) (k : κ) := mulCoefficientL2CLM (a i k) (ha i k).continuous.measurable (hb i k)
  let E (i : ι) (k : κ) : Op := l2Modulation (w i k)
  let e (i : ι) := (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
    ε ^ (7 / 8 : ℝ) * ∑' k, (d i k : ℝ)
  exact norm_sum_inner_l2FourierCutoff_tsum_modulation_le s N hcard
    Metric.isClosed_closedBall.measurableSet J hJ hJb hdisj A[χ] C E
    (fun i _ k ↦ norm_l2Modulation_le (w i k))
    (commonBall_mul_schwartzCutoff χ hone)
    (fun i hi k ↦ schwartzCutoff_mul_l2Modulation_mul_commonBall_eq_zero χ hzero (hw i hi k))
    (fun i hi ↦ (hsb i hi).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      norm_mulCoefficientL2CLM_le (a i k) (ha i k).continuous.measurable (hb i k))
    U M hM hW e (fun i hi ↦ norm_tsum_schwartzCutoff_commutator_le χ hε
      (a i) (b i) (d i) (hsd i hi) (ha i) (hDa i hi) (hb i))

end NLW

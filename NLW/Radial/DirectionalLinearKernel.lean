module

public import NLW.Radial.JoinedLinearDefsKernelOp
public import NLW.Radial.JoinedHighOrderCloseWeighted
public import NLW.Radial.SmallProductTonelli

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages with smooth kernels in `L²`

Section 5.4, the averages. Let `Φ (p, w)` be a continuous family of maps with parameter `p` in a
compact set `K`. If the integral of `H (Φ (p, w))` over `p ∈ K` and over `w`, in a measure `μ`, is
bounded by the integral of `H` in a measure `ν`, for all nonnegative functions `H` with given
periods, then a smooth function which is bounded at each point by the integral over `p ∈ K` of the
absolute values of other smooth functions at the points `Φ (p, w)` is bounded in `L²` by these
functions. If in addition the derivations lift to the parameters, then all derivatives of an
operator with smooth kernel are bounded in `L²` by the function itself.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)

/-- The square of the `L²` seminorm as an integral. -/
theorem lineKernel_ofReal_sq (f : joinedSmoothAlgebra E) :
    ENNReal.ofReal (joinedWeightedSeminorm hμ f) ^ (2 : ℝ) = ∫⁻ z, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [joinedWeightedSeminorm_apply, Lp.norm_toLp, ENNReal.ofReal_toReal (hμ f).eLpNorm_ne_top]
  exact eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero (hμ f).aestronglyMeasurable

/-- A bound of the `L²` seminorm from the integral of the square. -/
theorem lineKernel_le_of_sq {f : joinedSmoothAlgebra E} {V : ℝ} (hV : 0 ≤ V)
    (h : ∫⁻ z, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal V ^ (2 : ℝ)) :
    joinedWeightedSeminorm hμ f ≤ V := by
  rw [← lineKernel_ofReal_sq hμ, ENNReal.rpow_le_rpow_iff two_pos] at h
  exact (ENNReal.ofReal_le_ofReal_iff hV).1 h

end Norm

/-- The integral of `H (Φ (p, w))` over `p ∈ K` and `w` in the measure `μ` is at most `C₀` times the
integral of `H` in the measure `ν`, for the nonnegative measurable functions `H` whose periods include
the set `T`. -/
@[expose] def LineKernelWindow {E P : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableSpace P]
    (T : Set E) (π : Measure P) (K : Set P) (Φ : P × E → E) (μ ν : Measure E) (C₀ : ℝ) : Prop :=
  ∀ H : E → ℝ≥0∞, Measurable H → (∀ e ∈ T, ∀ z, H (z + e) = H z) →
    ∫⁻ w, ∫⁻ p in K, H (Φ (p, w)) ∂π ∂μ ≤ ENNReal.ofReal C₀ * ∫⁻ z, H z ∂ν

section Bound

variable {E P J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
  [Fintype J] {T : Set E} {π : Measure P} [SFinite π] {K : Set P}
  {Φ : P × E → E} {μ ν : Measure E}

omit [NormedSpace ℝ E] [SFinite π] [SecondCountableTopology E] in
private theorem slice_sq_le {g : E → ℝ≥0∞} (hg : Measurable g) (hΦ : Continuous Φ) (w : E) :
    (∫⁻ p in K, g (Φ (p, w)) ∂π) ^ (2 : ℝ) ≤
      π K * ∫⁻ p in K, g (Φ (p, w)) ^ (2 : ℝ) ∂π := by
  have hm : Measurable fun p => g (Φ (p, w)) :=
    hg.comp (hΦ.comp (continuous_id.prodMk continuous_const)).measurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (π.restrict K) Real.HolderConjugate.two_two
    hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  refine (ENNReal.rpow_le_rpow h zero_le_two).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one, mul_comm]

/-- If the family has the property `LineKernelWindow` with the constant `C₀`, and a smooth function `F`
is bounded at almost every point `w` by `M` times the sum over `j` of the integrals of `|u j (Φ (p, w))|`
over `p ∈ K`, for smooth functions `u j` with the given periods, then the seminorm of `F` in `L²(μ)` is at
most `M √(|J| π(K) C₀)` times the sum of the seminorms of the `u j` in `L²(ν)`. -/
theorem lineKernel_norm_le (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
    (hν : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 ν) {C₀ M : ℝ} (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    (hΦ : Continuous Φ) (hK : π K ≠ ⊤) (hW : LineKernelWindow T π K Φ μ ν C₀)
    {F : joinedSmoothAlgebra E} {u : J → joinedSmoothAlgebra E}
    (hu : ∀ j, ∀ e ∈ T, ∀ z, (u j : E → ℝ) (z + e) = (u j : E → ℝ) z)
    (hF : ∀ᵐ w ∂μ, ‖(F : E → ℝ) w‖ₑ ≤
      ENNReal.ofReal M * ∑ j, ∫⁻ p in K, ‖(u j : E → ℝ) (Φ (p, w))‖ₑ ∂π) :
    joinedWeightedSeminorm hμ F ≤
      M * √(Fintype.card J * (π K).toReal * C₀) * ∑ j, joinedWeightedSeminorm hν (u j) := by
  have hm (j : J) : Measurable fun z => ‖(u j : E → ℝ) z‖ₑ :=
    (joinedSmoothAlgebra_contDiff (u j)).continuous.measurable.eNorm
  have hs (j : J) : 0 ≤ joinedWeightedSeminorm hν (u j) := apply_nonneg _ _
  have hpair (j : J) : Measurable fun w => ∫⁻ p in K, ‖(u j : E → ℝ) (Φ (p, w))‖ₑ ^ (2 : ℝ) ∂π :=
    (((hm j).pow_const _).comp hΦ.measurable).lintegral_prod_left'
  refine lineKernel_le_of_sq hμ (by positivity) ?_
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal M ^ (2 : ℝ) * ((Fintype.card J : ℝ≥0∞) * ∑ j, (π K *
        ∫⁻ p in K, ‖(u j : E → ℝ) (Φ (p, w))‖ₑ ^ (2 : ℝ) ∂π)) ∂μ := by
      refine lintegral_mono_ae (hF.mono fun w hw => ?_)
      refine (ENNReal.rpow_le_rpow hw zero_le_two).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      refine mul_le_mul_right ?_ _
      have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset J)
        (fun j => ∫⁻ p in K, ‖(u j : E → ℝ) (Φ (p, w))‖ₑ ∂π) (p := 2) one_le_two
      rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, Finset.card_univ] at h
      exact h.trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => slice_sq_le (hm j) hΦ w) _)
    _ = ENNReal.ofReal M ^ (2 : ℝ) * ((Fintype.card J : ℝ≥0∞) * ∑ j, (π K *
        ∫⁻ w, ∫⁻ p in K, ‖(u j : E → ℝ) (Φ (p, w))‖ₑ ^ (2 : ℝ) ∂π ∂μ)) := by
      rw [lintegral_const_mul _ ((Finset.measurable_fun_sum _ fun j _ =>
        (hpair j).const_mul _).const_mul _), lintegral_const_mul _ (Finset.measurable_fun_sum _
          fun j _ => (hpair j).const_mul _), lintegral_finsetSum _ fun j _ => (hpair j).const_mul _]
      simp only [lintegral_const_mul _ (hpair _)]
    _ ≤ ENNReal.ofReal M ^ (2 : ℝ) * ((Fintype.card J : ℝ≥0∞) * ∑ j, (π K *
        (ENNReal.ofReal C₀ * ENNReal.ofReal (joinedWeightedSeminorm hν (u j)) ^ (2 : ℝ)))) := by
      refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun j _ =>
        mul_le_mul_right ?_ _) _) _
      rw [lineKernel_ofReal_sq hν]
      exact hW _ ((hm j).pow_const _) fun e he z => by rw [hu j e he z]
    _ ≤ _ := by
      have h₀ : (Fintype.card J : ℝ≥0∞) = ENNReal.ofReal (Fintype.card J) :=
        (ENNReal.ofReal_natCast _).symm
      have h₁ : π K = ENNReal.ofReal (π K).toReal := (ENNReal.ofReal_toReal hK).symm
      have h₂ : ∑ j, joinedWeightedSeminorm hν (u j) ^ 2 ≤ (∑ j, joinedWeightedSeminorm hν (u j)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hs j
      have hr : 0 ≤ (Fintype.card J : ℝ) * (π K).toReal * C₀ := by positivity
      have h₃ (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hx zero_le_two, Real.rpow_two]
      rw [h₀, h₁]
      simp only [h₃ _ hM, h₃ _ (hs _)]
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      simp only [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg M),
        h₃ _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hr, ← Finset.mul_sum, ← Finset.mul_sum]
      have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg M) hr)
      refine le_trans (le_of_eq ?_) h₄
      ring

end Bound

section Smoothing

variable {E P I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [Fintype I] {T : Set E}
  {π : Measure P} [π.IsAddHaarMeasure] {K : Set P} {Φ : P × E → E} {μ ν : Measure E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [π.IsAddHaarMeasure] in
/-- An operator with a smooth kernel is bounded at the points of a compact set by the integral of the
absolute value of the function over the family. -/
theorem lineKernel_enorm_le (hΦ : ContDiff ℝ ∞ Φ) [IsFiniteMeasureOnCompacts π] (hK : IsCompact K)
    {m : P × E → ℝ} (hm : ContDiff ℝ ∞ m) {M : ℝ} {Q : Set E} (hM : ∀ p ∈ K, ∀ w ∈ Q, |m (p, w)| ≤ M)
    (u : joinedSmoothAlgebra E) {w : E} (hw : w ∈ Q) :
    ‖(joinedLinearKernelOp π hΦ hK hm u : E → ℝ) w‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ p in K, ‖(u : E → ℝ) (Φ (p, w))‖ₑ ∂π := by
  rw [joinedLinearKernelOp_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' hK.measurableSet fun p hp => ?_)
  rw [eNorm_mul]
  refine mul_le_mul_left ?_ _
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hM p hp w hw)

/-- Section 5.4, the averages in `L²`: if the derivations `D i` lift to the parameters of the family
and the family has the property `LineKernelWindow`, then all derivatives of order at most `k` of an
operator with a smooth kernel, supported in the compact set `K` of parameters, are bounded in
`L²(μ)` by the function in `L²(ν)`. The measure `μ` is carried by a compact set, and the function
has the periods `T`. -/
theorem exists_lineKernel_jet_le (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
    (hν : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 ν) {Q : Set E} (hQ : IsCompact Q)
    (hμQ : ∀ᵐ w ∂μ, w ∈ Q) (hΦ : ContDiff ℝ ∞ Φ) (hK : IsCompact K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hW : LineKernelWindow T π K Φ μ ν C₀)
    {D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : ∀ i, JoinedLinearLift Φ (D i)) (k : ℕ) {m : P × E → ℝ} (hm : ContDiff ℝ ∞ m)
    (hmK : ∀ p ∉ K, ∀ w, m (p, w) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : joinedSmoothAlgebra E, (∀ e ∈ T, ∀ z, (u : E → ℝ) (z + e) = (u : E → ℝ) z) →
      smallJet (joinedWeightedSeminorm hμ) D k (joinedLinearKernelOp π hΦ hK hm u) ≤
        C * joinedWeightedSeminorm hν u := by
  have hzero {m : P × E → ℝ} (hm : ContDiff ℝ ∞ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : joinedSmoothAlgebra E,
      (∀ e ∈ T, ∀ z, (u : E → ℝ) (z + e) = (u : E → ℝ) z) →
        joinedWeightedSeminorm hμ (joinedLinearKernelOp π hΦ hK hm u) ≤
          C * joinedWeightedSeminorm hν u := by
    obtain ⟨M, hM⟩ := (hK.prod hQ).exists_bound_of_continuousOn hm.continuous.continuousOn
    refine ⟨max M 0 * √(Fintype.card Unit * (π K).toReal * C₀), by positivity, fun u hu => ?_⟩
    have h := lineKernel_norm_le (J := Unit) (T := T) hμ hν hC₀ (le_max_right M 0) hΦ.continuous
      hK.measure_lt_top.ne hW (F := joinedLinearKernelOp π hΦ hK hm u) (u := fun _ => u) (fun _ => hu)
      (hμQ.mono fun w hw => by
        rw [Finset.univ_unique, Finset.sum_singleton]
        exact lineKernel_enorm_le hΦ hK hm (Q := Q) (fun p hp w hw =>
          (hM (p, w) ⟨hp, hw⟩).trans (le_max_left _ _)) u hw)
    rwa [Finset.univ_unique, Finset.sum_singleton] at h
  induction k generalizing m with
  | zero => exact hzero hm
  | succ k ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := hzero hm
    choose m' hm' hmK' hD' using fun i => (hD i).exists_kernel (μ := π) hΦ hK hm hmK
    choose C hC h using fun i => ih (hm' i) (hmK' i)
    refine ⟨C₁ + ∑ i, C i, add_nonneg hC₁ (sum_nonneg fun i _ => hC i), fun u hu => ?_⟩
    rw [add_mul, sum_mul]
    refine add_le_add (h₁ u hu) (sum_le_sum fun i _ => ?_)
    rw [hD']
    exact h i u hu

end Smoothing

end NLW

module

public import NLW.Acoustic.ShiftedNormalRegularity
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Quantitative Sobolev embedding for the five-dimensional seed chart

On a finite-dimensional real inner product space `E` of dimension at most five,
a tempered distribution whose Bessel potential of order `m + 3` lies in `L²`
with norm at most `M` has the Fourier transform of its `m`-th Bessel potential
in `L¹` with norm bounded by `seedSobolevEmbeddingL1Const E * M`, where the
constant depends only on `E`.

We also record the weighted `L¹` moment bounds through order `m`, the uniform
(`C⁰`) bound on the inverse Fourier transform representative, and the
specialization to `m = 48` on `E = EuclideanSpace ℝ (Fin 5)` reusing
`exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev` from
`NLW.Acoustic.ShiftedNormalRegularity`.
-/

public section

open Filter MeasureTheory FourierTransform TemperedDistribution Set
open scoped SchwartzMap ContDiff ENNReal Real Topology

namespace NLW

section QuantitativeEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The `L²`-based Sobolev embedding constant in dimension at most five for
three spare Bessel derivatives. -/
noncomputable def seedSobolevEmbeddingL1Const (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  Real.sqrt (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-3 : ℝ))

/-- The uniform `C^m` embedding constant from `H^{m+3}` in dimension at most
five. -/
noncomputable def seedSobolevEmbeddingConst (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) : ℝ :=
  max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E

theorem seedSobolevEmbeddingL1Const_nonneg :
    0 ≤ seedSobolevEmbeddingL1Const E :=
  Real.sqrt_nonneg _

theorem seedSobolevEmbeddingConst_nonneg (m : ℕ) :
    0 ≤ seedSobolevEmbeddingConst E m :=
  mul_nonneg (le_trans zero_le_one (le_max_left _ _)) seedSobolevEmbeddingL1Const_nonneg

private theorem norm_lpSMul_weight_three_le (hd : Module.finrank ℝ E ≤ 5)
    (w : Lp ℂ 2 (volume : Measure E))
    (ha2 : MemLp (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) 2 (volume : Measure E)) :
    ‖(ha2.toLp _ • w : Lp ℂ 1 (volume : Measure E))‖ ≤
      seedSobolevEmbeddingL1Const E * ‖w‖ := by
  let r : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)
  have hnorm_a (x : E) : ‖(((1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)‖ = r x := by
    dsimp only [r]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsq_a (x : E) : r x ^ (2 : ℝ) = (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hCS : (∫ x : E, r x * ‖w x‖) ≤
      (∫ x : E, r x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫ x : E, ‖w x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hr : MemLp r (ENNReal.ofReal 2) volume := by
      have h := ha2.norm
      rw [show (fun x : E ↦ ‖(((1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)‖) = r from
        funext hnorm_a] at h
      simpa only [ENNReal.ofReal_ofNat] using h
    have hw : MemLp (fun x ↦ ‖w x‖) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp w).norm
    exact integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ by dsimp [r]; positivity) (ae_of_all _ fun x ↦ norm_nonneg _) hr hw
  have hL1 : ‖(ha2.toLp _ • w : Lp ℂ 1 (volume : Measure E))‖ = ∫ x : E, r x * ‖w x‖ := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (ha2.toLp _) w, ha2.coeFn_toLp] with x hx hx'
    rw [hx]
    change ‖((ha2.toLp _) x : ℂ) * w x‖ = _
    rw [hx', norm_mul, hnorm_a]
  have hR : (∫ x : E, r x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = seedSobolevEmbeddingL1Const E := by
    simp only [seedSobolevEmbeddingL1Const, hsq_a, Real.sqrt_eq_rpow]
  have hL2 : (∫ x : E, ‖w x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖w‖ := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable w)]
    simp only [ENNReal.toReal_ofNat, one_div]
  have _ : Module.finrank ℝ E ≤ 5 := hd
  rw [hL1]
  exact hCS.trans_eq (by rw [hR, hL2])

/-- **Quantitative Sobolev `L¹` Fourier bound** (Section 6.1 and Theorem 3(i)). In ambient dimension
at most five, the Fourier transform of the `m`-th Bessel potential of an `H^{m+3}` tempered
distribution is represented by an `L¹` function whose norm is bounded by
`seedSobolevEmbeddingL1Const E * M`. -/
theorem exists_fourier_bessel_L1_norm_le
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {u : 𝓢'(E, ℂ)}
    {w : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hbessel : besselPotential E ℂ ((m : ℝ) + 3) u = (w : 𝓢'(E, ℂ)))
    (hw : ‖w‖ ≤ M) :
    ∃ v : Lp ℂ 1 (volume : Measure E),
      𝓕 (besselPotential E ℂ m u) = (v : 𝓢'(E, ℂ)) ∧
      ‖v‖ ≤ seedSobolevEmbeddingL1Const E * M := by
  let a₃ : E → ℂ := fun x ↦ (((1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)
  have ha₃_temp : a₃.HasTemperateGrowth := by dsimp [a₃]; fun_prop
  have hs : (Module.finrank ℝ E : ℝ) < 2 * 3 := by
    exact_mod_cast (show Module.finrank ℝ E < 6 by omega)
  have hreal₃ : MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) 2 := by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
      (by fun_prop :
        (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)).HasTemperateGrowth).1.continuous.aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by simp) (by simp) hmeas]
    suffices h : ∫⁻ x : E, ENNReal.ofReal ‖(1 + ‖x‖ ^ 2) ^ (-(3 : ℝ))‖ < ⊤ by
      have h' : ∫⁻ x : E, ‖(1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)‖ₑ ^ (2 : ℝ) < ⊤ := by
        simp_rw [ofReal_norm] at h
        refine (lintegral_congr fun x ↦ ?_).trans_lt h
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← eNorm_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        exact congrArg (fun t : ℝ ↦ ‖(1 + ‖x‖ ^ 2) ^ t‖ₑ) (by norm_num)
      simpa only [ENNReal.toReal_ofNat] using h'
    apply ((integrable_rpow_neg_one_add_norm_sq hs).congr _).lintegral_lt_top
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
    congr 1
    ring
  have ha₃ : MemLp a₃ 2 (volume : Measure E) := hreal₃.ofReal
  refine ⟨ha₃.toLp a₃ • 𝓕 w, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_smul_eq ha₃_temp,
      ← Lp.fourier_toTemperedDistribution_eq, ← hbessel,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      smulLeftCLM_smulLeftCLM_apply (by fun_prop) ha₃_temp]
    congr 2
    funext x
    simp only [Pi.mul_apply, a₃]
    norm_cast
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    norm_num
    ring
  · have h1 := norm_lpSMul_weight_three_le hd (𝓕 w) ha₃
    rw [Lp.norm_fourier_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hw seedSobolevEmbeddingL1Const_nonneg)

/-- Weighted `L¹` moment bound: for `k ≤ m`, the `k`-th moment of
`x ↦ (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) • v x` is integrable with integral at most
`‖v‖`. -/
theorem integrable_and_integral_moment_of_weightedL1 {m k : ℕ} (hk : k ≤ m)
    (v : Lp ℂ 1 (volume : Measure E)) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * ‖((1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v x‖) ∧
      (∫ x : E, ‖x‖ ^ k * ‖((1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v x‖) ≤ ‖v‖ := by
  have hm (x : E) : ‖x‖ ^ k ≤ (1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2) := by
    have h : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have h1 : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ‖x‖]
    calc
      ‖x‖ ^ k ≤ Real.sqrt (1 + ‖x‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) h _
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) ^ m := pow_le_pow_right₀ h1 hk
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity))
  have hpw (x : E) : ‖x‖ ^ k * ‖((1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v x‖ ≤ ‖v x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    calc
      _ ≤ ((1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2) *
          (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)) * ‖v x‖ := by gcongr; exact hm x
      _ = _ := by
        rw [← Real.rpow_add (by positivity),
          show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hv_int : Integrable (fun x : E ↦ ‖v x‖) :=
    (memLp_one_iff_integrable.mp (Lp.memLp v)).norm
  have h_int : Integrable (fun x : E ↦ ‖x‖ ^ k * ‖((1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v x‖) :=
    hv_int.mono
      ((continuous_norm.pow k).aestronglyMeasurable.mul
        (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).norm)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
          Real.norm_of_nonneg (norm_nonneg _)]
        exact hpw x)
  have hL1 : ∫ x : E, ‖v x‖ = ‖v‖ := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable v)]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  exact ⟨h_int, (integral_mono h_int hv_int hpw).trans_eq hL1⟩

/-- Uniform (`L∞`) bound on the inverse Fourier transform of the damped
weighted `L¹` function associated with an `H^{m+3}` tempered distribution. -/
theorem norm_fourierInv_weightedL1_le (m : ℕ) (v : Lp ℂ 1 (volume : Measure E)) (x : E) :
    ‖𝓕⁻ (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y) x‖ ≤ ‖v‖ := by
  let g : E → ℂ := fun y ↦ ((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y
  have h0 := (integrable_and_integral_moment_of_weightedL1 (m := m) (k := 0) (Nat.zero_le m) v).2
  simp only [pow_zero, one_mul] at h0
  rw [Real.fourierInv_eq_fourier_neg g]
  change ‖∫ y : E, Real.fourierChar (-inner ℝ y (-x)) • g y‖ ≤ ‖v‖
  calc
    ‖∫ y : E, Real.fourierChar (-inner ℝ y (-x)) • g y‖
        ≤ ∫ y : E, ‖Real.fourierChar (-inner ℝ y (-x)) • g y‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ y : E, ‖g y‖ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          change ‖((Real.fourierChar (-inner ℝ y (-x)) : Circle) : ℂ) * g y‖ = ‖g y‖
          rw [norm_mul, Circle.norm_coe, one_mul]
    _ ≤ ‖v‖ := h0

/-- **Sobolev `C^m` representative on a concentric ball** (Section 6.1 and Theorem 3(i)). Reuses
`exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev` from
`NLW.Acoustic.ShiftedNormalRegularity` to produce a `C^m` representative on `Metric.ball c r₁`
whenever a real function agrees almost everywhere on `Metric.ball c r₁` with a localized `L²`
function whose `(m + 3)`-order Bessel potential lies in `L²`. -/
theorem exists_contDiffOn_ae_eq_of_ball_sobolev
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {c : E} {r₁ : ℝ} {u : E → ℝ}
    {v w : Lp ℂ 2 (volume : Measure E)}
    (huv : v =ᵐ[volume.restrict (Metric.ball c r₁)] (fun y ↦ (u y : ℂ)))
    (hbessel : besselPotential E ℂ ((m : ℝ) + 3) (v : 𝓢'(E, ℂ)) = (w : 𝓢'(E, ℂ))) :
    ∃ f : E → ℝ, ContDiffOn ℝ m f (Metric.ball c r₁) ∧
      f =ᵐ[volume.restrict (Metric.ball c r₁)] u := by
  have hmem : MemSobolev ((m : ℝ) + 3) 2 (v : 𝓢'(E, ℂ)) := ⟨w, hbessel⟩
  exact exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev hd u
    (fun x hx ↦ ⟨Metric.ball c r₁, v, Metric.isOpen_ball, hx, Subset.rfl, huv, hmem⟩)

/-- Specialization of `exists_contDiffOn_ae_eq_of_ball_sobolev` to order
`m = 48` on the five-dimensional Euclidean chart (two angles and three space
variables). -/
theorem exists_contDiffOn_ae_eq_of_ball_sobolev_48
    {c : EuclideanSpace ℝ (Fin 5)} {r₁ : ℝ} {u : EuclideanSpace ℝ (Fin 5) → ℝ}
    {v w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 5)))}
    (huv : v =ᵐ[volume.restrict (Metric.ball c r₁)] (fun y ↦ (u y : ℂ)))
    (hbessel : besselPotential (EuclideanSpace ℝ (Fin 5)) ℂ ((48 : ℝ) + 3) (v : 𝓢'(_, ℂ)) =
      (w : 𝓢'(_, ℂ))) :
    ∃ f : EuclideanSpace ℝ (Fin 5) → ℝ,
      ContDiffOn ℝ 48 f (Metric.ball c r₁) ∧
      f =ᵐ[volume.restrict (Metric.ball c r₁)] u := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) ≤ 5 := by simp
  exact exists_contDiffOn_ae_eq_of_ball_sobolev (m := 48) hd huv hbessel

end QuantitativeEmbedding

end NLW

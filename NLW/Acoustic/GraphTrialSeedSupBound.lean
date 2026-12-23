module

public import NLW.Acoustic.GraphTrialSeedEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Uniform derivative bounds and ball-to-Bessel cutoff estimates for the seed chart

This module completes the quantitative Sobolev embedding chain from
`NLW.Acoustic.GraphTrialSeedEmbedding` on a finite-dimensional real inner
product space `E` of dimension at most five:

1. **Moment-integral bound on iterated derivatives**: for `k ≤ m`, the `k`-th
   Fréchet derivative of the inverse Fourier transform of the damped weighted
   `L¹` representative is uniformly bounded by `(2 * Real.pi) ^ k` times the
   `k`-th moment integral from `integrable_and_integral_moment_of_weightedL1`.
2. **Weak-derivative `L²` to Bessel `H^N` norm bound**: via Plancherel and the
   elementary power-sum inequality, `L²` bounds `M` on `u` and its pure `N`-th
   directional derivatives along an orthonormal basis yield a global `L²` bound
   on `besselPotential E ℂ N u`.
3. **Cutoff and Leibniz estimate on concentric balls**: multiplying a `C^{m+3}`
   function on `Metric.ball c r₂` by a smooth compactly supported cutoff `χ`
   equal to `1` on `Metric.ball c r₁` yields global `L²` bounds through order
   `m + 3`, hence a global `H^{m+3}` Bessel norm bound, hence uniform `sup`
   bounds `C * M` for all iterated derivatives of order at most `m` on
   `Metric.ball c r₁`.

The main theorem is specialized to `m = 48` (using `L²` bounds up to order `51`)
on `EuclideanSpace ℝ (Fin 5)`.
-/

public section

open Filter MeasureTheory FourierTransform TemperedDistribution Set LineDeriv
open scoped SchwartzMap ContDiff ENNReal Real Topology LineDeriv

namespace NLW

section QuantitativeSupBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Iterated weak directional derivative of order `k` along `d : E`. -/
noncomputable def lineDerivIter (d : E) : ℕ → 𝓢'(E, ℂ) → 𝓢'(E, ℂ)
  | 0, T => T
  | k + 1, T => ∂_{d} (lineDerivIter d k T)

/-- Constant controlling the `H^N` Bessel `L²` norm in terms of `L²` bounds on
a distribution and its pure `N`-th orthonormal basis derivatives. -/
noncomputable def seedBesselOfWeakL2Const (κ : Type*) [Fintype κ] (N : ℕ) : ℝ :=
  Real.sqrt ((Fintype.card κ + 1 : ℝ) ^ N *
    (1 + (Fintype.card κ : ℝ) * ((2 * Real.pi) ^ N)⁻¹ ^ 2))

theorem seedBesselOfWeakL2Const_nonneg (κ : Type*) [Fintype κ] (N : ℕ) :
    0 ≤ seedBesselOfWeakL2Const κ N :=
  Real.sqrt_nonneg _

/-- Uniform bound on the `k`-th Fréchet derivative (`k ≤ m`) of the inverse
Fourier transform of the damped weighted `L¹` function by `(2π)^k` times its
`k`-th moment integral. -/
theorem norm_iteratedFDeriv_fourierInv_weightedL1_le {m k : ℕ} (hk : k ≤ m)
    (v : Lp ℂ 1 (volume : Measure E)) (x : E) :
    ‖iteratedFDeriv ℝ k
        (𝓕⁻ (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y)) x‖ ≤
      (2 * Real.pi) ^ k *
        ∫ y : E, ‖y‖ ^ k * ‖((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y‖ := by
  let g : E → ℂ := fun y ↦ ((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y
  have hmom (n : ℕ) (hn : n ≤ (m : ℕ∞)) : Integrable (fun y : E ↦ ‖y‖ ^ n * ‖g y‖) :=
    (integrable_and_integral_moment_of_weightedL1 (by exact_mod_cast hn) v).1
  have hw : Continuous (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2)) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y ↦
      Or.inl (show 1 + ‖y‖ ^ 2 ≠ 0 by positivity))
  have hg_meas : AEStronglyMeasurable g :=
    hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
  have hinv : 𝓕⁻ g = fun y ↦ 𝓕 g (-y) := funext (Real.fourierInv_eq_fourier_neg g)
  have hneg : ‖iteratedFDeriv ℝ k (fun y ↦ 𝓕 g (-y)) x‖ ≤
      ‖iteratedFDeriv ℝ k (𝓕 g) (-x)‖ := by
    let negMap : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    have hcomp : (fun y : E ↦ 𝓕 g (-y)) = (𝓕 g) ∘ negMap := rfl
    rw [hcomp,
      negMap.iteratedFDeriv_comp_right (Real.contDiff_fourier hmom) x (by exact_mod_cast hk)]
    calc
      ‖(iteratedFDeriv ℝ k (𝓕 g) (negMap x)).compContinuousLinearMap (fun _ ↦ negMap)‖
          ≤ ‖iteratedFDeriv ℝ k (𝓕 g) (negMap x)‖ * ∏ _ : Fin k, ‖negMap‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ k (𝓕 g) (-x)‖ * ∏ _ : Fin k, (1 : ℝ) := by
            gcongr
            · exact le_of_eq (by simp [negMap])
            · dsimp [negMap]
              rw [norm_neg]
              exact ContinuousLinearMap.norm_id_le
      _ = ‖iteratedFDeriv ℝ k (𝓕 g) (-x)‖ := by simp
  rw [hinv]
  refine hneg.trans ?_
  rw [Real.iteratedFDeriv_fourier hmom hg_meas (by exact_mod_cast hk)]
  calc
    ‖𝓕 (fun y ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) g y k) (-x)‖
        ≤ ∫ y : E, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) g y k‖ :=
          Real.norm_fourier_le_integral_norm _ (-x)
    _ ≤ ∫ y : E, (2 * Real.pi) ^ k * (‖y‖ ^ k * ‖g y‖) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
            ((hmom k (by exact_mod_cast hk)).const_mul _)
          filter_upwards with y
          have h1 := VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ (E := E)) g y k
          have h2 : ‖innerSL (E := E) ℝ‖ ≤ 1 := norm_innerSL_le ℝ
          have hbase : 2 * Real.pi * ‖innerSL (E := E) ℝ‖ ≤ 2 * Real.pi :=
            mul_le_of_le_one_right (by positivity) h2
          calc
            ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) g y k‖
                ≤ (2 * Real.pi * ‖innerSL (E := E) ℝ‖) ^ k * ‖y‖ ^ k * ‖g y‖ := h1
            _ ≤ (2 * Real.pi) ^ k * ‖y‖ ^ k * ‖g y‖ := by gcongr
            _ = (2 * Real.pi) ^ k * (‖y‖ ^ k * ‖g y‖) := by ring
    _ = (2 * Real.pi) ^ k * ∫ y : E, ‖y‖ ^ k * ‖g y‖ := integral_const_mul _ _

/-- Uniform bound on the `k`-th Fréchet derivative (`k ≤ m`) of the inverse
Fourier transform of the damped weighted `L¹` function by
`max 1 ((2π)^m) * ‖v‖`. -/
theorem norm_iteratedFDeriv_fourierInv_weightedL1_le_norm {m k : ℕ} (hk : k ≤ m)
    (v : Lp ℂ 1 (volume : Measure E)) (x : E) :
    ‖iteratedFDeriv ℝ k
        (𝓕⁻ (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v y)) x‖ ≤
      max 1 ((2 * Real.pi) ^ m) * ‖v‖ := by
  have h1 := norm_iteratedFDeriv_fourierInv_weightedL1_le hk v x
  have h2 := (integrable_and_integral_moment_of_weightedL1 hk v).2
  have hpow : (2 * Real.pi) ^ k ≤ max 1 ((2 * Real.pi) ^ m) :=
    (pow_le_pow_right₀ (by linarith [Real.one_le_pi_div_two]) hk).trans (le_max_right _ _)
  calc
    _ ≤ (2 * Real.pi) ^ k * ‖v‖ := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ max 1 ((2 * Real.pi) ^ m) * ‖v‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg v)

/-- **Quantitative `C^m` Sobolev embedding** (Section 6.1 and Theorem 3(i)). In ambient dimension at
most five, an `H^{m+3}` Bessel norm bound `M` produces a `C^m` representative whose iterated Fréchet
derivatives through order `m` are uniformly bounded by `max 1 ((2 * Real.pi) ^ m) *
seedSobolevEmbeddingL1Const E * M`. -/
theorem exists_contDiff_iteratedFDeriv_norm_le_of_besselPotential
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {u : 𝓢'(E, ℂ)}
    {w : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hbessel : besselPotential E ℂ ((m : ℝ) + 3) u = (w : 𝓢'(E, ℂ)))
    (hw : ‖w‖ ≤ M) :
    ∃ f : E → ℂ, ContDiff ℝ m f ∧
      (∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x * f x) ∧
      (∀ k ≤ m, ∀ x : E,
        ‖iteratedFDeriv ℝ k f x‖ ≤
          max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E * M) := by
  obtain ⟨v, hv, hv_norm⟩ := exists_fourier_bessel_L1_norm_le hd hbessel hw
  let a : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)
  have hag : (fun x ↦ (a x : ℂ)).HasTemperateGrowth := by dsimp [a]; fun_prop
  have ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume : Measure E) := by
    refine memLp_top_of_bound hag.1.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + ‖x‖ ^ 2 by linarith [sq_nonneg ‖x‖])
      (show -(m : ℝ) / 2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hFourier : 𝓕 u = ((ha.toLp _ • v : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_smul_eq hag, ← hv,
      ← fourier_besselPotential_eq_smulLeftCLM_fourier_apply (-(m : ℝ)),
      besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  let g : E → ℂ := fun x ↦ a x • v x
  let f : E → ℂ := 𝓕⁻ g
  have hg : (ha.toLp _ • v : Lp ℂ 1 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (ha.toLp _) v, ha.coeFn_toLp] with x hx hx'
    rw [hx]
    change (ha.toLp _) x * v x = a x • v x
    rw [hx', Complex.real_smul]
  have hgI : Integrable g := (memLp_one_iff_integrable.mp (Lp.memLp _)).congr hg
  have hcd : ContDiff ℝ (m : ℕ∞) (𝓕 g) :=
    Real.contDiff_fourier (fun k hk ↦
      (integrable_and_integral_moment_of_weightedL1 (by exact_mod_cast hk) v).1)
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [f, show 𝓕⁻ g = fun x ↦ 𝓕 g (-x) from funext (Real.fourierInv_eq_fourier_neg g)]
    exact hcd.comp contDiff_id.neg
  · intro φ
    have he := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕⁻ T φ) hFourier
    simp only [fourierInv_fourier_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul] at he
    rw [he]
    let L := (-innerSL ℝ (E := E)).toLinearMap₁₂
    have hc : Continuous (fun p : E × E ↦ L p.1 p.2) := by
      change Continuous (fun p : E × E ↦ -inner ℝ p.1 p.2)
      exact continuous_inner.neg
    have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (e := Real.fourierChar) (L := L) (ContinuousLinearMap.mul ℂ ℂ)
      Real.continuous_fourierChar hc (φ.integrable (μ := volume)) hgI
    have hsym : L.flip = L := by
      ext x y
      exact congrArg Neg.neg (real_inner_comm x y)
    rw [hsym] at hflip
    calc
      _ = ∫ x, (𝓕⁻ (φ : E → ℂ)) x * g x := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx, SchwartzMap.fourierInv_coe]
      _ = _ := hflip
  · intro k hk x
    calc
      ‖iteratedFDeriv ℝ k f x‖ ≤ max 1 ((2 * Real.pi) ^ m) * ‖v‖ :=
        norm_iteratedFDeriv_fourierInv_weightedL1_le_norm hk v x
      _ ≤ max 1 ((2 * Real.pi) ^ m) * (seedSobolevEmbeddingL1Const E * M) :=
        mul_le_mul_of_nonneg_left hv_norm (le_trans zero_le_one (le_max_left _ _))
      _ = max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E * M := by ring

/-- Almost-everywhere version of
`exists_contDiff_iteratedFDeriv_norm_le_of_besselPotential` for an `L²` class. -/
theorem exists_contDiff_ae_eq_iteratedFDeriv_norm_le_of_besselPotential
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {v₀ w : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hbessel : besselPotential E ℂ ((m : ℝ) + 3) (v₀ : 𝓢'(E, ℂ)) = (w : 𝓢'(E, ℂ)))
    (hw : ‖w‖ ≤ M) :
    ∃ f : E → ℂ, ContDiff ℝ m f ∧ f =ᵐ[volume] v₀ ∧
      (∀ k ≤ m, ∀ x : E,
        ‖iteratedFDeriv ℝ k f x‖ ≤
          max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E * M) := by
  obtain ⟨f, hf, hp, hbd⟩ :=
    exists_contDiff_iteratedFDeriv_norm_le_of_besselPotential hd hbessel hw
  refine ⟨f, hf, ae_eq_of_integral_contDiff_smul_eq hf.continuous.locallyIntegrable
    ((Lp.memLp v₀).locallyIntegrable (by simp)) ?_, hbd⟩
  intro g hg hgc
  let φ : 𝓢(E, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have h := hp φ
  rw [Lp.toTemperedDistribution_apply] at h
  simp only [Complex.real_smul]
  exact h.symm

private lemma sum_pow_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (N : ℕ) :
    (∑ i ∈ s, a i) ^ N ≤ (s.card : ℝ) ^ N * ∑ i ∈ s, a i ^ N := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image a hs
  have hsum : ∑ i ∈ s, a i ≤ (s.card : ℝ) * a i₀ := by
    calc
      ∑ i ∈ s, a i ≤ ∑ _i ∈ s, a i₀ := Finset.sum_le_sum hmax
      _ = (s.card : ℝ) * a i₀ := by simp
  have hpow : (∑ i ∈ s, a i) ^ N ≤ ((s.card : ℝ) * a i₀) ^ N :=
    pow_le_pow_left₀ (Finset.sum_nonneg ha) hsum N
  calc
    (∑ i ∈ s, a i) ^ N ≤ (s.card : ℝ) ^ N * a i₀ ^ N := by rwa [mul_pow] at hpow
    _ ≤ (s.card : ℝ) ^ N * ∑ i ∈ s, a i ^ N := by
      gcongr
      exact Finset.single_le_sum (fun i hi ↦ pow_nonneg (ha i hi) N) hi₀

private lemma fourier_lineDerivIter (d : E) (k : ℕ) (T : 𝓢'(E, ℂ)) :
    𝓕 (lineDerivIter d k T) =
      (2 * Real.pi * Complex.I) ^ k •
        smulLeftCLM ℂ (fun ξ : E ↦ (inner ℝ ξ d : ℂ) ^ k) (𝓕 T) := by
  induction k with
  | zero => simp [lineDerivIter, smulLeftCLM_const]
  | succ k ih =>
    have h1 : (fun ξ : E ↦ (inner ℝ ξ d : ℂ)).HasTemperateGrowth := by fun_prop
    have hk : (fun ξ : E ↦ (inner ℝ ξ d : ℂ) ^ k).HasTemperateGrowth := by fun_prop
    have hmul : ((fun ξ : E ↦ (inner ℝ ξ d : ℂ) ^ k) * (fun ξ : E ↦ (inner ℝ ξ d : ℂ))) =
        (fun ξ : E ↦ (inner ℝ ξ d : ℂ) ^ (k + 1)) := by
      funext ξ
      simp [Pi.mul_apply, pow_succ]
    rw [lineDerivIter, fourier_lineDerivOp_eq, ih, map_smul, smul_smul,
      smulLeftCLM_smulLeftCLM_apply hk h1, hmul, pow_succ, mul_comm]

private lemma lp2_norm_sq_eq_integral (z : Lp ℂ 2 (volume : Measure E)) :
    ‖z‖ ^ 2 = ∫ x : E, ‖z x‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable z)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun x ↦ by positivity)]
  norm_num

/-- Quantitative global Bessel `H^N` norm bound from `L²` bounds on `u` and its
pure `N`-th directional derivatives along an orthonormal basis `e`. -/
theorem exists_besselPotential_norm_le_of_lineDerivIter_L2 {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ E) (N : ℕ)
    {u : Lp ℂ 2 (volume : Measure E)} {g : κ → Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hM : 0 ≤ M)
    (hderiv : ∀ j : κ, lineDerivIter (e j) N (u : 𝓢'(E, ℂ)) = (g j : 𝓢'(E, ℂ)))
    (hu : ‖u‖ ≤ M) (hg : ∀ j : κ, ‖g j‖ ≤ M) :
    ∃ w : Lp ℂ 2 (volume : Measure E),
      besselPotential E ℂ (N : ℝ) (u : 𝓢'(E, ℂ)) = (w : 𝓢'(E, ℂ)) ∧
      ‖w‖ ≤ seedBesselOfWeakL2Const κ N * M := by
  let uhat : Lp ℂ 2 (volume : Measure E) := 𝓕 u
  let ghat : κ → Lp ℂ 2 (volume : Measure E) := fun j ↦ 𝓕 (g j)
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hae_j (j : κ) :
      (fun ξ : E ↦ (inner ℝ ξ (e j)) ^ (2 * N) * ‖uhat ξ‖ ^ 2) =ᵐ[volume]
        (fun ξ : E ↦ ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖ghat j ξ‖ ^ 2) := by
    let q : E → ℂ := fun ξ ↦ (2 * Real.pi * Complex.I) ^ N * (inner ℝ ξ (e j) : ℂ) ^ N
    have hq_temp : q.HasTemperateGrowth := by dsimp [q]; fun_prop
    have hT : smulLeftCLM ℂ q (uhat : 𝓢'(E, ℂ)) = (ghat j : 𝓢'(E, ℂ)) := by
      have hf := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕 T) (hderiv j)
      rw [fourier_lineDerivIter, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq] at hf
      rw [← hf]
      ext φ
      simp only [smulLeftCLM_apply_apply, smul_apply, smul_eq_mul]
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext ξ
      simp only [SchwartzMap.smulLeftCLM_apply_apply hq_temp, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
          (fun ξ : E ↦ (inner ℝ ξ (e j) : ℂ) ^ N).HasTemperateGrowth), q, smul_eq_mul]
      ring
    have hloc1 : LocallyIntegrable (fun ξ : E ↦ q ξ * uhat ξ) volume := by
      intro x
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
        hq_temp.1.continuous.continuousOn
      have hint_u : IntegrableOn (fun ξ : E ↦ ‖uhat ξ‖) (Metric.closedBall x 1) volume :=
        (((Lp.memLp uhat).restrict (Metric.closedBall x 1)).integrable (by norm_num)).norm
      have hint : IntegrableOn (fun ξ : E ↦ q ξ * uhat ξ) (Metric.closedBall x 1) volume :=
        (hint_u.const_mul C).mono'
          (hq_temp.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable uhat).restrict)
          (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _))
      exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, hint⟩
    have hq_ae : (fun ξ : E ↦ q ξ * uhat ξ) =ᵐ[volume] ghat j := by
      refine ae_eq_of_integral_contDiff_smul_eq hloc1
        ((Lp.memLp (ghat j)).locallyIntegrable (by simp)) ?_
      intro φ hφ hφc
      let ψ : 𝓢(E, ℂ) := (hφc.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ)
      have he := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) hT
      simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hq_temp] at he
      simp only [Complex.real_smul]
      have hL : ∫ ξ : E, (φ ξ : ℂ) * (q ξ * uhat ξ) = ∫ ξ : E, q ξ * ψ ξ * uhat ξ :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ by
          change (φ ξ : ℂ) * (q ξ * uhat ξ) = q ξ * (φ ξ : ℂ) * uhat ξ
          ring)
      have hR : ∫ ξ : E, (φ ξ : ℂ) * ghat j ξ = ∫ ξ : E, ψ ξ * ghat j ξ := rfl
      rw [hL, hR]
      exact he
    filter_upwards [hq_ae] with ξ hξ
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hξ
    have hq_norm : ‖q ξ‖ = (2 * Real.pi) ^ N * |inner ℝ ξ (e j)| ^ N := by
      dsimp [q]
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hq_norm, mul_pow, mul_pow] at hnorm
    have hpow_ne : ((2 * Real.pi) ^ N) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero N hpi_ne)
    have habs : (|inner ℝ ξ (e j)| ^ N) ^ 2 = inner ℝ ξ (e j) ^ (2 * N) := by
      rw [← pow_mul, mul_comm N 2, pow_mul, sq_abs, ← pow_mul]
    rw [habs] at hnorm
    rw [inv_pow]
    field_simp [hpow_ne]
    linarith [hnorm]
  let b : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2)
  have hb_temp : (fun ξ : E ↦ (b ξ : ℂ)).HasTemperateGrowth := by dsimp [b]; fun_prop
  have hb_pw (ξ : E) :
      ‖((b ξ : ℝ) : ℂ) * uhat ξ‖ ^ 2 ≤
        (Fintype.card κ + 1 : ℝ) ^ N *
          (‖uhat ξ‖ ^ 2 + ∑ j : κ, (inner ℝ ξ (e j)) ^ (2 * N) * ‖uhat ξ‖ ^ 2) := by
    have hsq_b : b ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ N := by
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_cast
      simp [show (N : ℝ) / 2 * 2 = (N : ℝ) by ring]
    have hsum_norm : 1 + ‖ξ‖ ^ 2 =
        ∑ i : Option κ, (match i with | none => (1 : ℝ) | some j => inner ℝ ξ (e j) ^ 2) := by
      rw [Fintype.sum_option]
      congr 1
      rw [← e.sum_sq_inner_right ξ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    have hsum_pow : (1 + ‖ξ‖ ^ 2) ^ N ≤
        (Fintype.card κ + 1 : ℝ) ^ N * (1 + ∑ j : κ, inner ℝ ξ (e j) ^ (2 * N)) := by
      rw [hsum_norm]
      have h := sum_pow_le_card_pow_mul_sum_pow (Finset.univ : Finset (Option κ))
        ⟨none, Finset.mem_univ _⟩
        (fun i ↦ match i with | none => (1 : ℝ) | some j => inner ℝ ξ (e j) ^ 2)
        (fun i _ ↦ by cases i <;> positivity) N
      simpa only [Finset.card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one,
        Fintype.sum_option, one_pow, ← pow_mul, mul_comm 2 N] using h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [b]; positivity), mul_pow, hsq_b]
    calc
      (1 + ‖ξ‖ ^ 2) ^ N * ‖uhat ξ‖ ^ 2
          ≤ ((Fintype.card κ + 1 : ℝ) ^ N *
              (1 + ∑ j : κ, inner ℝ ξ (e j) ^ (2 * N))) * ‖uhat ξ‖ ^ 2 := by gcongr
      _ = (Fintype.card κ + 1 : ℝ) ^ N *
            (‖uhat ξ‖ ^ 2 + ∑ j : κ, inner ℝ ξ (e j) ^ (2 * N) * ‖uhat ξ‖ ^ 2) := by
          rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  have hRHS_int : Integrable (fun ξ : E ↦
      (Fintype.card κ + 1 : ℝ) ^ N *
        (‖uhat ξ‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖ghat j ξ‖ ^ 2)) := by
    refine Integrable.const_mul ?_ _
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable uhat)).mp
      (Lp.memLp uhat)).add (Integrable.const_mul ?_ _)
    exact integrable_finsetSum _ fun j _ ↦
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (ghat j))).mp (Lp.memLp (ghat j))
  have hb_ae_le : ∀ᵐ ξ : E ∂volume,
      ‖((b ξ : ℝ) : ℂ) * uhat ξ‖ ^ 2 ≤
        (Fintype.card κ + 1 : ℝ) ^ N *
          (‖uhat ξ‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖ghat j ξ‖ ^ 2) := by
    have hall : ∀ᵐ ξ : E ∂volume, ∀ j : κ,
        inner ℝ ξ (e j) ^ (2 * N) * ‖uhat ξ‖ ^ 2 =
          ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ‖ghat j ξ‖ ^ 2 :=
      ae_all_iff.mpr hae_j
    filter_upwards [hall] with ξ hξ
    refine (hb_pw ξ).trans_eq ?_
    simp_rw [hξ, ← Finset.mul_sum]
  have hb_mem : MemLp (fun ξ : E ↦ ((b ξ : ℝ) : ℂ) * uhat ξ) 2 (volume : Measure E) := by
    refine (memLp_two_iff_integrable_sq_norm
      (hb_temp.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable uhat))).mpr ?_
    exact hRHS_int.mono'
      ((hb_temp.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable uhat)).norm.pow 2)
      (by filter_upwards [hb_ae_le] with ξ hξ
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hξ)
  let z : Lp ℂ 2 (volume : Measure E) := hb_mem.toLp _
  refine ⟨𝓕⁻ z, ?_, ?_⟩
  · have hz_eq : smulLeftCLM ℂ (fun ξ : E ↦ (b ξ : ℂ)) (uhat : 𝓢'(E, ℂ)) = (z : 𝓢'(E, ℂ)) := by
      ext φ
      simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [hb_mem.coeFn_toLp] with ξ hξ
      rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hb_temp, smul_eq_mul]
      ring
    have hf_eq : 𝓕 (besselPotential E ℂ (N : ℝ) (u : 𝓢'(E, ℂ))) = (z : 𝓢'(E, ℂ)) := by
      rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq]
      exact hz_eq
    have := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕⁻ T) hf_eq
    simpa only [fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq] using this
  · have hnorm_inv : ‖𝓕⁻ z‖ = ‖z‖ := by
      simpa only [fourier_fourierInv_eq] using (Lp.norm_fourier_eq (𝓕⁻ z)).symm
    rw [hnorm_inv]
    refine le_of_sq_le_sq ?_ (mul_nonneg (seedBesselOfWeakL2Const_nonneg κ N) hM)
    rw [lp2_norm_sq_eq_integral, mul_pow, seedBesselOfWeakL2Const,
      Real.sq_sqrt (by positivity)]
    have hz_int : ∫ ξ : E, ‖z ξ‖ ^ 2 ≤
        ∫ ξ : E, (Fintype.card κ + 1 : ℝ) ^ N *
          (‖uhat ξ‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖ghat j ξ‖ ^ 2) := by
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z))
        hRHS_int ?_
      filter_upwards [hb_mem.coeFn_toLp, hb_ae_le] with ξ hξ hle
      rw [hξ]
      exact hle
    calc
      ∫ ξ : E, ‖z ξ‖ ^ 2
          ≤ ∫ ξ : E, (Fintype.card κ + 1 : ℝ) ^ N *
              (‖uhat ξ‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖ghat j ξ‖ ^ 2) := hz_int
      _ = (Fintype.card κ + 1 : ℝ) ^ N *
            (‖uhat‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖ghat j‖ ^ 2) := by
          rw [integral_const_mul, integral_add
            ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable uhat)).mp (Lp.memLp uhat))
            (Integrable.const_mul
              (integrable_finsetSum _ fun j _ ↦
                (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (ghat j))).mp
                  (Lp.memLp (ghat j))) _),
            integral_const_mul, integral_finsetSum _ fun j _ ↦
              (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (ghat j))).mp
                (Lp.memLp (ghat j))]
          simp_rw [← lp2_norm_sq_eq_integral]
      _ = (Fintype.card κ + 1 : ℝ) ^ N *
            (‖u‖ ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ j : κ, ‖g j‖ ^ 2) := by
          dsimp only [uhat, ghat]
          simp_rw [Lp.norm_fourier_eq]
      _ ≤ (Fintype.card κ + 1 : ℝ) ^ N *
            (M ^ 2 + ((2 * Real.pi) ^ N)⁻¹ ^ 2 * ∑ _j : κ, M ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg u) hu 2) ?_)
            (pow_nonneg (by positivity) N)
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg (g j)) (hg j) 2)
            (sq_nonneg _)
      _ = (Fintype.card κ + 1 : ℝ) ^ N *
            (1 + (Fintype.card κ : ℝ) * ((2 * Real.pi) ^ N)⁻¹ ^ 2) * M ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]
          ring

private lemma integrable_schwartz_mul_of_hasCompactSupport (ψ : 𝓢(E, ℂ)) {p : E → ℂ}
    (hp_cont : Continuous p) (hp_cs : HasCompactSupport p) :
    Integrable (fun x : E ↦ ψ x * p x) volume := by
  have hp_int : Integrable (fun x : E ↦ ‖p x‖) volume :=
    (hp_cont.integrable_of_hasCompactSupport hp_cs).norm
  refine (hp_int.const_mul (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
    (ψ.continuous.aestronglyMeasurable.mul hp_cont.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 0 0 ψ x)
    (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_iteratedFDeriv_eval {N k : ℕ} {h : E → ℂ}
    (hh : ContDiff ℝ N h) (hk : k ≤ N) (d : E) :
    Continuous (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ d)).continuous.comp
    (hh.continuous_iteratedFDeriv (by exact_mod_cast hk))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_iteratedFDeriv_eval {h : E → ℂ}
    (hcs : HasCompactSupport h) (k : ℕ) (d : E) :
    HasCompactSupport (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) :=
  (hcs.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := fun T : E [×k]→L[ℝ] ℂ ↦ T (fun _ ↦ d)) rfl

private lemma lineDerivIter_toTemperedDistribution_eq {N : ℕ} {h : E → ℂ}
    (hh : ContDiff ℝ N h) (hcs : HasCompactSupport h) (d : E)
    (h0_mem : MemLp h 2 (volume : Measure E)) :
    ∀ k ≤ N,
      ∃ hk_mem : MemLp (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) 2 (volume : Measure E),
        lineDerivIter d k ((h0_mem.toLp h : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
          ((hk_mem.toLp (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) :
            Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  intro k hk
  induction k with
  | zero =>
    have h0_cont := continuous_iteratedFDeriv_eval hh (Nat.zero_le N) d
    have h0_cs := hasCompactSupport_iteratedFDeriv_eval hcs 0 d
    have hmem : MemLp (fun x ↦ iteratedFDeriv ℝ 0 h x (fun _ ↦ d)) 2 (volume : Measure E) :=
      h0_cont.memLp_of_hasCompactSupport (p := 2) h0_cs
    refine ⟨hmem, ?_⟩
    ext φ
    simp only [lineDerivIter, Lp.toTemperedDistribution_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [h0_mem.coeFn_toLp, hmem.coeFn_toLp] with x h1 h2
    rw [h1, h2, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hkl : k ≤ N := Nat.le_of_succ_le hk
    obtain ⟨hk_mem, hk_eq⟩ := ih hkl
    have h1k_le : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by
      have : 1 + k ≤ N := by omega
      exact_mod_cast this
    have hgk_cd : ContDiff ℝ 1 (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ d)).contDiff.comp
        (hh.iteratedFDeriv_right h1k_le)
    have hgk_cs := hasCompactSupport_iteratedFDeriv_eval hcs k d
    have hgk1_cont := continuous_iteratedFDeriv_eval hh hk d
    have hgk1_cs := hasCompactSupport_iteratedFDeriv_eval hcs (k + 1) d
    have hk1_mem :
        MemLp (fun x ↦ iteratedFDeriv ℝ (k + 1) h x (fun _ ↦ d)) 2 (volume : Measure E) :=
      hgk1_cont.memLp_of_hasCompactSupport (p := 2) hgk1_cs
    refine ⟨hk1_mem, ?_⟩
    rw [lineDerivIter, hk_eq]
    ext φ
    have hfderiv_eq (x : E) :
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k h y (fun _ ↦ d)) x d =
          iteratedFDeriv ℝ (k + 1) h x (fun _ ↦ d) := by
      let ev : (E [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ d)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) x :=
        hh.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hk) x
      have hf := (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      change fderiv ℝ (ev ∘ iteratedFDeriv ℝ k h) x d = _
      rw [hf, ContinuousLinearMap.comp_apply]
      change (fderiv ℝ (iteratedFDeriv ℝ k h) x d) (fun _ ↦ d) = _
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x : E ↦ φ x) (g := fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) (v := d)
      (integrable_schwartz_mul_of_hasCompactSupport (∂_{d} φ) hgk_cd.continuous hgk_cs)
      ((integrable_schwartz_mul_of_hasCompactSupport φ hgk1_cont hgk1_cs).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [hfderiv_eq]))
      (integrable_schwartz_mul_of_hasCompactSupport φ hgk_cd.continuous hgk_cs)
      (fun x _ ↦ φ.differentiableAt)
      (fun x _ ↦ hgk_cd.differentiable one_ne_zero x)
    have hLHS :
        (∂_{d} ((hk_mem.toLp (fun x ↦ iteratedFDeriv ℝ k h x (fun _ ↦ d)) :
          Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) φ =
          -∫ x : E, fderiv ℝ (φ : E → ℂ) x d * iteratedFDeriv ℝ k h x (fun _ ↦ d) := by
      rw [lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hk_mem.coeFn_toLp] with x hx
      rw [hx, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, neg_mul]
    have hRHS :
        ((hk1_mem.toLp (fun x ↦ iteratedFDeriv ℝ (k + 1) h x (fun _ ↦ d)) :
          Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ =
          ∫ x : E, φ x * iteratedFDeriv ℝ (k + 1) h x (fun _ ↦ d) := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hk1_mem.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    rw [hLHS, hRHS, ← hibp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hfderiv_eq])

private lemma integrable_norm_iteratedFDeriv_sq {N k : ℕ} {h : E → ℂ}
    (hh_cd : ContDiff ℝ N h) (hh_cs : HasCompactSupport h) (hk : k ≤ N) :
    Integrable (fun x : E ↦ ‖iteratedFDeriv ℝ k h x‖ ^ 2) volume := by
  have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ k h x‖ ^ 2) :=
    (hh_cd.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm.pow 2
  have hcs_sq : HasCompactSupport (fun x : E ↦ ‖iteratedFDeriv ℝ k h x‖ ^ 2) :=
    (hh_cs.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := fun T ↦ ‖T‖ ^ 2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hcs_sq

/-- Cutoff and Leibniz `L²` estimate on concentric balls: if `f` is `C^N` on
`Metric.ball c r₂` with integrable squared `iteratedFDeriv ℝ j f` bounded by
`M ^ 2` for all `j ≤ N`, and `χ` is a smooth compactly supported cutoff in
`Metric.ball c r₂` whose derivatives through order `N` are bounded by `K_χ`,
then `h x = χ x • f x` is globally `C^N`, compactly supported, and satisfies
`∫ x, ‖iteratedFDeriv ℝ k h x‖ ^ 2 ≤ (K_χ * 2 ^ k * M) ^ 2` for every `k ≤ N`. -/
theorem cutoff_ball_leibniz_iteratedFDeriv_L2_le {N : ℕ} {c : E} {r₂ K_χ M : ℝ}
    {f : E → ℂ} {χ : E → ℝ}
    (hf : ContDiffOn ℝ N f (Metric.ball c r₂))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Metric.ball c r₂)
    (hχ_bd : ∀ i ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ i χ x‖ ≤ K_χ)
    (hKχ : 0 ≤ K_χ) (hM : 0 ≤ M)
    (hf_int : ∀ j ≤ N, IntegrableOn (fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖ ^ 2) (Metric.ball c r₂))
    (hf_L2 : ∀ j ≤ N, ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ M ^ 2) :
    let h : E → ℂ := fun x ↦ χ x • f x
    ContDiff ℝ N h ∧ HasCompactSupport h ∧
      ∀ k ≤ N, ∫ x : E, ‖iteratedFDeriv ℝ k h x‖ ^ 2 ≤ (K_χ * 2 ^ k * M) ^ 2 := by
  have _ := And.intro hKχ hM
  let h : E → ℂ := fun x ↦ χ x • f x
  have hh_cd : ContDiff ℝ N h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact (hχ_cd.of_le (by simp)).contDiffAt.smul
        (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hχ_supp hx)))
    · have hev : h =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        simp [h, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hh_cs : HasCompactSupport h := hχ_cs.smul_right
  refine ⟨hh_cd, hh_cs, fun k hk ↦ ?_⟩
  have hzero (x : E) (hx : x ∉ tsupport χ) : iteratedFDeriv ℝ k h x = 0 := by
    have hnt : x ∉ tsupport (iteratedFDeriv ℝ k h) := fun hmem ↦
      hx (tsupport_smul_subset_left χ f (tsupport_iteratedFDeriv_subset k hmem))
    exact image_eq_zero_of_notMem_tsupport hnt
  have hpw (x : E) (hx : x ∈ Metric.ball c r₂) :
      ‖iteratedFDeriv ℝ k h x‖ ^ 2 ≤
        K_χ ^ 2 * 2 ^ k * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by
    have hleib := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).norm_iteratedFDerivWithin_le_of_bilinear
      (f := χ) (g := f) (s := Metric.ball c r₂) (hχ_cd.contDiffOn.of_le (by simp))
      hf Metric.isOpen_ball.uniqueDiffOn hx (by exact_mod_cast hk)
    have hnorm1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
          simp
    have hsum_le : ‖iteratedFDeriv ℝ k h x‖ ≤
        K_χ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ := by
      rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx]
      calc
        ‖iteratedFDerivWithin ℝ k h (Metric.ball c r₂) x‖
            ≤ 1 * ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i χ (Metric.ball c r₂) x‖ *
                  ‖iteratedFDerivWithin ℝ (k - i) f (Metric.ball c r₂) x‖ :=
              hleib.trans (mul_le_mul_of_nonneg_right hnorm1 (Finset.sum_nonneg fun _ _ ↦ by positivity))
        _ = ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖ := by
              rw [one_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hx,
                iteratedFDerivWithin_of_isOpen (k - i) Metric.isOpen_ball hx]
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * K_χ * ‖iteratedFDeriv ℝ (k - i) f x‖ := by
              gcongr with i hi
              exact hχ_bd i (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk) x
        _ = K_χ * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun i ↦ Real.sqrt (k.choose i : ℝ))
      (fun i ↦ Real.sqrt (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖)
    have hsq_sum :
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖) ^ 2 ≤
          2 ^ k * ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by
      have h1 : (∑ i ∈ Finset.range (k + 1),
          Real.sqrt (k.choose i : ℝ) * (Real.sqrt (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ (k - i) f x‖)) =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have h2 : ∑ i ∈ Finset.range (k + 1), Real.sqrt (k.choose i : ℝ) ^ 2 = (2 : ℝ) ^ k := by
        simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast Nat.sum_range_choose k
      have h3 : ∑ i ∈ Finset.range (k + 1),
          (Real.sqrt (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖) ^ 2 =
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rwa [h1, h2, h3] at hcs
    calc
      ‖iteratedFDeriv ℝ k h x‖ ^ 2
          ≤ (K_χ * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = K_χ ^ 2 * (∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖) ^ 2 := mul_pow _ _ _
      _ ≤ K_χ ^ 2 * (2 ^ k * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2) := by gcongr
      _ = K_χ ^ 2 * 2 ^ k * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by ring
  have hrestrict : ∫ x : E, ‖iteratedFDeriv ℝ k h x‖ ^ 2 =
      ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ k h x‖ ^ 2 := by
    rw [← setIntegral_univ, ← integral_indicator measurableSet_ball,
      ← integral_indicator MeasurableSet.univ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball c r₂
    · simp [hx]
    · simp [hx, hzero x fun hmem ↦ hx (hχ_supp hmem)]
  rw [hrestrict]
  calc
    ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ k h x‖ ^ 2
        ≤ ∫ x in Metric.ball c r₂,
            K_χ ^ 2 * 2 ^ k * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_ball hpw
          · exact (integrable_norm_iteratedFDeriv_sq hh_cd hh_cs hk).integrableOn
          · refine Integrable.const_mul ?_ _
            exact integrable_finsetSum _ fun i _ ↦
              (hf_int (k - i) ((Nat.sub_le k i).trans hk)).const_mul _
    _ = K_χ ^ 2 * 2 ^ k * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ (k - i) f x‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
            (hf_int (k - i) ((Nat.sub_le k i).trans hk)).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ K_χ ^ 2 * 2 ^ k * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M ^ 2 := by
          gcongr with i _
          exact hf_L2 (k - i) ((Nat.sub_le k i).trans hk)
    _ = (K_χ * 2 ^ k * M) ^ 2 := by
          rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k
            by exact_mod_cast Nat.sum_range_choose k]
          ring

/-- **Ball-to-ball quantitative Sobolev embedding** (Section 6.1 and Theorem 3(i)). On a real inner
product space of dimension at most five, `L²` bounds `M` for all iterated Fréchet derivatives of
order at most `m + 3` on `Metric.ball c r₂`, together with a smooth compactly supported cutoff `χ`
supported in `Metric.ball c r₂` and equal to `1` on `Metric.ball c r₁`, yield uniform `sup` bounds
`C * M` for all iterated derivatives of order at most `m` on `Metric.ball c r₁`. -/
theorem seedSupBound_of_ball_L2 {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ E) (hd : Module.finrank ℝ E ≤ 5) (m : ℕ)
    {c : E} {r₁ r₂ K_χ M : ℝ} {f : E → ℂ} {χ : E → ℝ}
    (hf : ContDiffOn ℝ (m + 3 : ℕ) f (Metric.ball c r₂))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Metric.ball c r₂)
    (hχ_one : EqOn χ 1 (Metric.ball c r₁))
    (hχ_bd : ∀ i ≤ m + 3, ∀ x : E, ‖iteratedFDeriv ℝ i χ x‖ ≤ K_χ)
    (hKχ : 0 ≤ K_χ) (hM : 0 ≤ M)
    (hf_int : ∀ j ≤ m + 3,
      IntegrableOn (fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖ ^ 2) (Metric.ball c r₂))
    (hf_L2 : ∀ j ≤ m + 3, ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ M ^ 2) :
    ∀ k ≤ m, ∀ x ∈ Metric.ball c r₁,
      ‖iteratedFDeriv ℝ k f x‖ ≤
        (max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E) *
          (seedBesselOfWeakL2Const κ (m + 3) * (K_χ * 2 ^ (m + 3))) * M := by
  let h : E → ℂ := fun x ↦ χ x • f x
  obtain ⟨hh_cd, hh_cs, hh_L2⟩ :=
    cutoff_ball_leibniz_iteratedFDeriv_L2_le hf hχ_cd hχ_cs hχ_supp hχ_bd hKχ hM hf_int hf_L2
  let M' : ℝ := K_χ * 2 ^ (m + 3) * M
  have hM' : 0 ≤ M' := by positivity
  let u_mem : MemLp h 2 (volume : Measure E) :=
    hh_cd.continuous.memLp_of_hasCompactSupport (p := 2) hh_cs
  let u_Lp : Lp ℂ 2 (volume : Measure E) := u_mem.toLp h
  have hu_norm : ‖u_Lp‖ ≤ M' := by
    refine le_of_sq_le_sq ?_ hM'
    rw [lp2_norm_sq_eq_integral]
    calc
      ∫ x : E, ‖u_Lp x‖ ^ 2 = ∫ x : E, ‖h x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [u_mem.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x : E, ‖iteratedFDeriv ℝ 0 h x‖ ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          rw [norm_iteratedFDeriv_zero])
      _ ≤ (K_χ * 2 ^ 0 * M) ^ 2 := hh_L2 0 (Nat.zero_le (m + 3))
      _ ≤ M' ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := one_le_pow₀ (by norm_num)
        simp only [M', pow_zero, mul_one]
        calc
          K_χ * M = K_χ * 1 * M := by ring
          _ ≤ K_χ * (2 : ℝ) ^ (m + 3) * M := by gcongr
  have hdir_ex (j : κ) :=
    lineDerivIter_toTemperedDistribution_eq hh_cd hh_cs (e j) u_mem (m + 3) le_rfl
  let hdir_mem (j : κ) :
      MemLp (fun x ↦ iteratedFDeriv ℝ (m + 3) h x (fun _ ↦ e j)) 2 (volume : Measure E) :=
    (hdir_ex j).choose
  let g_Lp (j : κ) : Lp ℂ 2 (volume : Measure E) := (hdir_mem j).toLp _
  have hderiv (j : κ) : lineDerivIter (e j) (m + 3) (u_Lp : 𝓢'(E, ℂ)) = (g_Lp j : 𝓢'(E, ℂ)) :=
    (hdir_ex j).choose_spec
  have hg_norm (j : κ) : ‖g_Lp j‖ ≤ M' := by
    refine le_of_sq_le_sq ?_ hM'
    rw [lp2_norm_sq_eq_integral]
    have hpw (x : E) :
        ‖iteratedFDeriv ℝ (m + 3) h x (fun _ ↦ e j)‖ ^ 2 ≤ ‖iteratedFDeriv ℝ (m + 3) h x‖ ^ 2 := by
      have h1 : ‖iteratedFDeriv ℝ (m + 3) h x (fun _ ↦ e j)‖ ≤
          ‖iteratedFDeriv ℝ (m + 3) h x‖ * ∏ _ : Fin (m + 3), ‖e j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      simp only [e.orthonormal.1 j, Finset.prod_const_one, mul_one] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      ∫ x : E, ‖g_Lp j x‖ ^ 2
          = ∫ x : E, ‖iteratedFDeriv ℝ (m + 3) h x (fun _ ↦ e j)‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hdir_mem j).coeFn_toLp] with x hx
            rw [hx]
      _ ≤ ∫ x : E, ‖iteratedFDeriv ℝ (m + 3) h x‖ ^ 2 :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (integrable_norm_iteratedFDeriv_sq hh_cd hh_cs le_rfl) (ae_of_all _ hpw)
      _ ≤ M' ^ 2 := hh_L2 (m + 3) le_rfl
  obtain ⟨w, hw_eq, hw_norm⟩ :=
    exists_besselPotential_norm_le_of_lineDerivIter_L2 e (m + 3) hM' hderiv hu_norm hg_norm
  have hw_eq' : besselPotential E ℂ ((m : ℝ) + 3) (u_Lp : 𝓢'(E, ℂ)) = (w : 𝓢'(E, ℂ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hw_eq
  obtain ⟨f_rep, hf_rep_cd, hf_rep_ae, hf_rep_bd⟩ :=
    exists_contDiff_ae_eq_iteratedFDeriv_norm_le_of_besselPotential hd hw_eq' hw_norm
  have hrep_eq_h : f_rep = h := by
    have hae : f_rep =ᵐ[volume.restrict univ] h := by
      simpa only [Measure.restrict_univ] using hf_rep_ae.trans u_mem.coeFn_toLp
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_univ hf_rep_cd.continuous.continuousOn
      hh_cd.continuous.continuousOn
    exact funext fun x ↦ heq (mem_univ x)
  intro k hk x hx
  have hfeq : iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f_rep x := by
    rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx,
      ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx]
    exact iteratedFDerivWithin_congr (fun y hy ↦ by rw [hrep_eq_h]; simp [h, hχ_one hy]) hx k
  rw [hfeq]
  exact (hf_rep_bd k hk x).trans_eq (by dsimp [M']; ring)

/-- Specialization of `seedSupBound_of_ball_L2` to order `m = 48` (from `L²`
bounds through order `51`) on `EuclideanSpace ℝ (Fin 5)`. -/
theorem seedSupBound_48_of_ball_L2_51
    {c : EuclideanSpace ℝ (Fin 5)} {r₁ r₂ K_χ M : ℝ}
    {f : EuclideanSpace ℝ (Fin 5) → ℂ} {χ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hf : ContDiffOn ℝ (51 : ℕ) f (Metric.ball c r₂))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Metric.ball c r₂)
    (hχ_one : EqOn χ 1 (Metric.ball c r₁))
    (hχ_bd : ∀ i ≤ 51, ∀ x : EuclideanSpace ℝ (Fin 5), ‖iteratedFDeriv ℝ i χ x‖ ≤ K_χ)
    (hKχ : 0 ≤ K_χ) (hM : 0 ≤ M)
    (hf_int : ∀ j ≤ 51,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖iteratedFDeriv ℝ j f x‖ ^ 2)
        (Metric.ball c r₂))
    (hf_L2 : ∀ j ≤ 51, ∫ x in Metric.ball c r₂, ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ M ^ 2) :
    ∀ k ≤ 48, ∀ x ∈ Metric.ball c r₁,
      ‖iteratedFDeriv ℝ k f x‖ ≤
        (max 1 ((2 * Real.pi) ^ 48) * seedSobolevEmbeddingL1Const (EuclideanSpace ℝ (Fin 5))) *
          (seedBesselOfWeakL2Const (Fin 5) 51 * (K_χ * 2 ^ 51)) * M :=
  seedSupBound_of_ball_L2 (EuclideanSpace.basisFun (Fin 5) ℝ) (by simp) 48
    hf hχ_cd hχ_cs hχ_supp hχ_one hχ_bd hKχ hM hf_int hf_L2

end QuantitativeSupBound

end NLW

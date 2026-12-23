module

public import NLW.Scalar.BackwardBesselMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Tactic.Ring

/-! # Spatial derivatives in Bessel-weighted Fourier coordinates

An order-one loss in the Sobolev index makes each coordinate derivative a bounded
multiplier on the common spatial Fourier model. Reconstruction intertwines this
multiplier with the distributional derivative.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "SpatialL2" => Lp ℂ 2 (volume : Measure Space)

/-- The symbol of the coordinate derivative after lowering the Bessel index by one. -/
@[expose] noncomputable def backwardBesselDerivSymbol (i : Fin 3) (ξ : Space) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * ((ξ i / japaneseBracket ξ : ℝ) : ℂ)

/-- The normalized coordinate derivative symbol has modulus at most `2 * Real.pi`. -/
theorem norm_backwardBesselDerivSymbol_le (i : Fin 3) (ξ : Space) :
    ‖backwardBesselDerivSymbol i ξ‖ ≤ 2 * Real.pi := by
  have hcoord : |ξ i| ≤ japaneseBracket ξ :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i :
      |ξ i| ≤ ‖ξ‖).trans (norm_le_japaneseBracket ξ)
  have hratio : |ξ i / japaneseBracket ξ| ≤ 1 := by
    rw [abs_div, abs_of_pos (japaneseBracket_pos ξ), div_le_iff₀ (japaneseBracket_pos ξ), one_mul]
    exact hcoord
  simp only [backwardBesselDerivSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rw [Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) hratio

private theorem backwardBesselDerivSymbol_eq_rpow (i : Fin 3) (ξ : Space) :
    backwardBesselDerivSymbol i ξ = (2 * (Real.pi : ℂ) * Complex.I) *
      ((inner ℝ ξ (EuclideanSpace.basisFun (Fin 3) ℝ i) *
        (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [backwardBesselDerivSymbol, EuclideanSpace.inner_basisFun_real, japaneseBracket,
    div_eq_mul_inv, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity)]

private theorem hasTemperateGrowth_backwardBesselDerivSymbol (i : Fin 3) :
    (backwardBesselDerivSymbol i).HasTemperateGrowth := by
  have heq := funext (backwardBesselDerivSymbol_eq_rpow i)
  rw [heq]
  fun_prop

private theorem memLp_backwardBesselDerivSymbol (i : Fin 3) :
    MemLp (backwardBesselDerivSymbol i) ∞ volume :=
  memLp_top_of_bound (hasTemperateGrowth_backwardBesselDerivSymbol i).1.continuous.aestronglyMeasurable
    (2 * Real.pi) (Eventually.of_forall (norm_backwardBesselDerivSymbol_le i))

private noncomputable def backwardBesselDerivLinear (i : Fin 3) : SpatialL2 →ₗ[ℂ] SpatialL2 where
  toFun u := (memLp_backwardBesselDerivSymbol i).toLp _ • u
  map_add' _ _ := Lp.add_smul _ _ _
  map_smul' c u := (Lp.smul_comm c ((memLp_backwardBesselDerivSymbol i).toLp _) u).symm

private theorem backwardBesselDerivLinear_ae (i : Fin 3) (u : SpatialL2) :
    (backwardBesselDerivLinear i u : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ backwardBesselDerivSymbol i ξ * u ξ := by
  let h := memLp_backwardBesselDerivSymbol i
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (h.toLp _) u, h.coeFn_toLp] with ξ hu hξ
  change ((h.toLp _ • u : SpatialL2) : Space → ℂ) ξ = _
  exact hu.trans (congrArg (fun c : ℂ ↦ c * u ξ) hξ)

/-- The derivative from the order-`s` Fourier chart to the order-`s - 1` chart. -/
noncomputable def backwardBesselDeriv (i : Fin 3) : SpatialL2 →L[ℂ] SpatialL2 :=
  (backwardBesselDerivLinear i).mkContinuous (2 * Real.pi) fun u ↦ by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [backwardBesselDerivLinear_ae i u] with ξ hξ
    rw [hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_backwardBesselDerivSymbol_le i ξ) (norm_nonneg _)

/-- In Bessel-weighted Fourier coordinates the derivative acts by the normalized symbol. -/
theorem backwardBesselDeriv_ae (i : Fin 3) (u : SpatialL2) :
    (backwardBesselDeriv i u : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ backwardBesselDerivSymbol i ξ * u ξ :=
  backwardBesselDerivLinear_ae i u

/-- The order-losing derivative has operator norm at most `2 * Real.pi`. -/
theorem norm_backwardBesselDeriv_le (i : Fin 3) : ‖backwardBesselDeriv i‖ ≤ 2 * Real.pi :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem conj_backwardBesselDerivSymbol (i : Fin 3) (ξ : Space) :
    (starRingEnd ℂ) (backwardBesselDerivSymbol i ξ) = -backwardBesselDerivSymbol i ξ := by
  simp only [backwardBesselDerivSymbol, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_mul]

/-- The normalized derivative is skew for the complex `L²` inner product. -/
theorem inner_backwardBesselDeriv (i : Fin 3) (u v : SpatialL2) :
    inner ℂ (backwardBesselDeriv i u) v = -inner ℂ u (backwardBesselDeriv i v) := by
  rw [← inner_neg_right]
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [backwardBesselDeriv_ae i u, backwardBesselDeriv_ae i v,
    Lp.coeFn_neg (backwardBesselDeriv i v)] with ξ hu hv hn
  simp only [RCLike.inner_apply, hu, hv, hn, Pi.neg_apply, map_mul]
  rw [conj_backwardBesselDerivSymbol]
  ring

/-- The Hilbert-space adjoint is the negative of the normalized derivative. -/
theorem adjoint_backwardBesselDeriv (i : Fin 3) :
    (backwardBesselDeriv i).adjoint = -backwardBesselDeriv i := by
  ext1 v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_backwardBesselDeriv]
  change _ = inner ℂ u (-backwardBesselDeriv i v)
  rw [inner_neg_right]

/-- Spatial coordinate derivatives commute in the successive order-losing charts. -/
theorem backwardBesselDeriv_commute (i j : Fin 3) :
    Function.Commute (backwardBesselDeriv i) (backwardBesselDeriv j) := by
  intro u
  apply Lp.ext
  filter_upwards [backwardBesselDeriv_ae i (backwardBesselDeriv j u),
    backwardBesselDeriv_ae j (backwardBesselDeriv i u),
    backwardBesselDeriv_ae i u, backwardBesselDeriv_ae j u] with ξ hij hji hi hj
  rw [hij, hji, hi, hj, mul_left_comm]

open TemperedDistribution FourierTransform

/-- Every order-`s` Sobolev distribution has a weighted spatial Fourier representative. -/
theorem memSobolev_iff_exists_backwardBesselReconstruct (s : ℝ) (f : 𝓢'(Space, ℂ)) :
    MemSobolev s 2 f ↔ ∃ u : SpatialL2, backwardBesselReconstruct s u = f :=
  memSobolev_iff_mem_range_backwardBesselReconstruct s f

private theorem backwardBesselDeriv_toTemperedDistribution (i : Fin 3) (u : SpatialL2) :
    (backwardBesselDeriv i u : 𝓢'(Space, ℂ)) =
      smulLeftCLM ℂ (backwardBesselDerivSymbol i) (u : 𝓢'(Space, ℂ)) :=
  Lp.toTemperedDistribution_smul_eq (hasTemperateGrowth_backwardBesselDerivSymbol i)
    (memLp_backwardBesselDerivSymbol i) u

private theorem fourier_backwardBesselReconstruct (s : ℝ) (u : SpatialL2) :
    𝓕 (backwardBesselReconstruct s u) =
      smulLeftCLM ℂ (fun ξ : Space ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
        (u : 𝓢'(Space, ℂ)) := by
  have h := congrArg (besselPotential Space ℂ (-s))
    (besselPotential_backwardBesselReconstruct s u)
  rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, ← Lp.fourierInv_toTemperedDistribution_eq] at h
  rw [h, fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourier_fourierInv_eq]

/-- Lowering the Sobolev order by one after applying the multiplier reconstructs
the distributional derivative in the `i`th coordinate direction. -/
theorem backwardBesselReconstruct_deriv (s : ℝ) (i : Fin 3) (u : SpatialL2) :
    backwardBesselReconstruct (s - 1) (backwardBesselDeriv i u) =
      ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (backwardBesselReconstruct s u) := by
  apply (fourierEquiv ℂ 𝓢'(Space, ℂ)).injective
  simp only [fourierEquiv_apply, fourier_lineDerivOp_eq, fourier_backwardBesselReconstruct,
    backwardBesselDeriv_toTemperedDistribution]
  rw [smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_backwardBesselDerivSymbol i) (by fun_prop),
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
  change _ = ((2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ
    ((fun ξ : Space ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) *
      fun ξ ↦ (inner ℝ ξ (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℂ)))
    (u : 𝓢'(Space, ℂ))
  rw [← smulLeftCLM_smul (by fun_prop)]
  congr 2
  funext ξ
  have hpow : (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) *
      (1 + ‖ξ‖ ^ 2) ^ (-(s - 1) / 2) = (1 + ‖ξ‖ ^ 2) ^ (-s / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  simp only [backwardBesselDerivSymbol_eq_rpow, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    ← Complex.ofReal_mul, mul_assoc, mul_comm (inner ℝ ξ _)]
  rw [← mul_assoc _ _ (inner ℝ ξ _), hpow]

/-- On Schwartz tests the reconstructed derivative is obtained by moving the
coordinate derivative to the test with a minus sign. -/
theorem backwardBesselReconstruct_deriv_apply (s : ℝ) (i : Fin 3) (u : SpatialL2)
    (φ : 𝓢(Space, ℂ)) :
    backwardBesselReconstruct (s - 1) (backwardBesselDeriv i u) φ =
      -(backwardBesselReconstruct s u (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} φ)) := by
  rw [backwardBesselReconstruct_deriv, lineDerivOp_apply_apply, map_neg]

end NLW

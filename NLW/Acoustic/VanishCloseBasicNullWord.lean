module

public import NLW.Acoustic.VanishCloseBasicNullSymbol
public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.AdjointLowPair
public import NLW.Scalar.CarrierCutoff

import all NLW.Scalar.AdjointPair
import NLW.Scalar.AdjointSecondPair
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cutoff and the derivatives of a test

Lemma 8.8: the terms obtained when `D` and `M` are commuted through the cutoff `P` in `H ξ`. Let `v'
= P v`. Each derivative of `v'` of order at most two agrees with `P` applied to the same derivative
of `v` up to `B` times the density `Q` of the gradient norm and of the truncated velocity norm. The
derivatives of `v` are also bounded by `Q` after multiplication by the weight of the commutator with
a coefficient.

* `BasicNullPair`: a test and its cut.
* `basicNullDensity`: the density `Q`.
* `BasicNullWord`: the two bounds for a derivative.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier

/-- The spatial Fourier transform of a spatial derivative. -/
theorem basicNull_fourier_spatialDeriv {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (i : Fin 3) (p : ST) :
    Fo (scalarSpatialDeriv i w) p = ((2 * Real.pi * p.2 i : ℝ) * Complex.I) * Fo w p := by
  obtain ⟨a, ξ⟩ := p
  let f : 𝓢(Space, ℂ) := (carrier_slice_compact hc a).toSchwartzMap (hw.comp (carrier_slice_smooth a))
  let d : Space := EuclideanSpace.single i 1
  let L := (0 : Space →L[ℝ] ℝ).prod
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hd : L d = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  have hs (y : Space) : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt
  have hD : ((LineDeriv.lineDerivOp d f : 𝓢(Space, ℂ)) : Space → ℂ) =
      scalarSpatialDeriv i w ∘ scalarSliceMap a := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (w ∘ scalarSliceMap a) y d =
      fderiv ℝ w (scalarSliceMap a y) (scalarSpatialDirection i)
    rw [((hw.differentiable (by simp) _).hasFDerivAt.comp y (hs y)).fderiv,
      ContinuousLinearMap.comp_apply, hd]
  have ht : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  simp only [scalarSpatialFourier]
  rw [← hD, ← SchwartzMap.fourier_coe, show w ∘ scalarSliceMap a = (f : Space → ℂ) from rfl,
    ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [d, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
  ring

theorem basicNull_smooth_spatial {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (i : Fin 3) :
    ContDiff ℝ ∞ (scalarSpatialDeriv i w) :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem basicNull_smooth_time {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (scalarTimeDeriv w) :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem basicNull_compact_spatial {w : CT → ℂ} (hc : HasCompactSupport w) (i : Fin 3) :
    HasCompactSupport (scalarSpatialDeriv i w) :=
  hc.fderiv_apply ℝ _

theorem basicNull_compact_time {w : CT → ℂ} (hc : HasCompactSupport w) :
    HasCompactSupport (scalarTimeDeriv w) :=
  hc.fderiv_apply ℝ _

/-- A smooth compactly supported test `v` at positive times and its cut `v'`, with multiplier `m (H(t) ξ)`. -/
structure BasicNullPair (m : Space → ℂ) (B h δ : ℝ) (v v' : CT → ℂ) : Prop where
  symbol : BasicNullSymbol m B
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v
  smooth' : ContDiff ℝ ∞ v'
  compact' : HasCompactSupport v'
  scale_pos : 0 < h
  scale_le : h ≤ 1
  damping : 0 ≤ δ
  time : ∀ t ≤ 0, ∀ ξ, Fo v (t, ξ) = 0 ∧ Fo (scalarTimeDeriv v) (t, ξ) = 0
  fourier : ∀ t ξ, Fo v' (t, ξ) = m (carrierScale h δ t • ξ) * Fo v (t, ξ)

/-- The density of the gradient norm and of the truncated velocity norm. -/
@[expose] def basicNullDensity (H : ℝ → ℝ) (v : CT → ℂ) (p : ST) : ℝ :=
  scalarBracketFrequency p.2 * ‖Fo v p‖ +
    min 1 (H p.1 * scalarBracketFrequency p.2) * ‖Fo (scalarTimeDeriv v) p‖

/-- The weight of the commutator with a coefficient. -/
@[expose] def basicNullWeight (H : ℝ) (ξ : Space) : ℝ := H * max 1 H / (1 + H * ‖ξ‖)

/-- A derivative `w` of the test and the same derivative `w'` of its cut. -/
structure BasicNullWord (m : Space → ℂ) (H : ℝ → ℝ) (Q : ST → ℝ) (B c : ℝ) (w w' : CT → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  smooth' : ContDiff ℝ ∞ w'
  compact' : HasCompactSupport w'
  near : ∀ t ξ, ‖Fo w' (t, ξ) - m (H t • ξ) * Fo w (t, ξ)‖ ≤ c * (B * Q (t, ξ))
  size : ∀ t ξ, basicNullWeight (H t) ξ * ‖Fo w (t, ξ)‖ ≤ c * Q (t, ξ)

theorem one_le_bracketFrequency (ξ : Space) : 1 ≤ scalarBracketFrequency ξ := by
  rw [scalarBracketFrequency, Real.one_le_sqrt]
  exact le_add_of_nonneg_right (by positivity)

theorem coordinate_le_bracketFrequency (ξ : Space) (i : Fin 3) :
    2 * Real.pi * |ξ i| ≤ scalarBracketFrequency ξ := by
  have h : |ξ i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
  refine Real.le_sqrt_of_sq_le ?_
  have : (2 * Real.pi * |ξ i|) ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by gcongr
  linarith only [this, mul_pow (2 * Real.pi) ‖ξ‖ 2]

theorem norm_le_bracketFrequency (ξ : Space) : ‖ξ‖ ≤ scalarBracketFrequency ξ := by
  refine Real.le_sqrt_of_sq_le ?_
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith only [Real.two_le_pi])
  nlinarith only [hπ, sq_nonneg ‖ξ‖]

theorem bracketFrequency_le (ξ : Space) : scalarBracketFrequency ξ ≤ 8 * (1 + ‖ξ‖) := by
  rw [scalarBracketFrequency, Real.sqrt_le_left (by positivity)]
  have hπ : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.two_le_pi, Real.pi_le_four]
  nlinarith only [hπ, sq_nonneg ‖ξ‖, norm_nonneg ξ, mul_le_mul_of_nonneg_right hπ (sq_nonneg ‖ξ‖)]

theorem basicNullWeight_nonneg {H : ℝ} (hH : 0 ≤ H) (ξ : Space) : 0 ≤ basicNullWeight H ξ := by
  unfold basicNullWeight
  positivity

theorem basicNullWeight_le {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (ξ : Space) :
    basicNullWeight H ξ ≤ H ∧ basicNullWeight H ξ * scalarBracketFrequency ξ ≤
      8 * min 1 (H * scalarBracketFrequency ξ) := by
  have hn := norm_nonneg ξ
  have hp : 0 < 1 + H * ‖ξ‖ := by positivity
  have hJ := one_le_bracketFrequency ξ
  have h₁ : basicNullWeight H ξ ≤ H := by
    rw [basicNullWeight, max_eq_left hH₁, mul_one]
    exact div_le_self hH.le (by linarith only [mul_nonneg hH.le hn])
  refine ⟨h₁, ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
  refine le_min ?_ ?_
  · rw [basicNullWeight, max_eq_left hH₁, mul_one, mul_one, div_mul_eq_mul_div, div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left (bracketFrequency_le ξ) hH.le).trans ?_
    linarith only [hH₁]
  · have h := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hJ)
    have : 0 ≤ H * scalarBracketFrequency ξ := by positivity
    linarith only [h, this]

end NLW

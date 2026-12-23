module

public import NLW.Scalar.BackwardBesselPair

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport commutators in Bessel coordinates

The coefficient product rule moves one spatial derivative to the Schwartz
coefficient. The resulting drift commutators act on the lower Sobolev chart.
-/

public section

open MeasureTheory FourierTransform LineDeriv
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The Fourier profile of a differentiated spatial coefficient. -/
@[expose] noncomputable def backwardBesselDerivativeProfile (i : Fin 3) (a : S) : S :=
  𝓕 (∂_{e[i]} (𝓕⁻ a : S))

private theorem physical_derivativeProfile (i : Fin 3) (a : S) :
    backwardBesselPhysicalCoefficient 0 (backwardBesselDerivativeProfile i a) =
      ⇑(∂_{e[i]} (𝓕⁻ a : S) : S) := by
  funext x
  simp only [backwardBesselPhysicalCoefficient, backwardBesselDerivativeProfile, fourierInv_fourier_eq,
    zero_add]

private theorem physical_coefficient_temperate (c : ℂ) (a : S) :
    (backwardBesselPhysicalCoefficient c a).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).add (𝓕⁻ a : S).hasTemperateGrowth

private theorem test_deriv_coeff (i : Fin 3) (c : ℂ) (a f : S) :
    ∂_{e[i]} (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) f) =
      SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) (∂_{e[i]} f) +
      SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient 0 (backwardBesselDerivativeProfile i a))
        f := by
  ext x
  have hb := physical_coefficient_temperate c a
  have hd := physical_coefficient_temperate 0 (backwardBesselDerivativeProfile i a)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, _root_.add_apply,
    SchwartzMap.smulLeftCLM_apply_apply hb, SchwartzMap.smulLeftCLM_apply_apply hd, smul_eq_mul]
  have hEq : (⇑(SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) f)) =
      (fun y ↦ backwardBesselPhysicalCoefficient c a y * f y) := by
    funext y
    rw [SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul]
  rw [hEq, fderiv_fun_mul (hb.1.differentiable (by simp) x) f.differentiableAt]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    physical_derivativeProfile, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show fderiv ℝ (backwardBesselPhysicalCoefficient c a) x = fderiv ℝ (⇑(𝓕⁻ a : S)) x
    from fderiv_const_add c]
  ring

private theorem distribution_deriv_coeff (i : Fin 3) (c : ℂ) (a : S) (f : S') :
    ∂_{e[i]} (TemperedDistribution.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) f) =
      TemperedDistribution.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) (∂_{e[i]} f) +
      TemperedDistribution.smulLeftCLM ℂ
        (backwardBesselPhysicalCoefficient 0 (backwardBesselDerivativeProfile i a)) f := by
  ext1 φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    FunLike.coe_add, Pi.add_apply, map_neg, test_deriv_coeff, map_add]
  ring

private noncomputable def transportReconstructCLM (s : ℝ) : L² →L[ℂ] S' :=
  (TemperedDistribution.besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ S').comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))

private theorem transportReconstructCLM_apply (s : ℝ) (u : L²) :
    transportReconstructCLM s u = backwardBesselReconstruct s u := by
  change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : S')) = _
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem transport_reconstruct_add (s : ℝ) (u v : L²) :
    backwardBesselReconstruct s (u + v) =
      backwardBesselReconstruct s u + backwardBesselReconstruct s v := by
  simp only [← transportReconstructCLM_apply, map_add]

private theorem transport_reconstruct_deriv (s : ℤ) (i : Fin 3) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDeriv i u) =
      ∂_{e[i]} (backwardBesselReconstruct (s : ℝ) u) := by
  simpa only [Int.cast_sub, Int.cast_one] using backwardBesselReconstruct_deriv (s : ℝ) i u

private theorem transport_reconstruct_lower (s : ℤ) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselLower 1 u) =
      backwardBesselReconstruct (s : ℝ) u := by
  simpa only [Int.cast_sub, Int.cast_one, Nat.cast_one] using backwardBesselReconstruct_lower (s : ℝ) 1 u

/-- The derivative–coefficient commutator is multiplication by the differentiated
physical coefficient, on the order-lowered chart. -/
theorem backwardBesselDeriv_coefficient (s : ℤ) (i : Fin 3) (c : ℂ) (a : S) (u : L²) :
    backwardBesselDeriv i (backwardBesselCoefficient s c a u) =
      backwardBesselCoefficient (s - 1) c a (backwardBesselDeriv i u) +
      backwardBesselCoefficient (s - 1) 0 (backwardBesselDerivativeProfile i a)
        (backwardBesselLower 1 u) := by
  apply backwardBesselReconstruct_injective (((s - 1 : ℤ) : ℝ))
  rw [transport_reconstruct_deriv, transport_reconstruct_add, backwardBesselReconstruct_coefficient,
    backwardBesselReconstruct_coefficient, backwardBesselReconstruct_coefficient,
    transport_reconstruct_deriv, transport_reconstruct_lower, distribution_deriv_coeff]

/-- Spatial coefficient multiplications commute within a fixed Fourier chart. -/
theorem backwardBesselCoefficient_commute (s : ℤ) (c d : ℂ) (a b : S) (u : L²) :
    backwardBesselCoefficient s c a (backwardBesselCoefficient s d b u) =
      backwardBesselCoefficient s d b (backwardBesselCoefficient s c a u) := by
  apply backwardBesselReconstruct_injective (s : ℝ)
  simp only [backwardBesselReconstruct_coefficient,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (physical_coefficient_temperate c a) (physical_coefficient_temperate d b),
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (physical_coefficient_temperate d b) (physical_coefficient_temperate c a), mul_comm]

private theorem transport_drift_apply (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S) (u : L²) :
    backwardBesselDrift s c a u = (1 / 2 : ℂ) • ∑ j,
      (backwardBesselCoefficient (s - 1) (c j) (a j) (backwardBesselDeriv j u) +
        backwardBesselDeriv j (backwardBesselCoefficient s (c j) (a j) u)) := by
  simp only [backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply]

/-- Differentiating the half-divergence drift differs from transporting the
gradient by the half-divergence drift with differentiated coefficients. -/
theorem backwardBesselDeriv_drift (s : ℤ) (i : Fin 3) (c : Fin 3 → ℂ) (a : Fin 3 → S) (u : L²) :
    backwardBesselDeriv i (backwardBesselDrift s c a u) =
      backwardBesselDrift (s - 1) c a (backwardBesselDeriv i u) +
      backwardBesselDrift (s - 1) 0 (fun j ↦ backwardBesselDerivativeProfile i (a j))
        (backwardBesselLower 1 u) := by
  simp only [transport_drift_apply, map_smul, map_sum, map_add, Pi.zero_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [backwardBesselDeriv_coefficient (s - 1), backwardBesselDeriv_commute i j u,
    backwardBesselDeriv_commute i j (backwardBesselCoefficient s (c j) (a j) u),
    backwardBesselDeriv_coefficient s, map_add, ← backwardBesselLower_deriv 1 j]
  abel

/-- The drift–coefficient commutator is multiplication by the transport derivative
of the physical coefficient. It uses only the order-lowered input. -/
theorem backwardBesselDrift_coefficient (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : ℂ) (b : S) (u : L²) :
    backwardBesselDrift s c a (backwardBesselCoefficient s d b u) =
      backwardBesselCoefficient (s - 1) d b (backwardBesselDrift s c a u) +
        ∑ j, backwardBesselCoefficient (s - 1) (c j) (a j)
          (backwardBesselCoefficient (s - 1) 0 (backwardBesselDerivativeProfile j b)
            (backwardBesselLower 1 u)) := by
  simp only [transport_drift_apply, map_smul, map_sum, map_add]
  have hhalf (z : L²) : (1 / 2 : ℂ) • z + (1 / 2 : ℂ) • z = z := by
    rw [← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
  rw [← hhalf (∑ j, backwardBesselCoefficient (s - 1) (c j) (a j)
    (backwardBesselCoefficient (s - 1) 0 (backwardBesselDerivativeProfile j b)
      (backwardBesselLower 1 u))), ← add_assoc]
  rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [backwardBesselCoefficient_commute s (c j) d (a j) b,
    backwardBesselDeriv_coefficient s j d b u,
    backwardBesselDeriv_coefficient s j d b (backwardBesselCoefficient s (c j) (a j) u),
    map_add, backwardBesselLower_coefficient s 1]
  simp only [Nat.cast_one]
  rw [backwardBesselCoefficient_commute (s - 1) (c j) d,
    backwardBesselCoefficient_commute (s - 1) 0 (c j)]
  abel

/-- Multiplication by the transport derivative of a coefficient in the order-zero chart. -/
@[expose] noncomputable def backwardBesselTransportCoefficient (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (b : S) : L² →L[ℂ] L² :=
  ∑ j, (backwardBesselCoefficient 0 (c j) (a j)).comp
    (backwardBesselCoefficient 0 0 (backwardBesselDerivativeProfile j b))

private theorem transport_pair_entry (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient (c i) (a i) x).im = 0)
    (d : ℝ) (b : S) (x y p q : L²) :
    (inner ℂ (backwardBesselDrift 1 c a x + p)
      (backwardBesselCoefficient 0 d b (backwardBesselLower 1 y))).re +
      (inner ℂ (backwardBesselLower 1 x)
        (backwardBesselCoefficient 0 d b (backwardBesselDrift 1 c a y + q))).re =
    (inner ℂ p (backwardBesselCoefficient 0 d b (backwardBesselLower 1 y))).re +
      (inner ℂ (backwardBesselLower 1 x) (backwardBesselCoefficient 0 d b q -
        backwardBesselTransportCoefficient c a b (backwardBesselLower 1 y))).re := by
  have h := backwardBesselDrift_order_one_skew c a hreal x (backwardBesselCoefficient 1 d b y)
  change (inner ℂ (backwardBesselLower 1 x)
      (backwardBesselDrift 1 c a (backwardBesselCoefficient 1 d b y))).re +
    (inner ℂ (backwardBesselDrift 1 c a x)
      (backwardBesselLower 1 (backwardBesselCoefficient 1 d b y))).re = 0 at h
  rw [backwardBesselDrift_coefficient, backwardBesselLower_coefficient] at h
  simp only [Nat.cast_one, sub_self] at h
  simp only [backwardBesselTransportCoefficient, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, map_add, inner_add_left, inner_add_right, inner_sub_right,
    Complex.add_re, Complex.sub_re] at h ⊢
  linarith only [h]

/-- Skewness removes the top transport derivatives from the derivative of the spatial
form. Each term on the right uses only the lowered displacement. -/
theorem backwardBesselForm_transport_sum
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient (c i) (a i) x).im = 0)
    (d : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → S) (u : L²) :
    backwardBesselForm d b (backwardBesselDrift 2 c a u) (backwardBesselLower 1 u) +
      backwardBesselForm d b (backwardBesselLower 1 u) (backwardBesselDrift 2 c a u) =
      ∑ i, ∑ j,
        ((inner ℂ
          (backwardBesselDrift 1 0 (fun k ↦ backwardBesselDerivativeProfile i (a k))
            (backwardBesselLower 1 u))
          (backwardBesselCoefficient 0 (d i j : ℂ) (b i j)
            (backwardBesselDeriv j (backwardBesselLower 1 u)))).re +
        (inner ℂ (backwardBesselDeriv i (backwardBesselLower 1 u))
          (backwardBesselCoefficient 0 (d i j : ℂ) (b i j)
            (backwardBesselDrift 1 0 (fun k ↦ backwardBesselDerivativeProfile j (a k))
              (backwardBesselLower 1 u)) -
           backwardBesselTransportCoefficient c a (b i j)
             (backwardBesselDeriv j (backwardBesselLower 1 u)))).re) := by
  unfold backwardBesselForm
  simp only [← backwardBesselCoefficient_zero_eq_formCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [backwardBesselDeriv_drift 2, show (2 : ℤ) - 1 = 1 by decide,
    ← backwardBesselLower_deriv 1]
  exact transport_pair_entry c a hreal (d i j) (b i j)
    (backwardBesselDeriv i u) (backwardBesselDeriv j u) _ _

private theorem abs_inner_transport_le (P Q : L² →L[ℂ] L²) (u : L²) :
    |(inner ℂ (P u) (Q u)).re| ≤ (‖P‖ * ‖Q‖) * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖inner ℂ (P u) (Q u)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖P u‖ * ‖Q u‖ := norm_inner_le_norm _ _
    _ ≤ (‖P‖ * ‖u‖) * (‖Q‖ * ‖u‖) :=
      mul_le_mul (P.le_opNorm u) (Q.le_opNorm u) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- An operator-norm bound for the lower-order terms of the transport derivative
of the spatial form. -/
@[expose] noncomputable def backwardBesselTransportFormBound (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → S) : ℝ :=
  ∑ i, ∑ j,
    (‖backwardBesselDrift 1 0 (fun k ↦ backwardBesselDerivativeProfile i (a k))‖ *
        ‖(backwardBesselCoefficient 0 (d i j : ℂ) (b i j)).comp (backwardBesselDeriv j)‖ +
      ‖backwardBesselDeriv i‖ *
        ‖(backwardBesselCoefficient 0 (d i j : ℂ) (b i j)).comp
          (backwardBesselDrift 1 0 (fun k ↦ backwardBesselDerivativeProfile j (a k))) -
          (backwardBesselTransportCoefficient c a (b i j)).comp (backwardBesselDeriv j)‖)

/-- The symmetrized transport contribution to the spatial form is bounded by a
coefficient-dependent constant times the squared order-one displacement norm. -/
theorem abs_backwardBesselForm_transport_sum_le
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient (c i) (a i) x).im = 0)
    (d : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → S) (u : L²) :
    |backwardBesselForm d b (backwardBesselDrift 2 c a u) (backwardBesselLower 1 u) +
      backwardBesselForm d b (backwardBesselLower 1 u) (backwardBesselDrift 2 c a u)| ≤
      backwardBesselTransportFormBound c a d b * ‖backwardBesselLower 1 u‖ ^ 2 := by
  rw [backwardBesselForm_transport_sum c a hreal]
  unfold backwardBesselTransportFormBound
  simp only [Finset.sum_mul, add_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_inner_transport_le (backwardBesselDrift 1 0
      (fun k ↦ backwardBesselDerivativeProfile i (a k)))
      ((backwardBesselCoefficient 0 (d i j : ℂ) (b i j)).comp (backwardBesselDeriv j)) _
  · exact abs_inner_transport_le (backwardBesselDeriv i)
      ((backwardBesselCoefficient 0 (d i j : ℂ) (b i j)).comp
        (backwardBesselDrift 1 0 (fun k ↦ backwardBesselDerivativeProfile j (a k))) -
        (backwardBesselTransportCoefficient c a (b i j)).comp (backwardBesselDeriv j)) _

/-- The one-sided transport pairing used in the wave energy estimate when the
physical spatial form is real and symmetric. -/
theorem abs_backwardBesselForm_transport_le
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient (c i) (a i) x).im = 0)
    (d : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → S) {B : Space → Fin 3 → Fin 3 → ℝ}
    (hB : ∀ x i j, (B x i j : ℂ) = backwardBesselPhysicalCoefficient (d i j : ℂ) (b i j) x)
    (hsymm : ∀ x i j, B x i j = B x j i) (u : L²) :
    |backwardBesselForm d b (backwardBesselLower 1 u) (backwardBesselDrift 2 c a u)| ≤
      (backwardBesselTransportFormBound c a d b / 2) * ‖backwardBesselLower 1 u‖ ^ 2 := by
  have h := abs_backwardBesselForm_transport_sum_le c a hreal d b u
  rw [backwardBesselForm_symm hB hsymm (backwardBesselDrift 2 c a u) (backwardBesselLower 1 u),
    ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h]

end NLW

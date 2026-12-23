module

public import NLW.Scalar.RiccatiBilinear
public import NLW.Scalar.RiccatiDiagonal
public import NLW.Scalar.RiccatiSolution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The encoded Riccati branch (Section 8.8, Lemma 8.12)

Wiener encoding identifies the selected cutoff fixed point with a fixed point
of a continuous bilinear operator on complex `ℓ¹`. The norm and contraction
bounds hold in the full scale regime of the selected solution.
-/

public section

open Metric
open scoped lp NNReal

namespace NLW

local notation "X" => ℓ¹(ℤ, ℂ)

variable {a k : ℝ} {V : ℤ → ℂ}

/-- The Wiener convolution unit in encoded coordinates. -/
noncomputable def wienerEncodedUnit (a : ℝ) : X :=
  wienerEncode a (Pi.single (0 : ℤ) 1) (wienerSummable_single_zero a 1)

/-- Decoding the unit gives the constant Fourier mode of coefficient one. -/
@[simp] theorem wienerDecode_encodedUnit (a : ℝ) :
    wienerDecode a (wienerEncodedUnit a) = Pi.single (0 : ℤ) 1 := by
  rw [wienerEncodedUnit, wienerDecode_encode]

/-- The encoded convolution unit has norm one. -/
@[simp] theorem norm_wienerEncodedUnit (a : ℝ) : ‖wienerEncodedUnit a‖ = 1 := by
  rw [wienerEncodedUnit, norm_wienerEncode, wienerNorm_single_zero, norm_one]

/-- The encoded unit is a left identity for the Wiener product. -/
@[simp] theorem wienerProduct_encodedUnit_left (a : ℝ) (ha : 0 ≤ a) (x : X) :
    wienerProduct a ha (wienerEncodedUnit a) x = x := by
  apply wienerDecode_injective a
  rw [wienerDecode_product, wienerDecode_encodedUnit, single_zero_wienerConv]

/-- The encoded unit is a right identity for the Wiener product. -/
@[simp] theorem wienerProduct_encodedUnit_right (a : ℝ) (ha : 0 ≤ a) (x : X) :
    wienerProduct a ha x (wienerEncodedUnit a) = x := by
  apply wienerDecode_injective a
  rw [wienerDecode_product, wienerDecode_encodedUnit, wienerConv_single_zero]

/-- The selected cutoff Riccati branch in weighted `ℓ¹` coordinates. -/
noncomputable def riccatiEncodedSolution (a : ℝ) (V : ℤ → ℂ) (k : ℝ) : X :=
  wienerEncode a (riccatiSolution a V k) (wienerSummable_riccatiSolution a V k)

/-- The encoded branch decodes to the original cutoff Riccati solution. -/
@[simp] theorem wienerDecode_riccatiEncodedSolution (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    wienerDecode a (riccatiEncodedSolution a V k) = riccatiSolution a V k := by
  rw [riccatiEncodedSolution, wienerDecode_encode]

/-- The bilinear Riccati operator as a function of the scale, obtained by lifting the diagonal. -/
@[expose] noncomputable def riccatiEncodedBilinear (ha : 0 ≤ a) (hV : WienerSummable a V) :
    ℝ → X →L[ℝ] X →L[ℝ] X :=
  riccatiBilinearLift ha hV ∘ riccatiDiagonal

/-- After decoding, the shifted bilinear map is exactly the original cutoff map. -/
theorem wienerDecode_riccatiEncodedBilinear (ha : 0 ≤ a) (hV : WienerSummable a V)
    (k : ℝ) (x : X) :
    wienerDecode a (riccatiEncodedBilinear ha hV k (wienerEncodedUnit a + x)
      (wienerEncodedUnit a + x)) = riccatiMap V k (wienerDecode a x) := by
  rw [riccatiEncodedBilinear, Function.comp_apply, riccatiBilinearLift_apply]
  funext j
  rw [wienerDecode_apply, riccatiDiagonal_apply, riccatiDiagonalSymbol, riccatiMap, riccatiInput,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_smul_comm, ← wienerDecode_apply,
    wienerDecode_riccatiPotentialProduct, wienerDecode_add, wienerDecode_encodedUnit]

/-- The bilinear operator has norm at most the potential norm divided by the squared scale. -/
theorem norm_riccatiEncodedBilinear_le (ha : 0 ≤ a) (hV : WienerSummable a V) (hk : 0 < k) :
    ‖riccatiEncodedBilinear ha hV k‖ ≤ wienerNorm a V / k ^ 2 := by
  calc
    _ ≤ wienerNorm a V * ‖riccatiDiagonal k‖ :=
      norm_riccatiBilinearLift_apply_le ha hV _
    _ ≤ wienerNorm a V * (1 / k ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_riccatiDiagonal_le hk) (wienerNorm_nonneg _ _)
    _ = _ := by rw [mul_one_div]

/-- The encoded branch satisfies the exact quadratic fixed-point identity. -/
theorem riccatiEncodedSolution_eq (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hk : riccatiSolutionValid a V k) :
    riccatiEncodedSolution a V k = riccatiEncodedBilinear ha hV k
      (wienerEncodedUnit a + riccatiEncodedSolution a V k)
      (wienerEncodedUnit a + riccatiEncodedSolution a V k) := by
  apply wienerDecode_injective a
  rw [wienerDecode_riccatiEncodedBilinear, wienerDecode_riccatiEncodedSolution,
    riccatiMap_riccatiSolution hk]

/-- The encoded branch gains two inverse powers of scale. -/
theorem norm_riccatiEncodedSolution_le (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    ‖riccatiEncodedSolution a V k‖ ≤ 4 * wienerNorm a V / k ^ 2 := by
  rw [riccatiEncodedSolution, norm_wienerEncode]
  exact wienerNorm_riccatiSolution_le a V k

/-- In the contraction regime the encoded branch lies strictly inside the unit ball. -/
theorem norm_riccatiEncodedSolution_lt_one (hk : riccatiSolutionValid a V k) :
    ‖riccatiEncodedSolution a V k‖ < 1 := by
  refine (norm_riccatiEncodedSolution_le a V k).trans_lt ?_
  apply (div_lt_iff₀ (pow_pos hk.2.2.1 2)).mpr
  have hscale := hk.2.2.2
  have hpos := pow_pos hk.2.2.1 2
  linarith only [hscale, hpos]

private theorem decode_sub (a : ℝ) (x y : X) :
    wienerDecode a (x - y) = wienerDecode a x - wienerDecode a y := by
  funext j
  simp only [wienerDecode_apply, FunLike.coe_sub, Pi.sub_apply, smul_sub]

/-- The shifted quadratic operator is one-half Lipschitz on the closed unit ball. -/
theorem lipschitzOnWith_riccatiEncodedBilinear (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hk : riccatiSolutionValid a V k) :
    LipschitzOnWith (1 / 2 : ℝ≥0)
      (fun x : X => riccatiEncodedBilinear ha hV k (wienerEncodedUnit a + x)
        (wienerEncodedUnit a + x)) (closedBall (0 : X) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : wienerNorm a (wienerDecode a x) ≤ 1 :=
    (wienerNorm_decode a x).trans_le (mem_closedBall_zero_iff.mp hx)
  have hy' : wienerNorm a (wienerDecode a y) ≤ 1 :=
    (wienerNorm_decode a y).trans_le (mem_closedBall_zero_iff.mp hy)
  have h := wienerNorm_riccatiMap_sub_le_half ha hk.2.2.1 hV
    (wienerSummable_decode a x) (wienerSummable_decode a y) hx' hy' hk.2.2.2
  simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ← wienerDecode_riccatiEncodedBilinear ha hV k, ← decode_sub, wienerNorm_decode] using h

/-- The explicit square-root threshold implies the cutoff contraction regime. -/
theorem riccatiSolutionValid_of_sqrt_threshold (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hk : max 1 (4 * Real.sqrt (wienerNorm a V)) < k) :
    riccatiSolutionValid a V k := by
  have hkpos : 0 < k := zero_lt_one.trans ((le_max_left _ _).trans_lt hk)
  have hsqrt : 4 * Real.sqrt (wienerNorm a V) < k := (le_max_right _ _).trans_lt hk
  have hsq := (sq_lt_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hkpos.le).mpr hsqrt
  rw [mul_pow, Real.sq_sqrt (wienerNorm_nonneg _ _)] at hsq
  exact ⟨ha, hV, hkpos, by linarith only [hsq, wienerNorm_nonneg a V]⟩

end NLW

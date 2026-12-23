module

public import NLW.Scalar.WienerSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Continuous convolution in weighted Wiener coordinates

Multiplication by the exponential weight identifies weighted summable
coefficients with complex `ℓ¹` on the integers. In these coordinates,
convolution at nonnegative rate is a bounded real bilinear map.
-/

public section

namespace NLW

open scoped lp ENNReal

private theorem lp_one_pos : 0 < (1 : ℝ≥0∞).toReal := by
  simp only [ENNReal.toReal_one, zero_lt_one]

private theorem norm_weight_smul (a : ℝ) (j : ℤ) (z : ℂ) :
    ‖wienerWeight a j • z‖ = wienerWeight a j * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wienerWeight_pos a j)]

/-- Multiply each coefficient by its exponential weight to obtain an `ℓ¹` sequence. -/
noncomputable def wienerEncode (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) :
    ℓ¹(ℤ, ℂ) :=
  ⟨fun j => wienerWeight a j • f j, Memℓp.of_summable lp_one_pos (by
    simpa only [WienerSummable, ENNReal.toReal_one, Real.rpow_one, norm_weight_smul] using hf)⟩

/-- Divide each `ℓ¹` coefficient by its exponential weight. -/
@[expose] noncomputable def wienerDecode (a : ℝ) (x : ℓ¹(ℤ, ℂ)) : ℤ → ℂ :=
  fun j => (wienerWeight a j)⁻¹ • x j

/-- The coefficient of an encoded sequence is its weighted coefficient. -/
theorem wienerEncode_apply (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) (j : ℤ) :
    wienerEncode a f hf j = wienerWeight a j • f j := by
  unfold wienerEncode
  rfl

/-- The coefficient of a decoded sequence is its unweighted coefficient. -/
theorem wienerDecode_apply (a : ℝ) (x : ℓ¹(ℤ, ℂ)) (j : ℤ) :
    wienerDecode a x j = (wienerWeight a j)⁻¹ • x j := rfl

/-- Reapplying the weight recovers the original `ℓ¹` coefficient. -/
theorem weight_smul_wienerDecode (a : ℝ) (x : ℓ¹(ℤ, ℂ)) (j : ℤ) :
    wienerWeight a j • wienerDecode a x j = x j :=
  smul_inv_smul₀ (wienerWeight_pos a j).ne' (x j)

/-- Decoding recovers the original coefficient function. -/
@[simp] theorem wienerDecode_encode (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) :
    wienerDecode a (wienerEncode a f hf) = f := by
  funext j
  rw [wienerDecode_apply, wienerEncode_apply, inv_smul_smul₀ (wienerWeight_pos a j).ne']

/-- Every decoded sequence is weighted summable. -/
theorem wienerSummable_decode (a : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    WienerSummable a (wienerDecode a x) := by
  simpa only [WienerSummable, ENNReal.toReal_one, Real.rpow_one, ← norm_weight_smul,
    weight_smul_wienerDecode] using x.memℓp.summable lp_one_pos

/-- Encoding a decoded sequence recovers the original `ℓ¹` element. -/
@[simp] theorem wienerEncode_decode (a : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    wienerEncode a (wienerDecode a x) (wienerSummable_decode a x) = x := by
  apply lp.ext
  funext j
  rw [wienerEncode_apply, weight_smul_wienerDecode]

/-- A decoded function determines its `ℓ¹` element uniquely. -/
theorem wienerDecode_injective (a : ℝ) : Function.Injective (wienerDecode a) := by
  intro x y h
  apply lp.ext
  funext j
  rw [← weight_smul_wienerDecode a x j, ← weight_smul_wienerDecode a y j, h]

/-- Encoding identifies the weighted Wiener norm with the `ℓ¹` norm. -/
@[simp] theorem norm_wienerEncode (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) :
    ‖wienerEncode a f hf‖ = wienerNorm a f := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, wienerEncode_apply, norm_weight_smul,
    wienerNorm] using lp.norm_rpow_eq_tsum lp_one_pos (wienerEncode a f hf)

/-- Decoding identifies the `ℓ¹` norm with the weighted Wiener norm. -/
@[simp] theorem wienerNorm_decode (a : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    wienerNorm a (wienerDecode a x) = ‖x‖ := by
  rw [← norm_wienerEncode a _ (wienerSummable_decode a x), wienerEncode_decode]

/-- Decoding commutes with addition. -/
@[simp] theorem wienerDecode_add (a : ℝ) (x y : ℓ¹(ℤ, ℂ)) :
    wienerDecode a (x + y) = wienerDecode a x + wienerDecode a y := by
  funext j
  change (wienerWeight a j)⁻¹ • (x j + y j) =
    (wienerWeight a j)⁻¹ • x j + (wienerWeight a j)⁻¹ • y j
  rw [smul_add]

/-- Decoding commutes with real scalar multiplication. -/
@[simp] theorem wienerDecode_smul (a c : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    wienerDecode a (c • x) = c • wienerDecode a x := by
  funext j
  change (wienerWeight a j)⁻¹ • (c • x j) = c • ((wienerWeight a j)⁻¹ • x j)
  exact smul_comm _ _ _

/-- Decoding also commutes with complex scalar multiplication. -/
@[simp] theorem wienerDecode_complex_smul (a : ℝ) (c : ℂ) (x : ℓ¹(ℤ, ℂ)) :
    wienerDecode a (c • x) = c • wienerDecode a x := by
  funext j
  change (wienerWeight a j)⁻¹ • (c • x j) = c • ((wienerWeight a j)⁻¹ • x j)
  exact smul_comm _ _ _

/-- The convolution of decoded inputs is weighted summable at nonnegative rate. -/
theorem wienerSummable_conv_decode (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    WienerSummable a (wienerConv (wienerDecode a x) (wienerDecode a y)) :=
  (wienerSummable_decode a x).conv (wienerSummable_decode a y) ha

private noncomputable def wienerProductCore (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    ℓ¹(ℤ, ℂ) :=
  wienerEncode a (wienerConv (wienerDecode a x) (wienerDecode a y))
    (wienerSummable_conv_decode a ha x y)

private theorem wienerDecode_productCore (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    wienerDecode a (wienerProductCore a ha x y) = wienerConv (wienerDecode a x) (wienerDecode a y) :=
  wienerDecode_encode a _ _

private noncomputable def wienerProductLinear (a : ℝ) (ha : 0 ≤ a) :
    ℓ¹(ℤ, ℂ) →ₗ[ℝ] ℓ¹(ℤ, ℂ) →ₗ[ℝ] ℓ¹(ℤ, ℂ) :=
  LinearMap.mk₂ ℝ (wienerProductCore a ha)
    (fun x y z => wienerDecode_injective a (by
      simpa only [wienerDecode_productCore, wienerDecode_add] using
        wienerConv_add_left ha (wienerSummable_decode a x) (wienerSummable_decode a y)
          (wienerSummable_decode a z)))
    (fun c x y => wienerDecode_injective a (by
      simp only [wienerDecode_productCore, wienerDecode_smul]
      funext j
      simp only [wienerConv, Pi.smul_apply, smul_mul_assoc, tsum_const_smul'']))
    (fun x y z => wienerDecode_injective a (by
      simpa only [wienerDecode_productCore, wienerDecode_add] using
        wienerConv_add_right ha (wienerSummable_decode a x) (wienerSummable_decode a y)
          (wienerSummable_decode a z)))
    (fun c x y => wienerDecode_injective a (by
      simp only [wienerDecode_productCore, wienerDecode_smul]
      funext j
      simp only [wienerConv, Pi.smul_apply, mul_smul_comm, tsum_const_smul'']))

private theorem norm_wienerProductLinear_le (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    ‖wienerProductLinear a ha x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  change ‖wienerProductCore a ha x y‖ ≤ 1 * ‖x‖ * ‖y‖
  simpa only [wienerProductCore, norm_wienerEncode, wienerNorm_decode, one_mul] using
    wienerNorm_conv_le ha (wienerSummable_decode a x) (wienerSummable_decode a y)

/-- Discrete convolution on decoded inputs, encoded as a continuous real bilinear map. -/
noncomputable def wienerProduct (a : ℝ) (ha : 0 ≤ a) :
    ℓ¹(ℤ, ℂ) →L[ℝ] ℓ¹(ℤ, ℂ) →L[ℝ] ℓ¹(ℤ, ℂ) :=
  (wienerProductLinear a ha).mkContinuous₂ 1 (norm_wienerProductLinear_le a ha)

/-- The continuous bilinear convolution map has operator norm at most one. -/
theorem norm_wienerProduct_le (a : ℝ) (ha : 0 ≤ a) : ‖wienerProduct a ha‖ ≤ 1 := by
  unfold wienerProduct
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Applying the bilinear map encodes the convolution of the decoded inputs. -/
theorem wienerProduct_apply (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    wienerProduct a ha x y =
      wienerEncode a (wienerConv (wienerDecode a x) (wienerDecode a y))
        (wienerSummable_conv_decode a ha x y) := by
  rw [wienerProduct, LinearMap.mkContinuous₂_apply, wienerProductLinear, LinearMap.mk₂_apply,
    wienerProductCore]

/-- Decoding the bilinear product recovers the discrete convolution. -/
@[simp] theorem wienerDecode_product (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    wienerDecode a (wienerProduct a ha x y) = wienerConv (wienerDecode a x) (wienerDecode a y) := by
  rw [wienerProduct_apply, wienerDecode_encode]

/-- The bilinear product of encoded inputs is the encoding of their convolution. -/
theorem wienerProduct_encode (a : ℝ) (ha : 0 ≤ a) (f g : ℤ → ℂ)
    (hf : WienerSummable a f) (hg : WienerSummable a g) :
    wienerProduct a ha (wienerEncode a f hf) (wienerEncode a g hg) =
      wienerEncode a (wienerConv f g) (hf.conv hg ha) :=
  wienerDecode_injective a (by simp only [wienerDecode_product, wienerDecode_encode])

/-- The product norm is the Wiener norm of the convolution. -/
theorem norm_wienerProduct_apply (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    ‖wienerProduct a ha x y‖ = wienerNorm a (wienerConv (wienerDecode a x) (wienerDecode a y)) := by
  rw [wienerProduct_apply, norm_wienerEncode]

/-- The norm of a product is bounded by the product of the input norms. -/
theorem norm_wienerProduct_apply_le (a : ℝ) (ha : 0 ≤ a) (x y : ℓ¹(ℤ, ℂ)) :
    ‖wienerProduct a ha x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_wienerProduct_apply, ← wienerNorm_decode a x, ← wienerNorm_decode a y]
  exact wienerNorm_conv_le ha (wienerSummable_decode a x) (wienerSummable_decode a y)

/-- Any `ℓ¹` element decoding to the convolution equals the bilinear product. -/
theorem eq_wienerProduct_of_decode_eq (a : ℝ) (ha : 0 ≤ a) {x y z : ℓ¹(ℤ, ℂ)}
    (h : wienerDecode a z = wienerConv (wienerDecode a x) (wienerDecode a y)) :
    z = wienerProduct a ha x y :=
  wienerDecode_injective a (h.trans (wienerDecode_product a ha x y).symm)

end NLW

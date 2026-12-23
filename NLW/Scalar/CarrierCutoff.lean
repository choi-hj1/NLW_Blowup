module

public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Carrier multipliers

Pointwise and space-time Fourier estimates for the saturation and low cutoff
in the carrier argument. The Sobolev weights act in the spatial frequency variable.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E]

/-- The carrier multiplier `q₀` on spatial Fourier data. -/
@[expose] noncomputable def carrierQ (H : ℝ) (ξ : E) : ℝ :=
  japaneseBracket ξ / Real.sqrt (1 + (H * japaneseBracket ξ) ^ 2)

/-- The bounded carrier multiplier `H q₀`. -/
@[expose] noncomputable def carrierR (H : ℝ) (ξ : E) : ℝ :=
  H * carrierQ H ξ

/-- The low frequency cutoff with profile `χ` in the variable `H ⟨ξ⟩`. -/
@[expose] noncomputable def carrierP (χ : ℝ → ℝ) (H : ℝ) (ξ : E) : ℝ :=
  χ (H * japaneseBracket ξ)

/-- The paper's exponentially decreasing semiclassical scale. -/
@[expose] noncomputable def carrierScale (h δ a : ℝ) : ℝ :=
  h * Real.exp (-δ * a)

/-- On the forward half-line the exponential scale lies between zero and its initial value. -/
theorem carrierScale_mem_Icc {h δ a : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    carrierScale h δ a ∈ Icc (0 : ℝ) h := by
  have he : Real.exp (-δ * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha)
  exact ⟨mul_nonneg hh (Real.exp_pos _).le, mul_le_of_le_one_right hh he⟩

private theorem carrier_denom_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The unsaturated Sobolev weight dominates the positive multiplier `q₀`. -/
theorem carrierQ_pos_le_bracket (H : ℝ) (ξ : E) :
    0 < carrierQ H ξ ∧ carrierQ H ξ ≤ japaneseBracket ξ := by
  unfold carrierQ
  refine ⟨div_pos (japaneseBracket_pos ξ) (carrier_denom_pos _), ?_⟩
  apply div_le_self (japaneseBracket_pos ξ).le
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg (H * japaneseBracket ξ)])

/-- The saturation is comparable to `min 1 (H ⟨ξ⟩)` with constants `√2` and one. -/
theorem carrierR_compare {H : ℝ} (hH : 0 ≤ H) (ξ : E) :
    min 1 (H * japaneseBracket ξ) ≤ Real.sqrt 2 * carrierR H ξ ∧
      carrierR H ξ ≤ min 1 (H * japaneseBracket ξ) := by
  let x := H * japaneseBracket ξ
  have hx : 0 ≤ x := mul_nonneg hH (japaneseBracket_pos ξ).le
  have hd := carrier_denom_pos x
  have he : carrierR H ξ = x / Real.sqrt (1 + x ^ 2) := by
    rw [carrierR, carrierQ, mul_div_assoc]
  rw [he]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hd]
    by_cases hx1 : x ≤ 1
    · rw [min_eq_right hx1]
      rw [mul_comm (Real.sqrt 2) x]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hx
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      rw [min_eq_left hx1', one_mul]
      calc
        Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (2 * x ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt 2 * x := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hx]
  · apply le_min
    · rw [div_le_iff₀ hd, one_mul]
      exact (Real.le_sqrt hx (by positivity)).2 (by linarith)
    · exact div_le_self hx ((Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith))

/-- On the cutoff support, the spatial order-one weight is controlled by `q₀`. -/
theorem bracket_abs_carrierP_le {χ : ℝ → ℝ} {H K : ℝ}
    (hH : 0 ≤ H) (hK : 1 ≤ K) (hχ : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0) (ξ : E) :
    japaneseBracket ξ * |carrierP χ H ξ| ≤
      Real.sqrt (1 + (2 * K) ^ 2) * carrierQ H ξ := by
  by_cases hs : 2 * K ≤ H * japaneseBracket ξ
  · rw [carrierP, hzero _ hs, abs_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (carrierQ_pos_le_bracket H ξ).1.le
  · have hx := mul_nonneg hH (japaneseBracket_pos ξ).le
    have hd := carrier_denom_pos (H * japaneseBracket ξ)
    calc
      japaneseBracket ξ * |carrierP χ H ξ| ≤ japaneseBracket ξ * 1 :=
        mul_le_mul_of_nonneg_left (hχ _) (japaneseBracket_pos ξ).le
      _ ≤ Real.sqrt (1 + (2 * K) ^ 2) * carrierQ H ξ := by
        rw [mul_one, carrierQ, ← mul_div_assoc, le_div_iff₀ hd, mul_comm (Real.sqrt (1 + (2 * K) ^ 2))]
        apply mul_le_mul_of_nonneg_left _ (japaneseBracket_pos ξ).le
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs))
          (add_nonneg (by linarith : 0 ≤ 2 * K) hx)]

/-- The low cutoff squared gains one spatial derivative when multiplied by `H`. -/
theorem bracket_mul_carrierP_sq_le {χ : ℝ → ℝ} {H K : ℝ}
    (hH : 0 ≤ H) (hK : 1 ≤ K) (hχ : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0) (ξ : E) :
    japaneseBracket ξ * (H * carrierP χ H ξ ^ 2) ≤ 2 * K := by
  by_cases hs : 2 * K ≤ H * japaneseBracket ξ
  · rw [carrierP, hzero _ hs]
    nlinarith
  · have hp : carrierP χ H ξ ^ 2 ≤ 1 := by
      have ha : |carrierP χ H ξ| ≤ 1 := hχ _
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    calc
      japaneseBracket ξ * (H * carrierP χ H ξ ^ 2) =
          (H * japaneseBracket ξ) * carrierP χ H ξ ^ 2 := by ring
      _ ≤ (H * japaneseBracket ξ) * 1 :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hH (japaneseBracket_pos ξ).le)
      _ ≤ 2 * K := by rw [mul_one]; exact le_of_not_ge hs

/-- The complementary cutoff is controlled by `H q₀` above the carrier threshold. -/
theorem abs_one_sub_carrierP_le {χ : ℝ → ℝ} {H K : ℝ}
    (hH : 0 ≤ H) (hK : 1 ≤ K) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (ξ : E) :
    |1 - carrierP χ H ξ| ≤ Real.sqrt 2 * carrierR H ξ := by
  have hr := (carrierR_compare hH ξ).1
  by_cases hx : H * japaneseBracket ξ ≤ K
  · rw [carrierP, hone _ hx, sub_self, abs_zero]
    exact (le_min zero_le_one (mul_nonneg hH (japaneseBracket_pos ξ).le)).trans hr
  · have hc := hχ (H * japaneseBracket ξ)
    have hv : 1 ≤ H * japaneseBracket ξ := hK.trans (le_of_not_ge hx)
    rw [min_eq_left hv] at hr
    rw [carrierP, abs_of_nonneg (sub_nonneg.mpr hc.2)]
    exact (sub_le_self _ hc.1).trans hr

/-- If `H ≤ h`, the complementary cutoff also gains `h` against `q₀`. -/
theorem abs_one_sub_carrierP_le_scale {χ : ℝ → ℝ} {H h K : ℝ}
    (hH : 0 ≤ H) (hHh : H ≤ h) (hK : 1 ≤ K) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (ξ : E) :
    |1 - carrierP χ H ξ| ≤ (Real.sqrt 2 * h) * carrierQ H ξ := by
  calc
    _ ≤ Real.sqrt 2 * carrierR H ξ := abs_one_sub_carrierP_le hH hK hχ hone ξ
    _ = (Real.sqrt 2 * H) * carrierQ H ξ := by rw [carrierR, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHh (Real.sqrt_nonneg _)) (carrierQ_pos_le_bracket H ξ).1.le

private theorem hasDerivAt_carrierScale (h δ a : ℝ) :
    HasDerivAt (carrierScale h δ) (-δ * carrierScale h δ a) a := by
  have he := ((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h
  change HasDerivAt (carrierScale h δ) (h * (Real.exp (-δ * a) * (-δ * 1))) a at he
  convert he using 1
  unfold carrierScale
  ring

/-- The slow time derivative of `q₀` along the exponential scale. -/
theorem hasDerivAt_carrierQ (h δ a : ℝ) (ξ : E) :
    HasDerivAt (fun t => carrierQ (carrierScale h δ t) ξ)
      (δ * carrierQ (carrierScale h δ a) ξ * carrierR (carrierScale h δ a) ξ ^ 2) a := by
  let x := fun t => carrierScale h δ t * japaneseBracket ξ
  have hx : HasDerivAt x (-δ * x a) a := by
    convert (hasDerivAt_carrierScale h δ a).mul_const (japaneseBracket ξ) using 1
    simp only [x, mul_assoc]
  have hd := ((hx.pow 2).const_add 1).sqrt (by
    change 1 + x a ^ 2 ≠ 0
    positivity)
  have he := (hasDerivAt_const a (japaneseBracket ξ)).div hd (carrier_denom_pos (x a)).ne'
  change HasDerivAt (fun t => carrierQ (carrierScale h δ t) ξ) _ a at he
  convert he using 1
  change δ * (japaneseBracket ξ / Real.sqrt (1 + x a ^ 2)) *
      (carrierScale h δ a * (japaneseBracket ξ / Real.sqrt (1 + x a ^ 2))) ^ 2 = _
  norm_num [Pi.pow_apply]
  field_simp [(carrier_denom_pos (x a)).ne']
  simp only [x]
  ring

/-- The slow time derivative of the bounded saturation `H q₀`. -/
theorem hasDerivAt_carrierR (h δ a : ℝ) (ξ : E) :
    HasDerivAt (fun t => carrierR (carrierScale h δ t) ξ)
      (-δ * carrierR (carrierScale h δ a) ξ * (1 - carrierR (carrierScale h δ a) ξ ^ 2)) a := by
  have he := (hasDerivAt_carrierScale h δ a).mul (hasDerivAt_carrierQ h δ a ξ)
  change HasDerivAt (fun t => carrierR (carrierScale h δ t) ξ) _ a at he
  convert he using 1
  simp only [carrierR]
  ring

/-- The second slow time derivative of `q₀`. -/
theorem deriv_deriv_carrierQ (h δ a : ℝ) (ξ : E) :
    deriv (deriv (fun t => carrierQ (carrierScale h δ t) ξ)) a =
      δ ^ 2 * carrierQ (carrierScale h δ a) ξ * carrierR (carrierScale h δ a) ξ ^ 2 *
        (3 * carrierR (carrierScale h δ a) ξ ^ 2 - 2) := by
  have he : deriv (fun t => carrierQ (carrierScale h δ t) ξ) =
      fun t => δ * carrierQ (carrierScale h δ t) ξ * carrierR (carrierScale h δ t) ξ ^ 2 :=
    funext fun t => (hasDerivAt_carrierQ h δ t ξ).deriv
  have hd := (((hasDerivAt_carrierQ h δ a ξ).const_mul δ).mul
    ((hasDerivAt_carrierR h δ a ξ).pow 2)).deriv
  change deriv (fun t => δ * carrierQ (carrierScale h δ t) ξ *
    carrierR (carrierScale h δ t) ξ ^ 2) a = _ at hd
  rw [he, hd]
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
  ring

/-- The second slow time derivative of `H q₀`. -/
theorem deriv_deriv_carrierR (h δ a : ℝ) (ξ : E) :
    deriv (deriv (fun t => carrierR (carrierScale h δ t) ξ)) a =
      δ ^ 2 * carrierR (carrierScale h δ a) ξ * (1 - carrierR (carrierScale h δ a) ξ ^ 2) *
        (1 - 3 * carrierR (carrierScale h δ a) ξ ^ 2) := by
  have he : deriv (fun t => carrierR (carrierScale h δ t) ξ) =
      fun t => -δ * carrierR (carrierScale h δ t) ξ *
        (1 - carrierR (carrierScale h δ t) ξ ^ 2) :=
    funext fun t => (hasDerivAt_carrierR h δ t ξ).deriv
  have hd := (((hasDerivAt_carrierR h δ a ξ).const_mul (-δ)).mul
    (((hasDerivAt_carrierR h δ a ξ).pow 2).const_sub 1)).deriv
  change deriv (fun t => -δ * carrierR (carrierScale h δ t) ξ *
    (1 - carrierR (carrierScale h δ t) ξ ^ 2)) a = _ at hd
  rw [he, hd]
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
  ring

/-- Both slow time derivatives of `q₀` are bounded relative to `q₀`. -/
theorem abs_timeDerivs_carrierQ_le {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (ξ : E) :
    |deriv (fun t => carrierQ (carrierScale h δ t) ξ) a| ≤
        |δ| * carrierQ (carrierScale h δ a) ξ ∧
      |deriv (deriv (fun t => carrierQ (carrierScale h δ t) ξ)) a| ≤
        2 * δ ^ 2 * carrierQ (carrierScale h δ a) ξ := by
  let H := carrierScale h δ a
  let r := carrierR H ξ
  let q := carrierQ H ξ
  have hH : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
  have hq : 0 ≤ q := (carrierQ_pos_le_bracket H ξ).1.le
  have hr : 0 ≤ r := mul_nonneg hH hq
  have hr1 : r ≤ 1 := (carrierR_compare hH ξ).2.trans (min_le_left ..)
  have hr2 : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr1 2
  have habs : |3 * r ^ 2 - 2| ≤ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg r], by linarith⟩
  rw [(hasDerivAt_carrierQ h δ a ξ).deriv, deriv_deriv_carrierQ]
  change |δ * q * r ^ 2| ≤ |δ| * q ∧
    |δ ^ 2 * q * r ^ 2 * (3 * r ^ 2 - 2)| ≤ 2 * δ ^ 2 * q
  simp only [abs_mul, abs_of_nonneg hq, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg δ)]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 (mul_nonneg (abs_nonneg δ) hq)
  · calc
      _ ≤ (δ ^ 2 * q * 1) * 2 := by gcongr
      _ = _ := by ring

/-- Both slow time derivatives of `H q₀` are bounded relative to `H q₀`. -/
theorem abs_timeDerivs_carrierR_le {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (ξ : E) :
    |deriv (fun t => carrierR (carrierScale h δ t) ξ) a| ≤
        |δ| * carrierR (carrierScale h δ a) ξ ∧
      |deriv (deriv (fun t => carrierR (carrierScale h δ t) ξ)) a| ≤
        2 * δ ^ 2 * carrierR (carrierScale h δ a) ξ := by
  let H := carrierScale h δ a
  let r := carrierR H ξ
  have hH : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
  have hr : 0 ≤ r := mul_nonneg hH (carrierQ_pos_le_bracket H ξ).1.le
  have hr1 : r ≤ 1 := (carrierR_compare hH ξ).2.trans (min_le_left ..)
  have hr2 : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr1 2
  have ht : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2
  have ht1 : 1 - r ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg r)
  have habs : |1 - 3 * r ^ 2| ≤ 2 :=
    abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  rw [(hasDerivAt_carrierR h δ a ξ).deriv, deriv_deriv_carrierR]
  change |-δ * r * (1 - r ^ 2)| ≤ |δ| * r ∧
    |δ ^ 2 * r * (1 - r ^ 2) * (1 - 3 * r ^ 2)| ≤ 2 * δ ^ 2 * r
  simp only [abs_mul, abs_neg, abs_of_nonneg hr, abs_of_nonneg ht, abs_of_nonneg (sq_nonneg δ)]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (mul_nonneg (abs_nonneg δ) hr)
  · calc
      _ ≤ (δ ^ 2 * r * 1) * 2 := by gcongr
      _ = _ := by ring

private theorem hasDerivAt_carrier_argument (h δ a : ℝ) (ξ : E) :
    HasDerivAt (fun t => carrierScale h δ t * japaneseBracket ξ)
      (-δ * (carrierScale h δ a * japaneseBracket ξ)) a := by
  simpa only [mul_assoc] using (hasDerivAt_carrierScale h δ a).mul_const (japaneseBracket ξ)

/-- The slow time derivative of the moving low cutoff. -/
theorem deriv_carrierP {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (h δ a : ℝ) (ξ : E) :
    deriv (fun t => carrierP χ (carrierScale h δ t) ξ) a =
      deriv χ (carrierScale h δ a * japaneseBracket ξ) *
        (-δ * (carrierScale h δ a * japaneseBracket ξ)) :=
  (((hχ _).hasDerivAt).comp a (hasDerivAt_carrier_argument h δ a ξ)).deriv

/-- The second slow time derivative of the moving low cutoff. -/
theorem deriv_deriv_carrierP {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (h δ a : ℝ) (ξ : E) :
    let x := carrierScale h δ a * japaneseBracket ξ
    deriv (deriv (fun t => carrierP χ (carrierScale h δ t) ξ)) a =
      δ ^ 2 * (deriv (deriv χ) x * x ^ 2 + deriv χ x * x) := by
  dsimp only
  have hd₁ := hχ.differentiable (by norm_num)
  have hd₂ := (hχ.deriv' (n := 1)).differentiable (by norm_num)
  have he := funext fun t => deriv_carrierP hd₁ h δ t ξ
  have hx := hasDerivAt_carrier_argument h δ a ξ
  have hd := (((hd₂ _).hasDerivAt.comp a hx).mul (hx.const_mul (-δ))).deriv
  change deriv (fun t => deriv χ (carrierScale h δ t * japaneseBracket ξ) *
    (-δ * (carrierScale h δ t * japaneseBracket ξ))) a = _ at hd
  rw [he, hd]
  simp only [Function.comp_apply]
  ring

private theorem deriv_zero_on_cutoff_exterior {χ : ℝ → ℝ} {K x : ℝ}
    (hone : ∀ y, y ≤ K → χ y = 1) (hzero : ∀ y, 2 * K ≤ y → χ y = 0)
    (hx : x < K ∨ 2 * K < x) :
    deriv χ x = 0 ∧ deriv (deriv χ) x = 0 := by
  have hfirst (y : ℝ) (hy : y < K ∨ 2 * K < y) : deriv χ y = 0 := by
    rcases hy with hy | hy
    · have he : χ =ᶠ[𝓝 y] fun _ => 1 :=
        (show ∀ᶠ z in 𝓝 y, z < K from Iio_mem_nhds hy).mono fun z hz => hone z hz.le
      rw [he.deriv_eq, deriv_const]
    · have he : χ =ᶠ[𝓝 y] fun _ => 0 :=
        (show ∀ᶠ z in 𝓝 y, 2 * K < z from Ioi_mem_nhds hy).mono fun z hz => hzero z hz.le
      rw [he.deriv_eq, deriv_const]
  refine ⟨hfirst x hx, ?_⟩
  rcases hx with hx | hx
  · have he : deriv χ =ᶠ[𝓝 x] fun _ => 0 :=
      (show ∀ᶠ y in 𝓝 x, y < K from Iio_mem_nhds hx).mono fun y hy => hfirst y (Or.inl hy)
    rw [he.deriv_eq, deriv_const]
  · have he : deriv χ =ᶠ[𝓝 x] fun _ => 0 :=
      (show ∀ᶠ y in 𝓝 x, 2 * K < y from Ioi_mem_nhds hx).mono fun y hy => hfirst y (Or.inr hy)
    rw [he.deriv_eq, deriv_const]

/-- The two time derivatives of the low cutoff are uniformly bounded, with one and
two powers of the slow rate. The constant depends only on the fixed cutoff profile
and on its threshold. -/
theorem exists_abs_timeDerivs_carrierP_le {χ : ℝ → ℝ} {K : ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ) (ξ : E),
      |deriv (fun t => carrierP χ (carrierScale h δ t) ξ) a| ≤ C * |δ| ∧
      |deriv (deriv (fun t => carrierP χ (carrierScale h δ t) ξ)) a| ≤ C * δ ^ 2 := by
  let f : ℝ → ℝ := fun x => |deriv χ x * x| + |deriv (deriv χ) x * x ^ 2|
  have hd₁ : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hd₂ : ContDiff ℝ 0 (deriv (deriv χ)) := hd₁.deriv'
  have hf : Continuous f := (hd₁.continuous.mul continuous_id).abs.add
    (hd₂.continuous.mul (continuous_id.pow 2)).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (f := f) (K := Icc K (2 * K)) hf.continuousOn
  refine ⟨max B 0, le_max_right .., fun h δ a ξ => ?_⟩
  let x := carrierScale h δ a * japaneseBracket ξ
  rw [deriv_carrierP (hχ.differentiable (by norm_num)), deriv_deriv_carrierP hχ]
  change |deriv χ x * (-δ * x)| ≤ max B 0 * |δ| ∧
    |δ ^ 2 * (deriv (deriv χ) x * x ^ 2 + deriv χ x * x)| ≤ max B 0 * δ ^ 2
  have hfx : f x ≤ max B 0 := by
    by_cases hx : x ∈ Icc K (2 * K)
    · exact (hB (mem_image_of_mem f hx)).trans (le_max_left ..)
    · have hout : x < K ∨ 2 * K < x := by
        by_cases hlow : K ≤ x
        · exact Or.inr (lt_of_not_ge fun hhigh => hx ⟨hlow, hhigh⟩)
        · exact Or.inl (lt_of_not_ge hlow)
      obtain ⟨h₁, h₂⟩ := deriv_zero_on_cutoff_exterior hone hzero hout
      simpa only [f, h₁, h₂, zero_mul, abs_zero, add_zero] using (le_max_right B 0)
  constructor
  · rw [show deriv χ x * (-δ * x) = (deriv χ x * x) * -δ by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (abs_nonneg (deriv (deriv χ) x * x ^ 2))).trans hfx)
      (abs_nonneg δ)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (max B 0)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (abs_add_le _ _).trans (by simpa only [f, add_comm] using hfx)

/-- The two slow time derivatives vanish off the transition of the low cutoff. -/
theorem timeDerivs_carrierP_eq_zero {χ : ℝ → ℝ} {K : ℝ} (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    {h δ a : ℝ} {ξ : E}
    (hx : carrierScale h δ a * japaneseBracket ξ < K ∨
      2 * K < carrierScale h δ a * japaneseBracket ξ) :
    deriv (fun t => carrierP χ (carrierScale h δ t) ξ) a = 0 ∧
      deriv (deriv (fun t => carrierP χ (carrierScale h δ t) ξ)) a = 0 := by
  obtain ⟨h₁, h₂⟩ := deriv_zero_on_cutoff_exterior hone hzero hx
  rw [deriv_carrierP (hχ.differentiable (by norm_num)), deriv_deriv_carrierP hχ]
  simp only [h₁, h₂, zero_mul, add_zero, mul_zero, and_self]

section SpaceTime

variable [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure (ℝ × E)} {w : ℝ × E → F} {H : ℝ → ℝ}

omit [NormedAddCommGroup E] [BorelSpace E] in
private theorem carrier_memLp_of_abs_le {m n : ℝ × E → ℝ} {C : ℝ}
    (hm : Measurable m) (hw : AEStronglyMeasurable w μ) (hC : 0 ≤ C)
    (hn : MemLp (fun z => n z • w z) 2 μ) (hb : ∀ᵐ z ∂μ, |m z| ≤ C * |n z|) :
    MemLp (fun z => m z • w z) 2 μ ∧
      lpNorm (fun z => m z • w z) 2 μ ≤ C * lpNorm (fun z => n z • w z) 2 μ := by
  have hmw := hm.aestronglyMeasurable.smul hw
  have hscaled := hn.const_smul C
  have hnorm : ∀ᵐ z ∂μ, ‖m z • w z‖ ≤ ‖(C • fun y => n y • w y) z‖ :=
    hb.mono fun z hz => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  refine ⟨hscaled.mono hmw hnorm, ?_⟩
  calc
    _ ≤ lpNorm (C • fun z => n z • w z) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hscaled.eLpNorm_ne_top (eLpNorm_mono_ae hmw hnorm)
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖C‖ * _ = _
      rw [Real.norm_of_nonneg hC]

private theorem measurable_bracket_snd :
    Measurable (fun z : ℝ × E => japaneseBracket z.2) :=
  lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd

private theorem measurable_carrierP {χ : ℝ → ℝ} (hχ : Measurable χ) (hH : Measurable H) :
    Measurable (fun z : ℝ × E => carrierP χ (H z.1) z.2) :=
  hχ.comp ((hH.comp measurable_fst).mul measurable_bracket_snd)

private theorem measurable_carrierQ (hH : Measurable H) :
    Measurable (fun z : ℝ × E => carrierQ (H z.1) z.2) := by
  have hd : Measurable (fun z : ℝ × E => Real.sqrt (1 + (H z.1 * japaneseBracket z.2) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.add (((hH.comp measurable_fst).mul measurable_bracket_snd).pow_const 2))
  exact measurable_bracket_snd.div hd

private theorem measurable_carrierR (hH : Measurable H) :
    Measurable (fun z : ℝ × E => carrierR (H z.1) z.2) :=
  (hH.comp measurable_fst).mul (measurable_carrierQ hH)

/-- The `q₀` norm is bounded by the spatial `H¹` norm on space-time Fourier data. -/
theorem memLp_carrierQ_of_bracket (hH : Measurable H) (hw : AEStronglyMeasurable w μ)
    (hq : MemLp (fun z => japaneseBracket z.2 • w z) 2 μ) :
    MemLp (fun z => carrierQ (H z.1) z.2 • w z) 2 μ ∧
      lpNorm (fun z => carrierQ (H z.1) z.2 • w z) 2 μ ≤
        lpNorm (fun z => japaneseBracket z.2 • w z) 2 μ := by
  have hm := measurable_carrierQ (E := E) hH
  simpa only [one_mul] using carrier_memLp_of_abs_le hm hw zero_le_one hq
    (Eventually.of_forall fun z => by
      have hqz := carrierQ_pos_le_bracket (H z.1) z.2
      simpa only [one_mul, abs_of_nonneg hqz.1.le, abs_of_nonneg (japaneseBracket_pos z.2).le]
        using hqz.2)

/-- The low cutoff in spatial `H¹` is controlled in space-time by `q₀`. -/
theorem memLp_bracket_carrierP_of_carrierQ {χ : ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1) (hw : AEStronglyMeasurable w μ)
    (hq : MemLp (fun z => carrierQ (H z.1) z.2 • w z) 2 μ) :
    MemLp (fun z => (japaneseBracket z.2 * carrierP χ (H z.1) z.2) • w z) 2 μ ∧
      lpNorm (fun z => (japaneseBracket z.2 * carrierP χ (H z.1) z.2) • w z) 2 μ ≤
        Real.sqrt (1 + (2 * K) ^ 2) * lpNorm (fun z => carrierQ (H z.1) z.2 • w z) 2 μ := by
  refine carrier_memLp_of_abs_le (measurable_bracket_snd.mul (measurable_carrierP hχ hH))
    hw (Real.sqrt_nonneg _) hq (hH₀.mono fun z hz => ?_)
  rw [abs_mul, abs_of_nonneg (japaneseBracket_pos z.2).le,
    abs_of_nonneg (carrierQ_pos_le_bracket (H z.1) z.2).1.le]
  exact bracket_abs_carrierP_le hz hK hbounded hzero z.2

/-- The complementary cutoff of the second amplitude is controlled by `q₀ H`
on space-time Fourier data. -/
theorem memLp_one_sub_carrierP_of_carrierR {χ : ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1)
    (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1) (hw : AEStronglyMeasurable w μ)
    (hr : MemLp (fun z => carrierR (H z.1) z.2 • w z) 2 μ) :
    MemLp (fun z => (1 - carrierP χ (H z.1) z.2) • w z) 2 μ ∧
      lpNorm (fun z => (1 - carrierP χ (H z.1) z.2) • w z) 2 μ ≤
        Real.sqrt 2 * lpNorm (fun z => carrierR (H z.1) z.2 • w z) 2 μ := by
  refine carrier_memLp_of_abs_le (measurable_const.sub (measurable_carrierP hχ hH))
    hw (Real.sqrt_nonneg _) hr (hH₀.mono fun z hz => ?_)
  have hrz : 0 ≤ carrierR (H z.1) z.2 :=
    mul_nonneg hz (carrierQ_pos_le_bracket (H z.1) z.2).1.le
  rw [abs_of_nonneg hrz]
  exact abs_one_sub_carrierP_le hz hK hbounded hone z.2

/-- The complementary cutoff of the first amplitude costs at most `√2 h` times its
`q₀` norm when the varying scale is at most `h` on the integration domain. -/
theorem memLp_one_sub_carrierP_of_carrierQ {χ : ℝ → ℝ} {h K : ℝ}
    (hh : 0 ≤ h) (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1)
    (hH : Measurable H) (hHh : ∀ᵐ z ∂μ, H z.1 ∈ Icc 0 h) (hw : AEStronglyMeasurable w μ)
    (hq : MemLp (fun z => carrierQ (H z.1) z.2 • w z) 2 μ) :
    MemLp (fun z => (1 - carrierP χ (H z.1) z.2) • w z) 2 μ ∧
      lpNorm (fun z => (1 - carrierP χ (H z.1) z.2) • w z) 2 μ ≤
        (Real.sqrt 2 * h) * lpNorm (fun z => carrierQ (H z.1) z.2 • w z) 2 μ := by
  refine carrier_memLp_of_abs_le (measurable_const.sub (measurable_carrierP hχ hH))
    hw (mul_nonneg (Real.sqrt_nonneg _) hh) hq (hHh.mono fun z hz => ?_)
  rw [abs_of_nonneg (carrierQ_pos_le_bracket (H z.1) z.2).1.le]
  exact abs_one_sub_carrierP_le_scale hz.1 hz.2 hK hbounded hone z.2

/-- The scaled squared cutoff maps spatial `L²` to `H¹` uniformly in time. -/
theorem memLp_bracket_scale_carrierP_sq {χ : ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1) (hw : MemLp w 2 μ) :
    MemLp (fun z => (japaneseBracket z.2 * (H z.1 * carrierP χ (H z.1) z.2 ^ 2)) • w z) 2 μ ∧
      lpNorm (fun z => (japaneseBracket z.2 * (H z.1 * carrierP χ (H z.1) z.2 ^ 2)) • w z) 2 μ ≤
        2 * K * lpNorm w 2 μ := by
  have hm : Measurable (fun z : ℝ × E =>
      japaneseBracket z.2 * (H z.1 * carrierP χ (H z.1) z.2 ^ 2)) :=
    measurable_bracket_snd.mul
    ((hH.comp measurable_fst).mul ((measurable_carrierP (E := E) hχ hH).pow_const 2))
  have hin : MemLp (fun z => (1 : ℝ) • w z) 2 μ := by simpa only [one_smul] using hw
  simpa only [one_smul] using carrier_memLp_of_abs_le hm hw.aestronglyMeasurable
    (by linarith : 0 ≤ 2 * K) hin (hH₀.mono fun z hz => by
      rw [abs_of_nonneg (mul_nonneg (japaneseBracket_pos z.2).le
        (mul_nonneg hz (sq_nonneg _))), abs_one, mul_one]
      exact bracket_mul_carrierP_sq_le hz hK hbounded hzero z.2)

/-- The scaled squared cutoff maps spatial `H⁻¹` to `L²` uniformly in time. -/
theorem memLp_scale_carrierP_sq_of_inv_bracket {χ : ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbounded : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1) (hw : AEStronglyMeasurable w μ)
    (hin : MemLp (fun z => (japaneseBracket z.2)⁻¹ • w z) 2 μ) :
    MemLp (fun z => (H z.1 * carrierP χ (H z.1) z.2 ^ 2) • w z) 2 μ ∧
      lpNorm (fun z => (H z.1 * carrierP χ (H z.1) z.2 ^ 2) • w z) 2 μ ≤
        2 * K * lpNorm (fun z => (japaneseBracket z.2)⁻¹ • w z) 2 μ := by
  have hm := (hH.comp measurable_fst).mul ((measurable_carrierP (E := E) hχ hH).pow_const 2)
  refine carrier_memLp_of_abs_le hm hw (by linarith : 0 ≤ 2 * K) hin (hH₀.mono fun z hz => ?_)
  have hb := japaneseBracket_pos z.2
  rw [abs_of_nonneg (mul_nonneg hz (sq_nonneg _)), abs_of_nonneg (inv_nonneg.mpr hb.le),
    ← div_eq_mul_inv, le_div_iff₀ hb, mul_comm _ (japaneseBracket z.2)]
  exact bracket_mul_carrierP_sq_le hz hK hbounded hzero z.2

/-- The bounded saturation acts contractively on space-time Fourier data in `L²`. -/
theorem memLp_carrierR_of_memLp (hH : Measurable H)
    (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1) (hw : MemLp w 2 μ) :
    MemLp (fun z => carrierR (H z.1) z.2 • w z) 2 μ ∧
      lpNorm (fun z => carrierR (H z.1) z.2 • w z) 2 μ ≤ lpNorm w 2 μ := by
  have hin : MemLp (fun z => (1 : ℝ) • w z) 2 μ := by simpa only [one_smul] using hw
  simpa only [one_smul, one_mul] using
    carrier_memLp_of_abs_le (measurable_carrierR hH) hw.aestronglyMeasurable zero_le_one
      hin (hH₀.mono fun z hz => by
        have hr : 0 ≤ carrierR (H z.1) z.2 :=
          mul_nonneg hz (carrierQ_pos_le_bracket (H z.1) z.2).1.le
        rw [abs_of_nonneg hr, abs_one, mul_one]
        exact (carrierR_compare hz z.2).2.trans (min_le_left ..))

/-- The saturation is bounded by the truncated weight in the space-time `L²` norm. -/
theorem memLp_carrierR_of_min (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1)
    (hw : AEStronglyMeasurable w μ)
    (hin : MemLp (fun z => min 1 (H z.1 * japaneseBracket z.2) • w z) 2 μ) :
    MemLp (fun z => carrierR (H z.1) z.2 • w z) 2 μ ∧
      lpNorm (fun z => carrierR (H z.1) z.2 • w z) 2 μ ≤
        lpNorm (fun z => min 1 (H z.1 * japaneseBracket z.2) • w z) 2 μ := by
  have hb : ∀ᵐ z : ℝ × E ∂μ, |carrierR (H z.1) z.2| ≤
      1 * |min 1 (H z.1 * japaneseBracket z.2)| := hH₀.mono fun z hz => by
    have hr : 0 ≤ carrierR (H z.1) z.2 :=
      mul_nonneg hz (carrierQ_pos_le_bracket (H z.1) z.2).1.le
    have hm := le_min zero_le_one (mul_nonneg hz (japaneseBracket_pos z.2).le)
    rw [abs_of_nonneg hr, abs_of_nonneg hm, one_mul]
    exact (carrierR_compare hz z.2).2
  simpa only [one_mul] using
    carrier_memLp_of_abs_le (measurable_carrierR hH) hw zero_le_one hin hb

/-- The truncated weight is bounded by `√2` times the saturation in the space-time `L²` norm. -/
theorem memLp_min_of_carrierR (hH : Measurable H) (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1)
    (hw : AEStronglyMeasurable w μ)
    (hin : MemLp (fun z => carrierR (H z.1) z.2 • w z) 2 μ) :
    MemLp (fun z => min 1 (H z.1 * japaneseBracket z.2) • w z) 2 μ ∧
      lpNorm (fun z => min 1 (H z.1 * japaneseBracket z.2) • w z) 2 μ ≤
        Real.sqrt 2 * lpNorm (fun z => carrierR (H z.1) z.2 • w z) 2 μ := by
  have hm : Measurable (fun z : ℝ × E => min 1 (H z.1 * japaneseBracket z.2)) :=
    measurable_const.min ((hH.comp measurable_fst).mul measurable_bracket_snd)
  refine carrier_memLp_of_abs_le hm hw (Real.sqrt_nonneg _) hin (hH₀.mono fun z hz => ?_)
  have hr : 0 ≤ carrierR (H z.1) z.2 :=
    mul_nonneg hz (carrierQ_pos_le_bracket (H z.1) z.2).1.le
  have hmin := le_min zero_le_one (mul_nonneg hz (japaneseBracket_pos z.2).le)
  rw [abs_of_nonneg hr, abs_of_nonneg hmin]
  exact (carrierR_compare hz z.2).1

private theorem measurable_carrierScale (h δ : ℝ) : Measurable (carrierScale h δ) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable

/-- The slow derivative multipliers of `q₀` have relative space-time `L²` bounds
with constants `|δ|` and `2δ²`. -/
theorem memLp_timeDerivs_carrierQ {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hq : MemLp (fun z => carrierQ (carrierScale h δ z.1) z.2 • w z) 2 μ) :
    let d₁ := fun z : ℝ × E => deriv (fun t => carrierQ (carrierScale h δ t) z.2) z.1 • w z
    let d₂ := fun z : ℝ × E => deriv (deriv (fun t => carrierQ (carrierScale h δ t) z.2)) z.1 • w z
    let f := fun z => carrierQ (carrierScale h δ z.1) z.2 • w z
    (MemLp d₁ 2 μ ∧ lpNorm d₁ 2 μ ≤ |δ| * lpNorm f 2 μ) ∧
      (MemLp d₂ 2 μ ∧ lpNorm d₂ 2 μ ≤ (2 * δ ^ 2) * lpNorm f 2 μ) := by
  have hmQ := measurable_carrierQ (E := E) (measurable_carrierScale h δ)
  have hmR := measurable_carrierR (E := E) (measurable_carrierScale h δ)
  have hm₁ : Measurable (fun z : ℝ × E =>
      deriv (fun t => carrierQ (carrierScale h δ t) z.2) z.1) := by
    simp_rw [(hasDerivAt_carrierQ h δ _ _).deriv]
    exact ((measurable_const (a := δ)).mul hmQ).mul (hmR.pow_const 2)
  have hm₂ : Measurable (fun z : ℝ × E =>
      deriv (deriv (fun t => carrierQ (carrierScale h δ t) z.2)) z.1) := by
    simp_rw [deriv_deriv_carrierQ]
    exact (((measurable_const (a := δ ^ 2)).mul hmQ).mul (hmR.pow_const 2)).mul
      (((measurable_const (a := (3 : ℝ))).mul (hmR.pow_const 2)).sub
        (measurable_const (a := (2 : ℝ))))
  refine ⟨carrier_memLp_of_abs_le hm₁ hw (abs_nonneg _) hq ?_,
    carrier_memLp_of_abs_le hm₂ hw (by positivity) hq ?_⟩ <;>
    apply Eventually.of_forall
  · intro z
    rw [abs_of_nonneg (carrierQ_pos_le_bracket _ z.2).1.le]
    exact (abs_timeDerivs_carrierQ_le hh δ z.1 z.2).1
  · intro z
    rw [abs_of_nonneg (carrierQ_pos_le_bracket _ z.2).1.le]
    exact (abs_timeDerivs_carrierQ_le hh δ z.1 z.2).2

/-- The slow derivative multipliers of `H q₀` have relative space-time `L²` bounds
with constants `|δ|` and `2δ²`. -/
theorem memLp_timeDerivs_carrierR {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hr : MemLp (fun z => carrierR (carrierScale h δ z.1) z.2 • w z) 2 μ) :
    let d₁ := fun z : ℝ × E => deriv (fun t => carrierR (carrierScale h δ t) z.2) z.1 • w z
    let d₂ := fun z : ℝ × E => deriv (deriv (fun t => carrierR (carrierScale h δ t) z.2)) z.1 • w z
    let f := fun z => carrierR (carrierScale h δ z.1) z.2 • w z
    (MemLp d₁ 2 μ ∧ lpNorm d₁ 2 μ ≤ |δ| * lpNorm f 2 μ) ∧
      (MemLp d₂ 2 μ ∧ lpNorm d₂ 2 μ ≤ (2 * δ ^ 2) * lpNorm f 2 μ) := by
  have hmR := measurable_carrierR (E := E) (measurable_carrierScale h δ)
  have hmS := (measurable_const (a := (1 : ℝ))).sub (hmR.pow_const 2)
  have hm₁ : Measurable (fun z : ℝ × E =>
      deriv (fun t => carrierR (carrierScale h δ t) z.2) z.1) := by
    simp_rw [(hasDerivAt_carrierR h δ _ _).deriv]
    exact ((measurable_const (a := -δ)).mul hmR).mul hmS
  have hm₂ : Measurable (fun z : ℝ × E =>
      deriv (deriv (fun t => carrierR (carrierScale h δ t) z.2)) z.1) := by
    simp_rw [deriv_deriv_carrierR]
    exact (((measurable_const (a := δ ^ 2)).mul hmR).mul hmS).mul
      ((measurable_const (a := (1 : ℝ))).sub
        ((measurable_const (a := (3 : ℝ))).mul (hmR.pow_const 2)))
  have hr₀ (z : ℝ × E) : 0 ≤ carrierR (carrierScale h δ z.1) z.2 :=
    mul_nonneg (mul_nonneg hh (Real.exp_pos _).le) (carrierQ_pos_le_bracket _ z.2).1.le
  refine ⟨carrier_memLp_of_abs_le hm₁ hw (abs_nonneg _) hr ?_,
    carrier_memLp_of_abs_le hm₂ hw (by positivity) hr ?_⟩ <;>
    apply Eventually.of_forall
  · intro z
    rw [abs_of_nonneg (hr₀ z)]
    exact (abs_timeDerivs_carrierR_le hh δ z.1 z.2).1
  · intro z
    rw [abs_of_nonneg (hr₀ z)]
    exact (abs_timeDerivs_carrierR_le hh δ z.1 z.2).2

/-- The moving cutoff's slow derivative multipliers have space-time `L²` bounds
with constants proportional to `|δ|` and `δ²`. -/
theorem exists_memLp_timeDerivs_carrierP {χ : ℝ → ℝ} {K : ℝ} (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ : ℝ) (w : ℝ × E → F) (μ : Measure (ℝ × E)),
      MemLp w 2 μ →
      let d₁ := fun z : ℝ × E => deriv (fun t => carrierP χ (carrierScale h δ t) z.2) z.1 • w z
      let d₂ := fun z : ℝ × E =>
        deriv (deriv (fun t => carrierP χ (carrierScale h δ t) z.2)) z.1 • w z
      (MemLp d₁ 2 μ ∧ lpNorm d₁ 2 μ ≤ (C * |δ|) * lpNorm w 2 μ) ∧
        (MemLp d₂ 2 μ ∧ lpNorm d₂ 2 μ ≤ (C * δ ^ 2) * lpNorm w 2 μ) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_timeDerivs_carrierP_le (E := E) hχ hone hzero
  refine ⟨C, hC, fun h δ w μ hw => ?_⟩
  let x : ℝ × E → ℝ := fun z => carrierScale h δ z.1 * japaneseBracket z.2
  have hx : Measurable x :=
    ((measurable_carrierScale h δ).comp measurable_fst).mul measurable_bracket_snd
  have hd₁ : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hd₂ : ContDiff ℝ 0 (deriv (deriv χ)) := hd₁.deriv'
  have hm₁ : Measurable (fun z : ℝ × E =>
      deriv (fun t => carrierP χ (carrierScale h δ t) z.2) z.1) := by
    simp_rw [deriv_carrierP (hχ.differentiable (by norm_num))]
    exact (hd₁.continuous.measurable.comp hx).mul ((measurable_const (a := -δ)).mul hx)
  have hm₂ : Measurable (fun z : ℝ × E =>
      deriv (deriv (fun t => carrierP χ (carrierScale h δ t) z.2)) z.1) := by
    simp_rw [deriv_deriv_carrierP hχ]
    exact (measurable_const (a := δ ^ 2)).mul
      (((hd₂.continuous.measurable.comp hx).mul (hx.pow_const 2)).add
        ((hd₁.continuous.measurable.comp hx).mul hx))
  have hin : MemLp (fun z => (1 : ℝ) • w z) 2 μ := by simpa only [one_smul] using hw
  have h₁ := carrier_memLp_of_abs_le hm₁ hw.aestronglyMeasurable
    (mul_nonneg hC (abs_nonneg δ)) hin
    (Eventually.of_forall fun z => by
      simpa only [abs_one, mul_one] using (hbound h δ z.1 z.2).1)
  have h₂ := carrier_memLp_of_abs_le hm₂ hw.aestronglyMeasurable
    (mul_nonneg hC (sq_nonneg δ)) hin
    (Eventually.of_forall fun z => by
      simpa only [abs_one, mul_one] using (hbound h δ z.1 z.2).2)
  exact ⟨by simpa only [one_smul] using h₁, by simpa only [one_smul] using h₂⟩

end SpaceTime

end NLW

module

public import NLW.Scalar.WienerSeries
public import NLW.Scalar.RiccatiCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The cutoff Riccati map in the Wiener algebra (Section 8.8, Lemma 8.12)

The index `j` denotes Fourier frequency `2j`. The nonlinear input is formed
in the full algebra before the inverse symbol cuts off the output frequencies.
-/

public section

namespace NLW

/-- The Fourier coefficients of `i V (1 + g)^2 / (2k)`. -/
@[expose] noncomputable def riccatiInput (V : ℤ → ℂ) (k : ℝ) (g : ℤ → ℂ) : ℤ → ℂ :=
  (Complex.I / (2 * (k : ℂ))) •
    wienerConv V (wienerConv (Pi.single (0 : ℤ) 1 + g) (Pi.single (0 : ℤ) 1 + g))

/-- Apply the cutoff inverse to the nonlinear input at each even Fourier frequency. -/
@[expose] noncomputable def riccatiMap (V : ℤ → ℂ) (k : ℝ) (g : ℤ → ℂ) (j : ℤ) : ℂ :=
  riccatiMultiplier (2 * (j : ℝ)) k * riccatiInput V k g j

variable {a k : ℝ} {V g h : ℤ → ℂ}

/-- The map vanishes at and beyond the cutoff edge, including at resonance. -/
theorem riccatiMap_eq_zero (V g : ℤ → ℂ) {j : ℤ} (hk : 0 < k)
    (hj : 3 * k / 4 ≤ |(j : ℝ)|) : riccatiMap V k g j = 0 := by
  have hcut : 3 / 2 ≤ |2 * (j : ℝ) / k| := by
    rw [abs_div, abs_of_pos hk, le_div_iff₀ hk, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hj]
  simp only [riccatiMap, riccatiMultiplier, riccatiCutoff_eq_zero hcut, Complex.ofReal_zero,
    zero_div, zero_mul]

/-- Only finitely many Fourier modes remain after applying the cutoff inverse. -/
theorem finite_support_riccatiMap (V g : ℤ → ℂ) (hk : 0 < k) :
    (Function.support (riccatiMap V k g)).Finite := by
  obtain ⟨N, hN⟩ := exists_int_gt (3 * k / 4)
  refine (Set.finite_Icc (-N) N).subset ?_
  intro j hj
  have hb : |(j : ℝ)| < 3 * k / 4 := lt_of_not_ge fun hj' =>
    hj (riccatiMap_eq_zero V g hk hj')
  have hbounds := abs_lt.mp (hb.trans hN)
  exact ⟨Int.cast_le.mp (by simpa only [Int.cast_neg] using hbounds.1.le),
    Int.cast_le.mp hbounds.2.le⟩

/-- Finite Fourier support yields weighted summability at every rate. -/
theorem wienerSummable_riccatiMap (a : ℝ) (V g : ℤ → ℂ) (hk : 0 < k) :
    WienerSummable a (riccatiMap V k g) := by
  classical
  have hf := finite_support_riccatiMap V g hk
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro j hj
  have hz : riccatiMap V k g j = 0 := by
    by_contra hne
    exact hj (hf.mem_toFinset.mpr hne)
  rw [hz, norm_zero, mul_zero]

/-- The input is weighted summable before the cutoff is applied. -/
theorem wienerSummable_riccatiInput (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hg : WienerSummable a g) : WienerSummable a (riccatiInput V k g) := by
  have hu := (wienerSummable_single_zero a (1 : ℂ)).add hg
  exact (hV.conv (hu.conv hu ha) ha).smul _

/-- The cutoff inverse is bounded by `2 / k` at every real frequency. -/
theorem norm_riccatiMultiplier_le (hk : 0 < k) (x : ℝ) :
    ‖riccatiMultiplier x k‖ ≤ 2 / k := by
  by_cases hx : 3 / 2 ≤ |x / k|
  · simp only [riccatiMultiplier, riccatiCutoff_eq_zero hx, Complex.ofReal_zero, zero_div,
      norm_zero]
    exact div_nonneg (by norm_num) hk.le
  · have hx' := lt_of_not_ge hx
    rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk] at hx'
    have hgap : k / 2 ≤ 2 * k - x := by linarith only [le_abs_self x, hx']
    have hgap' : 0 < 2 * k - x := by linarith only [hgap, hk]
    have hden : |x - 2 * k| = 2 * k - x := by
      rw [abs_of_neg (sub_neg.mpr (sub_pos.mp hgap'))]
      ring
    have hhalf : 0 < k / 2 := by linarith only [hk]
    rw [riccatiMultiplier, norm_div, norm_mul, Complex.norm_I, one_mul,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hden,
      abs_of_nonneg (riccatiCutoff_nonneg _)]
    calc
      _ ≤ 1 / (2 * k - x) := div_le_div_of_nonneg_right (riccatiCutoff_le_one _) hgap'.le
      _ ≤ 1 / (k / 2) := (div_le_div_iff_of_pos_left zero_lt_one hgap' hhalf).mpr hgap
      _ = 2 / k := by ring

private theorem norm_riccati_scalar (hk : 0 < k) :
    ‖Complex.I / (2 * (k : ℂ))‖ = 1 / (2 * k) := by
  rw [norm_div, Complex.norm_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hk.le)]

private theorem wienerNorm_mul_symbol_le {m f : ℤ → ℂ} {C : ℝ}
    (hm : ∀ j, ‖m j‖ ≤ C) (hf : WienerSummable a f) :
    wienerNorm a (fun j => m j * f j) ≤ C * wienerNorm a f := by
  have hpoint (j : ℤ) : wienerWeight a j * ‖m j * f j‖ ≤ C * (wienerWeight a j * ‖f j‖) := by
    rw [norm_mul, mul_left_comm (wienerWeight a j)]
    exact mul_le_mul_of_nonneg_right (hm j)
      (mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _))
  have hmajorant := Summable.mul_left C hf
  have hsum := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg (m j * f j))) hpoint hmajorant
  exact (hsum.tsum_le_tsum hpoint hmajorant).trans_eq (hf.tsum_mul_left C)

private theorem wienerNorm_riccati_operator_le {f : ℤ → ℂ}
    (ha : 0 ≤ a) (hk : 0 < k) (hV : WienerSummable a V) (hf : WienerSummable a f) :
    wienerNorm a (fun j => riccatiMultiplier (2 * (j : ℝ)) k *
      ((Complex.I / (2 * (k : ℂ))) • wienerConv V f) j) ≤
      (wienerNorm a V / k ^ 2) * wienerNorm a f := by
  have hconv := hV.conv hf ha
  have hscale : 0 ≤ (2 / k) * (1 / (2 * k)) :=
    mul_nonneg (div_nonneg (by norm_num) hk.le)
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) hk.le))
  calc
    _ ≤ (2 / k) * wienerNorm a ((Complex.I / (2 * (k : ℂ))) • wienerConv V f) :=
      wienerNorm_mul_symbol_le (fun j => norm_riccatiMultiplier_le hk (2 * (j : ℝ)))
        (hconv.smul _)
    _ = ((2 / k) * (1 / (2 * k))) * wienerNorm a (wienerConv V f) := by
      rw [wienerNorm_smul hconv, norm_riccati_scalar hk, mul_assoc]
    _ ≤ ((2 / k) * (1 / (2 * k))) * (wienerNorm a V * wienerNorm a f) :=
      mul_le_mul_of_nonneg_left (wienerNorm_conv_le ha hV hf) hscale
    _ = _ := by
      field_simp [hk.ne']

private theorem wienerNorm_one_add_le (hg : WienerSummable a g) :
    wienerNorm a (Pi.single (0 : ℤ) 1 + g) ≤ 1 + wienerNorm a g := by
  simpa only [wienerNorm_single_zero, norm_one] using
    wienerNorm_add_le (wienerSummable_single_zero a (1 : ℂ)) hg

/-- The map has quadratic growth in the input norm and gains two powers of the scale. -/
theorem wienerNorm_riccatiMap_le (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) :
    wienerNorm a (riccatiMap V k g) ≤
      (wienerNorm a V / k ^ 2) * (1 + wienerNorm a g) ^ 2 := by
  let u := Pi.single (0 : ℤ) 1 + g
  have hu : WienerSummable a u := (wienerSummable_single_zero a (1 : ℂ)).add hg
  have hscale : 0 ≤ wienerNorm a V / k ^ 2 :=
    div_nonneg (wienerNorm_nonneg a V) (sq_nonneg k)
  calc
    _ ≤ (wienerNorm a V / k ^ 2) * wienerNorm a (wienerConv u u) :=
      wienerNorm_riccati_operator_le ha hk hV (hu.conv hu ha)
    _ ≤ (wienerNorm a V / k ^ 2) * (wienerNorm a u * wienerNorm a u) :=
      mul_le_mul_of_nonneg_left (wienerNorm_conv_le ha hu hu) hscale
    _ ≤ _ := by
      rw [pow_two (1 + wienerNorm a g)]
      exact mul_le_mul_of_nonneg_left
        (mul_self_le_mul_self (wienerNorm_nonneg a u) (wienerNorm_one_add_le hg)) hscale

private theorem wienerNorm_conv_square_sub_le {u v : ℤ → ℂ} (ha : 0 ≤ a)
    (hu : WienerSummable a u) (hv : WienerSummable a v) :
    wienerNorm a (wienerConv u u - wienerConv v v) ≤
      (wienerNorm a u + wienerNorm a v) * wienerNorm a (u - v) := by
  have hd := hu.sub hv
  have hsub : wienerConv u u - wienerConv v v =
      wienerConv (u - v) u + wienerConv v (u - v) := by
    rw [wienerConv_sub_left ha hu hv hu, wienerConv_sub_right ha hv hu hv,
      sub_add_sub_cancel]
  rw [hsub]
  calc
    _ ≤ wienerNorm a (wienerConv (u - v) u) + wienerNorm a (wienerConv v (u - v)) :=
      wienerNorm_add_le (hd.conv hu ha) (hv.conv hd ha)
    _ ≤ wienerNorm a (u - v) * wienerNorm a u + wienerNorm a v * wienerNorm a (u - v) :=
      add_le_add (wienerNorm_conv_le ha hd hu) (wienerNorm_conv_le ha hv hd)
    _ = _ := by ring

/-- The quadratic difference estimate gives an explicit Lipschitz bound. -/
theorem wienerNorm_riccatiMap_sub_le (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hh : WienerSummable a h) :
    wienerNorm a (riccatiMap V k g - riccatiMap V k h) ≤
      ((wienerNorm a V / k ^ 2) * (2 + wienerNorm a g + wienerNorm a h)) *
        wienerNorm a (g - h) := by
  let u := Pi.single (0 : ℤ) 1 + g
  let v := Pi.single (0 : ℤ) 1 + h
  have hu : WienerSummable a u := (wienerSummable_single_zero a (1 : ℂ)).add hg
  have hv : WienerSummable a v := (wienerSummable_single_zero a (1 : ℂ)).add hh
  have huv : u - v = g - h := by
    dsimp only [u, v]
    exact add_sub_add_left_eq_sub _ _ _
  have hscale : 0 ≤ wienerNorm a V / k ^ 2 :=
    div_nonneg (wienerNorm_nonneg a V) (sq_nonneg k)
  have hsum : wienerNorm a u + wienerNorm a v ≤ 2 + wienerNorm a g + wienerNorm a h := by
    linarith only [wienerNorm_one_add_le hg, wienerNorm_one_add_le hh]
  have hmap : riccatiMap V k g - riccatiMap V k h =
      fun j : ℤ => riccatiMultiplier (2 * (j : ℝ)) k *
        ((Complex.I / (2 * (k : ℂ))) • wienerConv V (wienerConv u u - wienerConv v v)) j := by
    rw [wienerConv_sub_right ha hV (hu.conv hu ha) (hv.conv hv ha), smul_sub]
    funext j
    simp only [riccatiMap, riccatiInput, u, v, Pi.sub_apply, mul_sub]
  rw [hmap]
  calc
    _ ≤ (wienerNorm a V / k ^ 2) * wienerNorm a (wienerConv u u - wienerConv v v) :=
      wienerNorm_riccati_operator_le ha hk hV ((hu.conv hu ha).sub (hv.conv hv ha))
    _ ≤ (wienerNorm a V / k ^ 2) *
        ((wienerNorm a u + wienerNorm a v) * wienerNorm a (u - v)) :=
      mul_le_mul_of_nonneg_left (wienerNorm_conv_square_sub_le ha hu hv) hscale
    _ ≤ _ := by
      rw [huv, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsum (wienerNorm_nonneg a (g - h))) hscale

/-- The image of the closed unit ball has norm at most `4 ‖V‖ₐ / k²`. -/
theorem wienerNorm_riccatiMap_le_of_le_one (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1) :
    wienerNorm a (riccatiMap V k g) ≤ 4 * wienerNorm a V / k ^ 2 := by
  have hsq : (1 + wienerNorm a g) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (by linarith only [wienerNorm_nonneg a g]) (by linarith only [hgn])
  calc
    _ ≤ (wienerNorm a V / k ^ 2) * (1 + wienerNorm a g) ^ 2 :=
      wienerNorm_riccatiMap_le ha hk hV hg
    _ ≤ (wienerNorm a V / k ^ 2) * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg (wienerNorm_nonneg a V) (sq_nonneg k))
    _ = _ := by ring

/-- The cutoff Riccati map preserves the closed unit ball at sufficiently large scale. -/
theorem wienerNorm_riccatiMap_le_one (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1)
    (hlarge : 4 * wienerNorm a V ≤ k ^ 2) :
    wienerNorm a (riccatiMap V k g) ≤ 1 :=
  (wienerNorm_riccatiMap_le_of_le_one ha hk hV hg hgn).trans
    ((div_le_iff₀ (pow_pos hk 2)).mpr (by simpa only [one_mul] using hlarge))

/-- The map sends the closed unit ball of weighted summable sequences into itself. -/
theorem mapsTo_riccatiMap_unitBall (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hlarge : 4 * wienerNorm a V ≤ k ^ 2) :
    Set.MapsTo (riccatiMap V k) {g | WienerSummable a g ∧ wienerNorm a g ≤ 1}
      {g | WienerSummable a g ∧ wienerNorm a g ≤ 1} := by
  rintro g ⟨hg, hgn⟩
  exact ⟨wienerSummable_riccatiMap a V g hk, wienerNorm_riccatiMap_le_one ha hk hV hg hgn hlarge⟩

/-- On the closed unit ball, the map is Lipschitz with constant at most one half. -/
theorem wienerNorm_riccatiMap_sub_le_half (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hh : WienerSummable a h)
    (hgn : wienerNorm a g ≤ 1) (hhn : wienerNorm a h ≤ 1)
    (hlarge : 8 * wienerNorm a V ≤ k ^ 2) :
    wienerNorm a (riccatiMap V k g - riccatiMap V k h) ≤
      (1 / 2) * wienerNorm a (g - h) := by
  have hfactor : (wienerNorm a V / k ^ 2) * (2 + wienerNorm a g + wienerNorm a h) ≤ 1 / 2 := by
    calc
      _ ≤ (wienerNorm a V / k ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left (by linarith only [hgn, hhn])
          (div_nonneg (wienerNorm_nonneg a V) (sq_nonneg k))
      _ = 4 * wienerNorm a V / k ^ 2 := by ring
      _ ≤ _ := (div_le_iff₀ (pow_pos hk 2)).mpr (by linarith only [hlarge])
  exact (wienerNorm_riccatiMap_sub_le ha hk hV hg hh).trans
    (mul_le_mul_of_nonneg_right hfactor (wienerNorm_nonneg a (g - h)))

/-- The threshold `1 + 8 ‖V‖ₐ` ensures both unit-ball preservation and contraction. -/
theorem riccatiMap_scale_bounds (hlarge : 1 + 8 * wienerNorm a V ≤ k) :
    0 < k ∧ 4 * wienerNorm a V ≤ k ^ 2 ∧ 8 * wienerNorm a V ≤ k ^ 2 := by
  have hVnorm := wienerNorm_nonneg a V
  have hk : 1 ≤ k := by linarith only [hlarge, hVnorm]
  have hkk : k ≤ k ^ 2 := by
    simpa only [one_mul, ← pow_two] using
      (mul_le_mul_of_nonneg_right hk ((by norm_num : (0 : ℝ) ≤ 1).trans hk))
  exact ⟨by linarith only [hk], by linarith only [hlarge, hkk, hVnorm],
    by linarith only [hlarge, hkk]⟩

end NLW

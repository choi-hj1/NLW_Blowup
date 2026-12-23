module

public import NLW.Scalar.WeylOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Japanese bracket commutator multipliers for backward evolution -/

public section

namespace NLW

private theorem rpow_le_of_mul_bounds {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hab : a ≤ K * b) (hba : b ≤ K * a) (r : ℝ) :
    a ^ r ≤ K ^ |r| * b ^ r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, ← Real.mul_rpow hK.le hb.le]
    exact Real.rpow_le_rpow ha.le hab hr
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have h : b / K ≤ a := (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hba)
    calc
      a ^ r ≤ (b / K) ^ r := Real.rpow_le_rpow_of_nonpos (div_pos hb hK) h hr'
      _ = K ^ |r| * b ^ r := by
        rw [Real.div_rpow hb.le hK.le, abs_of_nonpos hr', Real.rpow_neg hK.le,
          div_eq_mul_inv, mul_comm]

/-- A real power of the Japanese bracket has a first difference of one lower order.
The mean value bound is applied to the real segment between the two bracket values.
The constant is `|l|`, and the bound holds for any real order and any normed additive group. -/
theorem abs_japaneseBracket_rpow_sub_le {E : Type*} [NormedAddCommGroup E]
    (l : ℝ) (ξ η : E) :
    |japaneseBracket ξ ^ l - japaneseBracket η ^ l| ≤
      |l| * ‖ξ - η‖ * japaneseBracket η ^ (l - 1) * (1 + ‖ξ - η‖) ^ |l - 1| := by
  let a := japaneseBracket ξ
  let b := japaneseBracket η
  let d := ‖ξ - η‖
  let m (t : ℝ) := b + t * (a - b)
  have hab : |a - b| ≤ d := by
    simpa only [a, b, d, add_sub_cancel] using abs_japaneseBracket_add_sub_le η (ξ - η)
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ m t := by
    have ha := one_le_japaneseBracket ξ
    have hb := one_le_japaneseBracket η
    have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr ha)
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb)
    change 1 ≤ b + t * (a - b)
    change 0 ≤ t * (a - 1) at h₁
    change 0 ≤ (1 - t) * (b - 1) at h₂
    linarith only [h₁, h₂]
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ m s ^ l) (l * m t ^ (l - 1) * (a - b)) t := by
    have hlinear : HasDerivAt m (a - b) t := by
      simpa only [m, one_mul] using ((hasDerivAt_id' t).mul_const (a - b)).const_add b
    exact (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le (hm t ht)).ne')).comp t
      hlinear
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖l * m t ^ (l - 1) * (a - b)‖ ≤ |l| * d * b ^ (l - 1) * (1 + d) ^ |l - 1| := by
    have hmt := hm t ⟨ht.1, ht.2.le⟩
    have hd : 0 ≤ d := norm_nonneg _
    have hnear : |m t - b| ≤ d := by
      rw [show m t - b = t * (a - b) by dsimp [m]; ring, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hab
    have hb : 1 ≤ b := one_le_japaneseBracket η
    have hforward : m t ≤ (1 + d) * b := by
      have h := mul_le_mul_of_nonneg_left hb hd
      linarith only [(abs_le.mp hnear).2, h]
    have hreverse : b ≤ (1 + d) * m t := by
      have h := mul_le_mul_of_nonneg_left hmt hd
      linarith only [(abs_le.mp hnear).1, h]
    have hp := rpow_le_of_mul_bounds (zero_lt_one.trans_le hmt) (zero_lt_one.trans_le hb)
      (by linarith only [hd]) hforward hreverse (l - 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc
      _ ≤ (|l| * ((1 + d) ^ |l - 1| * b ^ (l - 1))) * d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) hab (abs_nonneg _)
          (by positivity)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound
  simpa only [Real.norm_eq_abs, m, one_mul, zero_mul, add_zero, add_sub_cancel, a, b, d] using h

/-- The component multiplier of `[⟨D_y⟩^l, B · ∇ + (div B)/2]` before multiplication
by the Fourier coefficient of `B_i` at shift `ξ - η`. The Fourier convention is
`∂_i ↦ I ξ_i`, so the input frequency and the half-divergence give the midpoint. The transport terms
in the two remainder equations use the negative of this commutator. -/
@[expose] noncomputable def backwardTransportShift (l : ℝ) (ξ η : Space) (i : Fin 3) : ℂ :=
  Complex.I * (((ξ i + η i) / 2 : ℝ) : ℂ) *
    ((japaneseBracket ξ ^ l - japaneseBracket η ^ l : ℝ) : ℂ)

/-- The component multiplier of `[⟨D_y⟩^l, -∂_i (b^{ik} ∂_k)]` before multiplication
by the Fourier coefficient of `b^{ik}` at shift `ξ - η`. The divergence term in the
second remainder equation uses the negative of this commutator. -/
@[expose] noncomputable def backwardDivergenceShift (l : ℝ) (ξ η : Space)
    (i k : Fin 3) : ℂ :=
  ((ξ i * η k : ℝ) : ℂ) * ((japaneseBracket ξ ^ l - japaneseBracket η ^ l : ℝ) : ℂ)

/-- The skew transport frequency is the sum of the input derivative and half the
coefficient derivative. The bracket difference uses the commutator order in the definition. -/
theorem backward_transport_shift_eq_input_add_half_shift (l : ℝ) (ξ η : Space) (i : Fin 3) :
    backwardTransportShift l ξ η i =
      Complex.I * ((η i + (ξ - η) i / 2 : ℝ) : ℂ) *
        ((japaneseBracket ξ ^ l - japaneseBracket η ^ l : ℝ) : ℂ) := by
  have h : (ξ i + η i) / 2 = η i + (ξ - η) i / 2 := by
    change (ξ i + η i) / 2 = η i + (ξ i - η i) / 2
    ring
  rw [backwardTransportShift, h]

/-- The negative divergence contributes the negative product of the two
Fourier derivative factors. -/
theorem backward_divergence_shift_eq_derivative_product
    (l : ℝ) (ξ η : Space) (i k : Fin 3) :
    backwardDivergenceShift l ξ η i k =
      -(Complex.I * (ξ i : ℂ) * (Complex.I * (η k : ℂ))) *
        ((japaneseBracket ξ ^ l - japaneseBracket η ^ l : ℝ) : ℂ) := by
  have h : -(Complex.I * (ξ i : ℂ) * (Complex.I * (η k : ℂ))) =
      (ξ i : ℂ) * (η k : ℂ) := by
    calc
      _ = -(Complex.I * Complex.I) * ((ξ i : ℂ) * (η k : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [backwardDivergenceShift, Complex.ofReal_mul, h]

private theorem output_bracket_le (ξ η : Space) :
    japaneseBracket ξ ≤ (2 * japaneseBracket (ξ - η)) * japaneseBracket η := by
  simpa only [abs_one, one_smul, add_sub_cancel, Real.rpow_one] using
    japaneseBracket_add_smul_rpow_le η (ξ - η) (s := 1) (by norm_num) 1

private theorem two_mul_bracket_nonneg (ξ : Space) : 0 ≤ 2 * japaneseBracket ξ :=
  mul_nonneg (by norm_num) (japaneseBracket_pos ξ).le

private theorem abs_coordinate_le (ξ : Space) (i : Fin 3) :
    |ξ i| ≤ japaneseBracket ξ :=
  (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i :
    |ξ i| ≤ ‖ξ‖).trans (norm_le_japaneseBracket ξ)

/-- The transport commutator uses order `l` on its input. The shift factor includes
the half-divergence term of the skew transport. -/
theorem norm_backward_transport_shift_le (l : ℝ) (ξ η : Space) (i : Fin 3) :
    ‖backwardTransportShift l ξ η i‖ ≤
      (|l| * ‖ξ - η‖ * (1 + ‖ξ - η‖) ^ |l - 1| * (2 * japaneseBracket (ξ - η))) *
        japaneseBracket η ^ l := by
  have hshift : 1 ≤ 2 * japaneseBracket (ξ - η) := by
    linarith only [one_le_japaneseBracket (ξ - η)]
  have hin : japaneseBracket η ≤ (2 * japaneseBracket (ξ - η)) * japaneseBracket η :=
    le_mul_of_one_le_left (japaneseBracket_pos η).le hshift
  have hmid : |(ξ i + η i) / 2| ≤ (2 * japaneseBracket (ξ - η)) * japaneseBracket η := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := (abs_add_le (ξ i) (η i)).trans
      (add_le_add ((abs_coordinate_le ξ i).trans (output_bracket_le ξ η))
        ((abs_coordinate_le η i).trans hin))
    linarith only [h]
  rw [backwardTransportShift, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ((2 * japaneseBracket (ξ - η)) * japaneseBracket η) *
        (|l| * ‖ξ - η‖ * japaneseBracket η ^ (l - 1) * (1 + ‖ξ - η‖) ^ |l - 1|) :=
      mul_le_mul hmid (abs_japaneseBracket_rpow_sub_le l ξ η) (abs_nonneg _)
        (mul_nonneg (two_mul_bracket_nonneg (ξ - η)) (japaneseBracket_pos η).le)
    _ = _ := by
      have hp : japaneseBracket η ^ l = japaneseBracket η ^ (l - 1) * japaneseBracket η := by
        calc
          _ = japaneseBracket η ^ ((l - 1) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add (japaneseBracket_pos η), Real.rpow_one]
      rw [hp]
      ring

/-- Multiplying the transport output by its Japanese bracket still only requires
order `l + 1` on the input. This is the full `H¹` weight for the first remainder. -/
theorem japaneseBracket_mul_norm_backward_transport_shift_le
    (l : ℝ) (ξ η : Space) (i : Fin 3) :
    japaneseBracket ξ * ‖backwardTransportShift l ξ η i‖ ≤
      (|l| * ‖ξ - η‖ * (1 + ‖ξ - η‖) ^ |l - 1| * (2 * japaneseBracket (ξ - η)) ^ 2) *
        japaneseBracket η ^ (l + 1) := by
  calc
    _ ≤ ((2 * japaneseBracket (ξ - η)) * japaneseBracket η) *
        ((|l| * ‖ξ - η‖ * (1 + ‖ξ - η‖) ^ |l - 1| * (2 * japaneseBracket (ξ - η))) *
          japaneseBracket η ^ l) :=
      mul_le_mul (output_bracket_le ξ η) (norm_backward_transport_shift_le l ξ η i)
        (norm_nonneg _) (mul_nonneg (two_mul_bracket_nonneg (ξ - η)) (japaneseBracket_pos η).le)
    _ = _ := by
      rw [Real.rpow_add (japaneseBracket_pos η), Real.rpow_one]
      ring

/-- The divergence commutator uses order `l + 1` on the input. One coordinate
frequency is at the output and the other is at the input. -/
theorem norm_backward_divergence_shift_le (l : ℝ) (ξ η : Space) (i k : Fin 3) :
    ‖backwardDivergenceShift l ξ η i k‖ ≤
      (|l| * ‖ξ - η‖ * (1 + ‖ξ - η‖) ^ |l - 1| * (2 * japaneseBracket (ξ - η))) *
        japaneseBracket η ^ (l + 1) := by
  have hcoords :
      |ξ i| * |η k| ≤ ((2 * japaneseBracket (ξ - η)) * japaneseBracket η) * japaneseBracket η :=
    mul_le_mul ((abs_coordinate_le ξ i).trans (output_bracket_le ξ η))
      (abs_coordinate_le η k) (abs_nonneg _)
      (mul_nonneg (two_mul_bracket_nonneg (ξ - η)) (japaneseBracket_pos η).le)
  rw [backwardDivergenceShift, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (((2 * japaneseBracket (ξ - η)) * japaneseBracket η) * japaneseBracket η) *
        (|l| * ‖ξ - η‖ * japaneseBracket η ^ (l - 1) * (1 + ‖ξ - η‖) ^ |l - 1|) :=
      mul_le_mul hcoords (abs_japaneseBracket_rpow_sub_le l ξ η) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (two_mul_bracket_nonneg (ξ - η)) (japaneseBracket_pos η).le)
          (japaneseBracket_pos η).le)
    _ = _ := by
      rw [show l + 1 = (l - 1) + 2 by ring,
        Real.rpow_add (japaneseBracket_pos η), Real.rpow_ofNat]
      ring

/-- For every integer `-1 ≤ j ≤ 4`, the three commutator terms in the backward
system share a polynomial shift majorant. The unweighted transport acts on the second
input at order `j - 1`. The first remainder gains a full output bracket, and that
weighted transport term and the divergence term both act on the first input at order `j`. -/
theorem backward_commutator_shift_bounds (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4)
    (ξ η : Space) (i k : Fin 3) :
    let l : ℝ := (j : ℝ) - 1
    let M := 3 * ‖ξ - η‖ * (1 + ‖ξ - η‖) ^ (3 : ℕ) * (2 * japaneseBracket (ξ - η)) ^ 2
    ‖backwardTransportShift l ξ η i‖ ≤ M * japaneseBracket η ^ l ∧
      japaneseBracket ξ * ‖backwardTransportShift l ξ η i‖ ≤
        M * japaneseBracket η ^ (j : ℝ) ∧
      ‖backwardDivergenceShift l ξ η i k‖ ≤ M * japaneseBracket η ^ (j : ℝ) := by
  dsimp only
  have hj₀' : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj₀
  have hj₁' : (j : ℝ) ≤ 4 := by exact_mod_cast hj₁
  let l : ℝ := (j : ℝ) - 1
  let d := ‖ξ - η‖
  let K := 2 * japaneseBracket (ξ - η)
  change ‖backwardTransportShift l ξ η i‖ ≤ _ ∧
    japaneseBracket ξ * ‖backwardTransportShift l ξ η i‖ ≤ _ ∧
    ‖backwardDivergenceShift l ξ η i k‖ ≤ _
  have hl : |l| ≤ 3 := by
    dsimp only [l]
    exact abs_le.mpr ⟨by linarith only [hj₀'], by linarith only [hj₁']⟩
  have hl' : |l - 1| ≤ 3 := by
    dsimp only [l]
    exact abs_le.mpr ⟨by linarith only [hj₀'], by linarith only [hj₁']⟩
  have hd : 0 ≤ d := norm_nonneg _
  have hbase : 1 ≤ 1 + d := le_add_of_nonneg_right hd
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith only [one_le_japaneseBracket (ξ - η)]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : K ≤ K ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hK₀ hK
  have hpow : (1 + d) ^ |l - 1| ≤ (1 + d) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by exact_mod_cast hl')
  have hcore : |l| * d * (1 + d) ^ |l - 1| ≤ 3 * d * (1 + d) ^ (3 : ℕ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hl hd) hpow
      (Real.rpow_nonneg (zero_le_one.trans hbase) _) (mul_nonneg (by norm_num) hd)
  have hM₀ : 0 ≤ 3 * d * (1 + d) ^ (3 : ℕ) :=
    mul_nonneg (mul_nonneg (by norm_num) hd) (pow_nonneg (zero_le_one.trans hbase) _)
  have hmoment :
      |l| * d * (1 + d) ^ |l - 1| * K ≤ 3 * d * (1 + d) ^ (3 : ℕ) * K ^ 2 :=
    mul_le_mul hcore hK₂ hK₀ hM₀
  have hmoment₂ :
      |l| * d * (1 + d) ^ |l - 1| * K ^ 2 ≤ 3 * d * (1 + d) ^ (3 : ℕ) * K ^ 2 :=
    mul_le_mul_of_nonneg_right hcore (sq_nonneg K)
  have hj : l + 1 = (j : ℝ) := sub_add_cancel _ _
  refine ⟨(norm_backward_transport_shift_le l ξ η i).trans
    (mul_le_mul_of_nonneg_right hmoment (Real.rpow_nonneg (japaneseBracket_pos η).le _)), ?_, ?_⟩
  · rw [← hj]
    exact (japaneseBracket_mul_norm_backward_transport_shift_le l ξ η i).trans
      (mul_le_mul_of_nonneg_right hmoment₂ (Real.rpow_nonneg (japaneseBracket_pos η).le _))
  · rw [← hj]
    exact (norm_backward_divergence_shift_le l ξ η i k).trans
      (mul_le_mul_of_nonneg_right hmoment (Real.rpow_nonneg (japaneseBracket_pos η).le _))

end NLW

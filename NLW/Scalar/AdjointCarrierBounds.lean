module

public import NLW.Scalar.CarrierPairing
public import NLW.Scalar.CarrierCutoff
public import NLW.Scalar.WeylCommutator

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted drift estimates for the scalar adjoint -/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace NLW

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D H M V W Q : E →ₗ[ℝ] E} {c δ K : ℝ}

/-- The two carrier pairings and the commutation back to the original drift, with
the spatial order-one size and the unweighted adjoint source on the right.
The two spatial input sizes come from the Fourier cutoff bounds. -/
theorem norm_adjoint_carrier_drifts_le (x f : E) {Λ g gQ : ℝ}
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hgQ : 0 ≤ gQ)
    (hx : ‖x‖ + g ≤ 2 * Λ) (hQx : ‖Q x‖ + gQ ≤ 2 * Λ)
    (hskew : ∀ u v, ⟪D u, v⟫ = -⟪u, D v⟫)
    (hHs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hMH : ∀ u, M (H u) = H (M u))
    (hH : ∀ u, ‖H u‖ ≤ ‖u‖) (hHQ : ∀ u, ‖H (Q u)‖ ≤ ‖u‖)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hVQ : ∀ u, V (Q u) = Q (V u))
    (hcross : |2 * (δ + c)| ≤ K) (hc : c ^ 2 ≤ K) (hlinear : |2 * c| ≤ K)
    (hM : 0 ≤ ⟪M (H x), H x⟫ ∧ ⟪M (H x), H x⟫ ≤ K * g ^ 2)
    (hMQ : 0 ≤ ⟪M (H (Q x)), H (Q x)⟫ ∧ ⟪M (H (Q x)), H (Q x)⟫ ≤ K * gQ ^ 2)
    (hV : ∀ u, ‖V u‖ ≤ K * ‖u‖) (hW : ∀ u, ‖W u‖ ≤ K * ‖u‖)
    (hfirst : ∀ u, ‖H (carrierCommutator D Q u)‖ ≤ K * ‖u‖)
    (hsecond : ‖H (carrierCommutator D (carrierCommutator D Q) x)‖ ≤ K * (2 * Λ))
    (hspace : ‖H (carrierCommutator M Q x)‖ ≤ K * (2 * Λ))
    (hf : carrierWeightedOperator D H M V W c x = H (H f)) :
    ‖H (D x)‖ + ‖Q (H (D x))‖ ≤
      (2 * ((5 * K + 1) * (2 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) + K)) * (Λ + ‖f‖) := by
  obtain ⟨hd, hqd⟩ := norm_carrier_weighted_drifts_le x f hK hg hgQ hx hQx
    hskew hHs hDH hMH hH hHQ hQH hVQ hcross hc hlinear hM hMQ hV hW
    hfirst hsecond hspace hf
  have hb := norm_cutoff_carrier_weighted_drift_le x hQH (hfirst x)
  have hxA : ‖x‖ ≤ 2 * Λ := (le_add_of_nonneg_right hg).trans hx
  have hmult : 0 ≤ (5 * K + 1) * (2 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) + K := by
    positivity
  calc
    _ ≤ (5 * K + 1) * (2 * Λ + ‖H f‖) +
        (5 * K + 1) * ((1 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) * (2 * Λ + ‖H f‖)) +
        K * ‖x‖ := by linarith only [hd, hqd, hb]
    _ ≤ ((5 * K + 1) * (2 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) + K) *
        (2 * Λ + ‖H f‖) := by
      have hh := mul_le_mul_of_nonneg_left (hxA.trans (le_add_of_nonneg_right (norm_nonneg (H f)))) hK
      linarith only [hh]
    _ ≤ ((5 * K + 1) * (2 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) + K) *
        (2 * (Λ + ‖f‖)) := by
      apply mul_le_mul_of_nonneg_left _ hmult
      linarith only [hH f, norm_nonneg f]
    _ = _ := by ring

/-- Replacing the cutoff by the bounded multiplier `HQ` gives both weighted
drift commutators, including the two terms involving the logarithmic derivative of `H`. -/
theorem adjoint_carrier_commutators_mul_weight (x : E)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u) :
    H (carrierCommutator D Q x) =
      carrierCommutator D (H.comp Q) x + δ • H (Q x) ∧
    H (carrierCommutator D (carrierCommutator D Q) x) =
      carrierCommutator D (carrierCommutator D (H.comp Q)) x +
      (2 * δ) • carrierCommutator D (H.comp Q) x + δ ^ 2 • H (Q x) := by
  constructor
  · simp only [carrierCommutator_apply, LinearMap.comp_apply, hDH, map_sub]
    abel
  · simp only [carrierCommutator_apply, LinearMap.comp_apply, hDH, map_sub, map_smul]
    module

end Pairing

/-- The truncated time derivative is controlled by the saturated drift and the
spatial part of the drift. All norms use the same space-time Fourier measure. -/
theorem memLp_truncated_adjoint_time_deriv {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure (ℝ × X)}
    {H : ℝ → ℝ} {Dt B : ℝ × X → ℂ} (hH : Measurable H)
    (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1)
    (hDt : AEStronglyMeasurable Dt μ) (hB : MemLp B 2 μ)
    (hD : MemLp (fun z ↦ carrierR (H z.1) z.2 • (Dt z + B z)) 2 μ) :
    MemLp (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • Dt z) 2 μ ∧
    lpNorm (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • Dt z) 2 μ ≤
      Real.sqrt 2 *
        lpNorm (fun z ↦ carrierR (H z.1) z.2 • (Dt z + B z)) 2 μ +
      Real.sqrt 2 * lpNorm B 2 μ := by
  obtain ⟨hRB, hRBnorm⟩ := memLp_carrierR_of_memLp hH hH₀ hB
  obtain ⟨hrD, hrDnorm⟩ := memLp_min_of_carrierR hH hH₀
    (hDt.add hB.aestronglyMeasurable) hD
  obtain ⟨hrB, hrBnorm⟩ := memLp_min_of_carrierR hH hH₀ hB.aestronglyMeasurable hRB
  have he :
      (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • Dt z) =
        (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • (Dt z + B z)) -
        (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • B z) := by
    funext z
    simp only [Pi.sub_apply, smul_add, add_sub_cancel_right]
  rw [he]
  exact ⟨hrD.sub hrB, (lpNorm_sub_le hrD (by norm_num)).trans
    (add_le_add hrDnorm (hrBnorm.trans (mul_le_mul_of_nonneg_left hRBnorm (Real.sqrt_nonneg _))))⟩

/-- The two carrier bounds and the spatial drift bound give a common
right-hand side for the truncated time derivative. -/
theorem lpNorm_adjoint_truncated_time_deriv_le {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure (ℝ × X)}
    {H : ℝ → ℝ} {Dt B : ℝ × X → ℂ} {Λ F C K : ℝ}
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hH : Measurable H)
    (hH₀ : ∀ᵐ z ∂μ, 0 ≤ H z.1)
    (hDt : AEStronglyMeasurable Dt μ) (hB : MemLp B 2 μ)
    (hD : MemLp (fun z ↦ carrierR (H z.1) z.2 • (Dt z + B z)) 2 μ)
    (hBnorm : lpNorm B 2 μ ≤ K * Λ)
    (hDnorm : lpNorm (fun z ↦ carrierR (H z.1) z.2 • (Dt z + B z)) 2 μ ≤ C * (Λ + F)) :
    lpNorm (fun z ↦ min 1 (H z.1 * japaneseBracket z.2) • Dt z) 2 μ ≤
      Real.sqrt 2 * (C + K) * (Λ + F) := by
  have hr := (memLp_truncated_adjoint_time_deriv hH hH₀ hDt hB hD).2
  have hBnorm' := hBnorm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF) hK)
  exact hr.trans ((add_le_add (mul_le_mul_of_nonneg_left hDnorm (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hBnorm' (Real.sqrt_nonneg _))).trans_eq (by ring))

/-! ## Spatial derivatives and midpoint increments -/

private theorem carrierR_nonneg_le_one {H : ℝ} (hH : 0 ≤ H) (x : Space) :
    0 ≤ carrierR H x ∧ carrierR H x ≤ 1 :=
  ⟨mul_nonneg hH (carrierQ_pos_le_bracket H x).1.le,
    (carrierR_compare hH x).2.trans (min_le_left ..)⟩

private theorem bracket_sq (x : Space) : japaneseBracket x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem hasFDerivAt_carrier_bracket (x : Space) :
    HasFDerivAt japaneseBracket ((japaneseBracket x)⁻¹ • innerSL ℝ x) x := by
  have hs := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hs
  change HasFDerivAt japaneseBracket
    ((1 / (2 * japaneseBracket x) : ℝ) • ((2 : ℝ) • innerSL ℝ x)) x at hs
  rw [smul_smul, show (1 / (2 * japaneseBracket x)) * 2 = (japaneseBracket x)⁻¹ by
    field_simp [(japaneseBracket_pos x).ne']] at hs
  exact hs

private theorem hasDerivAt_carrier_saturation (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2))
      ((1 - (s / Real.sqrt (1 + s ^ 2)) ^ 2) / Real.sqrt (1 + s ^ 2)) s := by
  have hi := hasDerivAt_id s
  have hd := HasDerivAt.sqrt (HasDerivAt.const_add 1 (hi.pow 2))
    (by change 1 + s ^ 2 ≠ 0; positivity)
  have hp : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  convert (hasDerivAt_id' s).div hd hp.ne' using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
    field_simp

/-- The spatial derivative of the saturated cutoff has one inverse power of
frequency after estimating the inner-product linear functional. -/
theorem hasFDerivAt_carrierR (H : ℝ) (x : Space) :
    HasFDerivAt (carrierR H)
      ((carrierR H x * (1 - carrierR H x ^ 2) / japaneseBracket x ^ 2) • innerSL ℝ x) x := by
  have h := (hasDerivAt_carrier_saturation (H * japaneseBracket x)).comp_hasFDerivAt x
    ((hasFDerivAt_carrier_bracket x).const_smul H)
  simp only [Function.comp_def, smul_smul] at h
  have he (y : Space) : carrierR H y =
      H * japaneseBracket y / Real.sqrt (1 + (H * japaneseBracket y) ^ 2) := by
    rw [carrierR, carrierQ, mul_div_assoc]
  have hf : carrierR H =
      fun y : Space ↦ (H • japaneseBracket) y / Real.sqrt (1 + (H • japaneseBracket) y ^ 2) :=
    funext he
  nth_rw 1 [hf]
  rw [he]
  convert h using 1
  congr 1
  field_simp [(japaneseBracket_pos x).ne']

private theorem norm_innerSL_carrier_le (x : Space) : ‖innerSL ℝ x‖ ≤ japaneseBracket x :=
  by rw [innerSL_apply_norm]; exact norm_le_japaneseBracket x

private theorem norm_fderiv_carrierR_le {H : ℝ} (hH : 0 ≤ H) (x : Space) :
    ‖fderiv ℝ (carrierR H) x‖ ≤ (japaneseBracket x)⁻¹ := by
  rw [(hasFDerivAt_carrierR H x).fderiv, norm_smul, Real.norm_eq_abs]
  obtain ⟨hr, hr₁⟩ := carrierR_nonneg_le_one hH x
  have hr₂ : carrierR H x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hprod : carrierR H x * (1 - carrierR H x ^ 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (sq_nonneg (carrierR H x))) hr).trans
      ((mul_one _).trans_le hr₁)
  have hp := japaneseBracket_pos x
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hr (sub_nonneg.mpr hr₂)) (sq_nonneg _))]
  calc
    _ ≤ (1 / japaneseBracket x ^ 2) * japaneseBracket x := by
      gcongr
      exact norm_innerSL_carrier_le x
    _ = _ := by field_simp

private theorem carrier_segment_increment_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Space → F} (hs : Differentiable ℝ s)
    (k : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, ‖fderiv ℝ s x‖ ≤ C * japaneseBracket x ^ k)
    (x z : Space) :
    ‖s (x + z) - s x‖ ≤
      C * (2 * japaneseBracket z) ^ |k| * japaneseBracket x ^ k * ‖z‖ := by
  refine norm_sub_le_of_segment_fderiv_bound hs x z ?_
  intro t ht
  rw [mul_assoc]
  exact (hd _).trans (mul_le_mul_of_nonneg_left
    (japaneseBracket_add_smul_rpow_le x z (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) k) hC)

/-- Uniform first differences of `H q₀`, with one inverse spatial weight. -/
theorem norm_carrierR_add_sub_le {H : ℝ} (hH : 0 ≤ H) (x z : Space) :
    ‖carrierR H (x + z) - carrierR H x‖ ≤
      (2 * japaneseBracket z) * (japaneseBracket x)⁻¹ * ‖z‖ := by
  have h := carrier_segment_increment_le (fun x ↦ (hasFDerivAt_carrierR H x).differentiableAt)
    (-1) zero_le_one (C := 1) (fun x ↦ by
      simpa only [one_mul, Real.rpow_neg_one] using norm_fderiv_carrierR_le hH x) x z
  simpa only [one_mul, abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one] using h

/-! ## Single Weyl commutators -/

/-- The exact midpoint amplitude of the commutator of a Weyl operator with a
frequency multiplier, with the order of the Weyl operator first. -/
@[expose] noncomputable def adjointMultiplierCommutatorAmplitude
    (q : Space → Space → ℂ) (m : Space → ℝ) (z x : Space) : ℂ :=
  q z x * ((m (x - (1 / 2 : ℝ) • z) - m (x + (1 / 2 : ℝ) • z) : ℝ) : ℂ)

private theorem weyl_input_midpoint (x z : Space) :
    x - z + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • z := by
  module

private theorem weyl_midpoint_input (x z : Space) :
    x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x - z := by
  module

private theorem weyl_midpoint_output (x z : Space) :
    x - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = x :=
  sub_add_cancel _ _

/-- The two compositions of a Weyl action and a multiplier differ by the exact
shift of its symbol. Integrability here is the absolute integrability used to
subtract the two Fourier integrals. -/
theorem weyl_fourier_commutator_multiplier {σ : Measure Space}
    (q : Space → Space → ℂ) (m : Space → ℝ) (v : Space → ℂ) (x : Space)
    (hq : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * v (x - z)) σ)
    (hqm : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      ((m (x - z) : ℂ) * v (x - z))) σ) :
    weylFourierOp σ q (fun y ↦ (m y : ℂ) * v y) x -
      (m x : ℂ) * weylFourierOp σ q v x =
      weylFourierOp σ (adjointMultiplierCommutatorAmplitude q m) v x := by
  simp only [weylFourierOp]
  rw [← integral_const_mul, ← integral_sub hqm (hq.const_mul (m x : ℂ))]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change q z (x - (1 / 2 : ℝ) • z) * ((m (x - z) : ℂ) * v (x - z)) -
    (m x : ℂ) * (q z (x - (1 / 2 : ℝ) • z) * v (x - z)) =
      adjointMultiplierCommutatorAmplitude q m z (x - (1 / 2 : ℝ) • z) * v (x - z)
  rw [adjointMultiplierCommutatorAmplitude, weyl_midpoint_input, weyl_midpoint_output,
    Complex.ofReal_sub]
  ring

/-- A Weyl coefficient of order `n+1` commuted with a multiplier having a
first derivative of order minus one maps spatial `H^n` to `L²`.
The bound uses an absolute coefficient moment and applies to measures with atoms. -/
theorem memLp_weyl_adjoint_multiplier_commutator {σ : Measure Space} [SFinite σ]
    {q : Space → Space → ℂ} {m : Space → ℝ} {A : Space → ℝ} {v : Space → ℂ}
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hq : Measurable (Function.uncurry q)) (hm : Differentiable ℝ m)
    (hmd : ∀ x, ‖fderiv ℝ m x‖ ≤ C * (japaneseBracket x)⁻¹)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ z x, ‖q z x‖ ≤ A z * japaneseBracket x ^ (n + 1))
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (n + 3)) σ)
    (hv : Measurable v) (hv₂ : MemLp (fun x ↦ japaneseBracket x ^ n • v x) 2 volume) :
    MemLp (weylFourierOp σ (adjointMultiplierCommutatorAmplitude q m) v) 2 volume ∧
    lpNorm (weylFourierOp σ (adjointMultiplierCommutatorAmplitude q m) v) 2 volume ≤
      (C * ∫ z, A z * (2 * japaneseBracket z) ^ (n + 3) ∂σ) *
        lpNorm (fun x ↦ japaneseBracket x ^ n • v x) 2 volume := by
  let K (x z : Space) :=
    adjointMultiplierCommutatorAmplitude q m z (x - (1 / 2 : ℝ) • z) * v (x - z)
  let B (z : Space) := C * (A z * (2 * japaneseBracket z) ^ (n + 3))
  have hK : Measurable (Function.uncurry K) := by
    change Measurable (fun p : Space × Space ↦
      adjointMultiplierCommutatorAmplitude q m p.2 (p.1 - (1 / 2 : ℝ) • p.2) *
        v (p.1 - p.2))
    simp only [adjointMultiplierCommutatorAmplitude, weyl_midpoint_input, weyl_midpoint_output]
    have ha : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) := by fun_prop
    exact ((hq.comp ha).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hm.continuous.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hm.continuous.measurable.comp measurable_fst)))).mul
      (hv.comp (measurable_fst.sub measurable_snd))
  have hdom (x z : Space) : ‖K x z‖ ≤ B z * ‖japaneseBracket (x - z) ^ n • v (x - z)‖ := by
    let u := x - z
    let L := japaneseBracket u
    let Z := 2 * japaneseBracket z
    have hL : 0 < L := japaneseBracket_pos _
    have hZ : 0 ≤ Z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
    have hz : ‖z‖ ≤ Z := by
      dsimp [Z]
      linarith only [norm_le_japaneseBracket z, (japaneseBracket_pos z).le]
    have hdiff := carrier_segment_increment_le hm (-1) hC
      (fun x ↦ by simpa only [Real.rpow_neg_one] using hmd x) u z
    rw [show u + z = x from sub_add_cancel _ _] at hdiff
    have hdiff' : ‖m u - m x‖ ≤ C * Z * L⁻¹ * Z := by
      rw [norm_sub_rev]
      exact (by simpa only [Z, L, abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one]
        using hdiff : ‖m x - m u‖ ≤ C * Z * L⁻¹ * ‖z‖).trans
        (mul_le_mul_of_nonneg_left hz (by positivity))
    have hmid : japaneseBracket (x - (1 / 2 : ℝ) • z) ≤ Z * L := by
      rw [← weyl_input_midpoint]
      simpa only [Z, L, abs_one, Real.rpow_one] using
        japaneseBracket_add_smul_rpow_le u z (by norm_num : |(1 / 2 : ℝ)| ≤ 1) 1
    change ‖adjointMultiplierCommutatorAmplitude q m z (x - (1 / 2 : ℝ) • z) *
      v u‖ ≤ B z * ‖L ^ n • v u‖
    rw [adjointMultiplierCommutatorAmplitude, weyl_midpoint_input, weyl_midpoint_output]
    simp only [norm_mul, Complex.norm_real, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hL.le n)]
    calc
      _ ≤ (A z * (Z * L) ^ (n + 1)) * (C * Z * L⁻¹ * Z) * ‖v u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul ((hqA _ _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (japaneseBracket_pos _).le hmid _) (hA z))) hdiff'
          (norm_nonneg _) (mul_nonneg (hA z) (pow_nonneg (mul_nonneg hZ hL.le) _))
      _ = _ := by
        unfold B
        change _ = C * (A z * Z ^ (n + 3)) * (L ^ n * ‖v u‖)
        simp only [mul_pow, pow_succ]
        field_simp [hL.ne']
  obtain ⟨_, hL, hn⟩ := memLp_integral_of_norm_le_shift hK.aestronglyMeasurable
    (hI.const_mul C) (.of_forall fun z ↦ mul_nonneg hC (mul_nonneg (hA z) (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _))) hv₂
    (.of_forall fun x ↦ .of_forall (hdom x))
  change MemLp (fun x ↦ ∫ z, K x z ∂σ) 2 volume ∧ _
  refine ⟨hL, ?_⟩
  change lpNorm (fun x ↦ ∫ z, K x z ∂σ) 2 volume ≤ _
  simpa only [B, integral_const_mul] using hn

/-- For the actual saturated carrier multiplier the moment bound is uniform
in the semiclassical scale. The cases `n=0` and `n=1` give respectively the
spatial drift and the second-order spatial operator commutators. -/
theorem memLp_weyl_carrierR_commutator {σ : Measure Space} [SFinite σ]
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ} {H : ℝ}
    (hH : 0 ≤ H) (n : ℕ)
    (hq : Measurable (Function.uncurry q)) (hA : ∀ z, 0 ≤ A z)
    (hqA : ∀ z x, ‖q z x‖ ≤ A z * japaneseBracket x ^ (n + 1))
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (n + 3)) σ)
    (hv : Measurable v) (hv₂ : MemLp (fun x ↦ japaneseBracket x ^ n • v x) 2 volume) :
    MemLp (weylFourierOp σ (adjointMultiplierCommutatorAmplitude q (carrierR H)) v) 2 volume ∧
    lpNorm (weylFourierOp σ (adjointMultiplierCommutatorAmplitude q (carrierR H)) v) 2 volume ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ (n + 3) ∂σ) *
        lpNorm (fun x ↦ japaneseBracket x ^ n • v x) 2 volume := by
  simpa only [one_mul] using memLp_weyl_adjoint_multiplier_commutator n zero_le_one hq
    (fun x ↦ (hasFDerivAt_carrierR H x).differentiableAt)
    (fun x ↦ by simpa only [one_mul] using norm_fderiv_carrierR_le hH x) hA hqA hI hv hv₂

private noncomputable def carrierLogGradient (x : Space) : Space →L[ℝ] ℝ :=
  (1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x

private theorem norm_carrierLogGradient_le (x : Space) :
    ‖carrierLogGradient x‖ ≤ (japaneseBracket x)⁻¹ := by
  rw [carrierLogGradient, ← bracket_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (japaneseBracket x ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_innerSL_carrier_le x) (by positivity)).trans_eq ?_
  field_simp [(japaneseBracket_pos x).ne']

private theorem carrierLogGradient_deriv_bound (x : Space) :
    DifferentiableAt ℝ carrierLogGradient x ∧
      ‖fderiv ℝ carrierLogGradient x‖ ≤ 3 * (japaneseBracket x ^ 2)⁻¹ := by
  have hval : HasFDerivAt (fun y : Space ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h
    exact h
  have hs := (hasDerivAt_inv (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x hval
  have hd := hs.smul (innerSL ℝ (E := Space)).hasFDerivAt
  change HasFDerivAt carrierLogGradient _ x at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  change ‖(1 + ‖x‖ ^ 2)⁻¹ • (innerSL ℝ (E := Space)) +
    ((-( (1 + ‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ x)).smulRight
      (innerSL ℝ x)‖ ≤ _
  have hp := japaneseBracket_pos x
  refine (norm_add_le (_ : Space →L[ℝ] Space →L[ℝ] ℝ) _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, smul_smul, ← bracket_sq]
  rw [norm_smul (-((japaneseBracket x ^ 2) ^ 2)⁻¹ * (2 : ℝ)) (innerSL ℝ x),
    Real.norm_eq_abs]
  let L := japaneseBracket x
  have hb : ‖innerSL ℝ x‖ * ‖innerSL ℝ x‖ ≤ L ^ 2 := by
    rw [sq]
    exact mul_le_mul (norm_innerSL_carrier_le x) (norm_innerSL_carrier_le x) (norm_nonneg _) hp.le
  have h₁ : ‖(L ^ 2)⁻¹ • (innerSL ℝ (E := Space))‖ ≤ (L ^ 2)⁻¹ * 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg L))]
    exact mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (inv_nonneg.mpr (sq_nonneg L))
  have he : |(-((L ^ 2) ^ 2)⁻¹ : ℝ) * 2| = ((L ^ 2) ^ 2)⁻¹ * 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (L ^ 2))), abs_of_nonneg (by norm_num)]
  change ‖(L ^ 2)⁻¹ • (innerSL ℝ (E := Space))‖ +
    |(-((L ^ 2) ^ 2)⁻¹ : ℝ) * 2| * ‖innerSL ℝ x‖ * ‖innerSL ℝ x‖ ≤ _
  rw [he, mul_assoc (((L ^ 2) ^ 2)⁻¹ * 2)]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq
    (by field_simp [show L ≠ 0 from hp.ne']; ring)

/-- The Hessian of the saturated cutoff has two inverse spatial weights,
uniformly in the scale. This is the frequency gain used for a second commutator. -/
theorem norm_second_fderiv_carrierR_le {H : ℝ} (hH : 0 ≤ H) (x : Space) :
    DifferentiableAt ℝ (fderiv ℝ (carrierR H)) x ∧
      ‖fderiv ℝ (fderiv ℝ (carrierR H)) x‖ ≤ 5 * (japaneseBracket x ^ 2)⁻¹ := by
  let r := carrierR H x
  let L := japaneseBracket x
  have hform : fderiv ℝ (carrierR H) =
      fun y ↦ (carrierR H y * (1 - carrierR H y ^ 2)) • carrierLogGradient y := by
    funext y
    rw [(hasFDerivAt_carrierR H y).fderiv, carrierLogGradient, ← bracket_sq, smul_smul, div_eq_mul_inv]
  have hP : HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2)) (1 - 3 * r ^ 2) r := by
    convert HasDerivAt.mul (hasDerivAt_id' r)
      (HasDerivAt.const_sub 1 ((hasDerivAt_id' r).pow 2)) using 1
    simp only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
    ring
  have hR := hasFDerivAt_carrierR H x
  have hp := hP.comp_hasFDerivAt x hR
  rw [← hR.fderiv] at hp
  obtain ⟨hG, hGn⟩ := carrierLogGradient_deriv_bound x
  have h := hp.smul hG.hasFDerivAt
  rw [hform]
  change HasFDerivAt (fun y ↦ (carrierR H y * (1 - carrierR H y ^ 2)) • carrierLogGradient y) _ x at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  obtain ⟨hr, hr₁⟩ := carrierR_nonneg_le_one hH x
  have hr₂ : r ^ 2 ≤ 1 := by
    change 0 ≤ r at hr
    change r ≤ 1 at hr₁
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hrp : |r * (1 - r ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hr (sub_nonneg.mpr hr₂))]
    exact (mul_le_of_le_one_right hr (sub_le_self 1 (sq_nonneg r))).trans hr₁
  have hd : |1 - 3 * r ^ 2| ≤ 2 := abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  change ‖(r * (1 - r ^ 2)) • fderiv ℝ carrierLogGradient x +
    ((1 - 3 * r ^ 2) • fderiv ℝ (carrierR H) x).smulRight (carrierLogGradient x)‖ ≤ _
  refine (norm_add_le (_ : Space →L[ℝ] Space →L[ℝ] ℝ) _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,
    norm_smul (1 - 3 * r ^ 2) (fderiv ℝ (carrierR H) x), Real.norm_eq_abs]
  have h₁ : ‖(r * (1 - r ^ 2)) • fderiv ℝ carrierLogGradient x‖ ≤ 1 * (3 * (L ^ 2)⁻¹) := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul hrp hGn (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
  have h₂ : (|1 - 3 * r ^ 2| * ‖fderiv ℝ (carrierR H) x‖) * ‖carrierLogGradient x‖ ≤
      (2 * L⁻¹) * L⁻¹ :=
    mul_le_mul (mul_le_mul hd (norm_fderiv_carrierR_le hH x) (norm_nonneg _) (by norm_num))
      (norm_carrierLogGradient_le x) (norm_nonneg _)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (japaneseBracket_pos x).le))
  exact (add_le_add h₁ h₂).trans_eq (by
    rw [one_mul, mul_assoc 2, ← pow_two, ← inv_pow]
    ring)

private theorem carrier_symmetric_increment_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Space → F} (hs : Differentiable ℝ s)
    (k : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, ‖fderiv ℝ s x‖ ≤ C * japaneseBracket x ^ k) (x z : Space) :
    ‖s (x + (1 / 2 : ℝ) • z) - s (x - (1 / 2 : ℝ) • z)‖ ≤
      C * (2 * japaneseBracket z) ^ |k| * japaneseBracket x ^ k * ‖z‖ := by
  have e (t : ℝ) : x - (1 / 2 : ℝ) • z + t • z = x + (t - 1 / 2) • z := by module
  have e₁ : x - (1 / 2 : ℝ) • z + z = x + (1 / 2 : ℝ) • z := by module
  rw [← e₁]
  apply norm_sub_le_of_segment_fderiv_bound hs (x - (1 / 2 : ℝ) • z) z
  intro t ht
  rw [e, mul_assoc]
  have hhalf : |t - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  exact (hd _).trans (mul_le_mul_of_nonneg_left (japaneseBracket_add_smul_rpow_le x z hhalf k) hC)

private theorem hasFDerivAt_carrierR_shift_sub (H : ℝ) (x z : Space) :
    HasFDerivAt (fun y ↦ carrierR H (y - (1 / 2 : ℝ) • z) -
        carrierR H (y + (1 / 2 : ℝ) • z))
      (fderiv ℝ (carrierR H) (x - (1 / 2 : ℝ) • z) -
        fderiv ℝ (carrierR H) (x + (1 / 2 : ℝ) • z)) x := by
  have hl := (hasFDerivAt_carrierR H (x - (1 / 2 : ℝ) • z)).fderiv
  have hr := (hasFDerivAt_carrierR H (x + (1 / 2 : ℝ) • z)).fderiv
  have h₁ := (hasFDerivAt_carrierR H (x - (1 / 2 : ℝ) • z)).comp x
    ((hasFDerivAt_id x).sub_const ((1 / 2 : ℝ) • z))
  have h₂ := (hasFDerivAt_carrierR H (x + (1 / 2 : ℝ) • z)).comp x
    ((hasFDerivAt_id x).add_const ((1 / 2 : ℝ) • z))
  have hd := h₁.sub h₂
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, ← hl, ← hr] at hd
  exact hd

/-- A first-order Weyl coefficient commuted with the saturated multiplier
has an order-zero shift amplitude with an order-minus-one derivative. Both
bounds carry explicit weights on the coefficient shift. -/
theorem adjoint_carrierR_commutator_amplitude_bounds {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    {q : Space → Space → ℂ} (z : Space) (hq : Differentiable ℝ (q z))
    (hq₀ : ∀ x, ‖q z x‖ ≤ A * japaneseBracket x)
    (hq₁ : ∀ x, ‖fderiv ℝ (q z) x‖ ≤ A) (x : Space) :
    let a := adjointMultiplierCommutatorAmplitude q (carrierR H) z
    DifferentiableAt ℝ a x ∧
      ‖a x‖ ≤ A * (2 * japaneseBracket z) * ‖z‖ ∧
      ‖fderiv ℝ a x‖ ≤ (6 * A * (2 * japaneseBracket z) ^ 2 * ‖z‖) * (japaneseBracket x)⁻¹ := by
  let L := japaneseBracket x
  let Z := 2 * japaneseBracket z
  let m := fun y : Space ↦ carrierR H (y - (1 / 2 : ℝ) • z) - carrierR H (y + (1 / 2 : ℝ) • z)
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [one_le_japaneseBracket z]
  have hL := japaneseBracket_pos x
  have hm : ‖m x‖ ≤ Z * L⁻¹ * ‖z‖ := by
    rw [show m x = _ from rfl, norm_sub_rev]
    simpa only [Z, L, abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one, one_mul] using
      carrier_symmetric_increment_le (fun y ↦ (hasFDerivAt_carrierR H y).differentiableAt)
        (-1) zero_le_one (C := 1)
        (fun y ↦ by simpa only [Real.rpow_neg_one, one_mul] using norm_fderiv_carrierR_le hH y) x z
  have hdf := hasFDerivAt_carrierR_shift_sub H x z
  have hm' : ‖fderiv ℝ m x‖ ≤ 5 * Z ^ 2 * (L ^ 2)⁻¹ * ‖z‖ := by
    change HasFDerivAt m _ x at hdf
    rw [hdf.fderiv, norm_sub_rev]
    simpa only [Z, L, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg
      (japaneseBracket_pos _).le, Real.rpow_two] using
      carrier_symmetric_increment_le (fun y ↦ (norm_second_fderiv_carrierR_le hH y).1)
        (-2) (by norm_num : (0 : ℝ) ≤ 5)
        (fun y ↦ by
          rw [Real.rpow_neg (japaneseBracket_pos y).le, Real.rpow_two]
          exact (norm_second_fderiv_carrierR_le hH y).2) x z
  change HasFDerivAt m _ x at hdf
  have hcast : HasFDerivAt (fun y ↦ (m y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ m x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hdf.differentiableAt.hasFDerivAt
  have h := ((hq x).hasFDerivAt.mul hcast)
  change HasFDerivAt (adjointMultiplierCommutatorAmplitude q (carrierR H) z) _ x at h
  dsimp only
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · change ‖q z x * (m x : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul (hq₀ x) hm (norm_nonneg _) (mul_nonneg hA hL.le)).trans_eq
      (by change A * L * (Z * L⁻¹ * ‖z‖) = A * Z * ‖z‖; field_simp [show L ≠ 0 from hL.ne'])
  · rw [h.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound
      (q z x • Complex.ofRealCLM.comp (fderiv ℝ m x) + (m x : ℂ) • fderiv ℝ (q z) x)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (sq_nonneg Z))
        (norm_nonneg z)) (inv_nonneg.mpr hL.le)) ?_
    intro y
    change ‖q z x * ((fderiv ℝ m x) y : ℂ) + (m x : ℂ) * (fderiv ℝ (q z) x) y‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real]
    have hy := norm_nonneg y
    have hz := norm_nonneg z
    have hZ₀ := zero_le_one.trans hZ
    have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
    have h₁ : ‖(fderiv ℝ m x) y‖ ≤ (5 * Z ^ 2 * (L ^ 2)⁻¹ * ‖z‖) * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm' hy)
    have h₂ : ‖(fderiv ℝ (q z) x) y‖ ≤ A * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hq₁ x) hy)
    have hZe : Z ≤ Z ^ 2 := by nlinarith only [mul_nonneg hZ₀ (sub_nonneg.mpr hZ)]
    calc
      _ ≤ (A * L) * (5 * Z ^ 2 * (L ^ 2)⁻¹ * ‖z‖ * ‖y‖) +
          (Z ^ 2 * L⁻¹ * ‖z‖) * (A * ‖y‖) := by
        exact add_le_add (mul_le_mul (hq₀ x) h₁ (norm_nonneg _) (mul_nonneg hA hL.le))
          (mul_le_mul (hm.trans (by gcongr)) h₂ (norm_nonneg _) (by positivity))
      _ = _ := by field_simp [show L ≠ 0 from hL.ne']; ring

/-- Splitting the drift into its time and spatial parts gives the mixed terms
of the second commutator. The three time commutators are the product rules
for the multiplier and the spatial drift coefficients. -/
theorem adjoint_carrier_double_commutator_split
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T B R Rt Rtt Bt : E →ₗ[ℝ] E}
    (hRt : ∀ u, carrierCommutator T R u = Rt u)
    (hRtt : ∀ u, carrierCommutator T Rt u = Rtt u)
    (hBt : ∀ u, carrierCommutator T B u = Bt u) (x : E) :
    carrierCommutator (T + B) (carrierCommutator (T + B) R) x =
      Rtt x + carrierCommutator Bt R x + (2 : ℝ) • carrierCommutator B Rt x +
        carrierCommutator B (carrierCommutator B R) x := by
  have h1 (u : E) : T (R u) = Rt u + R (T u) := by
    rw [← hRt, carrierCommutator_apply, sub_add_cancel]
  have h2 (u : E) : T (Rt u) = Rtt u + Rt (T u) := by
    rw [← hRtt, carrierCommutator_apply, sub_add_cancel]
  have h3 (u : E) : T (B u) = Bt u + B (T u) := by
    rw [← hBt, carrierCommutator_apply, sub_add_cancel]
  have hsplit (u : E) : carrierCommutator (T + B) R u = Rt u + carrierCommutator B R u := by
    simp only [carrierCommutator_apply, LinearMap.add_apply, map_add, h1]
    abel
  rw [carrierCommutator_apply, hsplit, hsplit]
  simp only [carrierCommutator_apply, LinearMap.add_apply, map_add, map_sub, h1, h2, h3, map_add]
  module

/-- The spatial operator commutes with the time weight, which puts the whole
weighted spatial commutator in bounded-multiplier form. -/
theorem adjoint_carrier_spatial_commutator_mul_weight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M H Q : E →ₗ[ℝ] E}
    (hMH : ∀ u, M (H u) = H (M u)) (x : E) :
    H (carrierCommutator M Q x) = carrierCommutator M (H.comp Q) x := by
  simp only [carrierCommutator_apply, LinearMap.comp_apply, hMH, map_sub]

/-- The first slow time derivative of the saturation retains a spatial
derivative of order minus one. -/
theorem differentiable_carrierR_timeDeriv (h δ a : ℝ) :
    Differentiable ℝ (fun x : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) x) a) := by
  have he : (fun x : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) x) a) =
      fun x ↦ -δ * carrierR (carrierScale h δ a) x * (1 - carrierR (carrierScale h δ a) x ^ 2) :=
    funext fun x ↦ (hasDerivAt_carrierR h δ a x).deriv
  rw [he]
  have hd : Differentiable ℝ (carrierR (carrierScale h δ a) : Space → ℝ) :=
    fun x ↦ (hasFDerivAt_carrierR (carrierScale h δ a) x).differentiableAt
  exact (hd.const_mul (-δ)).mul ((hd.pow 2).const_sub 1)

/-- A uniform order-minus-one bound on the spatial derivative of the first
slow time derivative of the saturation. -/
theorem norm_fderiv_carrierR_timeDeriv_le {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (x : Space) :
    ‖fderiv ℝ (fun y : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a) x‖ ≤
      (2 * |δ|) * (japaneseBracket x)⁻¹ := by
  let H := carrierScale h δ a
  let r := carrierR H x
  have hH : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
  have hP : HasDerivAt (fun s : ℝ ↦ -δ * s * (1 - s ^ 2)) (-δ * (1 - 3 * r ^ 2)) r := by
    convert HasDerivAt.mul ((hasDerivAt_id' r).const_mul (-δ))
      (HasDerivAt.const_sub 1 ((hasDerivAt_id' r).pow 2)) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
    ring
  have hR := hasFDerivAt_carrierR H x
  have hd := hP.comp_hasFDerivAt x hR.differentiableAt.hasFDerivAt
  have he : (fun x : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) x) a) =
      (fun s : ℝ ↦ -δ * s * (1 - s ^ 2)) ∘ carrierR H :=
    funext fun x ↦ (hasDerivAt_carrierR h δ a x).deriv
  rw [he, hd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  obtain ⟨hr, hr₁⟩ := carrierR_nonneg_le_one hH x
  have hr₂ : r ^ 2 ≤ 1 := by
    change 0 ≤ r at hr
    change r ≤ 1 at hr₁
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hP₂ : |1 - 3 * r ^ 2| ≤ 2 := abs_le.2 ⟨by linarith only [hr₂], by nlinarith [sq_nonneg r]⟩
  rw [mul_comm 2 |δ|]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hP₂ (abs_nonneg _))
    (norm_fderiv_carrierR_le hH x) (norm_nonneg _) (by positivity)

/-! ## Double Weyl commutators -/

/-- The exact difference of the two ordered Weyl amplitudes after putting their
shifts in the same order. -/
@[expose] noncomputable def adjointWeylCommutatorAmplitude
    (q f : Space → Space → ℂ) (p : Space × Space) (x : Space) : ℂ :=
  weylComposeAmplitude q f p.1 p.2 x - weylComposeAmplitude f q p.2 p.1 x

/-- The exact paired amplitude agrees with the Poisson term and the two
quadratic remainders of the Weyl commutator expansion. -/
theorem adjoint_weyl_commutator_amplitude_eq_poisson_add_remainders
    (q f : Space → Space → ℂ) (p : Space × Space) (x : Space) :
    adjointWeylCommutatorAmplitude q f p x =
      weylPairPoissonAmplitude q f p x / Complex.I + weylPairRemainderAmplitude q f p x -
        weylPairRemainderAmplitude f q p.swap x := by
  rw [← (weyl_pair_taylor_sub_swap q f p x).2]
  simp only [adjointWeylCommutatorAmplitude, weylPairRemainderAmplitude, Prod.fst_swap, Prod.snd_swap]
  ring

private theorem norm_adjoint_weyl_commutator_amplitude_le
    {q f : Space → Space → ℂ} {A B : Space → ℝ}
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z, Differentiable ℝ (q z)) (hf : ∀ z, Differentiable ℝ (f z))
    (hq₀ : ∀ z x, ‖q z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ z x, ‖fderiv ℝ (q z) x‖ ≤ A z)
    (hf₀ : ∀ z x, ‖f z x‖ ≤ B z)
    (hf₁ : ∀ z x, ‖fderiv ℝ (f z) x‖ ≤ B z * (japaneseBracket x)⁻¹)
    (z u x : Space) :
    ‖adjointWeylCommutatorAmplitude q f (z, u) x‖ ≤
      2 * ((A z * (2 * japaneseBracket z) ^ 2) * (B u * (2 * japaneseBracket u))) := by
  let Z := 2 * japaneseBracket z
  let U := 2 * japaneseBracket u
  let L := japaneseBracket x
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [one_le_japaneseBracket z]
  have hL : 0 < L := japaneseBracket_pos x
  have hz : ‖z‖ ≤ Z := by dsimp [Z]; linarith only [norm_le_japaneseBracket z, (japaneseBracket_pos z).le]
  have hu : ‖u‖ ≤ U := by dsimp [U]; linarith only [norm_le_japaneseBracket u, (japaneseBracket_pos u).le]
  have hU := (norm_nonneg u).trans hu
  have hqdiff : ‖q z (x + (1 / 2 : ℝ) • u) - q z (x - (1 / 2 : ℝ) • u)‖ ≤ A z * ‖u‖ := by
    simpa only [abs_zero, Real.rpow_zero, mul_one] using
      carrier_symmetric_increment_le (hq z) 0 (hA z)
        (fun y ↦ (hq₁ z y).trans_eq (by rw [Real.rpow_zero, mul_one])) x u
  have hfdiff : ‖f u (x - (1 / 2 : ℝ) • z) - f u (x + (1 / 2 : ℝ) • z)‖ ≤
      B u * Z * L⁻¹ * ‖z‖ := by
    rw [norm_sub_rev]
    simpa only [Z, L, abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one] using
      carrier_symmetric_increment_le (hf u) (-1) (hB u)
        (fun x ↦ by simpa only [Real.rpow_neg_one] using hf₁ u x) x z
  have hqplus : ‖q z (x + (1 / 2 : ℝ) • u)‖ ≤ A z * (U * L) := by
    refine (hq₀ _ _).trans (mul_le_mul_of_nonneg_left ?_ (hA z))
    simpa only [U, L, abs_one, Real.rpow_one] using
      japaneseBracket_add_smul_rpow_le x u (by norm_num : |(1 / 2 : ℝ)| ≤ 1) 1
  let qPos := q z (x + (1 / 2 : ℝ) • u)
  let qNeg := q z (x - (1 / 2 : ℝ) • u)
  let fPos := f u (x + (1 / 2 : ℝ) • z)
  let fNeg := f u (x - (1 / 2 : ℝ) • z)
  change ‖qPos * fNeg - fPos * qNeg‖ ≤ 2 * ((A z * Z ^ 2) * (B u * U))
  rw [show qPos * fNeg - fPos * qNeg = qPos * (fNeg - fPos) + (qPos - qNeg) * fPos by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (A z * (U * L)) * (B u * Z * L⁻¹ * ‖z‖) + (A z * ‖u‖) * B u :=
      add_le_add (mul_le_mul hqplus hfdiff (norm_nonneg _)
        (mul_nonneg (hA z) (mul_nonneg hU hL.le)))
        (mul_le_mul hqdiff (hf₀ _ _) (norm_nonneg _) (mul_nonneg (hA z) (norm_nonneg u)))
    _ ≤ (A z * (U * L)) * (B u * Z * L⁻¹ * Z) + (A z * U) * B u := by
      have hZ₀ := zero_le_one.trans hZ
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz (mul_nonneg (mul_nonneg (hB u) hZ₀) (inv_nonneg.mpr hL.le)))
        (mul_nonneg (hA z) (mul_nonneg hU hL.le)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (hA z)) (hB u))
    _ = A z * Z ^ 2 * (B u * U) + (A z * U) * B u := by
      field_simp [show L ≠ 0 from hL.ne']
    _ ≤ _ := by
      have h : (A z * U) * B u ≤ A z * Z ^ 2 * (B u * U) := by
        rw [show (A z * U) * B u = A z * 1 * (B u * U) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ hZ) (hA z))
          (mul_nonneg (hB u) hU)
      linarith only [h]

/-- Absolute moments bound the exact Weyl commutator of order-one and
order-zero amplitudes on each spatial `L²` slice. The difference of ordered
products is retained inside the integral. -/
theorem memLp_adjoint_weyl_commutator {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {A B : Space → ℝ} {v : Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z, Differentiable ℝ (q z)) (hf : ∀ z, Differentiable ℝ (f z))
    (hq₀ : ∀ z x, ‖q z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ z x, ‖fderiv ℝ (q z) x‖ ≤ A z)
    (hf₀ : ∀ z x, ‖f z x‖ ≤ B z)
    (hf₁ : ∀ z x, ‖fderiv ℝ (f z) x‖ ≤ B z * (japaneseBracket x)⁻¹)
    (hAi : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket z)) ν)
    (hvm : Measurable v) (hv : MemLp v 2 volume) :
    MemLp (weylPairIntegral μ ν (adjointWeylCommutatorAmplitude q f) v) 2 volume ∧
    lpNorm (weylPairIntegral μ ν (adjointWeylCommutatorAmplitude q f) v) 2 volume ≤
      (2 * ((∫ z, A z * (2 * japaneseBracket z) ^ 2 ∂μ) *
        (∫ z, B z * (2 * japaneseBracket z) ∂ν))) * lpNorm v 2 volume := by
  let s (p : Space × Space) := p.1 + p.2
  let K (x : Space) (p : Space × Space) :=
    adjointWeylCommutatorAmplitude q f p (x - (1 / 2 : ℝ) • s p) * v (x - s p)
  let a (z : Space) := A z * (2 * japaneseBracket z) ^ 2
  let b (z : Space) := B z * (2 * japaneseBracket z)
  let G (p : Space × Space) := 2 * (a p.1 * b p.2)
  have hBracket := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have ham : Measurable a := hAm.mul ((measurable_const.mul hBracket).pow_const 2)
  have hbm : Measurable b := hBm.mul (measurable_const.mul hBracket)
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hK : Measurable (Function.uncurry K) := by
    let η := fun p : Space × (Space × Space) ↦ p.1 - (1 / 2 : ℝ) • s p.2
    have hm : Measurable η := measurable_fst.sub ((hs.comp measurable_snd).fun_const_smul _)
    have hqPos : Measurable (fun p : Space × (Space × Space) ↦ (p.2.1, η p + (1 / 2 : ℝ) • p.2.2)) :=
      measurable_snd.fst.prodMk (hm.add (measurable_snd.snd.fun_const_smul _))
    have hqNeg : Measurable (fun p : Space × (Space × Space) ↦ (p.2.1, η p - (1 / 2 : ℝ) • p.2.2)) :=
      measurable_snd.fst.prodMk (hm.sub (measurable_snd.snd.fun_const_smul _))
    have hfPos : Measurable (fun p : Space × (Space × Space) ↦ (p.2.2, η p + (1 / 2 : ℝ) • p.2.1)) :=
      measurable_snd.snd.prodMk (hm.add (measurable_snd.fst.fun_const_smul _))
    have hfNeg : Measurable (fun p : Space × (Space × Space) ↦ (p.2.2, η p - (1 / 2 : ℝ) • p.2.1)) :=
      measurable_snd.snd.prodMk (hm.sub (measurable_snd.fst.fun_const_smul _))
    exact (((hqm.comp hqPos).mul (hfm.comp hfNeg)).sub ((hfm.comp hfPos).mul (hqm.comp hqNeg))).mul
      (hvm.comp (measurable_fst.sub (hs.comp measurable_snd)))
  have hG : Measurable G := measurable_const.mul ((ham.comp measurable_fst).mul (hbm.comp measurable_snd))
  have hG₀ (p : Space × Space) : 0 ≤ G p :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hA _) (sq_nonneg _))
      (mul_nonneg (hB _) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)))
  have hdom (x : Space) (p : Space × Space) : ‖K x p‖ ≤ G p * ‖v (x - s p)‖ := by
    simp only [K, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_adjoint_weyl_commutator_amplitude_le hA hB hq hf hq₀ hq₁ hf₀ hf₁ _ _ _)
      (norm_nonneg _)
  obtain ⟨_, hv', hn⟩ := memLp_integral_of_norm_le_parametric_shift hs hK hG
    ((hAi.mul_prod hBi).const_mul 2) hG₀ hvm hv hdom
  change MemLp (fun x ↦ ∫ p, K x p ∂(μ.prod ν)) 2 volume ∧ _
  refine ⟨hv', ?_⟩
  change lpNorm (fun x ↦ ∫ p, K x p ∂(μ.prod ν)) 2 volume ≤ _
  simpa only [G, integral_const_mul, integral_prod_mul a b] using hn

/-- The order-zero double spatial commutator with the saturated carrier cutoff.
Its two absolute moments allow the same coefficient measure in both shifts. -/
theorem memLp_adjoint_weyl_double_carrierR_commutator {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ} {H : ℝ}
    (hH : 0 ≤ H) (hqm : Measurable (Function.uncurry q)) (hAm : Measurable A)
    (hA : ∀ z, 0 ≤ A z) (hq : ∀ z, Differentiable ℝ (q z))
    (hq₀ : ∀ z x, ‖q z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ z x, ‖fderiv ℝ (q z) x‖ ≤ A z)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) μ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) μ)
    (hvm : Measurable v) (hv : MemLp v 2 volume) :
    let f := adjointMultiplierCommutatorAmplitude q (carrierR H)
    MemLp (weylPairIntegral μ μ (adjointWeylCommutatorAmplitude q f) v) 2 volume ∧
    lpNorm (weylPairIntegral μ μ (adjointWeylCommutatorAmplitude q f) v) 2 volume ≤
      (12 * ((∫ z, A z * (2 * japaneseBracket z) ^ 2 ∂μ) *
        (∫ z, A z * (2 * japaneseBracket z) ^ 4 ∂μ))) * lpNorm v 2 volume := by
  let f := adjointMultiplierCommutatorAmplitude q (carrierR H)
  let B (z : Space) := 6 * (A z * (2 * japaneseBracket z) ^ 3)
  have hR : Measurable (carrierR H : Space → ℝ) :=
    (show Differentiable ℝ (carrierR H : Space → ℝ) from
      fun x ↦ (hasFDerivAt_carrierR H x).differentiableAt).continuous.measurable
  have hfm : Measurable (Function.uncurry f) := by
    change Measurable (fun p : Space × Space ↦ q p.1 p.2 *
      ((carrierR H (p.2 - (1 / 2 : ℝ) • p.1) -
        carrierR H (p.2 + (1 / 2 : ℝ) • p.1) : ℝ) : ℂ))
    exact hqm.mul (Complex.continuous_ofReal.measurable.comp
      ((hR.comp (measurable_snd.sub (measurable_fst.fun_const_smul _))).sub
        (hR.comp (measurable_snd.add (measurable_fst.fun_const_smul _)))))
  have hBm : Measurable B :=
    measurable_const.mul (hAm.mul
      ((measurable_const.mul (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable).pow_const 3))
  have hB (z : Space) : 0 ≤ B z := mul_nonneg (by norm_num)
    (mul_nonneg (hA z) (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos _).le) _))
  have hbounds (z x : Space) := adjoint_carrierR_commutator_amplitude_bounds hH (hA z) z
    (hq z) (hq₀ z) (hq₁ z) x
  have hf (z : Space) : Differentiable ℝ (f z) := fun x ↦ (hbounds z x).1
  have hz (z : Space) : ‖z‖ ≤ 2 * japaneseBracket z := by
    linarith only [norm_le_japaneseBracket z, (japaneseBracket_pos z).le]
  have hsmall (z : Space) : A z * (2 * japaneseBracket z) * ‖z‖ ≤ B z := by
    let Z := 2 * japaneseBracket z
    have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [one_le_japaneseBracket z]
    have hZ₀ := zero_le_one.trans hZ
    calc
      _ ≤ (A z * Z) * Z := mul_le_mul_of_nonneg_left (hz z) (mul_nonneg (hA z) hZ₀)
      _ = A z * Z ^ 2 := by ring
      _ ≤ A z * Z ^ 3 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg Z) hZ) (hA z)
      _ ≤ B z := le_mul_of_one_le_left (mul_nonneg (hA z) (pow_nonneg hZ₀ _)) (by norm_num)
  have hlarge (z : Space) : 6 * A z * (2 * japaneseBracket z) ^ 2 * ‖z‖ ≤ B z := by
    let Z := 2 * japaneseBracket z
    calc
      _ ≤ 6 * A z * Z ^ 2 * Z := mul_le_mul_of_nonneg_left (hz z)
        (mul_nonneg (mul_nonneg (by norm_num) (hA z)) (sq_nonneg Z))
      _ = B z := by change _ = 6 * (A z * Z ^ 3); ring
  have he (z : Space) : B z * (2 * japaneseBracket z) = 6 * (A z * (2 * japaneseBracket z) ^ 4) := by
    simp only [B, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, mul_assoc]
  have hI : Integrable (fun z ↦ B z * (2 * japaneseBracket z)) μ := by
    simp_rw [he]
    exact hA₄.const_mul 6
  obtain ⟨ho, hn⟩ := memLp_adjoint_weyl_commutator hqm hfm hAm hBm hA hB hq hf hq₀ hq₁
    (fun z x ↦ (hbounds z x).2.1.trans (hsmall z))
    (fun z x ↦ (hbounds z x).2.2.trans
      (mul_le_mul_of_nonneg_right (hlarge z) (inv_nonneg.mpr (japaneseBracket_pos x).le)))
    hA₂ hI hvm hv
  simp_rw [he, integral_const_mul] at hn
  exact ⟨ho, hn.trans_eq (by ring)⟩

/-- Put the two exact Weyl compositions over the same ordered shift product.
This identifies the cancellation used in the moment estimate. -/
theorem adjoint_weyl_pair_integral_sub_swap {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hqf : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) (μ.prod ν))
    (hfq : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude f q p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) (ν.prod μ)) :
    weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) v x -
      weylPairIntegral ν μ (fun p y ↦ weylComposeAmplitude f q p.1 p.2 y) v x =
      weylPairIntegral μ ν (adjointWeylCommutatorAmplitude q f) v x := by
  let K (p : Space × Space) := weylComposeAmplitude f q p.1 p.2
    (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))
  have hK : Integrable (fun p ↦ K p.swap) (μ.prod ν) := hfq.swap
  change _ - (∫ p, K p ∂(ν.prod μ)) = _
  rw [← integral_prod_swap K, weylPairIntegral, ← integral_sub hqf hK]
  unfold weylPairIntegral
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  simp only [K, adjointWeylCommutatorAmplitude, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1,
    sub_mul]

/-! ## Space-time estimates -/

/-- Uniform bounds on spatial slices give the same bound in space-time for
any time measure. In particular, restricting to compact time supports costs
no factor depending on the support. -/
theorem memLp_adjoint_commutator_of_slices {μ : Measure ℝ} [SFinite μ]
    {u v : ℝ × Space → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 (μ.prod volume))
    (hbound : ∀ᵐ a ∂μ, MemLp (fun x ↦ u (a, x)) 2 volume →
      MemLp (fun x ↦ v (a, x)) 2 volume ∧
        lpNorm (fun x ↦ v (a, x)) 2 volume ≤ C * lpNorm (fun x ↦ u (a, x)) 2 volume) :
    MemLp v 2 (μ.prod volume) ∧ lpNorm v 2 (μ.prod volume) ≤ C * lpNorm u 2 (μ.prod volume) := by
  let U (a : ℝ) := lpNorm (fun x ↦ u (a, x)) 2 volume
  let V (a : ℝ) := lpNorm (fun x ↦ v (a, x)) 2 volume
  obtain ⟨hs, hU, heU⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hu hu₂
  have ht := hs.mp hbound
  have hle : ∀ᵐ a ∂μ, ‖V a‖ ≤ ‖(C • U) a‖ := ht.mono fun a ha ↦ by
    change ‖V a‖ ≤ ‖C * U a‖
    rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (mul_nonneg hC lpNorm_nonneg)]
    exact ha.2
  have hVm : Measurable V := measurable_lpNorm_slice (f := fun a x ↦ v (a, x)) hv 2
  have hCU := hU.const_smul C
  have hV := hCU.mono hVm.aestronglyMeasurable hle
  obtain ⟨ho, heV⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hv (ht.mono fun _ ha ↦ ha.1) hV
  have hn : lpNorm V 2 μ ≤ lpNorm (C • U) 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hCU.eLpNorm_ne_top (eLpNorm_mono_ae hVm.aestronglyMeasurable hle)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hn
  change lpNorm V 2 μ ≤ C * lpNorm (fun a ↦ lpNorm (fun x ↦ u (a, x)) 2 volume) 2 μ at hn
  rw [heU] at hn
  exact ⟨ho, heV.trans_le hn⟩

private theorem measurable_carrierR_family {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (fun p : ℝ × Space ↦ carrierR (H p.1) p.2) := by
  have hBracket : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hx := (hH.comp measurable_fst).mul hBracket
  have hs := Real.continuous_sqrt.measurable.comp (measurable_const (a := (1 : ℝ)) |>.add (hx.pow_const 2))
  have he : (fun p : ℝ × Space ↦ carrierR (H p.1) p.2) =
      (fun p ↦ H p.1 * japaneseBracket p.2 / Real.sqrt (1 + (H p.1 * japaneseBracket p.2) ^ 2)) := by
    funext p
    rw [carrierR, carrierQ, mul_div_assoc]
  rw [he]
  exact hx.div hs

/-- A family of frequency multipliers with uniform order-minus-one spatial
derivative bounds yields a uniform space-time commutator estimate. -/
theorem memLp_adjoint_multiplier_commutator_spacetime {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ} {m : ℝ → Space → ℝ} (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable (Function.uncurry m))
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x ^ (n + 1))
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (n + 3)) σ)
    (hv : Measurable v) (hv₂ : MemLp (fun p ↦ japaneseBracket p.2 ^ n • v p) 2 (μ.prod volume))
    (hmd : ∀ᵐ a ∂μ, Differentiable ℝ (m a) ∧
      ∀ x, ‖fderiv ℝ (m a) x‖ ≤ C * (japaneseBracket x)⁻¹) :
    let F := fun p : ℝ × Space ↦ weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (m p.1)) (fun x ↦ v (p.1, x)) p.2
    MemLp F 2 (μ.prod volume) ∧ lpNorm F 2 (μ.prod volume) ≤
      (C * ∫ z, A z * (2 * japaneseBracket z) ^ (n + 3) ∂σ) *
        lpNorm (fun p ↦ japaneseBracket p.2 ^ n • v p) 2 (μ.prod volume) := by
  let F := fun p : ℝ × Space ↦ weylFourierOp σ
    (adjointMultiplierCommutatorAmplitude (q p.1) (m p.1)) (fun x ↦ v (p.1, x)) p.2
  have hFm : Measurable F := by
    let a := fun p : (ℝ × Space) × Space ↦ p.1.1
    let x := fun p : (ℝ × Space) × Space ↦ p.1.2
    let z := fun p : (ℝ × Space) × Space ↦ p.2
    let K := fun p : (ℝ × Space) × Space ↦
      q (a p) (z p) (x p - (1 / 2 : ℝ) • z p) *
        ((m (a p) (x p - z p) - m (a p) (x p) : ℝ) : ℂ) *
        v (a p, x p - z p)
    have ha : Measurable a := measurable_fst.fst
    have hx : Measurable x := measurable_fst.snd
    have hz : Measurable z := measurable_snd
    have hleft := hm.comp (ha.prodMk (hx.sub hz))
    have hright := hm.comp (ha.prodMk hx)
    have hq' := hq.comp (ha.prodMk (hz.prodMk (hx.sub (hz.fun_const_smul (1 / 2 : ℝ)))))
    have hKm : Measurable K :=
      (hq'.mul (Complex.continuous_ofReal.measurable.comp (hleft.sub hright))).mul
        (hv.comp (ha.prodMk (hx.sub hz)))
    have hmeas := (hKm.stronglyMeasurable.integral_prod_right' (ν := σ)).measurable
    convert hmeas using 1
    funext p
    apply integral_congr_ae
    refine .of_forall fun shift ↦ ?_
    simp only [adjointMultiplierCommutatorAmplitude, K, a, x, z,
      weyl_midpoint_input, weyl_midpoint_output]
  have hBracketm : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hv₂m := (hBracketm.pow_const n).smul hv
  refine memLp_adjoint_commutator_of_slices ?_ hv₂m hFm hv₂ ?_
  · exact mul_nonneg hC (integral_nonneg fun z ↦ mul_nonneg (hA z)
      (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _))
  · filter_upwards [hmd] with a ha hslice
    exact memLp_weyl_adjoint_multiplier_commutator n hC
      (hq.comp (measurable_const.prodMk measurable_id)) ha.1 ha.2 hA (hqA a) hI
      (hv.comp measurable_prodMk_left) hslice

/-- Uniform coefficient moments give the space-time first commutator bounds.
Taking `n=0` treats the spatial drift and taking `n=1` treats the spatial
second-order operator. -/
theorem memLp_adjoint_carrierR_commutator_spacetime {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ} {H : ℝ → ℝ} (n : ℕ)
    (hH : Measurable H) (hH₀ : ∀ᵐ a ∂μ, 0 ≤ H a)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x ^ (n + 1))
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (n + 3)) σ)
    (hv : Measurable v) (hv₂ : MemLp (fun p ↦ japaneseBracket p.2 ^ n • v p) 2 (μ.prod volume)) :
    let F := fun p : ℝ × Space ↦ weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1))) (fun x ↦ v (p.1, x)) p.2
    MemLp F 2 (μ.prod volume) ∧ lpNorm F 2 (μ.prod volume) ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ (n + 3) ∂σ) *
        lpNorm (fun p ↦ japaneseBracket p.2 ^ n • v p) 2 (μ.prod volume) := by
  simpa only [one_mul] using memLp_adjoint_multiplier_commutator_spacetime
    (m := fun a ↦ carrierR (H a)) n zero_le_one
    (measurable_carrierR_family hH) hq hA hqA hI hv hv₂
    (hH₀.mono fun a ha ↦ ⟨fun x ↦ (hasFDerivAt_carrierR (H a) x).differentiableAt,
      fun x ↦ by simpa only [one_mul] using norm_fderiv_carrierR_le ha x⟩)

private theorem measurable_weyl_pair_commutator_family {σ : Measure Space} [SFinite σ]
    {q f : ℝ → Space → Space → ℂ} {v : ℝ × Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2))
    (hv : Measurable v) :
    Measurable (fun p : ℝ × Space ↦ weylPairIntegral σ σ
      (adjointWeylCommutatorAmplitude (q p.1) (f p.1)) (fun x ↦ v (p.1, x)) p.2) := by
  let a := fun p : (ℝ × Space) × (Space × Space) ↦ p.1.1
  let u := fun p : (ℝ × Space) × (Space × Space) ↦ p.2.1
  let z := fun p : (ℝ × Space) × (Space × Space) ↦ p.2.2
  let s := fun p ↦ u p + z p
  let η := fun p ↦ p.1.2 - (1 / 2 : ℝ) • s p
  have ha : Measurable a := measurable_fst.fst
  have hu : Measurable u := measurable_snd.fst
  have hz : Measurable z := measurable_snd.snd
  have hs : Measurable s := hu.add hz
  have hη : Measurable η := measurable_fst.snd.sub (hs.fun_const_smul _)
  have hqPos := hq.comp (ha.prodMk (hu.prodMk (hη.add (hz.fun_const_smul (1 / 2 : ℝ)))))
  have hqNeg := hq.comp (ha.prodMk (hu.prodMk (hη.sub (hz.fun_const_smul (1 / 2 : ℝ)))))
  have hfPos := hf.comp (ha.prodMk (hz.prodMk (hη.add (hu.fun_const_smul (1 / 2 : ℝ)))))
  have hfNeg := hf.comp (ha.prodMk (hz.prodMk (hη.sub (hu.fun_const_smul (1 / 2 : ℝ)))))
  have hm := ((hqPos.mul hfNeg).sub (hfPos.mul hqNeg)).mul
    (hv.comp (ha.prodMk (measurable_fst.snd.sub hs)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := σ.prod σ)).measurable

/-- Space-time order-zero bound for the full double spatial Weyl commutator
with `H q₀`, uniform in the scale and in the time support. -/
theorem memLp_adjoint_double_carrierR_commutator_spacetime {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ} {H : ℝ → ℝ}
    (hH : Measurable H) (hH₀ : ∀ᵐ a ∂μ, 0 ≤ H a)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z) (hq : ∀ a z, Differentiable ℝ (q a z))
    (hq₀ : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (μ.prod volume)) :
    let F := fun p : ℝ × Space ↦ weylPairIntegral σ σ
      (adjointWeylCommutatorAmplitude (q p.1)
        (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1))))
      (fun x ↦ v (p.1, x)) p.2
    MemLp F 2 (μ.prod volume) ∧ lpNorm F 2 (μ.prod volume) ≤
      (12 * ((∫ z, A z * (2 * japaneseBracket z) ^ 2 ∂σ) *
        (∫ z, A z * (2 * japaneseBracket z) ^ 4 ∂σ))) * lpNorm v 2 (μ.prod volume) := by
  let f (a : ℝ) := adjointMultiplierCommutatorAmplitude (q a) (carrierR (H a))
  have hfm : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2) := by
    have hp := (measurable_carrierR_family hH).comp
      (measurable_fst.prodMk (measurable_snd.snd.add (measurable_snd.fst.fun_const_smul (1 / 2 : ℝ))))
    have hn := (measurable_carrierR_family hH).comp
      (measurable_fst.prodMk (measurable_snd.snd.sub (measurable_snd.fst.fun_const_smul (1 / 2 : ℝ))))
    exact hqm.mul (Complex.continuous_ofReal.measurable.comp (hn.sub hp))
  refine memLp_adjoint_commutator_of_slices ?_ hv (measurable_weyl_pair_commutator_family hqm hfm hv) hv₂ ?_
  · exact mul_nonneg (by norm_num)
      (mul_nonneg
        (integral_nonneg fun z ↦ mul_nonneg (hA z) (sq_nonneg _))
        (integral_nonneg fun z ↦ mul_nonneg (hA z)
          (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)))
  · filter_upwards [hH₀] with a ha hslice
    exact memLp_adjoint_weyl_double_carrierR_commutator ha
      (hqm.comp (measurable_const.prodMk measurable_id)) hAm hA (hq a) (hq₀ a) (hq₁ a)
      hA₂ hA₄ (hv.comp measurable_prodMk_left) hslice

/-- The four quantities used for the spatial size of the two pairing inputs
are each bounded by the spatial order-one norm of the original test. -/
theorem adjoint_carrier_pairing_sizes {μ : Measure (ℝ × Space)}
    {H : ℝ → ℝ} {v : ℝ × Space → ℂ}
    (hH : Measurable H) (hH₀ : ∀ᵐ p ∂μ, 0 ≤ H p.1) (hH₁ : ∀ᵐ p ∂μ, H p.1 ≤ 1)
    (hv : AEStronglyMeasurable v μ)
    (hv₁ : MemLp (fun p ↦ japaneseBracket p.2 • v p) 2 μ) :
    let A := lpNorm (fun p ↦ japaneseBracket p.2 • v p) 2 μ
    lpNorm v 2 μ + lpNorm (fun p ↦ H p.1 • (japaneseBracket p.2 • v p)) 2 μ ≤ 2 * A ∧
    lpNorm (fun p ↦ carrierQ (H p.1) p.2 • v p) 2 μ +
      lpNorm (fun p ↦ japaneseBracket p.2 • (carrierR (H p.1) p.2 • v p)) 2 μ ≤ 2 * A := by
  let f : ℝ × Space → ℂ := fun p ↦ japaneseBracket p.2 • v p
  have hbasic {g : ℝ × Space → ℂ} (hgm : AEStronglyMeasurable g μ)
      (hgf : ∀ᵐ p ∂μ, ‖g p‖ ≤ ‖f p‖) : lpNorm g 2 μ ≤ lpNorm f 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hv₁.eLpNorm_ne_top (eLpNorm_mono_ae hgm hgf)
  have h₁ := hbasic hv (.of_forall fun p ↦ by
    change ‖v p‖ ≤ ‖japaneseBracket p.2 • v p‖
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos p.2).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket p.2))
  have h₂ := hbasic ((hH.comp measurable_fst).aestronglyMeasurable.smul hv₁.aestronglyMeasurable)
    (g := fun p ↦ H p.1 • f p) (by
      filter_upwards [hH₀, hH₁] with p hp₀ hp₁
      rw [norm_smul, Real.norm_of_nonneg hp₀]
      exact mul_le_of_le_one_left (norm_nonneg _) hp₁)
  have h₃ := (memLp_carrierQ_of_bracket hH hv hv₁).2
  have h₄ := (memLp_carrierR_of_memLp hH hH₀ hv₁).2
  have he : (fun p : ℝ × Space ↦ carrierR (H p.1) p.2 • (japaneseBracket p.2 • v p)) =
      (fun p : ℝ × Space ↦ japaneseBracket p.2 • (carrierR (H p.1) p.2 • v p)) :=
    funext fun p ↦ smul_comm (carrierR (H p.1) p.2) (japaneseBracket p.2) (v p)
  rw [he] at h₄
  exact ⟨(add_le_add h₁ h₂).trans_eq (by ring),
    (add_le_add h₃ h₄).trans_eq (by ring)⟩

/-- The mixed coefficient commutator with the first slow time derivative
of the cutoff is of order zero, with its coefficient-moment constant
proportional to the slow rate. -/
theorem memLp_adjoint_carrierR_timeDeriv_commutator_spacetime {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ} {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (μ.prod volume)) :
    let m (a : ℝ) (x : Space) := deriv (fun t ↦ carrierR (carrierScale h δ t) x) a
    let F := fun p : ℝ × Space ↦ weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (m p.1)) (fun x ↦ v (p.1, x)) p.2
    MemLp F 2 (μ.prod volume) ∧ lpNorm F 2 (μ.prod volume) ≤
      ((2 * |δ|) * ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * lpNorm v 2 (μ.prod volume) := by
  let m (a : ℝ) (x : Space) := deriv (fun t ↦ carrierR (carrierScale h δ t) x) a
  have hH : Measurable (carrierScale h δ) := by
    unfold carrierScale
    fun_prop
  have hm : Measurable (Function.uncurry m) := by
    have hr := measurable_carrierR_family hH
    change Measurable (fun p : ℝ × Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) p.2) p.1)
    simp_rw [(hasDerivAt_carrierR h δ _ _).deriv]
    exact (measurable_const.mul hr).mul (measurable_const.sub (hr.pow_const 2))
  simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using
    memLp_adjoint_multiplier_commutator_spacetime (m := m) 0 (by positivity : 0 ≤ 2 * |δ|)
      hm hq hA (fun a z x ↦ by simpa only [Nat.zero_add, pow_one] using hqA a z x)
      hI hv (by simpa only [pow_zero, one_smul] using hv₂)
      (.of_forall fun a ↦ ⟨differentiable_carrierR_timeDeriv h δ a, norm_fderiv_carrierR_timeDeriv_le hh δ a⟩)

/-- Collect the time multiplier bounds and the three spatial Weyl bounds
after splitting the drift. The single constant controls the respective
weighted commutators on the invariant pairing space. -/
theorem norm_adjoint_carrier_commutators_of_components
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T B H Q Rt Rtt Bt : E →ₗ[ℝ] E} {δ K : ℝ}
    (hDH : ∀ u, (T + B) (H u) = H ((T + B) u) - δ • H u)
    (hRt : ∀ u, carrierCommutator T (H.comp Q) u = Rt u)
    (hRtt : ∀ u, carrierCommutator T Rt u = Rtt u)
    (hBt : ∀ u, carrierCommutator T B u = Bt u) (x : E)
    (hR : ‖H (Q x)‖ ≤ ‖x‖)
    (hRt₀ : ‖Rt x‖ ≤ |δ| * ‖x‖) (hRtt₀ : ‖Rtt x‖ ≤ (2 * δ ^ 2) * ‖x‖)
    (hB : ‖carrierCommutator B (H.comp Q) x‖ ≤ K * ‖x‖)
    (hBt₀ : ‖carrierCommutator Bt (H.comp Q) x‖ ≤ K * ‖x‖)
    (hBrt : ‖carrierCommutator B Rt x‖ ≤ (2 * |δ| * K) * ‖x‖)
    (hBB : ‖carrierCommutator B (carrierCommutator B (H.comp Q)) x‖ ≤ K * ‖x‖) :
    ‖H (carrierCommutator (T + B) Q x)‖ ≤ (K + 2 * |δ|) * ‖x‖ ∧
    ‖H (carrierCommutator (T + B) (carrierCommutator (T + B) Q) x)‖ ≤
      (5 * δ ^ 2 + (2 + 6 * |δ|) * K) * ‖x‖ := by
  let R := H.comp Q
  have hsplit : carrierCommutator (T + B) R x = Rt x + carrierCommutator B R x := by
    have ht : T (R x) = Rt x + R (T x) := by
      rw [← hRt, carrierCommutator_apply, sub_add_cancel]
    simp only [carrierCommutator_apply, LinearMap.add_apply, map_add, ht]
    abel
  have hsingle : ‖carrierCommutator (T + B) R x‖ ≤ (|δ| + K) * ‖x‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hRt₀ hB).trans_eq (by ring))
  have hdouble : ‖carrierCommutator (T + B) (carrierCommutator (T + B) R) x‖ ≤
      ((2 * δ ^ 2 + (2 + 4 * |δ|) * K) * ‖x‖) := by
    rw [adjoint_carrier_double_commutator_split hRt hRtt hBt]
    have hmix : ‖(2 : ℝ) • carrierCommutator B Rt x‖ ≤ 2 * ((2 * |δ| * K) * ‖x‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hBrt (by norm_num)
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hRtt₀ hBt₀)) hmix))
      hBB).trans_eq (by ring))
  obtain ⟨h₁, h₂⟩ := adjoint_carrier_commutators_mul_weight (D := T + B) (Q := Q) x hDH
  have hδ : ‖δ • H (Q x)‖ ≤ |δ| * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  constructor
  · rw [h₁]
    exact (norm_add_le _ _).trans ((add_le_add hsingle hδ).trans_eq (by ring))
  · rw [h₂]
    have hmid : ‖(2 * δ) • carrierCommutator (T + B) R x‖ ≤
        (2 * |δ|) * ((|δ| + K) * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hlast : ‖δ ^ 2 • H (Q x)‖ ≤ δ ^ 2 * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg δ)]
      exact mul_le_mul_of_nonneg_left hR (sq_nonneg δ)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hdouble hmid))
      hlast).trans_eq (by ring_nf; rw [sq_abs]; ring))

/-- Under absolute polynomial moments the amplitude of the exact Weyl
commutator represents the difference of the two composed Fourier actions.
The bounded input condition applies in particular to smooth compact tests
after the spatial Fourier transform. -/
theorem weyl_fourier_commutator_eq_adjoint_pair {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {m n : ℕ} {Cq Cf D : ℝ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hvm : Measurable v) (hCq : 0 ≤ Cq) (hCf : 0 ≤ Cf)
    (hq : ∀ z x, ‖q z x‖ ≤ Cq * (1 + ‖z‖ + ‖x‖) ^ m)
    (hf : ∀ z x, ‖f z x‖ ≤ Cf * (1 + ‖z‖ + ‖x‖) ^ n)
    (hv : ∀ x, ‖v x‖ ≤ D)
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (m + n)) μ)
    (hν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (n + m)) ν) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f v) x - weylFourierOp ν f (weylFourierOp μ q v) x =
      weylPairIntegral μ ν (adjointWeylCommutatorAmplitude q f) v x := by
  have hle (z : Space) : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hμm : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ m) μ :=
    hμ.mono' (by fun_prop) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg ((zero_le_one : 0 ≤ (1 : ℝ)).trans (hle z)) _)]
      exact pow_le_pow_right₀ (hle z) (Nat.le_add_right m n))
  have hνn : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ n) ν :=
    hν.mono' (by fun_prop) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg ((zero_le_one : 0 ≤ (1 : ℝ)).trans (hle z)) _)]
      exact pow_le_pow_right₀ (hle z) (Nat.le_add_right n m))
  rw [weyl_fourier_op_comp hqm hfm hvm hCq hCf hq hf hv hμ hνn x,
    weyl_fourier_op_comp hfm hqm hvm hCf hCq hf hq hv hν hμm x]
  exact adjoint_weyl_pair_integral_sub_swap q f v x
    (integrable_weyl_compose_integrand hqm hfm hvm hCq hCf hq hf hv hμ hνn x)
    (integrable_weyl_compose_integrand hfm hqm hvm hCf hCq hf hq hv hν hμm x)

/-- The order-zero bounds for both weighted drift commutators in their
space-time Fourier representation. The coefficient envelope controls the
spatial drift and its first slow time derivative. -/
theorem memLp_adjoint_weighted_drift_commutators {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q qt : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ} {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (hq : ∀ a z, Differentiable ℝ (q a z))
    (hq₀ : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z)
    (hqt₀ : ∀ a z x, ‖qt a z x‖ ≤ A z * japaneseBracket x)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hA₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (μ.prod volume)) :
    let R (a : ℝ) (x : Space) := carrierR (carrierScale h δ a) x
    let Rt (a : ℝ) (x : Space) := deriv (fun t ↦ R t x) a
    let Rtt (a : ℝ) (x : Space) := deriv (deriv (fun t ↦ R t x)) a
    let S := fun p : ℝ × Space ↦ R p.1 p.2 • v p
    let St := fun p : ℝ × Space ↦ Rt p.1 p.2 • v p
    let Stt := fun p : ℝ × Space ↦ Rtt p.1 p.2 • v p
    let J (b : ℝ → Space → Space → ℂ) (m : ℝ → Space → ℝ) :=
      fun p : ℝ × Space ↦ weylFourierOp σ
        (adjointMultiplierCommutatorAmplitude (b p.1) (m p.1)) (fun x ↦ v (p.1, x)) p.2
    let L := fun p : ℝ × Space ↦ weylPairIntegral σ σ
      (adjointWeylCommutatorAmplitude (q p.1)
        (adjointMultiplierCommutatorAmplitude (q p.1) (R p.1))) (fun x ↦ v (p.1, x)) p.2
    let F := (St + J q R) + δ • S
    let G := Stt + J qt R + (2 : ℝ) • J q Rt + L + (2 * δ) • (St + J q R) + δ ^ 2 • S
    let N (n : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ n ∂σ
    (MemLp F 2 (μ.prod volume) ∧
      lpNorm F 2 (μ.prod volume) ≤ (N 3 + 2 * |δ|) * lpNorm v 2 (μ.prod volume)) ∧
    (MemLp G 2 (μ.prod volume) ∧ lpNorm G 2 (μ.prod volume) ≤
      (5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)) * lpNorm v 2 (μ.prod volume)) := by
  intro R Rt Rtt S St Stt J L F G N
  let ρ := μ.prod (volume : Measure Space)
  have hH : Measurable (carrierScale h δ) := by unfold carrierScale; fun_prop
  have hH₀ (a : ℝ) : 0 ≤ carrierScale h δ a := mul_nonneg hh (Real.exp_pos _).le
  obtain ⟨hS, hSn⟩ := memLp_carrierR_of_memLp hH (.of_forall fun p ↦ hH₀ p.1) hv₂
  obtain ⟨⟨hSt, hStn⟩, ⟨hStt, hSttn⟩⟩ := memLp_timeDerivs_carrierR hh δ hv.aestronglyMeasurable hS
  have hJ (b : ℝ → Space → Space → ℂ)
      (hbm : Measurable (fun p : ℝ × Space × Space ↦ b p.1 p.2.1 p.2.2))
      (hb : ∀ a z x, ‖b a z x‖ ≤ A z * japaneseBracket x) :
      MemLp (J b R) 2 ρ ∧ lpNorm (J b R) 2 ρ ≤ N 3 * lpNorm v 2 ρ := by
    simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using
      memLp_adjoint_carrierR_commutator_spacetime 0 hH (.of_forall hH₀) hbm hA
        (fun a z x ↦ by simpa only [Nat.zero_add, pow_one] using hb a z x) hA₃ hv
        (by simpa only [pow_zero, one_smul] using hv₂)
  obtain ⟨hJq, hJqn⟩ := hJ q hqm hq₀
  obtain ⟨hJt, hJtn⟩ := hJ qt hqtm hqt₀
  obtain ⟨hJRt, hJRtn⟩ := memLp_adjoint_carrierR_timeDeriv_commutator_spacetime hh δ hqm hA hq₀ hA₃ hv hv₂
  obtain ⟨hL, hLn⟩ := memLp_adjoint_double_carrierR_commutator_spacetime hH
    (.of_forall hH₀) hqm hAm hA hq hq₀ hq₁ hA₂ hA₄ hv hv₂
  change MemLp S 2 ρ at hS
  change MemLp St 2 ρ at hSt
  change MemLp Stt 2 ρ at hStt
  change MemLp (J q Rt) 2 ρ at hJRt
  change lpNorm (J q Rt) 2 ρ ≤ (2 * |δ| * N 3) * lpNorm v 2 ρ at hJRtn
  change MemLp L 2 ρ at hL
  change lpNorm L 2 ρ ≤ (12 * (N 2 * N 4)) * lpNorm v 2 ρ at hLn
  change (MemLp F 2 ρ ∧ lpNorm F 2 ρ ≤ (N 3 + 2 * |δ|) * lpNorm v 2 ρ) ∧
    (MemLp G 2 ρ ∧ lpNorm G 2 ρ ≤
      (5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)) * lpNorm v 2 ρ)
  have hadd {f g : ℝ × Space → ℂ} {C D : ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ)
      (hfn : lpNorm f 2 ρ ≤ C * lpNorm v 2 ρ) (hgn : lpNorm g 2 ρ ≤ D * lpNorm v 2 ρ) :
      MemLp (f + g) 2 ρ ∧ lpNorm (f + g) 2 ρ ≤ (C + D) * lpNorm v 2 ρ :=
    ⟨hf.add hg, (lpNorm_add_le hf (by norm_num)).trans
      ((add_le_add hfn hgn).trans_eq (by ring))⟩
  have hsmul {f : ℝ × Space → ℂ} {C : ℝ} (hf : MemLp f 2 ρ)
      (hfn : lpNorm f 2 ρ ≤ C * lpNorm v 2 ρ) (c : ℝ) :
      MemLp (c • f) 2 ρ ∧ lpNorm (c • f) 2 ρ ≤ (|c| * C) * lpNorm v 2 ρ := by
    refine ⟨hf.const_smul c, ?_⟩
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hfn (abs_nonneg _)
  have hStn' : lpNorm St 2 ρ ≤ |δ| * lpNorm v 2 ρ :=
    hStn.trans (mul_le_mul_of_nonneg_left hSn (abs_nonneg _))
  have hSttn' : lpNorm Stt 2 ρ ≤ (2 * δ ^ 2) * lpNorm v 2 ρ :=
    hSttn.trans (mul_le_mul_of_nonneg_left hSn (by positivity))
  have hSn' : lpNorm S 2 ρ ≤ 1 * lpNorm v 2 ρ := by simpa only [one_mul] using hSn
  obtain ⟨hC, hCn⟩ := hadd hSt hJq hStn' hJqn
  obtain ⟨hδS, hδSn⟩ := hsmul hS hSn' δ
  obtain ⟨hF, hFn⟩ := hadd hC hδS hCn hδSn
  refine ⟨⟨hF, hFn.trans_eq (by ring)⟩, ?_⟩
  obtain ⟨hJRt₂, hJRt₂n⟩ := hsmul hJRt hJRtn 2
  obtain ⟨hC₂, hC₂n⟩ := hsmul hC hCn (2 * δ)
  obtain ⟨hS₂, hS₂n⟩ := hsmul hS hSn' (δ ^ 2)
  obtain ⟨hG₁, hG₁n⟩ := hadd hStt hJt hSttn' hJtn
  obtain ⟨hG₂, hG₂n⟩ := hadd hG₁ hJRt₂ hG₁n hJRt₂n
  obtain ⟨hG₃, hG₃n⟩ := hadd hG₂ hL hG₂n hLn
  obtain ⟨hG₄, hG₄n⟩ := hadd hG₃ hC₂ hG₃n hC₂n
  obtain ⟨hG₅, hG₅n⟩ := hadd hG₄ hS₂ hG₄n hS₂n
  refine ⟨hG₅, hG₅n.trans_eq ?_⟩
  rw [abs_mul (2 : ℝ) δ, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rw [sq_abs]
  ring


/-- The spatial part of the drift costs one spatial Sobolev weight, with
the same constant on every time support. -/
theorem memLp_adjoint_spatial_drift_spacetime {μ : Measure ℝ} [SFinite μ]
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ} {A : Space → ℝ}
    {v : ℝ × Space → ℂ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hq : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hv : Measurable v)
    (hv₁ : MemLp (fun p ↦ japaneseBracket p.2 • v p) 2 (μ.prod volume)) :
    let B := fun p : ℝ × Space ↦ weylFourierOp σ (q p.1) (fun ξ ↦ v (p.1, ξ)) p.2
    MemLp B 2 (μ.prod volume) ∧ lpNorm B 2 (μ.prod volume) ≤
      (∫ z, A z * (2 * japaneseBracket z) ∂σ) *
        lpNorm (fun p ↦ japaneseBracket p.2 • v p) 2 (μ.prod volume) := by
  intro B
  let a := fun p : (ℝ × Space) × Space ↦ p.1.1
  let x := fun p : (ℝ × Space) × Space ↦ p.1.2
  let z := fun p : (ℝ × Space) × Space ↦ p.2
  have ha : Measurable a := measurable_fst.fst
  have hx : Measurable x := measurable_fst.snd
  have hz : Measurable z := measurable_snd
  have hqm' := hqm.comp (ha.prodMk (hz.prodMk (hx.sub (hz.fun_const_smul (1 / 2 : ℝ)))))
  have hvm' := hv.comp (ha.prodMk (hx.sub hz))
  have hBm : Measurable B := (hqm'.mul hvm').stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2 • v p) :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd).smul hv
  refine memLp_adjoint_commutator_of_slices
    (integral_nonneg fun z ↦ mul_nonneg (hA z)
      (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)) hm hBm hv₁ ?_
  refine .of_forall fun t ht ↦ ?_
  obtain ⟨_, hg, hgn⟩ := memLp_weylShiftIntegral (q := q t) (A := A) (v := fun ξ ↦ v (t, ξ))
    (μ := σ) 1 1 (hqm.comp (measurable_const.prodMk measurable_id))
    (.of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hq t z ξ)
    (by norm_num [Real.rpow_one]; exact hI)
    (by simpa only [Real.rpow_one] using ht)
  change MemLp (weylShiftIntegral σ (q t) (fun ξ ↦ v (t, ξ))) 2 volume ∧
    lpNorm (weylShiftIntegral σ (q t) (fun ξ ↦ v (t, ξ))) 2 volume ≤ _
  exact ⟨by simpa only [sub_self, Real.rpow_zero, one_smul] using hg,
    by simpa only [sub_self, Real.rpow_zero, one_smul, abs_zero, abs_one, zero_add, Real.rpow_one]
      using hgn⟩

end NLW

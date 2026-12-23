module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import NLW.Scalar.LowDenominator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Time differentiation of low-frequency sign pairings

The paper pairs linearly in the tested field. In Mathlib this places the tested field in the second
slot, so the generator from the first slot enters with a plus sign. The fast-angle derivative then
adds the harmonic number.
-/

public section

open scoped InnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" u ", " v "⟫" => inner ℂ u v

/-- The complex Fourier mode for the fast angle. -/
@[expose] noncomputable def lowHarmonic (n : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I)

/-- The fast harmonic has unit modulus. -/
theorem norm_lowHarmonic (n : ℤ) (θ : ℝ) : ‖lowHarmonic n θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The derivative of the fast harmonic, including the sign of the phase. -/
theorem hasDerivAt_lowHarmonic {θ : ℝ → ℝ} {θ' x : ℝ} (n : ℤ)
    (hθ : HasDerivAt θ θ' x) :
    HasDerivAt (fun s ↦ lowHarmonic n (θ s))
      (lowHarmonic n (θ x) * ((n : ℝ) * θ' : ℝ) * Complex.I) x := by
  have h := (((hθ.const_mul (n : ℝ)).ofReal_comp).mul_const Complex.I).cexp
  simpa only [lowHarmonic, mul_assoc] using h

/-- The principal vector in the ordered pairing is the phase term plus
the generator acting to the left of the test minus the generator acting to its right. -/
@[expose] def lowPairingPrincipal (ν : ℝ) (S : E →L[ℂ] E) (Pj Pt : E →ₗ[ℂ] E)
    (y : E) : E :=
  (ν : ℂ) • S y + (Pt (S y) - S (Pj y))

/-- With the test scaled by `H`, the phase coefficient is exactly the harmonic
number when `H θ' = 1`. The generator difference retains its factor of `H`. -/
theorem low_pairing_principal_scaled (n : ℤ) {H θ' : ℝ} (hphase : H * θ' = 1)
    (Q : E →L[ℂ] E) (Pj Pt : E →ₗ[ℂ] E) (y : E) :
    lowPairingPrincipal ((n : ℝ) * θ') ((H : ℂ) • Q) Pj Pt y =
      (n : ℂ) • Q y + (H : ℂ) • (Pt (Q y) - Q (Pj y)) := by
  have hcancel : (((n : ℝ) * θ' : ℝ) : ℂ) * (H : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, mul_right_comm, mul_assoc, hphase, mul_one,
      Complex.ofReal_intCast]
  change (((n : ℝ) * θ' : ℝ) : ℂ) • ((H : ℂ) • Q y) +
    (Pt ((H : ℂ) • Q y) - (H : ℂ) • Q (Pj y)) = _
  rw [smul_smul, hcancel, map_smul, smul_sub]

/-- Product rule for the time-dependent pairing of two forced evolutions
with generator convention `Y' = -I • P Y + F`. -/
theorem hasDerivAt_low_pairing {W : ℝ → ℂ} {S : ℝ → E →L[ℂ] E} {Y Z : ℝ → E}
    {Pj Pt : E →ₗ[ℂ] E} {S' : E →L[ℂ] E} {Fj Ft : E} {ν x : ℝ}
    (hW : HasDerivAt W (W x * (ν : ℂ) * Complex.I) x)
    (hS : HasDerivAt S S' x)
    (hY : HasDerivAt Y (-Complex.I • Pj (Y x) + Fj) x)
    (hZ : HasDerivAt Z (-Complex.I • Pt (Z x) + Ft) x)
    (hPt : Pt.IsSymmetric) :
    HasDerivAt (fun s ↦ W s * ⟪Z s, S s (Y s)⟫)
      (W x * (Complex.I * ⟪Z x, lowPairingPrincipal ν (S x) Pj Pt (Y x)⟫ +
        ⟪Z x, S' (Y x)⟫ + ⟪Z x, S x Fj⟫ + ⟪Ft, S x (Y x)⟫)) x := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hSr : HasDerivAt (fun s ↦ (S s).restrictScalars ℝ) (S'.restrictScalars ℝ) x :=
    restrict.hasFDerivAt.comp_hasDerivAt x hS
  have hSY : HasDerivAt (fun s ↦ S s (Y s))
      (S' (Y x) + S x (-Complex.I • Pj (Y x) + Fj)) x := hSr.clm_apply hY
  refine (hW.mul (hZ.inner ℂ hSY)).congr_deriv ?_
  have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  simp only [lowPairingPrincipal, map_add, map_smul, inner_add_left, inner_add_right,
    inner_sub_right, inner_smul_left, inner_smul_right, map_neg, hconjI,
    neg_neg, hPt (Z x) (S x (Y x))]
  ring

/-- For a nonzero harmonic the factor `H θ' = 1` leaves exactly `n` in the
principal vector. The derivative of the prefactor is kept in the test error. -/
theorem hasDerivAt_low_harmonic_pairing {H θ : ℝ → ℝ}
    {Q : ℝ → E →L[ℂ] E} {Y Z : ℝ → E} {Pj Pt : E →ₗ[ℂ] E}
    {Q' : E →L[ℂ] E} {Fj Ft : E} {H' θ' x : ℝ}
    (n : ℤ) (hH : HasDerivAt H H' x) (hθ : HasDerivAt θ θ' x)
    (hphase : H x * θ' = 1) (hQ : HasDerivAt Q Q' x)
    (hY : HasDerivAt Y (-Complex.I • Pj (Y x) + Fj) x)
    (hZ : HasDerivAt Z (-Complex.I • Pt (Z x) + Ft) x) (hPt : Pt.IsSymmetric) :
    HasDerivAt (fun s ↦ (H s : ℂ) * lowHarmonic n (θ s) * ⟪Z s, Q s (Y s)⟫)
      (lowHarmonic n (θ x) * (Complex.I *
          ⟪Z x, (n : ℂ) • Q x (Y x) + (H x : ℂ) • (Pt (Q x (Y x)) - Q x (Pj (Y x)))⟫ +
        ⟪Z x, (H' : ℂ) • Q x (Y x) + (H x : ℂ) • Q' (Y x)⟫ +
        (H x : ℂ) * ⟪Z x, Q x Fj⟫ + (H x : ℂ) * ⟪Ft, Q x (Y x)⟫)) x := by
  have hS := hH.ofReal_comp.smul hQ
  have hd := hasDerivAt_low_pairing (hasDerivAt_lowHarmonic n hθ) hS hY hZ hPt
  convert hd using 1
  · funext s
    change _ = _ * ⟪Z s, (H s : ℂ) • Q s (Y s)⟫
    rw [inner_smul_right]
    ring
  · change _ = lowHarmonic n (θ x) * (Complex.I *
        ⟪Z x, lowPairingPrincipal ((n : ℝ) * θ') ((H x : ℂ) • Q x) Pj Pt (Y x)⟫ +
        ⟪Z x, (H x : ℂ) • Q' (Y x) + (H' : ℂ) • Q x (Y x)⟫ +
        ⟪Z x, (H x : ℂ) • Q x Fj⟫ + ⟪Ft, (H x : ℂ) • Q x (Y x)⟫)
    rw [low_pairing_principal_scaled n hphase, inner_smul_right, inner_smul_right,
      add_comm ((H x : ℂ) • Q' (Y x))]

/-- At the zero harmonic the order-minus-one test is used directly, with
scalar prefactor one. Its own derivative and both forcing terms remain. -/
theorem hasDerivAt_low_zero_pairing {Q : ℝ → E →L[ℂ] E} {Y Z : ℝ → E}
    {Pj Pt : E →ₗ[ℂ] E} {Q' : E →L[ℂ] E} {Fj Ft : E} {x : ℝ}
    (hQ : HasDerivAt Q Q' x) (hY : HasDerivAt Y (-Complex.I • Pj (Y x) + Fj) x)
    (hZ : HasDerivAt Z (-Complex.I • Pt (Z x) + Ft) x) (hPt : Pt.IsSymmetric) :
    HasDerivAt (fun s ↦ ⟪Z s, Q s (Y s)⟫)
      (Complex.I * ⟪Z x, Pt (Q x (Y x)) - Q x (Pj (Y x))⟫ +
        ⟪Z x, Q' (Y x)⟫ + ⟪Z x, Q x Fj⟫ + ⟪Ft, Q x (Y x)⟫) x := by
  have hW : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) (1 * ((0 : ℝ) : ℂ) * Complex.I) x := by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul] using hasDerivAt_const x (1 : ℂ)
  simpa only [one_mul, lowPairingPrincipal, Complex.ofReal_zero, zero_smul, zero_add] using
    hasDerivAt_low_pairing hW hQ hY hZ hPt

/-- The operator difference for the two generators with common drift and
signed correction separates into a commutator and the `j - t` correction. -/
theorem low_generator_difference (D B : E →ₗ[ℂ] E) (Q : E →L[ℂ] E)
    (j t : ℝ) (y : E) :
    (D - (t : ℂ) • B) (Q y) - Q ((D - (j : ℂ) • B) y) =
      ((D - (t : ℂ) • B) (Q y) - Q ((D - (t : ℂ) • B) y)) +
        ((j - t : ℝ) : ℂ) • Q (B y) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    Complex.ofReal_sub, sub_smul]
  abel

/-- At symbol level the common drift cancels, and `k = H freq` gives the
nonzero-harmonic denominator with the sign and normalization of LowDenominator. -/
theorem low_harmonic_symbol (n : ℤ) {H freq k b d j t : ℝ} (hk : k = H * freq) :
    (n : ℝ) + H * ((d - t * (freq * b)) - (d - j * (freq * b))) =
      (n : ℝ) + (j - t) * (k * b) := by
  rw [hk]
  ring

/-- For the order-minus-one test, the inverse spatial frequency cancels
the generator's frequency. The resulting expression extends to zero scaled magnitude. -/
theorem low_zero_harmonic_symbol {freq b d j t : ℝ} (hfreq : freq ≠ 0) :
    ((d - t * (freq * b)) - (d - j * (freq * b))) / freq = (j - t) * b := by
  calc
    _ = (((j - t) * b) * freq) / freq := by
      congr 1
      ring
    _ = _ := mul_div_cancel_right₀ _ hfreq

/-- Dividing the nonzero-harmonic test by the denominator from
`LowDenominator` recovers its original symbol after differentiation. -/
theorem low_harmonic_symbol_mul_div {n : ℤ} {H freq k b d j t β q : ℝ}
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : |2 * β| < 1 / 2) (hk : k = H * freq) (hβ : β = k * b) :
    ((n : ℝ) + H * ((d - t * (freq * b)) - (d - j * (freq * b)))) *
      (q / ((n : ℝ) + (j - t) * β)) = q := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hpos := div_pos (abs_pos.mpr hnR) (by norm_num : (0 : ℝ) < 2)
  have hden : (n : ℝ) + (j - t) * β ≠ 0 :=
    abs_pos.mp (hpos.trans_le (half_abs_int_le_abs_low_denominator hn hj ht hsmall))
  rw [low_harmonic_symbol n hk, ← hβ, ← mul_div_assoc, mul_comm _ q,
    mul_div_cancel_right₀ _ hden]

/-- The zero-harmonic test uses the divided spatial symbol with no time
prefactor. For distinct signs and positive slope the divided symbol is
invertible also at zero scaled magnitude. -/
theorem low_zero_harmonic_symbol_mul_div {freq b d j t q : ℝ}
    (hfreq : freq ≠ 0) (hjt : j ≠ t) (hb : 0 < b) :
    (((d - t * (freq * b)) - (d - j * (freq * b))) / freq) *
      (q / ((j - t) * b)) = q := by
  have hden := mul_ne_zero (sub_ne_zero.mpr hjt) hb.ne'
  rw [low_zero_harmonic_symbol hfreq, ← mul_div_assoc, mul_comm _ q,
    mul_div_cancel_right₀ _ hden]

open Filter MeasureTheory Set

local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

/-- The test derivative and the discrepancy between the exact principal
vector and a proposed leading vector. -/
@[expose] def lowPairingDefect (ν : ℝ) (S S' : E →L[ℂ] E) (Pj Pt : E →ₗ[ℂ] E)
    (y L : E) : E :=
  S' y + Complex.I • (lowPairingPrincipal ν S Pj Pt y - L)

private theorem interval_weighted_inner_bound {a b : ℝ} (hab : a ≤ b)
    {W : ℝ → ℂ} {f g : ℝ → E} (hW : AEStronglyMeasurable W (μ[a,b]))
    (hunit : ∀ x, ‖W x‖ = 1) (hf : MemLp f 2 (μ[a,b])) (hg : MemLp g 2 (μ[a,b])) :
    IntervalIntegrable (fun x ↦ W x * ⟪f x, g x⟫) volume a b ∧
      ‖∫ x in a..b, W x * ⟪f x, g x⟫‖ ≤ lpNorm f 2 (μ[a,b]) * lpNorm g 2 (μ[a,b]) := by
  have hinner : AEStronglyMeasurable (fun x ↦ ⟪f x, g x⟫) (μ[a,b]) :=
    continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hmeas := hW.mul hinner
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) (μ[a,b]) :=
    hf.norm.integrable_mul hg.norm
  have hnorm : ∀ x, ‖W x * ⟪f x, g x⟫‖ ≤ ‖f x‖ * ‖g x‖ := by
    intro x
    rw [norm_mul, hunit, one_mul]
    exact norm_inner_le_norm _ _
  have hi := hprod.mono' hmeas (Filter.Eventually.of_forall hnorm)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hprod
    (Filter.Eventually.of_forall hnorm)).trans ?_)
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hof : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hc := integral_mul_norm_le_Lp_mul_Lq hpq (hof.symm ▸ hf) (hof.symm ▸ hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using hc

variable [CompleteSpace E]

/-- Integrating the two evolution equations gives the exact endpoint identity
and a bound by the endpoint and three products of time-`L²` norms. Both tests
in the forcing terms can be small on the evolving fields, because the test
is moved to the other slot by its adjoint in the first forcing term. -/
theorem integral_low_pairing_boundary {a b : ℝ} (hab : a ≤ b) {W : ℝ → ℂ}
    {ν : ℝ → ℝ} {S S' : ℝ → E →L[ℂ] E}
    {Y Z Fj Ft L : ℝ → E} {Pj Pt : ℝ → E →ₗ[ℂ] E}
    (hW : ∀ x, HasDerivAt W (W x * (ν x : ℂ) * Complex.I) x)
    (hunit : ∀ x, ‖W x‖ = 1)
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (S' x) x)
    (hY : ∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • Pj x (Y x) + Fj x) x)
    (hZ : ∀ x ∈ uIcc a b, HasDerivAt Z (-Complex.I • Pt x (Z x) + Ft x) x)
    (hPt : ∀ x ∈ uIcc a b, (Pt x).IsSymmetric)
    (hZ₂ : MemLp Z 2 (μ[a,b])) (hL₂ : MemLp L 2 (μ[a,b]))
    (hFj₂ : MemLp Fj 2 (μ[a,b])) (hFt₂ : MemLp Ft 2 (μ[a,b]))
    (hSY₂ : MemLp (fun x ↦ S x (Y x)) 2 (μ[a,b]))
    (hSZ₂ : MemLp (fun x ↦ (S x).adjoint (Z x)) 2 (μ[a,b])) :
    let R := fun x ↦ lowPairingDefect (ν x) (S x) (S' x) (Pj x) (Pt x) (Y x) (L x)
    let B := W b * ⟪Z b, S b (Y b)⟫ - W a * ⟪Z a, S a (Y a)⟫
    MemLp R 2 (μ[a,b]) →
      (Complex.I * (∫ x in a..b, W x * ⟪Z x, L x⟫) +
        (∫ x in a..b, W x * ⟪Z x, R x⟫) +
        (∫ x in a..b, W x * ⟪(S x).adjoint (Z x), Fj x⟫) +
        (∫ x in a..b, W x * ⟪Ft x, S x (Y x)⟫) = B) ∧
      ‖∫ x in a..b, W x * ⟪Z x, L x⟫‖ ≤
        ‖B‖ + (lpNorm Z 2 (μ[a,b]) * lpNorm R 2 (μ[a,b]) +
          lpNorm (fun x ↦ (S x).adjoint (Z x)) 2 (μ[a,b]) * lpNorm Fj 2 (μ[a,b]) +
          lpNorm Ft 2 (μ[a,b]) * lpNorm (fun x ↦ S x (Y x)) 2 (μ[a,b])) := by
  intro R B hR₂
  have hcont : Continuous W := continuous_iff_continuousAt.mpr (fun x ↦ (hW x).continuousAt)
  have hm := hcont.aestronglyMeasurable (μ := μ[a,b])
  obtain ⟨hL, _⟩ := interval_weighted_inner_bound hab hm hunit hZ₂ hL₂
  obtain ⟨hR, bR⟩ := interval_weighted_inner_bound hab hm hunit hZ₂ hR₂
  obtain ⟨hj, bj⟩ := interval_weighted_inner_bound hab hm hunit hSZ₂ hFj₂
  obtain ⟨ht, bt⟩ := interval_weighted_inner_bound hab hm hunit hFt₂ hSY₂
  let principal := fun x ↦ W x * ⟪Z x, L x⟫
  let r := fun x ↦ W x * ⟪Z x, R x⟫
  let j := fun x ↦ W x * ⟪(S x).adjoint (Z x), Fj x⟫
  let t := fun x ↦ W x * ⟪Ft x, S x (Y x)⟫
  have hd x (hx : x ∈ uIcc a b) :
      HasDerivAt (fun s ↦ W s * ⟪Z s, S s (Y s)⟫)
        (Complex.I * principal x + r x + j x + t x) x := by
    refine (hasDerivAt_low_pairing (hW x) (hS x hx) (hY x hx) (hZ x hx)
      (hPt x hx)).congr_deriv ?_
    dsimp only [principal, r, R, j, t, lowPairingDefect]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_add_right, inner_smul_right,
      inner_sub_right]
    ring
  have hIL : IntervalIntegrable (fun x ↦ Complex.I * principal x) volume a b :=
    hL.const_mul _
  have htotal : (∫ x in a..b, Complex.I * principal x + r x + j x + t x) = B :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((hIL.add hR).add hj).add ht)
  rw [intervalIntegral.integral_add ((hIL.add hR).add hj) ht,
    intervalIntegral.integral_add (hIL.add hR) hj, intervalIntegral.integral_add hIL hR,
    intervalIntegral.integral_const_mul] at htotal
  refine ⟨htotal, ?_⟩
  have hsplit : Complex.I * (∫ x in a..b, principal x) =
      B - ((∫ x in a..b, r x) + (∫ x in a..b, j x) + (∫ x in a..b, t x)) := by
    rw [← htotal]
    abel
  calc
    ‖∫ x in a..b, W x * ⟪Z x, L x⟫‖ = ‖Complex.I * (∫ x in a..b, principal x)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖B‖ + (‖∫ x in a..b, r x‖ + ‖∫ x in a..b, j x‖ + ‖∫ x in a..b, t x‖) := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
    _ ≤ _ := add_le_add le_rfl (add_le_add (add_le_add bR bj) bt)

/-- If the test is zero at both endpoints, uniform time-`L²) bounds for
the second field and the forcing give vanishing harmonic pairings as the
defect and the two tested fields tend to zero in time-`L²`. -/
theorem tendsto_integral_low_pairing_zero {ι : Type*} {l : Filter ι} {a b : ℝ}
    (hab : a ≤ b) {W : ι → ℝ → ℂ} {ν : ι → ℝ → ℝ}
    {S S' : ι → ℝ → E →L[ℂ] E} {Y Z Fj Ft L : ι → ℝ → E}
    {Pj Pt : ι → ℝ → E →ₗ[ℂ] E} {M : ℝ}
    (hW : ∀ i x, HasDerivAt (W i) (W i x * (ν i x : ℂ) * Complex.I) x)
    (hunit : ∀ i x, ‖W i x‖ = 1)
    (hS : ∀ i x, x ∈ uIcc a b → HasDerivAt (S i) (S' i x) x)
    (hY : ∀ i x, x ∈ uIcc a b → HasDerivAt (Y i) (-Complex.I • Pj i x (Y i x) + Fj i x) x)
    (hZ : ∀ i x, x ∈ uIcc a b → HasDerivAt (Z i) (-Complex.I • Pt i x (Z i x) + Ft i x) x)
    (hPt : ∀ i x, x ∈ uIcc a b → (Pt i x).IsSymmetric)
    (ha : ∀ i, S i a = 0) (hb : ∀ i, S i b = 0)
    (hZ₂ : ∀ i, MemLp (Z i) 2 (μ[a,b])) (hL₂ : ∀ i, MemLp (L i) 2 (μ[a,b]))
    (hFj₂ : ∀ i, MemLp (Fj i) 2 (μ[a,b])) (hFt₂ : ∀ i, MemLp (Ft i) 2 (μ[a,b]))
    (hSY₂ : ∀ i, MemLp (fun x ↦ S i x (Y i x)) 2 (μ[a,b]))
    (hSZ₂ : ∀ i, MemLp (fun x ↦ (S i x).adjoint (Z i x)) 2 (μ[a,b]))
    (hZM : ∀ i, lpNorm (Z i) 2 (μ[a,b]) ≤ M)
    (hFjM : ∀ i, lpNorm (Fj i) 2 (μ[a,b]) ≤ M)
    (hFtM : ∀ i, lpNorm (Ft i) 2 (μ[a,b]) ≤ M)
    (hSY : Tendsto (fun i ↦ lpNorm (fun x ↦ S i x (Y i x)) 2 (μ[a,b])) l (𝓝 0))
    (hSZ : Tendsto (fun i ↦ lpNorm (fun x ↦ (S i x).adjoint (Z i x)) 2 (μ[a,b])) l (𝓝 0)) :
    let R := fun i x ↦ lowPairingDefect (ν i x) (S i x) (S' i x) (Pj i x) (Pt i x) (Y i x) (L i x)
    (∀ i, MemLp (R i) 2 (μ[a,b])) →
    Tendsto (fun i ↦ lpNorm (R i) 2 (μ[a,b])) l (𝓝 0) →
    Tendsto (fun i ↦ ∫ x in a..b, W i x * ⟪Z i x, L i x⟫) l (𝓝 0) := by
  intro R hR₂ hR
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (((hR.const_mul M).add (hSZ.mul_const M)).add (hSY.const_mul M))
  simp only [mul_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  have h := (integral_low_pairing_boundary hab (hW i) (hunit i) (hS i) (hY i) (hZ i)
    (hPt i) (hZ₂ i) (hL₂ i) (hFj₂ i) (hFt₂ i) (hSY₂ i) (hSZ₂ i) (hR₂ i)).2
  have hSa : S i a (Y i a) = 0 := by rw [ha i]; rfl
  have hSb : S i b (Y i b) = 0 := by rw [hb i]; rfl
  simp only [hSa, hSb, inner_zero_right, mul_zero, sub_zero, norm_zero, zero_add] at h
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hZM i) lpNorm_nonneg)
    (mul_le_mul_of_nonneg_left (hFjM i) lpNorm_nonneg))
    (mul_le_mul_of_nonneg_right (hFtM i) lpNorm_nonneg))

end NLW

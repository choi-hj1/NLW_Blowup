module

public import NLW.Scalar.LowDiagonalDomain
public import NLW.Scalar.PositivePairingCore
public import NLW.Scalar.LogBandCurrentDefect

import all NLW.Scalar.NarrowWindowComposition
import NLW.Scalar.WeakTimePrimitive
import NLW.Scalar.LowCrossTime
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Logarithmic band pairings on the order-one Fourier domain -/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ComplexConjugate InnerProductSpace Topology Matrix FourierTransform ContDiff

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "τ[" a "," b "]" => volume.restrict (Ioc a b)

/-- Successive order-zero and order-one Weyl actions on the weighted Fourier
domain equal their composed shift integral. Absolute integrability follows by
applying the same two shift estimates to absolute amplitudes and input. -/
theorem ae_weylFourierOp_comp_on_weighted
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q p : Space → Space → ℂ} {A B : Space → ℝ} {u : L²}
    (hq : Measurable (Function.uncurry q)) (hp : Measurable (Function.uncurry p))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z)
    (hB : ∀ᵐ z ∂ν, ∀ ξ, ‖p z ξ‖ ≤ B z * japaneseBracket ξ)
    (hAm : Integrable A μ) (hBm : Integrable (fun z ↦ B z * (2 * japaneseBracket z)) ν)
    (hu : u ∈ lowWeylFourierDomain) :
    weylFourierOp μ q (weylFourierOp ν p u) =ᵐ[volume]
      weylPairIntegral μ ν (fun z ξ ↦ weylComposeAmplitude q p z.1 z.2 ξ) u := by
  let p₀ (z ξ : Space) : ℂ := ‖p z ξ‖
  let q₀ (z ξ : Space) : ℂ := ‖q z ξ‖
  let u₀ (ξ : Space) : ℂ := ‖u ξ‖
  have hp₀ : Measurable (Function.uncurry p₀) :=
    Complex.continuous_ofReal.measurable.comp hp.norm
  have hq₀ : Measurable (Function.uncurry q₀) :=
    Complex.continuous_ofReal.measurable.comp hq.norm
  have hu₀ : MemLp (fun ξ ↦ japaneseBracket ξ • u₀ ξ) 2 volume := by
    apply (mem_lowWeylFourierDomain_iff.mp hu).congr_norm
    · exact lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).norm)
    · exact .of_forall fun ξ ↦ by
        simp only [u₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hB₀ : ∀ᵐ z ∂ν, ∀ ξ, ‖p₀ z ξ‖ ≤ B z * japaneseBracket ξ := by
    simpa only [p₀, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hB
  have hA₀ : ∀ᵐ z ∂μ, ∀ ξ, ‖q₀ z ξ‖ ≤ A z := by
    simpa only [q₀, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hA
  obtain ⟨hinside, hLp⟩ := low_weyl_order_one_memLp hp₀ hB₀ hBm hu₀
  have hnorm (x : Space) : weylFourierOp ν p₀ u₀ x =
      ((∫ w, ‖p w (x - (1 / 2 : ℝ) • w) * u (x - w)‖ ∂ν) : ℂ) := by
    simp only [weylFourierOp, p₀, u₀, ← Complex.ofReal_mul, norm_mul, integral_complex_ofReal]
  obtain ⟨houtside, _, _⟩ := memLp_weylShiftIntegral (μ := μ) (q := q₀)
    (A := A) (v := weylFourierOp ν p₀ u₀) 0 0 hq₀
    (by simpa only [Real.rpow_zero, mul_one] using hA₀)
    (by simpa only [sub_self, abs_zero, zero_add, Real.rpow_zero, mul_one] using hAm)
    (by simpa only [Real.rpow_zero, one_smul] using hLp)
  have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod μ) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving
  filter_upwards [houtside, Measure.ae_ae_of_ae_prod (hshift.ae hinside)] with ξ hξ hi
  let k (z w : Space) := q z (ξ - (1 / 2 : ℝ) • z) *
      (p w (ξ - z - (1 / 2 : ℝ) • w) * u (ξ - z - w))
  have hk : Measurable (Function.uncurry k) := by
    have hqarg : Measurable (fun s : Space × Space ↦ (s.1, ξ - (1 / 2 : ℝ) • s.1)) := by fun_prop
    have hparg : Measurable (fun s : Space × Space ↦ (s.2, ξ - s.1 - (1 / 2 : ℝ) • s.2)) := by fun_prop
    have huarg : Measurable (fun s : Space × Space ↦ ξ - s.1 - s.2) := by fun_prop
    exact (hq.comp hqarg).mul ((hp.comp hparg).mul ((Lp.stronglyMeasurable u).measurable.comp huarg))
  have hki : Integrable (Function.uncurry k) (μ.prod ν) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    constructor
    · filter_upwards [hi] with z hz
      apply Integrable.const_mul _ (q z (ξ - (1 / 2 : ℝ) • z))
      apply memLp_one_iff_integrable.mp
      apply (memLp_one_iff_integrable.mpr hz).congr_norm
      · have hpw : Measurable (fun w : Space ↦ (w, ξ - z - (1 / 2 : ℝ) • w)) := by fun_prop
        have huw : Measurable (fun w : Space ↦ ξ - z - w) := by fun_prop
        exact ((hp.comp hpw).mul ((Lp.stronglyMeasurable u).measurable.comp huw)).aestronglyMeasurable
      · exact .of_forall fun w ↦ by
          simp only [p₀, u₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    · refine hξ.re.congr (.of_forall fun z ↦ ?_)
      change (q₀ z (ξ - (1 / 2 : ℝ) • z) * weylFourierOp ν p₀ u₀ (ξ - z)).re = _
      simp only [hnorm, q₀, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
        k, Function.uncurry, norm_mul, integral_const_mul]
  rw [weylPairIntegral]
  calc
    _ = ∫ z, ∫ w, k z w ∂ν ∂μ := by
      simp only [weylFourierOp, k, integral_const_mul]
    _ = ∫ z, Function.uncurry k z ∂(μ.prod ν) := (integral_prod _ hki).symm
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun ⟨z, w⟩ ↦ ?_
      have hh : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by rw [← add_smul]; norm_num
      simp only [k, Function.uncurry, weylComposeAmplitude, smul_add]
      rw [show ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) + (1 / 2 : ℝ) • w =
          ξ - (1 / 2 : ℝ) • z by abel,
        show ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) - (1 / 2 : ℝ) • z =
          ξ - z - (1 / 2 : ℝ) • w by
          calc
            _ = ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) - (1 / 2 : ℝ) • w := by abel
            _ = _ := by rw [hh],
        sub_add_eq_sub_sub, mul_assoc]

private theorem domainPairing_weyl_congr
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ}
    {u v : Space → ℂ} (h : u =ᵐ[volume] v) :
    weylFourierOp μ q u =ᵐ[volume] weylFourierOp μ q v := by
  have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod μ) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hshift.ae h)] with ξ hξ
  exact integral_congr_ae (hξ.mono fun z hz ↦ congrArg (q z (ξ - (1 / 2 : ℝ) • z) * ·) hz)

private theorem domainPairing_bracket_moment {μ : Measure Space}
    (h : Integrable (fun z : Space ↦ japaneseBracket z ^ (6 : ℕ)) μ) (A : ℝ) :
    Integrable (fun z : Space ↦ A * (2 * japaneseBracket z)) μ := by
  have hj : Integrable (fun z : Space ↦ japaneseBracket z) μ := by
    apply h.mono' lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable
    exact .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (japaneseBracket_pos z).le]
      exact (pow_one (japaneseBracket z)).symm.le.trans
        (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide))
  simpa only [mul_assoc] using hj.const_mul (A * 2)

/-- The discarded midpoint amplitude represents the difference of the
full and annular actions on the weighted Fourier domain. The two inner
integrals are absolutely integrable almost everywhere on this domain. -/
theorem ae_logBand_order_one_sub_annular
    {ν : Measure Space} [SFinite ν] {p : Space → Space → ℂ} {χ : Space → ℝ}
    {H : ℝ} {A : Space → ℝ} {u : L²}
    (hp : Measurable (Function.uncurry p)) (hχm : Measurable χ)
    (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hA : ∀ᵐ l ∂ν, ∀ x, ‖p l x‖ ≤ A l * japaneseBracket x)
    (hm : Integrable (fun l ↦ A l * (2 * japaneseBracket l)) ν)
    (hu : u ∈ lowWeylFourierDomain) :
    let pχ := fun l x ↦ (χ (H • x) : ℂ) * p l x
    (fun x ↦ weylFourierOp ν p u x - weylFourierOp ν pχ u x) =ᵐ[volume]
      weylFourierOp ν (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * p l x) u := by
  intro pχ
  have hscale : Measurable (fun s : Space × Space ↦ H • s.2) := by fun_prop
  have hmeas : Measurable (Function.uncurry pχ) :=
    (Complex.continuous_ofReal.measurable.comp (hχm.comp hscale)).mul hp
  have hbound : ∀ᵐ l ∂ν, ∀ x, ‖pχ l x‖ ≤ A l * japaneseBracket x := by
    filter_upwards [hA] with l hl x
    have hh := hχ (H • x)
    rw [show ‖pχ l x‖ = χ (H • x) * ‖p l x‖ by
      simp only [pχ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1]]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans (hl x)
  have h₁ := (low_weyl_order_one_memLp hp hA hm (mem_lowWeylFourierDomain_iff.mp hu)).1
  have h₂ := (low_weyl_order_one_memLp hmeas hbound hm (mem_lowWeylFourierDomain_iff.mp hu)).1
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  simp only [weylFourierOp, ← integral_sub hx₁ hx₂]
  apply integral_congr_ae
  exact .of_forall fun l ↦ by simp only [pχ, Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- On the actual weighted Fourier domain, the separated tail of the
right product is a bounded extension of the discarded generator tested by
the order-zero operator. The shift moment includes any zero-shift atom. -/
theorem exists_logBand_divided_order_one_domain_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q p : Space → Space → ℂ} {χ : Space → ℝ} {S : L² →L[ℂ] L²}
    (hqm : Measurable (Function.uncurry q)) (hpm : Measurable (Function.uncurry p))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q) (hp : ∀ l x, ‖p l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν)
    (hS : ∀ v : L², S v =ᵐ[volume] weylFourierOp μ q v) :
    ∃ E : L² →L[ℂ] L²,
      (∀ (u : lowWeylFourierDomain) (v : L²),
        v =ᵐ[volume] weylFourierOp ν (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * p l x)
          (u : L²) → S v = E u) ∧
      ‖E‖ ≤ Q * A * (1 + R) * (H / c) ^ (5 : ℕ) * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) ∧
      ‖H⁻¹ • (E.adjoint + E)‖ ≤
        (2 * Q * A * (1 + R) * 3 ^ (6 : ℕ) / c ^ (5 : ℕ)) * H ^ (4 : ℕ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
  let p₁ (l x : Space) := ((1 - χ (H • x) : ℝ) : ℂ) * p l x
  have hm : Measurable (Function.uncurry p₁) := by
    have hscale : Measurable (fun s : Space × Space ↦ H • s.2) := by fun_prop
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.sub
      (hχm.comp hscale))).mul hpm
  have hbound : ∀ᵐ l ∂ν, ∀ x, ‖p₁ l x‖ ≤ (2 * A) * japaneseBracket x := by
    refine .of_forall fun l x ↦ ?_
    have h₁ : 0 ≤ 1 - χ (H • x) := sub_nonneg.mpr (hχ _).2
    have h₂ : 1 - χ (H • x) ≤ 1 := sub_le_self _ (hχ _).1
    have h₃ : ‖H • x‖ ≤ japaneseBracket x := by
      rw [norm_smul, Real.norm_of_nonneg hH.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hH₁).trans (norm_le_japaneseBracket x)
    simp only [p₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₁]
    calc
      _ ≤ ‖p l x‖ := mul_le_of_le_one_left (norm_nonneg _) h₂
      _ ≤ A * (1 + ‖H • x‖) := hp l x
      _ ≤ _ := by
        rw [mul_comm 2 A, mul_assoc, two_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (one_le_japaneseBracket x) h₃) hA
  obtain ⟨E, hE, hEn⟩ := exists_narrow_gap_order_one_right_tail hH hH₁ hc hR hQ hA
    hqm hpm hχm hχ hq hp hs hU hsep hμ hν
  refine ⟨E, ?_, hEn, ?_⟩
  · intro u v hv
    apply Lp.ext
    exact (hS v).trans ((domainPairing_weyl_congr hv).trans
      ((ae_weylFourierOp_comp_on_weighted hqm hm (.of_forall hq) hbound (integrable_const Q)
        (domainPairing_bracket_moment hν (2 * A)) u.property).trans (hE u).symm))
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    have hadd : ‖E.adjoint + E‖ ≤ 2 * ‖E‖ := by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E
    refine (mul_le_mul_of_nonneg_left (hadd.trans (mul_le_mul_of_nonneg_left hEn zero_le_two))
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    field_simp [hH.ne', hc.ne']

/-- For a symmetric order-one Weyl generator, the opposite product on
the weighted domain agrees with the adjoint of the bounded right product.
Only the tested vector needs to stay in the domain. Density extends the
test identity to every spatial square-integrable vector. -/
theorem lowWeylFourierGenerator_tested_adjoint
    {μ : Measure Space} [SFinite μ] {p : Space → Space → ℂ} {A : Space → ℝ}
    (hp : Measurable (Function.uncurry p))
    (hA : ∀ᵐ l ∂μ, ∀ x, ‖p l x‖ ≤ A l * japaneseBracket x)
    (hm : Integrable (fun l ↦ A l * (2 * japaneseBracket l)) μ)
    (hμ : Measure.map (fun l : Space ↦ -l) μ = μ)
    (hreal : ∀ l x, conj (p (-l) x) = p l x)
    {S B : L² →L[ℂ] L²} (hself : S.adjoint = S)
    (hB : ∀ u : lowWeylFourierDomain, S (lowWeylFourierGenerator hp hA hm u) = B u)
    (v : lowWeylFourierDomain) (hSv : S v ∈ lowWeylFourierDomain) :
    lowWeylFourierGenerator hp hA hm ⟨S v, hSv⟩ = B.adjoint v := by
  let w : lowWeylFourierDomain := ⟨S v, hSv⟩
  let x := lowWeylFourierGenerator hp hA hm w
  let y := B.adjoint (v : L²)
  have he (u : lowWeylFourierDomain) : ⟪(u : L²), x⟫_ℂ = ⟪(u : L²), y⟫_ℂ := by
    calc
      _ = ⟪lowWeylFourierGenerator hp hA hm u, (w : L²)⟫_ℂ :=
        (inner_lowWeylFourierGenerator hp hA hm hμ hreal u w).symm
      _ = ⟪S (lowWeylFourierGenerator hp hA hm u), (v : L²)⟫_ℂ := by
        change ⟪lowWeylFourierGenerator hp hA hm u, S v⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, hself]
      _ = ⟪B (u : L²), (v : L²)⟫_ℂ :=
        congrArg (fun z : L² ↦ ⟪z, (v : L²)⟫_ℂ) (hB u)
      _ = _ := (B.adjoint_inner_right (u : L²) (v : L²)).symm
  have hclosed : IsClosed {w : L² | ⟪w, x⟫_ℂ = ⟪w, y⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hsub : (lowWeylFourierDomain : Set L²) ⊆ {w : L² | ⟪w, x⟫_ℂ = ⟪w, y⟫_ℂ} :=
    fun w hw ↦ he ⟨w, hw⟩
  have hall := closure_minimal hsub hclosed
  rw [dense_lowWeylFourierDomain.closure_eq] at hall
  exact ext_inner_left ℂ fun w ↦ hall (mem_univ w)

/-- A frequency cutoff of bounded radius puts an arbitrary spatial
square-integrable profile in the weighted Fourier domain. -/
theorem memLp_logBand_weighted_upper_cutoff {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    {χ : ℝ → ℝ} (hm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (u : L²) :
    MemLp (fun ξ : Space ↦ japaneseBracket ξ • (carrierP χ R⁻¹ ξ • u ξ)) 2 volume := by
  have hχm : Measurable (fun ξ : Space ↦ carrierP χ R⁻¹ ξ) :=
    hm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul _)
  refine ((Lp.memLp u).norm.const_mul (b * R)).mono
    (lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable.smul
      (hχm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))) (.of_forall fun ξ ↦ ?_)
  have hh := hχ (R⁻¹ * japaneseBracket ξ)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (japaneseBracket_pos ξ).le,
    carrierP, abs_of_nonneg hh.1, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hb hR.le) (norm_nonneg _))]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases ht : b ≤ R⁻¹ * japaneseBracket ξ
  · rw [hzero _ ht, mul_zero]
    exact mul_nonneg hb hR.le
  · have hs : japaneseBracket ξ ≤ b * R := by
      rw [inv_mul_eq_div] at ht
      exact (div_le_iff₀ hR).mp (le_of_lt (lt_of_not_ge ht))
    exact (mul_le_of_le_one_right (japaneseBracket_pos ξ).le hh.2).trans hs

/-- Smooth upper Fourier cutoffs approximate a vector in both spatial
square norms that define the order-one Fourier domain. -/
theorem tendsto_logBand_fourier_cutoff_on_domain
    {a : ℝ} {χ : ℝ → ℝ} (ha : 0 < a) (hm : Measurable χ)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hone : ∀ t ≤ a, χ t = 1)
    (u : lowWeylFourierDomain) :
    Tendsto (fun R : ℝ ↦ lpNorm (fun ξ : Space ↦
      carrierP χ R⁻¹ ξ • (u : L²) ξ - (u : L²) ξ) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ lpNorm (fun ξ : Space ↦ japaneseBracket ξ •
      (carrierP χ R⁻¹ ξ • (u : L²) ξ - (u : L²) ξ)) 2 volume) atTop (𝓝 0) := by
  refine ⟨tendsto_lpNorm_upper_cutoff_sub ha hm hχ hone measurable_id (Lp.memLp (u : L²)), ?_⟩
  have h := tendsto_lpNorm_upper_cutoff_sub ha hm hχ hone measurable_id
    (mem_lowWeylFourierDomain_iff.mp u.property)
  refine h.congr fun R ↦ congrArg (fun f : Space → ℂ ↦ lpNorm f 2 volume) ?_
  funext ξ
  rw [id_eq, smul_sub, smul_comm (japaneseBracket ξ)]

section TimePairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

omit [CompleteSpace E] in
private theorem hasDerivAt_logBand_pairing {Z : ℝ → E} {S : ℝ → Op} {v : E} {D : Op} {t : ℝ}
    (hZ : HasDerivAt Z v t) (hS : HasDerivAt S D t) :
    HasDerivAt (fun x ↦ ⟪Z x, S x (Z x)⟫_ℂ)
      (⟪Z t, D (Z t) + S t v⟫_ℂ + ⟪v, S t (Z t)⟫_ℂ) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hSR : HasDerivAt (fun x ↦ R (S x)) (R D) t :=
    R.hasFDerivAt.comp_hasDerivAt t hS
  exact hZ.inner ℂ (hSR.clm_apply hZ)

private theorem logBand_pairing_deriv_eq {z g f : E} {S D B : Op}
    (hS : S.adjoint = S) (hB : S g = B z) :
    ⟪z, D z + S (g + f)⟫_ℂ + ⟪g + f, S z⟫_ℂ =
      ⟪z, (D + B + B.adjoint) z⟫_ℂ + ⟪z, S f⟫_ℂ + conj ⟪z, S f⟫_ℂ := by
  have h₁ : ⟪g, S z⟫_ℂ = ⟪z, B.adjoint z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hS, hB,
      ContinuousLinearMap.adjoint_inner_right]
  have h₂ : ⟪f, S z⟫_ℂ = conj ⟪z, S f⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hS]
  simp only [map_add, inner_add_left, inner_add_right, hB, h₁, h₂, add_apply]
  abel

omit [CompleteSpace E] in
private theorem logBand_integrable_inner {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → E} (hu : MemLp u 2 (τ[a,b])) (hv : MemLp v 2 (τ[a,b])) :
    IntervalIntegrable (fun t ↦ ⟪u t, v t⟫_ℂ) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  exact (hu.norm.integrable_mul hv.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (.of_forall fun t ↦ norm_inner_le_norm (u t) (v t))

/-- An exact integrated current identity for a partial generator. The tested
right product has a bounded extension; symmetry of the test moves the
opposite product to the adjoint of that extension. -/
theorem integral_logBand_current_on_domain
    {a b : ℝ} (hab : a ≤ b) {Z F : ℝ → E} {G : ℝ → E →ₗ.[ℂ] E}
    {S D B : ℝ → Op} (hdom : ∀ t, Z t ∈ (G t).domain)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t ⟨Z t, hdom t⟩ + F t) t)
    (hS : ∀ t ∈ uIcc a b, HasDerivAt S (D t) t)
    (hself : ∀ t, (S t).adjoint = S t)
    (hB : ∀ t ∈ uIcc a b, S t (G t ⟨Z t, hdom t⟩) = B t (Z t))
    (ha : ⟪Z a, S a (Z a)⟫_ℂ = 0) (hb : ⟪Z b, S b (Z b)⟫_ℂ = 0)
    (hZ₂ : MemLp Z 2 (τ[a,b]))
    (hO : MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Z t)) 2 (τ[a,b]))
    (hSF : MemLp (fun t ↦ S t (F t)) 2 (τ[a,b])) :
    (∫ t in a..b, ⟪Z t, (D t + B t + (B t).adjoint) (Z t)⟫_ℂ) =
      -((∫ t in a..b, ⟪Z t, S t (F t)⟫_ℂ) + conj (∫ t in a..b, ⟪Z t, S t (F t)⟫_ℂ)) := by
  let f (t : ℝ) := ⟪Z t, S t (F t)⟫_ℂ
  let o (t : ℝ) := ⟪Z t, (D t + B t + (B t).adjoint) (Z t)⟫_ℂ
  have hi := logBand_integrable_inner hab hZ₂ hO
  have hf := logBand_integrable_inner hab hZ₂ hSF
  have hfc : IntervalIntegrable (fun t ↦ conj (f t)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x ↦ ⟪Z x, S x (Z x)⟫_ℂ) (o t + f t + conj (f t)) t := by
    rw [← logBand_pairing_deriv_eq (hself t) (hB t ht)]
    exact hasDerivAt_logBand_pairing (hZ t ht) (hS t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi.add hf).add hfc)
  rw [intervalIntegral.integral_add (hi.add hf) hfc, intervalIntegral.integral_add hi hf,
    ha, hb, sub_zero] at h
  have hconj : (∫ t in a..b, conj (f t)) = conj (∫ t in a..b, f t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_conj
  rw [hconj, add_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem absolutelyContinuousOnInterval_bilinear
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {u : ℝ → X} {v : ℝ → Y} {L : X × Y → V}
    (hL : IsBoundedBilinearMap ℝ L)
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ L (u t, v t)) a b := by
  obtain ⟨C, hC, hLC⟩ := hL.bound
  obtain ⟨M, hM⟩ := hu.exists_bound
  obtain ⟨N, hN⟩ := hv.exists_bound
  have hd (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (L (u x, v x)) (L (u y, v y)) ≤
        (C * max N 0) * dist (u x) (u y) + (C * max M 0) * dist (v x) (v y) := by
    calc
      _ ≤ dist (L (u x, v x)) (L (u y, v x)) + dist (L (u y, v x)) (L (u y, v y)) :=
        dist_triangle _ _ _
      _ = ‖L (u x - u y, v x)‖ + ‖L (u y, v x - v y)‖ := by
        simp only [dist_eq_norm, hL.map_sub_left, hL.map_sub_right]
      _ ≤ _ := by
        rw [dist_eq_norm, dist_eq_norm]
        apply add_le_add ((hLC _ _).trans _) ((hLC _ _).trans _)
        · rw [mul_right_comm]
          gcongr
          exact (hN x hx).trans (le_max_left _ _)
        · gcongr
          exact (hM y hy).trans (le_max_left _ _)
  unfold AbsolutelyContinuousOnInterval at hu hv ⊢
  apply squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (show Tendsto _ _ (𝓝 0) from by
      simpa only [mul_zero, add_zero] using (hu.const_mul (C * max N 0)).add
        (hv.const_mul (C * max M 0)))
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hI
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ hd _ _ (hI.1 i hi).1 (hI.1 i hi).2

private theorem integral_logBand_complex_ac
    {a b : ℝ} (hab : a ≤ b) {e j : ℝ → ℂ}
    (he : AbsolutelyContinuousOnInterval e a b)
    (hj : IntervalIntegrable j volume a b)
    (hd : ∀ᵐ t ∂τ[a,b], HasDerivAt e (j t) t)
    (ha : e a = 0) (hb : e b = 0) :
    (∫ t in a..b, j t) = 0 := by
  have hzero (L : ℂ →L[ℝ] ℝ) : (∫ t in a..b, L (j t)) = 0 := by
    have hL := L.lipschitzWith.comp_absolutelyContinuousOnInterval he
    calc
      _ = ∫ t in a..b, deriv (L ∘ e) t := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hab]
        filter_upwards [hd] with t ht
        exact (L.hasFDerivAt.comp_hasDerivAt t ht).deriv.symm
      _ = L (e b) - L (e a) := hL.integral_deriv_eq_sub
      _ = 0 := by simp only [ha, hb, map_zero, sub_zero]
  apply Complex.ext
  · exact (Complex.reCLM.intervalIntegral_comp_comm hj).symm.trans (hzero Complex.reCLM)
  · exact (Complex.imCLM.intervalIntegral_comp_comm hj).symm.trans (hzero Complex.imCLM)

omit [CompleteSpace E] in
private theorem absolutelyContinuousOnInterval_logBand_quadratic
    {a b : ℝ} {Y : ℝ → E} {S : ℝ → Op} (hY : AbsolutelyContinuousOnInterval Y a b)
    (hS : ContDiff ℝ 1 S) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪Y t, S t (Y t)⟫_ℂ) a b := by
  let R : Op →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hSac : AbsolutelyContinuousOnInterval S a b :=
    ContDiffOn.absolutelyContinuousOnInterval (hS.contDiffOn : ContDiffOn ℝ 1 S (uIcc a b))
  have hRac : AbsolutelyContinuousOnInterval (fun t ↦ R (S t)) a b :=
    R.lipschitzWith.comp_absolutelyContinuousOnInterval hSac
  have hSY : AbsolutelyContinuousOnInterval (fun t ↦ R (S t) (Y t)) a b :=
    absolutelyContinuousOnInterval_bilinear
      (L := fun p : (E →L[ℝ] E) × E ↦ p.1 p.2)
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)) hRac hY
  exact absolutelyContinuousOnInterval_bilinear (L := fun p : E × E ↦ ⟪p.1, p.2⟫_ℂ)
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)) hY hSY

/-- Integrated current balance for a weak time derivative on an open
half-line. On each interior slab its Bochner primitive is absolutely
continuous. The weak evolution only uses the partial generator applied to
the field almost everywhere, with the opposite product transferred by
the self-adjoint test. -/
theorem integral_logBand_current_of_weak_deriv_on_domain
    {a₀ a b : ℝ} (ha₀ : a₀ < a) (hab : a ≤ b) {Z F v : ℝ → E}
    {G : ℝ → E →ₗ.[ℂ] E} {S D B : ℝ → Op}
    (hZ : LocallyIntegrableOn Z (Ioi a₀)) (hv : LocallyIntegrableOn v (Ioi a₀))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ t, deriv φ t • Z t) = -(∫ t, φ t • v t))
    (hevol : ∀ᵐ t ∂τ[a,b], ∃ ht : Z t ∈ (G t).domain,
      v t = G t ⟨Z t, ht⟩ + F t ∧ S t (G t ⟨Z t, ht⟩) = B t (Z t))
    (hS : ContDiff ℝ 1 S) (hD : ∀ t, HasDerivAt S (D t) t)
    (hself : ∀ t, (S t).adjoint = S t) (ha : S a = 0) (hb : S b = 0)
    (hZ₂ : MemLp Z 2 (τ[a,b]))
    (hO : MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Z t)) 2 (τ[a,b]))
    (hSF : MemLp (fun t ↦ S t (F t)) 2 (τ[a,b])) :
    (∫ t in a..b, ⟪Z t, (D t + B t + (B t).adjoint) (Z t)⟫_ℂ) =
      -((∫ t in a..b, ⟪Z t, S t (F t)⟫_ℂ) + conj (∫ t in a..b, ⟪Z t, S t (F t)⟫_ℂ)) := by
  obtain ⟨Y, hYZ, _, hYac, hYd⟩ := exists_time_primitive_of_weak_deriv_Ioi hZ hv hweak
  have hs : Ioc a b ⊆ Ioi a₀ := fun _ ht ↦ ha₀.trans ht.1
  let e (t : ℝ) := ⟪Y t, S t (Y t)⟫_ℂ
  let f (t : ℝ) := ⟪Z t, S t (F t)⟫_ℂ
  let o (t : ℝ) := ⟪Z t, (D t + B t + (B t).adjoint) (Z t)⟫_ℂ
  let j (t : ℝ) := o t + f t + conj (f t)
  have he : AbsolutelyContinuousOnInterval e a b :=
    absolutelyContinuousOnInterval_logBand_quadratic (hYac a b ha₀ (ha₀.trans_le hab)) hS
  have hd : ∀ᵐ t ∂τ[a,b], HasDerivAt e (j t) t := by
    filter_upwards [hevol, ae_restrict_of_ae_restrict_of_subset hs hYZ,
      ae_restrict_of_ae_restrict_of_subset hs hYd] with t ht hy hyd
    obtain ⟨hdom, hv', hB⟩ := ht
    have h := hasDerivAt_logBand_pairing hyd (hD t)
    rw [hy, hv', logBand_pairing_deriv_eq (hself t) hB] at h
    exact h
  have hi := logBand_integrable_inner hab hZ₂ hO
  have hf := logBand_integrable_inner hab hZ₂ hSF
  have hfc : IntervalIntegrable (fun t ↦ conj (f t)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩
  have hj : IntervalIntegrable j volume a b := (hi.add hf).add hfc
  have hj₀ : (∫ t in a..b, j t) = 0 :=
    integral_logBand_complex_ac hab he hj hd
      (by simp only [e, ha, zero_apply, inner_zero_right])
      (by simp only [e, hb, zero_apply, inner_zero_right])
  have hconj : (∫ t in a..b, conj (f t)) = conj (∫ t in a..b, f t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_conj
  change (∫ t in a..b, (o t + f t) + conj (f t)) = 0 at hj₀
  rw [intervalIntegral.integral_add (hi.add hf) hfc, intervalIntegral.integral_add hi hf,
    hconj, add_assoc] at hj₀
  exact eq_neg_of_add_eq_zero_left hj₀

/-- The time-mollified weak equation gives the same domain identity on a
smaller slab. Its forcing is exactly the mollified derivative minus the
generator applied at the output time. This formula keeps the error from
time-varying coefficients in the forcing. -/
theorem integral_logBand_current_of_time_mollification
    {a₀ b₀ a b r : ℝ} (hab : a ≤ b) (ha₀ : a₀ < a - r) (hb₀ : b + r < b₀)
    {Z v : ℝ → E} {ρ : ℝ → ℝ} {G : ℝ → E →ₗ.[ℂ] E} {S D B : ℝ → Op}
    (hZ : LocallyIntegrable Z volume) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ Icc (-r) r)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • Z t) = -(∫ t, φ t • v t))
    (hS : ∀ t ∈ uIcc a b, HasDerivAt S (D t) t)
    (hself : ∀ t, (S t).adjoint = S t) (ha : S a = 0) (hb : S b = 0) :
    let Y := fun t ↦ ∫ x, ρ (t - x) • Z x
    ∀ (hdom : ∀ t, Y t ∈ (G t).domain),
    let F := fun t ↦ (∫ x, ρ (t - x) • v x) - G t ⟨Y t, hdom t⟩
    (∀ t ∈ uIcc a b, S t (G t ⟨Y t, hdom t⟩) = B t (Y t)) →
    MemLp Y 2 (τ[a,b]) →
    MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Y t)) 2 (τ[a,b]) →
    MemLp (fun t ↦ S t (F t)) 2 (τ[a,b]) →
    (∫ t in a..b, ⟪Y t, (D t + B t + (B t).adjoint) (Y t)⟫_ℂ) =
      -((∫ t in a..b, ⟪Y t, S t (F t)⟫_ℂ) + conj (∫ t in a..b, ⟪Y t, S t (F t)⟫_ℂ)) := by
  intro Y hdom F hB hY hO hSF
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt Y (G t ⟨Y t, hdom t⟩ + F t) t := by
    rw [uIcc_of_le hab] at ht
    have h := hasDerivAt_time_convolution_of_weak_deriv hZ hρ hρs
      (ha₀.trans_le (sub_le_sub_right ht.1 r)) ((add_le_add_left ht.2 r).trans_lt hb₀) hweak
    change HasDerivAt Y (G t ⟨Y t, hdom t⟩ +
      ((∫ x, ρ (t - x) • v x) - G t ⟨Y t, hdom t⟩)) t
    have he : G t ⟨Y t, hdom t⟩ +
        ((∫ x, ρ (t - x) • v x) - G t ⟨Y t, hdom t⟩) = (∫ x, ρ (t - x) • v x) := by abel
    rw [he]
    exact h
  exact integral_logBand_current_on_domain hab hdom hd hS hself hB
    (by simp only [ha, zero_apply, inner_zero_right])
    (by simp only [hb, zero_apply, inner_zero_right]) hY hO hSF

omit [CompleteSpace E] in
/-- The interval-independent square-mass estimate for the retained pairing
once the derivative is written as a sum of the three error fields and the
tested forcing. This limit applies to either a strong or a weak time identity. -/
theorem tendsto_logBand_retained_of_integral_balance
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {Z T U R W : ι → ℝ → E}
    {p : ι → ℂ} {M : ℝ} (hab : ∀ i, a i ≤ b i)
    (hZ : ∀ i, MemLp (Z i) 2 (τ[a i,b i]))
    (hZb : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂τ[a i,b i]) ≤ M)
    (hT : ∀ i, MemLp (T i) 2 (τ[a i,b i])) (hU : ∀ i, MemLp (U i) 2 (τ[a i,b i]))
    (hR : ∀ i, MemLp (R i) 2 (τ[a i,b i])) (hW : ∀ i, MemLp (W i) 2 (τ[a i,b i]))
    (hTd : Tendsto (fun i ↦ ∫ t, ‖T i t‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hUd : Tendsto (fun i ↦ ∫ t, ‖U i t‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hRd : Tendsto (fun i ↦ ∫ t, ‖R i t‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hWd : Tendsto (fun i ↦ ∫ t, ‖W i t‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hp : ∀ i,
      p i = -((∫ t in a i..b i, ⟪Z i t, T i t⟫_ℂ) +
        (∫ t in a i..b i, ⟪Z i t, U i t⟫_ℂ) + (∫ t in a i..b i, ⟪Z i t, R i t⟫_ℂ) +
        ((∫ t in a i..b i, ⟪Z i t, W i t⟫_ℂ) + conj (∫ t in a i..b i, ⟪Z i t, W i t⟫_ℂ)))) :
    Tendsto p l (𝓝 0) := by
  have h₁ := tendsto_logBand_pairing_of_sq_decay hab hZ hT hZb hTd
  have h₂ := tendsto_logBand_pairing_of_sq_decay hab hZ hU hZb hUd
  have h₃ := tendsto_logBand_pairing_of_sq_decay hab hZ hR hZb hRd
  have h₄ := tendsto_logBand_pairing_of_sq_decay hab hZ hW hZb hWd
  have h₅ := h₄.star
  have h := (((h₁.add h₂).add h₃).add (h₄.add h₅)).neg
  simp only [star_zero, add_zero, neg_zero] at h
  exact h.congr (fun i ↦ (hp i).symm)

/-- Square decay for the retained current with a partial order-one evolution.
Only the product with the current on the left uses a bounded extension.
The defect is computed from that product, its adjoint and the test derivative. -/
theorem tendsto_logBand_retained_pairing_of_sq_decay_on_domain
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {Z F : ι → ℝ → E}
    {G : ι → ℝ → E →ₗ.[ℂ] E} {S D B P T U : ι → ℝ → Op} {M : ℝ}
    (hab : ∀ i, a i ≤ b i) (hdom : ∀ i t, Z i t ∈ (G i t).domain)
    (hZ : ∀ i t, t ∈ uIcc (a i) (b i) →
      HasDerivAt (Z i) (G i t ⟨Z i t, hdom i t⟩ + F i t) t)
    (hS : ∀ i t, t ∈ uIcc (a i) (b i) → HasDerivAt (S i) (D i t) t)
    (hself : ∀ i t, (S i t).adjoint = S i t)
    (hB : ∀ i t, t ∈ uIcc (a i) (b i) → S i t (G i t ⟨Z i t, hdom i t⟩) = B i t (Z i t))
    (ha : ∀ i, ⟪Z i (a i), S i (a i) (Z i (a i))⟫_ℂ = 0)
    (hb : ∀ i, ⟪Z i (b i), S i (b i) (Z i (b i))⟫_ℂ = 0)
    (hZ₂ : ∀ i, MemLp (Z i) 2 (τ[a i,b i]))
    (hZb : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂τ[a i,b i]) ≤ M)
    (hSF : ∀ i, MemLp (fun t ↦ S i t (F i t)) 2 (τ[a i,b i]))
    (hP : ∀ i, MemLp (fun t ↦ P i t (Z i t)) 2 (τ[a i,b i]))
    (hT : ∀ i, MemLp (fun t ↦ T i t (Z i t)) 2 (τ[a i,b i]))
    (hU : ∀ i, MemLp (fun t ↦ U i t (Z i t)) 2 (τ[a i,b i]))
    (hTd : Tendsto (fun i ↦ ∫ t, ‖T i t (Z i t)‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hUd : Tendsto (fun i ↦ ∫ t, ‖U i t (Z i t)‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0))
    (hFd : Tendsto (fun i ↦ ∫ t, ‖S i t (F i t)‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0)) :
    let R := fun i t ↦ D i t + B i t + (B i t).adjoint - P i t - T i t - U i t
    (∀ i, MemLp (fun t ↦ R i t (Z i t)) 2 (τ[a i,b i])) →
    Tendsto (fun i ↦ ∫ t, ‖R i t (Z i t)‖ ^ 2 ∂τ[a i,b i]) l (𝓝 0) →
    Tendsto (fun i ↦ ∫ t in a i..b i, ⟪Z i t, P i t (Z i t)⟫_ℂ) l (𝓝 0) := by
  intro R hR hRd
  apply tendsto_logBand_retained_of_integral_balance hab hZ₂ hZb hT hU hR hSF hTd hUd hRd hFd
  intro i
  have heq (t : ℝ) :
      (D i t + B i t + (B i t).adjoint) (Z i t) =
        P i t (Z i t) + T i t (Z i t) + U i t (Z i t) + R i t (Z i t) := by
    simp only [R, add_apply, sub_apply]
    abel
  have hO : MemLp (fun t ↦ (D i t + B i t + (B i t).adjoint) (Z i t)) 2 (τ[a i,b i]) := by
    simp_rw [heq]
    exact ((hP i).add (hT i)).add (hU i) |>.add (hR i)
  have h := integral_logBand_current_on_domain (hab i) (hdom i) (hZ i) (hS i)
    (hself i) (hB i) (ha i) (hb i) (hZ₂ i) hO (hSF i)
  have hiP := logBand_integrable_inner (hab i) (hZ₂ i) (hP i)
  have hiT := logBand_integrable_inner (hab i) (hZ₂ i) (hT i)
  have hiU := logBand_integrable_inner (hab i) (hZ₂ i) (hU i)
  have hiR := logBand_integrable_inner (hab i) (hZ₂ i) (hR i)
  simp_rw [heq, inner_add_right] at h
  rw [intervalIntegral.integral_add ((hiP.add hiT).add hiU) hiR,
    intervalIntegral.integral_add (hiP.add hiT) hiU, intervalIntegral.integral_add hiP hiT] at h
  rw [← add_eq_zero_iff_eq_neg] at h ⊢
  convert h using 1; abel

end TimePairing

section PhysicalCurrent

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

/-- The physical Fourier domain on the two positive-frequency components. -/
@[expose] def logBandFourierDomain : Submodule ℂ PairL² where
  carrier := {u | ∀ i : Fin 2, (𝓕 (u i) : L²) ∈ lowWeylFourierDomain}
  zero_mem' i := by
    rw [show (0 : PairL²) i = 0 from rfl, FourierTransform.fourier_zero]
    exact Submodule.zero_mem _
  add_mem' {u v} hu hv i := by
    change (𝓕 (u i + v i) : L²) ∈ lowWeylFourierDomain
    rw [FourierTransform.fourier_add]
    exact Submodule.add_mem _ (hu i) (hv i)
  smul_mem' c u hu i := by
    change (𝓕 (c • u i) : L²) ∈ lowWeylFourierDomain
    rw [FourierTransform.fourier_smul]
    exact Submodule.smul_mem _ c (hu i)

/-- The signed angular current on its physical Weyl representation
preserves the order-one Fourier domain, and is self-adjoint. -/
theorem logBand_physical_current_domain {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℝ} {H J : ℝ} {y₀ : Space} {W : Op}
    (hH : 0 < H)
    (hs : NarrowWindowSymbolJets K y₀ J (fun y z ↦ q y z • hillCurrentMatrix))
    (hW : RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ q y z • hillCurrentMatrix) W) :
    (∀ u ∈ logBandFourierDomain, W u ∈ logBandFourierDomain) ∧ W.adjoint = W := by
  let s (y z : Space) := q y z • hillCurrentMatrix
  let μ : Measure Space := volume + Measure.dirac (0 : Space)
  let a (i j : Fin 2) := narrowWindowEntryAmplitude (fun y z ↦ s y z i j) y₀ H
  let B (l : Space) := narrowWindowEnvelopeConstant K * J * japaneseBracket l ^ (-8 : ℤ)
  have he (i j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      s y z i j = s y₀ z i j := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X i j)
        (hs.eq_exterior y hy z)
  have ham (i j : Fin 2) : Measurable (Function.uncurry (a i j)) :=
    measurable_narrowWindowEntryAmplitude hK H (hs.contDiff i j).continuous (he i j)
  have haB (i j : Fin 2) (l z : Space) : ‖a i j l z‖ ≤ B l :=
    (scale_narrowWindowEntryAmplitude hK (q := fun y z ↦ s y z i j) hH (hs.contDiff i j)
      (fun n hn t ↦ hs.norm_iteratedFDeriv_le n hn t i j) (he i j) l z z).1
  have hBi : Integrable B μ := (integrable_shift_weight (-8) (by norm_num)).const_mul _
  have hm : Integrable (fun l ↦ B l * (2 * japaneseBracket l)) μ := by
    convert (integrable_shift_weight (-7) (by norm_num)).const_mul
      (narrowWindowEnvelopeConstant K * J * 2) using 1
    funext l
    calc
      _ = (narrowWindowEnvelopeConstant K * J * 2) *
          (japaneseBracket l ^ (-8 : ℤ) * japaneseBracket l) := by dsimp [B]; ring
      _ = _ := by rw [← zpow_add_one₀ (japaneseBracket_pos l).ne']; rfl
  constructor
  · intro u hu i
    have hrow := narrowWindow_matrix_row_ae hK hH hs.contDiff hs.norm_iteratedFDeriv_le
      hs.eq_exterior hW u i
    have hentry (j : Fin 2) := exists_weylFourierOp_clm (μ := μ) (ham i j) hBi
      (.of_forall (haB i j))
    choose V hV _ using hentry
    have hsum : (𝓕 ((W u) i) : L²) = V 0 (𝓕 (u 0) : L²) + V 1 (𝓕 (u 1) : L²) := by
      apply Lp.ext
      filter_upwards [hrow, hV 0 (𝓕 (u 0) : L²), hV 1 (𝓕 (u 1) : L²),
        Lp.coeFn_add (V 0 (𝓕 (u 0) : L²)) (V 1 (𝓕 (u 1) : L²))] with x hx h₀ h₁ hsum
      rw [Fin.sum_univ_two] at hx
      exact hx.trans ((congrArg₂ (· + ·) h₀.symm h₁.symm).trans hsum.symm)
    rw [hsum]
    exact Submodule.add_mem _
      (mem_lowWeylFourierDomain_of_orderZero (ham i 0) (.of_forall (haB i 0)) hm
        (hu 0) (hV 0 _))
      (mem_lowWeylFourierDomain_of_orderZero (ham i 1) (.of_forall (haB i 1)) hm
        (hu 1) (hV 1 _))
  · have hherm (y z : Space) : (s y z).IsHermitian := by
      change (q y z • hillCurrentMatrix).IsHermitian
      apply Matrix.ext
      simp only [Fin.forall_fin_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
        hillCurrentMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.real_smul, map_mul, Complex.conj_ofReal, map_zero, mul_zero,
        map_div₀, map_one, Complex.conj_I, map_neg, map_ofNat, mul_neg, div_neg, neg_neg, and_self]
    exact ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_narrowWindow_weyl hK (q := s) hH hs.contDiff hs.norm_iteratedFDeriv_le
        hs.eq_exterior hherm hW)

/-- The two-component physical test times the discarded order-one Weyl
generator has a bounded extension on the weighted Fourier domain.
The hypotheses identify the Fourier rows and each discarded midpoint
amplitude. The estimate sums the four scalar products in each row. -/
theorem exists_logBand_physical_domain_right_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {σ c R Q A : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {χ : Space → ℝ}
    {q p : Fin 2 → Fin 2 → Space → Space → ℂ}
    {W : Op} {T : logBandFourierDomain → PairL²}
    {V : logBandFourierDomain → Fin 2 → Fin 2 → L²}
    (hqm : ∀ i j, Measurable (Function.uncurry (q i j)))
    (hpm : ∀ i j, Measurable (Function.uncurry (p i j)))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i j l x, ‖q i j l x‖ ≤ Q)
    (hp : ∀ i j l x, ‖p i j l x‖ ≤ A * (1 + ‖σ • x‖))
    (hs : ∀ i j l x, q i j l x ≠ 0 → σ • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν)
    (hW : ∀ (u : PairL²) i, (𝓕 ((W u) i) : L²) =ᵐ[volume]
      fun x ↦ ∑ j, weylFourierOp μ (q i j) (𝓕 (u j) : L²) x)
    (hT : ∀ (u : logBandFourierDomain) i,
      (𝓕 ((T u) i) : L²) = V u i 0 + V u i 1)
    (hV : ∀ (u : logBandFourierDomain) i j,
      V u i j =ᵐ[volume] weylFourierOp ν
        (fun l x ↦ ((1 - χ (σ • x) : ℝ) : ℂ) * p i j l x) (𝓕 ((u : PairL²) j) : L²)) :
    ∃ E : Op, (∀ u : logBandFourierDomain, W (T u) = E u) ∧
      ‖E‖ ≤ 8 * (Q * A * (1 + R) * (σ / c) ^ (5 : ℕ) * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν)) := by
  have hentry (i j : Fin 2) := exists_weylFourierOp_clm (μ := μ) (hqm i j) (integrable_const Q)
    (.of_forall (hq i j))
  choose S hS _ using hentry
  have htail (i j k : Fin 2) := exists_logBand_divided_order_one_domain_tail
    hσ hσ₁ hc hR hQ hA (hqm i j) (hpm j k) hχm hχ (hq i j) (hp j k) (hs i j)
    hU hsep hμ hν (hS i j)
  choose E hE hEn _ using htail
  let ε := Q * A * (1 + R) * (σ / c) ^ (5 : ℕ) * 3 ^ (6 : ℕ) *
    (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) * (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν)
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    positivity
  let F : L² ≃ₗᵢ[ℂ] L² := Lp.fourierTransformₗᵢ Space ℂ
  let row (i j k : Fin 2) : PairL² →L[ℂ] L² :=
    (E i j k).comp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (PiLp.proj 2 _ k))
  let e (i : Fin 2) : PairL² →L[ℂ] L² := row i 0 0 + row i 0 1 + (row i 1 0 + row i 1 1)
  let P : Op := (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (e i))
  have hP (u : PairL²) (i : Fin 2) : F ((P u) i) = e i u := F.apply_symm_apply _
  have hW' (u : PairL²) (i : Fin 2) :
      F ((W u) i) = S i 0 (F (u 0)) + S i 1 (F (u 1)) := by
    apply Lp.ext
    filter_upwards [hW u i, hS i 0 (F (u 0)), hS i 1 (F (u 1)),
      Lp.coeFn_add (S i 0 (F (u 0))) (S i 1 (F (u 1)))] with x hx h₀ h₁ hsum
    rw [Fin.sum_univ_two] at hx
    exact hx.trans ((congrArg₂ (· + ·) h₀.symm h₁.symm).trans hsum.symm)
  refine ⟨P, ?_, ?_⟩
  · intro u
    apply PiLp.ext
    intro i
    apply F.injective
    have hV' (j k : Fin 2) : S i j (V u j k) = E i j k (F ((u : PairL²) k)) :=
      hE i j k ⟨_, u.property k⟩ _ (hV u j k)
    rw [hP, hW', show F ((T u) 0) = _ from hT u 0, show F ((T u) 1) = _ from hT u 1,
      map_add, map_add, hV', hV', hV', hV']
    rfl
  · apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 8 * ε by positivity)
    intro u
    have hrow (i j k : Fin 2) : ‖row i j k u‖ ≤ ε * ‖u‖ := by
      change ‖E i j k (F (u k))‖ ≤ _
      exact ((E i j k).le_opNorm _).trans (mul_le_mul (hEn i j k)
        ((F.norm_map _).trans_le (PiLp.norm_apply_le u k)) (norm_nonneg _) hε)
    have hcoord (i : Fin 2) : ‖(P u) i‖ ≤ 4 * (ε * ‖u‖) := by
      rw [← F.norm_map _, hP]
      change ‖row i 0 0 u + row i 0 1 u + (row i 1 0 u + row i 1 1 u)‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hrow i 0 0) (hrow i 0 1)))
        ((norm_add_le _ _).trans (add_le_add (hrow i 1 0) (hrow i 1 1))) |>.trans_eq (by ring))
    change ‖P u‖ ≤ 8 * ε * ‖u‖
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hcoord 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hcoord 1) 2, sq_nonneg (ε * ‖u‖)]

/-- The signed Hill current bracket remains the retained principal term
for the full tested product on the weighted domain. An exact discarded
right product contributes its norm and the norm of its adjoint, after
division by the physical scale. -/
theorem exists_logBand_hill_domain_ordered_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q k χ : Space → Space → ℝ} {V H : ℝ} {y₀ : Space}
      {W A E : Op} {G : logBandFourierDomain → PairL²},
      y₀ ∉ K → 0 < H → (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s x.1 x.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ g x.1 x.2 i j) t‖ ≤
        M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, s y z = s y₀ z) → (∀ y ∉ K, ∀ z, g y z = g y₀ z) →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      (∀ u : logBandFourierDomain, W (G u - A u) = E u) →
      let f := fun y z ↦ (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
      ∃ B P : Op,
        (∀ u : logBandFourierDomain, W (H⁻¹ • G u) = B u) ∧
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (f y z)ᴴ + f y z) P ∧
        ‖B.adjoint + B - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) + (2 * H⁻¹) * ‖E‖ := by
  obtain ⟨C, hC, hcomp⟩ := exists_logBand_hill_current_ordered_defect hK hL hM
  refine ⟨C, hC, ?_⟩
  intro q k χ V H y₀ W A E G hy₀ hH hχ s g hs hg hsj hgj hse hge hW hA htail f
  obtain ⟨P, hP, hPn⟩ := hcomp hy₀ hH hχ hs hg hsj hgj hse hge hW hA
  have hs' : NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) s :=
    ⟨fun i j ↦ (hs i j).of_le (by norm_num), fun n hn ↦ hsj n (by omega), hse⟩
  have hWself : W.adjoint = W := (logBand_physical_current_domain hK hH hs' hW).2
  let B : Op := H⁻¹ • (W.comp A + E)
  refine ⟨B, P, ?_, hP, ?_⟩
  · intro u
    have he := htail u
    rw [map_sub] at he
    change W ((H⁻¹ : ℝ) • G u) = H⁻¹ • (W (A u) + E u)
    rw [ContinuousLinearMap.map_smul_of_tower, ← he]
    congr 1
    abel
  · have hscaled (X : Op) : (H⁻¹ • X).adjoint = H⁻¹ • X.adjoint := by
      change (((H⁻¹ : ℝ) : ℂ) • X).adjoint = (((H⁻¹ : ℝ) : ℂ) • X.adjoint)
      rw [map_smulₛₗ]
      exact congrArg (fun c : ℂ ↦ c • X.adjoint) (Complex.conj_ofReal _)
    have hsum : B.adjoint + B - P =
        (H⁻¹ • (A.adjoint.comp W + W.comp A) - P) + H⁻¹ • (E.adjoint + E) := by
      simp only [B, hscaled, map_add, ContinuousLinearMap.adjoint_comp, hWself, smul_add]
      abel
    rw [hsum]
    apply (norm_add_le _ _).trans (add_le_add hPn _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    calc
      _ ≤ H⁻¹ * (2 * ‖E‖) := mul_le_mul_of_nonneg_left
        (by simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E)
        (inv_nonneg.mpr hH.le)
      _ = _ := by ring

end PhysicalCurrent

end NLW

module

public import NLW.Scalar.WeylBound
public import NLW.Scalar.WeylCompose

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Scalar.WeylMetricGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Diagonal transport testing on an operator domain -/

public section

open MeasureTheory Set LineDeriv
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal LineDeriv SchwartzMap

namespace NLW

/-- The diagonal boundary identity for a partial generator. The symmetry step
uses only the evolved vector and its image under the test. -/
theorem integral_low_diagonal_boundary_on_domain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    {Q Q' : ℝ → E →L[ℂ] E} {Y F : ℝ → E} {P : ℝ → E →ₗ.[ℂ] E}
    (hYdom : ∀ x, Y x ∈ (P x).domain)
    (hQYdom : ∀ x, Q x (Y x) ∈ (P x).domain)
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (Q' x) x)
    (hY : ∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • P x ⟨Y x, hYdom x⟩ + F x) x)
    (hP : ∀ x ∈ uIcc a b,
      inner ℂ (P x ⟨Y x, hYdom x⟩) (Q x (Y x)) =
        inner ℂ (Y x) (P x ⟨Q x (Y x), hQYdom x⟩))
    (hself : ∀ x ∈ uIcc a b, (Q x).adjoint = Q x)
    (ha : Q a = 0) (hb : Q b = 0) :
    let μ := volume.restrict (Ioc a b)
    let D := fun x ↦ Q' x (Y x) + Complex.I •
      (P x ⟨Q x (Y x), hQYdom x⟩ - Q x (P x ⟨Y x, hYdom x⟩))
    MemLp Y 2 μ → MemLp F 2 μ → MemLp (fun x ↦ Q x (Y x)) 2 μ → MemLp D 2 μ →
    (∫ x in a..b, (inner ℂ (Y x) (D x)).re) +
      2 * (∫ x in a..b, (inner ℂ (Q x (Y x)) (F x)).re) = 0 := by
  intro μ D hY₂ hF₂ hQY₂ hD₂
  have integrate {U V : ℝ → E} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
      IntervalIntegrable (fun x ↦ (inner ℂ (U x) (V x)).re) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    refine Integrable.re (𝕜 := ℂ) ?_
    exact (L2.integrable_inner (𝕜 := ℂ) (hU.toLp U) (hV.toLp V)).congr (by
      filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with x hxU hxV
      rw [hxU, hxV])
  have hD := integrate hY₂ hD₂
  have hF := integrate hQY₂ hF₂
  have hderiv x (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t ↦ (inner ℂ (Y t) (Q t (Y t))).re)
        ((inner ℂ (Y x) (D x)).re + 2 * (inner ℂ (Q x (Y x)) (F x)).re) x := by
    have hy := hY x hx
    let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    have hQR : HasDerivAt (fun t ↦ R (Q t)) (R (Q' x)) x :=
      R.hasFDerivAt.comp_hasDerivAt x (hQ x hx)
    have hQY := hQR.clm_apply hy
    have hd := hy.inner ℂ hQY
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
    change (inner ℂ (Y x) (Q' x (Y x) + Q x (-Complex.I • P x ⟨Y x, hYdom x⟩ + F x)) +
      inner ℂ (-Complex.I • P x ⟨Y x, hYdom x⟩ + F x) (Q x (Y x))).re = _
    have hf : inner ℂ (Y x) (Q x (F x)) = inner ℂ (Q x (Y x)) (F x) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hself x hx]
    have hi : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
    have hforce : (inner ℂ (F x) (Q x (Y x))).re =
        (inner ℂ (Q x (Y x)) (F x)).re := inner_re_symm (𝕜 := ℂ) _ _
    simp only [D, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_sub_right, hi, hP x hx, hf, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, neg_zero, zero_sub]
    rw [hforce]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hD.add (hF.const_mul 2))
  rw [intervalIntegral.integral_add hD (hF.const_mul 2), intervalIntegral.integral_const_mul] at h
  simpa [ha, hb] using h

section SchwartzDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

local notation "S" => 𝓢(X, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure X)
local notation "ι₂" => SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure X)

/-- Realize a linear operator on Schwartz functions as a partial spatial
operator on (L²), with domain exactly the image of Schwartz space. -/
noncomputable def schwartzDomainOperator (A : S →ₗ[ℂ] S) : L² →ₗ.[ℂ] L² where
  domain := LinearMap.range (ι₂).toLinearMap
  toFun := (ι₂).toLinearMap.comp (A.comp
    (LinearEquiv.ofInjective (ι₂).toLinearMap
      (SchwartzMap.injective_toLp two_ne_zero volume)).symm.toLinearMap)

/-- The domain of the (L²) realization on Schwartz data. -/
theorem mem_schwartzDomainOperator (A : S →ₗ[ℂ] S) (f : S) :
    ι₂ f ∈ (schwartzDomainOperator A).domain :=
  ⟨f, rfl⟩

/-- Evaluating the partial realization on a Schwartz representative. -/
@[simp] theorem schwartzDomainOperator_apply (A : S →ₗ[ℂ] S) (f : S) :
    schwartzDomainOperator A ⟨ι₂ f, mem_schwartzDomainOperator A f⟩ = ι₂ (A f) := by
  change ι₂ (A ((LinearEquiv.ofInjective (ι₂).toLinearMap
    (SchwartzMap.injective_toLp two_ne_zero volume)).symm
      ((LinearEquiv.ofInjective (ι₂).toLinearMap
        (SchwartzMap.injective_toLp two_ne_zero volume)) f))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The domain of this realization is dense in spatial (L²). -/
theorem dense_schwartzDomainOperator (A : S →ₗ[ℂ] S) :
    Dense ((schwartzDomainOperator A).domain : Set L²) := by
  change DenseRange (fun f : S ↦ f.toLp 2 volume)
  exact SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top

/-- One summand of the Weyl transport generator for a real coefficient
(B). Multiplication surrounds the derivative in the two possible orders. -/
noncomputable def schwartzTransportDirection (v : X) (B : X → ℝ) : S →L[ℂ] S :=
  (-Complex.I / 2) •
    ((SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ))).comp (lineDerivOpCLM ℂ S v) +
      (lineDerivOpCLM ℂ S v).comp (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ))))

omit [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
private theorem transport_mul_temperate {B : X → ℝ} (hB : B.HasTemperateGrowth) :
    (fun x ↦ (B x : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp hB

omit [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
/-- The pointwise formula for the Weyl quantization of the directional
transport symbol. The second derivative term includes half the divergence. -/
theorem schwartzTransportDirection_apply (v : X) {B : X → ℝ}
    (hB : B.HasTemperateGrowth) (f : S) (y : X) :
    schwartzTransportDirection v B f y = (-Complex.I / 2) *
      ((B y : ℂ) * fderiv ℝ (f : X → ℂ) y v +
        fderiv ℝ (fun x ↦ (B x : ℂ) * f x) y v) := by
  have hm : (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ)) f : X → ℂ) =
      fun x ↦ (B x : ℂ) * f x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (transport_mul_temperate hB), smul_eq_mul]
  simp only [schwartzTransportDirection, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (transport_mul_temperate hB),
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hm, smul_eq_mul]

/-- Integration by parts transfers a directional derivative to the first
factor with a minus sign on the Schwartz domain. -/
theorem inner_schwartz_directional_derivative (v : X) (f g : S) :
    inner ℂ (ι₂ f) (ι₂ (∂_{v} g)) = -inner ℂ (ι₂ (∂_{v} f)) (ι₂ g) := by
  simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq]
  exact SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left f g
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := ℂ)).toContinuousLinearMap v

private theorem inner_schwartz_mul_real {B : X → ℝ} (hB : B.HasTemperateGrowth)
    (f g : S) :
    inner ℂ (ι₂ (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ)) f)) (ι₂ g) =
    inner ℂ (ι₂ f) (ι₂ (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ)) g)) := by
  simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (transport_mul_temperate hB),
      SchwartzMap.smulLeftCLM_apply_apply (transport_mul_temperate hB),
      inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

/-- The symmetrized physical transport direction is symmetric on Schwartz
data by spatial integration by parts. -/
theorem inner_schwartzTransportDirection (v : X) {B : X → ℝ}
    (hB : B.HasTemperateGrowth) (f g : S) :
    inner ℂ (ι₂ (schwartzTransportDirection v B f)) (ι₂ g) =
      inner ℂ (ι₂ f) (ι₂ (schwartzTransportDirection v B g)) := by
  let M := SchwartzMap.smulLeftCLM ℂ (fun x ↦ (B x : ℂ))
  have h₁ : inner ℂ (ι₂ (M (∂_{v} f))) (ι₂ g) =
      -inner ℂ (ι₂ f) (ι₂ (∂_{v} (M g))) := by
    rw [inner_schwartz_mul_real hB]
    rw [inner_schwartz_directional_derivative v f (M g), neg_neg]
  have h₂ : inner ℂ (ι₂ (∂_{v} (M f))) (ι₂ g) =
      -inner ℂ (ι₂ f) (ι₂ (M (∂_{v} g))) := by
    rw [← inner_schwartz_mul_real hB]
    rw [inner_schwartz_directional_derivative v (M f) g, neg_neg]
  change inner ℂ (ι₂ ((-Complex.I / 2) • (M (∂_{v} f) + ∂_{v} (M f)))) (ι₂ g) =
    inner ℂ (ι₂ f) (ι₂ ((-Complex.I / 2) • (M (∂_{v} g) + ∂_{v} (M g))))
  simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, h₁, h₂, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
  ring

/-- The spatial Weyl transport generator for the real vector field given by
its components in the directions `v`. -/
noncomputable def schwartzTransport {n : ℕ} (v : Fin n → X) (B : Fin n → X → ℝ) :
    S →L[ℂ] S :=
  ∑ i, schwartzTransportDirection (v i) (B i)

/-- Symmetry of the full physical transport term on the dense Schwartz
domain of its spatial (L²) realization. -/
theorem inner_schwartzTransport {n : ℕ} (v : Fin n → X)
    {B : Fin n → X → ℝ} (hB : ∀ i, (B i).HasTemperateGrowth) (f g : S) :
    inner ℂ (ι₂ (schwartzTransport v B f)) (ι₂ g) =
      inner ℂ (ι₂ f) (ι₂ (schwartzTransport v B g)) := by
  simp only [schwartzTransport, FunLike.coe_sum, Finset.sum_apply, map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_schwartzTransportDirection (v i) (hB i) f g

end SchwartzDomain

section WeylDomain

open Filter

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The order-one domain in spatial Fourier coordinates. -/
@[expose] def lowWeylFourierDomain : Submodule ℂ L² where
  carrier := {u | MemLp (fun ξ ↦ japaneseBracket ξ • u ξ) 2 volume}
  zero_mem' := by
    refine (MemLp.zero : MemLp (0 : Space → ℂ) 2 volume).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hξ
    change (0 : ℂ) = japaneseBracket ξ • (0 : L²) ξ
    rw [hξ, Pi.zero_apply, smul_zero]
  add_mem' {u v} hu hv := (hu.add hv).ae_eq ((Lp.coeFn_add u v).mono
    fun ξ hξ ↦ by simp only [Pi.add_apply] at hξ ⊢; rw [hξ, smul_add])
  smul_mem' c u hu := (hu.const_smul c).ae_eq ((Lp.coeFn_smul c u).mono
    fun ξ hξ ↦ by simp only [Pi.smul_apply] at hξ ⊢; rw [hξ, smul_comm])

/-- Membership in the Fourier domain is the square-integrability of the weighted representative. -/
theorem mem_lowWeylFourierDomain_iff {u : L²} :
    u ∈ lowWeylFourierDomain ↔ MemLp (fun ξ ↦ japaneseBracket ξ • u ξ) 2 volume := by
  unfold lowWeylFourierDomain
  rfl

/-- A Weyl test with an integrable shift envelope and one shift moment
preserves the actual order-one domain. -/
theorem mem_lowWeylFourierDomain_of_orderZero {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    {u w : L²} (hu : u ∈ lowWeylFourierDomain)
    (hw : (w : Space → ℂ) =ᵐ[volume] weylFourierOp μ q u) :
    w ∈ lowWeylFourierDomain := by
  rw [mem_lowWeylFourierDomain_iff] at hu ⊢
  have h := (memLp_weylShiftIntegral (μ := μ) (q := q) (v := u) (A := A) 1 0 hq
    (by simpa only [Real.rpow_zero, mul_one] using hA)
    (by simpa using hm) (by simpa only [Real.rpow_one] using hu)).2.1
  have h' : MemLp (fun ξ ↦ japaneseBracket ξ • weylFourierOp μ q u ξ) 2 volume := by
    simpa only [sub_zero, Real.rpow_one, weylShiftIntegral, weylFourierOp] using h
  exact h'.ae_eq (hw.symm.mono fun ξ hξ ↦ by rw [hξ])

/-- An order-one amplitude maps the weighted Fourier domain into spatial `L²`. -/
theorem low_weyl_order_one_memLp {μ : Measure Space} {q : Space → Space → ℂ}
    {A : Space → ℝ} (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    {u : Space → ℂ} (hu : MemLp (fun ξ ↦ japaneseBracket ξ • u ξ) 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) μ) ∧
      MemLp (weylFourierOp μ q u) 2 volume := by
  obtain ⟨hi, h, _⟩ := memLp_weylShiftIntegral (μ := μ) (q := q) (A := A) (v := u) 1 1 hq
    (by simpa only [Real.rpow_one] using hA)
    (by simpa using hm) (by simpa only [Real.rpow_one] using hu)
  have he : weylShiftIntegral μ q u = weylFourierOp μ q u := rfl
  exact ⟨hi, by simpa only [sub_self, Real.rpow_zero, one_smul, he] using h⟩

/-- A first-order Weyl generator as a partial operator on spatial Fourier
(L²). Its domain has one weighted square-integrable frequency moment. -/
@[expose] noncomputable def lowWeylFourierGenerator {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ) : L² →ₗ.[ℂ] L² := by
  let D := lowWeylFourierDomain
  let W (u : D) := weylFourierOp μ q (u : L²)
  have hW (u : D) := low_weyl_order_one_memLp hq hA hm (mem_lowWeylFourierDomain_iff.mp u.property)
  let act (u : D) : L² := (hW u).2.toLp (W u)
  have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod μ) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving
  refine { domain := D, toFun := { toFun := act, map_add' := ?_, map_smul' := ?_ } }
  · intro u v
    have hin : (fun ξ ↦ ((u + v : D) : L²) ξ) =ᵐ[volume] fun ξ ↦ (u : L²) ξ + (v : L²) ξ :=
      Lp.coeFn_add (u : L²) (v : L²)
    apply Lp.ext
    filter_upwards [(hW (u + v)).2.coeFn_toLp, (hW u).2.coeFn_toLp,
      (hW v).2.coeFn_toLp, Lp.coeFn_add (act u) (act v),
      (hW u).1, (hW v).1, Measure.ae_ae_of_ae_prod (hshift.ae hin)] with
      ξ hsum hu hv hadd hui hvi hξ
    change act (u + v) ξ = (act u + act v) ξ
    rw [hadd, Pi.add_apply, hsum, hu, hv]
    simp only [weylFourierOp, ← integral_add hui hvi]
    apply integral_congr_ae
    filter_upwards [hξ] with z hz
    change ((u + v : D) : L²) (ξ - z) = (u : L²) (ξ - z) + (v : L²) (ξ - z) at hz
    rw [hz, mul_add]
  · intro c u
    have hin : (fun ξ ↦ ((c • u : D) : L²) ξ) =ᵐ[volume] fun ξ ↦ c * (u : L²) ξ :=
      Lp.coeFn_smul c (u : L²)
    apply Lp.ext
    filter_upwards [(hW (c • u)).2.coeFn_toLp, (hW u).2.coeFn_toLp, Lp.coeFn_smul c (act u),
      Measure.ae_ae_of_ae_prod (hshift.ae hin)] with ξ hs hu hscaled hξ
    change act (c • u) ξ = (c • act u) ξ
    rw [hscaled, Pi.smul_apply, hs, hu]
    simp only [weylFourierOp, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hξ] with z hz
    change ((c • u : D) : L²) (ξ - z) = c * (u : L²) (ξ - z) at hz
    rw [hz, mul_left_comm]

/-- Its Fourier representative is the unsandwiched midpoint Weyl action. -/
theorem lowWeylFourierGenerator_apply_ae {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    (u : lowWeylFourierDomain) :
    (lowWeylFourierGenerator hq hA hm u : Space → ℂ) =ᵐ[volume] weylFourierOp μ q (u : L²) :=
  (low_weyl_order_one_memLp hq hA hm (mem_lowWeylFourierDomain_iff.mp u.property)).2.coeFn_toLp

private theorem integrable_low_weyl_pairing {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    (u : lowWeylFourierDomain) (w : L²) :
    Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (u : L²) (p.2 - p.1) * conj (w p.2)) (μ.prod volume) := by
  let k (z ξ : Space) := (‖q z ξ‖ : ℂ)
  let v (ξ : Space) := (‖(u : L²) ξ‖ : ℂ)
  have hk : Measurable (Function.uncurry k) := Complex.continuous_ofReal.measurable.comp hq.norm
  have hkA : ∀ᵐ z ∂μ, ∀ ξ, ‖k z ξ‖ ≤ A z * japaneseBracket ξ := by
    simpa only [k, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hA
  have hv : MemLp (fun ξ ↦ japaneseBracket ξ • v ξ) 2 volume := by
    refine (mem_lowWeylFourierDomain_iff.mp u.property).congr_norm
      ((lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable).smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (u : L²)).norm))
      (.of_forall fun ξ ↦ ?_)
    simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hAbs := (low_weyl_order_one_memLp hk hkA hm hv).2.re
  have hprod : Integrable (fun ξ ↦ (weylFourierOp μ k v ξ).re * ‖w ξ‖) volume :=
    hAbs.integrable_mul (q := 2) (Lp.memLp w).norm
  have hK : AEStronglyMeasurable (fun p : Space × Space ↦
      q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * (u : L²) (p.2 - p.1) * conj (w p.2))
      (μ.prod volume) := by
    have harg : Measurable (fun p : Space × Space ↦ (p.1, p.2 - (1 / 2 : ℝ) • p.1)) := by
      fun_prop
    exact (((hq.comp harg).mul ((Lp.stronglyMeasurable (u : L²)).measurable.comp
      (measurable_snd.sub measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable w).measurable.comp
        measurable_snd))).aestronglyMeasurable
  refine (integrable_prod_iff' hK).2
    ⟨(low_weyl_order_one_memLp hq hA hm (mem_lowWeylFourierDomain_iff.mp u.property)).1.mono fun ξ hξ ↦
      hξ.mul_const (conj (w ξ)), hprod.congr (.of_forall fun ξ ↦ ?_)⟩
  dsimp only [weylFourierOp, k, v]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, norm_mul,
    Complex.norm_conj, integral_mul_const]

/-- A real first-order Weyl symbol is symmetric on the order-one Fourier
domain, including when one of the vectors is the output of an order-zero
Weyl test. Absolute integrability of the pairing follows from the shift bound. -/
theorem inner_lowWeylFourierGenerator {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    (hμ : Measure.map (fun z : Space ↦ -z) μ = μ)
    (hreal : ∀ z ξ, conj (q (-z) ξ) = q z ξ)
    (u w : lowWeylFourierDomain) :
    inner ℂ (lowWeylFourierGenerator hq hA hm u) (w : L²) =
      inner ℂ (u : L²) (lowWeylFourierGenerator hq hA hm w) := by
  have h := integral_weylFourierOp_mul_conj_eq_of_hermitian hμ hreal
    (integrable_low_weyl_pairing hq hA hm w (u : L²))
  simp only [L2.inner_def, RCLike.inner_apply]
  calc
    _ = ∫ ξ, (w : L²) ξ * conj (weylFourierOp μ q (u : L²) ξ) := by
      apply integral_congr_ae
      filter_upwards [lowWeylFourierGenerator_apply_ae hq hA hm u] with ξ hξ
      rw [hξ]
    _ = ∫ ξ, weylFourierOp μ q (w : L²) ξ * conj ((u : L²) ξ) := h.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [lowWeylFourierGenerator_apply_ae hq hA hm w] with ξ hξ
      rw [hξ]

/-- Every spatial Schwartz Fourier representative belongs to the
order-one domain. -/
theorem mem_lowWeylFourierDomain_of_schwartz (f : 𝓢(Space, ℂ)) :
    f.toLp 2 (volume : Measure Space) ∈ lowWeylFourierDomain := by
  have hJ : (fun ξ : Space ↦ japaneseBracket ξ).HasTemperateGrowth := by
    simpa only [japaneseBracket, Real.sqrt_eq_rpow] using
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (1 / 2))
  have hJc := transport_mul_temperate hJ
  let g := SchwartzMap.smulLeftCLM ℂ (fun ξ : Space ↦ (japaneseBracket ξ : ℂ)) f
  rw [mem_lowWeylFourierDomain_iff]
  refine (g.memLp 2 two_ne_zero (volume : Measure Space)).ae_eq ?_
  filter_upwards [f.coeFn_toLp two_ne_zero (volume : Measure Space)] with ξ hξ
  rw [hξ, show g ξ = (japaneseBracket ξ : ℂ) • f ξ from
    SchwartzMap.smulLeftCLM_apply_apply hJc f ξ, Complex.real_smul, smul_eq_mul]

/-- The Fourier domain of the order-one Weyl generator is dense in (L²). -/
theorem dense_lowWeylFourierDomain : Dense (lowWeylFourierDomain : Set L²) := by
  apply Dense.mono _ (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ)
    (p := 2) ENNReal.ofNat_ne_top)
  rintro _ ⟨f, rfl⟩
  exact mem_lowWeylFourierDomain_of_schwartz f

/-- The diagonal boundary identity in Fourier coordinates for an actual
first-order Weyl generator and an order-zero Weyl test. The cost of the
commutator occurs only through its action in the integrability hypothesis. -/
theorem integral_low_diagonal_boundary_weyl
    {μ : Measure Space} [SFinite μ] {a b : ℝ} (hab : a ≤ b)
    {q k : ℝ → Space → Space → ℂ} {A B : ℝ → Space → ℝ}
    {Y F : ℝ → L²} {Q Q' : ℝ → L² →L[ℂ] L²}
    (hμ : Measure.map (fun z : Space ↦ -z) μ = μ)
    (hq : ∀ x, Measurable (Function.uncurry (q x)))
    (hA : ∀ x, ∀ᵐ z ∂μ, ∀ ξ, ‖q x z ξ‖ ≤ A x z * japaneseBracket ξ)
    (hAm : ∀ x, Integrable (fun z ↦ A x z * (2 * japaneseBracket z)) μ)
    (hqreal : ∀ x z ξ, conj (q x (-z) ξ) = q x z ξ)
    (hk : ∀ x, Measurable (Function.uncurry (k x)))
    (hB : ∀ x, ∀ᵐ z ∂μ, ∀ ξ, ‖k x z ξ‖ ≤ B x z)
    (hBm : ∀ x, Integrable (fun z ↦ B x z * (2 * japaneseBracket z)) μ)
    (hrep : ∀ x, (Q x (Y x) : Space → ℂ) =ᵐ[volume] weylFourierOp μ (k x) (Y x))
    (hYdom : ∀ x, Y x ∈ lowWeylFourierDomain)
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (Q' x) x)
    (hself : ∀ x ∈ uIcc a b, (Q x).adjoint = Q x)
    (ha : Q a = 0) (hb : Q b = 0) :
    let P := fun x ↦ lowWeylFourierGenerator (hq x) (hA x) (hAm x)
    let hQY : ∀ x, Q x (Y x) ∈ lowWeylFourierDomain := fun x ↦
      mem_lowWeylFourierDomain_of_orderZero (hk x) (hB x) (hBm x) (hYdom x) (hrep x)
    (∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • P x ⟨Y x, hYdom x⟩ + F x) x) →
    let τ := volume.restrict (Ioc a b)
    let D := fun x ↦ Q' x (Y x) + Complex.I •
      (P x ⟨Q x (Y x), hQY x⟩ - Q x (P x ⟨Y x, hYdom x⟩))
    MemLp Y 2 τ → MemLp F 2 τ → MemLp (fun x ↦ Q x (Y x)) 2 τ → MemLp D 2 τ →
    (∫ x in a..b, (inner ℂ (Y x) (D x)).re) +
      2 * (∫ x in a..b, (inner ℂ (Q x (Y x)) (F x)).re) = 0 := by
  intro P hQY hY
  exact integral_low_diagonal_boundary_on_domain hab hYdom hQY hQ hY
    (fun x _ ↦ inner_lowWeylFourierGenerator (hq x) (hA x) (hAm x) hμ (hqreal x)
      ⟨Y x, hYdom x⟩ ⟨Q x (Y x), hQY x⟩) hself ha hb

end WeylDomain

end NLW

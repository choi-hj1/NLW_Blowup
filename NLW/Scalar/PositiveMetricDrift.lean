module

public import NLW.Scalar.PositiveFrequencySystem
public import NLW.Scalar.WeylCommutator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Drift and the variable metric dispersion

The time derivative of a Weyl family is taken with the spatial covector fixed.
The drift commutator uses the radian-frequency convention, so the factor
`i` in the drift cancels the factor `1/i` in the Weyl commutator.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The dispersion of the actual spatial metric, including its low frequency regularization. -/
@[expose] noncomputable def metricDispersion (b : ℝ → Space → Space →L[ℝ] Space)
    (a : ℝ) (y ξ : Space) : ℝ :=
  Real.sqrt (1 + inner ℝ ξ (b a y ξ))

/-- The time derivative at fixed physical covector for the metric dispersion. -/
theorem hasDerivAt_metricDispersion {b : ℝ → Space → Space →L[ℝ] Space}
    {a : ℝ} {y ξ : Space} {c : ℝ}
    (hb : HasDerivAt (fun t ↦ inner ℝ ξ (b t y ξ)) c a)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ)) :
    HasDerivAt (fun t ↦ metricDispersion b t y ξ) (c / (2 * metricDispersion b a y ξ)) a := by
  simpa only [metricDispersion, Function.comp_def, one_mul, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_sqrt hpos.ne').comp a (hb.const_add 1)

/-- Time differentiation of a Weyl family on a time-dependent Fourier input.
The local integrable majorant is on the differentiated midpoint integrand. -/
theorem hasDerivAt_weylFourierOp {σ : Measure Space}
    {q qt : ℝ → Space → Space → ℂ} {v vt : ℝ → Space → ℂ}
    {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a) (x : Space) {bound : Space → ℝ}
    (hq : ∀ᵐ z ∂σ, ∀ t ∈ s, HasDerivAt (fun u ↦ q u z (x - (1 / 2 : ℝ) • z))
      (qt t z (x - (1 / 2 : ℝ) • z)) t)
    (hv : ∀ᵐ z ∂σ, ∀ t ∈ s, HasDerivAt (fun u ↦ v u (x - z)) (vt t (x - z)) t)
    (hm : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable
      (fun z ↦ q t z (x - (1 / 2 : ℝ) • z) * v t (x - z)) σ)
    (hi : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) σ)
    (hmt : AEStronglyMeasurable (fun z ↦
      qt a z (x - (1 / 2 : ℝ) • z) * v a (x - z) +
        q a z (x - (1 / 2 : ℝ) • z) * vt a (x - z)) σ)
    (hbound : ∀ᵐ z ∂σ, ∀ t ∈ s, ‖qt t z (x - (1 / 2 : ℝ) • z) * v t (x - z) +
      q t z (x - (1 / 2 : ℝ) • z) * vt t (x - z)‖ ≤ bound z)
    (hbi : Integrable bound σ)
    (hit : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * vt a (x - z)) σ) :
    HasDerivAt (fun t ↦ weylFourierOp σ (q t) (v t) x)
      (weylFourierOp σ (qt a) (v a) x + weylFourierOp σ (q a) (vt a) x) a := by
  have hd : ∀ᵐ z ∂σ, ∀ t ∈ s,
      HasDerivAt (fun u ↦ q u z (x - (1 / 2 : ℝ) • z) * v u (x - z))
        (qt t z (x - (1 / 2 : ℝ) • z) * v t (x - z) +
          q t z (x - (1 / 2 : ℝ) • z) * vt t (x - z)) t := by
    filter_upwards [hq, hv] with z hzq hzv t ht
    exact (hzq t ht).mul (hzv t ht)
  obtain ⟨hint, hout⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm hi hmt
    hbound hbi hd
  have hfirst : Integrable (fun z ↦ qt a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) σ :=
    (hint.sub hit).congr (.of_forall fun z ↦ add_sub_cancel_right _ _)
  simpa only [integral_add hfirst hit, weylFourierOp] using hout

/-- The operator (D) in Fourier coordinates, with the time derivative at fixed frequency. -/
@[expose] noncomputable def weylFourierDrift (μ : Measure Space)
    (d : ℝ → Space → Space → ℂ) (v : ℝ → Space → ℂ) (a : ℝ) (x : Space) : ℂ :=
  deriv (fun t ↦ v t x) a + Complex.I * weylFourierOp μ (d a) (v a) x

/-- Exact differentiated Weyl commutator at a time slice. Its spatial Taylor
remainder is of order zero for the two order-one amplitudes. -/
theorem weyl_fourier_drift_commutator {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ}
    {d q : ℝ → Space → Space → ℂ} {qt : Space → Space → ℂ} {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hv : Continuous (v a)) (hvs : HasCompactSupport (v a))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν) :
    ∀ x, weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
        weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν qt (v a) x +
        weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x +
        Complex.I * weylCommutatorRemainder μ ν (d a) (q a) (v a) x := by
  have hm : (1 : ℝ) + 1 - 2 = 0 := by norm_num
  obtain ⟨he, _, _⟩ := weyl_fourier_commutator_expansion (μ := μ) (ν := ν) 0 hd hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [hm]) (by rwa [hm]) hv hvs
  intro x
  have hlinear : weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x +
        Complex.I * weylFourierOp ν (q a) (weylFourierOp μ (d a) (v a)) x := by
    let F (z : Space) := q a z (x - (1 / 2 : ℝ) • z) * deriv (fun t ↦ v t (x - z)) a
    let G (z : Space) := q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)
    calc
      _ = ∫ z, F z + Complex.I * G z ∂ν := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by simp only [F, G, weylFourierDrift]; ring
      _ = _ := by rw [integral_add (hvt x) ((hvd x).const_mul Complex.I), integral_const_mul]; rfl
  have hpoisson :
      Complex.I * weylPairIntegral μ ν
        (fun p ξ ↦ weylPairPoissonAmplitude (d a) (q a) p ξ / Complex.I) (v a) x =
      weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x := by
    simp only [weylPairIntegral, ← integral_const_mul, ← mul_assoc]
    apply integral_congr_ae
    exact .of_forall fun _ ↦ by dsimp only; rw [mul_div_cancel₀ _ Complex.I_ne_zero]
  rw [weylFourierDrift, (ht x).deriv, hlinear]
  have he' := congrArg (Complex.I * ·) (he x)
  rw [mul_sub, mul_add, hpoisson] at he'
  linear_combination he'

/-- The positive phase used for spatial Fourier synthesis, with frequency in radians. -/
@[expose] noncomputable def radianPhase (y z : Space) : ℂ :=
  Complex.exp ((inner ℝ y z : ℂ) * Complex.I)

/-- The phase carries no magnitude loss. -/
theorem norm_radianPhase (y z : Space) : ‖radianPhase y z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The phase splits across the sum of two shifts. -/
theorem radianPhase_add (y z w : Space) :
    radianPhase y (z + w) = radianPhase y z * radianPhase y w := by
  simp only [radianPhase, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The directional derivative of the radian phase contributes exactly `i` times
the projection of the shift. -/
theorem hasDerivAt_radianPhase_line (y z e : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ radianPhase (y + s • e) z)
      ((Complex.I * (inner ℝ e z : ℂ)) * radianPhase (y + t • e) z) t := by
  have h := (((hasDerivAt_id t).mul_const (inner ℝ e z)).const_add
    (inner ℝ y z)).ofReal_comp
  simpa only [radianPhase, inner_add_left, real_inner_smul_left, id_eq, one_mul,
    mul_assoc, mul_left_comm, mul_comm] using (h.mul_const Complex.I).cexp

/-- Spatial reconstruction of a symbol from its Fourier shift amplitudes. -/
@[expose] noncomputable def weylShiftSymbol (μ : Measure Space) (q : Space → Space → ℂ)
    (y ξ : Space) : ℂ :=
  ∫ z, radianPhase y z * q z ξ ∂μ

/-- A spatial directional derivative of the reconstructed symbol differentiates the phase. -/
theorem hasDerivAt_weylShiftSymbol_space {μ : Measure Space} {q : Space → Space → ℂ}
    (y ξ e : Space) (hq : Integrable (fun z ↦ q z ξ) μ)
    (hm : Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) μ) :
    HasDerivAt (fun t : ℝ ↦ weylShiftSymbol μ q (y + t • e) ξ)
      (∫ z, radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ) ∂μ) 0 := by
  have hmeas (t : ℝ) : Measurable (radianPhase (y + t • e)) := by
    unfold radianPhase
    fun_prop
  have hip (t : ℝ) : Integrable (fun z ↦ radianPhase (y + t • e) z * q z ξ) μ :=
    hq.norm.mono' ((hmeas t).aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  have hproj : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
    (.of_forall fun t ↦ (hip t).aestronglyMeasurable) (hip 0)
    ((hproj.aestronglyMeasurable.mul (hmeas 0).aestronglyMeasurable).mul
      hq.aestronglyMeasurable)
    (.of_forall fun z t _ ↦ by
      simp only [norm_mul, norm_radianPhase, Complex.norm_I, one_mul, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _))
    (hm.const_mul ‖e‖)
    (.of_forall fun z t _ ↦ (hasDerivAt_radianPhase_line y z e t).mul_const (q z ξ))
  simpa only [weylShiftSymbol, zero_smul, add_zero, mul_left_comm, mul_assoc] using h

/-- A covariable directional derivative of the reconstructed symbol differentiates
the amplitude under an integrable local majorant. -/
theorem hasDerivAt_weylShiftSymbol_frequency {μ : Measure Space} {q : Space → Space → ℂ}
    {ξ e y : Space} {s : Set ℝ} {bound : Space → ℝ} (hs : s ∈ 𝓝 0)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun z ↦ q z (ξ + t • e)) μ)
    (hi : Integrable (fun z ↦ q z ξ) μ)
    (hm : AEStronglyMeasurable (fun z ↦ fderiv ℝ (q z) ξ e) μ)
    (hb : ∀ᵐ z ∂μ, ∀ t ∈ s, ‖fderiv ℝ (q z) (ξ + t • e) e‖ ≤ bound z)
    (hbi : Integrable bound μ)
    (hd : ∀ᵐ z ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (q z) (ξ + t • e)) :
    HasDerivAt (fun t : ℝ ↦ weylShiftSymbol μ q y (ξ + t • e))
      (∫ z, radianPhase y z * fderiv ℝ (q z) ξ e ∂μ) 0 := by
  have hphase : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hip : Integrable (fun z ↦ radianPhase y z * q z ξ) μ :=
    hi.norm.mono' (hphase.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  have hdint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ radianPhase y z * q z (ξ + t • e))
    (F' := fun t z ↦ radianPhase y z * fderiv ℝ (q z) (ξ + t • e) e) hs
    (hq.mono fun _ h ↦ hphase.aestronglyMeasurable.mul h)
    (by simpa only [zero_smul, add_zero] using hip)
    (by
      simp only [zero_smul, add_zero]
      exact hphase.aestronglyMeasurable.mul hm)
    (hb.mono fun z hz t ht ↦ by simpa only [norm_mul, norm_radianPhase, one_mul] using hz t ht)
    hbi (hd.mono fun z hz t ht ↦ ?_)).2
  · simpa only [weylShiftSymbol, zero_smul, add_zero] using hdint
  have he := ((hasDerivAt_id t).smul_const e).const_add ξ
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((hz t ht).hasFDerivAt.comp_hasDerivAt t he).const_mul (radianPhase y z)

/-- The shift amplitude of one component of a drift symbol, (B_e(y)(e\cdot\xi)). -/
@[expose] noncomputable def linearDriftAmplitude (β : Space → ℂ) (e : Space)
    (z ξ : Space) : ℂ :=
  β z * (inner ℝ e ξ : ℂ)

private theorem fderiv_linearDriftAmplitude (β : Space → ℂ) (e z ξ u : Space) :
    fderiv ℝ (linearDriftAmplitude β e z) ξ u = β z * (inner ℝ e u : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp ξ (innerSL ℝ e).hasFDerivAt).const_mul (β z)
  exact congrArg (fun L : Space →L[ℝ] ℂ ↦ L u) h.fderiv

/-- Reconstructing a pair amplitude uses the sum of its two Fourier shifts. -/
@[expose] noncomputable def weylPairShiftSymbol (μ ν : Measure Space)
    (q : Space × Space → Space → ℂ) (y ξ : Space) : ℂ :=
  ∫ p, radianPhase y (p.1 + p.2) * q p ξ ∂(μ.prod ν)

/-- The integrated first Weyl term for a single Cartesian drift component.
The four one-shift integrals are, respectively, the coefficient, the spatial
derivative of the frequency symbol, the spatial derivative of the drift
symbol, and the covariable derivative of the frequency symbol. -/
theorem weyl_pair_poisson_linearDrift_symbol {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (β : Space → ℂ) (q : Space → Space → ℂ) (e y ξ : Space)
    (hβ : Integrable (fun z ↦ radianPhase y z * β z) μ)
    (hq : Integrable (fun z ↦ radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ)) ν)
    (hpair : Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (μ.prod ν)) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (linearDriftAmplitude β e) q) y ξ =
      weylShiftSymbol μ (fun z _ ↦ β z) y ξ *
        (∫ z, radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ) ∂ν) -
      ∫ p : Space × Space, (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1) ∂(μ.prod ν) := by
  let F := fun z ↦ radianPhase y z * β z
  let G := fun z ↦ radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ)
  calc
    _ = ∫ p : Space × Space, F p.1 * G p.2 -
        (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
          (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1) ∂(μ.prod ν) := by
      apply integral_congr_ae
      refine .of_forall fun p ↦ ?_
      simp only [weylPairPoissonAmplitude, fderiv_linearDriftAmplitude, linearDriftAmplitude,
        radianPhase_add, F, G]
      ring
    _ = _ := by
      rw [integral_sub (show Integrable (fun p : Space × Space ↦ F p.1 * G p.2) (μ.prod ν)
        from hβ.mul_prod hq) hpair, integral_prod_mul F G]
      rfl

/-- Inverse Fourier synthesis with the overall Fourier normalization absorbed in the input.
The same convention is used on both sides of the Weyl action. -/
@[expose] noncomputable def radianSynthesis (v : Space → ℂ) (y : Space) : ℂ :=
  ∫ ξ, radianPhase y ξ * v ξ

/-- Synthesis of a Weyl shift integral gives the physical action on Fourier
modes, with each symbol evaluated at the input-output midpoint. -/
theorem radianSynthesis_weylFourierOp {μ : Measure Space} [SFinite μ]
    (q : Space → Space → ℂ) (v : Space → ℂ) (y : Space)
    (h : Integrable (fun p : Space × Space ↦ radianPhase y p.1 *
      (q p.2 (p.1 - (1 / 2 : ℝ) • p.2) * v (p.1 - p.2))) (volume.prod μ)) :
    radianSynthesis (weylFourierOp μ q v) y =
      ∫ z, ∫ ξ, radianPhase y (ξ + z) * (q z (ξ + (1 / 2 : ℝ) • z) * v ξ) ∂volume ∂μ := by
  unfold radianSynthesis weylFourierOp
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun x z ↦ radianPhase y x *
    (q z (x - (1 / 2 : ℝ) • z) * v (x - z))) h]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [← integral_add_right_eq_self (fun x : Space ↦ radianPhase y x *
    (q z (x - (1 / 2 : ℝ) • z) * v (x - z))) z]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  have hmid : ξ + z - (1 / 2 : ℝ) • z = ξ + (1 / 2 : ℝ) • z := by module
  simp only [hmid, add_sub_cancel_right]

/-- The time part of the metric principal symbol is the actual derivative of
the regularized square root, with no differentiation of the covector. -/
theorem deriv_metricDispersion_of_shift {ν : Measure Space}
    {q qt : ℝ → Space → Space → ℂ} {b : ℝ → Space → Space →L[ℝ] Space}
    {a : ℝ} {y ξ : Space} {c : ℝ}
    (hrec : ∀ᶠ t in 𝓝 a, weylShiftSymbol ν (q t) y ξ = (metricDispersion b t y ξ : ℂ))
    (hq : HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ)
      (weylShiftSymbol ν (qt a) y ξ) a)
    (hb : HasDerivAt (fun t ↦ inner ℝ ξ (b t y ξ)) c a)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ)) :
    weylShiftSymbol ν (qt a) y ξ = (↑(c / (2 * metricDispersion b a y ξ)) : ℂ) := by
  have hm := (hasDerivAt_metricDispersion hb hpos).ofReal_comp
  exact hq.unique (hm.congr_of_eventuallyEq hrec)

/-- The logarithmic transport rate times the dispersion equals the actual
transport derivative of the dispersion. -/
theorem metricDispersion_mul_logTransport {l : ℝ → ℝ} {t d : ℝ}
    (hl : HasDerivAt l d t) (hpos : 0 < l t) :
    l t * deriv (fun u ↦ Real.log (l u)) t = d := by
  rw [(hl.log hpos.ne').deriv]
  field_simp [hpos.ne']

/-- The physical action of one component of (i\operatorname{Op}(B\cdot\xi))
is transport plus one half of the divergence. The two first shift moments
justify the spatial derivatives of the coefficient and of the input. -/
theorem radianSynthesis_linearDrift {μ : Measure Space} [SFinite μ]
    (β v : Space → ℂ) (e y : Space) (hβ : Integrable β μ)
    (hβm : Integrable (fun z ↦ ‖z‖ * ‖β z‖) μ)
    (hv : Integrable v) (hvm : Integrable (fun ξ ↦ ‖ξ‖ * ‖v ξ‖))
    (hprod : Integrable (fun p : Space × Space ↦ radianPhase y p.1 *
      (linearDriftAmplitude β e p.2 (p.1 - (1 / 2 : ℝ) • p.2) * v (p.1 - p.2)))
      (volume.prod μ)) :
    Complex.I * radianSynthesis (weylFourierOp μ (linearDriftAmplitude β e) v) y =
      weylShiftSymbol μ (fun z _ ↦ β z) y 0 *
        deriv (fun t : ℝ ↦ radianSynthesis v (y + t • e)) 0 +
      (1 / 2 : ℂ) * deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β z) (y + t • e) 0) 0 *
        radianSynthesis v y := by
  have hdv := hasDerivAt_weylShiftSymbol_space (μ := volume) (q := fun ξ _ ↦ v ξ)
    y 0 e hv hvm
  have hdβ := hasDerivAt_weylShiftSymbol_space (q := fun z _ ↦ β z) y 0 e hβ hβm
  change HasDerivAt (fun t ↦ radianSynthesis v (y + t • e)) _ 0 at hdv
  rw [radianSynthesis_weylFourierOp _ _ _ hprod, hdv.deriv, hdβ.deriv,
    ← integral_const_mul]
  let B := fun z ↦ radianPhase y z * β z
  let Bd := fun z ↦ radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * β z)
  let V := fun x ↦ radianPhase y x * v x
  let Vd := fun x ↦ radianPhase y x * (Complex.I * (inner ℝ e x : ℂ) * v x)
  have hB : Integrable B μ := hβ.norm.mono' (by
    apply AEStronglyMeasurable.mul _ hβ.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    unfold radianPhase
    fun_prop) (.of_forall fun z ↦ by simp only [B, norm_mul, norm_radianPhase, one_mul, le_refl])
  have hV : Integrable V := hv.norm.mono' (by
    apply AEStronglyMeasurable.mul _ hv.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    unfold radianPhase
    fun_prop) (.of_forall fun z ↦ by simp only [V, norm_mul, norm_radianPhase, one_mul, le_refl])
  have hweighted {σ : Measure Space} {u : Space → ℂ} (hu : Integrable u σ)
      (hum : Integrable (fun z ↦ ‖z‖ * ‖u z‖) σ) :
      Integrable (fun z ↦ radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * u z)) σ := by
    refine (hum.const_mul ‖e‖).mono' ?_ (.of_forall fun z ↦ ?_)
    · have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
      have he : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
      exact hp.aestronglyMeasurable.mul (he.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    · simp only [norm_mul, norm_radianPhase, one_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)
  have hBd : Integrable Bd μ := hweighted hβ hβm
  have hVd : Integrable Vd := hweighted hv hvm
  have heq (z : Space) :
      (Complex.I * ∫ ξ, radianPhase y (ξ + z) *
        (linearDriftAmplitude β e z (ξ + (1 / 2 : ℝ) • z) * v ξ)) =
        B z * (∫ ξ, Vd ξ) + (1 / 2 : ℂ) * Bd z * (∫ ξ, V ξ) := by
    rw [← integral_const_mul, ← integral_const_mul (B z),
      ← integral_const_mul ((1 / 2 : ℂ) * Bd z),
      ← integral_add (hVd.const_mul _) (hV.const_mul _)]
    apply integral_congr_ae
    refine .of_forall fun ξ ↦ ?_
    simp only [linearDriftAmplitude, radianPhase_add, inner_add_right, real_inner_smul_right,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      B, Bd, V, Vd]
    norm_num
    ring
  simp_rw [heq]
  rw [integral_add (hB.mul_const _) ((hBd.const_mul (1 / 2 : ℂ)).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul]
  rfl

/-- The second integrated Weyl term is the contraction with the derivative of
the drift coefficient. Fubini puts the frequency derivative on the symbol
before integrating the differentiated drift amplitude. -/
theorem integral_linearDrift_frequency_term {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (β : Space → ℂ) (q : Space → Space → ℂ) (e y ξ : Space)
    (hpair : Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (μ.prod ν))
    (hq : ∀ z, HasDerivAt (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • z))
      (∫ w, radianPhase y w * fderiv ℝ (q w) ξ z ∂ν) 0) :
    (∫ p : Space × Space, (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
      (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1) ∂(μ.prod ν)) =
      ∫ z, (radianPhase y z * (Complex.I * (inner ℝ e ξ : ℂ) * β z)) *
        deriv (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • z)) 0 ∂μ := by
  rw [integral_prod _ hpair]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [integral_const_mul, (hq z).deriv]

/-- An order-one amplitude has a bounded first covariable derivative. On a
finite shift measure this bound justifies differentiation of its synthesis. -/
theorem hasDerivAt_weylShiftSymbol_orderOne_frequency {ν : Measure Space} [IsFiniteMeasure ν]
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1) (y ξ e : Space)
    (hm : AEStronglyMeasurable (fun z ↦ fderiv ℝ (q z) ξ e) ν) :
    HasDerivAt (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • e))
      (∫ z, radianPhase y z * fderiv ℝ (q z) ξ e ∂ν) 0 := by
  have hmeas (x : Space) : Measurable (fun z ↦ q z x) :=
    hq.measurable.comp (measurable_id.prodMk measurable_const)
  refine hasDerivAt_weylShiftSymbol_frequency (s := Set.univ) (bound := fun _ ↦ hq.C₁ * ‖e‖)
    Filter.univ_mem (.of_forall fun t ↦ (hmeas (ξ + t • e)).aestronglyMeasurable)
    ((integrable_const (hq.C₀ * japaneseBracket ξ)).mono' (hmeas ξ).aestronglyMeasurable
      (.of_forall fun z ↦ by simpa only [Real.rpow_one] using hq.norm_le z ξ))
    hm (.of_forall fun z t _ ↦ ?_) (integrable_const _)
    (.of_forall fun z t _ ↦ (hq.contDiff z).differentiable (by norm_num) _)
  refine ((fderiv ℝ (q z) (ξ + t • e)).le_opNorm e).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg e)
  simpa only [sub_self, Real.rpow_zero, mul_one] using hq.norm_fderiv_le z (ξ + t • e)

/-- For an actual metric symbol, the synthesized bracket of a Cartesian drift
component is its physical Hamilton derivative of the dispersion. The vector
`g` is the covariable gradient of the regularized metric dispersion. -/
theorem weyl_pair_poisson_metricDispersion_component
    {μ ν : Measure Space} [SFinite μ] [IsFiniteMeasure ν]
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    (β : Space → ℂ) (b : ℝ → Space → Space →L[ℝ] Space) (a : ℝ) (e y ξ g : Space)
    (hβ : Integrable β μ) (hβm : Integrable (fun z ↦ ‖z‖ * ‖β z‖) μ)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) ν)
    (hfmeas : ∀ u, AEStronglyMeasurable (fun z ↦ fderiv ℝ (q z) ξ u) ν)
    (hrec : ∀ y ξ, weylShiftSymbol ν q y ξ = (metricDispersion b a y ξ : ℂ))
    (hg : HasFDerivAt (metricDispersion b a y) (innerSL ℝ g) ξ)
    (hpair : Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (μ.prod ν)) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (linearDriftAmplitude β e) q) y ξ =
      weylShiftSymbol μ (fun z _ ↦ β z) y 0 *
        (↑(deriv (fun t : ℝ ↦ metricDispersion b a (y + t • e) ξ) 0) : ℂ) -
      (inner ℝ e ξ : ℂ) *
        deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β z) (y + t • g) 0) 0 := by
  have hphasemeas : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hqmeas : Measurable (fun z ↦ q z ξ) :=
    hq.measurable.comp (measurable_id.prodMk measurable_const)
  have hqi : Integrable (fun z ↦ q z ξ) ν :=
    (integrable_const (hq.C₀ * japaneseBracket ξ)).mono' hqmeas.aestronglyMeasurable
      (.of_forall fun z ↦ by simpa only [Real.rpow_one] using hq.norm_le z ξ)
  have hβi : Integrable (fun z ↦ radianPhase y z * β z) μ :=
    hβ.norm.mono' (hphasemeas.aestronglyMeasurable.mul hβ.aestronglyMeasurable)
      (.of_forall fun z ↦ by simp only [norm_mul, norm_radianPhase, one_mul, le_refl])
  have hqyi : Integrable (fun z ↦ radianPhase y z *
      (Complex.I * (inner ℝ e z : ℂ) * q z ξ)) ν := by
    refine (hqm.const_mul ‖e‖).mono' ?_ (.of_forall fun z ↦ ?_)
    · have hme : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
      exact hphasemeas.aestronglyMeasurable.mul
        (hme.aestronglyMeasurable.mul hqi.aestronglyMeasurable)
    · simp only [norm_mul, norm_radianPhase, one_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)
  have hfreq := fun z ↦ hasDerivAt_weylShiftSymbol_orderOne_frequency hq y ξ z (hfmeas z)
  have hspace := hasDerivAt_weylShiftSymbol_space y ξ e hqi hqm
  have hreal : DifferentiableAt ℝ (fun t : ℝ ↦ metricDispersion b a (y + t • e) ξ) 0 := by
    have heq : (fun t : ℝ ↦ weylShiftSymbol ν q (y + t • e) ξ) =
        (fun t : ℝ ↦ (metricDispersion b a (y + t • e) ξ : ℂ)) := funext fun t ↦ hrec _ _
    rw [heq] at hspace
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.differentiable.differentiableAt.comp (0 : ℝ) hspace.differentiableAt
  have hy : (∫ z, radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ) ∂ν) =
      (↑(deriv (fun t : ℝ ↦ metricDispersion b a (y + t • e) ξ) 0) : ℂ) := by
    have hd : HasDerivAt (fun t : ℝ ↦ weylShiftSymbol ν q (y + t • e) ξ)
        (↑(deriv (fun t : ℝ ↦ metricDispersion b a (y + t • e) ξ) 0) : ℂ) 0 :=
      hreal.hasDerivAt.ofReal_comp.congr_of_eventuallyEq (.of_forall fun _ ↦ hrec _ _)
    exact hspace.deriv.symm.trans hd.deriv
  have hξ (z : Space) : deriv (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • z)) 0 =
      (inner ℝ g z : ℂ) := by
    have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add ξ
    have hbase : HasFDerivAt (metricDispersion b a y) (innerSL ℝ g) (ξ + (0 : ℝ) • z) := by
      simpa only [zero_smul, add_zero] using hg
    have hg' := hbase.comp_hasDerivAt (0 : ℝ) hl
    have hd : HasDerivAt (fun t : ℝ ↦ metricDispersion b a y (ξ + t • z))
        (inner ℝ g z) 0 := by simpa only [Function.comp_def, one_smul, innerSL_apply_apply] using hg'
    exact (hd.ofReal_comp.congr_of_eventuallyEq (.of_forall fun t ↦ hrec _ _)).deriv
  have hβd := hasDerivAt_weylShiftSymbol_space (q := fun z _ ↦ β z) y 0 g hβ hβm
  rw [weyl_pair_poisson_linearDrift_symbol β q e y ξ hβi hqyi hpair, hy,
    integral_linearDrift_frequency_term β q e y ξ hpair hfreq, hβd.deriv, ← integral_const_mul]
  simp_rw [hξ]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  ring

/-- The covariable gradient of the dispersion for a symmetric metric is
(b\xi/\lambda). The factor (1/2) from the square root cancels the two
copies of the metric derivative of the quadratic form. -/
theorem hasFDerivAt_metricDispersion_frequency (b : ℝ → Space → Space →L[ℝ] Space)
    (a : ℝ) (y ξ : Space)
    (hsym : ∀ u : Space, inner ℝ ξ (b a y u) = inner ℝ (b a y ξ) u)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ)) :
    HasFDerivAt (metricDispersion b a y)
      (innerSL ℝ ((metricDispersion b a y ξ)⁻¹ • b a y ξ)) ξ := by
  have hb := ((hasFDerivAt_id ξ).inner ℝ (b a y).hasFDerivAt).const_add (1 : ℝ)
  refine (hb.sqrt hpos.ne').congr_fderiv ?_
  ext u
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
    hsym, real_inner_comm u (b a y ξ), innerSL_apply_apply, real_inner_smul_left, metricDispersion]
  ring

/-- Time differentiation of the synthesized symbol only differentiates its
amplitude. The reconstructed character is independent of time. -/
theorem hasDerivAt_weylShiftSymbol_time {ν : Measure Space}
    {q qt : ℝ → Space → Space → ℂ} {a : ℝ} {s : Set ℝ} {bound : Space → ℝ}
    (y ξ : Space) (hs : s ∈ 𝓝 a)
    (hq : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (fun z ↦ q t z ξ) ν)
    (hi : Integrable (fun z ↦ q a z ξ) ν)
    (hm : AEStronglyMeasurable (fun z ↦ qt a z ξ) ν)
    (hb : ∀ᵐ z ∂ν, ∀ t ∈ s, ‖qt t z ξ‖ ≤ bound z)
    (hbi : Integrable bound ν)
    (hd : ∀ᵐ z ∂ν, ∀ t ∈ s, HasDerivAt (fun u ↦ q u z ξ) (qt t z ξ) t) :
    HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ) (weylShiftSymbol ν (qt a) y ξ) a := by
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hnorm (z : Space) : ‖radianPhase y z * q a z ξ‖ ≤ ‖q a z ξ‖ := by
    rw [norm_mul, norm_radianPhase, one_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ radianPhase y z * q t z ξ)
    (F' := fun t z ↦ radianPhase y z * qt t z ξ) hs
    (hq.mono fun _ h ↦ hp.aestronglyMeasurable.mul h)
    (hi.norm.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) (.of_forall hnorm))
    (hp.aestronglyMeasurable.mul hm)
    (hb.mono fun z hz t ht ↦ by simpa only [norm_mul, norm_radianPhase, one_mul] using hz t ht)
    hbi (hd.mono fun z hz t ht ↦ (hz t ht).const_mul (radianPhase y z))).2

/-- Synthesis of the integrated Weyl Taylor term gives the physical action of
its reconstructed pair symbol at the midpoint. -/
theorem radianSynthesis_weylPairIntegral {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q : Space × Space → Space → ℂ) (v : Space → ℂ) (y : Space)
    (h : Integrable (fun p : Space × (Space × Space) ↦ radianPhase y p.1 *
      (q p.2 (p.1 - (1 / 2 : ℝ) • (p.2.1 + p.2.2)) * v (p.1 - (p.2.1 + p.2.2))))
      (volume.prod (μ.prod ν))) :
    radianSynthesis (weylPairIntegral μ ν q v) y =
      ∫ p : Space × Space, ∫ ξ, radianPhase y (ξ + (p.1 + p.2)) *
        (q p (ξ + (1 / 2 : ℝ) • (p.1 + p.2)) * v ξ) ∂volume ∂(μ.prod ν) := by
  unfold radianSynthesis weylPairIntegral
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun x p ↦ radianPhase y x *
    (q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))) h]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  dsimp only
  rw [← integral_add_right_eq_self (fun x : Space ↦ radianPhase y x *
    (q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))) (p.1 + p.2)]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  have hmid : ξ + (p.1 + p.2) - (1 / 2 : ℝ) • (p.1 + p.2) =
      ξ + (1 / 2 : ℝ) • (p.1 + p.2) := by module
  simp only [hmid, add_sub_cancel_right]

open scoped BigOperators in
/-- Integrated brackets add over the Cartesian components of the drift symbol. -/
theorem weyl_pair_poisson_sum_left {ι : Type*} {μ ν : Measure Space}
    (s : Finset ι) (d : ι → Space → Space → ℂ) (q : Space → Space → ℂ) (y ξ : Space)
    (hd : ∀ i ∈ s, ∀ z, DifferentiableAt ℝ (d i z) ξ)
    (hi : ∀ i ∈ s, Integrable (fun p : Space × Space ↦
      radianPhase y (p.1 + p.2) * weylPairPoissonAmplitude (d i) q p ξ) (μ.prod ν)) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (fun z x ↦ ∑ i ∈ s, d i z x) q) y ξ =
      ∑ i ∈ s, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (d i) q) y ξ := by
  unfold weylPairShiftSymbol
  rw [← integral_finsetSum s hi]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  let ev : (Space →L[ℝ] ℂ) →+ ℂ :=
    { toFun := fun L ↦ L p.2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hdSum : (∑ i ∈ s, fderiv ℝ (d i p.1) ξ) p.2 =
      ∑ i ∈ s, fderiv ℝ (d i p.1) ξ p.2 :=
    map_sum ev (fun i ↦ fderiv ℝ (d i p.1) ξ) s
  simp only [weylPairPoissonAmplitude, fderiv_fun_sum (fun i h ↦ hd i h p.1), hdSum,
    mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- The quadratic Weyl remainder for two order-one factors acts on unweighted
Fourier (L^2). This is the remainder in the drift commutator. -/
theorem memLp_weyl_orderOne_commutator_remainder {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d q : Space → Space → ℂ} {v : Space → ℂ}
    (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hv : Continuous v) (hvs : HasCompactSupport v) :
    MemLp (weylCommutatorRemainder μ ν d q v) 2 volume ∧
    lpNorm (weylCommutatorRemainder μ ν d q v) 2 volume ≤
      (2 * (((hd.C₂ * hq.C₀ + hd.C₀ * hq.C₂) / 8 + hd.C₁ * hq.C₁ / 4) *
        ((∫ z, weylPairMoment 0 0 z ∂μ) * (∫ z, weylPairMoment 0 0 z ∂ν)))) *
        lpNorm v 2 volume := by
  have hm : (1 : ℝ) + 1 - 2 = 0 := by norm_num
  obtain ⟨_, ha, hb⟩ := weyl_fourier_commutator_expansion (μ := μ) (ν := ν) 0 hd hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [hm]) (by rwa [hm]) hv hvs
  simpa only [hm, sub_zero, Real.rpow_zero, one_smul] using And.intro ha hb

/-- The actual time derivative of a synthesized input is synthesis of its
time derivative under a locally uniform integrable majorant. -/
theorem hasDerivAt_radianSynthesis {v vt : ℝ → Space → ℂ}
    {a : ℝ} {s : Set ℝ} {bound : Space → ℝ} (y : Space) (hs : s ∈ 𝓝 a)
    (hv : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (v t))
    (hi : Integrable (v a)) (hm : AEStronglyMeasurable (vt a))
    (hb : ∀ᵐ ξ : Space, ∀ t ∈ s, ‖vt t ξ‖ ≤ bound ξ)
    (hbi : Integrable bound)
    (hd : ∀ᵐ ξ : Space, ∀ t ∈ s, HasDerivAt (fun u ↦ v u ξ) (vt t ξ) t) :
    HasDerivAt (fun t ↦ radianSynthesis (v t) y) (radianSynthesis (vt a) y) a :=
  hasDerivAt_weylShiftSymbol_time (ν := volume) (q := fun t ξ _ ↦ v t ξ)
    (qt := fun t ξ _ ↦ vt t ξ) y 0 hs hv hi hm hb hbi hd

/-- The Fourier drift realizes the physical time derivative, transport, and
half-divergence for one Cartesian component. -/
theorem radianSynthesis_weylFourierDrift_linear {μ : Measure Space} [SFinite μ]
    (β v : ℝ → Space → ℂ) (a : ℝ) (e y : Space)
    (hβ : Integrable (β a) μ) (hβm : Integrable (fun z ↦ ‖z‖ * ‖β a z‖) μ)
    (hv : Integrable (v a)) (hvm : Integrable (fun ξ ↦ ‖ξ‖ * ‖v a ξ‖))
    (hprod : Integrable (fun p : Space × Space ↦ radianPhase y p.1 *
      (linearDriftAmplitude (β a) e p.2 (p.1 - (1 / 2 : ℝ) • p.2) * v a (p.1 - p.2)))
      (volume.prod μ))
    (ht : HasDerivAt (fun t ↦ radianSynthesis (v t) y)
      (radianSynthesis (fun ξ ↦ deriv (fun t ↦ v t ξ) a) y) a)
    (hti : Integrable (fun ξ ↦ radianPhase y ξ * deriv (fun t ↦ v t ξ) a)) :
    radianSynthesis (weylFourierDrift μ (fun t ↦ linearDriftAmplitude (β t) e) v a) y =
      deriv (fun t ↦ radianSynthesis (v t) y) a +
      (weylShiftSymbol μ (fun z _ ↦ β a z) y 0 *
        deriv (fun t : ℝ ↦ radianSynthesis (v a) (y + t • e)) 0 +
      (1 / 2 : ℂ) *
        deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β a z) (y + t • e) 0) 0 *
        radianSynthesis (v a) y) := by
  let F (x : Space) := radianPhase y x * deriv (fun t ↦ v t x) a
  let G (x : Space) := radianPhase y x *
    weylFourierOp μ (linearDriftAmplitude (β a) e) (v a) x
  have hG : Integrable G := by
    have h := hprod.integral_prod_left
    refine h.congr (.of_forall fun x ↦ ?_)
    change (∫ z, radianPhase y x *
      (linearDriftAmplitude (β a) e z (x - (1 / 2 : ℝ) • z) * v a (x - z)) ∂μ) = G x
    rw [integral_const_mul]
    rfl
  have hsplit : radianSynthesis (weylFourierDrift μ (fun t ↦
      linearDriftAmplitude (β t) e) v a) y =
      radianSynthesis (fun ξ ↦ deriv (fun t ↦ v t ξ) a) y +
        Complex.I * radianSynthesis (weylFourierOp μ (linearDriftAmplitude (β a) e) (v a)) y := by
    calc
      _ = ∫ x, F x + Complex.I * G x := by
        apply integral_congr_ae
        exact .of_forall fun x ↦ by simp only [F, G, weylFourierDrift]; ring
      _ = (∫ x, F x) + ∫ x, Complex.I * G x :=
        integral_add (f := F) (g := fun x ↦ Complex.I * G x) hti (hG.const_mul Complex.I)
      _ = _ := congrArg ((∫ x, F x) + ·) (integral_const_mul Complex.I G)
  rw [hsplit, ← ht.deriv, radianSynthesis_linearDrift _ _ _ _ hβ hβm hv hvm hprod]

/-- Differentiating the metric itself gives `∂a λ = (ξ · (∂a b) ξ)/(2 λ)`
at fixed spatial point and covector. -/
theorem hasDerivAt_metricDispersion_of_metric
    {b : ℝ → Space → Space →L[ℝ] Space} {b' : Space →L[ℝ] Space}
    {a : ℝ} {y ξ : Space} (hb : HasDerivAt (fun t ↦ b t y) b' a)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ)) :
    HasDerivAt (fun t ↦ metricDispersion b t y ξ)
      (inner ℝ ξ (b' ξ) / (2 * metricDispersion b a y ξ)) a := by
  refine hasDerivAt_metricDispersion ?_ hpos
  have h := ((innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ Space ξ)).hasFDerivAt.comp_hasDerivAt a hb
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply] using h

open scoped BigOperators in
/-- The principal symbol of the drift commutator is the time derivative of the
actual dispersion plus its physical Hamilton derivative. The Cartesian
components of the drift may be supplied in any finite basis expansion. -/
theorem weyl_metricDrift_principal_symbol {ι : Type*} {μ ν : Measure Space}
    [SFinite μ] [IsFiniteMeasure ν]
    (s : Finset ι) (e : ι → Space) (β : ι → Space → ℂ)
    (b : ℝ → Space → Space →L[ℝ] Space) (a : ℝ) (y ξ : Space)
    {q qt : ℝ → Space → Space → ℂ} (hq : WeylAmplitudeBounds (q a) 1)
    (hrec : ∀ t y ξ, weylShiftSymbol ν (q t) y ξ = (metricDispersion b t y ξ : ℂ))
    (ht : HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ)
      (weylShiftSymbol ν (qt a) y ξ) a)
    {b' : Space →L[ℝ] Space} (hb : HasDerivAt (fun t ↦ b t y) b' a)
    (hsym : ∀ u : Space, inner ℝ ξ (b a y u) = inner ℝ (b a y ξ) u)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ))
    (hβ : ∀ i ∈ s, Integrable (β i) μ)
    (hβm : ∀ i ∈ s, Integrable (fun z ↦ ‖z‖ * ‖β i z‖) μ)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q a z ξ‖) ν)
    (hfmeas : ∀ u, AEStronglyMeasurable (fun z ↦ fderiv ℝ (q a z) ξ u) ν)
    (hpair : ∀ i ∈ s, Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ (e i) ξ : ℂ) * β i p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q a p.2) ξ p.1)) (μ.prod ν))
    (hP : ∀ i ∈ s, Integrable (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylPairPoissonAmplitude (linearDriftAmplitude (β i) (e i)) (q a) p ξ) (μ.prod ν)) :
    weylShiftSymbol ν (qt a) y ξ +
      weylPairShiftSymbol μ ν
        (weylPairPoissonAmplitude (fun z x ↦ ∑ i ∈ s, linearDriftAmplitude (β i) (e i) z x)
          (q a)) y ξ =
    (↑(inner ℝ ξ (b' ξ) / (2 * metricDispersion b a y ξ)) : ℂ) +
      ∑ i ∈ s, (weylShiftSymbol μ (fun z _ ↦ β i z) y 0 *
        (↑(deriv (fun t : ℝ ↦ metricDispersion b a (y + t • e i) ξ) 0) : ℂ) -
        (inner ℝ (e i) ξ : ℂ) *
          deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β i z)
            (y + t • ((metricDispersion b a y ξ)⁻¹ • b a y ξ)) 0) 0) := by
  have htime := (hasDerivAt_metricDispersion_of_metric hb hpos).ofReal_comp
  have hqtime := ht.deriv.symm.trans
    (htime.congr_of_eventuallyEq (.of_forall fun t ↦ hrec t y ξ)).deriv
  have hdiff (i : ι) (z : Space) : DifferentiableAt ℝ (linearDriftAmplitude (β i) (e i) z) ξ :=
    (((Complex.ofRealCLM.comp (innerSL ℝ (e i))).hasFDerivAt).const_mul (β i z)).differentiableAt
  rw [hqtime, weyl_pair_poisson_sum_left s _ _ y ξ (fun i _ z ↦ hdiff i z) hP]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact weyl_pair_poisson_metricDispersion_component hq (β i) b a (e i) y ξ _
    (hβ i hi) (hβm i hi) hqm hfmeas (hrec a)
    (hasFDerivAt_metricDispersion_frequency b a y ξ hsym hpos) (hpair i hi)

end NLW

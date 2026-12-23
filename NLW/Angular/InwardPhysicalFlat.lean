module

public import NLW.Angular.InwardVaryResidual
public import NLW.Angular.InwardVaryTrace
public import NLW.Angular.InwardModelResidual

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The flat inward residual in physical coordinates -/

public section

open Set Polynomial
open scoped ContDiff ComplexConjugate

namespace NLW

open SlowProfile

noncomputable section

private def traceDomain (a : ℝ) : Set InwardTracePoint :=
  (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ

private theorem uniqueDiffOn_traceDomain (a : ℝ) : UniqueDiffOn ℝ (traceDomain a) :=
  UniqueDiffOn.prod (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ) uniqueDiffOn_univ

private def realTrace {a : ℝ} (d : ℕ) (f : SlowProfile a) (z : InwardTracePoint) : ℝ :=
  (latticeReconstruct d (f.representative (z.1.1, z.2.1)) z.2.2 z.1.2).re

private theorem contDiffOn_realTrace {a : ℝ} (d : ℕ) (f : SlowProfile a) :
    ContDiffOn ℝ ∞ (realTrace d f) (traceDomain a) := by
  intro z hz
  let s : profileDomain a := ⟨(z.1.1, z.2.1), hz.1.1, mem_univ _⟩
  obtain ⟨g, hg, he⟩ := f.locallyRapid_representative s s.property
  have hproj : ContinuousWithinAt (fun q : InwardTracePoint ↦ (q.1.1, q.2.1))
      (traceDomain a) z := by fun_prop
  have hm : MapsTo (fun q : InwardTracePoint ↦ (q.1.1, q.2.1))
      (traceDomain a) (profileDomain a) := fun _ h ↦ ⟨h.1.1, mem_univ _⟩
  have he' := he.comp_tendsto (hproj.tendsto_nhdsWithin hm)
  refine ContDiffWithinAt.congr_of_eventuallyEq
    ((hg.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct d).1 z hz) (he'.mono fun q h ↦
      congrArg (fun u ↦ (latticeReconstruct d u q.2.2 q.1.2).re) h)
    (congrArg (fun u ↦ (latticeReconstruct d u z.2.2 z.1.2).re)
      (he.eq_of_nhdsWithin s.property))

private theorem fderivWithin_realTrace_slow {a : ℝ} (d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) (v : ProfilePoint) :
    fderivWithin ℝ (realTrace d f) (traceDomain a) ((z.val.1, x), z.val.2, θ)
        ((v.1, 0), v.2, 0) =
      (layerProfileReconstruct z d θ x (directionalDerivation v f)).re := by
  let S : ProfilePoint → InwardTracePoint := fun w ↦ ((w.1, x), w.2, θ)
  let L : ProfilePoint →L[ℝ] InwardTracePoint :=
    ((ContinuousLinearMap.fst ℝ ℝ _).prod 0).prod ((ContinuousLinearMap.snd ℝ ℝ _).prod 0)
  have hS : HasFDerivAt S L z.val :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const x z.val)).prodMk
      (hasFDerivAt_snd.prodMk (hasFDerivAt_const θ z.val))
  have hmaps : MapsTo S (profileDomain a) (traceDomain a) :=
    fun _ hw ↦ ⟨⟨hw.1, mem_univ _⟩, mem_univ _⟩
  have hZ := hmaps z.property
  have hf := (contDiffOn_realTrace d f).differentiableOn (by simp) (S z) hZ
  have hchain := hf.hasFDerivWithinAt.comp z.val hS.hasFDerivWithinAt hmaps
  let D (q : WaveLattice) := latticeChar d θ x q •
    fderivWithin ℝ (fun y ↦ f.representative y q) (profileDomain a) z.val
  have hsD : Summable D := by
    apply Summable.of_norm
    convert f.summable_jetSeminorm 1 0 z using 1
    funext q
    rw [show ‖D q‖ = ‖fderivWithin ℝ (fun y ↦ f.representative y q) (profileDomain a) z.val‖ by
      dsimp only [D]
      rw [norm_smul, norm_lattice_char, one_mul],
      ← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_profile_domain a _ z.property)]
    simp
  have hd := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z.val
    (f.locallyRapid_representative.hasFDerivWithinAt_reconstruct d θ x z.property)
  have hEq := congrArg (fun T : ProfilePoint →L[ℝ] ℝ ↦ T v)
    ((uniqueDiffOn_profile_domain a _ z.property).eq hchain hd)
  change fderivWithin ℝ (realTrace d f) (traceDomain a) (S z) (L v) =
    ((∑' q, D q) v).re at hEq
  change (fderivWithin ℝ (realTrace d f) (traceDomain a) (S z)) (L v) = _
  rw [hEq, layerProfileReconstruct_apply]
  change ((ContinuousLinearMap.apply ℝ ℂ v) (∑' q, D q)).re = _
  rw [(ContinuousLinearMap.apply ℝ ℂ v).map_tsum hsD]
  congr 1
  apply tsum_congr
  intro q
  rw [directionalDerivation_apply]
  exact mul_comm (_ : ℂ) _

private theorem fderivWithin_realTrace_fast {a : ℝ} (d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (θ u : ℝ × ℝ) (x v : ℝ) :
    fderivWithin ℝ (realTrace d f) (traceDomain a) ((z.val.1, x), z.val.2, θ)
        ((0, v), 0, u) =
      (layerProfileReconstruct z d θ x (fastDirectionalDerivation d u v f)).re := by
  let T : ℝ → InwardTracePoint := fun t ↦ ((z.val.1, x + t * v), z.val.2, θ + t • u)
  have hT : HasDerivAt T ((0, v), 0, u) 0 := by
    simpa only [one_smul] using ((hasDerivAt_const (0 : ℝ) z.val.1).prodMk
      ((hasDerivAt_mul_const (x := (0 : ℝ)) v).const_add x)).prodMk
      ((hasDerivAt_const (0 : ℝ) z.val.2).prodMk
        (((hasDerivAt_id' (x := (0 : ℝ))).smul_const u).const_add θ))
  have hmaps : MapsTo T univ (traceDomain a) :=
    fun _ _ ↦ ⟨⟨z.property.1, mem_univ _⟩, mem_univ _⟩
  have hchain := ((contDiffOn_realTrace d f).differentiableOn (by simp) (T 0)
    (hmaps (mem_univ _))).hasFDerivWithinAt.comp_hasDerivWithinAt 0 hT.hasDerivWithinAt hmaps
  have hcoef : f.representative z.val = (f z : WaveLattice → ℂ) :=
    funext (f.representative_apply z)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_lattice_series d θ u x v (f z).rapid_coe)
  have he : (realTrace d f ∘ T) = fun t ↦
      (latticeSeries (f z) (latticeChar d (θ + t • u) (x + t * v))).re := by
    funext t
    exact congrArg (fun g ↦ (latticeReconstruct d g (θ + t • u) (x + t * v)).re) hcoef
  rw [he] at hchain
  have h := (hchain.derivWithin uniqueDiffWithinAt_univ).symm.trans
    (hd.hasDerivWithinAt.derivWithin uniqueDiffWithinAt_univ)
  change fderivWithin ℝ (realTrace d f) (traceDomain a) (T 0) ((0, v), 0, u) = _ at h
  simp only [T, zero_mul, zero_smul, add_zero] at h
  rw [h, layerProfileReconstruct_apply]
  apply congrArg Complex.re
  apply tsum_congr
  intro q
  rw [fastDirectionalDerivation_apply]

/-- The coordinates of a planar inward graph, ordered as time, radius and chart position. -/
abbrev InwardPlanarPoint := ℝ × ℝ × (ℝ × ℝ)

/-- The physical domain of the inward profiles, including their initial radius. -/
@[expose] def inwardPlanarDomain (a : ℝ) : Set InwardPlanarPoint :=
  univ ×ˢ Ici a ×ˢ univ

private theorem uniqueDiffOn_inwardPlanarDomain (a : ℝ) : UniqueDiffOn ℝ (inwardPlanarDomain a) :=
  UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ)

/-- Physical phases with angular speed `(1, √2) / P` and chart tilt `Λ / P`. -/
@[expose] def inwardPlanarTrace (P Λ : ℕ) (ε : ℝ) (q : InwardPlanarPoint) : InwardTracePoint :=
  ((q.2.1, ε⁻¹ * (q.2.1 - 1)), q.2.2,
    ε⁻¹ • (q.1 • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) + ((Λ : ℝ) / (P : ℝ)) • q.2.2))

private def physicalTraceLinear (P Λ : ℕ) (ε : ℝ) : InwardPlanarPoint →L[ℝ] InwardTracePoint :=
  let t := ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ))
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)))
  let w := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)))
  (r.prod (ε⁻¹ • r)).prod (w.prod (ε⁻¹ •
    ((ContinuousLinearMap.smulRight t (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) +
      ((Λ : ℝ) / (P : ℝ)) • w)))

private theorem physicalTraceLinear_apply (P Λ : ℕ) (ε : ℝ) (q : InwardPlanarPoint) :
    physicalTraceLinear P Λ ε q =
      ((q.2.1, ε⁻¹ * q.2.1), q.2.2,
        ε⁻¹ • (q.1 • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
          ((Λ : ℝ) / (P : ℝ)) • q.2.2)) := rfl

private theorem hasFDerivAt_inwardPlanarTrace (P Λ : ℕ) (ε : ℝ) (q : InwardPlanarPoint) :
    HasFDerivAt (inwardPlanarTrace P Λ ε) (physicalTraceLinear P Λ ε) q := by
  have he : inwardPlanarTrace P Λ ε =
      fun z ↦ physicalTraceLinear P Λ ε z + ((0, -ε⁻¹), 0, 0) := by
    funext z
    rw [physicalTraceLinear_apply, inwardPlanarTrace]
    simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg, mul_add, mul_neg, mul_one]
  rw [he]
  exact (physicalTraceLinear P Λ ε).hasFDerivAt.add_const _

private theorem mapsTo_inwardPlanarTrace (a : ℝ) (P Λ : ℕ) (ε : ℝ) :
    MapsTo (inwardPlanarTrace P Λ ε) (inwardPlanarDomain a) (traceDomain a) :=
  fun _ hz ↦ ⟨⟨hz.2.1, mem_univ _⟩, mem_univ _⟩

/-- Ring evaluation of slow Fourier coefficients at the physical phases. -/
@[expose] def inwardPlanarReconstruct {a : ℝ} (P d Λ : ℕ) (ε : ℝ)
    (q : InwardPlanarPoint) (hq : q ∈ inwardPlanarDomain a) : SlowProfile a →+* ℂ :=
  layerProfileReconstruct ⟨(q.2.1, q.2.2), hq.2.1, mem_univ _⟩ d
    (inwardPlanarTrace P Λ ε q).2.2 (inwardPlanarTrace P Λ ε q).1.2

/-- Real reconstruction of a slow Fourier profile after substituting the physical phases. -/
@[expose] def inwardPlanarReal {a : ℝ} (P d Λ : ℕ) (ε : ℝ) (f : SlowProfile a) :
    InwardPlanarPoint → ℝ :=
  fun q ↦
    let z := inwardPlanarTrace P Λ ε q
    (latticeReconstruct d (f.representative (z.1.1, z.2.1)) z.2.2 z.1.2).re

private theorem inwardPlanarReal_apply {a : ℝ} (P d Λ : ℕ) (ε : ℝ) (f : SlowProfile a)
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardPlanarReal P d Λ ε f q = (inwardPlanarReconstruct P d Λ ε q hq f).re := by
  rw [inwardPlanarReconstruct, layerProfileReconstruct_apply]
  unfold inwardPlanarReal
  exact congrArg (fun u ↦ (latticeReconstruct d u _ _).re)
    (funext (f.representative_apply ⟨(q.2.1, q.2.2), hq.2.1, mem_univ _⟩))

private theorem contDiffOn_inwardPlanarReal {a : ℝ} (P d Λ : ℕ) (ε : ℝ) (f : SlowProfile a) :
    ContDiffOn ℝ ∞ (inwardPlanarReal P d Λ ε f) (inwardPlanarDomain a) := by
  refine (contDiffOn_realTrace d f).comp ?_ (mapsTo_inwardPlanarTrace a P Λ ε)
  have he : inwardPlanarTrace P Λ ε =
      fun z ↦ physicalTraceLinear P Λ ε z + ((0, -ε⁻¹), 0, 0) := by
    funext z
    rw [physicalTraceLinear_apply, inwardPlanarTrace]
    simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg, mul_add, mul_neg, mul_one]
  rw [he]
  exact ((physicalTraceLinear P Λ ε).contDiff.add contDiff_const).contDiffOn

private theorem mul_fderivWithin_inwardPlanarReal {a ε : ℝ} (P d Λ : ℕ) (f : SlowProfile a)
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) (e : InwardPlanarPoint)
    (v : ProfilePoint) (u : ℝ × ℝ) (x : ℝ)
    (he : physicalTraceLinear P Λ ε (ε • e) = ε • ((v.1, 0), v.2, 0) + ((0, x), 0, u)) :
    ε * fderivWithin ℝ (inwardPlanarReal P d Λ ε f) (inwardPlanarDomain a) q e =
      ε * (inwardPlanarReconstruct P d Λ ε q hq (directionalDerivation v f)).re +
        (inwardPlanarReconstruct P d Λ ε q hq (fastDirectionalDerivation d u x f)).re := by
  let s := inwardPlanarDomain a
  let T := inwardPlanarTrace P Λ ε
  have hT := hasFDerivAt_inwardPlanarTrace P Λ ε q
  have hm := mapsTo_inwardPlanarTrace a P Λ ε
  have hf := (contDiffOn_realTrace d f).differentiableOn (by simp) (T q) (hm hq)
  have hc := (hf.hasFDerivWithinAt.comp q hT.hasFDerivWithinAt hm).fderivWithin
    (uniqueDiffOn_inwardPlanarDomain a q hq)
  change fderivWithin ℝ (inwardPlanarReal P d Λ ε f) s q =
    (fderivWithin ℝ (realTrace d f) (traceDomain a) (T q)).comp (physicalTraceLinear P Λ ε) at hc
  rw [← smul_eq_mul, ← map_smul, hc, ContinuousLinearMap.comp_apply, he, map_add, map_smul,
    smul_eq_mul]
  exact congrArg₂ (fun b c : ℝ ↦ ε * b + c)
    (fderivWithin_realTrace_slow d f ⟨(q.2.1, q.2.2), hq.2.1, mem_univ _⟩ _ _ v)
    (fderivWithin_realTrace_fast d f ⟨(q.2.1, q.2.2), hq.2.1, mem_univ _⟩ _ u _ x)

/-- The real evaluation of a finite profile polynomial at the physical phases. -/
@[expose] def inwardPlanarPolynomial {a : ℝ} (P d Λ : ℕ) (ε : ℝ) (p : (SlowProfile a)[X])
    (q : InwardPlanarPoint) : ℝ :=
  p.sum fun j f ↦ ε ^ j * inwardPlanarReal P d Λ ε f q

private theorem contDiffOn_inwardPlanarPolynomial {a : ℝ} (P d Λ : ℕ) (ε : ℝ)
    (p : (SlowProfile a)[X]) :
    ContDiffOn ℝ ∞ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) := by
  exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul
    (contDiffOn_inwardPlanarReal P d Λ ε (p.coeff j))

private theorem inwardPlanarPolynomial_apply {a : ℝ} (P d Λ : ℕ) (ε : ℝ)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardPlanarPolynomial P d Λ ε p q =
      (layerPolynomialEval (inwardPlanarReconstruct P d Λ ε q hq) ε p).re := by
  simp only [inwardPlanarPolynomial, layerPolynomialEval, coe_eval₂RingHom, eval₂_eq_sum,
    Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inwardPlanarReal_apply P d Λ ε _ hq, mul_comm]

private theorem eval_profilePolyMap {a : ℝ} (φ : SlowProfile a →+* ℂ) (ε : ℝ)
    (K : SlowProfile a →ₗ[ℚ] SlowProfile a) (p : (SlowProfile a)[X]) :
    layerPolynomialEval φ ε (profilePolyMap K p) =
      p.sum fun j f ↦ φ (K f) * (ε : ℂ) ^ j := by
  simp only [profilePolyMap, Polynomial.sum, map_sum, layerPolynomialEval,
    coe_eval₂RingHom, eval₂_monomial]

private theorem mul_fderivWithin_inwardPlanarPolynomial {a ε : ℝ} (P d Λ : ℕ)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a)
    (e : InwardPlanarPoint) (K Y : SlowProfile a →ₗ[ℚ] SlowProfile a)
    (h : ∀ f : SlowProfile a,
      ε * fderivWithin ℝ (inwardPlanarReal P d Λ ε f) (inwardPlanarDomain a) q e =
        ε * (inwardPlanarReconstruct P d Λ ε q hq (Y f)).re +
          (inwardPlanarReconstruct P d Λ ε q hq (K f)).re) :
    ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) q e =
      inwardPlanarPolynomial P d Λ ε (profileChartDerivative K Y p) q := by
  have hu := uniqueDiffOn_inwardPlanarDomain a q hq
  have hf (j : ℕ) := (contDiffOn_inwardPlanarReal P d Λ ε (p.coeff j)).differentiableOn
    (by simp) q hq
  rw [inwardPlanarPolynomial_apply P d Λ ε _ hq, profileChartDerivative, map_add, map_mul,
    eval_profilePolyMap, eval_profilePolyMap,
    show layerPolynomialEval (inwardPlanarReconstruct P d Λ ε q hq) ε X = (ε : ℂ)
      from eval₂_X _ _]
  unfold inwardPlanarPolynomial Polynomial.sum
  rw [fderivWithin_fun_sum hu (fun j _ ↦ (hf j).const_mul (ε ^ j))]
  change ε * (ContinuousLinearMap.apply ℝ ℝ e) (∑ j ∈ p.support,
    fderivWithin ℝ (fun w ↦ ε ^ j * inwardPlanarReal P d Λ ε (p.coeff j) w)
      (inwardPlanarDomain a) q) = _
  simp only [fderivWithin_const_mul hu (hf _), map_sum, map_smul,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Complex.add_re, Complex.re_sum,
    Complex.mul_re (ε : ℂ), Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re,
    ← Complex.ofReal_pow, Complex.mul_re, mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm ε, h]
  ring

private theorem fastDirectionalDerivation_zero_axial {a : ℝ} (d : ℕ) (u : ℝ × ℝ)
    (f : SlowProfile a) : fastDirectionalDerivation d u 0 f = fastDirectionalDerivation 0 u 0 f := by
  ext z q
  simp only [fastDirectionalDerivation_apply, latticeCharDerivativeMultiplier, mul_zero, sub_zero]

private theorem mul_fderivWithin_planar_time {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) q (1, 0, 0) =
      inwardPlanarPolynomial P d Λ ε (profilePolyMap (inwardProfileOperators a P d Λ).time p) q := by
  suffices h : ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p)
      (inwardPlanarDomain a) q (1, 0, 0) = inwardPlanarPolynomial P d Λ ε
        (profileChartDerivative (inwardProfileOperators a P d Λ).time 0 p) q by
    have hz : profilePolyMap (0 : SlowProfile a →ₗ[ℚ] SlowProfile a) p = 0 := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro j
      rw [coeff_profilePolyMap, LinearMap.zero_apply, coeff_zero]
    simpa only [profileChartDerivative, hz, mul_zero, add_zero] using h
  apply mul_fderivWithin_inwardPlanarPolynomial P d Λ p hq
  intro f
  rw [LinearMap.zero_apply, map_zero, Complex.zero_re, mul_zero, zero_add]
  have h' := mul_fderivWithin_inwardPlanarReal (ε := ε) P d Λ f hq (1, 0, 0) (0, 0)
      (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0 (by
        simp [physicalTraceLinear_apply, Prod.smul_mk, smul_eq_mul, hε])
  have hz : directionalDerivation ((0, 0) : ProfilePoint) f = 0 := by
    ext z j
    rw [directionalDerivation_apply, show ((0, 0) : ProfilePoint) = 0 from rfl,
      map_zero, SlowProfile.zero_apply]
  simpa only [hz, map_zero, Complex.zero_re, mul_zero, zero_add, inwardProfileOperators,
      Derivation.coeFn_coe, fastTemporalDerivation, fastDirectionalDerivation_zero_axial] using h'

private theorem mul_fderivWithin_planar_radial {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) q (0, 1, 0) =
      inwardPlanarPolynomial P d Λ ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).fast (inwardProfileOperators a P d Λ).slow p) q := by
  apply mul_fderivWithin_inwardPlanarPolynomial P d Λ p hq
  intro f
  exact mul_fderivWithin_inwardPlanarReal P d Λ f hq (0, 1, 0) (1, 0) 0 1 (by
    simp [physicalTraceLinear_apply, Prod.smul_mk, smul_eq_mul, hε])

private theorem mul_fderivWithin_planar_angle₁ {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) q (0, 0, 1, 0) =
      inwardPlanarPolynomial P d Λ ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).angle₁ (inwardProfileOperators a P d Λ).space₁ p) q := by
  apply mul_fderivWithin_inwardPlanarPolynomial P d Λ p hq
  intro f
  simpa only [inwardProfileOperators, Derivation.coeFn_coe, spatialDerivation₁,
    fastSpatialDerivation₁, fastDirectionalDerivation_zero_axial] using
    (mul_fderivWithin_inwardPlanarReal P d Λ f hq (0, 0, 1, 0) (0, 1, 0)
      ((Λ : ℝ) / (P : ℝ), 0) 0 (by
        simp [physicalTraceLinear_apply, Prod.smul_mk, smul_eq_mul]
        rw [mul_comm (_ / _) ε, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]))

private theorem mul_fderivWithin_planar_angle₂ {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    ε * fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε p) (inwardPlanarDomain a) q (0, 0, 0, 1) =
      inwardPlanarPolynomial P d Λ ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).angle₂ (inwardProfileOperators a P d Λ).space₂ p) q := by
  apply mul_fderivWithin_inwardPlanarPolynomial P d Λ p hq
  intro f
  simpa only [inwardProfileOperators, Derivation.coeFn_coe, spatialDerivation₂,
    fastSpatialDerivation₂, fastDirectionalDerivation_zero_axial] using
    (mul_fderivWithin_inwardPlanarReal P d Λ f hq (0, 0, 0, 1) (0, 0, 1)
      (0, (Λ : ℝ) / (P : ℝ)) 0 (by
        simp [physicalTraceLinear_apply, Prod.smul_mk, smul_eq_mul]
        rw [mul_comm (_ / _) ε, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]))

/-- The untapered finite potential with logarithmic radial background. -/
@[expose] def inwardPlanarPotential {a : ℝ} (N P d Λ : ℕ) (ε : ℝ)
    (F H Gb : ℕ → SlowProfile a) (q : InwardPlanarPoint) : ℝ :=
  (1 / 2 : ℝ) * Real.log q.2.1 +
    inwardPlanarPolynomial P d Λ ε (X ^ 2 * profilePolynomial N (profilePotential F H Gb)) q

/-- The physical directional derivative taken within the inward half-slab. -/
@[expose] def inwardPlanarDeriv (a : ℝ) (v : InwardPlanarPoint)
    (G : InwardPlanarPoint → ℝ) (q : InwardPlanarPoint) : ℝ :=
  fderivWithin ℝ G (inwardPlanarDomain a) q v

/-- Planar form of the acoustic model residual with `δ = 0`. Its angular term
is the Cartesian Laplacian of the potential in the two chart coordinates. -/
@[expose] def inwardPlanarModelResidual (a L : ℝ) (G : InwardPlanarPoint → ℝ)
    (q : InwardPlanarPoint) : ℝ :=
  let R := fun w ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G w
  inwardPlanarDeriv a (1, 0, 0) R q +
    (q.2.1 - 1 / R q) * inwardPlanarDeriv a (0, 1, 0) R q +
    (inwardPlanarDeriv a (0, 0, 1, 0) (inwardPlanarDeriv a (0, 0, 1, 0) G) q +
      inwardPlanarDeriv a (0, 0, 0, 1) (inwardPlanarDeriv a (0, 0, 0, 1) G) q) / 2 +
    2 * L

private def planarRadius : InwardPlanarPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)

private theorem inwardPlanarDeriv_log_add {a : ℝ} (ha : 0 < a) {q : InwardPlanarPoint}
    (hq : q ∈ inwardPlanarDomain a) (v : InwardPlanarPoint) {G : InwardPlanarPoint → ℝ}
    (hG : DifferentiableWithinAt ℝ G (inwardPlanarDomain a) q) :
    inwardPlanarDeriv a v (fun q ↦ (1 / 2 : ℝ) * Real.log q.2.1 + G q) q =
      ((1 / 2 : ℝ) * q.2.1⁻¹) * v.2.1 + inwardPlanarDeriv a v G q := by
  have hκ : q.2.1 ≠ 0 := (ha.trans_le hq.2.1).ne'
  have hd := (Real.hasDerivAt_log hκ).comp_hasFDerivAt q planarRadius.hasFDerivAt
  have h := ((hd.const_mul (1 / 2 : ℝ)).hasFDerivWithinAt.add hG.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_inwardPlanarDomain a q hq)
  exact congrArg (fun D : InwardPlanarPoint →L[ℝ] ℝ ↦ D v) h |>.trans
    (show _ = _ by
      unfold inwardPlanarDeriv
      change 1 / 2 * (q.2.1⁻¹ * v.2.1) + _ = _
      rw [mul_assoc]
      rfl)

private theorem inwardPlanarDeriv_inv_add {a : ℝ} (ha : 0 < a) {q : InwardPlanarPoint}
    (hq : q ∈ inwardPlanarDomain a) (v : InwardPlanarPoint) {G : InwardPlanarPoint → ℝ}
    (hG : DifferentiableWithinAt ℝ G (inwardPlanarDomain a) q) :
    inwardPlanarDeriv a v (fun q ↦ q.2.1⁻¹ + G q) q =
      -(q.2.1⁻¹ ^ 2) * v.2.1 + inwardPlanarDeriv a v G q := by
  have hκ : q.2.1 ≠ 0 := (ha.trans_le hq.2.1).ne'
  have hh := (hasDerivAt_inv hκ).comp_hasFDerivAt q planarRadius.hasFDerivAt
  have h := (hh.hasFDerivWithinAt.add hG.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_inwardPlanarDomain a q hq)
  exact congrArg (fun D : InwardPlanarPoint →L[ℝ] ℝ ↦ D v) h |>.trans
    (show _ = _ by
      unfold inwardPlanarDeriv
      change -(q.2.1 ^ 2)⁻¹ * v.2.1 + _ = _
      rw [inv_pow]
      rfl)

private theorem profilePolyMap_X_pow_mul {a : ℝ} (K : SlowProfile a →ₗ[ℚ] SlowProfile a)
    (p : (SlowProfile a)[X]) (n : ℕ) :
    profilePolyMap K (X ^ n * p) = X ^ n * profilePolyMap K p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_profilePolyMap, coeff_X_pow_mul', coeff_X_pow_mul']
  split
  · rw [coeff_profilePolyMap]
  · rw [map_zero]

private theorem chart_radial_potential {a : ℝ} {N : ℕ}
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, O.fast (Gb j + H j) = 0) {ε : ℝ} (φ : SlowProfile a →+* ℂ) :
    layerPolynomialEval φ ε (profileChartDerivative O.fast O.slow
      (X ^ 2 * profilePolynomial N (profilePotential F H Gb))) =
    (ε : ℂ) * layerPolynomialEval φ ε (profileVelocityPolynomial N O F H Gb) / 2 := by
  rw [profileVelocityPolynomial_eq_total N O F H Gb hx, profileChartDerivative,
    profilePolyMap_X_pow_mul, profilePolyMap_X_pow_mul]
  simp only [map_add, map_mul, map_pow, layerPolynomialEval, coe_eval₂RingHom,
    eval₂_X, map_ofNat]
  ring

/-- Differentiating the evaluated potential gives the physical background
velocity plus the evaluation of the shifted velocity polynomial. -/
theorem inwardPlanarVelocity_eq {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (N P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, (inwardProfileOperators a P d Λ).fast (Gb j + H j) = 0) :
    EqOn (fun q ↦ 2 * inwardPlanarDeriv a (0, 1, 0) (inwardPlanarPotential N P d Λ ε F H Gb) q)
      (fun q ↦ q.2.1⁻¹ + inwardPlanarPolynomial P d Λ ε
        (profileVelocityPolynomial N (inwardProfileOperators a P d Λ) F H Gb) q)
      (inwardPlanarDomain a) := by
  intro q hq
  let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
  let O := inwardProfileOperators a P d Λ
  let φ := inwardPlanarReconstruct P d Λ ε q hq
  have hV := (contDiffOn_inwardPlanarPolynomial P d Λ ε V).differentiableOn (by simp) q hq
  have h := mul_fderivWithin_planar_radial P d Λ hε V hq
  rw [inwardPlanarPolynomial_apply P d Λ ε _ hq, chart_radial_potential O F H Gb hx φ] at h
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_ofReal_mul] at h
  change 2 * inwardPlanarDeriv a (0, 1, 0)
    (fun w ↦ (1 / 2 : ℝ) * Real.log w.2.1 + inwardPlanarPolynomial P d Λ ε V w) q =
      q.2.1⁻¹ + inwardPlanarPolynomial P d Λ ε (profileVelocityPolynomial N O F H Gb) q
  rw [inwardPlanarDeriv_log_add ha hq _ hV,
    inwardPlanarPolynomial_apply P d Λ ε _ hq]
  apply (mul_left_cancel₀ hε)
  unfold inwardPlanarDeriv
  change ε * (2 * (1 / 2 * q.2.1⁻¹ * 1 + fderivWithin ℝ (inwardPlanarPolynomial P d Λ ε V)
    (inwardPlanarDomain a) q (0, 1, 0))) = _
  linear_combination 2 * h

private theorem sq_mul_inwardPlanarDeriv_iterate {a ε : ℝ} {q : InwardPlanarPoint}
    (hq : q ∈ inwardPlanarDomain a) (e : InwardPlanarPoint)
    {G B : InwardPlanarPoint → ℝ}
    (hB : DifferentiableWithinAt ℝ B (inwardPlanarDomain a) q)
    (h : EqOn (fun w ↦ ε * inwardPlanarDeriv a e G w) B (inwardPlanarDomain a)) :
    ε ^ 2 * inwardPlanarDeriv a e (inwardPlanarDeriv a e G) q =
      ε * inwardPlanarDeriv a e B q := by
  have he := fderivWithin_congr' (𝕜 := ℝ) h hq
  have hf : DifferentiableWithinAt ℝ (fun w ↦ ε * inwardPlanarDeriv a e G w)
      (inwardPlanarDomain a) q := hB.congr h (h hq)
  by_cases hε : ε = 0
  · simp [hε]
  have hg : DifferentiableWithinAt ℝ (inwardPlanarDeriv a e G) (inwardPlanarDomain a) q := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hε, one_mul] using hf.const_mul ε⁻¹
  rw [fderivWithin_const_mul (uniqueDiffOn_inwardPlanarDomain a q hq) hg] at he
  have hh := congrArg (fun D : InwardPlanarPoint →L[ℝ] ℝ ↦ D e) he
  change ε * inwardPlanarDeriv a e (inwardPlanarDeriv a e G) q = inwardPlanarDeriv a e B q at hh
  linear_combination ε * hh

private theorem slowRadial_conjSymmetric {a : ℝ} {f : SlowProfile a}
    (hf : ∀ z : profileDomain a, LatticeConjSymmetric (f z)) (z : profileDomain a) :
    LatticeConjSymmetric (kappaDerivation a f z) := by
  intro m
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  change directionalDerivation (1, 0, 0) f z (-m) =
    L (directionalDerivation (1, 0, 0) f z m)
  rw [f.directionalDerivation_apply_of_coefficient_eq (1, 0, 0) (-m)
    (L ∘ fun y ↦ f.representative y m) (fun y ↦ by
      rw [Function.comp_apply, f.representative_apply y]
      exact (hf y m).symm), directionalDerivation_apply,
    L.fderivWithin_comp_left
      ((f.locallyRapid_representative.contDiffOn m).differentiableOn (by simp) z z.property)
      (uniqueDiffOn_profile_domain a z z.property)]
  rfl

private theorem fastAxial_conjSymmetric {a : ℝ} (d : ℕ) {f : SlowProfile a}
    {z : profileDomain a} (hf : LatticeConjSymmetric (f z)) :
    LatticeConjSymmetric (fastAxialDerivation d f z) := by
  intro m
  change fastDirectionalDerivation d 0 1 f z (-m) =
    conj (fastDirectionalDerivation d 0 1 f z m)
  rw [fastDirectionalDerivation_apply, fastDirectionalDerivation_apply]
  exact hf.mul_char_derivative_multiplier d 0 1 m

private theorem conj_eval_velocity {a ε : ℝ} (N P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, (inwardProfileOperators a P d Λ).fast (Gb j + H j) = 0)
    (hreal : ∀ j, ∀ z : profileDomain a, LatticeConjSymmetric (profilePotential F H Gb j z))
    (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    let E := layerPolynomialEval (layerProfileReconstruct z d θ x) ε
    let r := profileVelocityPolynomial N (inwardProfileOperators a P d Λ) F H Gb
    conj (E r) = E r := by
  intro E r
  let φ := layerProfileReconstruct z d θ x
  let O := inwardProfileOperators a P d Λ
  let p := profilePolynomial N (profilePotential F H Gb)
  have hp (j : ℕ) (w : profileDomain a) : LatticeConjSymmetric (p.coeff j w) := by
    rw [coeff_profilePolynomial]
    split
    · exact hreal j w
    · intro m
      simp only [SlowProfile.zero_apply, map_zero]
  have he (K : SlowProfile a →ₗ[ℚ] SlowProfile a)
      (hK : ∀ j, LatticeConjSymmetric (K (p.coeff j) z)) :
      conj (E (profilePolyMap K p)) = E (profilePolyMap K p) := by
    change conj (layerPolynomialEval φ ε _) = layerPolynomialEval φ ε _
    rw [eval_profilePolyMap]
    simp only [Polynomial.sum, map_sum, map_mul, map_pow, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro j _
    rw [show φ (K (p.coeff j)) = latticeReconstruct d (K (p.coeff j) z) θ x from
      layerProfileReconstruct_apply _ _ _ _ _, (hK j).conj_reconstruct d θ x]
  change conj (E (profileVelocityPolynomial N O F H Gb)) =
    E (profileVelocityPolynomial N O F H Gb)
  rw [profileVelocityPolynomial_eq_total N O F H Gb hx]
  change conj (E (C 2 * (X * profilePolyMap O.fast p + X ^ 2 * profilePolyMap O.slow p))) = _
  have hfast := he O.fast (fun j ↦ fastAxial_conjSymmetric d (hp j z))
  have hslow := he O.slow (fun j ↦ slowRadial_conjSymmetric (hp j) z)
  simp only [map_add, map_mul, map_pow, hfast, hslow, show E X = (ε : ℂ) from eval₂_X _ _,
    Complex.conj_ofReal, map_ofNat]
  rfl

private theorem layerProfileReconstruct_zeroMode {a : ℝ} (z : profileDomain a) (d : ℕ)
    (θ : ℝ × ℝ) (x : ℝ) (g : ProfilePoint → ℂ)
    (hg : ContDiffOn ℝ ∞ g (profileDomain a)) :
    layerProfileReconstruct z d θ x (zeroMode g hg) = g z := by
  rw [layerProfileReconstruct_apply]
  change (∑' m, zeroMode g hg z m * latticeChar d θ x m) = _
  rw [tsum_eq_single 0]
  · simp [zeroMode_apply, latticeDelta]
  · intro m hm
    simp [zeroMode_apply, latticeDelta, hm]

private theorem sq_mul_inwardPlanarDeriv_angle {a ε : ℝ} (ha : 0 < a)
    (N P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a) (e : InwardPlanarPoint) (he : e.2.1 = 0)
    (K Y : SlowProfile a →ₗ[ℚ] SlowProfile a)
    (hd : ∀ (p : (SlowProfile a)[X]) (q : InwardPlanarPoint), q ∈ inwardPlanarDomain a →
      ε * inwardPlanarDeriv a e (inwardPlanarPolynomial P d Λ ε p) q =
        inwardPlanarPolynomial P d Λ ε (profileChartDerivative K Y p) q)
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    let G := inwardPlanarPotential N P d Λ ε F H Gb
    let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
    ε ^ 2 * inwardPlanarDeriv a e (inwardPlanarDeriv a e G) q =
      inwardPlanarPolynomial P d Λ ε
        (profileChartDerivative K Y (profileChartDerivative K Y V)) q := by
  intro G V
  let B := inwardPlanarPolynomial P d Λ ε (profileChartDerivative K Y V)
  have hB := (contDiffOn_inwardPlanarPolynomial P d Λ ε (profileChartDerivative K Y V))
    |>.differentiableOn (by simp) q hq
  have hh : EqOn (fun w ↦ ε * inwardPlanarDeriv a e G w) B (inwardPlanarDomain a) := by
    intro w hw
    have hV := (contDiffOn_inwardPlanarPolynomial P d Λ ε V).differentiableOn (by simp) w hw
    change ε * inwardPlanarDeriv a e
      (fun y ↦ (1 / 2 : ℝ) * Real.log y.2.1 + inwardPlanarPolynomial P d Λ ε V y) w = _
    rw [inwardPlanarDeriv_log_add ha hw e hV, he, mul_zero, zero_add]
    exact hd V w hw
  rw [sq_mul_inwardPlanarDeriv_iterate hq e hB hh]
  exact hd _ q hq

/-- With `L = ε²ℓ`, the real part of the scaled flat residual divided by
`ε²` is exactly the planar residual of the physically evaluated finite
potential. Conjugate symmetry keeps the actual velocity real in the reciprocal.
All physical derivatives are taken within the half-slab, including at its start. -/
theorem inwardScaledFlatResidual_re_div_eq_inwardPlanarModelResidual
    {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0) (N P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, (inwardProfileOperators a P d Λ).fast (Gb j + H j) = 0)
    (hreal : ∀ j, ∀ z : profileDomain a, LatticeConjSymmetric (profilePotential F H Gb j z))
    (q : InwardPlanarPoint) (hq : q ∈ inwardPlanarDomain a) :
    (inwardScaledFlatResidual N (inwardProfileOperators a P d Λ) (kappa a)
      (inwardProfileBackground a ha) (ell a ℓ) F H Gb
      (inwardPlanarReconstruct P d Λ ε q hq) ε).re / ε ^ 2 =
    inwardPlanarModelResidual a (ε ^ 2 * ℓ) (inwardPlanarPotential N P d Λ ε F H Gb) q := by
  let G := inwardPlanarPotential N P d Λ ε F H Gb
  let R := fun w ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G w
  let φ := inwardPlanarReconstruct P d Λ ε q hq
  let E := layerPolynomialEval φ ε
  let O := inwardProfileOperators a P d Λ
  let r := profileVelocityPolynomial N O F H Gb
  let b := inwardProfileBackground a ha
  let U := inwardPlanarPolynomial P d Λ ε r
  let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
  let A₁ := profileChartDerivative O.angle₁ O.space₁
  let A₂ := profileChartDerivative O.angle₂ O.space₂
  have hVelo := inwardPlanarVelocity_eq ha hε N P d Λ F H Gb hx
  have hU := (contDiffOn_inwardPlanarPolynomial P d Λ ε r).differentiableOn (by simp) q hq
  have hdir (e : InwardPlanarPoint) : inwardPlanarDeriv a e R q =
      -(q.2.1⁻¹ ^ 2) * e.2.1 + inwardPlanarDeriv a e U q := by
    unfold inwardPlanarDeriv
    rw [fderivWithin_congr' (𝕜 := ℝ) hVelo hq]
    exact inwardPlanarDeriv_inv_add ha hq e hU
  have hAngle₁ := sq_mul_inwardPlanarDeriv_angle (ε := ε) ha N P d Λ F H Gb
    (0, 0, 1, 0) rfl O.angle₁ O.space₁
    (fun p _ hq' ↦ mul_fderivWithin_planar_angle₁ P d Λ hε p hq') hq
  have hAngle₂ := sq_mul_inwardPlanarDeriv_angle (ε := ε) ha N P d Λ F H Gb
    (0, 0, 0, 1) rfl O.angle₂ O.space₂
    (fun p _ hq' ↦ mul_fderivWithin_planar_angle₂ P d Λ hε p hq') hq
  change ε ^ 2 * inwardPlanarDeriv a (0, 0, 1, 0) (inwardPlanarDeriv a (0, 0, 1, 0) G) q =
    inwardPlanarPolynomial P d Λ ε (A₁ (A₁ V)) q at hAngle₁
  change ε ^ 2 * inwardPlanarDeriv a (0, 0, 0, 1) (inwardPlanarDeriv a (0, 0, 0, 1) G) q =
    inwardPlanarPolynomial P d Λ ε (A₂ (A₂ V)) q at hAngle₂
  rw [inwardPlanarPolynomial_apply P d Λ ε _ hq] at hAngle₁ hAngle₂
  have htime := mul_fderivWithin_planar_time P d Λ hε r hq
  have hrad := mul_fderivWithin_planar_radial P d Λ hε r hq
  rw [inwardPlanarPolynomial_apply P d Λ ε _ hq] at htime hrad
  change ε * inwardPlanarDeriv a (1, 0, 0) U q = (E (profilePolyMap O.time r)).re at htime
  change ε * inwardPlanarDeriv a (0, 1, 0) U q =
    (E (profileChartDerivative O.fast O.slow r)).re at hrad
  have hX : E X = (ε : ℂ) := eval₂_X _ _
  have hC (f : SlowProfile a) : E (C f) = φ f := eval₂_C _ _
  have hκ : φ (kappa a) = (q.2.1 : ℂ) :=
    layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hℓ : φ (ell a ℓ) = (ℓ : ℂ) :=
    layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hb : φ b = ((q.2.1⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hrReal : conj (E r) = E r := conj_eval_velocity N P d Λ F H Gb hx hreal _ _ _
  have hR : φ b + E r = (R q : ℂ) := by
    have h := hVelo hq
    change R q = q.2.1⁻¹ + U q at h
    rw [h]
    change φ b + E r = ↑(q.2.1⁻¹ + inwardPlanarPolynomial P d Λ ε r q)
    rw [inwardPlanarPolynomial_apply P d Λ ε _ hq, hb, Complex.ofReal_add]
    exact congrArg (((q.2.1⁻¹ : ℝ) : ℂ) + ·)
      (Complex.ext rfl (by simpa only [Complex.ofReal_im] using Complex.conj_eq_iff_im.mp hrReal))
  have hTransport : (E (X * profilePolyMap O.time r)).re =
      ε ^ 2 * inwardPlanarDeriv a (1, 0, 0) R q := by
    rw [map_mul, hX, Complex.re_ofReal_mul, ← htime, hdir]
    ring
  have hRadial : (E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) +
      X * profilePolyMap O.fast r)).re = ε ^ 2 * inwardPlanarDeriv a (0, 1, 0) R q := by
    simp only [profileChartDerivative, map_add, map_mul, hX, Complex.add_re,
      Complex.re_ofReal_mul] at hrad
    simp only [map_add, map_sub, map_mul, map_pow, hC, hX, hb, ← Complex.ofReal_pow,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, hdir]
    linear_combination -ε * hrad
  have hHalf : φ (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) = (((1 / 2 : ℝ)) : ℂ) := by
    change (φ.comp (algebraMap ℚ (SlowProfile a))) (1 / 2 : ℚ) = _
    rw [map_div₀, map_one, map_ofNat, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  apply (div_eq_iff (pow_ne_zero 2 hε)).2
  change (E (flatLinearPolynomial N O F H Gb + X ^ 4 * C (2 * ell a ℓ)) +
    (φ (kappa a) - (φ b + E r)⁻¹) *
      E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r)).re = _
  rw [hκ, hR, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
  change (E (X * profilePolyMap O.time r +
    C (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) * (A₁ (A₁ V) + A₂ (A₂ V)) +
    X ^ 4 * C (2 * ell a ℓ)) +
    (↑(q.2.1 - (R q)⁻¹) : ℂ) *
      E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r)).re = _
  -- Keep the transport and radial polynomials intact until the real evaluations are substituted.
  rw [Complex.add_re, Complex.re_ofReal_mul, hRadial, map_add, Complex.add_re,
    map_add, Complex.add_re, hTransport]
  simp only [map_mul, map_add, map_pow, hC, hHalf, hX, hℓ, map_ofNat,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  change _ = (inwardPlanarDeriv a (1, 0, 0) R q + (q.2.1 - 1 / R q) *
    inwardPlanarDeriv a (0, 1, 0) R q +
    (inwardPlanarDeriv a (0, 0, 1, 0) (inwardPlanarDeriv a (0, 0, 1, 0) G) q +
      inwardPlanarDeriv a (0, 0, 0, 1) (inwardPlanarDeriv a (0, 0, 0, 1) G) q) / 2 +
    2 * (ε ^ 2 * ℓ)) * ε ^ 2
  change ε ^ 2 * _ = (E (A₁ (A₁ V))).re at hAngle₁
  change ε ^ 2 * _ = (E (A₂ (A₂ V))).re at hAngle₂
  rw [← hAngle₁, ← hAngle₂, one_div]
  ring

end
end NLW

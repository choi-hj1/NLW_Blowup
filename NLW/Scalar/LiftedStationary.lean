module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel

/-! # Stationarity in lifted coordinates

The stationary pairing pulls back through the differential of a coordinate
map. For two copies joined at a magnitude threshold, translation of the
height profile approximates the correction by tests supported strictly in
the separated region.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The test integrand for transport by direction `Z` with rate `q`. -/
@[expose] noncomputable def stationaryIntegrand (Z : E → E) (q f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (Z x) + q x * f x

private theorem measurable_stationaryIntegrand [SecondCountableTopology E]
    {Z : E → E} {q f : E → ℝ} (hZ : Measurable Z) (hq : Measurable q)
    (hf : ContDiff ℝ 1 f) : Measurable (stationaryIntegrand Z q f) := by
  have hc : Continuous (fun p : E × E ↦ fderiv ℝ f p.1 p.2) :=
    ((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  exact (hc.measurable.comp (measurable_id.prodMk hZ)).add (hq.mul hf.continuous.measurable)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem stationaryIntegrand_comp {e : E → F} {Z : E → E} {q : E → ℝ}
    {W : F → F} {Q f : F → ℝ} {x : E}
    (he : DifferentiableAt ℝ e x) (hf : DifferentiableAt ℝ f (e x))
    (hW : W (e x) = fderiv ℝ e x (Z x)) (hQ : Q (e x) = q x) :
    stationaryIntegrand W Q f (e x) = stationaryIntegrand Z q (f ∘ e) x := by
  rw [stationaryIntegrand, stationaryIntegrand, hW, hQ, fderiv_comp x hf he]
  rfl

/-- The stationary pairing of a pushed-forward measure is the source pairing
of the pulled-back test when the direction and rate agree along the map. -/
theorem integral_stationaryIntegrand_map [SecondCountableTopology F]
    {μ : Measure E} {e : E → F} {Z : E → E} {q : E → ℝ}
    {W : F → F} {Q f : F → ℝ} (he : ContDiff ℝ 1 e) (hf : ContDiff ℝ 1 f)
    (hW : Measurable W) (hQ : Measurable Q)
    (hpush : ∀ᵐ x ∂μ, W (e x) = fderiv ℝ e x (Z x) ∧ Q (e x) = q x) :
    (∫ y, stationaryIntegrand W Q f y ∂μ.map e) =
      ∫ x, stationaryIntegrand Z q (f ∘ e) x ∂μ := by
  rw [integral_map he.continuous.measurable.aemeasurable
    (measurable_stationaryIntegrand hW hQ hf).aestronglyMeasurable]
  exact integral_congr_ae (hpush.mono fun x hx ↦ stationaryIntegrand_comp
    (he.differentiable one_ne_zero x) (hf.differentiable one_ne_zero (e x)) hx.1 hx.2)

/-- Source stationarity gives ambient stationarity for every ambient `C¹` test
after pushing forward the direction and rate. -/
theorem integral_stationaryIntegrand_map_eq_zero [SecondCountableTopology F]
    {μ : Measure E} {e : E → F} {Z : E → E} {q : E → ℝ}
    {W : F → F} {Q : F → ℝ} (he : ContDiff ℝ 1 e)
    (hW : Measurable W) (hQ : Measurable Q)
    (hpush : ∀ᵐ x ∂μ, W (e x) = fderiv ℝ e x (Z x) ∧ Q (e x) = q x)
    (hstationary : ∀ f : E → ℝ, ContDiff ℝ 1 f →
      (∫ x, stationaryIntegrand Z q f x ∂μ) = 0)
    {f : F → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ y, stationaryIntegrand W Q f y ∂μ.map e) = 0 := by
  rw [integral_stationaryIntegrand_map he hf hW hQ hpush]
  exact hstationary _ (hf.comp he)

/-- A copy in the augmented coordinates. The two signs use multipliers
`1` and `-1` on the appended height. -/
@[expose] def signLift (e : E → F) (k : E → ℝ) (g : ℝ → ℝ) (σ : ℝ) (x : E) : F × ℝ :=
  (e x, σ * g (k x))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- The appended velocity is the signed height derivative times the velocity
in the magnitude coordinate. -/
theorem fderiv_signLift_apply {e : E → F} {k : E → ℝ} {g : ℝ → ℝ} {x v : E} (σ : ℝ)
    (he : DifferentiableAt ℝ e x) (hk : DifferentiableAt ℝ k x)
    (hg : DifferentiableAt ℝ g (k x)) :
    fderiv ℝ (signLift e k g σ) x v =
      (fderiv ℝ e x v, σ * (deriv g (k x) * fderiv ℝ k x v)) := by
  have hz := (hg.hasDerivAt.comp_hasFDerivAt x hk.hasFDerivAt).const_smul σ
  have hp : HasFDerivAt (signLift e k g σ)
      ((fderiv ℝ e x).prod (σ • (deriv g (k x) • fderiv ℝ k x))) x :=
    he.hasFDerivAt.prodMk hz
  rw [hp.fderiv]
  simp [smul_eq_mul]

/-- The derivative of a height that vanishes on the joined half-line is zero
there, including at the joining threshold. -/
theorem deriv_eq_zero_of_nonpos {g : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0)
    (hg : DifferentiableAt ℝ g t) (hzero : ∀ u ≤ 0, g u = 0) :
    deriv g t = 0 := by
  have h : HasDerivWithinAt g 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
      (fun u hu ↦ hzero u (hu.trans ht)) (hzero t ht)
  exact (hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (h.derivWithin (uniqueDiffWithinAt_Iic t))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- The signed lift and the zero-height lift have the same value and first
derivative throughout the joined region, including at its boundary. -/
theorem signLift_first_jet_of_nonpos {e : E → F} {k : E → ℝ} {g : ℝ → ℝ} {x : E}
    (σ : ℝ) (hx : k x ≤ 0) (he : DifferentiableAt ℝ e x) (hk : DifferentiableAt ℝ k x)
    (hg : DifferentiableAt ℝ g (k x)) (hzero : ∀ t ≤ 0, g t = 0) :
    signLift e k g σ x = (e x, 0) ∧
      fderiv ℝ (signLift e k g σ) x = fderiv ℝ (fun y ↦ (e y, (0 : ℝ))) x := by
  refine ⟨by simp only [signLift, hzero _ hx, mul_zero], ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hbase : signLift e k (fun _ ↦ 0) σ = fun y ↦ (e y, (0 : ℝ)) := by
    funext y
    simp only [signLift, mul_zero]
  rw [← hbase, fderiv_signLift_apply σ he hk hg,
    fderiv_signLift_apply σ he hk (differentiableAt_const (c := (0 : ℝ))),
    deriv_eq_zero_of_nonpos hx hg hzero, deriv_const]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- A sign lift has the regularity of its coordinate and height maps. -/
theorem contDiff_signLift {n : ℕ∞ω} {e : E → F} {k : E → ℝ} {g : ℝ → ℝ} (σ : ℝ)
    (he : ContDiff ℝ n e) (hk : ContDiff ℝ n k) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (signLift e k g σ) :=
  he.prodMk (contDiff_const.mul (hg.comp hk))

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem continuous_stationary_family {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × E × (E × ℝ) ↦
      fderiv ℝ f (p.1, p.2.1) (0, p.2.2.1) + p.2.2.2 * f (p.1, p.2.1)) := by
  have hp : Continuous (fun p : ℝ × E × (E × ℝ) ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun p : ℝ × E × (E × ℝ) ↦ ((0 : ℝ), p.2.2.1)) :=
    continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact (((hf.continuous_fderiv one_ne_zero).comp hp).clm_apply hv).add
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul (hf.continuous.comp hp))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem stationaryIntegrand_slice {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f)
    (Z : E → E) (q : E → ℝ) (r : ℝ) (x : E) :
    stationaryIntegrand Z q (fun y ↦ f (r, y)) x =
      fderiv ℝ f (r, x) (0, Z x) + q x * f (r, x) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) r x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hc := (hf.differentiable one_ne_zero (r, x)).hasFDerivAt.comp x hi
  change fderiv ℝ (f ∘ Prod.mk r) x (Z x) + q x * f (r, x) = _
  rw [hc.fderiv]
  rfl

private theorem integrable_stationaryIntegrand
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {R : ℝ}
    {Z : E → E} {q f : E → ℝ} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hf : ContDiff ℝ 1 f) : Integrable (stationaryIntegrand Z q f) μ := by
  have hc : Continuous (fun p : E × (E × ℝ) ↦
      fderiv ℝ f p.1 p.2.1 + p.2.2 * f p.1) :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).add
      ((continuous_snd.comp continuous_snd).mul (hf.continuous.comp continuous_fst))
  have hcompact := hK.prod (isCompact_closedBall (0 : E × ℝ) R)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  refine (integrable_const C).mono' (measurable_stationaryIntegrand hZ hq hf).aestronglyMeasurable ?_
  filter_upwards [hμ, hR] with x hx hr
  exact hC (x, Z x, q x) ⟨hx, mem_closedBall_zero_iff.mpr hr⟩

/-- A jointly `Cⁿ` test family with `1 ≤ n` with closed support in the separate region for
positive parameters has zero stationary pairing at parameter zero as well. -/
theorem integral_stationaryIntegrand_slice_zero_of_tsupport
    {n : ℕ∞ω} (hn : 1 ≤ n)
    {μ : Measure E} [IsFiniteMeasure μ] {K U : Set E} {R : ℝ}
    {Z : E → E} {q : E → ℝ} {f : ℝ × E → ℝ}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hf : ContDiff ℝ n f)
    (hsep : ∀ a : E → ℝ, ContDiff ℝ n a → tsupport a ⊆ U →
      (∫ x, stationaryIntegrand Z q a x ∂μ) = 0)
    (hsupp : ∀ r ∈ Ioc (0 : ℝ) 1, tsupport (fun x ↦ f (r, x)) ⊆ U) :
    (∫ x, stationaryIntegrand Z q (fun y ↦ f (0, y)) x ∂μ) = 0 := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le hn
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ioc (0 : ℝ) 1 := by
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    refine ⟨one_div_pos.mpr (zero_lt_one.trans_le hden), ?_⟩
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hden
  have hslice (t : ℝ) : ContDiff ℝ n (fun y ↦ f (t, y)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hc := continuous_stationary_family hf₁
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ closedBall (0 : E × ℝ) R)) :=
    isCompact_Icc.prod (hK.prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  have hbound (n : ℕ) :
      ∀ᵐ x ∂μ, ‖stationaryIntegrand Z q (fun y ↦ f (r n, y)) x‖ ≤ C := by
    filter_upwards [hμ, hR] with x hx hxR
    rw [stationaryIntegrand_slice hf₁]
    exact hC (r n, x, Z x, q x) ⟨⟨(hr n).1.le, (hr n).2⟩, hx, mem_closedBall_zero_iff.mpr hxR⟩
  have hlim (x : E) : Tendsto (fun n ↦ stationaryIntegrand Z q (fun y ↦ f (r n, y)) x)
      atTop (𝓝 (stationaryIntegrand Z q (fun y ↦ f (0, y)) x)) := by
    simp_rw [stationaryIntegrand_slice hf₁]
    exact (hc.continuousAt (x := (0, x, Z x, q x))).tendsto.comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds tendsto_const_nhds)
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (measurable_stationaryIntegrand hZ hq ((hslice (r n)).of_le hn)).aestronglyMeasurable)
    (integrable_const C) hbound (ae_of_all _ hlim)
  have hz (n : ℕ) := hsep _ (hslice (r n)) (hsupp _ (hr n))
  simp only [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

omit [MeasurableSpace F] [BorelSpace F] in
/-- The correction between the signed height and zero height has zero pairing
under one copy, using its separate identity in the open region. -/
theorem integral_signLift_correction_eq_zero
    {n : ℕ∞ω} (hn : 1 ≤ n)
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {R : ℝ}
    {Z : E → E} {q k : E → ℝ} {e : E → F} {g : ℝ → ℝ} {f : F × ℝ → ℝ} (σ : ℝ)
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (he : ContDiff ℝ n e) (hk : ContDiff ℝ n k) (hg : ContDiff ℝ n g)
    (hzero : ∀ t ≤ 0, g t = 0) (hf : ContDiff ℝ n f)
    (hsep : ∀ a : E → ℝ, ContDiff ℝ n a → tsupport a ⊆ {x | 0 < k x} →
      (∫ x, stationaryIntegrand Z q a x ∂μ) = 0) :
    (∫ x, stationaryIntegrand Z q (fun y ↦ f (signLift e k g σ y) - f (e y, 0)) x ∂μ) = 0 := by
  let a (p : ℝ × E) := f (e p.2, σ * g (k p.2 - p.1)) - f (e p.2, 0)
  have ha : ContDiff ℝ n a :=
    (hf.comp ((he.comp contDiff_snd).prodMk
      (contDiff_const.mul (hg.comp ((hk.comp contDiff_snd).sub contDiff_fst))))).sub
      (hf.comp ((he.comp contDiff_snd).prodMk contDiff_const))
  have hsupport (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : tsupport (fun x ↦ a (r, x)) ⊆
      {x | 0 < k x} := by
    have hclosed : IsClosed {x | r ≤ k x} := isClosed_le continuous_const hk.continuous
    refine (closure_minimal (s := Function.support (fun x ↦ a (r, x))) ?_ hclosed).trans
      (fun x hx ↦ hr.1.trans_le hx)
    intro x hx
    change r ≤ k x
    by_contra h
    exact hx (by simp [a, hzero _ (sub_nonpos.mpr (le_of_not_ge h))])
  have h := integral_stationaryIntegrand_slice_zero_of_tsupport hn hK hμ hZ hq hR ha hsep hsupport
  simpa only [a, sub_zero, signLift] using h

omit [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem integral_stationaryIntegrand_sub
    {μ : Measure E} {Z : E → E} {q f a : E → ℝ}
    (hf : ContDiff ℝ 1 f) (ha : ContDiff ℝ 1 a)
    (hfi : Integrable (stationaryIntegrand Z q f) μ)
    (hai : Integrable (stationaryIntegrand Z q a) μ) :
    (∫ x, stationaryIntegrand Z q (fun y ↦ f y - a y) x ∂μ) =
      (∫ x, stationaryIntegrand Z q f x ∂μ) - ∫ x, stationaryIntegrand Z q a x ∂μ := by
  rw [← integral_sub hfi hai]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  simp only [stationaryIntegrand, fderiv_fun_sub (hf.differentiable one_ne_zero x)
    (ha.differentiable one_ne_zero x), mul_sub]
  change fderiv ℝ f x (Z x) - fderiv ℝ a x (Z x) + (q x * f x - q x * a x) = _
  abel

/-- The two sign copies are stationary under the sum of their graph
pushforwards. The source identities are global for the sum of the pairings
and separate for tests supported in `0 < k`. Here `k` is measured from the join,
with positive sign toward the separated region. A common ambient field has
the prescribed differential and rate pullbacks along both graphs. -/
theorem integral_stationaryIntegrand_signLift_add_eq_zero [FiniteDimensional ℝ F]
    {n : ℕ∞ω} (hn : 1 ≤ n)
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {K : Set E} {R : ℝ} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {e : E → F} {k : E → ℝ} {g : ℝ → ℝ} {W : F × ℝ → F × ℝ} {Q : F × ℝ → ℝ}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R)
    (he : ContDiff ℝ n e) (hk : ContDiff ℝ n k) (hg : ContDiff ℝ n g)
    (hzero : ∀ t ≤ 0, g t = 0)
    (hW : Measurable W) (hQ : Measurable Q)
    (hpush : ∀ s : Bool, ∀ᵐ x ∂μ s,
      W (signLift e k g (if s then 1 else -1) x) =
        fderiv ℝ (signLift e k g (if s then 1 else -1)) x (Z s x) ∧
      Q (signLift e k g (if s then 1 else -1) x) = q s x)
    (hglobal : ∀ a : E → ℝ, ContDiff ℝ n a →
      (∫ x, stationaryIntegrand (Z true) (q true) a x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) a x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (a : E → ℝ), ContDiff ℝ n a → tsupport a ⊆ {x | 0 < k x} →
      (∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s) = 0)
    {f : F × ℝ → ℝ} (hf : ContDiff ℝ n f) :
    (∫ y, stationaryIntegrand W Q f y ∂(Measure.map (signLift e k g 1) (μ true) +
      Measure.map (signLift e k g (-1)) (μ false))) = 0 := by
  let L (s : Bool) := signLift e k g (if s then 1 else -1)
  let a (x : E) := f (e x, 0)
  have ha : ContDiff ℝ n a := hf.comp (he.prodMk contDiff_const)
  have hL (s : Bool) : ContDiff ℝ n (L s) := contDiff_signLift _ he hk hg
  have hf₁ : ContDiff ℝ 1 f := hf.of_le hn
  have ha₁ : ContDiff ℝ 1 a := ha.of_le hn
  have hL₁ (s : Bool) : ContDiff ℝ 1 (L s) := (hL s).of_le hn
  have hint (s : Bool) : Integrable (stationaryIntegrand W Q f) ((μ s).map (L s)) := by
    have hs := integrable_stationaryIntegrand hK (hμ s) (hZ s) (hq s) (hR s) (hf₁.comp (hL₁ s))
    apply (integrable_map_measure (measurable_stationaryIntegrand hW hQ hf₁).aestronglyMeasurable
      (hL₁ s).continuous.measurable.aemeasurable).2
    refine hs.congr ((hpush s).mono fun x hx ↦ ?_)
    exact (stationaryIntegrand_comp ((hL₁ s).differentiable one_ne_zero x)
      (hf₁.differentiable one_ne_zero (L s x)) hx.1 hx.2).symm
  have hcopy (s : Bool) : (∫ y, stationaryIntegrand W Q f y ∂(μ s).map (L s)) =
      ∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s := by
    rw [integral_stationaryIntegrand_map (hL₁ s) hf₁ hW hQ (hpush s)]
    apply sub_eq_zero.mp
    rw [← integral_stationaryIntegrand_sub (hf₁.comp (hL₁ s)) ha₁
      (integrable_stationaryIntegrand hK (hμ s) (hZ s) (hq s) (hR s) (hf₁.comp (hL₁ s)))
      (integrable_stationaryIntegrand hK (hμ s) (hZ s) (hq s) (hR s) ha₁)]
    exact integral_signLift_correction_eq_zero hn _ hK (hμ s) (hZ s) (hq s) (hR s)
      he hk hg hzero hf (hsep s)
  change (∫ y, stationaryIntegrand W Q f y ∂((μ true).map (L true) + (μ false).map (L false))) = 0
  rw [integral_add_measure (hint true) (hint false), hcopy true, hcopy false]
  exact hglobal a ha

end NLW

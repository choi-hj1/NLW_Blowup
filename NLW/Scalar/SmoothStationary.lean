module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Weighted marginals of smooth stationary transport

The flow and action identities make the time derivative of a transported test equal to
the stationary generator applied in the initial spatial variable. Compact concentration
of the measure then permits differentiation under the integral.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivative of a weighted flow test is the stationary generator applied to
its spatial slice at the initial point. The derivative data for the flow and action
are needed only at time zero. -/
theorem hasDerivAt_weighted_flow_test
    {Z : E → E} {q f : E → ℝ} {Φ : ℝ → E → E} {I : ℝ → E → ℝ}
    (hΦ_zero : ∀ x, Φ 0 x = x) (hI_zero : ∀ x, I 0 x = 0)
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hI_add : ∀ t s x, I (t + s) x = I s x + I t (Φ s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ Φ s x) (Z x) 0)
    (hq : ∀ x, HasDerivAt (fun s ↦ I s x) (q x) 0)
    {t : ℝ} {x : E}
    (htest : DifferentiableAt ℝ (fun y ↦ Real.exp (I t y) * f (Φ t y)) x) :
    HasDerivAt (fun s ↦ Real.exp (I s x) * f (Φ s x))
      (fderiv ℝ (fun y ↦ Real.exp (I t y) * f (Φ t y)) x (Z x) +
        q x * (Real.exp (I t x) * f (Φ t x))) t := by
  let g : E → ℝ := fun y ↦ Real.exp (I t y) * f (Φ t y)
  change HasDerivAt _ (fderiv ℝ g x (Z x) + q x * g x) t
  have hg : HasDerivAt (g ∘ fun s ↦ Φ s x) (fderiv ℝ g x (Z x)) 0 :=
    htest.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hZ x) (hΦ_zero x).symm
  have hshift : HasDerivAt (fun s ↦ Real.exp (I s x) * g (Φ s x))
      (q x * g x + fderiv ℝ g x (Z x)) 0 := by
    simpa only [Function.comp_def, hΦ_zero, hI_zero, Real.exp_zero, one_mul] using
      (hq x).exp.fun_mul hg
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := hshift.comp_of_eq t hsub (by simp only [sub_self])
  have htime : HasDerivAt (fun s ↦ Real.exp (I (s - t) x) * g (Φ (s - t) x))
      (fderiv ℝ g x (Z x) + q x * g x) t := by
    rw [add_comm]
    simpa only [Function.comp_def, mul_one] using hcomp
  refine htime.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change Real.exp (I s x) * f (Φ s x) =
    Real.exp (I (s - t) x) * (Real.exp (I t (Φ (s - t) x)) * f (Φ t (Φ (s - t) x)))
  rw [← mul_assoc, ← Real.exp_add, ← hI_add, ← hΦ_add, add_sub_cancel]

private theorem integrable_of_compact_concentration
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact hf.continuousOn.integrableOn_compact hK

/-- Joint continuity of an integrand and its time derivative gives differentiation
under a finite measure concentrated on a compact set. -/
private theorem hasDerivAt_integral_of_compact_concentration
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {F G : ℝ → X → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hderiv : ∀ t x, HasDerivAt (fun s ↦ F s x) (G t x) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
  have hFt (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hGt : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  have hFintegrable := integrable_of_compact_concentration hK hμ (hFt t)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (1 : ℝ)).prod hK).bddAbove_image
    hG.norm.continuousOn
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ closedBall t (1 : ℝ), ‖G s x‖ ≤ M :=
    hμ.mono fun x hx s hs ↦
      hM (mem_image_of_mem (fun p : ℝ × X ↦ ‖G p.1 p.2‖) (mk_mem_prod hs hx))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦ (hFt s).aestronglyMeasurable)
    hFintegrable hGt.aestronglyMeasurable hbound (integrable_const M)
    (Eventually.of_forall fun x s _ ↦ hderiv s x)).2

/-- The weak stationary identity for smooth tests preserves their weighted integrals
along a smooth flow with additive action, at every positive or negative time. -/
theorem integral_weighted_flow_eq_of_contDiff
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {Z : E → E} {q : E → ℝ} {Φ : ℝ → E → E} {I : ℝ → E → ℝ}
    (hZ_cont : Continuous Z) (hq_cont : Continuous q)
    (hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hI_smooth : ContDiff ℝ ∞ (Function.uncurry I))
    (hΦ_zero : ∀ x, Φ 0 x = x) (hI_zero : ∀ x, I 0 x = 0)
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hI_add : ∀ t s x, I (t + s) x = I s x + I t (Φ s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ Φ s x) (Z x) 0)
    (hq : ∀ x, HasDerivAt (fun s ↦ I s x) (q x) 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (Z x) + q x * g x ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    (∫ x, Real.exp (I t x) * f (Φ t x) ∂μ) = ∫ x, f x ∂μ := by
  let F : ℝ → E → ℝ := fun s x ↦ Real.exp (I s x) * f (Φ s x)
  let G : ℝ → E → ℝ := fun s x ↦ fderiv ℝ (F s) x (Z x) + q x * F s x
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    hI_smooth.exp.mul (hf.comp hΦ_smooth)
  have hFs (s : ℝ) : ContDiff ℝ ∞ (F s) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hparam : ContDiff ℝ ∞ (fun p : (ℝ × E) × E ↦ F p.1.1 p.2) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hspatial : Continuous (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) :=
    (ContDiff.fderiv (f := fun p : ℝ × E ↦ F p.1) hparam
      (n := 0) contDiff_snd (by simp)).continuous
  have hG : Continuous (Function.uncurry G) :=
    (hspatial.clm_apply (hZ_cont.comp continuous_snd)).add
      ((hq_cont.comp continuous_snd).mul hF.continuous)
  have hdiff (s : ℝ) : HasDerivAt (fun u ↦ ∫ x, F u x ∂μ) 0 s := by
    rw [← hstationary (F s) (hFs s)]
    exact hasDerivAt_integral_of_compact_concentration hK hμ hF.continuous hG
      (fun u x ↦ hasDerivAt_weighted_flow_test hΦ_zero hI_zero hΦ_add hI_add hZ hq
        ((hFs u).differentiable (by simp) x)) s
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t 0
  simpa only [F, hI_zero, hΦ_zero, Real.exp_zero, one_mul] using heq

private theorem dist_weighted_integrals_le
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {w f g : X → ℝ} (hw : Continuous w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (∫ x, w x * f x ∂μ) (∫ x, w x * g x ∂μ) ≤ ε * ∫ x, w x ∂μ := by
  have hleft : Integrable (fun x ↦ w x * f x) μ :=
    integrable_of_compact_concentration hK hμ (hw.mul hf)
  have hright : Integrable (fun x ↦ w x * g x) μ :=
    integrable_of_compact_concentration hK hμ (hw.mul hg)
  have hweight := (integrable_of_compact_concentration hK hμ hw).const_mul ε
  rw [dist_eq_norm, ← integral_sub hleft hright, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hweight (Eventually.of_forall fun x ↦ ?_)
  change ‖w x * f x - w x * g x‖ ≤ ε * w x
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw_nonneg x), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hε x) (hw_nonneg x)

/-- The weak stationary identity tested against smooth functions preserves the weighted
marginal against every continuous real-valued test on the ambient space. -/
theorem integral_weighted_flow_eq
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {Z : E → E} {q : E → ℝ} {Φ : ℝ → E → E} {I : ℝ → E → ℝ}
    (hZ_cont : Continuous Z) (hq_cont : Continuous q)
    (hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hI_smooth : ContDiff ℝ ∞ (Function.uncurry I))
    (hΦ_zero : ∀ x, Φ 0 x = x) (hI_zero : ∀ x, I 0 x = 0)
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hI_add : ∀ t s x, I (t + s) x = I s x + I t (Φ s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ Φ s x) (Z x) 0)
    (hq : ∀ x, HasDerivAt (fun s ↦ I s x) (q x) 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (Z x) + q x * g x ∂μ) = 0)
    {f : E → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ x, Real.exp (I t x) * f (Φ t x) ∂μ) = ∫ x, f x ∂μ := by
  let w : E → ℝ := fun x ↦ Real.exp (I t x)
  have hw : Continuous w := (hI_smooth.continuous.comp
    (continuous_const.prodMk continuous_id)).rexp
  have hw_nonneg (x : E) : 0 ≤ w x := Real.exp_nonneg _
  have hΦt : Continuous (Φ t) :=
    hΦ_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  let A := (∫ x, w x ∂μ) + μ.real univ
  have hA : 0 ≤ A := add_nonneg (integral_nonneg hw_nonneg) measureReal_nonneg
  apply eq_of_forall_dist_le
  intro δ hδ
  let ε := δ / (A + 1)
  have hden : 0 < A + 1 := add_pos_of_nonneg_of_pos hA zero_lt_one
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨g, hg, happrox, _⟩ :=
    hf.exists_contDiff_approx ⊤ (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  have heq := integral_weighted_flow_eq_of_contDiff hK hμ hZ_cont hq_cont hΦ_smooth hI_smooth
    hΦ_zero hI_zero hΦ_add hI_add hZ hq hstationary hg t
  have hweighted := dist_weighted_integrals_le hK hμ hw hw_nonneg
    (hf.comp hΦt) (hg.continuous.comp hΦt)
    (fun x ↦ (dist_comm _ _).trans_le (happrox (Φ t x)).le)
  have hunweighted := dist_weighted_integrals_le hK hμ
    (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) hg.continuous hf
    (fun x ↦ (happrox x).le)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hunweighted
  change dist (∫ x, w x * f (Φ t x) ∂μ) (∫ x, f x ∂μ) ≤ δ
  calc
    _ ≤ dist (∫ x, w x * f (Φ t x) ∂μ) (∫ x, w x * g (Φ t x) ∂μ) +
        dist (∫ x, w x * g (Φ t x) ∂μ) (∫ x, f x ∂μ) := dist_triangle _ _ _
    _ ≤ ε * (∫ x, w x ∂μ) + ε * μ.real univ := by
      refine add_le_add hweighted ?_
      change dist (∫ x, Real.exp (I t x) * g (Φ t x) ∂μ) (∫ x, f x ∂μ) ≤ _
      rw [heq]
      exact hunweighted
    _ = ε * A := (mul_add _ _ _).symm
    _ ≤ ε * (A + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    _ = δ := div_mul_cancel₀ δ hden.ne'

end NLW

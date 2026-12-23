module

public import NLW.Scalar.ControlIntervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-! # Recovery of a common scalar control

A continuous inverse on the affine image graph recovers the same measurable control
in the state and action equations. A single nonzero frequency in the lifted time
torus supplies such an inverse.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Lipschitz state–action path satisfying the affine image inclusion has a measurable
control in the original filled interval almost everywhere. This control gives both
derivatives and integrates to the action increment on every oriented interval. -/
theorem exists_measurable_common_control [FiniteDimensional ℝ E]
    {S : Set (E × ℝ)} {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {x : ℝ → E} {I : ℝ → ℝ} {K : ℝ≥0}
    (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2))
    (hlip : LipschitzWith K (fun t ↦ (x t, I t)))
    (hincl : ∀ᵐ t ∂volume,
      (x t, deriv (fun s ↦ (x s, I s)) t) ∈ controlIntervalImageGraph S A)
    {B : E × (E × ℝ) → ℝ} (hB : ContinuousOn B (controlIntervalImageGraph S A))
    (hleft : ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v) :
    ∃ v : ℝ → ℝ, Measurable v ∧ Measurable (fun t ↦ (A (x t) (v t)).2) ∧
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (x t) ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) ∧
      ∀ a b, IntervalIntegrable (fun t ↦ (A (x t) (v t)).2) volume a b ∧
        I b - I a = ∫ t in a..b, (A (x t) (v t)).2 := by
  classical
  borelize E
  let p : ℝ → E × ℝ := fun t ↦ (x t, I t)
  let z : ℝ → E × (E × ℝ) := fun t ↦ (x t, deriv p t)
  have hx : Continuous x := continuous_fst.comp hlip.continuous
  have hz : Measurable z := hx.measurable.prodMk (measurable_deriv p)
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hincl)
  have hgood (t : ↑(Nᶜ : Set ℝ)) : z t ∈ controlIntervalImageGraph S A :=
    Classical.not_not.mp (fun hb ↦ t.property (hNsub hb))
  let v : ℝ → ℝ := Nᶜ.piecewise (B ∘ z) (fun _ ↦ 0)
  have hBz : Measurable (Nᶜ.domRestrict (B ∘ z)) :=
    hB.domRestrict.measurable.comp ((hz.comp measurable_subtypeVal).subtype_mk (h := hgood))
  have hv : Measurable v := by
    apply measurable_of_restrict_of_restrict_compl hNmeas.compl
    · simpa only [v, domRestrict_piecewise] using hBz
    · simp only [v, domRestrict_piecewise_compl]
      exact measurable_const
  have hv_eq : ∀ᵐ t ∂volume, v t = B (z t) := by
    have hN : Nᶜ ∈ ae (volume : Measure ℝ) :=
      mem_ae_iff.mpr (by simpa only [compl_compl] using hNnull)
    filter_upwards [hN] with t ht
    exact piecewise_eq_of_mem Nᶜ (B ∘ z) (fun _ ↦ 0) ht
  have hreal : ∀ᵐ t ∂volume, v t ∈ controlInterval S (x t) ∧ A (x t) (v t) = deriv p t := by
    filter_upwards [hincl, hv_eq] with t ht hvt
    change deriv p t ∈ {w | (x t, w) ∈ controlIntervalImageGraph S A} at ht
    rw [controlIntervalImageGraph_fiber] at ht
    obtain ⟨u, hu, hAu⟩ := ht
    change v t = B (x t, deriv p t) at hvt
    rw [← hAu, hleft _ _ hu] at hvt
    rw [hvt]
    exact ⟨hu, hAu⟩
  have hdiff : ∀ᵐ t ∂volume, v t ∈ controlInterval S (x t) ∧
      HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t := by
    filter_upwards [hlip.ae_differentiableAt_real, hreal] with t ht ⟨hmem, heq⟩
    have hp : HasDerivAt p (A (x t) (v t)) t := heq.symm ▸ ht.hasDerivAt
    exact ⟨hmem,
      (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hp,
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hp⟩
  have hrate : deriv I =ᵐ[volume] fun t ↦ (A (x t) (v t)).2 := by
    filter_upwards [hdiff] with t ht
    exact ht.2.2.deriv
  refine ⟨v, hv, (hA.measurable.comp (hx.measurable.prodMk hv)).snd, hdiff, ?_⟩
  intro a b
  have hI : LipschitzWith K I := by
    simpa only [Function.comp_def, one_mul] using (LipschitzWith.prod_snd.comp hlip)
  have hac := hI.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  exact ⟨hac.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae hrate),
    hac.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae hrate))⟩

/-- One circle coordinate with nonzero frequency recovers the scalar control from its
velocity. The two continuous projections are the selected sine–cosine state coordinates
and their velocity components. The circle identity is needed only at admissible states. -/
theorem exists_continuous_control_inverse_of_circle
    {S : Set (E × ℝ)} {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {Ω : ℝ} (hΩ : Ω ≠ 0)
    {phase velocity : E → ℝ × ℝ} (hphase : Continuous phase) (hvelocity : Continuous velocity)
    (hcircle : ∀ x v, v ∈ controlInterval S x → (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x v, v ∈ controlInterval S x →
      velocity (A x v).1 = (-Ω * v * (phase x).2, Ω * v * (phase x).1)) :
    ∃ B : E × (E × ℝ) → ℝ, Continuous B ∧
      ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v := by
  let B : E × (E × ℝ) → ℝ := fun z ↦
    ((phase z.1).1 * (velocity z.2.1).2 - (phase z.1).2 * (velocity z.2.1).1) / Ω
  have hp : Continuous (fun z : E × (E × ℝ) ↦ phase z.1) := hphase.comp continuous_fst
  have hw : Continuous (fun z : E × (E × ℝ) ↦ velocity z.2.1) :=
    hvelocity.comp continuous_snd.fst
  refine ⟨B, ((hp.fst.mul hw.snd).sub (hp.snd.mul hw.fst)).div_const Ω, ?_⟩
  intro x v hv
  change ((phase x).1 * (velocity (A x v).1).2 -
    (phase x).2 * (velocity (A x v).1).1) / Ω = v
  rw [hcomponent x v hv, div_eq_iff hΩ]
  change (phase x).1 * (Ω * v * (phase x).1) -
    (phase x).2 * (-Ω * v * (phase x).2) = v * Ω
  calc
    _ = (v * Ω) * ((phase x).1 ^ 2 + (phase x).2 ^ 2) := by ring
    _ = v * Ω := by rw [hcircle x v hv, mul_one]

/-- Lifted sine and cosine coordinates supply a continuous inverse from any single
nonzero frequency, using the two velocity components at that frequency. The angle can
be given pointwise on admissible states. -/
theorem exists_continuous_control_inverse_of_sin_cos
    {S : Set (E × ℝ)} {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {Ω : ℝ} (hΩ : Ω ≠ 0)
    {phase velocity : E → ℝ × ℝ} (hphase : Continuous phase) (hvelocity : Continuous velocity)
    (hcomponent : ∀ x v, v ∈ controlInterval S x → ∃ θ : ℝ,
      phase x = (Real.sin θ, Real.cos θ) ∧
        velocity (A x v).1 = (-Ω * v * Real.cos θ, Ω * v * Real.sin θ)) :
    ∃ B : E × (E × ℝ) → ℝ, Continuous B ∧
      ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v := by
  apply exists_continuous_control_inverse_of_circle hΩ hphase hvelocity
  · intro x v hv
    obtain ⟨θ, hθ, _⟩ := hcomponent x v hv
    rw [hθ]
    exact Real.sin_sq_add_cos_sq θ
  · intro x v hv
    obtain ⟨θ, hθ, hw⟩ := hcomponent x v hv
    rw [hθ]
    exact hw

end NLW

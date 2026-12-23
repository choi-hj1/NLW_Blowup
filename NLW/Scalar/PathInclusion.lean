module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Closure of derivative inequalities and differential inclusions along curves

Integrate a local scalar derivative bound on an interval with fixed endpoints, pass to the
limit in the endpoint values and in the integrated errors, and then take a right derivative.
Hahn–Banach separation turns the resulting scalar bounds into a velocity constraint.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-dimensional absolutely continuous curve is differentiable almost everywhere on
its interval. -/
theorem ae_differentiableAt_on_interval_of_absolutelyContinuous [FiniteDimensional ℝ E]
    {x : ℝ → E} {a b : ℝ} (hx : AbsolutelyContinuousOnInterval x a b) :
    ∀ᵐ s ∂volume, s ∈ uIcc a b → DifferentiableAt ℝ x s := by
  let B := (Module.finBasis ℝ E).equivFunL
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ s ∂volume, s ∈ uIcc a b → DifferentiableAt ℝ (fun u ↦ B (x u) i) s := by
    let L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp B.toContinuousLinearMap
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval hx).ae_differentiableAt
  filter_upwards [ae_all_iff.2 hcoord] with s hs hab
  exact B.comp_differentiableAt_iff.mp (differentiableAt_pi.2 fun i ↦ hs i hab)

/-- A finite-dimensional curve that is absolutely continuous on every bounded interval is
differentiable almost everywhere on the real line. -/
theorem ae_differentiableAt_of_absolutelyContinuousOnIntervals [FiniteDimensional ℝ E]
    {x : ℝ → E} (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b) :
    ∀ᵐ s ∂volume, DifferentiableAt ℝ x s := by
  have hinterval (n : ℕ) :=
    ae_differentiableAt_on_interval_of_absolutelyContinuous (hx (-(n : ℝ)) (n : ℝ))
  filter_upwards [ae_all_iff.2 hinterval] with s hs
  obtain ⟨n, hn⟩ := exists_nat_gt |s|
  have hmem : s ∈ Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn.le
  exact hs n (Icc_subset_uIcc hmem)

/-- A local almost-everywhere upper bound on a scalar projection of the approximating
velocities passes to the derivative of the limit curve at a differentiability point.
The errors are interval integrable and their integrals tend to zero on each fixed interval. -/
theorem apply_le_of_tendstoLocallyUniformly_deriv_le [FiniteDimensional ℝ E]
    {xj : ℕ → ℝ → E} {x : ℝ → E} {e : ℕ → ℝ → ℝ}
    {t : ℝ} {v : E} {c : ℝ} (L : E →L[ℝ] ℝ)
    (hxj : ∀ j a b, AbsolutelyContinuousOnInterval (xj j) a b)
    (hconv : TendstoLocallyUniformly xj x atTop)
    (he : ∀ j a b, IntervalIntegrable (e j) volume a b)
    (he0 : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, e j s) atTop (𝓝 0))
    (hderiv : HasDerivAt x v t)
    (hlocal : ∀ ε > 0, ∃ r > 0, ∀ᶠ j in atTop,
      ∀ᵐ s ∂volume.restrict (Ioo (t - r) (t + r)),
        L (deriv (xj j) s) ≤ c + ε + e j s) :
    L v ≤ c := by
  suffices hε : ∀ ε > 0, L v ≤ c + ε by
    by_contra! hlt
    have h := hε ((L v - c) / 2) (by linarith)
    linarith
  intro ε hε
  obtain ⟨r, hr, hbound⟩ := hlocal ε hε
  have hval (s : ℝ) : Tendsto (fun j ↦ L (xj j s)) atTop (𝓝 (L (x s))) :=
    L.continuous.continuousAt.tendsto.comp
      (hconv.tendstoLocallyUniformlyOn (s := univ).tendsto_at (mem_univ s))
  have hincrement (b : ℝ) (hb : b ∈ Ioo t (t + r)) :
      L (x b) - L (x t) ≤ (b - t) * (c + ε) := by
    have hsub : Icc t b ⊆ Ioo (t - r) (t + r) :=
      fun _ hs ↦ ⟨(sub_lt_self t hr).trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hlim : Tendsto (fun j ↦ (b - t) * (c + ε) + ∫ s in t..b, e j s)
        atTop (𝓝 ((b - t) * (c + ε))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (he0 t b hb.1)
    refine le_of_tendsto_of_tendsto ((hval b).sub (hval t)) hlim ?_
    filter_upwards [hbound] with j hj
    have hAC := L.lipschitzWith.comp_absolutelyContinuousOnInterval (hxj j t b)
    have hproj : ∀ᵐ s ∂volume.restrict (Icc t b),
        deriv (L ∘ xj j) s ≤ c + ε + e j s := by
      have hd := ae_differentiableAt_of_absolutelyContinuousOnIntervals (hxj j)
      filter_upwards [ae_restrict_of_ae hd, hj.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))] with s hs hle
      rw [(L.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv]
      exact hle
    have hi := intervalIntegral.integral_mono_ae_restrict hb.1.le
      hAC.intervalIntegrable_deriv (intervalIntegrable_const.add (he j t b)) hproj
    rw [hAC.integral_deriv_eq_sub,
      intervalIntegral.integral_add intervalIntegrable_const (he j t b),
      intervalIntegral.integral_const, smul_eq_mul] at hi
    exact hi
  have hlim : Tendsto (slope (L ∘ x) t) (𝓝[>] t) (𝓝 (L v)) :=
    (L.hasFDerivAt.comp_hasDerivAt t hderiv).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hr)] with b hb
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hb.1), mul_comm (c + ε)]
  exact hincrement b hb

/-- At a differentiability point, local projected bounds for all half-spaces containing a
closed convex velocity set imply membership of the limiting velocity in that set. -/
theorem deriv_mem_of_tendstoLocallyUniformly [FiniteDimensional ℝ E]
    {xj : ℕ → ℝ → E} {x : ℝ → E} {e : ℕ → ℝ → ℝ} {F : Set E}
    {t : ℝ} {v : E}
    (hxj : ∀ j a b, AbsolutelyContinuousOnInterval (xj j) a b)
    (hconv : TendstoLocallyUniformly xj x atTop)
    (he : ∀ j a b, IntervalIntegrable (e j) volume a b)
    (he0 : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, e j s) atTop (𝓝 0))
    (hderiv : HasDerivAt x v t) (hclosed : IsClosed F) (hconvex : Convex ℝ F)
    (hlocal : ∀ (L : E →L[ℝ] ℝ) (c : ℝ), (∀ w ∈ F, L w ≤ c) →
      ∀ ε > 0, ∃ r > 0, ∀ᶠ j in atTop,
        ∀ᵐ s ∂volume.restrict (Ioo (t - r) (t + r)),
          L (deriv (xj j) s) ≤ c + ε + e j s) :
    v ∈ F := by
  by_contra hmem
  obtain ⟨L, c, hF, hv⟩ := geometric_hahn_banach_closed_point hconvex hclosed hmem
  exact hv.not_ge
    (apply_le_of_tendstoLocallyUniformly_deriv_le L hxj hconv he he0 hderiv
      (hlocal L c fun w hw ↦ (hF w hw).le))

/-- A locally uniform limit that is absolutely continuous on bounded intervals satisfies the
closed convex velocity constraint almost everywhere, when the local projected bounds hold
for every containing half-space at almost every base time. -/
theorem ae_deriv_mem_of_tendstoLocallyUniformly [FiniteDimensional ℝ E]
    {xj : ℕ → ℝ → E} {x : ℝ → E} {e : ℕ → ℝ → ℝ} {F : ℝ → Set E}
    (hxj : ∀ j a b, AbsolutelyContinuousOnInterval (xj j) a b)
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hconv : TendstoLocallyUniformly xj x atTop)
    (he : ∀ j a b, IntervalIntegrable (e j) volume a b)
    (he0 : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, e j s) atTop (𝓝 0))
    (hclosed : ∀ t, IsClosed (F t)) (hconvex : ∀ t, Convex ℝ (F t))
    (hlocal : ∀ᵐ t ∂volume, ∀ (L : E →L[ℝ] ℝ) (c : ℝ),
      (∀ w ∈ F t, L w ≤ c) → ∀ ε > 0, ∃ r > 0, ∀ᶠ j in atTop,
        ∀ᵐ s ∂volume.restrict (Ioo (t - r) (t + r)),
          L (deriv (xj j) s) ≤ c + ε + e j s) :
    ∀ᵐ t ∂volume, deriv x t ∈ F t := by
  filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnIntervals hx, hlocal]
    with t ht hd
  exact deriv_mem_of_tendstoLocallyUniformly hxj hconv he he0 ht.hasDerivAt
    (hclosed t) (hconvex t) hd

/-- With a common Lipschitz bound on the approximating curves, the limit inherits that bound,
so the almost-everywhere velocity inclusion follows from the projected bounds alone. -/
theorem ae_deriv_mem_of_tendstoLocallyUniformly_of_lipschitzWith [FiniteDimensional ℝ E]
    {xj : ℕ → ℝ → E} {x : ℝ → E} {e : ℕ → ℝ → ℝ} {F : ℝ → Set E} {K : ℝ≥0}
    (hlip : ∀ j, LipschitzWith K (xj j))
    (hconv : TendstoLocallyUniformly xj x atTop)
    (he : ∀ j a b, IntervalIntegrable (e j) volume a b)
    (he0 : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, e j s) atTop (𝓝 0))
    (hclosed : ∀ t, IsClosed (F t)) (hconvex : ∀ t, Convex ℝ (F t))
    (hlocal : ∀ᵐ t ∂volume, ∀ (L : E →L[ℝ] ℝ) (c : ℝ),
      (∀ w ∈ F t, L w ≤ c) → ∀ ε > 0, ∃ r > 0, ∀ᶠ j in atTop,
        ∀ᵐ s ∂volume.restrict (Ioo (t - r) (t + r)),
          L (deriv (xj j) s) ≤ c + ε + e j s) :
    ∀ᵐ t ∂volume, deriv x t ∈ F t := by
  have hval (s : ℝ) : Tendsto (fun j ↦ xj j s) atTop (𝓝 (x s)) :=
    hconv.tendstoLocallyUniformlyOn (s := univ).tendsto_at (mem_univ s)
  have hx : LipschitzWith K x :=
    LipschitzWith.of_dist_le_mul fun a b ↦
      le_of_tendsto' ((hval a).dist (hval b)) fun j ↦ (hlip j).dist_le_mul a b
  exact ae_deriv_mem_of_tendstoLocallyUniformly
    (fun j _ _ ↦ (hlip j).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun _ _ ↦ hx.lipschitzOnWith.absolutelyContinuousOnInterval)
    hconv he he0 hclosed hconvex hlocal

end NLW

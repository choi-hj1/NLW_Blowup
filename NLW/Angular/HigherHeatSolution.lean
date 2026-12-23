module

public import NLW.Angular.HigherPatching
public import NLW.Angular.HeatRegularity
public import NLW.Angular.InverseInterchange
public import NLW.Angular.ProjectionLaplacian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The higher inward spherical heat solution

The unadjusted heat inverse evolves the tapered higher-order source. The two
real components encode the complex joint coefficient used by the profile algebra.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The existing real spherical heat inverse applied to both components of
a complex source. -/
@[expose] noncomputable def complexAngularHeatInverse (J b a : ℝ)
    (f : ℝ → Space → ℂ) (t : ℝ) (y : UnitSphere) : ℂ :=
  Complex.equivRealProdCLM.symm
    (angularHeatInverse (1 / (2 * J)) b a (fun u x ↦ (f u x).re) t y,
      angularHeatInverse (1 / (2 * J)) b a (fun u x ↦ (f u x).im) t y)

/-- The round Laplacian on a complex function, acting on each real component. -/
@[expose] noncomputable def complexSphereLaplacian (v : UnitSphere → ℂ) (y : UnitSphere) : ℂ :=
  Complex.equivRealProdCLM.symm
    (sphereLaplacian (fun z ↦ (v z).re) y, sphereLaplacian (fun z ↦ (v z).im) y)

private theorem complex_angular_heat_inverse_spec {J b a c : ℝ} {f : ℝ → Space → ℂ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hre : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).re))
    (him : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).im)) :
    let U := complexAngularHeatInverse J b a f
    (∀ t ≥ a, ∀ y : UnitSphere, HasDerivWithinAt (fun u ↦ U u y)
      (f t y + ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (U t) y) (Ici a) t) ∧
    ∃ G : ℝ × Space → ℂ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y := by
  dsimp only
  have hfr : ContDiff ℝ ∞ (uncurry fun t x ↦ (f t x).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ ∞ (uncurry fun t x ↦ (f t x).im) := Complex.imCLM.contDiff.comp hf
  have hr := (angularHeatInverse_spec_of_scaledSphereSourceDecay hfr hJ ha hb hc hcb hre).1
  have hi := (angularHeatInverse_spec_of_scaledSphereSourceDecay hfi hJ ha hb hc hcb him).1
  refine ⟨?_, ?_⟩
  · intro t ht y
    have hd := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt t (HasDerivWithinAt.prodMk (hr t ht y) (hi t ht y))
    change HasDerivWithinAt (fun u ↦ complexAngularHeatInverse J b a f u y) _ (Ici a) t at hd
    convert hd using 1
    apply Complex.ext
    · simp only [complexSphereLaplacian, complexAngularHeatInverse,
        Complex.equivRealProdCLM_symm_apply_re, Complex.add_re, Complex.smul_re, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
    · simp only [complexSphereLaplacian, complexAngularHeatInverse,
        Complex.equivRealProdCLM_symm_apply_im, Complex.add_im, Complex.smul_im, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  · obtain ⟨Gr, hGr, hr⟩ :=
      exists_contDiffOn_angularHeatInverse_joint_extension hfr hJ ha hb hc hcb hre
    obtain ⟨Gi, hGi, hi⟩ :=
      exists_contDiffOn_angularHeatInverse_joint_extension hfi hJ ha hb hc hcb him
    refine ⟨fun z ↦ Complex.equivRealProdCLM.symm (Gr z, Gi z),
      Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hGr.prodMk hGi), ?_⟩
    intro t ht y
    simp only [complexAngularHeatInverse, hr t ht y, hi t ht y]

private theorem angular_heat_inverse_integral_value {J b a c t : ℝ} {f : ℝ → Space → ℝ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f)) (hdec : HasScaledSphereSourceDecay J a c f)
    (ht : a ≤ t) (y : UnitSphere) :
    angularHeatInverse (1 / (2 * J)) b a f t y =
      (∫ u in Ioc a t, angularHeatForward (1 / (2 * J)) b t f y u) -
        ∫ u in Ioi t, angularHeatBackward (1 / (2 * J)) b t f y u := by
  obtain ⟨A, hA, hbound⟩ := hdec.exists_heatSourceDecay hf hJ ha hc hcb []
  exact (angularHeatInverse_eq_integrals hf.continuous
    (fun u ↦ hf.comp (contDiff_const.prodMk contDiff_id)) hA ha hb ht
    (fun u hu z ↦ (hbound u hu z).1) (fun u hu z ↦ (hbound u hu z).2) y).2.2

/-- At the base time the forward contribution vanishes. Each component of
the initial value is the negative backward tail for that component of the source. -/
theorem complex_angular_heat_inverse_initial_value {J b a c : ℝ} {f : ℝ → Space → ℂ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hre : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).re))
    (him : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).im)) (y : UnitSphere) :
    complexAngularHeatInverse J b a f a y =
      Complex.equivRealProdCLM.symm
        (-(∫ u in Ioi a,
          angularHeatBackward (1 / (2 * J)) b a (fun t x ↦ (f t x).re) y u),
         -(∫ u in Ioi a,
          angularHeatBackward (1 / (2 * J)) b a (fun t x ↦ (f t x).im) y u)) := by
  rw [complexAngularHeatInverse,
    angular_heat_inverse_integral_value hJ ha hb hc hcb (f := fun t x ↦ (f t x).re) (Complex.reCLM.contDiff.comp hf) hre le_rfl y,
    angular_heat_inverse_integral_value hJ ha hb hc hcb (f := fun t x ↦ (f t x).im) (Complex.imCLM.contDiff.comp hf) him le_rfl y]
  simp only [Ioc_self, setIntegral_empty, zero_sub]

/-- At time one the solution is the forward contribution from the base time
minus the backward tail from one, in each component. -/
theorem complex_angular_heat_inverse_value_one {J b a c : ℝ} {f : ℝ → Space → ℂ}
    (hJ : 0 < J) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hre : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).re))
    (him : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).im)) (y : UnitSphere) :
    complexAngularHeatInverse J b a f 1 y =
      Complex.equivRealProdCLM.symm
        ((∫ u in Ioc a 1,
          angularHeatForward (1 / (2 * J)) b 1 (fun t x ↦ (f t x).re) y u) -
            ∫ u in Ioi (1 : ℝ),
              angularHeatBackward (1 / (2 * J)) b 1 (fun t x ↦ (f t x).re) y u,
         (∫ u in Ioc a 1,
          angularHeatForward (1 / (2 * J)) b 1 (fun t x ↦ (f t x).im) y u) -
            ∫ u in Ioi (1 : ℝ),
              angularHeatBackward (1 / (2 * J)) b 1 (fun t x ↦ (f t x).im) y u) := by
  rw [complexAngularHeatInverse,
    angular_heat_inverse_integral_value hJ ha hb hc hcb (f := fun t x ↦ (f t x).re) (Complex.reCLM.contDiff.comp hf) hre ha₁ y,
    angular_heat_inverse_integral_value hJ ha hb hc hcb (f := fun t x ↦ (f t x).im) (Complex.imCLM.contDiff.comp hf) him ha₁ y]

private theorem tendsto_angular_heat_inverse_zero {J b a c : ℝ} {f : ℝ → Space → ℝ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f)) (hdec : HasScaledSphereSourceDecay J a c f)
    (y : UnitSphere) :
    Tendsto (fun t ↦ angularHeatInverse (1 / (2 * J)) b a f t y) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exists_abs_scaledSphereWord_heat_solution_le 1
  obtain ⟨M, _, hM⟩ := hdec [] 3
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  have hdecay : Tendsto (fun t : ℝ ↦ (1 + t / b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      ((tendsto_div_const_atTop_of_pos (zero_lt_one.trans_le hb)).2 tendsto_id))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa only [mul_zero] using hdecay.const_mul (K * c * M))
  filter_upwards [eventually_ge_atTop a] with t ht
  simpa only [scaledSphereWord, pow_one, Function.comp_apply] using hK hf hJ ha hb hc hcb hdec ht [] hM y

/-- The unadjusted inverse tends to zero at the forward end of the time
half-line for both components of a rapidly decaying source. -/
theorem tendsto_complex_angular_heat_inverse_zero {J b a c : ℝ} {f : ℝ → Space → ℂ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hre : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).re))
    (him : HasScaledSphereSourceDecay J a c (fun t x ↦ (f t x).im)) (y : UnitSphere) :
    Tendsto (fun t ↦ complexAngularHeatInverse J b a f t y) atTop (𝓝 0) := by
  have hr := tendsto_angular_heat_inverse_zero hJ ha hb hc hcb
    (f := fun t x ↦ (f t x).re) (Complex.reCLM.contDiff.comp hf) hre y
  have hi := tendsto_angular_heat_inverse_zero hJ ha hb hc hcb
    (f := fun t x ↦ (f t x).im) (Complex.imCLM.contDiff.comp hf) him y
  simpa only [complexAngularHeatInverse, Prod.mk_zero_zero, map_zero, Function.comp_def] using
    (Complex.equivRealProdCLM.symm.continuous.tendsto (0 : ℝ × ℝ)).comp (hr.prodMk_nhds hi)

/-- The actual patched source for projection charts with the radial chord tapers
and the chart restrictions of the previous global slow coefficients. -/
@[expose] noncomputable def inwardPacketHeatSource {ι : Type*} [Fintype ι]
    {a J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) (t : Ici a) (y : UnitSphere) : ℂ :=
  globalInwardHeatSource P d Λ c ℓ (fun j (w : ℝ × UnitSphere) ↦ H j (w.1, w.2)) F
    (fun k j ↦ inwardChartSlowPotential (p k) J hB hBC (H j))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
    (fun k x ↦ frameProjection (p k) (J • (x : Space)))
    (fun k ↦ inwardPacketTaper (p k) hr hrR) i t y

private theorem sphere_angular_derivative_eqOn {U V : UnitSphere → ℝ} {O : Set UnitSphere}
    (hO : IsOpen O) (hUV : EqOn U V O) (i j : Fin 3) :
    EqOn (sphereAngularDerivative i j U) (sphereAngularDerivative i j V) O := by
  intro y hy
  by_cases hij : i = j
  · simp only [sphereAngularDerivative, hij, ne_eq, not_true_eq_false, dite_false]
  · have hneigh : (fun s ↦ sphereMap (rotPlane i j hij s) y) ⁻¹' O ∈ 𝓝 (0 : ℝ) := by
      have hcont : Continuous (fun s ↦ sphereMap (rotPlane i j hij s) y) :=
        ((continuous_rot_plane i j hij).comp (continuous_id.prodMk continuous_const)).subtype_mk _
      apply (hO.preimage hcont).mem_nhds
      change sphereMap (rotPlane i j hij 0) y ∈ O
      rwa [show sphereMap (rotPlane i j hij 0) y = y from
        Subtype.ext (rot_plane_zero_apply i j hij (y : Space))]
    have heq : (fun s ↦ U (sphereMap (rotPlane i j hij s) y)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ V (sphereMap (rotPlane i j hij s) y)) :=
      eventually_of_mem hneigh fun _ hs ↦ hUV hs
    rw [sphereAngularDerivative, sphereAngularDerivative, dite_eq_left hij, dite_eq_left hij]
    exact heq.deriv_eq

private theorem sphere_laplacian_eqOn {U V : UnitSphere → ℝ} {O : Set UnitSphere}
    (hO : IsOpen O) (hUV : EqOn U V O) : EqOn (sphereLaplacian U) (sphereLaplacian V) O := by
  intro y hy
  simp only [sphereLaplacian,
    sphere_angular_derivative_eqOn hO (sphere_angular_derivative_eqOn hO hUV _ _) _ _ hy]

/-- In the physical projection coordinates the round Laplacian divided by
the squared sphere radius is the flat Laplacian minus the radial Hessian and
first-derivative corrections divided by that squared radius. The chart
function is the actual pullback, and the formula holds at every point whose
physical chord to the center is shorter than the radius. -/
theorem inv_sq_mul_sphere_laplacian_eq_frame_chart {u : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) :
    let z := frameProjection p (J • (y : Space))
    let v := fun w ↦ u (J⁻¹ • frameChart p J w)
    (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ u (x : Space)) y =
      iteratedFDeriv ℝ 2 v z ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 v z ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 v z ![z, z] + 2 * fderiv ℝ v z z) := by
  intro z v
  let B := (J * dist y p + J) / 2
  let C := (B + J) / 2
  have hyB : J * dist y p < B := by dsimp only [B]; linarith
  have hB : 0 < B := (mul_nonneg hJ.le dist_nonneg).trans_lt hyB
  have hBC : B < C := by dsimp only [B, C]; linarith
  have hCJ : C < J := by dsimp only [B, C]; linarith
  let V := fun w : ℝ × ℝ ↦
    (inwardChartSlowPotential p J hB hBC (fun q ↦ (u q.2 : ℂ)) (0, w)).re
  have hU : ContDiffOn ℝ ∞ (fun q : ℝ × Space ↦ (u q.2 : ℂ))
      (Ici (0 : ℝ) ×ˢ (univ : Set Space)) :=
    (Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_snd)).contDiffOn
  have hV : ContDiff ℝ ∞ V :=
    Complex.reCLM.contDiff.comp
      ((contDiffOn_inwardChartSlowPotential p hB hBC hCJ hU).comp_contDiff
        (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨le_rfl, mem_univ _⟩))
  let O := {x : UnitSphere | J * dist x p < B}
  have hO : IsOpen O := isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
    continuous_const
  have hUV : EqOn (fun x : UnitSphere ↦ u (x : Space))
      (fun x : UnitSphere ↦ V (frameProjection p (J • (x : Space)))) O := by
    intro x hx
    exact (congrArg Complex.re (inward_chart_slow_potential_eq p x hJ hB hBC hCJ
      (fun q ↦ (u q.2 : ℂ)) 0 (show J * dist x p < B from hx).le)).symm
  have hcomp : ContDiff ℝ ∞ (fun x : Space ↦ V (frameProjection p (J • x))) :=
    hV.comp ((contDiff_frameProjection p).comp (contDiff_id.const_smul J))
  have hdist : dist (sphereDilation hJ y) (sphereDilation hJ p) = J * dist y p :=
    dist_sphereDilation hJ y p
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y) (hdist ▸ hy)
  have hlift : frameChart p J z = J • (y : Space) := frameChart_frameProjection hhem
  have hnorm := frameChart_planarNorm_le_chord p J z
  rw [hlift, ← dist_eq_norm] at hnorm
  have hzB : frameChartPlanarNorm z < B := hnorm.trans_lt (hdist ▸ hyB)
  have hplane : Continuous (fun w : ℝ × ℝ ↦ (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2))) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    exact e.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  have hnear : V =ᶠ[𝓝 z] v := by
    filter_upwards [(isOpen_lt hplane.norm continuous_const).mem_nhds hzB] with w hw
    have hbump : inwardPlanarBump hB hBC !₂[w.1, w.2] = 1 :=
      (inwardPlanarBump hB hBC).one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]
        exact le_of_lt hw)
    simp only [V, v, inwardChartSlowPotential, hbump, Complex.ofReal_one, one_mul,
      Complex.ofReal_re]
  rw [sphere_laplacian_eqOn hO hUV hyB, sphereLaplacian_restrict hcomp]
  change (J ^ 2)⁻¹ * sphericalLaplaceAt
    (fun x ↦ V (planeProjection (sphereFrame p (J • x)))) (y : Space) = _
  rw [inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry (sphereFrame p)
    (hV.of_le (by simp)) hJ.ne' (y : Space)]
  rw [show planeProjection (sphereFrame p (J • (y : Space))) = z from rfl]
  rw [hnear.fderiv_eq, (hnear.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]


/-- The diffusion term in the chart is one quarter of the flat Laplacian
minus one quarter of the explicit round metric correction. -/
theorem complex_sphere_heat_diffusion_eq_frame_chart {u : Space → ℂ}
    (hu : ContDiff ℝ ∞ u) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) :
    let z := frameProjection p (J • (y : Space))
    let v := fun w ↦ u (J⁻¹ • frameChart p J w)
    ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (fun x ↦ u (x : Space)) y =
      (1 / 4 : ℝ) •
        (iteratedFDeriv ℝ 2 v z ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 v z ![(0, 1), (0, 1)] -
          (J ^ 2)⁻¹ • (iteratedFDeriv ℝ 2 v z ![z, z] + (2 : ℝ) • fderiv ℝ v z z)) := by
  intro z v
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hv : ContDiffAt ℝ ∞ v z :=
    hu.contDiffAt.comp z ((contDiffAt_frameChart p (frameProjection_mem_disk hhem)).const_smul _)
  have hscale : (1 / (2 * J)) ^ 2 = (1 / 4 : ℝ) * (J ^ 2)⁻¹ := by ring
  have hre := inv_sq_mul_sphere_laplacian_eq_frame_chart
    (Complex.reCLM.contDiff.comp hu) p y hJ hy
  have him := inv_sq_mul_sphere_laplacian_eq_frame_chart
    (Complex.imCLM.contDiff.comp hu) p y hJ hy
  change (J ^ 2)⁻¹ * sphereLaplacian (fun x : UnitSphere ↦ (u x).re) y = _ at hre
  change (J ^ 2)⁻¹ * sphereLaplacian (fun x : UnitSphere ↦ (u x).im) y = _ at him
  change _ = (1 / 4 : ℝ) •
    (iteratedFDeriv ℝ 2 v z ![(1, 0), (1, 0)] + iteratedFDeriv ℝ 2 v z ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ • (iteratedFDeriv ℝ 2 v z ![z, z] + (2 : ℝ) • fderiv ℝ v z z))
  change _ = iteratedFDeriv ℝ 2 (Complex.reCLM ∘ v) z ![(1, 0), (1, 0)] +
    iteratedFDeriv ℝ 2 (Complex.reCLM ∘ v) z ![(0, 1), (0, 1)] -
    (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 (Complex.reCLM ∘ v) z ![z, z] +
      2 * fderiv ℝ (Complex.reCLM ∘ v) z z) at hre
  change _ = iteratedFDeriv ℝ 2 (Complex.imCLM ∘ v) z ![(1, 0), (1, 0)] +
    iteratedFDeriv ℝ 2 (Complex.imCLM ∘ v) z ![(0, 1), (0, 1)] -
    (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 (Complex.imCLM ∘ v) z ![z, z] +
      2 * fderiv ℝ (Complex.imCLM ∘ v) z z) at him
  simp only [hscale, mul_smul, complexSphereLaplacian]
  apply Complex.ext
  · simp only [Complex.smul_re, Complex.equivRealProdCLM_symm_apply_re, Complex.sub_re,
      Complex.add_re, smul_eq_mul]
    rw [hre]
    simp only [Complex.reCLM.iteratedFDeriv_comp_left hv (by simp : (2 : ℕ) ≤ ∞),
      Complex.reCLM.fderiv_comp_left (hv.differentiableAt (by simp)),
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  · simp only [Complex.smul_im, Complex.equivRealProdCLM_symm_apply_im, Complex.sub_im,
      Complex.add_im, smul_eq_mul]
    rw [him]
    simp only [Complex.imCLM.iteratedFDeriv_comp_left hv (by simp : (2 : ℕ) ≤ ∞),
      Complex.imCLM.fderiv_comp_left (hv.differentiableAt (by simp)),
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.comp_apply, Complex.imCLM_apply]

/-- The pointwise size of the round metric correction in the chart heat
equation is controlled by the planar first and second derivative norms. -/
theorem norm_frame_chart_heat_correction_le (J : ℝ) (v : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    ‖(1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
      (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w))‖ ≤
      (1 / 4) * (J ^ 2)⁻¹ *
        (‖iteratedFDeriv ℝ 2 v w‖ * ‖w‖ ^ 2 + 2 * (‖fderiv ℝ v w‖ * ‖w‖)) := by
  have hessian : ‖iteratedFDeriv ℝ 2 v w ![w, w]‖ ≤ ‖iteratedFDeriv ℝ 2 v w‖ * ‖w‖ ^ 2 :=
    (iteratedFDeriv ℝ 2 v w).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 (fun i ↦ by fin_cases i <;> exact le_rfl))
  have gradient := (fderiv ℝ v w).le_opNorm w
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)),
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg J)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (inv_nonneg.mpr (sq_nonneg J)))
  refine (norm_add_le _ _).trans (add_le_add hessian ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left gradient (by norm_num)

private theorem fderiv_within_profile_apply_eq_spatial {g : ProfilePoint → ℂ}
    {a t : ℝ} {w e : ℝ × ℝ} (ht : a ≤ t)
    (hg : DifferentiableWithinAt ℝ g (profileDomain a) (t, w)) :
    fderivWithin ℝ g (profileDomain a) (t, w) (0, e) =
      fderiv ℝ (fun q ↦ g (t, q)) w e := by
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ (t, q)) L w :=
    (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (t, q)) univ (profileDomain a) :=
    fun q _ ↦ ⟨ht, mem_univ q⟩
  have hd := (hg.hasFDerivWithinAt.comp w hs.hasFDerivWithinAt hm).hasFDerivAt univ_mem
  exact (congrArg (fun L' : (ℝ × ℝ) →L[ℝ] ℂ ↦ L' e) hd.fderiv).symm

private theorem fderiv_within_profile_second_eq_spatial {g : ProfilePoint → ℂ}
    {a t : ℝ} {w e : ℝ × ℝ} {O : Set (ℝ × ℝ)} (ht : a ≤ t) (hO : O ∈ 𝓝 w)
    (hg : ∀ q ∈ O, ContDiffWithinAt ℝ ∞ g (profileDomain a) (t, q)) :
    fderivWithin ℝ (fun x ↦ fderivWithin ℝ g (profileDomain a) x (0, e))
        (profileDomain a) (t, w) (0, e) =
      iteratedFDeriv ℝ 2 (fun q ↦ g (t, q)) w ![e, e] := by
  have hw : w ∈ O := mem_of_mem_nhds hO
  have hdiff := (hg w hw).fderivWithin_right_apply (contDiffWithinAt_const (c := (0, e)))
    (uniqueDiffOn_profile_domain a) (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by simp)
    ⟨ht, mem_univ w⟩
  rw [fderiv_within_profile_apply_eq_spatial ht (hdiff.differentiableWithinAt one_ne_zero)]
  have hnear : (fun q ↦ fderivWithin ℝ g (profileDomain a) (t, q) (0, e)) =ᶠ[𝓝 w]
      (fun q ↦ fderiv ℝ (fun x ↦ g (t, x)) q e) :=
    eventually_of_mem hO fun q hq ↦ fderiv_within_profile_apply_eq_spatial ht
      ((hg q hq).differentiableWithinAt (by simp))
  rw [hnear.fderiv_eq, iteratedFDeriv_two_apply]
  have hslice : ContDiffAt ℝ ∞ (fun q ↦ g (t, q)) w := by
    have hm : MapsTo (fun q : ℝ × ℝ ↦ (t, q)) univ (profileDomain a) :=
      fun q _ ↦ ⟨ht, mem_univ q⟩
    exact contDiffWithinAt_univ.mp ((hg w hw).comp w
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id) hm)
  have hD := (hslice.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).differentiableAt
    one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const e), fderiv_const_apply]
  simp only [ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- The flat inward chart heat operator uses the ordinary spatial Hessian
of the slice at a fixed time, also at the base of the closed time slab. -/
theorem inward_chart_heat_operator_eq_spatial_hessian {a : ℝ} {g : ProfilePoint → ℂ}
    (z : profileDomain a) {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 z.val.2)
    (hg : ∀ q ∈ O, ContDiffWithinAt ℝ ∞ g (profileDomain a) (z.val.1, q)) :
    inwardChartHeatOperator g z =
      derivWithin (fun t ↦ g (t, z.val.2)) (Ici a) z.val.1 -
        (1 / 4 : ℝ) •
          (iteratedFDeriv ℝ 2 (fun q ↦ g (z.val.1, q)) z.val.2 ![(1, 0), (1, 0)] +
            iteratedFDeriv ℝ 2 (fun q ↦ g (z.val.1, q)) z.val.2 ![(0, 1), (0, 1)]) := by
  unfold inwardChartHeatOperator
  rw [fderiv_within_profile_second_eq_spatial z.property.1 hO hg,
    fderiv_within_profile_second_eq_spatial z.property.1 hO hg]
  simp only [Complex.real_smul, div_eq_mul_inv, one_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, mul_comm (4 : ℂ)⁻¹]

/-- The unadjusted heat inverse solves the global inward equation at any
coefficient order. The smooth ambient source agrees with the actual patched
coefficient on the closed slab, and its two components satisfy the angular
word bounds at the source time scale. On each packet core, the forcing is the
radially subtracted joint logarithmic term of that chart. -/
theorem inward_packet_heat_solution {ι : Type*} [Fintype ι] {a J b s r R B C : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hrB : J * r ≤ B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    (i : ℕ) {f : ℝ → Space → ℂ} (hf : ContDiff ℝ ∞ (uncurry f))
    (hre : HasScaledSphereSourceDecay J a s (fun t x ↦ (f t x).re))
    (him : HasScaledSphereSourceDecay J a s (fun t x ↦ (f t x).im))
    (hsource : ∀ (t : Ici a) (y : UnitSphere),
      f t y = inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y) :
    let U := complexAngularHeatInverse J b a f
    (∀ (t : Ici a) (y : UnitSphere), HasDerivWithinAt (fun u ↦ U u y)
      (inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y +
        ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (U t) y) (Ici a) t) ∧
    ∃ G : ℝ × Space → ℂ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
      ∀ (t : Ici a) (k : ι) (y : UnitSphere), dist y (p k) ≤ r →
        let w := frameProjection (p k) (J • (y : Space))
        let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
        let D := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let H₀ := fun j ↦ SlowProfile.zeroMode
          (inwardChartSlowPotential (p k) J hB hBC (H j))
          (contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
        let source := inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb)
          (profileVelocity D 0 0 Gb) z
        let V := fun u q ↦ G (u, J⁻¹ • frameChart (p k) J q)
        HasDerivWithinAt (fun u ↦ U u y)
          (source + ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (U t) y) (Ici a) t ∧
        inwardChartHeatOperator (fun x ↦ V x.1 x.2) z =
          source - (1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
            (iteratedFDeriv ℝ 2 (V t) w ![w, w] + (2 : ℝ) • fderiv ℝ (V t) w w)) := by
  obtain ⟨hEq, G, hG, hAgree⟩ := complex_angular_heat_inverse_spec hJ ha hb hs hsb hf hre him
  have hglobal (t : Ici a) (y : UnitSphere) := hEq t t.property y
  simp only [hsource] at hglobal
  refine ⟨hglobal, G, hG, hAgree, ?_⟩
  intro t k y hy w z D Gb H₀ source V
  have hcore := global_inward_heat_source_eq_on_projected_packet_core P d Λ c ℓ H hH F p
    hJ hr hrR hB hBC hCJ hrB hsep i t k hy
  have hround : HasDerivWithinAt (fun u ↦ complexAngularHeatInverse J b a f u y)
      (source + ((1 / (2 * J)) ^ 2 : ℝ) •
        complexSphereLaplacian (complexAngularHeatInverse J b a f t) y) (Ici a) t := by
    simpa only [inwardPacketHeatSource, hcore, source, H₀, Gb, D, z, w] using hglobal t y
  refine ⟨hround, ?_⟩
  have hyshort : J * dist y (p k) < J :=
    ((mul_le_mul_of_nonneg_left hy hJ.le).trans hrB).trans_lt (hBC.trans hCJ)
  have hhem : J • (y : Space) ∈ frameChartHemisphere (p k) J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ (p k) (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hlift : J⁻¹ • frameChart (p k) J w = (y : Space) := by
    rw [show frameChart (p k) J w = J • (y : Space) from frameChart_frameProjection hhem,
      inv_smul_smul₀ hJ.ne']
  have hcurve (u : ℝ) (hu : u ∈ Ici a) : complexAngularHeatInverse J b a f u y = V u w := by
    rw [show V u w = G (u, J⁻¹ • frameChart (p k) J w) from rfl, hlift, hAgree u hu y]
  have htime := (hround.congr (fun u hu ↦ (hcurve u hu).symm) (hcurve t t.property).symm).derivWithin
    (uniqueDiffOn_Ici a t t.property)
  have hslice : ContDiff ℝ ∞ (fun x : Space ↦ G (t, x)) :=
    hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨t.property, mem_univ _⟩)
  have hmem : w ∈ frameChartDisk J := frameProjection_mem_disk hhem
  have hopen : IsOpen (frameChartDisk J) := by
    have heq : frameChartDisk J = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < J ^ 2} := by
      ext q
      change ‖(!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))‖ < J ↔ q.1 ^ 2 + q.2 ^ 2 < J ^ 2
      rw [← sq_lt_sq₀ (norm_nonneg _) hJ.le, frameChart_pair_norm_sq]
    rw [heq]
    exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hV (q : ℝ × ℝ) (hq : q ∈ frameChartDisk J) :
      ContDiffWithinAt ℝ ∞ (fun x : ProfilePoint ↦ V x.1 x.2) (profileDomain a) (t, q) := by
    have hmap : MapsTo (fun x : ProfilePoint ↦ (x.1, J⁻¹ • frameChart (p k) J x.2))
        (profileDomain a) (Ici a ×ˢ (univ : Set Space)) :=
      fun x hx ↦ ⟨hx.1, mem_univ _⟩
    have hchart : ContDiffAt ℝ ∞ (fun x : ProfilePoint ↦ J⁻¹ • frameChart (p k) J x.2)
        ((t : ℝ), q) :=
      ((contDiffAt_frameChart (p k) hq).comp ((t : ℝ), q)
        contDiff_snd.contDiffAt).const_smul J⁻¹
    exact (hG _ ⟨t.property, mem_univ _⟩).comp ((t : ℝ), q)
      (contDiff_fst.contDiffAt.prodMk hchart).contDiffWithinAt hmap
  rw [inward_chart_heat_operator_eq_spatial_hessian z (hopen.mem_nhds hmem) hV]
  change derivWithin (fun u ↦ V u w) (Ici a) t - _ = _
  rw [htime, ← funext (hAgree t t.property),
    complex_sphere_heat_diffusion_eq_frame_chart hslice (p k) y hJ hyshort]
  change source + (1 / 4 : ℝ) •
    ((iteratedFDeriv ℝ 2 (V t) w ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 (V t) w ![(0, 1), (0, 1)]) - _) - _ = _
  rw [smul_sub]
  abel

end NLW

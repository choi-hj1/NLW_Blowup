module

public import NLW.Acoustic.GraphCoefficientSmooth
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Common spatial cutoff for the graph correction source

The trial residual and the physical binomial coefficients use the same real spatial bump.
The localized fields are extended by zero before the open time tail. Their spatial Fourier
integrals have jointly measurable representatives and recover the localized fields pointwise.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- A spatial cutoff equal to one on the closed ball of radius `r` whose
topological support is contained in the open ball of radius `R`. -/
@[expose] noncomputable def graphSourceCutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    Space → ℝ :=
  let b : ContDiffBump (0 : Space) :=
    ⟨r, (r + R) / 2, hr, (by linarith)⟩
  b

/-- Smoothness, support, and normalization of the common spatial cutoff. -/
theorem graph_source_cutoff_spec {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let χ := graphSourceCutoff hr hrR
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 R ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ closedBall 0 r, χ x = 1 := by
  let b : ContDiffBump (0 : Space) :=
    ⟨r, (r + R) / 2, hr, (by linarith)⟩
  change ContDiff ℝ ∞ (b : Space → ℝ) ∧ HasCompactSupport b ∧
    tsupport b ⊆ ball 0 R ∧ (∀ x, b x ∈ Icc 0 1) ∧
    ∀ x ∈ closedBall 0 r, b x = 1
  refine ⟨b.contDiff, b.hasCompactSupport, ?_, fun _ ↦ ⟨b.nonneg, b.le_one⟩,
    fun _ hx ↦ b.one_of_mem_closedBall hx⟩
  rw [b.tsupport_eq]
  exact closedBall_subset_ball (by change (r + R) / 2 < R; linarith)

/-- Localize in space by `χ` and extend by zero off the open time tail. -/
@[expose] noncomputable def graphSourceExtend (t₀ : ℝ) (χ : Space → ℝ) (u : ST → ℝ) :
    ℝ → Space → ℝ :=
  fun a x ↦ if t₀ < a then χ x * u (a, x) else 0

/-- The spatial Fourier transform of a real source family at a time and frequency. -/
@[expose] noncomputable def graphSourceFourier (u : ℝ → Space → ℝ) (z : ST) : ℂ :=
  𝓕 (fun x ↦ (u z.1 x : ℂ)) z.2

/-- The unscaled physical binomial coefficient of degree `l`. -/
@[expose] noncomputable def graphPhysicalBinomial (p : ℕ) (ψ V : ST → ℝ) (l : ℕ)
    (z : ST) : ℝ :=
  (p.choose l : ℝ) * physicalGraphSigma p ψ z ^ ((1 - (l : ℝ)) / 2) * V z ^ (p - l)

/-- Spatial localization preserves joint smoothness on the open time tail,
even though the original function is only smooth on the larger ball. -/
theorem contDiffOn_graphSourceExtend {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :
    ContDiffOn ℝ ∞ (uncurry (graphSourceExtend t₀ χ u)) (Ioi t₀ ×ˢ univ) := by
  intro z hz
  have ht : z.1 ∈ Ioi t₀ := hz.1
  by_cases hx : z.2 ∈ ball (0 : Space) R
  · have hΩ : IsOpen (Ioi t₀ ×ˢ ball (0 : Space) R) := isOpen_Ioi.prod isOpen_ball
    have huAt := hu.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩)
    apply ContDiffAt.contDiffWithinAt
    apply ((hχ.contDiffAt.comp z contDiffAt_snd).mul huAt).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)]
      with y hy
    exact ite_eq_left hy
  · have hs : z.2 ∈ (tsupport χ)ᶜ := fun h ↦ hx (hsub h)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hopen : IsOpen ((tsupport χ)ᶜ) := isClosed_closure.isOpen_compl
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hs)]
      with y hy
    have hyχ : χ y.2 = 0 := image_eq_zero_of_notMem_tsupport hy
    change (if t₀ < y.1 then χ y.2 * u y else 0) = 0
    simp only [hyχ, zero_mul, ite_self]

/-- The zero extension is jointly measurable, including at the initial time. -/
theorem measurable_graphSourceExtend {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :
    Measurable (uncurry (graphSourceExtend t₀ χ u)) := by
  classical
  let s : Set ST := Ioi t₀ ×ˢ univ
  let F := uncurry (graphSourceExtend t₀ χ u)
  have hEq : F = s.piecewise F (fun _ ↦ 0) := by
    ext z
    by_cases hz : z ∈ s
    · rw [Set.piecewise_eq_of_mem s F (fun _ ↦ 0) hz]
    · rw [Set.piecewise_eq_of_notMem s F (fun _ ↦ 0) hz]
      exact ite_eq_right (fun ht ↦ hz ⟨ht, mem_univ _⟩)
  change Measurable F
  rw [hEq]
  exact ContinuousOn.measurable_piecewise
    (contDiffOn_graphSourceExtend hχ hsub hu).continuousOn continuous_const.continuousOn
    (measurableSet_Ioi.prod MeasurableSet.univ)

/-- Joint measurability of the real source yields joint measurability after
spatial Fourier transformation. -/
theorem measurable_graphSourceFourier {u : ℝ → Space → ℝ} (hu : Measurable (uncurry u)) :
    Measurable (graphSourceFourier u) := by
  change Measurable (fun z : ST ↦ 𝓕 (fun x ↦ (u z.1 x : ℂ)) z.2)
  simp_rw [Real.fourier_eq']
  have hkernel : Continuous (fun q : ST × Space ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪q.2, q.1.2⟫) : ℂ) * Complex.I)) := by fun_prop
  have hsrc : Measurable (fun q : ST × Space ↦ (u q.1.1 q.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hkernel.measurable.smul hsrc).stronglyMeasurable.integral_prod_right'.measurable

/-- Every complexified spatial slice of the extension is smooth and
compactly supported, including the zero slices before the open time tail. -/
theorem graph_source_extend_slice {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (a : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ (graphSourceExtend t₀ χ u a x : ℂ)) ∧
      HasCompactSupport (fun x ↦ (graphSourceExtend t₀ χ u a x : ℂ)) := by
  by_cases ha : t₀ < a
  · have hslice : ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) := by
      rw [← contDiffOn_univ]
      exact (contDiffOn_graphSourceExtend hχ hsub hu).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨ha, hx⟩)
    have hsupport : HasCompactSupport (fun x ↦ (χ x * u (a, x) : ℝ)) := hχc.mul_right
    refine ⟨Complex.ofRealCLM.contDiff.comp hslice, ?_⟩
    simp only [graphSourceExtend, ite_eq_left ha]
    change HasCompactSupport (Complex.ofReal ∘ fun x ↦ χ x * u (a, x))
    exact hsupport.comp_left Complex.ofReal_zero
  · simp only [graphSourceExtend, ite_eq_right ha, Complex.ofReal_zero]
    exact ⟨contDiff_const, by simp [HasCompactSupport]⟩

/-- The localized source has integrable spatial Fourier slices, and exact
spatial Fourier inversion holds on every slice. -/
theorem fourier_graphSourceExtend {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (a : ℝ) :
    Integrable (fun ξ ↦ graphSourceFourier (graphSourceExtend t₀ χ u) (a, ξ)) ∧
      𝓕⁻ (fun ξ ↦ graphSourceFourier (graphSourceExtend t₀ χ u) (a, ξ)) =
        fun x ↦ (graphSourceExtend t₀ χ u a x : ℂ) := by
  obtain ⟨hs, hc⟩ := graph_source_extend_slice hχ hχc hsub hu a
  let f := hc.toSchwartzMap hs
  change Integrable (𝓕 (f : Space → ℂ)) ∧
    𝓕⁻ (𝓕 (f : Space → ℂ)) = (f : Space → ℂ)
  rw [← SchwartzMap.fourier_coe]
  refine ⟨(𝓕 f).integrable, ?_⟩
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-- On an open graph domain with positive slope and strict timelike gap,
the trial residual and all physical binomial coefficients are smooth. -/
theorem contDiffOn_graph_source_fields {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} (hp : 1 < p) {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hgap : ∀ z ∈ Ω, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z) :
    ContDiffOn ℝ ∞ (graphCorrectionTrialSource p ψ h δ V) Ω ∧
      ∀ l, ContDiffOn ℝ ∞ (graphPhysicalBinomial p ψ V l) Ω := by
  refine ⟨?_, fun l z hz ↦ ?_⟩
  · have hs := (contDiffOn_graph_scalar_coefficients (δ := δ) hΩ hp hψ hV
      hh hε hgap hw).2.2.2.2 (0 : Fin (p + 1))
    have hzero : graphScalarPower p ψ h δ V (0 : Fin (p + 1)) =
        graphCorrectionTrialSource p ψ h δ V := by
      funext z
      unfold graphScalarPower
      exact ite_eq_left (show (0 : Fin (p + 1)).val = 0 from rfl)
    rwa [hzero] at hs
  · have hrad := (pow_pos hε 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap z hz))
    have hwz := hw z hz
    have hσ := (contDiffAt_physicalGraphMass_sigma p (hψ.contDiffAt (hΩ.mem_nhds hz))
      hrad hwz).2
    have hσpos : 0 < physicalGraphSigma p ψ z :=
      mul_pos (mul_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 hrad) hwz) _)) hwz
    exact (contDiffWithinAt_const.mul (hσ.contDiffWithinAt.rpow_const_of_ne hσpos.ne')).mul
      ((hV z hz).pow (p - l))

/-- Where the common cutoff is one, Fourier inversion recovers the original
real source at every point of every slice in the open time tail. -/
theorem fourierInv_graphSourceExtend_re {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) {a : ℝ} (ha : t₀ < a)
    {x : Space} (hx : χ x = 1) :
    (𝓕⁻ (fun ξ ↦ graphSourceFourier (graphSourceExtend t₀ χ u) (a, ξ)) x).re =
      u (a, x) := by
  rw [(fourier_graphSourceExtend hχ hχc hsub hu a).2]
  simp only [Complex.ofReal_re, graphSourceExtend, ite_eq_left ha, hx, one_mul]

/-- The common cutoff defines real extensions of the graph correction trial residual
and the physical binomial coefficients. Their spatial Fourier representatives are
jointly measurable, agree everywhere with the transforms of those extensions, and
have integrable slices. Inversion recovers both original fields on the inner ball
at every time in the open tail. -/
theorem graph_source_cutoff_fourier {p : ℕ} (hp : 1 < p) {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball 0 R))
    {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 ψ z) :
    let χ := graphSourceCutoff hr hrR
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p ψ h δ V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p ψ V l)
    let Rhat := graphSourceFourier residual
    let chat := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)
    Measurable (uncurry residual) ∧ Measurable Rhat ∧
      Rhat = (fun z ↦ 𝓕 (fun x ↦ (residual z.1 x : ℂ)) z.2) ∧
      (∀ a, Integrable (fun ξ ↦ Rhat (a, ξ))) ∧
      (∀ a > t₀, ∀ x ∈ ball (0 : Space) r,
        (𝓕⁻ (fun ξ ↦ Rhat (a, ξ)) x).re = graphCorrectionTrialSource p ψ h δ V (a, x)) ∧
      (∀ l, Measurable (uncurry (coeff l)) ∧ Measurable (uncurry (chat l)) ∧
        uncurry (chat l) = (fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2) ∧
        (∀ a, Integrable (chat l a)) ∧
        ∀ a > t₀, ∀ x ∈ ball (0 : Space) r,
          (𝓕⁻ (chat l a) x).re =
            (p.choose l : ℝ) * physicalGraphSigma p ψ (a, x) ^ ((1 - (l : ℝ)) / 2) *
              V (a, x) ^ (p - l)) := by
  obtain ⟨hχ, hχc, hsub, _, hone⟩ := graph_source_cutoff_spec hr hrR
  obtain ⟨hres, hcoef⟩ :=
    contDiffOn_graph_source_fields (isOpen_Ioi.prod isOpen_ball) hp hψ hV hh hε hgap hw
  have hmeas {u : ST → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :=
    measurable_graphSourceExtend hχ hsub hu
  have hint {u : ST → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (a : ℝ) :=
    (fourier_graphSourceExtend hχ hχc hsub hu a).1
  have hinv {u : ST → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R))
      (a : ℝ) (ha : t₀ < a) (x : Space) (hx : x ∈ ball (0 : Space) r) :=
    fourierInv_graphSourceExtend_re hχ hχc hsub hu ha (hone x (ball_subset_closedBall hx))
  exact ⟨hmeas hres, measurable_graphSourceFourier (hmeas hres), rfl, hint hres, hinv hres,
    fun l ↦ ⟨hmeas (hcoef l), measurable_graphSourceFourier (hmeas (hcoef l)), rfl,
      hint (hcoef l), hinv (hcoef l)⟩⟩

end NLW

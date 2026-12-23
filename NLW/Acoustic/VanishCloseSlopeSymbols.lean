module

public import NLW.Acoustic.VanishClosePathEstMotion
public import NLW.Acoustic.VanishCloseSlopeGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The frozen symbols along an orbit of the time phases

(7.10). Over the orbit of the time phases through a torus point the frozen symbols are those of one
centered slice of the base, at every time and not only at time zero. This is what a second
derivative along the rays requires. On the ball `κ > K / 2`, and for `|y| < q` where the cutoff is
one, the slice of the glued base is the interior graph, so the symbols take the hyperbolic form of
`SlopeSymbols`.

* `graphJoinFrozenSymbols_orbit_jet`: the symbols along the orbit.
* `glued_slopeSymbols`: the hyperbolic form for the glued base.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ

/-- The interior graph in the similarity variable is the core graph minus the
logarithm of the Lorentz factor. -/
theorem interiorSimilarityGraph_eq_slopeCoreGraph {α ε : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
    (rate θ : Angles) {z : ST} (hz : ‖z.2‖ < 1) :
    interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g)
        (fun w : ST ↦ fb (w.1 • rate + θ, w.2))) z =
      slopeCoreGraph g (α * ε / 2) fb rate θ z + Real.log (1 - ‖z.2‖ ^ 2) / 2 := by
  change g (Real.arsinh ‖similarityToHyperboloid z.2‖) + _ + _ =
    g (vanishCloseHyperbolic ‖z.2‖) + _ + _
  rw [arsinh_norm_similarityToHyperboloid hz]
  rfl

/-- The first jet of minus the logarithm of the Lorentz factor. -/
theorem hasFDerivAt_log_lorentz {z : ST} (hz : ‖z.2‖ < 1) :
    HasFDerivAt (fun z : ST ↦ Real.log (1 - ‖z.2‖ ^ 2) / 2)
      (-((1 - ‖z.2‖ ^ 2)⁻¹ • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space))) z := by
  have hs := (one_sub_norm_sq_pos hz).ne'
  have h := (((((hasStrictFDerivAt_norm_sq z.2).hasFDerivAt).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).const_sub 1).log hs).const_mul (1 / 2 : ℝ)
  have heq : (fun z : ST ↦ Real.log (1 - ‖z.2‖ ^ 2) / 2) =
      fun z : ST ↦ 1 / 2 * Real.log (1 - ‖z.2‖ ^ 2) := by
    funext z
    ring
  rw [heq]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun u ↦ ?_)
  change 1 / 2 * ((1 - ‖z.2‖ ^ 2)⁻¹ * -((2 : ℕ) • ⟪z.2, u.2⟫_ℝ)) =
    -((1 - ‖z.2‖ ^ 2)⁻¹ * ⟪z.2, u.2⟫_ℝ)
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The jet of a slice and the jet of its hyperbolic graph. -/
theorem slope_jet_of_log_split {ψ G : ST → ℝ} {z : ST} (hz : ‖z.2‖ < 1)
    (hψ : DifferentiableAt ℝ ψ z)
    (heq : ψ =ᶠ[𝓝 z] fun z ↦ G z + Real.log (1 - ‖z.2‖ ^ 2) / 2) :
    slopeGradient G z = kleinGradient (slopeGradient ψ z) z.2 ∧ slopeClock G z = slopeClock ψ z := by
  have h := hψ.hasFDerivAt.sub (hasFDerivAt_log_lorentz hz)
  have hG : HasFDerivAt G _ z := h.congr_of_eventuallyEq (heq.mono fun z hz ↦ by
    change G z = ψ z - Real.log (1 - ‖z.2‖ ^ 2) / 2
    rw [hz, add_sub_cancel_right])
  constructor
  · refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_slopeGradient, hG.fderiv, kleinGradient, inner_add_left, real_inner_smul_left,
      inner_slopeGradient]
    change fderiv ℝ ψ z (0, x) - -((1 - ‖z.2‖ ^ 2)⁻¹ * ⟪z.2, x⟫_ℝ) = _
    ring
  · rw [slopeClock, slopeClock, hG.fderiv]
    change 1 + (fderiv ℝ ψ z (1, 0) - -((1 - ‖z.2‖ ^ 2)⁻¹ * ⟪z.2, (0 : Space)⟫_ℝ)) = _
    rw [inner_zero_right]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section Frozen

variable (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
include hf in
theorem contDiff_frozen_slice (θ : Angles) :
    ContDiff ℝ 3 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) := by
  have hb₀ : ContDiff ℝ (2 + 1 : ℕ) base := by
    simpa only [trialGraphCoefficient, ite_true] using hf 0 (Finset.mem_insert_self _ _)
  have hb : ContDiff ℝ 3 base := hb₀.of_le (by norm_num)
  exact (hb.comp eG.symm.contDiff).comp
    (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
include hf hgeom in
/-- The gap and the slope of the base along a slice, at every time. -/
theorem frozen_slice_gap (θ : Angles) {z : ST} (hz : z.2 ∈ ball (0 : Space) r) :
    let ψ := graphTrialBallSlowSlice rate θ (base ∘ eG.symm)
    ‖slopeGradient ψ z‖ + η ≤ 1 - ⟪slopeGradient ψ z, z.2⟫_ℝ ∧ w₀ ≤ slopeClock ψ z := by
  intro ψ
  have hd : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    ((contDiff_frozen_slice eG rate hf θ).differentiable (by simp) z).hasFDerivAt
  obtain ⟨hgap, hslope⟩ := hgeom (z.1 • rate + θ) z.2 hz
  have hg : gradient (fun x ↦ (base ∘ eG.symm) (z.1 • rate + θ, x)) z.2 = slopeGradient ψ z := by
    have h := hd.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have hx : HasFDerivAt (fun x : Space ↦ (base ∘ eG.symm) (z.1 • rate + θ, x))
        ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 := h
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_slopeGradient, inner_gradient_left, hx.fderiv]
    rfl
  have hw : phaseGraphSlope 1 (graphTrialBallSlowSlice rate (z.1 • rate + θ) (base ∘ eG.symm))
      (0, z.2) = slopeClock ψ z := by
    have he : graphTrialBallSlowSlice rate (z.1 • rate + θ) (base ∘ eG.symm) =
        fun u : ST ↦ ψ (u + (z.1, 0)) := by
      funext u
      change (base ∘ eG.symm) (u.1 • rate + (z.1 • rate + θ), u.2) =
        (base ∘ eG.symm) ((u.1 + z.1) • rate + θ, u.2 + 0)
      rw [add_zero, add_smul, add_assoc]
    have hz' : ((0 : ℝ), z.2) + (z.1, (0 : Space)) = z := by
      rw [Prod.mk_add_mk, zero_add, add_zero]
    rw [phaseGraphSlope, one_mul, he, fderiv_comp_add_right, hz']
    rfl
  rw [hg] at hgap
  rw [hw] at hslope
  exact ⟨hgap, hslope⟩

/-- **The symbols along an orbit of the time phases** (7.10): on the ball where the cutoff is one
they are the vector expressions at the first jet of one centered slice of the base, for all times,
and the phase is that slice. -/
theorem graphJoinFrozenSymbols_orbit_jet (R : ℝ) {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ∃ θ : Angles, ∀ z : ST,
      let ψ := graphTrialBallSlowSlice rate θ (base ∘ eG.symm)
      let w := slopeClock ψ z
      let g := slopeGradient ψ z
      let u := graphSignedTorusOrbit L.Ω p z.1
      pathFrozenPhase eG L₁ L₂ base corr (u, z.2) = ψ z ∧
      (z.2 ∈ closedBall (0 : Space) q → margin ≤ pathJetRadicand g z.2 ∧ w₀ ≤ w ∧
        L.B (L.p₀, u, z.2) = pathJetDrift w g z.2 ∧
        ∀ ζ, L.b (L.p₀, u, z.2) ζ = pathJetMetric w g z.2 ζ) := by
  intro L
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hf₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i) :=
    fun i hi ↦ (hf i hi).of_le (by norm_num)
  obtain ⟨θ, hθ⟩ := graph_frozen_base_centered_orbit
    (F := graphJoinTorusPhase eG L₁ L₂ base corr) (base := base ∘ eG.symm) (rate := rate)
    (ν := (2 * Real.pi / L₁, 2 * Real.pi / L₂)) (div_ne_zero hpi hL₁) (div_ne_zero hpi hL₂)
    (fun θ x ↦ by
      rw [graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂, graph_high_radius_phase_zero]
      rfl) p hp
  have hΩ : ((2 * Real.pi / L₁ * rate.1, 2 * Real.pi / L₂ * rate.2) : Angles) =
      graphJoinTorusRate rate L₁ L₂ := by
    unfold graphJoinTorusRate
    exact Prod.ext (by ring) (by ring)
  have hθ' (z : ST) : graphJoinTorusPhase eG L₁ L₂ base corr
      (0, graphSignedTorusOrbit (graphJoinTorusRate rate L₁ L₂) p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) z := by
    rw [← hΩ]
    exact hθ z
  refine ⟨θ, fun z ↦ ?_⟩
  intro ψ w g u
  refine ⟨hθ' z, fun hz ↦ ?_⟩
  let F := graphJoinTorusPhase eG L₁ L₂ base corr
  let d : ST →L[ℝ] ℝ := graphHighPhaseJet F δ (graphJoinTorusRate rate L₁ L₂) (0, u, z.2)
  have hF : ContDiff ℝ 1 F := by exact_mod_cast contDiff_graphJoinTorusPhase hf₁ h₁ h₂
  have hd : HasFDerivAt ψ d z := by
    have hh := hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0) (z := z)
      (by simpa only [mul_zero, zero_div] using hasDerivAt_const z.1 (0 : ℝ))
      (hasDerivAt_graph_signed_torus_orbit (graphJoinTorusRate rate L₁ L₂) p z.1)
      (hF.differentiable (by simp) _)
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hθ' z).symm)
  obtain ⟨hgap, hslope⟩ := frozen_slice_gap eG rate hf hgeom θ (closedBall_subset_ball hqr hz)
  have hw : w = 1 + d (1, 0) := by
    change slopeClock ψ z = _
    rw [slopeClock, hd.fderiv]
  have hg (x : Space) : d (0, x) = ⟪g, x⟫_ℝ := by
    change _ = ⟪slopeGradient ψ z, x⟫_ℝ
    rw [inner_slopeGradient, hd.fderiv]
  have hN : margin ≤ pathJetRadicand g z.2 := by
    have hgap' : ‖g‖ + η ≤ 1 - ⟪g, z.2⟫_ℝ := hgap
    have h1 := pow_le_pow_left₀ (add_nonneg (norm_nonneg g) hη) hgap' 2
    have h2 : 0 ≤ ‖g‖ * η := mul_nonneg (norm_nonneg _) hη
    rw [pathJetRadicand]
    linarith only [h1, h2, hmη]
  have hχ : graphSourceCutoff hq hqr z.2 = 1 := (graph_source_cutoff_spec hq hqr).2.2.2.2 z.2 hz
  refine ⟨hN, hslope, ?_, fun ζ ↦ ?_⟩
  · rw [hw]
    exact graphHighJetDrift_eq_vector hg hmar hN hχ
  · rw [hw]
    exact graphHighJetMetric_eq_vector hg hmar hN hχ ζ

/-- **The symbols of the glued base in hyperbolic form**: over the orbit through a
torus point, near every position `|y| < q` with null coordinate above `K / 2`, the frozen
symbols are those of the core graph `g_b + (α ε / 2) f_b` along that orbit. -/
theorem glued_slopeSymbols (R : ℝ) {α L K ε : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ∃ θ : Angles, ∀ y : Space, ‖y‖ < interiorSimilarityRadius α L (K / 2) → ‖y‖ < q →
      SlopeSymbols Ls p (slopeCoreGraph g (α * ε / 2) fb rate θ) y := by
  intro Ls
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_orbit_jet eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  refine ⟨θ, fun y hy hyq ↦ ?_⟩
  have hc : ContinuousAt (fun z : ST ↦ ‖z.2‖) (0, y) := continuous_snd.norm.continuousAt
  filter_upwards [hc.eventually (Iio_mem_nhds hy), hc.eventually (Iio_mem_nhds hyq)] with z hz hzq
  have hz₁ : ‖z.2‖ < 1 :=
    lt_trans hz (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  obtain ⟨-, h'⟩ := h z
  obtain ⟨hN, hw, hB, hb⟩ := h' (mem_closedBall_zero_iff.mpr (le_of_lt hzq))
  let ψ := graphTrialBallSlowSlice rate θ (base ∘ eG.symm)
  have hψ : DifferentiableAt ℝ ψ z :=
    (contDiff_frozen_slice eG rate hf θ).differentiable (by simp) z
  have hsplit : ψ =ᶠ[𝓝 z] fun z ↦ slopeCoreGraph g (α * ε / 2) fb rate θ z +
      Real.log (1 - ‖z.2‖ ^ 2) / 2 := by
    have h₃ := glued_slice_eventuallyEq_interior (a := z.1) hα hL hK hscale rate θ hmatch hz
    rw [← hbase] at h₃
    have hc : ContinuousAt (fun z : ST ↦ ‖z.2‖) z := continuous_snd.norm.continuousAt
    filter_upwards [h₃, hc.eventually (Iio_mem_nhds hz₁)] with w h₄ h₅
    exact h₄.trans (interiorSimilarityGraph_eq_slopeCoreGraph rate θ h₅)
  obtain ⟨e₁, e₂⟩ := slope_jet_of_log_split hz₁ hψ hsplit
  rw [e₁, e₂]
  have hN₀ := hmar.trans_le hN
  refine ⟨hw₀.trans_le hw, ?_, fun ζ ↦ ?_, fun ζ ζ' ↦ ?_⟩
  · rw [one_sub_kleinPair_kleinGradient hz₁]
    exact mul_pos (one_sub_norm_sq_pos hz₁) hN₀
  · rw [show Ls.B (Ls.p₀, graphSignedTorusOrbit Ls.Ω p z.1, z.2) = _ from hB]
    exact inner_pathJetDrift_klein hz₁ _ _ _
  · rw [show Ls.b (Ls.p₀, graphSignedTorusOrbit Ls.Ω p z.1, z.2) ζ = _ from hb ζ]
    exact inner_pathJetMetric_klein hz₁ _ hN₀.ne' _ _

end Frozen

end NLW

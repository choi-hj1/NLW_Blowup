module

public import NLW.Acoustic.GraphCarrierForwardTests
public import NLW.Acoustic.GraphCarrierEvaluatedPairing
public import NLW.Acoustic.GraphJoinEnlargedBall
public import NLW.Acoustic.GraphJoinRealizedEndpoint
import NLW.Acoustic.GraphTrialJoinResidualJets
import all NLW.Scalar.LevelPhysicalTests
import NLW.Acoustic.GraphTrialMovingSurfaceTest
import all NLW.Acoustic.GraphTrialEvaluatedTest
import all NLW.Acoustic.GraphTrialResidual
import all NLW.Acoustic.GraphTrialResidualGrowth
import NLW.Acoustic.GraphTrialUniformMetric
import Batteries.Tactic.OpenPrivate

/-! # Moving-surface source lifts for the graph carrier

The lift differentiates the trial wave at a fixed physical point. It is not
obtained by solving the forward wave equation.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "Clock[" E "]" => ((E × ℝ × ℝ) × ST)
local notation "Clock" E:max => ((E × ℝ × ℝ) × ST)
local notation "Jet" => Space × (ST →L[ℝ] ℝ)

open private jetRadicand jetSlope contDiff_jetRadicand contDiff_jetSlope
  jetRadicand_eq_physical jetSlope_eq_physical from NLW.Acoustic.GraphTrialEvaluatedTest

private def perturbedGraph (h δ : ℝ) (ψ φ : ST → ℝ) (τ : ℝ) (q : ST) : ℝ :=
  ψ q + τ * (acousticScale h δ q.1 * φ q)

private def sourceJet (h δ : ℝ) (ψ φ : ST → ℝ) (q : ℝ × ST) : Jet :=
  (q.2.2, fderiv ℝ ψ q.2 + q.1 • fderiv ℝ (fun z : ST ↦ acousticScale h δ z.1 * φ z) q.2)

private theorem scale_smooth (h δ : ℝ) : ContDiff ℝ ∞ (acousticScale h δ) := by
  unfold acousticScale
  fun_prop

private theorem sourceJet_smooth {h δ : ℝ} {ψ φ : ST → ℝ} {q : ℝ × ST}
    (hψ : ContDiffAt ℝ ∞ ψ q.2) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffAt ℝ ∞ (sourceJet h δ ψ φ) q := by
  have hB := ((scale_smooth h δ).comp contDiff_fst).mul hφ
  exact contDiffAt_snd.snd.prodMk
    (((hψ.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_snd).add
      (contDiffAt_fst.smul ((hB.contDiffAt.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_snd)))

private theorem sourceJet_eq {h δ : ℝ} {ψ φ : ST → ℝ} {q : ℝ × ST}
    (hψ : DifferentiableAt ℝ ψ q.2) (hφ : ContDiff ℝ ∞ φ) :
    sourceJet h δ ψ φ q = (q.2.2, fderiv ℝ (perturbedGraph h δ ψ φ q.1) q.2) := by
  have hB := (((scale_smooth h δ).comp contDiff_fst).mul hφ).differentiable (by simp) q.2
  unfold sourceJet perturbedGraph
  have he := fderiv_add hψ (hB.const_mul q.1)
  rw [show fderiv ℝ (fun y ↦ q.1 * ((acousticScale h δ ∘ Prod.fst) y * φ y)) q.2 =
    q.1 • fderiv ℝ (fun y ↦ (acousticScale h δ ∘ Prod.fst) y * φ y) q.2 from
      (hB.hasFDerivAt.const_smul q.1).fderiv] at he
  exact congrArg (fun L : ST →L[ℝ] ℝ ↦ (q.2.2, L)) he.symm

private theorem clock_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) (h δ : ℝ) : ContDiff ℝ ∞ (graphTrialClock rate h δ) := by
  have hθ : ContDiff ℝ ∞ (acousticFastPhase h δ) := by
    unfold acousticFastPhase
    split <;> fun_prop
  exact ((contDiff_fst.smul contDiff_const).prodMk
    (((scale_smooth h δ).comp contDiff_fst).prodMk (hθ.comp contDiff_fst))).prodMk contDiff_id

def graphCarrierSourceWave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (h δ : ℝ) (ψ φ : ST → ℝ) (v : Clock[E] → ℝ) (q : ℝ × ST) : ℝ :=
  graphTrialAmplitude p (perturbedGraph h δ ψ φ q.1) h δ q.2 * v (graphTrialClock rate h δ q.2)

/-- The normalized derivative at fixed physical coordinates, expressed in graph
coordinates by the chain rule. -/
@[expose] def graphCarrierSourceVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (h δ : ℝ) (ψ φ : ST → ℝ) (v : Clock[E] → ℝ) (q : ST) : ℝ :=
  fderiv ℝ (graphCarrierSourceWave p rate h δ ψ φ v) (0, q)
    (1, (-(acousticScale h δ q.1 * φ q) / phaseGraphSlope 1 ψ q, 0)) /
      graphTrialAmplitude p ψ h δ q

private theorem sourceWave_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock[E] → ℝ}
    {q : ℝ × ST} (hψ : ContDiffAt ℝ ∞ ψ q.2) (hφ : ContDiff ℝ ∞ φ)
    (hv : ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q.2))
    (hs : 0 < jetSlope (sourceJet h δ ψ φ q)) (hm : 0 < jetRadicand (sourceJet h δ ψ φ q)) :
    ContDiffAt ℝ ∞ (graphCarrierSourceWave p rate h δ ψ φ v) q := by
  have hj := sourceJet_smooth (h := h) (δ := δ) hψ hφ
  have hΨ : ContDiffAt ℝ ∞ (fun r : ℝ × ST ↦ perturbedGraph h δ ψ φ r.1 r.2) q :=
    (hψ.comp q contDiffAt_snd).add (contDiffAt_fst.mul
      ((((scale_smooth h δ).comp contDiff_fst).mul hφ).contDiffAt.comp q contDiffAt_snd))
  let A (r : ℝ × ST) := Real.exp (r.2.1 + perturbedGraph h δ ψ φ r.1 r.2) *
    (Real.sqrt (jetRadicand (sourceJet h δ ψ φ r)) / jetSlope (sourceJet h δ ψ φ r)) /
    acousticScale h δ r.2.1
  have hA : ContDiffAt ℝ ∞ A q :=
    ((contDiffAt_snd.fst.add hΨ).exp.mul
      (((contDiff_jetRadicand.contDiffAt.comp q hj).sqrt hm.ne').div
        (contDiff_jetSlope.contDiffAt.comp q hj) hs.ne')).div
      ((scale_smooth h δ).contDiffAt.comp q contDiffAt_snd.fst) (mul_pos hh (Real.exp_pos _)).ne'
  have hA₀ : 0 < A q := div_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hm) hs))
    (mul_pos hh (Real.exp_pos _))
  have hAp : ContDiffAt ℝ ∞ (fun r ↦ A r ^ (2 / ((p : ℝ) - 1))) q :=
    hA.rpow_const_of_ne hA₀.ne'
  apply (hAp.mul
    (hv.comp q ((clock_smooth rate h δ).contDiffAt.comp q contDiffAt_snd))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    ((hψ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with r hr
  have hd := hr.differentiableAt (by simp)
  have hB := (((scale_smooth h δ).comp contDiff_fst).mul hφ).differentiable (by simp) r.2
  have hP : DifferentiableAt ℝ (perturbedGraph h δ ψ φ r.1) r.2 := hd.add (hB.const_mul _)
  unfold graphCarrierSourceWave graphTrialAmplitude physicalGraphMass A
  rw [sourceJet_eq hd hφ, jetRadicand_eq_physical hP, jetSlope_eq_physical]
  rfl

private theorem source_at_zero (h δ : ℝ) (ψ φ : ST → ℝ) :
    perturbedGraph h δ ψ φ 0 = ψ := by
  funext q
  simp only [perturbedGraph, zero_mul, add_zero]

private theorem sourceJet_zero (h δ : ℝ) (ψ φ : ST → ℝ) (q : ST) :
    sourceJet h δ ψ φ (0, q) = (q.2, fderiv ℝ ψ q) := by
  simp only [sourceJet, zero_smul, add_zero]

private theorem sourceWave_smooth_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock E → ℝ}
    {q : ST} (hψ : ContDiffAt ℝ ∞ ψ q) (hφ : ContDiff ℝ ∞ φ)
    (hv : ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q))
    (hs : 0 < phaseGraphSlope 1 ψ q) (hm : 0 < physicalGraphRadicand ψ q) :
    ContDiffAt ℝ ∞ (graphCarrierSourceWave p rate h δ ψ φ v) (0, q) :=
  sourceWave_smooth p rate hh hψ hφ hv
    (by rwa [sourceJet_zero, jetSlope_eq_physical])
    (by rwa [sourceJet_zero, jetRadicand_eq_physical (hψ.differentiableAt (by simp))])

/-- The first-order moving-surface variation is smooth on the regular graph. -/
theorem contDiffAt_graphCarrierSourceVariation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock E → ℝ}
    {q : ST} (hψ : ContDiffAt ℝ ∞ ψ q) (hφ : ContDiff ℝ ∞ φ)
    (hv : ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q))
    (hs : 0 < phaseGraphSlope 1 ψ q) (hm : 0 < physicalGraphRadicand ψ q) :
    ContDiffAt ℝ ∞ (graphCarrierSourceVariation p rate h δ ψ φ v) q := by
  have hW := sourceWave_smooth_zero p rate hh hψ hφ hv hs hm
  have hM := (contDiffAt_physicalGraphMass_sigma p hψ hm hs).1
  have hA₀ : 0 < physicalGraphMass ψ q / acousticScale h δ q.1 :=
    div_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hm) hs)) (mul_pos hh (Real.exp_pos _))
  have hA : ContDiffAt ℝ ∞ (graphTrialAmplitude p ψ h δ) q :=
    (hM.div ((scale_smooth h δ).contDiffAt.comp q contDiffAt_fst)
      (mul_pos hh (Real.exp_pos _)).ne').rpow_const_of_ne hA₀.ne'
  exact (((hW.fderiv_right (m := ∞) (by simp)).comp q (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    (contDiffAt_const.prodMk (((((scale_smooth h δ).contDiffAt.comp q contDiffAt_fst).mul
      hφ.contDiffAt).neg.div (contDiffAt_physical_graph_slope hψ) hs.ne').prodMk contDiffAt_const))).div
    hA (Real.rpow_pos_of_pos hA₀ _).ne'

private theorem source_variation_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock E → ℝ}
    {a : ℝ → ℝ} {s : ℝ} {x : Space}
    (ha : DifferentiableAt ℝ a 0)
    (hψ : ContDiffAt ℝ ∞ ψ (a 0, x)) (hφ : ContDiff ℝ ∞ φ)
    (hv : ContDiffAt ℝ ∞ v (graphTrialClock rate h δ (a 0, x)))
    (hs : 0 < phaseGraphSlope 1 ψ (a 0, x)) (hm : 0 < physicalGraphRadicand ψ (a 0, x))
    (he : ∀ᶠ τ in 𝓝 0, a τ + perturbedGraph h δ ψ φ τ (a τ, x) = s) :
    HasDerivAt (fun τ ↦ graphCarrierSourceWave p rate h δ ψ φ v (τ, (a τ, x)))
      (graphTrialAmplitude p ψ h δ (a 0, x) *
        graphCarrierSourceVariation p rate h δ ψ φ v (a 0, x)) 0 := by
  have hmove := hasDerivAt_moving_phase_graph ha (hψ.differentiableAt (by simp)) hs.ne'
    ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _) 
    (by simpa only [perturbedGraph, add_assoc] using he)
  have hd := ((sourceWave_smooth_zero p rate hh hψ hφ hv hs hm).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hmove.prodMk (hasDerivAt_const 0 x)))
  apply hd.congr_deriv
  have hA : graphTrialAmplitude p ψ h δ (a 0, x) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos (mul_pos (Real.exp_pos _)
      (div_pos (Real.sqrt_pos.2 hm) hs)) (mul_pos hh (Real.exp_pos _))) _).ne'
  unfold graphCarrierSourceVariation
  rw [mul_div_cancel₀ _ hA]

/-- In step 1 of the proof of Lemma 8.3, the source variation is realized by an inverse graph
variation near each physical point. The inverse is obtained from a jointly smooth graph map, but
joint smoothness of the inverse phase is not itself recorded in the returned witness. -/
theorem nonempty_graphCarrierInverseVariation_source {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock E → ℝ}
    {z : ST} (hψnear : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ ψ q) (hφ : ContDiff ℝ ∞ φ)
    (hv : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q))
    (hs : 0 < phaseGraphSlope 1 ψ z) (hm : 0 < physicalGraphRadicand ψ z) :
    Nonempty (GraphCarrierInverseVariation p rate h δ ψ φ v z
      (graphCarrierSourceVariation p rate h δ ψ φ v)) := by
  let s := physicalGraphMap ψ z
  have ht : s.1 < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  have hs' : physicalToSimilarity s = (z.1 + ψ z, z.2) :=
    physicalToSimilarity_similarityToPhysical _
  have hψ := hψnear.self_of_nhds
  let G (q : ℝ × (Space × ℝ)) := perturbedGraph h δ ψ φ q.2.2 (q.1, q.2.1)
  let b := z.1 + ψ z
  let base := (b, (z.2, (0 : ℝ)))
  have hp : ContDiff ℝ ∞ (fun q : ℝ × (Space × ℝ) ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hG : ∀ᶠ q in 𝓝 (z.1, (z.2, (0 : ℝ))), ContDiffAt ℝ ∞ G q := by
    filter_upwards [hp.continuous.continuousAt.eventually hψnear] with q hq
    exact (hq.comp q hp.contDiffAt).add (contDiffAt_snd.snd.mul
      ((((scale_smooth h δ).comp contDiff_fst).mul hφ).contDiffAt.comp q hp.contDiffAt))
  have hGw : phaseGraphSlope 1 G (z.1, (z.2, 0)) = phaseGraphSlope 1 ψ z := by
    have hd := (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 (z.2, (0 : ℝ))))
    have hd' := (hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    have hd'' : HasDerivAt (fun r ↦ ψ (r, z.2))
        (fderiv ℝ G (z.1, (z.2, 0)) (1, 0)) z.1 := by
      simpa only [Function.comp_def, G, perturbedGraph, zero_mul, add_zero] using hd
    unfold phaseGraphSlope
    rw [hd''.unique hd']
  obtain ⟨O, _, a, hO, hbO, _, _, ha, _, hac, hae, _, _⟩ :=
    exists_phase_graph_inverse (by simp : (∞ : ℕ∞ω) ≠ 0) hG
      (s₀ := b) (by simp only [G, perturbedGraph, zero_mul, add_zero, one_mul, b])
      (hGw.symm ▸ hs)
  have haSmooth : ∀ᶠ q in 𝓝 base, ContDiffAt ℝ ∞ a q := by
    filter_upwards [hO.mem_nhds hbO] with q hq
    exact hac.contDiffAt (hO.mem_nhds hq)
  have haEq : ∀ᶠ q in 𝓝 base, a q + G (a q, q.2) = q.1 := by
    filter_upwards [hO.mem_nhds hbO] with q hq using by simpa only [one_mul] using hae q hq
  let Q (x : ℝ × ST) : ℝ × (Space × ℝ) :=
    ((physicalToSimilarity x.2).1, (physicalToSimilarity x.2).2, x.1)
  let U (τ : ℝ) (x : ST) := a (Q (τ, x))
  let X (r : ℝ × ST) := physicalGraphCoordinates (U r.1) r.2
  have hQ₀ : Q (0, s) = base := by simp only [Q, hs', base, b]
  have hsim : ContDiffAt ℝ ∞ (physicalToSimilarity : ST → ST) s :=
    ((contDiffAt_fst.neg.log (neg_pos.mpr ht).ne').neg).prodMk
      ((contDiffAt_fst.neg.inv (neg_pos.mpr ht).ne').smul contDiffAt_snd)
  have hQ : ContDiffAt ℝ ∞ Q (0, s) :=
    (hsim.fst.comp (0, s) contDiffAt_snd).prodMk
      ((hsim.snd.comp (0, s) contDiffAt_snd).prodMk contDiffAt_fst)
  have hU : ContDiffAt ℝ ∞ (fun r : ℝ × ST ↦ U r.1 r.2) (0, s) := by
    exact (show ContDiffAt ℝ ∞ a (Q (0, s)) by rw [hQ₀]; exact haSmooth.self_of_nhds).comp _ hQ
  have hXs : ContDiffAt ℝ ∞ (fun r : ℝ × ST ↦ (physicalToSimilarity r.2).2) (0, s) :=
    (contDiffAt_snd.fst.neg.inv (neg_pos.mpr ht).ne').smul contDiffAt_snd.snd
  have hX : ContDiffAt ℝ ∞ X (0, s) := hU.prodMk hXs
  have hX₀ : X (0, s) = z := by
    change (a (Q (0, s)), (physicalToSimilarity s).2) = z
    rw [hQ₀, hs', ha]
  have he : ∀ᶠ r in 𝓝 (0, s), U r.1 r.2 + perturbedGraph h δ ψ φ r.1 (X r) =
      (physicalToSimilarity r.2).1 := by
    have h := hQ.continuousAt.eventually (show ∀ᶠ q in 𝓝 (Q (0, s)), _ from hQ₀.symm ▸ haEq)
    exact h
  have hpair : ContDiffAt ℝ ∞ (fun r : ℝ × ST ↦ (r.1, X r)) (0, s) := contDiffAt_fst.prodMk hX
  have hdom : ∀ᶠ r : ℝ × ST in 𝓝 (0, z), ContDiffAt ℝ ∞ ψ r.2 ∧
      0 < jetSlope (sourceJet h δ ψ φ r) ∧ 0 < jetRadicand (sourceJet h δ ψ φ r) := by
    have hj := sourceJet_smooth (h := h) (δ := δ) (q := (0, z)) hψ hφ
    have hs₀ : 0 < jetSlope (sourceJet h δ ψ φ (0, z)) := by
      rwa [sourceJet_zero, jetSlope_eq_physical]
    have hm₀ : 0 < jetRadicand (sourceJet h δ ψ φ (0, z)) := by
      rwa [sourceJet_zero, jetRadicand_eq_physical (hψ.differentiableAt (by simp))]
    exact (continuous_snd.continuousAt.eventually hψnear).and
      ((hj.continuousAt.eventually (contDiff_jetSlope.continuous.continuousAt.eventually
        (lt_mem_nhds hs₀))).and (hj.continuousAt.eventually
          (contDiff_jetRadicand.continuous.continuousAt.eventually (lt_mem_nhds hm₀))))
  obtain ⟨I, D, hI, h0I, hD, hzD, hID⟩ := mem_nhds_prod_iff'.mp hdom
  have hreg (τ : ℝ) (hτ : τ ∈ I) (q : ST) (hq : q ∈ D) :
      ContDiffAt ℝ ∞ (perturbedGraph h δ ψ φ τ) q ∧
      0 < phaseGraphSlope 1 (perturbedGraph h δ ψ φ τ) q ∧
      0 < physicalGraphRadicand (perturbedGraph h δ ψ φ τ) q := by
    obtain ⟨hd, hsl, hra⟩ := hID (show (τ, q) ∈ I ×ˢ D from ⟨hτ, hq⟩)
    have hP : ContDiffAt ℝ ∞ (perturbedGraph h δ ψ φ τ) q := hd.add
      ((((scale_smooth h δ).comp contDiff_fst).mul hφ).contDiffAt.const_smul τ)
    rw [sourceJet_eq (hd.differentiableAt (by simp)) hφ, jetSlope_eq_physical] at hsl
    rw [sourceJet_eq (hd.differentiableAt (by simp)) hφ,
      jetRadicand_eq_physical (hP.differentiableAt (by simp))] at hra
    exact ⟨hP, hsl, hra⟩
  have hUev : ∀ᶠ r in 𝓝 (0, s), ContDiffAt ℝ ∞ (fun x : ℝ × ST ↦ U x.1 x.2) r := by
    have hnear : ∀ᶠ r : ℝ × ST in 𝓝 (0, s), r.2.1 < 0 :=
      continuous_snd.fst.continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [hnear, hQ.continuousAt.eventually (hQ₀.symm ▸ haSmooth)] with r hr h_a
    have hc : ContDiffAt ℝ ∞ (physicalToSimilarity : ST → ST) r.2 :=
      ((contDiffAt_fst.neg.log (neg_pos.mpr hr).ne').neg).prodMk
        ((contDiffAt_fst.neg.inv (neg_pos.mpr hr).ne').smul contDiffAt_snd)
    exact h_a.comp r ((hc.fst.comp r contDiffAt_snd).prodMk
      ((hc.snd.comp r contDiffAt_snd).prodMk contDiffAt_fst))
  have hXD : ∀ᶠ r in 𝓝 (0, s), X r ∈ D := hX.continuousAt.eventually
    (hX₀.symm ▸ hD.mem_nhds hzD)
  have hcut : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (U τ) s ∧ X (τ, s) ∈ D ∧
      ∀ᶠ x in 𝓝 s, U τ x + perturbedGraph h δ ψ φ τ (X (τ, x)) = (physicalToSimilarity x).1 := by
    obtain ⟨J, B, hJ, h0J, hB, hsB, hJB⟩ := mem_nhds_prod_iff'.mp (hUev.and (hXD.and he))
    filter_upwards [hJ.mem_nhds h0J] with τ hτ
    refine ⟨(hJB (show (τ, s) ∈ J ×ˢ B from ⟨hτ, hsB⟩)).1.comp s
      (contDiffAt_const.prodMk contDiffAt_id), (hJB ⟨hτ, hsB⟩).2.1, ?_⟩
    filter_upwards [hB.mem_nhds hsB] with x hx
    exact (hJB (show (τ, x) ∈ J ×ˢ B from ⟨hτ, hx⟩)).2.2
  refine ⟨⟨s, U, D, ht, hD, hX₀, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hU.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  · filter_upwards [hcut, hI.mem_nhds h0I] with τ hτ hi
    exact ⟨hτ.1, fun q hq ↦ (hreg τ hi q hq).1.contDiffWithinAt, hτ.2.1,
      fun q hq ↦ (hreg τ hi q hq).2.1, fun q hq ↦ (hreg τ hi q hq).2.2, hτ.2.2⟩
  · have hsm := sourceWave_smooth_zero p rate hh hψ hφ hv.self_of_nhds hs hm
    have hsm' : ContDiffAt ℝ ∞ (graphCarrierSourceWave p rate h δ ψ φ v) (0, X (0, s)) := by
      rwa [hX₀]
    have hgood : ContDiffAt ℝ (3 : ℕ) (fun r : ℝ × ST ↦
        graphCarrierSourceWave p rate h δ ψ φ v (r.1, X r)) (0, s) :=
      (hsm'.comp (0, s) hpair).of_le (by simp)
    exact hgood
  · have hA := (contDiffAt_physicalGraphMass_sigma p hψ hm hs).1.div
      ((scale_smooth h δ).contDiffAt.comp z contDiffAt_fst) (mul_pos hh (Real.exp_pos _)).ne'
    exact (hA.rpow_const_of_ne (div_pos (mul_pos (Real.exp_pos _)
      (div_pos (Real.sqrt_pos.2 hm) hs)) (mul_pos hh (Real.exp_pos _))).ne').mul
      (contDiffAt_graphCarrierSourceVariation p rate hh hψ hφ hv.self_of_nhds hs hm)
  · obtain ⟨J, B, hJ, h0J, hB, hsB, hJB⟩ := mem_nhds_prod_iff'.mp (hUev.and he)
    have hv' : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ (X (0, x))) :=
      (hX.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually (hX₀.symm ▸ hv)
    have hXD' : ∀ᶠ x in 𝓝 s, X (0, x) ∈ D :=
      (continuousAt_const.prodMk continuousAt_id).eventually hXD
    filter_upwards [hB.mem_nhds hsB, hv', hXD',
      continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with x hx hvx hxD htx
    have hu := (hJB (show ((0 : ℝ), x) ∈ J ×ˢ B from ⟨h0J, hx⟩)).1
    have hux := (hu.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hxe : ∀ᶠ τ in 𝓝 (0 : ℝ), U τ x + perturbedGraph h δ ψ φ τ (X (τ, x)) =
        (physicalToSimilarity x).1 := by
      filter_upwards [hJ.mem_nhds h0J] with τ hτ
      exact (hJB (show (τ, x) ∈ J ×ˢ B from ⟨hτ, hx⟩)).2
    obtain ⟨hψx, hsx, hmx⟩ := hreg 0 h0I _ hxD
    rw [source_at_zero] at hψx hsx hmx
    have hd := source_variation_chain p rate hh hux hψx hφ hvx hsx hmx hxe
    have hc := hd.hasFDerivAt
    have hline : HasFDerivAt (fun (τ : ℝ) ↦ (τ, x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ST)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const x 0)
    have hsimx : ContDiffAt ℝ ∞ (fun r : ℝ × ST ↦ (physicalToSimilarity r.2).2) (0, x) := by
      exact (contDiffAt_snd.fst.neg.inv (neg_pos.mpr htx).ne').smul contDiffAt_snd.snd
    have hcomp := (((sourceWave_smooth_zero p rate hh hψx hφ hvx hsx hmx).comp
      (0, x) (contDiffAt_fst.prodMk (hu.prodMk hsimx))).differentiableAt (by simp)).hasFDerivAt.comp 0 hline
    have heq := DFunLike.congr_fun (hcomp.unique hc) (1 : ℝ)
    change fderiv ℝ (fun r : ℝ × ST ↦ graphCarrierSourceWave p rate h δ ψ φ v (r.1, X r))
      (0, x) (1, 0) = (1 : ℝ) • _ at heq
    rw [one_smul] at heq
    exact heq

open private hasDerivAt_trial_scale from NLW.Acoustic.GraphTrialResidual

private theorem source_clock_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h) {a : ℝ → ℝ} {x : Space} {w v : ℝ}
    (ha : HasDerivAt a (-(acousticScale h δ (a 0) * v) / w) 0) :
    let H := acousticScale h δ (a 0)
    let d := -(H * v) / w
    HasDerivAt (fun τ ↦ graphTrialClock rate h δ (a τ, x))
      ((d • rate, (-δ * H) * d, -v / w), (d, 0)) 0 := by
  intro H d
  have hd := ((ha.smul_const rate).prodMk
    (((hasDerivAt_trial_scale h δ (a 0)).scomp 0 ha).prodMk
      (hasDerivAt_moving_phase_clock hh ha))).prodMk (ha.prodMk (hasDerivAt_const 0 x))
  simpa only [graphTrialClock, H, d, Function.comp_apply, smul_eq_mul,
    mul_comm (-(acousticScale h δ (a 0) * v) / w)] using hd

/-- A common bound on the graph's first two jets and the independent waveform's
first jet bounds the normalized moving-surface lift uniformly in graph time and
initial scale, under the restriction `H ≤ 1`, i.e. `acousticScale h δ z.1 ≤ 1`
(with `H = h * exp(...) > 0`); `C` depends on `p, rate, δ, R, D, ε, μ, B` only. In particular the fast clock does not cost a factor of `H⁻¹`. -/
theorem exists_graphCarrierSourceVariation_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (δ : ℝ) {R D ε μ B : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hμ : 0 < μ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → ∀ {ψ φ : ST → ℝ} {v : Clock E → ℝ} {z : ST},
      ContDiffAt ℝ ∞ ψ z → ContDiff ℝ ∞ φ →
      ContDiffAt ℝ ∞ v (graphTrialClock rate h δ z) →
      ‖z.2‖ ≤ R → acousticScale h δ z.1 ≤ 1 →
      ‖fderiv ℝ ψ z‖ ≤ D → ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ D →
      ε ≤ phaseGraphSlope 1 ψ z → μ ≤ physicalGraphRadicand ψ z →
      ‖v (graphTrialClock rate h δ z)‖ ≤ B → ‖fderiv ℝ v (graphTrialClock rate h δ z)‖ ≤ B →
      ‖graphCarrierSourceVariation p rate h δ ψ φ v z‖ ≤
        C * (‖φ z‖ + ‖fderiv ℝ φ z‖) := by
  obtain ⟨A, hA, hAb⟩ := exists_moving_surface_prefactor_relative_bound
    (R := R) hD hε hμ δ (2 / ((p : ℝ) - 1))
  let K := max 1 (max ‖rate‖ ‖δ‖) / ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨A * (1 + ‖δ‖) * B + B * K, by positivity, ?_⟩
  rintro h hh ψ φ v ⟨t, x⟩ hψ hφ hv hx hH₁ hψ₁ hψ₂ hs hm hv₀ hv₁
  let z : ST := (t, x)
  let H := acousticScale h δ t
  let w := phaseGraphSlope 1 ψ z
  let d := -(H * φ z) / w
  let a (τ : ℝ) := t + τ * d
  let χ (q : ST) := Real.exp (-δ * (q.1 - t)) * φ q
  let j := ‖φ z‖ + ‖fderiv ℝ φ z‖
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hw : 0 < w := hε.trans_le hs
  have hj : 0 ≤ j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha : HasDerivAt a d 0 := by
    simpa only [a, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add t)
  have ha₀ : a 0 = t := by simp only [a, zero_mul, add_zero]
  have hχ : ContDiff ℝ ∞ χ := ((contDiff_fst.sub contDiff_const).const_smul (-δ)).exp.mul hφ
  have hχ₀ : χ z = φ z := by simp only [χ, z, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hχ₁ : ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ (1 + ‖δ‖) * j := by
    let F : ST →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Space
    have hl : HasFDerivAt (fun q : ST ↦ -δ * (q.1 - t)) ((-δ) • F) z :=
      (hasFDerivAt_fst.sub (hasFDerivAt_const t z)).const_smul (-δ) |>.congr_fderiv (by simp [F])
    have hf := hl.exp.mul (hφ.differentiable (by simp) z).hasFDerivAt
    rw [hχ₀, show fderiv ℝ χ z = _ from hf.fderiv]
    change ‖φ z‖ + ‖Real.exp (-δ * (z.1 - t)) • fderiv ℝ φ z +
      φ z • (Real.exp (-δ * (z.1 - t)) • ((-δ) • F))‖ ≤ _
    simp only [show z.1 = t from rfl, sub_self, mul_zero, Real.exp_zero, one_smul]
    have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ Space
    calc
      _ ≤ ‖φ z‖ + (‖fderiv ℝ φ z‖ + ‖φ z‖ * (‖δ‖ * ‖F‖)) := by
        exact add_le_add_right (by
          simpa only [norm_smul, norm_neg] using
            norm_add_le (fderiv ℝ φ z) (φ z • ((-δ) • F))) _
      _ ≤ ‖φ z‖ + (‖fderiv ℝ φ z‖ + ‖φ z‖ * ‖δ‖) := by gcongr; exact (mul_le_of_le_one_right (norm_nonneg _) hF)
      _ ≤ (1 + ‖δ‖) * j := by
        calc
          _ ≤ ‖φ z‖ + (‖fderiv ℝ φ z‖ + ‖φ z‖ * ‖δ‖) + ‖δ‖ * ‖fderiv ℝ φ z‖ :=
            le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by dsimp [j]; ring
  have hχeq (q : ST) : H * χ q = acousticScale h δ q.1 * φ q := by
    dsimp only [H, χ, acousticScale]
    rw [← mul_assoc, mul_assoc h, ← Real.exp_add]
    congr 3
    ring
  have hp (τ : ℝ) : ψ + (τ * H) • χ = perturbedGraph h δ ψ φ τ := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, hχeq, perturbedGraph]
  have haχ : HasDerivAt a (-(acousticScale h δ (a 0) * χ (a 0, x)) /
      phaseGraphSlope 1 ψ (a 0, x)) 0 := by rwa [ha₀, show (t, x) = z from rfl, hχ₀]
  obtain ⟨b, hb, hbB⟩ := hAb hh (a := a) (ψ := ψ) (χ := χ) (y := x) hx
    (by rw [ha₀]; exact hψ.of_le (by simp)) (hχ.contDiffAt.of_le (by simp))
    (by rwa [ha₀]) (by rwa [ha₀]) (by rwa [ha₀]) (by rwa [ha₀]) haχ
  let Amp := graphTrialAmplitude p ψ h δ z
  have hAmp : 0 < Amp := Real.rpow_pos_of_pos (div_pos (mul_pos (Real.exp_pos _)
    (div_pos (Real.sqrt_pos.2 (hμ.trans_le hm)) hw)) hH) _
  have hb' : HasDerivAt (fun τ ↦ graphTrialAmplitude p (perturbedGraph h δ ψ φ τ) h δ (a τ, x))
      (Amp * b) 0 := by
    change HasDerivAt (fun τ ↦ graphTrialAmplitude p (ψ + (τ * acousticScale h δ (a 0)) • χ) h δ (a τ, x))
      (graphTrialAmplitude p (ψ + (0 * acousticScale h δ (a 0)) • χ) h δ (a 0, x) * b) 0 at hb
    simp only [ha₀, ← show H = acousticScale h δ t from rfl, hp, source_at_zero] at hb
    exact hb
  have hbb : ‖b‖ ≤ A * (1 + ‖δ‖) * j := by
    rw [ha₀] at hbB
    exact hbB.trans ((mul_le_mul_of_nonneg_left hχ₁ (mul_nonneg hA hH.le)).trans
      (by calc
        _ = H * (A * (1 + ‖δ‖) * j) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hH₁))
  have haφ : HasDerivAt a (-(acousticScale h δ (a 0) * φ (a 0, x)) /
      phaseGraphSlope 1 ψ (a 0, x)) 0 := by rwa [ha₀]
  let vel : Clock E := ((d • rate, (-δ * H) * d, -φ z / w), (d, 0))
  have hc : HasDerivAt (fun τ ↦ graphTrialClock rate h δ (a τ, x)) vel 0 := by
    simpa only [vel, ha₀] using source_clock_derivative rate hh haφ
  have hφw : ‖φ z‖ / w ≤ j / ε :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hw.le).trans
      (div_le_div_of_nonneg_left hj hε hs)
  have hd : ‖d‖ ≤ j / ε := by
    rw [show d = -(H * φ z) / w from rfl, norm_div, norm_neg, norm_mul, Real.norm_of_nonneg hH.le,
      Real.norm_of_nonneg hw.le, mul_div_assoc]
    exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) hw.le) hH₁).trans hφw
  have hvel : ‖vel‖ ≤ K * j := by
    let k := max 1 (max ‖rate‖ ‖δ‖)
    have hk : 1 ≤ k := le_max_left _ _
    have hkr : ‖rate‖ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hkδ : ‖δ‖ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have hb₀ : j / ε ≤ K * j := by
      calc
        _ ≤ k * (j / ε) := le_mul_of_one_le_left (div_nonneg hj hε.le) hk
        _ = _ := by dsimp [K, k]; ring
    have hb₁ : ‖d • rate‖ ≤ K * j := by
      rw [norm_smul]
      exact (mul_le_mul hd hkr (norm_nonneg _) (div_nonneg hj hε.le)).trans_eq
        (by dsimp [K, k]; ring)
    have hb₂ : ‖(-δ * H) * d‖ ≤ K * j := by
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hH.le]
      exact (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hH₁).trans hkδ) hd
        (norm_nonneg _) (zero_le_one.trans hk)).trans_eq (by dsimp [K, k]; ring)
    have hb₃ : ‖-φ z / w‖ ≤ K * j := by
      rw [norm_div, norm_neg, Real.norm_of_nonneg hw.le]
      exact hφw.trans hb₀
    change ‖((d • rate, (-δ * H) * d, -φ z / w), (d, (0 : Space)))‖ ≤ _
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨hb₁, norm_prod_le_iff.mpr ⟨hb₂, hb₃⟩⟩,
      norm_prod_le_iff.mpr ⟨hd.trans hb₀, by rw [norm_zero]; exact mul_nonneg hK hj⟩⟩
  have hv' : DifferentiableAt ℝ v (graphTrialClock rate h δ (a 0, x)) := by
    rw [ha₀]; exact hv.differentiableAt (by simp)
  have hV := hv'.hasFDerivAt.comp_hasDerivAt 0 hc
  have hdw : DifferentiableAt ℝ (graphCarrierSourceWave p rate h δ ψ φ v) (0, (a 0, x)) := by
    rw [ha₀]
    exact (sourceWave_smooth_zero p rate hh hψ hφ hv hw (hμ.trans_le hm)).differentiableAt (by simp)
  have htest := hdw.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (ha.prodMk (hasDerivAt_const 0 x)))
  have he := htest.unique (hb'.mul hV)
  change fderiv ℝ (graphCarrierSourceWave p rate h δ ψ φ v) (0, (a 0, x)) (1, (d, 0)) = _ at he
  change _ = Amp * b * v (graphTrialClock rate h δ (a 0, x)) +
    graphTrialAmplitude p (perturbedGraph h δ ψ φ 0) h δ (a 0, x) *
      fderiv ℝ v (graphTrialClock rate h δ (a 0, x)) vel at he
  simp only [ha₀, source_at_zero] at he
  change _ = Amp * b * v (graphTrialClock rate h δ z) +
    Amp * fderiv ℝ v (graphTrialClock rate h δ z) vel at he
  unfold graphCarrierSourceVariation
  change ‖fderiv ℝ (graphCarrierSourceWave p rate h δ ψ φ v) (0, z) (1, (d, 0)) / Amp‖ ≤ _
  rw [he, show Amp * b * v (graphTrialClock rate h δ z) +
      Amp * fderiv ℝ v (graphTrialClock rate h δ z) vel =
      Amp * (b * v (graphTrialClock rate h δ z) + fderiv ℝ v (graphTrialClock rate h δ z) vel) by ring,
    mul_div_cancel_left₀ _ hAmp.ne']
  have hbterm : ‖b * v (graphTrialClock rate h δ z)‖ ≤ A * (1 + ‖δ‖) * j * B := by
    rw [norm_mul]
    exact mul_le_mul hbb hv₀ (norm_nonneg _) (by positivity)
  have hvterm : ‖fderiv ℝ v (graphTrialClock rate h δ z) vel‖ ≤ B * (K * j) :=
    ((fderiv ℝ v (graphTrialClock rate h δ z)).le_opNorm vel).trans
      (mul_le_mul hv₁ hvel (norm_nonneg _) hB)
  change _ ≤ (A * (1 + ‖δ‖) * B + B * K) * j
  exact (norm_add_le _ _).trans ((add_le_add hbterm hvterm).trans_eq (by ring))

local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm
local notation "E₀" => WithLp 2 ST
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

private def sourceJets (n : ℕ) (φ : ST → ℝ) (z : ST) : ℝ :=
  ∑ k ∈ Finset.range n, ‖iteratedFDeriv ℝ k φ z‖

private theorem sourceJets_nonneg (n : ℕ) (φ : ST → ℝ) (z : ST) : 0 ≤ sourceJets n φ z :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private theorem sourceJets_mono {n m : ℕ} (h : n ≤ m) (φ : ST → ℝ) (z : ST) :
    sourceJets n φ z ≤ sourceJets m φ z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ ↦ norm_nonneg _)

private theorem sourceJets_two (φ : ST → ℝ) (z : ST) :
    sourceJets 2 φ z = ‖φ z‖ + ‖fderiv ℝ φ z‖ := by
  simp only [sourceJets, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]

private def realSourceLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (h δ γ : ℝ) (ψ φ : ST → ℝ) (v : Clock E → ℝ) (z : ST) : ℝ :=
  Real.exp (γ * z.1) * Real.sqrt (physicalGraphSigma p ψ z) *
    graphCarrierSourceVariation p rate h δ ψ (fun q ↦ Real.exp (-γ * q.1) * φ q) v z

private theorem realSourceLift_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) {h δ γ : ℝ} (hh : 0 < h) {ψ φ : ST → ℝ} {v : Clock E → ℝ}
    {Ω : Set ST} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hφ : ContDiff ℝ ∞ φ)
    (hv : ∀ q ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q))
    (hs : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z) (hm : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) :
    ContDiffOn ℝ ∞ (realSourceLift p rate h δ γ ψ φ v) Ω := by
  intro z hz
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hσ : 0 < physicalGraphSigma p ψ z := mul_pos
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 (hm z hz)) (hs z hz)) _))
      (hs z hz)
  exact (((contDiffAt_fst.const_smul γ).exp.mul
    ((contDiffAt_physicalGraphMass_sigma p hψz (hm z hz) (hs z hz)).2.sqrt hσ.ne')).mul
    (contDiffAt_graphCarrierSourceVariation p rate hh hψz ((contDiff_fst.const_smul (-γ)).exp.mul hφ)
      (hv z hz) (hs z hz) (hm z hz))).contDiffWithinAt

/-- In the proof of Lemma 8.3, the real evaluated comparison, applied to actual inverse variations,
supplies the complex Sobolev forward lift. This statement uses only the observation set for the
forward error. -/
theorem exists_graph_carrier_source_lift_of_evaluated_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (δ γ : ℝ) {R D ε μ B S C : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hμ : 0 < μ) (hB : 0 ≤ B) (hS : 0 ≤ S) (hC : 0 ≤ C) :
    ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → ∀ {ψ : ST → ℝ} {v : Clock E → ℝ}
      {Ω : Set ST} {K : Set CT}, IsOpen Ω → K ⊆ chart ⁻¹' Ω →
      ContDiffOn ℝ ∞ ψ Ω →
      (∀ z ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ z)) →
      (∀ z ∈ Ω, ‖z.2‖ ≤ R ∧ acousticScale h δ z.1 ≤ 1 ∧
        ‖fderiv ℝ ψ z‖ ≤ D ∧ ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ D ∧
        ε ≤ phaseGraphSlope 1 ψ z ∧ μ ≤ physicalGraphRadicand ψ z ∧
        ‖v (graphTrialClock rate h δ z)‖ ≤ B ∧ ‖fderiv ℝ v (graphTrialClock rate h δ z)‖ ≤ B ∧
        Real.sqrt (physicalGraphSigma p ψ z) ≤ S) →
      ∀ (g θ : ℝ → ℝ),
      let V := v ∘ graphTrialClock rate h δ
      let s (z : ST) := Real.sqrt (physicalGraphSigma p ψ z)
      let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
      (∀ x ∈ K, ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → ∀ J : ST → ℝ,
        GraphCarrierInverseVariation p rate h δ ψ (fun q ↦ Real.exp (-γ * q.1) * φ q) v (chart x) J →
        let Z (q : ST) := Real.exp (γ * q.1) * s q * J q
        ‖Real.exp (γ * x.1) * graphTrialSlowConjugated p ψ V h δ
            (fun q ↦ Real.exp (-(γ * q.1)) * Z q) (chart x) -
          g (θ x.1) * (s (chart x) * L φ (chart x))‖ ≤ C * acousticScale h δ x.1 *
            (s (chart x) * ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j φ (chart x)‖)) →
      ∀ a : SchwartzMap E₀ ℂ,
        let φ₁ : ST → ℝ := Complex.reCLM ∘ a ∘ liftST
        let φ₂ : ST → ℝ := Complex.imCLM ∘ a ∘ liftST
        let T (x : CT) := ∑ j ∈ Finset.range 42,
          (‖iteratedFDeriv ℝ j φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ j φ₂ (chart x)‖)
        let fₐ (x : CT) : ℂ := ⟨s (chart x) * L φ₁ (chart x), s (chart x) * L φ₂ (chart x)⟩
        ∃ Z : ST → ℂ, ContDiffOn ℝ ∞ Z Ω ∧
          (∀ x ∈ chart ⁻¹' Ω, ‖Z (chart x)‖ ≤ M * T x) ∧
          let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart -
            (fun x ↦ g (θ x.1) • fₐ x)
          ∀ x ∈ K, ‖e x‖ ≤ (C * S) * acousticScale h δ x.1 * ‖T x‖ := by
  obtain ⟨A, hA, hAb⟩ := exists_graphCarrierSourceVariation_bound p rate δ
    (R := R) hD hε hμ hB
  obtain ⟨U, hU, hUb⟩ := exists_exp_mul_sum_norm_iteratedFDeriv_carrier_test_le γ
  refine ⟨S * A * U, by positivity, ?_⟩
  intro h hh ψ v Ω K hΩ hK hψ hv hb g θ V s L herr a φ₁ φ₂ T fₐ
  have hs (z : ST) (hz : z ∈ Ω) := hε.trans_le (hb z hz).2.2.2.2.1
  have hm (z : ST) (hz : z ∈ Ω) := hμ.trans_le (hb z hz).2.2.2.2.2.1
  let zLift (φ : ST → ℝ) := realSourceLift p rate h δ γ ψ φ v
  have hφ₁ : ContDiff ℝ ∞ φ₁ := Complex.reCLM.contDiff.comp ((a.smooth ⊤).comp (ContinuousLinearEquiv.contDiff liftST))
  have hφ₂ : ContDiff ℝ ∞ φ₂ := Complex.imCLM.contDiff.comp ((a.smooth ⊤).comp (ContinuousLinearEquiv.contDiff liftST))
  have hSmooth (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) :=
    realSourceLift_contDiffOn p rate hh hΩ hψ hφ hv hs hm (γ := γ)
  have hd (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ST) (hz : z ∈ Ω) :
      ‖zLift φ z‖ ≤ (S * A * U) * sourceJets 42 φ z := by
    obtain ⟨hy, hH, hj₁, hj₂, hsl, hra, hv₀, hv₁, hsz⟩ := hb z hz
    let χ : ST → ℝ := fun q ↦ Real.exp (-γ * q.1) * φ q
    have hχ : ContDiff ℝ ∞ χ := (contDiff_fst.const_smul (-γ)).exp.mul hφ
    have hJ := hAb hh (hψ.contDiffAt (hΩ.mem_nhds hz)) hχ (hv z hz) hy hH hj₁ hj₂ hsl hra hv₀ hv₁
    have hj : ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ sourceJets 4 χ z :=
      (sourceJets_two χ z).symm.le.trans (sourceJets_mono (by decide : 2 ≤ 4) χ z)
    have hweight : Real.exp (γ * z.1) * sourceJets 4 χ z ≤ U * sourceJets 4 φ z := hUb φ hφ z
    change ‖Real.exp (γ * z.1) * s z * _‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.exp (γ * z.1) * S * (A * sourceJets 4 χ z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsz (Real.exp_pos _).le)
          (hJ.trans (mul_le_mul_of_nonneg_left hj hA)) (norm_nonneg _) (by positivity)
      _ = (S * A) * (Real.exp (γ * z.1) * sourceJets 4 χ z) := by ring
      _ ≤ (S * A) * (U * sourceJets 4 φ z) := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = (S * A * U) * sourceJets 4 φ z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sourceJets_mono (by decide) φ z) (by positivity)
  let Z (z : ST) : ℂ := ⟨zLift φ₁ z, zLift φ₂ z⟩
  have hZ' : Z = fun z ↦ Complex.ofRealCLM (zLift φ₁ z) + Complex.I * Complex.ofRealCLM (zLift φ₂ z) := by
    funext z
    apply Complex.ext <;> simp [Z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hZ : ContDiffOn ℝ ∞ Z Ω := by
    rw [hZ']
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hSmooth φ₁ hφ₁)).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hSmooth φ₂ hφ₂)))
  have hT (x : CT) : T x = sourceJets 42 φ₁ (chart x) + sourceJets 42 φ₂ (chart x) :=
    Finset.sum_add_distrib
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro x hx
    rw [hT, mul_add]
    exact (Complex.norm_le_abs_re_add_abs_im (Z (chart x))).trans
      (add_le_add (hd φ₁ hφ₁ _ hx) (hd φ₂ hφ₂ _ hx))
  · intro e' x hx
    have hz := hK hx
    have hreal (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) :
        ‖Real.exp (γ * x.1) * graphTrialSlowConjugated p ψ V h δ
            (fun q ↦ Real.exp (-(γ * q.1)) * zLift φ q) (chart x) -
          g (θ x.1) * (s (chart x) * L φ (chart x))‖ ≤
          (C * S) * acousticScale h δ x.1 * sourceJets 42 φ (chart x) := by
      let χ : ST → ℝ := fun q ↦ Real.exp (-γ * q.1) * φ q
      have hn : ∀ᶠ q in 𝓝 (chart x), q ∈ Ω := hΩ.mem_nhds hz
      obtain ⟨J⟩ := nonempty_graphCarrierInverseVariation_source p rate hh
        (hn.mono fun q hq ↦ hψ.contDiffAt (hΩ.mem_nhds hq))
        (show ContDiff ℝ ∞ χ from (contDiff_fst.const_smul (-γ)).exp.mul hφ)
        (hn.mono fun q hq ↦ hv q hq) (hs _ hz) (hm _ hz)
      refine (herr x hx φ hφ _ J).trans ?_
      calc
        _ ≤ C * acousticScale h δ x.1 * (S * sourceJets 42 φ (chart x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hb _ hz).2.2.2.2.2.2.2.2
            (sourceJets_mono (by decide : 4 ≤ 42) φ _) (sourceJets_nonneg _ _ _) hS)
            (mul_nonneg hC (mul_pos hh (Real.exp_pos _)).le)
        _ = _ := by ring
    let e := (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart -
      (fun x ↦ g (θ x.1) • fₐ x)) x
    have ht : (chart x).1 = x.1 := rfl
    have he₁ : ‖e.re‖ ≤ (C * S) * acousticScale h δ x.1 * sourceJets 42 φ₁ (chart x) := by
      simpa only [e, Z, fₐ, Function.comp_apply, Pi.sub_apply, Complex.sub_re,
        graphTrialComplexShiftedSlowConjugated, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ht] using hreal φ₁ hφ₁
    have he₂ : ‖e.im‖ ≤ (C * S) * acousticScale h δ x.1 * sourceJets 42 φ₂ (chart x) := by
      simpa only [e, Z, fₐ, Function.comp_apply, Pi.sub_apply, Complex.sub_im,
        graphTrialComplexShiftedSlowConjugated, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ht] using hreal φ₂ hφ₂
    change ‖e‖ ≤ _
    rw [hT, Real.norm_of_nonneg (add_nonneg (sourceJets_nonneg _ _ _) (sourceJets_nonneg _ _ _)), mul_add]
    exact (Complex.norm_le_abs_re_add_abs_im e).trans (add_le_add he₁ he₂)

/-- The square root of the trial density is bounded on a bounded first-jet set
with positive slope and mass margins. There is no absolute-time factor. -/
theorem exists_sqrt_physicalGraphSigma_bound (p : ℕ) (R D : ℝ) {ε μ : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) : ∃ S ≥ (0 : ℝ), ∀ {ψ : ST → ℝ} {z : ST}, DifferentiableAt ℝ ψ z →
      ‖z.2‖ ≤ R → ‖ψ z‖ ≤ D → ‖fderiv ℝ ψ z‖ ≤ D →
      ε ≤ phaseGraphSlope 1 ψ z → μ ≤ physicalGraphRadicand ψ z →
      Real.sqrt (physicalGraphSigma p ψ z) ≤ S := by
  let α := 2 / ((p : ℝ) - 1)
  let Q := Metric.closedBall (0 : ℝ × Jet) (max R D) ∩ {q | ε ≤ jetSlope q.2 ∧ μ ≤ jetRadicand q.2}
  let f (q : ℝ × Jet) := Real.sqrt (trialDensitySigma α q.1
    (Real.sqrt (jetRadicand q.2) / jetSlope q.2) (jetSlope q.2))
  have hsC : Continuous (fun q : ℝ × Jet ↦ jetSlope q.2) := contDiff_jetSlope.continuous.comp continuous_snd
  have hrC : Continuous (fun q : ℝ × Jet ↦ jetRadicand q.2) := contDiff_jetRadicand.continuous.comp continuous_snd
  have hQ : IsCompact Q := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const hsC).inter (isClosed_le continuous_const hrC))
  have hf : ContinuousOn f Q := by
    intro q hq
    have hw := hε.trans_le hq.2.1
    have hr := hμ.trans_le hq.2.2
    have hquo := hrC.sqrt.continuousAt.div hsC.continuousAt hw.ne'
    have hexp : Continuous (fun q : ℝ × Jet ↦ Real.exp (-2 * (1 - α) * q.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact (((hexp.continuousAt.mul
      (hquo.rpow_const (Or.inl (div_pos (Real.sqrt_pos.2 hr) hw).ne'))).mul hsC.continuousAt).sqrt).continuousWithinAt
  obtain ⟨S, hS⟩ := hQ.bddAbove_image hf
  refine ⟨max S 0, le_max_right _ _, ?_⟩
  intro ψ z hψ hx hψ₀ hψ₁ hs hm
  let q : ℝ × Jet := (ψ z, z.2, fderiv ℝ ψ z)
  have hq : q ∈ Q := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨hψ₀.trans (le_max_right ..), hx.trans (le_max_left ..), hψ₁.trans (le_max_right ..)⟩
    · change ε ≤ jetSlope (z.2, fderiv ℝ ψ z) ∧ μ ≤ jetRadicand (z.2, fderiv ℝ ψ z)
      rw [jetSlope_eq_physical, jetRadicand_eq_physical hψ]
      exact ⟨hs, hm⟩
  have he : f q = Real.sqrt (physicalGraphSigma p ψ z) := by
    dsimp only [f, q, physicalGraphSigma]
    rw [jetSlope_eq_physical, jetRadicand_eq_physical hψ]
  exact (he ▸ hS (mem_image_of_mem f hq)).trans (le_max_left _ _)

open private InputJets inputJets_waveQuotient from NLW.Acoustic.GraphTrialResidualGrowth

section Waveform

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]
  [FiniteDimensional ℝ W]

/-- The factor `H²` in the waveform cancels the `H⁻¹` from undoing the
logarithmic scale derivative. The independent waveform has a uniform first jet. -/
theorem exists_graph_trial_smoothed_profile_first_jet_bound
    (Q : (E × ℝ) × ST →L[ℝ] W) {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPBd : ∀ k ≤ 1, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ C)
    (hw : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1 : ℕ) (wave i))
    (hwBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 1, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ q : Clock E, q.1.2.1 ∈ Ioc (0 : ℝ) 1 →
      ‖graphTrialSmoothedProfile Q P wave q‖ ≤ B ∧
      ‖fderiv ℝ (graphTrialSmoothedProfile Q P wave) q‖ ≤ B := by
  let I := Ioc (0 : ℝ) 1 ×ˢ (univ : Set W)
  let F (r : ℝ × W) := trialSmoothedWaveQuotient wave (Real.exp r.1) r.2
  have hj := inputJets_waveQuotient (I := I) (H := fun i ↦ i.val.1) (y := fun i ↦ i.val.2)
    (fun i ↦ i.property.1) 1 hw hwBd
  change InputJets _ _ 1 (fun _ ↦ F) at hj
  obtain ⟨A₀, hA₀, hA₀b⟩ := hj.2 0
  obtain ⟨A₁, hA₁, hA₁b⟩ := hj.2 1
  obtain ⟨P₀, hP₀⟩ := hPBd 0 (by decide)
  obtain ⟨P₁, hP₁⟩ := hPBd 1 (by decide)
  have hP₀' (x : W) : ‖P x‖ ≤ P₀ := by simpa only [norm_iteratedFDeriv_zero] using hP₀ x
  have hP₁' (x : W) : ‖fderiv ℝ P x‖ ≤ P₁ := by simpa only [norm_iteratedFDeriv_one] using hP₁ x
  let H : Clock E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (E × ℝ × ℝ) ST))
  let Y : Clock E →L[ℝ] W := Q.comp
    (((ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ)))).comp
      (ContinuousLinearMap.fst ℝ (E × ℝ × ℝ) ST) |>.prod (ContinuousLinearMap.snd ℝ (E × ℝ × ℝ) ST))
  let B₁ := max P₁ 0 * ‖Y‖ + (2 * ‖H‖ * A₀ + A₁ * (‖H‖ + ‖Y‖))
  refine ⟨max (P₀ + A₀) B₁, (by positivity : 0 ≤ B₁).trans (le_max_right _ _), ?_⟩
  intro q hq
  let i : I := ⟨(H q, Y q), hq, mem_univ _⟩
  let r := (Real.log (H q), Y q)
  have hF : ContDiffAt ℝ ∞ F r := hj.1 i
  have hF₀ : ‖F r‖ ≤ A₀ := by simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hA₀b i
  have hF₁ : ‖fderiv ℝ F r‖ ≤ A₁ := by simpa only [norm_iteratedFDeriv_one, Nat.sub_self, pow_zero, mul_one] using hA₁b i
  have hh : H q ∈ Ioc (0 : ℝ) 1 := hq
  have he : graphTrialSmoothedProfile Q P wave =ᶠ[𝓝 q]
      fun s ↦ P (Y s) + (H s) ^ 2 * F (Real.log (H s), Y s) := by
    filter_upwards [H.continuous.continuousAt.eventually (lt_mem_nhds hh.1)] with s hs
    have h := (div_eq_iff (pow_ne_zero 2 hs.ne')).mp (trialSmoothedWave_sub_div P wave hs (Y s))
    change trialSmoothedWave P wave (H s) (Y s) = _
    dsimp only [F]
    rw [Real.exp_log hs, ← mul_comm (trialSmoothedWaveQuotient wave (H s) (Y s)), ← h, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [he.eq_of_nhds]
    refine (norm_add_le _ _).trans ((add_le_add (hP₀' _) ?_).trans (le_max_left _ _))
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hh.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans hF₀
  let L : Clock E →L[ℝ] ℝ × W := ((H q)⁻¹ • H).prod Y
  have hL : HasFDerivAt (fun s ↦ (Real.log (H s), Y s)) L q :=
    (H.hasFDerivAt.log hh.1.ne').prodMk Y.hasFDerivAt
  have hPD := (hP.differentiable (by simp) (Y q)).hasFDerivAt.comp q Y.hasFDerivAt
  have hFD := (hF.differentiableAt (by simp)).hasFDerivAt.comp q hL
  have hDer := (hPD.add ((H.hasFDerivAt.pow 2).mul hFD)).congr_of_eventuallyEq he
  rw [hDer.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ ((by positivity : 0 ≤ B₁).trans (le_max_right _ _))
  intro u
  change ‖fderiv ℝ P (Y q) (Y u) +
    ((H q) ^ 2 * fderiv ℝ F r (L u) + F r * (((2 : ℕ) • (H q) ^ 1) * H u))‖ ≤ _
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  have hLn : ‖(H q) ^ 2 • L u‖ ≤ (‖H‖ + ‖Y‖) * ‖u‖ := by
    have hHs : (H q) ^ 2 * ((H q)⁻¹ * H u) = H q * H u := by
      rw [pow_two, mul_assoc, ← mul_assoc (H q) (H q)⁻¹, mul_inv_cancel₀ hh.1.ne', one_mul]
    change ‖((H q) ^ 2 * ((H q)⁻¹ * H u), (H q) ^ 2 • Y u)‖ ≤ _
    rw [hHs]
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [norm_mul, Real.norm_of_nonneg hh.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans
        ((H.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))
    · rw [norm_smul, norm_pow, Real.norm_of_nonneg hh.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans
        ((Y.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)))
  have h1 : ‖fderiv ℝ P (Y q) (Y u)‖ ≤ max P₁ 0 * (‖Y‖ * ‖u‖) :=
    ((fderiv ℝ P (Y q)).le_opNorm _).trans
      (mul_le_mul ((hP₁' _).trans (le_max_left _ _)) (Y.le_opNorm u) (norm_nonneg _) (le_max_right _ _))
  have h2 : ‖(H q) ^ 2 * fderiv ℝ F r (L u)‖ ≤ A₁ * ((‖H‖ + ‖Y‖) * ‖u‖) := by
    rw [← smul_eq_mul, ← map_smul]
    exact ((fderiv ℝ F r).le_opNorm _).trans (mul_le_mul hF₁ hLn (norm_nonneg _) hA₁)
  have h3 : ‖F r * ((2 : ℝ) * (H q) ^ 1 * H u)‖ ≤ A₀ * (2 * (‖H‖ * ‖u‖)) := by
    rw [norm_mul, norm_mul, norm_mul, pow_one, Real.norm_of_nonneg hh.1.le, Real.norm_of_nonneg zero_le_two]
    refine mul_le_mul hF₀ (mul_le_mul ?_ (H.le_opNorm u) (norm_nonneg _) zero_le_two) (mul_nonneg (mul_nonneg zero_le_two hh.1.le) (norm_nonneg _)) hA₀
    exact mul_le_of_le_one_right zero_le_two hh.2
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3))).trans ?_)
  rw [show max P₁ 0 * (‖Y‖ * ‖u‖) + (A₁ * ((‖H‖ + ‖Y‖) * ‖u‖) + A₀ * (2 * (‖H‖ * ‖u‖))) =
      B₁ * ‖u‖ by dsimp only [B₁]; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Waveform

section Smoothed

open MeasureTheory

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The source lift in the proof of Lemma 8.3 (Section 8.2), for the realized smoothed graph and
waveform. The constants are chosen before the starting scale and the observation set. For use with
an extended adjoint operator the observation set must still be inside its coefficient plateau; this
theorem compares the unextended forward operator, not the operator with transition coefficients. -/
theorem exists_graph_trial_smoothed_carrier_source_lift
    {p : ℕ} (hp : 1 < p) (rate : E) (γ : ℝ) {δ t₀ R b ε μ : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hε : 0 < ε) (hμ : 0 < μ)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let v := graphTrialSmoothedProfile Q P wave
    let clockDomain := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ clockDomain, ε ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ clockDomain, μ ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ clockDomain, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ v q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ {Ω : Set ST} {K : Set CT},
      IsOpen Ω → Ω ⊆ Ioi t₀ ×ˢ Metric.ball (0 : Space) R → K ⊆ chart ⁻¹' Ω →
      (∀ x ∈ K, 0 ≤ x.1) → (∀ z ∈ Ω, acousticScale h δ z.1 ≤ b) →
      let ψ (z : ST) := Ψ ((z.1 • rate, acousticScale h δ z.1), z)
      let V := v ∘ graphTrialClock rate h δ
      let s (z : ST) := Real.sqrt (physicalGraphSigma p ψ z)
      let A := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
      ∀ a : SchwartzMap E₀ ℂ,
        let φ₁ : ST → ℝ := Complex.reCLM ∘ a ∘ liftST
        let φ₂ : ST → ℝ := Complex.imCLM ∘ a ∘ liftST
        let T (x : CT) := ∑ j ∈ Finset.range 42,
          (‖iteratedFDeriv ℝ j φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ j φ₂ (chart x)‖)
        let fₐ (x : CT) : ℂ := ⟨s (chart x) * A φ₁ (chart x), s (chart x) * A φ₂ (chart x)⟩
        ∃ Z : ST → ℂ, ContDiffOn ℝ ∞ Z Ω ∧
          (∀ x ∈ chart ⁻¹' Ω, ‖Z (chart x)‖ ≤ M * T x) ∧
          let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart -
            (fun x ↦ deriv P₀ (acousticFastPhase h δ x.1) • fₐ x)
          ∀ x ∈ K, ‖e x‖ ≤ C * acousticScale h δ x.1 * ‖T x‖ := by
  intro Ψ v clockDomain hs hm hcancel
  obtain ⟨C, hC, hrem⟩ := exists_graph_trial_smoothed_shifted_forward_remainder
    hp rate γ hδ hR hb hε hμ L Q hbase hbaseBd hcorr hcorrBd hP hPBd hP₀ hPchart hwave hwaveBd
    hs hm hcancel
  have hcoeff (i : ℕ) (hi : i ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr i) ∧
      ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr i) y‖ ≤ B := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [trialGraphCoefficient, ite_true] using And.intro hbase hbaseBd
    · have hne : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hne] using And.intro (hcorr i hi) (hcorrBd i hi)
  obtain ⟨hψSmooth, hj⟩ := exists_graph_trial_uniform_joint_bounds rate δ L 3
    (fun i hi ↦ (hcoeff i hi).1) (fun i hi ↦ (hcoeff i hi).2)
  obtain ⟨D₀, hD₀, hJ₀⟩ := hj 0 (by decide)
  obtain ⟨D₁, hD₁, hJ₁⟩ := hj 1 (by decide)
  obtain ⟨D₂, hD₂, hJ₂⟩ := hj 2 (by decide)
  let D := max D₀ (max D₁ D₂)
  have hD : 0 ≤ D := hD₀.trans (le_max_left _ _)
  obtain ⟨B, hB, hVB⟩ := exists_graph_trial_smoothed_profile_first_jet_bound Q hP
    (fun k _ ↦ hPBd k) (fun i hi ↦ (hwave i hi).of_le (by norm_num))
    (fun i hi k hk ↦ hwaveBd i hi k (hk.trans (by decide)))
  obtain ⟨S, hS, hσ⟩ := exists_sqrt_physicalGraphSigma_bound p R D hε hμ
  obtain ⟨M, hM, hLift⟩ := exists_graph_carrier_source_lift_of_evaluated_remainder
    p rate δ γ (R := R) hD hε hμ hB hS hC
  refine ⟨M, hM, C * S, mul_nonneg hC hS, ?_⟩
  intro h hh Ω K hΩ hΩR hK ht hscale ψ V s A
  have hdom (z : ST) (hz : z ∈ Ω) : graphTrialClock rate h δ z ∈ clockDomain :=
    ⟨(hΩR hz).1, ⟨mul_pos hh (Real.exp_pos _), hscale z hz⟩, (hΩR hz).2⟩
  have hψ : ContDiff ℝ ∞ ψ := hψSmooth h hh
  have hv (q : ST) (_ : q ∈ Ω) : ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q) :=
    contDiffAt_graphTrialSmoothedProfile_of_pos Q hP (fun i hi ↦ (hwave i hi).continuous)
      (mul_pos hh (Real.exp_pos _))
  have hBounds (z : ST) (hz : z ∈ Ω) : ‖z.2‖ ≤ R ∧ acousticScale h δ z.1 ≤ 1 ∧
      ‖fderiv ℝ ψ z‖ ≤ D ∧ ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ D ∧
      ε ≤ phaseGraphSlope 1 ψ z ∧ μ ≤ physicalGraphRadicand ψ z ∧
      ‖v (graphTrialClock rate h δ z)‖ ≤ B ∧ ‖fderiv ℝ v (graphTrialClock rate h δ z)‖ ≤ B ∧ s z ≤ S := by
    have hy : ‖z.2‖ ≤ R := by
      have hz' := (hΩR hz).2
      rw [Metric.mem_ball, dist_zero_right] at hz'
      exact hz'.le
    have hH := (hscale z hz).trans hb
    have h₀ : ‖ψ z‖ ≤ D := ((norm_iteratedFDeriv_zero ..).symm.le.trans (hJ₀ h hh z hH)).trans (le_max_left _ _)
    have h₁ : ‖fderiv ℝ ψ z‖ ≤ D := ((norm_iteratedFDeriv_one ..).symm.le.trans (hJ₁ h hh z hH)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have he : ‖fderiv ℝ (fderiv ℝ ψ) z‖ = ‖iteratedFDeriv ℝ 2 ψ z‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have h₂ : ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ D := he.le.trans ((hJ₂ h hh z hH).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    have hs' := hs _ (hdom z hz)
    have hm' := hm _ (hdom z hz)
    rw [graphTrialAnchoredGraph_at_clock] at hs' hm'
    obtain ⟨hv₀, hv₁⟩ := hVB (graphTrialClock rate h δ z) ⟨mul_pos hh (Real.exp_pos _), hH⟩
    exact ⟨hy, hH, h₁, h₂, hs', hm', hv₀, hv₁, hσ (hψ.differentiable (by simp) z) hy h₀ h₁ hs' hm'⟩
  apply hLift hh hΩ hK hψ.contDiffOn hv hBounds (deriv P₀) (acousticFastPhase h δ)
  intro x hx φ hφ J hJ
  have hz := hK hx
  exact hrem h hh (chart x).1 (hΩR hz).1 (ht x hx) (chart x).2 (hΩR hz).2
    (hscale _ hz) φ hφ J hJ

end Smoothed

section Realized

open MeasureTheory Metric
open scoped RealInnerProductSpace

variable {G W : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

local notation "Angles" => (ℝ × ℝ)
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- The realized graph supplies the Sobolev forward lift, uniformly on smaller cylinders, for the
proof of Lemma 8.3, after shrinking the initial scale by the residual's scale cap. The waveform
derivative is the oscillator velocity recorded in the realized trial data. -/
theorem exists_graph_join_realized_carrier_source_lift
    {p : ℕ} (hp : 1 < p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M₀ t₀ h₀ b μ γ : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M₀)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M₀ P g corr wave t₀ h₀ b μ) :
    ∃ h₁ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₁,
      ∃ graph : RegularGraphTrial h δ t₀, graph.r = r ∧ graph.P = P ∧
        graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
          (trialBallCoefficientExtension eG 2060 R base)
          (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
          ((z.1 • rate, acousticScale h δ z.1), z)) ∧
        graph.V = graphTrialSmoothedProfile (graphTrialBallWaveChart eW) (P ∘ graphTrialBallFastAngle eW)
          (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘ graphTrialClock rate h δ ∧
      (∀ {Ω : Set ST} {K : Set CT}, IsOpen Ω → Ω ⊆ Ioi t₀ ×ˢ ball (0 : Space) r →
        K ⊆ chart ⁻¹' Ω → (∀ x ∈ K, 0 ≤ x.1) →
        ∀ a : SchwartzMap E₀ ℂ,
          let φ₁ : ST → ℝ := Complex.reCLM ∘ a ∘ liftST
          let φ₂ : ST → ℝ := Complex.imCLM ∘ a ∘ liftST
          let T (x : CT) := ∑ j ∈ Finset.range 42,
            (‖iteratedFDeriv ℝ j φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ j φ₂ (chart x)‖)
          let fₐ (x : CT) : ℂ :=
            let z := chart x
            let s := Real.sqrt (physicalGraphSigma p graph.ψ z)
            let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) graph.ψ
            ⟨s * L φ₁ z, s * L φ₂ z⟩
          ∃ Z : ST → ℂ, ContDiffOn ℝ ∞ Z Ω ∧
            (∀ x ∈ chart ⁻¹' Ω, ‖Z (chart x)‖ ≤ M * T x) ∧
            let e := graphTrialComplexShiftedSlowConjugated p graph.ψ graph.V h δ γ Z ∘ chart -
              (fun x ↦ g (acousticFastPhase h δ x.1) • fₐ x)
            ∀ x ∈ K, ‖e x‖ ≤ C * acousticScale h δ x.1 * ‖T x‖) ∧
      ∀ {r₁ D₁ : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ < r) {w₁ : CT → ℂ},
        ContDiff ℝ ∞ w₁ → ∀ (hwc : HasCompactSupport w₁),
        tsupport w₁ ⊆ chart ⁻¹' (Ioi t₀ ×ˢ ball (0 : Space) r₁) →
        (∀ x ∈ tsupport w₁, 0 ≤ x.1) →
        ∀ (F : SchwartzMap E₀ ℂ), HasCompactSupport (F : E₀ → ℂ) →
        ∀ (u : Lp ℂ 2 (volume : Measure E₀)) (hu : MemLp (carrierWeightedFourier 41 u) 2 volume),
          ‖hu.toLp _‖ ≤ D₁ * ‖carrierSchwartzWeightedFourier F‖ →
          let cart := graphTrialProductChart ∘ (@WithLp.ofLp 2 ST)
          let K := tsupport w₁
          let A := graphBasicPhysicalOperator t₀ hr₁ hr₁r p graph.ψ graph.V (acousticScale h δ)
            (P ∘ acousticFastPhase h δ) (graphTrialDensityRate p δ + γ) w₁
          ∀ (hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST))
            (cart ⁻¹' K)),
          let hF : MemLp ((cart ⁻¹' K).indicator ((fun x : CT ↦ F (liftST (chart x))) ∘ cart)) 2 volume :=
            memLp_graph_carrier_localized_source F hwc
          (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hwc)
              (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + γ) graph.ψ hB j)
              (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
                u hu)) = hF.toLp _ →
          ‖∫ x : E₀, inner ℂ (w₁ (cart x)) (g (acousticFastPhase h δ (WithLp.ofLp x).1) • F x)‖ ≤
            graphCarrierPhysicalJetConstant * (D₁ * ‖carrierSchwartzWeightedFourier F‖) *
              (M * scalarL2Norm A + C * h * scalarL2Norm w₁) := by
  obtain ⟨hPC, _, _, _, hP, hg, _, _, hleast, _, _, _, hBeq, _, _, _, _, hGjet, hGB,
    hWjet, hWB, _, _, _, _, hPCw, hPBw, hPchart, _, _, ht₀, hh₀, hb, hb₁, _, _, _, _, _, _,
    hanchor, hcancel, hrealize⟩ := hData
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  have hBC : ContDiff ℝ (1101 : ℕ) Bext := by
    simpa only [trialGraphCoefficient, ite_true] using hGjet 0 (Finset.mem_insert_self _ _)
  have hBB (k : ℕ) (hk : k ≤ 1101) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ k Bext x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hGB 0 (Finset.mem_insert_self _ _) k hk
  have hFext (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C := by
    have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hi' : i ∈ insert 0 (Finset.Icc 2 199) := Finset.mem_insert_of_mem hi
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using And.intro (hGjet i hi') (hGB i hi')
  obtain ⟨bR, hbR, hbR₁, hres⟩ :=
    exists_graph_trial_ball_join_residual_jets hp rate δ eG eW base corr wave hPC hleast.1.2 hP hg
      hr hrR (le_refl r) hε hw hbase hBeq hBC hBB hFext (fun i hi ↦ ⟨hWjet i hi, hWB i hi⟩)
      (fun η a θ z hz ↦ ⟨(hcancel η a θ z hz).1, (hcancel η a θ z hz).2.2⟩)
  obtain ⟨D, J, hD, _, _, hres₀, _⟩ := hres 1 zero_lt_one
  let b' := min b bR
  have hb' : 0 < b' := lt_min hb hbR
  let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
  let V := graphTrialSmoothedProfile Q Pwave Uext
  let Λ := {q : Clock Angles | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b' ∧ q.2.2 ∈ ball 0 r}
  have ha (q : Clock Angles) (hq : q ∈ Λ) :
      (w / 2 ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2 ∧
        phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2 ≤ M₀ + 1) ∧
      (ε / 2) ^ 2 ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2 := by
    rcases q with ⟨⟨η, H, θ⟩, a, x⟩
    exact hanchor η a θ x hq.2.2 H ⟨hq.2.1.1, hq.2.1.2.trans (min_le_left _ _)⟩
  have hR₀ (q : Clock Angles) (hq : q ∈ Λ) (ht : 0 ≤ q.2.1) :
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ D 0 * q.1.2.1 ^ 201 := by
    rcases q with ⟨⟨η, H, θ⟩, a, x⟩
    simpa only [norm_iteratedFDeriv_zero] using hres₀ a ht H
      ⟨hq.2.1.1, hq.2.1.2.trans (min_le_right _ _)⟩ η θ 0 (by decide) x hq.2.2
  obtain ⟨M, hM, C, hC, hlift⟩ := exists_graph_trial_smoothed_carrier_source_lift
    (b := b') (t₀ := t₀) hp rate γ hδ hr.le ((min_le_left _ _).trans hb₁)
    (half_pos hw) (sq_pos_of_pos (half_pos hε)) L Q
    (hBC.of_le (by norm_num)) (fun k hk ↦ hBB k (hk.trans (by decide)))
    (fun i hi ↦ (hFext i hi).1.of_le (by norm_num))
    (fun i hi k hk ↦ (hFext i hi).2 k (hk.trans (by decide)))
    hPCw hPBw (fun t ↦ (hP t).differentiableAt) hPchart
    (fun i hi ↦ (hWjet i hi).of_le (by norm_num)) (fun i hi k hk ↦ hWB i hi k (hk.trans (by decide)))
    (fun q hq ↦ (ha q hq).1.1) (fun q hq ↦ (ha q hq).2) ⟨D 0, hD 0, hR₀⟩
  refine ⟨min h₀ b', lt_min hh₀ hb', M, hM, C, hC, ?_⟩
  intro h hh
  obtain ⟨_, _, graph, hgr, _, _, _, hgp, _, _, hψ, hV, _⟩ :=
    hrealize h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  refine ⟨graph, hgr, hgp, hψ, hV, ?_⟩
  have hscale (z : ST) (hz : t₀ < z.1) : acousticScale h δ z.1 ≤ b' := by
    have ht' : 0 ≤ z.1 := ht₀.trans hz.le
    have hE : Real.exp (-δ * z.1) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ht')
    exact (mul_le_of_le_one_right hh.1.le hE).trans (hh.2.le.trans (min_le_right _ _))
  have hd : deriv P = g := funext fun t ↦ (hP t).deriv
  have hl {Ω : Set ST} {K : Set CT} (hΩ : IsOpen Ω) (hΩr : Ω ⊆ Ioi t₀ ×ˢ ball (0 : Space) r)
      (hK : K ⊆ chart ⁻¹' Ω) (ht : ∀ x ∈ K, 0 ≤ x.1) (a : SchwartzMap E₀ ℂ) :=
    hlift h hh.1 hΩ hΩr hK ht (fun z hz ↦ hscale z (hΩr hz).1) a
  have hle (r₁ : ℝ) (hr₁r : r₁ ≤ r) : Ioi t₀ ×ˢ ball (0 : Space) r₁ ⊆
      Ioi t₀ ×ˢ ball (0 : Space) graph.r := hgr.symm ▸ prod_mono_right (ball_subset_ball hr₁r)
  constructor
  · intro Ω K hΩ hΩr hK ht a
    rw [hψ, hV, ← hd]
    exact hl hΩ hΩr hK ht a
  · intro r₁ D₁ hr₁ hr₁r w₁ hw hc hK ht F hFc u hu huD cart K A hB hF heq
    have hθ : Continuous (acousticFastPhase h δ) :=
      continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_acoustic_fast_phase hh.1 a).continuousAt
    have hgc : Continuous (fun x : CT ↦ g (acousticFastPhase h δ x.1)) :=
      ((hPC.continuous_deriv (by simp)).comp (hθ.comp continuous_fst)).congr
        (fun x ↦ congrFun hd (acousticFastPhase h δ x.1))
    apply norm_integral_graph_carrier_le_of_sobolev_forward_lift hr₁ hr₁r hh.1
      hδ hC hM p (P ∘ acousticFastPhase h δ) g (acousticFastPhase h δ) hw hc F hFc hgc u hu huD
      (graph.phase_smooth.mono (hle r₁ hr₁r.le)) (graph.trial_smooth.mono (hle r₁ hr₁r.le))
      (fun z hz ↦ graph.slope_pos (hle r₁ hr₁r.le hz))
      (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap
        graph.gap_pos.le (graph.spacelike_gap z (hle r₁ hr₁r.le hz)))) hK ht hB heq
    intro a _
    rw [hψ, hV, ← hd]
    exact hl (isOpen_Ioi.prod isOpen_ball) (prod_mono_right (ball_subset_ball hr₁r.le)) hK ht a

end Realized

/-- The kernel enlargement in Section 9.2 is inside the ball of radius `joinCoercivityRadius`. With
the enlarged extension the adjoint norm in the source lift estimate is therefore the norm of the
actual endpoint test image. No equality with the extension of the smaller plateau is asserted on its
transition annulus. -/
theorem RegularGraphTrial.join_enlarged_carrier_adjoint_eq {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η a : ℝ} (hη : 0 < η)
    (ha : t₀ + 2 * η ≤ a) (hδ : δ ≠ 0) (c : ℝ) {u : CT → ℂ}
    (hu : tsupport u ⊆ chart ⁻¹' (Ioi a ×ˢ Metric.closedBall (0 : Space)
      (graph.joinCoefficientRadius + graph.joinGeometry.r))) :
    let hrad : 0 < graph.joinCoercivityRadius :=
      ((zero_lt_one.trans graph.one_lt_joinCoefficientRadius).trans_le
        (le_add_of_nonneg_right graph.joinGeometry.r_pos.le)).trans graph.join_enlarged_radii.1
    let hrad' : graph.joinCoercivityRadius < graph.r :=
      graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2
    graphBasicPhysicalOperator t₀ hrad hrad' p graph.ψ graph.V
        (acousticScale h δ) (graph.P ∘ acousticFastPhase h δ) c u =
      scalarShiftedOperator
        (fun i x ↦ graph.joinEnlargedDrift η (chart x) i)
        (fun i j ↦ graph.joinEnlargedMatrix η i j ∘ chart)
        (graph.joinEnlargedPotential p η ∘ chart) c u := by
  intro hrad hrad'
  have he : graphTrialProductChart.symm = levelPhysicalCoordinates := by
    unfold graphTrialProductChart levelPhysicalCoordinates
    rfl
  have he' : graphTrialProductChart = levelPhysicalCoordinates.symm := by
    rw [← he, ContinuousLinearEquiv.symm_symm]
  have hc : tsupport u ⊆ chart ⁻¹' (Ioi a ×ˢ Metric.ball (0 : Space) graph.joinCoercivityRadius) :=
    hu.trans (preimage_mono (prod_mono_right (Metric.closedBall_subset_ball graph.join_enlarged_radii.1)))
  have ht : t₀ ≤ a := (le_add_of_nonneg_right (mul_nonneg zero_le_two hη.le)).trans ha
  rw [graphBasicPhysicalOperator_eq_graphTrialComplexAdjoint hrad hrad' p graph.ψ graph.V _ _ c
    (hc.trans (preimage_mono (prod_mono_left (Ioi_subset_Ioi ht))))]
  rw [he] at hc
  rw [he, he']
  have hθ : graph.P ∘ acousticFastPhase h δ = fun a ↦ graph.P (1 / (δ * sourceScheduleScale h δ a)) := by
    funext a
    simp only [Function.comp_apply, acousticFastPhase, ite_eq_right hδ, sourceScheduleScale,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [← mul_div_assoc, one_div_div]
  rw [hθ]
  exact (graph.join_enlarged_scalar_images p hη ha c hc).2.symm

end

end NLW

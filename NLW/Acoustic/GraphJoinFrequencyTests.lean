module

public import NLW.Acoustic.GraphJoinTimeRealization
public import NLW.Scalar.TemporalBranchRepresentative
public import NLW.Scalar.WeightedTemporalJoinError

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.LpSpace
import NLW.Scalar.BackwardProductTests

/-! # Separated frequency tests for the graph join

Compact physical product tests extend to Schwartz frequency tests by spatial
Plancherel and joint quadratic integrability on the time tail.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Dt" => backwardWavePhysicalTimeDerivative

private theorem memLp_time_smul_space {a : ℝ} {f : ℝ → ℝ} {g : Space → ℂ}
    (hf : MemLp f 2 ν[a]) (hg : MemLp g 2 volume) :
    MemLp (fun x : ST ↦ f x.1 • g x.2) 2 (sourceTailMeasure a) := by
  have hfm := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := ν[a]) (ν := (volume : Measure Space)))
  have hgm := hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := ν[a]) (ν := (volume : Measure Space)))
  apply (memLp_two_iff_integrable_sq_norm (hfm.smul hgm)).2
  change Integrable (fun x : ST ↦ ‖f x.1 • g x.2‖ ^ 2) (ν[a].prod volume)
  simpa only [norm_smul, mul_pow] using
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).mul_prod
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg))

private theorem norm_toLp_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hn : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable, hn]
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  set I := ∫ x, ‖f x‖ ^ 2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI]
  norm_num

private theorem ae_space_on_tail {a : ℝ} {p : Space → Prop}
    (h : ∀ᵐ ξ ∂(volume : Measure Space), p ξ) :
    ∀ᵐ x : ST ∂sourceTailMeasure a, p x.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := ν[a]) (ν := (volume : Measure Space))).ae h

private def timeSmulSpaceLp {a : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν[a]) (g : L²) :
    Lp ℂ 2 (sourceTailMeasure a) :=
  (memLp_time_smul_space hf (Lp.memLp g)).toLp (fun x : ST ↦ f x.1 • g x.2)

private theorem coe_timeSmulSpaceLp {a : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 ν[a]) (g : L²) :
    timeSmulSpaceLp hf g =ᵐ[sourceTailMeasure a] fun x : ST ↦ f x.1 • g x.2 :=
  MemLp.coeFn_toLp _

private theorem norm_timeSmulSpaceLp {a : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν[a]) (g : L²) :
    ‖timeSmulSpaceLp hf g‖ = ‖hf.toLp f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  change ‖(memLp_time_smul_space hf (Lp.memLp g)).toLp _‖ ^ 2 = _
  have hg : ‖g‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 := by
    simpa only [Lp.toLp_coeFn] using norm_toLp_sq (Lp.memLp g)
  rw [norm_toLp_sq, mul_pow, norm_toLp_sq, hg]
  simp only [norm_smul, mul_pow, sourceTailMeasure]
  exact integral_prod_mul (μ := ν[a]) (ν := (volume : Measure Space))
    (fun s ↦ ‖f s‖ ^ 2) (fun ξ ↦ ‖g ξ‖ ^ 2)

private def timeSmulSpaceCLM {a : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν[a]) :
    L² →L[ℝ] Lp ℂ 2 (sourceTailMeasure a) :=
  LinearMap.mkContinuous
    { toFun := timeSmulSpaceLp hf
      map_add' := fun g k ↦ by
        apply Lp.ext
        filter_upwards [coe_timeSmulSpaceLp hf (g + k), coe_timeSmulSpaceLp hf g,
          coe_timeSmulSpaceLp hf k, Lp.coeFn_add (timeSmulSpaceLp hf g) (timeSmulSpaceLp hf k),
          ae_space_on_tail (a := a) (Lp.coeFn_add g k)]
          with x hsum hg hk hsum' hs
        simp only [hsum, hg, hk, hsum', hs, Pi.add_apply, smul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [coe_timeSmulSpaceLp hf (c • g), coe_timeSmulSpaceLp hf g,
          Lp.coeFn_smul c (timeSmulSpaceLp hf g),
          ae_space_on_tail (a := a) (Lp.coeFn_smul c g)]
          with x hcg hg hcg' hs
        simpa only [RingHom.id_apply, hcg, hg, hcg', hs, Pi.smul_apply] using smul_comm (f x.1) c (g x.2) }
    ‖hf.toLp f‖ (fun g ↦ (norm_timeSmulSpaceLp hf g).le)

private theorem timeSmulSpacePairing_lipschitz {a : ℝ} {f : ℝ → ℝ} {v : ST → ℂ}
    (hf : MemLp f 2 ν[a]) (hv : MemLp v 2 (sourceTailMeasure a)) :
    LipschitzWith (‖hf.toLp f‖₊ * ‖hv.toLp v‖₊)
      (fun g : L² ↦ inner ℂ (timeSmulSpaceCLM hf g) (hv.toLp v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro g k
  rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left, ← map_sub]
  change ‖inner ℂ (timeSmulSpaceLp hf (g - k)) (hv.toLp v)‖ ≤ _
  calc
    _ ≤ ‖timeSmulSpaceLp hf (g - k)‖ * ‖hv.toLp v‖ := norm_inner_le_norm _ _
    _ = _ := by rw [norm_timeSmulSpaceLp, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, mul_right_comm]

private theorem timeSmulSpacePairing_schwartz {a : ℝ} {f : ℝ → ℝ} {v : ST → ℂ}
    (hf : MemLp f 2 ν[a]) (hv : MemLp v 2 (sourceTailMeasure a)) (g : 𝓢(Space, ℂ)) :
    inner ℂ (timeSmulSpaceCLM hf (g.toLp 2)) (hv.toLp v) =
      ∫ x : ST, f x.1 • inner ℂ (g x.2) (v x) ∂sourceTailMeasure a := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_timeSmulSpaceLp hf (g.toLp 2), hv.coeFn_toLp,
    ae_space_on_tail (a := a) (g.coeFn_toLp two_ne_zero volume)] with x ht hvx hgx
  change inner ℂ (timeSmulSpaceLp hf (g.toLp 2) x) (hv.toLp v x) = _
  rw [ht, hvx, hgx, inner_smul_left_eq_smul]

private theorem tsupport_backwardProductTest_subset {φ : ℝ → ℝ} {χ : Space → ℂ} :
    tsupport (backwardProductTest φ χ) ⊆ tsupport φ ×ˢ (univ : Set Space) := by
  refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).prod isClosed_univ)
  refine ⟨subset_tsupport φ (fun hz ↦ hx ?_), mem_univ _⟩
  rw [backwardProductTest, show φ x.1 = 0 from hz, zero_smul]

private theorem dt_backwardProductTest {φ : ℝ → ℝ} {χ : Space → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) :
    Dt (backwardProductTest φ χ) = backwardProductTest (deriv φ) χ := by
  funext x
  have hs := ((hφ.comp contDiff_fst).smul (hχ.comp contDiff_snd)).differentiable
    (by simp) x
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h₁ := (hs.hasFDerivAt.comp_hasDerivAt x.1 hpath).deriv
  have h₂ := (((hφ.differentiable (by simp) x.1).hasDerivAt).smul_const (χ x.2)).deriv
  exact h₁.symm.trans h₂

private theorem spatialFourier_backwardProductTest (f : ℝ → ℝ) (g : 𝓢(Space, ℂ)) :
    backwardWaveSpatialFourier (backwardProductTest f g) = backwardProductTest f ((𝓕 g : 𝓢(Space, ℂ)) : Space → ℂ) := by
  funext x
  change 𝓕 ((f x.1 : ℂ) • (g : Space → ℂ)) x.2 = f x.1 • (𝓕 g : 𝓢(Space, ℂ)) x.2
  have he := VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ Space) (g : Space → ℂ) (f x.1 : ℂ)
  change 𝓕 ((f x.1 : ℂ) • (g : Space → ℂ)) = (f x.1 : ℂ) • 𝓕 (g : Space → ℂ) at he
  rw [SchwartzMap.fourier_coe]
  exact congrFun he x.2

/-- A full compact physical time pairing for two joint square-integrable
Fourier fields gives the separated time identity for every smooth compact
complex frequency test. -/
theorem separated_frequency_test_of_full_time_pairing {a : ℝ} {q dq : ST → ℂ}
    (hq : MemLp q 2 (backwardSourceMeasure a)) (hdq : MemLp dq 2 (backwardSourceMeasure a))
    (hpair : ∀ χ : ST → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ioi a ×ˢ (univ : Set Space) →
      joinWaveSelectionPairing a (Dt χ) q = -joinWaveSelectionPairing a χ dq)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioi a) {η : Space → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (q x) ∂sourceTailMeasure a) =
      -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dq x) ∂sourceTailMeasure a) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure] at hq hdq
  have hφ₂ : MemLp φ 2 ν[a] := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφ₂ : MemLp (deriv φ) 2 ν[a] :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hφc.deriv
  let Fourier₂ := Lp.fourierTransformₗᵢ Space ℂ
  let L := fun g : 𝓢(Space, ℂ) ↦
    inner ℂ (timeSmulSpaceCLM hdφ₂ (Fourier₂ (g.toLp 2))) (hq.toLp q)
  let R := fun g : 𝓢(Space, ℂ) ↦
    -inner ℂ (timeSmulSpaceCLM hφ₂ (Fourier₂ (g.toLp 2))) (hdq.toLp dq)
  have hF : Continuous (fun g : 𝓢(Space, ℂ) ↦ Fourier₂ (g.toLp 2)) :=
    Fourier₂.continuous.comp SchwartzMap.continuous_toLp
  have hclosed : IsClosed {g | L g = R g} :=
    isClosed_eq ((timeSmulSpacePairing_lipschitz hdφ₂ hq).continuous.comp hF)
      (((timeSmulSpacePairing_lipschitz hφ₂ hdq).continuous.comp hF).neg)
  have hsub : {g : 𝓢(Space, ℂ) | HasCompactSupport (g : Space → ℂ)} ⊆
      {g | L g = R g} := by
    intro g hg
    have hg' : HasCompactSupport (g : Space → ℂ) := hg
    obtain ⟨hs, hc⟩ := backwardProductTest_smooth_compact hφ hφc g.smooth' hg'
    have he := hpair (backwardProductTest φ g) hs hc
      (tsupport_backwardProductTest_subset.trans (prod_mono hφs Subset.rfl))
    rw [dt_backwardProductTest (χ := (g : Space → ℂ)) hφ g.smooth',
      joinWaveSelectionPairing, joinWaveSelectionPairing,
      spatialFourier_backwardProductTest, spatialFourier_backwardProductTest,
      backwardSourceMeasure_eq_sourceTailMeasure] at he
    simp only [backwardProductTest, inner_smul_left_eq_smul] at he
    change L g = R g
    have hFourier : Fourier₂ (g.toLp 2) = (𝓕 g).toLp 2 := SchwartzMap.toLp_fourier_eq g
    simp only [L, R, hFourier, timeSmulSpacePairing_schwartz]
    exact he
  let e : 𝓢(Space, ℂ) := hηc.toSchwartzMap hη
  have hlim := closure_minimal hsub hclosed
    (SchwartzMap.dense_hasCompactSupport (𝓕⁻ e))
  change L (𝓕⁻ e) = R (𝓕⁻ e) at hlim
  have hFourier : Fourier₂ ((𝓕⁻ e).toLp 2) = e.toLp 2 :=
    (SchwartzMap.toLp_fourier_eq (𝓕⁻ e)).trans
      (congrArg (fun g : 𝓢(Space, ℂ) ↦ g.toLp 2) (fourier_fourierInv_eq e))
  simpa only [L, R, hFourier, timeSmulSpacePairing_schwartz,
    e, HasCompactSupport.toSchwartzMap_toFun] using hlim

section CorrectedSource

local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)

variable {a h δ C : ℝ} {A t K : ℕ → ℝ}
  (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (hAn : ∀ i, 0 ≤ A i)
  (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
  (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
  (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
  {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
  (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
  (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
  {G : L[a] →L[ℝ] (L[a] × L[a])}
  (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
    (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA hlog z,
      (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
        backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
    (fun y ↦ G y).graph)

include hAn hA hlog b hB hd hsym hgraph in
/-- The cut-off displacement and velocity at the same corrected source
satisfy the complex separated time test used by the branch-coordinate
selection. The low fields come from the recovered temporal representative
and the complementary fields come from the closed backward graph. -/
theorem graphJoin_corrected_frequency_test
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ s)⁻¹)
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
    (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (F : E[a])
    (g v : E[a] → ST → ℂ) {q dq : ST → ℂ}
    (hq₂ : MemLp q 2 (backwardSourceMeasure a)) (hdq₂ : MemLp dq 2 (backwardSourceMeasure a)) :
    let u := Rcorr ((graphJoinSourceEquiv a).symm F)
    let f := weightedTemporalJoinSourceEncode (K := K) (C_b := C)
      hs ht hh hh₁ hδ ha (graphJoinSourceEquiv a u)
    let y := Qhigh u
    let U := backwardWaveWeight h δ (100 * δ) A t
    let pre := graphJoinUncutPair ρ h δ (g f) (v f)
      (backwardDecode U 0 (G y).1) (backwardDecode U 1 (G y).2)
    Nonempty (TemporalBranchRepresentative a (g f) (v f)) →
    q =ᵐ[backwardSourceMeasure a] joinRegularCutoff ψ pre.1 →
    dq =ᵐ[backwardSourceMeasure a] joinRegularCutoff ψ pre.2 →
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      ∀ (η : Space → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (q x) ∂sourceTailMeasure a) =
          -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dq x) ∂sourceTailMeasure a) := by
  intro u f y U pre hRep hq hdq φ hφ hφc hφs η hη hηc
  obtain ⟨Rep⟩ := hRep
  refine separated_frequency_test_of_full_time_pairing hq₂ hdq₂
    (fun χ hχ hχc hχs ↦ ?_) hφ hφc hφs hη hηc
  exact graphJoin_full_time_pairing hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph y
    hlate ρ ψ hρ Rep.primitive_ae
    (fun r hr ↦ Rep.absolutelyContinuous a r le_rfl hr.le)
    Rep.hasDerivAt_ae (fun r _ ↦ Rep.derivative_memLp_on r) Rep.lower_velocity
    Rep.field_slice Rep.velocity_slice (q := curry q) (dq := curry dq)
    hq hdq hq₂ hdq₂ hχ hχc hχs

end CorrectedSource

end NLW

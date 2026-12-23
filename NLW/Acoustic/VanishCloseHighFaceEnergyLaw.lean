module

public import NLW.Acoustic.VanishCloseHighFaceEnergyBalance
public import NLW.Acoustic.VanishCloseHighFaceHigh

import all NLW.Acoustic.VanishCloseHighFaceHigh
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy identity of the two signs for `l > 10`

Section 8.8, Lemma 8.13: for tests supported in `l > 10`, up to `l = ∞` (`l` is the relative
frequency `k̂` of the paper), the signed identity (8.13) holds separately for the two sign measures.
It follows from the signed identity and from the energy identity, which is the sum of the two
separate ones. This file proves the energy identity.

* `GraphJoinFailureSequence.highCarrier_energy_law`: the energy identity for the sign measures.

The separate statements `infiniteApprox_plus` and `infiniteApprox_minus` are in
`VanishCloseHighFaceSeparate`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A test which is zero for compact radii below `r₀`, multiplied by a spatial cutoff. -/
private theorem exists_cutoff_test {outer : ℝ} (ho : 0 < outer) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    {r₀ : ℝ} (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0) : ∃ f' : RayR → ℝ,
      VanishCloseHighTest ho r₀ f' ∧
        ∀ q : RayR, ‖q.2.1‖ ≤ outer → f' q = f q ∧ fderiv ℝ f' q = fderiv ℝ f q := by
  obtain ⟨hχ, -, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let p : RayR → Space := fun q ↦ q.2.1
  have hp : ContDiff ℝ ∞ p := contDiff_snd.fst
  let c (q : RayR) : ℝ := χ (p q) ^ 2
  have hc : ContDiff ℝ ∞ c := (hχ.comp hp).pow 2
  have hD (q : RayR) : fderiv ℝ (fun q ↦ c q * f q) q = c q • fderiv ℝ f q + f q • fderiv ℝ c q :=
    fderiv_mul (hc.differentiable (by simp) q) (hf.differentiable (by simp) q)
  have hDc (q : RayR) (h : fderiv ℝ χ (p q) = 0 ∨ χ (p q) = 0) : fderiv ℝ c q = 0 := by
    have h₁ : HasFDerivAt (fun q ↦ χ (p q)) ((fderiv ℝ χ (p q)).comp (fderiv ℝ p q)) q :=
      (hχ.differentiable (by simp) (p q)).hasFDerivAt.comp q
        (hp.differentiable (by simp) q).hasFDerivAt
    have h₂ := (h₁.pow 2).fderiv
    have h₃ : fderiv ℝ c q = (2 * χ (p q)) • (fderiv ℝ χ (p q)).comp (fderiv ℝ p q) := by
      refine h₂.trans (ContinuousLinearMap.ext fun v ↦ ?_)
      change ((2 : ℕ) • χ (p q) ^ (2 - 1)) * _ = 2 * χ (p q) * _
      norm_num
    rw [h₃]
    rcases h with h | h
    · rw [h, ContinuousLinearMap.zero_comp, smul_zero]
    · rw [h, mul_zero, zero_smul]
  refine ⟨fun q ↦ c q * f q, ⟨hc.mul hf, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    fun q hq ↦ ?_⟩
  · simp only [hfr q hq, mul_zero]
  · have hz : χ (p q) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hq (ball_subset_closedBall (hχK h))
    simp only [c, hz, zero_pow two_ne_zero, zero_mul]
  · have hz : c q = 0 := by
      change graphSourceCutoff ho (lt_add_one outer) q.2.1 ^ 2 = 0
      rw [hq, zero_pow two_ne_zero]
    exact ⟨by simp only [hz, zero_mul], by rw [hD, hz, hDc q (.inr hq), zero_smul, smul_zero,
      add_zero]⟩
  · have h₁ : χ (p q) = 1 := hχ₁ _ (mem_closedBall_zero_iff.mpr hq)
    have hc₁ : c q = 1 := by simp only [c, h₁, one_pow]
    have hmax : IsLocalMax χ (p q) := .of_forall fun y ↦ by
      rw [h₁]
      exact (hχb y).2
    exact ⟨by simp only [hc₁, one_mul], by rw [hD, hc₁, hDc q (.inl hmax.fderiv_eq_zero), one_smul,
      smul_zero, add_zero]⟩

/-- The transport is affine in the control. -/
theorem vanishCloseHighTransport_neg_one {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ)
    (f : RayR → ℝ) (x : RayR) : vanishCloseHighTransport L δ c f x (-1) =
      2 * vanishCloseHighTransport L δ c f x 0 - vanishCloseHighTransport L δ c f x 1 := by
  let W := resolvedRayVelocity L.k L.mom L.Ω δ x
  have hW : W (-1) = (2 : ℝ) • W 0 - W 1 := by
    have h (v : ℝ) : W v = W.linear v + W 0 := congrFun W.decomp v
    rw [h (-1), h 1, map_neg, two_smul]
    abel
  have h : highCompactRayVelocity L.k L.mom L.Ω δ x (-1) =
      (2 : ℝ) • highCompactRayVelocity L.k L.mom L.Ω δ x 0 - highCompactRayVelocity L.k L.mom L.Ω δ x 1 := by
    have h₁ : (W (-1)).1 = ((2 : ℝ) • W 0 - W 1).1 := by rw [hW]
    have h₂ : (W (-1)).2.1 = ((2 : ℝ) • W 0 - W 1).2.1 := by rw [hW]
    have h₃ : (W (-1)).2.2.2 = ((2 : ℝ) • W 0 - W 1).2.2.2 := by rw [hW]
    refine Prod.ext h₁ (Prod.ext h₂ (Prod.ext ?_ h₃))
    change _ * (-1 : ℝ) = 2 * (_ * (0 : ℝ)) - _ * (1 : ℝ)
    ring
  unfold vanishCloseHighTransport
  rw [h, map_sub, map_smul, smul_eq_mul]
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

/-- Section 8.8, Lemma 8.13: the energy identity `∫ {k, Q} d(μ₊ - μ₋) = ∫ (𝒯 Q - (2 c + 𝔢) Q) d(μ₊ +
μ₋)` for tests supported in `l > 10`, with `l = ∞` included. Here `l` is `τ` times the slot of `k /
(2 π |log h|)`, so that it is `a k / |log h|` for `τ = 2 π a`, where `a` is the height of a strip on
which the potential is analytic. -/
theorem highCarrier_energy_law {K : Set Space} {Db K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K Db κ K₀) (hK : closedBall (0 : Space) (outer + 1) ⊆ K)
    (hL : S.VanishCloseHighCoefficients L M κ) (hM : 0 ≤ M) (hm : S.VanishCloseHighModes κc)
    {V : ℝ → ℝ} {τ k₀ : ℝ} {e D : Fin 3 → ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hE : VanishCloseHighForm V (τ / (2 * Real.pi)) k₀ e D) (hV : ContDiff ℝ ∞ V) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))
    {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (hfr : ∀ q : RayR, q.2.2.1 < 10 / 11 → f q = 0) :
    let r (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
      (S.vanishCloseInfiniteState L τ x) 0
    let s (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
      (S.vanishCloseInfiniteState L τ x) 1 - r x
    ((∫ x, r x ∂S.μPlus) - ∫ x, r x ∂S.μMinus) + ((∫ x, s x ∂S.μPlus) + ∫ x, s x ∂S.μMinus) = 0 := by
  intro r s
  let c := τ / (2 * Real.pi)
  have hc : 0 < c := hE.strip_pos
  have hr₀ : (0 : ℝ) < 10 / 11 := by norm_num
  have hδ := hS.damping_pos
  have hκ := hS.elliptic_pos
  obtain ⟨f', hf', hff⟩ := exists_cutoff_test ho hf hfr
  obtain ⟨Dl⟩ := nonempty_highLimitData L hL.symbols.frozen δ hm.smooth.continuous hm.κ_pos
    hm.elliptic hκ (M := M) hc hr₀
  obtain ⟨χ, T, hT, hlog⟩ := exists_highCutoffs hm (highSmall_pos (δ := δ) (M := M) hc hr₀ hM)
    (max (3 * c * √(1 + 3 * M) / (10 / 11)) (c * (k₀ + 1) / 10))
  have hbal := tendsto_highEnergy hS hK hL le_rfl hf' hT hE hV θ₀ hθ
    (fun m h ↦ hlog m (h.trans_le (le_max_left _ _))) fun m h ↦ hlog m (h.trans_le (le_max_right _ _))
  have hs (plus : Bool) := tendsto_highSlow_pairing hL hm hδ hκ hM hc hr₀ hf' hT Dl S.cStar plus
  have hr (plus : Bool) := tendsto_highRoot_pairing hL hm hδ hκ hM hc hr₀ hf' hT Dl plus
  have h := tendsto_nhds_unique (((hs true).add (hs false)).sub ((hr true).sub (hr false))) hbal
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp hm.direction
  obtain ⟨hbP, hbM⟩ := ae_add_measure_iff.mp hm.ball
  have hpt (x : Carrier outer) (hd : ‖x.val.2.2.1‖ = 1) (hb : ‖x.val.2.1‖ ≤ outer) :
      highCarrierLimit L δ Bcomp (highChartRoot c f') Dl.l₀ x = r x ∧
        highCarrierLimit L δ Bcomp (highChartSlow c L.Ω δ S.cStar f') Dl.l₀ x = -s x := by
    obtain ⟨h₁, h₂⟩ := highCarrierLimit_eq_transport (S := S) hL.symbols.frozen hm.κ_pos hm.elliptic
      hτ Dl hf'.radius S.cStar x hd
    obtain ⟨e₁, e₂⟩ := hff (S.vanishCloseInfiniteState L τ x) hb
    have ht (v : ℝ) : vanishCloseHighTransport L δ S.cStar f' (S.vanishCloseInfiniteState L τ x) v =
        vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) v := by
      unfold vanishCloseHighTransport
      rw [e₁, e₂]
    exact ⟨h₁.trans (ht 0), h₂.trans (by rw [ht 1, ht 0])⟩
  have hrP := integral_congr_ae ((hdP.and hbP).mono fun x hx ↦ (hpt x hx.1 hx.2).1)
  have hrM := integral_congr_ae ((hdM.and hbM).mono fun x hx ↦ (hpt x hx.1 hx.2).1)
  have hsP := integral_congr_ae ((hdP.and hbP).mono fun x hx ↦ (hpt x hx.1 hx.2).2)
  have hsM := integral_congr_ae ((hdM.and hbM).mono fun x hx ↦ (hpt x hx.1 hx.2).2)
  simp only [Bool.false_eq_true, ite_false, ite_true] at h
  rw [hrP, hrM, hsP, hsM, integral_neg, integral_neg] at h
  linarith only [h]

/-- For tests supported in `l > 10` the readout matrices of combinations of the two parts of the transport
have the approximation property, if the corresponding identity holds for the sign measures. -/
private theorem approx_of_transport (hL : S.VanishCloseHighCoefficients L M κ) (hκ : 0 < κ)
    (hm : S.VanishCloseHighModes κc) {τ : ℝ} (hτ : 0 < τ) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfr : ∀ q : RayR, q.2.2.1 < 10 / 11 → f q = 0) (α β γ ε : ℝ)
    (hlaw :
      let r (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
        (S.vanishCloseInfiniteState L τ x) 0
      let s (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
        (S.vanishCloseInfiniteState L τ x) 1 - r x
      ((∫ x, α * r x + β * s x ∂S.μPlus) + ∫ x, α * r x + β * s x ∂S.μMinus) +
        ((∫ x, γ * r x + ε * s x ∂S.μPlus) - ∫ x, γ * r x + ε * s x ∂S.μMinus) = 0) :
    S.VanishCloseInfiniteApprox fun x ↦
      let r := vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0
      let s := vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 1 - r
      graphJoinCurrentReadoutMatrix (α * r + β * s) (γ * r + ε * s) := by
  have hc : 0 < τ / (2 * Real.pi) := div_pos hτ Real.two_pi_pos
  have hr₀ : (0 : ℝ) < 10 / 11 := by norm_num
  obtain ⟨Dl⟩ := nonempty_highLimitData L hL.symbols.frozen δ hm.smooth.continuous hm.κ_pos
    hm.elliptic hκ (M := M) hc hr₀
  let Ψr := highChartRoot (τ / (2 * Real.pi)) f
  let Ψs := highChartSlow (τ / (2 * Real.pi)) L.Ω δ S.cStar f
  let r := highCarrierLimit L δ Bcomp Ψr Dl.l₀
  let s := highCarrierLimit L δ Bcomp Ψs Dl.l₀
  have hz (g : HighChart) (hg : g.radius (τ / (2 * Real.pi)) < 10 / 11) : Ψr g = 0 ∧ Ψs g = 0 := by
    refine VanishCloseHighTest.chart_zero L.Ω δ S.cStar (hfr _ hg) ?_
    have h : f =ᶠ[𝓝 (g.point (τ / (2 * Real.pi)))] fun _ ↦ 0 := by
      filter_upwards [(continuous_snd.snd.fst : Continuous fun q : RayR ↦
        q.2.2.1).continuousAt.eventually (gt_mem_nhds hg)] with q' hq'
      exact hfr q' hq'
    rw [h.fderiv_eq]
    exact fderiv_const_apply 0
  have hrc : ContinuousOn r (highUnitCarrier (outer + 1)) := continuousOn_highCarrierLimit Dl
    (fun g hg ↦ (contDiffAt_highChartRoot hg hf).continuousAt) (fun g hg ↦ (hz g hg).1) hc
  have hsc : ContinuousOn s (highUnitCarrier (outer + 1)) := continuousOn_highCarrierLimit Dl
    (fun g hg ↦ (contDiffAt_highChartSlow hg hf L.Ω δ S.cStar).continuousAt)
    (fun g hg ↦ (hz g hg).2) hc
  let comb (α β : ℝ) (w : WeylTestAmbient) : ℝ := α * r w + β * -s w
  have hcc (α β : ℝ) : ContinuousOn (comb α β) (highUnitCarrier (outer + 1)) :=
    (continuousOn_const.mul hrc).add (continuousOn_const.mul hsc.neg)
  have hcz (α β : ℝ) (x : WeylTestAmbient) (hx : x.2.2.2.2 ≤ Dl.l₀) : comb α β x = 0 := by
    have h₁ : r x = 0 := highCarrierLimit_zero Dl Ψr hx
    have h₂ : s x = 0 := highCarrierLimit_zero Dl Ψs hx
    simp only [comb, h₁, h₂, neg_zero, mul_zero, add_zero]
  have hpt (α β : ℝ) (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : comb α β x =
      α * vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0 +
        β * (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 1 -
          vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0) := by
    obtain ⟨h₁, h₂⟩ := highCarrierLimit_eq_transport (S := S) hL.symbols.frozen hm.κ_pos hm.elliptic hτ
      Dl hfr S.cStar x hx
    change α * r x + β * -s x = _
    rw [show r x = _ from h₁, show s x = _ from h₂, neg_neg]
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  dsimp only at hlaw
  rw [← integral_congr_ae (hdP.mono (hpt α β)), ← integral_congr_ae (hdM.mono (hpt α β)),
    ← integral_congr_ae (hdP.mono (hpt γ ε)), ← integral_congr_ae (hdM.mono (hpt γ ε))] at hlaw
  obtain ⟨C, h⟩ := S.approx_of_law (hcc α β) (hcc γ ε) (fun p y d u l ↦ rfl) (fun p y d u l ↦ rfl)
    Dl.l₀_pos (fun x _ hx ↦ hcz α β x hx) (fun x _ hx ↦ hcz γ ε x hx) hlaw
  refine ⟨C, fun η hη K ↦ ?_⟩
  obtain ⟨Q, h₁, h₂, h₃, h₄⟩ := h η hη K
  refine ⟨Q, h₁, fun x hx hface i j ↦ ?_, h₃, h₄⟩
  have he := congrArg₂ graphJoinCurrentReadoutMatrix (hpt α β x hx) (hpt γ ε x hx)
  exact (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖Q x.val i j - A i j‖) he).symm.le.trans
    (h₂ x hx hface i j)

end GraphJoinFailureSequence

end NLW

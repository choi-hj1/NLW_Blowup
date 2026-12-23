module

public import NLW.Acoustic.VanishCloseHighFaceEnergyLaw
public import NLW.Acoustic.VanishCloseHighFaceSupply

import all NLW.Acoustic.VanishCloseHighFaceEnergyLaw
import all NLW.Acoustic.VanishCloseHighFaceProducer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fields `plus` and `minus`

Section 8.8, Lemma 8.13: for the failure sequence, with a potential which is analytic in a strip of
height `a` and `k̂ = a k / |log h|`, the transport of each sign measure is separate for `k̂ > 10`,
up to `k̂ = ∞`. This holds under the hypotheses of `infiniteApprox_plus` on the coefficients, the
comparison metric and the sign measures.

* `VanishCloseBandSumCoefficients.infiniteApprox_plus`, `.infiniteApprox_minus`: the fields `plus` and
  `minus` of `VanishCloseInfiniteBalances` for `τ = 2 π a`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A function which is analytic in a strip has a smooth real part on the real axis. -/
theorem contDiff_strip_re {a : ℝ} (ha : 0 < a) {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V (horizontalStrip a)) :
    ContDiff ℝ ∞ fun θ : ℝ ↦ (V θ).re := by
  have ho : IsOpen (horizontalStrip a) := by
    unfold horizontalStrip
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine contDiff_iff_contDiffAt.mpr fun θ ↦ ?_
  have hθ : (θ : ℂ) ∈ horizontalStrip a := by
    change |(θ : ℂ).im| < a
    rwa [Complex.ofReal_im, abs_zero]
  have h : ContDiffAt ℂ ∞ V θ := (hV.contDiffOn ho).contDiffAt (ho.mem_nhds hθ)
  exact Complex.reCLM.contDiff.contDiffAt.comp θ
    ((h.restrict_scalars ℝ).comp θ Complex.ofRealCLM.contDiff.contDiffAt)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)}

/-- The transport of a test is integrable against measures carried by unit directions. -/
private theorem integrable_transport_state {τ : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (u : ℝ) :
    Integrable (fun x ↦ vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) u) μ := by
  have he : Measurable (S.vanishCloseInfiniteState L τ) :=
    (measurable_vanishCloseHighPoint_carrier τ).comp (measurable_vanishCloseRescale L hB)
  have hfin : IsFiniteMeasure (μ.map (S.vanishCloseInfiniteState L τ)) := Measure.isFiniteMeasure_map _ _
  have h := L.integrable_highTransport (r₀ := 0) (δ := δ) (c := S.cStar) hf
    ((ae_map_iff he.aemeasurable (isCompact_vanishCloseHighStates _ _).isClosed.measurableSet).mpr
      (hμ.mono fun x hx ↦ vanishCloseHighPoint_mem_carrier (x := vanishCloseRescale L Bcomp x) hτ hx)) u
  exact h.comp_measurable he

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The two separate identities for the sign measures. -/
private theorem separate_laws (hL : S.VanishCloseHighSymbols L) {κc : ℝ} (hκc : 0 < κc)
    (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {V : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = (V (S.bandSumAngle θ₀ m t)).re) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x}) :
    ∃ M, S.VanishCloseHighCoefficients L M κ ∧ S.VanishCloseHighModes κc ∧
      let r (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
        (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) 0
      let s (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
        (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) 1 - r x
      (∀ α β, Integrable (fun x ↦ α * r x + β * s x) S.μPlus ∧
        Integrable (fun x ↦ α * r x + β * s x) S.μMinus) ∧
      (∀ α β, (∫ x, α * r x + β * s x ∂S.μPlus) = α * (∫ x, r x ∂S.μPlus) + β * ∫ x, s x ∂S.μPlus) ∧
      (∀ α β, (∫ x, α * r x + β * s x ∂S.μMinus) = α * (∫ x, r x ∂S.μMinus) + β * ∫ x, s x ∂S.μMinus) ∧
      (∫ x, r x ∂S.μPlus) + ∫ x, s x ∂S.μPlus = 0 ∧ (∫ x, r x ∂S.μMinus) - ∫ x, s x ∂S.μMinus = 0 := by
  have hτ : 0 < 2 * Real.pi * a := mul_pos Real.two_pi_pos ha
  have hca : 2 * Real.pi * a / (2 * Real.pi) = a := mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
  have hS' := hS.mono (hS.isCompact.union (isCompact_closedBall (0 : Space) (outer + 1)))
    subset_union_left
  obtain ⟨M, hM, hco⟩ := hS'.exists_highCoefficients hL
  have hm := hS'.highModes hκc hB hell hball
  obtain ⟨k₀, e, Df, hE⟩ := exists_vanishCloseHighForm ha hV hper hreal
  have hE' : VanishCloseHighForm (fun θ ↦ (V θ).re) (2 * Real.pi * a / (2 * Real.pi)) k₀ e Df :=
    hca.symm ▸ hE
  have hfr (q : RayR) (hq : q.2.2.1 < 10 / 11) : f q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.mpr (hfs h).le) hq
  have h₁ := highCarrier_law hco hm (hS'.highBackground subset_union_right) hS.damping_pos hS.shift_nonneg
    hS.elliptic_pos hM hτ hf hfc fun x hx ↦ lt_trans (by norm_num : (0 : ℝ) < 10 / 11) (hfs hx)
  have h₂ := highCarrier_energy_law hS' subset_union_right hco hM hm hτ hE' (contDiff_strip_re ha hV) θ₀
    hθ hf hfr
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp hm.direction
  have iP (u : ℝ) := integrable_transport_state (S := S) (L := L) hτ hB.continuous hf hdP u
  have iM (u : ℝ) := integrable_transport_state (S := S) (L := L) hτ hB.continuous hf hdM u
  refine ⟨M, hco, hm, ?_⟩
  intro r s
  have rP : Integrable r S.μPlus := iP 0
  have rM : Integrable r S.μMinus := iM 0
  have sP : Integrable s S.μPlus := (iP 1).sub (iP 0)
  have sM : Integrable s S.μMinus := (iM 1).sub (iM 0)
  refine ⟨fun α β ↦ ⟨(rP.const_mul α).add (sP.const_mul β), (rM.const_mul α).add (sM.const_mul β)⟩,
    fun α β ↦ ?_, fun α β ↦ ?_, ?_, ?_⟩
  · rw [integral_add (rP.const_mul α) (sP.const_mul β), integral_const_mul, integral_const_mul]
  · rw [integral_add (rM.const_mul α) (sM.const_mul β), integral_const_mul, integral_const_mul]
  · linarith only [h₁, h₂]
  · linarith only [h₁, h₂]

/-- Section 8.8, Lemma 8.13: the field `plus` of `VanishCloseInfiniteBalances` for the failure
sequence and `τ = 2 π a`, where the potential is analytic in the strip of height `a`, real on the
real axis and of period `π`. The other hypotheses are those of `infiniteApprox_high`: the uniform
bounds on the coefficients, their description by the symbols of the graph, the comparison metric,
and the support of the sign measures in the ball of the tests. -/
theorem infiniteApprox_plus (hL : S.VanishCloseHighSymbols L) {κc : ℝ} (hκc : 0 < κc)
    (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {V : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = (V (S.bandSumAngle θ₀ m t)).re) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x}) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) 1 / 2)
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) 1 / 2) := by
  have hτ : 0 < 2 * Real.pi * a := mul_pos Real.two_pi_pos ha
  have hfr (q : RayR) (hq : q.2.2.1 < 10 / 11) : f q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.mpr (hfs h).le) hq
  obtain ⟨M, hco, hm, -, hP, hM, h₁, h₂⟩ := hS.separate_laws hL hκc hB hell hball ha hV hper hreal θ₀ hθ hf
    hfc hfs
  have h := S.approx_of_transport hco hS.elliptic_pos hm hτ hf hfr (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by
    intro r s
    rw [hP, hM]
    linarith only [h₁])
  convert h using 3 <;> ring

/-- Section 8.8, Lemma 8.13: the field `minus` of `VanishCloseInfiniteBalances`, under the
hypotheses of `infiniteApprox_plus`. -/
theorem infiniteApprox_minus (hL : S.VanishCloseHighSymbols L) {κc : ℝ} (hκc : 0 < κc)
    (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {V : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = (V (S.bandSumAngle θ₀ m t)).re) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x}) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) (-1) / 2)
      (-(vanishCloseHighTransport L δ S.cStar f
        (S.vanishCloseInfiniteState L (2 * Real.pi * a) x) (-1) / 2)) := by
  have hτ : 0 < 2 * Real.pi * a := mul_pos Real.two_pi_pos ha
  have hfr (q : RayR) (hq : q.2.2.1 < 10 / 11) : f q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.mpr (hfs h).le) hq
  obtain ⟨M, hco, hm, -, hP, hM, h₁, h₂⟩ := hS.separate_laws hL hκc hB hell hball ha hV hper hreal θ₀ hθ hf
    hfc hfs
  have h := S.approx_of_transport hco hS.elliptic_pos hm hτ hf hfr (1 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2) (by
    intro r s
    rw [hP, hM, hP, hM]
    linarith only [h₂])
  convert h using 3
  · rw [vanishCloseHighTransport_neg_one]
    ring
  · rw [vanishCloseHighTransport_neg_one]
    ring

end VanishCloseBandSumCoefficients

end GraphJoinFailureSequence

end NLW

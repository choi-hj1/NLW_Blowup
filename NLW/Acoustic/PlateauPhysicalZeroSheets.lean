module

public import NLW.Acoustic.PlateauZeroMagnitudeOrientation
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith

/-! # Zero-magnitude localization for the physical carrier

The compact carrier and the resolved ray have the same velocity on the zero-magnitude face. Cutoffs
in the two scale coordinates contribute no transport flux there. Polynomial cutoffs also recover the
two sheet masses from the actual radian pairings first along the sequence and then in the cutoff.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Ray" => ResolvedRayPhase Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

/-- Compactification preserves the full resolved velocity at zero magnitude,
including the velocity of the retained direction. -/
theorem high_compact_rayVelocity_eq_resolved_at_zero
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ v : ℝ)
    {q : Ray} (hq : q.2.2.1 = 0) :
    highCompactRayVelocity k m Ω δ q v = resolvedRayVelocity k m Ω δ q v := by
  have hr : highCompactRadius q = 0 := hq
  have hW := resolved_rayVelocity_radial_eq_zero (k := k) (m := m) Ω δ v q hq
  simp only [highCompactRayVelocity, hr, zero_mul]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext hW.symm rfl))

section CarrierTransport

variable {P : Type*}
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}

/-- The differential of a cutoff in the two scale coordinates vanishes on
the actual carrier velocity at zero compactified magnitude. -/
theorem fderiv_graphJoin_scaleCutoff_eq_zero_on_zeroMagnitude
    (z : P) (Ω : ℝ × ℝ) (δ v : ℝ) {x : WeylTestAmbient}
    (hx : x.2.2.2.2 = 0) {A : ℝ × ℝ → ℝ}
    (hA : DifferentiableAt ℝ A x.2.2.2) :
    fderiv ℝ (fun y : WeylTestAmbient ↦ A y.2.2.2) x
      (graphJoinCarrierTransport b B z Ω δ x v) = 0 := by
  let L : WeylTestAmbient →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ Space (Space × (ℝ × ℝ))).comp
        (ContinuousLinearMap.snd ℝ WeylPhaseAmbient (Space × Space × (ℝ × ℝ))))
  let W := graphJoinCarrierTransport b B z Ω δ x v
  have hL : L W = 0 := by
    change (W.2.2.2.1, W.2.2.2.2) = (0, 0)
    exact Prod.ext (graphJoinCarrierTransport_scale_eq_zero (b := b) (B := B) z Ω δ x v)
      (graphJoinCarrierTransport_log_eq_zero_of_face (b := b) (B := B) z Ω δ v (Or.inl hx))
  change fderiv ℝ (A ∘ L) x W = 0
  rw [fderiv_comp x hA L.differentiableAt, ContinuousLinearMap.fderiv]
  change fderiv ℝ A (L x) (L W) = 0
  rw [hL, map_zero]

/-- For Lemma 8.11 at `k = 0`, the localized zero-face generator is the resolved generator
multiplied by the scale cutoff. This identity uses the joined graph's metric and drift symbols. -/
theorem graphJoin_zeroMagnitude_localized_generator
    (z : P) (Ω : ℝ × ℝ) (δ c v : ℝ) {x : WeylTestAmbient}
    (hx : x.2.2.2.2 = 0) {A : ℝ × ℝ → ℝ}
    (hA : DifferentiableAt ℝ A x.2.2.2) {f : Ray → ℝ}
    (hf : DifferentiableAt ℝ f (graphJoinCarrierChart x)) :
    let k := graphJoinLimitMagnitude b z
    let m := graphJoinLimitMomentum B z
    let q := graphJoinCarrierChart x
    let Q := graphJoinLogChartProbe f
    let U := fun y : WeylTestAmbient ↦ A y.2.2.2
    let W := graphJoinCarrierTransport b B z Ω δ x v
    let a := (2 * c + resolvedRayError k m Ω q) * v
    fderiv ℝ (U * Q) x W + a * (U * Q) x =
      U x * (fderiv ℝ f q (resolvedRayVelocity k m Ω δ q v) + a * f q) := by
  intro k m q Q U W a
  have hU : DifferentiableAt ℝ U x :=
    hA.comp x differentiableAt_snd.snd.snd
  have hQ : DifferentiableAt ℝ Q x := by
    change DifferentiableAt ℝ (graphJoinLogChartProbe f) x
    rw [graphJoinLogChartProbe_eq_comp]
    exact hf.comp x graphJoinCarrierChart.differentiableAt
  have hq : q.2.2.1 = 0 := by
    change (graphJoinCarrierChart x).2.2.1 = 0
    rw [graphJoinCarrierChart_apply]
    exact hx
  have hflux : fderiv ℝ U x W = 0 :=
    fderiv_graphJoin_scaleCutoff_eq_zero_on_zeroMagnitude z Ω δ v hx hA
  have hpull : fderiv ℝ Q x W = fderiv ℝ f q (resolvedRayVelocity k m Ω δ q v) := by
    exact (fderiv_graphJoinLogChartProbe_carrierTransport (b := b) (B := B)
      z Ω δ v hf).trans
      (congrArg (fderiv ℝ f q) (high_compact_rayVelocity_eq_resolved_at_zero k m Ω δ v hq))
  rw [fderiv_mul hU hQ]
  change U x * fderiv ℝ Q x W + Q x * fderiv ℝ U x W + a * (U x * Q x) =
    U x * (fderiv ℝ f q (resolvedRayVelocity k m Ω δ q v) + a * Q x)
  rw [hflux, hpull]
  ring

end CarrierTransport

/-- A polynomial probe equal to one at the common zero of the two scales. -/
@[expose] def plateauZeroSheetCutoff (J : ℕ) (x : WeylTestAmbient) : ℝ :=
  (1 - (x.2.2.2.1 + x.2.2.2.2) / 2) ^ J

theorem contDiff_plateauZeroSheetCutoff (J : ℕ) :
    ContDiff ℝ ∞ (plateauZeroSheetCutoff J) :=
  (contDiff_const.sub
    ((contDiff_snd.snd.snd.fst.add contDiff_snd.snd.snd.snd).div_const 2)).pow J

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The explicit zero-face probes recover the mass of each actual signed
sheet by dominated convergence. -/
theorem tendsto_plateauZeroSheetCutoff_integral (s : Bool) :
    Tendsto (fun J ↦ ∫ x : ↥(Carrier outer),
      plateauZeroSheetCutoff J x.val ∂(if s then S.μPlus else S.μMinus))
      atTop (𝓝 ((S.zeroMagnitudeSheetMeasure s).real univ)) := by
  let μ : Measure ↥(Carrier outer) := if s then S.μPlus else S.μMinus
  let instPlateauPhysicalZeroSheetsFinite : IsFiniteMeasure μ := by
    cases s
    · exact S.isFiniteMeasure_minus
    · exact S.isFiniteMeasure_plus
  let d (x : ↥(Carrier outer)) : ℝ := 1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2
  have hcoords (x : ↥(Carrier outer)) :
      x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 :=
    x.property.2.2.2
  have hd (x : ↥(Carrier outer)) : 0 ≤ d x ∧ d x ≤ 1 := by
    obtain ⟨⟨hu₀, hu₁⟩, ⟨hl₀, hl₁⟩⟩ := hcoords x
    change 0 ≤ 1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 ∧
      1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 ≤ 1
    exact ⟨by linarith only [hu₁, hl₁], by linarith only [hu₀, hl₀]⟩
  have hM : Integrable (fun _ : ↥(Carrier outer) ↦ (1 : ℝ)) μ :=
    integrable_const (1 : ℝ)
  have hb (J : ℕ) : ∀ᵐ x ∂μ, ‖plateauZeroSheetCutoff J x.val‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro x
    change ‖d x ^ J‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hd x).1 J)]
    exact pow_le_one₀ (hd x).1 (hd x).2
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun J ↦ plateauZeroSheetCutoff J x.val) atTop
      (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ graphJoinZeroMagnitudeFace outer
    · have hd₁ : d x = 1 := by
        change 1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 = 1
        rw [hx.2, hx.1, add_zero, zero_div, sub_zero]
      rw [indicator_of_mem hx]
      change Tendsto (fun J : ℕ ↦ d x ^ J) atTop (𝓝 1)
      simpa only [hd₁, one_pow] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
    · obtain ⟨⟨hu, _⟩, ⟨hl, _⟩⟩ := hcoords x
      have hsum : 0 < x.val.2.2.2.1 + x.val.2.2.2.2 := by
        by_contra! hn
        exact hx ⟨by linarith only [hn, hu, hl], by linarith only [hn, hu, hl]⟩
      have hd₁ : d x < 1 := sub_lt_self _ (div_pos hsum zero_lt_two)
      rw [indicator_of_notMem hx]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (hd x).1 hd₁
  have hcontinuous : Continuous (fun _ : Ray ↦ (1 : ℝ)) := continuous_const
  have h : Tendsto (fun J ↦ ∫ x : ↥(Carrier outer),
      plateauZeroSheetCutoff J x.val ∂μ) atTop
      (𝓝 (∫ _ : Ray, (1 : ℝ) ∂S.zeroMagnitudeSheetMeasure s)) :=
    GraphJoinFailureSequence.tendsto_zeroMagnitudeSheetMeasure_integral
      (S := S) s hcontinuous contDiff_plateauZeroSheetCutoff hM hb hconv
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- In Lemma 8.11, the actual radian pairings of the explicit mass probes have an inner limit for
every probe. The outer limit is the mass on the corresponding resolved zero sheet. -/
theorem exists_plateauZeroSheet_radian_mass_limits
    {c : ℝ} (hc : 0 < c)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x,
      c * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hB : ContDiff ℝ ∞ Bcomp) (s : Bool) :
    let X n := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y n := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ
      (S.k (S.σ n)) (S.v (S.σ n))).2
    let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H n := carrierScale (S.k (S.σ n)) δ
    let N n t := max 1 (Real.log (1 / H n t))
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let sheet n := fun x ↦
      if s then highSignPlus (X n x) (Y n x) else highSignMinus (X n x) (Y n x)
    (∀ n, Measurable (X n) ∧ MemLp (X n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ n, Measurable (Y n) ∧ MemLp (Y n) 2 ((volume : Measure ℝ).prod volume)) →
    ∃ L : ℕ → ℝ,
      (∀ J, Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ
        (plateauZeroSheetCutoff J) (phase n) (H n) (N n) (sheet n)) atTop (𝓝 (L J))) ∧
      Tendsto L atTop (𝓝 ((S.zeroMagnitudeSheetMeasure s).real univ)) := by
  intro X Y phase H N χ ρ sheet hX hY
  refine ⟨fun J ↦ ∫ x : ↥(Carrier outer), plateauZeroSheetCutoff J x.val
      ∂(if s then S.μPlus else S.μMinus), ?_, S.tendsto_plateauZeroSheetCutoff_integral s⟩
  intro J
  have h := S.tendsto_radian_sign_pairings hc hell hB hX hY (contDiff_plateauZeroSheetCutoff J)
  cases s
  · exact h.2
  · exact h.1

end GraphJoinFailureSequence

/-- Vanishing spatial velocity at a central state rules out the required
uniform orientation cone at any control in the specified range. -/
theorem not_nonempty_zeroMagnitude_orientation_of_center_stall
    {outer C δ : ℝ} {Ω : ℝ × ℝ} {k m : TorusRayPhase Space → ℝ}
    {q : Ray} (hq : q ∈ graphJoinZeroMagnitudeStates outer) (hy : q.2.1 = 0)
    {v : ℝ} (hv : |v| ≤ C) (hstall : (resolvedRayVelocity k m Ω δ q v).2.1 = 0) :
    ¬ Nonempty (ResolvedRayOrientation (graphJoinZeroMagnitudeStates outer)
      (resolvedRayVelocity k m Ω δ) C) := by
  rintro ⟨o⟩
  obtain ⟨hspeed, hcone⟩ := o.velocity_cone q ⟨hq, o.axis_mem q hq hy⟩ v hv
  have hs : 0 < o.speed q v := o.speedLower_pos.trans_le hspeed
  have hu : ‖q.2.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2.2.2
  rw [hstall, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu,
    mul_one] at hcone
  have he : 1 ≤ o.coneError := le_of_mul_le_mul_right
    (by simpa only [one_mul] using hcone : 1 * o.speed q v ≤ o.coneError * o.speed q v) hs
  have hnonneg := mul_nonneg o.n₀_pos.le (add_nonneg zero_le_one (zero_le_one.trans he))
  exact (hnonneg.trans_lt o.cone_narrow).not_ge (sub_nonpos.mpr he)

/-- The center cone fails if the two fiber gradients cancel at unit control.
In particular, the smoothness and positivity conditions on the magnitude
alone allow this cancellation by taking the momentum equal to the magnitude. -/
theorem not_nonempty_zeroMagnitude_orientation_of_fiberGrad_eq
    {outer C δ : ℝ} {Ω : ℝ × ℝ} {k m : TorusRayPhase Space → ℝ}
    {q : Ray} (hq : q ∈ graphJoinZeroMagnitudeStates outer) (hy : q.2.1 = 0)
    (hC : 1 ≤ C)
    (hgrad : torusRayFiberGrad k (resolvedRayUnit q) = torusRayFiberGrad m (resolvedRayUnit q)) :
    ¬ Nonempty (ResolvedRayOrientation (graphJoinZeroMagnitudeStates outer)
      (resolvedRayVelocity k m Ω δ) C) := by
  apply not_nonempty_zeroMagnitude_orientation_of_center_stall hq hy (v := 1)
    (by simpa only [abs_one] using hC)
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply, torusRayVelocity_apply]
  change torusRayFiberGrad k (resolvedRayUnit q) -
    (1 : ℝ) • torusRayFiberGrad m (resolvedRayUnit q) = 0
  rw [hgrad, one_smul, sub_self]

end NLW

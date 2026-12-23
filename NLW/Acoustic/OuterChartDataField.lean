module

public import NLW.Acoustic.OuterChartDataTrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing velocity and its remainder in the scaled radius

Section 4.3, (4.15): for the outgoing potential of the paper, built from an envelope, a slowly
varying mean and two free traces, the leading velocity `q^out`, the velocity correction of order
`ε²` and the two parts of the radial derivative of the velocity have bounded derivatives in the
scaled coordinates. The bounds assume `OuterChartInputBounds`, `N ≥ 2457600` and `Λ ≥ 4`. They are
uniform over the family, which may contain the charts of all scales, and are chosen before `ε`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- The data of one outgoing potential: envelope, mean, the constant in the
lower-order term and the two trace adjustments. The chart is used over the set
`disk` of slow positions; the function `bend` stands for the Laplacian of the mean
divided by `ε²` there. -/
structure OuterChartInput where
  lam : ℝ × ℝ → ℝ
  mean : ℝ × ℝ → ℝ
  source : ℝ
  c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ
  disk : Set (ℝ × ℝ)
  bend : ℝ × ℝ → ℝ

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {I : P → OuterChartInput}

/-- Uniform bounds for a family of outgoing data. The envelopes are those of Lemma 3.7; the
Laplacian of the mean has size `ε²` over the open set `disk`, as in (3.26), where it is `ε² bend`;
the traces are those of (4.18). The constants precede `ε`. -/
structure OuterChartInputBounds (ε : P → ℝ) (I : P → OuterChartInput) : Prop where
  small : ∀ i, 0 < ε i ∧ ε i ≤ 1
  envelopes : OuterChartEnvelopes fun i ↦ (I i).lam
  mean : ∀ i, ContDiff ℝ ∞ (I i).mean
  isOpen_disk : ∀ i, IsOpen (I i).disk
  laplacian : ∀ i, ∀ y ∈ (I i).disk,
    (ε i ^ 2)⁻¹ * outerChartSlowLaplacian (I i).mean y = (I i).bend y
  bend : ∀ i, ContDiff ℝ ∞ (I i).bend
  bend_jets : ∀ m : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ m (I i).bend y‖ ≤ C
  source : ∃ C, ∀ i, |(I i).source| ≤ C
  traces : ∀ a, OuterChartTraces fun i ↦ (I i).c a

/-- The potential `G^out` of (4.15) in the scaled radius. -/
@[expose] noncomputable def outerChartPotential (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput) :
    OutgoingJetPoint → ℝ :=
  outgoingScaledPotential N (10 * N) Λ I.lam I.mean (I.c false) (I.c true) ε 1

/-- The leading velocity `q^out` in the scaled radius. -/
@[expose] noncomputable def outerChartLead (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (x : OutgoingJetPoint) : ℝ := qOut N Λ I.lam ε (1 + ε * x.1) x.2.1 x.2.2

/-- The velocity correction of order `ε²` in the scaled radius. -/
@[expose] noncomputable def outerChartCorrection (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput) :
    OutgoingJetPoint → ℝ :=
  outgoingFlatVelocityCorrection N (10 * N) Λ I.lam (I.c false) (I.c true) ε 1

/-- The outgoing velocity in the scaled radius. -/
@[expose] noncomputable def outerChartVelocity (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (x : OutgoingJetPoint) : ℝ :=
  1 + ε * outerChartLead N Λ ε I x + ε ^ 2 * outerChartCorrection N Λ ε I x

/-- The fast radial derivative of the leading velocity. -/
@[expose] noncomputable def outerChartLeadFast (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (x : OutgoingJetPoint) : ℝ :=
  ∑ i : AngularIndex N, -(outgoingAngularRoot N Λ i (1 + ε * x.1) *
    deriv (fun t ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ I.lam) (1 + ε * x.1, x.2.1, t))
        (outgoingAngularPhase N Λ ε i (1 + ε * x.1) x.2.2))

/-- The remaining part of the radial derivative of the velocity. -/
@[expose] noncomputable def outerChartLeadSlow (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (x : OutgoingJetPoint) : ℝ :=
  (∑ i : AngularIndex N, deriv (fun t ↦ outgoingIncidentWave (angularTemporal N i)
    (angularWaveVector N Λ i) (incidentAmplitude N Λ I.lam)
      (t, x.2.1, outgoingAngularPhase N Λ ε i (1 + ε * x.1) x.2.2)) (1 + ε * x.1)) +
    outgoingFlatD outgoingFlatRadial (outerChartCorrection N Λ ε I) x

private theorem single_smooth {f : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : OutgoingPairPoint}
    (h : ContDiffAt ℝ ∞ (outerChartSingle f) p) : ContDiffAt ℝ ∞ f (p.1, p.2.1, p.2.2.1) := by
  let j : ℝ × (ℝ × ℝ) × ℝ → OutgoingPairPoint := fun q ↦ (q.1, q.2.1, q.2.2, p.2.2.2)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  exact ContDiffAt.comp (g := outerChartSingle f) (f := j) (p.1, p.2.1, p.2.2.1) h hj.contDiffAt

/-- The radial and angular derivatives of a bounded function of one phase. -/
theorem OuterChartPairBounded.single_derivs {f : P → ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hf : OuterChartPairBounded (n + 1) fun i ↦ outerChartSingle (f i)) :
    (OuterChartPairBounded n fun i p ↦ deriv (fun t ↦ f i (t, p.2.1, p.2.2.1)) p.1) ∧
      OuterChartPairBounded n fun i p ↦ deriv (fun t ↦ f i (p.1, p.2.1, t)) p.2.2.1 := by
  refine ⟨(hf.dir (1, 0, 0, 0)).congr' fun i p hp ↦ ?_,
    (hf.dir (0, 0, 1, 0)).congr' fun i p hp ↦ ?_⟩
  · have hs := single_smooth (OuterChartPairBounded.contDiffAt hf i hp)
    change _ = fderiv ℝ (outerChartSingle (f i)) p (1, 0, 0, 0)
    rw [fderiv_outerChartSingle hs]
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  · have hs := single_smooth (OuterChartPairBounded.contDiffAt hf i hp)
    change _ = fderiv ℝ (outerChartSingle (f i)) p (0, 0, 1, 0)
    rw [fderiv_outerChartSingle hs]
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2.2.1
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))).deriv

namespace OuterChartInputBounds

variable (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h

theorem abs_le (i : P) : |ε i| ≤ 1 := by
  rw [abs_of_pos (h.small i).1]
  exact (h.small i).2

theorem trace_bounded (hN₀ : 0 < N) (a : Bool) :
    OuterChartScaledBounded n ε fun i ↦ outerChartTrace (10 * N) Λ (ε i) ((I i).c a) :=
  scaledBounded_outerChartTrace (h.traces a) (by omega) h.small

include hN hΛ

theorem wave_bounded (a : AngularIndex N) : OuterChartPairBounded n fun i ↦ outerChartSingle
    (outgoingIncidentWave (angularTemporal N a) (angularWaveVector N Λ a)
      (incidentAmplitude N Λ (I i).lam)) := jetBounded_outerChartWave h.envelopes hN hΛ a

theorem primitive_bounded (a : AngularIndex N) : OuterChartPairBounded n fun i ↦ outerChartSingle
    (outgoingAngularPrimitive N Λ (I i).lam a) := jetBounded_outerChartPrimitive h.envelopes hN hΛ a

theorem lead_bounded : OuterChartScaledBounded n ε fun i ↦ outerChartLead N Λ (ε i) (I i) :=
  (OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (h.wave_bounded (n := n) hN hΛ a).on_chart hN hΛ h.small a a).congr' fun _ _ _ ↦ rfl

theorem mixed_bounded : OuterChartScaledBounded n ε fun i x ↦
    outgoingMixedPotential N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2 := by
  have hs := OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)).offDiag fun p hp ↦
    OuterChartPairBounded.on_chart (jetBounded_outerChartPair (n := n) h.envelopes hN hΛ
      (Finset.mem_offDiag.mp hp).2.2) hN hΛ h.small p.1 p.2
  refine (hs.mul' (OuterChartScaledBounded.const' (c := fun _ ↦ 1 / 2) fun _ ↦ le_rfl)).congr'
    fun i x _ ↦ ?_
  dsimp only
  rw [← div_eq_mul_one_div]
  unfold outgoingMixedPotential
  congr!

theorem correction_bounded : OuterChartScaledBounded n ε fun i ↦ outerChartCorrection N Λ (ε i) (I i) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hr {f : P → OutgoingJetPoint → ℝ} (hf : OuterChartScaledBounded (n + 1) ε f) :
      OuterChartScaledBounded n ε fun i ↦ outgoingFlatD outgoingFlatRadial (f i) :=
    hf.dir (fun _ ↦ outgoingFlatRadial) fun _ ↦ le_rfl
  have h₁ := OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (OuterChartPairBounded.single_derivs (n := n) (h.primitive_bounded hN hΛ a)).1.on_chart hN hΛ h.small a a
  exact (OuterChartScaledBounded.const' (c := fun _ ↦ 2) fun _ ↦ le_rfl).mul'
    (((h₁.add' (hr (h.mixed_bounded hN hΛ))).add' (hr (h.trace_bounded hN₀ false))).add'
      ((hr (h.trace_bounded hN₀ true)).const_mul' h.abs_le))

theorem velocity_bounded : OuterChartScaledBounded n ε fun i ↦ outerChartVelocity N Λ (ε i) (I i) := by
  have he : ∀ i, |ε i ^ 2| ≤ 1 := fun i ↦ by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h.abs_le i)
  exact ((OuterChartScaledBounded.const' (c := fun _ ↦ 1) fun _ ↦ le_rfl).add'
    ((h.lead_bounded hN hΛ).const_mul' h.abs_le)).add'
      ((h.correction_bounded hN hΛ).const_mul' he)

theorem leadFast_bounded : OuterChartScaledBounded n ε fun i ↦ outerChartLeadFast N Λ (ε i) (I i) := by
  refine (OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (((OuterChartPairBounded.const' (-1)).mul' (OuterChartPairBounded.root hN hΛ a)).mul' (OuterChartPairBounded.single_derivs
      (n := n) (h.wave_bounded hN hΛ a)).2).on_chart hN hΛ h.small a a).congr' fun i x _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [neg_one_mul, neg_mul]
  rfl

theorem leadSlow_bounded : OuterChartScaledBounded n ε fun i ↦ outerChartLeadSlow N Λ (ε i) (I i) :=
  (OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (OuterChartPairBounded.single_derivs (n := n) (h.wave_bounded hN hΛ a)).1.on_chart hN hΛ h.small a a).add'
      ((h.correction_bounded (n := n + 1) hN hΛ).dir (fun _ ↦ outgoingFlatRadial) fun _ ↦ le_rfl)

end OuterChartInputBounds

end NLW

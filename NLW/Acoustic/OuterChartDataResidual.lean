module

public import NLW.Acoustic.OuterChartDataField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flat residual of the outgoing potential is of order two

Section 4.3, Lemma 4.5(i): the residual of (4.15) in (3.16) is `ε²` times an explicit function, for
data satisfying `OuterChartInputBounds` with `N ≥ 2457600` and `Λ ≥ 4`, at slow positions in the set
`disk` where the velocity does not vanish. The orders zero and one cancel exactly.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- The flat residual of the outgoing potential divided by `ε²`. -/
@[expose] noncomputable def outerChartRemainder (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (x : OutgoingJetPoint) : ℝ :=
  2 * I.source + I.bend x.2.1 / 2 +
    (∑ i : AngularIndex N, outgoingPairQuadraticCorrection
      (outerChartSingle (outgoingAngularPrimitive N Λ I.lam i)) (outgoingPairChart N Λ ε 1 i i x)) +
    outgoingParticularRemainder N Λ I.lam ε (1 + ε * x.1) x.2.1 x.2.2 +
    outerChartTraceSource (10 * N) Λ ε (I.c false) x + ε * outerChartTraceSource (10 * N) Λ ε (I.c true) x +
    outerChartLead N Λ ε I x * outerChartLeadSlow N Λ ε I x +
    (outerChartCorrection N Λ ε I x - outerChartLead N Λ ε I x *
      (outerChartLead N Λ ε I x + ε * outerChartCorrection N Λ ε I x)) *
      (outerChartLeadFast N Λ ε I x + ε * outerChartLeadSlow N Λ ε I x) * (outerChartVelocity N Λ ε I x)⁻¹

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {I : P → OuterChartInput}

theorem outerChartPotential_eq (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput) :
    outerChartPotential N Λ ε I = fun x ↦ ((((ε / 2 * x.1 + 0) + I.mean x.2.1) +
      ε ^ 2 * ∑ i : AngularIndex N, outgoingAngularPrimitive N Λ I.lam i
        (1 + ε * x.1, x.2.1, outgoingAngularPhase N Λ ε i (1 + ε * x.1) x.2.2)) +
      ε ^ 3 * outgoingMixedPotential N Λ I.lam ε (1 + ε * x.1) x.2.1 x.2.2) +
      (ε ^ 3 * outerChartTrace (10 * N) Λ ε (I.c false) x +
        ε ^ 4 * outerChartTrace (10 * N) Λ ε (I.c true) x) := by
  funext x
  have hr (k : ℕ) (z : ℂ) : ((ε : ℂ) ^ k * z).re = ε ^ k * z.re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  unfold outerChartPotential outgoingScaledPotential outgoingApproximatePotential outerChartTrace
  rw [hr, hr]
  ring

namespace OuterChartInputBounds

variable (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h

private theorem moments (i : P) : ∃ M : ℕ → ℕ → OutgoingLabel → ℝ, (∀ j d, Summable (M j d)) ∧
    (∀ j d m, 0 ≤ M j d m) ∧ ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z ↦ (I i).c a z m) y‖ ≤ M j d m := by
  obtain ⟨M, hM, hM₀, hb⟩ := (h.traces false).moments
  obtain ⟨M', hM', hM₀', hb'⟩ := (h.traces true).moments
  refine ⟨fun j d m ↦ M j d m + M' j d m, fun j d ↦ (hM j d).add (hM' j d),
    fun j d m ↦ add_nonneg (hM₀ j d m) (hM₀' j d m), fun a j d m y ↦ ?_⟩
  cases a
  · exact (hb i j d m y).trans (le_add_of_nonneg_right (hM₀' j d m))
  · exact (hb' i j d m y).trans (le_add_of_nonneg_left (hM₀ j d m))

include hN hΛ

/-- The velocity of the outgoing potential on the strict outgoing side. -/
theorem velocity_eq (i : P) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain (ε i) 1) :
    2 / ε i * outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i)) x =
      outerChartVelocity N Λ (ε i) (I i) x := by
  obtain ⟨M, hM, hM₀, hb⟩ := h.moments i
  exact outgoing_scaled_potential_velocity hN (by omega) hΛ (h.envelopes.smooth i)
    (h.envelopes.range i) (h.mean i) (c := (I i).c) (fun a m ↦ (h.traces a).smooth i m) hM hM₀ hb
      (h.small i).1.ne' (h.abs_le i) hx

/-- The radial derivative of the velocity of the outgoing potential. -/
theorem velocity_radial_eq (i : P) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain (ε i) 1) :
    outgoingFlatD outgoingFlatRadial (fun p ↦ 2 / ε i *
      outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i)) p) x / ε i =
      outerChartLeadFast N Λ (ε i) (I i) x + ε i * outerChartLeadSlow N Λ (ε i) (I i) x := by
  obtain ⟨M, hM, hM₀, hb⟩ := h.moments i
  exact outgoing_scaled_potential_velocity_radial hN (by omega) hΛ (h.envelopes.smooth i)
    (h.envelopes.range i) (h.mean i) (c := (I i).c) (fun a m ↦ (h.traces a).smooth i m) hM hM₀ hb
      (h.small i).1.ne' (h.abs_le i) hx

/-- The linear flat operator on the outgoing potential. -/
theorem linear_eq (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartJetDomain (ε i)) :
    outgoingParticularLinear (10 * N) Λ (ε i) 1 (outerChartPotential N Λ (ε i) (I i)) x =
      ε i ^ 2 * (outerChartSlowLaplacian (I i).mean x.2.1 / 2) +
      ε i ^ 3 * (∑ a : AngularIndex N, outgoingIncidentOrderOneLinear (1 + ε i * x.1)
          (angularTemporal N a) (angularWaveVector N Λ a) (incidentAmplitude N Λ (I i).lam) x.2.1
          (outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2) +
        outgoingParticularCoefficient N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2) +
      ε i ^ 4 * ((∑ a : AngularIndex N, outgoingPairQuadraticCorrection
          (outerChartSingle (outgoingAngularPrimitive N Λ (I i).lam a))
            (outgoingPairChart N Λ (ε i) 1 a a x)) +
        outgoingParticularRemainder N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2 +
        outerChartTraceSource (10 * N) Λ (ε i) ((I i).c false) x +
        ε i * outerChartTraceSource (10 * N) Λ (ε i) ((I i).c true) x) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hx' := outerChartJetDomain_subset _ hx
  have hε := (h.small i).1.ne'
  have s₁ : ContDiffAt ℝ ∞ (fun x : OutgoingJetPoint ↦ ε i / 2 * x.1 + 0) x := by fun_prop
  have s₂ : ContDiffAt ℝ ∞ (fun x : OutgoingJetPoint ↦ (I i).mean x.2.1) x :=
    ((h.mean i).comp contDiff_snd.fst).contDiffAt
  have s₃ (a : AngularIndex N) : ContDiffAt ℝ ∞ (fun x : OutgoingJetPoint ↦
      outgoingAngularPrimitive N Λ (I i).lam a (1 + ε i * x.1, x.2.1,
        outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2)) x :=
    OuterChartScaledBounded.contDiffAt ((h.primitive_bounded (n := 0) hN hΛ a).on_chart hN hΛ h.small a a) i hx
  have s₄ := OuterChartScaledBounded.contDiffAt (h.mixed_bounded (n := 0) hN hΛ) i hx
  have s₅ (a : Bool) := OuterChartScaledBounded.contDiffAt
    (h.trace_bounded (n := 0) (Λ := Λ) hN₀ a) i hx
  have s₃' := (contDiffAt_const (c := ε i ^ 2)).mul
    (ContDiffAt.sum fun a (_ : a ∈ (Finset.univ : Finset (AngularIndex N))) ↦ s₃ a)
  have s₄' := (contDiffAt_const (c := ε i ^ 3)).mul s₄
  have s₅' := (contDiffAt_const (c := ε i ^ 3)).mul (s₅ false)
  have s₆' := (contDiffAt_const (c := ε i ^ 4)).mul (s₅ true)
  have hm : outgoingParticularLinear (10 * N) Λ (ε i) 1 (fun z ↦
      ε i ^ 3 * outgoingMixedPotential N Λ (I i).lam (ε i) (1 + ε i * z.1) z.2.1 z.2.2) x =
      ε i ^ 2 * (ε i * outgoingParticularCoefficient N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2 +
        ε i ^ 2 * outgoingParticularRemainder N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2) :=
    (div_eq_iff (pow_ne_zero 2 hε)).mp (outgoing_particular_physical_linear_expansion hN hΛ
      (h.envelopes.smooth i) (h.envelopes.range i) hε hx') |>.trans (mul_comm _ _)
  rw [outerChartPotential_eq, outerChartLinear_add (((s₁.add s₂).add s₃').add s₄') (s₅'.add s₆'),
    outerChartLinear_add ((s₁.add s₂).add s₃') s₄', outerChartLinear_add (s₁.add s₂) s₃',
    outerChartLinear_add s₁ s₂, outerChartLinear_affine, outerChartLinear_slow (h.mean i),
    outerChartLinear_const_mul (ContDiffAt.sum fun a _ ↦ s₃ a), outerChartLinear_sum _ fun a _ ↦ s₃ a, hm,
    outerChartLinear_add s₅' s₆', outerChartLinear_const_mul (s₅ false), outerChartLinear_const_mul (s₅ true),
    outerChartLinear_trace (h.traces false) (by omega) h.small i hx',
    outerChartLinear_trace (h.traces true) (by omega) h.small i hx',
    Finset.sum_congr rfl fun a _ ↦ outerChartLinear_primitive hN hΛ (h.envelopes.smooth i)
      (h.envelopes.range i) hε hx' a, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The outgoing potential is smooth on the strict outgoing side. -/
theorem potential_smooth (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartJetDomain (ε i)) :
    ContDiffAt ℝ ∞ (outerChartPotential N Λ (ε i) (I i)) x := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  rw [outerChartPotential_eq]
  have s₁ : ContDiffAt ℝ ∞ (fun x : OutgoingJetPoint ↦ ε i / 2 * x.1 + 0) x := by fun_prop
  have s₂ : ContDiffAt ℝ ∞ (fun x : OutgoingJetPoint ↦ (I i).mean x.2.1) x :=
    ((h.mean i).comp contDiff_snd.fst).contDiffAt
  have s₃ := ContDiffAt.sum fun a (_ : a ∈ (Finset.univ : Finset (AngularIndex N))) ↦
    OuterChartScaledBounded.contDiffAt
      ((h.primitive_bounded (n := 0) hN hΛ a).on_chart hN hΛ h.small a a) i hx
  have s₄ := OuterChartScaledBounded.contDiffAt (h.mixed_bounded (n := 0) hN hΛ) i hx
  have s₅ (a : Bool) := OuterChartScaledBounded.contDiffAt (h.trace_bounded (n := 0) (Λ := Λ) hN₀ a) i hx
  exact (((s₁.add s₂).add (contDiffAt_const.mul s₃)).add (contDiffAt_const.mul s₄)).add
    ((contDiffAt_const.mul (s₅ false)).add (contDiffAt_const.mul (s₅ true)))

omit h hN hΛ in
private theorem residual_algebra {e r A B S q u z v V l D K : ℝ} (he : e ≠ 0)
    (hV : V = 1 + e * q + e ^ 2 * u) (hV₀ : V ≠ 0)
    (hS : 2 * (r - 1) * A + 2 * B + S / 2 =
      e ^ 2 * (D / 2) + e ^ 3 * (-(q * z)) + e ^ 4 * K)
    (hZ : 2 / e * A / e = z + e * v) :
    2 / e * B / e + (r - 1 / V) * (2 / e * A / e) + 2 * (e ^ 2 * l) + S / (2 * e ^ 2) =
      e ^ 2 * (2 * l + (e ^ 2)⁻¹ * D / 2 + K + q * v +
        (u - q * (q + e * u)) * (z + e * v) * V⁻¹) := by
  have h₁ : 2 / e * B / e + (r - 1) * (2 / e * A / e) + S / (2 * e ^ 2) =
      D / 2 - e * (q * z) + e ^ 2 * K := by
    have h₂ : (2 * (r - 1) * A + 2 * B + S / 2) / e ^ 2 =
        (e ^ 2 * (D / 2) + e ^ 3 * (-(q * z)) + e ^ 4 * K) / e ^ 2 := by rw [hS]
    field_simp at h₂ ⊢
    linear_combination h₂
  have h₃ : (1 - 1 / V) * (z + e * v) = e * (q * z) + e ^ 2 * (q * v +
      (u - q * (q + e * u)) * (z + e * v) * V⁻¹) := by
    field_simp
    rw [hV]
    ring
  have h₄ : e ^ 2 * ((e ^ 2)⁻¹ * D / 2) = D / 2 := by field_simp
  rw [hZ] at h₁ ⊢
  linear_combination h₁ + h₃ - h₄

/-- The orders zero and one of the flat residual cancel: the residual of the outgoing potential in
(3.16) is `ε²` times the remainder, for slow positions in the set `disk` and where the velocity does
not vanish. -/
theorem residual_eq (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartJetDomain (ε i))
    (hy : x.2.1 ∈ (I i).disk)
    (hR : outerChartVelocity N Λ (ε i) (I i) x ≠ 0) :
    outgoingFlatPotentialResidual (10 * N) Λ (ε i) 1 (fun _ ↦ ε i ^ 2 * (I i).source)
      (outerChartPotential N Λ (ε i) (I i)) x = ε i ^ 2 * outerChartRemainder N Λ (ε i) (I i) x := by
  have hx' := outerChartJetDomain_subset _ hx
  have hε := (h.small i).1.ne'
  have hs := h.potential_smooth hN hΛ i hx
  have hS := h.linear_eq hN hΛ i hx
  have hV := h.velocity_eq hN hΛ i hx'
  have hZ := h.velocity_radial_eq hN hΛ i hx'
  have h₀ : (∑ a : AngularIndex N, outgoingIncidentOrderOneLinear (1 + ε i * x.1)
      (angularTemporal N a) (angularWaveVector N Λ a) (incidentAmplitude N Λ (I i).lam) x.2.1
        (outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2)) +
      outgoingParticularCoefficient N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2 =
      -(outerChartLead N Λ (ε i) (I i) x * outerChartLeadFast N Λ (ε i) (I i) x) := by
    have h₁ := outgoing_angular_order_one_cancelled hN hΛ (h.envelopes.smooth i)
      (h.envelopes.range i) (le_of_lt hx') (ε i) x.2.1 x.2.2
    have h₂ := (outgoing_order_one_coefficient_eq_incident_add_particular N Λ (I i).lam (ε i)
      (1 + ε i * x.1) x.2.1 x.2.2).symm.trans h₁
    refine eq_neg_of_add_eq_zero_left ((?_ : _ = _).trans h₂)
    unfold outerChartLead outerChartLeadFast
    ring
  have hd (v : OutgoingJetPoint) : outgoingFlatD v (fun p ↦ 2 / ε i *
      outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i)) p) x =
      2 / ε i * outgoingFlatD v
        (outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i))) x := by
    have h₁ : DifferentiableAt ℝ
        (outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i))) x :=
      ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    exact congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) (fderiv_const_mul h₁ (2 / ε i))
  rw [h₀] at hS
  rw [hd] at hZ
  unfold outgoingFlatPotentialResidual flatGraphResidual
  dsimp only
  rw [hd (outgoingFlatTime (10 * N)), hd outgoingFlatRadial, hV]
  refine (residual_algebra (V := outerChartVelocity N Λ (ε i) (I i) x) hε rfl hR hS hZ).trans ?_
  rw [h.laplacian i _ hy]
  unfold outerChartRemainder
  ring

/-- The remainder has bounded derivatives in the scaled coordinates, uniformly
over the family, where the velocity is close to one. -/
theorem remainder_bounded (hv : ∀ i, ∀ x ∈ outerChartJetDomain (ε i),
      outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    OuterChartScaledBounded n ε fun i ↦ outerChartRemainder N Λ (ε i) (I i) := by
  have hJ : 0 < 10 * N := by omega
  obtain ⟨S, hS⟩ := h.source
  have ho (i : P) := isOpen_outerChartJetDomain (ε i)
  have hs (i : P) : outerChartJetDomain (ε i) ⊆ outerChartJetDomain (ε i) := subset_rfl
  have hI : OuterChartScaledBounded n ε fun i x ↦ (outerChartVelocity N Λ (ε i) (I i) x)⁻¹ :=
    (OuterChartJetBounded.of_compact (isOpen_Ioi (a := (1 / 2 : ℝ))) isCompact_Icc
      (fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1) (g := fun t : ℝ ↦ t⁻¹) (fun t ht ↦
        (contDiffAt_inv ℝ (lt_trans (by norm_num) ht).ne').contDiffWithinAt) n).comp_slope
      (h.velocity_bounded hN hΛ).slope (fun _ ↦ isOpen_Ioi)
      (fun _ t ht ↦ lt_of_lt_of_le (by norm_num) ht.1) ho hs
      (fun i x hx ↦ lt_of_lt_of_le (by norm_num) (hv i x hx).1) hv
  have hl : OuterChartScaledBounded n ε fun i x ↦ (I i).bend x.2.1 := by
    choose C hC using h.bend_jets
    have h₁ : OuterChartJetBounded n (fun _ : P ↦ (univ : Set (ℝ × ℝ))) (fun _ ↦ univ)
        fun i ↦ (I i).bend :=
      ⟨fun i ↦ (h.bend i).contDiffOn, ∑ m ∈ Finset.range (n + 1), |C m|, fun m hm i y _ ↦
        ((hC m i y).trans (le_abs_self _)).trans (Finset.single_le_sum
          (f := fun m ↦ |C m|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))⟩
    exact h₁.comp_slope (h := fun _ x ↦ ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))) x) (OuterChartJetSlope.linear (fun _ ↦ _)
        fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) ho hs
          (fun _ ↦ mapsTo_univ _ _) (fun _ ↦ mapsTo_univ _ _)
  have hq := OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (OuterChartPairBounded.quadraticCorrection (n := n) (h.primitive_bounded hN hΛ a)).on_chart
      hN hΛ h.small a a
  have hp := OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)).offDiag fun p hp ↦
    (OuterChartPairBounded.on_chart (OuterChartPairBounded.linearCorrection (n := n) hN hΛ
      (jetBounded_outerChartPair h.envelopes hN hΛ (Finset.mem_offDiag.mp hp).2.2) p.1 p.2)
        hN hΛ h.small p.1 p.2).add'
      ((OuterChartPairBounded.on_chart (OuterChartPairBounded.quadraticCorrection (n := n)
        (jetBounded_outerChartPair h.envelopes hN hΛ (Finset.mem_offDiag.mp hp).2.2))
          hN hΛ h.small p.1 p.2).const_mul' h.abs_le)
  have hh : OuterChartScaledBounded n ε fun (_ : P) (_ : OutgoingJetPoint) ↦ (1 / 2 : ℝ) :=
    OuterChartScaledBounded.const' fun _ ↦ le_rfl
  have hq₀ := h.lead_bounded (n := n) hN hΛ
  have hu := h.correction_bounded (n := n) hN hΛ
  have hw := h.leadSlow_bounded (n := n) hN hΛ
  have hS₂ := (OuterChartScaledBounded.const' (n := n) (ε := ε) (c := fun i ↦ 2 * (I i).source)
    (C := 2 * S) fun i ↦ by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hS i) zero_le_two)
  have hd := hu.add' ((OuterChartScaledBounded.const' (c := fun _ ↦ -1) fun _ ↦ le_rfl).mul'
    (hq₀.mul' (hq₀.add' (hu.const_mul' h.abs_le))))
  refine (((((((hS₂.add' (hl.mul' hh)).add' hq).add' (hp.mul' hh)).add'
    (scaledBounded_outerChartTraceSource (Λ := Λ) (h.traces false) hJ h.small)).add'
    ((scaledBounded_outerChartTraceSource (Λ := Λ) (h.traces true) hJ h.small).const_mul' h.abs_le)).add'
    (hq₀.mul' hw)).add' ((hd.mul' ((h.leadFast_bounded (n := n) hN hΛ).add'
      (hw.const_mul' h.abs_le))).mul' hI)).congr' fun i x _ ↦ ?_
  dsimp only
  rw [neg_one_mul, ← sub_eq_add_neg, ← div_eq_mul_one_div, ← div_eq_mul_one_div]
  rfl

end OuterChartInputBounds

end NLW

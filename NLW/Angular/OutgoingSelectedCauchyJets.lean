module

public import NLW.Angular.OutgoingApproximation
public import NLW.Angular.OutgoingGraphCoefficients
public import NLW.Angular.OutgoingInitialJets
public import NLW.Angular.InwardActualTrace
public import NLW.Angular.LayerRightJets

import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace corrections and Cauchy jets at the outgoing matching graph -/

public section

open Set Filter
open scoped ContDiff Interval Topology

namespace NLW

/-- The first free-wave coefficient is obtained from the inward potential
after subtracting the unadjusted outgoing potential at the transition radius. -/
@[expose] noncomputable def outgoingFirstTraceCoeff (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (Gin : ℝ × ℝ → ℝ × ℝ → ℝ) (ε : ℝ)
    (y : ℝ × ℝ) : OutgoingLabel → ℂ :=
  outgoingPotentialTraceCoeff fun θ =>
    (Gin y θ - outgoingApproximatePotential N P Λ lam GinMean (fun _ _ => 0)
      (fun _ _ => 0) ε 1 y θ) / ε ^ 3

private theorem outgoing_approximate_potential_congr_first (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (c₁ c₁' c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) (h : c₁ y = c₁' y) :
    outgoingApproximatePotential N P Λ lam GinMean c₁ c₂ ε κ y θ =
      outgoingApproximatePotential N P Λ lam GinMean c₁' c₂ ε κ y θ := by
  unfold outgoingApproximatePotential
  exact congrArg (fun c =>
    (κ - 1) / 2 + GinMean y +
      ε ^ 2 * (∑ i : AngularIndex N, outgoingAngularPrimitive N Λ lam i
        (κ, y, outgoingAngularPhase N Λ ε i κ θ)) +
      ε ^ 3 * outgoingMixedPotential N Λ lam ε κ y θ +
      ((ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε κ θ c).re +
      ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε κ θ (c₂ y)).re) h

private theorem add_trace_gap (base target : ℝ) : base + (target - base) = target :=
  add_sub_cancel base target

/-- The canonical first free wave matches the selected inward potential at one. -/
theorem outgoing_first_trace_matches (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (Gin : ℝ × ℝ → ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (y θ : ℝ × ℝ)
    (hD : let D := fun θ => Gin y θ - (outgoingApproximatePotential N P Λ lam GinMean
          (fun _ _ => 0) (fun _ _ => 0) ε 1 y θ)
      ContDiff ℝ ∞ D ∧ angularMean D = 0 ∧
        (∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi)) ∧
        (∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi))) :
    outgoingApproximatePotential N P Λ lam GinMean
      (outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε) (fun _ _ => 0) ε 1 y θ =
      Gin y θ := by
  obtain ⟨hs, hm, h₁, h₂⟩ := hD
  let D := fun z => Gin y z - outgoingApproximatePotential N P Λ lam GinMean
    (fun _ _ => 0) (fun _ _ => 0) ε 1 y z
  let c := outgoingPotentialTraceCoeff (fun z => D z / ε ^ 3)
  have hc : outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε y = c := rfl
  have hcongr := outgoing_approximate_potential_congr_first N P Λ lam GinMean
    (outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε) (fun _ => c) (fun _ _ => 0) ε 1 y θ hc
  have hadjust := outgoing_first_potential_adjustment N P Λ lam GinMean
    hε (D := D) hs hm h₁ h₂ y θ
  have hcancel := add_trace_gap
    (outgoingApproximatePotential N P Λ lam GinMean (fun _ _ => 0) (fun _ _ => 0) ε 1 y θ)
    (Gin y θ)
  exact Eq.trans hcongr (Eq.trans hadjust hcancel)

/-- The second free-wave coefficient uses the mean-free layer potential gap
on the initial matching graph after the first correction. -/
@[expose] noncomputable def outgoingSecondTraceCoeff (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (Gin : ℝ × ℝ → ℝ × ℝ → ℝ)
    (GLayer B : ℝ × ℝ → ℝ × ℝ → ℝ) (ε : ℝ) (y : ℝ × ℝ) : OutgoingLabel → ℂ :=
  let D := fun θ => GLayer y θ - outgoingApproximatePotential N P Λ lam GinMean
    (outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε) (fun _ _ => 0) ε (B y θ) y θ
  outgoingPotentialTraceCoeff fun θ => (D θ - angularMean D) / ε ^ 4

/-- The inward potential on a packet chart, before substituting the
independent time angles. It uses the same chart and translation as the
actual inward velocity. -/
@[expose] noncomputable def InwardSequenceStage.inwardActualChartPotential
    {aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (ε : ℝ) (k : Fin P.count) (V : (ℝ × ℝ) × ℝ × Space → ℝ)
    (z : ℝ × InwardTraceParameters) : ℝ :=
  V (z.2.2 - ((Λ : ℝ) / (A.P : ℝ) / ε) • z.2.1,
    z.1, J⁻¹ • frameChart (P.centers k) J z.2.1)

/-- The selected inward velocity is twice the radial derivative of the
corresponding potential with the independent parameters held fixed. -/
theorem InwardSequenceStage.two_mul_deriv_inwardActualChartPotential
    {aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (ε : ℝ) (k : Fin P.count) {V : (ℝ × ℝ) × ℝ × Space → ℝ}
    (hV : Differentiable ℝ V) (κ : ℝ) (b : InwardTraceParameters) :
    2 * deriv (fun t => inwardActualChartPotential P A ε k V (t, b)) κ =
      inwardActualChartVelocity P A ε k V (κ, b) := by
  let p (t : ℝ) : (ℝ × ℝ) × ℝ × Space :=
    (b.2 - ((Λ : ℝ) / (A.P : ℝ) / ε) • b.1,
      t, J⁻¹ • frameChart (P.centers k) J b.1)
  have hp : HasDerivAt p (0, 1, 0) κ :=
    HasDerivAt.prodMk (hasDerivAt_const κ _)
      (HasDerivAt.prodMk (hasDerivAt_id' κ) (hasDerivAt_const κ _))
  exact congrArg (fun x : ℝ => 2 * x) ((hV (p κ)).hasFDerivAt.comp_hasDerivAt κ hp).deriv

/-- The outgoing approximate potential assembled from the actual inward
packet trace and the layer potential on the initial matching graph. -/
@[expose] noncomputable def outgoingSelectedApproximatePotential
    {aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (ε R₀ : ℝ) (k : Fin P.count) (V : (ℝ × ℝ) × ℝ × Space → ℝ)
    (g : OutgoingInitialGraph ((ℝ × ℝ) × (ℝ × ℝ)))
    (κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  let Gin := fun y θ => InwardSequenceStage.inwardActualChartPotential P A ε k V (1, y, θ)
  let GinMean := fun y => angularMean (Gin y)
  let B := fun y θ => g.graph (ε ^ 2 * R₀, y, θ)
  let GLayer := fun y θ => g.layerPotential (B y θ, y, θ)
  let c₁ := outgoingFirstTraceCoeff N A.P Λ (P.envelope k) GinMean Gin ε
  let c₂ := outgoingSecondTraceCoeff N A.P Λ (P.envelope k) GinMean Gin GLayer B ε
  outgoingApproximatePotential N A.P Λ (P.envelope k) GinMean c₁ c₂ ε κ y θ

private theorem segment_taylor_eq {f : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (1 + t * d)) :
    f (1 + d) - f 1 - d * deriv f 1 =
      ∫ t in (0 : ℝ)..1, d ^ 2 * (1 - t) * deriv (deriv f) (1 + t * d) := by
  let p (t : ℝ) := 1 + t * d
  let F (t : ℝ) := f (p t) + d * (1 - t) * deriv f (p t)
  have hp (t : ℝ) : HasDerivAt p d t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const d).const_add 1)
  have hf' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 (deriv f) (p t) :=
    (hf t ht).derivWithin (by decide)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (d ^ 2 * (1 - t) * deriv (deriv f) (p t)) t := by
    have h₁ := ((hf t ht).differentiableAt (by decide)).hasDerivAt.comp t (hp t)
    have h₂ := ((hf' t ht).differentiableAt (by decide)).hasDerivAt.comp t (hp t)
    have h₃ := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul d
    refine (h₁.add (h₃.mul h₂)).congr_deriv ?_
    change deriv f (p t) * d + (d * (0 - 1) * deriv f (p t) +
      d * (1 - t) * (deriv (deriv f) (p t) * d)) = _
    ring
  have hc : ContinuousOn (fun t => d ^ 2 * (1 - t) * deriv (deriv f) (p t))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have h : ContDiffAt ℝ 0 (deriv (deriv f)) (p t) := (hf' t ht).derivWithin (by decide)
    exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
      (h.continuousAt.comp (hp t).continuousAt)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp only [F, p, one_mul, zero_mul, add_zero, sub_self, mul_zero, sub_zero]
  ring

/-- The segment Taylor remainder at the moving radius has order three in
every fixed mixed derivative. The integrand uses the physical second radial
derivative multiplied by the small parameter. -/
theorem norm_iteratedFDeriv_outgoing_match_taylor_le
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    {V : Set (ℝ × X)} (hV : IsOpen V) {f : ℝ × X → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) {ε : ℝ} (hε : 0 < ε)
    {H : E → ℝ} {x : E → X} (hH : ContDiffOn ℝ ∞ H U) (hx : ContDiffOn ℝ ∞ x U)
    (hseg : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * (ε ^ 2 * H q), x q) ∈ V)
    {q : E} (hq : q ∈ U) (n : ℕ) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun z => H z ^ 2 * (1 - t) *
        (ε * deriv (deriv (fun r => f (r, x z))) (1 + t * (ε ^ 2 * H z)))) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun z => f (1 + ε ^ 2 * H z, x z) - f (1, x z) -
      (ε ^ 2 * H z) * deriv (fun r => f (r, x z)) 1) q‖ ≤ C * ε ^ 3 := by
  let e : ℝ × X := (1, 0)
  let D (g : ℝ × X → ℝ) (p : ℝ × X) := fderiv ℝ g p e
  have hD (g : ℝ × X → ℝ) (hg : ContDiffOn ℝ ∞ g V) :
      ContDiffOn ℝ ∞ (D g) V :=
    (hg.fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply contDiffOn_const
  have hslice (g : ℝ × X → ℝ) (hg : ContDiffOn ℝ ∞ g V) {r : ℝ} {y : X}
      (hp : (r, y) ∈ V) : deriv (fun u => g (u, y)) r = D g (r, y) := by
    have hd := (hg.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
    have he : HasDerivAt (fun u : ℝ => (u, y)) e r :=
      HasDerivAt.prodMk (hasDerivAt_id' r) (hasDerivAt_const r y)
    exact (hd.hasFDerivAt.comp_hasDerivAt r he).deriv
  have hsecond {r : ℝ} {y : X} (hp : (r, y) ∈ V) :
      deriv (deriv (fun u => f (u, y))) r = D (D f) (r, y) := by
    have hc : Continuous (fun u : ℝ => (u, y)) := continuous_id.prodMk continuous_const
    have he : deriv (fun u => f (u, y)) =ᶠ[𝓝 r] fun u => D f (u, y) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hp)] with u hu
      exact hslice f hf hu
    rw [he.deriv_eq]
    exact hslice (D f) (hD f hf) hp
  let p (w : E × ℝ) := (1 + w.2 * (ε ^ 2 * H w.1), x w.1)
  let F (w : E × ℝ) := H w.1 ^ 2 * (1 - w.2) * (ε * D (D f) (p w))
  have hfst : MapsTo (Prod.fst : E × ℝ → E) (U ×ˢ Icc (0 : ℝ) 1) U := fun _ h => h.1
  have hHp := hH.comp contDiff_fst.contDiffOn hfst
  have hp : ContDiffOn ℝ ∞ p (U ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_const.add (contDiff_snd.contDiffOn.mul (contDiffOn_const.mul hHp))).prodMk
      (hx.comp contDiff_fst.contDiffOn hfst)
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ Icc (0 : ℝ) 1) :=
    ((hHp.pow 2).mul (contDiffOn_const.sub contDiff_snd.contDiffOn)).mul
      (contDiffOn_const.mul ((hD (D f) (hD f hf)).comp hp (fun w hw => hseg w.1 hw.1 w.2 hw.2)))
  let A (z : E) := ∫ t in (0 : ℝ)..1, F (z, t)
  have hA : ContDiffAt ℝ ∞ A q :=
    (contDiffOn_unit_intervalIntegral (F := fun z t => F (z, t))
      hUc hU.uniqueDiffOn hF).contDiffAt (hU.mem_nhds hq)
  have hEq : (fun z => f (1 + ε ^ 2 * H z, x z) - f (1, x z) -
      (ε ^ 2 * H z) * deriv (fun r => f (r, x z)) 1) =ᶠ[𝓝 q] fun z => ε ^ 3 • A z := by
    filter_upwards [hU.mem_nhds hq] with z hz
    rw [segment_taylor_eq (f := fun r => f (r, x z)) (d := ε ^ 2 * H z)
      (fun t ht => ((hf.contDiffAt (hV.mem_nhds (hseg z hz t ht))).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp (1 + t * (ε ^ 2 * H z))
          (contDiffAt_id.prodMk (contDiffAt_const (c := x z))))]
    change _ = ε ^ 3 * A z
    rw [show A z = (∫ t in (0 : ℝ)..1, F (z, t)) from rfl, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only [F, p]
    rw [← hsecond (hseg z hz t ht)]
    ring
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' (hA.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hε.le _)
  apply norm_iteratedFDeriv_outgoing_segment_average_le hU hUc hF hq n
  intro t ht
  have he : (fun z => F (z, t)) =ᶠ[𝓝 q] fun z => H z ^ 2 * (1 - t) *
      (ε * deriv (deriv (fun r => f (r, x z))) (1 + t * (ε ^ 2 * H z))) := by
    filter_upwards [hU.mem_nhds hq] with z hz
    dsimp only [F, p]
    rw [hsecond (hseg z hz t ht)]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hC t ht

/-- The outgoing and inward leading radial slopes have identical mixed
tangential jets once the explicit outgoing slow trace is removed. -/
theorem InwardSequenceStage.History.outgoing_fast_slope_jets_eq
    {ι : Type*} {N Λ M : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {a J D : ι → ℝ} {aStar d : ℝ}
    {P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    {c : ℕ → ℝ} {ℓ : ℝ} {D₁ : ι → ℝ}
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count)
    (b : InwardTraceParameters) (n : ℕ) (v : Fin n → InwardTraceParameters)
    {ε : ℝ} (hε : ε ≠ 0)
    (hLam : ContDiff ℝ ∞ ((P u).envelope k))
    (hRange : ∀ y, (P u).envelope k y ∈ Icc (0 : ℝ) 1) :
    let lam := (P u).envelope k
    fastTraceAxialJet (a := a u) (fastTrace P (incidentLabels hN hΛ).d (S u r) k 0)
      1 v ((1, 0), b) =
        iteratedFDeriv ℝ n (fun z : InwardTraceParameters =>
          ε * (deriv (fun t => qOut N Λ lam ε t z.1 z.2) 1 -
            qOutSlowTrace N Λ lam z.1 z.2)) b v := by
  intro lam
  obtain ⟨_, hZ⟩ := History.fastTraceAxialJet_one_eq_incident
    hist hNlarge u ha₀ ha r hr k b n v
  obtain ⟨_, _, hTrace⟩ := exists_incident_trace hNlarge hΛ
  let Q (z : InwardTraceParameters) := angularPotential N (incidentAmplitude N Λ lam z.1)
  have he : (fun z : InwardTraceParameters =>
      ε * (deriv (fun t => qOut N Λ lam ε t z.1 z.2) 1 -
        qOutSlowTrace N Λ lam z.1 z.2)) =
      (fun z => -(angularSecond (Q z) (angularX N Λ) z.2 +
        angularSecond (Q z) (angularY N Λ) z.2) / 4) := by
    funext z
    rw [deriv_qOut_one hN (by omega : 0 < Λ) hLam hRange, add_sub_cancel_right,
      ← mul_assoc, mul_one_div_cancel hε, one_mul, ((hTrace lam hLam hRange).2 z.1 z.2).2.deriv]
  rw [he]
  exact hZ

/-- The normalized error at positive radial order retains the inverse-radius
gain from the layer, once the order-three matching error is absorbed by
choosing the small parameter after the initial radius. -/
theorem exists_outgoing_positive_radial_jet_bound (m j : ℕ) (hj : 1 ≤ j)
    {Γmax : ℝ} (hΓmax : 0 < Γmax) :
    ∃ C > 0, ∀ {Γ R ε T z : ℝ}, 0 < Γ → Γ ≤ Γmax → 1 ≤ R → 0 < ε →
      T * ε * R ≤ 1 →
      |z - ε ^ 2 * iteratedDeriv m
          (fun γ => iteratedDeriv j (fun r => r - layerRoot γ r) R) Γ| ≤ T * ε ^ 3 →
      |z| ≤ C * ε ^ 2 / R := by
  obtain ⟨C, hC, hLayer⟩ := abs_iteratedDeriv_layer_defect_coeff_le m j hj hΓmax
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  intro Γ R ε T z hΓ hmax hR hε hsmall herr
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hT : T * ε ^ 3 ≤ ε ^ 2 / R := by
    apply (le_div_iff₀ hRp).mpr
    calc
      T * ε ^ 3 * R = (T * ε * R) * ε ^ 2 := by ring
      _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ε)
      _ = ε ^ 2 := one_mul _
  let w := ε ^ 2 * iteratedDeriv m
    (fun γ => iteratedDeriv j (fun r => r - layerRoot γ r) R) Γ
  calc
    |z| ≤ |z - w| + |w| := by simpa only [sub_add_cancel] using abs_add_le (z - w) w
    _ ≤ T * ε ^ 3 + ε ^ 2 * (C / R) := by
      apply add_le_add herr
      dsimp only [w]
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left (hLayer hΓ hmax hR) (sq_nonneg ε)
    _ ≤ ε ^ 2 / R + ε ^ 2 * (C / R) := add_le_add_left hT _
    _ = _ := by ring

/-- The inverse-radius gain persists through the slow derivatives of a
positive spatially varying layer coefficient. -/
theorem exists_norm_iteratedFDeriv_outgoing_layer_radial_defect_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n j : ℕ) (hj : 1 ≤ j) {Γmax : ℝ} (hmax : 0 < Γmax) :
    ∃ C > 0, ∀ {Γ : E → ℝ}, ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) →
      ∀ {R₀ : ℝ}, 1 ≤ R₀ → ∀ (x : E) {D : ℝ}, Γ x ≤ Γmax →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Γ x‖ ≤ D ^ i) →
      ‖iteratedFDeriv ℝ n (fun y =>
        iteratedDeriv j (fun r => r - layerRoot (Γ y) r) R₀) x‖ ≤
        (n.factorial : ℝ) * (C / R₀) * D ^ n := by
  choose A hA hbound using (fun m => abs_iteratedDeriv_layer_defect_coeff_le m j hj hmax)
  let C := ∑ i ∈ Finset.range (n + 1), A i
  have hAi (i : ℕ) (hi : i ≤ n) : A i ≤ C :=
    Finset.single_le_sum (fun k _ => (hA k).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨C, (hA 0).trans_le (hAi 0 (Nat.zero_le n)), ?_⟩
  intro Γ hΓ hpos R₀ hR x D hΓmax hD
  let f (γ : ℝ) := iteratedDeriv j (fun r => r - layerRoot γ r) R₀
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := by
    intro γ hγ
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    have hk' : k + 1 = j := by omega
    let z (γ : ℝ) := (γ + layerRoot γ R₀)⁻¹
    have hγp : 0 < γ := hγ
    have hpair : ContDiffAt ℝ ∞ (fun η : ℝ => (η, R₀)) γ :=
      contDiffAt_id.prodMk contDiffAt_const
    have hR' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => layerRoot p.1 p.2) (γ, R₀) :=
      contDiffAt_layer_root hγp
    have hroot : ContDiffAt ℝ ∞ (fun η => layerRoot η R₀) γ :=
      ContDiffAt.fun_comp (g := fun p : ℝ × ℝ => layerRoot p.1 p.2)
        (f := fun η : ℝ => (η, R₀)) γ hR' hpair
    have hz : ContDiffAt ℝ ∞ z γ :=
      (contDiffAt_id.add hroot).inv (add_pos hγp (layer_root_pos hγp)).ne'
    have hpoly (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun t => p.eval t) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
      | monomial m a =>
        simp only [Polynomial.eval_monomial]
        exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => a)).mul
          ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).pow m)
    have hform : ContDiffAt ℝ ∞
        (fun η => η * z η ^ (k + 1) * (layerRightJetPoly k).eval (η * z η)) γ :=
      (contDiffAt_id.mul (hz.pow _)).mul
        ((hpoly (layerRightJetPoly k)).contDiffAt.comp γ (contDiffAt_id.mul hz))
    apply (hform.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hγp] with η hη
    exact hk' ▸ iteratedDeriv_layer_defect_eq hη k
  have hrange : range Γ ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨y, rfl⟩
    exact hpos y
  refine norm_iteratedFDeriv_comp_le' (f := Γ) hrange isOpen_Ioi.uniqueDiffOn hf hΓ
    (show (n : ℕ∞ω) ≤ ∞ by simp) x ?_ hD
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos x),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (hbound i (hpos x) hΓmax hR).trans
    (div_le_div_of_nonneg_right (hAi i hi) (zero_le_one.trans hR))

/-- The undifferentiated layer defect and the bounded interface velocity
correction give the logarithmic initial velocity scale. -/
theorem abs_outgoing_initial_velocity_le
    {Γ Γmax R₀ ε C T w c₂ : ℝ} (hΓ : 0 < Γ) (hmax : Γ ≤ Γmax) (hR₀ : 1 ≤ R₀)
    (hc₂ : |c₂| ≤ C) (hsmall : T * ε ≤ 1)
    (hmatch : |w - ε ^ 2 * (R₀ - layerRoot Γ R₀ + c₂)| ≤ T * ε ^ 3) :
    |w| ≤ (Γmax + C + 1) * ε ^ 2 * (1 + Real.log R₀) := by
  obtain ⟨hdef, hlog⟩ := layer_root_right_defect hΓ hR₀
  have hl : 0 ≤ Real.log R₀ := Real.log_nonneg hR₀
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₂
  have hMax : 0 ≤ Γmax := hΓ.le.trans hmax
  let a := ε ^ 2 * (R₀ - layerRoot Γ R₀ + c₂)
  have ha : |a| ≤ ε ^ 2 * (Γmax * Real.log R₀ + C) := by
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hd : |R₀ - layerRoot Γ R₀| ≤ Γmax * Real.log R₀ := by
      rw [abs_of_nonneg hdef]
      exact hlog.trans (mul_le_mul_of_nonneg_right hmax hl)
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hd hc₂)) (sq_nonneg ε)
  have hE : T * ε ^ 3 ≤ ε ^ 2 := by
    calc
      T * ε ^ 3 = (T * ε) * ε ^ 2 := by ring
      _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ε)
      _ = ε ^ 2 := one_mul _
  calc
    |w| ≤ |w - a| + |a| := by simpa only [sub_add_cancel] using abs_add_le (w - a) a
    _ ≤ ε ^ 2 + ε ^ 2 * (Γmax * Real.log R₀ + C) :=
      add_le_add (hmatch.trans hE) ha
    _ ≤ _ := by
      have h := mul_nonneg (sq_nonneg ε)
        (add_nonneg hMax (mul_nonneg (by linarith only [hC]) hl) :
          0 ≤ Γmax + (C + 1) * Real.log R₀)
      nlinarith only [h]

/-- The scaled angular derivative of the remaining mean uses only the
slow component of the direction. The nonconstant remainder contributes
at the same order because it carries a fifth power before scaling. -/
theorem outgoing_gradient_mean_transport_split
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ε : ℝ} (hε : ε ≠ 0) {M : X → ℝ} {E : X × Y → ℝ} {x : X} {θ : Y}
    (hM : DifferentiableAt ℝ M x) (hE : DifferentiableAt ℝ E (x, θ))
    (v : X) (w : Y) :
    fderiv ℝ (fun p : X × Y => ε ^ 4 * M p.1 + ε ^ 5 * E p) (x, θ) (ε • v, w) / ε =
      ε ^ 4 * (fderiv ℝ M x v + fderiv ℝ E (x, θ) (ε • v, w)) := by
  have hm := hM.hasFDerivAt.comp (x, θ) (hasFDerivAt_fst (p := (x, θ)))
  change fderiv ℝ ((fun p => ε ^ 4 * (M ∘ Prod.fst) p) +
    (fun p => ε ^ 5 * E p)) (x, θ) (ε • v, w) / ε = _
  rw [((hm.const_mul (ε ^ 4)).add (hE.hasFDerivAt.const_mul (ε ^ 5))).fderiv]
  simp [smul_eq_mul]
  field_simp

/-- After the second correction, the potential gap is its original torus
mean plus the displacement of the free-wave trace from one to the graph. -/
theorem outgoing_second_trace_gap_eq (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (Gin : ℝ × ℝ → ℝ × ℝ → ℝ)
    (GLayer B : ℝ × ℝ → ℝ × ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (y θ : ℝ × ℝ)
    (hD : let D := fun θ => GLayer y θ -
        (outgoingApproximatePotential N P Λ lam GinMean
          (outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε) (fun _ _ => 0) ε (B y θ) y θ)
      ContDiff ℝ ∞ D ∧
        (∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi)) ∧
        (∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi))) :
    let c₁ := outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε
    let c₂ := outgoingSecondTraceCoeff N P Λ lam GinMean Gin GLayer B ε
    let D := fun θ => GLayer y θ -
      (outgoingApproximatePotential N P Λ lam GinMean c₁ (fun _ _ => 0) ε (B y θ) y θ)
    GLayer y θ - outgoingApproximatePotential N P Λ lam GinMean c₁ c₂ ε (B y θ) y θ =
      angularMean D + ε ^ 4 * (outgoingTraceSeries P Λ ε 1 θ (c₂ y) -
        outgoingTraceSeries P Λ ε (B y θ) θ (c₂ y)).re := by
  intro c₁ c₂ D
  obtain ⟨hDf, hp₁, hp₂⟩ := hD
  let f := fun θ => (D θ - angularMean D) / ε ^ 4
  have hf : ContDiff ℝ ∞ f := (hDf.sub contDiff_const).div_const _
  have hf₁ (t : ℝ) : Function.Periodic (fun s => f (s, t)) (2 * Real.pi) :=
    fun s => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hp₁ t s)
  have hf₂ (s : ℝ) : Function.Periodic (fun t => f (s, t)) (2 * Real.pi) :=
    fun t => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hp₂ s t)
  have hf₀ : angularMean f = 0 := by
    unfold f
    simp_rw [div_eq_inv_mul]
    rw [angularMean_const_mul, angularMean_sub hDf.continuous continuous_const,
      angularMean_const, sub_self, mul_zero]
  have hTrace : ε ^ 4 * (outgoingTraceSeries P Λ ε 1 θ (c₂ y)).re = D θ - angularMean D := by
    change ε ^ 4 * (outgoingTraceSeries P Λ ε 1 θ (outgoingPotentialTraceCoeff f)).re = _
    rw [outgoing_trace_series_one_eq_of_zero_mean hf hf₁ hf₂ hf₀, Complex.ofReal_re]
    dsimp only [f]
    field_simp
  have hZero : outgoingTraceSeries P Λ ε (B y θ) θ (fun _ => 0) = 0 := by
    simp only [outgoingTraceSeries, mul_zero, tsum_zero]
  rw [Complex.sub_re, mul_sub, hTrace]
  dsimp only [D]
  simp only [outgoingApproximatePotential, hZero, mul_zero, Complex.zero_re, add_zero,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

/-- For the canonical second correction, the normalized mean is differentiated
only in the slow direction. The trace displacement appears divided by one
power of the small parameter. -/
theorem outgoing_second_trace_scaled_gradient_eq (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (Gin GLayer B : ℝ × ℝ → ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (y θ v w : ℝ × ℝ)
    (hD : ∀ y, let D := fun θ => GLayer y θ -
        (outgoingApproximatePotential N P Λ lam GinMean
          (outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε) (fun _ _ => 0) ε (B y θ) y θ)
      ContDiff ℝ ∞ D ∧
        (∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi)) ∧
        (∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi)))
    (hJet :
      let c₁ := outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε
      let c₂ := outgoingSecondTraceCoeff N P Λ lam GinMean Gin GLayer B ε
      let D := fun y θ => GLayer y θ -
        (outgoingApproximatePotential N P Λ lam GinMean c₁ (fun _ _ => 0) ε (B y θ) y θ)
      let M := fun y => angularMean (D y) / ε ^ 4
      let F := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (outgoingTraceSeries P Λ ε 1 p.2 (c₂ p.1) -
          outgoingTraceSeries P Λ ε (B p.1 p.2) p.2 (c₂ p.1)).re / ε
      DifferentiableAt ℝ M y ∧ DifferentiableAt ℝ F (y, θ)) :
    let c₁ := outgoingFirstTraceCoeff N P Λ lam GinMean Gin ε
    let c₂ := outgoingSecondTraceCoeff N P Λ lam GinMean Gin GLayer B ε
    let D := fun y θ => GLayer y θ -
      (outgoingApproximatePotential N P Λ lam GinMean c₁ (fun _ _ => 0) ε (B y θ) y θ)
    let M := fun y => angularMean (D y) / ε ^ 4
    let F := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (outgoingTraceSeries P Λ ε 1 p.2 (c₂ p.1) -
        outgoingTraceSeries P Λ ε (B p.1 p.2) p.2 (c₂ p.1)).re / ε
    fderiv ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => GLayer p.1 p.2 -
      outgoingApproximatePotential N P Λ lam GinMean c₁ c₂ ε (B p.1 p.2) p.1 p.2)
      (y, θ) (ε • v, w) / ε =
        ε ^ 4 * (fderiv ℝ M y v + fderiv ℝ F (y, θ) (ε • v, w)) := by
  intro c₁ c₂ D M F
  have he : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => GLayer p.1 p.2 -
      outgoingApproximatePotential N P Λ lam GinMean c₁ c₂ ε (B p.1 p.2) p.1 p.2) =
      fun p => ε ^ 4 * M p.1 + ε ^ 5 * F p := by
    funext p
    rw [outgoing_second_trace_gap_eq N P Λ lam GinMean Gin GLayer B hε p.1 p.2 (hD p.1)]
    dsimp only [M, F]
    field_simp
    rfl
  rw [he]
  exact outgoing_gradient_mean_transport_split hε hJet.1 hJet.2 v w

/-- An order-one error in the normalized mass preserves a uniform lower
bound proportional to the initial radius. -/
theorem outgoing_initial_normalized_mass_lower
    {Γ Γmax R₀ A E ε : ℝ} (hΓ : 0 < Γ) (hmax : Γ ≤ Γmax) (hR : 1 ≤ R₀)
    (hError : |A - (Γ + layerRoot Γ R₀)| ≤ E * ε)
    (hsmall : E * ε ≤ R₀ / (2 * (1 + Γmax))) :
    R₀ / (2 * (1 + Γmax)) ≤ A := by
  have hpos : 0 < 1 + Γ := by linarith only [hΓ]
  have hRoot := (layer_root_right_bounds hΓ hR).1
  have hLower : R₀ / (1 + Γmax) ≤ layerRoot Γ R₀ :=
    (div_le_div_of_nonneg_left (zero_le_one.trans hR) hpos
      (add_le_add_right hmax 1)).trans hRoot
  have hAbs := (abs_le.mp hError).1
  have hHalf : R₀ / (1 + Γmax) = 2 * (R₀ / (2 * (1 + Γmax))) := by
    rw [mul_comm 2 (1 + Γmax), div_mul_eq_div_div, mul_div_cancel₀]
    norm_num
  rw [hHalf] at hLower
  linarith only [hLower, hAbs, hsmall, hΓ]

/-- The graph gradient equation gives one factor of the small parameter at
every positive normal order in the rescaled radius. The tangential derivative
falls on the speed times the velocity gap. -/
theorem norm_iteratedFDeriv_outgoing_positive_gradient_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B G Gout R Rout dB : ℝ × E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 2 G) (hGout : ContDiff ℝ 2 Gout)
    (hR : ContDiff ℝ 1 R) (hRout : ContDiff ℝ 1 Rout) (hdB : ContDiff ℝ 1 dB)
    (hBs : ∀ r y, HasDerivAt (fun t => B (t, y)) (-(ε ^ 2 * dB (r, y))) r)
    (hRG : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hRoutG : ∀ p, Rout p = 2 * fderiv ℝ Gout p (1, 0))
    (r : ℝ) (x Y : E) (n k : ℕ) {C : ℝ}
    (hJ : let F := fun y => iteratedDeriv k (fun t =>
        fderiv ℝ (fun z => dB (t, z) * outgoingGraphDifference B R Rout (t, z)) y Y) r
      ContDiffAt ℝ n F x ∧ ‖iteratedFDeriv ℝ n F x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => iteratedDeriv (k + 1)
      (fun t => outgoingGradient ε (outgoingGraphDifference B G Gout) t y Y) r) x‖ ≤
      (ε / 2) * C := by
  let D (t : ℝ) (y : E) :=
    fderiv ℝ (fun z => dB (t, z) * outgoingGraphDifference B R Rout (t, z)) y Y
  have he (y : E) : deriv (fun t => outgoingGradient ε
      (outgoingGraphDifference B G Gout) t y Y) = fun t => -(ε / 2) * D t y := by
    funext t
    rw [(hasDerivAt_outgoing_graph_gradient (ε := ε) (dB := fun z => ε ^ 2 * dB (t, z))
      hB hG hGout (hBs t) hRG hRoutG y Y).deriv]
    let d (z : E) := dB (t, z) * outgoingGraphDifference B R Rout (t, z)
    have hp : ContDiff ℝ 1 (fun p : ℝ × E => (B p, p.2)) :=
      ((hB.of_le (by decide)).prodMk contDiff_snd)
    have hw : ContDiff ℝ 1 (outgoingGraphDifference B R Rout) :=
      (hR.comp hp).sub (hRout.comp hp)
    have hd : DifferentiableAt ℝ d y :=
      (((hdB.mul hw).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y)
    have hmul : (fun z => ε ^ 2 * dB (t, z) * outgoingGraphDifference B R Rout (t, z)) =
        (fun z => ε ^ 2 * d z) := funext fun z => mul_assoc _ _ _
    rw [hmul, (hd.hasFDerivAt.const_mul (ε ^ 2)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    change -(ε ^ 2 * D t y) / (2 * ε) = _
    field_simp
  have he' : (fun y => iteratedDeriv (k + 1)
      (fun t => outgoingGradient ε (outgoingGraphDifference B G Gout) t y Y) r) =
      fun y => (-(ε / 2)) • iteratedDeriv k (fun t => D t y) r := by
    funext y
    rw [iteratedDeriv_succ', he y, iteratedDeriv_const_mul_field, smul_eq_mul]
  rw [he', iteratedFDeriv_const_smul_apply' hJ.1, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hε.le zero_le_two)]
  exact mul_le_mul_of_nonneg_left hJ.2 (div_nonneg hε.le zero_le_two)

private theorem norm_iteratedFDeriv_mul_le_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {q : E} (hq : q ∈ U)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (n : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f q‖ ≤ A)
    (hgJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g q‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) q‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hq
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hq] at h
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfJ i hin) (Nat.cast_nonneg _))
    (hgJ (n - i) (Nat.sub_le ..)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)

/-- The mixed velocity matching error is the sum of the layer error, the
segment Taylor error, the negative graph error, and a product of the
normalized slope error and the graph displacement. -/
theorem norm_iteratedFDeriv_outgoing_match_velocity_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {q : E} (hq : q ∈ U)
    {ε : ℝ} (hε : 0 < ε) {H fAtGraph fAtOne fSlope r u₀ Q RL Rout : E → ℝ} {c₀ : ℝ}
    (n : ℕ) {L T G A S : ℝ} (hA : 0 ≤ A)
    (hH : ContDiffOn ℝ ∞ H U)
    (hSlope : ContDiffOn ℝ ∞ (fun z => (fSlope z + 1) / ε) U)
    (hHJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i H q‖ ≤ A)
    (hSlopeJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun z => (fSlope z + 1) / ε) q‖ ≤ S)
    (hLayer : ContDiffAt ℝ n (fun z => RL z - (Rout z + fAtGraph z - ε ^ 2 * u₀ z)) q)
    (hTaylor : ContDiffAt ℝ n (fun z => fAtGraph z - fAtOne z - ε ^ 2 * H z * fSlope z) q)
    (hGraph : ContDiffAt ℝ n (fun z => ε ^ 2 * H z - ε ^ 2 * (Q z + c₀ - r z)) q)
    (hLJ : ‖iteratedFDeriv ℝ n (fun z => RL z - (Rout z + fAtGraph z - ε ^ 2 * u₀ z)) q‖ ≤
      L * ε ^ 3)
    (hTJ : ‖iteratedFDeriv ℝ n (fun z => fAtGraph z - fAtOne z - ε ^ 2 * H z * fSlope z) q‖ ≤
      T * ε ^ 3)
    (hGJ : ‖iteratedFDeriv ℝ n (fun z => ε ^ 2 * H z - ε ^ 2 * (Q z + c₀ - r z)) q‖ ≤
      G * ε ^ 3) :
    ‖iteratedFDeriv ℝ n (fun z => RL z - Rout z -
      ε ^ 2 * (r z - u₀ z + (fAtOne z / ε ^ 2 - Q z - c₀))) q‖ ≤
      (L + T + G + ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * S) * ε ^ 3 := by
  let layer z := RL z - (Rout z + fAtGraph z - ε ^ 2 * u₀ z)
  let taylor z := fAtGraph z - fAtOne z - ε ^ 2 * H z * fSlope z
  let graph z := ε ^ 2 * H z - ε ^ 2 * (Q z + c₀ - r z)
  let slope z := H z * ((fSlope z + 1) / ε)
  have hsm : ContDiffAt ℝ n slope q :=
    ((hH.mul hSlope).contDiffAt (hU.mem_nhds hq)).of_le (by simp)
  have he : (fun z => RL z - Rout z -
      ε ^ 2 * (r z - u₀ z + (fAtOne z / ε ^ 2 - Q z - c₀))) =
      (fun z => ((layer z + taylor z) - graph z) + ε ^ 3 • slope z) := by
    funext z
    dsimp only [layer, taylor, graph, slope, smul_eq_mul]
    field_simp
    ring
  rw [he, fun_iteratedFDeriv_add_apply ((hLayer.add hTaylor).sub hGraph) (hsm.const_smul _),
    fun_iteratedFDeriv_sub_apply (hLayer.add hTaylor) hGraph,
    fun_iteratedFDeriv_add_apply hLayer hTaylor, iteratedFDeriv_const_smul_apply' hsm]
  have hsJ := norm_iteratedFDeriv_mul_le_sum hU hq hH hSlope n hA hHJ hSlopeJ
  have hSlopeErr : ‖ε ^ 3 • iteratedFDeriv ℝ n slope q‖ ≤
      ε ^ 3 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * S := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
    exact mul_le_mul_of_nonneg_left hsJ (pow_nonneg hε.le _)
  calc
    _ ≤ (L * ε ^ 3 + T * ε ^ 3) + G * ε ^ 3 +
        ε ^ 3 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * S :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hLJ hTJ)) hGJ)) hSlopeErr)
    _ = _ := by ring

namespace OutgoingInitialGraph

/-- A smooth reciprocal agreeing with inversion above half the layer margin. -/
@[expose] noncomputable def initialLayerReciprocal (b t : ℝ) : ℝ :=
  t / (t ^ 2 + (1 - Real.smoothTransition (4 * t / b - 1)))

private theorem contDiff_initialLayerReciprocal (b : ℝ) :
    ContDiff ℝ ∞ (initialLayerReciprocal b) := by
  have hd : ContDiff ℝ ∞ (fun t : ℝ => t ^ 2 + (1 - Real.smoothTransition (4 * t / b - 1))) :=
    (contDiff_id.pow 2).add (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const b).sub contDiff_const)))
  apply contDiff_id.div hd
  intro t
  by_cases ht : t = 0
  · subst t
    rw [show 4 * (0 : ℝ) / b - 1 = -1 by simp, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))).ne'

private theorem initialLayerReciprocal_eq {b t : ℝ} (hb : 0 < b) (ht : b / 2 < t) :
    initialLayerReciprocal b t = 1 / t := by
  have hχ : 1 ≤ 4 * t / b - 1 := by
    apply le_sub_iff_add_le.mpr
    exact (le_div_iff₀ hb).mpr (by linarith only [ht])
  rw [initialLayerReciprocal, Real.smoothTransition.one_of_one_le hχ, sub_self, add_zero]
  have ht' : 0 < t := (by positivity : 0 < b / 2).trans ht
  field_simp [ht'.ne']

/-- The evaluated layer residual divided by the truncation power. The
reciprocal is smoothly extended away from the positive initial trace so
that mixed jet estimates can use an ordinary smooth representative. -/
@[expose] noncomputable def evaluatedInitialLayerResidual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : OutgoingInitialGraph E) (b ε : ℝ) (j : ℕ) (q : ℝ × E) : ℝ :=
  let p := (g.graph q, q.2)
  (inwardTraceDirectional (0, g.fast) g.layerVelocity p / ε +
    (g.graph q - initialLayerReciprocal b (g.layerTrace q)) * g.layerRadial q +
    2 * g.lowerOrder q +
    (graphSecond g.layerPotential p (0, g.angular₁) +
      graphSecond g.layerPotential p (0, g.angular₂)) / (2 * ε ^ 2)) / ε ^ j

/-- The evaluated residual representative is smooth for smooth graph and
layer fields. -/
theorem contDiff_evaluatedInitialLayerResidual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : OutgoingInitialGraph E) (b ε : ℝ) (j : ℕ)
    (hB : ContDiff ℝ ∞ g.graph) (hGL : ContDiff ℝ ∞ g.layerPotential)
    (hRL : ContDiff ℝ ∞ g.layerVelocity) (hL : ContDiff ℝ ∞ g.lowerOrder) :
    ContDiff ℝ ∞ (g.evaluatedInitialLayerResidual b ε j) := by
  have hp := hB.prodMk (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × E → E))
  have hD (v : ℝ × E) := (contDiff_inwardTraceDirectional hRL v).comp hp
  have hD₂ (v : ℝ × E) :=
    (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hGL v) v).comp hp
  have hrec := (contDiff_initialLayerReciprocal b).comp (hRL.comp hp)
  unfold evaluatedInitialLayerResidual
  exact (((((hD (0, g.fast)).div_const ε).add
    ((hB.sub hrec).mul (hD (1, 0)))).add (contDiff_const.mul hL)).add
      (((hD₂ (0, g.angular₁)).add (hD₂ (0, g.angular₂))).div_const _)).div_const _

/-- The evaluated residual agrees with the flat layer residual germ at a
section where the trace has the positive layer margin. -/
theorem evaluatedInitialLayerResidual_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : OutgoingInitialGraph E) {b ε : ℝ} (hb : 0 < b) (j : ℕ)
    {q : ℝ × E} (hq : b ≤ g.layerTrace q)
    (hB : Continuous g.graph) (hRL : Continuous g.layerVelocity) :
    g.evaluatedInitialLayerResidual b ε j =ᶠ[𝓝 q] fun p => g.layerResidual ε p / ε ^ j := by
  have hc : Continuous g.layerTrace := hRL.comp (hB.prodMk continuous_snd)
  have hhalf : b / 2 < b := by linarith only [hb]
  have hl : b / 2 < g.layerTrace q := hhalf.trans_le hq
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hl] with p hp
  simp only [evaluatedInitialLayerResidual, layerResidual, flatGraphResidual,
    initialLayerReciprocal_eq hb hp]

/-- Transfer the layer Cauchy jets to the solution starting from its Cauchy
data. The mass expansion supplies the lower bound for the normalized time
coefficient. The evaluated scaled residual must represent the layer germ. -/
theorem outgoing_initial_jets_of_layer_mass_expansion
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : I → OutgoingInitialGraph E) (ε : I → ℝ) {R₀ Γmax b₀ T : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓmax : 0 < Γmax) (hb₀ : 0 < b₀)
    (Γ : I → E → ℝ) (S V : I → Set E) (m l j : ℕ) (hj : m + 2 < j)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hsmall : ∀ i, T * ε i ≤ R₀ / (2 * (1 + Γmax)))
    (hB : ∀ i, ContDiff ℝ ∞ (g i).graph) (hG : ∀ i, ContDiff ℝ ∞ (g i).potential)
    (hGL : ∀ i, ContDiff ℝ ∞ (g i).layerPotential)
    (hR : ∀ i, ContDiff ℝ ∞ (g i).velocity) (hRL : ∀ i, ContDiff ℝ ∞ (g i).layerVelocity)
    (hv : ∀ i p, (g i).velocity p = 2 * inwardTraceDirectional (1, 0) (g i).potential p)
    (hvL : ∀ i p, (g i).layerVelocity p = 2 * inwardTraceDirectional (1, 0) (g i).layerPotential p)
    (hv₀ : ∀ i, (g i).fast ∈ V i) (hv₁ : ∀ i, (g i).angular₁ ∈ V i)
    (hv₂ : ∀ i, (g i).angular₂ ∈ V i)
    (hF₀ : ∀ i x, x ∈ S i → (g i).residual (ε i)
      =ᶠ[nhdsWithin (ε i ^ 2 * R₀, x) (Ici (ε i ^ 2 * R₀) ×ˢ univ)] fun _ => 0)
    (hL₀ : ∀ i x, x ∈ S i → b₀ ≤ (g i).layerTrace (ε i ^ 2 * R₀, x))
    (hMass : ∀ i x, x ∈ S i →
      0 < Γ i x ∧ Γ i x ≤ Γmax ∧
      |(g i).timeCoeff (ε i) (ε i ^ 2 * R₀, x) / ε i ^ 2 -
        (Γ i x + layerRoot (Γ i x) R₀)| ≤ T * ε i)
    (hVelocity : ∀ i x, x ∈ S i →
      (fun y => (g i).velocityDifference (ε i ^ 2 * R₀, y)) =ᶠ[𝓝 x] fun _ => 0)
    (hPotential : ∀ i x, x ∈ S i →
      (fun y => outgoingGraphDifference (g i).graph (g i).potential (g i).layerPotential
        (ε i ^ 2 * R₀, y)) =ᶠ[𝓝 x] fun _ => 0)
    (hLower : ∀ i, ContDiff ℝ ∞ (g i).lowerOrder)
    (hcoeff :
      let J := OutgoingJetBound (fun i => ε i ^ 3) (fun i => ε i ^ 2 * R₀) S V m (m + l)
      J (fun i => (g i).layerTrace) ∧ J (fun i => (g i).layerTimeMass (ε i)) ∧
      J (fun i => (g i).speed) ∧ J (fun i => (g i).slope (ε i) (g i).angular₁) ∧
      J (fun i => (g i).slope (ε i) (g i).angular₂) ∧ J (fun i => (g i).curvature (ε i)) ∧
      J (fun i => (g i).layerRadial) ∧
      J (fun i => (g i).evaluatedInitialLayerResidual b₀ (ε i) j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ S i → ∀ w : List (Option E),
      w.length ≤ m + l → w.countP Option.isNone ≤ m →
      (∀ v, some v ∈ w → v ∈ V i) →
      |outgoingJetWord 1 w (fun q => (g i).velocityDifference (ε i ^ 2 * q.1, q.2)) (R₀, x)| ≤
        C * ε i ^ (j + 1 - w.countP Option.isNone) ∧
      (∀ v ∈ ({(g i).angular₁, (g i).angular₂} : Set E),
        |outgoingJetWord 1 w (fun q => (g i).gradientDifference (ε i) v (ε i ^ 2 * q.1, q.2))
          (R₀, x)| ≤ C * ε i ^ (j + 3 - w.countP Option.isNone)) := by
  have hg₀ (i : I) (x : E) (hx : x ∈ S i) (v : E) :
      (fun y => (g i).gradientDifference (ε i) v (ε i ^ 2 * R₀, y)) =ᶠ[𝓝 x]
        fun _ => 0 := by
    filter_upwards [(hPotential i x hx).eventuallyEq_nhds] with y hy
    unfold gradientDifference outgoingGradient
    rw [hy.fderiv_eq]
    simp
  have ha₀ : 0 < R₀ / (2 * (1 + Γmax)) :=
    div_pos (zero_lt_one.trans_le hR₀) (by positivity)
  refine outgoing_initial_mixed_jets g ε R₀ S V m l j hj hε hε₁ hB hG hGL hR hRL
    hv hvL hv₀ hv₁ hv₂ ha₀ hb₀ hF₀ hL₀ ?_ hVelocity
    (fun i x hx => hg₀ i x hx _) (fun i x hx => hg₀ i x hx _)
    (fun i => (g i).evaluatedInitialLayerResidual b₀ (ε i) j)
    (fun i => (g i).contDiff_evaluatedInitialLayerResidual b₀ (ε i) j (hB i) (hGL i) (hRL i)
      (hLower i))
    (fun i x hx => (g i).evaluatedInitialLayerResidual_eventuallyEq hb₀ j (hL₀ i x hx)
      (hB i).continuous (hRL i).continuous) hcoeff
  intro i x hx
  obtain ⟨hp, hmax, herror⟩ := hMass i x hx
  exact outgoing_initial_normalized_mass_lower hp hmax hR₀ herror (hsmall i)

end OutgoingInitialGraph

end NLW

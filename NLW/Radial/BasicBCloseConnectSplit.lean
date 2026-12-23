module

public import NLW.Radial.BasicBCloseConnectBallSource
public import NLW.Radial.JoinedPhysicalCompletion

import all NLW.Radial.BasicBCloseConnectSource
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedPhysicalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the source of the perturbed equation

Section 5.4, (5.40), (5.38). The source of the perturbed equation is the modal source of the shoots
plus an arbitrary square integrable perturbation. In the shell the difference of the weighted
sources is the weighted perturbation. In the ball the difference of the physical pairings is the
pairing of the localized multiplier with the transported perturbation. So the errors of the basic
estimate involve the perturbation only.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

variable {ι : Type*}

/-- Section 5.4, (5.40), the shell source: the weighted shell sources of the modal source and of the
full source, with the norm bound of the full source. Their difference is the weighted perturbation.
-/
theorem exists_weighted_shell_sources {R a b S : ℝ} (ε ℓ α : ℝ) (N : ℕ) (ystar : UnitSphere)
    (s : Finset ι) {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u g : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, Continuous (Y i)) (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a b)) (t : JoinedL2Source R a b S 1 1)
    {Ep : JoinedPhysicalShellScalarL2 a b S}
    (hEp : ∀ᵐ r ∂shellIntervalMeasure a b,
      Ep r =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z =>
        Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) *
          joinedShellForcingStripIsometry a b S t.snd r z) :
    ∃ W hx : JoinedPhysicalShellScalarL2 a b S,
      (∀ᵐ r ∂shellIntervalMeasure a b,
        W r =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z =>
          Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * modalTorusField s m Y g r z.1 z.2) ∧
      ‖hx‖ ≤ ‖joinedShellForcingStripIsometry a b S
        (joinedPhysicalModalSource s S m Y u g hY hu hg + t).snd‖ ∧ hx - W = Ep := by
  obtain ⟨M, hM, hMr⟩ := exists_joinedOuterRhoWeight_mul ε ℓ α a b S N ystar
  let G₀ := joinedPhysicalModalSource s S m Y u g hY hu hg
  refine ⟨M (joinedShellForcingStripIsometry a b S G₀.snd),
    M (joinedShellForcingStripIsometry a b S (G₀ + t).snd), ?_,
    (M.le_of_opNorm_le hM _).trans_eq (one_mul _), ?_⟩
  · have hG : G₀.snd =ᵐ[shellForcingMeasure a b S 1] fun z =>
        (fun q : ℝ × Z => modalTorusField s m Y g q.1 q.2.1 q.2.2) (z.1.1, z.1.2, z.2) := by
      unfold G₀ joinedPhysicalModalSource
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (shellForcingMeasure a b S 1) _
    filter_upwards [hMr (joinedShellForcingStripIsometry a b S G₀.snd),
      joinedShellForcingStripIsometry_ae
        (k := fun q : ℝ × Z => modalTorusField s m Y g q.1 q.2.1 q.2.2) G₀.snd hG] with r h₁ h₂
    refine h₁.trans (h₂.mono fun z hz => ?_)
    exact congrArg (Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * ·) hz
  · have hsub : (G₀ + t).snd = G₀.snd + t.snd := rfl
    rw [hsub, map_add, map_add, add_sub_cancel_left]
    refine Lp.ext ?_
    filter_upwards [hMr (joinedShellForcingStripIsometry a b S t.snd), hEp] with r h₁ h₂
    exact Lp.ext (h₁.trans h₂.symm)

/-- A continuous modal ball source has a measurable extension to the full strip. -/
private theorem exists_measurable_modal {R : ℝ} (s : Finset ι) {m : ι → ℤ × ℤ}
    {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ} (hY : ∀ i ∈ s, Continuous (Y i))
    (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc 0 R)) :
    ∃ T : ℝ × Z → ℝ, Measurable T ∧ ∀ x ∈ Icc 0 R, ∀ z : Z,
      T (x, z) = modalTorusField s m Y u x z.1 z.2 := by
  classical
  have hs : MeasurableSet (Icc 0 R ×ˢ (univ : Set Z)) := measurableSet_Icc.prod MeasurableSet.univ
  refine ⟨(Icc 0 R ×ˢ (univ : Set Z)).piecewise
    (fun q : ℝ × Z => modalTorusField s m Y u q.1 q.2.1 q.2.2) (fun _ => 0),
    ContinuousOn.measurable_piecewise (joined_modal_sum_continuous s hu hY) continuousOn_const hs,
    fun x hx z => ?_⟩
  exact piecewise_eq_of_mem _ _ _ ⟨hx, mem_univ _⟩

/-- Section 5.4, (5.40), the ball source: along the actual clock, the full physical ball source has
the norm of the source, and the pairing of the localized multiplier with it minus the physical ball
pairing of the shoots is the pairing with the transported perturbation. -/
theorem IsMatchedModalAmplitude.exists_ball_source {ε ℓ α a₀ Cρ rc a R K S : ℝ}
    {v ξ q ψ : ℝ → ℝ} {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ}
    {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i)}
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hε : 0 < ε) (hlog : 0 < Real.log ε⁻¹) (hα : 0 < α) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hS : S ≠ 0) (hψ : IsBallAngularCutoff ψ)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hball : IsSmoothBallField rc (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
      (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)))
    (N : ℕ) (ystar : UnitSphere)
    (hu : ∀ i ∈ s, ContinuousOn (fun x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) (Icc 0 R))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a c.xc)) (t : JoinedL2Source R a c.xc S 1 1)
    {T : ℝ × Z → ℝ} (hT : Measurable T)
    (ht : (fun z : BallForcingDomain R => T (z.1.1, z.1.2, z.2)) =ᵐ[ballForcingMeasure R 1] t.fst) :
    let G := fun z : Z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
      (modalTorusField s m Y B) (modalTorusField s m Y U)
      (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2
    let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
    let μ := joinedAngularArea S • outerTransverseMeasure
    let ν := (volume.restrict (Ioc 0 rc)).prod μ
    let density := fun z : ℝ × Z => ballPhysicalDensity S 1 (ξ z.1) (radialA α (v (ξ z.1)))
    let pair := fun (source : ℝ × Z → ℝ) (z : ℝ × Z) =>
      joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
        ballMultiplier (G z.2) (p z.2) z.1 0 * source z
    (∀ {source : ℝ × Z → ℝ}, AEMeasurable source ν →
      Integrable (fun z => density z * source z ^ 2) ν → Integrable (pair source) ν) →
    ∃ source : ℝ × Z → ℝ, AEMeasurable source ν ∧
      Integrable (fun z => density z * source z ^ 2) ν ∧
      Real.sqrt (∫ z, density z * source z ^ 2 ∂ν) = ‖(joinedPhysicalModalSource s S m Y
        (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) g
        (fun i _ => (hY i).contDiff.continuous) hu hg + t).fst‖ ∧
      (∫ z, pair source z ∂ν) - (∫ r in 0..rc, ∫ z,
        (actualBallCoefficients α v ξ).multiplierPairing (G z) (p z) r 0 ∂μ) =
          ∫ z, pair (ballClockSource α ε rc Ω v ξ T) z ∂ν := by
  intro G p μ ν density pair hpair
  obtain ⟨Tg, hTg, hTgm⟩ := exists_measurable_modal (m := m) s
    (fun i _ => (hY i).contDiff.continuous) hu
  let G₀ := joinedPhysicalModalSource s S m Y
    (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) g
    (fun i _ => (hY i).contDiff.continuous) hu hg
  have hG₀ : (fun z : BallForcingDomain R => Tg (z.1.1, z.1.2, z.2))
      =ᵐ[ballForcingMeasure R 1] G₀.fst := by
    have h₁ : G₀.fst =ᵐ[ballForcingMeasure R 1] fun z => modalTorusField s m Y
        (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) z.1.1 z.1.2 z.2 := by
      unfold G₀ joinedPhysicalModalSource
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ballForcingMeasure R 1) _
    filter_upwards [h₁] with z hz
    exact (hTgm z.1.1 z.1.1.property (z.1.2, z.2)).trans hz.symm
  have hsum : (fun z : BallForcingDomain R => (Tg + T) (z.1.1, z.1.2, z.2))
      =ᵐ[ballForcingMeasure R 1] (G₀ + t).fst := by
    have hadd : (G₀ + t).fst = G₀.fst + t.fst := rfl
    rw [hadd]
    filter_upwards [hG₀, ht, Lp.coeFn_add G₀.fst t.fst] with z h₁ h₂ h₃
    rw [h₃, Pi.add_apply, Pi.add_apply]
    exact congrArg₂ (· + ·) h₁ h₂
  obtain ⟨hm, hi, hn⟩ := integral_ballClockSource (Ω := Ω) hv H hRe hS _ (hTg.add hT) hsum
  obtain ⟨hm₁, hi₁, -⟩ := integral_ballClockSource (Ω := Ω) hv H hRe hS _ hTg hG₀
  obtain ⟨hm₂, hi₂, -⟩ := integral_ballClockSource (Ω := Ω) hv H hRe hS _ hT ht
  refine ⟨ballClockSource α ε rc Ω v ξ (Tg + T), hm, hi, ?_, ?_⟩
  · refine (congrArg Real.sqrt hn).trans (Real.sqrt_sq (norm_nonneg _))
  · have hsplit : (∫ z, pair (ballClockSource α ε rc Ω v ξ (Tg + T)) z ∂ν) =
        (∫ z, pair (ballClockSource α ε rc Ω v ξ Tg) z ∂ν) +
          ∫ z, pair (ballClockSource α ε rc Ω v ξ T) z ∂ν := by
      rw [← integral_add (hpair hm₁ hi₁) (hpair hm₂ hi₂)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      exact mul_add _ _ _
    have hmodal := hamp.integral_pairing_eq s hε hlog hα ha₀ hv H hRe hψ hY hh hball N ystar
      (joinedAngularArea S)
    have hTgi : (∫ z, pair (ballClockSource α ε rc Ω v ξ Tg) z ∂ν) =
        ∫ r in 0..rc, ∫ z,
          (actualBallCoefficients α v ξ).multiplierPairing (G z) (p z) r 0 ∂μ := by
      refine Eq.trans (integral_congr_ae ?_) hmodal.symm
      filter_upwards [joined_ae_radius (rc := rc) μ] with z hz
      have hx : ξ z.1 ∈ Icc 0 R := by
        refine ⟨H.zero ▸ H.strictMono.monotone hz.1.le, ?_⟩
        rw [hRe, ← H.seam]
        exact H.strictMono.monotone hz.2
      exact congrArg (joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
        ballMultiplier (G z.2) (p z.2) z.1 0 * ·) (hTgm _ hx _)
    rw [hsplit, hTgi, add_sub_cancel_left]

end NLW

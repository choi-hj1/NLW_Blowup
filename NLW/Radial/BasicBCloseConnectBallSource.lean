module

public import NLW.Radial.BasicBCloseConnectBall
public import NLW.Radial.BasicBCloseConnectGreen
public import NLW.Radial.BasicBCloseConnectSource

import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.JoinedPhysicalIntegral
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball operator of finite sums of matched shoots

Section 5.2, (5.20), Proposition 5.4. The conjugated ball field of a finite sum of matched Dirichlet
shoots solves the ball equation, whose source is the physical ball source transported along the
clock, times the conjugation amplitude and the Jacobian. Hence the physical ball pairing is the
pairing of the localized multiplier with the transported source.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

variable {ι : Type*}

private theorem ballOperator_congr_nhds {b : BallCoefficients} {Ω : ℝ × ℝ}
    {F U V F' U' V' : ℝ → OuterTorus → Space → ℝ} {r : ℝ} (hF : F r = F' r)
    (hU : U =ᶠ[𝓝 r] U') (θ : OuterTorus) (y : UnitSphere) :
    b.operator (ballOrbitFields Ω F U V θ y) r 0 =
      b.operator (ballOrbitFields Ω F' U' V' θ y) r 0 := by
  have hUr : U r = U' r := hU.self_of_nhds
  have hd : deriv (fun x => U x (θ + outerPhaseShift Ω 0) y) r =
      deriv (fun x => U' x (θ + outerPhaseShift Ω 0) y) r :=
    EventuallyEq.deriv_eq (hU.mono fun x hx => by
      change U x _ y = U' x _ y
      rw [hx])
  unfold BallCoefficients.operator
  simp only [ballOrbitFields]
  rw [hd, hUr, hF]

/-- Section 5.2, (5.20): the ball operator of the conjugated field of a finite sum of matched
Dirichlet shoots is the transported physical ball source times the conjugation amplitude and the
Jacobian of the clock. -/
theorem IsMatchedModalAmplitude.operator_ball {ε ℓ α a₀ Cρ rc a R K S : ℝ} {v ξ q : ℝ → ℝ}
    {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i)}
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hε : 0 < ε) (hα : 0 < α) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    {r : ℝ} (hr : r ∈ Ioo 0 rc) (θ : OuterTorus) (y : UnitSphere) :
    (actualBallCoefficients α v ξ).operator (ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
      (modalTorusField s m Y B) (modalTorusField s m Y U)
      (modalTorusField s m Y (modalBallTime m Ω ε B)) θ y) r 0 =
        joinedRegularAmplitude rc ξ q r * radialA α (v (ξ r)) *
          ballClockSource α ε rc Ω v ξ (fun z => modalTorusField s m Y
            (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) z.1 z.2.1 z.2.2) (r, θ, y) := by
  have hseam : ξ rc = R := H.seam.trans hRe.symm
  have hR : 0 < R := by
    rw [← hseam]
    linarith only [H.two_le_seam]
  have hden (y : ℝ) : 1 - v y ^ 2 ≠ 0 := (H.coefficient y).1.ne'
  have hA (y : ℝ) : radialA α (v y) ≠ 0 := (H.coefficient y).2.1.ne'
  have hξpos (r : ℝ) (hr : 0 < r) : 0 < ξ r := by
    rw [← H.zero]
    exact H.strictMono hr
  have hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R) := fun r hr =>
    ⟨(neg_nonpos.mpr hR.le).trans (H.zero ▸ H.strictMono.monotone hr.1),
      (H.strictMono.monotone hr.2).trans_eq hseam⟩
  choose B' U' hB hU _ hball using fun i =>
    (f i).exists_ballMultiplierSolution (T := rc + 1) hε.ne' (hY i) (hh i) hα hR
      ⟨H.time_pos, lt_add_one _⟩ hv.smooth hv.odd H.smooth H.zero hseam
      (fun r hr => hξpos r hr.1) (H.strictMono.strictMonoOn _) hmap (fun y _ => hden y)
      (fun y _ => hA y) (fun r _ => hden (ξ r)) (fun r _ => H.hasDerivAt r)
      (fun r hr => hv.ode _ (hξpos r hr.1)) H.remainder_smooth (fun u hu => H.remainder_eq u hu.1)
  have hr' := Ioo_subset_Icc_self hr
  have hF : modalTorusField s m Y B r = modalTorusField s m Y B' r := by
    funext ψ z
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((hamp.ball i hr').trans (hB i hr').symm)
  have hUn : modalTorusField s m Y U =ᶠ[𝓝 r] modalTorusField s m Y U' := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with x hx
    funext ψ z
    exact Finset.sum_congr rfl fun i _ => congrArg _
      ((hamp.ball_slope i hx).trans (hU i hx).symm)
  have hΦ (u : ι → ℝ → ℂ) (i : ι) (x : ℝ) (ψ : OuterTorus) :
      ContDiff ℝ ∞ (fun z => matchedTorusPair (m i) ψ (Y i z) (u i x)) :=
    (hY i).contDiff.mul contDiff_const
  have hsum := (ballOrbitFields_finset_sum_derivatives_operator s
    (actualBallCoefficients α v ξ) (ballPhysicalTorusVelocity Ω ε) θ y r 0
    (fun i _ x ψ => hΦ B' i x ψ) (fun i _ x ψ => hΦ U' i x ψ)
    (fun i _ x ψ => hΦ (modalBallTime m Ω ε B') i x ψ) (fun i _ => (hball i r hr' θ y 0).1)).2
  refine (ballOperator_congr_nhds hF hUn θ y).trans (hsum.trans ?_)
  have hd := actualClock_amplitude_eq hv H (Ioo_subset_Ioc_self hr)
  have hne : joinedRegularAmplitude rc ξ q r * radialA α (v (ξ r)) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (radialConjugationAmplitude_pos α rc ξ r).ne' (hA _)
  unfold ballClockSource modalTorusField
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ((hball i r hr' θ y 0).2 hr).trans ?_
  have hdiv := matchedTorusPair_normalizedBallModeSource_div (v := v) (m i) Ω hε.ne' (hA (ξ r)) hd
    θ (Y i y) ((ξ r : ℂ) ^ l i * h i (ξ r))
  rw [joined_phase_zero]
  simp only [← mul_assoc] at hdiv ⊢
  rw [← hdiv, mul_div_cancel₀ _ hne]

/-- Section 5.2, (5.20): the physical ball pairing of a finite sum of matched Dirichlet shoots is
the pairing of the localized multiplier with the transported physical ball source. -/
theorem IsMatchedModalAmplitude.integral_pairing_eq {ε ℓ α a₀ Cρ rc a R K S : ℝ}
    {v ξ q ψ : ℝ → ℝ} {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ}
    {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i)}
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hε : 0 < ε) (hlog : 0 < Real.log ε⁻¹) (hα : 0 < α) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hψ : IsBallAngularCutoff ψ)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hball : IsSmoothBallField rc (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
      (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)))
    (N : ℕ) (ystar : UnitSphere) (area : ℝ≥0) :
    let G := fun z : Z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
      (modalTorusField s m Y B) (modalTorusField s m Y U)
      (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2
    let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
    let source := ballClockSource α ε rc Ω v ξ (fun z => modalTorusField s m Y
      (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) z.1 z.2.1 z.2.2)
    (∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierPairing (G z) (p z) r 0
        ∂(area • outerTransverseMeasure)) =
      ∫ z, joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
        ballMultiplier (G z.2) (p z.2) z.1 0 * source z
          ∂(volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure) := by
  intro G p source
  have hi : Integrable (fun q : ℝ × Z =>
      (actualBallCoefficients α v ξ).multiplierPairing (G q.2) (p q.2) q.1 0)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
    rw [Measure.prod_smul_right]
    exact (smoothBall_integrability (N := N) (ystar := ystar) (ℓ := ℓ) hε hlog ha₀ hv H hψ
      hball).pairing.smul_measure_nnreal
  rw [intervalIntegral.integral_of_le H.time_pos.le, ← integral_prod _ hi]
  have hae : ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure),
      z.1 ∈ Ioo 0 rc := by
    rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ hz => hz.1
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  have ho := hamp.operator_ball s hε hα hv H hRe hY hh hz z.2.1 z.2.2
  change (actualBallCoefficients α v ξ).multiplierPairing (G z.2) (p z.2) z.1 0 = _
  rw [BallCoefficients.multiplierPairing_eq_ballMultiplier]
  change (actualBallCoefficients α v ξ).operator (G z.2) z.1 0 = _ at ho
  rw [ho]
  change _ * (_ * _ * source z) = _
  ring

end NLW

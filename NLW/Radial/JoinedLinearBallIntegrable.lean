module

public import NLW.Radial.JoinedLinearBallWeights

import all NLW.Radial.OuterAverage
import all NLW.Radial.JoinedPhysicalIntegral
import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.BasicBCloseConnectLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrability of the ball bulk for all the weights

Section 5.2, (5.22), Proposition 5.4. For a smooth conjugated ball field the bulk density of the two
ball multipliers is integrable for every center of the weight, and for the weight one. The
multiplier `t` is continuous up to the center, and `a₁` is continuous. For the weight one the
multipliers do not depend on the point of the sphere.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2: the integrability of the pairing and bulk densities and the continuity of the two
multipliers of a center. -/
structure IsJoinedLinearBallIntegrable (b : BallCoefficients)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)))
    (p : UnitSphere → BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3))) (rc : ℝ) : Prop where
  pairing : Integrable (fun q : ℝ × Z => b.multiplierPairing (g q.2) (p q.2.2) q.1 0)
    ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure)
  bulk : Integrable (fun q : ℝ × Z => b.multiplierBulk (g q.2) (p q.2.2) q.1 0)
    ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure)
  w_cont : ContinuousOn (fun q : ℝ × Z => (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ)
  a_cont : Continuous (fun q : ℝ × Z => (p q.2.2).a q.1)

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ} {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}

private theorem gradient_const (C : ℝ) (y : Space) :
    outerRotationGradient 1 (fun _ : Space => C) y = 0 := by
  apply PiLp.ext
  intro ij
  simp [outerRotationGradient, scaledAngularWord, angularDerivative]

/-- The multipliers of the weight one are smooth functions of the radius. -/
private theorem contDiff_unit_weights (hε : 0 ≤ ε) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ) (N : ℕ)
    (y : UnitSphere) :
    ContDiff ℝ ∞ (joinedLinearBallWeights ε ℓ α v ξ rc N ψ none y).w ∧
      ContDiff ℝ ∞ (joinedLinearBallWeights ε ℓ α v ξ rc N ψ none y).a := by
  refine ⟨?_, contDiff_ballRadialMultiplier (n := ⊤) _ _ _ _⟩
  rw [joinedLinearBallWeights_eq hε hψ.nonneg]
  have h : ContDiff ℝ ∞ (fun z : ℝ × Space => localizedBallWeight ε rc N ψ ξ
      (joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))) y z.1 z.2) :=
    contDiff_localizedBallWeight_joint (ε := ε) (rc := rc) (N := N) (y : Space) hψ.smooth
      H.smooth (contDiff_joinedClockRate H.smooth (H.contDiff_jacobian hv)) hψ.nonneg
  have h' : ContDiff ℝ ∞ (fun r : ℝ => (r, (y : Space))) := contDiff_id.prodMk contDiff_const
  have h'' := h.comp h'
  simp only [Function.comp_def] at h''
  exact h''

/-- The pairing and bulk densities of the weight one are continuous away from the center. -/
private theorem continuousOn_unit_densities (hε : 0 ≤ ε) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ) (N : ℕ)
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    let b := actualBallCoefficients α v ξ
    let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
    let p := joinedLinearBallWeights ε ℓ α v ξ rc N ψ none
    ContinuousOn (fun q : ℝ × Z => b.multiplierPairing (g q.2) (p q.2.2) q.1 0) (Ioc 0 rc ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × Z => b.multiplierBulk (g q.2) (p q.2.2) q.1 0)
        (Ioc 0 rc ×ˢ univ) := by
  intro b g p
  let S := Ioc 0 rc ×ˢ (univ : Set Z)
  have hsub : S ⊆ Icc 0 rc ×ˢ (univ : Set Z) := prod_mono Ioc_subset_Icc_self Subset.rfl
  obtain ⟨y₀⟩ : Nonempty UnitSphere :=
    (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
  obtain ⟨hw, ha⟩ := contDiff_unit_weights hε hv H hψ N y₀
  have hw₁ := (contDiff_infty_iff_deriv.mp hw).2
  have hw₂ := (contDiff_infty_iff_deriv.mp hw₁).2
  have ha₁ := (contDiff_infty_iff_deriv.mp ha).2
  have hOpen : IsOpen {r | 0 < ξ r} := isOpen_lt continuous_const H.smooth.continuous
  obtain ⟨hC, hQ⟩ := joined_cosh_sinh_smooth (α := α) H.smooth (H.contDiff_jacobian hv)
  have hpos := actualClock_pos H
  have hlift {k : ℝ → ℝ} (hk : ContinuousOn k {r | 0 < ξ r}) :
      ContinuousOn (fun q : ℝ × Z => k q.1) S :=
    hk.comp continuous_fst.continuousOn (fun q h => hpos q.1 h.1)
  have hlift' {k : ℝ → ℝ} (hk : Continuous k) : ContinuousOn (fun q : ℝ × Z => k q.1) S :=
    (hk.comp continuous_fst).continuousOn
  have hprod {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k {r | 0 < ξ r}) : ContinuousOn (fun q : ℝ × Z =>
      deriv (fun r => (p q.2.2).a r * k r) q.1) S :=
    hlift ((ha.contDiffOn.mul hk).deriv_of_isOpen hOpen (m := ∞) (by simp)).continuousOn
  exact b.continuousOn_multiplier_pairing_and_bulk g (fun z => p z.2) 0 S (hlift hC.continuousOn)
    (hlift hQ.continuousOn) (hball.cont_F.mono hsub) (hball.cont_U.mono hsub)
    (hball.cont_V.mono hsub) (hball.cont_G.mono hsub) (hball.cont_lap.mono hsub)
    (hball.cont_Ur.mono hsub) (hball.cont_Ut.mono hsub) (hlift' hw.continuous)
    (hlift' hw₁.continuous) (hlift' hw₂.continuous) (hlift' ha.continuous)
    (hlift' ha₁.continuous) (hprod hC) (hprod hQ)
    (continuousOn_const.congr fun q _ => gradient_const _ _)
    (continuousOn_const.congr fun q _ => gradient_const _ _)

private theorem integrable_unit (hε : 0 < ε) (hlog : 0 < Real.log ε⁻¹) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsBallAngularCutoff ψ) (N : ℕ) (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    IsJoinedLinearBallIntegrable (actualBallCoefficients α v ξ)
      (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2)
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ none) rc := by
  obtain ⟨y₀⟩ : Nonempty UnitSphere :=
    (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
  obtain ⟨hw, ha⟩ := contDiff_unit_weights hε.le hv H hψ N y₀
  have hw₁ := (contDiff_infty_iff_deriv.mp hw).2
  have hw₂ := (contDiff_infty_iff_deriv.mp hw₁).2
  obtain ⟨δ, hδ, hδ₁, hδc, hδstrip⟩ := exists_axis_scale (ε := ε) H.time_pos H.smooth.continuous
    H.zero fun r hr h => (H.strip r hr h).1
  obtain ⟨M, hM, haxis⟩ := hball.axis
  have hlow := mul_le_ball_clock_of_hasDerivAt (v := v ∘ ξ) (α := α) H.zero
    H.smooth.continuous.continuousOn (fun r _ => H.hasDerivAt r)
    (fun r hr => H.lower r ⟨hr.1, hr.2.le⟩)
  have hlift {k : ℝ → ℝ} (hk : Continuous k) : Continuous (fun q : ℝ × Z => k q.1) :=
    hk.comp continuous_fst
  obtain ⟨hpair, hbulk⟩ := continuousOn_unit_densities hε.le hv H hψ N hball
  have h := joined_ball_axis_integral (α := α) (ξ := ξ) (v := v ∘ ξ)
    (A := fun r => radialA α (v (ξ r))) rfl hδ hδ₁ hδc
    (mul_pos ha₀ (pow_pos hε 2)) hM (fun r hr => hlow r ⟨hr.1.le, hr.2.trans hδc⟩) (NA := 1)
    (fun r _ => by
      rw [Real.norm_of_nonneg (H.coefficient (ξ r)).2.1.le]
      exact (H.coefficient (ξ r)).2.2)
    (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2) (joinedLinearBallWeights ε ℓ α v ξ rc N ψ none)
    (fun r hr => haxis r ⟨hr.1, hr.2.trans hδc⟩) hball.cont_U hball.cont_Ur hball.cont_Ut
    (hlift hw.continuous) (hlift hw₁.continuous) (hlift hw₂.continuous)
    (fun r hr z => by
      rw [joinedLinearBallWeights_eq hε.le hψ.nonneg]
      exact localizedBallAngularWeights_at_axis (ε := ε)
        (P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
        (ξc := ξ rc) (N := N) (γ := joinedClockRate ε (radialConjugationB α) ξ
          (fun s => radialA α (v (ξ s)))) z.2 z.2 hψ.zero (hδstrip r hr).1
        (sq_pos_of_pos hlog) (hδstrip r hr).2) hpair hbulk
  exact ⟨h.1, h.2, (hlift hw.continuous).continuousOn, hlift ha.continuous⟩

/-- Section 5.2, (5.22): the pairing and bulk densities of a smooth conjugated ball field are
integrable for every center of the weight, the weight one included. -/
theorem isJoinedLinearBallIntegrable (hε : 0 < ε) (hlog : 0 < Real.log ε⁻¹) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsBallAngularCutoff ψ) (N : ℕ) (i : Option UnitSphere)
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    IsJoinedLinearBallIntegrable (actualBallCoefficients α v ξ)
      (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2)
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i) rc := by
  cases i with
  | none => exact integrable_unit hε hlog ha₀ hv H hψ N hball
  | some ystar =>
    have h := smoothBall_integrability (N := N) (ystar := ystar) (ℓ := ℓ) hε hlog ha₀ hv H hψ hball
    exact ⟨h.pairing, h.bulk, h.w_cont, continuous_actualBallWeights_a ε ℓ α v ξ rc N ψ ystar⟩

end NLW

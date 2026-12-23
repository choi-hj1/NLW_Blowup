module

public import NLW.Radial.OuterPairingConversion
public import NLW.Radial.BasicBCloseConnectActualClock

import all NLW.Radial.JoinedPhysicalIntegral
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical Green inequality for smooth matched fields

Section 5.2, (5.20), Proposition 5.4 and Section 5.4 (the pairing with the multiplier `𝔪` in the
proof of Proposition 5.7). For the actual radial solution and all small `ε`, smooth fields on the
shell and on the ball which match at the interface, with their radial derivatives, satisfy the
joined Green inequality. The localized weights, the fluxes and their integrability are constructed
here. The remaining input is the smoothness and the matching of the fields, collected in two
structures which mention no pairing.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2: a smooth shell field with its radial and phase jets, vanishing at the left end `a`.
-/
structure IsSmoothShellField (c : OuterCoefficients) (a R : ℝ) (Ω : ℝ × ℝ)
    (F U V : ℝ → OuterTorus → Space → ℝ) : Prop where
  smooth_F : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (F x θ)
  smooth_U : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (U x θ)
  smooth_V : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (V x θ)
  dirichlet : ∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0
  jet : ∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
    OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0
  cont_F : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).F q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_U : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).U q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_V : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).V q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_G : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).G q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_GU : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).GU q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_GV : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).GV q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_lap : ContinuousOn (fun q : ℝ × Z => (outerOrbitFields R Ω F U V q.2.1 q.2.2).lap q.1 0)
    (Icc a c.xc ×ˢ univ)
  cont_Ur : ContinuousOn (fun q : ℝ × Z =>
    deriv (fun x => (outerOrbitFields R Ω F U V q.2.1 q.2.2).U x 0) q.1) (Icc a c.xc ×ˢ univ)
  cont_Ut : ContinuousOn (fun q : ℝ × Z =>
    deriv ((outerOrbitFields R Ω F U V q.2.1 q.2.2).U q.1) 0) (Icc a c.xc ×ˢ univ)

/-- Section 5.2: a smooth conjugated ball field with its jets, vanishing linearly at the center
together with its angular jets. -/
structure IsSmoothBallField (rc : ℝ) (Ω : ℝ × ℝ)
    (F U V : ℝ → OuterTorus → Space → ℝ) : Prop where
  smooth_F : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (F r θ)
  smooth_U : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (U r θ)
  smooth_V : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (V r θ)
  jet : ∀ r ∈ Ioc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere),
    BallHasDerivatives (ballOrbitFields Ω F U V θ y) r 0
  center_F : ∀ z : Z, (ballOrbitFields Ω F U V z.1 z.2).F 0 0 = 0
  center_V : ∀ z : Z, (ballOrbitFields Ω F U V z.1 z.2).V 0 0 = 0
  axis : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc 0 rc, ∀ z : Z,
    ‖(ballOrbitFields Ω F U V z.1 z.2).F r 0‖ ≤ M * r ∧
      ‖(ballOrbitFields Ω F U V z.1 z.2).V r 0‖ ≤ M * r ∧
      ‖(ballOrbitFields Ω F U V z.1 z.2).G r 0‖ ≤ M * r ∧
      ‖(ballOrbitFields Ω F U V z.1 z.2).lap r 0‖ ≤ M * r
  cont_F : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).F q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_U : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).U q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_V : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).V q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_G : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).G q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_GU : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).GU q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_GV : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).GV q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_lap : ContinuousOn (fun q : ℝ × Z => (ballOrbitFields Ω F U V q.2.1 q.2.2).lap q.1 0)
    (Icc 0 rc ×ˢ univ)
  cont_Ur : ContinuousOn (fun q : ℝ × Z =>
    deriv (fun x => (ballOrbitFields Ω F U V q.2.1 q.2.2).U x 0) q.1) (Icc 0 rc ×ˢ univ)
  cont_Ut : ContinuousOn (fun q : ℝ × Z =>
    deriv ((ballOrbitFields Ω F U V q.2.1 q.2.2).U q.1) 0) (Icc 0 rc ×ˢ univ)

/-- Section 5.1, (5.11): the cutoff of the angular localization. -/
structure IsBallAngularCutoff (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  nonneg : ∀ t, 0 ≤ ψ t
  zero : ∀ t ≤ 1, ψ t = 0
  one : ∀ t ≥ 2, ψ t = 1

/-- Section 5.2: the conjugated ball coefficients of the actual clock. -/
@[expose] noncomputable def actualBallCoefficients (α : ℝ) (v ξ : ℝ → ℝ) : BallCoefficients :=
  localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r)))

/-- Section 5.2, (5.20): the localized ball weights of the actual clock. -/
@[expose] noncomputable def actualBallWeights (ε ℓ α : ℝ) (v ξ : ℝ → ℝ) (rc : ℝ) (N : ℕ)
    (ψ : ℝ → ℝ) (ystar y : UnitSphere) : BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  let c := radialOuterCoefficients ε ℓ α v
  ballAngularWeights
    (localizedBallWeight ε rc N ψ ξ
      (joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))) ystar)
    (localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar) y

private theorem exists_axis_scale {ε rc : ℝ} {ξ : ℝ → ℝ} (hrc : 0 < rc) (hξ : Continuous ξ)
    (hξ₀ : ξ 0 = 0) (hstrip : ∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc → 1 ≤ ξ r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ rc ∧
      ∀ r ∈ Ioc 0 δ, ξ r ≤ 1 ∧ r - rc < -2 * Real.log ε⁻¹ ^ 2 := by
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ξ r < 1 :=
    hξ.continuousAt.eventually (gt_mem_nhds (show ξ 0 < 1 by rw [hξ₀]; norm_num))
  obtain ⟨u, hu, hu'⟩ := Metric.mem_nhds_iff.mp hnear
  have hδc : min 1 (min rc (u / 2)) ≤ rc := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨min 1 (min rc (u / 2)), lt_min zero_lt_one (lt_min hrc (by positivity)),
    min_le_left _ _, hδc, fun r hr => ?_⟩
  have hδu : r < u := hr.2.trans_lt
    (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith only [hu]))
  have hlt : ξ r < 1 :=
    hu' (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr.1] using hδu)
  refine ⟨hlt.le, ?_⟩
  by_contra! h
  exact (not_le_of_gt hlt) (hstrip r ⟨hr.1, hr.2.trans hδc⟩ h)

/-- Section 5.2: the Jacobian of the actual clock is smooth. -/
theorem IsActualRadialClock.contDiff_jacobian {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hv : IsActualRadialSlope α v) :
    ContDiff ℝ ∞ (fun s => radialA α (v (ξ s))) :=
  ((contDiff_const.sub (contDiff_const.mul (hv.smooth.pow 2))).div
    (contDiff_const.sub (hv.smooth.pow 2)) fun y => (H.coefficient y).1.ne').comp H.smooth

private theorem actualClock_pos {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (r : ℝ) (hr : r ∈ Ioc 0 rc) : 0 < ξ r := by
  rw [← H.zero]
  exact H.strictMono hr.1

private theorem smoothShell_integrability {c : OuterCoefficients} {a R ε ℓ α : ℝ} {Ω : ℝ × ℝ}
    {N : ℕ} {ystar : UnitSphere} {F U V : ℝ → OuterTorus → Space → ℝ} (hab : a < c.xc)
    (hc : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x)
    (hs : IsSmoothShellField c a R Ω F U V) :
    let ρ := radialOuterRho ε ℓ α N ystar
    let j := fun z : Z => outerOrbitFields R Ω F U V z.1 z.2
    (∀ z, IntervalIntegrable (fun x => deriv (fun t => c.radialFlux (j z) (ρ z.2) t 0) x)
      volume a c.xc) ∧
    ContinuousOn (fun q : ℝ × Z => deriv (c.timeFlux (j q.2) (ρ q.2.2) q.1) 0)
      (Icc a c.xc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z =>
      c.angularFluxDiv (j q.2) (ρ q.2.2) (outerLogWeightGradient R ρ q.2.2) q.1 0)
      (Icc a c.xc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z =>
      c.bulk (j q.2) (ρ q.2.2) (outerLogWeightGradient R ρ q.2.2) q.1 0)
      (Icc a c.xc ×ˢ univ) := by
  intro ρ j
  exact joined_shell_multiplier_integrability hab
    (fun x hx => (hc x hx).1.of_le (by simp)) (fun x hx => (hc x hx).2.1.of_le (by simp))
    (fun x hx => (hc x hx).2.2.of_le (by simp)) j ρ (R := R)
    (contDiff_radialOuterRho ε ℓ α N ystar) (fun y => (radialOuterRho_pos ε ℓ α N ystar y).ne')
    (fun q hq => hs.jet q.1 hq.1 q.2.1 q.2.2) hs.cont_F hs.cont_U hs.cont_V hs.cont_G hs.cont_GU
    hs.cont_GV hs.cont_lap hs.cont_Ur hs.cont_Ut

private structure IsBallPairingIntegrable (b : BallCoefficients)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)))
    (p : Z → BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3))) (rc : ℝ) : Prop where
  time : ∀ r ∈ Ioc 0 rc, Continuous (fun z : Z => b.radialTimeFlux (g z) (p z).a r 0 +
    b.temporalTimeFlux (g z) (p z).w r 0)
  timeDeriv : ∀ r ∈ Ioc 0 rc, Continuous (fun z : Z => deriv (b.radialTimeFlux (g z) (p z).a r) 0 +
    deriv (b.temporalTimeFlux (g z) (p z).w r) 0)
  radialAngular : ∀ r ∈ Ioc 0 rc,
    Integrable (fun z : Z => b.radialAngularFluxDiv (g z) (p z) r 0) outerTransverseMeasure
  temporalAngular : ∀ r ∈ Ioc 0 rc,
    Integrable (fun z : Z => b.temporalAngularFluxDiv (g z) (p z) r 0) outerTransverseMeasure
  flux : ∀ r ∈ Ioc 0 rc,
    Integrable (fun z : Z => b.multiplierRadialFlux (g z) (p z) r 0) outerTransverseMeasure
  radialDiv : ∀ l ∈ Ioo 0 rc, Integrable (fun q : ℝ × Z =>
    deriv (fun r => b.radialRadialFlux (g q.2) (p q.2).a r 0) q.1 +
      deriv (fun r => b.temporalRadialFlux (g q.2) (p q.2).w r 0) q.1)
    ((volume.restrict (Ioc l rc)).prod outerTransverseMeasure)
  pairing : Integrable (fun q : ℝ × Z => b.multiplierPairing (g q.2) (p q.2) q.1 0)
    ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure)
  bulk : Integrable (fun q : ℝ × Z => b.multiplierBulk (g q.2) (p q.2) q.1 0)
    ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure)
  w_cont : ContinuousOn (fun q : ℝ × Z => (p q.2).w q.1) (Icc 0 rc ×ˢ univ)
  w_deriv_cont : ContinuousOn (fun q : ℝ × Z => deriv (p q.2).w q.1) (Icc 0 rc ×ˢ univ)
  a_axis : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, (p z).a r = 0

private theorem smoothBall_integrability {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ}
    {N : ℕ} {ystar : UnitSphere} {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ} (hε : 0 < ε)
    (hlog : 0 < Real.log ε⁻¹) (ha₀ : 0 < a₀) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ)
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    IsBallPairingIntegrable (actualBallCoefficients α v ξ)
      (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2)
      (fun z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) rc := by
  have hAs := H.contDiff_jacobian hv
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth hAs
  obtain ⟨δ, hδ, hδ₁, hδc, hδstrip⟩ := exists_axis_scale (ε := ε) H.time_pos H.smooth.continuous
    H.zero fun r hr h => (H.strip r hr h).1
  obtain ⟨M, hM, haxis⟩ := hball.axis
  have hlow := mul_le_ball_clock_of_hasDerivAt (v := v ∘ ξ) (α := α) H.zero
    H.smooth.continuous.continuousOn (fun r _ => H.hasDerivAt r)
    (fun r hr => H.lower r ⟨hr.1, hr.2.le⟩)
  have hlogsq : 0 < Real.log ε⁻¹ ^ 2 := sq_pos_of_pos hlog
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, -⟩ :=
    joined_localized_ball_integrability (α := α) (ε := ε)
      (P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
      (v := v ∘ ξ) N ystar
      hψ.smooth H.smooth hγ hAs rfl (actualClock_pos H) hψ.nonneg hψ.zero hδ hδ₁ hδc
      (mul_pos ha₀ (pow_pos hε 2)) hM (fun r hr => hlow r ⟨hr.1.le, hr.2.trans hδc⟩) (NA := 1)
      (fun r _ => by
        rw [Real.norm_of_nonneg (H.coefficient (ξ r)).2.1.le]
        exact (H.coefficient (ξ r)).2.2) hlogsq hδstrip
      (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2)
      (fun r hr z => hball.jet r hr z.1 z.2) (fun r hr => haxis r ⟨hr.1, hr.2.trans hδc⟩)
      hball.cont_F hball.cont_U hball.cont_V hball.cont_G hball.cont_GU hball.cont_GV
      hball.cont_lap hball.cont_Ur hball.cont_Ut
  refine ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr z
  exact (localizedBallAngularWeights_at_axis (ε := ε)
    (P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
    (ξc := ξ rc) (N := N) (γ := joinedClockRate ε (radialConjugationB α) ξ
      (fun s => radialA α (v (ξ s)))) ystar z.2 hψ.zero (hδstrip r hr).1 hlogsq
    (hδstrip r hr).2).1.self_of_nhds

private structure IsSmoothBallWeight (b : BallCoefficients) (w a : ℝ → Space → ℝ) (rc : ℝ) :
    Prop where
  w_slice : ∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (w r)
  a_slice : ∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (a r)
  w_diff : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => w x y) r
  w_diff₂ : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (deriv (fun x => w x y)) r
  a_diff : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => a x y) r
  C_diff : ∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.C r
  Q_diff : ∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.Q r

private theorem isSmoothBallWeight_of_joint {b : BallCoefficients} {w a : ℝ → Space → ℝ}
    {rc : ℝ} {ξ : ℝ → ℝ} (hw : ContDiff ℝ ∞ (fun z : ℝ × Space => w z.1 z.2))
    (ha : ContDiff ℝ ∞ (fun z : ℝ × Space => a z.1 z.2)) (hξ : Continuous ξ)
    (hξpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r) (hC : ContDiffOn ℝ ∞ b.C {r | 0 < ξ r})
    (hQ : ContDiffOn ℝ ∞ b.Q {r | 0 < ξ r}) : IsSmoothBallWeight b w a rc := by
  have hwr (y : Space) : ContDiff ℝ ∞ (fun r => w r y) :=
    hw.comp (contDiff_id.prodMk contDiff_const)
  have har (y : Space) : ContDiff ℝ ∞ (fun r => a r y) :=
    ha.comp (contDiff_id.prodMk contDiff_const)
  have hopen : IsOpen {r | 0 < ξ r} := isOpen_lt continuous_const hξ
  exact ⟨fun r _ => hw.comp (contDiff_const.prodMk contDiff_id),
    fun r _ => ha.comp (contDiff_const.prodMk contDiff_id),
    fun r _ y => (hwr y).differentiable (by simp) r,
    fun r _ y => (contDiff_infty_iff_deriv.mp (hwr y)).2.differentiable (by simp) r,
    fun r _ y => (har y).differentiable (by simp) r,
    fun r hr => (hC.differentiableOn (by simp) r (hξpos r hr)).differentiableAt
      (hopen.mem_nhds (hξpos r hr)),
    fun r hr => (hQ.differentiableOn (by simp) r (hξpos r hr)).differentiableAt
      (hopen.mem_nhds (hξpos r hr))⟩

private theorem actualBall_smooth_weights {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ}
    {N : ℕ} {ystar : UnitSphere} (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ) :
    IsSmoothBallWeight (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r))))
      (localizedBallWeight ε rc N ψ ξ
        (joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))) ystar)
      (localizedBallRadialWeight ε
        ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
        rc (ξ rc) N ystar) rc := by
  have hAs := H.contDiff_jacobian hv
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth hAs
  obtain ⟨hC, hQ⟩ := joined_cosh_sinh_smooth (α := α) H.smooth hAs
  exact isSmoothBallWeight_of_joint
    (contDiff_localizedBallWeight_joint (ε := ε) (rc := rc) (N := N) (ystar : Space)
      hψ.smooth H.smooth hγ hψ.nonneg)
    (contDiff_localizedBallRadialWeight_joint ε
      ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) rc (ξ rc) N
      (ystar : Space)) H.smooth.continuous (actualClock_pos H) hC hQ

private theorem smoothMatched_normal {ε ℓ α a₀ Cρ rc R : ℝ} {v ξ q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {F U V Ub : ℝ → OuterTorus → Space → ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hαone : α < 1) (hK : 1 ≤ radialCut ε)
    (hab : -3 * radialCut ε / ε < (radialOuterCoefficients ε ℓ α v).xc)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hs : IsSmoothShellField (radialOuterCoefficients ε ℓ α v) (-3 * radialCut ε / ε) R Ω F U V)
    (hnormal : ∀ θ (y : UnitSphere), Ub rc θ y =
      -(2 * (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc / ε) *
        U (radialOuterCoefficients ε ℓ α v).xc θ y) (θ : OuterTorus) (y : UnitSphere) :
    HasDerivAt (fun r => F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) θ y) (Ub rc θ y) rc := by
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  have hKpos : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hXc : radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc = (radialOuterCoefficients ε ℓ α v).xc :=
    radialOuterCoordinate_interface hα hL₀ hKpos H.seam
  have hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = radialCut ε := by
    rw [H.seam, radialKappa_radialXi hα hL₀ hKpos]
  have hpos := actualClock_pos H rc ⟨H.time_pos, le_rfl⟩
  have hhalf : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ rc) := by
    rw [hκ]
    linarith only [hK]
  obtain ⟨-, hP, -⟩ := radial_outer_physical_coefficients hε hℓ hα hαone hpos
    H.unit_radius_pos (hv.bounds _ hpos).1 (hv.bounds _ hpos).2 hhalf
  have hP' : (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc =
      radialKappa α (ε ^ 2 * ℓ) (ξ rc) * radialA α (v (ξ rc)) :=
    (congrArg (radialOuterCoefficients ε ℓ α v).P hXc).symm.trans hP
  have hX := hasDerivAt_radialOuterCoordinate (ε := ε) (α := α) (L := ε ^ 2 * ℓ) (H.hasDerivAt rc)
  have hF := (hs.jet _ ⟨hab.le, le_rfl⟩ θ y).Fr
  have hz : θ + outerPhaseShift Ω 0 = θ := by simp [outerPhaseShift]
  simp only [outerOrbitFields, hz] at hF
  have h := hF.comp_of_eq rc hX hXc.symm
  refine h.congr_deriv ?_
  rw [hnormal θ y, hP']
  ring

/-- Section 5.2, Proposition 5.4, the physical Green inequality of the base operator for the actual
coefficients. For smooth matched fields the outer pairing minus the ball pairing is at most minus
the ball bulk and minus the outer energy, with the constants used for (5.40). -/
theorem eventually_smoothMatched_pairing_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {a₀ Cρ rc : ℝ} {ξ q : ℝ → ℝ}, 0 < a₀ → IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → ∀ N : ℕ, 4 ≤ N → ∀ (ystar : UnitSphere) (Ω : ℝ × ℝ)
        {F U V Fb Ub Vb : ℝ → OuterTorus → Space → ℝ},
      let c := radialOuterCoefficients ε ℓ α v
      let R := radialOuterRadius ε ℓ α
      let a := -3 * radialCut ε / ε
      let ρ := radialOuterRho ε ℓ α N ystar
      let f := fun z : Z => outerOrbitFields R Ω F U V z.1 z.2
      let g := fun z : Z => ballOrbitFields (ε⁻¹ • Ω) Fb Ub Vb z.1 z.2
      let b := actualBallCoefficients α v ξ
      let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
      let μ := joinedAngularArea R • outerTransverseMeasure
      IsSmoothShellField c a R Ω F U V → IsSmoothBallField rc (ε⁻¹ • Ω) Fb Ub Vb →
      (∀ θ (y : UnitSphere), Fb rc θ y = F c.xc θ y) →
      (∀ θ (y : UnitSphere), Ub rc θ y = -(2 * c.P c.xc / ε) * U c.xc θ y) →
      (∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (f z) x 0 * c.operator (f z) x 0) ∂μ) -
          (∫ r in 0..rc, ∫ z, b.multiplierPairing (g z) (p z) r 0 ∂μ) ≤
        -(∫ r in 0..rc, ∫ z, b.multiplierBulk (g z) (p z) r 0 ∂μ) -
          c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 *
            (7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
              (c.lam / 8) * ‖(f z).G x 0‖ ^ 2)) ∂μ) := by
  have hloglarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 ≤ Real.log ε⁻¹ :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 4
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_integral_radial_joined_pairing_le hℓ, eventually_radialOuterCoefficients hℓ,
    hloglarge] with ε hε hε₂ hpair houter hlog
  intro α hα hαsmall hround v hv a₀ Cρ rc ξ q ha₀ H ψ hψ N hN ystar Ω F U V Fb Ub Vb
    c R a ρ f g b p μ hs hball htrace hnormal
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hαone : α < 1 := by linarith only [hαhalf]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  have hlogscale := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround
  obtain ⟨-, -, -, hK, -, hab', -, -, -, -, -, -, hcoeff, hphys⟩ :=
    houter α hα hαhalf hround hlogscale v hv.smooth hv.equation hv.compare
  replace hK : 1 ≤ radialCut ε := hK
  have hKpos : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hab : a < c.xc := by
    change -3 * radialCut ε / ε < (radialCut ε - 1) / ε
    exact div_lt_div_of_pos_right (by linarith only [hK, hKpos]) hε
  have hγ : ContDiff ℝ ∞ (joinedClockRate ε (radialConjugationB α) ξ
      (fun s => radialA α (v (ξ s)))) :=
    contDiff_joinedClockRate H.smooth (H.contDiff_jacobian hv)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := smoothShell_integrability (N := N) (ystar := ystar) (ε := ε) (ℓ := ℓ)
    (α := α) hab (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1, (hcoeff x hx).2.2.1⟩) hs
  have hB := smoothBall_integrability (N := N) (ystar := ystar) (ℓ := ℓ) hε
    (by linarith only [hlog]) ha₀ hv H hψ hball
  have hW := actualBall_smooth_weights (N := N) (ystar := ystar) (ℓ := ℓ) (ε := ε) hv H hψ
  have hnormal' := smoothMatched_normal hε hℓ hα hαone hK hab hv H hs hnormal
  exact (hpair α hα hαhalf hround hlogscale v hv.smooth hv.equation hv.compare N hN ystar Ω
    F U V Fb Ub Vb rc ξ ψ _ H.time_pos H.seam (H.hasDerivAt rc)
    (hψ.smooth.differentiable (by simp)) hψ.one hγ.continuous
    (joinedClockRate_of_ge (by linarith only [H.two_le_seam])) htrace hnormal'
    hs.smooth_F hs.smooth_U hs.smooth_V hs.dirichlet hs.jet h₁ h₂ h₃ h₄ hs.cont_F hs.cont_U
    hs.cont_V hs.cont_G hW.w_slice hW.a_slice hball.smooth_F hball.smooth_U hball.smooth_V
    hball.jet hW.w_diff hW.w_diff₂ hW.a_diff hW.C_diff hW.Q_diff hB.time hB.timeDeriv
    hB.radialAngular hB.temporalAngular hB.flux hB.radialDiv hB.pairing hB.bulk hball.cont_F
    hball.cont_U hball.cont_V hB.w_cont hB.w_deriv_cont hball.center_F hball.center_V
    hB.a_axis).2.2

end NLW

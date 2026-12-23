module

public import NLW.Radial.BasicBCloseConnectPairing

import all NLW.Radial.JoinedPhysicalIntegral
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothness of finite sums of modes

Section 5.2, (5.20), Proposition 5.4. This module proves only smoothness of finite sums of torus
modes, conditionally on per-mode premises. `isSmoothBallField_modal` assumes radial amplitudes
smooth up to both ends, a ball amplitude vanishing at the center and the derivative premises for
each mode. `isSmoothShellField_modal` assumes continuous amplitudes and sources, vanishing at the
left end, coefficient regularity with nonzero principal coefficient, and for each mode the
derivative premises and the outer equation. Seam matching and the Green inequality are not proved
here.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2: a finite real sum of torus modes with radial amplitudes `u`. -/
@[expose] noncomputable def modalTorusField {ι : Type*} (s : Finset ι) (m : ι → ℤ × ℤ)
    (Y : ι → Space → ℝ) (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) (y : Space) : ℝ :=
  ∑ i ∈ s, matchedTorusPair (m i) θ (Y i y) (u i r)

/-- Section 5.2: the amplitudes of the time derivative along the ball clock. -/
@[expose] noncomputable def modalBallTime {ι : Type*} (m : ι → ℤ × ℤ) (Ω : ℝ × ℝ) (ε : ℝ)
    (u : ι → ℝ → ℂ) (i : ι) (r : ℝ) : ℂ :=
  Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * u i r

/-- Section 5.2: the amplitudes of the time derivative along the shell clock. -/
@[expose] noncomputable def modalShellTime {ι : Type*} (m : ι → ℤ × ℤ) (Ω : ℝ × ℝ) (ε : ℝ)
    (u : ι → ℝ → ℂ) (i : ι) (x : ℝ) : ℂ :=
  Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * u i x

variable {ι : Type*} (s : Finset ι) {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ}

private theorem contDiff_modalTorusField (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) : ContDiff ℝ ∞ (modalTorusField s m Y u r θ) :=
  ContDiff.sum fun i _ => (hY i).contDiff.mul contDiff_const

private theorem continuousOn_modal_value {S : Set ℝ} (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    {u : ι → ℝ → ℂ} (hu : ∀ i, ContinuousOn (u i) S) (Ω : ℝ × ℝ) :
    ContinuousOn (fun q : ℝ × Z =>
      modalTorusField s m Y u q.1 (q.2.1 + outerPhaseShift Ω 0) q.2.2) (S ×ˢ univ) := by
  simp only [joined_phase_zero, modalTorusField]
  exact joined_modal_sum_continuous s (fun i _ => hu i) (fun i _ => (hY i).contDiff.continuous)

private theorem continuousOn_modal_gradient {S : Set ℝ} (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    {u : ι → ℝ → ℂ} (hu : ∀ i, ContinuousOn (u i) S) (Ω : ℝ × ℝ) (R : ℝ) :
    ContinuousOn (fun q : ℝ × Z => outerRotationGradient R
      (modalTorusField s m Y u q.1 (q.2.1 + outerPhaseShift Ω 0)) q.2.2) (S ×ˢ univ) := by
  simp only [joined_phase_zero]
  exact joined_modal_sum_gradient_continuous s R (fun i _ => hu i) (fun i _ => (hY i).contDiff)

private theorem continuousOn_modal_lap {S : Set ℝ} (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    {u : ι → ℝ → ℂ} (hu : ∀ i, ContinuousOn (u i) S) (Ω : ℝ × ℝ) :
    ContinuousOn (fun q : ℝ × Z => sphereLaplacian (fun y : UnitSphere =>
      modalTorusField s m Y u q.1 (q.2.1 + outerPhaseShift Ω 0) y) q.2.2) (S ×ˢ univ) := by
  simp only [joined_phase_zero]
  exact joined_modal_sum_lap_continuous s (fun i _ => hu i) (fun i _ => hY i)

/-- Section 5.2: uniform linear bounds at the center for the modal ball field. -/
private theorem exists_modal_axis_bound {rc ε : ℝ} (Ω : ℝ × ℝ) (hrc : 0 < rc)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) {B : ι → ℝ → ℂ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (Icc 0 rc)) (hB₀ : ∀ i, B i 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc 0 rc, ∀ z : Z,
      ‖modalTorusField s m Y B r z.1 z.2‖ ≤ M * r ∧
      ‖modalTorusField s m Y (modalBallTime m Ω ε B) r z.1 z.2‖ ≤ M * r ∧
      ‖outerRotationGradient 1 (modalTorusField s m Y B r z.1) z.2‖ ≤ M * r ∧
      ‖sphereLaplacian (fun y : UnitSphere => modalTorusField s m Y B r z.1 y) z.2‖ ≤ M * r := by
  choose M hM₀ hM using fun i => exists_uniform_norm_ballModal_jets_le (m := m i) (Ω := Ω)
    (ε := ε) hrc (hY i) (hB i) (hB₀ i)
  refine ⟨∑ i ∈ s, M i, Finset.sum_nonneg fun i _ => hM₀ i, fun r hr z => ?_⟩
  have hb := fun i => hM i r (Ioc_subset_Icc_self hr) z.1 z.2
  have hΦ (i : ι) : ContDiff ℝ ∞ (fun y => matchedTorusPair (m i) z.1 (Y i y) (B i r)) :=
    (hY i).contDiff.mul contDiff_const
  have sum_bound {D : Type} [SeminormedAddCommGroup D] {u : ι → D}
      (hu : ∀ i ∈ s, ‖u i‖ ≤ M i * r) : ‖∑ i ∈ s, u i‖ ≤ (∑ i ∈ s, M i) * r := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hu)
  refine ⟨sum_bound (D := ℝ) fun i _ => (hb i).1, ?_, ?_, ?_⟩
  · exact sum_bound (D := ℝ) (u := fun i => matchedTorusPair (m i) z.1 (Y i z.2)
      (modalBallTime m Ω ε B i r)) fun i _ => (hb i).2.1
  · unfold modalTorusField
    rw [outerRotationGradient_finset_sum s 1 fun i _ => hΦ i]
    exact sum_bound fun i _ => (hb i).2.2.1
  · unfold modalTorusField
    rw [sphereLaplacian_restrict_finset_sum s fun i _ => hΦ i]
    exact sum_bound fun i _ => (hb i).2.2.2

/-- Section 5.2: the radial second derivative of the modal ball field is continuous up to both ends.
-/
private theorem continuousOn_modal_ball_second {rc : ℝ} (hrc : 0 < rc) (Ω : ℝ × ℝ)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) {U : ι → ℝ → ℂ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Icc 0 rc))
    (hd : ∀ r ∈ Icc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere), DifferentiableAt ℝ
      (fun x => modalTorusField s m Y U x (θ + outerPhaseShift Ω 0) y) r) :
    ContinuousOn (fun q : ℝ × Z => deriv (fun x =>
      modalTorusField s m Y U x (q.2.1 + outerPhaseShift Ω 0) q.2.2) q.1)
      (Icc 0 rc ×ˢ univ) := by
  let U' := fun i => derivWithin (U i) (Icc 0 rc)
  have hU' (i : ι) : ContinuousOn (U' i) (Icc 0 rc) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp (hU i)).2.continuousOn
  refine (joined_modal_sum_continuous s (m := m) (u := U') (fun i _ => hU' i)
    (fun i _ => (hY i).contDiff.continuous)).congr ?_
  intro q hq
  have hr := (hd q.1 hq.1 q.2.1 q.2.2).hasDerivAt
  have hsum := HasDerivWithinAt.fun_sum (u := s) fun i _ =>
    HasDerivWithinAt.matchedTorusPair
      ((hU i).differentiableOn (by simp) q.1 hq.1).hasDerivWithinAt (m i)
      (q.2.1 + outerPhaseShift Ω 0) (Y i q.2.2)
  have he := (hr.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hrc q.1 hq.1)).symm.trans
    (hsum.derivWithin (uniqueDiffOn_Icc hrc q.1 hq.1))
  simpa only [joined_phase_zero, U'] using he

/-- Section 5.2: assume `0 < rc`, `ε ≠ 0`, solid harmonics `Y i`, amplitudes `B i` and `U i` smooth
on `[0, rc]` with `B i 0 = 0`, and for each mode the ball derivative premises `hd`. Then the finite
modal sums form a smooth ball field. -/
theorem isSmoothBallField_modal {rc ε : ℝ} {Ω : ℝ × ℝ} (hrc : 0 < rc) (hε : ε ≠ 0)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) {B U : ι → ℝ → ℂ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (Icc 0 rc)) (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Icc 0 rc))
    (hB₀ : ∀ i, B i 0 = 0)
    (hd : ∀ i, ∀ r ∈ Icc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere), BallHasDerivatives
      (ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
        (fun x ψ z => matchedTorusPair (m i) ψ (Y i z) (B i x))
        (fun x ψ z => matchedTorusPair (m i) ψ (Y i z) (U i x))
        (fun x ψ z => matchedTorusPair (m i) ψ (Y i z) (modalBallTime m Ω ε B i x)) θ y) r 0) :
    IsSmoothBallField rc (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
      (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)) := by
  have hΦ (i : ι) (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) :
      ContDiff ℝ ∞ (fun z => matchedTorusPair (m i) θ (Y i z) (u i r)) :=
    (hY i).contDiff.mul contDiff_const
  have hBc := fun i => (hB i).continuousOn
  have hUc := fun i => (hU i).continuousOn
  have hVc : ∀ i, ContinuousOn (modalBallTime m Ω ε B i) (Icc 0 rc) :=
    fun i => (hBc i).const_mul _
  have hjet (r : ℝ) (hr : r ∈ Icc 0 rc) (θ : OuterTorus) (y : UnitSphere) :
      BallHasDerivatives (ballOrbitFields (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
        (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)) θ y) r 0 :=
    (ballOrbitFields_finset_sum_derivatives_operator s
      (localizedBallCoefficients 0 (fun _ => 0) (fun _ => 0)) (ballPhysicalTorusVelocity Ω ε) θ y r
      0 (fun i _ x ψ => hΦ i B x ψ) (fun i _ x ψ => hΦ i U x ψ)
      (fun i _ x ψ => hΦ i (modalBallTime m Ω ε B) x ψ) (fun i _ => hd i r hr θ y)).1
  have hzero (u : ι → ℝ → ℂ) (hu : ∀ i, u i 0 = 0) (θ : OuterTorus) (y : Space) :
      modalTorusField s m Y u 0 θ y = 0 :=
    Finset.sum_eq_zero fun i _ => by
      simp only [hu, matchedTorusPair, mul_zero, Complex.zero_re]
  obtain ⟨M, hM, haxis⟩ := exists_modal_axis_bound s (m := m) (ε := ε) Ω hrc hY hB hB₀
  exact
    { smooth_F := fun r _ θ => contDiff_modalTorusField s hY B r θ
      smooth_U := fun r _ θ => contDiff_modalTorusField s hY U r θ
      smooth_V := fun r _ θ => contDiff_modalTorusField s hY _ r θ
      jet := fun r hr θ y => hjet r (Ioc_subset_Icc_self hr) θ y
      center_F := fun z => hzero B hB₀ _ _
      center_V := fun z => hzero _ (fun i => by simp only [modalBallTime, hB₀, mul_zero]) _ _
      axis := ⟨M, hM, fun r hr z => by
        simpa only [ballOrbitFields, joined_phase_zero] using haxis r hr z⟩
      cont_F := continuousOn_modal_value s hY hBc _
      cont_U := continuousOn_modal_value s hY hUc _
      cont_V := continuousOn_modal_value s hY hVc _
      cont_G := continuousOn_modal_gradient s hY hBc _ 1
      cont_GU := continuousOn_modal_gradient s hY hUc _ 1
      cont_GV := continuousOn_modal_gradient s hY hVc _ 1
      cont_lap := continuousOn_modal_lap s hY hBc _
      cont_Ur := continuousOn_modal_ball_second s hrc _ hY hU fun r hr θ y => (hjet r hr θ y).Ur
      cont_Ut := joined_continuousOn_phase_jet s (m := m) (Ω := Ω) hε false
        (fun i _ => hUc i) (fun i _ => (hY i).contDiff.continuous) }

/-- Section 5.2: assume `a < c.xc`, `c.eps ≠ 0`, solid harmonics `Y i`, on `[a, c.xc]` a nonzero
`c.P`, `C¹` coefficients `c.P`, `c.b`, `c.q` and continuous `X i`, `J i`, `g i`, modes of `X`
vanishing at `a`, and for each mode the derivative premises and the outer equation with source `g
i`. Then the finite modal sums form a smooth shell field. -/
theorem isSmoothShellField_modal {c : OuterCoefficients} {a R : ℝ} {Ω : ℝ × ℝ} (hab : a < c.xc)
    (hε : c.eps ≠ 0) (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) {X J g : ι → ℝ → ℂ}
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hc : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x ∧ ContDiffAt ℝ 1 c.b x ∧ ContDiffAt ℝ 1 c.q x)
    (hX : ∀ i, ContinuousOn (X i) (Icc a c.xc)) (hJ : ∀ i, ContinuousOn (J i) (Icc a c.xc))
    (hg : ∀ i, ContinuousOn (g i) (Icc a c.xc)) (hX₀ : ∀ i θ y, matchedTorusPair (m i) θ (Y i y)
      (X i a) = 0)
    (hd : ∀ i, ∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      let j := outerOrbitFields R (c.eps • ballPhysicalTorusVelocity Ω c.eps)
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (X i r))
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (J i r))
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (modalShellTime m Ω c.eps X i r)) θ y
      OuterHasDerivatives c j x 0 ∧ c.operator j x 0 = matchedTorusPair (m i) θ (Y i y) (g i x)) :
    IsSmoothShellField c a R (c.eps • ballPhysicalTorusVelocity Ω c.eps) (modalTorusField s m Y X)
      (modalTorusField s m Y J) (modalTorusField s m Y (modalShellTime m Ω c.eps X)) := by
  have hΦ (i : ι) (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) :
      ContDiff ℝ ∞ (fun z => matchedTorusPair (m i) θ (Y i z) (u i r)) :=
    (hY i).contDiff.mul contDiff_const
  have hVc : ∀ i, ContinuousOn (modalShellTime m Ω c.eps X i) (Icc a c.xc) :=
    fun i => (hX i).const_mul _
  have hjet (x : ℝ) (hx : x ∈ Icc a c.xc) (θ : OuterTorus) (y : UnitSphere) :=
    outerOrbitFields_finset_sum_derivatives_operator s c R
      (c.eps • ballPhysicalTorusVelocity Ω c.eps) θ y x 0
      (fun i _ r ψ => hΦ i X r ψ) (fun i _ r ψ => hΦ i J r ψ)
      (fun i _ r ψ => hΦ i (modalShellTime m Ω c.eps X) r ψ)
      (hc x hx).1.differentiableAt_one (hc x hx).2.1.differentiableAt_one
      (hc x hx).2.2.differentiableAt_one (fun i _ => (hd i x hx θ y).1)
  let j := fun z : Z => outerOrbitFields R (c.eps • ballPhysicalTorusVelocity Ω c.eps)
    (modalTorusField s m Y X) (modalTorusField s m Y J)
    (modalTorusField s m Y (modalShellTime m Ω c.eps X)) z.1 z.2
  have hF : ContinuousOn (fun q : ℝ × Z => (j q.2).F q.1 0) (Icc a c.xc ×ˢ univ) :=
    continuousOn_modal_value s hY hX _
  have hU : ContinuousOn (fun q : ℝ × Z => (j q.2).U q.1 0) (Icc a c.xc ×ˢ univ) :=
    continuousOn_modal_value s hY hJ _
  have hL : ContinuousOn (fun q : ℝ × Z => (j q.2).lap q.1 0) (Icc a c.xc ×ˢ univ) :=
    (continuousOn_modal_lap s hY hX _).const_mul _
  have hUt : ContinuousOn (fun q : ℝ × Z => deriv ((j q.2).U q.1) 0) (Icc a c.xc ×ˢ univ) :=
    joined_continuousOn_phase_jet s (m := m) (Ω := Ω) hε true
      (fun i _ => hJ i) (fun i _ => (hY i).contDiff.continuous)
  have hsource : ContinuousOn (fun q : ℝ × Z => c.operator (j q.2) q.1 0)
      (Icc a c.xc ×ˢ univ) := by
    refine (joined_modal_sum_continuous s (m := m) (u := g) (fun i _ => hg i)
      (fun i _ => (hY i).contDiff.continuous)).congr fun q hq => ?_
    exact (hjet q.1 hq.1 q.2.1 q.2.2).2.trans
      (Finset.sum_congr rfl fun i _ => (hd i q.1 hq.1 q.2.1 q.2.2).2)
  obtain ⟨hP, hP'⟩ := joined_continuousOn_coefficients hab fun x hx => (hc x hx).1
  have hb := (joined_continuousOn_coefficients hab fun x hx => (hc x hx).2.1).1
  have hq := (joined_continuousOn_coefficients hab fun x hx => (hc x hx).2.2).1
  have hlift {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a c.xc)) :
      ContinuousOn (fun q : ℝ × Z => k q.1) (Icc a c.xc ×ˢ univ) :=
    hk.comp continuous_fst.continuousOn fun _ h => h.1
  have hUr : ContinuousOn (fun q : ℝ × Z => deriv (fun x => (j q.2).U x 0) q.1)
      (Icc a c.xc ×ˢ univ) := by
    refine ((((((hsource.sub ((hlift hP').mul hU)).sub (hUt.const_mul c.k)).add
      (hU.const_mul (c.eps * c.B))).sub (((hlift hb).div_const 4).mul hL)).add
      ((hlift hq).mul hF)).div (hlift hP) fun q h => hP₀ q.1 h.1).congr fun q h => ?_
    have hj : OuterHasDerivatives c (j q.2) q.1 0 := (hjet q.1 h.1 q.2.1 q.2.2).1
    apply (eq_div_iff (hP₀ q.1 h.1)).2
    have he : c.operator (j q.2) q.1 0 = deriv c.P q.1 * (j q.2).U q.1 0 +
        c.P q.1 * deriv (fun x => (j q.2).U x 0) q.1 + c.k * deriv ((j q.2).U q.1) 0 -
          c.eps * c.B * (j q.2).U q.1 0 + c.b q.1 / 4 * (j q.2).lap q.1 0 -
            c.q q.1 * (j q.2).F q.1 0 := by
      unfold OuterCoefficients.operator
      rw [(hj.P.hasDerivAt.fun_mul hj.Ur.hasDerivAt).deriv]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [he]
    ring
  exact
    { smooth_F := fun x _ θ => contDiff_modalTorusField s hY X x θ
      smooth_U := fun x _ θ => contDiff_modalTorusField s hY J x θ
      smooth_V := fun x _ θ => contDiff_modalTorusField s hY _ x θ
      dirichlet := fun θ y => Finset.sum_eq_zero fun i _ => hX₀ i θ y
      jet := fun x hx θ y => (hjet x hx θ y).1
      cont_F := hF
      cont_U := hU
      cont_V := continuousOn_modal_value s hY hVc _
      cont_G := continuousOn_modal_gradient s hY hX _ R
      cont_GU := continuousOn_modal_gradient s hY hJ _ R
      cont_GV := continuousOn_modal_gradient s hY hVc _ R
      cont_lap := hL
      cont_Ur := hUr
      cont_Ut := hUt }

end NLW

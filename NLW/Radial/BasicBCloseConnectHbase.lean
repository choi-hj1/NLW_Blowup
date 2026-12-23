module

public import NLW.Radial.BasicBCloseConnectBall
public import NLW.Radial.BasicBCloseConnectProfile
public import NLW.Radial.BasicBCloseFieldBase

import all NLW.Radial.JoinedPhysicalIntegral
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local pairing bound for finite sums of matched shoots

Section 5.2, Proposition 5.4 and Section 5.4, (5.40), the multiplier `𝔪`. The shell field of a
finite sum of matched Dirichlet shoots solves the outer equation with the sum of the prescribed
sources. For its smooth profiles, the native local pairing bound of the basic estimate follows from
the physical Green inequality.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2: the outer operator of a smooth shell field is continuous up to both ends of the
shell. -/
theorem IsSmoothShellField.continuousOn_operator {c : OuterCoefficients} {a R : ℝ} {Ω : ℝ × ℝ}
    {F U V : ℝ → OuterTorus → Space → ℝ} (h : IsSmoothShellField c a R Ω F U V) (hab : a < c.xc)
    (hc : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x ∧ ContDiffAt ℝ 1 c.b x ∧ ContDiffAt ℝ 1 c.q x) :
    ContinuousOn (fun q : ℝ × Z => c.operator (outerOrbitFields R Ω F U V q.2.1 q.2.2) q.1 0)
      (Icc a c.xc ×ˢ univ) := by
  obtain ⟨hP, hP'⟩ := joined_continuousOn_coefficients hab fun x hx => (hc x hx).1
  have hb := (joined_continuousOn_coefficients hab fun x hx => (hc x hx).2.1).1
  have hq := (joined_continuousOn_coefficients hab fun x hx => (hc x hx).2.2).1
  have hlift {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a c.xc)) :
      ContinuousOn (fun q : ℝ × Z => k q.1) (Icc a c.xc ×ˢ univ) :=
    hk.comp continuous_fst.continuousOn fun _ h => h.1
  refine (((((((hlift hP').mul h.cont_U).add ((hlift hP).mul h.cont_Ur)).add
    (h.cont_Ut.const_mul c.k)).sub (h.cont_U.const_mul (c.eps * c.B))).add
      (((hlift hb).div_const 4).mul h.cont_lap)).sub ((hlift hq).mul h.cont_F)).congr
        fun q hq' => ?_
  have hj := h.jet q.1 hq'.1 q.2.1 q.2.2
  unfold OuterCoefficients.operator
  rw [(hj.P.hasDerivAt.fun_mul hj.Ur.hasDerivAt).deriv]
  rfl

variable {ι : Type*}

private theorem operator_congr_nhds {c : OuterCoefficients} {R : ℝ} {Ω : ℝ × ℝ}
    {F U V F' U' V' : ℝ → OuterTorus → Space → ℝ} {x : ℝ} (hF : F x = F' x)
    (hU : U =ᶠ[𝓝 x] U') (θ : OuterTorus) (y : UnitSphere) :
    c.operator (outerOrbitFields R Ω F U V θ y) x 0 =
      c.operator (outerOrbitFields R Ω F' U' V' θ y) x 0 := by
  have hUx : U x = U' x := hU.self_of_nhds
  have hd : deriv (fun r => c.P r * U r (θ + outerPhaseShift Ω 0) y) x =
      deriv (fun r => c.P r * U' r (θ + outerPhaseShift Ω 0) y) x :=
    EventuallyEq.deriv_eq (hU.mono fun r hr => by
      change c.P r * U r _ y = c.P r * U' r _ y
      rw [hr])
  unfold OuterCoefficients.operator
  simp only [outerOrbitFields]
  rw [hd, hUx, hF]

/-- Section 5.2: the outer operator of a finite modal sum is the sum of the modal sources. -/
private theorem operator_modal_sum (s : Finset ι) {c : OuterCoefficients} {R x : ℝ} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ} (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    {X J g : ι → ℝ → ℂ}
    (hc : ContDiffAt ℝ 1 c.P x ∧ ContDiffAt ℝ 1 c.b x ∧ ContDiffAt ℝ 1 c.q x)
    (θ : OuterTorus) (y : UnitSphere)
    (hd : ∀ i,
      let j := outerOrbitFields R (c.eps • ballPhysicalTorusVelocity Ω c.eps)
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (X i r))
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (J i r))
        (fun r ψ z => matchedTorusPair (m i) ψ (Y i z) (modalShellTime m Ω c.eps X i r)) θ y
      OuterHasDerivatives c j x 0 ∧ c.operator j x 0 = matchedTorusPair (m i) θ (Y i y) (g i x)) :
    c.operator (outerOrbitFields R (c.eps • ballPhysicalTorusVelocity Ω c.eps)
      (modalTorusField s m Y X) (modalTorusField s m Y J)
      (modalTorusField s m Y (modalShellTime m Ω c.eps X)) θ y) x 0 =
        modalTorusField s m Y g x θ y := by
  have hΦ (i : ι) (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) :
      ContDiff ℝ ∞ (fun z => matchedTorusPair (m i) θ (Y i z) (u i r)) :=
    (hY i).contDiff.mul contDiff_const
  have hjet := outerOrbitFields_finset_sum_derivatives_operator s c R
      (c.eps • ballPhysicalTorusVelocity Ω c.eps) θ y x 0
      (fun i _ r ψ => hΦ i X r ψ) (fun i _ r ψ => hΦ i J r ψ)
      (fun i _ r ψ => hΦ i (modalShellTime m Ω c.eps X) r ψ)
      hc.1.differentiableAt_one hc.2.1.differentiableAt_one
      hc.2.2.differentiableAt_one (fun i _ => (hd i).1)
  exact hjet.2.trans (Finset.sum_congr rfl fun i _ => (hd i).2)

/-- Section 5.2, Proposition 5.4: the outer operator of the shell field of a finite sum of matched
Dirichlet shoots is the sum of the prescribed shell sources. -/
theorem IsMatchedModalAmplitude.operator_shell {α a R K S : ℝ} {v : ℝ → ℝ}
    {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g₀ : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R K S v c (m i) Ω (l i) (Y i) (h i) (g₀ i)}
    {ξ q₀ : ℝ → ℝ} {rc : ℝ} {B U X J : ι → ℝ → ℂ}
    (hamp : IsMatchedModalAmplitude f ξ q₀ rc B U X J) (s : Finset ι) (hε : c.eps ≠ 0)
    (hab : a < c.xc) (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hc : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x ∧ ContDiffAt ℝ 1 c.b x ∧ ContDiffAt ℝ 1 c.q x)
    {x : ℝ} (hx : x ∈ Ioo a c.xc) (θ : OuterTorus) (y : UnitSphere) :
    c.operator (outerOrbitFields S (c.eps • ballPhysicalTorusVelocity Ω c.eps)
      (modalTorusField s m Y X) (modalTorusField s m Y J)
      (modalTorusField s m Y (modalShellTime m Ω c.eps X)) θ y) x 0 =
        modalTorusField s m Y g₀ x θ y := by
  have hx' := Ioo_subset_Icc_self hx
  choose X' J' hX hJ hX₀ hshell using fun i =>
    (f i).exists_shellMultiplierSolution hε hab (hY i)
      (fun x hx => ⟨(hc x hx).1.differentiableAt_one, hP₀ x hx⟩)
      (fun x hx => (hc x hx).2.1.differentiableAt_one)
      (fun x hx => (hc x hx).2.2.differentiableAt_one)
  have hsum := operator_modal_sum s (R := S) hY (X := X') (J := J') (g := g₀) (hc x hx') θ y
    fun i => by
      have hs := hshell i x hx' θ y 0
      simp only [joined_phase_zero] at hs
      exact hs
  have hF : modalTorusField s m Y X x = modalTorusField s m Y X' x := by
    funext ψ z
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((hamp.shell i hx').trans (hX i hx').symm)
  have hU : modalTorusField s m Y J =ᶠ[𝓝 x] modalTorusField s m Y J' := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with r hr
    funext ψ z
    exact Finset.sum_congr rfl fun i _ => congrArg _
      ((hamp.shell_slope i hr).trans (hJ i hr).symm)
  exact (operator_congr_nhds hF hU θ y).trans hsum

/-- Section 5.1, (5.4): regularity and positivity of the actual outer coefficients on the closed
shell, and the matching value of the principal one. -/
theorem eventually_shellCoefficients {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let a := -3 * radialCut ε / ε
      1 ≤ radialCut ε ∧ a < c.xc ∧ (∀ x ∈ Icc a c.xc, 0 < c.P x) ∧
      (∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x ∧ ContDiffAt ℝ 1 c.b x ∧ ContDiffAt ℝ 1 c.q x) ∧
      c.P c.xc = radialCut ε * radialA α (v (radialXi α (ε ^ 2 * ℓ) (radialCut ε))) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_radialOuterCoefficients hℓ] with ε hε hε₂ houter
  intro α hα hαsmall hround v hv c a
  have hε : 0 < ε := hε
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le (hε₂.2.le.trans (by norm_num))
    linarith only [hαsmall, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, hphys⟩ :=
    houter α hα hαhalf hround (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround)
      v hv.smooth hv.equation hv.compare
  replace hK : 1 ≤ radialCut ε := hK
  have hab : a < c.xc := by
    change -3 * radialCut ε / ε < (radialCut ε - 1) / ε
    exact div_lt_div_of_pos_right (by linarith only [hK]) hε
  have hxc : c.xc ∈ Icc ((1 / 2 - 1) / ε) c.xc := by
    refine ⟨div_le_div_of_nonneg_right ?_ hε.le, le_rfl⟩
    linarith only [hK]
  have hκ : 1 + ε * c.xc = radialCut ε := by
    change 1 + ε * ((radialCut ε - 1) / ε) = radialCut ε
    field_simp
    ring
  have hPc := (hphys _ hxc).1
  rw [hκ] at hPc
  have hsmooth1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  exact ⟨hK, hab, fun x hx => lt_of_lt_of_le (by positivity) (hcoeff x hx).2.2.2.1,
    fun x hx => ⟨(hcoeff x hx).1.of_le hsmooth1, (hcoeff x hx).2.1.of_le hsmooth1,
      (hcoeff x hx).2.2.1.of_le hsmooth1⟩, hPc⟩

/-- Section 5.4, (5.40), the multiplier `𝔪`: the matched smooth fields and the smooth shell profiles
of a finite sum of matched shoots. -/
structure IsMatchedProfile {ε ℓ α : ℝ} {v ξ q₀ : ℝ → ℝ} {rc S : ℝ} (s : Finset ι)
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g₀ : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α (-3 * radialCut ε / ε)
      (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (radialCut ε) S v (radialOuterCoefficients ε ℓ α v)
      (m i) Ω (l i) (Y i) (h i) (g₀ i)) (B U X J : ι → ℝ → ℂ) (g q : ℝ → C(Z, ℝ)) : Prop where
  amplitude : IsMatchedModalAmplitude f ξ q₀ rc B U X J
  ball : IsSmoothBallField rc (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
    (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B))
  shell : IsSmoothShellField (radialOuterCoefficients ε ℓ α v) (-3 * radialCut ε / ε) S
    (ε • ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y X) (modalTorusField s m Y J)
    (modalTorusField s m Y (modalShellTime m Ω ε X))
  smooth_value : ContDiff ℝ 3 g
  smooth_time : ContDiff ℝ 2 q
  compact_value : HasCompactSupport g
  compact_time : HasCompactSupport q
  dirichlet : g (-3 * radialCut ε / ε) = 0
  phase : ∀ r t, HasDerivAt
    (fun x => (g r).comp (joinedPhaseShiftMap (ε • ballPhysicalTorusVelocity Ω ε) x))
    ((q r).comp (joinedPhaseShiftMap (ε • ballPhysicalTorusVelocity Ω ε) t)) t
  link : ∀ r ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc, ∀ z : Z,
    g r z = modalTorusField s m Y X r z.1 z.2 ∧ deriv g r z = modalTorusField s m Y J r z.1 z.2 ∧
      q r z = modalTorusField s m Y (modalShellTime m Ω ε X) r z.1 z.2

/-- Section 5.4, (5.40), the multiplier `𝔪` for the matched Dirichlet shoots of the actual base
operator. For all small `ε`, every finite sum of shoots has smooth shell profiles that satisfy the
native local pairing bound, where the shell source is the sum of the prescribed sources and the ball
terms are the physical ball pairing and the ball bulk. -/
theorem eventually_exists_matchedProfile {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {a₀ Cρ rc : ℝ} {ξ q₀ : ℝ → ℝ}, 0 < a₀ → IsActualRadialClock ε ℓ α a₀ Cρ v ξ q₀ rc →
      let c := radialOuterCoefficients ε ℓ α v
      let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
      let S := radialOuterRadius ε ℓ α
      let a := -3 * radialCut ε / ε
      let μ := joinedAngularArea S • outerTransverseMeasure
      ∀ (s : Finset ι) {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
        {h g₀ : ι → ℝ → ℂ}
        (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c (m i) Ω (l i) (Y i)
          (h i) (g₀ i)), (∀ i, IsSolidHarmonic (l i) (Y i)) →
        (∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) → (∀ i, ContinuousOn (g₀ i) (Icc a c.xc)) →
        ∃ (B U X J : ι → ℝ → ℂ) (g q : ℝ → C(Z, ℝ))
          (P : IsMatchedProfile (ξ := ξ) (q₀ := q₀) (rc := rc) s f B U X J g q),
          ∀ {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → ∀ N : ℕ, 4 ≤ N → ∀ ystar : UnitSphere,
          let ρ := fun y : UnitSphere => radialOuterRho ε ℓ α N ystar y
          let wρ := joinedOuterRhoWeight ε ℓ α N ystar
          let Rres : Lp (Lp ℝ 2 μ) 2 (volume : Measure ℝ) →L[ℝ]
              JoinedPhysicalShellScalarL2 a c.xc S :=
            LpToLpRestrictCLM ℝ (Lp ℝ 2 μ) ℝ (volume : Measure ℝ) 2 (Ioc a c.xc)
          let Fl := Rres (joinedSmoothField S wρ g P.smooth_value.continuous P.compact_value)
          let Ul := Rres (joinedSmoothField S wρ (deriv g)
            (P.smooth_value.continuous_deriv (by norm_num)) P.compact_value.deriv)
          let Vl := Rres (joinedSmoothField S wρ q P.smooth_time.continuous P.compact_time)
          let G := fun z : Z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
            (modalTorusField s m Y B) (modalTorusField s m Y U)
            (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2
          let A₀ := Real.sqrt (∫ z, ρ z.2.2 * ‖(outerOrbitFields S
            (ε • ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y X) (modalTorusField s m Y J)
            (modalTorusField s m Y (modalShellTime m Ω ε X)) z.2.1 z.2.2).G z.1 0‖ ^ 2
              ∂(shellIntervalMeasure a c.xc).prod μ)
          let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (G z)
            (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) r 0 ∂μ
          let pb₀ := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierPairing (G z)
            (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) r 0 ∂μ
          ∀ {W : JoinedPhysicalShellScalarL2 a c.xc S},
            (∀ᵐ r ∂shellIntervalMeasure a c.xc, W r =ᵐ[μ] fun z =>
              Real.sqrt (ρ z.2) * modalTorusField s m Y g₀ r z.1 z.2) →
            ⟪W, Ul + (joinedShellEta a c.xc S c Vl + (ε * c.lam) • Fl)⟫_ℝ - pb₀ ≤
              -Ib - ε * (7 / 30 * ‖Ul‖ ^ 2 + (c.lam / c.K / 5) * ‖Vl‖ ^ 2 +
                (c.lam / 8) * A₀ ^ 2) := by
  filter_upwards [self_mem_nhdsWithin, eventually_shellCoefficients hℓ,
    eventually_smoothMatched_pairing_le hℓ] with ε hε hcoeff hpair
  intro α hα hαsmall hround v hv a₀ Cρ rc ξ q₀ ha₀ H c R S a μ s m Ω l Y h g₀ f hY hh hg
  have hε : 0 < ε := hε
  obtain ⟨-, hab, hP, hc, hPc⟩ := hcoeff α hα hαsmall hround v hv
  have hP₀ := fun x hx => (hP x hx).ne'
  obtain ⟨B, U, X, J, hamp, hball, hshell, hmatch⟩ :=
    exists_smoothMatched_modalFields hε hα hv H hc hP₀ hab hPc s f hY hh hg
  obtain ⟨g, q, hg₂, hq₂, hgc, hqc, hga, hphase, hlink⟩ :=
    hamp.exists_shellProfile s hε.ne' hab fun i => (hY i).contDiff.continuous
  refine ⟨B, U, X, J, g, q, ⟨hamp, hball, hshell, hg₂, hq₂, hgc, hqc, hga, hphase, hlink⟩, ?_⟩
  intro ψ hψ N hN ystar ρ wρ Rres Fl Ul Vl G A₀ Ib pb₀ W hW
  have hΩ : ε⁻¹ • ε • ballPhysicalTorusVelocity Ω ε = ballPhysicalTorusVelocity Ω ε :=
    inv_smul_smul₀ hε.ne' _
  have hgreen := hpair α hα hαsmall hround v hv ha₀ H hψ N hN ystar
    (ε • ballPhysicalTorusVelocity Ω ε) (Fb := modalTorusField s m Y B)
    (Ub := modalTorusField s m Y U) (Vb := modalTorusField s m Y (modalBallTime m Ω ε B)) hshell
    (by rw [hΩ]; exact hball) (fun θ y => (hmatch θ y).1) (fun θ y => (hmatch θ y).2)
  rw [hΩ] at hgreen
  have hmem : ∀ᵐ r ∂shellIntervalMeasure a c.xc, r ∈ Ioo a c.xc := by
    have hne : ∀ᵐ r ∂shellIntervalMeasure a c.xc, r ≠ c.xc :=
      ae_restrict_of_ae (Measure.ae_ne volume c.xc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hr'
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hr'⟩
  refine joinedSmoothField_hbase_of_physical_pairing N ystar (ε • ballPhysicalTorusVelocity Ω ε)
    (modalTorusField s m Y X) (modalTorusField s m Y J)
    (modalTorusField s m Y (modalShellTime m Ω ε X)) (hg₂.of_le (by norm_num)) hq₂ hgc hqc hab.le hlink
    (hshell.continuousOn_operator hab hc) hshell.cont_G ?_ hgreen
  filter_upwards [hW, hmem] with r hr hm
  refine hr.trans (Eventually.of_forall fun z => ?_)
  exact congrArg (Real.sqrt (ρ z.2) * ·)
    (hamp.operator_shell (c := c) s hε.ne' hab hY hP₀ hc hm z.1 z.2).symm

end NLW

module

public import NLW.Radial.BasicBCloseConnectHbase
public import NLW.Radial.JoinedPhysicalCoreLinear

import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedPhysicalIntegral
import all NLW.Radial.UnweightedJoinedEnergy
import NLW.Radial.JoinedActualBaseBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of the basic estimate controls the physical jet norm

Section 5.4, (5.40). For a finite sum of matched shoots of the actual base operator, the combined
energy of the basic estimate, which is the ball bulk plus `ε` times the weighted shell energy,
controls the norm of the sum in the joined physical energy space, with the loss `ε ^ (-24)`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

private theorem shell_strip_norm_sq {a b R : ℝ} (hab : a ≤ b) {ρ : UnitSphere → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ y, 0 ≤ ρ y) {u : ℝ × Z → ℝ}
    (hu : ContinuousOn u (Icc a b ×ˢ univ)) {U : JoinedPhysicalShellScalarL2 a b R}
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b,
      U r =ᵐ[joinedAngularArea R • outerTransverseMeasure] fun z => √(ρ z.2) * u (r, z)) :
    ‖U‖ ^ 2 = ∫ q, ρ q.2.2 * u q ^ 2 ∂((volume.restrict (Ioc a b)).prod
      (joinedAngularArea R • outerTransverseMeasure)) := by
  have hc : ContinuousOn (fun q : ℝ × Z => ρ q.2.2 * u q ^ 2) (Icc a b ×ˢ univ) :=
    (hρ.comp (continuous_snd.comp continuous_snd)).continuousOn.mul (hu.pow 2)
  rw [norm_sq_joinedShell_weighted_readback (u := fun r z => u (r, z)) hab ρ hρ₀ hU,
    intervalIntegral.integral_of_le hab, integral_prod _ (joined_strip_integrable _ hc)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Section 5.4, (5.40): the weighted shell energy is the square sum of the weighted native slots
and of the weighted length of the rotation gradient. -/
private theorem shell_weighted_energy_eq {a b R p r : ℝ} (hab : a ≤ b) {ρ : UnitSphere → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ y, 0 ≤ ρ y) {u v G : ℝ × Z → ℝ}
    (hu : ContinuousOn u (Icc a b ×ˢ univ)) (hv : ContinuousOn v (Icc a b ×ˢ univ))
    (hG : ContinuousOn G (Icc a b ×ˢ univ)) {U V : JoinedPhysicalShellScalarL2 a b R}
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b,
      U r =ᵐ[joinedAngularArea R • outerTransverseMeasure] fun z => √(ρ z.2) * u (r, z))
    (hV : ∀ᵐ r ∂shellIntervalMeasure a b,
      V r =ᵐ[joinedAngularArea R • outerTransverseMeasure] fun z => √(ρ z.2) * v (r, z)) :
    (∫ z, (∫ x in a..b, ρ z.2 * (u (x, z) ^ 2 + p * v (x, z) ^ 2 + r * G (x, z) ^ 2))
        ∂(joinedAngularArea R • outerTransverseMeasure)) =
      ‖U‖ ^ 2 + p * ‖V‖ ^ 2 + r * ∫ q, ρ q.2.2 * G q ^ 2 ∂((volume.restrict (Ioc a b)).prod
        (joinedAngularArea R • outerTransverseMeasure)) := by
  have hρc : ContinuousOn (fun q : ℝ × Z => ρ q.2.2) (Icc a b ×ˢ univ) :=
    (hρ.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hi {k : ℝ × Z → ℝ} (hk : ContinuousOn k (Icc a b ×ˢ univ)) :
      Integrable (fun q => ρ q.2.2 * k q ^ 2) ((volume.restrict (Ioc a b)).prod
        (joinedAngularArea R • outerTransverseMeasure)) :=
    joined_strip_integrable _ (hρc.mul (hk.pow 2))
  rw [joined_strip_integral_eq (joinedAngularArea R) hab
    (f := fun q : ℝ × Z => ρ q.2.2 * (u q ^ 2 + p * v q ^ 2 + r * G q ^ 2))
    (hρc.mul (((hu.pow 2).add (continuousOn_const.mul (hv.pow 2))).add
      (continuousOn_const.mul (hG.pow 2)))),
    shell_strip_norm_sq hab hρ hρ₀ hu hU, shell_strip_norm_sq hab hρ hρ₀ hv hV,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hi hu) ((hi hv).const_mul p)]
  refine Eq.trans ?_ (integral_add ((hi hu).add ((hi hv).const_mul p)) ((hi hG).const_mul r))
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  ring

private theorem joinedShellL2Norm_congr {a b R : ℝ} {f g : ℝ × Z → ℝ}
    (h : ∀ x ∈ Icc a b, ∀ z, f (x, z) = g (x, z)) :
    joinedShellL2Norm a b R f = joinedShellL2Norm a b R g := by
  have hae : ∀ᵐ q : ℝ × Z ∂((volume.restrict (Ioc a b)).prod
      (joinedAngularArea R • outerTransverseMeasure)), q.1 ∈ Ioc a b := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ hq => hq.1
  exact congrArg Real.sqrt (integral_congr_ae (hae.mono fun q hq => by
    dsimp only
    rw [show f q = g q from h q.1 (Ioc_subset_Icc_self hq) q.2]))

variable {ι : Type*}

/-- Section 5.2: the physical ball energy of the conjugated modal fields is the ball energy of the
joined jet of the shoots. -/
private theorem IsMatchedModalAmplitude.integral_ball_energy {ε ℓ α a₀ Cρ rc a K : ℝ}
    {v ξ q : ℝ → ℝ} {c : OuterCoefficients} (hε : 0 < ε) (hα : 0 < α)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g₀ : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) K
      (radialOuterRadius ε ℓ α) v c (m i) Ω (l i) (Y i) (h i) (g₀ i)}
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) :
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let Jb := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let V := fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P i x
    let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
    (∫ z, joinedBallModalEnergyDensity s m Y P Jb V z / radialOuterRadius ε ℓ α ^ 2
        ∂(volume.restrict (Ioc 0 (radialXi α (ε ^ 2 * ℓ) (radialCut ε)))).prod μ) =
      ∫ z, actualBallEnergyDensity ε ℓ α v ξ q rc
        (fun z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
          (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2) z
        ∂(volume.restrict (Ioc 0 rc)).prod μ := by
  intro P Jb V μ
  have hS : 0 < radialOuterRadius ε ℓ α :=
    div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε
  have hR : 0 < radialXi α (ε ^ 2 * ℓ) (radialCut ε) := by
    rw [← H.seam]
    linarith only [H.two_le_seam]
  have hE := (integral_joined_ball_modal_energy s f hε.ne' H.time_pos hR hS.ne'
    H.smooth.continuous.continuousOn H.zero H.seam
    (fun r hr => ⟨H.zero ▸ H.strictMono.monotone hr.1,
      (H.strictMono.monotone hr.2).trans_eq H.seam⟩)
    (fun r hr => H.zero ▸ H.strictMono hr.1) H.remainder_smooth.continuous
    (hv.smooth.continuous.comp H.smooth.continuous) (H.contDiff_jacobian hv).continuous.continuousOn
    (fun r _ => (H.coefficient (ξ r)).2.1.ne') (fun r _ => H.hasDerivAt r)
    (fun r hr => H.remainder_eq r hr.1) (fun i _ => hY i) (fun i _ => hamp.ball i)
    (fun i _ => hamp.ball_slope i) (fun _ => 1) continuousOn_const).2
  refine Eq.trans ?_ (hE.symm.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change joinedBallModalEnergyDensity s m Y P Jb V z / _ = 1 / _ * _
    rw [one_div, div_eq_mul_inv, mul_comm]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hs : Real.sqrt (1 + 2 * α) ^ 2 = 1 + 2 * α := Real.sq_sqrt (by linarith only [hα])
    unfold actualBallEnergyDensity actualBallCoefficients localizedBallCoefficients
    simp only [hs]
    rfl

/-- Section 5.4: the numerical part of the energy comparison. -/
private theorem energy_comparison_scalar {ε C Ib Ex e ball shell : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 < C) (hIb : 0 ≤ Ib) (hEx : 0 ≤ Ex) (he₀ : 0 ≤ e) (he : e ≤ √ball + shell)
    (hball : ball ≤ 2 * ((32 * (C / ε ^ 8) ^ 3) ^ 2 * Ib))
    (hshell : ∀ B, 0 ≤ B → Ex ≤ B ^ 2 → shell ≤ 14 * (ε ^ 2)⁻¹ * B) :
    ε * (e / ((64 * C ^ 3 + 14) / ε ^ 24)) ^ 2 ≤ Ib + ε * Ex := by
  let B := √(Ib + ε * Ex) / √ε
  have hE₀ : 0 ≤ Ib + ε * Ex := add_nonneg hIb (mul_nonneg hε.le hEx)
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hBsq : ε * B ^ 2 = Ib + ε * Ex := by
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hE₀]
    field_simp
  have hExB : Ex ≤ B ^ 2 := by
    apply le_of_mul_le_mul_left _ hε
    rw [hBsq]
    linarith only [hIb]
  have hIbB : Ib ≤ B ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hε₁ (sq_nonneg B)
    rw [hBsq, one_mul] at h
    linarith only [h, mul_nonneg hε.le hEx]
  have hP : 0 ≤ 32 * (C / ε ^ 8) ^ 3 := by positivity
  have hb : √ball ≤ 2 * (32 * (C / ε ^ 8) ^ 3 * B) := by
    apply sqrt_le_two_mul_of_sq_le hB hP
    calc
      _ ≤ _ := hball
      _ ≤ 2 * ((32 * (C / ε ^ 8) ^ 3) ^ 2 * B ^ 2) := by gcongr
      _ = _ := by rw [mul_pow (32 * (C / ε ^ 8) ^ 3) B 2]
  have hr : 0 < (64 * C ^ 3 + 14) / ε ^ 24 := by positivity
  have hpow : (ε ^ 2)⁻¹ ≤ (ε ^ 24)⁻¹ :=
    inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (by norm_num))
  have hfac : (C / ε ^ 8) ^ 3 = C ^ 3 * (ε ^ 24)⁻¹ := by
    rw [div_pow, ← pow_mul, div_eq_mul_inv]
  have hle : e ≤ (64 * C ^ 3 + 14) / ε ^ 24 * B := by
    have h₁ := hshell B hB hExB
    have h₂ := mul_le_mul_of_nonneg_right hpow hB
    rw [hfac] at hb
    rw [div_eq_mul_inv]
    linarith only [he, hb, h₁, h₂]
  have hq : e / ((64 * C ^ 3 + 14) / ε ^ 24) ≤ B := (div_le_iff₀ hr).2 (by rwa [mul_comm])
  rw [← hBsq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg he₀ hr.le) hq 2) hε.le

/-- Section 5.4: the scales of the actual shell. -/
private theorem shell_scales {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ℓ α : ℝ) (v : ℝ → ℝ) :
    let c := radialOuterCoefficients ε ℓ α v
    ε ≤ c.lam ∧ c.K ≤ ε⁻¹ ∧ 0 < c.K ∧ c.xc - -3 * radialCut ε / ε ≤ 4 * c.K / ε := by
  intro c
  have hK₀ : 0 < c.K := radialCut_pos hε
  refine ⟨?_, ?_, hK₀, ?_⟩
  · calc
      ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (3 / 64 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  · rw [show ε⁻¹ = ε ^ (-1 : ℝ) by rw [Real.rpow_neg hε.le, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  · change (radialCut ε - 1) / ε - -3 * radialCut ε / ε ≤ 4 * radialCut ε / ε
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only) hε.le

/-- Section 5.4: the norm of the joined jet of a finite sum is at most the ball energy plus the
shell norms of the modal multiplier fields. -/
private theorem IsMatchedModalAmplitude.norm_finiteEnergy_le {ε α a R K S : ℝ} {v ξ q : ℝ → ℝ}
    {rc : ℝ} {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g₀ : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g₀ i)}
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) (Ωx : ℝ × ℝ) :
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let Jb := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let V := fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P i x
    let j := fun q : ℝ × Z => outerOrbitFields S Ωx (modalTorusField s m Y X)
      (modalTorusField s m Y J) (modalTorusField s m Y (modalShellTime m Ω ε X)) q.2.1 q.2.2
    ‖joinedPhysicalFiniteEnergy f hY s hR ha hP‖ ≤
      √(∫ z, joinedBallModalEnergyDensity s m Y P Jb V z / S ^ 2
        ∂(volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)) +
      (joinedShellL2Norm a c.xc S (fun q => (j q).F q.1 0) +
        joinedShellL2Norm a c.xc S (fun q => (j q).U q.1 0) +
        joinedShellL2Norm a c.xc S (fun q => (j q).V q.1 0) +
        joinedShellL2Norm a c.xc S (fun q => ‖(j q).G q.1 0‖)) := by
  intro P Jb V j
  obtain ⟨hb, hx, hu, hw, hg, -, hn⟩ := exists_joinedPhysicalModalL2Data s f hR hY ha
    (fun x hx => (hP x hx).1.continuousAt.continuousWithinAt) hP
  have hModal (p p' : ι → ℝ → ℂ) (he : ∀ i, EqOn (p i) (p' i) (Icc a c.xc)) (x : ℝ)
      (hx : x ∈ Icc a c.xc) (θ : OuterTorus) :
      joinedModalTrace s m Y p x θ = modalTorusField s m Y p' x θ := by
    funext y
    exact Finset.sum_congr rfl fun i _ => congrArg (matchedTorusPair (m i) θ (Y i y)) (he i hx)
  have hphase : outerPhaseShift Ωx 0 = 0 := by simp [outerPhaseShift]
  refine le_trans (show ‖joinedPhysicalFiniteEnergy f hY s hR ha hP‖ ≤ _ from hn) (le_of_eq ?_)
  refine congrArg (√(∫ z, joinedBallModalEnergyDensity s m Y P Jb V z / S ^ 2
    ∂(volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)) + ·) ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine joinedShellL2Norm_congr fun x hx z => ?_
    simp only [j, outerOrbitFields, hphase, add_zero]
    exact congrFun (hModal _ X (fun i x hx => (hamp.shell i hx).symm) x hx z.1) z.2
  · refine joinedShellL2Norm_congr fun x hx z => ?_
    simp only [j, outerOrbitFields, hphase, add_zero]
    exact congrFun (hModal _ J (fun i x hx => (hamp.shell_slope i hx).symm) x hx z.1) z.2
  · refine joinedShellL2Norm_congr fun x hx z => ?_
    simp only [j, outerOrbitFields, hphase, add_zero]
    exact congrFun (hModal _ (modalShellTime m Ω ε X) (fun i x hx =>
      congrArg (fun u => Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * u)
        (hamp.shell i hx).symm) x hx z.1) z.2
  · refine joinedShellL2Norm_congr fun x hx z => ?_
    simp only [j, outerOrbitFields, hphase, add_zero]
    exact congrArg (fun F => ‖outerRotationGradient S F z.2‖)
      (hModal _ X (fun i x hx => (hamp.shell i hx).symm) x hx z.1)

/-- Section 5.4, (5.40), the energy comparison for the matched shoots of the actual base operator.
For all small `ε` and all large localization exponents, the combined energy of every finite sum
controls its norm in the joined physical energy space with the loss `ε ^ (-24)`, and the weighted
shell value is at most `4 K / ε` times the weighted radial derivative. -/
theorem eventually_matchedProfile_energy_le {ℓ a₀ Cρ L : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀)
    (hCρ : 0 < Cρ) {ψ : ℝ → ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q₀ : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q₀ rc →
      ∀ ystar : UnitSphere, ∀ᶠ N : ℕ in atTop,
      let c := radialOuterCoefficients ε ℓ α v
      let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
      let S := radialOuterRadius ε ℓ α
      let a := -3 * radialCut ε / ε
      let μ := joinedAngularArea S • outerTransverseMeasure
      ∀ (s : Finset ι) {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
        {h g₀ : ι → ℝ → ℂ}
        (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c (m i) Ω (l i) (Y i)
          (h i) (g₀ i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hR : 0 < R) (ha : a < c.xc)
        (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
        {B U X J : ι → ℝ → ℂ} {g q : ℝ → C(Z, ℝ)}
        (Pr : IsMatchedProfile (ξ := ξ) (q₀ := q₀) (rc := rc) s f B U X J g q),
        let ρ := fun y : UnitSphere => radialOuterRho ε ℓ α N ystar y
        let wρ := joinedOuterRhoWeight ε ℓ α N ystar
        let Rres : Lp (Lp ℝ 2 μ) 2 (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc S :=
          LpToLpRestrictCLM ℝ (Lp ℝ 2 μ) ℝ (volume : Measure ℝ) 2 (Ioc a c.xc)
        let Fl := Rres (joinedSmoothField S wρ g Pr.smooth_value.continuous Pr.compact_value)
        let Ul := Rres (joinedSmoothField S wρ (deriv g)
          (Pr.smooth_value.continuous_deriv (by norm_num)) Pr.compact_value.deriv)
        let Vl := Rres (joinedSmoothField S wρ q Pr.smooth_time.continuous Pr.compact_time)
        let G := fun z : Z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
          (modalTorusField s m Y B) (modalTorusField s m Y U)
          (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2
        let A₀ := Real.sqrt (∫ z, ρ z.2.2 * ‖(outerOrbitFields S
          (ε • ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y X) (modalTorusField s m Y J)
          (modalTorusField s m Y (modalShellTime m Ω ε X)) z.2.1 z.2.2).G z.1 0‖ ^ 2
            ∂(shellIntervalMeasure a c.xc).prod μ)
        let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (G z)
          (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) r 0 ∂μ
        let Cr := 64 * (32 + Real.exp 2 + a₀⁻¹ + Cρ) ^ 3 + 14
        0 ≤ Ib ∧ ‖Fl‖ ≤ (4 * c.K / ε) * ‖Ul‖ ∧
          ε * (‖joinedPhysicalFiniteEnergy f hY s hR ha hP‖ / (Cr / ε ^ 24)) ^ 2 ≤
            Ib + ε * (‖Ul‖ ^ 2 + (c.lam / c.K) * ‖Vl‖ ^ 2 + c.lam * A₀ ^ 2) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_shellCoefficients hℓ, eventually_smoothBall_energy_le hℓ ha₀ hCρ hψ]
    with ε hε hε₂ hcoeff hball
  intro α hα hαsmall hround v hv rc ξ q₀ H ystar
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hK₁ := (hcoeff α hα hαsmall hround v hv).1
  filter_upwards [hball α hα hαsmall hround v hv H ystar,
    eventually_radial_joined_weights_mem_Icc (rc := rc) hε.le (hε₂.2.trans (by norm_num))
      H.strictMono.monotone hψ.mem_Icc ystar] with N hN hrange
  intro c R S a μ s m Ω l Y h g₀ f hY hR ha hP B U X J g q Pr ρ wρ Rres Fl Ul Vl G A₀ Ib Cr
  obtain ⟨hIb, hIbE⟩ := hN (ballPhysicalTorusVelocity Ω ε) Pr.ball
  obtain ⟨hlam, hK, hK₀, hlen⟩ := shell_scales hε hε₁ ℓ α v
  have hρc : Continuous ρ :=
    (contDiff_radialOuterRho ε ℓ α N ystar).continuous.comp continuous_subtypeVal
  have hρ₀ (y : UnitSphere) : 0 ≤ ρ y := (radialOuterRho_pos ε ℓ α N ystar y).le
  have hhalf (z : Z) : 1 / 2 ≤ ρ z.2 := by
    have h := (hrange.1 z.2).1
    rw [H.seam] at h
    exact h
  have hphase : outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) 0 = 0 := by
    simp [outerPhaseShift]
  let j := fun q : ℝ × Z => outerOrbitFields S (ε • ballPhysicalTorusVelocity Ω ε)
    (modalTorusField s m Y X) (modalTorusField s m Y J)
    (modalTorusField s m Y (modalShellTime m Ω ε X)) q.2.1 q.2.2
  have hcont {k : ℝ → C(Z, ℝ)} (hk : Continuous k) : Continuous fun z : ℝ × Z => k z.1 z.2 :=
    continuous_eval.comp ((hk.comp continuous_fst).prodMk continuous_snd)
  have hmem : ∀ᵐ r ∂shellIntervalMeasure a c.xc, r ∈ Ioc a c.xc :=
    ae_restrict_mem measurableSet_Ioc
  have hrep {k : ℝ → C(Z, ℝ)} (hk : Continuous k) (hkc : HasCompactSupport k)
      (u : ℝ × Z → ℝ) (hu : ∀ r ∈ Icc a c.xc, ∀ z, k r z = u (r, z)) :
      ∀ᵐ r ∂shellIntervalMeasure a c.xc, Rres (joinedSmoothField S wρ k hk hkc) r =ᵐ[μ]
        fun z => √(ρ z.2) * u (r, z) := by
    filter_upwards [joinedSmoothField_restrict_ae (S := S) (a := a) (b := c.xc) wρ hk hkc, hmem]
      with r hr hm
    refine hr.trans (Eventually.of_forall fun z => ?_)
    exact congrArg (√(ρ z.2) * ·) (hu r (Ioc_subset_Icc_self hm) z)
  have hg' := Pr.smooth_value.continuous_deriv (by norm_num)
  have hUr := hrep hg' Pr.compact_value.deriv (fun q => (j q).U q.1 0) fun r hr z => by
    simp only [j, outerOrbitFields, hphase, add_zero]
    exact (Pr.link r hr z).2.1
  have hVr := hrep Pr.smooth_time.continuous Pr.compact_time (fun q => (j q).V q.1 0)
    fun r hr z => by
      simp only [j, outerOrbitFields, hphase, add_zero]
      exact (Pr.link r hr z).2.2
  have hEx := shell_weighted_energy_eq (p := c.lam / c.K) (r := c.lam) ha.le hρc hρ₀
    Pr.shell.cont_U Pr.shell.cont_V Pr.shell.cont_G.norm hUr hVr
  have hA₀ : A₀ ^ 2 = ∫ q, ρ q.2.2 * ‖(j q).G q.1 0‖ ^ 2 ∂((volume.restrict (Ioc a c.xc)).prod μ) :=
    Real.sq_sqrt (integral_nonneg fun z => mul_nonneg (hρ₀ _) (sq_nonneg _))
  refine ⟨hIb, ?_, ?_⟩
  · refine norm_joinedActual_shell_value_le (S := S) (ℓ := ℓ) (α := α) v hε hK₁ N ystar
      (hcont Pr.smooth_value.continuous) (hcont hg') Fl Ul ?_ ?_ ?_ ?_
    · intro z
      change g a z = 0
      rw [Pr.dirichlet]
      rfl
    · exact fun z r _ => (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) z).hasFDerivAt.comp_hasDerivAt r
        ((Pr.smooth_value.differentiable (by norm_num)) r).hasDerivAt
    · exact hrep Pr.smooth_value.continuous Pr.compact_value (fun q => g q.1 q.2) fun _ _ _ => rfl
    · exact hrep hg' Pr.compact_value.deriv (fun q => deriv g q.1 q.2) fun _ _ _ => rfl
  · have hn := Pr.amplitude.norm_finiteEnergy_le s hY hR ha hP (ε • ballPhysicalTorusVelocity Ω ε)
    have hb := Pr.amplitude.integral_ball_energy hε hα hv H s hY
    dsimp only at hn hb
    rw [hb] at hn
    have hlam₀ : 0 < c.lam := hε.trans_le hlam
    refine energy_comparison_scalar hε hε₁ (by positivity) hIb (by positivity) (norm_nonneg _) hn
      hIbE fun B hB hBE => ?_
    refine joined_shell_energy_le (ρ := fun z : Z => ρ z.2) hε hε₁ hK hK₀ hlam hB ha.le hlen
      (hρc.comp continuous_snd) hhalf Pr.shell.cont_F Pr.shell.cont_U Pr.shell.cont_V
      Pr.shell.cont_G.norm (fun z => ?_)
      (fun z x hx => (Pr.shell.jet x (Ioo_subset_Icc_self hx) z.1 z.2).Fr) ?_
    · exact Pr.shell.dirichlet _ _
    · refine le_trans (le_of_eq ?_) hBE
      rw [hA₀]
      exact hEx

end NLW

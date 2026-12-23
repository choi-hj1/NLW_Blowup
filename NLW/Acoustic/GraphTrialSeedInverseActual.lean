module

public import NLW.Acoustic.GraphTrialSeedInverseInputsFurtherNext
public import NLW.Radial.JoinedPhysicalCoreLinear
public import NLW.Radial.JoinedFullDomainLoads
public import NLW.Radial.JoinedRegularizationCompact

import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedFullDomainLoads
import Mathlib.Tactic.Ring

/-! # Radial completion and compact kernel corrections for the joined seed

Section 5.6. The separated shooting sources give the dense source space for the radial completion.
The weak equation is checked on the generating smooth tests. Continuous ball and shell kernels give
compact source corrections on the compatible space. For fields supported on the ball, the native
diagonal is the ball Green bulk.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem map_joinedModalSuperposition
    {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u : ι → E) (w : ι →₀ ℝ) :
    L (joinedModalSuperposition u w) = joinedModalSuperposition (fun i => L (u i)) w := by
  change L (∑ i ∈ w.support, w i • u i) = ∑ i ∈ w.support, w i • L (u i)
  simp only [map_sum, LinearMap.map_smul]

section RadialCompletion

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {R a S α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}

local notation "Mode" => JoinedSeparatedModeIndex R a c.xc
local notation "Energy" => JoinedPhysicalModalL2 R a c.xc S
local notation "Src" => JoinedL2Source R a c.xc S 1 1

/-- Section 5.6. Complete the radial shoots on the unweighted physical source space. The weak
readback is checked on pairs consisting of one shoot and one smooth compatible test. -/
theorem exists_joinedCompatibleBaseInverse_of_radialShoots
    [DecidableEq Mode] (hR : 0 < R) (ha : a < c.xc)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hP : ContinuousOn c.P (Icc a c.xc))
    (hb : ContinuousOn c.b (Icc a c.xc))
    (hq : ContinuousOn c.q (Icc a c.xc))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : Energy →L[ℝ] H) (embed : Src →L[ℝ] H)
    (shoot : ∀ i : Mode, PhysicalJoinedDirichletMode c.eps α a R c.K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell)
    {M : ℝ} (hM : 0 ≤ M) :
    let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
    let hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0 :=
      fun x hx => hden x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
    let B : Energy →L[ℝ] Energy →L[ℝ] ℝ :=
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
    let mode (i : Mode) := (shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic
      hv ho hden hA i.ball_smooth_even.1 i.ball_smooth_even.2
    let source : Mode → Src := joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
    let U := joinedCompatibleSpace c.eps Ω S hR ha
    let base : U →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq
    let rhs : Src →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleInnerRhs (ε := c.eps) (Ω := Ω) (S₀ := S)
        hR ha (test.comp U.subtypeL) embed
    (∀ w, ‖joinedModalSuperposition (fun i => (mode i).jet c.eps Ω S hR ha) w‖ ≤
      M * ‖joinedModalSuperposition source w‖) →
    (∀ i (q : JoinedSmoothJetMode R a c.xc),
      B ((mode i).jet c.eps Ω S hR ha) (q.jet c.eps Ω S hR ha) =
        ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ) →
    ∃ G : Src →L[ℝ] U, ‖G‖ ≤ M ∧ ∀ f, base (G f) = rhs f := by
  intro hv₁ hden₀ B mode source U base rhs hbound hread
  let instCompleteSpaceGraphTrialSeedInverseActual : CompleteSpace U :=
    (isClosed_joinedCompatibleSpace (ε := c.eps) (Ω := Ω) (S := S) hR ha).completeSpace_coe
  let u (i : Mode) : U :=
    ⟨(mode i).jet c.eps Ω S hR ha, (mode i).jet_mem_joinedCompatibleSpace hR ha⟩
  let energy := joinedModalSuperposition u
  let load := joinedModalSuperposition source
  have hdense : DenseRange load :=
    denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv hden
      (fun x hx => hA x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  have hcoe (w : Mode →₀ ℝ) :
      (energy w : Energy) =
        joinedModalSuperposition (fun i => (mode i).jet c.eps Ω S hR ha) w :=
    map_joinedModalSuperposition U.subtype u w
  have hnorm (w : Mode →₀ ℝ) : ‖energy w‖ ≤ M * ‖load w‖ := by
    change ‖(energy w : Energy)‖ ≤ M * ‖load w‖
    rw [hcoe]
    exact hbound w
  have hmode (i : Mode) : base (u i) = rhs (source i) := by
    apply ContinuousLinearMap.ext
    intro z
    let L : Energy →L[ℝ] ℝ :=
      B (u i : Energy) - (innerSL ℝ (embed (source i))).comp test
    have htest (q : JoinedSmoothJetMode R a c.xc) :
        L (q.jet c.eps Ω S hR ha) = 0 := by
      change B ((mode i).jet c.eps Ω S hR ha) (q.jet c.eps Ω S hR ha) -
        ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ = 0
      exact sub_eq_zero.mpr (hread i q)
    have hz : L (z : Energy) = 0 :=
      joinedCompatibleSpace_le_ker hR ha L htest z.property
    exact sub_eq_zero.mp hz
  have hcore (w : Mode →₀ ℝ) : base (energy w) = rhs (load w) := by
    calc
      base (energy w) = joinedModalSuperposition (fun i => base (u i)) w :=
        map_joinedModalSuperposition base.toLinearMap u w
      _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
        congrArg (fun f => joinedModalSuperposition f w) (funext hmode)
      _ = rhs (load w) := (map_joinedModalSuperposition rhs.toLinearMap source w).symm
  let G : Src →L[ℝ] U := energy.extendOfNorm load
  have hGcore (w : Mode →₀ ℝ) : G (load w) = energy w :=
    LinearMap.extendOfNorm_eq hdense ⟨M, hnorm⟩ w
  refine ⟨G, LinearMap.opNorm_extendOfNorm_le hdense hM hnorm, fun f => ?_⟩
  refine hdense.induction_on (p := fun g => base (G g) = rhs g) f
    (isClosed_eq (base.continuous.comp G.continuous) rhs.continuous) ?_
  intro w
  rw [hGcore]
  exact hcore w

end RadialCompletion

private theorem eventually_compact_small_restrict
    {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E →L[ℝ] F) (hL : IsCompactOperator L)
    (test : E →L[ℝ] H) (embed : F →L[ℝ] H)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ U : Submodule ℝ E,
      IsCompactOperator (ε • L.comp U.subtypeL) ∧
      ‖embed‖ * ‖test.comp U.subtypeL‖ * ‖ε • L.comp U.subtypeL‖ < c₀ := by
  let J := ‖embed‖ * ‖test‖ * ‖L‖
  have hJ : 0 < J + 1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      zero_lt_one
  refine ⟨c₀ / (J + 1), div_pos hc₀ hJ, ?_⟩
  intro ε hε U
  have htest : ‖test.comp U.subtypeL‖ ≤ ‖test‖ :=
    (test.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le U))
  have hnorm : ‖ε • L.comp U.subtypeL‖ ≤ ε * ‖L‖ := by
    calc
      ‖ε • L.comp U.subtypeL‖ ≤ ‖ε‖ * ‖L.comp U.subtypeL‖ :=
        ContinuousLinearMap.opNorm_smul_le ε (L.comp U.subtypeL)
      _ = ε * ‖L.comp U.subtypeL‖ := by rw [Real.norm_eq_abs, abs_of_pos hε.1]
      _ ≤ ε * ‖L‖ :=
        mul_le_mul_of_nonneg_left ((L.opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le U))) hε.1.le
  refine ⟨(hL.comp_clm U.subtypeL).smul ε, ?_⟩
  calc
    ‖embed‖ * ‖test.comp U.subtypeL‖ * ‖ε • L.comp U.subtypeL‖ ≤
        ‖embed‖ * ‖test.comp U.subtypeL‖ * (ε * ‖L‖) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg embed.opNorm_nonneg
        (test.comp U.subtypeL).opNorm_nonneg)
    _ ≤ ‖embed‖ * ‖test‖ * (ε * ‖L‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htest embed.opNorm_nonneg)
        (mul_nonneg hε.1.le L.opNorm_nonneg)
    _ = ε * J := by
      dsimp only [J]
      ring
    _ ≤ ε * (J + 1) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hε.1.le
    _ < c₀ := (lt_div_iff₀ hJ).mp hε.2

section KernelCorrection

variable {R a b S : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb ρx

/-- Restrict the native ball and shell kernel operators to the compatible
space and scale the assembled source by the parameter. -/
noncomputable def joinedSeedKernelCorrection
    (hR : 0 < R) (hab : a < b) (ε : ℝ) (Ω : ℝ × ℝ)
    (kb : C(BallForcingDomain R, Energy →L[ℝ] ℝ))
    (kx : C(ShellForcingDomain a b, Energy →L[ℝ] ℝ)) :
    joinedCompatibleSpace ε Ω S hR hab →L[ℝ] Src :=
  ε • ((joinedContinuousSourceMap (S := S) ρb ρx).comp
    ((joinedKernelOperator kb).prod (joinedKernelOperator kx))).comp
      (joinedCompatibleSpace ε Ω S hR hab).subtypeL

/-- Section 5.6. Fixed continuous native kernels with parameter amplitude give a compact correction
and satisfy the strict source-pairing budget throughout a positive parameter interval. -/
theorem joinedSeedKernelCorrection_eventually_compact_small
    (hR : 0 < R) (hab : a < b)
    (kb : C(BallForcingDomain R, Energy →L[ℝ] ℝ))
    (kx : C(ShellForcingDomain a b, Energy →L[ℝ] ℝ))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : Energy →L[ℝ] H) (embed : Src →L[ℝ] H)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let U := joinedCompatibleSpace ε Ω S hR hab
      let K : U →L[ℝ] Src :=
        joinedSeedKernelCorrection (ρb := ρb) (ρx := ρx) hR hab ε Ω kb kx
      IsCompactOperator K ∧ ‖embed‖ * ‖test.comp U.subtypeL‖ * ‖K‖ < c₀ := by
  let L : Energy →L[ℝ] Src := (joinedContinuousSourceMap (S := S) ρb ρx).comp
    ((joinedKernelOperator kb).prod (joinedKernelOperator kx))
  have hL : IsCompactOperator L :=
    isCompactOperator_joinedContinuousKernelSource ρb ρx kb kx
  obtain ⟨ε₀, hε₀, hsmall⟩ := eventually_compact_small_restrict L hL test embed hc₀
  exact ⟨ε₀, hε₀, fun ε hε => hsmall ε hε (joinedCompatibleSpace ε Ω S hR hab)⟩

end KernelCorrection

/-- Section 5.6. For a smooth mode with zero shell field, the compatible diagonal consists solely of
the ball bulk. -/
theorem joinedCompatibleEnergyForm_self_of_shellValue_zero
    {R a b S ε α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hc : c.eps = ε)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    (q : JoinedSmoothJetMode R a b) (hz : q.shellValue = 0) :
    let z : joinedCompatibleSpace ε Ω S hR hab :=
      ⟨q.jet ε Ω S hR hab, q.jet_mem_joinedCompatibleSpace hR hab⟩
    joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq z z =
      (S ^ 2 / Real.sinh R ^ 2) * q.joinedBallBulk q ε Ω S α v := by
  intro z
  have hr : q.shellRadial = 0 := by
    rw [JoinedSmoothJetMode.shellRadial, hz, derivWithin_zero]
  have hs : q.joinedShellBulk q ε Ω S c = 0 := by
    simp only [JoinedSmoothJetMode.joinedShellBulk, JoinedSmoothJetMode.radialSlice,
      JoinedSmoothJetMode.valueSlice, JoinedSmoothJetMode.gradientSlice,
      hz, hr, Pi.zero_apply, map_zero, inner_zero_left, mul_zero,
      intervalIntegral.integral_zero, add_zero]
  have hi : q.joinedSeamInterface q ε Ω S α (v R) = 0 := by
    simp only [JoinedSmoothJetMode.joinedSeamInterface, JoinedSmoothJetMode.valueSlice,
      hz, Pi.zero_apply, map_zero, inner_zero_right, mul_zero, sub_zero]
  change joinedFullDomainEnergyForm α v c hv hden hP hb hq
    (q.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = _
  simpa only [hs, hi, mul_zero, add_zero] using
    joinedFullDomainEnergyForm_jet_eq_core (ε := ε) (Ω := Ω) (S := S)
      q q hR hab α v c hv hden hP hb hq hε.ne' hc

end NLW

module

public import NLW.Radial.BasicBCloseConnectBase
public import NLW.Radial.BasicBCloseConnectInjective

import NLW.Radial.OuterCoefficientExtension
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.BasicBCloseConnectBase
import all NLW.Radial.BasicBCloseConnectReflect
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedFullDomainLoads
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedPhysicalCoreLinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The base equation of the seed has only the zero solution

Section 5.4, (5.40) at the base background, and Section 5.6. The reflection that transposes the base
form exists for the actual coefficients. The reflected shoots solve the transposed equation for a
dense set of sources. Hence a solution of the homogeneous equation has zero values, and then it is
zero. The basic estimate for every weak solution follows.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

section Weight

variable {R a b α : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}

private theorem primitive_odd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ho : Function.Odd f) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, f t) ∧
      Function.Even (fun x => ∫ t in (0 : ℝ)..x, f t) ∧
      ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := by
  have hd (x : ℝ) : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
    (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩, fun x => ?_, hd⟩
  · rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, f t) = f from funext fun x => (hd x).deriv]
    exact hf
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
    simp only [ho _, intervalIntegral.integral_neg, neg_zero] at h
    change (∫ t in (0 : ℝ)..(-x), f t) = ∫ t in (0 : ℝ)..x, f t
    rw [intervalIntegral.integral_symm, ← h, neg_neg]

/-- Section 5.6. The weights of the transposing reflection exist for a smooth odd slope and smooth
nonvanishing shell coefficient. -/
theorem nonempty_joinedReflectWeight (hab : a < b) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x, 1 - v x ^ 2 ≠ 0) (hA : ∀ x, radialA α (v x) ≠ 0)
    (hP : ContDiffOn ℝ ∞ c.P (Icc a b)) (hP₀ : ∀ x ∈ Icc a b, c.P x ≠ 0) :
    Nonempty (JoinedReflectWeight R a b α v c) := by
  have hAs : ContDiff ℝ ∞ fun x => radialA α (v x) := by
    unfold radialA
    exact (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) hden
  have hv' : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hve (x : ℝ) : deriv v (-x) = deriv v x := by
    have h := deriv_comp_neg (f := v) x
    rw [show (fun x => v (-x)) = fun x => -v x from funext ho, deriv.fun_neg] at h
    linarith only [h]
  have hAe (x : ℝ) : radialA α (-v x) = radialA α (v x) := by
    simp only [radialA, neg_sq]
  let f := fun x => -2 * (1 + 2 * α) * v x / radialA α (v x)
  let g := fun x => -joinedBallGreenDrift α v x / radialA α (v x)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul hv).div hAs hA
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.div (ContDiff.neg ?_) hAs hA
    unfold joinedBallGreenDrift
    exact ((contDiff_const.mul hv).div (contDiff_const.sub (hv.pow 2)) hden).mul
      (contDiff_const.sub (hAs.mul hv'))
  have hfo : Function.Odd f := fun x => by
    simp only [f, ho x, hAe]
    ring
  have hgo : Function.Odd g := fun x => by
    simp only [g, joinedBallGreenDrift, hAe, hve, ho x, neg_sq]
    ring
  obtain ⟨hT, hTe, hTd⟩ := primitive_odd hf hfo
  obtain ⟨hB, hBe, hBd⟩ := primitive_odd hg hgo
  set T := fun x => ∫ t in (0 : ℝ)..x, f t
  set B := fun x => ∫ t in (0 : ℝ)..x, g t
  have hPi : ContDiffOn ℝ ∞ (fun x => (c.P x)⁻¹) (Icc a b) := hP.inv hP₀
  let p := IccExtend hab.le (fun y : Icc a b => (c.P y)⁻¹)
  have hpc : Continuous p := (continuousOn_iff_continuous_domRestrict.mp hPi.continuousOn).Icc_extend'
  have hpe {x : ℝ} (hx : x ∈ Icc a b) : p x = (c.P x)⁻¹ := IccExtend_of_mem hab.le _ hx
  let J := fun x => ∫ t in b..x, p t
  have hJd (x : ℝ) : HasDerivAt J (p x) x := (hpc.integral_hasStrictDerivAt b x).hasDerivAt
  have hJb : J b = 0 := intervalIntegral.integral_same
  have hJ : ContDiffOn ℝ ∞ J (Icc a b) := by
    refine (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
      ⟨fun x _ => (hJd x).differentiableAt.differentiableWithinAt, hPi.congr fun x hx => ?_⟩
    rw [(hJd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx), hpe hx]
  refine ⟨{
    ballAmp := fun x => Real.exp (B x)
    ballTime := T
    shellAmp := fun x => Real.exp (B R - c.eps * c.B * J x)
    shellTime := fun x => T R + c.k * c.eps * J x
    ballAmp_smooth := Real.contDiff_exp.comp hB
    ballTime_smooth := hT
    ballAmp_even := fun x => congrArg Real.exp (hBe x)
    ballTime_even := hTe
    ballAmp_pos := fun _ => Real.exp_pos _
    shellAmp_smooth := Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.sub (contDiffOn_const.mul hJ))
    shellTime_smooth := contDiffOn_const.add (contDiffOn_const.mul hJ)
    shellAmp_pos := fun _ => Real.exp_pos _
    seam_amp := by simp only [hJb, mul_zero, sub_zero]
    seam_time := by simp only [hJb, mul_zero, add_zero]
    ballAmp_deriv := fun x => ?_
    ballTime_deriv := fun x => ?_
    shellAmp_deriv := fun x hx => ?_
    shellTime_deriv := fun x hx => ?_ }⟩
  · rw [(hBd x).exp.deriv]
    have := hA x
    simp only [g]
    field_simp
  · rw [(hTd x).deriv]
    have := hA x
    simp only [f]
    field_simp
  · rw [(((hJd x).const_mul (c.eps * c.B)).const_sub (B R)).exp.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab x hx), hpe hx]
    have := hP₀ x hx
    field_simp
  · rw [(((hJd x).const_mul (c.k * c.eps)).const_add (T R)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab x hx), hpe hx]
    have := hP₀ x hx
    field_simp

end Weight

section Adjoint

variable {R a b α S : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}

private theorem reflectFactor_ne_zero {ν ρ t : ℝ} (hρ : 0 < ρ) : joinedReflectFactor ν ρ t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

/-- Section 5.6: if jets solve the transposed equation for a dense set of sources, then the
homogeneous equation has only the zero solution. -/
theorem joinedCompatible_kernel_of_adjoint {I : Type*} (hε : c.eps ≠ 0) (hS : S ≠ 0)
    (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    (adj : I → JoinedSmoothJetMode R a b) (source : I → JoinedL2Source R a b S 1 1)
    (hdense : DenseRange (joinedModalSuperposition source))
    (hread : ∀ i (q : JoinedSmoothJetMode R a b),
      joinedFullDomainEnergyForm α v c hv hden hP hb hq
          (q.jet c.eps Ω S hR hab) ((adj i).jet c.eps Ω S hR hab) =
        ⟪(seedModalPhysicalSourceEquiv R a b S).toContinuousLinearMap (source i),
          baseFamilyInverseTest c.eps hS (q.jet c.eps Ω S hR hab)⟫_ℝ)
    (z : joinedCompatibleSpace c.eps Ω S hR hab)
    (hz : joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq z = 0) : z = 0 := by
  let E := seedModalPhysicalSourceEquiv R a b S
  let test : JoinedPhysicalModalL2 R a b S →L[ℝ] _ := baseFamilyInverseTest c.eps hS
  let N : JoinedL2Source R a b S 1 1 →L[ℝ] ℝ :=
    (innerSL ℝ (test z.val)).comp E.toContinuousLinearMap
  have hi (i : I) : N (source i) = 0 := by
    let L : JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
      (joinedFullDomainEnergyForm α v c hv hden hP hb hq).flip ((adj i).jet c.eps Ω S hR hab) -
        (innerSL ℝ (E.toContinuousLinearMap (source i))).comp test
    have hL : L z.val = 0 :=
      joinedCompatibleSpace_le_ker hR hab L (fun q => sub_eq_zero.mpr (hread i q)) z.property
    have h₀ : joinedFullDomainEnergyForm α v c hv hden hP hb hq z.val
        ((adj i).jet c.eps Ω S hR hab) = 0 :=
      congrArg (fun F => F ⟨_, (adj i).jet_mem_joinedCompatibleSpace hR hab⟩) hz
    have h₁ := sub_eq_zero.mp hL
    change _ = ⟪E.toContinuousLinearMap (source i), test z.val⟫_ℝ at h₁
    change ⟪test z.val, E.toContinuousLinearMap (source i)⟫_ℝ = 0
    rw [real_inner_comm, ← h₁]
    exact h₀
  have hN (f : JoinedL2Source R a b S 1 1) : N f = 0 := by
    refine hdense.induction_on (p := fun f => N f = 0) f
      (isClosed_eq N.continuous continuous_const) fun w => ?_
    change N (∑ i ∈ w.support, w i • source i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hi, smul_zero]
  have htest : test z.val = 0 := by
    have h := hN (E.symm (test z.val))
    change ⟪test z.val, E (E.symm (test z.val))⟫_ℝ = 0 at h
    rw [E.apply_symm_apply] at h
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h
  exact Subtype.ext (joinedCompatible_eq_zero_of_test_eq_zero hε hS hR hab hv hden hP hb hq
    z.property htest (congrArg (fun F => F z) hz))

/-- Section 5.4, (5.40) at order zero, and Section 5.6: the conclusions that the base family needs,
with loss `ε ^ 51`. Every weak solution satisfies the basic estimate. There is a bounded solution
operator with the same loss, it gives the only solution, and the form has trivial kernel in each
angular degree. -/
structure JoinedBaseInverse {R a b S : ℝ} (α η : ℝ) (Ω : ℝ × ℝ) (v : ℝ → ℝ)
    (c : OuterCoefficients) (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : JoinedPhysicalModalL2 R a b S →L[ℝ] H) (embed : JoinedL2Source R a b S 1 1 →L[ℝ] H)
    (ε M : ℝ) : Prop where
  basic_estimate : ∀ f u, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq u = joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S)
        hR hab (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed f →
    ε ^ 51 * ‖u‖ ≤ M * ‖f‖
  exists_inverse : ∃ G : JoinedL2Source R a b S 1 1 →L[ℝ] joinedCompatibleSpace η Ω S hR hab,
    ε ^ 51 * ‖G‖ ≤ M ∧
    (∀ f, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
      (G f) = joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab
        (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed f) ∧
    (∀ f u, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
      u = joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab
        (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed f → G f = u) ∧
    ∀ l (z : joinedCompatibleSpace η Ω S hR hab),
      z.val ∈ joinedCompatibleDegreeSpace η Ω S hR hab l →
      joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq z = 0 →
        z = 0

/-- Section 5.6: bounded solvability and a trivial kernel give the basic estimate and the unique
inverse. -/
theorem JoinedBaseSolvable.inverse {η : ℝ} {hR : 0 < R} {hab : a < b}
    {hv : ContDiff ℝ 1 v} {hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0}
    {hP : ContinuousOn c.P (Icc a b)} {hb : ContinuousOn c.b (Icc a b)}
    {hq : ContinuousOn c.q (Icc a b)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {test : JoinedPhysicalModalL2 R a b S →L[ℝ] H} {embed : JoinedL2Source R a b S 1 1 →L[ℝ] H}
    {ε M : ℝ} (h : JoinedBaseSolvable α η Ω v c hR hab hv hden hP hb hq test embed ε M)
    (hker : ∀ z, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq z = 0 → z = 0) :
    JoinedBaseInverse α η Ω v c hR hab hv hden hP hb hq test embed ε M := by
  obtain ⟨G, hG, hGe, -⟩ := h.exists_inverse
  refine ⟨h.weak_bound hker, G, hG, hGe, fun f u hu => ?_, fun _ z _ hz => hker z hz⟩
  refine (sub_eq_zero.mp (hker (u - G f) ?_)).symm
  rw [ContinuousLinearMap.map_sub, hu]
  exact sub_eq_zero.mpr (hGe f).symm

end Adjoint

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ε ℓ α a₀ Cρ rc R a : ℝ} {v ξ q : ℝ → ℝ}

private theorem actualClock_shoot (Ω : ℝ × ℝ) (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hα₁ : α < 1) (hK : 1 ≤ radialCut ε) (hslope : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hR : 0 < R)
    {m : ℤ × ℤ} {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y) {h g : ℝ → ℂ}
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    a < c.xc → (∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
      ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x) →
    ContDiffOn ℝ ∞ g (Icc a c.xc) →
    Nonempty (PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c m Ω l Y h g) := by
  intro c S ha hcoeff hg
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  have hseam : ξ rc = R := H.seam.trans hRe.symm
  have hκ : α * (ε ^ 2 * ℓ) * radialCut ε < 1 := by
    have h2 := mul_radial_kappa_eq_exp hα.ne' hL₀.ne' (ξ := R)
    rw [hRe, radialKappa_radialXi hα hL₀ (zero_lt_one.trans_le hK), ← hRe] at h2
    rw [h2]
    exact Real.exp_lt_one_iff.mpr (by linarith only [hR])
  have hξpos (r : ℝ) (hr : 0 < r) : 0 < ξ r := by
    rw [← H.zero]
    exact H.strictMono hr
  have hlin (k : ℝ) (b : ℝ) : HasDerivWithinAt (fun x => b + (x - R) * k) k (Icc (-R) R) R := by
    simpa only [one_mul, id_eq] using
      ((((hasDerivAt_id R).sub_const R).mul_const k).const_add b).hasDerivWithinAt
  subst hseam
  obtain ⟨f, -⟩ := exists_physical_joined_dirichlet_mode m Ω hY hε hℓ hα hα₁ hκ
    (le_trans (by norm_num) hK) H.unit_radius_pos hRe (rc := rc) (T := rc + 1) (L := ξ rc + 1)
    (ξ := ξ) (d := fun x => 1 + (x - ξ rc) *
      (radialConjugationLogRate α (ξ rc) / radialA α (v (ξ rc))))
    (H := fun x => 0 + (x - ξ rc) *
      (radialConjugationShiftRate α (v (ξ rc)) / radialA α (v (ξ rc))))
    ⟨H.time_pos, lt_add_one _⟩ (by linarith only [hR]) hslope.smooth hslope.odd hslope.bounds
    (H.smooth.of_le (by simp)) H.zero (fun r hr => hξpos r hr.1)
    (fun r hr => by
      have h₁ : 0 ≤ ξ r := H.zero ▸ H.strictMono.monotone hr.1
      have h₂ : ξ r ≤ ξ rc := H.strictMono.monotone hr.2
      exact ⟨by linarith only [h₁, hR], by linarith only [h₂]⟩)
    (fun y _ => (H.coefficient y).1.ne') (fun y _ => (H.coefficient y).2.1.ne')
    (fun r _ => (H.coefficient (ξ r)).1.ne') (fun r _ => H.hasDerivAt r)
    (fun r hr => hslope.ode _ (hξpos r hr.1)) ha hcoeff hh he hg (by simp) (by simp)
    (hlin _ _) (hlin _ _) (O := ∅) (outer := ∅) (empty_subset _) (mapsTo_empty _ _)
    (mapsTo_empty _ _) (eqOn_empty _ _)
  exact ⟨f⟩

/- The transposed equation: the reflected shoot with the conjugated source has
the same loads as the original shoot. -/
private theorem actualClock_adjoint (Ω : ℝ × ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ)
    (hα : 0 < α) (hα₁ : α < 1) (hslope : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hR : 0 < R)
    {m : ℤ × ℤ} {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y) {h g h₁ g₁ : ℝ → ℂ}
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hh₁ : ContDiffOn ℝ ∞ h₁ (Icc (-R) R)) (he₁ : Function.Even h₁) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    ∀ (ha : a < c.xc) (_hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧
        ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x)
      (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
      (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
      (hq : ContinuousOn c.q (Icc a c.xc))
      (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0) (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
      (W : JoinedReflectWeight R a c.xc α v c)
      (f : PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c m Ω l Y h g)
      (f₁ : PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c m Ω l Y h₁ g₁)
      (_hhw : ∀ x, W.ballFactor (matchedBallFrequency m Ω ε) x * h₁ x = conj (h x))
      (_hgw : ∀ x, W.shellFactor (matchedBallFrequency m Ω ε) x * g₁ x = conj (g x))
      (r : JoinedSmoothJetMode R a c.xc),
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq (r.jet c.eps Ω S hR ha)
          ((W.reflect Ω (f₁.toJoinedSmoothJetMode hR hY hslope.smooth hslope.odd hden hA
            hh₁ he₁)).jet c.eps Ω S hR ha) =
        joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
          ((f.toJoinedSmoothJetMode hR hY hslope.smooth hslope.odd hden hA hh he).jet
            c.eps Ω S hR ha) (r.jet c.eps Ω S hR ha) := by
  intro c S ha hcoeff hv₁ hden₀ hP hb hq hden hA W f f₁ hhw hgw r
  have hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr H.unit_radius_pos).ne' hε.1.ne'
  have hc : c.eps ≠ 0 := hε.1.ne'
  have hode (r : ℝ) (hr : r ∈ Ioo 0 (rc + 1)) : radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r) :=
    hslope.ode _ (by rw [← H.zero]; exact H.strictMono hr.1)
  set u := f.toJoinedSmoothJetMode hR hY hslope.smooth hslope.odd hden hA hh he with hu
  set u₁ := f₁.toJoinedSmoothJetMode hR hY hslope.smooth hslope.odd hden hA hh₁ he₁ with hu₁
  rw [W.energyForm_reflect_comm hc hS r u₁ hR ha hv₁ hden₀ hP hb hq]
  have k₁ := f₁.seedJoinedPhysical_form_eq_neg_loads hε hℓ hα hα₁ hR hRe H.unit_radius_pos hY
    hslope.smooth hslope.odd hslope.bounds hh₁ he₁ (rc := rc) (T := rc + 1)
    ⟨H.time_pos, lt_add_one _⟩ H.smooth.continuous H.zero (H.seam.trans hRe.symm) hode ha hcoeff
    (W.reflect Ω r)
  have k := f.seedJoinedPhysical_form_eq_neg_loads hε hℓ hα hα₁ hR hRe H.unit_radius_pos hY
    hslope.smooth hslope.odd hslope.bounds hh he (rc := rc) (T := rc + 1)
    ⟨H.time_pos, lt_add_one _⟩ H.smooth.continuous H.zero (H.seam.trans hRe.symm) hode ha hcoeff r
  refine Eq.trans k₁ (Eq.trans ?_ k.symm)
  have hball (x : ℝ) : ⟪u₁.shellSlice S ((radialA α (v x) : ℂ) * (x : ℂ) ^ l * h₁ x),
        (W.reflect Ω r).shellSlice S ((W.reflect Ω r).ballValue x)⟫_ℝ =
      ⟪u.shellSlice S ((radialA α (v x) : ℂ) * (x : ℂ) ^ l * h x),
        r.shellSlice S (r.ballValue x)⟫_ℝ := by
    have hs := u₁.shellSlice_reflect (S := S) (Ω := Ω) hc r (W.ballAmp x) (W.ballTime x)
      ((radialA α (v x) : ℂ) * (x : ℂ) ^ l * h₁ x) (r.ballValue x)
    have hw : conj (W.ballFactor (matchedBallFrequency m Ω ε) x *
        ((radialA α (v x) : ℂ) * (x : ℂ) ^ l * h₁ x)) =
          (radialA α (v x) : ℂ) * (x : ℂ) ^ l * h x := by
      rw [mul_left_comm, hhw]
      simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    rw [W.reflect_ballValue r]
    refine hs.symm.trans ?_
    exact congrArg (fun y => ⟪u.shellSlice S y, r.shellSlice S (r.ballValue x)⟫_ℝ) hw
  have hshell (x : ℝ) : ⟪u₁.shellSlice S (g₁ x), (W.reflect Ω r).valueSlice S x⟫_ℝ =
      ⟪u.shellSlice S (g x), r.valueSlice S x⟫_ℝ := by
    have hs := u₁.shellSlice_reflect (S := S) (Ω := Ω) hc r (W.shellAmp x) (W.shellTime x)
      (g₁ x) (r.shellValue x)
    have hw : conj (W.shellFactor (matchedBallFrequency m Ω ε) x * g₁ x) = g x := by
      rw [hgw, Complex.conj_conj]
    refine Eq.trans ?_ (hs.symm.trans ?_)
    · rfl
    · exact congrArg (fun y => ⟪u.shellSlice S y, r.shellSlice S (r.shellValue x)⟫_ℝ) hw
  congr 1
  · congr 2
    exact intervalIntegral.integral_congr fun x _ => congrArg (Real.sinh x ^ 2 * ·) (hball x)
  · congr 1
    exact intervalIntegral.integral_congr fun x _ => hshell x

private theorem conjSource_smooth {s : Set ℝ} {ρ t : ℝ → ℝ} {h : ℝ → ℂ} (μ : ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ s) (ht : ContDiffOn ℝ ∞ t s) (hh : ContDiffOn ℝ ∞ h s)
    (hpos : ∀ x, 0 < ρ x) :
    ContDiffOn ℝ ∞ (fun x => (joinedReflectFactor μ (ρ x) (t x))⁻¹ * conj (h x)) s :=
  ((JoinedReflectWeight.contDiffOn_factor hρ ht μ).inv
    fun x _ => reflectFactor_ne_zero (hpos x)).mul (JoinedReflectWeight.contDiffOn_conj hh)

/-- Section 5.6: for the actual seed and small `ε`, the homogeneous base equation has only the zero
solution among all compatible weak solutions. -/
theorem eventually_actualBase_kernel_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc)) (z : joinedCompatibleSpace c.eps Ω S hR ha),
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S) hR ha α v c hv₁ hden₀ hP hb hq z =
        0 → z = 0 := by
  obtain ⟨Cρ, -, hclock⟩ := exists_eventually_isActualRadialClock
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hclock hℓ, eventually_radialOuterCoefficients hℓ] with ε hε hε₁ hclockε houter
  have hε : 0 < ε := hε
  intro α hα hαs hround v hslope c S R a hRe hae Ω hR ha hv₁ hden₀ hP hb hq
  classical
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁.2.le
    linarith only [hαs, h5]
  have hα₁ : α < 1 := by linarith only [hαhalf]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨ξ, q, rc, H⟩ := hclockε α hα hαs hround v hslope
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
    houter α hα hαhalf hround (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround)
      v hslope.smooth hslope.equation hslope.compare
  have hK : 1 ≤ radialCut ε := hK
  have hv := hslope.smooth
  have ho := hslope.odd
  have hden (y : ℝ) : 1 - v y ^ 2 ≠ 0 := (H.coefficient y).1.ne'
  have hA (y : ℝ) : radialA α (v y) ≠ 0 := (H.coefficient y).2.1.ne'
  have hcoeff' (x : ℝ) (hx : x ∈ Icc a c.xc) : ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
      ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x := by
    have h := hcoeff x (hae ▸ hx)
    exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le (by positivity) h.2.2.2.1,
      le_trans (by norm_num) h.2.2.2.2.2.2.1⟩
  have hcoeff₀ (x : ℝ) (hx : x ∈ Icc a c.xc) : ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
      ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x :=
    ⟨(hcoeff' x hx).1, (hcoeff' x hx).2.1, (hcoeff' x hx).2.2.1, (hcoeff' x hx).2.2.2.1⟩
  have hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr H.unit_radius_pos).ne' hε.ne'
  obtain ⟨W⟩ := nonempty_joinedReflectWeight (R := R) (α := α) (c := c) ha hv ho hden hA
    (fun x hx => (hcoeff' x hx).1.contDiffWithinAt) (fun x hx => (hcoeff' x hx).2.2.2.1.ne')
  let μ (i : JoinedSeparatedModeIndex R a c.xc) := matchedBallFrequency i.frequency Ω ε
  let h₁ (i : JoinedSeparatedModeIndex R a c.xc) (x : ℝ) : ℂ :=
    (W.ballFactor (μ i) x)⁻¹ * conj (i.ball x)
  let g₁ (i : JoinedSeparatedModeIndex R a c.xc) (x : ℝ) : ℂ :=
    (W.shellFactor (μ i) x)⁻¹ * conj (i.shell x)
  have hh₁ (i : JoinedSeparatedModeIndex R a c.xc) : ContDiffOn ℝ ∞ (h₁ i) (Icc (-R) R) :=
    conjSource_smooth (μ i) W.ballAmp_smooth.contDiffOn W.ballTime_smooth.contDiffOn
      i.ball_smooth_even.1 W.ballAmp_pos
  have he₁ (i : JoinedSeparatedModeIndex R a c.xc) : Function.Even (h₁ i) := fun x => by
    simp only [h₁, JoinedReflectWeight.ballFactor]
    rw [W.ballAmp_even x, W.ballTime_even x, i.ball_smooth_even.2 x]
  have hshell (i : JoinedSeparatedModeIndex R a c.xc) : ContDiffOn ℝ ∞ i.shell (Icc a c.xc) := by
    rcases i with ⟨p, j | j⟩
    · exact contDiffOn_const
    · exact contDiffOn_const.mul j.val.smooth_radial.contDiffOn
  have hg₁ (i : JoinedSeparatedModeIndex R a c.xc) : ContDiffOn ℝ ∞ (g₁ i) (Icc a c.xc) :=
    conjSource_smooth (μ i) W.shellAmp_smooth W.shellTime_smooth (hshell i) W.shellAmp_pos
  obtain ⟨shoot⟩ := actualClock_shoots Ω hε hℓ hα hα₁ hK hslope H hRe hR ha hcoeff'
  let adj (i : JoinedSeparatedModeIndex R a c.xc) :=
    (actualClock_shoot Ω hε hℓ hα hα₁ hK hslope H hRe hR (m := i.frequency) i.isSolidHarmonic
      (hh₁ i) (he₁ i) ha hcoeff' (hg₁ i)).some
  have hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R) :=
    (contDiffOn_ballForcing_radialA (α := α) hv (R := R) (fun y _ => hden y)).continuousOn
  have hh₀ (i : JoinedSeparatedModeIndex R a c.xc) : ContinuousOn i.ball (Icc 0 R) :=
    i.ball_smooth_even.1.continuousOn.mono
      (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  refine joinedCompatible_kernel_of_adjoint hε.ne' hS hR ha hv₁ hden₀ hP hb hq
    (fun i => W.reflect Ω ((adj i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho
      (fun y _ => hden y) (fun y _ => hA y) (hh₁ i) (he₁ i)))
    (joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous) hA₀ hh₀
      (fun i => i.shell_continuous.continuousOn))
    (denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv (fun y _ => hden y)
      (fun x _ => hA x)) fun i r => ?_
  refine (actualClock_adjoint Ω ⟨hε, hε₁.2⟩ hℓ hα hα₁ hslope H hRe hR i.isSolidHarmonic
    i.ball_smooth_even.1 i.ball_smooth_even.2 (hh₁ i) (he₁ i) ha hcoeff₀ hv₁ hden₀ hP hb hq
    (fun y _ => hden y) (fun y _ => hA y) W (shoot i) (adj i)
    (fun x => mul_inv_cancel_left₀ (reflectFactor_ne_zero (W.ballAmp_pos x)) _)
    (fun x => mul_inv_cancel_left₀ (reflectFactor_ne_zero (W.shellAmp_pos x)) _) r).trans ?_
  exact (shoot i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree) (Y := harmonic)
    (h := ball) (g := shell) ⟨hε, hε₁.2⟩ hℓ hα hα₁ hR hRe H.unit_radius_pos i.isSolidHarmonic
    (fun j => j.isSolidHarmonic.contDiff.continuous) hv ho hslope.bounds i.ball_smooth_even.1
    i.ball_smooth_even.2 (rc := rc) (T := rc + 1) ⟨H.time_pos, lt_add_one _⟩ H.smooth.continuous
    H.zero (H.seam.trans hRe.symm)
    (fun r hr => hslope.ode _ (by rw [← H.zero]; exact H.strictMono hr.1)) ha hcoeff₀
    (fun j => (hA₀.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh₀ j))
    (fun j => j.shell_continuous.continuousOn) r

/-- Section 5.6: the trivial kernel of the base equation, for every odd `p` within one of the
exponent parameter. -/
theorem eventually_baseFamily_kernel_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ v : ℝ → ℝ,
      let α : ℝ := 2 / ((p : ℝ) - 1)
      IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc)) (z : joinedCompatibleSpace c.eps Ω S hR ha),
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S) hR ha α v c hv₁ hden₀ hP hb hq z =
        0 → z = 0 := by
  filter_upwards [eventually_actualBase_kernel_eq_zero hℓ,
    eventually_two_div_sub_one_pos hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5] with ε hker hrad hsmall p hp hpε v
  exact hker _ (hrad p hpε) (hsmall p hp hpε) (abs_one_div_sub_scale_le_half hpε) v

/-- Section 5.4, (5.40) at order zero, and Section 5.6, for the base equation of the actual seed.
There is a constant `M`, depending only on `ℓ`, such that for all small `ε`, every odd `p` within
one of the exponent parameter and all phase frequencies, every compatible weak solution satisfies `ε
^ 51 * ‖u‖ ≤ M * ‖f‖`, and there is a bounded solution operator with the same loss, which gives the
only solution. -/
theorem exists_eventually_baseFamily_basicEstimate {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ v : ℝ → ℝ,
      let α : ℝ := 2 / ((p : ℝ) - 1)
      IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hS : S ≠ 0) (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc)),
      JoinedBaseInverse α c.eps Ω v c hR ha hv₁ hden₀ hP hb hq (baseFamilyInverseTest c.eps hS)
        (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap ε M := by
  obtain ⟨M, hM, hsolve⟩ := exists_eventually_baseFamily_inverse hℓ
  refine ⟨M, hM, ?_⟩
  exact (hsolve.and (eventually_baseFamily_kernel_eq_zero hℓ)).mono
    fun ε h p hp hpε v hslope R a hRe hae Ω hS hR ha hv₁ hden₀ hP hb hq =>
      (h.1 p hp hpε v hslope hRe hae hS hR ha hv₁ hden₀ hP hb hq).inverse
        (h.2 p hp hpε v hslope hRe hae hR ha hv₁ hden₀ hP hb hq)

end PhysicalSolve

end NLW

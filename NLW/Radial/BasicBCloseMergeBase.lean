module

public import NLW.Acoustic.BaseFamilyInverseSolve
public import NLW.Acoustic.GraphTrialSeedInverseInputs
public import NLW.Radial.BasicBCloseMergeWeak

import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The basic estimate for weak solutions of the base equation of the seed

Section 5.6. The radial shoots of the actual seed are smooth and their sources are dense. The basic
estimate for finite sums of smooth jets therefore bounds every weak solution of the base equation,
provided the base form has trivial kernel in each angular degree. The conclusion is the hypothesis
`hbasic` of `exists_baseFamilyInverse_of_basicEstimate`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem basicBCloseMergeBase_map_superposition
    {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u : ι → E) (w : ι →₀ ℝ) :
    L (joinedModalSuperposition u w) = joinedModalSuperposition (fun i => L (u i)) w := by
  change L (∑ i ∈ w.support, w i • u i) = ∑ i ∈ w.support, w i • L (u i)
  simp only [map_sum, LinearMap.map_smul]

private theorem basicBCloseMergeBase_mem_span
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] {W : Submodule ℝ E} (u : ι → E)
    (hu : ∀ i, u i ∈ W) (w : ι →₀ ℝ) : joinedModalSuperposition u w ∈ W := by
  change ∑ i ∈ w.support, w i • u i ∈ W
  exact W.sum_mem fun i _ => W.smul_mem _ (hu i)

/-- Section 5.6. A family of solutions `e i` in a closed subspace `V`, taken from a class `jet` of
smooth fields, whose sources have dense finite sums. If finite sums of the class that solve the
equation satisfy the conclusion of the basic estimate and the homogeneous equation has only the zero
solution, then every weak solution satisfies the estimate with the loss `ε ^ (n + 27)`. -/
theorem weak_basicEstimate_of_modes {ι Q E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) (jet : Q → E)
    (base : V →L[ℝ] V →L[ℝ] ℝ) (rhs : WithLp 1 (F₁ × F₂) →L[ℝ] V →L[ℝ] ℝ)
    (e : ι → V) (source : ι → WithLp 1 (F₁ × F₂)) (hjet : ∀ i, (e i : E) ∈ range jet)
    (hmode : ∀ i, base (e i) = rhs (source i))
    (hdense : DenseRange (joinedModalSuperposition source))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (n : ℕ) {Cr Ck Cball k Cb : ℝ} (hCr : 0 < Cr)
    (hk : 0 ≤ k) (hkC : k ≤ Ck) (hCball : 0 ≤ Cball) (hCb₀ : 0 ≤ Cb)
    (hCb : Cb ≤ Cball * ε ^ (-817 / 32 : ℝ))
    (hsmooth : ∀ (f : WithLp 1 (F₁ × F₂)) (u : V), (u : E) ∈ Submodule.span ℝ (range jet) →
      base u = rhs f →
      ∃ E₀ Sb : ℝ, ε * (‖(u : E)‖ / (Cr / ε ^ n)) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖f.snd‖ + Cb * Sb) / (1 / 32))
    (hker : ∀ z, base z = 0 → z = 0) (f : WithLp 1 (F₁ × F₂)) (u : V) (hu : base u = rhs f) :
    ε ^ (n + 27) * ‖u‖ ≤ 32 * Cr * (Ck + Cball) * ‖f‖ := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hpow : 0 < ε ^ (n + 27) := pow_pos hε.1 _
  have hcore (w : ι →₀ ℝ) :
      base (joinedModalSuperposition e w) = rhs (joinedModalSuperposition source w) := by
    calc
      _ = joinedModalSuperposition (fun i => base (e i)) w :=
        basicBCloseMergeBase_map_superposition base.toLinearMap e w
      _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
        congrArg (fun g => joinedModalSuperposition g w) (funext hmode)
      _ = _ := (basicBCloseMergeBase_map_superposition rhs.toLinearMap source w).symm
  have hspan (w : ι →₀ ℝ) :
      (joinedModalSuperposition e w : E) ∈ Submodule.span ℝ (range jet) := by
    have hcoe : (joinedModalSuperposition e w : E) =
        joinedModalSuperposition (fun i => (e i : E)) w :=
      basicBCloseMergeBase_map_superposition V.subtype e w
    rw [hcoe]
    exact basicBCloseMergeBase_mem_span _ (fun i => Submodule.subset_span (hjet i)) w
  have hbound (w : ι →₀ ℝ) : ‖joinedModalSuperposition e w‖ ≤
      32 * Cr * (Ck + Cball) / ε ^ (n + 27) * ‖joinedModalSuperposition source w‖ := by
    obtain ⟨E₀, Sb, hE, hSb, hB⟩ := hsmooth _ _ (hspan w) (hcore w)
    have h := pow_mul_norm_le_of_basicB_conclusion n hε (norm_nonneg _) hCr hk hkC
      hCball hCb₀ hCb (WithLp.norm_snd_le (x := joinedModalSuperposition source w))
      (hSb.trans (WithLp.norm_fst_le (x := joinedModalSuperposition source w)))
      (norm_nonneg _) hE hB
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow, mul_comm]
    exact h
  have h := weak_bound_of_smooth_core base rhs (joinedModalSuperposition source)
    (joinedModalSuperposition e) hdense hcore hbound hker f u hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow, mul_comm] at h
  exact h

/-- Section 5.6: `weak_basicEstimate_of_modes` on the compatible space, for a family of smooth jets
that solve the base equation against every smooth test (`hread`). The kernel is trivial if it is
trivial in each angular degree. -/
theorem joinedCompatible_basicEstimate_of_jets {I : Type*} {R a b S α η : ℝ} {Ω : ℝ × ℝ}
    {v : ℝ → ℝ} {c : OuterCoefficients} (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : JoinedPhysicalModalL2 R a b S →L[ℝ] H) (embed : JoinedL2Source R a b S 1 1 →L[ℝ] H)
    (mode : I → JoinedSmoothJetMode R a b) (source : I → JoinedL2Source R a b S 1 1)
    (hdense : DenseRange (joinedModalSuperposition source))
    (hread : ∀ i (q : JoinedSmoothJetMode R a b),
      joinedFullDomainEnergyForm α v c hv hden hP hb hq
          ((mode i).jet η Ω S hR hab) (q.jet η Ω S hR hab) =
        ⟪embed (source i), test (q.jet η Ω S hR hab)⟫_ℝ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (n : ℕ) {Cr Ck Cball k Cb : ℝ} (hCr : 0 < Cr)
    (hk : 0 ≤ k) (hkC : k ≤ Ck) (hCball : 0 ≤ Cball) (hCb₀ : 0 ≤ Cb)
    (hCb : Cb ≤ Cball * ε ^ (-817 / 32 : ℝ)) :
    let U := joinedCompatibleSpace η Ω S hR hab
    let base : U →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
    let rhs : JoinedL2Source R a b S 1 1 →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab (test.comp U.subtypeL) embed
    (∀ (f : JoinedL2Source R a b S 1 1) (u : U),
      u.val ∈ Submodule.span ℝ (Set.range fun q : JoinedSmoothJetMode R a b =>
        q.jet η Ω S hR hab) → base u = rhs f →
      ∃ E₀ Sb : ℝ, ε * (‖u.val‖ / (Cr / ε ^ n)) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖f.snd‖ + Cb * Sb) / (1 / 32)) →
    (∀ l (z : U), z.val ∈ joinedCompatibleDegreeSpace η Ω S hR hab l → base z = 0 → z = 0) →
    ∀ f u, base u = rhs f → ε ^ (n + 27) * ‖u‖ ≤ 32 * Cr * (Ck + Cball) * ‖f‖ := by
  intro U base rhs hsmooth hdeg f u hu
  let e (i : I) : U := ⟨(mode i).jet η Ω S hR hab, (mode i).jet_mem_joinedCompatibleSpace hR hab⟩
  have hmode (i : I) : base (e i) = rhs (source i) := by
    apply ContinuousLinearMap.ext
    intro z
    let Lz : JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
      joinedFullDomainEnergyForm α v c hv hden hP hb hq (e i : _) -
        (innerSL ℝ (embed (source i))).comp test
    have htest (q : JoinedSmoothJetMode R a b) : Lz (q.jet η Ω S hR hab) = 0 :=
      sub_eq_zero.mpr (hread i q)
    have hz : Lz (z : _) = 0 := joinedCompatibleSpace_le_ker hR hab Lz htest z.property
    exact sub_eq_zero.mp hz
  have hker (z : U) (hz : base z = 0) : z = 0 :=
    joinedCompatible_eq_zero_of_degree_kernel hR hab α v c hv hden hP hb hq hdeg hz
  exact weak_basicEstimate_of_modes (F₁ := Lp ℝ 2 (ballForcingMeasure R 1))
    (F₂ := Lp ℝ 2 (shellForcingMeasure a b S 1)) U (isClosed_joinedCompatibleSpace hR hab)
    (fun q : JoinedSmoothJetMode R a b => q.jet η Ω S hR hab) base rhs e source
    (fun i => Set.mem_range_self (mode i)) hmode hdense hε n hCr hk hkC hCball
    hCb₀ hCb hsmooth hker f u hu

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ℓ a : ℝ} {Ω : ℝ × ℝ}

/-- Section 5.6, for the actual seed with exponent `p`. Assume the conclusion of the basic estimate
(5.40) for the finite sums `u` of smooth jets that solve the base equation (`hsmooth`), and that the
base form has trivial kernel in each angular degree (`hdeg`). Then every weak solution in the
compatible space satisfies the estimate with the polynomial loss `ε ^ (n + 27)`. This is the
hypothesis `hbasic` of `exists_baseFamilyInverse_of_basicEstimate` for the same data. -/
theorem baseFamily_basicEstimate_of_smooth
    (p : ℕ) (_hp : Odd p) (hp5 : 5 ≤ p) :
    ∀ ε, ∀ hε : ε ∈ Ioo (0 : ℝ) 1,
    ∀ {rc T L : ℝ} {v ξ d H : ℝ → ℝ},
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let c := radialOuterCoefficients ε ℓ α v
    let R := ξ rc
    let K := radialCut ε
    let S := radialOuterRadius ε ℓ α
    let A := fun x => radialA α (v x)
    let χ := fun x => (radialKappa α (ε ^ 2 * ℓ) x - 1) / ε
    ∀ (hℓ : 0 < ℓ)
      (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
      (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
      (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
      (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
      (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
      (hvp : ∀ x, 0 < x → 0 < v x ∧ v x < 1 - α)
      (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0)
      (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
      (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
      (hden : ∀ x ∈ Icc (-L) L, 1 - v x ^ 2 ≠ 0)
      (hA : ∀ x ∈ Icc (-L) L, A x ≠ 0)
      (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
      (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
      (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
        2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
      (ha : a < c.xc)
      (hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
        ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x)
      (hd₀ : d R = 1) (hH₀ : H R = 0)
      (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
      (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
      {outer : Set ℝ} (houter : outer ⊆ Ici R) (homap : MapsTo χ outer (Icc a c.xc)),
    let hR : 0 < R := hξpos hc
    let hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr hξ₁).ne' hε.1.ne'
    let hRL : R ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
    let hsub : Icc (-R) R ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hRL) hRL
    let hdenR := fun x (hx : x ∈ Icc (-R) R) => hden x (hsub hx)
    let hden₀ := fun x (hx : x ∈ Icc 0 R) =>
      hdenR x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
    let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
    let hP : ContinuousOn c.P (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).1.continuousAt.continuousWithinAt
    let hb : ContinuousOn c.b (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.1.continuousAt.continuousWithinAt
    let hq : ContinuousOn c.q (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.2.1.continuousAt.continuousWithinAt
    let U := joinedCompatibleSpace c.eps Ω S hR ha
    let embed := (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
    let test : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) ×
        Lp ℝ 2 (shellForcingMeasure a c.xc S 1)) := baseFamilyInverseTest c.eps hS
    let base : U →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq
    let rhs : JoinedL2Source R a c.xc S 1 1 →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleInnerRhs (ε := c.eps) (Ω := Ω) (S₀ := S)
        hR ha (test.comp U.subtypeL) embed
    ∀ (n : ℕ) {Cr Ck Cball k Cb : ℝ}, 0 < Cr → 0 ≤ k → k ≤ Ck → 0 ≤ Cball → 0 ≤ Cb →
      Cb ≤ Cball * ε ^ (-817 / 32 : ℝ) →
    (∀ (f : JoinedL2Source R a c.xc S 1 1) (u : U),
      u.val ∈ Submodule.span ℝ (Set.range fun q : JoinedSmoothJetMode R a c.xc =>
        q.jet c.eps Ω S hR ha) → base u = rhs f →
      ∃ E₀ Sb : ℝ, ε * (‖u.val‖ / (Cr / ε ^ n)) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖f.snd‖ + Cb * Sb) / (1 / 32)) →
    (∀ l (z : U), z.val ∈ joinedCompatibleDegreeSpace c.eps Ω S hR ha l →
      base z = 0 → z = 0) →
    ∀ f u, base u = rhs f → ε ^ (n + 27) * ‖u‖ ≤ 32 * Cr * (Ck + Cball) * ‖f‖ := by
  intro ε hε rc T L v ξ d H α c R K S A χ hℓ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀
    hξpos hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH outer houter homap hR hS
    hRL hsub hdenR hden₀ hv₁ hP hb hq U embed test base rhs n Cr Ck Cball k Cb hCr hk hkC
    hCball hCb₀ hCb hsmooth hdeg f u hu
  classical
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα : 0 < α := div_pos two_pos (by linarith only [hp'])
  have hα₁ : α < 1 := (div_lt_one (by linarith only [hp'])).2 (by linarith only [hp'])
  have hAR : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0 := fun x hx => hA x (hsub hx)
  obtain ⟨shoot⟩ : Nonempty (∀ i : JoinedSeparatedModeIndex R a c.xc,
      PhysicalJoinedDirichletMode c.eps α a R c.K S v c
        i.frequency Ω i.degree i.harmonic i.ball i.shell) :=
    nonempty_joinedPhysicalSeparatedModeFamily Ω hε.1 hℓ hα hα₁ hscale hK hξ₁ hξc
      hc hL hv ho hvp hξ hξ₀ hξpos hξL hden hA hdenClock hclock hode ha hcoeff
      hd₀ hH₀ hd hH houter homap
  let mode (i : JoinedSeparatedModeIndex R a c.xc) :=
    (shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic
      hv ho hdenR hAR i.ball_smooth_even.1 i.ball_smooth_even.2
  let source : JoinedSeparatedModeIndex R a c.xc → JoinedL2Source R a c.xc S 1 1 :=
    joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
  have hread (i : JoinedSeparatedModeIndex R a c.xc) (q : JoinedSmoothJetMode R a c.xc) :
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
          ((mode i).jet c.eps Ω S hR ha) (q.jet c.eps Ω S hR ha) =
        ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ :=
    (shoot i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree) (Y := harmonic)
      (h := ball) (g := shell) hε hℓ hα hα₁ hR hξc hξ₁ i.isSolidHarmonic
      (fun j => j.isSolidHarmonic.contDiff.continuous) hv ho hvp i.ball_smooth_even.1
      i.ball_smooth_even.2 hc hξ.continuous hξ₀ rfl hode ha
      (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1, (hcoeff x hx).2.2.1,
        (hcoeff x hx).2.2.2.1⟩)
      (fun j => ((contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn.mul
        (Complex.continuous_ofReal.pow _).continuousOn).mul
        (j.ball_smooth_even.1.continuousOn.mono
          (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)))
      (fun j => j.shell_continuous.continuousOn) q
  have hden' : DenseRange (joinedModalSuperposition source) :=
    denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv hdenR
      (fun x hx => hAR x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  exact joinedCompatible_basicEstimate_of_jets hR ha hv₁ hden₀ hP hb hq test embed mode source
    hden' hread ⟨hε.1, hε.2.le⟩ n hCr hk hkC hCball hCb₀ hCb hsmooth hdeg f u hu

end PhysicalSolve

end NLW

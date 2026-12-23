module

public import NLW.Acoustic.BaseFamilyInverseSolve
public import NLW.Acoustic.GraphTrialSeedInverseInputs
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.BasicBCloseConnectEnergy
public import NLW.Radial.BasicBCloseMergeWeak

import NLW.Radial.OuterCoefficientExtension
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The base inverse of the seed with a uniform polynomial loss

Section 5.4, (5.40) at the base background, and Section 5.6. For all small `ε` and every rounded odd
exponent `p`, the radial shoots of the actual seed give a bounded inverse of the base equation with
the loss `ε ^ 51`. The constant depends only on `ℓ`. No estimate is assumed.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

private theorem basicBConnectBase_map_superposition
    {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u : ι → E) (w : ι →₀ ℝ) :
    L (joinedModalSuperposition u w) = joinedModalSuperposition (fun i => L (u i)) w := by
  change L (∑ i ∈ w.support, w i • u i) = ∑ i ∈ w.support, w i • L (u i)
  simp only [map_sum, LinearMap.map_smul]

private theorem inverse_of_modes {ι Q E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) (jet : Q → E)
    (base : V →L[ℝ] V →L[ℝ] ℝ) (rhs : F →L[ℝ] V →L[ℝ] ℝ)
    (e : ι → V) (source : ι → F) (hjet : ∀ i, (e i : E) ∈ range jet)
    (hmode : ∀ i, base (e i) = rhs (source i))
    (hdense : DenseRange (joinedModalSuperposition source)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w, ‖joinedModalSuperposition (fun i => (e i : E)) w‖ ≤
      C * ‖joinedModalSuperposition source w‖) :
    (∃ G : F →L[ℝ] V, ‖G‖ ≤ C ∧ (∀ f, base (G f) = rhs f) ∧
      Dense {f | (G f : E) ∈ Submodule.span ℝ (range jet)}) ∧
    ((∀ z, base z = 0 → z = 0) → ∀ f u, base u = rhs f → ‖u‖ ≤ C * ‖f‖) := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hcore (w : ι →₀ ℝ) :
      base (joinedModalSuperposition e w) = rhs (joinedModalSuperposition source w) := by
    calc
      _ = joinedModalSuperposition (fun i => base (e i)) w :=
        basicBConnectBase_map_superposition base.toLinearMap e w
      _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
        congrArg (fun g => joinedModalSuperposition g w) (funext hmode)
      _ = _ := (basicBConnectBase_map_superposition rhs.toLinearMap source w).symm
  have hcoe (w : ι →₀ ℝ) : (joinedModalSuperposition e w : E) =
      joinedModalSuperposition (fun i => (e i : E)) w :=
    basicBConnectBase_map_superposition V.subtype e w
  have hboundE (w : ι →₀ ℝ) :
      ‖joinedModalSuperposition e w‖ ≤ C * ‖joinedModalSuperposition source w‖ := by
    change ‖(joinedModalSuperposition e w : E)‖ ≤ _
    rw [hcoe]
    exact hbound w
  refine ⟨?_, fun hker f u hu => weak_bound_of_smooth_core base rhs
    (joinedModalSuperposition source) (joinedModalSuperposition e) hdense hcore hboundE hker f u hu⟩
  let G : F →L[ℝ] V :=
    (joinedModalSuperposition e).extendOfNorm (joinedModalSuperposition source)
  have hGcore (w : ι →₀ ℝ) :
      G (joinedModalSuperposition source w) = joinedModalSuperposition e w :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hboundE⟩ w
  refine ⟨G, G.opNorm_le_bound hC fun f => ?_, fun f => ?_, hdense.mono ?_⟩
  · refine hdense.induction_on (p := fun f => ‖G f‖ ≤ C * ‖f‖) f
      (isClosed_le G.continuous.norm (continuous_const.mul continuous_norm)) fun w => ?_
    rw [hGcore]
    exact hboundE w
  · refine hdense.induction_on (p := fun f => base (G f) = rhs f) f
      (isClosed_eq (base.continuous.comp G.continuous) rhs.continuous) fun w => ?_
    rw [hGcore, hcore]
  · rintro _ ⟨w, rfl⟩
    change (G (joinedModalSuperposition source w) : E) ∈ Submodule.span ℝ (range jet)
    rw [hGcore, hcoe]
    change ∑ i ∈ w.support, w i • (e i : E) ∈ Submodule.span ℝ (range jet)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hjet i))

/-- Section 5.4, (5.40) at order zero, and Section 5.6: the two conclusions for the joined base
equation with loss `ε ^ 51`. The equation has a bounded solution operator, which maps a dense set of
sources to finite sums of smooth compatible jets. If the homogeneous equation has only the zero
solution, then every weak solution satisfies the estimate. -/
structure JoinedBaseSolvable {R a b S : ℝ} (α η : ℝ) (Ω : ℝ × ℝ) (v : ℝ → ℝ)
    (c : OuterCoefficients) (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : JoinedPhysicalModalL2 R a b S →L[ℝ] H) (embed : JoinedL2Source R a b S 1 1 →L[ℝ] H)
    (ε M : ℝ) : Prop where
  exists_inverse : ∃ G : JoinedL2Source R a b S 1 1 →L[ℝ] joinedCompatibleSpace η Ω S hR hab,
    ε ^ 51 * ‖G‖ ≤ M ∧
    (∀ f, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
      (G f) = joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab
        (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed f) ∧
    Dense {f | (G f).val ∈ Submodule.span ℝ (Set.range fun q : JoinedSmoothJetMode R a b =>
      q.jet η Ω S hR hab)}
  weak_bound : (∀ z, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq z = 0 → z = 0) →
    ∀ f u, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq u = joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S)
        hR hab (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed f →
      ε ^ 51 * ‖u‖ ≤ M * ‖f‖

/-- Section 5.6: smooth jets that solve the base equation against every smooth test, with dense
sources and a bound for finite sums, give a bounded inverse on the compatible space. If the
homogeneous equation has only the zero solution, then the same bound holds for every weak solution.
-/
theorem joinedCompatible_inverse_of_jets {I : Type*} {R a b S α η : ℝ} {Ω : ℝ × ℝ}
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
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hbound : ∀ w, ‖joinedModalSuperposition (fun i => (mode i).jet η Ω S hR hab) w‖ ≤
      M * ε ^ (-51 : ℝ) * ‖joinedModalSuperposition source w‖) :
    JoinedBaseSolvable α η Ω v c hR hab hv hden hP hb hq test embed ε M := by
  let U := joinedCompatibleSpace η Ω S hR hab
  let base : U →L[ℝ] U →L[ℝ] ℝ :=
    joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
  let rhs : JoinedL2Source R a b S 1 1 →L[ℝ] U →L[ℝ] ℝ :=
    joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab (test.comp U.subtypeL) embed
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
  have hloss (x : ℝ) : ε ^ 51 * (M * ε ^ (-51 : ℝ) * x) = M * x := by
    rw [Real.rpow_neg hε.le, show (51 : ℝ) = ((51 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  obtain ⟨⟨G, hG, hGe, hGd⟩, hweak⟩ := inverse_of_modes U
    (isClosed_joinedCompatibleSpace hR hab)
    (fun q : JoinedSmoothJetMode R a b => q.jet η Ω S hR hab) base rhs e source
    (fun i => Set.mem_range_self (mode i)) hmode hdense (by positivity) hbound
  refine ⟨⟨G, ?_, hGe, hGd⟩, fun hker f u hu =>
    (mul_le_mul_of_nonneg_left (hweak hker f u hu) (pow_nonneg hε.le 51)).trans_eq (hloss _)⟩
  have h₁ := hloss 1
  rw [mul_one, mul_one] at h₁
  exact (mul_le_mul_of_nonneg_left hG (pow_nonneg hε.le 51)).trans_eq h₁

/-- Section 3.2, (2.5): a natural number within one of the exponent parameter gives the rounding
hypothesis on `1 / α`. -/
theorem abs_one_div_sub_scale_le_half {ℓ ε : ℝ} {p : ℕ}
    (h : |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1) :
    |1 / (2 / ((p : ℝ) - 1)) - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 := by
  rw [oddExponentParameter, abs_le] at h
  rw [one_div_div, abs_le]
  constructor <;> linarith only [h.1, h.2]

/-- Section 3.2, (2.5): for small `ε`, every natural number within one of the exponent parameter
gives a positive `α = 2 / (p - 1)`. -/
theorem eventually_two_div_sub_one_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      0 < 2 / ((p : ℝ) - 1) := by
  filter_upwards [eventually_three_lt_radial_scale hℓ] with ε h p hp
  rw [oddExponentParameter, abs_le] at hp
  exact div_pos two_pos (by linarith only [hp.1, h])

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ε ℓ α a₀ Cρ rc R a : ℝ} {v ξ q : ℝ → ℝ}

private theorem actualClock_shoots (Ω : ℝ × ℝ) (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hα₁ : α < 1) (hK : 1 ≤ radialCut ε) (hslope : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hR : 0 < R) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    a < c.xc → (∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
      ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x) →
    Nonempty (∀ i : JoinedSeparatedModeIndex R a c.xc,
      PhysicalJoinedDirichletMode c.eps α a R c.K S v c
        i.frequency Ω i.degree i.harmonic i.ball i.shell) := by
  intro c S ha hcoeff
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
  exact nonempty_joinedPhysicalSeparatedModeFamily Ω hε hℓ hα hα₁ hκ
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
    (fun r hr => hslope.ode _ (hξpos r hr.1)) ha hcoeff (by simp) (by simp)
    (hlin _ _) (hlin _ _) (outer := ∅) (empty_subset _) (mapsTo_empty _ _)

/-- Section 5.4, (5.40), and Section 5.6, for the actual seed: a family of smooth compatible jets
that solve the base equation, with dense sources, and with the basic estimate for all finite sums.
-/
theorem exists_eventually_actualModes {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hS : S ≠ 0) (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc)),
      ∃ (mode : JoinedSeparatedModeIndex R a c.xc → JoinedSmoothJetMode R a c.xc)
        (source : JoinedSeparatedModeIndex R a c.xc → JoinedL2Source R a c.xc S 1 1),
        DenseRange (joinedModalSuperposition source) ∧
        (∀ i (q : JoinedSmoothJetMode R a c.xc),
          joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
              ((mode i).jet c.eps Ω S hR ha) (q.jet c.eps Ω S hR ha) =
            ⟪(seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap (source i),
              baseFamilyInverseTest c.eps hS (q.jet c.eps Ω S hR ha)⟫_ℝ) ∧
        ∀ w, ‖joinedModalSuperposition (fun i => (mode i).jet c.eps Ω S hR ha) w‖ ≤
          M * ε ^ (-51 : ℝ) * ‖joinedModalSuperposition source w‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_eventually_actualShoot_jet_superposition_le hℓ
  obtain ⟨Cρ, -, hclock⟩ := exists_eventually_isActualRadialClock
  refine ⟨M, hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hbound,
    hclock hℓ, eventually_radialOuterCoefficients hℓ] with ε hε hε₁ hboundε hclockε houter
  have hε : 0 < ε := hε
  intro α hα hαs hround v hslope c S R a hRe hae Ω hS hR ha hv₁ hden₀ hP hb hq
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
  obtain ⟨shoot⟩ := actualClock_shoots Ω hε hℓ hα hα₁ hK hslope H hRe hR ha hcoeff'
  have hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R) :=
    (contDiffOn_ballForcing_radialA (α := α) hv (R := R) (fun y _ => hden y)).continuousOn
  have hh₀ (i : JoinedSeparatedModeIndex R a c.xc) : ContinuousOn i.ball (Icc 0 R) :=
    i.ball_smooth_even.1.continuousOn.mono
      (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  refine ⟨fun i => (shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho
      (fun y _ => hden y) (fun y _ => hA y) i.ball_smooth_even.1 i.ball_smooth_even.2,
    joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous) hA₀ hh₀
      (fun i => i.shell_continuous.continuousOn),
    denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv (fun y _ => hden y)
      (fun x _ => hA x), fun i z => ?_, ?_⟩
  · exact (shoot i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree) (Y := harmonic)
      (h := ball) (g := shell) ⟨hε, hε₁.2⟩ hℓ hα hα₁ hR hRe H.unit_radius_pos i.isSolidHarmonic
      (fun j => j.isSolidHarmonic.contDiff.continuous) hv ho hslope.bounds i.ball_smooth_even.1
      i.ball_smooth_even.2 (rc := rc) (T := rc + 1) ⟨H.time_pos, lt_add_one _⟩ H.smooth.continuous
      H.zero (H.seam.trans hRe.symm)
      (fun r hr => hslope.ode _ (by rw [← H.zero]; exact H.strictMono hr.1)) ha
      (fun x hx => ⟨(hcoeff' x hx).1, (hcoeff' x hx).2.1, (hcoeff' x hx).2.2.1,
        (hcoeff' x hx).2.2.2.1⟩)
      (fun j => (hA₀.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh₀ j))
      (fun j => j.shell_continuous.continuousOn) z
  · exact hboundε α hα hαs hround v hslope hRe hae shoot (fun i => i.isSolidHarmonic)
      (fun i => i.ball_smooth_even.1) (fun i => i.ball_smooth_even.2)
      (fun i => i.shell_continuous.continuousOn) hR ha
      (fun x hx => ⟨(hcoeff' x hx).1.differentiableAt (by simp), (hcoeff' x hx).2.2.2.1.ne'⟩)
      hv ho (fun y _ => hden y) (fun y _ => hA y) hA₀ hh₀

/-- Section 5.4, (5.40) at order zero, and Section 5.6, for the base equation of the actual seed.
There is a constant `M`, depending only on `ℓ`, such that for all small `ε`, every odd `p` within
one of the exponent parameter and all phase frequencies `Ω`:

* the base equation has a bounded solution operator `G` with
  `ε ^ 51 * ‖G‖ ≤ M`, and `G` maps a dense set of sources to finite sums of
  smooth compatible jets;
* if the homogeneous equation has only the zero solution, then every weak
  solution satisfies `ε ^ 51 * ‖u‖ ≤ M * ‖f‖`. -/
theorem exists_eventually_baseFamily_inverse {ℓ : ℝ} (hℓ : 0 < ℓ) :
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
      JoinedBaseSolvable α c.eps Ω v c hR ha hv₁ hden₀ hP hb hq (baseFamilyInverseTest c.eps hS)
        (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap ε M := by
  obtain ⟨M, hM, hmodes⟩ := exists_eventually_actualModes hℓ
  refine ⟨M, hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmodes,
    eventually_two_div_sub_one_pos hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5] with ε hε hmodesε hrad hsmall
  have hε : 0 < ε := hε
  intro p hp hpε v α hslope c S R a hRe hae Ω hS hR ha hv₁ hden₀ hP hb hq
  obtain ⟨mode, source, hdense, hread, hbound⟩ := hmodesε α (hrad p hpε) (hsmall p hp hpε)
    (abs_one_div_sub_scale_le_half hpε) v hslope hRe hae (Ω := Ω) hS hR ha hv₁ hden₀ hP hb hq
  exact joinedCompatible_inverse_of_jets hR ha hv₁ hden₀ hP hb hq
    (baseFamilyInverseTest c.eps hS) (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
    mode source hdense hread hε hM hbound

end PhysicalSolve

end NLW

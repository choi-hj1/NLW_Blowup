module

public import NLW.Radial.BasicBCloseConnectReflect

import all NLW.Acoustic.BaseFamilyInverseBallForm
import all NLW.Acoustic.BaseFamilyInverseTest
import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedEnergyClosure
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedPhysicalModalPairings
import all NLW.Radial.JoinedPhysicalModalReadback
import all NLW.Radial.JoinedPhysicalNormComparison
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The value test on compatible fields

Section 5.6. A compatible field is determined by its values and its energy: if the two value slots
vanish and the form of the field with itself is zero, then the field is zero. The radial slots are
weak radial derivatives of the values. The time and shell angular slots are controlled by the values
mode by mode. The last slot, the angular slot in the ball, enters the form with a positive factor.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}

local notation "Energy" => (JoinedPhysicalModalL2 R a b S)
local notation "Tr" => (OuterTorus × UnitSphere)
local notation "ν" => (joinedAngularArea S • outerTransverseMeasure)
local notation "μ" => (Measure.prod (volume.restrict (Ioc 0 R)) ν)
local notation "τ" => (shellIntervalMeasure a b)

local instance instCompactSphereBasicBCloseConnectInjective : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem slot_eq_zero_of_scalar {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (hR : 0 < R) (hab : a < b) (A : Energy →L[ℝ] H) (B : Energy →L[ℝ] H')
    (h : ∀ q : JoinedSmoothJetMode R a b, ∃ k : ℝ, ∀ p : JoinedSmoothJetMode R a b,
      ⟪A (p.jet ε Ω S hR hab), A (q.jet ε Ω S hR hab)⟫ =
        k * ⟪B (p.jet ε Ω S hR hab), B (q.jet ε Ω S hR hab)⟫)
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab) (hB : B z = 0) : A z = 0 := by
  have hq (q : JoinedSmoothJetMode R a b) : ⟪A z, A (q.jet ε Ω S hR hab)⟫ = 0 := by
    obtain ⟨k, hk⟩ := h q
    let L : Energy →L[ℝ] ℝ := (innerSL ℝ (A (q.jet ε Ω S hR hab))).comp A -
      k • (innerSL ℝ (B (q.jet ε Ω S hR hab))).comp B
    have hL : L z = 0 := joinedCompatibleSpace_le_ker hR hab L (fun p => by
      change ⟪A (q.jet ε Ω S hR hab), A (p.jet ε Ω S hR hab)⟫ -
        k * ⟪B (q.jet ε Ω S hR hab), B (p.jet ε Ω S hR hab)⟫ = 0
      rw [real_inner_comm, hk p, real_inner_comm (B (q.jet ε Ω S hR hab)), sub_self]) hz
    change ⟪A (q.jet ε Ω S hR hab), A z⟫ - k * ⟪B (q.jet ε Ω S hR hab), B z⟫ = 0 at hL
    rw [hB, inner_zero_right, mul_zero, sub_zero, real_inner_comm] at hL
    exact hL
  have h₂ := joinedCompatibleSpace_le_ker hR hab ((innerSL ℝ (A z)).comp A) hq hz
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h₂

private theorem shellTime_scalar (hε : ε ≠ 0) (hR : 0 < R) (hab : a < b)
    (q : JoinedSmoothJetMode R a b) : ∃ k : ℝ, ∀ p : JoinedSmoothJetMode R a b,
      ⟪fullShellScalarSlot 2 (p.jet ε Ω S hR hab), fullShellScalarSlot 2 (q.jet ε Ω S hR hab)⟫ =
        k * ⟪fullShellScalarSlot 0 (p.jet ε Ω S hR hab),
          fullShellScalarSlot 0 (q.jet ε Ω S hR hab)⟫ := by
  refine ⟨(ε * matchedBallFrequency q.frequency Ω ε) ^ 2, fun p => ?_⟩
  rw [integral_inner_shell_slots hab.le (p.shellScalar_ae hR hab 2) (q.shellScalar_ae hR hab 2),
    integral_inner_shell_slots hab.le (p.shellScalar_ae hR hab 0) (q.shellScalar_ae hR hab 0),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h := shellSlice_time_skew (S := S) (Ω := Ω) hε p q (p.shellValue x)
    (Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) * q.shellValue x)
  have he : Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) *
      (Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) * q.shellValue x) =
        (-(ε * matchedBallFrequency q.frequency Ω ε) ^ 2 : ℝ) • q.shellValue x := by
    rw [Complex.real_smul]
    push_cast
    linear_combination ((ε * matchedBallFrequency q.frequency Ω ε : ℂ) ^ 2 * q.shellValue x) *
      Complex.I_sq
  rw [he, map_smul, real_inner_smul_right, neg_mul, neg_neg] at h
  exact h

private theorem shellGradient_scalar (hR : 0 < R) (hab : a < b)
    (q : JoinedSmoothJetMode R a b) : ∃ k : ℝ, ∀ p : JoinedSmoothJetMode R a b,
      ⟪fullShellAngularSlot (p.jet ε Ω S hR hab), fullShellAngularSlot (q.jet ε Ω S hR hab)⟫ =
        k * ⟪fullShellScalarSlot 0 (p.jet ε Ω S hR hab),
          fullShellScalarSlot 0 (q.jet ε Ω S hR hab)⟫ := by
  refine ⟨-((S ^ 2)⁻¹ * (-(q.degree : ℝ) * (q.degree + 1))), fun p => ?_⟩
  rw [integral_inner_shell_slots hab.le (p.shellGradient_ae hR hab) (q.shellGradient_ae hR hab),
    integral_inner_shell_slots hab.le (p.shellScalar_ae hR hab 0) (q.shellScalar_ae hR hab 0),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h := p.shellSlice_angular_green (S := S) q (p.shellValue x) (q.shellValue x)
  change ⟪p.shellSlice S ((((S ^ 2)⁻¹ * (-(p.degree : ℝ) * (p.degree + 1)) : ℝ) : ℂ) *
    p.shellValue x), q.shellSlice S (q.shellValue x)⟫ = _ at h
  rw [← Complex.real_smul, map_smul, real_inner_smul_left, mul_assoc,
    p.degree_mul_shellSlice_inner q] at h
  change ⟪joinedShellModalGradient S p.frequency p.solid.contDiff (p.shellValue x),
    joinedShellModalGradient S q.frequency q.solid.contDiff (q.shellValue x)⟫ =
      _ * ⟪p.shellSlice S (p.shellValue x), q.shellSlice S (q.shellValue x)⟫
  linear_combination h

private theorem ballSlot_inner (hS : S ≠ 0) (hR : 0 < R) (hab : a < b)
    (p q : JoinedSmoothJetMode R a b) (i : Fin 3)
    (hp : ContinuousOn (p.ballScalarAmplitude ε Ω i) (Icc 0 R))
    (hq : ContinuousOn (q.ballScalarAmplitude ε Ω i) (Icc 0 R)) :
    S ^ 2 * ⟪fullBallScalarSlot i (p.jet ε Ω S hR hab),
        fullBallScalarSlot i (q.jet ε Ω S hR hab)⟫ =
      ∫ x in 0..R, Real.sinh x ^ 2 * ⟪p.shellSlice S (p.ballScalarAmplitude ε Ω i x),
        q.shellSlice S (q.ballScalarAmplitude ε Ω i x)⟫ := by
  have h := seedBallModal_scalar_integral (S := S) (k := fun _ => 1) p q hR hS
    (fun _ => rfl) (fun _ => rfl) continuousOn_const hp hq
  simp only [one_mul, mul_one] at h
  rw [← h, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [p.ballScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab i,
    q.ballScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab i] with y hy hy'
  rw [hy, hy', Real.inner_apply]

private theorem ballTime_scalar (hε : ε ≠ 0) (hS : S ≠ 0) (hR : 0 < R) (hab : a < b)
    (q : JoinedSmoothJetMode R a b) : ∃ k : ℝ, ∀ p : JoinedSmoothJetMode R a b,
      ⟪fullBallScalarSlot 1 (p.jet ε Ω S hR hab), fullBallScalarSlot 1 (q.jet ε Ω S hR hab)⟫ =
        k * ⟪fullBallScalarSlot 2 (p.jet ε Ω S hR hab),
          fullBallScalarSlot 2 (q.jet ε Ω S hR hab)⟫ := by
  refine ⟨matchedBallFrequency q.frequency Ω ε ^ 2, fun p => ?_⟩
  have hv (r : JoinedSmoothJetMode R a b) : ContinuousOn r.ballValue (Icc 0 R) :=
    (r.ballValue_smooth hR).continuousOn
  apply mul_left_cancel₀ (pow_ne_zero 2 hS)
  rw [mul_left_comm, ballSlot_inner hS hR hab p q 1 ((hv p).const_mul _) ((hv q).const_mul _),
    ballSlot_inner hS hR hab p q 2 (hv p) (hv q), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h := seedBallModal_time_skew (S := S) (Ω := Ω) hε p q (p.ballValue x)
    (seedBallModalTime q ε Ω (q.ballValue x))
  have he : seedBallModalTime q ε Ω (seedBallModalTime q ε Ω (q.ballValue x)) =
      (-matchedBallFrequency q.frequency Ω ε ^ 2 : ℝ) • q.ballValue x := by
    rw [Complex.real_smul, seedBallModalTime, seedBallModalTime]
    push_cast
    linear_combination ((matchedBallFrequency q.frequency Ω ε : ℂ) ^ 2 * q.ballValue x) *
      Complex.I_sq
  rw [he, map_smul, real_inner_smul_right, neg_mul, neg_neg] at h
  change Real.sinh x ^ 2 * ⟪p.shellSlice S (seedBallModalTime p ε Ω (p.ballValue x)),
    q.shellSlice S (seedBallModalTime q ε Ω (q.ballValue x))⟫ = _ * (Real.sinh x ^ 2 *
      ⟪p.shellSlice S (p.ballValue x), q.shellSlice S (q.ballValue x)⟫)
  rw [h]
  ring

private theorem shellRadial_eq_zero (hR : 0 < R) (hab : a < b)
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (h₀ : fullShellScalarSlot 0 z = 0) : fullShellScalarSlot 1 z = 0 := by
  have hae : ∀ᵐ x ∂τ, x ∈ Ioo a b → fullShellScalarSlot 1 z x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (fullShellScalarSlot 1 z)).integrable
        one_le_two).locallyIntegrable.locallyIntegrableOn _) fun w hw _ hs => ?_
    have hw₁ : ContDiff ℝ 1 w := hw.of_le (by simp)
    have hb : w b = 0 := image_eq_zero_of_notMem_tsupport fun h => (hs h).2.false
    have h := joinedCompatibleShellRadialTest_eq_zero hR hab hz hw₁ hb
    change shellIntegral _ (fullShellScalarSlot 0 z) +
      shellIntegral ((joined_shell_memLp_of_continuousOn (a := a) (b := b)
        hw₁.continuous.continuousOn).toLp w) (fullShellScalarSlot 1 z) = 0 at h
    rw [h₀, map_zero, zero_add, shellIntegral_apply] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn (a := a) (b := b)
      hw₁.continuous.continuousOn)] with x hx
    rw [hx]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hne : ∀ᵐ x ∂τ, x ≠ b := ae_restrict_of_ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton b))
  filter_upwards [hae, hne, ae_restrict_mem measurableSet_Ioc] with x hx hxb hxm
  exact hx ⟨hxm.1, lt_of_le_of_ne hxm.2 hxb⟩

section BallRadial

variable {z : JoinedPhysicalModalL2 R a b S}

private theorem ballProduct_integrable (k : C(Tr, ℝ)) (G : Lp ℝ 2 μ) :
    Integrable (fun y : ℝ × Tr => k y.2 * G y) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn k.continuous.continuousOn
  exact ((Lp.memLp G).integrable one_le_two).bdd_mul
    (k.continuous.comp continuous_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hC y.2 (mem_univ _))

private theorem ballRadial_fiber_eq_zero (hS : S ≠ 0) (hR : 0 < R) (hab : a < b)
    (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab) (h₂ : fullBallScalarSlot 2 z = 0)
    (k : C(Tr, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 R), ∫ t, k t * fullBallScalarSlot 0 z (x, t) ∂ν = 0 := by
  have hF := ballProduct_integrable k (fullBallScalarSlot 0 z)
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 R), x ∈ Ioo 0 R →
      ∫ t, k t * fullBallScalarSlot 0 z (x, t) ∂ν = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.integral_prod_left.locallyIntegrable.locallyIntegrableOn _) fun g hg _ hs => ?_
    have h0 : (0 : ℝ) ∉ tsupport g := fun h => (hs h).1.false
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport g).isOpen_compl 0 h0
    have hgδ (x : ℝ) (hx₀ : 0 < x) (hx : x < δ) : g x = 0 :=
      image_eq_zero_of_notMem_tsupport (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀]
        exact hx))
    let u := min (δ / 2) R
    have hu : 0 < u := lt_min (half_pos hδ) hR
    have huδ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    let w := fun x => S⁻¹ * Real.sinh x * g x
    have hw : ContDiff ℝ 1 w :=
      ((contDiff_const.mul Real.contDiff_sinh).mul hg).of_le (by simp)
    have hwu : w u = 0 := by simp only [w, hgδ u hu huδ, mul_zero]
    have hwR : w R = 0 := by
      simp only [w, image_eq_zero_of_notMem_tsupport fun h => (hs h).2.false, mul_zero]
    have h := joinedCompatibleBallRadialTest_eq_zero hR hab hz hu (min_le_right _ _) hS k hw hwu hwR
    let hk := ball_collar_memLp (R := R) (S := S) hu.le
      (continuousOn_joinedBallScalarCollarTest (S := S) hu (continuousOn_ballRadialWeights k hw))
    change ⟪hk.toLp _, z.fst⟫ = 0 at h
    rw [L2.inner_def] at h
    have hs₀ (i : Fin 3) : fullBallScalarSlot i z =ᵐ[μ] fun y => (z.fst y).fst i :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3 × Fin 3)))).coeFn_compLpL z.fst
    have hz₂ : ∀ᵐ y ∂μ, fullBallScalarSlot 2 z y = 0 := by
      rw [h₂]
      exact Lp.coeFn_zero _ _ _
    calc
      _ = ∫ x in Ioc 0 R, ∫ t, g x * (k t * fullBallScalarSlot 0 z (x, t)) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (integral_const_mul _ _).symm
      _ = ∫ y, g y.1 * (k y.2 * fullBallScalarSlot 0 z y) ∂μ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hg.continuous.continuousOn (s := Icc 0 R))
        exact (integral_prod _ (hF.bdd_mul
          (hg.continuous.comp continuous_fst).aestronglyMeasurable
          ((joined_strip_ae_mem 0 R (joinedAngularArea S)).mono fun y hy =>
            hC y.1 (Ioc_subset_Icc_self hy)))).symm
      _ = _ := by
        refine Eq.trans ?_ h
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hk, hs₀ 0, hs₀ 2, hz₂,
          joined_strip_ae_mem 0 R (joinedAngularArea S)] with y hy hy₀ hy₂ hyz hyR
        rw [hy, hy₀]
        rw [hyz] at hy₂
        have hsinh : Real.sinh y.1 ≠ 0 := (Real.sinh_pos_iff.mpr hyR.1).ne'
        by_cases hyu : u < y.1
        · have hm : y ∈ Ioc u R ×ˢ (univ : Set Tr) := ⟨⟨hyu, hyR.2⟩, mem_univ _⟩
          rw [indicator_of_mem hm, joinedBallScalarCollarTest, real_inner_smul_left,
            WithLp.prod_inner_apply, PiLp.inner_apply]
          simp only [ballRadialWeights, Fin.sum_univ_three, Real.inner_apply, inner_zero_left,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, w]
          have hy₂' : (z.fst y).ofLp.1.ofLp 2 = 0 := hy₂.symm
          rw [hy₂']
          change _ = S / Real.sinh y.1 * (S⁻¹ * Real.sinh y.1 * g y.1 * k y.2 *
            (z.fst y).fst.ofLp 0 + 0 * _ + _ * 0 + 0)
          rw [zero_mul, mul_zero, add_zero, add_zero, add_zero]
          field_simp
        · have hm : y ∉ Ioc u R ×ˢ (univ : Set Tr) := fun h => hyu h.1.1
          rw [indicator_of_notMem hm, inner_zero_left,
            hgδ y.1 hyR.1 ((not_lt.mp hyu).trans_lt huδ), zero_mul]
  have hne : ∀ᵐ x ∂volume.restrict (Ioc 0 R), x ≠ R := ae_restrict_of_ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton R))
  filter_upwards [hae, hne, ae_restrict_mem measurableSet_Ioc] with x hx hxb hxm
  exact hx ⟨hxm.1, lt_of_le_of_ne hxm.2 hxb⟩

private theorem ballRadial_eq_zero (hS : S ≠ 0) (hR : 0 < R) (hab : a < b)
    (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab) (h₂ : fullBallScalarSlot 2 z = 0) :
    fullBallScalarSlot 0 z = 0 := by
  set G := fullBallScalarSlot 0 z with hG
  have hq (q : JoinedSmoothJetMode R a b) :
      ⟪G, fullBallScalarSlot 0 (q.jet ε Ω S hR hab)⟫ = 0 := by
    have hY : Continuous fun t : Tr => q.harmonic t.2 :=
      q.solid.contDiff.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    have hχ : Continuous fun t : Tr => ballTimeCharacter q.frequency t.1 :=
      (ballTimeCharacter q.frequency).continuous.comp continuous_fst
    let k₁ : C(Tr, ℝ) := ⟨fun t => q.harmonic t.2 * (ballTimeCharacter q.frequency t.1).re,
      hY.mul (Complex.continuous_re.comp hχ)⟩
    let k₂ : C(Tr, ℝ) := ⟨fun t => q.harmonic t.2 * (ballTimeCharacter q.frequency t.1).im,
      hY.mul (Complex.continuous_im.comp hχ)⟩
    have hi := L2.integrable_inner (𝕜 := ℝ) G (fullBallScalarSlot 0 (q.jet ε Ω S hR hab))
    let D := fun y : ℝ × Tr => 2 * (S⁻¹ * Real.sinh y.1) * (q.ballRadial y.1).re *
      (k₁ y.2 * G y) - 2 * (S⁻¹ * Real.sinh y.1) * (q.ballRadial y.1).im * (k₂ y.2 * G y)
    have he : (fun y => ⟪G y, fullBallScalarSlot 0 (q.jet ε Ω S hR hab) y⟫) =ᵐ[μ] D := by
      filter_upwards [q.ballScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab 0] with y hy
      rw [hy, Real.inner_apply]
      change G y * (S⁻¹ * Real.sinh y.1 * matchedTorusPair q.frequency y.2.1
        (q.harmonic y.2.2) (q.ballRadial y.1)) = _
      simp only [D, k₁, k₂, ContinuousMap.coe_mk, matchedTorusPair, Complex.mul_re]
      ring
    rw [L2.inner_def, integral_congr_ae he, integral_prod _ (hi.congr he)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ballRadial_fiber_eq_zero hS hR hab hz h₂ k₁,
      ballRadial_fiber_eq_zero hS hR hab hz h₂ k₂, (ballProduct_integrable k₁ G).prod_right_ae,
      (ballProduct_integrable k₂ G).prod_right_ae] with x h₁ h₂ i₁ i₂
    simp only [D, Pi.zero_apply]
    rw [integral_sub (i₁.const_mul _) (i₂.const_mul _), integral_const_mul, integral_const_mul,
      h₁, h₂, mul_zero, mul_zero, sub_zero]
  have h := joinedCompatibleSpace_le_ker hR hab ((innerSL ℝ G).comp (fullBallScalarSlot 0)) hq hz
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h

end BallRadial

private theorem ballValues_injective (hS : S ≠ 0) :
    Function.Injective (baseFamilyInverseBallValues (R := R) hS) := by
  let I := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id
    (baseFamilyInverse_ballId (R := R) hS)).comp
      ((seedRadialWeakDensityIsometry (seedRadialWeakBallFactor_measurable R S)
        (baseFamilyInverse_ballFactor_ae hS)).comp
        (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
          (seedRadialWeakStrip_measurePreserving 0 R S)))
  exact I.injective

/-- Section 5.6: a compatible field with zero physical values, and with zero energy form against
itself, is zero. -/
theorem joinedCompatible_eq_zero_of_test_eq_zero (hε : ε ≠ 0) (hS : S ≠ 0) (hR : 0 < R)
    (hab : a < b) {α : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (htest : baseFamilyInverseTest ε hS z = 0)
    (hform : joinedFullDomainEnergyForm α v c hv hden hP hb hq z z = 0) : z = 0 := by
  have hsR : Real.sinh R ≠ 0 := (Real.sinh_pos_iff.mpr hR).ne'
  have ht₁ : (-(S ^ 2 / Real.sinh R ^ 2)) • baseFamilyInverseBallValues hS
      (fullBallScalarSlot (a := a) (b := b) 2 z) = 0 := congrArg WithLp.fst htest
  have ht₂ : (-(2 / ε)) • baseFamilyInverseShellValues a b S (fullShellScalarSlot (R := R) 0 z) = 0 :=
    congrArg WithLp.snd htest
  have hb₂ : fullBallScalarSlot 2 z = 0 := by
    have h := (smul_eq_zero.mp ht₁).resolve_left
      (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hsR)))
    exact ballValues_injective hS (h.trans (ContinuousLinearMap.map_zero _).symm)
  have hs₀ : fullShellScalarSlot 0 z = 0 := by
    have h := (smul_eq_zero.mp ht₂).resolve_left (neg_ne_zero.mpr (div_ne_zero two_ne_zero hε))
    exact (baseFamilyInverseShellValues a b S).injective
      (h.trans (LinearIsometry.map_zero _).symm)
  have hs₁ := shellRadial_eq_zero hR hab hz hs₀
  have hs₂ := slot_eq_zero_of_scalar hR hab _ _ (shellTime_scalar hε hR hab) hz hs₀
  have hsG := slot_eq_zero_of_scalar hR hab _ _ (shellGradient_scalar hR hab) hz hs₀
  have hb₀ := ballRadial_eq_zero hS hR hab hz hb₂
  have hb₁ := slot_eq_zero_of_scalar hR hab _ _ (ballTime_scalar hε hS hR hab) hz hb₂
  have hs (i : Fin 3) : fullShellScalarSlot i z = 0 := by
    fin_cases i
    · exact hs₀
    · exact hs₁
    · exact hs₂
  have hbs (i : Fin 3) : fullBallScalarSlot i z = 0 := by
    fin_cases i
    · exact hb₀
    · exact hb₁
    · exact hb₂
  have hw (i j : Fin 3) {k : ℝ → ℝ} (hk : ContinuousOn k (Icc 0 R)) :
      weightedBallPair i j hk z z = 0 := by
    change ⟪mulEnergyCoeff (ball_radial_memLp_top (S := S) hk) (fullBallScalarSlot i z),
      fullBallScalarSlot j z⟫ = 0
    rw [hbs i, map_zero, inner_zero_left]
  have hform' : (S ^ 2 / Real.sinh R ^ 2) * (weightedBallPair 0 0 _ z z +
      weightedBallPair 0 1 _ z z + weightedBallPair 1 1 _ z z + weightedBallPair 0 2 _ z z +
        ⟪fullBallAngularSlot z, fullBallAngularSlot z⟫) +
      (2 / c.eps) * joinedFullDomainShellEnergyForm c hP hb hq z z +
      joinedFullDomainInterfaceForm c.eps α (v R) z z = 0 := hform
  rw [hw, hw, hw, hw, shellEnergyForm_eq_zero_of_slots c hP hb hq hs hsG,
    interfaceForm_eq_zero_of_shellSlots _ _ _ hs, mul_zero, add_zero, add_zero] at hform'
  simp only [zero_add] at hform'
  have hbG : fullBallAngularSlot z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((mul_eq_zero.mp hform').resolve_left (div_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hsR)))
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [WithLp.prod_inner_apply]
  change ⟪z.fst, z.fst⟫ + ⟪z.snd, z.snd⟫ = 0
  rw [inner_joinedBall_slots, WithLp.prod_inner_apply, PiLp.inner_apply]
  change ((∑ i, ⟪fullBallScalarSlot i z, fullBallScalarSlot i z⟫) +
    ⟪fullBallAngularSlot z, fullBallAngularSlot z⟫) +
    ((∑ i, ⟪fullShellScalarSlot i z, fullShellScalarSlot i z⟫) +
      ⟪fullShellAngularSlot z, fullShellAngularSlot z⟫) = 0
  simp only [hbs, hs, hbG, hsG, inner_zero_left, Finset.sum_const_zero, add_zero]

end NLW

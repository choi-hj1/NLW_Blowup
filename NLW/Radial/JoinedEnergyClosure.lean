module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import NLW.Radial.OuterPairingConversion
public import NLW.Acoustic.AcousticOverlapConjugation
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import NLW.Radial.WeakPairing
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Order-zero joined energy and shell traces

The shell trace is represented by averaging the derivative of an affine
cutoff times the field. Weak derivative and equation tests use continuous
linear functionals on the product energy space.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

section Trace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Lebesgue measure on the shell interval. -/
@[expose] noncomputable def shellIntervalMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Ioc a b)

private instance (a b : ℝ) : IsFiniteMeasure (shellIntervalMeasure a b) := by
  unfold shellIntervalMeasure
  infer_instance

private theorem shellIntervalMeasure_real_univ {a b : ℝ} (h : a ≤ b) :
    (shellIntervalMeasure a b).real univ = b - a := by
  simp [shellIntervalMeasure, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal, sub_nonneg.mpr h]

private theorem shell_ramp_memLp {a b : ℝ} (h : a < b) :
    MemLp (fun x : ℝ ↦ (b - x) / (b - a)) 2 (shellIntervalMeasure a b) := by
  refine (memLp_const (1 : ℝ)).of_le
    (((continuous_const.sub continuous_id).div_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h.le)),
    norm_one, div_le_one (sub_pos.mpr h)]
  exact sub_le_sub_left hx.1.le _

private noncomputable def shellOne (a b : ℝ) : Lp ℝ 2 (shellIntervalMeasure a b) :=
  (memLp_const (1 : ℝ)).toLp _

private noncomputable def shellRamp {a b : ℝ} (h : a < b) :
    Lp ℝ 2 (shellIntervalMeasure a b) :=
  (shell_ramp_memLp h).toLp _

private theorem norm_shellOne {a b : ℝ} (h : a ≤ b) :
    ‖shellOne a b‖ = Real.sqrt (b - a) := by
  rw [shellOne, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      aestronglyMeasurable_const]
  simp only [norm_one, Real.one_rpow, integral_const, smul_eq_mul, mul_one, ENNReal.toReal_ofNat]
  rw [shellIntervalMeasure_real_univ h, Real.sqrt_eq_rpow, one_div]

private theorem norm_shellRamp_le {a b : ℝ} (h : a < b) :
    ‖shellRamp h‖ ≤ Real.sqrt (b - a) := by
  rw [← norm_shellOne h.le]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MemLp.coeFn_toLp (shell_ramp_memLp h),
    MemLp.coeFn_toLp (memLp_const (μ := shellIntervalMeasure a b) (p := 2) (1 : ℝ)),
    ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with x hr h₁ hx
  rw [show shellRamp h x = (b - x) / (b - a) from hr,
    show shellOne a b x = 1 from h₁, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h.le)),
    norm_one, div_le_one (sub_pos.mpr h)]
  exact sub_le_sub_left hx.1.le _

private noncomputable def shellIntegral {a b : ℝ} (w : Lp ℝ 2 (shellIntervalMeasure a b)) :
    Lp H 2 (shellIntervalMeasure a b) →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (shellIntervalMeasure a b) 2 2 w

private theorem shellIntegral_apply {a b : ℝ} (w : Lp ℝ 2 (shellIntervalMeasure a b))
    (f : Lp H 2 (shellIntervalMeasure a b)) :
    shellIntegral w f = ∫ x, w x • f x ∂shellIntervalMeasure a b := by
  rw [shellIntegral, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

private theorem norm_shellIntegral_le {a b : ℝ} (w : Lp ℝ 2 (shellIntervalMeasure a b))
    (f : Lp H 2 (shellIntervalMeasure a b)) : ‖shellIntegral w f‖ ≤ ‖w‖ * ‖f‖ := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_lpPairing_apply_apply_le w f).trans ?_
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
      simpa only [one_mul] using
        (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (E := H) c)
  rw [mul_assoc]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hB (mul_nonneg (norm_nonneg w) (norm_nonneg f))

/-- The continuous left endpoint trace on shell field and radial-derivative data. -/
noncomputable def shellLeftTrace {a b : ℝ} (h : a < b) :
    (Lp H 2 (shellIntervalMeasure a b) × Lp H 2 (shellIntervalMeasure a b)) →L[ℝ] H :=
  ((b - a)⁻¹ • shellIntegral (shellOne a b)).comp (ContinuousLinearMap.fst ℝ _ _) -
    (shellIntegral (shellRamp h)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The endpoint trace is bounded by the length-scaled field and derivative energies. -/
theorem norm_shellLeftTrace_le {a b : ℝ} (h : a < b)
    (f g : Lp H 2 (shellIntervalMeasure a b)) :
    ‖shellLeftTrace h (f, g)‖ ≤
      (Real.sqrt (b - a))⁻¹ * ‖f‖ + Real.sqrt (b - a) * ‖g‖ := by
  have hL := sub_pos.mpr h
  have hmult : ((b - a)⁻¹ * Real.sqrt (b - a)) * Real.sqrt (b - a) = 1 := by
    rw [mul_assoc, Real.mul_self_sqrt hL.le, inv_mul_cancel₀ hL.ne']
  have hscale : (b - a)⁻¹ * Real.sqrt (b - a) = (Real.sqrt (b - a))⁻¹ :=
    calc
      _ = 1 / Real.sqrt (b - a) := (eq_div_iff (Real.sqrt_pos.2 hL).ne').2 hmult
      _ = _ := one_div _
  change ‖(b - a)⁻¹ • shellIntegral (shellOne a b) f - shellIntegral (shellRamp h) g‖ ≤ _
  calc
    _ ≤ ‖(b - a)⁻¹ • shellIntegral (shellOne a b) f‖ + ‖shellIntegral (shellRamp h) g‖ :=
      norm_sub_le _ _
    _ ≤ ((b - a)⁻¹ * Real.sqrt (b - a)) * ‖f‖ + Real.sqrt (b - a) * ‖g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_shellOne h.le ▸ norm_shellIntegral_le (shellOne a b) f)
          (inv_nonneg.mpr hL.le))
        ((norm_shellIntegral_le (shellRamp h) g).trans
          (mul_le_mul_of_nonneg_right (norm_shellRamp_le h) (norm_nonneg _)))
    _ = _ := by rw [hscale]


/-- The bounded trace agrees with evaluation on continuously differentiable shell fields. -/
theorem shellLeftTrace_eq_of_hasDerivAt {a b : ℝ} (h : a < b) {F G : ℝ → H}
    (hF : MemLp F 2 (shellIntervalMeasure a b)) (hG : MemLp G 2 (shellIntervalMeasure a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt F (G x) x)
    (hcG : ContinuousOn G (Icc a b)) :
    shellLeftTrace h (hF.toLp F, hG.toLp G) = F a := by
  let w : ℝ → ℝ := fun x ↦ (b - x) / (b - a)
  have hw (x : ℝ) : HasDerivAt w (-(b - a)⁻¹) x := by
    simpa [w, div_eq_mul_inv] using
      (((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const (b - a))
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y ↦ w y • F y) (w x • G x + (-(b - a)⁻¹) • F x) x := by
    rw [uIcc_of_le h.le] at hx
    exact (hw x).smul (hderiv x hx)
  have hcF : ContinuousOn F (Icc a b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc a b) :=
    fun x _ ↦ (hw x).continuousAt.continuousWithinAt
  have hwG := (hwc.smul hcG).intervalIntegrable_of_Icc (μ := volume) h.le
  have hnegF := (hcF.const_smul (-(b - a)⁻¹)).intervalIntegrable_of_Icc (μ := volume) h.le
  change IntervalIntegrable (fun x ↦ w x • G x) volume a b at hwG
  change IntervalIntegrable (fun x ↦ (-(b - a)⁻¹) • F x) volume a b at hnegF
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hwG.add hnegF)
  rw [intervalIntegral.integral_add hwG hnegF, intervalIntegral.integral_smul _ F,
    show w b = 0 by simp [w], show w a = 1 from div_self (sub_ne_zero.mpr h.ne'), zero_smul, one_smul,
    zero_sub, neg_smul] at hFTC
  change (b - a)⁻¹ • shellIntegral (shellOne a b) (hF.toLp F) -
    shellIntegral (shellRamp h) (hG.toLp G) = F a
  rw [shellIntegral_apply, shellIntegral_apply]
  have h₁ : (∫ x, shellOne a b x • hF.toLp F x ∂shellIntervalMeasure a b) =
      ∫ x in a..b, F x := by
    rw [intervalIntegral.integral_of_le h.le]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := shellIntervalMeasure a b) (p := 2)
      (1 : ℝ)), MemLp.coeFn_toLp hF] with x hx hfx
    change shellOne a b x = 1 at hx
    rw [hx, hfx, one_smul]
  have h₂ : (∫ x, shellRamp h x • hG.toLp G x ∂shellIntervalMeasure a b) =
      ∫ x in a..b, w x • G x := by
    rw [intervalIntegral.integral_of_le h.le]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (shell_ramp_memLp h), MemLp.coeFn_toLp hG] with x hx hgx
    change shellRamp h x = w x at hx
    rw [hx, hgx]
  rw [h₁, h₂]
  calc
    _ = -((∫ x in a..b, w x • G x) + -((b - a)⁻¹ • ∫ x in a..b, F x)) := by
      rw [neg_add, neg_neg, add_comm, sub_eq_add_neg]
    _ = _ := by rw [hFTC, neg_neg]

end Trace

section Energy

variable {J K E H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The square-sum product of the ball and shell fields and their first derivative slots.
The distinguished `none` slot is the field in each chart. -/
abbrev JoinedEnergyData (B S J K : Type*) :=
  WithLp 2 (PiLp 2 (fun _ : Option J ↦ B) × PiLp 2 (fun _ : Option K ↦ S))

/-- The bounded trace on the whole joined product, obtained from the shell
field and the shell radial derivative. -/
noncomputable def joinedShellTrace {a b : ℝ} [Fintype K] (h : a < b) (radial : K) :
    JoinedEnergyData E (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ] H :=
  (shellLeftTrace h).comp
    (((PiLp.proj (𝕜 := ℝ) 2 _ none).comp (WithLp.sndL 2 ℝ _ _)).prod
      ((PiLp.proj (𝕜 := ℝ) 2 _ (some radial)).comp (WithLp.sndL 2 ℝ _ _)))

/-- The derivative graph and the homogeneous Dirichlet condition, as the
intersection of the common-coordinate test kernels and the shell trace kernel. -/
def joinedDirichletEnergy {T : Type*} (test : T → E →L[ℝ] ℝ)
    (trace : E →L[ℝ] H) : Submodule ℝ E :=
  (⨅ t, (test t).ker) ⊓ trace.ker

omit [CompleteSpace E] [CompleteSpace H] in
/-- Membership means that every distributional derivative test vanishes and
the shell field has zero trace. -/
theorem mem_joinedDirichletEnergy {T : Type*} (test : T → E →L[ℝ] ℝ)
    (trace : E →L[ℝ] H) (u : E) :
    u ∈ joinedDirichletEnergy test trace ↔ (∀ t, test t u = 0) ∧ trace u = 0 := by
  simp [joinedDirichletEnergy]

omit [CompleteSpace E] [CompleteSpace H] in
/-- The zero-trace derivative graph is closed in the norm topology. -/
theorem isClosed_joinedDirichletEnergy {T : Type*} (test : T → E →L[ℝ] ℝ)
    (trace : E →L[ℝ] H) : IsClosed (joinedDirichletEnergy test trace : Set E) := by
  have heq : (joinedDirichletEnergy test trace : Set E) =
      (⋂ t, {u | test t u = 0}) ∩ {u | trace u = 0} := by
    ext u
    simp [mem_joinedDirichletEnergy]
  rw [heq]
  exact (isClosed_iInter fun t ↦ isClosed_eq (test t).continuous continuous_const).inter
    (isClosed_eq trace.continuous continuous_const)

omit [CompleteSpace E] [CompleteSpace H] in
/-- The same graph is closed in the weak topology on the product energy space. -/
theorem isClosed_weak_joinedDirichletEnergy {T : Type*} (test : T → E →L[ℝ] ℝ)
    (trace : E →L[ℝ] H) :
    IsClosed ((toWeakSpace ℝ E).symm ⁻¹' (joinedDirichletEnergy test trace : Set E)) := by
  have heq : (toWeakSpace ℝ E).symm ⁻¹' (joinedDirichletEnergy test trace : Set E) =
      (⋂ t, {u | WeakSpace.map (test t) u = 0}) ∩ {u | WeakSpace.map trace u = 0} := by
    ext u
    change ((toWeakSpace ℝ E).symm u ∈ joinedDirichletEnergy test trace) ↔ _
    rw [mem_joinedDirichletEnergy]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    have htest (t : T) : WeakSpace.map (test t) u =
        toWeakSpace ℝ ℝ (test t ((toWeakSpace ℝ E).symm u)) := WeakSpace.map_apply _ _
    have htr : WeakSpace.map trace u =
        toWeakSpace ℝ H (trace ((toWeakSpace ℝ E).symm u)) := WeakSpace.map_apply _ _
    simp only [htest, htr]
    constructor
    · rintro ⟨ht, htrace⟩
      exact ⟨fun t ↦ by rw [ht t, map_zero], by rw [htrace, map_zero]⟩
    · rintro ⟨ht, htrace⟩
      exact ⟨fun t ↦ (toWeakSpace ℝ ℝ).injective (by simpa only [map_zero] using ht t),
        (toWeakSpace ℝ H).injective (by simpa only [map_zero] using htrace)⟩
  rw [heq]
  exact (isClosed_iInter fun t ↦ isClosed_eq (WeakSpace.map (test t)).continuous
    continuous_const).inter (isClosed_eq (WeakSpace.map trace).continuous continuous_const)

omit [CompleteSpace E] [CompleteSpace H] in
/-- Weak limits of fields satisfying all derivative tests and the homogeneous
shell condition still belong to the Dirichlet energy space. -/
theorem mem_joinedDirichletEnergy_of_tendsto_weak {ι T : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → E} {x : E} (test : T → E →L[ℝ] ℝ) (trace : E →L[ℝ] H)
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hm : ∀ᶠ i in l, u i ∈ joinedDirichletEnergy test trace) :
    x ∈ joinedDirichletEnergy test trace := by
  have he := (isClosed_weak_joinedDirichletEnergy test trace).mem_of_tendsto hu
    (hm.mono fun i hi ↦ by
      change (toWeakSpace ℝ E).symm (toWeakSpace ℝ E (u i)) ∈ joinedDirichletEnergy test trace
      simpa only [LinearEquiv.symm_apply_apply] using hi)
  change (toWeakSpace ℝ E).symm (toWeakSpace ℝ E x) ∈ joinedDirichletEnergy test trace at he
  simpa only [LinearEquiv.symm_apply_apply] using he

private theorem tendsto_joined_test {ι : Type*} {l : Filter ι} {u : ι → E} {x : E}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (test : E →L[ℝ] ℝ) : Tendsto (fun i ↦ test (u i)) l (𝓝 (test x)) := by
  simpa using
    (tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply test hu) (1 : ℝ))

/-- Every fixed distributional equation test passes to the weak limit,
including tests that have support on both sides of the interface. The right
side is tested in the same chart and may also converge weakly. -/
theorem joined_equation_of_tendsto_weak {ι T : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → E} {x : E} {f : ι → H} {g : H}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hf : Tendsto (fun i ↦ toWeakSpace ℝ H (f i)) l (𝓝 (toWeakSpace ℝ H g)))
    (lhs : T → E →L[ℝ] ℝ) (rhs : T → H →L[ℝ] ℝ)
    (hEq : ∀ t, ∀ᶠ i in l, lhs t (u i) = rhs t (f i)) :
    ∀ t, lhs t x = rhs t g := by
  intro t
  exact tendsto_nhds_unique ((tendsto_joined_test hu (lhs t)).congr' (hEq t))
    (tendsto_joined_test hf (rhs t))

end Energy

section PhysicalChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
variable {I : Type*} [Fintype I] {ball : Set X}

/-- An interior test supported in a common physical coordinate chart.
Its support may meet the interface between the ball and the shell. -/
abbrev JoinedPhysicalTest (Ω : Set X) :=
  {φ : X → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- The local order-zero product in a common chart, with the two halves
measured on complementary subsets of the chart. -/
abbrev JoinedPhysicalEnergyData (μ : Measure X) (ball : Set X) (I : Type*) :=
  JoinedEnergyData (Lp ℝ 2 (μ.restrict ball)) (Lp ℝ 2 (μ.restrict ballᶜ)) I I

/-- Pair the sum of the two restrictions of one physical test with the
specified component of a joined field. -/
noncomputable def joinedPhysicalPairing (slot : Option I) {ψ : X → ℝ}
    (hψ : MemLp ψ 2 μ) : JoinedPhysicalEnergyData μ ball I →L[ℝ] ℝ :=
  ((innerSL ℝ ((hψ.restrict ball).toLp ψ)).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option I ↦ Lp ℝ 2 (μ.restrict ball)) slot).comp
        (WithLp.fstL 2 ℝ _ _))) +
    ((innerSL ℝ ((hψ.restrict ballᶜ).toLp ψ)).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option I ↦ Lp ℝ 2 (μ.restrict ballᶜ)) slot).comp
        (WithLp.sndL 2 ℝ _ _)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem inner_physical_test {ν : Measure X} {ψ u : X → ℝ}
    (hψ : MemLp ψ 2 ν) (hu : MemLp u 2 ν) :
    ⟪hψ.toLp ψ, hu.toLp u⟫_ℝ = ∫ z, u z * ψ z ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hψ, MemLp.coeFn_toLp hu] with z hz hzu
  simp only [hz, hzu, RCLike.inner_apply, conj_trivial]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [IsLocallyFiniteMeasure μ] [Fintype I] in
/-- The joint pairing is the physical integral for entries obtained by
restricting a single function in the common chart. -/
theorem joinedPhysicalPairing_eq_integral (hb : MeasurableSet ball)
    (slot : Option I) {ψ u : X → ℝ} (hψ : MemLp ψ 2 μ) (hu : MemLp u 2 μ)
    (U : JoinedPhysicalEnergyData μ ball I)
    (hball : U.fst slot = (hu.restrict ball).toLp u)
    (hshell : U.snd slot = (hu.restrict ballᶜ).toLp u) :
    joinedPhysicalPairing slot hψ U = ∫ z, u z * ψ z ∂μ := by
  change ⟪(hψ.restrict ball).toLp ψ, U.fst slot⟫_ℝ +
    ⟪(hψ.restrict ballᶜ).toLp ψ, U.snd slot⟫_ℝ = _
  rw [hball, hshell, inner_physical_test, inner_physical_test,
    ← integral_add_measure (f := fun z ↦ u z * ψ z)
      ((hu.restrict ball).integrable_mul (hψ.restrict ball))
      ((hu.restrict ballᶜ).integrable_mul (hψ.restrict ballᶜ)),
    Measure.restrict_add_restrict_compl hb]

/-- A compactly supported smooth physical test is square integrable. -/
theorem memLp_joinedPhysicalTest {Ω : Set X} (φ : JoinedPhysicalTest Ω) :
    MemLp φ.val 2 μ :=
  φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1

private theorem memLp_joinedPhysicalTest_deriv {Ω : Set X} (φ : JoinedPhysicalTest Ω) (v : X) :
    MemLp (fun x ↦ fderiv ℝ φ.val x v) 2 μ :=
  ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (φ.property.2.1.fderiv_apply (𝕜 := ℝ) v)

/-- Distributional differentiation along a common physical direction. The
test derivative is taken before restricting the test to either half. -/
noncomputable def joinedPhysicalDerivativeTest {Ω : Set X} (direction : I → X)
    (j : I) (φ : JoinedPhysicalTest Ω) : JoinedPhysicalEnergyData μ ball I →L[ℝ] ℝ :=
  joinedPhysicalPairing none (memLp_joinedPhysicalTest_deriv φ (direction j)) +
    joinedPhysicalPairing (some j) (memLp_joinedPhysicalTest φ)

omit [Fintype I] in
/-- On a smooth field in the common chart, integration by parts gives the
joint derivative identity for a test with support crossing the interface. -/
theorem joinedPhysicalDerivativeTest_eq_zero
    [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure μ]
    {Ω : Set X} (hb : MeasurableSet ball) (direction : I → X) (j : I)
    (φ : JoinedPhysicalTest Ω) {u : X → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : MemLp u 2 μ) (hd₂ : MemLp (fun x ↦ fderiv ℝ u x (direction j)) 2 μ)
    (U : JoinedPhysicalEnergyData μ ball I)
    (hball : U.fst none = (hu₂.restrict ball).toLp u)
    (hshell : U.snd none = (hu₂.restrict ballᶜ).toLp u)
    (hballD : U.fst (some j) = (hd₂.restrict ball).toLp _)
    (hshellD : U.snd (some j) = (hd₂.restrict ballᶜ).toLp _) :
    joinedPhysicalDerivativeTest direction j φ U = 0 := by
  change joinedPhysicalPairing none (memLp_joinedPhysicalTest_deriv φ (direction j)) U +
    joinedPhysicalPairing (some j) (memLp_joinedPhysicalTest φ) U = 0
  rw [joinedPhysicalPairing_eq_integral hb _ _ hu₂ U hball hshell,
    joinedPhysicalPairing_eq_integral hb _ _ hd₂ U hballD hshellD]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hd₂.integrable_mul (memLp_joinedPhysicalTest φ))
    (hu₂.integrable_mul (memLp_joinedPhysicalTest_deriv φ (direction j)))
    (hu₂.integrable_mul (memLp_joinedPhysicalTest φ))
    (fun x _ ↦ hu x) (fun x _ ↦ φ.property.1.differentiable (by simp) x), neg_add_cancel]

/-- A limit of derivative identities in the common physical chart has the
same distributional derivatives, including against crossing tests. -/
theorem joinedPhysicalDerivativeTest_eq_zero_of_tendsto_weak {ι : Type*}
    {l : Filter ι} [l.NeBot] {Ω : Set X} (direction : I → X)
    {U : ι → JoinedPhysicalEnergyData μ ball I} {u : JoinedPhysicalEnergyData μ ball I}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ _ (U i)) l (𝓝 (toWeakSpace ℝ _ u)))
    (j : I) (φ : JoinedPhysicalTest Ω)
    (h : ∀ᶠ i in l, joinedPhysicalDerivativeTest direction j φ (U i) = 0) :
    joinedPhysicalDerivativeTest direction j φ u = 0 :=
  tendsto_nhds_unique (tendsto_joined_test hu (joinedPhysicalDerivativeTest direction j φ))
    (tendsto_const_nhds.congr' (h.mono fun _ hi ↦ hi.symm))


/-- The common-coordinate test for a divergence-form equation with
principal coefficients `A i j` and lower-order coefficients `c`.
The directions are constant vectors in the physical coordinate chart. -/
noncomputable def joinedPhysicalOperatorTest {Ω : Set X} (direction : I → X)
    (A : I → I → X → ℝ) (c : Option I → X → ℝ)
    (hA : ∀ i j, Continuous (A i j)) (hc : ∀ j, Continuous (c j))
    (φ : JoinedPhysicalTest Ω) : JoinedPhysicalEnergyData μ ball I →L[ℝ] ℝ :=
  (∑ j, joinedPhysicalPairing j
    (((hc j).mul φ.property.1.continuous).memLp_of_hasCompactSupport
      φ.property.2.1.mul_left)) -
  ∑ i, ∑ j, joinedPhysicalPairing (some j)
    (((hA i j).mul
      ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).memLp_of_hasCompactSupport
        (φ.property.2.1.fderiv_apply (𝕜 := ℝ) (direction i)).mul_left)


/-- A matched classical solution gives the common-coordinate distributional
equation. The fluxes are smooth across the interface, and the equation is
integrated once in each of their divergence directions. -/
theorem joinedPhysicalOperatorTest_eq_of_classical
    [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure μ] {Ω : Set X}
    (hb : MeasurableSet ball) (direction : I → X)
    (A : I → I → X → ℝ) (c : Option I → X → ℝ)
    (hA : ∀ i j, Continuous (A i j)) (hc : ∀ j, Continuous (c j))
    (φ : JoinedPhysicalTest Ω) (w : Option I → X → ℝ)
    (hw : ∀ j, MemLp (w j) 2 μ)
    (hflux : ∀ i j, ContDiff ℝ 1 (fun z ↦ A i j z * w (some j) z))
    (U : JoinedPhysicalEnergyData μ ball I)
    (hball : ∀ j, U.fst j = ((hw j).restrict ball).toLp (w j))
    (hshell : ∀ j, U.snd j = ((hw j).restrict ballᶜ).toLp (w j))
    {f : X → ℝ} (hf : MemLp f 2 μ)
    (hEq : ∀ z, f z = (∑ j, c j z * w j z) +
      ∑ i, ∑ j, fderiv ℝ (fun x ↦ A i j x * w (some j) x) z (direction i)) :
    joinedPhysicalOperatorTest direction A c hA hc φ U =
      ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, hf.toLp f⟫_ℝ := by
  classical
  let V (i j : I) (z : X) := A i j z * w (some j) z
  have hφd (i : I) : Continuous (fun z ↦ fderiv ℝ φ.val z (direction i)) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlower₂ (j : Option I) : MemLp (fun z ↦ c j z * φ.val z) 2 μ :=
    ((hc j).mul φ.property.1.continuous).memLp_of_hasCompactSupport φ.property.2.1.mul_left
  have hprincipal₂ (i j : I) :
      MemLp (fun z ↦ A i j z * fderiv ℝ φ.val z (direction i)) 2 μ :=
    ((hA i j).mul (hφd i)).memLp_of_hasCompactSupport
      (φ.property.2.1.fderiv_apply (𝕜 := ℝ) (direction i)).mul_left
  have hlower (j : Option I) : Integrable (fun z ↦ w j z * (c j z * φ.val z)) μ :=
    (hw j).integrable_mul (hlower₂ j)
  have hdiv (i j : I) :
      Integrable (fun z ↦ fderiv ℝ (V i j) z (direction i) * φ.val z) μ :=
    (((hflux i j).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.1.mul_left
  have hparts (i j : I) :
      -(∫ z, w (some j) z * (A i j z * fderiv ℝ φ.val z (direction i)) ∂μ) =
        ∫ z, fderiv ℝ (V i j) z (direction i) * φ.val z ∂μ := by
    rw [show (∫ z, w (some j) z * (A i j z * fderiv ℝ φ.val z (direction i)) ∂μ) =
        ∫ z, V i j z * fderiv ℝ φ.val z (direction i) ∂μ from
      integral_congr_ae (ae_of_all _ fun z ↦ by simp only [V]; ring)]
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hdiv i j)
      (((hflux i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
        (φ.property.2.1.fderiv_apply (𝕜 := ℝ) (direction i)).mul_left)
      (((hflux i j).continuous.mul φ.property.1.continuous).integrable_of_hasCompactSupport
        φ.property.2.1.mul_left)
      (fun x _ ↦ (hflux i j).differentiable (by simp) x)
      (fun x _ ↦ φ.property.1.differentiable (by simp) x), neg_neg]
  rw [inner_physical_test, joinedPhysicalOperatorTest]
  simp only [FunLike.coe_sub, Pi.sub_apply, _root_.sum_apply]
  simp_rw [joinedPhysicalPairing_eq_integral hb _ _ (hw _) U (hball _) (hshell _)]
  change (∑ j, ∫ z, w j z * (c j z * φ.val z) ∂μ) -
    (∑ i, ∑ j, ∫ z, w (some j) z * (A i j z * fderiv ℝ φ.val z (direction i)) ∂μ) = _
  have hfluxEq :
      -(∑ i, ∑ j, ∫ z, w (some j) z * (A i j z * fderiv ℝ φ.val z (direction i)) ∂μ) =
        ∑ i, ∑ j, ∫ z, fderiv ℝ (V i j) z (direction i) * φ.val z ∂μ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ hparts i j)
  rw [sub_eq_add_neg, hfluxEq]
  rw [← integral_finsetSum _ (fun i _ ↦ hlower i)]
  have hi (i : I) : Integrable (fun z ↦
      ∑ j, fderiv ℝ (V i j) z (direction i) * φ.val z) μ :=
    integrable_finsetSum _ (fun j _ ↦ hdiv i j)
  have hi_eq (i : I) :
      (∫ z, ∑ j, fderiv ℝ (V i j) z (direction i) * φ.val z ∂μ) =
        ∑ j, ∫ z, fderiv ℝ (V i j) z (direction i) * φ.val z ∂μ :=
    integral_finsetSum _ (fun j _ ↦ hdiv i j)
  simp only [← hi_eq]
  rw [← integral_finsetSum _ (fun i _ ↦ hi i),
    ← integral_add (integrable_finsetSum _ (fun j _ ↦ hlower j))
      (integrable_finsetSum _ (fun i _ ↦ hi i))]
  apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [hEq z, add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul, V]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The distributional equation in a common chart passes to the weak limit
of the energy fields and the sources, for every compactly supported test in
that chart. -/
theorem joinedPhysicalEquation_of_tendsto_weak {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set X} (direction : I → X)
    (A : I → I → X → ℝ) (c : Option I → X → ℝ)
    (hA : ∀ i j, Continuous (A i j)) (hc : ∀ j, Continuous (c j))
    {U : ι → JoinedPhysicalEnergyData μ ball I} {u : JoinedPhysicalEnergyData μ ball I}
    {F : ι → Lp ℝ 2 μ} {f : Lp ℝ 2 μ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ _ (U i)) l (𝓝 (toWeakSpace ℝ _ u)))
    (hf : Tendsto (fun i ↦ toWeakSpace ℝ _ (F i)) l (𝓝 (toWeakSpace ℝ _ f)))
    (hEq : ∀ φ : JoinedPhysicalTest Ω, ∀ᶠ i in l,
      joinedPhysicalOperatorTest direction A c hA hc φ (U i) =
        ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, F i⟫_ℝ) :
    ∀ φ : JoinedPhysicalTest Ω, joinedPhysicalOperatorTest direction A c hA hc φ u =
      ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, f⟫_ℝ :=
  joined_equation_of_tendsto_weak hu hf (joinedPhysicalOperatorTest direction A c hA hc)
    (fun φ ↦ innerSL ℝ ((memLp_joinedPhysicalTest φ).toLp φ.val)) hEq



/-- Weak limits of matched classical solutions solve the distributional
equation on every common-chart test. The classical data use a single
smooth flux on the two pieces of the chart. -/
theorem joinedPhysicalEquation_of_tendsto_weak_classical
    [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure μ]
    {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : Set X}
    (hb : MeasurableSet ball) (direction : I → X)
    (A : I → I → X → ℝ) (c : Option I → X → ℝ)
    (hA : ∀ i j, Continuous (A i j)) (hc : ∀ j, Continuous (c j))
    {U : ι → JoinedPhysicalEnergyData μ ball I} {u : JoinedPhysicalEnergyData μ ball I}
    {F : ι → X → ℝ} {f : Lp ℝ 2 μ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (U n)) l (𝓝 (toWeakSpace ℝ _ u)))
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hF n).toLp (F n))) l
      (𝓝 (toWeakSpace ℝ _ f)))
    (hclassical : ∀ᶠ n in l, ∃ (w : Option I → X → ℝ) (hw : ∀ j, MemLp (w j) 2 μ),
      (∀ i j, ContDiff ℝ 1 (fun z ↦ A i j z * w (some j) z)) ∧
      (∀ j, (U n).fst j = ((hw j).restrict ball).toLp (w j)) ∧
      (∀ j, (U n).snd j = ((hw j).restrict ballᶜ).toLp (w j)) ∧
      ∀ z, F n z = (∑ j, c j z * w j z) +
        ∑ i, ∑ j, fderiv ℝ (fun x ↦ A i j x * w (some j) x) z (direction i)) :
    ∀ φ : JoinedPhysicalTest Ω, joinedPhysicalOperatorTest direction A c hA hc φ u =
      ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, f⟫_ℝ := by
  apply joinedPhysicalEquation_of_tendsto_weak direction A c hA hc hu hf
  intro φ
  filter_upwards [hclassical] with n hn
  obtain ⟨w, hw, hflux, hball, hshell, hEq⟩ := hn
  exact joinedPhysicalOperatorTest_eq_of_classical hb direction A c hA hc φ w hw hflux
    (U n) hball hshell (hF n) hEq


/-- The order-zero Dirichlet energy space in a common physical chart.
The chart map reads the native ball and shell components in those
coordinates. The boundary trace uses the native shell radial derivative. -/
noncomputable def joinedChartDirichletEnergy
    {B H J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (radial : K) {Ω : Set X}
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData μ ball I) (direction : I → X) :
    Submodule ℝ (JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K) :=
  joinedDirichletEnergy (fun p : I × JoinedPhysicalTest Ω ↦
    (joinedPhysicalDerivativeTest direction p.1 p.2).comp chart) (joinedShellTrace hab radial)


omit [Fintype I] in
/-- The native energy data satisfy the common physical derivative identities
and have vanishing left shell trace precisely when they lie in the
Dirichlet energy subspace. -/
theorem mem_joinedChartDirichletEnergy
    {B H J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (radial : K) (Ω : Set X)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData μ ball I) (direction : I → X)
    (U : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K) :
    U ∈ joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction ↔
      (∀ j (φ : JoinedPhysicalTest Ω), joinedPhysicalDerivativeTest direction j φ (chart U) = 0) ∧
      joinedShellTrace hab radial U = 0 := by
  rw [joinedChartDirichletEnergy, mem_joinedDirichletEnergy]
  constructor
  · rintro ⟨htest, htrace⟩
    exact ⟨fun j φ ↦ htest (j, φ), htrace⟩
  · rintro ⟨htest, htrace⟩
    exact ⟨fun p ↦ htest p.1 p.2, htrace⟩

omit [Fintype I] in
/-- The common-chart Dirichlet energy space is weakly closed in the product. -/
theorem isClosed_weak_joinedChartDirichletEnergy
    {B H J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (radial : K) (Ω : Set X)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData μ ball I) (direction : I → X) :
    IsClosed ((toWeakSpace ℝ (JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K)).symm ⁻¹'
      (↑(joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction) :
        Set (JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K))) := by
  rw [joinedChartDirichletEnergy]
  exact isClosed_weak_joinedDirichletEnergy _ _

end PhysicalChart

/-- In the overlap the radial operator and the acoustic source have the same
conversion factor after undoing the ball conjugation by `d * A_b`.
The scalars `B` and `O` are the acoustic residuals before division or
multiplication by their perturbation scales. -/
theorem joined_overlap_operator_source {ε ℓ α r d B O : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hd : d ≠ 0) (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hclock : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere)
    (hres : B = (2 * α * radialKappa α (ε ^ 2 * ℓ) (ξ r)) * O) :
    let κ := radialKappa α (ε ^ 2 * ℓ) (ξ r)
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u ↦ radialA α (v (ξ u)))
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let f := outerOrbitFields (radialOuterRadius ε ℓ α) Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) (F ∘ X)
      (fun u θ' y' ↦ -(2 * c.P (X u) / ε) * U (X u) θ' y')
      (fun u θ' y' ↦ V (X u) θ' y' / ε) θ y
    OuterHasDerivatives c f (X r) 0 →
      c.operator f (X r) 0 - d * ε * O =
        (d * ε ^ 2 / (4 * κ)) * (b.operator g r 0 / (d * radialA α (v (ξ r))) - B / (α * ε / 2)) := by
  intro κ c b X f g hjet
  obtain ⟨_, hP, hPpos, _, _⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical
  have hκ : κ ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hphysical)
  have hrad : c.operator f (X r) 0 = ε ^ 2 / (4 * c.P (X r)) * b.operator g r 0 :=
    radial_outer_operator_eq_scaled_ball hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical hclock
      Ω F U V θ y hjet
  have hphys : c.P (X r) = κ * radialA α (v (ξ r)) := hP
  have hA : radialA α (v (ξ r)) ≠ 0 := by
    intro hz
    have hp : 0 < c.P (X r) := hPpos
    rw [hphys, hz, mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hconverted : c.operator f (X r) 0 =
      (d * ε ^ 2 / (4 * κ)) * (b.operator g r 0 / (d * radialA α (v (ξ r)))) := by
    rw [hrad, hphys]
    field_simp [hA, hd, hκ]
  rw [hconverted, acoustic_overlap_source_factor hα.ne' hε.ne' hκ hres, mul_sub]

end NLW

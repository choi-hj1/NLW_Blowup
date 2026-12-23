module

public import NLW.Radial.JoinedFullDomainForm
public import NLW.Radial.JoinedWeakUniqueness

import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedEnergyClosure
import all NLW.Radial.JoinedPhysicalModalReadback
import all NLW.Radial.JoinedPhysicalModalPairings
import NLW.Radial.ModeForcingHarmonic
import all NLW.Radial.JoinedFullDomainForm

/-! # Compatible first jets for the native joined form

Section 5.6. The compatible space is obtained from smooth separated pairs, with the same value in
the native coordinates at the seam and zero exterior value. The core does not impose the equation or
a conormal condition. The radial and tangential slots are formed from these profiles before
completing in the physical energy norm.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

/-- One smooth separated joined field. The ball amplitude is the regular
quotient times the appropriate power of the radius. The same homogeneous
harmonic and real Fourier pair are used on the two sides. -/
structure JoinedSmoothJetMode (R a b : ℝ) where
  frequency : ℤ × ℤ
  degree : ℕ
  harmonic : Space → ℝ
  solid : IsSolidHarmonic degree harmonic
  ballQuotient : ℝ → ℂ
  shellValue : ℝ → ℂ
  ball_smooth : ContDiffOn ℝ ∞ ballQuotient (Icc (-R) R)
  ball_even : ∀ x ∈ Icc (-R) R, ballQuotient (-x) = ballQuotient x
  shell_smooth : ContDiffOn ℝ ∞ shellValue (Icc a b)
  seam : (R : ℂ) ^ degree * ballQuotient R = shellValue b
  outer : shellValue a = 0

namespace JoinedSmoothJetMode

variable {R a b : ℝ} (p : JoinedSmoothJetMode R a b)

/-- Unweighted physical ball amplitude, before forming its first jet. -/
noncomputable def ballValue (x : ℝ) : ℂ := (x : ℂ) ^ p.degree * p.ballQuotient x

private theorem ballValue_smooth (hR : 0 < R) : ContDiffOn ℝ ∞ p.ballValue (Icc 0 R) :=
  (Complex.ofRealCLM.contDiff.pow _).contDiffOn.mul
    (p.ball_smooth.mono fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)

/-- The radial derivative of the physical ball amplitude. -/
noncomputable def ballRadial : ℝ → ℂ := derivWithin p.ballValue (Icc 0 R)

/-- The radial derivative of the native shell amplitude. -/
noncomputable def shellRadial : ℝ → ℂ := derivWithin p.shellValue (Icc a b)

private theorem ballRadial_continuousOn (hR : 0 < R) :
    ContinuousOn p.ballRadial (Icc 0 R) :=
  ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hR)).mp
    (p.ballValue_smooth hR)).2.continuousOn

private theorem shellRadial_continuousOn (hab : a < b) :
    ContinuousOn p.shellRadial (Icc a b) :=
  ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp
    p.shell_smooth).2.continuousOn

private theorem shellValue_hasDerivWithinAt (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivWithinAt p.shellValue (p.shellRadial x) (Icc a b) x :=
  ((p.shell_smooth.differentiableOn (by simp)) x hx).hasDerivWithinAt

local notation "BallMeasure[" r "," s "]" =>
  (Measure.prod (Measure.restrict volume (Ioc 0 r)) (joinedAngularArea s • outerTransverseMeasure))
local notation "Slice[" s "]" => (Lp ℝ 2 (joinedAngularArea s • outerTransverseMeasure))

/-- The physical transverse shell slice of a given complex amplitude. -/
noncomputable def shellSlice (S : ℝ) : ℂ →L[ℝ] Slice[S] :=
  joinedShellModalSlice S p.frequency p.solid.contDiff.continuous

private noncomputable def ballVector (ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ) :
    ℝ × (OuterTorus × UnitSphere) →
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  joinedBallModalEnergyVector ({()} : Finset Unit) S (fun _ => p.frequency)
    (fun _ => p.harmonic) (fun _ => p.ballValue) (fun _ => p.ballRadial)
    (fun _ x => Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * p.ballValue x)

private theorem ballVector_memLp (ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ) (hR : 0 < R) :
    MemLp (p.ballVector ε Ω S) 2 BallMeasure[R,S] := by
  obtain ⟨H, _⟩ := norm_joinedBallModalEnergyVector_toLp (S := S) (m := fun _ => p.frequency)
    (Y := fun _ => p.harmonic) (P := fun _ => p.ballValue) (J := fun _ => p.ballRadial)
    (V := fun _ x => Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * p.ballValue x)
    ({()} : Finset Unit) (fun _ _ => p.solid.contDiff)
    (fun _ _ => (p.ballValue_smooth hR).continuousOn)
    (fun _ _ => p.ballRadial_continuousOn hR)
    (fun _ _ => (p.ballValue_smooth hR).continuousOn.const_mul _)
  exact H

/-- Realization in the original physical slot product; no independent
velocity or angular slot is chosen in this construction. -/
noncomputable def jet (ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ) (hR : 0 < R) (hab : a < b) :
    JoinedPhysicalModalL2 R a b S :=
  let v := p.shellSlice S ∘ p.shellValue
  let d := p.shellSlice S ∘ p.shellRadial
  let w := p.shellSlice S ∘ (fun x =>
    Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * p.shellValue x)
  let g := joinedShellModalGradient S p.frequency p.solid.contDiff ∘ p.shellValue
  let hv := joined_shell_memLp_of_continuousOn
    ((p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn)
  let hd := joined_shell_memLp_of_continuousOn
    ((p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab))
  let hw := joined_shell_memLp_of_continuousOn
    ((p.shellSlice S).continuous.comp_continuousOn (p.shell_smooth.continuousOn.const_mul _))
  let hg := joined_shell_memLp_of_continuousOn
    ((joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn
      p.shell_smooth.continuousOn)
  WithLp.toLp 2 ((p.ballVector_memLp ε Ω S hR).toLp _,
    WithLp.toLp 2 (!₂[hv.toLp v, hd.toLp d, hw.toLp w], hg.toLp g))

end JoinedSmoothJetMode

section Completion

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Energy" => (JoinedPhysicalModalL2 R a b S)

private theorem continuous_constSMul_of_normedSpace (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : ContinuousConstSMul ℝ E :=
  inferInstance

local instance instContinuousConstSMulJoinedCompatibleSpace : ContinuousConstSMul ℝ Energy :=
  continuous_constSMul_of_normedSpace _

/-- Section 5.6: the compatible jet space is the physical energy closure of real finite sums of
smooth joined jets with matching values and homogeneous outer trace. -/
noncomputable def joinedCompatibleSpace (ε : ℝ) (Ω : ℝ × ℝ) (S' : ℝ)
    (hR : 0 < R) (hab : a < b) : Submodule ℝ (JoinedPhysicalModalL2 R a b S') :=
  (Submodule.span ℝ (Set.range fun p : JoinedSmoothJetMode R a b =>
    p.jet ε Ω S' hR hab)).topologicalClosure

/-- The compatible jet space is closed in the native energy norm. -/
theorem isClosed_joinedCompatibleSpace (hR : 0 < R) (hab : a < b) :
    IsClosed (joinedCompatibleSpace ε Ω S hR hab : Set Energy) :=
  isClosed_closure

/-- A smooth separated joined jet belongs to the compatible space. -/
theorem JoinedSmoothJetMode.jet_mem_joinedCompatibleSpace (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) : p.jet ε Ω S hR hab ∈ joinedCompatibleSpace ε Ω S hR hab :=
  subset_closure (Submodule.subset_span (Set.mem_range_self p))

/-- A bounded continuous linear test vanishing on smooth joined jets
vanishes on the entire compatible jet space. -/
theorem joinedCompatibleSpace_le_ker {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hR : 0 < R) (hab : a < b) (L : Energy →L[ℝ] H)
    (hL : ∀ p : JoinedSmoothJetMode R a b, L (p.jet ε Ω S hR hab) = 0) :
    joinedCompatibleSpace ε Ω S hR hab ≤ L.ker :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hL)) (isClosed_eq L.continuous continuous_const)

/-- Section 5.6: restriction of the native bilinear form to compatible fields and compatible tests.
-/
noncomputable def joinedCompatibleEnergyForm (hR : 0 < R) (hab : a < b)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    joinedCompatibleSpace ε Ω S hR hab →L[ℝ] joinedCompatibleSpace ε Ω S hR hab →L[ℝ] ℝ :=
  let i := (joinedCompatibleSpace ε Ω S hR hab).subtypeL
  (joinedFullDomainEnergyForm α v c hv hden hP hb hq).bilinearComp i i

end Completion

section ShellGraph

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Energy" => (JoinedPhysicalModalL2 R a b S)
local notation "Slice" => (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
local notation "τ" => (shellIntervalMeasure a b)

private theorem shellIntegral_toLp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {w : ℝ → ℝ} {F : ℝ → H} (hab : a ≤ b)
    (hw : MemLp w 2 τ) (hF : MemLp F 2 τ) :
    shellIntegral (hw.toLp w) (hF.toLp F) = ∫ x in a..b, w x • F x := by
  rw [shellIntegral_apply, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hw, MemLp.coeFn_toLp hF] with x hx hy
  rw [hx, hy]

private theorem JoinedSmoothJetMode.shellFTC (p : JoinedSmoothJetMode R a b) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ x in a..b, deriv w x • p.shellSlice S (p.shellValue x) +
      w x • p.shellSlice S (p.shellRadial x)) = w b • p.shellSlice S (p.shellValue b) := by
  let M := p.shellSlice S
  let F := M ∘ p.shellValue
  let G := M ∘ p.shellRadial
  have hF : ContinuousOn F (Icc a b) := M.continuous.comp_continuousOn p.shell_smooth.continuousOn
  have hG : ContinuousOn G (Icc a b) := M.continuous.comp_continuousOn
    (p.shellRadial_continuousOn hab)
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (G x) x :=
    (M.hasFDerivAt.comp_hasDerivWithinAt x
      (p.shellValue_hasDerivWithinAt x (Ioo_subset_Icc_self hx))).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
  have hi := (((hw.continuous_deriv le_rfl).continuousOn.smul hF).add
    (hw.continuous.continuousOn.smul hG)).intervalIntegrable_of_Icc (μ := volume) hab.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hw.continuous.continuousOn.smul hF)
    (fun x hx => ((hw.differentiable_one x).hasDerivAt.smul (hd x hx)).congr_deriv
      (add_comm _ _)) hi
  change (∫ x in a..b, deriv w x • F x + w x • G x) = w b • F b - w a • F a at h
  simpa only [F, M, G, Function.comp_apply, p.outer, map_zero, smul_zero, sub_zero] using h

/-- The shell value and radial derivative slots, tested against a smooth
weight and its derivative. This is a bounded transverse-valued functional. -/
noncomputable def joinedCompatibleShellRadialTest (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) :
    Energy →L[ℝ] Slice :=
  let hd := joined_shell_memLp_of_continuousOn (a := a) (b := b)
    (hw.continuous_deriv le_rfl).continuousOn
  let hv := joined_shell_memLp_of_continuousOn (a := a) (b := b) hw.continuous.continuousOn
  (shellIntegral (hd.toLp _) |>.comp (fullShellScalarSlot 0)) +
    (shellIntegral (hv.toLp _) |>.comp (fullShellScalarSlot 1))

private theorem JoinedSmoothJetMode.shellRadialTest_jet (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    joinedCompatibleShellRadialTest w hw (p.jet ε Ω S hR hab) =
      w b • p.shellSlice S (p.shellValue b) := by
  let F := p.shellSlice S ∘ p.shellValue
  let G := p.shellSlice S ∘ p.shellRadial
  have hF : ContinuousOn F (Icc a b) := (p.shellSlice S).continuous.comp_continuousOn
    p.shell_smooth.continuousOn
  have hG : ContinuousOn G (Icc a b) := (p.shellSlice S).continuous.comp_continuousOn
    (p.shellRadial_continuousOn hab)
  have hwF := (hw.continuous_deriv le_rfl).continuousOn.smul hF
  have hwG := hw.continuous.continuousOn.smul hG
  change shellIntegral _ ((joined_shell_memLp_of_continuousOn hF).toLp F) +
    shellIntegral _ ((joined_shell_memLp_of_continuousOn hG).toLp G) = _
  have hiF : IntervalIntegrable (fun x => deriv w x • F x) volume a b :=
    hwF.intervalIntegrable_of_Icc hab.le
  have hiG : IntervalIntegrable (fun x => w x • G x) volume a b :=
    hwG.intervalIntegrable_of_Icc hab.le
  rw [shellIntegral_toLp hab.le, shellIntegral_toLp hab.le, ← intervalIntegral.integral_add hiF hiG]
  exact p.shellFTC hab hw

/-- On compatible jets the shell radial slot is the distributional radial
 derivative of the shell value slot. In fact the left endpoint need not be
 excluded from the tests, because its trace is zero. -/
theorem joinedCompatibleShellRadialTest_eq_zero (hR : 0 < R) (hab : a < b)
    {u : Energy} (hu : u ∈ joinedCompatibleSpace ε Ω S hR hab)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwb : w b = 0) :
    joinedCompatibleShellRadialTest w hw u = 0 :=
  joinedCompatibleSpace_le_ker hR hab (joinedCompatibleShellRadialTest w hw)
    (fun p => by rw [p.shellRadialTest_jet hR hab hw, hwb, zero_smul]) hu

/-- The exterior trace of a compatible jet vanishes, for the very same
bounded trace map used by the physical inverse. -/
theorem joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace (hR : 0 < R)
    (hab : a < b) {u : Energy} (hu : u ∈ joinedCompatibleSpace ε Ω S hR hab) :
    joinedPhysicalModalTrace hab u = 0 := by
  let w : ℝ → ℝ := fun x => (b - x) / (b - a)
  have hw : ContDiff ℝ 1 w := (contDiff_const.sub contDiff_id).div_const _
  have hd : deriv w = fun _ => -(b - a)⁻¹ := by
    funext x
    simpa only [w, div_eq_mul_inv, Pi.sub_apply, id_eq, zero_sub, neg_mul, one_mul] using
      (((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const (b - a)).deriv
  have h := joinedCompatibleShellRadialTest_eq_zero hR hab hu hw (by simp [w])
  have h₁ : (joined_shell_memLp_of_continuousOn (a := a) (b := b)
      (hw.continuous_deriv le_rfl).continuousOn).toLp (deriv w) = -(b - a)⁻¹ • shellOne a b := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn (a := a) (b := b)
      (hw.continuous_deriv le_rfl).continuousOn), Lp.coeFn_smul (-(b - a)⁻¹) (shellOne a b),
      MemLp.coeFn_toLp (memLp_const (μ := τ) (p := 2) (1 : ℝ))] with x hx hs ho
    rw [hx, hs]
    change deriv w x = -(b - a)⁻¹ * shellOne a b x
    rw [show shellOne a b x = 1 from ho, hd, mul_one]
  change shellIntegral _ (fullShellScalarSlot 0 u) + shellIntegral _ (fullShellScalarSlot 1 u) = 0 at h
  rw [h₁] at h
  change (b - a)⁻¹ • shellIntegral (shellOne a b) (fullShellScalarSlot 0 u) -
    shellIntegral (shellRamp hab) (fullShellScalarSlot 1 u) = 0
  have he : shellIntegral (-(b - a)⁻¹ • shellOne a b) (fullShellScalarSlot 0 u) =
      -(b - a)⁻¹ • shellIntegral (shellOne a b) (fullShellScalarSlot 0 u) := by
    exact congrArg (fun L : JoinedPhysicalShellScalarL2 a b S →L[ℝ] Slice =>
      L (fullShellScalarSlot 0 u))
      (((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing τ 2 2).map_smul (-(b - a)⁻¹) (shellOne a b))
  change shellIntegral _ (fullShellScalarSlot 0 u) +
    shellIntegral (shellRamp hab) (fullShellScalarSlot 1 u) = 0 at h
  rw [he, neg_smul] at h
  exact sub_eq_zero.mpr (neg_add_eq_zero.mp h)

end ShellGraph

section BallGraph

variable {ε R a b S u : ℝ} {Ω : ℝ × ℝ}
local notation "Energy" => (JoinedPhysicalModalL2 R a b S)
local notation "Tr" => (OuterTorus × UnitSphere)
local notation "ν" => (joinedAngularArea S • outerTransverseMeasure)
local notation "Slice" => (Lp ℝ 2 ν)
local instance instCompactSpaceSphereJoinedCompatibleSpace : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private noncomputable def ballRadialWeights (k : C(Tr, ℝ)) (w : ℝ → ℝ) (z : ℝ × Tr) : Fin 3 → ℝ :=
  ![w z.1 * k z.2, 0, deriv w z.1 * k z.2]

private theorem continuousOn_ballRadialWeights (k : C(Tr, ℝ)) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (i : Fin 3) :
    ContinuousOn (fun z : ℝ × Tr => ballRadialWeights k w z i) (Icc u R ×ˢ univ) := by
  fin_cases i
  · exact ((hw.continuous.comp continuous_fst).mul (k.continuous.comp continuous_snd)).continuousOn
  · exact continuousOn_const
  · exact (((hw.continuous_deriv le_rfl).comp continuous_fst).mul
      (k.continuous.comp continuous_snd)).continuousOn

/-- The derivative test on a ball collar in native radius, with the
hyperbolic scale cancelled. It is bounded for collars away from the axis. -/
noncomputable def joinedCompatibleBallRadialTest (hu : 0 < u) (k : C(Tr, ℝ))
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) : Energy →L[ℝ] ℝ :=
  joinedBallCollarEnergyPairing hu.le
    (continuousOn_joinedBallScalarCollarTest (S := S) hu (continuousOn_ballRadialWeights k hw))

private theorem JoinedSmoothJetMode.ballRadialTest_jet_integral (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hu : 0 < u) (hS : S ≠ 0)
    (k : C(Tr, ℝ)) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    let M := fun (q : Tr) c => matchedTorusPair p.frequency q.1 (p.harmonic q.2) c
    joinedCompatibleBallRadialTest hu k w hw (p.jet ε Ω S hR hab) =
      ∫ z : ℝ × Tr, w z.1 * k z.2 * M z.2 (p.ballRadial z.1) +
        deriv w z.1 * k z.2 * M z.2 (p.ballValue z.1)
          ∂((volume.restrict (Ioc u R)).prod ν) := by
  intro M
  unfold joinedCompatibleBallRadialTest joinedBallCollarEnergyPairing
  let hk := ball_collar_memLp (R := R) (S := S) hu.le
    (continuousOn_joinedBallScalarCollarTest (S := S) hu (continuousOn_ballRadialWeights k hw))
  have hj := p.ballVector_memLp ε Ω S hR
  change ⟪hk.toLp _, hj.toLp _⟫_ℝ = _
  rw [L2.inner_def]
  trans ∫ z, ⟪(Ioc u R ×ˢ univ).indicator (joinedBallScalarCollarTest S (ballRadialWeights k w)) z,
    p.ballVector ε Ω S z⟫_ℝ ∂((volume.restrict (Ioc 0 R)).prod ν)
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hk, MemLp.coeFn_toLp hj] with z hz hJ
    rw [hz, hJ]
  rw [integral_ball_collar_inner hu.le]
  apply integral_congr_ae
  filter_upwards [joined_strip_ae_mem u R (joinedAngularArea S)] with z hz
  have h := inner_joinedBallScalarCollarTest () (S := S) (m := fun _ => p.frequency)
    (Y := fun _ => p.harmonic) (P := fun _ => p.ballValue) (J := fun _ => p.ballRadial)
    (V := fun _ x => Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * p.ballValue x)
    (w := ballRadialWeights k w) hS (hu.trans hz.1)
  simpa only [JoinedSmoothJetMode.ballVector, ballRadialWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    zero_mul, add_zero, M] using h

private theorem ballRadialFTC {w F J : ℝ → ℝ} {k : ℝ} (huR : u ≤ R)
    (hw : ContDiff ℝ 1 w) (hwu : w u = 0) (hcF : ContinuousOn F (Icc u R))
    (hcJ : ContinuousOn J (Icc u R)) (hd : ∀ x ∈ Ioo u R, HasDerivAt F (J x) x) :
    (∫ x in u..R, w x * k * J x + deriv w x * k * F x) = k * (w R * F R) := by
  have hck : ContinuousOn (fun x => w x * k * J x) (Icc u R) :=
    (hw.continuous.mul continuous_const).continuousOn.mul hcJ
  have hdk : ContinuousOn (fun x => deriv w x * k * F x) (Icc u R) :=
    ((hw.continuous_deriv le_rfl).mul continuous_const).continuousOn.mul hcF
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huR
    ((hw.continuous.mul continuous_const).continuousOn.mul hcF) (fun x hx =>
      (((hw.differentiable_one x).hasDerivAt.mul_const k).mul (hd x hx)).congr_deriv
        (add_comm _ _)) ((hck.add hdk).intervalIntegrable_of_Icc huR)
  change _ = w R * k * F R - w u * k * F u at he
  rw [he, hwu, zero_mul, zero_mul, sub_zero, mul_comm (w R) k, mul_assoc]

private theorem JoinedSmoothJetMode.ballRadialTest_jet_boundary (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hu : 0 < u) (huR : u ≤ R) (hS : S ≠ 0)
    (k : C(Tr, ℝ)) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwu : w u = 0) :
    joinedCompatibleBallRadialTest hu k w hw (p.jet ε Ω S hR hab) =
      ∫ q : Tr, k q * (w R * matchedTorusPair p.frequency q.1 (p.harmonic q.2) (p.ballValue R)) ∂ν := by
  rw [p.ballRadialTest_jet_integral hR hab hu hS k hw]
  let ι := ({()} : Finset Unit)
  let m := fun _ : Unit => p.frequency
  let Y := fun _ : Unit => p.harmonic
  let M := fun (q : Tr) c => matchedTorusPair p.frequency q.1 (p.harmonic q.2) c
  let J := fun z : ℝ × Tr => M z.2 (p.ballRadial z.1)
  let F := fun z : ℝ × Tr => M z.2 (p.ballValue z.1)
  have hsub : Icc u R ⊆ Icc 0 R := Icc_subset_Icc_left hu.le
  have hJ : ContinuousOn J (Icc u R ×ˢ univ) := by
    simpa only [J, M, ι, m, Y, joinedModalTrace, Finset.sum_singleton] using
      (continuousOn_joinedModalTrace ι (m := m) (Y := Y) (u := fun _ => p.ballRadial)
        (fun _ _ => p.solid.contDiff.continuous) (fun _ _ => (p.ballRadial_continuousOn hR).mono hsub))
  have hF : ContinuousOn F (Icc u R ×ˢ univ) := by
    simpa only [F, M, ι, m, Y, joinedModalTrace, Finset.sum_singleton] using
      (continuousOn_joinedModalTrace ι (m := m) (Y := Y) (u := fun _ => p.ballValue)
        (fun _ _ => p.solid.contDiff.continuous) (fun _ _ => (p.ballValue_smooth hR).continuousOn.mono hsub))
  have hwJ := ((hw.continuous.comp continuous_fst).mul (k.continuous.comp continuous_snd)).continuousOn.mul hJ
  have hdF := (((hw.continuous_deriv le_rfl).comp continuous_fst).mul
      (k.continuous.comp continuous_snd)).continuousOn.mul hF
  have hcontinuous : ContinuousOn (fun z : ℝ × Tr =>
      w z.1 * k z.2 * J z + deriv w z.1 * k z.2 * F z) (Icc u R ×ˢ univ) := hwJ.add hdF
  change (∫ z : ℝ × Tr, w z.1 * k z.2 * J z + deriv w z.1 * k z.2 * F z
    ∂((volume.restrict (Ioc u R)).prod ν)) = _
  rw [integral_prod_symm _ (joined_compact_strip_integrable (joinedAngularArea S) hcontinuous)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  change (∫ x in Ioc u R, w x * k q * J (x,q) + deriv w x * k q * F (x,q)) = _
  rw [← intervalIntegral.integral_of_le huR]
  have hcJ : ContinuousOn (fun x => J (x,q)) (Icc u R) :=
    hJ.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, mem_univ _⟩
  have hcF : ContinuousOn (fun x => F (x,q)) (Icc u R) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, mem_univ _⟩
  have hd (x : ℝ) (hx : x ∈ Ioo u R) : HasDerivAt (fun x => F (x,q)) (J (x,q)) x := by
    -- Pointwise reconstruction is real linear in the amplitude.
    let T : ℂ →L[ℝ] ℝ := (Complex.reCLM.comp
      (ContinuousLinearMap.mul ℝ ℂ (ballTimeCharacter p.frequency q.1))).smulRight
        (p.harmonic q.2 * 2)
    have hT (c : ℂ) : T c = M q c := by
      simp only [T, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', Complex.reCLM_apply, smul_eq_mul, M, matchedTorusPair]
      ring
    simp only [F, J, ← hT]
    exact T.hasFDerivAt.comp_hasDerivAt x
      (((p.ballValue_smooth hR).differentiableOn (by simp) x
        (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Ioo_subset_Icc_self.trans hsub)))
  exact ballRadialFTC huR hw hwu hcF hcJ hd

/-- Interior radial integration by parts on every compact collar of the
ball away from the center. The radial slot is tested against the derivative
of the unweighted value, not the derivative of its hyperbolic scale. -/
theorem joinedCompatibleBallRadialTest_eq_zero (hR : 0 < R) (hab : a < b)
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (hu : 0 < u) (huR : u ≤ R) (hS : S ≠ 0) (k : C(Tr, ℝ)) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwu : w u = 0) (hwR : w R = 0) :
    joinedCompatibleBallRadialTest hu k w hw z = 0 :=
  joinedCompatibleSpace_le_ker hR hab (joinedCompatibleBallRadialTest hu k w hw)
    (fun p => by rw [p.ballRadialTest_jet_boundary hR hab hu huR hS k hw hwu];
                 simp only [hwR, zero_mul, mul_zero, integral_zero]) hz

/-- The seam trace from the ball, tested against `k`, equals the shell
trace tested against the same `k`. Choosing the shell weight one reads the
right endpoint by integrating the radial slot from the zero outer end. -/
theorem joinedCompatibleSeam_eq (hR : 0 < R) (hab : a < b)
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (hu : 0 < u) (huR : u ≤ R) (hS : S ≠ 0) (k : C(Tr, ℝ)) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwu : w u = 0) (hwR : w R = 1) :
    joinedCompatibleBallRadialTest hu k w hw z =
      ⟪ContinuousMap.toLp 2 ν ℝ k,
        joinedCompatibleShellRadialTest (fun _ => 1) contDiff_const z⟫_ℝ := by
  let t : Energy →L[ℝ] ℝ := (innerSL ℝ (ContinuousMap.toLp 2 ν ℝ k)).comp
    (joinedCompatibleShellRadialTest (fun _ => 1) contDiff_const)
  apply sub_eq_zero.mp
  change (joinedCompatibleBallRadialTest (R := R) (a := a) (b := b) (S := S) hu k w hw - t) z = 0
  refine joinedCompatibleSpace_le_ker hR hab _ (fun p => ?_) hz
  change joinedCompatibleBallRadialTest hu k w hw (p.jet ε Ω S hR hab) -
    ⟪ContinuousMap.toLp 2 ν ℝ k, joinedCompatibleShellRadialTest (fun _ => 1) contDiff_const
      (p.jet ε Ω S hR hab)⟫_ℝ = 0
  rw [p.ballRadialTest_jet_boundary hR hab hu huR hS k hw hwu, p.shellRadialTest_jet, hwR]
  simp only [one_mul, one_smul, L2.inner_def]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν k,
    joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous (p.shellValue b)] with q hq hqp
  change (p.shellSlice S (p.shellValue b) : Tr → ℝ) q = _ at hqp
  rw [hq, hqp, Real.inner_apply]
  rw [JoinedSmoothJetMode.ballValue, p.seam]

end BallGraph

section AngularOrthogonality

local notation "Tr" => (OuterTorus × UnitSphere)
local instance instCompactSpaceSphereOrthogonalityJoinedCompatibleSpace : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem integral_solidHarmonic_mul_eq_zero {j l : ℕ} {Y Z : Space → ℝ}
    (hY : IsSolidHarmonic j Y) (hZ : IsSolidHarmonic l Z) (hne : j ≠ l) :
    (∫ y : UnitSphere, Y y * Z y ∂sphereProb) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simpa only [mul_comm] using integral_mul_homogeneous_eq_zero_of_harmonic hlt hZ.contDiff
      hZ.homogeneous hZ.laplacian_eq_zero hY.contDiff hY.homogeneous
  · exact integral_mul_homogeneous_eq_zero_of_harmonic hlt hY.contDiff hY.homogeneous
      hY.laplacian_eq_zero hZ.contDiff hZ.homogeneous

private theorem integral_rotationGradient_inner_eq_zero (S : ℝ) {j l : ℕ} {Y Z : Space → ℝ}
    (hY : IsSolidHarmonic j Y) (hZ : IsSolidHarmonic l Z) (hne : j ≠ l) :
    (∫ y : UnitSphere, ⟪outerRotationGradient S Y y, outerRotationGradient S Z y⟫_ℝ
      ∂sphereProb) = 0 := by
  have hL (y : UnitSphere) : sphereLaplacian (fun z : UnitSphere => Z z) y =
      -((l : ℝ) * (l + 1)) * Z y := by
    rw [sphereLaplacian_restrict hZ.contDiff, sphericalLaplaceAt_of_homogeneous hZ.contDiff
      hZ.homogeneous, hZ.laplacian_eq_zero, zero_sub, neg_mul]
  have h := integral_mul_inv_sq_sphereLaplacian_weighted S (w := fun _ => 1)
    contDiff_const hY.contDiff hZ.contDiff
  have hconst (ij : Fin 3 × Fin 3) (y : Space) :
      scaledAngularWord S [ij] (fun _ => 1) y = 0 := by
    simp [scaledAngularWord, angularDerivative]
  simp only [hL, one_mul, hconst, zero_mul, mul_zero, Finset.sum_const_zero, integral_zero,
    sub_zero] at h
  simp_rw [show ∀ y : UnitSphere,
    Y y * ((S ^ 2)⁻¹ * (-((l : ℝ) * (l + 1)) * Z y)) =
      ((S ^ 2)⁻¹ * -((l : ℝ) * (l + 1))) * (Y y * Z y) from fun _ => by ring] at h
  rw [integral_const_mul, integral_solidHarmonic_mul_eq_zero hY hZ hne, mul_zero] at h
  have hzero := (mul_eq_zero.mp h.symm).resolve_left (by norm_num : -(1 / 2 : ℝ) ≠ 0)
  simp_rw [inner_outerRotationGradient, integral_const_mul, hzero, mul_zero]

private theorem integral_transverse_mul_eq_zero {A : OuterTorus → ℝ} {D : UnitSphere → ℝ}
    (h0 : (∫ y, D y ∂sphereProb) = 0) (S : ℝ) :
    (∫ q : Tr, A q.1 * D q.2 ∂(joinedAngularArea S • outerTransverseMeasure)) = 0 := by
  change (∫ q : Tr, A q.1 * D q.2 ∂((joinedAngularArea S : ℝ≥0∞) • outerTransverseMeasure)) = 0
  rw [integral_smul_measure, outerTransverseMeasure, integral_prod_mul, h0, mul_zero, smul_zero]

/-- At arbitrary modal amplitudes and even at coincident Fourier frequencies,
distinct spherical degrees have orthogonal native scalar slices. -/
theorem joinedShellModalSlice_inner_eq_zero_of_degree_ne {j l : ℕ} {Y Z : Space → ℝ}
    (hY : IsSolidHarmonic j Y) (hZ : IsSolidHarmonic l Z) (hne : j ≠ l)
    (S : ℝ) (m n : ℤ × ℤ) (c d : ℂ) :
    ⟪joinedShellModalSlice S m hY.contDiff.continuous c,
      joinedShellModalSlice S n hZ.contDiff.continuous d⟫_ℝ = 0 := by
  rw [L2.inner_def]
  trans ∫ q : Tr, (2 * (ballTimeCharacter m q.1 * c).re * (2 * (ballTimeCharacter n q.1 * d).re)) *
    (Y q.2 * Z q.2) ∂(joinedAngularArea S • outerTransverseMeasure)
  · apply integral_congr_ae
    filter_upwards [joinedShellModalSlice_ae_eq S m hY.contDiff.continuous c,
      joinedShellModalSlice_ae_eq S n hZ.contDiff.continuous d] with q hq hp
    rw [hq, hp, Real.inner_apply, matchedTorusPair, matchedTorusPair]
    ring
  · exact integral_transverse_mul_eq_zero
      (A := fun θ => 2 * (ballTimeCharacter m θ * c).re * (2 * (ballTimeCharacter n θ * d).re))
      (integral_solidHarmonic_mul_eq_zero hY hZ hne) S

/-- Different degrees also have orthogonal native rotation-gradient slices.
The normalization is the one of the native angular energy form. -/
theorem joinedShellModalGradient_inner_eq_zero_of_degree_ne {j l : ℕ} {Y Z : Space → ℝ}
    (hY : IsSolidHarmonic j Y) (hZ : IsSolidHarmonic l Z) (hne : j ≠ l)
    (S : ℝ) (m n : ℤ × ℤ) (c d : ℂ) :
    ⟪joinedShellModalGradient S m hY.contDiff c, joinedShellModalGradient S n hZ.contDiff d⟫_ℝ = 0 := by
  rw [L2.inner_def]
  trans ∫ q : Tr, (matchedTorusPair m q.1 1 c * matchedTorusPair n q.1 1 d) *
    ⟪outerRotationGradient S Y q.2, outerRotationGradient S Z q.2⟫_ℝ
      ∂(joinedAngularArea S • outerTransverseMeasure)
  · apply integral_congr_ae
    filter_upwards [joinedShellModalGradient_ae_eq S m hY.contDiff c,
      joinedShellModalGradient_ae_eq S n hZ.contDiff d] with q hq hp
    rw [hq, hp, outerRotationGradient_matchedTorusPair S m q.1 hY.contDiff,
      outerRotationGradient_matchedTorusPair S n q.1 hZ.contDiff, real_inner_smul_left,
      real_inner_smul_right, mul_assoc]
  · exact integral_transverse_mul_eq_zero
      (A := fun θ => matchedTorusPair m θ 1 c * matchedTorusPair n θ 1 d)
      (integral_rotationGradient_inner_eq_zero S hY hZ hne) S

section Slots

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "ν" => (joinedAngularArea S • outerTransverseMeasure)
local notation "μ" => (Measure.prod (volume.restrict (Ioc 0 R)) ν)
local notation "τ" => (shellIntervalMeasure a b)
local notation "Energy" => (JoinedPhysicalModalL2 R a b S)

private theorem mulEnergyCoeff_ae {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ρ : Measure X} {w : X → ℝ} (hw : MemLp w ∞ ρ)
    (f : Lp H 2 ρ) : mulEnergyCoeff hw f =ᵐ[ρ] fun x => w x • f x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder
    (r := 2) (hw.toLp w) f, MemLp.coeFn_toLp hw] with x hx hy
  change mulEnergyCoeff hw f x = _ at hx
  rw [hx, hy]
  rfl

private theorem inner_mulEnergyCoeff_eq_zero {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ρ : Measure X} {w : X → ℝ}
    (hw : MemLp w ∞ ρ) {f g : Lp H 2 ρ} {F G : X → H}
    (hf : f =ᵐ[ρ] F) (hg : g =ᵐ[ρ] G) (h0 : ∀ x, ⟪F x, G x⟫_ℝ = 0) :
    ⟪mulEnergyCoeff hw f, g⟫_ℝ = 0 := by
  have hz : (∫ _ : X, (0 : ℝ) ∂ρ) = 0 := integral_zero X ℝ
  rw [L2.inner_def, ← hz]
  apply integral_congr_ae
  filter_upwards [mulEnergyCoeff_ae hw f, hf, hg] with x hx hfx hgx
  rw [hx, hfx, hgx, real_inner_smul_left, h0, mul_zero]

private theorem inner_eq_zero_of_ae_cross {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ρ : Measure X}
    {f g : Lp H 2 ρ} {F G : X → H}
    (hf : f =ᵐ[ρ] F) (hg : g =ᵐ[ρ] G) (h0 : ∀ x, ⟪F x, G x⟫_ℝ = 0) :
    ⟪f, g⟫_ℝ = 0 := by
  have hz : (∫ _ : X, (0 : ℝ) ∂ρ) = 0 := integral_zero X ℝ
  rw [L2.inner_def, ← hz]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy, h0]

private noncomputable def JoinedSmoothJetMode.shellScalarAmplitude (p : JoinedSmoothJetMode R a b)
    (ε : ℝ) (Ω : ℝ × ℝ) (i : Fin 3) : ℝ → ℂ :=
  ![p.shellValue, p.shellRadial,
    fun x => Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * p.shellValue x] i

private theorem JoinedSmoothJetMode.shellScalar_ae (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (i : Fin 3) :
    fullShellScalarSlot i (p.jet ε Ω S hR hab) =ᵐ[τ]
      p.shellSlice S ∘ p.shellScalarAmplitude ε Ω i := by
  fin_cases i
  · exact MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn
      ((p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn))
  · exact MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn
      ((p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab)))
  · exact MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn
      ((p.shellSlice S).continuous.comp_continuousOn (p.shell_smooth.continuousOn.const_mul _)))

private theorem JoinedSmoothJetMode.shellGradient_ae (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) :
    fullShellAngularSlot (p.jet ε Ω S hR hab) =ᵐ[τ]
      joinedShellModalGradient S p.frequency p.solid.contDiff ∘ p.shellValue :=
  MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn
    ((joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn
      p.shell_smooth.continuousOn))

private theorem shellScalar_cross (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hne : p.degree ≠ q.degree) (i j : Fin 3) :
    ⟪fullShellScalarSlot i (p.jet ε Ω S hR hab), fullShellScalarSlot j (q.jet ε Ω S hR hab)⟫_ℝ = 0 :=
  inner_eq_zero_of_ae_cross (p.shellScalar_ae hR hab i) (q.shellScalar_ae hR hab j) fun _ =>
    joinedShellModalSlice_inner_eq_zero_of_degree_ne p.solid q.solid hne _ _ _ _ _

private theorem shellScalar_weighted_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (i j : Fin 3)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    ⟪mulShellCoeff hw (fullShellScalarSlot i (p.jet ε Ω S hR hab)),
      fullShellScalarSlot j (q.jet ε Ω S hR hab)⟫_ℝ = 0 :=
  inner_mulEnergyCoeff_eq_zero (shell_memLp_top hw)
    (p.shellScalar_ae hR hab i) (q.shellScalar_ae hR hab j) fun _ =>
    joinedShellModalSlice_inner_eq_zero_of_degree_ne p.solid q.solid hne _ _ _ _ _

private theorem shellGradient_cross (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hne : p.degree ≠ q.degree) :
    ⟪fullShellAngularSlot (p.jet ε Ω S hR hab), fullShellAngularSlot (q.jet ε Ω S hR hab)⟫_ℝ = 0 :=
  inner_eq_zero_of_ae_cross (p.shellGradient_ae hR hab) (q.shellGradient_ae hR hab) fun _ =>
    joinedShellModalGradient_inner_eq_zero_of_degree_ne p.solid q.solid hne _ _ _ _ _

private theorem shellGradient_weighted_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) :
    ⟪mulShellCoeff hw (fullShellAngularSlot (p.jet ε Ω S hR hab)),
      fullShellAngularSlot (q.jet ε Ω S hR hab)⟫_ℝ = 0 :=
  inner_mulEnergyCoeff_eq_zero (shell_memLp_top hw)
    (p.shellGradient_ae hR hab) (q.shellGradient_ae hR hab) fun _ =>
    joinedShellModalGradient_inner_eq_zero_of_degree_ne p.solid q.solid hne _ _ _ _ _

private theorem inner_eq_zero_of_ae_fiber_cross {X Z H : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : Measure X} {σ : Measure Z} [SFinite ρ] [SFinite σ] {f g : Lp H 2 (ρ.prod σ)} {F G : X × Z → H}
    (hf : f =ᵐ[ρ.prod σ] F) (hg : g =ᵐ[ρ.prod σ] G)
    (h0 : ∀ x, (∫ z, ⟪F (x,z), G (x,z)⟫_ℝ ∂σ) = 0) : ⟪f, g⟫_ℝ = 0 := by
  have he : (fun z => ⟪f z, g z⟫_ℝ) =ᵐ[ρ.prod σ] fun z => ⟪F z, G z⟫_ℝ := by
    filter_upwards [hf, hg] with z hz hw
    rw [hz, hw]
  rw [L2.inner_def, integral_congr_ae he, integral_prod _ ((L2.integrable_inner f g).congr he)]
  simp only [h0, integral_zero]

private noncomputable def JoinedSmoothJetMode.ballScalarAmplitude (p : JoinedSmoothJetMode R a b)
    (ε : ℝ) (Ω : ℝ × ℝ) (i : Fin 3) : ℝ → ℂ :=
  ![p.ballRadial, fun x => Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * p.ballValue x,
    p.ballValue] i

private theorem JoinedSmoothJetMode.ballScalar_ae (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (i : Fin 3) :
    fullBallScalarSlot i (p.jet ε Ω S hR hab) =ᵐ[μ] fun z =>
      S⁻¹ * Real.sinh z.1 * matchedTorusPair p.frequency z.2.1 (p.harmonic z.2.2)
        (p.ballScalarAmplitude ε Ω i z.1) := by
  let T := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3 × Fin 3)))
  let h := p.ballVector_memLp ε Ω S hR
  change T.compLpL 2 μ (h.toLp _) =ᵐ[μ] _
  filter_upwards [T.coeFn_compLpL (h.toLp _), MemLp.coeFn_toLp h] with z hz hzp
  rw [hz, hzp]
  fin_cases i <;> simp only [T, ContinuousLinearMap.comp_apply, PiLp.proj_apply, WithLp.fstL_apply,
    JoinedSmoothJetMode.ballVector, joinedBallModalEnergyVector, joinedModalTrace, Finset.sum_singleton,
    WithLp.smul_fst, WithLp.toLp_fst, PiLp.smul_apply, JoinedSmoothJetMode.ballScalarAmplitude,
    smul_eq_mul, mul_assoc] <;> rfl

private theorem JoinedSmoothJetMode.ballGradient_ae (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) :
    fullBallAngularSlot (p.jet ε Ω S hR hab) =ᵐ[μ] fun z =>
      S⁻¹ • outerRotationGradient 1
        (fun y => matchedTorusPair p.frequency z.2.1 (p.harmonic y) (p.ballValue z.1)) z.2.2 := by
  let T := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3 × Fin 3))
  let h := p.ballVector_memLp ε Ω S hR
  change T.compLpL 2 μ (h.toLp _) =ᵐ[μ] _
  filter_upwards [T.coeFn_compLpL (h.toLp _), MemLp.coeFn_toLp h] with z hz hzp
  rw [hz, hzp]
  simp only [T, WithLp.sndL_apply, JoinedSmoothJetMode.ballVector, joinedBallModalEnergyVector,
    WithLp.smul_snd, WithLp.toLp_snd]
  congr 2
  funext y
  simp only [joinedModalTrace, Finset.sum_singleton]

private theorem ballScalar_fiber_cross (p q : JoinedSmoothJetMode R a b) (hne : p.degree ≠ q.degree)
    (c d : ℂ) (t t' : ℝ) :
    (∫ z : Tr, ⟪t * matchedTorusPair p.frequency z.1 (p.harmonic z.2) c,
      t' * matchedTorusPair q.frequency z.1 (q.harmonic z.2) d⟫_ℝ ∂ν) = 0 := by
  trans ∫ z : Tr, (t * matchedTorusPair p.frequency z.1 1 c *
    (t' * matchedTorusPair q.frequency z.1 1 d)) * (p.harmonic z.2 * q.harmonic z.2) ∂ν
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by simp only [Real.inner_apply, matchedTorusPair, one_mul]; ring
  · exact integral_transverse_mul_eq_zero (A := fun θ => t * matchedTorusPair p.frequency θ 1 c *
      (t' * matchedTorusPair q.frequency θ 1 d))
      (integral_solidHarmonic_mul_eq_zero p.solid q.solid hne) S

private theorem ballGradient_fiber_cross (p q : JoinedSmoothJetMode R a b) (hne : p.degree ≠ q.degree)
    (c d : ℂ) (t t' : ℝ) :
    (∫ z : Tr, ⟪t • outerRotationGradient 1
        (fun y => matchedTorusPair p.frequency z.1 (p.harmonic y) c) z.2,
      t' • outerRotationGradient 1
        (fun y => matchedTorusPair q.frequency z.1 (q.harmonic y) d) z.2⟫_ℝ ∂ν) = 0 := by
  trans ∫ z : Tr, (t * matchedTorusPair p.frequency z.1 1 c *
    (t' * matchedTorusPair q.frequency z.1 1 d)) *
    ⟪outerRotationGradient 1 p.harmonic z.2, outerRotationGradient 1 q.harmonic z.2⟫_ℝ ∂ν
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [outerRotationGradient_matchedTorusPair 1 p.frequency z.1 p.solid.contDiff,
        outerRotationGradient_matchedTorusPair 1 q.frequency z.1 q.solid.contDiff,
        ← mul_smul, ← mul_smul, real_inner_smul_left, real_inner_smul_right]
      ring
  · exact integral_transverse_mul_eq_zero (A := fun θ => t * matchedTorusPair p.frequency θ 1 c *
      (t' * matchedTorusPair q.frequency θ 1 d))
      (integral_rotationGradient_inner_eq_zero 1 p.solid q.solid hne) S

private theorem ballScalar_weighted_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (i j : Fin 3)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 R)) :
    ⟪mulEnergyCoeff (ball_radial_memLp_top (S := S) hw) (fullBallScalarSlot i (p.jet ε Ω S hR hab)),
      fullBallScalarSlot j (q.jet ε Ω S hR hab)⟫_ℝ = 0 := by
  have he := mulEnergyCoeff_ae (ball_radial_memLp_top (S := S) hw)
      (fullBallScalarSlot i (p.jet ε Ω S hR hab))
  have hf : mulEnergyCoeff (ball_radial_memLp_top (S := S) hw)
      (fullBallScalarSlot i (p.jet ε Ω S hR hab)) =ᵐ[μ] fun z =>
        (w z.1 * (S⁻¹ * Real.sinh z.1)) * matchedTorusPair p.frequency z.2.1 (p.harmonic z.2.2)
          (p.ballScalarAmplitude ε Ω i z.1) := by
    filter_upwards [he, p.ballScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab i] with z hz hzp
    rw [hz, hzp, Function.comp_apply, smul_eq_mul, ← mul_assoc]
  refine inner_eq_zero_of_ae_fiber_cross hf (q.ballScalar_ae hR hab j) ?_
  intro x
  exact ballScalar_fiber_cross (S := S) p q hne
    (p.ballScalarAmplitude ε Ω i x) (q.ballScalarAmplitude ε Ω j x)
    (w x * (S⁻¹ * Real.sinh x)) (S⁻¹ * Real.sinh x)

private theorem ballGradient_cross (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hne : p.degree ≠ q.degree) :
    ⟪fullBallAngularSlot (p.jet ε Ω S hR hab), fullBallAngularSlot (q.jet ε Ω S hR hab)⟫_ℝ = 0 := by
  refine inner_eq_zero_of_ae_fiber_cross (p.ballGradient_ae hR hab) (q.ballGradient_ae hR hab) ?_
  intro x
  exact ballGradient_fiber_cross (S := S) p q hne (p.ballValue x) (q.ballValue x) S⁻¹ S⁻¹

private theorem ballEnergy_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (α : ℝ) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    joinedFullDomainBallEnergyForm α v hv hden (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = 0 := by
  let P := p.jet ε Ω S hR hab
  let Q := q.jet ε Ω S hR hab
  have hB (i j : Fin 3) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 R)) :
      weightedBallPair i j hw P Q = 0 := ballScalar_weighted_cross p q hR hab hne i j hw
  have hbG : ⟪fullBallAngularSlot P, fullBallAngularSlot Q⟫_ℝ = 0 :=
    ballGradient_cross p q hR hab hne
  change weightedBallPair 0 0 _ P Q + weightedBallPair 0 1 _ P Q +
    weightedBallPair 1 1 _ P Q + weightedBallPair 0 2 _ P Q +
    ⟪fullBallAngularSlot P, fullBallAngularSlot Q⟫_ℝ = 0
  rw [hB, hB, hB, hB, hbG]
  simp only [add_zero]

private theorem shellEnergy_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b)) (hq : ContinuousOn c.q (Icc a b)) :
    joinedFullDomainShellEnergyForm c hP hb hq (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = 0 := by
  let P := p.jet ε Ω S hR hab
  let Q := q.jet ε Ω S hR hab
  have hS₀ (i j : Fin 3) : ⟪fullShellScalarSlot i P, fullShellScalarSlot j Q⟫_ℝ = 0 :=
    shellScalar_cross p q hR hab hne i j
  have hS₁ (i j : Fin 3) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
      ⟪mulShellCoeff hw (fullShellScalarSlot i P), fullShellScalarSlot j Q⟫_ℝ = 0 :=
    shellScalar_weighted_cross p q hR hab hne i j hw
  have hS₂ : ⟪mulShellCoeff hb (fullShellAngularSlot P), fullShellAngularSlot Q⟫_ℝ = 0 :=
    shellGradient_weighted_cross p q hR hab hne hb
  change ⟪mulShellCoeff hP (fullShellScalarSlot 1 P), fullShellScalarSlot 1 Q⟫_ℝ +
    c.k * ⟪fullShellScalarSlot 1 P, fullShellScalarSlot 2 Q⟫_ℝ +
    (c.eps * c.B) * ⟪fullShellScalarSlot 1 P, fullShellScalarSlot 0 Q⟫_ℝ +
    (1 / 4 : ℝ) * ⟪mulShellCoeff hb (fullShellAngularSlot P), fullShellAngularSlot Q⟫_ℝ +
    ⟪mulShellCoeff hq (fullShellScalarSlot 0 P), fullShellScalarSlot 0 Q⟫_ℝ = 0
  rw [hS₁, hS₀, hS₀, hS₂, hS₁]
  simp only [mul_zero, add_zero]

private theorem interfaceEnergy_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (δ α vR : ℝ) :
    joinedFullDomainInterfaceForm δ α vR (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = 0 := by
  let P := p.jet ε Ω S hR hab
  let Q := q.jet ε Ω S hR hab
  have hS₀ (i j : Fin 3) : ⟪fullShellScalarSlot i P, fullShellScalarSlot j Q⟫_ℝ = 0 :=
    shellScalar_cross p q hR hab hne i j
  change radialConjugationLogRate α R *
    (⟪fullShellScalarSlot 1 P, fullShellScalarSlot 0 Q⟫_ℝ +
      ⟪fullShellScalarSlot 0 P, fullShellScalarSlot 1 Q⟫_ℝ) -
    (radialConjugationShiftRate α vR / δ) *
      (⟪fullShellScalarSlot 2 P, fullShellScalarSlot 1 Q⟫_ℝ -
        ⟪fullShellScalarSlot 1 P, fullShellScalarSlot 2 Q⟫_ℝ) = 0
  simp only [hS₀, add_zero, sub_zero, mul_zero]

/-- Distinct angular degrees do not couple in the native full-domain form,
including its interface correction. -/
theorem joinedFullDomainEnergyForm_jet_eq_zero_of_degree_ne
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    joinedFullDomainEnergyForm α v c hv hden hP hb hq (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = 0 := by
  let P := p.jet ε Ω S hR hab
  let Q := q.jet ε Ω S hR hab
  change (S ^ 2 / Real.sinh R ^ 2) * joinedFullDomainBallEnergyForm α v hv hden P Q +
    (2 / c.eps) * joinedFullDomainShellEnergyForm c hP hb hq P Q +
    joinedFullDomainInterfaceForm c.eps α (v R) P Q = 0
  rw [ballEnergy_cross p q hR hab hne, shellEnergy_cross p q hR hab hne,
    interfaceEnergy_cross p q hR hab hne]
  simp only [mul_zero, add_zero]

private theorem ballScalar_cross (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) (i j : Fin 3) :
    ⟪fullBallScalarSlot i (p.jet ε Ω S hR hab), fullBallScalarSlot j (q.jet ε Ω S hR hab)⟫_ℝ = 0 := by
  refine inner_eq_zero_of_ae_fiber_cross (p.ballScalar_ae hR hab i) (q.ballScalar_ae hR hab j) ?_
  intro x
  exact ballScalar_fiber_cross (S := S) p q hne
    (p.ballScalarAmplitude ε Ω i x) (q.ballScalarAmplitude ε Ω j x)
    (S⁻¹ * Real.sinh x) (S⁻¹ * Real.sinh x)

private theorem inner_joinedBall_slots (u v : Energy) :
    ⟪u.fst, v.fst⟫_ℝ = ∑ i : Fin 3, ⟪fullBallScalarSlot i u, fullBallScalarSlot i v⟫_ℝ +
      ⟪fullBallAngularSlot u, fullBallAngularSlot v⟫_ℝ := by
  let f (i : Fin 3) (z : ℝ × Tr) := ⟪fullBallScalarSlot i u z, fullBallScalarSlot i v z⟫_ℝ
  let g (z : ℝ × Tr) := ⟪fullBallAngularSlot u z, fullBallAngularSlot v z⟫_ℝ
  have hf (i : Fin 3) : Integrable (f i) μ := L2.integrable_inner _ _
  have hg : Integrable g μ := L2.integrable_inner _ _
  have hs (w : Energy) (i : Fin 3) : fullBallScalarSlot i w =ᵐ[μ] fun z => (w.fst z).fst i :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3 × Fin 3)))).coeFn_compLpL w.fst
  have ht (w : Energy) : fullBallAngularSlot w =ᵐ[μ] fun z => (w.fst z).snd :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3 × Fin 3))).coeFn_compLpL w.fst
  simp only [L2.inner_def]
  change (∫ z, ⟪u.fst z, v.fst z⟫_ℝ ∂μ) = (∑ i, ∫ z, f i z ∂μ) + ∫ z, g z ∂μ
  rw [← integral_finsetSum Finset.univ (fun i _ => hf i), ← integral_add
    (integrable_finsetSum _ (fun i _ => hf i)) hg]
  apply integral_congr_ae
  filter_upwards [Filter.eventually_all.mpr (hs u), Filter.eventually_all.mpr (hs v), ht u, ht v]
    with z hu hv hau hav
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  change _ = (∑ i, f i z) + g z
  unfold f g
  simp only [hu, hv, hau, hav]
  rfl

private theorem inner_jet_eq_zero_of_degree_ne (p q : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) (hne : p.degree ≠ q.degree) :
    ⟪p.jet ε Ω S hR hab, q.jet ε Ω S hR hab⟫_ℝ = 0 := by
  let P := p.jet ε Ω S hR hab
  let Q := q.jet ε Ω S hR hab
  change ⟪P, Q⟫_ℝ = 0
  rw [WithLp.prod_inner_apply]
  change ⟪P.fst, Q.fst⟫_ℝ + ⟪P.snd, Q.snd⟫_ℝ = 0
  rw [inner_joinedBall_slots, WithLp.prod_inner_apply, PiLp.inner_apply]
  change ((∑ i, ⟪fullBallScalarSlot i P, fullBallScalarSlot i Q⟫_ℝ) +
    ⟪fullBallAngularSlot P, fullBallAngularSlot Q⟫_ℝ) +
    ((∑ i, ⟪fullShellScalarSlot i P, fullShellScalarSlot i Q⟫_ℝ) +
      ⟪fullShellAngularSlot P, fullShellAngularSlot Q⟫_ℝ) = 0
  have hB (i : Fin 3) : ⟪fullBallScalarSlot i P, fullBallScalarSlot i Q⟫_ℝ = 0 :=
    ballScalar_cross p q hR hab hne i i
  have hS (i : Fin 3) : ⟪fullShellScalarSlot i P, fullShellScalarSlot i Q⟫_ℝ = 0 :=
    shellScalar_cross p q hR hab hne i i
  rw [ballGradient_cross p q hR hab hne, shellGradient_cross p q hR hab hne]
  simp only [hB, hS, Finset.sum_const_zero, add_zero]

end Slots

end AngularOrthogonality

section DegreeProjection

open scoped InnerProductSpace
variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Energy" => (JoinedPhysicalModalL2 R a b S)
local instance instContinuousConstSMulDegreeJoinedCompatibleSpace : ContinuousConstSMul ℝ Energy :=
  continuous_constSMul_of_normedSpace _

/-- The closed span of smooth compatible jets of one spherical degree,
with all phase frequencies retained. -/
noncomputable def joinedCompatibleDegreeSpace (ε' : ℝ) (Ω' : ℝ × ℝ) (S' : ℝ)
    (hR : 0 < R) (hab : a < b) (l : ℕ) : Submodule ℝ (JoinedPhysicalModalL2 R a b S') :=
  (Submodule.span ℝ (Set.range fun p : {p : JoinedSmoothJetMode R a b // p.degree = l} =>
    p.val.jet ε' Ω' S' hR hab)).topologicalClosure

private theorem joinedCompatibleDegreeSpace_le (hR : 0 < R) (hab : a < b) (l : ℕ) :
    joinedCompatibleDegreeSpace ε Ω S hR hab l ≤ joinedCompatibleSpace ε Ω S hR hab :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    fun p => p.val.jet_mem_joinedCompatibleSpace hR hab)) (isClosed_joinedCompatibleSpace hR hab)

private theorem complete_of_closed_submodule {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) : CompleteSpace V :=
  hV.completeSpace_coe

local instance instCompleteSpaceDegreeJoinedCompatibleSpace (hR : 0 < R) (hab : a < b) (l : ℕ) :
    CompleteSpace (joinedCompatibleDegreeSpace ε Ω S hR hab l) :=
  complete_of_closed_submodule _ isClosed_closure

/-- The ambient physical-energy orthogonal projection to the degree-`l`
compatible jets. -/
noncomputable def joinedCompatibleDegreeProj (ε' : ℝ) (Ω' : ℝ × ℝ) (S' : ℝ)
    (hR : 0 < R) (hab : a < b) (l : ℕ) :
    JoinedPhysicalModalL2 R a b S' →L[ℝ] JoinedPhysicalModalL2 R a b S' :=
  (joinedCompatibleDegreeSpace ε' Ω' S' hR hab l).starProjection

/-- The degree projection has compatible image, even on the ambient space. -/
theorem joinedCompatibleDegreeProj_mem (hR : 0 < R) (hab : a < b) (l : ℕ) (z : Energy) :
    joinedCompatibleDegreeProj ε Ω S hR hab l z ∈ joinedCompatibleSpace ε Ω S hR hab :=
  joinedCompatibleDegreeSpace_le hR hab l (Submodule.starProjection_apply_mem _ _)

private theorem mem_span_range_closure {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ContinuousConstSMul ℝ H] (f : ι → H) (i : ι) :
    f i ∈ (Submodule.span ℝ (Set.range f)).topologicalClosure :=
  subset_closure (Submodule.subset_span (Set.mem_range_self i))

private theorem jet_mem_joinedCompatibleDegreeSpace (p : JoinedSmoothJetMode R a b)
    (hR : 0 < R) (hab : a < b) {l : ℕ} (hp : p.degree = l) :
    p.jet ε Ω S hR hab ∈ joinedCompatibleDegreeSpace ε Ω S hR hab l :=
  mem_span_range_closure (fun q : {q : JoinedSmoothJetMode R a b // q.degree = l} =>
    q.val.jet ε Ω S hR hab) ⟨p, hp⟩

/-- On a smooth core jet, the degree projection exactly selects its
spherical degree. -/
theorem joinedCompatibleDegreeProj_jet (p : JoinedSmoothJetMode R a b) (hR : 0 < R)
    (hab : a < b) (l : ℕ) :
    joinedCompatibleDegreeProj ε Ω S hR hab l (p.jet ε Ω S hR hab) =
      if p.degree = l then p.jet ε Ω S hR hab else 0 := by
  let V := joinedCompatibleDegreeSpace ε Ω S hR hab l
  let P := p.jet ε Ω S hR hab
  change V.starProjection P = _
  by_cases hp : p.degree = l
  · rw [ite_eq_left hp]
    exact V.starProjection_eq_self_iff.mpr (jet_mem_joinedCompatibleDegreeSpace p hR hab hp)
  · rw [ite_eq_right hp]
    have hle : V ≤ (innerSL ℝ P).ker := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun q =>
        inner_jet_eq_zero_of_degree_ne p q.val hR hab (fun e => hp (e.trans q.property))))
      (isClosed_eq (innerSL ℝ P).continuous continuous_const)
    have hmem : P ∈ Vᗮ := (V.mem_orthogonal' P).mpr fun _ hQ => hle hQ
    have hk : P ∈ V.starProjection.ker := by rwa [Submodule.ker_starProjection]
    exact hk

/-- The angular degree projections separate compatible jets. This uses
only the definition by completion, not a basis theorem on the ambient
independent gradient slots. -/
theorem eq_zero_of_joinedCompatibleDegreeProj_eq_zero (hR : 0 < R) (hab : a < b)
    {z : Energy} (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (h : ∀ l, joinedCompatibleDegreeProj ε Ω S hR hab l z = 0) : z = 0 := by
  have htest (p : JoinedSmoothJetMode R a b) : ⟪z, p.jet ε Ω S hR hab⟫_ℝ = 0 := by
    let V := joinedCompatibleDegreeSpace ε Ω S hR hab p.degree
    have hker : z ∈ V.starProjection.ker := h p.degree
    rw [Submodule.ker_starProjection] at hker
    rw [real_inner_comm]
    exact (V.mem_orthogonal z).mp hker _ (jet_mem_joinedCompatibleDegreeSpace p hR hab rfl)
  exact inner_self_eq_zero.mp (joinedCompatibleSpace_le_ker hR hab (innerSL ℝ z) htest hz)

private theorem commute_of_core_commute {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ContinuousConstSMul ℝ H] {ι : Type*} (f : ι → H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (P : H →L[ℝ] H)
    (h : ∀ i j, B (P (f i)) (f j) = B (f i) (P (f j)))
    {u v : H} (hu : u ∈ (Submodule.span ℝ (Set.range f)).topologicalClosure)
    (hv : v ∈ (Submodule.span ℝ (Set.range f)).topologicalClosure) : B (P u) v = B u (P v) := by
  have ht (L : H →L[ℝ] ℝ) (hL : ∀ i, L (f i) = 0) :
      (Submodule.span ℝ (Set.range f)).topologicalClosure ≤ L.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hL))
      (isClosed_eq L.continuous continuous_const)
  have h₁ (i : ι) : B (P (f i)) v = B (f i) (P v) :=
    sub_eq_zero.mp (ht (B (P (f i)) - (B (f i)).comp P) (fun j => sub_eq_zero.mpr (h i j)) hv)
  exact sub_eq_zero.mp (ht ((B.flip v).comp P - B.flip (P v))
    (fun i => sub_eq_zero.mpr (h₁ i)) hu)

/-- Section 5.6: angular degree projection can be moved between the field and test arguments of the
native form on compatible jets. -/
theorem joinedFullDomainEnergyForm_degreeProj_comm (hR : 0 < R) (hab : a < b) (l : ℕ)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) {z w : Energy}
    (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab) (hw : w ∈ joinedCompatibleSpace ε Ω S hR hab) :
    let B := joinedFullDomainEnergyForm α v c hv hden hP hb hq
    let P := joinedCompatibleDegreeProj ε Ω S hR hab l
    B (P z) w = B z (P w) := by
  intro B P
  refine commute_of_core_commute (fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab)
    B P (fun p q => ?_) hz hw
  dsimp only [P]
  rw [joinedCompatibleDegreeProj_jet, joinedCompatibleDegreeProj_jet]
  by_cases hp : p.degree = l <;> by_cases hq' : q.degree = l
  · rw [ite_eq_left hp, ite_eq_left hq']
  · rw [ite_eq_left hp, ite_eq_right hq', map_zero]
    exact joinedFullDomainEnergyForm_jet_eq_zero_of_degree_ne p q hR hab
      (fun e => hq' (e.symm.trans hp)) α v c hv hden hP hb hq
  · rw [ite_eq_right hp, ite_eq_left hq', map_zero]
    exact (joinedFullDomainEnergyForm_jet_eq_zero_of_degree_ne p q hR hab
      (fun e => hp (e.trans hq')) α v c hv hden hP hb hq).symm
  · rw [ite_eq_right hp, ite_eq_right hq', map_zero, map_zero]
    rfl

/-- A weak kernel element remains a weak kernel element after projecting
onto a spherical degree. The tests here range over the full compatible space. -/
theorem joinedCompatibleDegreeProj_kernel (hR : 0 < R) (hab : a < b) (l : ℕ)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) {z : Energy}
    (hz : z ∈ joinedCompatibleSpace ε Ω S hR hab)
    (hker : ∀ w ∈ joinedCompatibleSpace ε Ω S hR hab,
      joinedFullDomainEnergyForm α v c hv hden hP hb hq z w = 0) :
    ∀ w ∈ joinedCompatibleSpace ε Ω S hR hab,
      joinedFullDomainEnergyForm α v c hv hden hP hb hq
        (joinedCompatibleDegreeProj ε Ω S hR hab l z) w = 0 := by
  intro w hw
  exact (joinedFullDomainEnergyForm_degreeProj_comm hR hab l α v c hv hden hP hb hq hz hw).trans
    (hker _ (joinedCompatibleDegreeProj_mem hR hab l w))

end DegreeProjection

section ShootingModes

variable {ε α R a K S : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ℤ × ℤ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

/-- Forgetting the equation and conormal condition sends a regular shooting
mode to the compatible smooth core. -/
noncomputable def PhysicalJoinedDirichletMode.toJoinedSmoothJetMode
    (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y h g)
    (hR : 0 < R) (hY : IsSolidHarmonic l Y) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0) (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) : JoinedSmoothJetMode R a c.xc := by
  have hc := contDiffOn_ballFourierCoefficients (ν := matchedBallFrequency m Ω ε) l hv hden hA
  obtain ⟨he₁, he₀⟩ := ballFourierCoefficients_parity ho l α (matchedBallFrequency m Ω ε)
  exact ⟨m, l, Y, hY, f.ballAmplitude, f.shellAmplitude,
    (f.regular.contDiffOn hR hh hc.1 hc.2).1,
    fun x hx => (f.regular.parity hR hh.continuousOn hc.1.continuousOn hc.2.continuousOn he he₁ he₀ x hx).1,
    f.smoothShell, f.matched.value_match.symm, f.dirichlet⟩

private theorem JoinedSmoothJetMode.jet_eq_zero_of_value_eqOn_zero
    {b : ℝ} (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hp : EqOn p.ballQuotient 0 (Icc (-R) R)) (hq : EqOn p.shellValue 0 (Icc a b)) :
    p.jet ε Ω S hR hab = 0 := by
  have hB : EqOn p.ballValue 0 (Icc 0 R) := by
    intro x hx
    simp only [JoinedSmoothJetMode.ballValue, hp (show x ∈ Icc (-R) R from
      ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩), Pi.zero_apply, mul_zero]
  have hBd : EqOn p.ballRadial 0 (Icc 0 R) := fun x hx =>
    (derivWithin_congr hB (hB hx)).trans (congrFun (derivWithin_const _ _) x)
  have hQd : EqOn p.shellRadial 0 (Icc a b) := fun x hx =>
    (derivWithin_congr hq (hq hx)).trans (congrFun (derivWithin_const _ _) x)
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (p.ballVector_memLp ε Ω S hR).toLp _ = 0
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (p.ballVector_memLp ε Ω S hR),
      Lp.coeFn_zero (p := 2) (E := WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)))
        (μ := Measure.prod (volume.restrict (Ioc 0 R)) (joinedAngularArea S • outerTransverseMeasure)),
      joined_strip_ae_mem 0 R (joinedAngularArea S)] with z hz h0 hRz
    rw [hz, h0]
    have hv := hB (Ioc_subset_Icc_self hRz)
    have hd := hBd (Ioc_subset_Icc_self hRz)
    simp only [Pi.zero_apply] at hv hd
    have ht : joinedModalTrace ({()} : Finset Unit) (fun _ => p.frequency) (fun _ => p.harmonic)
        (fun _ => p.ballValue) z.1 z.2.1 = fun _ => 0 := by
      funext y
      simp only [joinedModalTrace, Finset.sum_singleton, hv, matchedTorusPair, mul_zero, Complex.zero_re]
    have hg : outerRotationGradient 1 (fun _ => 0) z.2.2 = 0 := by
      apply PiLp.ext
      intro i
      simp [outerRotationGradient, scaledAngularWord, angularDerivative]
    have hs : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    simp only [JoinedSmoothJetMode.ballVector, joinedBallModalEnergyVector, ht, hg, joinedModalTrace,
      Finset.sum_singleton, hv, hd, mul_zero, matchedTorusPair, Complex.zero_re, hs, smul_zero]
    change S⁻¹ • (0 : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))) = 0
    exact smul_zero _
  · change (p.jet ε Ω S hR hab).snd = 0
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      change fullShellScalarSlot i (p.jet ε Ω S hR hab) = 0
      apply Lp.ext
      filter_upwards [p.shellScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab i,
        Lp.coeFn_zero (μ := shellIntervalMeasure a b) (p := 2)
          (E := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)),
        ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with x hx h0 hxab
      rw [hx, h0]
      have hv := hq (Ioc_subset_Icc_self hxab)
      have hd := hQd (Ioc_subset_Icc_self hxab)
      fin_cases i
      · change p.shellSlice S (p.shellValue x) = 0
        rw [hv, Pi.zero_apply, map_zero]
      · change p.shellSlice S (p.shellRadial x) = 0
        rw [hd, Pi.zero_apply, map_zero]
      · change p.shellSlice S (_ * p.shellValue x) = 0
        rw [hv, Pi.zero_apply, mul_zero, map_zero]
    · change fullShellAngularSlot (p.jet ε Ω S hR hab) = 0
      apply Lp.ext
      filter_upwards [p.shellGradient_ae (ε := ε) (Ω := Ω) (S := S) hR hab,
        Lp.coeFn_zero (μ := shellIntervalMeasure a b) (p := 2)
          (E := Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 (joinedAngularArea S • outerTransverseMeasure)),
        ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with x hx h0 hxab
      rw [hx, h0, Function.comp_apply, hq (Ioc_subset_Icc_self hxab), Pi.zero_apply, map_zero]
      rfl

/-- Section 5.6: once a homogeneous classical shooting mode has been recovered, nonresonance kills
its entire compatible jet. -/
theorem PhysicalJoinedDirichletMode.compatibleJet_eq_zero_of_nonresonant
    (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y 0 0)
    (hnr : PhysicalJoinedModeNonresonant ε α a R K S v c m Ω l)
    (hR : 0 < R) (ha : a < c.xc) (hY : IsSolidHarmonic l Y)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0) (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hP : ContinuousOn c.P (Icc a c.xc)) (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hb : ContinuousOn c.b (Icc a c.xc)) (hq : ContinuousOn c.q (Icc a c.xc)) :
    ((f.toJoinedSmoothJetMode hR hY hv ho hden hA contDiffOn_const (fun _ => rfl)).jet ε Ω S hR ha) = 0 := by
  obtain ⟨_, hu, _, hF, _⟩ := f.eq_zero_of_nonresonant hnr hR ha.le hv hden hA hP hP₀ hb hq
  exact JoinedSmoothJetMode.jet_eq_zero_of_value_eqOn_zero _ hR ha hu hF

end ShootingModes

section Uniqueness

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (hR : 0 < R) (hab : a < b)
local notation "V" => (joinedCompatibleSpace ε Ω S hR hab)

/-- Section 5.6: the uniqueness clause for an inverse on the compatible space is equivalent to a
trivial kernel of its *tested operator*, provided the inverse already satisfies the weak equation.
The operator must include any perturbation used in constructing that inverse. -/
theorem joinedCompatible_huniq_iff (B : V →L[ℝ] V →L[ℝ] ℝ)
    (rhs : F →L[ℝ] V →L[ℝ] ℝ) (H : F →L[ℝ] V)
    (hweak : ∀ f, B (H f) = rhs f) :
    (∀ f (z : V), (∀ q, B z q = rhs f q) → H f = z) ↔
      ∀ z : V, (∀ q, B z q = 0) → z = 0 := by
  constructor
  · intro h z hz
    have he := h 0 z (fun q => by rw [map_zero]; exact hz q)
    rw [map_zero] at he
    exact he.symm
  · intro h f z hz
    apply sub_eq_zero.mp
    refine h (H f - z) fun q => ?_
    rw [map_sub, hweak f]
    change rhs f q - B z q = 0
    rw [hz q, sub_self]

/-- The compatible-space version of `huniq` in
`exists_seedJoinedFrozenInverse_of_modeIdentification`. The right-hand
forcing tests and the perturbation retain their original roles. Testing all
of the native form and testing a collar alone are not identified here. -/
theorem joinedCompatible_huniq_iff_perturbed {Q : Type*}
    (lhs : Q → V →L[ℝ] ℝ) (rhs : Q → F →L[ℝ] ℝ)
    (H : F →L[ℝ] V) (P : V →L[ℝ] F)
    (hweak : ∀ f q, lhs q (H f) + rhs q (P (H f)) = rhs q f) :
    (∀ f (z : V), (∀ q, lhs q z + rhs q (P z) = rhs q f) → H f = z) ↔
      ∀ z : V, (∀ q, lhs q z + rhs q (P z) = 0) → z = 0 := by
  let L (q : Q) := lhs q + (rhs q).comp P
  change (∀ f (z : V), (∀ q, L q z = rhs q f) → H f = z) ↔
    ∀ z : V, (∀ q, L q z = 0) → z = 0
  constructor
  · intro h z hz
    exact (show H 0 = z from h 0 z (fun q => by rw [map_zero]; exact hz q)).symm.trans (map_zero H)
  · intro h f z hz
    apply sub_eq_zero.mp
    refine h (H f - z) fun q => ?_
    rw [map_sub, hz q, show L q (H f) = rhs q f from hweak f q, sub_self]

end Uniqueness

end NLW

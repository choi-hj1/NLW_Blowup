module

public import NLW.Radial.SolidHarmonicDensity
public import NLW.Radial.OuterAverage
public import NLW.Radial.ComplexRegularMode
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Finite separated forcing on the radial ball

The phase variables use the two normalized circles in `OuterTorus`. The spatial
variables are a physical radius and a point of the round unit sphere.
-/

public section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology BigOperators

namespace NLW

/-- Physical polar coordinates on the closed ball, with both phase angles. -/
abbrev BallForcingDomain (R : ℝ) := (Icc (0 : ℝ) R × OuterTorus) × UnitSphere

/-- The character of the two angular time phases for an integer pair. -/
noncomputable def ballTimeCharacter (k : ℤ × ℤ) : C(OuterTorus, ℂ) :=
  (AddCircle.fourier (T := 1) k.1).comp ContinuousMap.fst *
    (AddCircle.fourier (T := 1) k.2).comp ContinuousMap.snd

/-- The product formula for the two time characters. -/
theorem ballTimeCharacter_apply (k : ℤ × ℤ) (θ : OuterTorus) :
    ballTimeCharacter k θ =
      AddCircle.fourier (T := 1) k.1 θ.1 * AddCircle.fourier (T := 1) k.2 θ.2 := by
  unfold ballTimeCharacter
  rfl

/-- Along the torus flow, a character has the angular frequency given by
the integer pair dotted with the phase velocities, in radians. -/
theorem ballTimeCharacter_outerPhaseShift (k : ℤ × ℤ) (Ω : ℝ × ℝ) (t : ℝ) :
    ballTimeCharacter k (outerPhaseShift Ω t) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)) : ℂ) *
        (t : ℂ)) := by
  rw [ballTimeCharacter_apply]
  change AddCircle.fourier (T := 1) k.1 ((Ω.1 * t : ℝ) : UnitAddCircle) *
    AddCircle.fourier (T := 1) k.2 ((Ω.2 * t : ℝ) : UnitAddCircle) = _
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [div_one]
  ring

private theorem ballTimeCharacter_zero (θ : OuterTorus) : ballTimeCharacter (0, 0) θ = 1 := by
  simp [ballTimeCharacter_apply]

private noncomputable def separatedBallTest {R : ℝ}
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 R)) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)) :
    C(BallForcingDomain R, ℂ) :=
  ⟨fun z => g z.1.1 * ballTimeCharacter k z.1.2 * q z.2,
    ((hg.domRestrict.comp (continuous_fst.comp continuous_fst)).mul
      ((ballTimeCharacter k).continuous.comp (continuous_snd.comp continuous_fst))).mul
      (q.continuous.comp continuous_snd)⟩

private theorem separatedBallTest_apply {R : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 R)) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ))
    (z : BallForcingDomain R) :
    separatedBallTest hg k q z = g z.1.1 * ballTimeCharacter k z.1.2 * q z.2 := rfl

private def separatedBallTests (R : ℝ) : Set C(BallForcingDomain R, ℂ) :=
  {f | ∃ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)),
      separatedBallTest hg.continuous.continuousOn k q = f}

private noncomputable def separatedBallAlgebra (R : ℝ) :
    StarSubalgebra ℂ C(BallForcingDomain R, ℂ) where
  carrier := Submodule.span ℂ (separatedBallTests R)
  add_mem' := (Submodule.span ℂ (separatedBallTests R)).add_mem
  algebraMap_mem' c := by
    change algebraMap ℂ C(BallForcingDomain R, ℂ) c ∈ Submodule.span ℂ (separatedBallTests R)
    apply Submodule.subset_span
    refine ⟨fun _ => c, contDiff_const, (0, 0), 1, ?_⟩
    ext z
    simp [separatedBallTest_apply, ballTimeCharacter_zero]
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℂ (separatedBallTests R) at hf
    change g ∈ Submodule.span ℂ (separatedBallTests R) at hg
    change f * g ∈ Submodule.span ℂ (separatedBallTests R)
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      obtain ⟨a, ha, k, p, rfl⟩ := hf
      obtain ⟨b, hb, j, q, rfl⟩ := hg
      apply Submodule.subset_span
      refine ⟨fun r => a r * b r, ha.mul hb, (k.1 + j.1, k.2 + j.2), p * q, ?_⟩
      ext z
      simp only [separatedBallTest_apply, ballTimeCharacter_apply, AddCircle.fourier_add,
        mul_apply]
      ac_rfl
    | zero_left g hg => simp
    | zero_right f hf => simp
    | add_left f g h hf hg hh ihf ihg => simpa only [add_mul] using add_mem ihf ihg
    | add_right f g h hf hg hh ihg ihh => simpa only [mul_add] using add_mem ihg ihh
    | smul_left c f g hf hg ih => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c ih
    | smul_right c f g hf hg ih => simpa only [mul_smul_comm] using Submodule.smul_mem _ c ih
  star_mem' := by
    intro f hf
    change f ∈ Submodule.span ℂ (separatedBallTests R) at hf
    change star f ∈ Submodule.span ℂ (separatedBallTests R)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, k, q, rfl⟩ := hf
      apply Submodule.subset_span
      refine ⟨fun r => star (g r), Complex.conjCLE.contDiff.comp hg, (-k.1, -k.2),
        star q, ?_⟩
      ext z
      simp only [separatedBallTest_apply, ballTimeCharacter_apply, ContinuousMap.star_apply,
        AddCircle.fourier_neg, star_mul', Complex.star_def]
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [star_add] using add_mem ihf ihg
    | smul c f hf ih => simpa only [star_smul] using Submodule.smul_mem _ (star c) ih

private theorem separatedBallAlgebra_separatesPoints (R : ℝ) :
    (separatedBallAlgebra R).SeparatesPoints := by
  have mem {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)) :
      separatedBallTest hg.continuous.continuousOn k q ∈ separatedBallAlgebra R :=
    Submodule.subset_span (s := separatedBallTests R) ⟨g, hg, k, q, rfl⟩
  intro x y hxy
  by_cases hr : x.1.1 = y.1.1
  · by_cases hθ₁ : x.1.2.1 = y.1.2.1
    · by_cases hθ₂ : x.1.2.2 = y.1.2.2
      · have hω : x.2 ≠ y.2 := fun h => hxy (Prod.ext (Prod.ext hr (Prod.ext hθ₁ hθ₂)) h)
        let q : C(UnitSphere, ℂ) := ⟨fun z => (dist z x.2 : ℂ), by fun_prop⟩
        refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (0, 0) q, rfl⟩, ?_⟩
        simpa [separatedBallTest_apply, ballTimeCharacter_zero, q, eq_comm (a := (0 : ℂ))] using
          (Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr hω.symm))
      · refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (0, 1) 1, rfl⟩, ?_⟩
        simpa [separatedBallTest_apply, ballTimeCharacter_apply,
          AddCircle.fourier_one, Circle.coe_inj] using
          (AddCircle.injective_toCircle (T := 1) one_ne_zero).ne hθ₂
    · refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (1, 0) 1, rfl⟩, ?_⟩
      simpa [separatedBallTest_apply, ballTimeCharacter_apply,
        AddCircle.fourier_one, Circle.coe_inj] using
        (AddCircle.injective_toCircle (T := 1) one_ne_zero).ne hθ₁
  · refine ⟨_, ⟨_, mem Complex.ofRealCLM.contDiff (0, 0) 1, rfl⟩, ?_⟩
    simpa [separatedBallTest_apply, ballTimeCharacter_zero, Subtype.ext_iff] using hr

private theorem span_separatedBallTests_closure_eq_top (R : ℝ) :
    (Submodule.span ℂ (separatedBallTests R)).topologicalClosure = ⊤ := by
  exact congrArg (fun A : StarSubalgebra ℂ C(BallForcingDomain R, ℂ) =>
    A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separatedBallAlgebra_separatesPoints R))


local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem memLp_mulRealL2 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (w : C(X, ℂ)) (f : Lp ℝ 2 μ) :
    MemLp (fun x => w x * (f x : ℂ)) 2 μ :=
  (Lp.memLp f).of_le_mul
    (w.continuous.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (norm_nonneg _))

private noncomputable def mulRealL2 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (w : C(X, ℂ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := by
  let hm := memLp_mulRealL2 (μ := μ) w
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := fun f => (hm f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)] with x hfg hf hg ha hb
        rw [hfg, hb]
        change w x * ((f + g) x : ℂ) = _ + _
        rw [hf, hg, ha]
        simp [mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hm (c • f)).coeFn_toLp, (hm f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hm f).toLp _)] with x hcf hf ha hb
        change ((hm (c • f)).toLp _) x = (c • (hm f).toLp _) x
        rw [hcf, hb]
        change w x * ((c • f) x : ℂ) = c • ((hm f).toLp _) x
        rw [hf, ha]
        change w x * (((c * f x : ℝ) : ℂ)) = c • (w x * (f x : ℂ))
        rw [Complex.ofReal_mul, Complex.real_smul, mul_left_comm] }
  exact L.mkContinuous ‖w‖ fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul ((hm f).coeFn_toLp.mono fun x hx => by
      change ‖((hm f).toLp _) x‖ ≤ ‖w‖ * ‖f x‖
      rw [hx, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (norm_nonneg _))

private theorem coe_mulRealL2 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (w : C(X, ℂ)) (f : Lp ℝ 2 μ) :
    mulRealL2 w f =ᵐ[μ] fun x => w x * (f x : ℂ) := by
  exact (memLp_mulRealL2 w f).coeFn_toLp

private noncomputable def liftBallAngularL2 {R : ℝ} {μ : Measure (BallForcingDomain R)}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (w : C(BallForcingDomain R, ℂ)) : Lp ℝ 2 sphereProb →L[ℝ] Lp ℂ 2 μ :=
  (mulRealL2 w).comp
    (((Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      ⟨measurable_snd, rfl⟩).toContinuousLinearMap).comp (Lp.LpToLpOfMeasureLeSMul hc hμ))

private theorem coe_liftBallAngularL2 {R : ℝ} {μ : Measure (BallForcingDomain R)}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (w : C(BallForcingDomain R, ℂ)) (f : Lp ℝ 2 sphereProb) :
    liftBallAngularL2 hc hμ w f =ᵐ[μ] fun x => w x * (f x.2 : ℂ) := by
  let hproj : MeasurePreserving (@Prod.snd _ UnitSphere) μ (μ.map Prod.snd) :=
    ⟨measurable_snd, rfl⟩
  let f' := Lp.LpToLpOfMeasureLeSMul hc hμ f
  have h₁ := coe_mulRealL2 w (Lp.compMeasurePreserving Prod.snd hproj f')
  have h₂ := Lp.coeFn_compMeasurePreserving f' hproj
  have h₃ := hproj.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ f)
  filter_upwards [h₁, h₂, h₃] with x h₁x h₂x h₃x
  change (mulRealL2 w (Lp.compMeasurePreserving Prod.snd hproj f')) x = _
  rw [h₁x, h₂x, h₃x]
  rfl

private noncomputable def complexSolidRestriction {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) : C(UnitSphere, ℂ) :=
  ⟨fun y => (P y : ℂ),
    Complex.continuous_ofReal.comp (hP.contDiff.continuous.comp continuous_subtypeVal)⟩

private theorem separatedBallTest_mem_of_solid {R : ℝ} {μ : Measure (BallForcingDomain R)}
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (V : Submodule ℂ (Lp ℂ 2 μ)) (hV : IsClosed (V : Set (Lp ℂ 2 μ)))
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 R)) (k : ℤ × ℤ)
    (hsolid : ∀ (l : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic l P),
      ContinuousMap.toLp 2 μ ℂ (separatedBallTest hg k (complexSolidRestriction hP)) ∈ V)
    (q : C(UnitSphere, ℂ)) :
    ContinuousMap.toLp 2 μ ℂ (separatedBallTest hg k q) ∈ V := by
  let w := separatedBallTest hg k 1
  let L := liftBallAngularL2 hc hμ w
  let S : Set (Lp ℝ 2 sphereProb) := {f | ∃ (l : ℕ) (P : Space → ℝ)
    (hP : IsSolidHarmonic l P), solidHarmonicRestrictionL2 hP = f}
  have hpre : Submodule.span ℝ S ≤ (V.restrictScalars ℝ).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, P, hP, rfl⟩
    have he := (Measure.absolutelyContinuous_of_le_smul hμ).ae_eq
      (coe_solidHarmonicRestrictionL2 hP)
    have hp : MeasurePreserving (@Prod.snd _ UnitSphere) μ (μ.map Prod.snd) :=
      ⟨measurable_snd, rfl⟩
    have heq : L (solidHarmonicRestrictionL2 hP) =
        ContinuousMap.toLp 2 μ ℂ (separatedBallTest hg k (complexSolidRestriction hP)) := by
      apply Lp.ext
      filter_upwards [coe_liftBallAngularL2 hc hμ w (solidHarmonicRestrictionL2 hP),
        hp.quasiMeasurePreserving.ae_eq_comp he,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (separatedBallTest hg k (complexSolidRestriction hP))]
        with x h₁ h₂ h₃
      change (liftBallAngularL2 hc hμ w (solidHarmonicRestrictionL2 hP)) x = _
      rw [h₁, h₃]
      change (solidHarmonicRestrictionL2 hP) x.2 = P x.2 at h₂
      rw [h₂]
      simp [w, separatedBallTest_apply, complexSolidRestriction]
    change L (solidHarmonicRestrictionL2 hP) ∈ V
    rw [heq]
    exact hsolid l P hP
  have hall (f : Lp ℝ 2 sphereProb) : L f ∈ V := by
    have hd := span_solidHarmonicRestrictionL2_closure_eq_top
    have hcl : f ∈ closure ((Submodule.span ℝ S : Submodule ℝ _) : Set _) := by
      change f ∈ (Submodule.span ℝ S).topologicalClosure
      rw [show (Submodule.span ℝ S).topologicalClosure = ⊤ from hd]
      trivial
    exact closure_minimal (show ((Submodule.span ℝ S : Submodule ℝ _) : Set _) ⊆
      L ⁻¹' (V : Set _) from hpre) (hV.preimage L.continuous) hcl
  let qr : C(UnitSphere, ℝ) := ⟨fun y => (q y).re, Complex.continuous_re.comp q.continuous⟩
  let qi : C(UnitSphere, ℝ) := ⟨fun y => (q y).im, Complex.continuous_im.comp q.continuous⟩
  have heq : ContinuousMap.toLp 2 μ ℂ (separatedBallTest hg k q) =
      L (ContinuousMap.toLp 2 sphereProb ℝ qr) + Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi) := by
    let hp : MeasurePreserving (@Prod.snd _ UnitSphere) μ (μ.map Prod.snd) :=
      ⟨measurable_snd, rfl⟩
    have transfer {a b : UnitSphere → ℝ} (h : a =ᵐ[sphereProb] b) :=
      hp.quasiMeasurePreserving.ae_eq_comp ((Measure.absolutelyContinuous_of_le_smul hμ).ae_eq h)
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (separatedBallTest hg k q),
      coe_liftBallAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qr),
      coe_liftBallAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qi),
      transfer (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb qr),
      transfer (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb qi),
      Lp.coeFn_add (L (ContinuousMap.toLp 2 sphereProb ℝ qr))
        (Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi)),
      Lp.coeFn_smul Complex.I (L (ContinuousMap.toLp 2 sphereProb ℝ qi))]
      with x hq hr hi hqr hqi ha hs
    rw [hq, ha]
    change separatedBallTest hg k q x =
      L (ContinuousMap.toLp 2 sphereProb ℝ qr) x +
        (Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi)) x
    rw [hs]
    change (ContinuousMap.toLp 2 sphereProb ℝ qr) x.2 = qr x.2 at hqr
    change (ContinuousMap.toLp 2 sphereProb ℝ qi) x.2 = qi x.2 at hqi
    change separatedBallTest hg k q x =
      (liftBallAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qr)) x +
        Complex.I * (liftBallAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qi)) x
    rw [hr, hi, hqr, hqi]
    simp only [w, qr, qi, separatedBallTest_apply, one_apply, mul_one]
    rw [mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I]
    exact congrArg (fun t : ℂ => g x.1.1 * ballTimeCharacter k x.1.2 * t)
      (Complex.re_add_im (q x.2)).symm
  rw [heq]
  exact V.add_mem (hall _) (V.smul_mem _ (hall _))


/-- One separated source with a smooth even divided forcing. The vanishing
condition places its signed radial support strictly inside the two shells
`(-R, 0)` and `(0, R)`. -/
structure BallForcingMode (R : ℝ) where
  frequency : ℤ × ℤ
  degree : ℕ
  harmonic : Space → ℝ
  isSolidHarmonic : IsSolidHarmonic degree harmonic
  divided : ℝ → ℂ
  smooth_divided : ContDiffOn ℝ ∞ divided (Icc (-R) R)
  even_divided : Function.Even divided
  vanishes_near_edge : ∃ δ : ℝ, 0 < δ ∧
    ∀ r, |r| ≤ δ ∨ R - δ ≤ |r| → divided r = 0

/-- The physical source for a divided forcing `h` has radial amplitude
`A(r) r^l h(r)`, where `A` is the principal radial coefficient. -/
noncomputable def BallForcingMode.source {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) : C(BallForcingDomain R, ℂ) :=
  separatedBallTest ((hA.mul (Complex.continuous_ofReal.continuousOn.pow m.degree)).mul
    (m.smooth_divided.continuousOn.mono fun _ hr =>
      ⟨(neg_nonpos.mpr (hr.1.trans hr.2)).trans hr.1, hr.2⟩)) m.frequency
      (complexSolidRestriction m.isSolidHarmonic)

/-- In polar coordinates each source is a single time character times a
solid harmonic restriction and the undivided radial amplitude. -/
theorem BallForcingMode.source_apply {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) (z : BallForcingDomain R) :
    m.source hA z = A z.1.1 * ((z.1.1 : ℝ) : ℂ) ^ m.degree * m.divided z.1.1 *
      ballTimeCharacter m.frequency z.1.2 * (m.harmonic z.2 : ℂ) := by
  unfold BallForcingMode.source
  rw [separatedBallTest_apply]
  rfl

private noncomputable def radialForcingCutoff (R : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * r - 1) *
    Real.smoothTransition (((n : ℝ) + 1) * (R - r) - 1)

private theorem contDiff_radialForcingCutoff (R : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (radialForcingCutoff R n) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

private theorem radialForcingCutoff_mem_Icc (R : ℝ) (n : ℕ) (r : ℝ) :
    radialForcingCutoff R n r ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by simp [Real.smoothTransition.le_one])⟩

private theorem radialForcingCutoff_eq_zero (R : ℝ) (n : ℕ) (r : ℝ)
    (hr : r ≤ 1 / ((n : ℝ) + 1) ∨ R - 1 / ((n : ℝ) + 1) ≤ r) :
    radialForcingCutoff R n r = 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rcases hr with hr | hr
  · have he := (le_div_iff₀ hn).mp hr
    unfold radialForcingCutoff
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n : ℝ) + 1) * r - 1)
      (by linarith only [he]), zero_mul]
  · have hs : R - r ≤ 1 / ((n : ℝ) + 1) := by linarith only [hr]
    have he := (le_div_iff₀ hn).mp hs
    unfold radialForcingCutoff
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n : ℝ) + 1) * (R - r) - 1)
      (by linarith only [he]), mul_zero]

private theorem eventually_radialForcingCutoff_eq_one {R r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∀ᶠ n : ℕ in atTop, radialForcingCutoff R n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / r) (2 / (R - r)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (div_lt_iff₀ hr.1).mp ((le_max_left _ _).trans_lt hN)
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hr.2)).mp ((le_max_right _ _).trans_lt hN)
  have h₃ := mul_le_mul_of_nonneg_right hn' hr.1.le
  have h₄ := mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hr.2.le)
  unfold radialForcingCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h₁, h₃, hr.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [h₂, h₄, sub_pos.mpr hr.2]), one_mul]

private noncomputable def cutoffBallMode {R : ℝ} {A g : ℝ → ℂ}
    (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (n : ℕ) : BallForcingMode R := by
  let δ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f (r : ℝ) := (radialForcingCutoff R n r : ℂ) * g r / (A r * (r : ℂ) ^ l)
  have hf₀ (r : ℝ) (hr : r ≤ δ ∨ R - δ ≤ r) : f r = 0 := by
    simp only [f, radialForcingCutoff_eq_zero R n r hr, Complex.ofReal_zero, zero_mul, zero_div]
  have hf : ContDiffOn ℝ ∞ f (Icc 0 R ∩ Ioi 0) := by
    have hd : ContDiffOn ℝ ∞ (fun r : ℝ => A r * (r : ℂ) ^ l) (Icc 0 R ∩ Ioi 0) :=
      (hA.mono inter_subset_left).mul (Complex.ofRealCLM.contDiff.pow l).contDiffOn
    have hd₀ (r : ℝ) (hr : r ∈ Icc 0 R ∩ Ioi 0) : A r * (r : ℂ) ^ l ≠ 0 :=
      mul_ne_zero (hA₀ r hr.1) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.2.ne'))
    simpa only [f, div_eq_mul_inv, Pi.inv_apply, Function.comp_apply, Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.contDiff.comp (contDiff_radialForcingCutoff R n)).mul
        hg).contDiffOn.mul (hd.inv hd₀)
  refine ⟨k, l, P, hP, fun r => f |r|, ?_, fun r => by simp only [abs_neg],
    ⟨δ, hδ, fun r hr => hf₀ |r| hr⟩⟩
  intro r hr
  by_cases h₀ : r = 0
  · subst r
    have he : (fun r : ℝ => f |r|) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
        (gt_mem_nhds (by simpa using hδ : |(0 : ℝ)| < δ))] with x hx
      exact hf₀ |x| (Or.inl hx.le)
    exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq he).contDiffWithinAt
  · have hm : MapsTo abs (Icc (-R) R ∩ {0}ᶜ) (Icc 0 R ∩ Ioi 0) := by
      intro x hx
      exact ⟨⟨abs_nonneg _, abs_le.mpr hx.1⟩, abs_pos.mpr hx.2⟩
    have hr' : r ∈ Icc (-R) R ∩ {0}ᶜ := ⟨hr, h₀⟩
    have habs : ContDiffAt ℝ ∞ (fun x : ℝ => |x|) r := by
      exact (show (norm : ℝ → ℝ) = (fun x : ℝ => |x|) from
        funext Real.norm_eq_abs) ▸ contDiffAt_norm ℝ h₀
    have hd := (hf |r| (hm hr')).comp r habs.contDiffWithinAt hm
    exact hd.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h₀)))

private theorem cutoffBallMode_source {R : ℝ} {A g : ℝ → ℂ}
    (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (n : ℕ) :
    (cutoffBallMode hA hA₀ hg k hP n).source hA.continuousOn =
      separatedBallTest
        (((Complex.ofRealCLM.contDiff.comp (contDiff_radialForcingCutoff R n)).mul
          hg).continuous.continuousOn) k (complexSolidRestriction hP) := by
  ext z
  let r : ℝ := z.1.1
  have hr : r ∈ Icc 0 R := z.1.1.property
  rw [BallForcingMode.source_apply, separatedBallTest_apply]
  change A r * (r : ℂ) ^ l *
      ((radialForcingCutoff R n (|r|) : ℂ) * g (|r|) / (A (|r|) * ((|r| : ℝ) : ℂ) ^ l)) *
      ballTimeCharacter k z.1.2 * (P z.2 : ℂ) =
    (radialForcingCutoff R n r : ℂ) * g r * ballTimeCharacter k z.1.2 * (P z.2 : ℂ)
  rw [abs_of_nonneg hr.1]
  by_cases h : r = 0
  · have hc := radialForcingCutoff_eq_zero R n r (Or.inl
      (by rw [h]; positivity))
    simp [hc]
  · rw [mul_div_cancel₀ _ (mul_ne_zero (hA₀ r hr)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h)))]

private theorem tendsto_ballForcingCutoff_toLp {R : ℝ} {μ : Measure (BallForcingDomain R)}
    [IsFiniteMeasure μ] (hi : ∀ᵐ z ∂μ, (z.1.1 : ℝ) ∈ Ioo 0 R)
    (F : C(BallForcingDomain R, ℂ)) :
    let G (n : ℕ) : C(BallForcingDomain R, ℂ) :=
      ⟨fun z => (radialForcingCutoff R n z.1.1 : ℂ) * F z,
        (Complex.continuous_ofReal.comp ((contDiff_radialForcingCutoff R n).continuous.comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)))).mul F.continuous⟩
    Tendsto (fun n => ContinuousMap.toLp 2 μ ℂ (G n)) atTop
      (𝓝 (ContinuousMap.toLp 2 μ ℂ F)) := by
  intro G
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (μ := μ) (p := 2)
    (fun n => (G n : BallForcingDomain R → ℂ))
    (fun n => ContinuousMap.memLp (p := 2) (μ := μ) ℂ (G n)) F
    (ContinuousMap.memLp (p := 2) (μ := μ) ℂ F)).mpr
  have hmeas (n : ℕ) : AEStronglyMeasurable ((G n : BallForcingDomain R → ℂ) - (F : BallForcingDomain R → ℂ)) μ :=
    ((G n).continuous.sub F.continuous).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hmeas _)]
  have hb (n : ℕ) (z : BallForcingDomain R) : ‖G n z - F z‖ ≤ ‖F‖ := by
    change ‖(radialForcingCutoff R n z.1.1 : ℂ) * F z - F z‖ ≤ ‖F‖
    have hc := radialForcingCutoff_mem_Icc R n z.1.1
    have he : |radialForcingCutoff R n z.1.1 - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
    calc
      _ = ‖((radialForcingCutoff R n z.1.1 : ℂ) - 1) * F z‖ := by rw [sub_mul, one_mul]
      _ ≤ ‖F‖ := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (F.norm_coe_le_norm z)
  have hdom : Tendsto (fun n : ℕ => ∫⁻ z, ‖G n z - F z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ)
      atTop (𝓝 0) := by
    simpa using (tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (f := fun _ => 0) (fun _ => ‖F‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n => (hmeas n).eNorm.pow_const _)
      (fun n => Eventually.of_forall fun z =>
        ENNReal.rpow_le_rpow (by
          change ‖G n z - F z‖ₑ ≤ ‖F‖ₑ
          exact eNorm_le_iff_norm_le.mpr (hb n z)) (by norm_num))
      (by simp only [lintegral_const]; finiteness)
      (hi.mono fun z hz => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_radialForcingCutoff_eq_one hz] with n hn
        simp [G, hn]))
  simpa using hdom.ennrpow_const (1 / (2 : ℝ≥0∞).toReal)

private theorem span_ballForcingMode_closure_eq_top {R : ℝ} {μ : Measure (BallForcingDomain R)}
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (hi : ∀ᵐ z ∂μ, (z.1.1 : ℝ) ∈ Ioo 0 R)
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0) :
    (Submodule.span ℂ (range fun m : BallForcingMode R =>
      ContinuousMap.toLp 2 μ ℂ (m.source hA.continuousOn))).topologicalClosure = ⊤ := by
  let T : C(BallForcingDomain R, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let V := Submodule.span ℂ (range fun m : BallForcingMode R => T (m.source hA.continuousOn))
  let W := Submodule.span ℂ (separatedBallTests R)
  have hVW : W.map T.toLinearMap ≤ V.topologicalClosure := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, k, q, rfl⟩
    change T (separatedBallTest hg.continuous.continuousOn k q) ∈ V.topologicalClosure
    apply separatedBallTest_mem_of_solid hc hμ _ V.isClosed_topologicalClosure
    intro l P hP
    apply mem_closure_of_tendsto (tendsto_ballForcingCutoff_toLp hi
      (separatedBallTest hg.continuous.continuousOn k (complexSolidRestriction hP)))
    apply Eventually.of_forall
    intro n
    apply Submodule.subset_span
    refine ⟨cutoffBallMode hA hA₀ hg k hP n, congrArg T ?_⟩
    rw [cutoffBallMode_source]
    ext z
    change separatedBallTest _ k (complexSolidRestriction hP) z =
      (radialForcingCutoff R n z.1.1 : ℂ) *
        separatedBallTest hg.continuous.continuousOn k (complexSolidRestriction hP) z
    simp only [separatedBallTest_apply, mul_assoc, Function.comp_apply, Complex.ofRealCLM_apply]
  have hT : DenseRange T := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)
  have hd := hT.topologicalClosure_map_submodule (span_separatedBallTests_closure_eq_top R)
  apply top_unique
  rw [← hd]
  exact (W.map T.toLinearMap).topologicalClosure_minimal hVW V.isClosed_topologicalClosure

private noncomputable def ballPolarBaseMeasure (R : ℝ) : Measure (BallForcingDomain R) :=
  (((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod outerTorusMeasure).prod
    sphereProb

private instance ballPolarBaseMeasure_finite (R : ℝ) : IsFiniteMeasure (ballPolarBaseMeasure R) := by
  let E := Icc (0 : ℝ) R
  have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : E → ℝ)) := by
    constructor
    rw [comap_subtypeVal_apply measurableSet_Icc volume univ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  unfold ballPolarBaseMeasure
  infer_instance

/-- Physical polar volume on the ball times normalized time Haar measure.
The weight multiplies the hyperbolic volume element `sinh(r)^2 dr dω`,
where `dω` is the round, unnormalized area measure. -/
noncomputable def ballForcingMeasure (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    Measure (BallForcingDomain R) :=
  (ballPolarBaseMeasure R).withDensity fun z =>
    (volume : Measure Space).toSphere univ * ENNReal.ofReal (ρ z * Real.sinh z.1.1 ^ 2)

private theorem ballForcingMeasure_le (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ballForcingMeasure R ρ ≤ c • ballPolarBaseMeasure R := by
  let w : C(BallForcingDomain R, ℝ) :=
    ⟨fun z => ρ z * Real.sinh z.1.1 ^ 2,
      ρ.continuous.mul ((Real.continuous_sinh.comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).pow 2)⟩
  let c := (volume : Measure Space).toSphere univ * ENNReal.ofReal ‖w‖
  refine ⟨c, ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top, ?_⟩
  unfold ballForcingMeasure
  rw [← withDensity_const]
  apply withDensity_mono
  apply Eventually.of_forall
  intro z
  dsimp only [c]
  gcongr 2
  exact (le_abs_self (w z)).trans (by simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm z)

instance ballForcingMeasure_finite (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    IsFiniteMeasure (ballForcingMeasure R ρ) := by
  obtain ⟨c, hc, hle⟩ := ballForcingMeasure_le R ρ
  constructor
  exact (hle univ).trans_lt (ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _))

private theorem ae_ballForcingMeasure_radius_mem_Ioo (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    ∀ᵐ z ∂ballForcingMeasure R ρ, (z.1.1 : ℝ) ∈ Ioo 0 R := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let ν := (volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)
  have hν : ∀ᵐ r : Icc (0 : ℝ) R ∂ν, (r : ℝ) ∈ Ioo 0 R := by
    rw [ae_iff]
    change ((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ))
      {r : Icc (0 : ℝ) R | ¬ (r : ℝ) ∈ Ioo 0 R} = 0
    rw [comap_subtypeVal_apply measurableSet_Icc (volume : Measure ℝ) _]
    apply measure_mono_null (μ := (volume : Measure ℝ)) (t := ({0} : Set ℝ) ∪ {R}) _
      (measure_union_null (measure_singleton 0) (measure_singleton R))
    rintro r ⟨x, hx, rfl⟩
    have hp := x.property
    change ¬ ((0 : ℝ) < x ∧ (x : ℝ) < R) at hx
    have he : (x : ℝ) = 0 ∨ (x : ℝ) = R := by
      by_contra h
      exact hx ⟨lt_of_le_of_ne hp.1 (fun he => h (Or.inl he.symm)),
        lt_of_le_of_ne hp.2 (fun he => h (Or.inr he))⟩
    simpa only [mem_union, mem_singleton_iff] using he
  have h₁ : MeasurePreserving Prod.fst (ν.prod outerTorusMeasure) ν :=
    measurePreserving_fst
  have h₂ : MeasurePreserving Prod.fst (ballPolarBaseMeasure R)
      (ν.prod outerTorusMeasure) :=
    measurePreserving_fst
  exact h₂.quasiMeasurePreserving.ae (h₁.quasiMeasurePreserving.ae hν)

private theorem ballForcingMeasure_angular_marginal (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (ballForcingMeasure R ρ).map Prod.snd ≤ c • sphereProb := by
  obtain ⟨c, hc, hμ⟩ := ballForcingMeasure_le R ρ
  let ν := ((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod outerTorusMeasure
  have htop : ν univ ≠ ⊤ := by
    have h : ballPolarBaseMeasure R univ = ν univ := by
      change (ν.prod sphereProb) univ = _
      rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := sphereProb), mul_one]
    rw [← h]
    exact measure_ne_top _ _
  refine ⟨c * ν univ, ENNReal.mul_ne_top hc htop, ?_⟩
  have h := Measure.map_mono hμ (measurable_snd : Measurable (@Prod.snd _ UnitSphere))
  rw [Measure.map_smul c measurable_snd.aemeasurable, ballPolarBaseMeasure,
    Measure.map_snd_prod, smul_smul] at h
  exact h

/-- Every complex square-integrable source for physical ball volume and normalized
time Haar measure is approximated by a finite sum of separated modes. Each mode
carries a smooth even divided forcing with compact radial support away from the
center and the boundary. The returned coefficients have finite support. -/
theorem exists_ballForcingMode_approx {R : ℝ} (ρ : C(BallForcingDomain R, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (f : Lp ℂ 2 (ballForcingMeasure R ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BallForcingMode R →₀ ℂ,
      ‖c.sum (fun m a => a • ContinuousMap.toLp 2 (ballForcingMeasure R ρ) ℂ
        (m.source hA.continuousOn)) - f‖ < ε := by
  let M := fun m : BallForcingMode R =>
    ContinuousMap.toLp 2 (ballForcingMeasure R ρ) ℂ (m.source hA.continuousOn)
  obtain ⟨c, hc, hμ⟩ := ballForcingMeasure_angular_marginal R ρ
  have ht := span_ballForcingMode_closure_eq_top hc hμ
    (ae_ballForcingMeasure_radius_mem_Ioo R ρ) hA hA₀
  have hf : f ∈ closure (Submodule.span ℂ (range M) : Set _) := by
    change f ∈ (Submodule.span ℂ (range M)).topologicalClosure
    rw [show (Submodule.span ℂ (range M)).topologicalClosure = ⊤ from ht]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  exact ⟨a, by simpa only [dist_eq_norm_sub', Finsupp.linearCombination_apply] using hd⟩


/-- The angular time torus times the physical closed ball in regular coordinates. -/
abbrev BallForcingCartesian (R : ℝ) := OuterTorus × Metric.closedBall (0 : Space) R

instance (R : ℝ) : CompactSpace (BallForcingCartesian R) := by
  have : CompactSpace (Metric.closedBall (0 : Space) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  unfold BallForcingCartesian
  infer_instance

private theorem norm_ballForcing_smul {R : ℝ} (r : Icc (0 : ℝ) R) (y : UnitSphere) :
    ‖(r : ℝ) • (y : Space)‖ = (r : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.property.1,
    mem_sphere_zero_iff_norm.mp y.property, mul_one]

/-- The polar parametrization preserves both time angles and sends `(r, y)`
to the regular spatial point `r • y`. -/
noncomputable def ballForcingCartesianMap (R : ℝ) :
    C(BallForcingDomain R, BallForcingCartesian R) :=
  ⟨fun z => (z.1.2, ⟨(z.1.1 : ℝ) • (z.2 : Space), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ballForcing_smul]
    exact z.1.1.property.2⟩), (continuous_snd.comp continuous_fst).prodMk
      (((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).smul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)⟩

/-- The physical ball measure in regular Cartesian coordinates, including both
time angles, is the pushforward of the weighted hyperbolic polar volume. -/
noncomputable def ballForcingCartesianMeasure (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    Measure (BallForcingCartesian R) :=
  (ballForcingMeasure R ρ).map (ballForcingCartesianMap R)

instance (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    IsFiniteMeasure (ballForcingCartesianMeasure R ρ) := by
  unfold ballForcingCartesianMeasure
  infer_instance

private theorem BallForcingMode.continuousOn_divided_nonneg {R : ℝ} (m : BallForcingMode R) :
    ContinuousOn m.divided (Icc 0 R) :=
  m.smooth_divided.continuousOn.mono fun _ h =>
    ⟨(neg_nonpos.mpr (h.1.trans h.2)).trans h.1, h.2⟩

/-- The Cartesian amplitude is smooth through the center and up to the
boundary. Near the center it is identically zero by the radial cutoff. -/
theorem BallForcingMode.contDiffOn_cartesianAmplitude {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) :
    ContDiffOn ℝ ∞ (fun x : Space => A ‖x‖ * m.divided ‖x‖ * (m.harmonic x : ℂ))
      (Metric.closedBall 0 R) := by
  have hm : MapsTo (norm : Space → ℝ) (Metric.closedBall 0 R) (Icc 0 R) := by
    intro x hx
    exact ⟨norm_nonneg _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx⟩
  have hdiv : ContDiffOn ℝ ∞ m.divided (Icc 0 R) :=
    m.smooth_divided.mono fun _ hx => ⟨(neg_nonpos.mpr (hx.1.trans hx.2)).trans hx.1, hx.2⟩
  intro x hx
  by_cases h₀ : x = 0
  · subst x
    obtain ⟨δ, hδ, hv⟩ := m.vanishes_near_edge
    have he : (fun x : Space => A ‖x‖ * m.divided ‖x‖ * (m.harmonic x : ℂ)) =ᶠ[𝓝 (0 : Space)]
        fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt (x := (0 : Space)).eventually
        (gt_mem_nhds (by simpa using hδ : ‖(0 : Space)‖ < δ))] with y hy
      have hn : |‖y‖| ≤ δ := (abs_of_nonneg (norm_nonneg _)).trans_le hy.le
      simp only [hv _ (Or.inl hn), mul_zero, zero_mul]
    exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq he).contDiffWithinAt
  · have hn := (contDiffAt_norm ℝ (n := ∞) h₀).contDiffWithinAt
      (s := Metric.closedBall (0 : Space) R)
    exact (((hA ‖x‖ (hm hx)).comp x hn hm).mul
      ((hdiv ‖x‖ (hm hx)).comp x hn hm)).mul
      ((Complex.ofRealCLM.contDiff.comp m.isSolidHarmonic.contDiff).contDiffAt.contDiffWithinAt)

/-- The same separated forcing in Cartesian coordinates. The solid
harmonic supplies the degree factor in the radial amplitude. -/
noncomputable def BallForcingMode.cartesianSource {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) : C(BallForcingCartesian R, ℂ) := by
  let r : C(BallForcingCartesian R, Icc (0 : ℝ) R) :=
    ⟨fun z => ⟨‖(z.2 : Space)‖, norm_nonneg _,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property⟩,
      ((continuous_subtypeVal.comp continuous_snd).norm).subtype_mk _⟩
  exact ⟨fun z => A (r z) * m.divided (r z) * ballTimeCharacter m.frequency z.1 *
    (m.harmonic z.2 : ℂ),
    (((hA.domRestrict.comp r.continuous).mul
      (m.continuousOn_divided_nonneg.domRestrict.comp r.continuous)).mul
      ((ballTimeCharacter m.frequency).continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp
        (m.isSolidHarmonic.contDiff.continuous.comp (continuous_subtypeVal.comp continuous_snd)))⟩

/-- The polar and Cartesian forcing formulas agree under the polar parametrization. -/
theorem BallForcingMode.cartesianSource_comp {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) :
    (m.cartesianSource hA).comp (ballForcingCartesianMap R) = m.source hA := by
  ext z
  rw [m.source_apply]
  unfold BallForcingMode.cartesianSource
  change A ‖(z.1.1 : ℝ) • (z.2 : Space)‖ * m.divided ‖(z.1.1 : ℝ) • (z.2 : Space)‖ *
    ballTimeCharacter m.frequency z.1.2 * (m.harmonic ((z.1.1 : ℝ) • (z.2 : Space)) : ℂ) = _
  rw [norm_ballForcing_smul, m.isSolidHarmonic.homogeneous, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ac_rfl

/-- A finite sum of smooth separated modes approximates any `L²` forcing on
the actual time torus times the physical ball, in Cartesian coordinates. -/
theorem exists_cartesianBallForcingMode_approx {R : ℝ} (ρ : C(BallForcingDomain R, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R)) (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (f : Lp ℂ 2 (ballForcingCartesianMeasure R ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BallForcingMode R →₀ ℂ,
      ‖c.sum (fun m a => a • ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
        (m.cartesianSource hA.continuousOn)) - f‖ < ε := by
  let T := ballForcingCartesianMap R
  let hT : MeasurePreserving T (ballForcingMeasure R ρ) (ballForcingCartesianMeasure R ρ) :=
    ⟨T.continuous.measurable, rfl⟩
  let L : Lp ℂ 2 (ballForcingCartesianMeasure R ρ) →ₗᵢ[ℂ] Lp ℂ 2 (ballForcingMeasure R ρ) :=
    Lp.compMeasurePreservingₗᵢ ℂ T hT
  obtain ⟨c, hc⟩ := exists_ballForcingMode_approx ρ hA hA₀ (L f) hε
  refine ⟨c, ?_⟩
  have he (m : BallForcingMode R) :
      L (ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
        (m.cartesianSource hA.continuousOn)) =
        ContinuousMap.toLp 2 (ballForcingMeasure R ρ) ℂ (m.source hA.continuousOn) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
        (m.cartesianSource hA.continuousOn)) hT,
      hT.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (ballForcingCartesianMeasure R ρ)
          (m.cartesianSource hA.continuousOn)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (ballForcingMeasure R ρ) (m.source hA.continuousOn)]
      with z h₁ h₂ h₃
    change (Lp.compMeasurePreserving T hT _) z = _
    rw [h₁, h₃]
    change (ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
      (m.cartesianSource hA.continuousOn)) (T z) = m.source hA.continuousOn z
    rw [show (ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
      (m.cartesianSource hA.continuousOn)) (T z) =
        (m.cartesianSource hA.continuousOn) (T z) from h₂]
    exact DFunLike.congr_fun (m.cartesianSource_comp hA.continuousOn) z
  rw [← L.norm_map, map_sub, Finsupp.sum, map_sum]
  simpa only [Finsupp.sum, map_smul, he] using hc

/-- Each divided forcing coefficient, including its scalar weight in the finite
sum, can be passed directly to the complex regular ball-mode solver. -/
theorem BallForcingMode.exists_regularMode {R α ν : ℝ} (m : BallForcingMode R)
    (hR : 0 < R) (a b : ℂ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0) :
    ∃ u p : ℝ → ℂ,
      IsComplexRegularCenterSolution m.degree R a (fun x => b * m.divided x)
        (ballFourierC₁ α ν v) (ballFourierC₀ m.degree α ν v) u p ∧
      ContDiffOn ℝ ∞ u (Icc (-R) R) ∧ ContDiffOn ℝ ∞ p (Icc (-R) R) ∧
      (∀ x ∈ Icc (-R) R, u (-x) = u x ∧ p (-x) = -p x) :=
  exists_complexRegularBallMode m.degree hR a hv ho hw ha
    (contDiffOn_const.mul m.smooth_divided) (fun x => congrArg (b * ·) (m.even_divided x))

/-- The principal coefficient of the radial inverse, cast to the complex
mode equation, is smooth under its slope-denominator condition. -/
theorem contDiffOn_ballForcing_radialA {R α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => (radialA α (v x) : ℂ)) (Icc 0 R) := by
  have hsub : Icc (0 : ℝ) R ⊆ Icc (-R) R := fun _ hx =>
    ⟨(neg_nonpos.mpr (hx.1.trans hx.2)).trans hx.1, hx.2⟩
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.sub (contDiffOn_const.mul (hv.contDiffOn.pow 2))).div
      (contDiffOn_const.sub (hv.contDiffOn.pow 2)) (fun x hx => hw x (hsub hx)))

/-- Density for the actual principal coefficient of the unperturbed radial
inverse. Each term uses its degree, time frequency and divided forcing directly. -/
theorem exists_radialInverseBallForcing_approx {R α : ℝ} {v : ℝ → ℝ}
    (ρ : C(BallForcingDomain R, ℝ)) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (f : Lp ℂ 2 (ballForcingCartesianMeasure R ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BallForcingMode R →₀ ℂ,
      ‖c.sum (fun m a => a • ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
        (m.cartesianSource (contDiffOn_ballForcing_radialA (α := α) hv hw).continuousOn)) - f‖ < ε :=
  exists_cartesianBallForcingMode_approx ρ (contDiffOn_ballForcing_radialA (α := α) hv hw)
    (fun x hx => Complex.ofReal_ne_zero.mpr (ha x
      ⟨(neg_nonpos.mpr (hx.1.trans hx.2)).trans hx.1, hx.2⟩)) f hε

end NLW

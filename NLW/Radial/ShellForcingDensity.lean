module

public import NLW.Radial.BallForcingDensity
public import NLW.Radial.Coordinates

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Finite real forcing on the joined ball and shell

The phase variables use the two normalized circles in `OuterTorus`. The spatial
variables are the shell abscissa and a point of the round unit sphere.
-/

public section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology BigOperators

namespace NLW

/-- The closed shell interval, the two time phases, and the unit sphere. -/
abbrev ShellForcingDomain (a b : ℝ) := (Icc a b × OuterTorus) × UnitSphere

private theorem shellTimeCharacter_zero (θ : OuterTorus) : ballTimeCharacter (0, 0) θ = 1 := by
  simp [ballTimeCharacter_apply]

private noncomputable def separatedShellTest {a b : ℝ}
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)) :
    C(ShellForcingDomain a b, ℂ) :=
  ⟨fun z => g z.1.1 * ballTimeCharacter k z.1.2 * q z.2,
    ((hg.domRestrict.comp (continuous_fst.comp continuous_fst)).mul
      ((ballTimeCharacter k).continuous.comp (continuous_snd.comp continuous_fst))).mul
      (q.continuous.comp continuous_snd)⟩

private theorem separatedShellTest_apply {a b : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ))
    (z : ShellForcingDomain a b) :
    separatedShellTest hg k q z = g z.1.1 * ballTimeCharacter k z.1.2 * q z.2 := rfl

private def separatedShellTests (a b : ℝ) : Set C(ShellForcingDomain a b, ℂ) :=
  {f | ∃ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)),
      separatedShellTest hg.continuous.continuousOn k q = f}

private noncomputable def separatedShellAlgebra (a b : ℝ) :
    StarSubalgebra ℂ C(ShellForcingDomain a b, ℂ) where
  carrier := Submodule.span ℂ (separatedShellTests a b)
  add_mem' := (Submodule.span ℂ (separatedShellTests a b)).add_mem
  algebraMap_mem' c := by
    change algebraMap ℂ C(ShellForcingDomain a b, ℂ) c ∈ Submodule.span ℂ (separatedShellTests a b)
    apply Submodule.subset_span
    refine ⟨fun _ => c, contDiff_const, (0, 0), 1, ?_⟩
    ext z
    simp [separatedShellTest_apply, shellTimeCharacter_zero]
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℂ (separatedShellTests a b) at hf
    change g ∈ Submodule.span ℂ (separatedShellTests a b) at hg
    change f * g ∈ Submodule.span ℂ (separatedShellTests a b)
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      obtain ⟨a, ha, k, p, rfl⟩ := hf
      obtain ⟨b, hb, j, q, rfl⟩ := hg
      apply Submodule.subset_span
      refine ⟨fun r => a r * b r, ha.mul hb, (k.1 + j.1, k.2 + j.2), p * q, ?_⟩
      ext z
      simp only [separatedShellTest_apply, ballTimeCharacter_apply, AddCircle.fourier_add,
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
    change f ∈ Submodule.span ℂ (separatedShellTests a b) at hf
    change star f ∈ Submodule.span ℂ (separatedShellTests a b)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, k, q, rfl⟩ := hf
      apply Submodule.subset_span
      refine ⟨fun r => star (g r), Complex.conjCLE.contDiff.comp hg, (-k.1, -k.2),
        star q, ?_⟩
      ext z
      simp only [separatedShellTest_apply, ballTimeCharacter_apply, ContinuousMap.star_apply,
        AddCircle.fourier_neg, star_mul', Complex.star_def]
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [star_add] using add_mem ihf ihg
    | smul c f hf ih => simpa only [star_smul] using Submodule.smul_mem _ (star c) ih

private theorem separatedShellAlgebra_separatesPoints (a b : ℝ) :
    (separatedShellAlgebra a b).SeparatesPoints := by
  have mem {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) (q : C(UnitSphere, ℂ)) :
      separatedShellTest hg.continuous.continuousOn k q ∈ separatedShellAlgebra a b :=
    Submodule.subset_span (s := separatedShellTests a b) ⟨g, hg, k, q, rfl⟩
  intro x y hxy
  by_cases hr : x.1.1 = y.1.1
  · by_cases hθ₁ : x.1.2.1 = y.1.2.1
    · by_cases hθ₂ : x.1.2.2 = y.1.2.2
      · have hω : x.2 ≠ y.2 := fun h => hxy (Prod.ext (Prod.ext hr (Prod.ext hθ₁ hθ₂)) h)
        let q : C(UnitSphere, ℂ) := ⟨fun z => (dist z x.2 : ℂ), by fun_prop⟩
        refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (0, 0) q, rfl⟩, ?_⟩
        simpa [separatedShellTest_apply, shellTimeCharacter_zero, q, eq_comm (a := (0 : ℂ))] using
          (Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr hω.symm))
      · refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (0, 1) 1, rfl⟩, ?_⟩
        simpa [separatedShellTest_apply, ballTimeCharacter_apply,
          AddCircle.fourier_one, Circle.coe_inj] using
          (AddCircle.injective_toCircle (T := 1) one_ne_zero).ne hθ₂
    · refine ⟨_, ⟨_, mem (contDiff_const (c := (1 : ℂ))) (1, 0) 1, rfl⟩, ?_⟩
      simpa [separatedShellTest_apply, ballTimeCharacter_apply,
        AddCircle.fourier_one, Circle.coe_inj] using
        (AddCircle.injective_toCircle (T := 1) one_ne_zero).ne hθ₁
  · refine ⟨_, ⟨_, mem Complex.ofRealCLM.contDiff (0, 0) 1, rfl⟩, ?_⟩
    simpa [separatedShellTest_apply, shellTimeCharacter_zero, Subtype.ext_iff] using hr

private theorem span_separatedShellTests_closure_eq_top (a b : ℝ) :
    (Submodule.span ℂ (separatedShellTests a b)).topologicalClosure = ⊤ := by
  exact congrArg (fun A : StarSubalgebra ℂ C(ShellForcingDomain a b, ℂ) =>
    A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separatedShellAlgebra_separatesPoints a b))


local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem memLp_mulReal {X : Type*} [TopologicalSpace X] [CompactSpace X]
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
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := fun f => (memLp_mulReal w f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mulReal w (f + g)).coeFn_toLp, (memLp_mulReal w f).coeFn_toLp, (memLp_mulReal w g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_mulReal w f).toLp _) ((memLp_mulReal w g).toLp _)] with x hfg hf hg ha hb
        rw [hfg, hb]
        change w x * ((f + g) x : ℂ) = _ + _
        rw [hf, hg, ha]
        simp [mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mulReal w (c • f)).coeFn_toLp, (memLp_mulReal w f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_mulReal w f).toLp _)] with x hcf hf ha hb
        change ((memLp_mulReal w (c • f)).toLp _) x = (c • (memLp_mulReal w f).toLp _) x
        rw [hcf, hb]
        change w x * ((c • f) x : ℂ) = c • ((memLp_mulReal w f).toLp _) x
        rw [hf, ha]
        change w x * (((c * f x : ℝ) : ℂ)) = c • (w x * (f x : ℂ))
        rw [Complex.ofReal_mul, Complex.real_smul, mul_left_comm (w x)] }
  exact L.mkContinuous ‖w‖ fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul ((memLp_mulReal w f).coeFn_toLp.mono fun x hx => by
      change ‖((memLp_mulReal w f).toLp _) x‖ ≤ ‖w‖ * ‖f x‖
      rw [hx, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (norm_nonneg _))

private theorem coe_mulRealL2 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (w : C(X, ℂ)) (f : Lp ℝ 2 μ) :
    mulRealL2 w f =ᵐ[μ] fun x => w x * (f x : ℂ) := by
  unfold mulRealL2
  exact (memLp_mulReal w f).coeFn_toLp

private noncomputable def liftShellAngularL2 {a b : ℝ} {μ : Measure (ShellForcingDomain a b)}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (w : C(ShellForcingDomain a b, ℂ)) : Lp ℝ 2 sphereProb →L[ℝ] Lp ℂ 2 μ :=
  (mulRealL2 w).comp
    (((Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      ⟨measurable_snd, rfl⟩).toContinuousLinearMap).comp (Lp.LpToLpOfMeasureLeSMul hc hμ))

private theorem coe_liftShellAngularL2 {a b : ℝ} {μ : Measure (ShellForcingDomain a b)}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (w : C(ShellForcingDomain a b, ℂ)) (f : Lp ℝ 2 sphereProb) :
    liftShellAngularL2 hc hμ w f =ᵐ[μ] fun x => w x * (f x.2 : ℂ) := by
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

private theorem separatedShellTest_mem_of_solid {a b : ℝ} {μ : Measure (ShellForcingDomain a b)}
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (V : Submodule ℂ (Lp ℂ 2 μ)) (hV : IsClosed (V : Set (Lp ℂ 2 μ)))
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) (k : ℤ × ℤ)
    (hsolid : ∀ (l : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic l P),
      ContinuousMap.toLp 2 μ ℂ (separatedShellTest hg k (complexSolidRestriction hP)) ∈ V)
    (q : C(UnitSphere, ℂ)) :
    ContinuousMap.toLp 2 μ ℂ (separatedShellTest hg k q) ∈ V := by
  let w := separatedShellTest hg k 1
  let L := liftShellAngularL2 hc hμ w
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
        ContinuousMap.toLp 2 μ ℂ (separatedShellTest hg k (complexSolidRestriction hP)) := by
      apply Lp.ext
      filter_upwards [coe_liftShellAngularL2 hc hμ w (solidHarmonicRestrictionL2 hP),
        hp.quasiMeasurePreserving.ae_eq_comp he,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (separatedShellTest hg k (complexSolidRestriction hP))]
        with x h₁ h₂ h₃
      change (liftShellAngularL2 hc hμ w (solidHarmonicRestrictionL2 hP)) x = _
      rw [h₁, h₃]
      change (solidHarmonicRestrictionL2 hP) x.2 = P x.2 at h₂
      rw [h₂]
      simp [w, separatedShellTest_apply, complexSolidRestriction]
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
  have heq : ContinuousMap.toLp 2 μ ℂ (separatedShellTest hg k q) =
      L (ContinuousMap.toLp 2 sphereProb ℝ qr) + Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi) := by
    let hp : MeasurePreserving (@Prod.snd _ UnitSphere) μ (μ.map Prod.snd) :=
      ⟨measurable_snd, rfl⟩
    have transfer {a b : UnitSphere → ℝ} (h : a =ᵐ[sphereProb] b) :=
      hp.quasiMeasurePreserving.ae_eq_comp ((Measure.absolutelyContinuous_of_le_smul hμ).ae_eq h)
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (separatedShellTest hg k q),
      coe_liftShellAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qr),
      coe_liftShellAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qi),
      transfer (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb qr),
      transfer (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb qi),
      Lp.coeFn_add (L (ContinuousMap.toLp 2 sphereProb ℝ qr))
        (Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi)),
      Lp.coeFn_smul Complex.I (L (ContinuousMap.toLp 2 sphereProb ℝ qi))]
      with x hq hr hi hqr hqi ha hs
    rw [hq, ha]
    change separatedShellTest hg k q x =
      L (ContinuousMap.toLp 2 sphereProb ℝ qr) x +
        (Complex.I • L (ContinuousMap.toLp 2 sphereProb ℝ qi)) x
    rw [hs]
    change (ContinuousMap.toLp 2 sphereProb ℝ qr) x.2 = qr x.2 at hqr
    change (ContinuousMap.toLp 2 sphereProb ℝ qi) x.2 = qi x.2 at hqi
    change separatedShellTest hg k q x =
      (liftShellAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qr)) x +
        Complex.I * (liftShellAngularL2 hc hμ w (ContinuousMap.toLp 2 sphereProb ℝ qi)) x
    rw [hr, hi, hqr, hqi]
    simp only [w, qr, qi, separatedShellTest_apply, one_apply, mul_one, ContinuousMap.coe_mk]
    rw [mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I, Complex.re_add_im]
  rw [heq]
  exact V.add_mem (hall _) (V.smul_mem _ (hall _))


private noncomputable def radialForcingCutoff (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (r - a) - 1) *
    Real.smoothTransition (((n : ℝ) + 1) * (b - r) - 1)

private theorem contDiff_radialForcingCutoff (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (radialForcingCutoff a b n) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

private theorem radialForcingCutoff_mem_Icc (a b : ℝ) (n : ℕ) (r : ℝ) :
    radialForcingCutoff a b n r ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by simp [Real.smoothTransition.le_one])⟩

private theorem radialForcingCutoff_eq_zero (a b : ℝ) (n : ℕ) (r : ℝ)
    (hr : r ≤ a + 1 / ((n : ℝ) + 1) ∨ b - 1 / ((n : ℝ) + 1) ≤ r) :
    radialForcingCutoff a b n r = 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rcases hr with hr | hr
  · have hs : r - a ≤ 1 / ((n : ℝ) + 1) := by linarith only [hr]
    have he := (le_div_iff₀ hn).mp hs
    unfold radialForcingCutoff
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n : ℝ) + 1) * (r - a) - 1)
      (by linarith only [he]), zero_mul]
  · have hs : b - r ≤ 1 / ((n : ℝ) + 1) := by linarith only [hr]
    have he := (le_div_iff₀ hn).mp hs
    unfold radialForcingCutoff
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n : ℝ) + 1) * (b - r) - 1)
      (by linarith only [he]), mul_zero]

private theorem eventually_radialForcingCutoff_eq_one {a b r : ℝ} (hr : r ∈ Ioo a b) :
    ∀ᶠ n : ℕ in atTop, radialForcingCutoff a b n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / (r - a)) (2 / (b - r)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hr.1)).mp ((le_max_left _ _).trans_lt hN)
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hr.2)).mp ((le_max_right _ _).trans_lt hN)
  have h₃ := mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hr.1.le)
  have h₄ := mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hr.2.le)
  unfold radialForcingCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h₁, h₃, sub_pos.mpr hr.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [h₂, h₄, sub_pos.mpr hr.2]), one_mul]

private theorem tendsto_shellForcingCutoff_toLp {a b : ℝ} {μ : Measure (ShellForcingDomain a b)}
    [IsFiniteMeasure μ] (hi : ∀ᵐ z ∂μ, (z.1.1 : ℝ) ∈ Ioo a b)
    (F : C(ShellForcingDomain a b, ℂ)) :
    let G (n : ℕ) : C(ShellForcingDomain a b, ℂ) :=
      ⟨fun z => (radialForcingCutoff a b n z.1.1 : ℂ) * F z,
        (Complex.continuous_ofReal.comp ((contDiff_radialForcingCutoff a b n).continuous.comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)))).mul F.continuous⟩
    Tendsto (fun n => ContinuousMap.toLp 2 μ ℂ (G n)) atTop
      (𝓝 (ContinuousMap.toLp 2 μ ℂ F)) := by
  intro G
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (μ := μ) (p := 2)
    (fun n => (G n : ShellForcingDomain a b → ℂ)) (fun n => ContinuousMap.memLp (p := 2) (μ := μ) ℂ (G n)) F (ContinuousMap.memLp (p := 2) (μ := μ) ℂ F)).mpr
  have hmeas (n : ℕ) : AEStronglyMeasurable ((G n : ShellForcingDomain a b → ℂ) - (F : ShellForcingDomain a b → ℂ)) μ :=
    ((G n).continuous.sub F.continuous).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hmeas _)]
  have hb (n : ℕ) (z : ShellForcingDomain a b) : ‖G n z - F z‖ ≤ ‖F‖ := by
    change ‖(radialForcingCutoff a b n z.1.1 : ℂ) * F z - F z‖ ≤ ‖F‖
    have hc := radialForcingCutoff_mem_Icc a b n z.1.1
    have he : |radialForcingCutoff a b n z.1.1 - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
    calc
      _ = ‖((radialForcingCutoff a b n z.1.1 : ℂ) - 1) * F z‖ := by rw [sub_mul, one_mul]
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
        ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (hb n z)) (by norm_num))
      (by simp only [lintegral_const]; finiteness)
      (hi.mono fun z hz => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_radialForcingCutoff_eq_one hz] with n hn
        simp [G, hn]))
  simpa using hdom.ennrpow_const (1 / (2 : ℝ≥0∞).toReal)

private noncomputable def shellBaseMeasure (a b : ℝ) : Measure (ShellForcingDomain a b) :=
  (((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod outerTorusMeasure).prod
    sphereProb

private instance shellBaseMeasure_finite (a b : ℝ) : IsFiniteMeasure (shellBaseMeasure a b) := by
  let E := Icc a b
  have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : E → ℝ)) := by
    constructor
    rw [comap_subtypeVal_apply measurableSet_Icc volume Set.univ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  unfold shellBaseMeasure
  infer_instance

/-- Physical cylinder volume, weighted by the angular density, times normalized
time Haar measure. The sphere of radius `R` contributes its area factor `R²`. -/
noncomputable def shellForcingMeasure (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    Measure (ShellForcingDomain a b) :=
  (shellBaseMeasure a b).withDensity fun z =>
    (volume : Measure Space).toSphere univ * ENNReal.ofReal (ρ z.2 * R ^ 2)

/-- The physical shell measure is weighted Lebesgue measure in the shell
abscissa times phase Haar measure and round angular area of radius `R`. -/
theorem shellForcingMeasure_eq_withDensity (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    shellForcingMeasure a b R ρ =
      ((((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod
        outerTorusMeasure).prod sphereProb).withDensity
          (fun z => (volume : Measure Space).toSphere univ * ENNReal.ofReal (ρ z.2 * R ^ 2)) := by
  unfold shellForcingMeasure shellBaseMeasure
  rfl

private theorem shellForcingMeasure_le (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ shellForcingMeasure a b R ρ ≤ c • shellBaseMeasure a b := by
  let w : C(ShellForcingDomain a b, ℝ) :=
    ⟨fun z => ρ z.2 * R ^ 2, (ρ.continuous.comp continuous_snd).mul continuous_const⟩
  let c := (volume : Measure Space).toSphere univ * ENNReal.ofReal ‖w‖
  refine ⟨c, ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top, ?_⟩
  unfold shellForcingMeasure
  rw [← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall fun z => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal ((le_abs_self (w z)).trans
      (by simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm z))) _

instance shellForcingMeasure_finite (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    IsFiniteMeasure (shellForcingMeasure a b R ρ) := by
  obtain ⟨c, hc, hle⟩ := shellForcingMeasure_le a b R ρ
  have := Measure.smul_finite (shellBaseMeasure a b) hc
  exact isFiniteMeasure_of_le _ hle

private theorem ae_shellForcingMeasure_radius_mem_Ioo (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    ∀ᵐ z ∂shellForcingMeasure a b R ρ, (z.1.1 : ℝ) ∈ Ioo a b := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let ν := (volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)
  have hν : ∀ᵐ r : Icc a b ∂ν, (r : ℝ) ∈ Ioo a b := by
    rw [ae_iff]
    change ((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ))
      {r : Icc a b | ¬ (r : ℝ) ∈ Ioo a b} = 0
    rw [comap_subtypeVal_apply measurableSet_Icc (volume : Measure ℝ) _]
    apply measure_mono_null (μ := (volume : Measure ℝ)) (t := ({a} : Set ℝ) ∪ {b}) _
      (measure_union_null (measure_singleton a) (measure_singleton b))
    rintro r ⟨x, hx, rfl⟩
    have hp := x.property
    change ¬ (a < x ∧ (x : ℝ) < b) at hx
    have he : (x : ℝ) = a ∨ (x : ℝ) = b := by
      by_contra h
      exact hx ⟨lt_of_le_of_ne hp.1 (fun he => h (Or.inl he.symm)),
        lt_of_le_of_ne hp.2 (fun he => h (Or.inr he))⟩
    simpa only [mem_union, mem_singleton_iff] using he
  have h₁ : MeasurePreserving Prod.fst (ν.prod outerTorusMeasure) ν :=
    measurePreserving_fst
  have h₂ : MeasurePreserving Prod.fst (shellBaseMeasure a b)
      (ν.prod outerTorusMeasure) :=
    measurePreserving_fst
  exact h₂.quasiMeasurePreserving.ae (h₁.quasiMeasurePreserving.ae hν)

private theorem shellForcingMeasure_angular_marginal (a b R : ℝ) (ρ : C(UnitSphere, ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (shellForcingMeasure a b R ρ).map Prod.snd ≤ c • sphereProb := by
  obtain ⟨c, hc, hμ⟩ := shellForcingMeasure_le a b R ρ
  let ν := ((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod outerTorusMeasure
  have htop : ν univ ≠ ⊤ := by
    have h : shellBaseMeasure a b univ = ν univ := by
      change (ν.prod sphereProb) univ = _
      rw [← univ_prod_univ, Measure.prod_prod, show sphereProb univ = 1 from measure_univ, mul_one]
    rw [← h]
    exact measure_ne_top _ _
  refine ⟨c * ν univ, ENNReal.mul_ne_top hc htop, ?_⟩
  have h := Measure.map_mono hμ (measurable_snd : Measurable (@Prod.snd _ UnitSphere))
  rw [Measure.map_smul c measurable_snd.aemeasurable, shellBaseMeasure, Measure.map_snd_prod, smul_smul] at h
  exact h

/-- A single shell mode with a smooth radial amplitude supported in a compact
subinterval of the open shell. -/
structure ShellForcingMode (a b : ℝ) where
  frequency : ℤ × ℤ
  degree : ℕ
  harmonic : Space → ℝ
  isSolidHarmonic : IsSolidHarmonic degree harmonic
  radial : ℝ → ℂ
  smooth_radial : ContDiff ℝ ∞ radial
  vanishes_near_edge : ∃ δ : ℝ, 0 < δ ∧
    ∀ x, x ≤ a + δ ∨ b - δ ≤ x → radial x = 0

/-- The radial factor has compact topological support strictly inside the shell. -/
theorem ShellForcingMode.compact_radial_support {a b : ℝ} (m : ShellForcingMode a b) :
    HasCompactSupport m.radial ∧ tsupport m.radial ⊆ Ioo a b := by
  obtain ⟨δ, hδ, hzero⟩ := m.vanishes_near_edge
  have hsub : tsupport m.radial ⊆ Icc (a + δ) (b - δ) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change m.radial x ≠ 0 at hx
    exact ⟨le_of_not_gt (fun h => hx (hzero x (Or.inl h.le))),
      le_of_not_gt (fun h => hx (hzero x (Or.inr h.le)))⟩
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
    fun x hx => ⟨by linarith only [(hsub hx).1, hδ],
      by linarith only [(hsub hx).2, hδ]⟩⟩

/-- The complex shell source on the closed product domain. -/
noncomputable def ShellForcingMode.source {a b : ℝ} (m : ShellForcingMode a b) :
    C(ShellForcingDomain a b, ℂ) :=
  separatedShellTest m.smooth_radial.continuous.continuousOn m.frequency
    (complexSolidRestriction m.isSolidHarmonic)

/-- Evaluation of the separated shell source. -/
theorem ShellForcingMode.source_apply {a b : ℝ} (m : ShellForcingMode a b)
    (z : ShellForcingDomain a b) :
    m.source z = m.radial z.1.1 * ballTimeCharacter m.frequency z.1.2 *
      (m.harmonic z.2 : ℂ) := by
  unfold ShellForcingMode.source
  rw [separatedShellTest_apply]
  rfl

private noncomputable def cutoffShellMode {a b : ℝ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (k : ℤ × ℤ) {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (n : ℕ) : ShellForcingMode a b where
  frequency := k
  degree := l
  harmonic := P
  isSolidHarmonic := hP
  radial x := (radialForcingCutoff a b n x : ℂ) * g x
  smooth_radial :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_radialForcingCutoff a b n)).mul hg
  vanishes_near_edge := by
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro x hx
    rw [radialForcingCutoff_eq_zero a b n x hx, Complex.ofReal_zero, zero_mul]

private theorem span_shellForcingMode_closure_eq_top {a b : ℝ}
    {μ : Measure (ShellForcingDomain a b)} [IsFiniteMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ.map Prod.snd ≤ c • sphereProb)
    (hi : ∀ᵐ z ∂μ, (z.1.1 : ℝ) ∈ Ioo a b) :
    (Submodule.span ℂ (range fun m : ShellForcingMode a b =>
      ContinuousMap.toLp 2 μ ℂ (m.source))).topologicalClosure = ⊤ := by
  let T : C(ShellForcingDomain a b, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let V := Submodule.span ℂ (range fun m : ShellForcingMode a b => T m.source)
  let W := Submodule.span ℂ (separatedShellTests a b)
  have hVW : W.map T.toLinearMap ≤ V.topologicalClosure := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, k, q, rfl⟩
    change T (separatedShellTest hg.continuous.continuousOn k q) ∈ V.topologicalClosure
    apply separatedShellTest_mem_of_solid hc hμ _ V.isClosed_topologicalClosure
    intro l P hP
    apply mem_closure_of_tendsto (tendsto_shellForcingCutoff_toLp hi
      (separatedShellTest hg.continuous.continuousOn k (complexSolidRestriction hP)))
    apply Eventually.of_forall
    intro n
    apply Submodule.subset_span
    refine ⟨cutoffShellMode hg k hP n, congrArg T ?_⟩
    ext z
    simp only [ShellForcingMode.source_apply, cutoffShellMode, separatedShellTest_apply,
      complexSolidRestriction, ContinuousMap.coe_mk]
    ac_rfl
  have hd := (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)).topologicalClosure_map_submodule (span_separatedShellTests_closure_eq_top a b)
  apply top_unique
  rw [← hd]
  exact (W.map T.toLinearMap).topologicalClosure_minimal hVW V.isClosed_topologicalClosure

/-- Finite complex separated modes are dense for the physical shell measure. -/
theorem exists_shellForcingMode_approx {a b R : ℝ} (ρ : C(UnitSphere, ℝ))
    (f : Lp ℂ 2 (shellForcingMeasure a b R ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ShellForcingMode a b →₀ ℂ,
      ‖c.sum (fun m u => u • ContinuousMap.toLp 2 (shellForcingMeasure a b R ρ) ℂ
        m.source) - f‖ < ε := by
  let M := fun m : ShellForcingMode a b =>
    ContinuousMap.toLp 2 (shellForcingMeasure a b R ρ) ℂ m.source
  obtain ⟨c, hc, hμ⟩ := shellForcingMeasure_angular_marginal a b R ρ
  have ht := span_shellForcingMode_closure_eq_top hc hμ
    (ae_shellForcingMeasure_radius_mem_Ioo a b R ρ)
  have hf : f ∈ closure (Submodule.span ℂ (range M) : Set _) := by
    change f ∈ (Submodule.span ℂ (range M)).topologicalClosure
    rw [show (Submodule.span ℂ (range M)).topologicalClosure = ⊤ from ht]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  exact ⟨c, by simpa only [dist_eq_norm_sub', Finsupp.linearCombination_apply] using hd⟩

/-- The real part of a continuous complex representative. -/
noncomputable def realForcingPart {X : Type*} [TopologicalSpace X]
    (F : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun z => (F z).re, Complex.continuous_re.comp F.continuous⟩

/-- A complex source and its conjugate give one real summand. -/
theorem ofReal_realForcingPart_apply {X : Type*} [TopologicalSpace X]
    (F : C(X, ℂ)) (z : X) :
    (realForcingPart F z : ℂ) = (F z + star (F z)) / 2 := by
  change ((F z).re : ℂ) = (F z + star (F z)) / 2
  rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (2 : ℂ),
    mul_div_cancel_right₀ _ (by norm_num)]

private theorem norm_realForcingPart_sub_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : C(X, ℂ)) (f : Lp ℝ 2 μ) :
    ‖ContinuousMap.toLp 2 μ ℝ (realForcingPart F) - f‖ ≤
      ‖ContinuousMap.toLp 2 μ ℂ F - Complex.ofRealCLM.compLp f‖ := by
  let L := Complex.reCLM.compLpL (2 : ℝ≥0∞) μ
  have hF : L (ContinuousMap.toLp 2 μ ℂ F) =
      ContinuousMap.toLp 2 μ ℝ (realForcingPart F) := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (ContinuousMap.toLp 2 μ ℂ F),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (realForcingPart F)]
      with z h₁ h₂ h₃
    change (L (ContinuousMap.toLp 2 μ ℂ F)) z = _
    rw [h₁, h₂, h₃]
    rfl
  have hf : L (Complex.ofRealCLM.compLp f) = f := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with z h₁ h₂
    change (L (Complex.ofRealCLM.compLp f)) z = _
    rw [h₁, h₂]
    rfl
  have hL : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  let e := ContinuousMap.toLp 2 μ ℂ F - Complex.ofRealCLM.compLp f
  have he : L e = ContinuousMap.toLp 2 μ ℝ (realForcingPart F) - f := by
    rw [show e = _ - _ from rfl, map_sub, hF, hf]
  rw [← he]
  change ‖Complex.reCLM.compLp e‖ ≤ ‖e‖
  exact (Complex.reCLM.norm_compLp_le e).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg e))


/-- Conjugation reverses the frequency on each phase circle. -/
theorem star_ballTimeCharacter_apply (k : ℤ × ℤ) (θ : OuterTorus) :
    star (ballTimeCharacter k θ) = ballTimeCharacter (-k.1, -k.2) θ := by
  simp only [ballTimeCharacter_apply, star_mul', AddCircle.fourier_neg, Complex.star_def]

/-- The globally defined real shell summand pairs a complex separated product
with the conjugate product at the opposite torus frequency. -/
noncomputable def ShellForcingMode.realSource {a b : ℝ} (m : ShellForcingMode a b)
    (c : ℂ) (x : ℝ) (θ : OuterTorus) (y : UnitSphere) : ℝ :=
  (c * (m.radial x * ballTimeCharacter m.frequency θ * (m.harmonic y : ℂ))).re

/-- The two opposite-frequency terms of the real shell summand. -/
theorem ShellForcingMode.realSource_pair {a b : ℝ} (m : ShellForcingMode a b)
    (c : ℂ) (x : ℝ) (θ : OuterTorus) (y : UnitSphere) :
    (m.realSource c x θ y : ℂ) =
      (c * (m.radial x * ballTimeCharacter m.frequency θ * (m.harmonic y : ℂ)) +
        star c * (star (m.radial x) *
          ballTimeCharacter (-m.frequency.1, -m.frequency.2) θ * (m.harmonic y : ℂ))) / 2 := by
  unfold ShellForcingMode.realSource
  have h (z : ℂ) : (z.re : ℂ) = (z + star z) / 2 := by
    rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (2 : ℂ),
    mul_div_cancel_right₀ _ (by norm_num)]
  rw [h]
  simp only [star_mul', star_ballTimeCharacter_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- Continuous representative of the finite real shell sum. -/
noncomputable def shellForcingSum {a b : ℝ} (c : ShellForcingMode a b →₀ ℂ) :
    C(ShellForcingDomain a b, ℝ) :=
  realForcingPart (c.sum fun m u => u • m.source)

/-- The representative is a finite sum of the globally defined real shell modes. -/
theorem shellForcingSum_apply {a b : ℝ} (c : ShellForcingMode a b →₀ ℂ)
    (z : ShellForcingDomain a b) :
    shellForcingSum c z = c.sum (fun m u => m.realSource u z.1.1 z.1.2 z.2) := by
  classical
  change ((c.sum fun m u => u • m.source) z).re = _
  have h : (c.sum fun m u => u • m.source) z =
      ∑ m ∈ c.support, (c m) * m.source z := by
    simpa only [Finsupp.sum, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul]
      using map_sum (ContinuousMap.evalCLM ℂ z) (fun m => (c m) • m.source) c.support
  rw [h]
  change Complex.reCLM (∑ m ∈ c.support, (c m) * m.source z) = _
  simp only [map_sum, Complex.reCLM_apply, Finsupp.sum, ShellForcingMode.source_apply,
    ShellForcingMode.realSource]

/-- Any finite family of positive collar widths has a common positive lower bound. -/
private theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s hi ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun j hj => hw j (Finset.mem_insert_of_mem hj)
    refine ⟨min δ (w i), lt_min hδ (hw i (Finset.mem_insert_self _ _)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle j hj)

/-- Every finite shell sum vanishes on common collars of both endpoints,
including on the zero extensions beyond the shell. -/
theorem shellForcingSum_zero_collar {a b : ℝ} (c : ShellForcingMode a b →₀ ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x θ y, x ≤ a + δ ∨ b - δ ≤ x →
      c.sum (fun m u => m.realSource u x θ y) = 0 := by
  classical
  choose w hw hzero using fun m : ShellForcingMode a b => m.vanishes_near_edge
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_finset c.support w (fun m _ => hw m)
  refine ⟨δ, hδ, ?_⟩
  intro x θ y hx
  apply Finset.sum_eq_zero
  intro m hm
  have h := hle m hm
  have hz := hzero m x (hx.imp (fun h' => by linarith only [h, h'])
    (fun h' => by linarith only [h, h']))
  simp only [ShellForcingMode.realSource, hz, zero_mul, mul_zero, Complex.zero_re]

/-- Finite real separated sums with shell-interior radial support approximate
every real source in the physical shell norm. -/
theorem exists_shellForcingSum_approx {a b R : ℝ} (ρ : C(UnitSphere, ℝ))
    (f : Lp ℝ 2 (shellForcingMeasure a b R ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ShellForcingMode a b →₀ ℂ,
      ‖ContinuousMap.toLp 2 (shellForcingMeasure a b R ρ) ℝ (shellForcingSum c) - f‖ < ε := by
  obtain ⟨c, hc⟩ := exists_shellForcingMode_approx ρ (Complex.ofRealCLM.compLp f) hε
  refine ⟨c, (norm_realForcingPart_sub_le _ f).trans_lt ?_⟩
  classical
  simpa only [Finsupp.sum, map_sum, map_smul] using hc

/-- If both representatives vanish near the interface in their own coordinates,
the inverse time translation and physical source multiplier give equality
throughout an open neighborhood in the physical radial chart. -/
theorem eventually_shell_source_transition_of_zero_collars
    {ξc xc ε : ℝ} {x κ d H : ℝ → ℝ} (Ω : ℝ × ℝ)
    {f g : ℝ → OuterTorus → UnitSphere → ℝ}
    (hx : ContinuousAt x ξc) (hxc : x ξc = xc)
    (hf : ∀ᶠ ξ in 𝓝 ξc, ∀ θ y, f ξ θ y = 0)
    (hg : ∀ᶠ u in 𝓝 xc, ∀ θ y, g u θ y = 0) :
    ∀ᶠ ξ in 𝓝 ξc, ∀ θ y,
      g (x ξ) θ y =
        (d ξ * ε ^ 2 / (4 * κ ξ)) *
          f ξ (θ - outerPhaseShift Ω (H ξ / ε)) y := by
  have hcomp : Tendsto x (𝓝 ξc) (𝓝 xc) := hxc ▸ hx
  filter_upwards [hf, hcomp.eventually hg] with ξ h₁ h₂ θ y
  rw [h₂, h₁, mul_zero]

/-- A finite real shell sum is zero on an open neighborhood of the interface.
Its radial factors are already defined by zero on the opposite side. -/
theorem shellForcingSum_eventually_zero {a b : ℝ} (c : ShellForcingMode a b →₀ ℂ) :
    ∀ᶠ x in 𝓝 b, ∀ θ y, c.sum (fun m u => m.realSource u x θ y) = 0 := by
  obtain ⟨δ, hδ, hz⟩ := shellForcingSum_zero_collar c
  have h : b - δ < b := sub_lt_self _ hδ
  filter_upwards [lt_mem_nhds h] with x hx θ y
  exact hz x θ y (Or.inr hx.le)

/-- A globally defined real ball summand. Its divided radial factor already
vanishes beyond the physical ball and near its boundary. -/
noncomputable def BallForcingMode.realSource {R : ℝ} (m : BallForcingMode R)
    (A : ℝ → ℂ) (c : ℂ) (r : ℝ) (θ : OuterTorus) (y : UnitSphere) : ℝ :=
  (c * (A r * (r : ℂ) ^ m.degree * m.divided r *
    ballTimeCharacter m.frequency θ * (m.harmonic y : ℂ))).re

/-- The continuous real representative of the finite ball sum. -/
noncomputable def ballForcingSum {R : ℝ} {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R))
    (c : BallForcingMode R →₀ ℂ) : C(BallForcingDomain R, ℝ) :=
  realForcingPart (c.sum fun m u => u • m.source hA)

/-- The ball representative is the restriction of the globally defined real modes. -/
theorem ballForcingSum_apply {R : ℝ} {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R))
    (c : BallForcingMode R →₀ ℂ) (z : BallForcingDomain R) :
    ballForcingSum hA c z = c.sum (fun m u => m.realSource A u z.1.1 z.1.2 z.2) := by
  classical
  change ((c.sum fun m u => u • m.source hA) z).re = _
  have h : (c.sum fun m u => u • m.source hA) z =
      ∑ m ∈ c.support, (c m) * m.source hA z := by
    simpa only [Finsupp.sum, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul]
      using map_sum (ContinuousMap.evalCLM ℂ z) (fun m => (c m) • m.source hA) c.support
  rw [h]
  change Complex.reCLM (∑ m ∈ c.support, (c m) * m.source hA z) = _
  simp only [map_sum, Complex.reCLM_apply, Finsupp.sum, BallForcingMode.source_apply,
    BallForcingMode.realSource]

/-- Conjugating the whole amplitude supplies the second Fourier mode of each
real ball summand, with the time frequency negated. -/
theorem BallForcingMode.realSource_pair {R : ℝ} (m : BallForcingMode R)
    (A : ℝ → ℂ) (c : ℂ) (r : ℝ) (θ : OuterTorus) (y : UnitSphere) :
    (m.realSource A c r θ y : ℂ) =
      (c * (A r * (r : ℂ) ^ m.degree * m.divided r *
        ballTimeCharacter m.frequency θ * (m.harmonic y : ℂ)) +
       star c * (star (A r * (r : ℂ) ^ m.degree * m.divided r) *
        ballTimeCharacter (-m.frequency.1, -m.frequency.2) θ * (m.harmonic y : ℂ))) / 2 := by
  unfold BallForcingMode.realSource
  have h (z : ℂ) : (z.re : ℂ) = (z + star z) / 2 := by
    rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_comm (2 : ℂ), mul_div_cancel_right₀ _ (by norm_num)]
  rw [h]
  simp only [star_mul', star_ballTimeCharacter_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- Every finite ball sum has a common radial collar of zeros, containing the
interface and continuing beyond it. -/
theorem ballForcingSum_eventually_zero {R : ℝ} {A : ℝ → ℂ}
    (c : BallForcingMode R →₀ ℂ) :
    ∀ᶠ r in 𝓝 R, ∀ θ y, c.sum (fun m u => m.realSource A u r θ y) = 0 := by
  classical
  choose w hw hzero using fun m : BallForcingMode R => m.vanishes_near_edge
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_finset c.support w (fun m _ => hw m)
  have h : R - δ < R := sub_lt_self _ hδ
  filter_upwards [lt_mem_nhds h] with r hr θ y
  apply Finset.sum_eq_zero
  intro m hm
  have hwidth := hle m hm
  have hz := hzero m r (Or.inr
    ((sub_le_sub_left hwidth R).trans (hr.le.trans (le_abs_self r))))
  simp only [BallForcingMode.realSource, hz, mul_zero, zero_mul, Complex.zero_re]

/-- The physical ball and shell source pair is approximated by independently
chosen finite real sums. Their zero extensions obey the interface transition
on a neighborhood, and the error is measured in the sum of the two physical
norms. -/
theorem exists_joinedForcingSum_approx {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (f : Lp ℝ 2 (ballForcingMeasure R ρb))
    (g : Lp ℝ 2 (shellForcingMeasure a xc S ρx))
    {x : ℝ → ℝ} (hx : ContinuousAt x R) (hxc : x R = xc)
    (κ d H : ℝ → ℝ) (Ω : ℝ × ℝ) (ε : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ cb : BallForcingMode R →₀ ℂ, ∃ cx : ShellForcingMode a xc →₀ ℂ,
      ‖ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ
          (ballForcingSum hA.continuousOn cb) - f‖ +
        ‖ContinuousMap.toLp 2 (shellForcingMeasure a xc S ρx) ℝ (shellForcingSum cx) - g‖ < η ∧
      (∀ᶠ r in 𝓝 R, ∀ θ y,
        cx.sum (fun m u => m.realSource u (x r) θ y) =
          (d r * ε ^ 2 / (4 * κ r)) *
            cb.sum (fun m u => m.realSource A u r (θ - outerPhaseShift Ω (H r / ε)) y)) := by
  have hhalf := half_pos hη
  obtain ⟨cb, hb⟩ := exists_ballForcingMode_approx ρb hA hA₀ (Complex.ofRealCLM.compLp f) hhalf
  obtain ⟨cx, hg⟩ := exists_shellForcingSum_approx ρx g hhalf
  have hb' : ‖ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ
      (ballForcingSum hA.continuousOn cb) - f‖ < η / 2 := by
    refine (norm_realForcingPart_sub_le _ f).trans_lt ?_
    classical
    simpa only [Finsupp.sum, map_sum, map_smul] using hb
  refine ⟨cb, cx, ?_, ?_⟩
  · linarith only [hb', hg]
  · exact eventually_shell_source_transition_of_zero_collars Ω hx hxc
      (ballForcingSum_eventually_zero cb) (shellForcingSum_eventually_zero cx)

/-- There is a sequence of joined real separated sums whose errors tend to
zero in the sum of the physical norms. Each pair satisfies the physical source
transition on an open interface collar. -/
theorem exists_joinedForcingSum_tendsto {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (f : Lp ℝ 2 (ballForcingMeasure R ρb))
    (g : Lp ℝ 2 (shellForcingMeasure a xc S ρx))
    (α L ε : ℝ) (hxc : (radialKappa α L R - 1) / ε = xc)
    (d H : ℝ → ℝ) (Ω : ℝ × ℝ) :
    ∃ cb : ℕ → BallForcingMode R →₀ ℂ, ∃ cx : ℕ → ShellForcingMode a xc →₀ ℂ,
      Tendsto (fun n =>
        ‖ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ
            (ballForcingSum hA.continuousOn (cb n)) - f‖ +
          ‖ContinuousMap.toLp 2 (shellForcingMeasure a xc S ρx) ℝ (shellForcingSum (cx n)) - g‖)
        atTop (𝓝 0) ∧
      ∀ n, ∀ᶠ r in 𝓝 R, ∀ θ y,
        (cx n).sum (fun m u => m.realSource u ((radialKappa α L r - 1) / ε) θ y) =
          (d r * ε ^ 2 / (4 * radialKappa α L r)) *
            (cb n).sum (fun m u => m.realSource A u r (θ - outerPhaseShift Ω (H r / ε)) y) := by
  have hx : ContinuousAt (fun r => (radialKappa α L r - 1) / ε) R :=
    (((hasDerivAt_radial_kappa α L R).sub_const 1).div_const ε).continuousAt
  have h (n : ℕ) := exists_joinedForcingSum_approx ρb ρx hA hA₀ f g hx hxc
    (radialKappa α L) d H Ω ε (η := 1 / ((n : ℝ) + 1)) (by positivity)
  choose cb cx hc htransition using h
  refine ⟨cb, cx, ?_, htransition⟩
  exact squeeze_zero (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n => (hc n).le) tendsto_one_div_add_atTop_nhds_zero_nat

end NLW

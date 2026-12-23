module

public import NLW.Radial.WaveActualCoefficientReciprocal
public import NLW.Angular.InwardSpherePatch
public import NLW.Angular.ChartSourceJets

import all NLW.Angular.InwardSpherePatch
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fast coefficients in the scaled variables

Section 3.4, (3.30) and Section 5.1, (5.6). In the variables `(x, R y, θ)` of a chart a fast
coefficient `F(κ, y, θ + M^t y / ε, x)` has derivatives bounded by the seminorms of its profile,
without a loss in `ε`. Its second derivative in `x` is the second derivative in the fast axial
variable, up to a term of order `ε`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {a : ℝ}

/-- A fast coefficient in the variables `(x, R y, θ)` of the chart with center `p`. -/
@[expose] noncomputable def waveActualFast (F : SlowProfile a) (d : ℕ) (p : UnitSphere) (μ ε : ℝ)
    (w : InwardSpherePoint) : ℝ :=
  (latticeReconstruct d (F.representative (waveActualKappa ε w, frameProjection p (ε • w.2.1)))
    (w.2.2 + μ • frameProjection p w.2.1) w.1).re

/-- The scaled variables as a function of the physical variables. -/
@[expose] noncomputable def waveActualPhysical (ε : ℝ) (w : InwardSpherePoint) :
    InwardSpherePoint := (waveActualKappa ε w, ε • w.2.1, w.2.2)

private theorem frameProjection_smul (p : UnitSphere) (c : ℝ) (Y : Space) :
    frameProjection p (c • Y) = c • frameProjection p Y := by
  rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]

theorem inwardSphereFastCoefficient_waveActualPhysical (F : SlowProfile a) (d : ℕ) (p : UnitSphere)
    (μ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : InwardSpherePoint) :
    inwardSphereFastCoefficient F d p 1 (μ / ε) ε (waveActualPhysical ε w) =
      waveActualFast F d p μ ε w := by
  have h₁ : (waveActualKappa ε w - 1) / ε = w.1 := by
    rw [waveActualKappa, add_sub_cancel_left, mul_div_cancel_left₀ _ hε]
  have h₂ : (μ / ε) • frameProjection p (ε • w.2.1) = μ • frameProjection p w.2.1 := by
    rw [frameProjection_smul, smul_smul, div_mul_cancel₀ _ hε]
  simp only [inwardSphereFastCoefficient, waveActualPhysical, one_smul, h₁, h₂, waveActualFast]

/-- The coefficient in the independent variables `((κ, x), (y, θ))`. -/
@[expose] noncomputable def waveActualTrace (F : SlowProfile a) (d : ℕ) (w : SphereTracePoint) :
    ℝ := (latticeReconstruct d (F.representative (w.1.1, w.2.1)) w.2.2 w.1.2).re

theorem contDiffAt_waveActualTrace {F : SlowProfile a}
    (hF : RapidProfile a univ F.representative) (d : ℕ) {w : SphereTracePoint} (hw : a < w.1.1) :
    ContDiffAt ℝ ∞ (waveActualTrace F d) w :=
  (hF.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch d).1.contDiffAt
    (prod_mem_nhds (prod_mem_nhds (Ici_mem_nhds hw) univ_mem) univ_mem)

theorem waveActualJet_trace {n : ℕ} {F : SlowProfile a} {B : ℝ}
    (hF : RapidProfile a univ F.representative) (d : ℕ) {w : SphereTracePoint} (hw : a < w.1.1)
    (hB : ∀ l ≤ n, ∀ j ≤ n, F.jetSeminorm l j ⟨(w.1.1, w.2.1), hw.le, mem_univ _⟩ ≤ B) :
    WaveActualJet n (waveActualTrace F d) w (6 ^ n * B) := by
  obtain ⟨h₁, h₂⟩ := hF.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch d
  have hB₀ : 0 ≤ B := (F.jetSeminorm_nonneg 0 0 _).trans (hB 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  have hnb (v : SphereTracePoint) (hv : a < v.1.1) :
      (Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters) ∈ 𝓝 v :=
    prod_mem_nhds (prod_mem_nhds (Ici_mem_nhds hv) univ_mem) univ_mem
  have hc : ∀ᶠ v : SphereTracePoint in 𝓝 w, a < v.1.1 :=
    (continuous_fst.fst).continuousAt.eventually (Ioi_mem_nhds hw)
  refine ⟨hc.mono fun v hv => h₁.contDiffAt (hnb v hv), fun k hk => ?_⟩
  have h₃ := h₂ k w ⟨⟨hw.le, mem_univ _⟩, mem_univ _⟩
  have hu : UniqueDiffOn ℝ ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)) :=
    ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((h₁.contDiffAt (hnb w hw)).of_le (by simp))
    ⟨⟨hw.le, mem_univ _⟩, mem_univ _⟩] at h₃
  refine h₃.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (3 ^ n * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      have hi' := Finset.mem_range_succ_iff.1 hi
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hk))
        (hB i (hi'.trans hk) (k - i) ((Nat.sub_le _ _).trans hk))
        (F.jetSeminorm_nonneg i (k - i) ⟨(w.1.1, w.2.1), hw.le, mem_univ _⟩)
        (by positivity)) (Nat.cast_nonneg _)
    _ = 2 ^ k * (3 ^ n * B) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ n * (3 ^ n * B) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow]
      norm_num

/-- The change of variables from the scaled to the independent variables. -/
private noncomputable def phase (p : UnitSphere) (μ ε : ℝ) :
    InwardSpherePoint →L[ℝ] SphereTracePoint :=
  let x : InwardSpherePoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))
  let Y : InwardSpherePoint →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let θ : InwardSpherePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  ((ε • x).prod x).prod ((ε • (frameProjectionCLM p).comp Y).prod
    (θ + μ • (frameProjectionCLM p).comp Y))

private theorem phase_apply (p : UnitSphere) (μ ε : ℝ) (w : InwardSpherePoint) :
    phase p μ ε w = ((ε * w.1, w.1), (ε • frameProjection p w.2.1,
      w.2.2 + μ • frameProjection p w.2.1)) := rfl

private theorem norm_phase_le (p : UnitSphere) (μ : ℝ) {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖phase p μ ε‖ ≤ 1 + |μ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hx : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hθ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have hY : ‖frameProjection p w.2.1‖ ≤ ‖w‖ := by
    rw [← frameProjectionCLM_apply]
    exact ((frameProjectionCLM p).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_frameProjectionCLM_le_one p)).trans ((norm_fst_le w.2).trans (norm_snd_le w)))
  have h₀ : ‖w‖ ≤ (1 + |μ|) * ‖w‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg μ))
  have h₁ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : G} (hg : ‖g‖ ≤ ‖w‖) :
      ‖ε • g‖ ≤ (1 + |μ|) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans (hg.trans h₀)
  rw [phase_apply]
  refine max_le (max_le (h₁ hx) (hx.trans h₀)) (max_le (h₁ hY) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add hθ (mul_le_mul_of_nonneg_left hY (abs_nonneg _))

private theorem fast_eq (F : SlowProfile a) (d : ℕ) (p : UnitSphere) (μ ε : ℝ) :
    waveActualFast F d p μ ε = fun w => waveActualTrace F d (phase p μ ε w + ((1, 0), 0)) := by
  funext w
  have h : phase p μ ε w + ((1, 0), 0) = ((waveActualKappa ε w, w.1),
      (frameProjection p (ε • w.2.1), w.2.2 + μ • frameProjection p w.2.1)) := by
    rw [phase_apply, frameProjection_smul]
    refine Prod.ext (Prod.ext (add_comm _ _) (add_zero _)) (Prod.ext (add_zero _) (add_zero _))
  rw [h]
  rfl

/-- The derivatives of a fast coefficient in the variables `(x, R y, θ)`, for `|ε| ≤ 1`. The cost is
the size `μ` of the wave vectors; there is no negative power of `ε`. -/
theorem waveActualJet_fast {n : ℕ} {F : SlowProfile a} {B : ℝ}
    (hF : RapidProfile a univ F.representative) (d : ℕ) (p : UnitSphere) (μ : ℝ) {ε : ℝ}
    (hε : |ε| ≤ 1) {w : InwardSpherePoint} (hw : a < waveActualKappa ε w)
    (hB : ∀ l ≤ n, ∀ j ≤ n, F.jetSeminorm l j ⟨(waveActualKappa ε w,
      frameProjection p (ε • w.2.1)), hw.le, mem_univ _⟩ ≤ B) :
    WaveActualJet n (waveActualFast F d p μ ε) w ((1 + |μ|) ^ n * (6 ^ n * B)) := by
  have h : phase p μ ε w + ((1, 0), 0) = ((waveActualKappa ε w, w.1),
      (frameProjection p (ε • w.2.1), w.2.2 + μ • frameProjection p w.2.1)) := by
    rw [phase_apply, frameProjection_smul]
    refine Prod.ext (Prod.ext (add_comm _ _) (add_zero _)) (Prod.ext (add_zero _) (add_zero _))
  refine WaveActualJet.comp_affine (T := phase p μ ε) (c := ((1, 0), 0))
    (le_add_of_nonneg_right (abs_nonneg μ)) (norm_phase_le p μ hε) ?_
    (Eventually.of_forall fun w => congrFun (fast_eq F d p μ ε) w)
  rw [h]
  exact waveActualJet_trace hF d hw hB

/-- The second derivative in the fast axial variable. -/
@[expose] noncomputable def waveActualAxial (F : SlowProfile a) (d : ℕ) (w : SphereTracePoint) :
    ℝ := fderiv ℝ (fun v => fderiv ℝ (waveActualTrace F d) v ((0, 1), 0)) w ((0, 1), 0)

private theorem abs_second_le {G : SphereTracePoint → ℝ} {w u v : SphereTracePoint} {B : ℝ}
    (h : WaveActualJet 2 G w B) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun x => fderiv ℝ G x u) w v| ≤ 2 * B := by
  have h₁ := (h.directional (n := 1) hu).directional (n := 0) hv
  simpa only [pow_zero, pow_one, mul_one, one_mul] using h₁.abs_le

/-- The bound of the second axial derivative. -/
theorem abs_waveActualAxial_le {F : SlowProfile a} {B : ℝ}
    (hF : RapidProfile a univ F.representative) (d : ℕ) {w : SphereTracePoint} (hw : a < w.1.1)
    (hB : ∀ l ≤ 2, ∀ j ≤ 2, F.jetSeminorm l j ⟨(w.1.1, w.2.1), hw.le, mem_univ _⟩ ≤ B) :
    |waveActualAxial F d w| ≤ 72 * B := by
  have h := waveActualJet_trace hF d hw hB
  refine (abs_second_le h ?_ ?_).trans_eq (by ring) <;> simp [Prod.norm_def]

/-- The second derivative in `x` of a fast coefficient is its second derivative in the fast axial
variable up to a term of order `ε`. -/
theorem abs_waveActualRadial_radial_fast_sub_le {F : SlowProfile a} {B : ℝ}
    (hF : RapidProfile a univ F.representative) (d : ℕ) (p : UnitSphere) (μ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {w : InwardSpherePoint} (hw : a < waveActualKappa ε w)
    (hB : ∀ l ≤ 2, ∀ j ≤ 2, F.jetSeminorm l j ⟨(waveActualKappa ε w,
      frameProjection p (ε • w.2.1)), hw.le, mem_univ _⟩ ≤ B) :
    |waveActualRadial (waveActualRadial (waveActualFast F d p μ ε)) w -
      waveActualAxial F d ((waveActualKappa ε w, w.1),
        (frameProjection p (ε • w.2.1), w.2.2 + μ • frameProjection p w.2.1))| ≤
          144 * B * ε := by
  set G := waveActualTrace F d with hG
  let c : SphereTracePoint := ((1, 0), 0)
  let A : InwardSpherePoint → SphereTracePoint := fun w => phase p μ ε w + c
  let e : SphereTracePoint := ((ε, 1), 0)
  let e₁ : SphereTracePoint := ((1, 0), 0)
  let e₂ : SphereTracePoint := ((0, 1), 0)
  have hA : A w = ((waveActualKappa ε w, w.1),
      (frameProjection p (ε • w.2.1), w.2.2 + μ • frameProjection p w.2.1)) := by
    change phase p μ ε w + ((1, 0), 0) = _
    rw [phase_apply, frameProjection_smul]
    refine Prod.ext (Prod.ext (add_comm _ _) (add_zero _)) (Prod.ext (add_zero _) (add_zero _))
  have hj : WaveActualJet 2 G (A w) (36 * B) := by
    rw [hA]
    have h := waveActualJet_trace (n := 2) (w := ((waveActualKappa ε w, w.1),
      (frameProjection p (ε • w.2.1), w.2.2 + μ • frameProjection p w.2.1))) hF d hw hB
    norm_num at h
    exact h
  have hAc : ContinuousAt A w := ((phase p μ ε).continuous.add continuous_const).continuousAt
  have hdA (v : InwardSpherePoint) : HasFDerivAt A (phase p μ ε) v :=
    (phase p μ ε).hasFDerivAt.add_const c
  have he : phase p μ ε (1, 0, 0) = e := by
    rw [phase_apply]
    refine Prod.ext (Prod.ext (mul_one ε) rfl) (Prod.ext ?_ ?_)
    · change ε • frameProjection p (0 : Space) = 0
      rw [← frameProjectionCLM_apply, map_zero, smul_zero]
    · change (0 : ℝ × ℝ) + μ • frameProjection p (0 : Space) = 0
      rw [← frameProjectionCLM_apply, map_zero, smul_zero, add_zero]
  have h₁ {H : SphereTracePoint → ℝ} {v : InwardSpherePoint} (hH : DifferentiableAt ℝ H (A v)) :
      waveActualRadial (fun x => H (A x)) v = fderiv ℝ H (A v) e := by
    have h := (hH.hasFDerivAt.comp v (hdA v)).fderiv
    change fderiv ℝ (H ∘ A) v (1, 0, 0) = _
    rw [h, ← he]
    rfl
  have h₂ : waveActualRadial (waveActualFast F d p μ ε) =ᶠ[𝓝 w]
      fun x => fderiv ℝ G (A x) e := by
    rw [fast_eq]
    filter_upwards [hAc.eventually hj.1] with v hv
    exact h₁ (hv.differentiableAt (by simp))
  have hD (u : SphereTracePoint) : DifferentiableAt ℝ (fun v => fderiv ℝ G v u) (A w) :=
    (((hj.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const u))
  rw [(waveActualRadial_congr h₂).self_of_nhds, h₁ (hD e), ← hA]
  have e₃ : e = ε • e₁ + e₂ := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change ε = ε * 1 + 0
      rw [mul_one, add_zero]
    · change (1 : ℝ) = ε * 0 + 1
      rw [mul_zero, zero_add]
    · change (0 : (ℝ × ℝ) × (ℝ × ℝ)) = ε • 0 + 0
      rw [smul_zero, add_zero]
  have h₃ : (fun v => fderiv ℝ G v e) = fun v => ε * fderiv ℝ G v e₁ + fderiv ℝ G v e₂ :=
    funext fun v => by rw [e₃, map_add, map_smul, smul_eq_mul]
  have h₄ (u : SphereTracePoint) : fderiv ℝ (fun v => fderiv ℝ G v e) (A w) u =
      ε * fderiv ℝ (fun v => fderiv ℝ G v e₁) (A w) u +
        fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) u := by
    rw [h₃]
    have h := (((hD e₁).hasFDerivAt.const_mul ε).add (hD e₂).hasFDerivAt).fderiv
    change fderiv ℝ ((fun v => ε * fderiv ℝ G v e₁) + fun v => fderiv ℝ G v e₂) (A w) u = _
    rw [h]
    rfl
  have n₁ : ‖e₁‖ ≤ 1 := by simp [e₁, Prod.norm_def]
  have n₂ : ‖e₂‖ ≤ 1 := by simp [e₂, Prod.norm_def]
  have n₃ : ‖e‖ ≤ 1 := by
    simp only [e, Prod.norm_def, norm_zero, norm_one, Real.norm_of_nonneg hε]
    exact max_le (max_le hε₁ le_rfl) zero_le_one
  have b₁ := abs_second_le hj n₁ n₃
  have b₂ := abs_second_le hj n₂ n₁
  have h₅ : fderiv ℝ (fun v => fderiv ℝ G v e) (A w) e - waveActualAxial F d (A w) =
      ε * (fderiv ℝ (fun v => fderiv ℝ G v e₁) (A w) e +
        fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) e₁) := by
    have h₆ : fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) e =
        ε * fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) e₁ +
          fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) e₂ := by
      conv_lhs => rw [e₃]
      rw [map_add, map_smul, smul_eq_mul]
    rw [h₄, h₆]
    change _ - fderiv ℝ (fun v => fderiv ℝ G v e₂) (A w) e₂ = _
    ring
  rw [h₅, abs_mul, abs_of_nonneg hε, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hε
  linarith only [b₁, b₂]

end NLW

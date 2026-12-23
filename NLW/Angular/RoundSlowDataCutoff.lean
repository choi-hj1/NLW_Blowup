module

public import NLW.Angular.RoundDiskSobolev
public import NLW.Angular.InverseWords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import NLW.Angular.EnvelopeWords
import NLW.Angular.ChartIsometry
import NLW.Angular.MixedLaplacian
import NLW.Angular.RoundSlowCauchy
import NLW.Angular.SourcePatching
import NLW.Angular.LowTransfer
import NLW.Angular.ProjectionArea
import NLW.Angular.ScaledBump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localization of the round slow data

A fixed chordal transition localizes the initial velocity error and the
stationary source on the physical sphere. The initial potential error is zero.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

private noncomputable def slowCutoffProfile (r : ℝ) (x : Space) : ℝ :=
  Real.smoothTransition (((r + 1) ^ 2 - ‖x‖ ^ 2) / ((r + 1) ^ 2 - r ^ 2))

private theorem contDiff_slowCutoffProfile (r : ℝ) :
    ContDiff ℝ ∞ (slowCutoffProfile r) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

private theorem slowCutoffProfile_eq_zero {r : ℝ} (hr : 0 ≤ r) {x : Space}
    (hx : r + 1 ≤ ‖x‖) : slowCutoffProfile r x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hgap : 0 ≤ (r + 1) ^ 2 - r ^ 2 := by nlinarith only [hr]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ r + 1) hx 2)) hgap

/-- Smooth cutoff of the squared physical chord, equal to one through
chord radius `r` and zero from chord radius `r + 1` onward. -/
noncomputable def roundSlowCutoff (p : UnitSphere) (J r : ℝ) (x : Space) : ℝ :=
  slowCutoffProfile r (J • (x - (p : Space)))

/-- In unit-direction coordinates the profile uses the squared physical chord. -/
theorem roundSlowCutoff_apply {p : UnitSphere} {J r : ℝ} (x : Space) :
    roundSlowCutoff p J r x =
      Real.smoothTransition (((r + 1) ^ 2 - J ^ 2 * ‖x - (p : Space)‖ ^ 2) /
        ((r + 1) ^ 2 - r ^ 2)) := by
  unfold roundSlowCutoff slowCutoffProfile
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The cutoff is smooth in the ambient variable. -/
theorem contDiff_roundSlowCutoff (p : UnitSphere) (J r : ℝ) :
    ContDiff ℝ ∞ (roundSlowCutoff p J r) := by
  unfold roundSlowCutoff
  exact (contDiff_slowCutoffProfile r).comp
    (show ContDiff ℝ ∞ (fun x : Space => J • (x - (p : Space))) by fun_prop)

/-- The cutoff preserves the entire closed initial arc disk. -/
theorem roundSlowCutoff_eq_one {p : UnitSphere} {J r : ℝ} (hJ : 0 < J)
    (hr : 0 ≤ r) {y : UnitSphere} (hy : J * sphericalArc y p ≤ r) :
    roundSlowCutoff p J r (y : Space) = 1 := by
  have hnorm : ‖J • ((y : Space) - (p : Space))‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hJ.le]
    exact (mul_le_mul_of_nonneg_left (dist_le_sphericalArc y p) hJ.le).trans hy
  unfold roundSlowCutoff slowCutoffProfile
  apply Real.smoothTransition.one_of_one_le
  have hgap : 0 < (r + 1) ^ 2 - r ^ 2 := by nlinarith only [hr]
  apply (le_div_iff₀ hgap).2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]

private theorem exists_slowCutoffProfile_derivative_bound (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∃ B : ℝ, ∀ x : Space, ‖iteratedFDeriv ℝ k (slowCutoffProfile r) x‖ ≤ B := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ k (slowCutoffProfile r) x‖) :=
    ((contDiff_slowCutoffProfile r).continuous_iteratedFDeriv
      (show (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) (r + 1)).bddAbove_image hc.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : Space) (r + 1)
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have he : slowCutoffProfile r =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (closedBall (0 : Space) (r + 1))ᶜ from hx)] with z hz
      exact slowCutoffProfile_eq_zero hr
        (le_of_lt (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz))
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; exact le_max_right _ _
    | succ k => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact le_max_right _ _

/-- The affine chain rule cancels the dilation against the scaling of the
rotations. The bound is uniform in the center, sphere radius, and word. -/
theorem exists_abs_scaledSphereWord_roundSlowCutoff_le (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : ℝ}, 1 ≤ J → ∀ (p y : UnitSphere)
      (w : List (Fin 3 × Fin 3)), w.length ≤ m →
      |scaledSphereWord J w (fun z => roundSlowCutoff p J r (z : Space)) y| ≤ C := by
  choose B hB using exists_slowCutoffProfile_derivative_bound r hr
  obtain ⟨C, hC, hword⟩ := exists_bound_scaledSphereWord_of_iteratedFDeriv B m
  refine ⟨C, hC, fun {J} hJ p y w hw => ?_⟩
  apply hword hJ (d := 1) le_rfl (contDiff_roundSlowCutoff p J r) _ w hw y
  intro k _ z
  unfold roundSlowCutoff
  rw [iteratedFDeriv_comp_const_smul_sub (contDiff_slowCutoffProfile r), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hJ) _), one_div, inv_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB k _) (pow_nonneg (zero_le_one.trans hJ) _)


private theorem lintegral_north_for_round_slow_cutoff {g : UnitSphere → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ w in northHemisphere, g w ∂sphereProb) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ z in northProjectionDisk, ENNReal.ofReal (northProjectionHeight z)⁻¹ *
          g (northProjectionChart z) := by
  rw [← map_northProjectionChart_withDensity, lintegral_map hg measurable_northProjectionChart]
  change (∫⁻ z, (g ∘ northProjectionChart) z ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_northProjectionDensity.coe_nnreal_ennreal)
    (hg.comp measurable_northProjectionChart)]
  have hc : Continuous (fun z : ℝ × ℝ => Real.sqrt (1 - z.1 ^ 2 - z.2 ^ 2)) := by fun_prop
  have hh : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (northProjectionHeight z)⁻¹) :=
    hc.measurable.inv.ennreal_ofReal
  let k := fun z : ℝ × ℝ => ENNReal.ofReal (northProjectionHeight z)⁻¹ * g (northProjectionChart z)
  have hk : Measurable k := hh.mul (hg.comp measurable_northProjectionChart)
  change _ = ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ z in northProjectionDisk, k z
  rw [← lintegral_const_mul _ hk]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, k]
  rw [← ENNReal.ofReal_coe_nnreal, coe_northProjectionDensity,
    show 1 / (4 * Real.pi * northProjectionHeight z) =
      (1 / (4 * Real.pi)) * (northProjectionHeight z)⁻¹ by simp only [one_div, mul_inv],
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The physical area of a fixed arc-radius disk is bounded uniformly in
the center and in any sphere radius at least twice the disk radius. -/
theorem physicalSphereArea_arcBall_le {J R : ℝ} (hJ : 0 < J) (hR : 0 ≤ R)
    (hRJ : R ≤ J / 2) (p : UnitSphere) :
    physicalSphereArea J {y | J * sphericalArc y p < R} ≤
      ENNReal.ofReal (8 * R ^ 2) := by
  let θ := R / J
  have hθ : 0 ≤ θ := div_nonneg hR hJ.le
  have hθJ : J * θ = R := mul_div_cancel₀ _ hJ.ne'
  have hθ' : θ < Real.pi / 2 := by
    have hh : θ ≤ 1 / 2 := (div_le_iff₀ hJ).2 (by linarith only [hRJ])
    linarith only [hh, Real.one_le_pi_div_two]
  let r := J * Real.sin θ
  have hrR : r ≤ R := (mul_le_mul_of_nonneg_left (Real.sin_le hθ) hJ.le).trans_eq hθJ
  let C := physicalRoundDisk p J r
  have hC : MeasurableSet C := measurableSet_physicalRoundDisk p J r
  have hCH : C ⊆ frameChartUnitHemisphere p := fun _ hy => hy.1
  have he : C = {y | J * sphericalArc y p < R} := by
    unfold C r
    rw [physicalRoundDisk_eq_arcBall hJ hθ hθ' p]
    ext y
    change sphericalArc y p < θ ↔ J * sphericalArc y p < R
    rw [← hθJ, mul_lt_mul_iff_of_pos_left hJ]
  rw [← he]
  let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  let g : UnitSphere → ℝ≥0∞ := C.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hC
  have hchart := lintegral_frameChartArea lintegral_north_for_round_slow_cutoff hJ p hg
  rw [show g = C.indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
    lintegral_indicator hC, Measure.restrict_restrict_of_subset hCH,
    setLIntegral_const, one_mul] at hchart
  rw [hchart]
  calc
    _ ≤ ∫⁻ z in frameChartDisk J, B.indicator (fun _ => (2 : ℝ≥0∞)) z := by
      apply setLIntegral_mono' (measurableSet_frameChartDisk J)
      intro z hz
      by_cases hzC : frameChartDirection p J z ∈ C
      · have hzR := ((frameChartDirection_mem_physicalRoundDisk_iff hJ p hz).mp hzC).trans_le hrR
        have hsq : z.1 ^ 2 + z.2 ^ 2 < R ^ 2 := by
          have hh := (sq_lt_sq₀ (norm_nonneg _) hR).2 hzR
          rwa [frameChart_pair_norm_sq] at hh
        have hzB : z ∈ B := ⟨⟨by nlinarith only [hsq, sq_nonneg z.2, hR],
          by nlinarith only [hsq, sq_nonneg z.2, hR]⟩,
          ⟨by nlinarith only [hsq, sq_nonneg z.1, hR],
          by nlinarith only [hsq, sq_nonneg z.1, hR]⟩⟩
        rw [indicator_of_mem hzC, mul_one, indicator_of_mem hzB]
        have hheight : J / 2 ≤ √(J ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) := by
          apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
          have hh := pow_le_pow_left₀ hR hRJ 2
          rw [Real.sq_sqrt (by nlinarith only [hh, hsq, sq_nonneg J])]
          nlinarith only [hh, hsq, sq_nonneg J]
        have hd : (frameChartAreaDensity J z : ℝ) ≤ 2 := by
          rw [coe_frameChartAreaDensity hJ, div_le_iff₀ (lt_of_lt_of_le (by positivity) hheight)]
          linarith only [hheight]
        exact_mod_cast hd
      · rw [indicator_of_notMem hzC, mul_zero]
        exact bot_le
    _ ≤ ∫⁻ z, B.indicator (fun _ => (2 : ℝ≥0∞)) z :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (8 * R ^ 2) := by
      rw [lintegral_indicator hB, setLIntegral_const]
      change 2 * (volume : Measure (ℝ × ℝ)) B = _
      rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
        show B = Icc (-R) R ×ˢ Icc (-R) R from rfl, Measure.prod_prod, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith only [hR] : -R ≤ R))]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      apply congrArg ENNReal.ofReal
      ring


private theorem arc_lt_of_roundSlowCutoff_chord {J r : ℝ} (hJ : 0 < J)
    (hscale : (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2)
    (p y : UnitSphere) (hy : J * dist y p ≤ r + 1) :
    J * sphericalArc y p < r + 2 := by
  have hd := (sphericalArc_sub_dist_le_cubic y p).2
  have hc : 0 ≤ (Real.pi / 2) ^ 3 / 24 := by positivity
  have hp := pow_le_pow_left₀ (mul_nonneg hJ.le dist_nonneg) hy 3
  rw [mul_pow] at hp
  have hspin : J ^ 2 * (J * (sphericalArc y p - dist y p)) ≤ J ^ 2 / 2 := by
    calc
      _ ≤ J ^ 2 * (J * ((Real.pi / 2) ^ 3 / 24 * dist y p ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hJ.le) (sq_nonneg J)
      _ = (Real.pi / 2) ^ 3 / 24 * (J ^ 3 * dist y p ^ 3) := by ring
      _ ≤ (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 := mul_le_mul_of_nonneg_left hp hc
      _ ≤ _ := hscale
  rw [div_eq_mul_inv, mul_le_mul_iff_of_pos_left (sq_pos_of_pos hJ)] at hspin
  linarith only [hy, hspin]

/-- The collar and chart radius conditions hold beyond a threshold depending
only on the physical initial radius. -/
theorem exists_roundSlowCutoff_radius_threshold (r : ℝ) :
    ∃ J₀ : ℝ, ∀ J ≥ J₀, 1 ≤ J ∧ r + 2 ≤ J / 2 ∧
      (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2 := by
  let d := (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3
  refine ⟨max 1 (max (2 * (r + 2)) (2 * d)), ?_⟩
  intro J hJ
  have h₁ : 1 ≤ J := (le_max_left _ _).trans hJ
  have h₂ := (le_max_right (1 : ℝ) (max (2 * (r + 2)) (2 * d))).trans hJ
  have h₃ : 2 * (r + 2) ≤ J := (le_max_left _ _).trans h₂
  have h₄ : 2 * d ≤ J := (le_max_right _ _).trans h₂
  have h₅ : J ≤ J ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (zero_le_one.trans h₁)]
  exact ⟨h₁, by linarith only [h₃], by change d ≤ _; linarith only [h₄, h₅]⟩

private theorem scaledAngularWord_append_local (J : ℝ) (u v : List (Fin 3 × Fin 3))
    (f : Space → ℝ) :
    scaledAngularWord J (u ++ v) f = scaledAngularWord J u (scaledAngularWord J v f) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, scaledAngularWord, ih]

private theorem abs_scaledAngularWord_mul_le (J : ℝ) (x : Space)
    (w : List (Fin 3 × Fin 3)) {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {B D : ℝ} (hB : 0 ≤ B)
    (hb : ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length → |scaledAngularWord J v f x| ≤ B)
    (hd : ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length → |scaledAngularWord J v g x| ≤ D) :
    |scaledAngularWord J w (fun z => f z * g z) x| ≤ (2 : ℝ) ^ w.length * (B * D) := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    simpa only [List.length_nil, scaledAngularWord, pow_zero, one_mul, abs_mul] using
      mul_le_mul (hb [] le_rfl) (hd [] le_rfl) (abs_nonneg _) hB
  | append_singleton w i ih =>
    have hfi := contDiff_scaledAngularWord J [i] hf
    have hgi := contDiff_scaledAngularWord J [i] hg
    have he : scaledAngularWord J [i] (fun z => f z * g z) = fun z =>
        scaledAngularWord J [i] f z * g z + f z * scaledAngularWord J [i] g z := by
      funext z
      simp only [scaledAngularWord]
      rw [angularDerivative_mul i.1 i.2 (hf.differentiable (by simp) z)
        (hg.differentiable (by simp) z)]
      ring
    rw [scaledAngularWord_append_local, he]
    have hadd := scaledAngularWord_add_const_mul J 1 w (hfi.mul hg) (hf.mul hgi)
    simp only [one_mul] at hadd
    rw [hadd]
    have h₁ := ih hfi hg
      (fun v hv => by
        rw [← scaledAngularWord_append_local]
        apply hb
        simpa only [List.length_append, List.length_cons, List.length_nil] using
          Nat.add_le_add_right hv 1)
      (fun v hv => hd v (hv.trans (by simp)))
    have h₂ := ih hf hgi
      (fun v hv => hb v (hv.trans (by simp)))
      (fun v hv => by
        rw [← scaledAngularWord_append_local]
        apply hd
        simpa only [List.length_append, List.length_cons, List.length_nil] using
          Nat.add_le_add_right hv 1)
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]; ring

private theorem localSquareNorm_univ_le_of_cap {J R D : ℝ} (hJ : 0 < J) (hR : 0 ≤ R)
    (hRJ : R ≤ J / 2) (p : UnitSphere) {f : UnitSphere → ℝ} (hf : Continuous f)
    (hD : 0 ≤ D) (hsmall : ∀ y, J * sphericalArc y p < R → |f y| ≤ D)
    (hzero : ∀ y, ¬ J * sphericalArc y p < R → f y = 0) :
    localSquareNorm (physicalSphereArea J) univ f ≤ √(8 * R ^ 2) * D := by
  let μ := physicalSphereArea J
  let C : Set UnitSphere := {y | J * sphericalArc y p < R}
  have hθ : 0 ≤ R / J := div_nonneg hR hJ.le
  have hθ' : R / J < Real.pi / 2 := by
    have h := (div_le_iff₀ hJ).2 (show R ≤ 1 / 2 * J by linarith only [hRJ])
    linarith only [h, Real.one_le_pi_div_two]
  have hC : MeasurableSet C := by
    have he : C = physicalRoundDisk p J (J * Real.sin (R / J)) := by
      rw [physicalRoundDisk_eq_arcBall hJ hθ hθ' p]
      ext y
      change J * sphericalArc y p < R ↔ sphericalArc y p < R / J
      rw [lt_div_iff₀ hJ, mul_comm J]
    exact he ▸ measurableSet_physicalRoundDisk p J _
  have harea : (μ C).toReal ≤ 8 * R ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (physicalSphereArea_arcBall_le hJ hR hRJ p)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  let F : UnitSphere → ℝ := fun y => ‖f y‖ ^ 2
  have hi : Integrable F μ :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : C.indicator F = F := by
    funext y
    by_cases hy : y ∈ C
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      simp only [F, hzero y hy, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hsq : (∫ y in C, F y ∂μ) ≤ (8 * R ^ 2) * D ^ 2 := calc
    _ ≤ ∫ _ in C, D ^ 2 ∂μ :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top μ C)) hC
        (fun y hy => by
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hsmall y hy) 2)
    _ = (μ C).toReal * D ^ 2 := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right harea (sq_nonneg D)
  unfold localSquareNorm
  rw [Measure.restrict_univ]
  change √(∫ y, F y ∂μ) ≤ _
  calc
    _ = √(∫ y in C, F y ∂μ) := by rw [← integral_indicator hC, hF]
    _ ≤ _ := (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hD])


/-- Multiplying collar data by the fixed chord cutoff gives a smooth global
extension on the sphere. Its word budgets depend only on the physical disk
radius, the order, and the input bound. The last two radius conditions hold
for every sufficiently large `J` at a fixed `r`. -/
theorem exists_roundSlowCutoff_extension (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J B : ℝ}, 1 ≤ J → 0 ≤ B →
      r + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < r + 2 → (y : Space) ∈ U) →
      ∀ {f : Space → ℝ}, ContDiffOn ℝ ∞ f U →
      (∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 →
        w.length ≤ m → |scaledAngularWord J w f (y : Space)| ≤ B) →
      ∃ F : Space → ℝ, ContDiff ℝ ∞ F ∧
        (∀ y : UnitSphere, F (y : Space) = roundSlowCutoff p J r (y : Space) * f (y : Space)) ∧
        (∀ y : UnitSphere, J * sphericalArc y p ≤ r → F (y : Space) = f (y : Space)) ∧
        ∀ w : List (Fin 3 × Fin 3), w.length ≤ m →
          localSquareNorm (physicalSphereArea J) univ
            (scaledSphereWord J w (fun y => F (y : Space))) ≤ C * B := by
  obtain ⟨D, hD, hDword⟩ := exists_abs_scaledSphereWord_roundSlowCutoff_le r hr m
  refine ⟨√(8 * (r + 2) ^ 2) * (2 ^ m * D), by positivity, ?_⟩
  intro J B hJ hB harea hscale p U hU hcollar f hf hsmall
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  let χ := roundSlowCutoff p J r
  have hχ : ContDiff ℝ ∞ χ := contDiff_roundSlowCutoff p J r
  let K : Set Space :=
    sphere 0 1 ∩ {x | ‖J • (x - (p : Space))‖ ≤ r + 1}
  have hK : IsClosed K := isClosed_sphere.inter
    (isClosed_le (by fun_prop) continuous_const)
  have hKU : K ⊆ U := by
    rintro x ⟨hx, hd⟩
    let y : UnitSphere := ⟨x, hx⟩
    have hh : J * dist y p ≤ r + 1 := by
      change ‖J • (x - (p : Space))‖ ≤ r + 1 at hd
      rwa [norm_smul, Real.norm_of_nonneg hJpos.le] at hd
    exact hcollar y (arc_lt_of_roundSlowCutoff_chord hJpos hscale p y hh)
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨f₀, hf₀, hfV, _, _⟩ :=
    exists_contDiff_trace_splice isClosed_closure hU hVU hf 0
  have hlocal {x : Space} (hx : x ∈ K) : f₀ =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds (hKV hx)] with z hz
    exact hfV (subset_closure hz)
  let F : Space → ℝ := fun x => χ x * f₀ x
  have hF : ContDiff ℝ ∞ F := hχ.mul hf₀
  have hχzero {x : Space} (hx : r + 1 ≤ ‖J • (x - (p : Space))‖) : χ x = 0 :=
    slowCutoffProfile_eq_zero hr hx
  have hcut (y : UnitSphere) : F (y : Space) = χ (y : Space) * f (y : Space) := by
    by_cases hy : (y : Space) ∈ K
    · exact congrArg (χ (y : Space) * ·) (hlocal hy).eq_of_nhds
    · have hd : r + 1 < ‖J • ((y : Space) - (p : Space))‖ :=
        lt_of_not_ge (fun hd => hy ⟨y.property, hd⟩)
      simp only [F, hχzero hd.le, zero_mul]
  refine ⟨F, hF, hcut, fun y hy => ?_, fun w hw => ?_⟩
  · rw [hcut]
    change roundSlowCutoff p J r (y : Space) * f (y : Space) = f (y : Space)
    rw [roundSlowCutoff_eq_one hJpos hr hy, one_mul]
  · rw [scaledSphereWord_restrict J w hF]
    have hzero (y : UnitSphere) (hy : (y : Space) ∉ K) :
        scaledAngularWord J w F (y : Space) = 0 := by
      have hd : r + 1 < ‖J • ((y : Space) - (p : Space))‖ :=
        lt_of_not_ge (fun hd => hy ⟨y.property, hd⟩)
      have he : F =ᶠ[𝓝 (y : Space)] (fun _ => 0) := by
        have ho : IsOpen {x : Space | r + 1 < ‖J • (x - (p : Space))‖} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds hd] with x hx
        simp only [F, hχzero (le_of_lt hx), zero_mul]
      have hh := (eventuallyEq_scaledAngularWord J w he).eq_of_nhds
      rwa [scaledAngularWord_zero] at hh
    have hpoint (y : UnitSphere) (hy : (y : Space) ∈ K) :
        |scaledAngularWord J w F (y : Space)| ≤ 2 ^ m * D * B := by
      have hd : J * dist y p ≤ r + 1 := by
        have hh : ‖J • ((y : Space) - (p : Space))‖ ≤ r + 1 := hy.2
        rwa [norm_smul, Real.norm_of_nonneg hJpos.le] at hh
      have hR := arc_lt_of_roundSlowCutoff_chord hJpos hscale p y hd
      have hχword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length) :
          |scaledAngularWord J v χ (y : Space)| ≤ D := by
        have hh := hDword hJ p y v (hv.trans hw)
        rw [scaledSphereWord_restrict J v (contDiff_roundSlowCutoff p J r)] at hh
        exact hh
      have hfword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length) :
          |scaledAngularWord J v f₀ (y : Space)| ≤ B := by
        rw [(eventuallyEq_scaledAngularWord J v (hlocal hy)).eq_of_nhds]
        exact hsmall y v hR (hv.trans hw)
      calc
        _ ≤ 2 ^ w.length * (D * B) :=
          abs_scaledAngularWord_mul_le J (y : Space) w hχ hf₀ hD hχword hfword
        _ ≤ 2 ^ m * (D * B) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hw)
            (mul_nonneg hD hB)
        _ = _ := by ring
    have hb := localSquareNorm_univ_le_of_cap hJpos (by linarith only [hr] : 0 ≤ r + 2)
      harea p ((contDiff_scaledAngularWord J w hF).continuous.comp continuous_subtypeVal)
      (show 0 ≤ 2 ^ m * D * B by positivity)
      (fun y _ => by
        change |scaledAngularWord J w F (y : Space)| ≤ _
        by_cases hy : (y : Space) ∈ K
        · exact hpoint y hy
        · rw [hzero y hy, abs_zero]; positivity)
      (fun y hy => hzero y (fun hyK => hy (by
        apply arc_lt_of_roundSlowCutoff_chord hJpos hscale p y
        have hh : ‖J • ((y : Space) - (p : Space))‖ ≤ r + 1 := hyK.2
        rwa [norm_smul, Real.norm_of_nonneg hJpos.le] at hh)))
    exact hb.trans_eq (by ring)

private theorem contDiffOn_sphericalLaplaceAt_round_slow {U : Set Space} (hU : IsOpen U)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (sphericalLaplaceAt f) U := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := h₁.fderiv_of_isOpen hU (by simp)
  have heq : Laplacian.laplacian f =
      fun x => ∑ i, fderiv ℝ (fderiv ℝ f) x (e i) (e i) := by
    funext x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hL : ContDiffOn ℝ ∞ (Laplacian.laplacian f) U := by
    rw [heq]
    exact ContDiffOn.sum fun _ _ => (h₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  unfold sphericalLaplaceAt
  exact (hL.sub ((h₂.clm_apply contDiffOn_id).clm_apply contDiffOn_id)).sub
    (contDiffOn_const.mul (h₁.clm_apply contDiffOn_id))

/-- The two cutoff extensions for the round slow comparison. The source is
the physical spherical Laplacian of the initial potential with the stated sign
and constant removed. The potential perturbation itself starts identically at
zero. Both word budgets have the slow-data exponent `2 + 1 / 256`. -/
theorem exists_round_slow_data_cutoff (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J ε M : ℝ}, 1 ≤ J → 0 < ε → 0 ≤ M →
      r + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < r + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Rstar Astar : ℝ),
      let W := fun x => Ri x - Rstar
      let S := fun x => -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2
      ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      (∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 →
        w.length ≤ m →
        |scaledAngularWord J w W (y : Space)| ≤ M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w S (y : Space)| ≤ M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ Wext Sext Gext : Space → ℝ,
        ContDiff ℝ ∞ Wext ∧ ContDiff ℝ ∞ Sext ∧ Gext = (fun _ => 0) ∧
        (∀ y : UnitSphere,
          Wext (y : Space) = roundSlowCutoff p J r (y : Space) * W (y : Space) ∧
          Sext (y : Space) = roundSlowCutoff p J r (y : Space) * S (y : Space)) ∧
        (∀ y : UnitSphere, J * sphericalArc y p ≤ r →
          Wext (y : Space) = W (y : Space) ∧ Sext (y : Space) = S (y : Space)) ∧
        ∀ w : List (Fin 3 × Fin 3), w.length ≤ m →
          localSquareNorm (physicalSphereArea J) univ
            (scaledSphereWord J w (fun y => Wext (y : Space))) ≤ C * M * ε ^ (2 + 1 / 256 : ℝ) ∧
          localSquareNorm (physicalSphereArea J) univ
            (scaledSphereWord J w (fun y => Sext (y : Space))) ≤ C * M * ε ^ (2 + 1 / 256 : ℝ) := by
  obtain ⟨C, hC, hcut⟩ := exists_roundSlowCutoff_extension r hr m
  refine ⟨C, hC, ?_⟩
  intro J ε M hJ hε hM harea hscale p U hU hcollar Ri Gi Rstar Astar W S hRi hGi hsmall
  have hW : ContDiffOn ℝ ∞ W U := hRi.sub contDiffOn_const
  have hS : ContDiffOn ℝ ∞ S U :=
    ((contDiffOn_const.mul (contDiffOn_sphericalLaplaceAt_round_slow hU hGi)).div_const _).sub
      contDiffOn_const
  have hB : 0 ≤ M * ε ^ (2 + 1 / 256 : ℝ) :=
    mul_nonneg hM (Real.rpow_nonneg hε.le _)
  obtain ⟨Wext, hWext, hWcut, hWeq, hWnorm⟩ :=
    hcut hJ hB harea hscale p hU hcollar hW (fun y w hy hw => (hsmall y w hy hw).1)
  obtain ⟨Sext, hSext, hScut, hSeq, hSnorm⟩ :=
    hcut hJ hB harea hscale p hU hcollar hS (fun y w hy hw => (hsmall y w hy hw).2)
  exact ⟨Wext, Sext, fun _ => 0, hWext, hSext, rfl,
    fun y => ⟨hWcut y, hScut y⟩,
    fun y hy => ⟨hWeq y hy, hSeq y hy⟩,
    fun w hw => ⟨by simpa only [mul_assoc] using hWnorm w hw,
      by simpa only [mul_assoc] using hSnorm w hw⟩⟩

end NLW

module

public import NLW.Acoustic.OuterFlatCauchyGlue

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One step of the continuation

Lemma B.4(iii), shrinking domains: a solution on the disks up to a time `s` and the glued local
solution started at an earlier time are joined where both are defined. The result is a smooth
periodic function on the chart; it solves the difference system on disks which are smaller by an
arbitrarily small amount.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ}

theorem contDiffAt_outgoingReach (hε : 0 < ε) (hR : 0 < R₀) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (outgoingReach C ε R₀) t := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  unfold outgoingReach
  refine contDiffAt_const.mul (((Real.contDiffAt_sqrt ht.ne').sub contDiffAt_const).add
    (contDiffAt_const.mul (ContDiffAt.log (contDiffAt_id.div_const _) ?_)))
  exact (div_pos ht hs₀).ne'

theorem contDiff_bootRadius (o : ℝ × ℝ) : ContDiff ℝ ∞ (bootRadius o) := by
  unfold bootRadius
  refine ContDiff.sqrt ?_ fun y ↦ ?_
  · unfold planarNormSq
    fun_prop
  · have := planarNormSq_nonneg' (y - o)
    positivity

/-- A smooth step from zero at `a` to one at `b`. -/
@[expose] noncomputable def timeStep (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

theorem contDiff_timeStep (a b : ℝ) : ContDiff ℝ ∞ (timeStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem timeStep_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : timeStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr hab.le))

theorem timeStep_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : timeStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith only [ht]))

/-- The gap between a point and the boundary of the disk. -/
@[expose] noncomputable def diskGap (C ε R₀ r : ℝ) (o : ℝ × ℝ) (z : OuterChartPoint) : ℝ :=
  r - outgoingReach C ε R₀ z.1 - bootRadius o z.2.1

private theorem contDiffAt_diskGap (hε : 0 < ε) (hR : 0 < R₀) {z : OuterChartPoint} (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (diskGap C ε R₀ r o) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : OuterChartPoint ↦ outgoingReach C ε R₀ z.1) z :=
    (contDiffAt_outgoingReach (C := C) hε hR hz).comp z contDiffAt_fst
  have h₂ : ContDiff ℝ ∞ fun z : OuterChartPoint ↦ bootRadius o z.2.1 :=
    (contDiff_bootRadius o).comp (contDiff_fst.comp contDiff_snd)
  exact (contDiffAt_const.sub h₁).sub h₂.contDiffAt

/-- The words of two functions which agree near a point agree there. -/
private theorem word_congr_near {f g : OuterChartPoint → ℝ} {z : OuterChartPoint}
    (h : f =ᶠ[𝓝 z] g) (δ : Option BootLetter → OuterChartPoint) (v : List (Option BootLetter)) :
    outerChartWord δ v f z = outerChartWord δ v g z := by
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.mp h
  exact outerChartWord_congr_of_isOpen hVo hV v hzV

/-- Appendix B.2, one step of the continuation. The disks lose an arbitrarily small radius `η`. On
the smaller disks the new solution agrees with the old one as long as the latter is defined. -/
theorem exists_extension_step (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) {e : ℝ} (hreg : IsChartRegion O F ε κ C R₀ r e o)
    {J j : ℕ} {c₀ c₁ r' s σ δ s' η : ℝ} (hr' : r' ≤ r) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (h : IsOuterSolution O F ε J C R₀ r' o j c₀ c₁ s w p)
    (hsmall : ∀ t ∈ Ico (ε ^ 2 * R₀) s, ∀ Y : InwardTraceParameters,
      Y.1 ∈ slowDisk C ε R₀ r' o t → |w (t, Y)| ≤ 1 / 4)
    (hσ : ε ^ 2 * R₀ < σ) (hσs : σ < s) (hss : s ≤ s') (hs' : s' ≤ 3 / 2) (hs'e : s' < e)
    (hs'δ : s' - σ < δ) (hη : 0 < η) {U : Option (Fin 2) → OuterChartPoint → ℝ}
    (hUp : ∀ a, OuterChartPeriodic (U a))
    (hUs : ∀ t, σ < t → t - σ < δ → t < e → ∀ Y : InwardTraceParameters,
      Y.1 ∈ slowDisk C ε R₀ r' o t → (∀ a, ContDiffAt ℝ ∞ (U a) (t, Y)) ∧
        |U none (t, Y)| ≤ 1 / 3 ∧ (O.system F ε (U none) fun v ↦ U (some v)).Solves ε
          (fun j v ↦ outerCoeff (F.Y ε v) j) {(t, Y)})
    (hUw : ∀ t, σ < t → t - σ < δ → t < e → t < s → ∀ Y : InwardTraceParameters,
      Y.1 ∈ slowDisk C ε R₀ r' o t → ∀ a : Option (Fin 2), U a (t, Y) = a.elim w p (t, Y)) :
    ∃ w' p', IsOuterSolution O F ε J C R₀ (r' - η) o j c₀ c₁ s' w' p' ∧
      ∀ z : OuterChartPoint, ε ^ 2 * R₀ ≤ z.1 → z.1 < s →
        z.2.1 ∈ slowDisk C ε R₀ (r' - η) o z.1 → w' z = w z ∧ ∀ v, p' v z = p v z := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  -- The cutoffs.
  set σ₁ := σ + (s - σ) / 3 with hσ₁
  set σ₂ := σ + 2 * (s - σ) / 3 with hσ₂
  have h₀₁ : σ < σ₁ := by linarith only [hσ₁, hσs]
  have h₁₂ : σ₁ < σ₂ := by linarith only [hσ₁, hσ₂, hσs]
  have h₂s : σ₂ < s := by linarith only [hσ₂, hσs]
  set T := min (σ + δ) e with hT
  have hsT : s' < T := lt_min (by linarith only [hs'δ]) hs'e
  set T₂ := (s' + T) / 2 with hT₂
  have hsT₂ : s' < T₂ := by linarith only [hT₂, hsT]
  have hT₂T : T₂ < T := by linarith only [hT₂, hsT]
  let old : Option (Fin 2) → OuterChartPoint → ℝ := fun a ↦ a.elim w p
  have old_smooth (a : Option (Fin 2)) : ContDiff ℝ ∞ (old a) := by
    rcases a with _ | v
    exacts [h.smooth_w, h.smooth_p v]
  have old_periodic (a : Option (Fin 2)) : OuterChartPeriodic (old a) := by
    rcases a with _ | v
    exacts [h.periodic_w, h.periodic_p v]
  let G : OuterChartPoint → ℝ := diskGap C ε R₀ r' o
  let K : OuterChartPoint → ℝ := fun z ↦ timeStep σ₁ σ₂ z.1 * (1 - timeStep s' T₂ z.1) *
    Real.smoothTransition ((2 * G z - η) / η)
  let W : Option (Fin 2) → OuterChartPoint → ℝ := fun a z ↦
    (1 - timeStep σ₁ σ₂ z.1) * old a z + K z * U a z
  have hdisk {z : OuterChartPoint} : 0 < G z ↔ z.2.1 ∈ slowDisk C ε R₀ r' o z.1 := by
    change 0 < r' - outgoingReach C ε R₀ z.1 - bootRadius o z.2.1 ↔
      bootRadius o z.2.1 < r' - outgoingReach C ε R₀ z.1
    exact sub_pos
  have hGc {z : OuterChartPoint} (hz : 0 < z.1) : ContinuousAt G z :=
    (contDiffAt_diskGap hε hR hz).continuousAt
  have tfst (z : OuterChartPoint) : Tendsto (fun z : OuterChartPoint ↦ z.1) (𝓝 z) (𝓝 z.1) :=
    continuous_fst.continuousAt
  -- Smoothness of the joined functions.
  have hKU (a : Option (Fin 2)) : ContDiff ℝ ∞ fun z ↦ K z * U a z := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have zero (hz : ∀ᶠ y in 𝓝 z, K y = 0) : ContDiffAt ℝ ∞ (fun z ↦ K z * U a z) z :=
      (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hz.mono fun y hy ↦ by simp only [hy, zero_mul])
    rcases le_or_gt z.1 σ with h₁ | h₁
    · refine zero ?_
      filter_upwards [(tfst z).eventually_lt_const (h₁.trans_lt h₀₁)] with y hy
      simp only [K, timeStep_zero h₁₂ hy.le, zero_mul]
    rcases le_or_gt T z.1 with h₂ | h₂
    · refine zero ?_
      filter_upwards [(tfst z).eventually_const_lt (hT₂T.trans_le h₂)] with y hy
      simp only [K, timeStep_one hsT₂ hy.le, sub_self, mul_zero, zero_mul]
    have hz₀ : 0 < z.1 := (hs₀.trans hσ).trans h₁
    rcases le_or_gt (G z) 0 with h₃ | h₃
    · refine zero ?_
      filter_upwards [(hGc hz₀).eventually_lt_const (h₃.trans_lt (half_pos hη))] with y hy
      have : Real.smoothTransition ((2 * G y - η) / η) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith only [hy]) hη.le)
      simp only [K, this, mul_zero]
    · have hUz := (hUs z.1 h₁ (by have := h₂.trans_le (min_le_left _ _); linarith only [this])
        (h₂.trans_le (min_le_right _ _)) z.2 (hdisk.mp h₃)).1 a
      refine ContDiffAt.mul ?_ hUz
      have hstep (a b : ℝ) : ContDiffAt ℝ ∞ (fun z : OuterChartPoint ↦ timeStep a b z.1) z :=
        ((contDiff_timeStep a b).comp contDiff_fst).contDiffAt
      refine ((hstep _ _).mul (contDiffAt_const.sub (hstep _ _))).mul ?_
      exact Real.smoothTransition.contDiff.contDiffAt.comp z
        (((contDiffAt_const.mul (contDiffAt_diskGap hε hR hz₀)).sub contDiffAt_const).div_const _)
  have hWs (a : Option (Fin 2)) : ContDiff ℝ ∞ (W a) :=
    ((contDiff_const.sub ((contDiff_timeStep _ _).comp contDiff_fst)).mul (old_smooth a)).add (hKU a)
  have hKp : OuterChartPeriodic K := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hTp : OuterChartPeriodic fun z ↦ 1 - timeStep σ₁ σ₂ z.1 :=
    outerChartPeriodic_time fun t ↦ 1 - timeStep σ₁ σ₂ t
  have hWp (a : Option (Fin 2)) : OuterChartPeriodic (W a) :=
    (hTp.map₂ (old_periodic a) (· * ·)).map₂ (hKp.map₂ (hUp a) (· * ·)) (· + ·)
  -- The values of the joined functions.
  have hWold {z : OuterChartPoint} (hz : z.1 < s) (hG : η < G z) (a : Option (Fin 2)) :
      W a z = old a z := by
    have hχ : Real.smoothTransition ((2 * G z - η) / η) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith only [hG]))
    have hω : timeStep s' T₂ z.1 = 0 := timeStep_zero hsT₂ (hz.le.trans hss)
    rcases le_or_gt z.1 σ₁ with h₁ | h₁
    · simp only [W, K, timeStep_zero h₁₂ h₁, sub_zero, one_mul, zero_mul, add_zero]
    · have hUz := hUw z.1 (h₀₁.trans h₁) (by linarith only [hz, hss, hs'δ])
        (hz.trans_le (hss.trans hs'e.le)) hz z.2 (hdisk.mp (hη.trans hG)) a
      simp only [W, K, hχ, hω, sub_zero, mul_one]
      change (1 - timeStep σ₁ σ₂ z.1) * old a z + timeStep σ₁ σ₂ z.1 * U a (z.1, z.2) = _
      rw [hUz]
      change (1 - timeStep σ₁ σ₂ z.1) * old a z + timeStep σ₁ σ₂ z.1 * old a z = old a z
      ring
  have hWnew {z : OuterChartPoint} (hz : σ₂ < z.1) (hz' : z.1 < s') (hG : η < G z)
      (a : Option (Fin 2)) : W a z = U a z := by
    have hχ : Real.smoothTransition ((2 * G z - η) / η) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith only [hG]))
    simp only [W, K, hχ, timeStep_zero hsT₂ hz'.le, timeStep_one h₁₂ hz.le, sub_self, zero_mul,
      sub_zero, mul_one, one_mul, zero_add]
  -- The velocity difference is modified where it is large.
  let w' : OuterChartPoint → ℝ := fun z ↦
    O.speed F ε z * flatCut ((O.speed F ε z)⁻¹ * W none z)
  have hUi : ContDiff ℝ ∞ fun z ↦ (O.speed F ε z)⁻¹ := (hO.speed (F := F) (ε := ε)).inv hU
  have hw's : ContDiff ℝ ∞ w' := hO.speed.mul (contDiff_flatCut.comp (hUi.mul (hWs none)))
  have hw'p : OuterChartPeriodic w' :=
    (hp.speed (F := F) (ε := ε)).map₂ (hWp none) fun a b ↦ a * flatCut (a⁻¹ * b)
  have hw'e {z : OuterChartPoint} (hz : |(O.speed F ε z)⁻¹ * W none z| ≤ 1 / 2) :
      w' z = W none z := by
    simp only [w', flatCut_eq hz]
    rw [mul_inv_cancel_left₀ (hU z)]
  have hgap_mem {z : OuterChartPoint} (hz : z ∈ outerChartRegion C ε R₀ (r' - η) o s') : η < G z := by
    have h₁ : bootRadius o z.2.1 < r' - η - outgoingReach C ε R₀ z.1 := hz.2
    change η < r' - outgoingReach C ε R₀ z.1 - bootRadius o z.2.1
    linarith only [h₁]
  have hspeed {z : OuterChartPoint} (hz₁ : ε ^ 2 * R₀ ≤ z.1) (hz₂ : z.1 ≤ e) (hG : 0 < G z) :
      2 / 3 ≤ O.speed F ε z :=
    hreg.speed z.1 ⟨hz₁, hz₂⟩ z.2 (slowDisk_antitone hC hε hR hr' hz₁ le_rfl (hdisk.mp hG))
  refine ⟨w', fun v ↦ W (some v), ⟨hw's, hw'p, fun v ↦ hWs _, fun v ↦ hWp _, fun z ↦ ?_,
    (hσ.trans hσs).trans_le hss, hs', ?_, ?_⟩, fun z h₁ h₂ h₃ ↦ ?_⟩
  · -- The sum does not vanish.
    have e₁ : O.speed F ε z + w' z =
        O.speed F ε z * (1 + flatCut ((O.speed F ε z)⁻¹ * W none z)) := by
      simp only [w']
      ring
    rw [e₁]
    exact mul_ne_zero (hU z) (one_add_flatCut_pos _).ne'
  · -- The equations.
    have key : ∀ z ∈ outerChartRegion C ε R₀ (r' - η) o s',
        (O.system F ε w' fun v ↦ W (some v)).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {z} := by
      intro z hz
      have hz₀ : 0 < z.1 := hs₀.trans hz.1.1
      have hG := hgap_mem hz
      have near₁ : ∀ᶠ y : OuterChartPoint in 𝓝 z, η < G y := (hGc hz₀).eventually_const_lt hG
      have near₂ : ∀ᶠ y : OuterChartPoint in 𝓝 z, ε ^ 2 * R₀ < y.1 :=
        (tfst z).eventually_const_lt hz.1.1
      have near₃ : ∀ᶠ y : OuterChartPoint in 𝓝 z, y.1 < s' := (tfst z).eventually_lt_const hz.1.2
      rcases lt_or_ge z.1 s with hzs | hzs
      · have near₄ : ∀ᶠ y : OuterChartPoint in 𝓝 z, y.1 < s := (tfst z).eventually_lt_const hzs
        have hev (a : Option (Fin 2)) : W a =ᶠ[𝓝 z] old a := by
          filter_upwards [near₁, near₄] with y h₁ h₂ using hWold h₂ h₁ a
        have hev' : w' =ᶠ[𝓝 z] w := by
          filter_upwards [near₁, near₂, near₃, near₄, hev none] with y h₁ h₂ h₃ h₄ h₅
          have h₆ : |w y| ≤ 1 / 4 := hsmall y.1 ⟨h₂.le, h₄⟩ y.2 (hdisk.mp (hη.trans h₁))
          rw [hw'e, h₅]
          · rfl
          · rw [h₅]
            exact abs_inv_mul_le (hspeed h₂.le (h₃.le.trans hs'e.le) (hη.trans h₁))
              (h₆.trans (by norm_num))
        refine OuterProfile.solves_singleton_congr hev' (fun v ↦ hev (some v)) ?_
        have hzr : z ∈ outerChartRegion C ε R₀ r' o s := ⟨⟨hz.1.1, hzs⟩, hdisk.mp (hη.trans hG)⟩
        exact ⟨fun y hy ↦ h.solves.velocity y (by rw [mem_singleton_iff.mp hy]; exact hzr),
          fun y hy ↦ h.solves.gradient y (by rw [mem_singleton_iff.mp hy]; exact hzr)⟩
      · have hσz : σ < z.1 := hσs.trans_le hzs
        have near₄ : ∀ᶠ y : OuterChartPoint in 𝓝 z, σ₂ < y.1 :=
          (tfst z).eventually_const_lt (h₂s.trans_le hzs)
        have hev (a : Option (Fin 2)) : W a =ᶠ[𝓝 z] U a := by
          filter_upwards [near₁, near₃, near₄] with y h₁ h₂ h₃ using hWnew h₃ h₂ h₁ a
        have hev' : w' =ᶠ[𝓝 z] U none := by
          filter_upwards [near₁, near₂, near₃, near₄, hev none] with y h₁ h₂ h₃ h₄ h₅
          have h₆ : |U none y| ≤ 1 / 3 := (hUs y.1 ((h₀₁.trans h₁₂).trans h₄)
            (by linarith only [h₃, hs'δ]) (h₃.trans hs'e) y.2 (hdisk.mp (hη.trans h₁))).2.1
          rw [hw'e, h₅]
          rw [h₅]
          exact abs_inv_mul_le (hspeed h₂.le (h₃.le.trans hs'e.le) (hη.trans h₁)) h₆
        refine OuterProfile.solves_singleton_congr hev' (fun v ↦ hev (some v)) ?_
        exact (hUs z.1 hσz (by linarith only [hz.1.2, hs'δ]) (hz.1.2.trans hs'e) z.2
          (hdisk.mp (hη.trans hG))).2.2
    exact ⟨fun z hz ↦ (key z hz).velocity z rfl, fun z hz ↦ (key z hz).gradient z rfl⟩
  · -- The initial bounds.
    intro m hm x hx
    have hx' : x ∈ bootSlabDisk C ε R₀ r' o (ε ^ 2 * R₀) := by
      rw [bootSlabDisk_eq] at hx ⊢
      exact chartDisk_mono (by linarith only [hη]) hx
    have hxs : (outerChartSection x).1 ∈ slowDisk C ε R₀ r' o (ε ^ 2 * R₀) := by
      rw [bootSlabDisk_eq] at hx'
      exact mem_chartDisk.mp hx'
    set z : OuterChartPoint := (ε ^ 2 * R₀, outerChartSection x)
    have near₁ : ∀ᶠ y : OuterChartPoint in 𝓝 z, y.1 < σ₁ :=
      (tfst z).eventually_lt_const (hσ.trans h₀₁)
    have hev (a : Option (Fin 2)) : W a =ᶠ[𝓝 z] old a := by
      filter_upwards [near₁] with y hy
      simp only [W, K, timeStep_zero h₁₂ hy.le, sub_zero, one_mul, zero_mul, add_zero]
    have hev' : w' =ᶠ[𝓝 z] w := by
      have hlt : |(O.speed F ε z)⁻¹ * w z| < 1 / 2 := by
        have h₁ : 2 / 3 ≤ O.speed F ε z := hreg.speed _ ⟨le_rfl, (hσ.trans hσs).le.trans
          (hss.trans hs'e.le)⟩ _ (slowDisk_antitone hC hε hR hr' le_rfl le_rfl hxs)
        have h₂ : |w z| ≤ 1 / 4 := hsmall _ ⟨le_rfl, hσ.trans hσs⟩ _ hxs
        have h₃ : 0 < O.speed F ε z := lt_of_lt_of_le (by norm_num) h₁
        rw [abs_mul, abs_of_pos (inv_pos.mpr h₃), inv_mul_lt_iff₀ h₃]
        linarith only [h₁, h₂]
      have hc : Continuous fun z ↦ |(O.speed F ε z)⁻¹ * w z| :=
        (hUi.continuous.mul h.smooth_w.continuous).abs
      filter_upwards [hc.continuousAt.eventually_lt_const hlt, hev none] with y hy h₅
      rw [hw'e, h₅]
      · rfl
      · rw [h₅]
        exact hy.le
    obtain ⟨k₁, k₂⟩ := h.initial m hm x hx'
    have e₁ : (O.jetSystem F ε J w' fun v ↦ W (some v)).w m (ε ^ 2 * R₀) x =
        (O.jetSystem F ε J w p).w m (ε ^ 2 * R₀) x := word_congr_near hev' _ _
    have e₂ (v : Fin 2) : (O.jetSystem F ε J w' fun v ↦ W (some v)).p v m (ε ^ 2 * R₀) x =
        (O.jetSystem F ε J w p).p v m (ε ^ 2 * R₀) x := word_congr_near (hev (some v)) _ _
    rw [e₁]
    simp only [e₂]
    exact ⟨k₁, k₂⟩
  · -- Agreement with the old solution.
    have hG : η < G z := by
      have h₄ : bootRadius o z.2.1 < r' - η - outgoingReach C ε R₀ z.1 := h₃
      change η < r' - outgoingReach C ε R₀ z.1 - bootRadius o z.2.1
      linarith only [h₄]
    have h₅ : |w z| ≤ 1 / 4 := hsmall z.1 ⟨h₁, h₂⟩ z.2 (hdisk.mp (hη.trans hG))
    refine ⟨?_, fun v ↦ hWold h₂ hG (some v)⟩
    rw [hw'e, hWold h₂ hG none]
    · rfl
    · rw [hWold h₂ hG none]
      exact abs_inv_mul_le (hspeed h₁ (h₂.le.trans (hss.trans hs'e.le)) (hη.trans hG))
        (h₅.trans (by norm_num))

end NLW

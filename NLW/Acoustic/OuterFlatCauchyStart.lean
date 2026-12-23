module

public import NLW.Acoustic.OuterFlatCauchyStep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solution on a short interval from Cauchy data

Appendix B.2: smooth periodic data at `s₀ = ε² R₀`, small on the initial disk and with positive time
coefficient there, give a smooth periodic solution of (4.19) on slightly smaller disks on a short
interval, given the profile bounds `IsChartRegion`. The length of the interval may depend on all
parameters and on the data.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- Smooth periodic Cauchy data for (4.19) at `s₀ = ε² R₀`, with `|w₁| ≤ 1 / 4` and `A ≥ s₀ / 2` on
the disk of radius `r`. -/
structure IsOuterCauchyData (O : OuterProfile) (F : OuterFrame) (ε R₀ r : ℝ) (o : ℝ × ℝ)
    (w₀ : InwardTraceParameters → ℝ) (p₀ : Fin 2 → InwardTraceParameters → ℝ) : Prop where
  smooth_w : ContDiff ℝ ∞ w₀
  periodic_w : OuterChartPeriodic fun z ↦ w₀ z.2
  smooth_p : ∀ v, ContDiff ℝ ∞ (p₀ v)
  periodic_p : ∀ v, OuterChartPeriodic fun z ↦ p₀ v z.2
  small : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < r → |w₀ Y| ≤ 1 / 4
  time : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < r → 1 / 2 * (ε ^ 2 * R₀) ≤
    (O.system F ε (fun z ↦ w₀ z.2) fun v z ↦ p₀ v z.2).A (ε ^ 2 * R₀, Y)

/-- The cutoff in time. -/
private noncomputable def nearTime (s₀ δ t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * ((t - s₀) / δ) ^ 2)

private theorem contDiff_nearTime (s₀ δ : ℝ) : ContDiff ℝ ∞ (nearTime s₀ δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    (((contDiff_id.sub contDiff_const).div_const δ).pow 2)))

private theorem nearTime_one {s₀ δ t : ℝ} (hδ : 0 < δ) (h : |t - s₀| ≤ δ / 2) :
    nearTime s₀ δ t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h₁ : |(t - s₀) / δ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    linarith only [h]
  have h₂ : ((t - s₀) / δ) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  linarith only [h₂]

private theorem nearTime_zero {s₀ δ t : ℝ} (h : 1 / 2 < ((t - s₀) / δ) ^ 2) :
    nearTime s₀ δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

private theorem abs_lt_of_ratio {s₀ δ t : ℝ} (hδ : 0 < δ) (h : ((t - s₀) / δ) ^ 2 < 1) :
    |t - s₀| < δ := by
  have h₁ := (sq_lt_one_iff_abs_lt_one _).mp h
  rwa [abs_div, abs_of_pos hδ, div_lt_one hδ] at h₁

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ}

/-- Solutions of the extended system with the given data, on a short interval
where the modifications are not active over the smaller disk. -/
private theorem exists_box_solution (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hε : 0 < ε) (hR : 0 < R₀) (hr : 0 < r) {e : ℝ} (he : ε ^ 2 * R₀ ≤ e)
    (hreg : IsChartRegion O F ε κ C R₀ r e o) {w₀ : InwardTraceParameters → ℝ}
    {p₀ : Fin 2 → InwardTraceParameters → ℝ} (hd : IsOuterCauchyData O F ε R₀ r o w₀ p₀)
    {r' : ℝ} (hr' : r' < r) :
    ∃ δ > (0 : ℝ), ∃ u q,
      IsFlatSolution (O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)) {t | |t - ε ^ 2 * R₀| < δ} u q ∧
      (∀ (a : Option (Fin 2)) x, u (ε ^ 2 * R₀) a x = a.elim w₀ p₀ (flatChart o (boxSide r) x)) ∧
      ∀ t, |t - ε ^ 2 * R₀| < δ → ∀ Y : InwardTraceParameters, bootRadius o Y.1 ≤ r' →
        |u t none (flatUnchart o (boxSide r) Y)| < 1 / 3 ∧ 2 * (ε ^ 2 * R₀ / 9) <
          flatSubst ((O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)).mass none) t (u t)
            (flatUnchart o (boxSide r) Y) := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  set s₀ := ε ^ 2 * R₀ with hs₀d
  have hc : 0 < s₀ / 9 := by positivity
  set L := boxSide r with hLd
  have hL : 0 < L := by rw [hLd, boxSide]; positivity
  have hsys := OuterProfile.isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  set S := O.flatSystem F ε o L (s₀ / 9)
  -- The data on the torus.
  let g : Option (Fin 2) → FlatPoint → ℝ := fun a ↦
    flatPull o L (fun z ↦ a.elim w₀ p₀ z.2) s₀
  have hg (a : Option (Fin 2)) : IsFlat (g a) := by
    rcases a with _ | v
    · exact isFlat_pull (hd.smooth_w.comp contDiff_snd) hd.periodic_w s₀
    · exact isFlat_pull ((hd.smooth_p v).comp contDiff_snd) (hd.periodic_p v) s₀
  obtain ⟨K, _, hK⟩ := exists_common_constant (ι := Option (Fin 2))
    (P := fun a C ↦ FlatSup 9 (g a) C) (fun a _ _ hC h ↦ h.mono hC) fun a ↦ (hg a).exists_sup 9
  obtain ⟨δ₀, hδ₀, _, M, hloc⟩ := hsys.exists_local_solution s₀ s₀ K
  obtain ⟨u, q, hsol, hu₀, _⟩ := hloc s₀ ⟨le_rfl, le_rfl⟩ g hg hK
  have hIo : IsOpen {t : ℝ | |t - s₀| < δ₀} := isOpen_lt (by fun_prop) continuous_const
  have hs₀I : s₀ ∈ {t : ℝ | |t - s₀| < δ₀} := by
    change |s₀ - s₀| < δ₀
    rwa [sub_self, abs_zero]
  -- Continuity in time and space.
  have hcont (a : Option (Fin 2)) (x : FlatPoint) :
      ContinuousAt (fun z : ℝ × FlatPoint ↦ u z.1 a z.2) (s₀, x) :=
    (hsol.contDiffOn hsys hIo a).continuousOn.continuousAt
      ((hIo.prod isOpen_univ).mem_nhds ⟨hs₀I, mem_univ _⟩)
  have hmass (x : FlatPoint) :
      ContinuousAt (fun z : ℝ × FlatPoint ↦ flatSubst (S.mass none) z.1 (u z.1) z.2) (s₀, x) := by
    have h₁ : ContinuousAt (fun z : ℝ × FlatPoint ↦ (z.1, z.2, fun a ↦ u z.1 a z.2)) (s₀, x) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk (continuousAt_pi.mpr fun a ↦ hcont a x))
    exact (hsys.mass none).smooth.continuous.continuousAt.comp
      (f := fun z : ℝ × FlatPoint ↦ (z.1, z.2, fun a ↦ u z.1 a z.2)) h₁
  -- The compact set of points over the smaller disk.
  let rad : FlatPoint → ℝ := fun x ↦ bootRadius o (flatChart o L x).1
  have hrad : Continuous rad :=
    (continuous_bootRadius o).comp ((contDiff_flatChart o L).continuous.fst)
  have hradp (l : BootLetter) (x : FlatPoint) : rad (x + flatDir l) = rad x := by
    have h₁ := periodic_flatSaw x.1.1
    have h₂ := periodic_flatSaw x.1.2
    simp only [rad, flatChart]
    rcases l with i | i <;> fin_cases i <;> simp [flatDir, h₁, h₂]
  have hcomp : IsCompact (flatCube ∩ {x | rad x ≤ r'}) :=
    isCompact_flatCube.inter_right (isClosed_le hrad continuous_const)
  have hev : ∀ᶠ t in 𝓝 s₀, ∀ x ∈ flatCube ∩ {x | rad x ≤ r'}, |u t none x| < 1 / 3 ∧
      2 * (s₀ / 9) < flatSubst (S.mass none) t (u t) x := by
    refine hcomp.eventually_forall_of_forall_eventually (P := fun t x ↦ |u t none x| < 1 / 3 ∧
      2 * (s₀ / 9) < flatSubst (S.mass none) t (u t) x) fun x hx ↦ ?_
    have hxr : bootRadius o (flatChart o L x).1 < r := lt_of_le_of_lt hx.2 hr'
    have hval : u s₀ none x = w₀ (flatChart o L x) := by rw [hu₀]; rfl
    have hsm : |u s₀ none x| ≤ 1 / 4 := by rw [hval]; exact hd.small _ hxr
    have hsp : 2 / 3 ≤ O.speed F ε (s₀, flatChart o L x) := by
      refine hreg.speed s₀ ⟨le_rfl, he⟩ _ ?_
      change bootRadius o _ < r - outgoingReach C ε R₀ (ε ^ 2 * R₀)
      rwa [outgoingReach_initial, sub_zero]
    have hm : 1 / 2 * s₀ ≤ flatSubst (S.mass none) s₀ (u s₀) x := by
      have h₁ := hd.time _ hxr
      have h₂ : flatSubst (S.mass none) s₀ (u s₀) x = flatFloor (s₀ / 9)
          ((O.system F ε (fun z ↦ w₀ z.2) fun v z ↦ p₀ v z.2).A (s₀, flatChart o L x)) := by
        rw [flatSystem_mass_none (hU _) (abs_inv_mul_le hsp (hsm.trans (by norm_num))), hval]
        rfl
      rw [h₂, flatFloor_eq hc (le_trans (by linarith only [hs₀]) h₁)]
      exact h₁
    exact ((hcont none x).abs.eventually_lt_const (lt_of_le_of_lt hsm (by norm_num))).and
      ((hmass x).eventually_const_lt (lt_of_lt_of_le (by linarith only [hs₀]) hm))
  obtain ⟨μ, hμ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : {t : ℝ | |t - s₀| < min δ₀ μ} ⊆ {t | |t - s₀| < δ₀} :=
    fun t (ht : |t - s₀| < min δ₀ μ) ↦ ht.trans_le (min_le_left _ _)
  refine ⟨min δ₀ μ, lt_min hδ₀ hμ, u, q, ⟨fun t ht ↦ hsol.flat_u t (hsub ht),
    fun t ht ↦ hsol.flat_q t (hsub ht), fun v a ↦ (hsol.cont_u v a).mono (prod_mono hsub Subset.rfl),
    fun v a ↦ (hsol.cont_q v a).mono (prod_mono hsub Subset.rfl),
    fun t ht ↦ hsol.deriv t (hsub ht), fun t ht ↦ hsol.eq t (hsub ht)⟩,
    fun a x ↦ by rw [hu₀]; rfl, fun t ht Y hY ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_flat_cell (flatUnchart o L Y)
  have hin : flatUnchart o L Y ∈ flatInner := unchart_mem_inner hr (hY.trans hr'.le)
  have hyr : rad y ≤ r' := by
    rw [← hxy rad hradp]
    change bootRadius o (flatChart o L (flatUnchart o L Y)).1 ≤ r'
    rwa [flatChart_unchart hL.ne' hin]
  have hflat := hsol.flat_u t (hsub ht)
  have h := hball (show dist t s₀ < μ from (Real.dist_eq t s₀).trans_lt
    (ht.trans_le (min_le_right _ _))) y ⟨hy, hyr⟩
  rw [hxy _ (hflat none).periodic, hxy (flatSubst (S.mass none) t (u t)) fun l x ↦ ?_]
  · exact h
  · unfold flatSubst
    rw [(hsys.mass none).periodic]
    simp only [(hflat _).periodic]

/-- Appendix B.2: a smooth periodic solution of (4.19) on a short interval, on the shrinking disks
of any smaller initial radius, with the given data on the initial disk. The time coefficient and the
velocity are controlled only over the disk of radius `r`. -/
theorem IsOuterCauchyData.exists_solution (hO : O.Smooth) (hp : O.Periodic)
    (hU : ∀ z, O.speed F ε z ≠ 0) (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hr : 0 < r) {e : ℝ}
    (he : ε ^ 2 * R₀ < e) (hreg : IsChartRegion O F ε κ C R₀ r e o)
    {w₀ : InwardTraceParameters → ℝ} {p₀ : Fin 2 → InwardTraceParameters → ℝ}
    (hd : IsOuterCauchyData O F ε R₀ r o w₀ p₀) {r' : ℝ} (hr' : r' < r) :
    ∃ s, ε ^ 2 * R₀ < s ∧ s ≤ e ∧ ∃ w p, ContDiff ℝ ∞ w ∧ OuterChartPeriodic w ∧
      (∀ v, ContDiff ℝ ∞ (p v)) ∧ (∀ v, OuterChartPeriodic (p v)) ∧
      (∀ z, O.speed F ε z + w z ≠ 0) ∧
      (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r' →
        w (ε ^ 2 * R₀, Y) = w₀ Y ∧ ∀ v, p v (ε ^ 2 * R₀, Y) = p₀ v Y) ∧
      (∀ z ∈ outerChartRegion C ε R₀ r' o s, |w z| ≤ 1 / 2) ∧
      (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
        (outerChartRegion C ε R₀ r' o s) := by
  obtain ⟨δ, hδ, u, q, hsol, hu₀, hin⟩ := exists_box_solution hO hp hU hε hR hr he.le hreg hd hr'
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  set s₀ := ε ^ 2 * R₀ with hs₀d
  have hc : 0 < s₀ / 9 := by positivity
  set L := boxSide r with hLd
  have hL : 0 < L := by rw [hLd, boxSide]; positivity
  have hsys := OuterProfile.isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  set S := O.flatSystem F ε o L (s₀ / 9)
  have hIo : IsOpen {t : ℝ | |t - s₀| < δ} := isOpen_lt (by fun_prop) continuous_const
  -- The solution on the chart, cut off in time.
  let U : Option (Fin 2) → OuterChartPoint → ℝ := fun a ↦ flatPush o L fun t ↦ u t a
  let W : Option (Fin 2) → OuterChartPoint → ℝ := fun a z ↦ nearTime s₀ δ z.1 * U a z
  have hWs (a : Option (Fin 2)) : ContDiff ℝ ∞ (W a) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hq : Continuous fun z : OuterChartPoint ↦ ((z.1 - s₀) / δ) ^ 2 := by fun_prop
    rcases lt_or_ge (((z.1 - s₀) / δ) ^ 2) 1 with h | h
    · exact ((contDiff_nearTime s₀ δ).comp contDiff_fst).contDiffAt.mul
        (hsol.contDiffAt_push (o := o) (L := L) hsys hIo a (abs_lt_of_ratio hδ h) z.2)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hq.continuousAt.eventually_const_lt
        (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) h)] with y hy
      simp only [W, nearTime_zero hy, zero_mul]
  have hUp (a : Option (Fin 2)) {t : ℝ} (ht : |t - s₀| < δ) (Y : InwardTraceParameters)
      (i : Fin 2) : u t a (flatUnchart o L Y + flatDir (Sum.inl i)) = u t a (flatUnchart o L Y) :=
    (hsol.flat_u t ht a).periodic _ _
  have hWp (a : Option (Fin 2)) : OuterChartPeriodic (W a) := by
    have key {t : ℝ} {Y Y' : InwardTraceParameters} {i : Fin 2}
        (h : flatUnchart o L Y' = flatUnchart o L Y + flatDir (Sum.inl i)) :
        W a (t, Y') = W a (t, Y) := by
      change nearTime s₀ δ t * u t a (flatUnchart o L Y') =
        nearTime s₀ δ t * u t a (flatUnchart o L Y)
      rcases lt_or_ge (((t - s₀) / δ) ^ 2) 1 with h₁ | h₁
      · rw [h, hUp a (abs_lt_of_ratio hδ h₁)]
      · rw [nearTime_zero (lt_of_lt_of_le (by norm_num) h₁), zero_mul, zero_mul]
    exact ⟨fun t y b α ↦ key (i := 0) (by simp [flatUnchart, flatDir, add_div]),
      fun t y b α ↦ key (i := 1) (by simp [flatUnchart, flatDir, add_div])⟩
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
  have hWe {t : ℝ} (ht : |t - s₀| ≤ δ / 2) (Y : InwardTraceParameters) (a : Option (Fin 2)) :
      W a (t, Y) = U a (t, Y) := by
    change nearTime s₀ δ t * _ = _
    rw [nearTime_one hδ ht, one_mul]
  have hreach {t : ℝ} (ht : s₀ ≤ t) : 0 ≤ outgoingReach C ε R₀ t := by
    have := outgoingReach_mono (C := C) hC hε hR le_rfl ht
    rwa [outgoingReach_initial] at this
  -- The size of the velocity difference near the points of the disks.
  have hlt {t : ℝ} (ht : |t - s₀| < δ / 2) (ht₀ : s₀ ≤ t) (hte : t ≤ e) {Y : InwardTraceParameters}
      (hY : Y.1 ∈ slowDisk C ε R₀ r' o t) : |(O.speed F ε (t, Y))⁻¹ * W none (t, Y)| < 1 / 2 := by
    have hYr : bootRadius o Y.1 ≤ r' := by
      have h₁ : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
      linarith only [h₁, hreach ht₀]
    have h₁ : 2 / 3 ≤ O.speed F ε (t, Y) :=
      hreg.speed t ⟨ht₀, hte⟩ Y (slowDisk_antitone hC hε hR hr'.le ht₀ le_rfl hY)
    have h₂ : |W none (t, Y)| < 1 / 3 := by
      rw [hWe ht.le]
      exact (hin t (ht.trans (half_lt_self hδ)) Y hYr).1
    have h₃ : 0 < O.speed F ε (t, Y) := lt_of_lt_of_le (by norm_num) h₁
    rw [abs_mul, abs_of_pos (inv_pos.mpr h₃), inv_mul_lt_iff₀ h₃]
    linarith only [h₁, h₂]
  refine ⟨min (s₀ + δ / 2) e, lt_min (lt_add_of_pos_right _ (half_pos hδ)) he, min_le_right _ _, w',
    fun v ↦ W (some v), hw's, hw'p, fun v ↦ hWs _, fun v ↦ hWp _, fun z ↦ ?_, fun Y hY ↦ ?_, ?_, ?_⟩
  · have e₁ : O.speed F ε z + w' z =
        O.speed F ε z * (1 + flatCut ((O.speed F ε z)⁻¹ * W none z)) := by
      simp only [w']
      ring
    rw [e₁]
    exact mul_ne_zero (hU z) (one_add_flatCut_pos _).ne'
  · -- The data.
    have h₀ : |s₀ - s₀| < δ / 2 := by
      rw [sub_self, abs_zero]
      exact half_pos hδ
    have hch : flatChart o L (flatUnchart o L Y) = Y :=
      flatChart_unchart hL.ne' (unchart_mem_inner hr (hY.le.trans hr'.le))
    have hval (a : Option (Fin 2)) : W a (s₀, Y) = a.elim w₀ p₀ Y := by
      rw [hWe h₀.le]
      change u s₀ a (flatUnchart o L Y) = _
      rw [hu₀, hch]
    have hYd : Y.1 ∈ slowDisk C ε R₀ r' o s₀ := by
      change bootRadius o Y.1 < r' - outgoingReach C ε R₀ (ε ^ 2 * R₀)
      rwa [outgoingReach_initial, sub_zero]
    exact ⟨(hw'e (hlt h₀ le_rfl he.le hYd).le).trans (hval none), fun v ↦ hval (some v)⟩
  · -- The size of the velocity difference.
    rintro ⟨t, Y⟩ ⟨⟨h₁, h₂⟩, hY⟩
    change s₀ < t at h₁
    change t < min (s₀ + δ / 2) e at h₂
    have ht : |t - s₀| < δ / 2 := by
      rw [abs_of_pos (sub_pos.mpr h₁)]
      linarith only [h₂.trans_le (min_le_left _ _)]
    have hYd : Y.1 ∈ slowDisk C ε R₀ r' o t := hY
    have hYr : bootRadius o Y.1 ≤ r' := by
      have h₃ : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
      linarith only [h₃, hreach h₁.le]
    rw [hw'e (hlt ht h₁.le (h₂.trans_le (min_le_right _ _)).le hYd).le, hWe ht.le]
    exact (hin t (ht.trans (half_lt_self hδ)) Y hYr).1.le.trans (by norm_num)
  · -- The equations.
    have key : ∀ z ∈ outerChartRegion C ε R₀ r' o (min (s₀ + δ / 2) e),
        (O.system F ε w' fun v ↦ W (some v)).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {z} := by
      rintro ⟨t, Y⟩ ⟨⟨h₁, h₂⟩, hY⟩
      change s₀ < t at h₁
      change t < min (s₀ + δ / 2) e at h₂
      have ht : |t - s₀| < δ / 2 := by
        rw [abs_of_pos (sub_pos.mpr h₁)]
        linarith only [h₂.trans_le (min_le_left _ _)]
      have hte : t ≤ e := (h₂.trans_le (min_le_right _ _)).le
      have hYd : Y.1 ∈ slowDisk C ε R₀ r' o t := hY
      have hYr : bootRadius o Y.1 ≤ r' := by
        have h₃ : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
        linarith only [h₃, hreach h₁.le]
      have near : ∀ᶠ y : OuterChartPoint in 𝓝 (t, Y), |y.1 - s₀| < δ / 2 := by
        have hcn : Continuous fun y : OuterChartPoint ↦ |y.1 - s₀| := by fun_prop
        exact hcn.continuousAt.eventually_lt_const ht
      have hev (a : Option (Fin 2)) : W a =ᶠ[𝓝 (t, Y)] U a := near.mono fun y hy ↦ hWe hy.le y.2 a
      have hev' : w' =ᶠ[𝓝 (t, Y)] U none := by
        have hcn : Continuous fun z ↦ |(O.speed F ε z)⁻¹ * W none z| :=
          (hUi.continuous.mul (hWs none).continuous).abs
        filter_upwards [hcn.continuousAt.eventually_lt_const (hlt ht h₁.le hte hYd), hev none]
          with y hy h₅
        rw [hw'e hy.le, h₅]
      have htI : |t - s₀| < δ := ht.trans (half_lt_self hδ)
      obtain ⟨b₁, b₂⟩ := hin t htI Y hYr
      refine OuterProfile.solves_singleton_congr hev' (fun v ↦ hev (some v)) ?_
      exact hsol.solves_push hO hp hU hc hL.ne' hIo htI
        (unchart_mem_inner hr (hYr.trans hr'.le)) (hreg.speed t ⟨h₁.le, hte⟩ Y
          (slowDisk_antitone hC hε hR hr'.le h₁.le le_rfl hYd)) b₁.le b₂
    exact ⟨fun z hz ↦ (key z hz).velocity z rfl, fun z hz ↦ (key z hz).gradient z rfl⟩

end NLW

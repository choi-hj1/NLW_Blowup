module

public import NLW.Acoustic.OuterFlatCauchyAgree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solution on the disks from the local solutions

Lemma B.4(iii), shrinking domains: local solutions about all centers are assumed. The value at a
point is read from the local solution about this point. By uniqueness on the cones it is also the
value of the local solution about each nearby point, so the function is smooth and solves the
difference system, and it agrees with a solution which is already known, where the latter has `|w| ≤
1 / 4` and `A ≥ τ / 2`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ}

/-- The local solution about a center, with the values of the data and the
bounds on the largest part of the disk used for the cones. -/
structure IsLocalPiece (O : OuterProfile) (F : OuterFrame) (ε C R₀ r r' σ δ : ℝ) (o : ℝ × ℝ)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (y₀ : ℝ × ℝ)
    (u q : ℝ → Option (Fin 2) → FlatPoint → ℝ) : Prop where
  solution : IsFlatSolution (O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)) {t | |t - σ| < δ} u q
  data : ∀ x ∈ flatInner, planarNormSq ((flatChart o (boxSide r) x).1 - y₀) ≤
    (7 / 8 * (ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o y₀)) ^ 2 → ∀ a : Option (Fin 2),
      u σ a x = a.elim w p (σ, flatChart o (boxSide r) x)
  bounds : ∀ x ∈ flatInner, planarNormSq ((flatChart o (boxSide r) x).1 - y₀) ≤
    (7 / 8 * (ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o y₀)) ^ 2 → ∀ t, |t - σ| < δ →
      |u t none x| ≤ 1 / 3 ∧ 49 / 100 * t ≤
        flatSubst ((O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)).mass none) t (u t) x

theorem unchart_mem_inner (hr : 0 < r) {Y : InwardTraceParameters} (hY : bootRadius o Y.1 ≤ r) :
    flatUnchart o (boxSide r) Y ∈ flatInner := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_bootRadius o Y.1
  have hL : 0 < boxSide r := by unfold boxSide; positivity
  have h {a : ℝ} (ha : |a| ≤ bootRadius o Y.1) : |a / boxSide r + 1 / 2 - 1 / 2| < 1 / 8 := by
    rw [add_sub_cancel_right, abs_div, abs_of_pos hL, div_lt_iff₀ hL]
    unfold boxSide
    linarith only [ha, hY, hr]
  exact ⟨h h₁, h h₂⟩

private theorem unchart_angle (Y : InwardTraceParameters) (L : ℝ) :
    flatUnchart o L (Y.1, (Y.2.1 + 2 * Real.pi, Y.2.2)) =
        flatUnchart o L Y + flatDir (Sum.inl 0) ∧
      flatUnchart o L (Y.1, (Y.2.1, Y.2.2 + 2 * Real.pi)) =
        flatUnchart o L Y + flatDir (Sum.inl 1) := by
  constructor <;> simp [flatUnchart, flatDir, add_div]

/-- Appendix B.2: gluing of the local solutions on the shrinking disks. -/
theorem exists_glued_solution (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hr : 0 < r)
    {e : ℝ} (hreg : IsChartRegion O F ε κ C R₀ r e o) {r' σ δ : ℝ} (hr' : r' ≤ r) (hσ : ε ^ 2 * R₀ ≤ σ)
    {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwp : OuterChartPeriodic w) (hpw : ∀ v, ContDiff ℝ ∞ (p v)) (hpp : ∀ v, OuterChartPeriodic (p v))
    (hloc : ∀ y₀ ∈ slowDisk C ε R₀ r' o σ, ∃ u q, IsLocalPiece O F ε C R₀ r r' σ δ o w p y₀ u q) :
    ∃ U : Option (Fin 2) → OuterChartPoint → ℝ, (∀ a, OuterChartPeriodic (U a)) ∧
      (∀ t, σ < t → t - σ < δ → t < e → ∀ Y : InwardTraceParameters,
        Y.1 ∈ slowDisk C ε R₀ r' o t → (∀ a, ContDiffAt ℝ ∞ (U a) (t, Y)) ∧
          |U none (t, Y)| ≤ 1 / 3 ∧ (O.system F ε (U none) fun v ↦ U (some v)).Solves ε
            (fun j v ↦ outerCoeff (F.Y ε v) j) {(t, Y)}) ∧
      ∀ s, (∀ τ, σ ≤ τ → τ < s → τ < e → ∀ Y : InwardTraceParameters,
          Y.1 ∈ slowDisk C ε R₀ r' o τ → (O.system F ε w p).Solves ε
            (fun j v ↦ outerCoeff (F.Y ε v) j) {(τ, Y)} ∧ |w (τ, Y)| ≤ 1 / 4 ∧
              1 / 2 * τ ≤ (O.system F ε w p).A (τ, Y)) →
        ∀ t, σ < t → t - σ < δ → t < e → t < s → ∀ Y : InwardTraceParameters,
          Y.1 ∈ slowDisk C ε R₀ r' o t → ∀ a : Option (Fin 2), U a (t, Y) = a.elim w p (t, Y) := by
  classical
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have hσ₀ : 0 < σ := hs₀.trans_le hσ
  have hc : 0 < ε ^ 2 * R₀ / 9 := by positivity
  have hL : 0 < boxSide r := by unfold boxSide; positivity
  have hsys := OuterProfile.isRegular_flatSystem (F := F) (ε := ε) hO hp hU o (boxSide r) hc
  set S := O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)
  choose! u q hpiece using hloc
  -- Times and disks.
  let J : Set ℝ := {t | |t - σ| < δ} ∩ Ioi 0
  have hIo : IsOpen {t : ℝ | |t - σ| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hJo : IsOpen J := hIo.inter isOpen_Ioi
  have hJp : ∀ t ∈ J, 0 < t := fun t ht ↦ ht.2
  have hJ {t : ℝ} (hσt : σ ≤ t) (htδ : t - σ < δ) : Icc σ t ⊆ J := fun τ hτ ↦ by
    refine ⟨?_, hσ₀.trans_le hτ.1⟩
    change |τ - σ| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith only [hτ.2, htδ]
  have hsubI {t : ℝ} (hσt : σ ≤ t) (htδ : t - σ < δ) : |t - σ| < δ := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hσt)]
  have hdisk {t : ℝ} (hσt : σ ≤ t) : slowDisk C ε R₀ r' o t ⊆ slowDisk C ε R₀ r' o σ :=
    slowDisk_antitone hC₀ hε hR le_rfl hσ hσt
  have path (y₀ : ℝ × ℝ) (hy₀ : y₀ ∈ slowDisk C ε R₀ r' o σ) : IsFlatPath J (u y₀) (q y₀) := by
    have h := (hpiece y₀ hy₀).solution.path
    exact ⟨fun t ht ↦ h.flat_u t ht.1, fun t ht ↦ h.flat_q t ht.1,
      fun v a ↦ (h.cont_u v a).mono (prod_mono inter_subset_left Subset.rfl),
      fun a ↦ (h.cont_q a).mono (prod_mono inter_subset_left Subset.rfl),
      fun t ht ↦ h.deriv t ht.1⟩
  have hreach {τ : ℝ} (hτ : σ ≤ τ) : 0 ≤ outgoingReach C ε R₀ τ := by
    have := outgoingReach_mono (C := C) hC₀ hε hR le_rfl (hσ.trans hτ)
    rwa [outgoingReach_initial] at this
  have hinner {t : ℝ} (hσt : σ ≤ t) {Y : InwardTraceParameters} (hY : Y.1 ∈ slowDisk C ε R₀ r' o t) :
      flatUnchart o (boxSide r) Y ∈ flatInner := by
    refine unchart_mem_inner hr ?_
    have h₁ : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
    have := hreach hσt
    linarith only [h₁, this, hr']
  -- The glued function.
  let U : Option (Fin 2) → OuterChartPoint → ℝ := fun a z ↦
    if |z.1 - σ| < δ ∧ z.2.1 ∈ slowDisk C ε R₀ r' o σ then
      u z.2.1 z.1 a (flatUnchart o (boxSide r) z.2) else 0
  have hUe {t : ℝ} (hσt : σ ≤ t) (htδ : t - σ < δ) {Y : InwardTraceParameters}
      (hY : Y.1 ∈ slowDisk C ε R₀ r' o t) (a : Option (Fin 2)) :
      U a (t, Y) = u Y.1 t a (flatUnchart o (boxSide r) Y) :=
    ite_eq_left ⟨hsubI hσt htδ, hdisk hσt hY⟩
  have hper (a : Option (Fin 2)) : OuterChartPeriodic (U a) := by
    constructor
    · intro t y b α
      by_cases h : |t - σ| < δ ∧ y ∈ slowDisk C ε R₀ r' o σ
      · have e₁ : U a (t, (y, (α + 2 * Real.pi, b))) = _ := ite_eq_left h
        have e₂ : U a (t, (y, (α, b))) = _ := ite_eq_left h
        have e₃ := (unchart_angle (o := o) (y, (α, b)) (boxSide r)).1
        refine e₁.trans (Eq.trans ?_ e₂.symm)
        change u y t a (flatUnchart o (boxSide r) (y, (α + 2 * Real.pi, b))) = _
        rw [e₃]
        exact ((hpiece y h.2).solution.flat_u t h.1 a).periodic _ _
      · exact (ite_eq_right h : U a (t, (y, (α + 2 * Real.pi, b))) = 0).trans
          (ite_eq_right h : U a (t, (y, (α, b))) = 0).symm
    · intro t y b α
      by_cases h : |t - σ| < δ ∧ y ∈ slowDisk C ε R₀ r' o σ
      · have e₁ : U a (t, (y, (b, α + 2 * Real.pi))) = _ := ite_eq_left h
        have e₂ : U a (t, (y, (b, α))) = _ := ite_eq_left h
        have e₃ := (unchart_angle (o := o) (y, (b, α)) (boxSide r)).2
        refine e₁.trans (Eq.trans ?_ e₂.symm)
        change u y t a (flatUnchart o (boxSide r) (y, (b, α + 2 * Real.pi))) = _
        rw [e₃]
        exact ((hpiece y h.2).solution.flat_u t h.1 a).periodic _ _
      · exact (ite_eq_right h : U a (t, (y, (b, α + 2 * Real.pi))) = 0).trans
          (ite_eq_right h : U a (t, (y, (b, α))) = 0).symm
  -- Nearby centers give the same values.
  have hnear {t₁ : ℝ} (h₁ : σ < t₁) (h₁δ : t₁ - σ < δ) (h₁e : t₁ < e)
      {Y₁ : InwardTraceParameters} (hY₁ : Y₁.1 ∈ slowDisk C ε R₀ r' o t₁) :
      ∀ᶠ z : OuterChartPoint in 𝓝 (t₁, Y₁), ∀ a,
        U a z = flatPush o (boxSide r) (fun t ↦ u Y₁.1 t a) z := by
    set ρ₁ := ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o Y₁.1
    set g₁ := ChartSystem.chartRadius C ε R₀ r' t₁ - bootRadius o Y₁.1
    have hY₁σ := hdisk h₁.le hY₁
    have hρ₁ : 0 < ρ₁ := sub_pos.mpr hY₁σ
    have hg₁ : 0 < g₁ := sub_pos.mpr hY₁
    set θ := min (ρ₁ / 64) (g₁ / 4)
    have hθ : 0 < θ := by positivity
    have hθρ : θ ≤ ρ₁ / 64 := min_le_left _ _
    have hθg : θ ≤ g₁ / 4 := min_le_right _ _
    -- The neighborhood.
    have c₀ : Tendsto (fun z : OuterChartPoint ↦ z.1) (𝓝 (t₁, Y₁)) (𝓝 t₁) := continuous_fst.continuousAt
    have c₁ : Tendsto (fun z : OuterChartPoint ↦ √(planarNormSq (z.2.1 - Y₁.1))) (𝓝 (t₁, Y₁)) (𝓝 0) := by
      have hc : Continuous fun z : OuterChartPoint ↦ √(planarNormSq (z.2.1 - Y₁.1)) := by
        unfold planarNormSq
        fun_prop
      have := hc.tendsto (t₁, Y₁)
      simpa [planarNormSq] using this
    have c₂ : Tendsto (fun z : OuterChartPoint ↦ ChartSystem.chartRadius C ε R₀ r' z.1 -
        bootRadius o z.2.1) (𝓝 (t₁, Y₁)) (𝓝 g₁) := by
      have k₁ : ContinuousAt (outgoingReach C ε R₀) t₁ :=
        (hasDerivAt_outgoingReach hε hR (hσ₀.trans h₁)).continuousAt
      have k₂ : Continuous fun z : OuterChartPoint ↦ bootRadius o z.2.1 :=
        (continuous_bootRadius o).comp (by fun_prop)
      exact ((tendsto_const_nhds (x := r')).sub (k₁.tendsto.comp c₀)).sub k₂.continuousAt
    filter_upwards [c₀.eventually_const_lt h₁, c₀.eventually_lt_const h₁e,
      (c₀.sub_const σ).eventually_lt_const h₁δ, c₁.eventually_lt_const (by positivity : 0 < ρ₁ / 32),
      c₂.eventually_const_lt (by linarith only [hg₁] : g₁ / 2 < g₁)] with z n₁ n₂ n₃ n₄ n₅ a
    obtain ⟨t, Y⟩ := z
    simp only at n₁ n₂ n₃ n₄ n₅
    have hY : Y.1 ∈ slowDisk C ε R₀ r' o t := sub_pos.mp (lt_trans (by positivity) n₅)
    have hYσ := hdisk n₁.le hY
    rw [hUe n₁.le n₃ hY]
    change u Y.1 t a _ = u Y₁.1 t a (flatUnchart o (boxSide r) Y)
    have hin := hinner n₁.le hY
    have hch : flatChart o (boxSide r) (flatUnchart o (boxSide r) Y) = Y := flatChart_unchart hL.ne' hin
    -- The radii of the disks.
    set ρ := ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o Y.1
    have l₁ := bootRadius_le_add o Y.1 Y₁.1
    have hsymm : √(planarNormSq (Y₁.1 - Y.1)) = √(planarNormSq (Y.1 - Y₁.1)) := by
      congr 1
      unfold planarNormSq
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have l₂ := bootRadius_le_add o Y₁.1 Y.1
    rw [hsymm] at l₂
    have m₁ : ρ₁ - ρ₁ / 32 ≤ ρ := by linarith only [l₁, n₄]
    have m₂ : ρ ≤ ρ₁ + ρ₁ / 32 := by linarith only [l₂, n₄]
    have hgapt : outgoingReach C ε R₀ t - outgoingReach C ε R₀ σ < ρ := by
      have : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
      change _ < r' - outgoingReach C ε R₀ σ - bootRadius o Y.1
      linarith only [this]
    have hbase {τ : ℝ} (hτ : τ ∈ Icc σ t) {x : FlatPoint}
        (h : √(planarNormSq ((flatChart o (boxSide r) x).1 - Y.1)) <
          3 / 4 * (outgoingReach C ε R₀ t - outgoingReach C ε R₀ τ) + 2 * θ) :
        planarNormSq ((flatChart o (boxSide r) x).1 - Y.1) ≤ (7 / 8 * ρ) ^ 2 ∧
          planarNormSq ((flatChart o (boxSide r) x).1 - Y₁.1) ≤ (7 / 8 * ρ₁) ^ 2 := by
      have k₁ := outgoingReach_mono (C := C) hC₀ hε hR hσ hτ.1
      have k₂ : √(planarNormSq ((flatChart o (boxSide r) x).1 - Y.1)) ≤ 3 / 4 * ρ + 2 * θ := by
        linarith only [h, k₁, hgapt]
      have hρ₀ : 0 ≤ ρ := by linarith only [m₁, hρ₁]
      constructor
      · refine (Real.sqrt_le_left (by positivity)).mp (k₂.trans ?_)
        linarith only [hθρ, m₁, hρ₁]
      · refine (Real.sqrt_le_left (by positivity)).mp ?_
        have k₃ : √(planarNormSq ((flatChart o (boxSide r) x).1 - Y₁.1)) ≤
            √(planarNormSq ((flatChart o (boxSide r) x).1 - Y.1)) + √(planarNormSq (Y.1 - Y₁.1)) := by
          set α := (flatChart o (boxSide r) x).1 - Y.1
          set γ := Y.1 - Y₁.1
          have e : (flatChart o (boxSide r) x).1 - Y₁.1 = α + γ := by simp [α, γ]
          rw [e]
          have ha := planarNormSq_nonneg' α
          have hb := planarNormSq_nonneg' γ
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have s₁ := Real.sq_sqrt ha
          have s₂ := Real.sq_sqrt hb
          have s₃ : α.1 * γ.1 + α.2 * γ.2 ≤ √(planarNormSq α) * √(planarNormSq γ) := by
            refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (Real.sqrt_mul ha _)
            unfold planarNormSq
            nlinarith only [sq_nonneg (α.1 * γ.2 - α.2 * γ.1)]
          have s₄ : planarNormSq (α + γ) =
              planarNormSq α + 2 * (α.1 * γ.1 + α.2 * γ.2) + planarNormSq γ := by
            unfold planarNormSq
            simp only [Prod.fst_add, Prod.snd_add]
            ring
          rw [s₄]
          linarith only [s₁, s₂, s₃]
        linarith only [k₂, k₃, hθρ, m₂, n₄, hρ₁]
    refine eq_over_point (r' := r') (σ := σ) (t := t) (y := Y.1) (θ := θ) hO hp hU hC hCκ hε hR hr
      hreg hc hr' hσ n₁.le n₂.le hθ ?_ hJo (hJ n₁.le n₃) hJp (path Y.1 hYσ) (path Y₁.1 hY₁σ)
      (fun τ hτ x hx h ↦ ?_) (fun x hx h a ↦ ?_) hin (by rw [hch]) a
    · linarith only [hθg, n₅]
    · have hτδ : |τ - σ| < δ := hsubI hτ.1 (by linarith only [hτ.2, n₃])
      exact ⟨((hpiece Y₁.1 hY₁σ).bounds x hx (hbase hτ h).2 τ hτδ).2, fun a ↦
        ⟨(hpiece Y.1 hYσ).solution.eq τ hτδ a x, (hpiece Y₁.1 hY₁σ).solution.eq τ hτδ a x⟩⟩
    · have hb := hbase (left_mem_Icc.mpr n₁.le) h
      rw [(hpiece Y.1 hYσ).data x hx hb.1 a, (hpiece Y₁.1 hY₁σ).data x hx hb.2 a]
  have hself {t : ℝ} (hσt : σ ≤ t) (htδ : t - σ < δ) {Y : InwardTraceParameters}
      (hY : Y.1 ∈ slowDisk C ε R₀ r' o t) :
      |u Y.1 t none (flatUnchart o (boxSide r) Y)| ≤ 1 / 3 ∧
        49 / 100 * t ≤ flatSubst (S.mass none) t (u Y.1 t) (flatUnchart o (boxSide r) Y) := by
    have hin := hinner hσt hY
    refine (hpiece Y.1 (hdisk hσt hY)).bounds _ hin ?_ t (hsubI hσt htδ)
    rw [flatChart_unchart hL.ne' hin, sub_self]
    have e : planarNormSq (0 : ℝ × ℝ) = 0 := by simp [planarNormSq]
    rw [e]
    exact sq_nonneg _
  refine ⟨U, hper, fun t h₁ h₁δ h₁e Y hY ↦ ?_, fun s hold t h₁ h₁δ h₁e hts Y hY a ↦ ?_⟩
  · have hev := hnear h₁ h₁δ h₁e hY
    have hYσ := hdisk h₁.le hY
    have hin := hinner h₁.le hY
    have htI := hsubI h₁.le h₁δ
    obtain ⟨b₁, b₂⟩ := hself h₁.le h₁δ hY
    have hsolY := (hpiece Y.1 hYσ).solution
    refine ⟨fun a ↦ (hsolY.contDiffAt_push (o := o) (L := boxSide r) hsys hIo a htI Y).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ hz a), ?_, ?_⟩
    · rw [hUe h₁.le h₁δ hY]
      exact b₁
    · refine OuterProfile.solves_singleton_congr (hev.mono fun z hz ↦ hz none)
        (fun v ↦ hev.mono fun z hz ↦ hz (some v)) ?_
      refine hsolY.solves_push hO hp hU hc hL.ne' hIo htI hin ?_ b₁ ?_
      · exact hreg.speed t ⟨hσ.trans h₁.le, h₁e.le⟩ Y
          (slowDisk_antitone hC₀ hε hR hr' (hσ.trans h₁.le) le_rfl hY)
      · refine lt_of_lt_of_le ?_ b₂
        linarith only [hs₀, hσ, h₁]
  · -- Agreement with the given solution.
    have hYσ := hdisk h₁.le hY
    have hin := hinner h₁.le hY
    have hch : flatChart o (boxSide r) (flatUnchart o (boxSide r) Y) = Y := flatChart_unchart hL.ne' hin
    rw [hUe h₁.le h₁δ hY]
    set ρ := ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o Y.1
    set g := ChartSystem.chartRadius C ε R₀ r' t - bootRadius o Y.1
    have hρ : 0 < ρ := sub_pos.mpr hYσ
    have hg : 0 < g := sub_pos.mpr hY
    set θ := min (ρ / 64) (g / 4)
    have hθ : 0 < θ := by positivity
    have hθρ : θ ≤ ρ / 64 := min_le_left _ _
    have hθg : θ ≤ g / 4 := min_le_right _ _
    have hgapt : outgoingReach C ε R₀ t - outgoingReach C ε R₀ σ < ρ := by
      have : bootRadius o Y.1 < r' - outgoingReach C ε R₀ t := hY
      change _ < r' - outgoingReach C ε R₀ σ - bootRadius o Y.1
      linarith only [this]
    have hbase {τ : ℝ} (hτ : τ ∈ Icc σ t) {x : FlatPoint}
        (h : √(planarNormSq ((flatChart o (boxSide r) x).1 - Y.1)) <
          3 / 4 * (outgoingReach C ε R₀ t - outgoingReach C ε R₀ τ) + 2 * θ) :
        planarNormSq ((flatChart o (boxSide r) x).1 - Y.1) ≤ (7 / 8 * ρ) ^ 2 ∧
          (flatChart o (boxSide r) x).1 ∈ slowDisk C ε R₀ r' o τ := by
      have k₁ := outgoingReach_mono (C := C) hC₀ hε hR hσ hτ.1
      have k₄ := outgoingReach_mono (C := C) hC₀ hε hR (hσ.trans hτ.1) hτ.2
      constructor
      · refine (Real.sqrt_le_left (by positivity)).mp ?_
        linarith only [h, k₁, hgapt, hθρ, hρ]
      · have k₂ := bootRadius_le_add o (flatChart o (boxSide r) x).1 Y.1
        have k₃ : g = r' - outgoingReach C ε R₀ t - bootRadius o Y.1 := rfl
        change bootRadius o _ < r' - outgoingReach C ε R₀ τ
        linarith only [h, k₂, k₃, k₄, hθg, hg]
    have hmain := eq_over_point (r' := r') (σ := σ) (t := t) (y := Y.1) (θ := θ) hO hp hU hC hCκ hε
      hR hr hreg hc hr' hσ h₁.le h₁e.le hθ (by linarith only [hθg, hg]) hJo (hJ h₁.le h₁δ) hJp
      (isFlatPath_chart (o := o) (L := boxSide r) hw hwp hpw hpp J) (path Y.1 hYσ)
      (fun τ hτ x hx h ↦ ?_) (fun x hx h a ↦ ?_) hin (by rw [hch]) a
    · rw [← hmain]
      change (a.elim w p) (t, flatChart o (boxSide r) (flatUnchart o (boxSide r) Y)) = _
      rw [hch]
    · have hτδ : |τ - σ| < δ := hsubI hτ.1 (by linarith only [hτ.2, h₁δ])
      obtain ⟨k₁, k₂⟩ := hbase hτ h
      have hτe : τ < e := hτ.2.trans_lt h₁e
      obtain ⟨m₁, m₂, m₃⟩ := hold τ hτ.1 (hτ.2.trans_lt hts) hτe (flatChart o (boxSide r) x) k₂
      refine ⟨((hpiece Y.1 hYσ).bounds x hx k₁ τ hτδ).2, fun a ↦
        ⟨chartPath_defect hU hc hL.ne' hO.d hw hwp hpw hpp hx m₁ ?_ m₂ ?_ a,
          (hpiece Y.1 hYσ).solution.eq τ hτδ a x⟩⟩
      · exact hreg.speed τ ⟨hσ.trans hτ.1, hτe.le⟩ _
          (slowDisk_antitone hC₀ hε hR hr' (hσ.trans hτ.1) le_rfl k₂)
      · refine le_trans ?_ m₃
        linarith only [hs₀, hσ, hτ.1]
    · exact ((hpiece Y.1 hYσ).data x hx (hbase (left_mem_Icc.mpr h₁.le) h).1 a).symm

end NLW

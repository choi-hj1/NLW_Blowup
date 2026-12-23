module

public import NLW.Acoustic.OuterFlatCauchyMain

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Jets of functions which agree over the shrinking disks

Section 4.4: smooth functions which agree over the shrinking disks between two times have the same
derivatives there, also at the two end times. So the bounds (4.24) and (4.23), for a fixed velocity
difference, depend on the gradient differences only through their values over the disks.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {C ε R₀ r s t : ℝ} {o : ℝ × ℝ}

theorem isOpen_chartRegion (hε : 0 < ε) (hR : 0 < R₀) : IsOpen (outerChartRegion C ε R₀ r o s) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨h₁, h₂⟩
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have k₁ : ContinuousAt (outgoingReach C ε R₀) z.1 :=
    (hasDerivAt_outgoingReach hε hR (hs₀.trans h₁.1)).continuousAt
  have k₃ : ContinuousAt (fun z : OuterChartPoint ↦ outgoingReach C ε R₀ z.1) z :=
    k₁.comp (f := fun z : OuterChartPoint ↦ z.1) continuousAt_fst
  have k₄ : Continuous fun z : OuterChartPoint ↦ bootRadius o z.2.1 :=
    (continuous_bootRadius o).comp (by fun_prop)
  have h₃ : 0 < r - outgoingReach C ε R₀ z.1 - bootRadius o z.2.1 := by
    have : bootRadius o z.2.1 < r - outgoingReach C ε R₀ z.1 := h₂
    linarith only [this]
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show z ∈ Prod.fst ⁻¹' Ioo (ε ^ 2 * R₀) s from h₁),
    ((k₃.const_sub r).sub k₄.continuousAt).eventually_const_lt h₃] with x hx hx'
  refine ⟨hx, ?_⟩
  change bootRadius o x.2.1 < r - outgoingReach C ε R₀ x.1
  linarith only [hx']

/-- The points of the closed slab are limits of points of the open region. -/
theorem mem_closure_chartRegion (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ < s)
    (ht : t ∈ Icc (ε ^ 2 * R₀) s) {Y : InwardTraceParameters} (hY : Y.1 ∈ slowDisk C ε R₀ r o t) :
    ((t, Y) : OuterChartPoint) ∈ closure (outerChartRegion C ε R₀ r o s) := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have hY' : bootRadius o Y.1 < r - outgoingReach C ε R₀ t := hY
  have hcont : Continuous fun τ : ℝ ↦ ((τ, Y) : OuterChartPoint) := by fun_prop
  rcases ht.1.eq_or_lt with h | h
  · -- The initial time.
    have hc : ContinuousAt (fun τ ↦ r - outgoingReach C ε R₀ τ) t :=
      (hasDerivAt_outgoingReach hε hR (hs₀.trans_le ht.1)).continuousAt.const_sub r
    refine mem_closure_of_tendsto ((hcont.tendsto t).mono_left nhdsWithin_le_nhds : Tendsto _
      (𝓝[>] t) _) ?_
    filter_upwards [(hc.eventually_const_lt hY').filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (h ▸ hs : t < s)] with τ h₁ h₂
    exact ⟨⟨ht.1.trans_lt h₂.1, h₂.2⟩, h₁⟩
  · -- Later times are limits from below.
    refine mem_closure_of_tendsto ((hcont.tendsto t).mono_left nhdsWithin_le_nhds : Tendsto _
      (𝓝[<] t) _) ?_
    filter_upwards [Ioo_mem_nhdsLT h] with τ h₁
    exact ⟨⟨h₁.1, h₁.2.trans_le ht.2⟩, slowDisk_antitone hC hε hR le_rfl h₁.1.le h₁.2.le hY⟩

/-- Words of two smooth functions which agree on an open set agree on its closure. -/
theorem outerChartWord_eq_closure {α : Type*} {δ : α → OuterChartPoint} {f g : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {R : Set OuterChartPoint} (hR : IsOpen R)
    (h : EqOn f g R) (u : List α) : EqOn (outerChartWord δ u f) (outerChartWord δ u g) (closure R) :=
  (outerChartWord_congr_of_isOpen hR h u).closure (contDiff_outerChartWord hf u).continuous
    (contDiff_outerChartWord hg u).continuous

/-- Scaled derivatives of smooth functions which agree over the shrinking disks. -/
theorem outerChartJet_eq_of_region (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ < s)
    {f g : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn f g (outerChartRegion C ε R₀ r o s)) (ht : t ∈ Icc (ε ^ 2 * R₀) s) {x : BootPlane}
    (hx : x ∈ bootSlabDisk C ε R₀ r o t) (z : Multiset ChartMixed) :
    outerChartJet ε f z t x = outerChartJet ε g z t x := by
  have hxd : (outerChartSection x).1 ∈ slowDisk C ε R₀ r o t := by
    rw [bootSlabDisk_eq] at hx
    exact mem_chartDisk.mp hx
  exact outerChartWord_eq_closure hf hg (isOpen_chartRegion hε hR) h z.toList
    (mem_closure_chartRegion hC hε hR hs ht hxd)

variable {O : OuterProfile} {F : OuterFrame} {J j : ℕ} {w : OuterChartPoint → ℝ}
  {p p' : Fin 2 → OuterChartPoint → ℝ}

/-- The initial bounds depend on `p` only through its values over the disks. -/
theorem IsInitialPointwise_congr (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ < s)
    (hp : ∀ v, ContDiff ℝ ∞ (p v)) (hp' : ∀ v, ContDiff ℝ ∞ (p' v))
    (h : ∀ z ∈ outerChartRegion C ε R₀ r o s, ∀ v, p v z = p' v z) {c₀ c₁ : ℝ}
    (hb : (O.jetSystem F ε J w p).IsInitialPointwise ε C R₀ r o j c₀ c₁) :
    (O.jetSystem F ε J w p').IsInitialPointwise ε C R₀ r o j c₀ c₁ := by
  intro z hz x hx
  have e (v : Fin 2) : (O.jetSystem F ε J w p').p v z (ε ^ 2 * R₀) x =
      (O.jetSystem F ε J w p).p v z (ε ^ 2 * R₀) x :=
    (outerChartJet_eq_of_region hC hε hR hs (hp v) (hp' v) (fun q hq ↦ h q hq v)
      ⟨le_rfl, hs.le⟩ hx z).symm
  obtain ⟨h₁, h₂⟩ := hb z hz x hx
  simp only [e]
  exact ⟨h₁, h₂⟩

/-- The bounds (4.23) depend on `p` only through its values over the disks. -/
theorem IsOutControl_congr (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ < s)
    (hp : ∀ v, ContDiff ℝ ∞ (p v)) (hp' : ∀ v, ContDiff ℝ ∞ (p' v))
    (h : ∀ z ∈ outerChartRegion C ε R₀ r o s, ∀ v, p v z = p' v z) (ht : t ∈ Icc (ε ^ 2 * R₀) s)
    {Q : ℝ} (hb : (O.jetSystem F ε J w p).IsOutControl Q ε C R₀ r o j t) :
    (O.jetSystem F ε J w p').IsOutControl Q ε C R₀ r o j t := by
  have e (v : Fin 2) (z : Multiset ChartMixed) {x : BootPlane}
      (hx : x ∈ bootSlabDisk C ε R₀ r o t) :
      (O.jetSystem F ε J w p').p v z t x = (O.jetSystem F ε J w p).p v z t x :=
    (outerChartJet_eq_of_region hC hε hR hs (hp v) (hp' v) (fun q hq ↦ h q hq v) ht hx z).symm
  constructor
  · intro y z hz
    obtain ⟨h₁, h₂⟩ := hb.1 y z hz
    refine ⟨h₁, fun v ↦ ?_⟩
    have hn : chartSize o (ChartSystem.chartRadius C ε R₀ r t) t ((O.jetSystem F ε J w p').p v) y z =
        chartSize o (ChartSystem.chartRadius C ε R₀ r t) t ((O.jetSystem F ε J w p).p v) y z := by
      unfold chartSize chartNorm
      congr 1
      have hm : MeasurableSet (chartDisk o (ChartSystem.chartRadius C ε R₀ r t)) := by
        have hm' := (isChartSet_slab C ε R₀ r o t).1
        rwa [bootSlabDisk_eq] at hm'
      refine setIntegral_congr_fun hm fun x hx ↦ ?_
      have hx' : x ∈ bootSlabDisk C ε R₀ r o t := by rwa [bootSlabDisk_eq]
      change bootWeight y x * (O.jetSystem F ε J w p').p v z t x ^ 2 = _
      rw [e v z hx']
    rw [hn]
    exact h₂ v
  · intro x hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb.2 x hx
    refine ⟨h₁, fun z hz hz' ↦ ⟨(h₂ z hz hz').1, fun v ↦ ?_⟩,
      fun z hz hz' ↦ ⟨(h₃ z hz hz').1, fun v ↦ ?_⟩, h₄⟩
    · rw [e v z hx]
      exact (h₂ z hz hz').2 v
    · rw [e v z hx]
      exact (h₃ z hz hz').2 v

end NLW

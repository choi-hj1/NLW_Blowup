module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import NLW.Oscillator.GapPlateau
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Joint smoothness of periodic extensions

An endpoint identity on a joint neighborhood gives a fixed translated branch near
each point of the periodic extension. The branch determines the joint derivatives
and the parameter derivatives exactly.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Topology

variable {E V : Type*} {T : ℝ}

/-- Extend in time using the values on `[0, T)`, with the parameter held fixed. -/
noncomputable def jointPeriodicExtension (hT : 0 < T) (F : ℝ × E → V) (z : ℝ × E) : V :=
  periodicExtension hT (fun t => F (t, z.2)) z.1

/-- For each fixed parameter the joint extension has period `T` in time. -/
theorem periodic_jointPeriodicExtension (hT : 0 < T) (F : ℝ × E → V) (k : E) :
    Function.Periodic (fun t => jointPeriodicExtension hT F (t, k)) T :=
  periodic_periodicExtension hT (fun t => F (t, k))

/-- The joint extension recovers the given function on the half-open fundamental strip. -/
theorem eqOn_jointPeriodicExtension_Ico (hT : 0 < T) (F : ℝ × E → V) :
    EqOn (jointPeriodicExtension hT F) F (Ico 0 T ×ˢ (univ : Set E)) := by
  intro z hz
  exact eqOn_periodicExtension_Ico hT (fun t => F (t, z.2)) hz.1

section Germ

variable [TopologicalSpace E] {F : ℝ × E → V} {k₀ : E}

/-- Joint matching at the seam gives local agreement on the whole closed fundamental strip
at the chosen parameter, including both endpoints. -/
theorem jointPeriodicExtension_eventuallyEq (hT : 0 < T)
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    jointPeriodicExtension hT F =ᶠ[𝓝 (t, k₀)] F := by
  have hIco := eqOn_jointPeriodicExtension_Ico hT F
  have hzero : jointPeriodicExtension hT F =ᶠ[𝓝 ((0 : ℝ), k₀)] F := by
    have hnear : ∀ᶠ z : ℝ × E in 𝓝 ((0 : ℝ), k₀), z.1 ∈ Ioo (-T) T :=
      continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hT, hT⟩)
    filter_upwards [hnear, hseam] with z hz hmatch
    by_cases hz0 : 0 ≤ z.1
    · exact hIco ⟨⟨hz0, hz.2⟩, mem_univ _⟩
    · have hshift : z.1 + T ∈ Ico 0 T :=
        ⟨(neg_lt_iff_pos_add.mp hz.1).le, add_lt_of_neg_left _ (lt_of_not_ge hz0)⟩
      exact ((periodic_jointPeriodicExtension hT F z.2) z.1).symm.trans
        ((hIco (show (z.1 + T, z.2) ∈ Ico 0 T ×ˢ univ from
          ⟨hshift, mem_univ _⟩)).trans hmatch)
  rcases eq_or_lt_of_le ht.1 with heq | hpos
  · rw [← heq]
    exact hzero
  rcases eq_or_lt_of_le ht.2 with heq | hlt
  · subst t
    have hshift : Tendsto (fun z : ℝ × E => (z.1 - T, z.2)) (𝓝 (T, k₀))
        (𝓝 ((0 : ℝ), k₀)) := by
      have hcont : Continuous (fun z : ℝ × E => (z.1 - T, z.2)) :=
        (continuous_fst.sub continuous_const).prodMk continuous_snd
      simpa only [sub_self] using (hcont.continuousAt (x := (T, k₀))).tendsto
    filter_upwards [hzero.comp_tendsto hshift, hseam.comp_tendsto hshift] with z hz hmatch
    change jointPeriodicExtension hT F (z.1 - T, z.2) = F (z.1 - T, z.2) at hz
    change F (z.1 - T + T, z.2) = F (z.1 - T, z.2) at hmatch
    rw [sub_add_cancel] at hmatch
    exact ((periodic_jointPeriodicExtension hT F z.2).sub_eq z.1).symm.trans
      (hz.trans hmatch.symm)
  · have hnear : ∀ᶠ z : ℝ × E in 𝓝 (t, k₀), z.1 ∈ Ioo 0 T :=
      continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩)
    filter_upwards [hnear] with z hz
    exact hIco ⟨⟨hz.1.le, hz.2⟩, mem_univ _⟩

/-- Any period translate that puts the center in the closed fundamental interval gives
a single branch valid on a joint neighborhood of the center. -/
theorem jointPeriodicExtension_eventuallyEq_translate (hT : 0 < T)
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F)
    {t : ℝ} {m : ℤ} (ht : t - m • T ∈ Icc 0 T) :
    jointPeriodicExtension hT F =ᶠ[𝓝 (t, k₀)] fun z => F (z.1 - m • T, z.2) := by
  have hcont : Continuous (fun z : ℝ × E => (z.1 - m • T, z.2)) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  filter_upwards [(jointPeriodicExtension_eventuallyEq hT hseam ht).comp_tendsto
    (hcont.continuousAt (x := (t, k₀))).tendsto] with z hz
  exact ((periodic_jointPeriodicExtension hT F z.2).sub_zsmul_eq m (x := z.1)).symm.trans hz

private theorem sub_toIcoDiv_mem_Icc (hT : 0 < T) (t : ℝ) :
    t - toIcoDiv hT 0 t • T ∈ Icc 0 T := by
  rw [self_sub_toIcoDiv_zsmul]
  exact Ico_subset_Icc_self (toIcoMod_mem_Ico' hT t)

/-- At every time the joint extension agrees locally with a fixed period translate
of the original function, centered in the fundamental interval. -/
theorem exists_jointPeriodicExtension_eventuallyEq_translate (hT : 0 < T)
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F) (t : ℝ) :
    ∃ m : ℤ, t - m • T ∈ Icc 0 T ∧
      jointPeriodicExtension hT F =ᶠ[𝓝 (t, k₀)] fun z => F (z.1 - m • T, z.2) :=
  ⟨toIcoDiv hT 0 t, sub_toIcoDiv_mem_Icc hT t,
    jointPeriodicExtension_eventuallyEq_translate hT hseam (sub_toIcoDiv_mem_Icc hT t)⟩

end Germ

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × E → V} {k₀ : E}

/-- Regularity at the fundamental interval and joint seam matching give the same order
of joint regularity at every time at the chosen parameter. -/
theorem contDiffAt_jointPeriodicExtension {n : WithTop ℕ∞} (hT : 0 < T)
    (hF : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n F (t, k₀))
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F) (t : ℝ) :
    ContDiffAt ℝ n (jointPeriodicExtension hT F) (t, k₀) := by
  obtain ⟨m, hm, hlocal⟩ := exists_jointPeriodicExtension_eventuallyEq_translate hT hseam t
  have hshift : ContDiff ℝ n (fun z : ℝ × E => (z.1 - m • T, z.2)) :=
    (ContDiff.sub contDiff_fst contDiff_const).prodMk contDiff_snd
  exact ((hF _ hm).comp (t, k₀) hshift.contDiffAt).congr_of_eventuallyEq hlocal

/-- Every joint Fréchet derivative agrees locally with that of the fixed translated branch. -/
theorem iteratedFDeriv_jointPeriodicExtension_eventuallyEq_translate (hT : 0 < T)
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F)
    {t : ℝ} {m : ℤ} (ht : t - m • T ∈ Icc 0 T) (j : ℕ) :
    iteratedFDeriv ℝ j (jointPeriodicExtension hT F) =ᶠ[𝓝 (t, k₀)]
      iteratedFDeriv ℝ j (fun z => F (z.1 - m • T, z.2)) :=
  (jointPeriodicExtension_eventuallyEq_translate hT hseam ht).iteratedFDeriv ℝ j

/-- On one joint neighborhood, all derivatives in the parameter agree exactly with
those at the translated time of the original function. -/
theorem eventually_parameter_jets_jointPeriodicExtension_eq_translate (hT : 0 < T)
    (hseam : (fun z => F (z.1 + T, z.2)) =ᶠ[𝓝 ((0 : ℝ), k₀)] F)
    {t : ℝ} {m : ℤ} (ht : t - m • T ∈ Icc 0 T) :
    ∀ᶠ z in 𝓝 (t, k₀), ∀ j : ℕ,
      iteratedFDeriv ℝ j (fun k => jointPeriodicExtension hT F (z.1, k)) z.2 =
        iteratedFDeriv ℝ j (fun k => F (z.1 - m • T, k)) z.2 := by
  filter_upwards [eventually_eventuallyEq_nhds.2
    (jointPeriodicExtension_eventuallyEq_translate hT hseam ht)] with z hz
  have hcont : Continuous (fun k : E => (z.1, k)) := continuous_const.prodMk continuous_id
  intro j
  exact ((hz.comp_tendsto (hcont.continuousAt (x := z.2)).tendsto).iteratedFDeriv ℝ j).eq_of_nhds

end NLW

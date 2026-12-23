module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Asymptotics.Defs
import NLW.Scalar.RayOrientation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gluing orientation and signed-time estimates along a ray

The cutoff combines two regional paths with weights in `[0, 1]`. Its derivative
multiplies only the overlap defect. The two plateau conditions allow arbitrary
extensions of either regional path outside its chart.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics

namespace NLW

/-- Interpolate from the first regional path to the second using the cutoff. -/
@[expose] def rayGlue (χ f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + χ t * (g t - f t)

/-- The two coefficients of the interpolated path are the complementary cutoff weights. -/
theorem rayGlue_eq_weighted (χ f g : ℝ → ℝ) (t : ℝ) :
    rayGlue χ f g t = (1 - χ t) * f t + χ t * g t := by
  unfold rayGlue
  ring

/-- On the zero plateau the interpolated path equals the first branch. -/
theorem rayGlue_eq_left {χ f g : ℝ → ℝ} {t : ℝ} (h : χ t = 0) :
    rayGlue χ f g t = f t := by simp only [rayGlue, h, zero_mul, add_zero]

/-- On the unit plateau the interpolated path equals the second branch. -/
theorem rayGlue_eq_right {χ f g : ℝ → ℝ} {t : ℝ} (h : χ t = 1) :
    rayGlue χ f g t = g t := by simp only [rayGlue, h, one_mul, add_sub_cancel]

/-- Absolute continuity on a compact interval follows from absolute continuity on closed
neighborhood intervals covering it. -/
theorem ray_ac_on_interval_of_local {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, ∃ l r, Icc l r ∈ 𝓝 t ∧ AbsolutelyContinuousOnInterval f l r) :
    AbsolutelyContinuousOnInterval f a b := by
  have integrate {x : ℝ} (hx : x ∈ Icc a b) :
      IntervalIntegrable (deriv f) volume a x ∧ (∫ t in a..x, deriv f t) = f x - f a := by
    let U (i : {p : ℝ × ℝ // AbsolutelyContinuousOnInterval f p.1 p.2}) :
        Set (Icc a x) := Subtype.val ⁻¹' interior (Icc i.1.1 i.1.2)
    have hcover : univ ⊆ ⋃ i, U i := by
      intro t _
      obtain ⟨l, r, hn, hac⟩ := hloc t ⟨t.property.1, t.property.2.trans hx.2⟩
      exact mem_iUnion.2 ⟨⟨(l, r), hac⟩, mem_interior_iff_mem_nhds.2 hn⟩
    obtain ⟨s, hs₀, hmono, ⟨m, hm⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_Icc hx.1
        (fun _ ↦ isOpen_interior.preimage continuous_subtypeVal) hcover
    have hpiece (n : ℕ) : AbsolutelyContinuousOnInterval f (s n) (s (n + 1)) := by
      obtain ⟨i, hi⟩ := hsub n
      apply i.property.mono
      rw [uIcc_of_le (show (s n : ℝ) ≤ s (n + 1) from hmono (Nat.le_succ n))]
      intro t ht
      have ht' : t ∈ Icc a x := ⟨(s n).property.1.trans ht.1, ht.2.trans (s (n + 1)).property.2⟩
      exact Icc_subset_uIcc (interior_subset (hi (show (⟨t, ht'⟩ : Icc a x) ∈ _ from ht)))
    have hsum (n : ℕ) :
        IntervalIntegrable (deriv f) volume a (s n) ∧
          (∫ t in a..(s n : ℝ), deriv f t) = f (s n) - f a := by
      induction n with
      | zero => simp only [hs₀, IntervalIntegrable.refl, intervalIntegral.integral_same, sub_self,
          and_self]
      | succ n ih =>
        have hp := (hpiece n).intervalIntegrable_deriv
        refine ⟨ih.1.trans hp, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hp, ih.2,
          (hpiece n).integral_deriv_eq_sub]
        ring
    simpa only [hm m le_rfl] using hsum m
  have hac := (integrate (right_mem_Icc.2 hab)).1.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc (a := a) (b := b))
  apply (hac.fun_add ((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval)).congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  change (∫ v in a..t, deriv f v) + f a = f t
  rw [(integrate ht).2, sub_add_cancel]

private theorem ae_differentiableAt_on_open {D : Set ℝ} {f : ℝ → ℝ} (hD : IsOpen D)
    (hf : ∀ a b, a ≤ b → Icc a b ⊆ D → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t, t ∈ D → DifferentiableAt ℝ f t := by
  have hrat (p : ℚ × ℚ) : ∀ᵐ t : ℝ,
      (p.1 : ℝ) ≤ p.2 → Icc (p.1 : ℝ) p.2 ⊆ D →
        t ∈ Icc (p.1 : ℝ) p.2 → DifferentiableAt ℝ f t := by
    by_cases h : (p.1 : ℝ) ≤ p.2 ∧ Icc (p.1 : ℝ) p.2 ⊆ D
    · filter_upwards [(hf p.1 p.2 h.1 h.2).ae_differentiableAt] with t ht _ _ hm
      exact ht (Icc_subset_uIcc hm)
    · exact Eventually.of_forall fun _ hle hsub ↦ False.elim (h ⟨hle, hsub⟩)
  filter_upwards [ae_all_iff.2 hrat] with t ht htD
  obtain ⟨l, r, _, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hD.mem_nhds htD)
  have hi := mem_interior_iff_mem_nhds.2 hn
  rw [interior_Icc] at hi
  obtain ⟨p, hlp, hpt⟩ := exists_rat_btwn hi.1
  obtain ⟨q, htq, hqr⟩ := exists_rat_btwn hi.2
  exact ht (p, q) (hpt.le.trans htq.le)
    ((Icc_subset_Icc hlp.le hqr.le).trans hsub) ⟨hpt.le, htq.le⟩

section Regions

variable {D U V : Set ℝ} {χ f g : ℝ → ℝ}
variable (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V)
variable (hcover : D ⊆ U ∪ V)
variable (hχ : ∀ a b, a ≤ b → Icc a b ⊆ D → AbsolutelyContinuousOnInterval χ a b)
variable (hf : ∀ a b, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval f a b)
variable (hg : ∀ a b, a ≤ b → Icc a b ⊆ V → AbsolutelyContinuousOnInterval g a b)
variable (hzero : ∀ t ∈ D, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
variable (hone : ∀ t ∈ D, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))

include hD hU hV hcover hχ hf hg hzero hone

/-- A cutoff with plateaus outside the opposite chart glues regional AC paths into
an AC path on every compact interval in the center-free domain. -/
theorem rayGlue_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ D) :
    AbsolutelyContinuousOnInterval (rayGlue χ f g) a b := by
  apply ray_ac_on_interval_of_local hab
  intro t ht
  have htD := hsub ht
  by_cases htU : t ∈ U
  · by_cases htV : t ∈ V
    · obtain ⟨l, r, ht, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds
        ((hD.inter (hU.inter hV)).mem_nhds ⟨htD, htU, htV⟩)
      have hlr := ht.1.trans ht.2
      exact ⟨l, r, hn, (hf l r hlr (fun z hz ↦ (hs hz).2.1)).fun_add
        ((hχ l r hlr (fun z hz ↦ (hs hz).1)).mul
          ((hg l r hlr (fun z hz ↦ (hs hz).2.2)).fun_sub
            (hf l r hlr (fun z hz ↦ (hs hz).2.1))))⟩
    · have hn' : (U ∩ {z | χ z = 0}) ∈ 𝓝 t :=
        inter_mem (hU.mem_nhds htU) (hzero t htD htV)
      obtain ⟨l, r, ht, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hn'
      have hlr := ht.1.trans ht.2
      refine ⟨l, r, hn, (hf l r hlr (fun z hz ↦ (hs hz).1)).congr ?_⟩
      rw [uIcc_of_le hlr]
      exact fun z hz ↦ (rayGlue_eq_left (hs hz).2).symm
  · have htV := (hcover htD).resolve_left htU
    have hn' : (V ∩ {z | χ z = 1}) ∈ 𝓝 t :=
      inter_mem (hV.mem_nhds htV) (hone t htD htU)
    obtain ⟨l, r, ht, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hn'
    have hlr := ht.1.trans ht.2
    refine ⟨l, r, hn, (hg l r hlr (fun z hz ↦ (hs hz).1)).congr ?_⟩
    rw [uIcc_of_le hlr]
    exact fun z hz ↦ (rayGlue_eq_right (hs hz).2).symm

/-- The exact a.e. derivative formula uses only regional differentiability. At a
plateau outside a chart the coefficient of that chart's derivative vanishes. -/
theorem ae_hasDerivAt_rayGlue :
    ∀ᵐ t, t ∈ D → HasDerivAt (rayGlue χ f g)
      ((1 - χ t) * deriv f t + χ t * deriv g t + deriv χ t * (g t - f t)) t := by
  filter_upwards [ae_differentiableAt_on_open hD hχ, ae_differentiableAt_on_open hU hf,
    ae_differentiableAt_on_open hV hg] with t hdχ hdf hdg htD
  by_cases htU : t ∈ U
  · by_cases htV : t ∈ V
    · have H := (hdf htU).hasDerivAt.add
        ((hdχ htD).hasDerivAt.mul ((hdg htV).hasDerivAt.sub (hdf htU).hasDerivAt))
      have hdiff : (1 - χ t) * deriv f t + χ t * deriv g t + deriv χ t * (g t - f t) =
          deriv f t + (deriv χ t * (g t - f t) + χ t * (deriv g t - deriv f t)) := by ring
      rw [hdiff]
      exact H
    · have hz := hzero t htD htV
      have hd : deriv χ t = 0 := by rw [hz.deriv_eq, deriv_const]
      have heq : rayGlue χ f g =ᶠ[𝓝 t] f := hz.mono fun _ hs ↦ rayGlue_eq_left hs
      simpa only [hz.eq_of_nhds, hd, sub_zero, one_mul, zero_mul, add_zero] using
        (hdf htU).hasDerivAt.congr_of_eventuallyEq heq
  · have ho := hone t htD htU
    have hd : deriv χ t = 0 := by rw [ho.deriv_eq, deriv_const]
    have heq : rayGlue χ f g =ᶠ[𝓝 t] g := ho.mono fun _ hs ↦ rayGlue_eq_right hs
    simpa only [ho.eq_of_nhds, hd, sub_self, one_mul, zero_mul, zero_add, add_zero] using
      (hdg ((hcover htD).resolve_left htU)).hasDerivAt.congr_of_eventuallyEq heq

end Regions

/-- At a time where the cutoff derivative is nonzero, both charts are valid and
the cutoff is strictly between its plateau values. -/
theorem rayGlue_cutoff_deriv_support {D U V : Set ℝ} {χ : ℝ → ℝ}
    (hD : IsOpen D) (hrange : ∀ t ∈ D, χ t ∈ Icc 0 1)
    (hzero : ∀ t ∈ D, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
    (hone : ∀ t ∈ D, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))
    {t : ℝ} (ht : t ∈ D) (hd : deriv χ t ≠ 0) :
    t ∈ U ∩ V ∧ χ t ∈ Ioo 0 1 := by
  have hu : t ∈ U := by
    by_contra hu
    exact hd (by rw [(hone t ht hu).deriv_eq, deriv_const])
  have hv : t ∈ V := by
    by_contra hv
    exact hd (by rw [(hzero t ht hv).deriv_eq, deriv_const])
  refine ⟨⟨hu, hv⟩, ⟨lt_of_le_of_ne (hrange t ht).1 ?_, lt_of_le_of_ne (hrange t ht).2 ?_⟩⟩
  · intro heq
    have hmin : IsLocalMin χ t := by
      rw [IsLocalMin, IsMinFilter, ← heq]
      exact (show ∀ᶠ z in 𝓝 t, z ∈ D from hD.mem_nhds ht).mono fun z hz ↦ (hrange z hz).1
    exact hd hmin.deriv_eq_zero
  · intro heq
    have hmax : IsLocalMax χ t := by
      rw [IsLocalMax, IsMaxFilter, heq]
      exact (show ∀ᶠ z in 𝓝 t, z ∈ D from hD.mem_nhds ht).mono fun z hz ↦ (hrange z hz).2
    exact hd hmax.deriv_eq_zero

/-- For each active branch, the glued value is within the overlap defect of its
regional value. This transfers orientation bands and low or high escape thresholds. -/
theorem rayGlue_active_values_close {χ f g : ℝ → ℝ} {t δ : ℝ}
    (hχ : χ t ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (hclose : χ t ≠ 0 → χ t ≠ 1 → |g t - f t| ≤ δ) :
    (χ t ≠ 1 → |f t - rayGlue χ f g t| ≤ δ) ∧
      (χ t ≠ 0 → |g t - rayGlue χ f g t| ≤ δ) := by
  constructor
  · intro h₁
    by_cases h₀ : χ t = 0
    · simpa only [rayGlue_eq_left h₀, sub_self, abs_zero] using hδ
    have hdiff : f t - rayGlue χ f g t = -(χ t * (g t - f t)) := by unfold rayGlue; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_mul_of_nonneg_left (hclose h₀ h₁) hχ.1).trans
      (mul_le_of_le_one_left hδ hχ.2)
  · intro h₀
    by_cases h₁ : χ t = 1
    · simpa only [rayGlue_eq_right h₁, sub_self, abs_zero] using hδ
    have hdiff : g t - rayGlue χ f g t = (1 - χ t) * (g t - f t) := by unfold rayGlue; ring
    have hw := sub_nonneg.mpr hχ.2
    rw [hdiff, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (hclose h₀ h₁) hw).trans
      (mul_le_of_le_one_left hδ (sub_le_self _ hχ.1))

/-- An a.e. defect bound on the strict transition controls every active regional value.
For a glued escape coordinate at most `K`, the upper endpoints give regional coordinates
at most `K + δ`. A glued coordinate above `K + δ` gives regional coordinates above `K`. -/
theorem ae_rayGlue_active_values_mem_Icc {D U V : Set ℝ} {χ f g : ℝ → ℝ} {δ : ℝ}
    (hrange : ∀ t ∈ D, χ t ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (hzero : ∀ t ∈ D, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
    (hone : ∀ t ∈ D, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))
    (hclose : ∀ᵐ t, t ∈ D → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |g t - f t| ≤ δ) :
    ∀ᵐ t, t ∈ D →
      (χ t ≠ 1 → f t ∈ Icc (rayGlue χ f g t - δ) (rayGlue χ f g t + δ)) ∧
      (χ t ≠ 0 → g t ∈ Icc (rayGlue χ f g t - δ) (rayGlue χ f g t + δ)) := by
  filter_upwards [hclose] with t ht htD
  have hr := hrange t htD
  have he := rayGlue_active_values_close (f := f) (g := g) hr hδ (fun h₀ h₁ ↦ by
    have hu : t ∈ U := by
      by_contra hu
      exact h₁ (hone t htD hu).eq_of_nhds
    have hv : t ∈ V := by
      by_contra hv
      exact h₀ (hzero t htD hv).eq_of_nhds
    exact ht htD ⟨hu, hv⟩ ⟨lt_of_le_of_ne hr.1 h₀.symm, lt_of_le_of_ne hr.2 h₁⟩)
  have mem_of_close {x : ℝ} (hx : |x - rayGlue χ f g t| ≤ δ) :
      x ∈ Icc (rayGlue χ f g t - δ) (rayGlue χ f g t + δ) :=
    ⟨sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hx).1),
      sub_le_iff_le_add'.mp (abs_le.mp hx).2⟩
  exact ⟨fun h₁ ↦ mem_of_close (he.1 h₁), fun h₀ ↦ mem_of_close (he.2 h₀)⟩

/-- Gluing preserves a common absolute bound using only the bounds for active branches.
In particular, this applies to the escape coordinate and bounded signed-time primitives
on the parts of the ray where their bounds are required. -/
theorem abs_rayGlue_le_of_active {χ f g : ℝ → ℝ} {t B : ℝ}
    (hχ : χ t ∈ Icc 0 1)
    (hf : χ t ≠ 1 → |f t| ≤ B) (hg : χ t ≠ 0 → |g t| ≤ B) :
    |rayGlue χ f g t| ≤ B := by
  by_cases h₀ : χ t = 0
  · rw [rayGlue_eq_left h₀]
    exact hf (h₀.trans_ne zero_ne_one)
  by_cases h₁ : χ t = 1
  · rw [rayGlue_eq_right h₁]
    exact hg (h₁.trans_ne one_ne_zero)
  have hw := sub_nonneg.mpr hχ.2
  rw [rayGlue_eq_weighted]
  calc
    _ ≤ |(1 - χ t) * f t| + |χ t * g t| := abs_add_le _ _
    _ ≤ (1 - χ t) * B + χ t * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hχ.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf h₁) hw)
        (mul_le_mul_of_nonneg_left (hg h₀) hχ.1)
    _ = B := by ring

section Estimates

variable {D U V : Set ℝ} {χ f g : ℝ → ℝ}
variable (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V) (hcover : D ⊆ U ∪ V)
variable (hχ : ∀ a b, a ≤ b → Icc a b ⊆ D → AbsolutelyContinuousOnInterval χ a b)
variable (hf : ∀ a b, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval f a b)
variable (hg : ∀ a b, a ≤ b → Icc a b ⊆ V → AbsolutelyContinuousOnInterval g a b)
variable (hzero : ∀ t ∈ D, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
variable (hone : ∀ t ∈ D, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))
variable (hrange : ∀ t ∈ D, χ t ∈ Icc 0 1)
include hD hU hV hcover hχ hf hg hzero hone hrange

/-- A signed derivative bound with a common additive source survives gluing with
loss `(C / α) * δ`. Use either sign with source zero for escape coordinates, or
the same sign on the primitive and the control for signed time. Regional slopes
are used only where their weights are positive and the requested predicate holds.
The defect and inverse-width bound are used only on the strict transition. -/
theorem ae_le_signed_deriv_rayGlue_add {q : ℝ → ℝ} {P : ℝ → Prop} {s c C α δ : ℝ}
    (hs : |s| ≤ 1) (hC : 0 ≤ C) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hcut : ∀ᵐ t, t ∈ D → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |deriv χ t| ≤ C / α)
    (hclose : ∀ᵐ t, t ∈ D → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |g t - f t| ≤ δ)
    (hdf : ∀ᵐ t, t ∈ D → t ∈ U → χ t ≠ 1 → P t → c ≤ s * deriv f t + q t)
    (hdg : ∀ᵐ t, t ∈ D → t ∈ V → χ t ≠ 0 → P t → c ≤ s * deriv g t + q t) :
    ∀ᵐ t, t ∈ D → P t → c - (C / α) * δ ≤ s * deriv (rayGlue χ f g) t + q t := by
  filter_upwards [ae_hasDerivAt_rayGlue hD hU hV hcover hχ hf hg hzero hone,
    hcut, hclose, hdf, hdg] with t ht hcut hclose hdf hdg htD hP
  have hχt := hrange t htD
  have hw := sub_nonneg.mpr hχt.2
  have hleft : (1 - χ t) * c ≤ (1 - χ t) * (s * deriv f t + q t) := by
    by_cases h₁ : χ t = 1
    · rw [h₁, sub_self, zero_mul, zero_mul]
    have hu : t ∈ U := by
      by_contra hu
      exact h₁ (hone t htD hu).eq_of_nhds
    exact mul_le_mul_of_nonneg_left (hdf htD hu h₁ hP) hw
  have hright : χ t * c ≤ χ t * (s * deriv g t + q t) := by
    by_cases h₀ : χ t = 0
    · rw [h₀, zero_mul, zero_mul]
    have hv : t ∈ V := by
      by_contra hv
      exact h₀ (hzero t htD hv).eq_of_nhds
    exact mul_le_mul_of_nonneg_left (hdg htD hv h₀ hP) hχt.1
  have herror : |s * (deriv χ t * (g t - f t))| ≤ (C / α) * δ := by
    by_cases hz : deriv χ t = 0
    · rw [hz, zero_mul, mul_zero, abs_zero]
      exact mul_nonneg (div_nonneg hC hα.le) hδ
    have ⟨huv, hmid⟩ := rayGlue_cutoff_deriv_support hD hrange hzero hone htD hz
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs).trans
      (mul_le_mul (hcut htD huv hmid) (hclose htD huv hmid) (abs_nonneg _)
        (div_nonneg hC hα.le))
  rw [(ht htD).deriv]
  have hsum := add_le_add hleft hright
  have hneg := (abs_le.mp herror).1
  nlinarith only [hsum, hneg]

/-- The overlap defect enlarges the regional orientation band by `δ`. If the
regional slope is at least `c` in that band, the glued slope in the original
band is at least `c - (C / α) * δ`. -/
theorem ae_le_deriv_rayGlue_in_band {n₀ c C α δ : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hcut : ∀ᵐ t, t ∈ D → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |deriv χ t| ≤ C / α)
    (hclose : ∀ᵐ t, t ∈ D → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |g t - f t| ≤ δ)
    (hdf : ∀ᵐ t, t ∈ D → t ∈ U → |f t| ≤ n₀ + δ → c ≤ deriv f t)
    (hdg : ∀ᵐ t, t ∈ D → t ∈ V → |g t| ≤ n₀ + δ → c ≤ deriv g t) :
    ∀ᵐ t, t ∈ D → |rayGlue χ f g t| ≤ n₀ → c - (C / α) * δ ≤ deriv (rayGlue χ f g) t := by
  have hbounds : ∀ᵐ t, t ∈ D → |rayGlue χ f g t| ≤ n₀ →
      (χ t ≠ 1 → |f t| ≤ n₀ + δ) ∧ (χ t ≠ 0 → |g t| ≤ n₀ + δ) := by
    filter_upwards [ae_rayGlue_active_values_mem_Icc hrange hδ hzero hone hclose]
      with t ht htD hband
    have hb := abs_le.mp hband
    have bound {x : ℝ} (hx : x ∈ Icc (rayGlue χ f g t - δ) (rayGlue χ f g t + δ)) :
        |x| ≤ n₀ + δ := by
      have hlo := hx.1
      have hhi := hx.2
      exact abs_le.mpr ⟨by linarith only [hb.1, hlo], by linarith only [hb.2, hhi]⟩
    exact ⟨fun h₁ ↦ bound ((ht htD).1 h₁), fun h₀ ↦ bound ((ht htD).2 h₀)⟩
  have h := ae_le_signed_deriv_rayGlue_add hD hU hV hcover hχ hf hg hzero hone hrange
    (P := fun t ↦ |rayGlue χ f g t| ≤ n₀) (q := fun _ ↦ 0) (s := 1)
    (by rw [abs_one]) hC hα hδ hcut hclose
    (by
      filter_upwards [hdf, hbounds] with t ht hb htD hu h₁ hband
      simpa only [one_mul, add_zero] using ht htD hu ((hb htD hband).1 h₁))
    (by
      filter_upwards [hdg, hbounds] with t ht hb htD hv h₀ hband
      simpa only [one_mul, add_zero] using ht htD hv ((hb htD hband).2 h₀))
  simpa only [one_mul, add_zero] using h

end Estimates

/-- A little-o overlap defect times a fixed inverse-width constant is eventually
below any positive tolerance. The scale is eventually positive. -/
theorem eventually_rayGlue_loss_le {ι : Type*} {l : Filter ι} {δ α : ι → ℝ} {C ε : ℝ}
    (h : δ =o[l] α) (hα : ∀ᶠ i in l, 0 < α i) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in l, (C / α i) * |δ i| ≤ ε := by
  filter_upwards [h.def (div_pos hε (add_pos_of_nonneg_of_pos hC zero_lt_one)), hα]
    with i hi hαi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hαi] at hi
  calc
    _ ≤ (C / α i) * (ε / (C + 1) * α i) :=
      mul_le_mul_of_nonneg_left hi (div_nonneg hC hαi.le)
    _ = (C / (C + 1)) * ε := by
      rw [mul_left_comm (C / α i), div_mul_cancel₀ _ hαi.ne']
      ring
    _ ≤ ε := mul_le_of_le_one_left hε.le
      ((div_le_one (add_pos_of_nonneg_of_pos hC zero_lt_one)).2 (le_add_of_nonneg_right zero_le_one))

/-- The regional orientation gluing supplies the center-free AC and band-slope
inputs to the center-jump dichotomy. The one-sided signs are taken on the glued path. -/
theorem rayGlue_orientation_dichotomy_of_center_jumps
    {centers U V : Set ℝ} {χ f g : ℝ → ℝ} {n₀ c C α δ : ℝ}
    (hclosed : IsClosed centers) (hU : IsOpen U) (hV : IsOpen V) (hcover : centersᶜ ⊆ U ∪ V)
    (hχ : ∀ a b, a ≤ b → Icc a b ⊆ centersᶜ → AbsolutelyContinuousOnInterval χ a b)
    (hf : ∀ a b, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ a b, a ≤ b → Icc a b ⊆ V → AbsolutelyContinuousOnInterval g a b)
    (hzero : ∀ t ∉ centers, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
    (hone : ∀ t ∉ centers, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))
    (hrange : ∀ t ∉ centers, χ t ∈ Icc 0 1)
    (h₀ : 0 < n₀) (hC : 0 ≤ C) (hα : 0 < α) (hδ : 0 ≤ δ) (hc : (C / α) * δ < c)
    (hcut : ∀ᵐ t, t ∉ centers → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |deriv χ t| ≤ C / α)
    (hclose : ∀ᵐ t, t ∉ centers → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |g t - f t| ≤ δ)
    (hdf : ∀ᵐ t, t ∉ centers → t ∈ U → |f t| ≤ n₀ + δ → c ≤ deriv f t)
    (hdg : ∀ᵐ t, t ∉ centers → t ∈ V → |g t| ≤ n₀ + δ → c ≤ deriv g t)
    (hleft : ∀ z ∈ centers, ∃ l < z, ∀ t ∈ Ioo l z, rayGlue χ f g t ≤ -n₀)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ rayGlue χ f g t) :
    (∃ T, ∀ t ≥ T, t ∉ centers ∧ n₀ ≤ rayGlue χ f g t) ∨
      (∃ T, ∀ t ≤ T, t ∉ centers ∧ rayGlue χ f g t ≤ -n₀) :=
  ray_orientation_dichotomy_of_center_jumps h₀ (sub_pos.mpr hc) hclosed
    (fun _ _ ↦ rayGlue_absolutelyContinuousOnInterval hclosed.isOpen_compl hU hV hcover
      hχ hf hg hzero hone)
    (ae_le_deriv_rayGlue_in_band hclosed.isOpen_compl hU hV hcover hχ hf hg hzero hone
      hrange hC hα hδ hcut hclose hdf hdg)
    hleft hright

end NLW

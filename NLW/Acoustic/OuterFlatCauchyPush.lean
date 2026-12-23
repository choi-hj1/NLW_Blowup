module

public import NLW.Acoustic.OuterFlatCauchyRestart

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solutions on the torus as solutions on the chart

Section 4.4, (4.19): near the center of the box, a solution of the extended system with small
velocity difference and with a time matrix above the modified range, where the speed is at least `2
/ 3`, solves the difference system on the chart.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The equations at one point depend only on the germs of the unknowns. -/
theorem OuterProfile.solves_singleton_congr {O : OuterProfile} {F : OuterFrame} {ε : ℝ}
    {η : BootLetter → Fin 2 → ℝ} {z : OuterChartPoint} {w w' : OuterChartPoint → ℝ}
    {p p' : Fin 2 → OuterChartPoint → ℝ} (hw : w' =ᶠ[𝓝 z] w) (hp : ∀ v, p' v =ᶠ[𝓝 z] p v)
    (h : (O.system F ε w p).Solves ε η {z}) : (O.system F ε w' p').Solves ε η {z} := by
  have dw (V : OuterChartPoint) : inwardTraceDirectional V w' z = inwardTraceDirectional V w z :=
    congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L V) hw.fderiv_eq
  have dp (v : Fin 2) (V : OuterChartPoint) :
      inwardTraceDirectional V (p' v) z = inwardTraceDirectional V (p v) z :=
    congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L V) (hp v).fderiv_eq
  have dd (V : OuterChartPoint) : inwardTraceDirectional V (fun q ↦ O.d ε q * w' q) z =
      inwardTraceDirectional V (fun q ↦ O.d ε q * w q) z := by
    have he : (fun q ↦ O.d ε q * w' q) =ᶠ[𝓝 z] fun q ↦ O.d ε q * w q :=
      hw.mono fun q hq ↦ by simp only [hq]
    exact congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L V) he.fderiv_eq
  have hz : w' z = w z := hw.eq_of_nhds
  constructor
  · intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    have h₁ := h.velocity y rfl
    simp only [OuterProfile.system, outerChartTime, outerChartSpace] at h₁ ⊢
    simp only [dw, dp, hz]
    exact h₁
  · intro y hy v
    obtain rfl := mem_singleton_iff.mp hy
    have h₁ := h.gradient y rfl v
    simp only [OuterProfile.system, outerChartTime, outerChartSpace] at h₁ ⊢
    simp only [dp, dd]
    exact h₁

variable {o : ℝ × ℝ} {L : ℝ}

/-- The chart map in a coordinate direction. -/
private theorem unchart_line (hL : L ≠ 0) (l : BootLetter) (Y : InwardTraceParameters) (s : ℝ) :
    flatUnchart o L (Y + s • outerChartDirection l) =
      flatUnchart o L Y + (s * (flatScale L l)⁻¹) • flatDir l := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold flatUnchart
  rcases l with i | i <;> fin_cases i <;> simp [outerChartDirection, flatDir, flatScale] <;>
    field_simp <;> ring

variable {A : Type*} [Fintype A] {S : FlatSystem A} {c : ℝ} {I : Set ℝ}
  {u q : ℝ → A → FlatPoint → ℝ}

/-- Solutions read on the chart are smooth. -/
theorem IsFlatSolution.contDiffAt_push (hS : S.IsRegular c) (hI : IsOpen I)
    (h : IsFlatSolution S I u q) (a : A) {t : ℝ} (ht : t ∈ I) (Y : InwardTraceParameters) :
    ContDiffAt ℝ ∞ (flatPush o L fun t ↦ u t a) (t, Y) := by
  have h₁ := (h.contDiffOn hS hI a).contDiffAt ((hI.prod isOpen_univ).mem_nhds
    (⟨ht, mem_univ _⟩ : (t, flatUnchart o L Y) ∈ I ×ˢ (univ : Set FlatPoint)))
  have h₂ : ContDiff ℝ ∞ fun z : OuterChartPoint ↦ (z.1, flatUnchart o L z.2) :=
    contDiff_fst.prodMk ((contDiff_flatUnchart o L).comp contDiff_snd)
  exact ContDiffAt.comp (t, Y) (g := fun p : ℝ × FlatPoint ↦ u p.1 a p.2) h₁ h₂.contDiffAt

/-- The derivatives of a solution read on the chart. -/
theorem IsFlatSolution.push_derivatives (hS : S.IsRegular c) (hI : IsOpen I)
    (h : IsFlatSolution S I u q) (hL : L ≠ 0) (a : A) {t : ℝ} (ht : t ∈ I)
    (Y : InwardTraceParameters) :
    outerChartTime (flatPush o L fun t ↦ u t a) (t, Y) = q t a (flatUnchart o L Y) ∧
      ∀ l, outerChartSpace l (flatPush o L fun t ↦ u t a) (t, Y) =
        (flatScale L l)⁻¹ * flatWord [l] (u t a) (flatUnchart o L Y) := by
  have hd := ((h.contDiffAt_push (o := o) (L := L) hS hI a ht Y).differentiableAt
    (by simp)).hasFDerivAt
  constructor
  · have h₁ : HasDerivAt (fun s : ℝ ↦ ((s, Y) : OuterChartPoint)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t Y)
    have h₂ := hd.comp_hasDerivAt t h₁
    exact h₂.unique (h.deriv t ht [] a (flatUnchart o L Y))
  · intro l
    have h₁ : HasDerivAt (fun s : ℝ ↦ ((t, Y + s • outerChartDirection l) : OuterChartPoint))
        (0, outerChartDirection l) 0 := by
      refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (outerChartDirection l)).const_add Y
    have hd' : HasFDerivAt (flatPush o L fun t ↦ u t a)
        (fderiv ℝ (flatPush o L fun t ↦ u t a) (t, Y))
          ((fun s : ℝ ↦ ((t, Y + s • outerChartDirection l) : OuterChartPoint)) 0) := by
      simpa using hd
    have h₂ := hd'.comp_hasDerivAt (0 : ℝ) h₁
    have h₃ := hasDerivAt_flatWord (h.flat_u t ht a) l (flatUnchart o L Y) (0 * (flatScale L l)⁻¹)
    have h₄ : HasDerivAt (fun s : ℝ ↦ s * (flatScale L l)⁻¹) (flatScale L l)⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (flatScale L l)⁻¹
    have h₅ := h₃.comp (0 : ℝ) h₄
    rw [zero_mul, zero_smul, add_zero] at h₅
    refine h₂.unique ((h₅.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (mul_comm _ _))
    change u t a (flatUnchart o L (Y + s • outerChartDirection l)) = _
    rw [unchart_line hL]
    rfl

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

/-- Section 4.4, (4.19) for a solution of the extended system at a point where the modifications are
not active. -/
theorem IsFlatSolution.solves_push (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    {c : ℝ} (hc : 0 < c) (hL : L ≠ 0) (hI : IsOpen I) {u q : ℝ → Option (Fin 2) → FlatPoint → ℝ}
    (h : IsFlatSolution (O.flatSystem F ε o L c) I u q) {t : ℝ} (ht : t ∈ I)
    {Y : InwardTraceParameters} (hY : flatUnchart o L Y ∈ flatInner)
    (hspeed : 2 / 3 ≤ O.speed F ε (t, Y)) (hsmall : |u t none (flatUnchart o L Y)| ≤ 1 / 3)
    (hmass : 2 * c < flatSubst ((O.flatSystem F ε o L c).mass none) t (u t) (flatUnchart o L Y)) :
    (O.system F ε (flatPush o L fun t ↦ u t none) fun v ↦ flatPush o L fun t ↦ u t (some v)).Solves ε
      (fun j v ↦ outerCoeff (F.Y ε v) j) {(t, Y)} := by
  have hreg := OuterProfile.isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  set x := flatUnchart o L Y with hx
  have hch : flatChart o L x = Y := flatChart_unchart hL hY
  have hq : |(O.speed F ε (t, flatChart o L x))⁻¹ * u t none x| ≤ 1 / 2 := by
    rw [hch]
    exact abs_inv_mul_le hspeed hsmall
  have hm := flatSystem_mass_none (c := c) (t := t) (u := u t) (x := x) (hU _) hq
  rw [hm] at hmass
  have hA : 2 * c ≤ t + ε ^ 2 * O.a₁ F ε (t, flatChart o L x) - u t none x *
      ((O.speed F ε (t, flatChart o L x))⁻¹ * (O.speed F ε (t, flatChart o L x) + u t none x)⁻¹) := by
    by_contra hlt
    push Not at hlt
    -- Below the range the modified function is at most `2 c`.
    set v := t + ε ^ 2 * O.a₁ F ε (t, flatChart o L x) - u t none x *
      ((O.speed F ε (t, flatChart o L x))⁻¹ * (O.speed F ε (t, flatChart o L x) + u t none x)⁻¹)
    have h₁ : flatFloor c v ≤ 2 * c := by
      unfold flatFloor
      have k₁ := Real.smoothTransition.nonneg ((v - c) / c)
      have k₂ := Real.smoothTransition.le_one ((v - c) / c)
      rcases le_total v c with k | k
      · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) k₁
        linarith only [this, hc]
      · have := mul_le_of_le_one_right (sub_nonneg.mpr k) k₂
        linarith only [this, hlt]
    exact absurd hmass (not_lt.mpr h₁)
  obtain ⟨d₁, d₂⟩ := h.push_derivatives (o := o) (L := L) hreg hI hL none ht Y
  have d₃ (v : Fin 2) := h.push_derivatives (o := o) (L := L) hreg hI hL (some v) ht Y
  constructor
  · intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    have h₁ := OuterProfile.flatSystem_defect_none (F := F) (ε := ε) (q := q t) hc
      (u := u t) (x := x) rfl (hU _) hq hA
    rw [h.eq t ht none x, hch] at h₁
    simp only [OuterProfile.system]
    rw [d₁]
    simp only [d₂, fun v ↦ (d₃ v).2]
    change (t + ε ^ 2 * O.a₁ F ε (t, Y) - u t none x * ((O.speed F ε (t, Y))⁻¹ *
      (O.speed F ε (t, Y) + u t none x)⁻¹)) * q t none x + _ + _ + (O.reaction F ε (t, Y) +
        u t none x * (outerChartTime (O.speed F ε) (t, Y) * ((O.speed F ε (t, Y))⁻¹ *
          (O.speed F ε (t, Y))⁻¹ * (O.speed F ε (t, Y) + u t none x)⁻¹))) * u t none x = _
    linear_combination -h₁
  · intro z hz v
    obtain rfl := mem_singleton_iff.mp hz
    have h₁ := OuterProfile.flatSystem_defect_some (O := O) (F := F) (ε := ε) (o := o) (L := L) (c := c)
      (t := t) (u := u t) (q := q t) (x := x) v
    rw [h.eq t ht (some v) x, hch] at h₁
    simp only [OuterProfile.system]
    rw [(d₃ v).1]
    have hprod (j : BootLetter) : outerChartSpace j (fun q ↦ O.d ε q *
        flatPush o L (fun t ↦ u t none) q) (t, Y) = O.d ε (t, Y) * ((flatScale L j)⁻¹ *
          flatWord [j] (u t none) x) + outerChartSpace j (O.d ε) (t, Y) * u t none x := by
      have k₁ := (hO.d (ε := ε)).differentiable (by simp) (t, Y) |>.hasFDerivAt
      have k₂ := ((h.contDiffAt_push (o := o) (L := L) hreg hI none ht Y).differentiableAt
        (by simp)).hasFDerivAt
      have k₃ := congrArg (fun M : OuterChartPoint →L[ℝ] ℝ ↦ M (0, outerChartDirection j))
        (k₁.mul k₂).fderiv
      refine Eq.trans k₃ ?_
      change O.d ε (t, Y) * outerChartSpace j (flatPush o L fun t ↦ u t none) (t, Y) +
        u t none x * outerChartSpace j (O.d ε) (t, Y) = _
      rw [d₂]
      ring
    simp only [hprod]
    exact h₁.symm

end NLW

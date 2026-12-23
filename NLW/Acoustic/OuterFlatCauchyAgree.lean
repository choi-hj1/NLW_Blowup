module

public import NLW.Acoustic.OuterFlatCauchyPush

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Agreement of solutions over a point of the disk

Lemma B.4(iii), shrinking domains: a solution on the chart read on the torus is a path which
satisfies the extended system over the disk. Two paths which satisfy the system on the cone below a
point and agree on its base agree at the point. Smallness of the velocity difference and lower
bounds of the time matrix are assumed where stated.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- Spatial words of a function of time and space. -/
private theorem word_slice {G : ℝ × FlatPoint → ℝ} (hG : ContDiff ℝ ∞ G) (v : List BootLetter)
    (t : ℝ) (x : FlatPoint) : flatWord v (fun x ↦ G (t, x)) x =
      outerChartWord (fun l ↦ ((0 : ℝ), flatDir l)) v G (t, x) := by
  induction v generalizing x with
  | nil => rfl
  | cons l v ih =>
    have hsm := contDiff_outerChartWord (δ := fun l ↦ ((0 : ℝ), flatDir l)) hG v
    have e : flatWord v (fun x ↦ G (t, x)) =
        fun x ↦ outerChartWord (fun l ↦ ((0 : ℝ), flatDir l)) v G (t, x) := funext ih
    rw [flatWord_cons, e]
    have h := ((hsm.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
    exact congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L (flatDir l)) h

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ} {L : ℝ}
  {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}

/-- The unknowns read on the torus. -/
@[expose] noncomputable def chartPath (o : ℝ × ℝ) (L : ℝ) (w : OuterChartPoint → ℝ)
    (p : Fin 2 → OuterChartPoint → ℝ) (t : ℝ) (a : Option (Fin 2)) : FlatPoint → ℝ :=
  flatPull o L (a.elim w p) t

/-- The time derivatives of the unknowns read on the torus. -/
@[expose] noncomputable def chartPathRate (o : ℝ × ℝ) (L : ℝ) (w : OuterChartPoint → ℝ)
    (p : Fin 2 → OuterChartPoint → ℝ) (t : ℝ) (a : Option (Fin 2)) : FlatPoint → ℝ :=
  flatPull o L (outerChartTime (a.elim w p)) t

theorem isFlatPath_chart (hw : ContDiff ℝ ∞ w) (hwp : OuterChartPeriodic w)
    (hp : ∀ v, ContDiff ℝ ∞ (p v)) (hpp : ∀ v, OuterChartPeriodic (p v)) (J : Set ℝ) :
    IsFlatPath J (chartPath o L w p) (chartPathRate o L w p) := by
  have hs (a : Option (Fin 2)) : ContDiff ℝ ∞ (a.elim w p) := by
    rcases a with _ | v
    exacts [hw, hp v]
  have hq (a : Option (Fin 2)) : OuterChartPeriodic (a.elim w p) := by
    rcases a with _ | v
    exacts [hwp, hpp v]
  refine ⟨fun t _ a ↦ isFlat_pull (hs a) (hq a) t, fun t _ a ↦
    isFlat_pull (contDiff_outerChartTime (hs a)) ((hq a).directional _) t, fun v a ↦ ?_, fun a ↦ ?_,
    fun t _ a x ↦ ?_⟩
  · have h := contDiff_flatPull (o := o) (L := L) (hs a)
    have e : (fun p' : ℝ × FlatPoint ↦ flatWord v (chartPath o L w p p'.1 a) p'.2) =
        outerChartWord (fun l ↦ ((0 : ℝ), flatDir l)) v fun p' : ℝ × FlatPoint ↦
          flatPull o L (a.elim w p) p'.1 p'.2 := by
      funext p'
      exact word_slice h v p'.1 p'.2
    rw [e]
    exact (contDiff_outerChartWord h v).continuous.continuousOn
  · exact (contDiff_flatPull (contDiff_outerChartTime (hs a))).continuous.continuousOn
  · have h₁ := ((hs a).differentiable (by simp) (t, flatChart o L x)).hasFDerivAt
    exact h₁.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))

/-- Over a point where (4.19) holds with small velocity difference and `A ≥ 2 c` the path satisfies
the extended system. -/
theorem chartPath_defect (hU : ∀ z, O.speed F ε z ≠ 0) {c : ℝ} (hc : 0 < c) (hL : L ≠ 0)
    (hd : ContDiff ℝ ∞ (O.d ε)) (hw : ContDiff ℝ ∞ w) (hwp : OuterChartPeriodic w)
    (hp : ∀ v, ContDiff ℝ ∞ (p v)) (hpp : ∀ v, OuterChartPeriodic (p v)) {t : ℝ} {x : FlatPoint}
    (hx : x ∈ flatInner)
    (h : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {(t, flatChart o L x)})
    (hspeed : 2 / 3 ≤ O.speed F ε (t, flatChart o L x)) (hsmall : |w (t, flatChart o L x)| ≤ 1 / 4)
    (hA : 2 * c ≤ (O.system F ε w p).A (t, flatChart o L x)) (a : Option (Fin 2)) :
    (O.flatSystem F ε o L c).defect t (chartPath o L w p t) (chartPathRate o L w p t) a x = 0 := by
  have hscale (l : BootLetter) : flatScale L l ≠ 0 := by
    rcases l with i | i
    exacts [one_ne_zero, hL]
  have hword {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : OuterChartPeriodic f)
      (l : BootLetter) : (flatScale L l)⁻¹ * flatWord [l] (flatPull o L f t) x =
        outerChartSpace l f (t, flatChart o L x) := by
    rw [flatWord_pull hf hfp t l hx, inv_mul_cancel_left₀ (hscale l)]
  rcases a with _ | v
  · rw [OuterProfile.flatSystem_defect_none (w := w (t, flatChart o L x)) hc rfl (hU _)
      (abs_inv_mul_le hspeed (hsmall.trans (by norm_num))) hA]
    have h₁ := h.velocity _ rfl
    simp only [OuterProfile.system] at h₁
    have e₁ (l : BootLetter) : (flatScale L l)⁻¹ * flatWord [l] (chartPath o L w p t none) x =
        outerChartSpace l w (t, flatChart o L x) := hword hw hwp l
    have e₂ (v : Fin 2) (l : BootLetter) : (flatScale L l)⁻¹ *
        flatWord [l] (chartPath o L w p t (some v)) x = outerChartSpace l (p v) (t, flatChart o L x) :=
      hword (hp v) (hpp v) l
    simp only [e₁, e₂]
    change _ * outerChartTime w (t, flatChart o L x) + _ + _ + _ + _ = 0
    linear_combination h₁
  · rw [OuterProfile.flatSystem_defect_some]
    have h₁ := h.gradient _ rfl v
    simp only [OuterProfile.system] at h₁
    have e₁ (l : BootLetter) : (flatScale L l)⁻¹ * flatWord [l] (chartPath o L w p t none) x =
        outerChartSpace l w (t, flatChart o L x) := hword hw hwp l
    simp only [e₁]
    have e₃ (l : BootLetter) : outerChartSpace l (fun q ↦ O.d ε q * w q) (t, flatChart o L x) =
        O.d ε (t, flatChart o L x) * outerChartSpace l w (t, flatChart o L x) +
          outerChartSpace l (O.d ε) (t, flatChart o L x) * w (t, flatChart o L x) := by
      unfold outerChartSpace
      rw [outerChartDirectional_mul' hd hw]
      ring
    simp only [e₃] at h₁
    exact h₁

/-- A point of the torus and its representative with angles in the unit cell. -/
private theorem exists_angle_cell (x : FlatPoint) (hx : x ∈ flatInner) :
    ∃ y ∈ flatInner ∩ flatCube, (flatChart o L y).1 = (flatChart o L x).1 ∧
      ∀ f : FlatPoint → ℝ, IsFlat f → f x = f y := by
  have hc (a : ℝ) : Int.fract a ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
  have k₁ := abs_lt.mp hx.1
  have k₂ := abs_lt.mp hx.2
  refine ⟨(x.1, (Int.fract x.2.1, Int.fract x.2.2)), ⟨hx, ⟨⟨⟨by linarith only [k₁.1],
    by linarith only [k₁.2]⟩, ⟨by linarith only [k₂.1], by linarith only [k₂.2]⟩⟩,
      ⟨hc _, hc _⟩⟩⟩, rfl, fun f hf ↦ ?_⟩
  have h (l : BootLetter) (γ : ℝ → FlatPoint) (hγ : ∀ r, γ (r + 1) = γ r + flatDir l) (a : ℝ) :
      f (γ a) = f (γ (Int.fract a)) := by
    have hp : Function.Periodic (fun r ↦ f (γ r)) 1 := fun r ↦ by
      change f (γ (r + 1)) = f (γ r)
      rw [hγ, hf.periodic]
    have h := hp.sub_int_mul_eq (x := a) ⌊a⌋
    rw [mul_one] at h
    exact h.symm
  exact (h (Sum.inl 0) (fun r ↦ (x.1, (r, x.2.2))) (fun r ↦ by simp [flatDir]) x.2.1).trans
    (h (Sum.inl 1) (fun r ↦ (x.1, (Int.fract x.2.1, r))) (fun r ↦ by simp [flatDir]) x.2.2)

/-- Appendix B.2, uniqueness: agreement at a point `y` of the disk at time `t` from the equations on
the cone below it. -/
theorem eq_over_point (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hr : 0 < r)
    {e : ℝ} (hreg : IsChartRegion O F ε κ C R₀ r e o) {c : ℝ} (hc : 0 < c) {r' σ t : ℝ} (hr' : r' ≤ r)
    (hσ : ε ^ 2 * R₀ ≤ σ) (hσt : σ ≤ t) (ht : t ≤ e) {y : ℝ × ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hgap : 2 * θ ≤ ChartSystem.chartRadius C ε R₀ r' t - bootRadius o y)
    {J : Set ℝ} (hJo : IsOpen J) (hJ : Icc σ t ⊆ J) (hJp : ∀ τ ∈ J, 0 < τ)
    {u q v p : ℝ → Option (Fin 2) → FlatPoint → ℝ} (hu : IsFlatPath J u q) (hv : IsFlatPath J v p)
    (hcone : ∀ τ ∈ Icc σ t, ∀ x ∈ flatInner, √(planarNormSq ((flatChart o (boxSide r) x).1 - y)) <
      3 / 4 * (outgoingReach C ε R₀ t - outgoingReach C ε R₀ τ) + 2 * θ →
        (49 / 100 * τ ≤ flatSubst ((O.flatSystem F ε o (boxSide r) c).mass none) τ (v τ) x) ∧
        ∀ a, (O.flatSystem F ε o (boxSide r) c).defect τ (u τ) (q τ) a x = 0 ∧
          (O.flatSystem F ε o (boxSide r) c).defect τ (v τ) (p τ) a x = 0)
    (h₀ : ∀ x ∈ flatInner, √(planarNormSq ((flatChart o (boxSide r) x).1 - y)) <
      3 / 4 * (outgoingReach C ε R₀ t - outgoingReach C ε R₀ σ) + 2 * θ → ∀ a, u σ a x = v σ a x)
    {x : FlatPoint} (hx : x ∈ flatInner) (hxy : (flatChart o (boxSide r) x).1 = y)
    (a : Option (Fin 2)) : u t a x = v t a x := by
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have hL : 0 < boxSide r := by unfold boxSide; positivity
  set β := 3 / 4 * outgoingReach C ε R₀ t + 2 * θ with hβdef
  have hreach {τ : ℝ} (hτ : τ ∈ Icc σ t) : 0 ≤ outgoingReach C ε R₀ τ ∧
      outgoingReach C ε R₀ τ ≤ outgoingReach C ε R₀ t := by
    refine ⟨?_, outgoingReach_mono hC₀ hε hR (hσ.trans hτ.1) hτ.2⟩
    have := outgoingReach_mono (C := C) hC₀ hε hR le_rfl (hσ.trans hτ.1)
    rwa [outgoingReach_initial] at this
  have hy₁ := one_le_bootRadius o y
  have hgap' : 2 * θ ≤ r' - outgoingReach C ε R₀ t - bootRadius o y := hgap
  have hβ (τ : ℝ) (hτ : τ ∈ Icc σ t) : β - 3 / 4 * outgoingReach C ε R₀ τ ≤ r := by
    obtain ⟨k₁, k₂⟩ := hreach hτ
    linarith only [hβdef, hgap', hy₁, hr', k₁, k₂]
  have hyr : bootRadius o y ≤ r := by
    have := (hreach (right_mem_Icc.mpr hσt)).1
    linarith only [hgap', hθ, hr', this]
  obtain ⟨b₁, b₂⟩ := abs_sub_le_bootRadius o y
  have hrad {τ : ℝ} {z : ℝ × ℝ} (h : coneRadius θ y z < β - 3 / 4 * outgoingReach C ε R₀ τ) :
      √(planarNormSq (z - y)) <
        3 / 4 * (outgoingReach C ε R₀ t - outgoingReach C ε R₀ τ) + 2 * θ := by
    have h₁ : √(planarNormSq (z - y)) ≤ coneRadius θ y z :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg θ))
    linarith only [h, h₁, hβdef]
  obtain ⟨x', hx', hxx, hf⟩ := exists_angle_cell (o := o) (L := boxSide r) x hx
  have htJ := hJ (right_mem_Icc.mpr hσt)
  rw [hf _ (hu.flat_u t htJ a), hf _ (hv.flat_u t htJ a)]
  refine OuterProfile.eq_on_cone (y₀ := y) (β := β) (B := r) (C := C) (κ := κ) hO hp hU hc hθ hε hR
    hL hr.le hC hCκ (by unfold boxSide; linarith only [b₁, hyr, hr])
    (by unfold boxSide; linarith only [b₂, hyr, hr]) hJo hJ hJp hβ hu hv (fun τ hτ x hx h ↦ ?_)
    (fun τ hτ x hx h ↦ (hcone τ hτ x hx (hrad h)).2) (fun x hx h ↦ h₀ x hx (hrad h)) t
    (right_mem_Icc.mpr hσt) x' hx' ?_ a
  · -- The profile bounds on the cone.
    have hin : (flatChart o (boxSide r) x).1 ∈ slowDisk C ε R₀ r o τ := by
      have k₁ := bootRadius_le_add o (flatChart o (boxSide r) x).1 y
      have k₂ := hrad h
      obtain ⟨-, k₃⟩ := hreach hτ
      change bootRadius o _ < r - outgoingReach C ε R₀ τ
      linarith only [k₁, k₂, k₃, hgap', hr']
    have hτ' : τ ∈ Icc (ε ^ 2 * R₀) e := ⟨hσ.trans hτ.1, hτ.2.trans ht⟩
    exact ⟨(hcone τ hτ x hx (hrad h)).1, hreg.graph τ hτ' _ hin, hreg.slow τ hτ' _ hin⟩
  · rw [hxx, hxy]
    unfold coneRadius
    rw [sub_self]
    have e : planarNormSq (0 : ℝ × ℝ) = 0 := by simp [planarNormSq]
    rw [e, add_zero, Real.sqrt_sq hθ.le]
    linarith only [hβdef, hθ]

end NLW

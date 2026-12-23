module

public import NLW.Acoustic.OuterChartDataIndex

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The differentiated outgoing system

Section 4.4, (4.19) and (4.29): the system for `w₁ = R - R^out` and `p₁ = ∇_ω (G - G^out)` on the
real chart, and its commutation with a word `(ε² ∂ₛ)^m ∂_I`. The commutation is exact. All terms
which (4.29) puts on the right are written as explicit finite sums.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- Coefficients, source and unknowns of the difference system (4.19) on the real chart `(s, (y,
Θ))`. The transport is `T₀ / ε + T₁` in the coordinate directions, and `c₀ = c₁⁰`, `c₁ = c₁
- c₁⁰` in (4.20). -/
structure OuterChartSystem where
  A : OuterChartPoint → ℝ
  T₀ : BootLetter → ℝ
  T₁ : BootLetter → OuterChartPoint → ℝ
  d : OuterChartPoint → ℝ
  c₀ : OuterChartPoint → ℝ
  c₁ : OuterChartPoint → ℝ
  f : OuterChartPoint → ℝ
  w : OuterChartPoint → ℝ
  p : Fin 2 → OuterChartPoint → ℝ

/-- The derivative in the evolution variable. -/
@[expose] noncomputable def outerChartTime (f : OuterChartPoint → ℝ) :
    OuterChartPoint → ℝ := inwardTraceDirectional (1, 0) f

/-- The derivative in a coordinate direction of the chart. -/
@[expose] noncomputable def outerChartSpace (j : BootLetter) (f : OuterChartPoint → ℝ) :
    OuterChartPoint → ℝ := inwardTraceDirectional (0, outerChartDirection j) f

theorem contDiff_outerChartTime {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (outerChartTime f) := contDiff_inwardTraceDirectional hf _

theorem contDiff_outerChartSpace {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : BootLetter) : ContDiff ℝ ∞ (outerChartSpace j f) := contDiff_inwardTraceDirectional hf _

namespace OuterChartSystem

/-- Smoothness of every function in the system. -/
structure Smooth (S : OuterChartSystem) : Prop where
  A : ContDiff ℝ ∞ S.A
  T₁ : ∀ j, ContDiff ℝ ∞ (S.T₁ j)
  d : ContDiff ℝ ∞ S.d
  c₀ : ContDiff ℝ ∞ S.c₀
  c₁ : ContDiff ℝ ∞ S.c₁
  f : ContDiff ℝ ∞ S.f
  w : ContDiff ℝ ∞ S.w
  p : ∀ v, ContDiff ℝ ∞ (S.p v)

/-- The two equations of (4.19) on a region of the real chart. The matrix `η` expresses the two
components of `ε ∇_ω` in the coordinate directions. -/
structure Solves (S : OuterChartSystem) (ε : ℝ) (η : BootLetter → Fin 2 → ℝ)
    (Ω : Set (OuterChartPoint)) : Prop where
  velocity : ∀ z ∈ Ω, S.A z * outerChartTime S.w z + (∑ j, (S.T₀ j / ε + S.T₁ j z) *
      outerChartSpace j S.w z) + S.d z / (2 * ε) * (∑ j, ∑ v, η j v * outerChartSpace j (S.p v) z) +
    (S.c₀ z + S.c₁ z) * S.w z = S.f z
  gradient : ∀ z ∈ Ω, ∀ v, outerChartTime (S.p v) z +
    1 / (2 * ε) * ∑ j, η j v * outerChartSpace j (fun q ↦ S.d q * S.w q) z = 0

variable (S : OuterChartSystem) {l : ℕ}

/-- The matrix `Y_l` of (4.29): one spatial derivative on `T₁`. -/
@[expose] noncomputable def slope (I J : Fin l → BootLetter) (z : OuterChartPoint) : ℝ :=
  ∑ k, ∑ j, if J = Function.update I k j then outerChartSpace (I k) (S.T₁ j) z else 0

/-- The commutator terms of the velocity equation other than `m A_s + Y_l`. -/
@[expose] noncomputable def velocityRest (ε : ℝ) (η : BootLetter → Fin 2 → ℝ) (m : ℕ)
    (I : Fin l → BootLetter) (z : OuterChartPoint) : ℝ :=
  outerChartWord (outerChartLetter ε) (outerChartIndex m I) (fun q ↦ S.c₁ q * S.w q) z +
    outerChartSplitSum (outerChartLetter ε) (outerChartIndex m I) S.c₀ S.w z +
    ((∑ k, outerChartSpace (I k) S.A z *
      outerChartWord (outerChartLetter ε) (outerChartIndexErase m I k) (outerChartTime S.w) z) +
      outerChartHighSum (outerChartLetter ε) (outerChartIndex m I) S.A (outerChartTime S.w) z) +
    (∑ j, (m * (inwardTraceDirectional (outerChartLetter ε none) (S.T₁ j) z *
      outerChartWord (outerChartLetter ε) (outerChartIndex (m - 1) I) (outerChartSpace j S.w) z) +
      outerChartHighSum (outerChartLetter ε) (outerChartIndex m I) (S.T₁ j) (outerChartSpace j S.w) z)) +
    1 / (2 * ε) * ∑ j, ∑ v, η j v *
      outerChartSplitSum (outerChartLetter ε) (outerChartIndex m I) S.d (outerChartSpace j (S.p v)) z

/-- The source `F_{ml}` of (4.29). -/
@[expose] noncomputable def velocitySource (ε : ℝ) (η : BootLetter → Fin 2 → ℝ) (m : ℕ)
    (I : Fin l → BootLetter) (z : OuterChartPoint) : ℝ :=
  outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.f z - S.velocityRest ε η m I z

/-- The source `H_{ml}` of (4.29): at least one derivative on `d_B`. -/
@[expose] noncomputable def gradientSource (ε : ℝ) (η : BootLetter → Fin 2 → ℝ) (m : ℕ)
    (I : Fin l → BootLetter) (v : Fin 2) (z : OuterChartPoint) : ℝ :=
  -(1 / (2 * ε) * ∑ j, η j v *
    outerChartSplitSum (outerChartLetter ε) (some j :: outerChartIndex m I) S.d S.w z)

variable {S} {ε : ℝ} {η : BootLetter → Fin 2 → ℝ} {Ω : Set (OuterChartPoint)}

private theorem direction_none (f : OuterChartPoint → ℝ) (z) :
    inwardTraceDirectional (outerChartLetter ε none) f z = ε ^ 2 * outerChartTime f z := by
  have h : outerChartLetter ε none = ε ^ 2 • ((1 : ℝ), (0 : InwardTraceParameters)) := by
    simp [outerChartLetter]
  rw [h]
  exact (fderiv ℝ f z).map_smul _ _

private theorem word_time (hw : ContDiff ℝ ∞ S.w) (u : List (Option BootLetter)) :
    outerChartWord (outerChartLetter ε) u (outerChartTime S.w) = outerChartTime (outerChartWord (outerChartLetter ε) u S.w) :=
  outerChartWord_directional hw u _

private theorem word_space {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : BootLetter) (u : List (Option BootLetter)) :
    outerChartWord (outerChartLetter ε) u (outerChartSpace j f) = outerChartSpace j (outerChartWord (outerChartLetter ε) u f) :=
  outerChartWord_directional hf u _

private theorem radial_term (hw : ContDiff ℝ ∞ S.w) (m : ℕ) (I : Fin l → BootLetter) (z) :
    m * (inwardTraceDirectional (outerChartLetter ε none) S.A z *
      outerChartWord (outerChartLetter ε) (outerChartIndex (m - 1) I) (outerChartTime S.w) z) =
      m * outerChartTime S.A z * outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.w z := by
  cases m with
  | zero => simp
  | succ m =>
    have h : outerChartWord (outerChartLetter ε) (outerChartIndex (m + 1) I) S.w z =
        ε ^ 2 * outerChartWord (outerChartLetter ε) (outerChartIndex m I) (outerChartTime S.w) z := by
      rw [word_time hw]
      exact direction_none _ z
    rw [h, direction_none, Nat.add_sub_cancel]
    ring

private theorem slope_term (hw : ContDiff ℝ ∞ S.w) (m : ℕ) (I : Fin l → BootLetter) (z) :
    ∑ j, ∑ k, inwardTraceDirectional (outerChartLetter ε (some (I k))) (S.T₁ j) z *
      outerChartWord (outerChartLetter ε) (outerChartIndexErase m I k) (outerChartSpace j S.w) z =
      ∑ J, S.slope I J z * outerChartWord (outerChartLetter ε) (outerChartIndex m J) S.w z := by
  have h (k : Fin l) (j : BootLetter) :
      outerChartWord (outerChartLetter ε) (outerChartIndexErase m I k) (outerChartSpace j S.w) z =
        outerChartWord (outerChartLetter ε) (outerChartIndex m (Function.update I k j)) S.w z := by
    rw [word_space hw, outerChartWord_perm hw (outerChartIndex_update_perm m I k j)]
    rfl
  simp only [slope, Finset.sum_mul, h]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem word_transport (hS : S.Smooth) (m : ℕ) (I : Fin l → BootLetter) (z) :
    outerChartWord (outerChartLetter ε) (outerChartIndex m I)
      (fun q ↦ ∑ j, (S.T₀ j / ε + S.T₁ j q) * outerChartSpace j S.w q) z =
      (∑ j, (S.T₀ j / ε + S.T₁ j z) *
        outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.w) z) +
      (∑ J, S.slope I J z * outerChartWord (outerChartLetter ε) (outerChartIndex m J) S.w z) +
      ∑ j, (m * (inwardTraceDirectional (outerChartLetter ε none) (S.T₁ j) z *
        outerChartWord (outerChartLetter ε) (outerChartIndex (m - 1) I) (outerChartSpace j S.w) z) +
        outerChartHighSum (outerChartLetter ε) (outerChartIndex m I) (S.T₁ j) (outerChartSpace j S.w) z) := by
  have ha (j) : ContDiff ℝ ∞ fun q ↦ S.T₀ j / ε + S.T₁ j q := contDiff_const.add (hS.T₁ j)
  rw [outerChartWord_sum _ fun j ↦ (ha j).mul (contDiff_outerChartSpace hS.w j), ← slope_term hS.w,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := outerChartSplitSum_const_add (δ := outerChartLetter ε) (b := outerChartSpace j S.w) (hS.T₁ j)
    (S.T₀ j / ε) (outerChartIndex m I) z
  rw [outerChartSplitSum_index m I z (a := S.T₁ j)] at h
  rw [outerChartWord_mul (ha j) (contDiff_outerChartSpace hS.w j), word_space hS.w]
  unfold outerChartSplitSum at h
  linear_combination h

private theorem word_flux (hS : S.Smooth) (m : ℕ) (I : Fin l → BootLetter) (z) :
    outerChartWord (outerChartLetter ε) (outerChartIndex m I)
      (fun q ↦ S.d q / (2 * ε) * ∑ j, ∑ v, η j v * outerChartSpace j (S.p v) q) z =
      S.d z / (2 * ε) * (∑ j, ∑ v, η j v *
        outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) (S.p v)) z) +
      1 / (2 * ε) * ∑ j, ∑ v, η j v *
        outerChartSplitSum (outerChartLetter ε) (outerChartIndex m I) S.d (outerChartSpace j (S.p v)) z := by
  have hd (j v) : ContDiff ℝ ∞ fun q ↦ S.d q * outerChartSpace j (S.p v) q :=
    hS.d.mul (contDiff_outerChartSpace (hS.p v) j)
  have he : (fun q ↦ S.d q / (2 * ε) * ∑ j, ∑ v, η j v * outerChartSpace j (S.p v) q) =
      fun q ↦ ∑ j, ∑ v, η j v / (2 * ε) * (S.d q * outerChartSpace j (S.p v) q) := by
    funext q
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [he, outerChartWord_sum _ fun j ↦ ContDiff.sum fun v _ ↦ contDiff_const.mul (hd j v)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [outerChartWord_sum _ fun v ↦ contDiff_const.mul (hd j v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [outerChartWord_const_mul _ (hd j v), outerChartWord_mul hS.d (contDiff_outerChartSpace (hS.p v) j),
    word_space (hS.p v)]
  unfold outerChartSplitSum
  ring

/-- The velocity equation of (4.29), with every commutator explicit. -/
theorem Solves.word_velocity (h : S.Solves ε η Ω) (hS : S.Smooth) (hΩ : IsOpen Ω) (m : ℕ)
    (I : Fin l → BootLetter) {z : OuterChartPoint} (hz : z ∈ Ω) :
    let W := fun J : Fin l → BootLetter ↦ outerChartWord (outerChartLetter ε) (outerChartIndex m J) S.w
    S.A z * outerChartTime (W I) z + (∑ j, (S.T₀ j / ε + S.T₁ j z) * outerChartSpace j (W I) z) +
      S.d z / (2 * ε) * (∑ j, ∑ v, η j v *
        outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) (S.p v)) z) +
      (m * outerChartTime S.A z * W I z + (S.c₀ z * W I z + ∑ J, S.slope I J z * W J z)) =
      S.velocitySource ε η m I z := by
  intro W
  have hA := hS.A.mul (contDiff_outerChartTime hS.w)
  have hT : ContDiff ℝ ∞ fun q ↦ ∑ j, (S.T₀ j / ε + S.T₁ j q) * outerChartSpace j S.w q :=
    ContDiff.sum fun j _ ↦ (contDiff_const.add (hS.T₁ j)).mul (contDiff_outerChartSpace hS.w j)
  have hP : ContDiff ℝ ∞ fun q ↦ S.d q / (2 * ε) * ∑ j, ∑ v, η j v * outerChartSpace j (S.p v) q :=
    (hS.d.div_const _).mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun v _ ↦
      contDiff_const.mul (contDiff_outerChartSpace (hS.p v) j))
  have hc₀ := hS.c₀.mul hS.w
  have hc₁ := hS.c₁.mul hS.w
  have e : EqOn (fun q ↦ ((((S.A q * outerChartTime S.w q) +
      ∑ j, (S.T₀ j / ε + S.T₁ j q) * outerChartSpace j S.w q) +
      S.d q / (2 * ε) * ∑ j, ∑ v, η j v * outerChartSpace j (S.p v) q) +
      S.c₀ q * S.w q) + S.c₁ q * S.w q) S.f Ω := fun q hq ↦ by
    have hv := h.velocity q hq
    change _ = _
    linear_combination hv
  have hw := outerChartWord_congr_of_isOpen (δ := outerChartLetter ε) hΩ e (outerChartIndex m I) hz
  rw [outerChartWord_add (((hA.add hT).add hP).add hc₀) hc₁, outerChartWord_add ((hA.add hT).add hP) hc₀,
    outerChartWord_add (hA.add hT) hP, outerChartWord_add hA hT] at hw
  have e₁ := outerChartSplitSum_index (δ := outerChartLetter ε) (a := S.A) (b := outerChartTime S.w) m I z
  have e₂ := word_transport (ε := ε) hS m I z
  have e₃ := word_flux (ε := ε) (η := η) hS m I z
  rw [radial_term hS.w] at e₁
  unfold outerChartSplitSum at e₁
  simp only [e₂, e₃, outerChartWord_mul hS.A (contDiff_outerChartTime hS.w), outerChartWord_mul hS.c₀ hS.w,
    word_time hS.w (outerChartIndex m I)] at hw
  unfold velocitySource velocityRest
  have e₄ : ∑ k, inwardTraceDirectional (outerChartLetter ε (some (I k))) S.A z *
      outerChartWord (outerChartLetter ε) (outerChartIndexErase m I k) (outerChartTime S.w) z =
      ∑ k, outerChartSpace (I k) S.A z *
        outerChartWord (outerChartLetter ε) (outerChartIndexErase m I k) (outerChartTime S.w) z := rfl
  rw [e₄] at e₁
  unfold outerChartSplitSum at hw ⊢
  linear_combination hw - e₁

/-- The gradient equation of (4.29), with every commutator explicit. -/
theorem Solves.word_gradient (h : S.Solves ε η Ω) (hS : S.Smooth) (hΩ : IsOpen Ω) (m : ℕ)
    (I : Fin l → BootLetter) (v : Fin 2) {z : OuterChartPoint} (hz : z ∈ Ω) :
    outerChartTime (outerChartWord (outerChartLetter ε) (outerChartIndex m I) (S.p v)) z +
      S.d z / (2 * ε) * ∑ j, η j v *
        outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.w) z =
      S.gradientSource ε η m I v z := by
  have hdw := hS.d.mul hS.w
  have hs (j) : ContDiff ℝ ∞ (outerChartSpace j fun q ↦ S.d q * S.w q) := contDiff_outerChartSpace hdw j
  have e : EqOn (fun q ↦ outerChartTime (S.p v) q + ∑ j, η j v / (2 * ε) *
      outerChartSpace j (fun q ↦ S.d q * S.w q) q) (fun _ ↦ 0) Ω := fun q hq ↦ by
    have hv := h.gradient q hq v
    change _ = (0 : ℝ)
    rw [← hv, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hw := outerChartWord_congr_of_isOpen (δ := outerChartLetter ε) hΩ e (outerChartIndex m I) hz
  have hzero : outerChartWord (outerChartLetter ε) (outerChartIndex m I)
      (fun _ : OuterChartPoint ↦ (0 : ℝ)) z = 0 := by
    rcases eq_or_ne (outerChartIndex m I) [] with h₀ | h₀
    · rw [h₀, outerChartWord_nil]
    · rw [outerChartWord_const 0 h₀]
  rw [hzero, outerChartWord_add (contDiff_outerChartTime (hS.p v))
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (hs j)),
    outerChartWord_sum _ fun j ↦ contDiff_const.mul (hs j)] at hw
  have hj (j : BootLetter) : outerChartWord (outerChartLetter ε) (outerChartIndex m I)
      (fun q ↦ η j v / (2 * ε) * outerChartSpace j (fun q ↦ S.d q * S.w q) q) z =
      S.d z / (2 * ε) * (η j v *
        outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.w) z) +
      1 / (2 * ε) * (η j v *
        outerChartSplitSum (outerChartLetter ε) (some j :: outerChartIndex m I) S.d S.w z) := by
    rw [outerChartWord_const_mul _ (hs j), word_space hdw]
    have hm := congrFun (outerChartWord_mul (δ := outerChartLetter ε) hS.d hS.w
      (some j :: outerChartIndex m I)) z
    unfold outerChartSplitSum
    change η j v / (2 * ε) * outerChartSpace j
      (outerChartWord (outerChartLetter ε) (outerChartIndex m I) fun q ↦ S.d q * S.w q) z = _
    change outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) fun q ↦ S.d q * S.w q) z =
      S.d z * outerChartSpace j (outerChartWord (outerChartLetter ε) (outerChartIndex m I) S.w) z + _ at hm
    rw [hm]
    ring
  have htime : outerChartWord (outerChartLetter ε) (outerChartIndex m I) (outerChartTime (S.p v)) =
      outerChartTime (outerChartWord (outerChartLetter ε) (outerChartIndex m I) (S.p v)) :=
    outerChartWord_directional (hS.p v) _ _
  simp only [hj, htime, Finset.sum_add_distrib, ← Finset.mul_sum] at hw
  unfold gradientSource
  linear_combination hw

end OuterChartSystem

end NLW

module

public import NLW.Radial.JoinedPhysicalCompletion

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The commutator of the radial average with a nonlocal pairing multiplier

Section 5.4, (5.36), the bound of `[Π_τ, S₀] ∂ₓ` (`[Π_ς, 𝒬] ∂_z` in the paper). The argument is that
of Lemma B.1(ii), for the radial average: write the commutator with a translation `T_v` as `(T_v S₀
T_{-v} - S₀) T_v`; the parenthesis has norm `O(|v|)` with derivative `O(1)` given by `[∂ₓ, S₀]`;
integrate by parts in `v` on the translated derivative of the input.

Everything here is for an arbitrary bounded operator, *not* a fibrewise multiplier, so it applies to
the nonlocal `S₀ = D_x M₀ D_x` (`𝒬` in the paper) once its translation derivative `[∂ₓ, S₀]` is
bounded (Lemma 5.5).

* `norm_transConj_sub_le`: an operator-norm translation derivative at `0` gives
  `‖T_v A T_{-v} - A‖ ≤ ‖A'‖ |v|` for all `v`.
* `norm_transKernel_comm_deriv_le`: for a `C¹` compactly supported profile,
  `‖[K_τ, A] u'‖ ≤ ‖A'‖ (∫ ‖ψ'(v)‖ |v| + ‖ψ(v)‖) ‖u‖` uniformly in `τ ≠ 0`, where `u'` is
  the strong translation derivative of `u`. This is stated for any strongly continuous
  isometric translation group on a Banach space.
* `norm_pairShellAverage_comm_deriv_le`: the same on the shell `L²(s; V)` for the zero
  extension average `R K_τ E`. The endpoint terms are treated honestly: the input
  derivative is the derivative of the *zero extension* (so `u` vanishes at the ends),
  and the multiplier enters only through `E S₀ R`, whose translation derivative exists
  only under the hypothesis `hS` (no support separation from the ends is assumed).

* `norm_joinedPairShellAverage_comm_deriv_le`: the shell statement on the flux slot space
  `JoinedPhysicalShellScalarL2 a b S`, with `s = Ioc a b`.

Not done here: the concrete `S₀ = D_x M₀ D_x` of Lemma 5.5 (Fourier multipliers on the angular
charts) is not constructed, so its boundedness, symmetry and the translation derivative `hS` remain
inputs.

The averages here are exposed copies of the radial averages of
`NLW.Radial.JoinedShellAverages` (same formula `R ∫ k(v) T_{τ v} E dv`); that module
does not expose its definitions, so the two cannot be identified from outside it.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal NNReal symmDiff

namespace NLW

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ → E →L[ℝ] E)

/-- The conjugate `T_t A T_{-t}` of an operator by a translation group `T`. -/
@[expose] noncomputable def transConj (A : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (T t).comp (A.comp (T (-t)))

variable {T}

theorem transConj_apply_translate (hadd : ∀ t v w, T t (T v w) = T (t + v) w)
    (hzero : ∀ w, T 0 w = w) (A : E →L[ℝ] E) (t : ℝ) (w : E) :
    transConj T A t (T t w) = T t (A w) := by
  simp only [transConj, ContinuousLinearMap.comp_apply, hadd, neg_add_cancel, hzero]

theorem transConj_zero (hzero : ∀ w, T 0 w = w) (A : E →L[ℝ] E) : transConj T A 0 = A := by
  ext1 w
  simp only [transConj, ContinuousLinearMap.comp_apply, neg_zero, hzero]

theorem transConj_transConj (hadd : ∀ t v w, T t (T v w) = T (t + v) w) (A : E →L[ℝ] E)
    (t s : ℝ) : transConj T (transConj T A s) t = transConj T A (t + s) := by
  ext1 w
  simp only [transConj, ContinuousLinearMap.comp_apply, hadd, neg_add_rev]

theorem norm_transConj_le (hnorm : ∀ t w, ‖T t w‖ = ‖w‖) (A : E →L[ℝ] E) (t : ℝ) :
    ‖transConj T A t‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w => ?_
  change ‖T t (A (T (-t) w))‖ ≤ ‖A‖ * ‖w‖
  rw [hnorm]
  refine (A.le_opNorm _).trans ?_
  rw [hnorm]

/-- A strong translation derivative at `0` propagates to every point. -/
theorem hasDerivAt_translate (hadd : ∀ t v w, T t (T v w) = T (t + v) w) {u u' : E}
    (hu : HasDerivAt (fun t : ℝ => T t u) u' 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => T s u) (T t u') t := by
  have h0 : HasDerivAt (fun s : ℝ => T s u) u' (t - t) := by rwa [sub_self]
  have h := (T t).hasFDerivAt.comp_hasDerivAt t (h0.comp_sub_const t t)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change T s u = T t (T (s - t) u)
  rw [hadd, add_sub_cancel]

/-- The translation derivative `[∂ₓ, A]` at `0` gives the derivative everywhere. -/
theorem hasDerivAt_transConj (hadd : ∀ t v w, T t (T v w) = T (t + v) w)
    {A A' : E →L[ℝ] E} (hA : HasDerivAt (transConj T A) A' 0) (t : ℝ) :
    HasDerivAt (transConj T A) (transConj T A' t) t := by
  have h0 : HasDerivAt (transConj T A) A' (t - t) := by rwa [sub_self]
  have h := (hasDerivAt_const t (T t)).clm_comp
    ((h0.comp_sub_const t t).clm_comp (hasDerivAt_const t (T (-t))))
  convert h using 1
  · funext s
    rw [← add_sub_cancel t s, ← transConj_transConj hadd, add_sub_cancel]
    rfl
  · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add]
    rfl

/-- Lemma B.1(ii), for the radial average: the parenthesis `T_v A T_{-v} - A` has norm `O(|v|)`. -/
theorem norm_transConj_sub_le (hadd : ∀ t v w, T t (T v w) = T (t + v) w)
    (hzero : ∀ w, T 0 w = w) (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    {A A' : E →L[ℝ] E} (hA : HasDerivAt (transConj T A) A' 0) (v : ℝ) :
    ‖transConj T A v - A‖ ≤ ‖A'‖ * |v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := transConj T A)
    (f' := fun t => transConj T A' t) (C := ‖A'‖) (s := univ) (x := 0) (y := v)
    (fun t _ => (hasDerivAt_transConj hadd hA t).hasDerivWithinAt)
    (fun t _ => norm_transConj_le hnorm A' t) convex_univ (mem_univ _) (mem_univ _)
  rwa [transConj_zero hzero, sub_zero, Real.norm_eq_abs] at h

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem integrable_transKernel (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) {ψ : ℝ → ℝ} (hψ : Integrable ψ) (τ : ℝ)
    (u : E) : Integrable (fun v : ℝ => ψ v • T (τ * v) u) := by
  have hm := hψ.aestronglyMeasurable.smul
    ((hcont u).comp ((continuous_const (y := τ)).mul continuous_id)).aestronglyMeasurable
  refine (integrable_norm_iff hm).mp ?_
  change Integrable (fun v => ‖ψ v • T (τ * v) u‖)
  simpa only [norm_smul, hnorm] using hψ.norm.mul_const ‖u‖

/-- The kernel average `K_τ u = ∫ ψ(v) T_{τ v} u dv`. -/
@[expose] noncomputable def transKernel (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) (ψ : ℝ → ℝ) (hψ : Integrable ψ) (τ : ℝ) :
    E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ v : ℝ, ψ v • T (τ * v) u
      map_add' := fun u w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_transKernel hnorm hcont hψ τ u)
          (integrable_transKernel hnorm hcont hψ τ w)
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, map_smul, smul_comm (ψ _) c, integral_smul] }
    (∫ v : ℝ, ‖ψ v‖) fun u => calc
      ‖∫ v : ℝ, ψ v • T (τ * v) u‖ ≤ ∫ v : ℝ, ‖ψ v • T (τ * v) u‖ :=
        norm_integral_le_integral_norm _
      _ = (∫ v : ℝ, ‖ψ v‖) * ‖u‖ := by
        simp only [norm_smul, hnorm, integral_mul_const]

omit [CompleteSpace E] in
theorem transKernel_apply (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) (ψ : ℝ → ℝ) (hψ : Integrable ψ) (τ : ℝ)
    (u : E) : transKernel hnorm hcont ψ hψ τ u = ∫ v : ℝ, ψ v • T (τ * v) u := rfl

omit [CompleteSpace E] in
/-- Young's bound for the kernel average. -/
theorem norm_transKernel_le (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) (ψ : ℝ → ℝ) (hψ : Integrable ψ) (τ : ℝ) :
    ‖transKernel hnorm hcont ψ hψ τ‖ ≤ ∫ v : ℝ, ‖ψ v‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

/-- The commutator with the average as an integral of translation commutators,
`[K_τ, A] w = ∫ ψ(v) (T_{τv} A T_{-τv} - A) T_{τv} w dv`. -/
theorem transKernel_comm_apply (hadd : ∀ t v w, T t (T v w) = T (t + v) w)
    (hzero : ∀ w, T 0 w = w) (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) (ψ : ℝ → ℝ) (hψ : Integrable ψ) (τ : ℝ)
    (A : E →L[ℝ] E) (w : E) :
    transKernel hnorm hcont ψ hψ τ (A w) - A (transKernel hnorm hcont ψ hψ τ w) =
      ∫ v : ℝ, ψ v • (transConj T A (τ * v) - A) (T (τ * v) w) := by
  rw [transKernel_apply, transKernel_apply,
    ← A.integral_comp_comm (integrable_transKernel hnorm hcont hψ τ w),
    ← integral_sub (integrable_transKernel hnorm hcont hψ τ (A w))
      (A.integrable_comp (integrable_transKernel hnorm hcont hψ τ w))]
  congr 1
  funext v
  change _ = ψ v • (transConj T A (τ * v) (T (τ * v) w) - A (T (τ * v) w))
  rw [transConj_apply_translate hadd hzero, map_smul, smul_sub]

/-- Section 5.4, (5.36), the bound of `[Π_τ, S₀] ∂ₓ`: for a nonlocal operator `A` with bounded
translation derivative `A' = [∂ₓ, A]`, the commutator of the average with `A`, applied to a
translation derivative `u'` of `u`, is bounded by `‖u‖` uniformly in the width `τ ≠ 0`. The argument
is that of Lemma B.1(ii): write `[T_v, A] = (T_v A T_{-v} - A) T_v` and integrate by parts in `v`.
-/
theorem norm_transKernel_comm_deriv_le (hadd : ∀ t v w, T t (T v w) = T (t + v) w)
    (hzero : ∀ w, T 0 w = w) (hnorm : ∀ t w, ‖T t w‖ = ‖w‖)
    (hcont : ∀ w, Continuous fun v : ℝ => T v w) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0) {A A' : E →L[ℝ] E}
    (hA : HasDerivAt (transConj T A) A' 0) {u u' : E}
    (hu : HasDerivAt (fun t : ℝ => T t u) u' 0) :
    ‖transKernel hnorm hcont ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ (A u') -
        A (transKernel hnorm hcont ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u')‖ ≤
      ‖A'‖ * (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ := by
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hdψ : ∀ v, HasDerivAt ψ (deriv ψ v) v := fun v => (hψ.differentiable one_ne_zero v).hasDerivAt
  let g : ℝ → E := fun v => T (τ * v) u
  let g' : ℝ → E := fun v => τ • T (τ * v) u'
  have hg : ∀ v, HasDerivAt g (g' v) v := by
    intro v
    have h := (hasDerivAt_translate hadd hu (τ * v)).scomp v ((hasDerivAt_id v).const_mul τ)
    simpa only [Function.comp_def, id, mul_one, g, g'] using h
  let F : ℝ → E →L[ℝ] E := fun v => transConj T A (τ * v) - A
  have hF : ∀ v, HasDerivAt F (τ • transConj T A' (τ * v)) v := by
    intro v
    have h := (hasDerivAt_transConj hadd hA (τ * v)).scomp v ((hasDerivAt_id v).const_mul τ)
    simpa only [Function.comp_def, id, mul_one, F] using h.sub_const A
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun v => (hF v).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun v => (hg v).continuousAt
  have hg'c : Continuous g' :=
    continuous_const.smul ((hcont u').comp (continuous_const.mul continuous_id))
  let Φ : ℝ → E →L[ℝ] E := fun v => ψ v • F v
  let Φ' : ℝ → E →L[ℝ] E := fun v => ψ v • (τ • transConj T A' (τ * v)) + deriv ψ v • F v
  have hΦ : ∀ v, HasDerivAt Φ (Φ' v) v := fun v => (hdψ v).smul (hF v)
  let L : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  have i1 : Integrable (fun x => L (Φ x) (g' x)) := by
    have h : Integrable (fun x => ψ x • F x (g' x)) :=
      (hψ.continuous.smul (hFc.clm_apply hg'c)).integrable_of_hasCompactSupport
        (hψc.smul_right (f' := fun x => F x (g' x)))
    exact h
  have i3 : Integrable (fun x => L (Φ x) (g x)) := by
    have h : Integrable (fun x => ψ x • F x (g x)) :=
      (hψ.continuous.smul (hFc.clm_apply hgc)).integrable_of_hasCompactSupport
        (hψc.smul_right (f' := fun x => F x (g x)))
    exact h
  have e2 : ∀ x, L (Φ' x) (g x) = ψ x • (τ • T (τ * x) (A' u)) + deriv ψ x • F x (g x) := by
    intro x
    change ψ x • (τ • transConj T A' (τ * x) (T (τ * x) u)) + deriv ψ x • F x (g x) = _
    rw [transConj_apply_translate hadd hzero]
  have i2 : Integrable (fun x => L (Φ' x) (g x)) := by
    have h₁ : Integrable (fun x => ψ x • (τ • T (τ * x) (A' u))) :=
      (hψ.continuous.smul (continuous_const.smul ((hcont (A' u)).comp
        (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport
        (hψc.smul_right (f' := fun x => τ • T (τ * x) (A' u)))
    have h₂ : Integrable (fun x => deriv ψ x • F x (g x)) :=
      (hψ'.smul (hFc.clm_apply hgc)).integrable_of_hasCompactSupport
        (hψc.deriv.smul_right (f' := fun x => F x (g x)))
    exact (h₁.add h₂).congr (Eventually.of_forall fun x => (e2 x).symm)
  have hibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := L) (u := Φ)
    (v := g) (u' := Φ') (v' := g') (fun x _ => hΦ x) (fun x _ => hg x) i1 i2 i3
  let hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  let C := transKernel hnorm hcont ψ hi τ (A u') - A (transKernel hnorm hcont ψ hi τ u')
  have hl : (∫ x, L (Φ x) (g' x)) = τ • C := by
    change _ = τ • (transKernel hnorm hcont ψ hi τ (A u') - A (transKernel hnorm hcont ψ hi τ u'))
    rw [transKernel_comm_apply hadd hzero hnorm hcont, ← integral_smul]
    congr 1
    funext x
    change ψ x • F x (τ • T (τ * x) u') = τ • (ψ x • F x (T (τ * x) u'))
    rw [map_smul, smul_comm]
  have hb : ∀ x, ‖L (Φ' x) (g x)‖ ≤
      |τ| * (‖A'‖ * ‖u‖) * (‖deriv ψ x‖ * |x| + ‖ψ x‖) := by
    intro x
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, hnorm, Real.norm_eq_abs τ]
    have h₁ : ‖A' u‖ ≤ ‖A'‖ * ‖u‖ := A'.le_opNorm u
    have h₂ : ‖F x (g x)‖ ≤ ‖A'‖ * (|τ| * |x|) * ‖u‖ := calc
      ‖F x (g x)‖ ≤ ‖F x‖ * ‖g x‖ := (F x).le_opNorm _
      _ ≤ (‖A'‖ * |τ * x|) * ‖u‖ := by
        gcongr
        · exact norm_transConj_sub_le hadd hzero hnorm hA (τ * x)
        · exact (hnorm _ _).le
      _ = ‖A'‖ * (|τ| * |x|) * ‖u‖ := by rw [abs_mul]
    calc ‖ψ x‖ * (|τ| * ‖A' u‖) + ‖deriv ψ x‖ * ‖F x (g x)‖ ≤
        ‖ψ x‖ * (|τ| * (‖A'‖ * ‖u‖)) + ‖deriv ψ x‖ * (‖A'‖ * (|τ| * |x|) * ‖u‖) := by
          gcongr
      _ = |τ| * (‖A'‖ * ‖u‖) * (‖deriv ψ x‖ * |x| + ‖ψ x‖) := by ring
  have hbi : Integrable (fun x : ℝ => |τ| * (‖A'‖ * ‖u‖) * (‖deriv ψ x‖ * |x| + ‖ψ x‖)) := by
    have h : Integrable (fun x : ℝ => ‖deriv ψ x‖ * |x| + ‖ψ x‖) :=
      ((hψ'.norm.mul continuous_abs).add hψ.continuous.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.add (hψc.deriv.norm.mul_right (f' := fun x : ℝ => |x|)) hψc.norm)
    exact h.const_mul _
  have hmain : |τ| * ‖C‖ ≤ |τ| * (‖A'‖ * ‖u‖) * ∫ x : ℝ, (‖deriv ψ x‖ * |x| + ‖ψ x‖) := calc
    |τ| * ‖C‖ = ‖τ • C‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖∫ x, L (Φ' x) (g x)‖ := by rw [← hl, hibp, norm_neg]
    _ ≤ ∫ x, ‖L (Φ' x) (g x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |τ| * (‖A'‖ * ‖u‖) * (‖deriv ψ x‖ * |x| + ‖ψ x‖) :=
      integral_mono i2.norm hbi hb
    _ = _ := integral_const_mul _ _
  exact le_of_mul_le_mul_left (hmain.trans_eq (by ring)) (abs_pos.mpr hτ)

end Group

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "H" => Lp V 2 (volume : Measure ℝ)

/-- Translation on `L²(ℝ; V)`: `(T_v u)(x) = u (x + v)`. -/
@[expose] noncomputable def pairTranslate (v : ℝ) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x + v)
    (measurePreserving_add_right volume v)).toContinuousLinearMap

theorem pairTranslate_apply_add (t v : ℝ) (u : H) :
    pairTranslate t (pairTranslate v u) = pairTranslate (t + v) u := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    ((measurePreserving_add_right volume v).comp (measurePreserving_add_right volume t)),
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (t + v))] with x h₁ h₂
  exact h₁.trans ((congrArg u (add_assoc x t v)).trans h₂.symm)

theorem pairTranslate_zero_apply (u : H) : pairTranslate 0 u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (0 : ℝ))]
    with x hx
  exact hx.trans (congrArg u (add_zero x))

theorem norm_pairTranslate_apply (v : ℝ) (u : H) : ‖pairTranslate v u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x + v)
    (measurePreserving_add_right volume v)).norm_map u

-- Mathlib's ContinuousPreimage argument for Lebesgue translations (as in
-- `NLW.Radial.JoinedShellAverages`, where it is private).
private theorem tendsto_pairTranslate_symmDiff {g : ℝ → C(ℝ, ℝ)} (hg : Continuous g)
    (hm : ∀ v, MeasurePreserving (g v) volume volume) (v : ℝ)
    {s : Set ℝ} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) :
    Tendsto (fun a => volume ((g a ⁻¹' s) ∆ (g v ⁻¹' s))) (𝓝 v) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hso : IsOpen s generalizing s ε
  · have hp : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    obtain ⟨U, hUo, hU, hUs⟩ := hs.exists_isOpen_symmDiff_lt hfin hp.ne'
    have hmU := hUo.measurableSet.nullMeasurableSet (μ := (volume : Measure ℝ))
    filter_upwards [this hmU hU.ne _ hp hUo] with a ha
    have h1 := measure_symmDiff_le (μ := volume) (g a ⁻¹' s) (g a ⁻¹' U) (g v ⁻¹' s)
    have h2 := measure_symmDiff_le (μ := volume) (g a ⁻¹' U) (g v ⁻¹' U) (g v ⁻¹' s)
    refine h1.trans ((add_le_add_right h2 _).trans ?_)
    rw [← preimage_symmDiff, (hm a).measure_preimage (hs.symmDiff hmU), symmDiff_comm s U,
      ← preimage_symmDiff, (hm v).measure_preimage (hmU.symmDiff hs)]
    exact (add_le_add hUs.le (add_le_add ha hUs.le)).trans (by simp [← add_assoc])
  have hfin' : volume (g v ⁻¹' s) ≠ ∞ := by rwa [(hm v).measure_preimage hs]
  obtain ⟨K, hK, hKco, hKcl, hKμ⟩ :=
    ((hm v).measurable hso.measurableSet).exists_isCompact_isClosed_sdiff_lt hfin'
      (show ε / 2 ≠ 0 by simp [hε.ne'])
  filter_upwards [ContinuousMap.tendsto_nhds_compactOpen.mp (hg.tendsto v) K hKco s hso hK] with a ha
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ K _).trans ?_
  rw [symmDiff_of_ge ha.subset_preimage, symmDiff_of_le hK]
  refine add_le_add ?_ hKμ.le
  have hKt := ne_top_of_le_ne_top hfin' (measure_mono hK)
  rw [measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet ha.subset_preimage hKt,
    (hm a).measure_preimage hs, ← (hm v).measure_preimage hs,
    ← measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet hK hKt]
  exact hKμ.le

/-- Translations act strongly continuously on `L²(ℝ; V)`. -/
theorem continuous_pairTranslate (u : H) : Continuous fun v : ℝ => pairTranslate v u := by
  let g (v : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + v, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × ℝ => p.2 + p.1
    exact continuous_snd.add continuous_fst)
  let F (p : H × ℝ) := pairTranslate p.2 p.1
  have hF : Continuous F := by
    refine continuous_prod_of_dense_continuous_lipschitzWith F 1
      (Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) ?_
      (fun v => LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
          norm_pairTranslate_apply])
    intro f hf
    lift f to Lp.simpleFunc V 2 (volume : Measure ℝ) using hf
    induction f using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
    | add hfp hgp _ ihf ihg =>
      simpa only [F, AddSubgroup.coe_add, map_add, Pi.add_def] using ihf.add ihg
    | @indicatorConst c s hs hνs =>
      change Continuous fun v : ℝ => Lp.compMeasurePreserving (fun x : ℝ => x + v)
        (measurePreserving_add_right volume v) (↑(Lp.simpleFunc.indicatorConst 2 hs hνs.ne c) : H)
      simp only [Lp.simpleFunc.coe_indicatorConst, Lp.indicatorConstLp_compMeasurePreserving]
      exact continuous_indicatorConstLp_set (p := 2) (by norm_num) fun v =>
        tendsto_pairTranslate_symmDiff hg (measurePreserving_add_right volume) v
          hs.nullMeasurableSet hνs.ne
  exact hF.comp (continuous_const.prodMk continuous_id)

end Line

section Shell

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (s : Set ℝ) (hs : MeasurableSet s)

local notation "H" => Lp V 2 (volume : Measure ℝ)
local notation "Hs" => Lp V 2 (Measure.restrict (volume : Measure ℝ) s)
local notation "Res" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s

include hs in
omit [InnerProductSpace ℝ V] in
theorem memLp_pairZeroExtend (u : Hs) :
    MemLp (s.indicator u) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp u)

include hs in
omit [InnerProductSpace ℝ V] in
theorem pairZeroExtend_ae (u : Hs) :
    (memLp_pairZeroExtend s hs u).toLp (s.indicator u) =ᵐ[volume] s.indicator u :=
  MemLp.coeFn_toLp _

include hs in
/-- Zero extension from the shell to the line, an isometry. -/
@[expose] noncomputable def pairZeroExtend : Hs →ₗᵢ[ℝ] H where
  toFun u := (memLp_pairZeroExtend s hs u).toLp (s.indicator u)
  map_add' u w := by
    apply Lp.ext
    filter_upwards [pairZeroExtend_ae s hs (u + w), pairZeroExtend_ae s hs u,
      pairZeroExtend_ae s hs w, Lp.coeFn_add ((memLp_pairZeroExtend s hs u).toLp _)
        ((memLp_pairZeroExtend s hs w).toLp _),
      (ae_restrict_iff' hs).1 (Lp.coeFn_add u w)] with x h₁ h₂ h₃ h₄ h₅
    change _ = _ at h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      exact h₅ hx
    · simp [hx]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [pairZeroExtend_ae s hs (c • u), pairZeroExtend_ae s hs u,
      Lp.coeFn_smul c ((memLp_pairZeroExtend s hs u).toLp _),
      (ae_restrict_iff' hs).1 (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      exact h₄ hx
    · simp [hx]
  norm_map' u := by
    change ‖(memLp_pairZeroExtend s hs u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

/-- Restriction undoes zero extension. -/
theorem pairRestrict_zeroExtend (u : Hs) : Res (pairZeroExtend s hs u) = u := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s (pairZeroExtend s hs u),
    ae_mono (Measure.restrict_le_self) (pairZeroExtend_ae s hs u), ae_restrict_mem hs]
    with x h₁ h₂ hx
  exact h₁.trans (h₂.trans (indicator_of_mem hx _))

/-- Section 5.4: the radial average `Π_τ = R K_τ E` on the shell, with zero extension `E` and
restriction `R`. -/
@[expose] noncomputable def pairShellAverage (ψ : ℝ → ℝ) (hψ : Integrable ψ) (τ : ℝ) :
    Hs →L[ℝ] Hs :=
  (Res).comp ((transKernel (norm_pairTranslate_apply (V := V)) continuous_pairTranslate ψ hψ τ).comp
    (pairZeroExtend s hs).toContinuousLinearMap)

variable [CompleteSpace V]

/-- Section 5.4, (5.36), the bound of `[Π_τ, S₀] ∂ₓ`, for a nonlocal multiplier `S₀` on the shell.
The hypothesis `hS` says that the zero-extended operator `E S₀ R` has the operator-norm translation
derivative `E S₀' R`, i.e. `[∂ₓ, S₀] = S₀'`. No end-separation of the support of `S₀` is assumed;
`hS` itself is the assumption, and it is what is needed for the sharp cutoff of `R` not to spoil the
derivative. The hypothesis `hu` says that `u'` is the derivative of the zero extension of `u`, so
the endpoint boundary terms vanish. The bound is uniform in the width `τ ≠ 0`. -/
theorem norm_pairShellAverage_comm_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0) (S₀ S₀' : Hs →L[ℝ] Hs)
    (hS : HasDerivAt (transConj (pairTranslate (V := V))
        ((pairZeroExtend s hs).toContinuousLinearMap.comp (S₀.comp Res)))
      ((pairZeroExtend s hs).toContinuousLinearMap.comp (S₀'.comp Res)) 0)
    {u u' : Hs}
    (hu : HasDerivAt (fun t : ℝ => pairTranslate t (pairZeroExtend s hs u))
      (pairZeroExtend s hs u') 0) :
    ‖pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ (S₀ u') -
        S₀ (pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u')‖ ≤
      ‖S₀'‖ * (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ := by
  let Ecl := (pairZeroExtend (V := V) s hs).toContinuousLinearMap
  let K := transKernel (norm_pairTranslate_apply (V := V)) continuous_pairTranslate ψ
    (hψ.continuous.integrable_of_hasCompactSupport hψc) τ
  have hRE : ∀ w : Hs, Res (Ecl w) = w := pairRestrict_zeroExtend s hs
  have key : pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ (S₀ u') -
      S₀ (pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u') =
      Res (K (Ecl (S₀ (Res (Ecl u'))))) - Res (Ecl (S₀ (Res (K (Ecl u'))))) := by
    rw [hRE, hRE]
    rfl
  have hline := norm_transKernel_comm_deriv_le (pairTranslate_apply_add (V := V))
    pairTranslate_zero_apply norm_pairTranslate_apply continuous_pairTranslate hψ hψc hτ hS hu
  have hRes : ∀ x : H, ‖Res x‖ ≤ ‖x‖ := fun x => norm_Lp_toLp_restrict_le s x
  have hResn : ‖(Res)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact hRes x
  have hEn : ‖Ecl‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hA' : ‖Ecl.comp (S₀'.comp Res)‖ ≤ ‖S₀'‖ := calc
    ‖Ecl.comp (S₀'.comp Res)‖ ≤ ‖Ecl‖ * (‖S₀'‖ * ‖(Res)‖) :=
      (Ecl.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (S₀'.opNorm_comp_le _) (norm_nonneg _))
    _ ≤ 1 * (‖S₀'‖ * 1) := by gcongr
    _ = ‖S₀'‖ := by ring
  have hEu : ‖pairZeroExtend s hs u‖ = ‖u‖ := (pairZeroExtend s hs).norm_map u
  have hI : 0 ≤ ∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖) := integral_nonneg fun _ => by positivity
  rw [key, ← map_sub]
  refine (hRes _).trans (hline.trans ?_)
  rw [hEu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hI) (norm_nonneg _)

end Shell

section Joined

variable {a b S : ℝ}

local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.36), the bound of `[Π_τ, S₀] ∂ₓ` on the flux slot space
`JoinedPhysicalShellScalarL2 a b S` of `joinedFluxSlot`, for the radial average with zero extension
on `Ioc a b`. -/
theorem norm_joinedPairShellAverage_comm_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0) (S₀ S₀' : Hx →L[ℝ] Hx)
    (hS : HasDerivAt (transConj (pairTranslate (V := Vx))
        ((pairZeroExtend (Ioc a b) measurableSet_Ioc).toContinuousLinearMap.comp
          (S₀.comp (LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)))))
      ((pairZeroExtend (Ioc a b) measurableSet_Ioc).toContinuousLinearMap.comp
          (S₀'.comp (LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)))) 0)
    {u u' : Hx}
    (hu : HasDerivAt (fun t : ℝ => pairTranslate t (pairZeroExtend (Ioc a b) measurableSet_Ioc u))
      (pairZeroExtend (Ioc a b) measurableSet_Ioc u') 0) :
    ‖id (α := Hx) (pairShellAverage (V := Vx) (Ioc a b) measurableSet_Ioc ψ
          (hψ.continuous.integrable_of_hasCompactSupport hψc) τ (S₀ u')) -
        S₀ (pairShellAverage (V := Vx) (Ioc a b) measurableSet_Ioc ψ
          (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u')‖ ≤
      ‖S₀'‖ * (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ :=
  norm_pairShellAverage_comm_deriv_le (Ioc a b) measurableSet_Ioc hψ hψc hτ S₀ S₀' hS hu

end Joined

end NLW

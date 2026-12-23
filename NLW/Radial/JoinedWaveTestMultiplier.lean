module

public import NLW.Radial.JoinedPairingMultiplier
public import Mathlib.MeasureTheory.Function.Holder

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! # The radial structure of the wave test multiplier `S₀`

Lemma 5.5 and Section 5.4, (5.36). The multiplier `S₀` of the lemma (`𝒬` in the paper) is cut off in
the radial variable away from both ends of the shell. Here we construct

  `S₀ = R (χ A χ) E`

on the shell `L²(s; V)`, with zero extension `E`, restriction `R`, a `C²` compactly
supported radial cutoff `χ` with `tsupport χ ⊆ s`, and an arbitrary bounded operator `A`
on the line `L²(ℝ; V)` that commutes with `x`-translations (fibrewise angular operators
and order-zero Fourier multipliers in `x` have this property).

Caveat: the operator `D_x M₀ D_x` of Lemma 5.5 is *not* of this form: it contains radial cutoffs and
frequency shifts, so it does not commute with translations. Here `A` is only some
translation-commuting operator. An identification of `M₀` with such an `A`, or a treatment of the
difference by a bounded derivative, is not given in this file.

* `waveTestMultiplier`: the operator; `norm_waveTestMultiplier_le` (boundedness) and
  `waveTestMultiplier_symm` (symmetry when `A` is symmetric).
* `hasDerivAt_transConj_waveTestMultiplier`: the hypothesis `hS` of
  `norm_pairShellAverage_comm_deriv_le`, with `[∂ₓ, S₀] = R (χ' A χ + χ A χ') E`.
* `fibreLift`: the fibrewise lift of a bounded operator on `V`, which commutes with
  translations and is symmetric when the fibre operator is.
* `norm_joinedWaveTest_comm_deriv_le`: the instance of
  `norm_joinedPairShellAverage_comm_deriv_le` on the flux slot space.

Not done here: the concrete angular chart Fourier multiplier of order zero on the transverse space
`L²(torus × sphere)` (chart cutoffs on the sphere, Lemma 5.5) is not constructed; it enters only as
the translation-commuting operator `A`.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology InnerProductSpace ENNReal

namespace NLW

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "H" => Lp V 2 (volume : Measure ℝ)

/-- Multiplication of `L²(ℝ; V)` by an `L^∞` function, linear and continuous in the
multiplier. -/
@[expose] noncomputable def lineMulL : Lp ℝ ∞ (volume : Measure ℝ) →L[ℝ] H →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (volume : Measure ℝ) ∞ 2 2

theorem lineMulL_ae (g : Lp ℝ ∞ (volume : Measure ℝ)) (u : H) :
    lineMulL g u =ᵐ[volume] fun x => g x • u x :=
  (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) g u

theorem memLp_top_comp_add {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (t : ℝ) : MemLp (fun x => χ (x + t)) ∞ (volume : Measure ℝ) := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hc
  exact memLp_top_of_bound (hχ.comp (continuous_id.add continuous_const)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (x + t))

/-- The translated cutoff `χ(· + t)` as an `L^∞` function. -/
@[expose] noncomputable def cutoffProfile (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (t : ℝ) : Lp ℝ ∞ (volume : Measure ℝ) :=
  (memLp_top_comp_add hχ hc t).toLp _

theorem cutoffProfile_ae {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (t : ℝ) :
    cutoffProfile χ hχ hc t =ᵐ[volume] fun x => χ (x + t) :=
  (memLp_top_comp_add hχ hc t).coeFn_toLp

/-- Multiplication by the translated radial cutoff `χ(· + t)`. -/
@[expose] noncomputable def cutoffMul (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (t : ℝ) : H →L[ℝ] H :=
  lineMulL (cutoffProfile χ hχ hc t)

theorem cutoffMul_ae {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (t : ℝ)
    (u : H) : cutoffMul χ hχ hc t u =ᵐ[volume] fun x => χ (x + t) • u x := by
  filter_upwards [lineMulL_ae (cutoffProfile χ hχ hc t) u, cutoffProfile_ae hχ hc t]
    with x h1 h2
  exact h1.trans (by rw [h2])

theorem norm_cutoffMul_le {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |χ x| ≤ C) (t : ℝ) :
    ‖cutoffMul (V := V) χ hχ hc t‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cutoffMul_ae hχ hc t u] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem inner_cutoffMul {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (t : ℝ)
    (u v : H) : ⟪cutoffMul χ hχ hc t u, v⟫_ℝ = ⟪u, cutoffMul χ hχ hc t v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cutoffMul_ae hχ hc t u, cutoffMul_ae hχ hc t v] with x hu hv
  rw [hu, hv, real_inner_smul_left, real_inner_smul_right]

theorem pairTranslate_ae (t : ℝ) (u : H) : pairTranslate t u =ᵐ[volume] fun x => u (x + t) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume t)

theorem ae_eq_comp_add {W : Type*} {f g : ℝ → W} (h : f =ᵐ[volume] g) (t : ℝ) :
    (fun x => f (x + t)) =ᵐ[volume] fun x => g (x + t) :=
  (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp h

/-- Conjugating the cutoff by a translation translates the cutoff. -/
theorem transConj_cutoffMul {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (t : ℝ) : transConj pairTranslate (cutoffMul (V := V) χ hχ hc 0) t = cutoffMul χ hχ hc t := by
  ext1 w
  apply Lp.ext
  have h1 : ∀ᵐ x ∂volume, cutoffMul χ hχ hc 0 (pairTranslate (-t) w) (x + t) =
      χ (x + t + 0) • pairTranslate (-t) w (x + t) :=
    ae_eq_comp_add (cutoffMul_ae hχ hc 0 (pairTranslate (-t) w)) t
  have h2 : ∀ᵐ x ∂volume, pairTranslate (-t) w (x + t) = w (x + t + -t) :=
    ae_eq_comp_add (pairTranslate_ae (-t) w) t
  filter_upwards [pairTranslate_ae t (cutoffMul χ hχ hc 0 (pairTranslate (-t) w)), h1, h2,
    cutoffMul_ae hχ hc t w] with x h3 h4 h5 h6
  change pairTranslate t (cutoffMul χ hχ hc 0 (pairTranslate (-t) w)) x = _
  rw [h3, h4, h5, h6, add_zero, add_neg_cancel_right]

theorem transConj_pair_comp (P Q : H →L[ℝ] H) (t : ℝ) :
    transConj pairTranslate (P.comp Q) t =
      (transConj pairTranslate P t).comp (transConj pairTranslate Q t) := by
  ext1 w
  simp only [transConj, ContinuousLinearMap.comp_apply, pairTranslate_apply_add, neg_add_cancel,
    pairTranslate_zero_apply]

theorem transConj_of_comm {A : H →L[ℝ] H}
    (hA : ∀ t w, A (pairTranslate t w) = pairTranslate t (A w)) (t : ℝ) :
    transConj pairTranslate A t = A := by
  ext1 w
  change pairTranslate t (A (pairTranslate (-t) w)) = A w
  rw [← hA, pairTranslate_apply_add, add_neg_cancel, pairTranslate_zero_apply]

/-- Second order Taylor bound for a cutoff with bounded second derivative. -/
theorem norm_comp_add_taylor_le {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hχ' : Differentiable ℝ (deriv χ)) {C : ℝ} (hC : ∀ x, ‖deriv (deriv χ) x‖ ≤ C) (x t : ℝ) :
    ‖χ (x + t) - χ (x + 0) - (t - 0) • deriv χ (x + 0)‖ ≤ C * t ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlip : ∀ s, ‖deriv χ (x + s) - deriv χ x‖ ≤ C * |s| := by
    intro s
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := deriv χ)
      (f' := deriv (deriv χ)) (C := C) (s := univ) (x := x) (y := x + s)
      (fun y _ => (hχ' y).hasDerivAt.hasDerivWithinAt) (fun y _ => hC y) convex_univ
      (mem_univ _) (mem_univ _)
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at h
  let h : ℝ → ℝ := fun s => χ (x + s) - s * deriv χ x
  have hd : ∀ s, HasDerivAt h (deriv χ (x + s) - deriv χ x) s := by
    intro s
    have h1 : HasDerivAt (fun s => χ (x + s)) (deriv χ (x + s)) s :=
      HasDerivAt.comp_const_add x s (hχ (x + s)).hasDerivAt
    have h2 := (hasDerivAt_id s).mul_const (deriv χ x)
    exact (h1.sub h2).congr_deriv (by simp only [one_mul])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := h)
    (f' := fun s => deriv χ (x + s) - deriv χ x) (C := C * |t|)
    (s := Metric.closedBall 0 |t|) (x := 0) (y := t)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => (hlip s).trans (mul_le_mul_of_nonneg_left
      (by simpa using hs) hC0))
    (convex_closedBall 0 |t|) (Metric.mem_closedBall_self (abs_nonneg t))
    (by simp)
  have e : χ (x + t) - χ (x + 0) - (t - 0) • deriv χ (x + 0) = h t - h 0 := by
    simp only [h, smul_eq_mul, add_zero, sub_zero, zero_mul]
    ring
  rw [e]
  refine hm.trans_eq ?_
  rw [Real.norm_eq_abs, sub_zero, mul_assoc, abs_mul_abs_self, sq]

/-- The translated cutoff profile is differentiable in `L^∞` at `0`, with derivative `χ'`. -/
theorem hasDerivAt_cutoffProfile {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) :
    HasDerivAt (fun t => cutoffProfile χ hχ.continuous hc t)
      (cutoffProfile (deriv χ) hχ.continuous_deriv_one hc.deriv 0) 0 := by
  obtain ⟨C, hC⟩ :=
    hχ'.continuous_deriv_one.bounded_above_of_compact_support hc.deriv.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
  · refine IsBigO.of_bound C (Eventually.of_forall fun t => ?_)
    rw [norm_pow, Real.norm_eq_abs, sq_abs]
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (cutoffProfile χ hχ.continuous hc t -
        cutoffProfile χ hχ.continuous hc 0)
        ((t - 0) • cutoffProfile (deriv χ) hχ.continuous_deriv_one hc.deriv 0),
      Lp.coeFn_sub (cutoffProfile χ hχ.continuous hc t) (cutoffProfile χ hχ.continuous hc 0),
      Lp.coeFn_smul (t - 0) (cutoffProfile (deriv χ) hχ.continuous_deriv_one hc.deriv 0),
      cutoffProfile_ae hχ.continuous hc t, cutoffProfile_ae hχ.continuous hc 0,
      cutoffProfile_ae hχ.continuous_deriv_one hc.deriv 0] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
    exact norm_comp_add_taylor_le (hχ.differentiable one_ne_zero)
      (hχ'.differentiable one_ne_zero) hC x t
  · simpa only [sub_zero] using isLittleO_pow_id (𝕜 := ℝ) one_lt_two

/-- The translated cutoff multiplier has operator-norm derivative `χ'` at `0`. -/
theorem hasDerivAt_cutoffMul {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) :
    HasDerivAt (fun t => cutoffMul (V := V) χ hχ.continuous hc t)
      (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0) 0 := by
  have h1 := hasDerivAt_cutoffProfile hχ hχ' hc
  have h2 := (lineMulL (V := V)).hasFDerivAt (x := cutoffProfile χ hχ.continuous hc 0)
  have h := HasFDerivAt.comp_hasDerivAt (l := ⇑(lineMulL (V := V))) (l' := lineMulL (V := V))
    (f := fun t => cutoffProfile χ hχ.continuous hc t) (0 : ℝ) h2 h1
  exact h

/-- The line operator `χ A χ`. -/
@[expose] noncomputable def cutoffConj (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (cutoffMul χ hχ hc 0).comp (A.comp (cutoffMul χ hχ hc 0))

/-- The line operator `χ' A χ + χ A χ'`, the translation derivative of `χ A χ`.
This formula uses that `A` commutes with translations. For a multiplication operator by `m`
the derivative would have an extra `χ² m'` term. -/
@[expose] noncomputable def cutoffConjDeriv (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0).comp
      (A.comp (cutoffMul χ hχ.continuous hc 0)) +
    (cutoffMul χ hχ.continuous hc 0).comp
      (A.comp (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0))

/-- For translation-commuting `A`, the operator `χ A χ` has the bounded translation
derivative `[∂ₓ, χ A χ] = χ' A χ + χ A χ'`. -/
theorem hasDerivAt_transConj_cutoffConj {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) {A : H →L[ℝ] H}
    (hA : ∀ t w, A (pairTranslate t w) = pairTranslate t (A w)) :
    HasDerivAt (transConj pairTranslate (cutoffConj χ hχ.continuous hc A))
      (cutoffConjDeriv χ hχ hc A) 0 := by
  have hfun : transConj pairTranslate (cutoffConj χ hχ.continuous hc A) =
      fun t => (cutoffMul χ hχ.continuous hc t).comp (A.comp (cutoffMul χ hχ.continuous hc t)) := by
    funext t
    rw [cutoffConj, transConj_pair_comp, transConj_pair_comp, transConj_of_comm hA,
      transConj_cutoffMul]
  rw [hfun]
  have hM := hasDerivAt_cutoffMul (V := V) hχ hχ' hc
  have h := hM.clm_comp ((hasDerivAt_const (0 : ℝ) A).clm_comp hM)
  rw [ContinuousLinearMap.zero_comp, zero_add] at h
  exact h

/-- The fibrewise lift of a bounded operator on `V` to `L²(ℝ; V)`. -/
@[expose] noncomputable def fibreLift (B : V →L[ℝ] V) : H →L[ℝ] H :=
  B.compLpL 2 (volume : Measure ℝ)

theorem fibreLift_ae (B : V →L[ℝ] V) (u : H) : fibreLift B u =ᵐ[volume] fun x => B (u x) :=
  B.coeFn_compLpL u

/-- A fibrewise operator commutes with `x`-translations. -/
theorem fibreLift_pairTranslate (B : V →L[ℝ] V) (t : ℝ) (w : H) :
    fibreLift B (pairTranslate t w) = pairTranslate t (fibreLift B w) := by
  apply Lp.ext
  have h4 : ∀ᵐ x ∂volume, fibreLift B w (x + t) = B (w (x + t)) :=
    ae_eq_comp_add (fibreLift_ae B w) t
  filter_upwards [fibreLift_ae B (pairTranslate t w), pairTranslate_ae t w,
    pairTranslate_ae t (fibreLift B w), h4] with x h1 h2 h3 h5
  rw [h1, h2, h3, h5]

/-- A fibrewise lift of a symmetric operator is symmetric. -/
theorem inner_fibreLift {B : V →L[ℝ] V} (hB : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (u v : H) :
    ⟪fibreLift B u, v⟫_ℝ = ⟪u, fibreLift B v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fibreLift_ae B u, fibreLift_ae B v] with x hu hv
  rw [hu, hv, hB]

end Line

section Shell

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {s : Set ℝ} (hs : MeasurableSet s)

local notation "H" => Lp V 2 (volume : Measure ℝ)
local notation "Hs" => Lp V 2 (Measure.restrict (volume : Measure ℝ) s)
local notation "Res" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s

include hs in
/-- A line function vanishing off `s` is the zero extension of its restriction. -/
theorem pairZeroExtend_restrict_of_ae (w : H) (hw : ∀ᵐ x ∂volume, x ∉ s → w x = 0) :
    pairZeroExtend s hs (Res w) = w := by
  apply Lp.ext
  have h1 : ∀ᵐ x ∂volume, pairZeroExtend s hs (Res w) x = s.indicator (Res w) x :=
    pairZeroExtend_ae s hs (Res w)
  filter_upwards [h1, (ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℝ s w), hw]
    with x h1 h2 h3
  rw [h1]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact h2 hx
  · simp [hx, h3 hx]

include hs in
theorem pairZeroExtend_restrict_cutoffMul {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hχs : ∀ x ∉ s, χ x = 0) (w : H) :
    pairZeroExtend s hs (Res (cutoffMul χ hχ hc 0 w)) = cutoffMul χ hχ hc 0 w := by
  refine pairZeroExtend_restrict_of_ae hs _ ?_
  filter_upwards [cutoffMul_ae hχ hc 0 w] with x hx hxs
  rw [hx, add_zero, hχs x hxs, zero_smul]

include hs in
theorem cutoffMul_zeroExtend_restrict {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hχs : ∀ x ∉ s, χ x = 0) (w : H) :
    cutoffMul χ hχ hc 0 (pairZeroExtend s hs (Res w)) = cutoffMul χ hχ hc 0 w := by
  apply Lp.ext
  have h3 : ∀ᵐ x ∂volume, pairZeroExtend s hs (Res w) x = s.indicator (Res w) x :=
    pairZeroExtend_ae s hs (Res w)
  filter_upwards [cutoffMul_ae hχ hc 0 (pairZeroExtend s hs (Res w)), cutoffMul_ae hχ hc 0 w,
    h3, (ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℝ s w)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, h4 hx]
  · rw [add_zero, hχs x hx, zero_smul, zero_smul]

include hs in
/-- A line operator that does not see the outside of `s`, on either side, equals its shell
compression conjugated back to the line. -/
theorem pairZeroExtend_comp_restrict_eq (L : H →L[ℝ] H)
    (h1 : ∀ w, pairZeroExtend s hs (Res (L w)) = L w)
    (h2 : ∀ w, L (pairZeroExtend s hs (Res w)) = L w) :
    (pairZeroExtend s hs).toContinuousLinearMap.comp
      (((Res).comp (L.comp (pairZeroExtend s hs).toContinuousLinearMap)).comp Res) = L := by
  ext1 w
  change pairZeroExtend s hs (Res (L (pairZeroExtend s hs (Res w)))) = L w
  rw [h2, h1]

theorem not_mem_imp_eq_zero_of_tsupport {χ : ℝ → ℝ} (hχs : tsupport χ ⊆ s) :
    ∀ x ∉ s, χ x = 0 := fun x hx => by
  by_contra h
  exact hx (hχs (subset_tsupport χ h))

theorem not_mem_imp_deriv_eq_zero_of_tsupport {χ : ℝ → ℝ} (hχs : tsupport χ ⊆ s) :
    ∀ x ∉ s, deriv χ x = 0 := fun x hx => by
  by_contra h
  exact hx (hχs (support_deriv_subset h))

/-- Lemma 5.5 (radial structure): the multiplier `S₀ = R (χ A χ) E` on the shell, with a radial
cutoff `χ` and a line operator `A`. -/
@[expose] noncomputable def waveTestMultiplier (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (A : H →L[ℝ] H) : Hs →L[ℝ] Hs :=
  (Res).comp ((cutoffConj χ hχ hc A).comp (pairZeroExtend s hs).toContinuousLinearMap)

/-- The translation derivative `[∂ₓ, S₀] = R (χ' A χ + χ A χ') E`. This uses that `A`
commutes with translations. For a multiplication operator by `m` the derivative would have an
extra `χ² m'` term. -/
@[expose] noncomputable def waveTestMultiplierDeriv (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (A : H →L[ℝ] H) : Hs →L[ℝ] Hs :=
  (Res).comp ((cutoffConjDeriv χ hχ hc A).comp (pairZeroExtend s hs).toContinuousLinearMap)

theorem norm_restrict_le_one : ‖(Res : H →L[ℝ] Hs)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_Lp_toLp_restrict_le s x

/-- Boundedness: `‖S₀‖ ≤ C² ‖A‖` for `|χ| ≤ C`. -/
theorem norm_waveTestMultiplier_le {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (A : H →L[ℝ] H) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |χ x| ≤ C) :
    ‖waveTestMultiplier hs χ hχ hc A‖ ≤ C * (‖A‖ * C) := by
  have hM := norm_cutoffMul_le (V := V) hχ hc hC0 hC 0
  have hL : ‖cutoffConj χ hχ hc A‖ ≤ C * (‖A‖ * C) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hM
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hM (norm_nonneg _))) (norm_nonneg _) hC0)
  have hE : ‖(pairZeroExtend (V := V) s hs).toContinuousLinearMap‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  calc ‖waveTestMultiplier hs χ hχ hc A‖ ≤
      ‖(Res : H →L[ℝ] Hs)‖ * (‖cutoffConj χ hχ hc A‖ *
        ‖(pairZeroExtend (V := V) s hs).toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * ((C * (‖A‖ * C)) * 1) := by
        gcongr
        exact norm_restrict_le_one
    _ = C * (‖A‖ * C) := by ring

include hs in
/-- Symmetry: `S₀` is symmetric when `A` is. -/
theorem waveTestMultiplier_symm {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ s) {A : H →L[ℝ] H} (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (u w : Hs) :
    ⟪waveTestMultiplier hs χ hχ hc A u, w⟫_ℝ = ⟪u, waveTestMultiplier hs χ hχ hc A w⟫_ℝ := by
  have h0 := not_mem_imp_eq_zero_of_tsupport hχs
  have hL : ∀ x y : H, ⟪cutoffConj χ hχ hc A x, y⟫_ℝ = ⟪x, cutoffConj χ hχ hc A y⟫_ℝ := by
    intro x y
    change ⟪cutoffMul χ hχ hc 0 (A (cutoffMul χ hχ hc 0 x)), y⟫_ℝ =
      ⟪x, cutoffMul χ hχ hc 0 (A (cutoffMul χ hχ hc 0 y))⟫_ℝ
    rw [inner_cutoffMul, hA, inner_cutoffMul]
  have hE : ∀ x : H, pairZeroExtend s hs (Res (cutoffConj χ hχ hc A x)) =
      cutoffConj χ hχ hc A x := fun x =>
    pairZeroExtend_restrict_cutoffMul hs hχ hc h0 _
  have eu : pairZeroExtend s hs (waveTestMultiplier hs χ hχ hc A u) =
      cutoffConj χ hχ hc A (pairZeroExtend s hs u) := hE _
  have ew : pairZeroExtend s hs (waveTestMultiplier hs χ hχ hc A w) =
      cutoffConj χ hχ hc A (pairZeroExtend s hs w) := hE _
  rw [← (pairZeroExtend s hs).inner_map_map, eu, hL, ← ew]
  exact (pairZeroExtend (V := V) s hs).inner_map_map u (waveTestMultiplier hs χ hχ hc A w)

include hs in
/-- Lemma 5.5: the hypothesis `hS` of `norm_pairShellAverage_comm_deriv_le` for `S₀ = R (χ A χ) E`,
with `χ ∈ C²` compactly supported in `s` and `A` commuting with `x`-translations. -/
theorem hasDerivAt_transConj_waveTestMultiplier {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ s)
    {A : H →L[ℝ] H} (hA : ∀ t w, A (pairTranslate t w) = pairTranslate t (A w)) :
    HasDerivAt (transConj (pairTranslate (V := V))
        ((pairZeroExtend s hs).toContinuousLinearMap.comp
          ((waveTestMultiplier hs χ hχ.continuous hc A).comp Res)))
      ((pairZeroExtend s hs).toContinuousLinearMap.comp
          ((waveTestMultiplierDeriv hs χ hχ hc A).comp Res)) 0 := by
  have h0 := not_mem_imp_eq_zero_of_tsupport hχs
  have h0' := not_mem_imp_deriv_eq_zero_of_tsupport hχs
  have e1 : (pairZeroExtend s hs).toContinuousLinearMap.comp
      ((waveTestMultiplier hs χ hχ.continuous hc A).comp Res) = cutoffConj χ hχ.continuous hc A :=
    pairZeroExtend_comp_restrict_eq hs _
      (fun w => pairZeroExtend_restrict_cutoffMul hs hχ.continuous hc h0 _)
      (fun w => by
        change cutoffMul χ hχ.continuous hc 0 (A (cutoffMul χ hχ.continuous hc 0
          (pairZeroExtend s hs (Res w)))) = _
        rw [cutoffMul_zeroExtend_restrict hs hχ.continuous hc h0]
        rfl)
  have e2 : (pairZeroExtend s hs).toContinuousLinearMap.comp
      ((waveTestMultiplierDeriv hs χ hχ hc A).comp Res) = cutoffConjDeriv χ hχ hc A := by
    refine pairZeroExtend_comp_restrict_eq hs _ (fun w => ?_) (fun w => ?_)
    · change pairZeroExtend s hs (Res
          (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0
            (A (cutoffMul χ hχ.continuous hc 0 w)) +
          cutoffMul χ hχ.continuous hc 0
            (A (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0 w)))) = _
      rw [map_add, map_add, pairZeroExtend_restrict_cutoffMul hs _ _ h0',
        pairZeroExtend_restrict_cutoffMul hs _ _ h0]
      rfl
    · change cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0
            (A (cutoffMul χ hχ.continuous hc 0 (pairZeroExtend s hs (Res w)))) +
          cutoffMul χ hχ.continuous hc 0
            (A (cutoffMul (deriv χ) hχ.continuous_deriv_one hc.deriv 0
              (pairZeroExtend s hs (Res w)))) = _
      rw [cutoffMul_zeroExtend_restrict hs _ _ h0', cutoffMul_zeroExtend_restrict hs _ _ h0]
      rfl
  rw [e1, e2]
  exact hasDerivAt_transConj_cutoffConj hχ hχ' hc hA

variable [CompleteSpace V]

include hs in
/-- Section 5.4, (5.36), for the wave test multiplier `S₀ = R (χ A χ) E`: the commutator with the
radial average on a translation derivative is bounded uniformly in `τ ≠ 0`.
-/
theorem norm_pairShellAverage_waveTest_comm_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ s)
    {A : H →L[ℝ] H} (hA : ∀ t w, A (pairTranslate t w) = pairTranslate t (A w))
    {u u' : Hs}
    (hu : HasDerivAt (fun t : ℝ => pairTranslate t (pairZeroExtend s hs u))
      (pairZeroExtend s hs u') 0) :
    ‖pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ
          (waveTestMultiplier hs χ hχ.continuous hc A u') -
        waveTestMultiplier hs χ hχ.continuous hc A
          (pairShellAverage s hs ψ (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u')‖ ≤
      ‖waveTestMultiplierDeriv hs χ hχ hc A‖ * (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ :=
  norm_pairShellAverage_comm_deriv_le s hs hψ hψc hτ _ _
    (hasDerivAt_transConj_waveTestMultiplier hs hχ hχ' hc hχs hA) hu

end Shell

section Joined

variable {a b S : ℝ}

local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.36), and Lemma 5.5, on the flux slot space `JoinedPhysicalShellScalarL2 a b S`:
the instance of `norm_joinedPairShellAverage_comm_deriv_le` with the constructed `S₀ = R (χ A χ) E`,
whose translation derivative `hS` is proved here. -/
theorem norm_joinedWaveTest_comm_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ' : ContDiff ℝ 1 (deriv χ)) (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ioc a b)
    {A : Lp Vx 2 (volume : Measure ℝ) →L[ℝ] Lp Vx 2 (volume : Measure ℝ)}
    (hA : ∀ t w, A (pairTranslate t w) = pairTranslate t (A w))
    {u u' : Hx}
    (hu : HasDerivAt (fun t : ℝ => pairTranslate t (pairZeroExtend (Ioc a b) measurableSet_Ioc u))
      (pairZeroExtend (Ioc a b) measurableSet_Ioc u') 0) :
    ‖id (α := Hx) (pairShellAverage (V := Vx) (Ioc a b) measurableSet_Ioc ψ
          (hψ.continuous.integrable_of_hasCompactSupport hψc) τ
          (waveTestMultiplier measurableSet_Ioc χ hχ.continuous hc A u')) -
        id (α := Hx) (waveTestMultiplier measurableSet_Ioc χ hχ.continuous hc A
          (pairShellAverage (V := Vx) (Ioc a b) measurableSet_Ioc ψ
          (hψ.continuous.integrable_of_hasCompactSupport hψc) τ u'))‖ ≤
      ‖waveTestMultiplierDeriv (s := Ioc a b) measurableSet_Ioc χ hχ hc A‖ *
        (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ :=
  norm_joinedPairShellAverage_comm_deriv_le hψ hψc hτ _ _
    (hasDerivAt_transConj_waveTestMultiplier measurableSet_Ioc hχ hχ' hc hχs hA) hu

end Joined

end NLW

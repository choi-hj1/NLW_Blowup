module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Smooth periodic extension across a seam

The periodic extension agrees locally with the original function throughout the closed
fundamental interval when the original function and its translate agree near zero.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Topology

variable {E : Type*} {p : ℝ}

/-- Extend a function periodically by taking its values on the half-open interval `[0, p)`. -/
noncomputable def periodicExtension (hp : 0 < p) (R : ℝ → E) : ℝ → E :=
  R ∘ toIcoMod hp 0

/-- The extension has period `p`. -/
theorem periodic_periodicExtension (hp : 0 < p) (R : ℝ → E) :
    Function.Periodic (periodicExtension hp R) p :=
  (toIcoMod_periodic hp 0).comp R

/-- On the half-open fundamental interval the extension recovers the original values. -/
theorem eqOn_periodicExtension_Ico (hp : 0 < p) (R : ℝ → E) :
    EqOn (periodicExtension hp R) R (Ico 0 p) := by
  intro x hx
  change R (toIcoMod hp 0 x) = R x
  rw [(toIcoMod_eq_self hp).2 (by simpa only [zero_add] using hx)]

variable {R : ℝ → E}

/-- Agreement of the original function with its translate near zero gives local agreement
of the extension with the original function at every point of the closed interval. -/
theorem periodicExtension_eventuallyEq (hp : 0 < p)
    (hseam : (fun t => R (t + p)) =ᶠ[𝓝 0] R) {x : ℝ} (hx : x ∈ Icc 0 p) :
    periodicExtension hp R =ᶠ[𝓝 x] R := by
  have hperiod := periodic_periodicExtension hp R
  have hIco := eqOn_periodicExtension_Ico hp R
  have hzero : periodicExtension hp R =ᶠ[𝓝 (0 : ℝ)] R := by
    have hnear : Ioo (-p) p ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hp, hp⟩
    filter_upwards [hnear, hseam] with t ht hmatch
    by_cases ht0 : 0 ≤ t
    · exact hIco ⟨ht0, ht.2⟩
    · have ht' : t ∈ Ioo (-p) 0 := ⟨ht.1, lt_of_not_ge ht0⟩
      have hshift : t + p ∈ Ico 0 p :=
        ⟨(neg_lt_iff_pos_add.mp ht'.1).le, add_lt_of_neg_left _ ht'.2⟩
      exact (hperiod t).symm.trans ((hIco hshift).trans hmatch)
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
    exact hzero
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst x
    have hshift : Tendsto (fun t : ℝ => t - p) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t - p) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.continuousAt (x := p)).tendsto
    filter_upwards [hzero.comp_tendsto hshift, hseam.comp_tendsto hshift] with t ht hmatch
    change periodicExtension hp R (t - p) = R (t - p) at ht
    change R (t - p + p) = R (t - p) at hmatch
    rw [sub_add_cancel] at hmatch
    exact (hperiod.sub_eq t).symm.trans (ht.trans hmatch.symm)
  · filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 p from ⟨h, h'⟩)] with t ht
    exact hIco ⟨ht.1.le, ht.2⟩

/-- The extension and the original function agree on the closed fundamental interval. -/
theorem eqOn_periodicExtension_Icc (hp : 0 < p)
    (hseam : (fun t => R (t + p)) =ᶠ[𝓝 0] R) :
    EqOn (periodicExtension hp R) R (Icc 0 p) :=
  fun _ hx => (periodicExtension_eventuallyEq hp hseam hx).eq_of_nhds

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local agreement at the seam preserves global differentiability of any order. -/
theorem contDiff_periodicExtension {n : WithTop ℕ∞} (hp : 0 < p)
    (hR : ContDiff ℝ n R) (hseam : (fun t => R (t + p)) =ᶠ[𝓝 0] R) :
    ContDiff ℝ n (periodicExtension hp R) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let c := toIcoDiv hp 0 x • p
  have hx : x - c ∈ Icc 0 p := by
    rw [show x - c = toIcoMod hp 0 x from self_sub_toIcoDiv_zsmul hp 0 x]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico' hp x)
  have hlocal := hR.contDiffAt.congr_of_eventuallyEq (periodicExtension_eventuallyEq hp hseam hx)
  have hshift : ContDiff ℝ n (fun t : ℝ => t - c) := contDiff_id.sub contDiff_const
  have hperiod : (fun t => periodicExtension hp R (t - c)) = periodicExtension hp R :=
    funext fun t => (periodic_periodicExtension hp R).sub_zsmul_eq (toIcoDiv hp 0 x) (x := t)
  simpa only [Function.comp_def, hperiod] using hlocal.comp x hshift.contDiffAt

/-- Each iterated derivative agrees locally with the original derivative at every point of
the closed fundamental interval, including both endpoints. -/
theorem iteratedDeriv_periodicExtension_eventuallyEq (hp : 0 < p)
    (hseam : (fun t => R (t + p)) =ᶠ[𝓝 0] R) (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 p) :
    iteratedDeriv k (periodicExtension hp R) =ᶠ[𝓝 x] iteratedDeriv k R :=
  (periodicExtension_eventuallyEq hp hseam hx).iteratedDeriv k

/-- A smooth function whose endpoint neighborhoods match has a smooth `π`-periodic
extension agreeing with it and all its iterated derivatives on `[0, π]`. -/
theorem exists_smooth_pi_periodic_extension (hR : ContDiff ℝ ∞ R)
    (hseam : (fun t => R (t + Real.pi)) =ᶠ[𝓝 0] R) :
    ∃ S : ℝ → E, Function.Periodic S Real.pi ∧ ContDiff ℝ ∞ S ∧
      EqOn S R (Icc 0 Real.pi) ∧
      ∀ k : ℕ, EqOn (iteratedDeriv k S) (iteratedDeriv k R) (Icc 0 Real.pi) :=
  ⟨periodicExtension Real.pi_pos R, periodic_periodicExtension Real.pi_pos R,
    contDiff_periodicExtension Real.pi_pos hR hseam,
    eqOn_periodicExtension_Icc Real.pi_pos hseam, fun k _ hx =>
      (iteratedDeriv_periodicExtension_eventuallyEq Real.pi_pos hseam k hx).eq_of_nhds⟩

end NLW

module

public import NLW.Acoustic.OuterChartDataMatch
public import NLW.Acoustic.OuterChartDataLocal
public import NLW.Acoustic.OuterChartDataJet
public import NLW.Angular.OutgoingInitialJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy jets of functions of the logarithmic radius

Section 4.4: the coefficients at the initial section are functions of `r = s / ε²`, the slow
position and the angles with bounded derivatives. The words in `ε³ ∂_s` and in bounded tangential
directions, which are used in the comparison of the Cauchy data, are then bounded.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The germ of a function at a point determines its words. -/
theorem outerChart_jetWord_congr {f g : OuterChartPoint → ℝ} {q : OuterChartPoint}
    (h : f =ᶠ[𝓝 q] g) (δ : ℝ) (w : List (Option InwardTraceParameters)) :
    outgoingJetWord δ w f q = outgoingJetWord δ w g q := by
  have key : outgoingJetWord δ w f =ᶠ[𝓝 q] outgoingJetWord δ w g := by
    induction w with
    | nil => exact h
    | cons o w ih =>
      filter_upwards [ih.eventuallyEq_nhds] with x hx
      exact DFunLike.congr_fun hx.fderiv_eq _
  exact key.eq_of_nhds

/-- The change of variables `r = s / e²`. -/
private noncomputable def rescale (e : ℝ) : OuterChartPoint →L[ℝ] OuterChartPoint :=
  ((e ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
    (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)

private theorem rescale_apply (e : ℝ) (q : OuterChartPoint) :
    rescale e q = (q.1 / e ^ 2, q.2) :=
  Prod.ext ((mul_comm _ _).trans (div_eq_mul_inv _ _).symm) rfl

/-- A word in directions of length at most `D` is bounded by the derivatives. -/
private theorem abs_traceWord_le {g : OuterChartPoint → ℝ} (hg : ContDiff ℝ ∞ g)
    {l : List OuterChartPoint} {D C : ℝ} {n : ℕ} (hD : 1 ≤ D) (hl : ∀ v ∈ l, ‖v‖ ≤ D)
    (hn : l.length ≤ n) {q : OuterChartPoint} (hC : ‖iteratedFDeriv ℝ l.length g q‖ ≤ C) :
    |inwardTraceWord l g q| ≤ C * D ^ n := by
  have h₁ := iteratedFDeriv_eq_inwardTraceWord hg (l.get) q
  rw [List.ofFn_get] at h₁
  rw [← h₁, ← Real.norm_eq_abs]
  have h₂ : ∏ i, ‖l.get i‖ ≤ D ^ n := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ hl _ (List.get_mem l i)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_right₀ hD hn
  exact ((iteratedFDeriv ℝ l.length g q).le_opNorm _).trans
    (mul_le_mul hC h₂ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ((norm_nonneg _).trans hC))

/-- The words in `e³ ∂_s` and in tangential directions of length at most `D` of a function
which near `(e² R, x)` is `h (s / e², ·)`, for `0 < e ≤ 1` and a function `h` which is smooth on
an open set containing `(R, x)`. -/
theorem outerChart_jetWord_le {h f : OuterChartPoint → ℝ} {V : Set OuterChartPoint}
    (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h V) {e R D C : ℝ} {x : InwardTraceParameters}
    (he : 0 < e) (he₁ : e ≤ 1) (hx : ((R, x) : OuterChartPoint) ∈ V)
    (hf : f =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ h (q.1 / e ^ 2, q.2)) {n : ℕ}
    (hC : ∀ k ≤ n, ‖iteratedFDeriv ℝ k h (R, x)‖ ≤ C) (hD : 1 ≤ D)
    {w : List (Option InwardTraceParameters)} (hw : w.length ≤ n)
    (hv : ∀ v, some v ∈ w → ‖v‖ ≤ D) :
    |outgoingJetWord (e ^ 3) w f (e ^ 2 * R, x)| ≤ C * D ^ n := by
  obtain ⟨H, hH, hHh⟩ := outerChart_exists_germ hV hh hx
  have he₂ : e ^ 2 ≠ 0 := pow_ne_zero 2 he.ne'
  have hp : rescale e (e ^ 2 * R, x) = (R, x) := by
    rw [rescale_apply, mul_div_cancel_left₀ _ he₂]
  have h₁ : f =ᶠ[𝓝 (e ^ 2 * R, x)] H ∘ rescale e := by
    have hc := (rescale e).continuous.continuousAt (x := ((e ^ 2 * R, x) : OuterChartPoint))
    have hHh' : ∀ᶠ q in 𝓝 (rescale e (e ^ 2 * R, x)), H q = h q := by
      rw [hp]
      exact hHh
    filter_upwards [hf, hc.eventually hHh'] with q hq hq'
    rw [hq, Function.comp_apply, hq', rescale_apply]
  rw [outerChart_jetWord_congr h₁]
  unfold outgoingJetWord
  rw [inwardTraceWord_comp _ (fun p ↦ (rescale e).hasFDerivAt) hH, Function.comp_apply, hp]
  have hk := (hHh.iteratedFDeriv ℝ
    (((w.map fun o ↦ o.elim (e ^ 3, 0) (fun v ↦ (0, v))).map (rescale e)).length)).eq_of_nhds
  refine abs_traceWord_le hH hD (fun v hv' ↦ ?_) (by simpa using hw) ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hu
    rcases o with - | v
    · have h₂ : rescale e (((e ^ 3, 0) : OuterChartPoint)) = (e, 0) := by
        rw [rescale_apply]
        refine Prod.ext ?_ rfl
        change e ^ 3 / e ^ 2 = e
        field_simp
      change ‖rescale e (((e ^ 3, 0) : OuterChartPoint))‖ ≤ D
      rw [h₂, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg he.le]
      exact he₁.trans hD
    · have h₂ : rescale e (((0, v) : OuterChartPoint)) = (0, v) := by
        rw [rescale_apply]
        exact Prod.ext (zero_div _) rfl
      change ‖rescale e (((0, v) : OuterChartPoint))‖ ≤ D
      rw [h₂, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact hv v ho
  · rw [hk]
    exact hC _ (by simpa using hw)

/-- Families with bounded derivatives on the bands `|r - R| < 1` give uniform bounds for the
jets which are used in the comparison of the Cauchy data. The points `x a` lie over the
sets of slow positions, and the tangential directions have length at most `D`. -/
theorem OuterChartBandBounded.jetBound {P I : Type*} {R D : ℝ} {Y : P → Set (ℝ × ℝ)}
    {h : P → OuterChartPoint → ℝ} (hh : OuterChartBandBounded R Y h) (hY : ∀ i, IsOpen (Y i))
    (ε : P → ℝ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hD : 1 ≤ D) (i : I → P)
    (x : I → InwardTraceParameters) (hx : ∀ a, (x a).1 ∈ Y (i a)) {f : I → OuterChartPoint → ℝ}
    (hf : ∀ a, f a =ᶠ[𝓝 (ε (i a) ^ 2 * R, x a)] fun q ↦ h (i a) (q.1 / ε (i a) ^ 2, q.2))
    (m n : ℕ) :
    OutgoingJetBound (fun a ↦ ε (i a) ^ 3) (fun a ↦ ε (i a) ^ 2 * R) (fun a ↦ {x a})
      (fun _ ↦ {v | ‖v‖ ≤ D}) m n f := by
  obtain ⟨hs, C, hC⟩ := hh n
  refine ⟨|C| * D ^ n, by positivity, fun a y hy w hw _ hv ↦ ?_⟩
  rw [mem_singleton_iff.mp hy]
  have hm : ((R, x a) : OuterChartPoint) ∈ outerChartBand R (Y (i a)) :=
    ⟨⟨by linarith, by linarith⟩, hx a⟩
  exact outerChart_jetWord_le (isOpen_outerChartBand (hY _)) (hs _) (hε _).1 (hε _).2 hm (hf a)
    (fun k hk ↦ (hC k hk _ _ hm).trans (le_abs_self _)) hD hw hv

end NLW

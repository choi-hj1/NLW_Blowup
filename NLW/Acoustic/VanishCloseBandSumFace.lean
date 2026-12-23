module

public import NLW.Acoustic.VanishCloseBandSumLimit
public import NLW.Acoustic.VanishCloseBandSumRayTest

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport law on the face of infinite magnitude

Section 8.9, (8.34): as `J → ∞` the weights `χ_J⁺ (k)` tend to the indicator function of the face `k
= ∞`, and the balances at a fixed first band become the transport law of the limit measures on this
face, with the cutoff `φ (l)` (`χ₀ (k̂)` in the paper), under the hypotheses of `face_law`.

* `tendsto_vanishCloseBandSumProfile`: the weights.
* `VanishCloseBandSumCoefficients.face_law`: the law on the face.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "F₀" => graphJoinBandStep
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- The cutoff `φ (l)` on the carrier, in the magnitude of the frozen metric. -/
@[expose] def vanishCloseBandSumTopWeight (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (τ : ℝ) (x : WeylTestAmbient) : ℝ :=
  vanishCloseTopProfile τ (compactScaleMul x.2.2.2.2 (vanishCloseFactor L B x))

theorem measurableSet_infiniteFace : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
  measurable_carrier_u (measurableSet_singleton 1)

/-- (8.34): the weights tend to the cutoff on the face `k = ∞` and to zero off it. -/
theorem tendsto_vanishCloseBandSumProfile (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hw : ∀ j, 0 < w j) {J₀ : ℕ} (hw₁ : ∀ j ≥ J₀, w j ≤ 1) (τ : ℝ) (x : Carrier outer) (v : ℝ) :
    Tendsto (fun j ↦ vanishCloseBandSumProfile L B n w τ j x * v) atTop
      (𝓝 ((graphJoinInfiniteFrequencyFace outer).indicator
        (fun x ↦ vanishCloseBandSumTopWeight L B τ x) x * v)) := by
  classical
  refine Tendsto.mul_const v ?_
  have hx := x.property.2.2.2.1
  have hF := vanishCloseFactor_pos L B x.val
  let u := compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L B x.val)
  have hd := compactScaleMul_pos_denominator hx hF
  by_cases h : x ∈ graphJoinInfiniteFrequencyFace outer
  · rw [indicator_of_mem h]
    have h₁ : x.val.2.2.2.1 = 1 := h
    have hu : u = 1 := by
      simp only [u]
      rw [h₁, compactScaleMul, one_mul, sub_self, zero_add, div_self hF.ne']
    have h₂ (j : ℕ) : vanishCloseStepProfile n w j u = 1 := by
      rw [hu, vanishCloseStepProfile, compactifyProfile, ite_eq_right (lt_irrefl _)]
    refine tendsto_const_nhds.congr fun j ↦ ?_
    change _ = vanishCloseStepProfile n w j u * _
    rw [h₂, one_mul]
    rfl
  · rw [indicator_of_notMem h]
    have h₁ : x.val.2.2.2.1 < 1 := lt_of_le_of_ne hx.2 h
    have hu : u < 1 := (div_lt_one hd).mpr (by linarith only [h₁])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_ge_atTop (2 * Real.pi * (u / (1 - u)) + 1), eventually_ge_atTop J₀]
      with j hj hj₀
    have h₂ : vanishCloseStepProfile n w j u = 0 := by
      rw [vanishCloseStepProfile, compactifyProfile, ite_eq_left hu]
      refine graph_join_band_step_spec.2.2.1 _ ((div_le_iff₀ (hw j)).mpr ?_)
      have h := hw₁ j hj₀
      linarith only [hj, h]
    change 0 = vanishCloseStepProfile n w j u * _
    rw [h₂, zero_mul]

/-- The integrals with the weights tend to the integral over the face. -/
theorem tendsto_integral_vanishCloseBandSumProfile (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hp₀ : L.p₀ = 0) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B) {c : ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j) {J₀ : ℕ} (hw₁ : ∀ j ≥ J₀, w j ≤ 1) {τ : ℝ}
    (hτ : 0 < τ) {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    {v : WeylTestAmbient → ℝ} (hv : ContinuousOn v (highUnitCarrier (outer + 1))) :
    Tendsto (fun j ↦ ∫ x : Carrier outer, vanishCloseBandSumProfile L B n w τ j x * v x ∂μ) atTop
      (𝓝 (∫ x in graphJoinInfiniteFrequencyFace outer, vanishCloseBandSumTopWeight L B τ x * v x ∂μ)) := by
  obtain ⟨C, hC⟩ := (isCompact_highUnitCarrier (outer + 1)).exists_bound_of_continuousOn hv
  have hmem (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  have hbound (j : ℕ) : ∀ᵐ x : Carrier outer ∂μ,
      ‖vanishCloseBandSumProfile L B n w τ j x * v x‖ ≤ C := hd.mono fun x hx ↦ by
    have h₁ := vanishCloseStepProfile_mem n w j
      (compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L B x.val))
    have h₂ := vanishCloseTopProfile_mem τ (compactScaleMul x.val.2.2.2.2 (vanishCloseFactor L B x.val))
    have h₃ : ‖vanishCloseBandSumProfile L B n w τ j x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, vanishCloseBandSumProfile, abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
      exact (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans (hC _ (hmem x hx))
  have hint (j : ℕ) := (abs_integral_sub_le_of_carrier hd (v := fun _ ↦ (0 : ℝ))
    (w := fun x ↦ vanishCloseBandSumProfile L B n w τ j x * v x) continuous_const
      ((continuousOn_vanishCloseBandSumProfile L hp₀ hB hc hEll n (hw j) hτ).mul hv) (ε := C)
        ((hbound j).mono fun x hx ↦ by
          rw [zero_sub, abs_neg]
          exact hx)).1
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun j ↦ (hint j).aestronglyMeasurable)
    (integrable_const C) hbound (.of_forall fun x ↦
      tendsto_vanishCloseBandSumProfile L B hn hw hw₁ τ x (v x))
  refine h.trans_eq ?_
  rw [← integral_indicator measurableSet_infiniteFace]
  congr 2
  funext x
  by_cases hx : x ∈ graphJoinInfiniteFrequencyFace outer
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
  (hKo : closedBall (0 : Space) (outer + 1) ⊆ K)
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} (hL : S.VanishCloseHighSymbols L)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c₃ : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c₃ J₀ c' C') {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))
  (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)

include hS hc hB hEll hKo hL hA hθ hball

/-- Section 8.9, (8.14): the transport law of the sign measures on the face `k = ∞`, with the cutoff
`φ (l)`, `l = 2 π a r / (1 - r)` at the rescaled slot `r`, for tests in the compact radius which
vanish for small radii. It is proved under the hypotheses of the section on the coefficients, the
symbols, the comparison metric, the potential and the sign measures. -/
theorem face_law {f : RayR → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hf : ContDiff ℝ ∞ f)
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0) :
    let T := vanishCloseBandSumTopWeight L Bcomp (2 * Real.pi * α)
    let r := vanishCloseBandSumValue L δ (highChartRoot 1 f)
    let s := vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ S.cStar f)
    ((∫ x in graphJoinInfiniteFrequencyFace outer, T x * s x ∂S.μPlus) -
        ∫ x in graphJoinInfiniteFrequencyFace outer, T x * s x ∂S.μMinus) -
      ((∫ x in graphJoinInfiniteFrequencyFace outer, T x * r x ∂S.μPlus) +
        ∫ x in graphJoinInfiniteFrequencyFace outer, T x * r x ∂S.μMinus) = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  intro T r s
  obtain ⟨f', hf', hff⟩ := exists_bandCutoff_test houter hf hfr
  let r' := vanishCloseBandSumValue L δ (highChartRoot 1 f')
  let s' := vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ S.cStar f')
  have hτ : 0 < 2 * Real.pi * α := mul_pos Real.two_pi_pos hA.strip_pos
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  obtain ⟨hbP, hbM⟩ := ae_add_measure_iff.mp hball
  have hrc : ContinuousOn r' (highUnitCarrier (outer + 1)) := continuousOn_vanishCloseBandSumValue L
    hL.frozen δ fun x hx ↦ (contDiffAt_highChartRoot hx hf'.smooth).continuousAt
  have hsc : ContinuousOn s' (highUnitCarrier (outer + 1)) := continuousOn_vanishCloseBandSumValue L
    hL.frozen δ fun x hx ↦ (contDiffAt_highChartSlow hx hf'.smooth L.Ω δ S.cStar).continuousAt
  have hlim {v : WeylTestAmbient → ℝ} (hv : ContinuousOn v (highUnitCarrier (outer + 1)))
      {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) :=
    tendsto_integral_vanishCloseBandSumProfile L hL.frozen hB.continuous hc hEll hA.tendsto hA.width_pos
      hA.width_le hτ hd hv
  have hl := (((hlim hsc hdP).sub (hlim hsc hdM)).sub ((hlim hrc hdP).add (hlim hrc hdM))).abs
  have hzero : |((∫ x in graphJoinInfiniteFrequencyFace outer, T x * s' x ∂S.μPlus) -
        ∫ x in graphJoinInfiniteFrequencyFace outer, T x * s' x ∂S.μMinus) -
      ((∫ x in graphJoinInfiniteFrequencyFace outer, T x * r' x ∂S.μPlus) +
        ∫ x in graphJoinInfiniteFrequencyFace outer, T x * r' x ∂S.μMinus)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨j₁, hj₁⟩ := hS.exists_limit_le hc hB hEll hKo hL hA hθ hball hr₀ hf' hε
    exact le_of_tendsto hl (eventually_atTop.mpr ⟨j₁, fun j hj ↦ hj₁ j hj⟩)
  -- the spatial cutoff is one on the support of the measures
  have hval (x : Carrier outer) (hx : ‖x.val.2.1‖ ≤ outer) : r' x = r x ∧ s' x = s x := by
    obtain ⟨e₁, e₂⟩ := hff ((vanishCloseBandSumRadial (vanishCloseBandSumFrozen L δ
      (graphJoinChartPhase x.val.1) x.val.2.1 x.val.2.2.1)).point 1) hx
    simp only [r', r, s', s]
    unfold vanishCloseBandSumValue highChartRoot highChartSlow
    rw [e₁, e₂]
    exact ⟨rfl, rfl⟩
  have hcong {μ : Measure (Carrier outer)} (hb : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) :
      (∫ x in graphJoinInfiniteFrequencyFace outer, T x * r' x ∂μ) =
          ∫ x in graphJoinInfiniteFrequencyFace outer, T x * r x ∂μ ∧
        (∫ x in graphJoinInfiniteFrequencyFace outer, T x * s' x ∂μ) =
          ∫ x in graphJoinInfiniteFrequencyFace outer, T x * s x ∂μ := by
    have hb' := ae_restrict_of_ae (s := graphJoinInfiniteFrequencyFace outer) hb
    exact ⟨integral_congr_ae (hb'.mono fun x hx ↦ congrArg (T x * ·) (hval x hx).1),
      integral_congr_ae (hb'.mono fun x hx ↦ congrArg (T x * ·) (hval x hx).2)⟩
  have h := abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
  rwa [(hcong hbP).1, (hcong hbP).2, (hcong hbM).1, (hcong hbM).2] at h

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW

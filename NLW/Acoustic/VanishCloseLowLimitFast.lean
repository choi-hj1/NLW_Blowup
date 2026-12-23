module

public import NLW.Acoustic.VanishCloseLowCopyFast
public import NLW.Acoustic.VanishCloseGapExtractionFast
public import NLW.Acoustic.VanishCloseUniformFaces

import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseSymbolsLocal
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fast-angle limits of the low system from finite-scale pairings

(8.17) and Lemma 8.11. An extraction of the two low fields `Y₊`, `Y₋` with the fast angle has
measures on the circle times the carrier. Their parts on the finite logarithmic face with magnitude
at most `N` are transported to ray states times `ℝ / 2 π ℤ`. The three groups of identities of
`VanishCloseLowFast` then follow from statements at finite scale: a smooth symbol close to the
readout has small pairings along the sequence.

* `vanishCloseLowLimitMeasure`: the transported measures.
* `ae_mem_vanishCloseLowLimitMeasure`: they are carried by the box of magnitudes `[0, N]`.
* `VanishCloseLowPrelimit`: small finite-scale pairings for a readout.
* `sum_integral_eq_of_vanishCloseLowPrelimit`: the passage to the limit.
* `exists_nonempty_vanishCloseLowFast_of_prelimit`: the fast-angle limits of the low system.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Transport

variable {outer : ℝ}

/-- The ray state with magnitude slot `k / (2 π)`, and the fast angle in `ℝ / 2 π ℤ`. -/
@[expose] def vanishCloseLowLimitState (z : Circle × Carrier outer) : Ray × 𝕋 :=
  (graphJoinRayCoordinates graphJoinCompactMagnitude z.2.val, AddCircle.homeomorphCircle'.symm z.1)

/-- The finite logarithmic face with magnitude at most `N`. -/
@[expose] def vanishCloseLowLimitFace (outer N : ℝ) : Set (Circle × Carrier outer) :=
  {z | z.2 ∈ graphJoinFiniteLogFace outer ∧ graphJoinCompactMagnitude z.2.val ≤ N}

/-- The part of a fast-angle limit on the low window, on ray states times the fast circle. -/
@[expose] def vanishCloseLowLimitMeasure (N : ℝ) (ν : Measure (Circle × Carrier outer)) :
    Measure (Ray × 𝕋) :=
  (ν.restrict (vanishCloseLowLimitFace outer N)).map vanishCloseLowLimitState

private theorem lowLimit_measurable_coordinates : Measurable fun x : Carrier outer ↦
    graphJoinRayCoordinates graphJoinCompactMagnitude x.val :=
  (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
    measurable_subtypeVal

theorem measurable_vanishCloseLowLimitState :
    Measurable (vanishCloseLowLimitState (outer := outer)) :=
  (lowLimit_measurable_coordinates.comp measurable_snd).prodMk
    (AddCircle.homeomorphCircle'.symm.continuous.measurable.comp measurable_fst)

theorem measurableSet_vanishCloseLowLimitFace (N : ℝ) :
    MeasurableSet (vanishCloseLowLimitFace outer N) :=
  (measurable_snd measurableSet_graphJoinFiniteLogFace).inter
    (measurableSet_le (measurable_graphJoinCompactMagnitude.comp
      (measurable_subtypeVal.comp measurable_snd)) measurable_const)

theorem isFiniteMeasure_vanishCloseLowLimitMeasure (N : ℝ) (ν : Measure (Circle × Carrier outer))
    [IsFiniteMeasure ν] : IsFiniteMeasure (vanishCloseLowLimitMeasure N ν) :=
  Measure.isFiniteMeasure_map _ _

/-- The transported measures are carried by unit directions, the closed ball of the tests and
magnitudes in `[0, N]`. -/
theorem ae_mem_vanishCloseLowLimitMeasure {N : ℝ} {ν : Measure (Circle × Carrier outer)}
    (hdir : ∀ᵐ z ∂ν, ‖z.2.val.2.2.1‖ = 1) (hball : ∀ᵐ z ∂ν, ‖z.2.val.2.1‖ ≤ outer) :
    ∀ᵐ x ∂vanishCloseLowLimitMeasure N ν, x.1 ∈ vanishCloseRayBox outer 0 N := by
  refine (ae_map_iff measurable_vanishCloseLowLimitState.aemeasurable
    (measurable_fst (isCompact_vanishCloseRayBox outer 0 N).isClosed.measurableSet)).mpr ?_
  rw [ae_restrict_iff' (measurableSet_vanishCloseLowLimitFace N)]
  filter_upwards [hdir, hball] with z h₁ h₂ hz
  have h : z.2.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := z.2.property
  exact graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le h₁ h₂
    ⟨div_nonneg h.2.2.2.1.1 (sub_nonneg.mpr hz.1.2.le), hz.2⟩

end Transport

section Prelimit

variable {outer : ℝ} (ho : 0 < outer) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
  (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (X Yp Ym : ℕ → ST → ℂ)

/-- The slow pairing of one field at finite scale. -/
@[expose] def vanishCloseLowSlowPairing (q : WeylTestAmbient → ℝ) (n : ℕ) : ℝ :=
  evaluatedWeylPairing (volume : Measure ℝ) B (graphSourceCutoff ho (lt_add_one outer))
    (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n)
    (fun a ↦ max 1 (Real.log (1 / H n a))) (X n)

/-- The pairing of a polarization of the two low fields with a symbol of the fast angle. -/
@[expose] def vanishCloseLowFastPairing (q : FastWeylTestAmbient → ℝ) (j : Fin 4) (n : ℕ) : ℝ :=
  evaluatedFastWeylPairing (volume : Measure ℝ) B (graphSourceCutoff ho (lt_add_one outer))
    (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (θ n) (phase n) (H n)
    (fun a ↦ max 1 (Real.log (1 / H n a))) (weylLpPolarization (Yp n) (Ym n) j)

/-- A finite-scale form of `∑ j, ∫ Φ j dη j = ∫ ψ dμ`: for every `ε` there are smooth symbols within
`ε` of the readouts on the finite face, at most `ε` at infinite frequency, for which the difference
of the pairings along the sequence is eventually at most `ε`. -/
@[expose] def VanishCloseLowPrelimit (Φ : Fin 4 → Ray × 𝕋 → ℝ) (ψ : Ray → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (q : Fin 4 → FastWeylTestAmbient → ℝ) (q₀ : WeylTestAmbient → ℝ),
    (∀ j, Continuous (q j) ∧ (∀ z, ContDiff ℝ ∞ fun x ↦ q j (z, x)) ∧
      ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ q j (w.1, x)) w.2) ∧
    ContDiff ℝ ∞ q₀ ∧
    (∀ z : Circle × Carrier outer, ‖z.2.val.2.2.1‖ = 1 → z.2 ∈ graphJoinFiniteLogFace outer →
      (∀ j, |q j (z.1, z.2) - Φ j (vanishCloseLowLimitState z)| ≤ ε) ∧
        |q₀ z.2 - ψ (vanishCloseLowLimitState z).1| ≤ ε) ∧
    (∀ z : Circle × Carrier outer, ‖z.2.val.2.2.1‖ = 1 → z.2.val.2.2.2.1 = 1 →
      (∀ j, |q j (z.1, z.2)| ≤ ε) ∧ |q₀ z.2| ≤ ε) ∧
    ∀ᶠ n in atTop, |(∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym (q j) j n) -
      vanishCloseLowSlowPairing ho B phase H X q₀ n| ≤ ε

private theorem lowLimit_approx {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m]
    {T : Set Z} (hT : MeasurableSet T) {G Q : Z → ℝ} {ε : ℝ} (hQ : AEStronglyMeasurable Q m)
    (hG : IntegrableOn G T m) (h : ∀ᵐ z ∂m, |Q z - T.indicator G z| ≤ ε) :
    |(∫ z, Q z ∂m) - ∫ z in T, G z ∂m| ≤ ε * m.real univ := by
  have hi : Integrable (T.indicator G) m := hG.integrable_indicator hT
  have hd : Integrable (fun z ↦ Q z - T.indicator G z) m :=
    Integrable.of_bound (hQ.sub hi.aestronglyMeasurable) ε h
  have hQi : Integrable Q m := (hd.add hi).congr (.of_forall fun z ↦ sub_add_cancel _ _)
  rw [← integral_indicator hT, ← integral_sub hQi hi]
  exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le_const
    (h.mono fun _ hz ↦ (Real.norm_eq_abs _).trans_le hz))

variable {ho B phase H θ X Yp Ym}

/-- Passage to the limit: finite-scale pairings which are small on symbols close to the readouts
give the identity of the transported measures and the position measure. The readouts are continuous
on the box times the circle and vanish for magnitudes above `N`. -/
theorem sum_integral_eq_of_vanishCloseLowPrelimit {μ : Fin 4 → Measure (Carrier outer)}
    (F : VanishCloseGapFastExtraction ho B phase H θ Yp Ym μ)
    (hdir : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) (hball : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer)
    (hface : ∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {position : Measure (Carrier outer)} [IsFiniteMeasure position]
    (hdir₀ : ∀ᵐ x ∂position, ‖x.val.2.2.1‖ = 1)
    (hface₀ : ∀ᵐ x ∂position, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hpos : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ vanishCloseLowSlowPairing ho B phase H X q (F.τ n)) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂position)))
    {N : ℝ} {Φ : Fin 4 → Ray × 𝕋 → ℝ} {ψ : Ray → ℝ}
    (hΦ : ∀ j, ContinuousOn (Φ j) (vanishCloseRayBox outer 0 N ×ˢ univ))
    (hΦN : ∀ j x, N < x.1 10 → Φ j x = 0) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (h : VanishCloseLowPrelimit ho B phase H θ X Yp Ym Φ ψ) :
    ∑ j, ∫ x, Φ j x ∂vanishCloseLowLimitMeasure N (F.ν j) =
      ∫ x, ψ x ∂vanishCloseFiniteMeasure outer position fun _ ↦ 1 := by
  have hfin := F.isFiniteMeasure
  have hsnd (j : Fin 4) {r : (Carrier outer) → Prop} (hr : ∀ᵐ x ∂μ j, r x) :
      ∀ᵐ z ∂F.ν j, r z.2 := by
    rw [← F.map_snd j] at hr
    exact ae_of_ae_map measurable_snd.aemeasurable hr
  have hηf (j : Fin 4) := isFiniteMeasure_vanishCloseLowLimitMeasure N (F.ν j)
  let T := vanishCloseLowLimitFace outer N
  have hT : MeasurableSet T := measurableSet_vanishCloseLowLimitFace N
  let T₀ := graphJoinFiniteLogFace outer
  have hT₀ : MeasurableSet T₀ := measurableSet_graphJoinFiniteLogFace
  let e (x : Carrier outer) : Ray := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
  have he : Measurable e := lowLimit_measurable_coordinates
  have hle (x : Carrier outer) : x.val.2.2.2.1 ≤ 1 := by
    have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    exact h.2.2.2.1.2
  have hoff {x : Carrier outer} (hx : x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) (hn : x ∉ T₀) :
      x.val.2.2.2.1 = 1 :=
    hx.elim (fun h ↦ le_antisymm (hle x) (le_of_not_gt fun h' ↦ hn ⟨h, h'⟩)) id
  -- the integrals as integrals over the carrier
  have hbox (j : Fin 4) : ∀ᵐ x ∂vanishCloseLowLimitMeasure N (F.ν j),
      x ∈ vanishCloseRayBox outer 0 N ×ˢ (univ : Set 𝕋) :=
    (ae_mem_vanishCloseLowLimitMeasure (hsnd j (hdir j)) (hsnd j (hball j))).mono
      fun x hx ↦ ⟨hx, mem_univ _⟩
  have hiΦ (j : Fin 4) : Integrable (Φ j) (vanishCloseLowLimitMeasure N (F.ν j)) := by
    have hi := (hΦ j).integrableOn_compact (μ := vanishCloseLowLimitMeasure N (F.ν j))
      ((isCompact_vanishCloseRayBox outer 0 N).prod isCompact_univ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hbox j)] at hi
  have hmapΦ (j : Fin 4) : ∫ x, Φ j x ∂vanishCloseLowLimitMeasure N (F.ν j) =
      ∫ z in T, Φ j (vanishCloseLowLimitState z) ∂F.ν j :=
    integral_map measurable_vanishCloseLowLimitState.aemeasurable (hiΦ j).aestronglyMeasurable
  have hiΦ' (j : Fin 4) : IntegrableOn (fun z ↦ Φ j (vanishCloseLowLimitState z)) T (F.ν j) :=
    (integrable_map_measure (hiΦ j).aestronglyMeasurable
      measurable_vanishCloseLowLimitState.aemeasurable).mp (hiΦ j)
  have hone : vanishCloseFiniteMeasure outer position (fun _ ↦ 1) = (position.restrict T₀).map e := by
    change Measure.map _ ((position.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
    rw [ENNReal.coe_one, withDensity_const, one_smul]
  have hmapψ : ∫ x, ψ x ∂vanishCloseFiniteMeasure outer position (fun _ ↦ 1) =
      ∫ x in T₀, ψ (e x) ∂position := by
    rw [hone]
    exact integral_map he.aemeasurable hψ.aestronglyMeasurable
  have hiψ : IntegrableOn (fun x ↦ ψ (e x)) T₀ position := by
    have : IsFiniteMeasure ((position.restrict T₀).map e) := Measure.isFiniteMeasure_map _ _
    exact (integrable_map_measure hψ.aestronglyMeasurable he.aemeasurable).mp
      (hψ.integrable_of_hasCompactSupport hψc)
  -- the bound for each `ε`
  let M : ℝ := 1 + ∑ j, (F.ν j).real univ + position.real univ
  have hM : 0 < M := by positivity
  let Δ : ℝ := (∑ j, ∫ x, Φ j x ∂vanishCloseLowLimitMeasure N (F.ν j)) -
    ∫ x, ψ x ∂vanishCloseFiniteMeasure outer position fun _ ↦ 1
  have hbound (ε : ℝ) (hε : 0 < ε) : |Δ| ≤ ε * M := by
    obtain ⟨q, q₀, hq, hq₀, hnear, hinf, hev⟩ := h ε hε
    have hlim := (tendsto_finsetSum Finset.univ fun j _ ↦
      F.tendsto_pairing j (q j) (hq j).1 (hq j).2.1 (hq j).2.2).sub (hpos q₀ hq₀)
    have h₀ : |(∑ j, ∫ z : Circle × Carrier outer, q j (z.1, z.2) ∂F.ν j) -
        ∫ x : Carrier outer, q₀ x ∂position| ≤ ε :=
      le_of_tendsto hlim.abs (F.strictMono.tendsto_atTop.eventually hev)
    have hj (j : Fin 4) : |(∫ z : Circle × Carrier outer, q j (z.1, z.2) ∂F.ν j) -
        ∫ x, Φ j x ∂vanishCloseLowLimitMeasure N (F.ν j)| ≤ ε * (F.ν j).real univ := by
      rw [hmapΦ]
      refine lowLimit_approx hT ((hq j).1.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).measurable.aestronglyMeasurable (hiΦ' j) ?_
      filter_upwards [hsnd j (hdir j), hsnd j (hface j)] with z h₁ h₂
      by_cases hz : z.2 ∈ T₀
      · by_cases hzN : graphJoinCompactMagnitude z.2.val ≤ N
        · rw [indicator_of_mem (show z ∈ T from ⟨hz, hzN⟩)]
          exact (hnear z h₁ hz).1 j
        · rw [indicator_of_notMem fun h : z ∈ T ↦ hzN h.2]
          have h := (hnear z h₁ hz).1 j
          rwa [hΦN j _ (lt_of_not_ge hzN)] at h
      · rw [indicator_of_notMem fun h : z ∈ T ↦ hz h.1, sub_zero]
        exact (hinf z h₁ (hoff h₂ hz)).1 j
    have hp : |(∫ x : Carrier outer, q₀ x ∂position) -
        ∫ x, ψ x ∂vanishCloseFiniteMeasure outer position fun _ ↦ 1| ≤ ε * position.real univ := by
      rw [hmapψ]
      refine lowLimit_approx hT₀ (hq₀.continuous.comp
        continuous_subtypeVal).measurable.aestronglyMeasurable hiψ ?_
      filter_upwards [hdir₀, hface₀] with x h₁ h₂
      by_cases hx : x ∈ T₀
      · rw [indicator_of_mem hx]
        exact (hnear (1, x) h₁ hx).2
      · rw [indicator_of_notMem hx, sub_zero]
        exact (hinf (1, x) h₁ (hoff h₂ hx)).2
    have hsum : |(∑ j, ∫ z : Circle × Carrier outer, q j (z.1, z.2) ∂F.ν j) -
        ∑ j, ∫ x, Φ j x ∂vanishCloseLowLimitMeasure N (F.ν j)| ≤
          ε * ∑ j, (F.ν j).real univ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hj j)
    have h₁ := abs_le.mp h₀
    have h₂ := abs_le.mp hsum
    have h₃ := abs_le.mp hp
    have hMe : ε * M = ε + ε * ∑ j, (F.ν j).real univ + ε * position.real univ := by
      simp only [M]
      ring
    rw [hMe]
    exact abs_le.mpr ⟨by simp only [Δ]; linarith only [h₁.1, h₂.2, h₃.1],
      by simp only [Δ]; linarith only [h₁.2, h₂.1, h₃.2]⟩
  have hz : |Δ| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    have h := hbound (ε / M) (div_pos hε hM)
    rwa [div_mul_cancel₀ _ hM.ne', ← zero_add ε] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end Prelimit

section Readouts

/-- A weighted harmonic on the four polarizations. -/
@[expose] def vanishCloseLowHarmonicReadout (w : Fin 4 → ℂ) (n : ℤ) (f : Ray → ℝ) (j : Fin 4)
    (x : Ray × 𝕋) : ℝ :=
  (w j * ((f x.1 : ℂ) * AddCircle.fourier n x.2)).re

/-- The square of the row `(g, k ℓ) R₀` applied to `(Y₊, Y₋)`, on the four polarizations. -/
@[expose] def vanishCloseLowGramReadout (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (f : Ray → ℝ) (j : Fin 4) (x : Ray × 𝕋) : ℝ :=
  let r := oscillatorLowDisplacementRow p hP hg (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10)
  (if j = 0 then f x.1 * ‖r 0‖ ^ 2 else if j = 1 then f x.1 * ‖r 1‖ ^ 2 else 0) +
    2 * (vanishCloseLowCross j * ((f x.1 : ℂ) * (r 0 * conj (r 1)))).re

/-- The evolution of `|Y_s|²` on the four polarizations: the Hamilton field of the diagonal
generator and the lower matrix of the low system. -/
@[expose] def vanishCloseLowEvolutionReadout {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (p : ℕ)
    {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (δ c : ℝ) (s : Bool) (f : Ray → ℝ)
    (j : Fin 4) (x : Ray × 𝕋) : ℝ :=
  let C := vanishCloseLowDrift p hP hg c δ
    (resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x.1))
    (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10)
  (if j = (if s then 0 else 1) then
    fderiv ℝ f x.1 ((L.field δ c x.1 0).1 - (L.field δ c x.1 1).1 -
      (lowSheetSign s * deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg))
        (2 * Real.pi * x.1 10)) • (L.field δ c x.1 0).1) +
      f x.1 * (2 * (C (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re) else 0) +
    2 * (vanishCloseLowCross j * ((f x.1 : ℂ) * vanishCloseLowCrossRate C s)).re

private theorem lowLimit_square (η : Fin 4 → Measure (Ray × 𝕋)) (s : Bool) :
    vanishCloseLowSquare η s = η (if s then 0 else 1) := by
  cases s <;> rfl

private theorem lowLimit_sum {η : Fin 4 → Measure (Ray × 𝕋)} {a : Fin 4 → Ray × 𝕋 → ℝ}
    {w : Fin 4 → ℂ} {Z : Ray × 𝕋 → ℂ} (ha : ∀ j, Integrable (a j) (η j))
    (hZ : ∀ j, Integrable Z (η j)) :
    ∑ j, ∫ x, (a j x + 2 * (w j * Z x).re) ∂η j =
      (∑ j, ∫ x, a j x ∂η j) + 2 * (∑ j, w j * ∫ x, Z x ∂η j).re := by
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw := (hZ j).const_mul (w j)
  have hr : ∫ x, (w j * Z x).re ∂η j = (w j * ∫ x, Z x ∂η j).re := by
    rw [← integral_const_mul]
    exact integral_re hw
  have hw₂ : Integrable (fun x ↦ 2 * (w j * Z x).re) (η j) := hw.re.const_mul 2
  rw [integral_add (ha j) hw₂, integral_const_mul, hr]

end Readouts

/-- (8.17) and Lemma 8.11. For exponents above a numerical bound, the fast-angle limits of the two
low fields exist in the form required by the face data when the finite-scale pairings of the three
groups of readouts are small: the weighted harmonics (integration in time and division by `n + (j -
t) β(k)`, and by `β(k) / k` for `n = 0`, where `β` is the exponent `ν` of Lemma A.7), the
reconstruction of the position component by the row `(g, k ℓ) Ψ₀`, and the evolution of `|Y_±|²`.
The support, the finiteness and the passage to the limit are proved. -/
theorem exists_nonempty_vanishCloseLowFast_of_prelimit :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
        {X Yp Ym : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
        {position : Measure (Carrier outer)} (L : GraphJoinPlateauLimitSymbols outer) (δ c N : ℝ),
        classTwoThreshold ≤ 2 * Real.pi * N → IsFiniteMeasure position →
        ∀ F : VanishCloseGapFastExtraction ho B phase H θ Yp Ym μ,
        (∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) → (∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer) →
        (∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
        (∀ᵐ x ∂position, ‖x.val.2.2.1‖ = 1) →
        (∀ᵐ x ∂position, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
        (∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ vanishCloseLowSlowPairing ho B phase H X q (F.τ n)) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂position))) →
        (∀ (s : Bool) (n : ℤ), n ≠ 0 → ∀ (z : ℂ) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (Pi.single (if s then 0 else 1) z) n f) 0) →
        (∀ (n : ℤ) (z : ℂ) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (z • vanishCloseLowCross) n f) 0) →
        (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym (vanishCloseLowGramReadout p hPc hgc f) f) →
        (∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowEvolutionReadout L p hPc hgc δ c s f) 0) →
        ∃ D : VanishCloseLowFast L p hPc hgc δ c N
          (vanishCloseFiniteMeasure outer position fun _ ↦ 1),
          ∀ j, D.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨n₁, hrow⟩ := exists_oscillator_low_displacement_circle
  obtain ⟨n₂, hdrift⟩ := exists_vanishCloseLowDrift_circle
  obtain ⟨n₃, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer ho B phase H θ X Yp Ym μ position L δ c N
    hN hfinp F hdir hball hface hdir₀ hface₀ hpos hdiag hcross hgram hevol
  have hp₁ := (le_max_left _ _).trans hp
  have hp₂ := ((le_max_left n₂ n₃).trans (le_max_right _ _)).trans hp
  have hp₃ := ((le_max_right n₂ n₃).trans (le_max_right _ _)).trans hp
  obtain ⟨_, _, _, _, ⟨a, u, ha, hu, hβs, _, _⟩, _⟩ := hband hp₃ hodd hP hg h₀.ne' heven hanti
  have hπ := Real.two_pi_pos
  have h8 : classTwoThreshold = 1 / 8 := rfl
  have h01 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hfin := F.isFiniteMeasure
  let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
  let κ : Ray → ℝ := fun x ↦ 2 * Real.pi * x 10
  have hκ : Continuous κ := by fun_prop
  let V : Set Ray := {x | κ x < classTwoThreshold}
  let K := vanishCloseRayBox outer 0 N
  let η (j : Fin 4) : Measure (Ray × 𝕋) := vanishCloseLowLimitMeasure N (F.ν j)
  have hη (j : Fin 4) : IsFiniteMeasure (η j) := isFiniteMeasure_vanishCloseLowLimitMeasure N _
  have hsnd (j : Fin 4) {r : (Carrier outer) → Prop} (hr : ∀ᵐ x ∂μ j, r x) :
      ∀ᵐ z ∂F.ν j, r z.2 := by
    rw [← F.map_snd j] at hr
    exact ae_of_ae_map measurable_snd.aemeasurable hr
  have hmem (j : Fin 4) : ∀ᵐ x ∂η j, x.1 ∈ K :=
    ae_mem_vanishCloseLowLimitMeasure (hsnd j (hdir j)) (hsnd j (hball j))
  have hκ₀ {x : Ray} (hx : x ∈ K) : 0 ≤ κ x :=
    mul_nonneg hπ.le (vanishCloseRayBox_magnitude hx).1
  have hint (j : Fin 4) {Z : Type} [NormedAddCommGroup Z] {G : Ray × 𝕋 → Z}
      (hG : ContinuousOn G (K ×ˢ univ)) : Integrable G (η j) := by
    have hi := hG.integrableOn_compact (μ := η j)
      ((isCompact_vanishCloseRayBox outer 0 N).prod isCompact_univ)
    have hm : ∀ᵐ x ∂η j, x ∈ K ×ˢ (univ : Set 𝕋) := (hmem j).mono fun x hx ↦ ⟨hx, mem_univ _⟩
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi
  have hoffV {f : Ray → ℝ} (hfs : tsupport f ⊆ V) {x : Ray} (hx : x ∉ V) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfs h)
  have hVN {x : Ray} (hx : N < x 10) : x ∉ V := fun h ↦
    ((mul_lt_mul_of_pos_left hx hπ).trans (show κ x < _ from h)).not_ge hN
  have hlimit {Φ : Fin 4 → Ray × 𝕋 → ℝ} {ψ : Ray → ℝ}
      (hΦ : ∀ j, ContinuousOn (Φ j) (K ×ˢ univ)) (hΦN : ∀ j x, N < x.1 10 → Φ j x = 0)
      (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
      (h : VanishCloseLowPrelimit ho B phase H θ X Yp Ym Φ ψ) :=
    sum_integral_eq_of_vanishCloseLowPrelimit F hdir hball hface hdir₀ hface₀ hpos hΦ hΦN hψ hψc h
  -- the harmonics
  have hharm {w : Fin 4 → ℂ} {n : ℤ} {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V)
      (h : VanishCloseLowPrelimit ho B phase H θ X Yp Ym
        (vanishCloseLowHarmonicReadout w n f) 0) :
      (∑ j, w j * ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂η j).re = 0 := by
    have hc : Continuous fun x : Ray × 𝕋 ↦ (f x.1 : ℂ) * AddCircle.fourier n x.2 :=
      (Complex.continuous_ofReal.comp (hf.continuous.comp continuous_fst)).mul
        ((AddCircle.fourier n).continuous.comp continuous_snd)
    have h' := hlimit (Φ := vanishCloseLowHarmonicReadout w n f) (ψ := 0)
      (fun j ↦ (Complex.continuous_re.comp (hc.const_mul (w j))).continuousOn)
      (fun j x hx ↦ by
        simp only [vanishCloseLowHarmonicReadout, hoffV hfs (hVN hx), Complex.ofReal_zero, zero_mul,
          mul_zero, Complex.zero_re]) continuous_zero HasCompactSupport.zero h
    simp only [Pi.zero_apply, integral_zero] at h'
    rw [Complex.re_sum, ← h']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    exact (integral_re ((hint j hc.continuousOn).const_mul (w j))).symm
  have hreim {Z : ℂ} (h : ∀ z : ℂ, (z * Z).re = 0) : Z = 0 := by
    refine Complex.ext ?_ ?_
    · simpa only [one_mul, Complex.zero_re] using h 1
    · simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        neg_zero, zero_mul, zero_sub, neg_mul, one_mul, neg_neg, Complex.zero_im] using
          h (-Complex.I)
  have horth : VanishCloseLowOrthogonal κ η := by
    refine ⟨fun s n hn f hf hfc hfs ↦ hreim fun z ↦ ?_, fun n f hf hfc hfs ↦ hreim fun z ↦ ?_⟩
    · have h := hharm hf hfs (hdiag s n hn z f hf hfc hfs)
      rw [Finset.sum_eq_single (if s then 0 else 1) (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Pi.single_eq_same] at h
      rw [lowLimit_square]
      exact h
    · have h := hharm hf hfs (hcross n z f hf hfc hfs)
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using h
  -- the frame on the support of a test
  let k : C(Ray, Icc (0 : ℝ) (1 / 8)) :=
    ⟨fun x ↦ projIcc 0 (1 / 8) h01 (κ x), continuous_projIcc.comp hκ⟩
  have hk {x : Ray} (hx₀ : 0 ≤ κ x) (hx : x ∈ V) : ((k x : ℝ)) = κ x := by
    change ((projIcc 0 (1 / 8) h01 (κ x) : Icc (0 : ℝ) (1 / 8)) : ℝ) = κ x
    rw [projIcc_of_mem h01 ⟨hx₀, (h8 ▸ (show κ x < classTwoThreshold from hx)).le⟩]
  have hfC {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous fun x : Ray × 𝕋 ↦ (f x.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hf.continuous.comp continuous_fst)
  obtain ⟨r, hr, _⟩ := hrow hp₁ hodd hP hg h₀ heven hanti k
  have hrr {x : Ray × 𝕋} (hxK : x.1 ∈ K) (hx : x.1 ∈ V) (i : Fin 2) :
      r i x = oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) i := by
    have h := hr i x.1 (vanishCloseLowAngle x.2)
    rw [coe_vanishCloseLowAngle, hk (hκ₀ hxK) hx] at h
    exact h
  have hsq {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V) (i : Fin 2) :
      ContinuousOn (fun x : Ray × 𝕋 ↦ f x.1 *
        ‖oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) i‖ ^ 2)
          (K ×ˢ univ) := by
    refine ((hf.continuous.comp continuous_fst).mul
      ((r i).continuous.norm.pow 2)).continuousOn.congr fun x hx ↦ ?_
    change _ = f x.1 * ‖r i x‖ ^ 2
    by_cases hxV : x.1 ∈ V
    · rw [hrr hx.1 hxV]
    · simp only [hoffV hfs hxV, zero_mul]
  have hcr {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V) :
      ContinuousOn (fun x : Ray × 𝕋 ↦ (f x.1 : ℂ) *
        (oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) 0 *
          conj (oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) 1)))
            (K ×ˢ univ) := by
    refine ((hfC hf).mul ((r 0).continuous.mul
      (Complex.continuous_conj.comp (r 1).continuous))).continuousOn.congr fun x hx ↦ ?_
    change _ = (f x.1 : ℂ) * (r 0 x * conj (r 1 x))
    by_cases hxV : x.1 ∈ V
    · rw [hrr hx.1 hxV, hrr hx.1 hxV]
    · simp only [hoffV hfs hxV, Complex.ofReal_zero, zero_mul]
  -- the drift matrix and the slow symbol
  have hKc : IsClosed K := (isCompact_vanishCloseRayBox outer 0 N).isClosed
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ L.field δ c x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
      (L.metric_pos_box hx)).continuousWithinAt
  let e (x : Ray) : ℝ := resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x)
  have he : ContinuousOn e K := by
    refine ((hcont 1).snd.sub (continuousOn_const (c := 2 * c))).congr fun x _ ↦ ?_
    have h₁ : (L.field δ c x 1).2 = 2 * c + e x :=
      (logFaceRayField_action L.k L.mom L.Ω δ c x 1).trans (mul_one _)
    change e x = (L.field δ c x 1).2 - 2 * c
    rw [h₁, add_sub_cancel_left]
  obtain ⟨e', he'⟩ := ContinuousMap.exists_restrict_eq hKc
    (⟨K.domRestrict e, he.domRestrict⟩ : C(K, ℝ))
  have hee {x : Ray} (hx : x ∈ K) : e' x = e x := DFunLike.congr_fun he' ⟨x, hx⟩
  obtain ⟨G, hG, _⟩ := hdrift hp₂ hodd hP hg h₀ heven hanti c δ k e'
  have hGe {x : Ray × 𝕋} (hxK : x.1 ∈ K) (hx : x.1 ∈ V) (i j : Fin 2) :
      G i j x = vanishCloseLowDrift p hPc hgc c δ (e x.1)
        (vanishCloseLowAngle x.2, κ x.1) i j := by
    have h := hG i j x.1 (vanishCloseLowAngle x.2)
    rw [coe_vanishCloseLowAngle, hk (hκ₀ hxK) hx, hee hxK] at h
    exact h
  let S (s : Bool) (f : Ray → ℝ) (x : Ray) : ℝ :=
    fderiv ℝ f x ((L.field δ c x 0).1 - (L.field δ c x 1).1 -
      (lowSheetSign s * deriv β (κ x)) • (L.field δ c x 0).1)
  have hS₀ (s : Bool) (f : Ray → ℝ) {x : Ray} (hx : x ∉ tsupport f) : S s f x = 0 := by
    have h : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
    simp only [S, h, zero_apply]
  have hS (s : Bool) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V) :
      ContinuousOn (S s f) K := by
    intro x hx
    by_cases hxf : x ∈ tsupport f
    · have hkx : κ x ∈ Ioo a u :=
        ⟨ha.trans_le (hκ₀ hx), (show κ x < 1 / 8 from hfs hxf).trans hu⟩
      have hd : ContinuousWithinAt (fun y ↦ deriv β (κ y)) K x :=
        (ContinuousAt.comp (f := κ) ((hβs.continuousOn_deriv_of_isOpen isOpen_Ioo
          (by simp)).continuousAt (isOpen_Ioo.mem_nhds hkx)) hκ.continuousAt).continuousWithinAt
      have hf' : ContinuousWithinAt (fderiv ℝ f) K x :=
        (hf.continuous_fderiv (by simp)).continuousWithinAt
      exact hf'.clm_apply (((hcont 0 x hx).fst.sub (hcont 1 x hx).fst).sub
        ((continuousWithinAt_const.mul hd).smul (hcont 0 x hx).fst))
    · refine (ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_).continuousWithinAt
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with y hy
      exact (hS₀ s f hy).symm
  have hdg (s : Bool) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V) :
      ContinuousOn (fun x : Ray × 𝕋 ↦ S s f x.1 + f x.1 * (2 * (vanishCloseLowDrift p hPc hgc c δ
        (e x.1) (vanishCloseLowAngle x.2, κ x.1) (vanishCloseLowSlot s)
          (vanishCloseLowSlot s)).re)) (K ×ˢ univ) := by
    have hm : MapsTo Prod.fst (K ×ˢ (univ : Set 𝕋)) K := fun x hx ↦ hx.1
    refine ((hS s hf hfs).comp continuousOn_fst hm).add ?_
    refine ((hf.continuous.comp continuous_fst).mul ((continuous_const (y := (2 : ℝ))).mul
      (Complex.continuous_re.comp (G (vanishCloseLowSlot s)
        (vanishCloseLowSlot s)).continuous))).continuousOn.congr fun x hx ↦ ?_
    change _ = f x.1 * (2 * (G (vanishCloseLowSlot s) (vanishCloseLowSlot s) x).re)
    by_cases hxV : x.1 ∈ V
    · rw [hGe hx.1 hxV]
    · simp only [hoffV hfs hxV, zero_mul]
  let J (s : Bool) : C(Ray × 𝕋, ℂ) := if s then ⟨fun x ↦ conj (G 0 1 x), by fun_prop⟩ else G 1 0
  have hrt (s : Bool) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ V) :
      ContinuousOn (fun x : Ray × 𝕋 ↦ (f x.1 : ℂ) * vanishCloseLowCrossRate
        (vanishCloseLowDrift p hPc hgc c δ (e x.1) (vanishCloseLowAngle x.2, κ x.1)) s)
          (K ×ˢ univ) := by
    refine ((hfC hf).mul (J s).continuous).continuousOn.congr fun x hx ↦ ?_
    by_cases hxV : x.1 ∈ V
    · refine congrArg ((f x.1 : ℂ) * ·) ?_
      cases s
      · exact (hGe hx.1 hxV 1 0).symm
      · exact congrArg conj (hGe hx.1 hxV 0 1).symm
    · change _ = (f x.1 : ℂ) * J s x
      simp only [hoffV hfs hxV, Complex.ofReal_zero, zero_mul]
  -- assembly
  refine ⟨⟨η, hη, hmem, horth, fun f hf hfc hfs ↦ ?_, fun s f hf hfc hfs ↦ ?_⟩, fun _ ↦ rfl⟩
  · let A (j : Fin 4) (x : Ray × 𝕋) : ℝ :=
      if j = 0 then f x.1 *
        ‖oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) 0‖ ^ 2
      else if j = 1 then f x.1 *
        ‖oscillatorLowDisplacementRow p hPc hgc (vanishCloseLowAngle x.2, κ x.1) 1‖ ^ 2 else 0
    have hA (j : Fin 4) : ContinuousOn (A j) (K ×ˢ univ) := by
      fin_cases j
      · exact hsq hf hfs 0
      · exact hsq hf hfs 1
      · exact continuousOn_const
      · exact continuousOn_const
    have h := hlimit (Φ := vanishCloseLowGramReadout p hPc hgc f) (fun j ↦ (hA j).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (hcr hf hfs))))) (fun j x hx ↦ by
          simp only [vanishCloseLowGramReadout, hoffV hfs (hVN hx), Complex.ofReal_zero, zero_mul,
            mul_zero, Complex.zero_re, ite_self, add_zero]) hf.continuous hfc (hgram f hf hfc hfs)
    have hs := (lowLimit_sum (w := vanishCloseLowCross) (fun j ↦ hint j (hA j))
      fun j ↦ hint j (hcr hf hfs)).symm.trans h
    have hsA : ∑ j, ∫ x, A j x ∂η j = (∫ x, A 0 x ∂η 0) + ∫ x, A 1 x ∂η 1 := by
      rw [Fin.sum_univ_four]
      have h₂ : ∫ x, A 2 x ∂η 2 = 0 := integral_zero _ _
      have h₃ : ∫ x, A 3 x ∂η 3 = 0 := integral_zero _ _
      rw [h₂, h₃, add_zero, add_zero]
    rw [hsA] at hs
    rw [← hs]
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
    push_cast
    rfl
  · let i₀ : Fin 4 := if s then 0 else 1
    let A₀ (x : Ray × 𝕋) : ℝ := S s f x.1 + f x.1 * (2 * (vanishCloseLowDrift p hPc hgc c δ
      (e x.1) (vanishCloseLowAngle x.2, κ x.1) (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re)
    let A (j : Fin 4) (x : Ray × 𝕋) : ℝ := if j = i₀ then A₀ x else 0
    have hA (j : Fin 4) : ContinuousOn (A j) (K ×ˢ univ) := by
      by_cases hj : j = i₀
      · simp only [A, hj, ite_true]
        exact hdg s hf hfs
      · simp only [A, hj, ite_false]
        exact continuousOn_const
    have h := hlimit (Φ := vanishCloseLowEvolutionReadout L p hPc hgc δ c s f) (ψ := 0)
      (fun j ↦ (hA j).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (hrt s hf hfs))))) (fun j x hx ↦ by
          have h₁ : S s f x.1 = 0 := hS₀ s f fun h ↦ hVN hx (hfs h)
          change (if j = i₀ then S s f x.1 + f x.1 * _ else 0) + 2 * (_ * ((f x.1 : ℂ) * _)).re = 0
          simp only [h₁, hoffV hfs (hVN hx), Complex.ofReal_zero, zero_mul, mul_zero,
            Complex.zero_re, ite_self, add_zero]) continuous_zero HasCompactSupport.zero
              (hevol s f hf hfc hfs)
    have hs := (lowLimit_sum (w := vanishCloseLowCross) (fun j ↦ hint j (hA j))
      fun j ↦ hint j (hrt s hf hfs)).symm.trans h
    have hsA : ∑ j, ∫ x, A j x ∂η j = ∫ x, A₀ x ∂η i₀ := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp only [A, hj, ite_false, integral_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [A, ite_true]
    simp only [Pi.zero_apply, integral_zero] at hs
    rw [hsA] at hs
    rw [lowLimit_square]
    exact hs

end NLW

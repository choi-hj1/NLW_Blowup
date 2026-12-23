module

public import NLW.Acoustic.TimeLineFromBasicB

/-! # Discharging coefficient and pairing inputs for the time-line right inverse

Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). Building on `NLW.Acoustic.TimeLineFromBasicB`,
this module:

1. converts `TubeBasicB` on a dense source set into `PairedEnergyInequality`
   for the unsigned product of source and energy norms;
2. shows that masking the lifted forcing to the chart core leaves it
   unchanged when the transverse cutoff is supported in the core;
3. restates `graphCarrierTimeLineRightInverse_of_pairedTubeRealizations` with
   the `L^∞` coefficient family `b` constructed via `timeLineCoreCoefficientLp`,
   the `PairedEnergyInequality` replaced by `TubeBasicB` on a dense set, and
   the core indicator removed from the lifted forcing condition.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section BasicB

variable {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Section 5.4, (5.40) and Section 6.5: the a priori form of (5.40) on a dense set of sources
implies the paired energy inequality for the unsigned product of source and energy norms, with
coercivity constant `1 / K` and upper constant `1`, where `K = ρ * (32 * (k + s) / ε) * σ`. -/
theorem pairedEnergyInequality_of_tubeBasicB
    {H : Type*} [NormedAddCommGroup H] {G : S →L[ℝ] E} {P : ι → E →L[ℝ] S}
    {D : Set S} {ε k Cb s ρ σ : ℝ}
    (h : TubeBasicB H G P D ε k Cb s ρ σ) (hD : Dense D) (hε : 0 < ε) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hK : 0 < ρ * (32 * (k + s) / ε) * σ) :
    PairedEnergyInequality G P (fun _ f u ↦ ‖f‖ * ‖u‖)
      (1 / (ρ * (32 * (k + s) / ε) * σ)) 1 :=
  (pairedEnergyInequality_of_norm_le hK).mp (h.norm_le hD hε hk hs hρ)

end BasicB

section Lift

/-- On a time-line chart, if the transverse cutoff is supported in the core,
masking the lifted forcing function to the core leaves it unchanged. -/
theorem core_indicator_acousticLift_eq {r : ℝ} {χ : ℝ → ℝ}
    (hs : tsupport χ ⊆ {η : ℝ | |η| < r / 2}) (f : ℝ × Space → ℝ) :
    {z : (ℝ × Space) × ℝ | |z.2| < r / 2}.indicator (fun z ↦ χ z.2 * f z.1) =
      fun z ↦ χ z.2 * f z.1 := by
  ext z
  by_cases hz : |z.2| < r / 2
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    have hχ : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h))
    rw [hχ, zero_mul]

end Lift

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- Section 6.5, Theorem 3(ii), at order 40. Restates
`graphCarrierTimeLineRightInverse_of_pairedTubeRealizations` with three chart-level inputs
discharged from `NLW.Acoustic.TimeLineFromBasicB`:

- the `L^∞` coefficient family `b` is built via `timeLineCoreCoefficientLp`
  and its almost-everywhere core-indicator identity follows from
  `memLp_core_indicator_acousticTubeCoefficientWithInsertion`;
- `PairedEnergyInequality` is replaced by `TubeBasicB` on a dense subset `D`
  of the source space `S`, with uniform bound constant
  `K = ρ * (32 * (k + s) / εB) * σ`;
- the core indicator on the lifted forcing `χ z.2 * Fs 0 z.1` is dropped
  using `tsupport χ ⊆ chart[r / 2]`. -/
theorem graphCarrierTimeLineRightInverse_of_tubeBasicB
    {ι E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C εB k Cb s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hK : 0 < ρ * (32 * (k + s) / εB) * σ)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      ∃ a₀ : Q → Tube → ℝ, (∀ q, Measurable (a₀ q)) ∧
        (∀ n : ℕ, ∀ q, ContinuousOn (a₀ q)
          ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ)) ∧
        (∀ q, Continuous (fun z ↦ a q z - a₀ q (z, 0))) ∧
        (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
        ∀ F : AcousticSegmentJet 40 univ B,
          (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i → AcousticSegmentIBP Ω i (F p) (F q)) →
          ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
          InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
          eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
          let ν := timeLineChartMeasure v e r
          let μ := (volume.restrict (I[n] ×ˢ B)).prod ν
          let core : Set Tube := {z | |z.2| < r / 2}
          let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀
            (fun q z ↦ a q z - a₀ q (z, 0))
          let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
          let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
          ∃ (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S) (D : Set S)
            (read : E →L[ℝ] AcousticWeakTubeJet 41 I[n] B ν)
            (test : ι → Lp ℝ 2 μ → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] ℝ)
            (rhs : S →L[ℝ] Lp ℝ 2 μ) (f : S) (l : Filter ι),
            l.NeBot ∧ Dense D ∧
            (∀ i, IsCompactOperator (P i)) ∧ TubeBasicB H G P D εB k Cb s ρ σ ∧
            (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
            (∀ y, Tendsto (fun i ↦ test i y) l
              (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b)))) ∧
            (∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ) ∧
            ((rhs f : Tube → ℝ) =ᵐ[μ] fun z ↦ χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1) ∧
            ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * ‖f‖ ≤ C * ‖Fs‖) :
    GraphCarrierTimeLineRightInverse α R profile := by
  let K := ρ * (32 * (k + s) / εB) * σ
  refine graphCarrierTimeLineRightInverse_of_pairedTubeRealizations
    (ι := ι) (E := E) (S := S) (c := 1 / K) (K := 1)
    hv hirr he hδ hγ hε hC ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨a₀, ha₀, hcont, hdiff, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq, hf, hbudget⟩ :=
    hchart F hF n r χ hr hi hχ hc hs hn
  let ν := timeLineChartMeasure v e r
  let μ := (volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R)).prod ν
  let core : Set Tube := {z | |z.2| < r / 2}
  let a := graphTrialTimeLineCoefficient α δ γ ψ
  let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀
    (fun q z ↦ a q z - a₀ q (z, 0))
  let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
  have hSfin : SFinite ν := by
    have : IsLocallyFiniteMeasure ν := by
      have : IsLocallyFiniteMeasure
          (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
        (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
      dsimp only [ν, timeLineChartMeasure]
      infer_instance
    infer_instance
  have hb (q : Q) : (b q : Tube → ℝ) =ᵐ[μ] core.indicator (a₁ q) :=
    coeFn_timeLineCoreCoefficientLp
      (memLp_core_indicator_acousticTubeCoefficientWithInsertion hr hi q (ha₀ q)
        (hcont n q) (hdiff q) ν)
  have hp : PairedEnergyInequality G P (fun _ u v ↦ ‖u‖ * ‖v‖) (1 / K) 1 :=
    pairedEnergyInequality_of_tubeBasicB hB hD hεB hk hsB hρ hK
  refine ⟨b, G, P, fun _ u v ↦ ‖u‖ * ‖v‖, read, test, rhs, f, l,
    hl, hb, hP, hp, hd, ht, heq, ?_, ?_⟩
  · dsimp only [core]
    rw [core_indicator_acousticLift_eq hs]
    exact hf
  · simpa only [one_div_one_div, K] using hbudget

end TimeLine

end NLW

module

public import NLW.Scalar.LevelGapCommutatorSlice
public import NLW.Scalar.LevelGapProjectedTransport

import NLW.Acoustic.GraphTrialUniformMetric
import NLW.Acoustic.GraphCoefficientTimeExtension
import NLW.Acoustic.GraphSourceCutoffs
import NLW.Scalar.BackwardCoefficientMoment
import NLW.Scalar.FourierField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Realized drift moments for the level-gap row costs

Compare (9.3), for Lemma 9.4 (scalar level gap). The row costs of `LevelGapUniformCosts` are
conditional on common bounds for the drift slices, chosen before the temporal schedule and before
the reference scale `h`. This module supplies, for the actual extended graph drift `B h` of the
realized trial (the data of `exists_forward_blowup_of_periodic_graph_base_punctured`), the common
compact support and the `h`-uniform projected-transport Fourier moments of every order at most
`100`, with one set of constants for all `h ∈ (0, hTrial)` and all times.

In particular it supplies the hypothesis
`(2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M₀`
of `exists_uniform_level_gap_lower_source_slice_cost` and
`exists_uniform_level_gap_hill_row_mass_cost` for the realized drift.

Not supplied here: the high moments of order growing with the number of
active levels (they need the full scaled jets, with an `H`-loss), the Hill
cutoff and potential moments, and the final assembly into `GapCost`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Sc" => 𝓢(Space, ℂ)

/-- Compare (9.3), for Lemma 9.4: on a fixed compact support, common spatial jet bounds of order `N`
give common projected-transport moments of every order `j` with `j + 2 ≤ N`. The constants depend
only on the support, the jet bound and `j`. -/
theorem exists_uniform_projected_transport_moments_of_jets
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D) (N : ℕ) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ b : Fin 3 → Sc,
      (∀ i, tsupport (b i : Space → ℂ) ⊆ K) →
      (∀ i n, n ≤ N → ∀ x, ‖iteratedFDeriv ℝ n (b i : Space → ℂ) x‖ ≤ D) →
      ∀ j, j + 2 ≤ N →
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ j) ≤ M j := by
  let c := 2 * (2 * Real.pi)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let q (j : ℕ) := fourierL1Constant * (2 ^ (j + 2) * (1 + 3 ^ (j + 2))) *
    Real.sqrt (volume.real K)
  have hq (j : ℕ) : 0 ≤ q j := by
    have := fourierL1Constant_nonneg
    dsimp only [q]
    positivity
  refine ⟨fun j ↦ c * (3 * (q j * D)), fun j ↦ by have := hq j; positivity, ?_⟩
  intro b hs hb j hj
  have hm (i : Fin 3) := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
    j ((b i).smooth ⊤) hK (hs i) hD
    (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hb i 0 (Nat.zero_le _) x)
    (hb i (j + 2) hj)
  have he (i : Fin 3) : (⇑(𝓕 (b i) : Sc)) = 𝓕 (b i : Space → ℂ) := SchwartzMap.fourier_coe _
  have hI (i : Fin 3) : Integrable (fun z ↦ japaneseBracket z ^ j * ‖𝓕 (b i) z‖) := by
    simp_rw [he]; exact (hm i).1
  have hsum : 2 * (∫ z, projectedTransportDensity b z * japaneseBracket z ^ j) =
      c * ∑ i, ∫ z, japaneseBracket z ^ j * ‖𝓕 (b i) z‖ := by
    simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul, integral_const_mul, c]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
    apply congrArg (fun x : ℝ ↦ 2 * (2 * (Real.pi * x)))
    exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ _ : Fin 3, q j * D := Finset.sum_le_sum fun i _ ↦ by simp_rw [he]; exact (hm i).2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Compare (9.3), for Lemma 9.4 (scalar level gap), realized drift moments. For the actual extended
graph drift `B h` of the realized trial there are one compact set and one family of moment
constants, fixed before `h`, the temporal schedule and the time, such that every Schwartz
representative of a drift slice is supported in the set and has projected-transport moments of all
orders `j ≤ 100` bounded by the constants, for every `h ∈ (0, hTrial)`. -/
theorem exists_graph_join_realized_drift_uniform_moments
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (K : Set Space) (Mmom : ℕ → ℝ), IsCompact K ∧ (∀ j, 0 ≤ Mmom j) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ (a : ℝ) (b : Fin 3 → Sc),
        (∀ i y, b i y = (B h i (a, y) : ℂ)) →
        (∀ i, tsupport (b i : Space → ℂ) ⊆ K) ∧
        ∀ j ≤ 100, (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ j) ≤ Mmom j := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨c, _, D, hD, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  let K := tsupport (graphSourceCutoff hrCoeff hrCoeffR)
  have hK : IsCompact K := (graph_source_cutoff_spec hrCoeff hrCoeffR).2.1
  obtain ⟨Mm, hMm, hmom⟩ :=
    exists_uniform_projected_transport_moments_of_jets hK (zero_le_one.trans hD) 102
  refine ⟨K, Mm, hK, hMm, fun h hh a b hb ↦ ?_⟩
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨hBs, -, -, -, -, -, hBslices, -⟩ := hbound h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ h at hψ
  rw [hψ] at hBs hBslices
  have hsupp (i : Fin 3) : tsupport (b i : Space → ℂ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hyK
    apply hy
    have he := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hrCoeff hrCoeffR 0
      (ψ h) (ψ h) (fun _ ↦ 1) (fun _ ↦ 0) (z := (a, y)) hyK).1
    rw [hb]
    change ((graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) (a, y) i : ℝ) : ℂ) = 0
    rw [he]
    simp
  have hjet (i : Fin 3) (n : ℕ) (hn : n ≤ 102) (x : Space) :
      ‖iteratedFDeriv ℝ n (b i : Space → ℂ) x‖ ≤ D := by
    have hfun : (b i : Space → ℂ) = Complex.ofRealLI ∘
        (fun y ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) (a, y) i) := by
      funext y
      rw [hb]
      rfl
    have hs : ContDiff ℝ ∞ (fun y ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) (a, y) i) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
        (hBs.comp (contDiff_const.prodMk contDiff_id))
    rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)]
    exact (norm_iteratedFDeriv_graph_drift_component_le hBs a x i n).trans (hBslices n hn a x)
  exact ⟨hsupp, fun j hj ↦ hmom b hsupp hjet j (by omega)⟩

end NLW

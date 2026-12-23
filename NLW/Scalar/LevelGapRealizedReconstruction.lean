module

public import NLW.Scalar.LevelGapIntegratedCommutator

import NLW.Scalar.LevelGapScheduledError
import NLW.Scalar.LevelGapPhysicalAssembly
import NLW.Scalar.LevelGapPhysicalInterval

/-! # Realized reconstruction rows

This module is a conditional reduction. Its inputs are the exact Fourier
reconstruction of the weighted physical commutator for the two neighboring
levels, four remainder bounds, and the integrated annular bound. The
constants `D`, `M` and `Bud` are chosen after `h` and the schedule. The module
does not prove any uniformity of them.

The principal Weyl block of the reconstruction may be taken at any Hill phase.
Only the identity square factor enters, which is the radial cutoff of the
physical transition.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Any two rows with the radial insertion data of the physical Hill pair are
the Fourier rows of the Weyl block, whatever Hill phase is used in it. -/
theorem eq_physical_gap_hill_row_of_insertion
    (K width : ℕ → ℝ) (i : ℕ) (V₀ : ℝ → ℝ) (Pm : ℝ → Mat) (H Θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y₀ : Space)
    (Q : Blocks) (p₁ p₂ : 𝓢(ST, ℂ)) (η : Fin 2 → L²) :
    let χ := levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)
    let profile := levelGapPhysicalProfile V₀ Pm χ 1 (fun z ↦ levelScheduleMetric g z.1 z.2) H Θ a
    let W := levelGapPhysicalMatrixKernel profile y₀
    let cutoff := fun y ξ ↦ (χ (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ)
    let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
    let v : Fin 2 → 𝓢(Space, ℂ) :=
      ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
    (∀ j k u, Q j k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ j k) u) →
    (∀ k, (η k : Space → ℂ) =ᵐ[volume] weylFourierOp (volume + Measure.dirac (0 : Space))
      (levelGapShiftAmplitude cutoff (cutoff y₀)) (v k)) →
    ∀ k, η k = T (physicalGapRow (levelGapWeylBlock Q z) k) := by
  intro χ profile W cutoff z v hQ hη k
  exact Lp.ext ((hη k).trans
    (fourier_physical_gap_hill_insertion_rows K width i V₀ Pm H Θ g a y₀ Q p₁ p₂ hQ k).symm)

/-- The Fourier transforms of the two physical Schwartz slices are the
scaled displacement and the covariant velocity of the test. -/
private theorem coe_fourier_physical_gap_slices
    {B : Fin 3 → ST → ℝ} (hB : ∀ l, ContDiff ℝ ∞ (B l)) {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (H : ℝ → ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (a : ℝ)
    (hp₁ : ∀ y, p₁ (a, y) = (((H a)⁻¹ * w (a, y) : ℝ) : ℂ))
    (hp₂ : ∀ y, p₂ (a, y) = ((scalarTransport (fun l ↦ B l ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ)) (k : Fin 2) :
    ⇑((![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)] :
        Fin 2 → 𝓢(Space, ℂ)) k) =
      (![fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ),
        fun ξ ↦ weightedLevelTestFourier
          (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)] :
        Fin 2 → Space → ℂ) k := by
  have hv (p : 𝓢(ST, ℂ)) (Z : ST → ℝ) (hp : ∀ y, p (a, y) = (Z (a, y) : ℂ)) :
      ⇑(𝓕 (physicalGapSchwartzSlice p a) : 𝓢(Space, ℂ)) =
        fun ξ ↦ weightedLevelTestFourier Z (a, ξ) := by
    rw [SchwartzMap.fourier_coe, funext fun y ↦ (physicalGapSchwartzSlice_apply p a y).trans (hp y)]
    rfl
  fin_cases k
  · exact hv p₁ (fun z ↦ (H a)⁻¹ * w z) hp₁
  · exact hv p₂ _ fun y ↦ (hp₂ y).trans (congrArg Complex.ofReal
      (scalarTransport_slice_eq_physical_gap_velocity hB hw a y))

/-- Conditional reduction for Section 9.2, Lemma 9.4, summed over the two neighboring levels.

The hypotheses are the exact reconstruction rows, the four remainder bounds
(slots of `D k i n`, with time envelope `D k i (N a)` times the source density
on active times) and the integrated annular bound `hann`. `D`, `M` and `Bud`
are chosen after `h` and the schedule. The reconstruction may use a Weyl block
at any Hill phase `Θ i`, since only its identity square factor enters. -/
theorem lpNorm_sq_scheduled_gap_commutator_le_of_stage_remainders
    {r R c δ a₀ h Cw b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ)
    (p₁ p₂ : 𝓢(ST, ℂ)) (C : ℕ → ℝ → Blocks)
    (V₀ : ℝ → ℝ) (Smat : ℕ → ℝ → Mat) (y₀ : Space) (Θ : ℕ → ℝ → ℝ)
    (M Bud : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) (hBud : ∀ n, 0 ≤ Bud n)
    (D : Fin 4 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let P := physicalLevelOperator B g V b
    let F := smoothLevel (100 * δ) (δ / 32) A t j
    let f := weightedPhysicalGapLevel r H g B V b K width A F w
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (P w) z
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    let μ := ((volume : Measure ℝ).restrict (Ioi a₀)).restrict {a | max j 1 ≤ N a}
    let θ := fun i ↦ levelRamp (A i) (Real.sqrt (A i))
    let s := fun i a ↦ levelGapWeylBlock (C i a) (WithLp.toLp 2
      (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a))
    let sq := fun i a ↦ θ i a ^ 2 * Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖s i a‖ ^ 2
    let χ := fun i ↦ levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)
    let Z₁ := fun z : ST ↦ (H z.1)⁻¹ * (w : ST → ℝ) z
    let Z₂ := fun z : ST ↦ scalarTransport (fun l ↦ B l ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap z.1 z.2)
    (∀ a y, p₁ (a, y) = (Z₁ (a, y) : ℂ)) →
    (∀ a y, p₂ (a, y) = (Z₂ (a, y) : ℂ)) →
    (∀ i a l k u,
      let W := levelGapPhysicalMatrixKernel
        (levelGapPhysicalProfile V₀ (Smat i) (χ i) 1 (fun z ↦ levelScheduleMetric g z.1 z.2)
          H (levelGapFastPhase h δ) a) y₀
      C i a l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u) →
    (∀ i, i + 1 = j ∨ i = j → Integrable (sq i) μ ∧
      (∫ a, sq i a ∂μ) ≤ ∫ a, Bud (N a - 1) * density a ∂μ) →
    (∀ i, i + 1 = j ∨ i = j → ∀ᵐ a ∂μ, i < N a →
      ∃ Q : Blocks,
        (∀ l k u,
          let W := levelGapPhysicalMatrixKernel
            (levelGapPhysicalProfile V₀ (Smat i) (χ i) 1 (fun z ↦ levelScheduleMetric g z.1 z.2)
              H (Θ i) a) y₀
          Q l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u) ∧
        let s' := levelGapWeylBlock Q (WithLp.toLp 2
          (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a))
        ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
          ‖P₁‖ ≤ M i ∧ ‖P₂‖ ≤ M i ∧ (∀ k, ‖rem k‖ ^ 2 ≤ D k i (N a) * density a) ∧
          (fun ξ ↦ weightedLevelTestFourier (f i) (a, ξ)) =ᵐ[volume]
            ((θ i a * Real.exp (-F a)) • (P₁ (T s'.fst) - P₂ (T s'.snd)) + ∑ k, rem k : L²)) →
    let G := (if j = 0 then 0 else f (j - 1)) - f j
    let E := fun n ↦ 8 * ∑ l ∈ Finset.range (n + 1), ∑ k, D k l (n + 1)
    let GapCost n := 4 * (∑ i ∈ Finset.range (n + 2), 4 * M i ^ 2) * Bud n + 4 * E n
    (∀ n, 0 ≤ GapCost n) ∧ lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a₀) ^ 2 ≤
      ∫ a, GapCost (N a - 1) * density a ∂μ := by
  intro H N kernels P F f q Wplus Wminus X Y density μ θ s sq χ Z₁ Z₂ hp₁ hp₂ hC hann hrow
    G E GapCost
  have hN : Measurable N := measurable_level_gap_count hs
  have hρ (a : ℝ) : 0 ≤ density a := mul_nonneg
    (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hI (L : ℕ → ℝ) : Integrable (fun a ↦ L (N a) * density a) μ :=
    (integrable_scheduled_gap_source_density (K := K) (γ := 100 * δ) (C := Cw) (b := b)
      hs ht (fun i ↦ (hA i).le) hh hh₁ hδ ha₀ hB hg hV w kernels L).restrict.congr
        (.of_forall fun _ ↦ mul_assoc _ _ _)
  have henv (i : ℕ) := integrable_scheduled_gap_remainder_envelopes hN hρ hI D hD i
  let err := fun i a (k : Fin 4) ↦ if i < N a then D k i (N a) * density a else 0
  have herr₀ (i : ℕ) (a : ℝ) (k : Fin 4) : 0 ≤ err i a k := by
    dsimp only [err]
    split_ifs
    · exact mul_nonneg (hD k i _) (hρ a)
    · exact le_rfl
  refine lpNorm_sq_scheduled_gap_commutator_le_of_integrated_rows (b := b) (Cw := Cw)
    hr hh hh₁ hδ ha₀ hg hc hell hK hwid hB hV hs hmono hA ht w j p₁ p₂ C V₀ Smat y₀
    M Bud E hM hBud (henv 0).1 err herr₀ hp₁ hp₂ hC hann (fun i _ ↦ (henv i).2) ?_
  intro i hi
  filter_upwards [hrow i hi] with a ha hact η hη
  obtain ⟨Q, hQ, P₁, P₂, rem, h₁, h₂, hrem, hrec⟩ := ha hact
  have hrows := eq_physical_gap_hill_row_of_insertion K width i V₀ (Smat i) H (Θ i) g a y₀ Q
    p₁ p₂ η hQ (fun k ↦ by
      rw [coe_fourier_physical_gap_slices hB w.property.1 H p₁ p₂ a (hp₁ a) (hp₂ a) k]
      exact hη k)
  refine ⟨P₁, P₂, rem, h₁, h₂, fun k ↦ (hrem k).trans_eq (ite_eq_left hact).symm, ?_⟩
  rw [hrows 0, hrows 1]
  exact hrec

end NLW

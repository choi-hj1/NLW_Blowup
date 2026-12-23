module

public import NLW.Scalar.LevelGapRealizedAssembly
public import NLW.Acoustic.GraphTrialGeometricPotential

import all NLW.Acoustic.GraphTrialGeometricPotential
import all NLW.Scalar.LevelGapDisplacementEstimate
import all NLW.Scalar.LevelGapNeighborCost
import all NLW.Scalar.LevelGapPrincipalSynthesis
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelScheduleBadOutput
import NLW.Scalar.LevelGapOrderedSplits
import NLW.Scalar.LevelGapPhysicalEnergyAssembly

/-! # Principal insertion and reconstruction for the realized level-gap rows

Common mixed jets of the physical free symbols give the two principal
insertions with one budget for the whole slice family. At fixed scale we
combine these with the five ordered splits and the proper-kernel truncation,
then use the integrated annular estimate. The realized potential supplies the
high Fourier moment of the potential part of the displacement coefficient.
-/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²

private theorem neighbor_cost_rows_eq_free
    {a h δ b lo hi s₀ : ℝ} (hh : 0 < h) (ha : s₀ < a)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hBj : ∀ k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B k))
    (hBt : ∀ k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B k)))
    (hgj : ∀ k l, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (g k l))
    (hWj : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 1 W)
    (bs : Fin 3 → Sc) (hbs : ∀ k x, bs k x = (B k (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (h₂ : ∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ))
    (h₁ : ∀ k x, q₁ k x = (levelDisplacementLinear B g b k (a, x) : ℂ))
    (h₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ))
    (x ξ : Space) :
    levelGapNeighborCostRows (sourceScheduleScale h δ) B g lo hi a b q₂ q₁ q₀ g₀ x ξ =
      levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, sourceScheduleScale h δ a • ξ) := by
  obtain ⟨hF, hG⟩ := contDiff_scheduled_principal_synthesis_of_jets ha hB hg hBj hBt hgj hWj
    bs hbs q₂ q₁ q₀ h₂ h₁ h₀
  have he := level_gap_scheduled_principal_rows_eq_physical (δ := δ) (lo := lo) (hi := hi)
    hh hB hg bs hbs q₂ q₁ q₀ h₂ h₁ h₀ (hF.differentiable (by simp)) (hG.differentiable (by simp)) x ξ
  have hm (X Y : Space) : weylShiftSymbol Σ (fun z η ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z η) X Y =
      2 * weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a 1 b) X Y := by
    unfold weylShiftSymbol
    simp_rw [mul_left_comm _ (2 : ℂ), integral_const_mul]
  simpa only [levelGapNeighborCostRows, hm] using he

/-- Section 9.2, Lemma 9.4: common jets of the scaled free principal rows and of the metric give the
principal operators, local insertion errors, and separated insertion errors. The budgets are
quantified before the slice index (which can include both the reference scale and the physical
time). -/
theorem exists_uniform_gap_neighbor_insertion_of_common_jets
    {ι : Type*} {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {K width J : ℕ → ℝ} (i : ℕ) {c C Cb J₀ δ b s₀ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb) (hK : 0 < K i)
    (hw : 0 < width i) (hwK : width i < K i) (hJ₀ : 1 ≤ J₀) (hJ : ∀ n, 1 ≤ J n)
    (hout : 0 < 2 * Cb * K i - 1)
    (hin : C * (K i / (2 * Cb)) ^ 2 < (levelTransitionLo K width i) ^ 2)
    (hup : (levelTransitionHi K width i) ^ 2 < c * (2 * Cb * K i - 1) ^ 2)
    {h a : ι → ℝ} (hh : ∀ u, 0 < h u) (ha : ∀ u, s₀ < a u)
    {B : ι → Fin 3 → ST → ℝ} {g : ι → Fin 3 → Fin 3 → ST → ℝ} {W : ι → ST → ℝ}
    (hB : ∀ u k, ContDiff ℝ ∞ (B u k)) (hg : ∀ u k l, ContDiff ℝ ∞ (g u k l))
    (hBout : ∀ u k t x, x ∉ S → B u k (t, x) = 0)
    (hBj : ∀ u k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B u k))
    (hBt : ∀ u k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B u k)))
    (hgj : ∀ u k l, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (g u k l))
    (hWj : ∀ u, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 1 (W u))
    (hell : ∀ u (x ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ k, ∑ l, g u k l (a u, x) * ξ k * ξ l) ∧
      (∑ k, ∑ l, g u k l (a u, x) * ξ k * ξ l) ≤ C * ‖ξ‖ ^ 2)
    (g₀ : Fin 3 → Fin 3 → ℝ) :
    let H := fun u ↦ sourceScheduleScale (h u) δ
    let G := fun u ↦ levelScheduleMetric (g u) (a u)
    let f (k : Fin 2) (u : ι) (p : Space × Space) :=
      let s := levelGapScaledPhysicalFreeRows (h u) δ (B u) (g u) (W u) b
        (levelTransitionLo K width i) (levelTransitionHi K width i) (a u) p
      if k = 0 then s.2 else s.1
    (∀ u, H u (a u) ∈ Ioc (0 : ℝ) 1) →
    (∀ u, ContDiff ℝ ∞ (G u)) → (∀ u x, x ∉ S → G u x = G u y₀) →
    (∀ u j, j ≤ 11 → ∀ x, ‖iteratedFDeriv ℝ j (G u) x‖ ≤ J₀ ^ j * J₀) →
    (∀ u n j, j ≤ 2 * (2 * n + 25 + 5) + 1 → ∀ x,
      ‖iteratedFDeriv ℝ j (G u) x‖ ≤ J n ^ j * J n / Real.sqrt (H u (a u)) ^ j) →
    (∀ k u x ξ, x ∉ S → f k u (x, ξ) = f k u (y₀, ξ)) →
    (∀ k, PrincipalJetBound (fun _ ↦ univ) 11 (f k)) →
    (∀ k m, PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun u p ↦ (Real.sqrt (H u (a u)) : ℂ) * f k u (levelJetStretch (Real.sqrt (H u (a u))) p))) →
    ∃ M L : ℝ, ∃ Ext : ℕ → ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ n, 0 ≤ Ext n) ∧
    ∀ u n (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B u k (a u, x) * B u l (a u, x) - g u k l (a u, x) : ℝ) : ℂ)) →
      (∀ k x, q₁ k x = (levelDisplacementLinear (B u) (g u) b k (a u, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder (B u) (W u) b (a u, x) : ℂ)) →
      let rows := levelGapNeighborCostRows (H u) (B u) (g u)
        (levelTransitionLo K width i) (levelTransitionHi K width i) (a u) b q₂ q₁ q₀ g₀
      let row (k : Fin 2) := fun x ξ ↦ if k = 0 then (rows x ξ).2 else (rows x ξ).1
      let χ := fun y ξ ↦ (levelGapRadialCutoff (κ * K i) (κ * width i)
        (levelGapAngularRadius (G u y) (H u (a u)) ξ) : ℂ)
      (∀ k ξ, ContDiff ℝ 8 (fun x ↦ row k x ξ - row k y₀ ξ) ∧
        HasCompactSupport (fun x ↦ row k x ξ - row k y₀ ξ)) ∧
      (∀ k, LevelGapNeighborCostDominated Σ (levelGapShiftAmplitude (row k) (row k y₀))) ∧
      ∃ P R E : Fin 2 → L² →L[ℂ] L²,
        (∀ k, ‖P k‖ ≤ M) ∧ (∀ k, ‖R k‖ ≤ H u (a u) * L) ∧
        (∀ k, ‖E k‖ ≤ Ext n * H u (a u) ^ (2 * n + 20)) ∧
        ∀ k (v : Sc) (vL z p : L²), vL =ᵐ[volume] (v : Space → ℂ) →
          z =ᵐ[volume] weylFourierOp Σ (levelGapShiftAmplitude χ (χ y₀)) v →
          p =ᵐ[volume] (enlargedAnnularBand (H u (a u)) (K i) Cb).indicator (⇑vL) →
          weylFourierOp Σ (levelGapShiftAmplitude (row k) (row k y₀)) v =ᵐ[volume]
            (P k z - (R k p + E k vL) : L²) := by
  intro H G f hH hG hGe hGl hGh he hlo hhi
  choose L D hL hD henv using fun k ↦ exists_common_principal_fixed_local_moment
    hH hS y₀ (f k) (he k) (hlo k) (hhi k)
  let M := ∑ k, L k
  let U n := ∑ k, D k n
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hL k
  have hU n : 0 ≤ U n := Finset.sum_nonneg fun k _ ↦ hD k n
  obtain ⟨L', hL', Ext, hExt, hins⟩ := exists_uniform_physical_gap_principal_insertion_of_row_moments
    hS hy₀ i hc hC hCb hK hw hwK hJ₀ hJ hout hin hup U hM hU
  refine ⟨M, L', Ext, hM, hL', hExt, ?_⟩
  intro u n q₂ q₁ q₀ h₂ h₁ h₀ rows row χ
  let bs (k : Fin 3) : Sc :=
    (HasCompactSupport.intro (f := fun x ↦ (B u k (a u, x) : ℂ)) hS
      (fun x hx ↦ by rw [hBout u k (a u) x hx, Complex.ofReal_zero])).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((hB u k).comp (contDiff_const.prodMk contDiff_id)))
  have hr (k : Fin 2) (x ξ : Space) : row k x ξ = f k u (x, H u (a u) • ξ) := by
    have hx := neighbor_cost_rows_eq_free (δ := δ) (lo := levelTransitionLo K width i)
      (hi := levelTransitionHi K width i) (hh u) (ha u) (hB u) (hg u) (hBj u) (hBt u) (hgj u)
      (hWj u) bs (fun _ _ ↦ rfl) q₂ q₁ q₀ h₂ h₁ h₀ x ξ
    simp only [row, rows, f, H, hx]
  have hs (k : Fin 2) : ContDiff ℝ ∞ (uncurry (row k)) := by
    change ContDiff ℝ ∞ (fun p : Space × Space ↦ row k p.1 p.2)
    simp only [hr]
    exact ((hlo k).1 u).comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))
  have hm (k : Fin 2) : Measurable (uncurry (levelGapShiftAmplitude (row k) (row k y₀))) :=
    measurable_levelGapShiftAmplitude (hs k).continuous.measurable
      ((hs k).comp (contDiff_const.prodMk contDiff_id)).continuous.measurable
  have hanc k ξ : ContDiff ℝ 8 (fun x ↦ row k x ξ - row k y₀ ξ) ∧
      HasCompactSupport (fun x ↦ row k x ξ - row k y₀ ξ) := by
    refine ⟨(((hs k).comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const).of_le (by simp),
      HasCompactSupport.intro hS fun x hx ↦ ?_⟩
    rw [hr, hr, he k u x _ hx, sub_self]
  have hen (k : Fin 2) := henv k u n
  simp only [← hr] at hen
  have henv' (k : Fin 2) := hen k
  refine ⟨hanc, ?_, hins (schedule_scale_smooth (h u) δ).continuous (fun k l ↦ (hg u k l).continuous)
    (a u) (hH u) (hell u) (hG u) (hGe u) (hGl u) n (hGh u n) (B u) b q₂ q₁ q₀ g₀ hm hanc ?_⟩
  · intro k
    obtain ⟨A, hAm, hA, hAb, _, hAi, _⟩ := henv' k
    exact ⟨hm k, A, hAm, (integrable_of_gap_fifth_moment hA hAm hAi).1, hAb⟩
  · intro k
    obtain ⟨A, hAm, hA, hAb, hAl, hAi, hAL, hAj, hAD⟩ := henv' k
    refine ⟨A, hAm, hA, hAb, hAl, hAi, hAL.trans ?_, hAj, hAD.trans ?_⟩
    · exact Finset.single_le_sum (fun k _ ↦ hL k) (Finset.mem_univ k)
    · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ ↦ hD k n) (Finset.mem_univ k))
        (pow_nonneg (inv_nonneg.mpr (hH u).1.le) _)

/-- Section 9.2, Lemma 9.4: the common cutoff and coefficient moments suffice for the analytic Hill
data and for all five ordered lower splits. The principal-row anchors and domination can be taken
from `exists_uniform_gap_neighbor_insertion_of_common_jets`. Here the scale is fixed, but the split
bounds are independent of time and of the delays. -/
theorem exists_gap_hill_data_and_ordered_splits_of_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {K width J : ℕ → ℝ} (i : ℕ) {h δ b c C M J₀ s₀ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hJ₀ : 1 ≤ J₀) (hJ : ∀ n, 1 ≤ J n)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (he : ∀ t x, x ∉ S → ∀ k l, g k l (t, x) = g k l (t, y₀))
    (htime : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    (hell : ∀ (a : ℝ) (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ (∑ k, ∑ l, g k l (a, x) * ξ k * ξ l) ∧
      (∑ k, ∑ l, g k l (a, x) * ξ k * ξ l) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (hBj : ∀ k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B k))
    (hBt : ∀ k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B k)))
    (hgj : ∀ k l, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (g k l))
    (hWj : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 1 W)
    {Ld Lf : ℝ} (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf)
    (Ud Uf : ℕ → ℝ) (hUd : ∀ n, 0 ≤ Ud n) (g₀ : Fin 3 → Fin 3 → ℝ) :
    let H := sourceScheduleScale h δ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    ∃ L ≥ (0 : ℝ), ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
    ∀ a, s₀ < a → H a ≤ 1 → ∀ n : ℕ,
      let jet := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ k ≤ 13, ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ J₀ ^ k * J₀) →
      (∀ k ≤ 2 * (2 * n + 25 + 5) + 3, ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ J n ^ k * J n / Real.sqrt (H a) ^ k) →
      ∀ (bs : Fin 3 → Sc) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ k x, bs k x = (B k (a, x) : ℂ)) →
      (∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ)) →
      (∀ k x, q₁ k x = (levelDisplacementLinear B g b k (a, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
      let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
      let row (d : Bool) := fun x ξ ↦ if d then (rows x ξ).2 else (rows x ξ).1
      (∀ d ξ, ContDiff ℝ 8 (fun x ↦ row d x ξ - row d y₀ ξ) ∧
        HasCompactSupport (fun x ↦ row d x ξ - row d y₀ ξ)) →
      (∀ d, LevelGapNeighborCostDominated Σ (levelGapShiftAmplitude (row d) (row d y₀))) →
      let Ad := levelGapDriftDensity B a
      let Af := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
      let m := 2 * (2 * n + 25) + 5
      (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld →
      (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf →
      (∫ z, Ad z * (1 + ‖z‖) ^ m) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
      (∫ z, Af z * (1 + ‖z‖) ^ m ∂Σ) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
      (∃ A : Space → ℝ, Integrable A Σ ∧ ∀ z ξ,
        ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ A z) ∧
      (∃ U V : Space → ℝ, Measurable U ∧ Measurable V ∧ (∀ z, 0 < U z) ∧ (∀ z, 0 < V z) ∧
        Integrable U Σ ∧ Integrable V Σ ∧ LevelGapNeighborCostHillData H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U V) ∧
      ∀ {w : ST → ℝ}, ContDiff ℝ ∞ w → ∀ (s st : Sc),
        (∀ y, s y = (w (a, y) : ℂ)) →
        (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
          (scalarSliceMap a y)) →
        let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
        let U₂ := fun ξ ↦ weightedLevelTestFourier
          (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
        let sd := adjointSpatialDriftSlice bs s
        let z₁ := T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume)
        let Z : Fin 5 → L² := ![z₁, T (sd.toLp 2 volume), z₁, z₁, T ((st + sd).toLp 2 volume)]
        let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
        ∃ R E : Fin 5 → L² →L[ℂ] L²,
          (∀ k, ‖R k‖ ≤ H a * L) ∧ (∀ k, ‖E k‖ ≤ D n * H a ^ (2 * n + 20)) ∧
          ∀ k, levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂ k =ᵐ[volume]
            (R k (P (Z k)) + E k (Z k) : L²) := by
  intro H lo hi
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  obtain ⟨hl, hli, hih, _, _⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hlo : 0 ≤ lo := (half_pos (zero_lt_one.trans_le hK)).le.trans hl.le
  have hhi : lo < hi := hli.trans hih
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hrad : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  obtain ⟨Lq, Uq, hLq, hUq, hcut⟩ := exists_uniform_gap_complement_stage_moments hS hy₀
    hlo hhi hc hR hrad hJ₀ δ hJ
  obtain ⟨L, hL, D, hD, hsplit⟩ := exists_level_gap_ordered_splits_of_moments hH
    (schedule_scale_smooth h δ) hg i hc hM hcM hC hK hw hell y₀ hLq hLd hLf Uq Ud Uf hUq hUd
  refine ⟨L, hL, D, hD, ?_⟩
  intro a ha hsmall n jet hj hlow hhi' bs q₂ q₁ q₀ hb h₂ h₁ h₀ rows row hans hdom Ad Af m hd hf hdu hfu
  have hmetric (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    exact (hell a x ξ).1
  obtain ⟨A, hAm, hA, _, hqm, hqd, hqs, hqb, hAi, hAL, hAj, hAU⟩ :=
    hcut g h a hh hsmall hg he htime hmetric hj hlow n hhi'
  obtain ⟨hamp, hhill⟩ := exists_physical_gap_neighbor_cost_hill_data ha hS y₀ hB hg he hBj hBt hgj hWj
    hlo hhi hc hR hrad hmetric bs hb q₂ q₁ q₀ g₀ h₂ h₁ h₀ ⟨hH a, hsmall⟩ hans hdom hAm hA hAi
    (hqd 0) hqs hqb
  refine ⟨hamp, hhill, ?_⟩
  intro w hw₀ s st hs hst
  have hzero : levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0 =
      levelMetricComplementWeylAmplitude H g lo hi a y₀ :=
    funext fun z ↦ funext fun ξ ↦ levelMetricComplementTimeJetAmplitude_zero H g lo hi a y₀ z ξ
  refine hsplit a hsmall hB hw₀ b q₂ q₁ q₀ g₀ bs s st hb hs hst A hAm hA (hqm 1)
    (hzero ▸ hqd 0) (hzero ▸ hqs 0) (hqs 1) (hzero ▸ hqb 0) (hqb 1) hAi hAL hd hf n hAj
    (hAU.trans ?_) hdu hfu
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_inv₀ (hH a)).mpr hsmall) (by omega)) (hUq n)

private theorem metric_slice_jet_bound
    {g : Fin 3 → Fin 3 → ST → ℝ} {a : ℝ} {n : ℕ} {x : Space} {J : ℝ}
    {jet : Space → Fin 3 → LevelMetric}
    (hjet : ∀ y j, jet y j = iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t y) a)
    (hs : ContDiff ℝ ∞ jet) (hb : ‖iteratedFDeriv ℝ n jet x‖ ≤ J) :
    ‖iteratedFDeriv ℝ n (levelScheduleMetric g a) x‖ ≤ J := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ LevelMetric) 0
  have he : levelScheduleMetric g a = pr ∘ jet := by
    funext y
    change levelScheduleMetric g a y = jet y 0
    rw [hjet]
    change levelScheduleMetric g a y = iteratedDeriv 0 (fun t ↦ levelScheduleMetric g t y) a
    rw [iteratedDeriv_zero]
  have hp : ‖pr‖ ≤ 1 := pr.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul]
    exact norm_le_pi_norm v 0
  rw [he]
  exact (pr.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hb)

private theorem schwartz_neighbor_coefficients_unique
    {g₀ : Fin 3 → Fin 3 → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {W : ST → ℝ} {a b : ℝ}
    {q₂ q₂' : Fin 3 → Fin 3 → Sc} {q₁ q₁' : Fin 3 → Sc} {q₀ q₀' : Sc}
    (h₂ : ∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ))
    (h₂' : ∀ k l x, q₂' k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ))
    (h₁ : ∀ k x, q₁ k x = (levelDisplacementLinear B g b k (a, x) : ℂ))
    (h₁' : ∀ k x, q₁' k x = (levelDisplacementLinear B g b k (a, x) : ℂ))
    (h₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ))
    (h₀' : ∀ x, q₀' x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) :
    q₂ = q₂' ∧ q₁ = q₁' ∧ q₀ = q₀' := by
  refine ⟨?_, funext fun k ↦ SchwartzMap.ext fun x ↦ (h₁ k x).trans (h₁' k x).symm,
    SchwartzMap.ext fun x ↦ (h₀ x).trans (h₀' x).symm⟩
  funext k l
  exact SchwartzMap.ext fun x ↦ sub_left_inj.mp ((h₂ k l x).trans (h₂' k l x).symm)

/-- Section 9.2, Lemma 9.4: for a fixed physical scale, analytic symbol bounds supply all four
commutator remainder rows. The only energy-estimate input is the integrated annular square bound,
with the factor two and the signed stage budget of the absorption theorem. The principal operator
budgets in the proof are independent of the delays. -/
theorem exists_scheduled_gap_commutator_bound_of_symbol_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ}
    {h δ b c r C Mgeo J₀ t₀ a₀ : ℝ} {K width J : ℕ → ℝ} {loss : ℕ}
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c)
    (ha₀ : 0 ≤ a₀) (ht₀ : t₀ ≤ a₀) (hMgeo : 1 ≤ Mgeo) (hcM : 1 ≤ Mgeo * Real.sqrt c)
    (hC : 100 * Mgeo ≤ C) (hK : ∀ i, 2 < K i / C) (hwid : ∀ i, 0 < width i)
    (hwK : ∀ i, width i < K i) (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (hin : ∀ i, Mgeo ^ 2 * (K i / C) ^ 2 < levelTransitionLo K width i ^ 2)
    (hup : ∀ i, levelTransitionHi K width i ^ 2 < c * (C * K i - 1) ^ 2)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hBout : ∀ i t x, x ∉ S → B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (a : ℝ) (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ (∑ k, ∑ l, g k l (a, x) * ξ k * ξ l) ∧
      (∑ k, ∑ l, g k l (a, x) * ξ k * ξ l) ≤ Mgeo ^ 2 * ‖ξ‖ ^ 2)
    (hBj : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (g i j))
    (hWj : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 1 W)
    (hBhi : ∀ i, GraphAdjointGlobalJets t₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hHtail : ∀ a > t₀, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (htime : ∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x))
    {M₀ : ℝ → ℝ} (hM₀ : ∀ a, 1 ≤ M₀ a)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M₀ z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M₀ z.1))
    (hWs : ∀ z, ‖W z‖ ≤ M₀ z.1) (hbs : ∀ a, ‖b‖ ≤ M₀ a)
    (hJ₀ : 1 ≤ J₀) (hJ : ∀ n, 1 ≤ J n)
    {Ld Lf : ℝ} (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf) (Ud Uf : ℕ → ℝ) (hUd : ∀ n, 0 ≤ Ud n) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let ψ (i : ℕ) (k : Fin 2) (a : Ioi a₀) (p : Space × Space) :=
      let rows := levelGapScaledPhysicalFreeRows h δ B g W b (levelTransitionLo K width i)
        (levelTransitionHi K width i) a p
      if k = 0 then rows.2 else rows.1
    (∀ a > a₀, H a ≤ Real.exp (-1) ∧ M₀ a ≤ J₀ * (H a ^ loss)⁻¹) →
    (∀ a > a₀,
      let jet := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet ∧ (∀ k ≤ 13, ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ J₀ ^ k * J₀) ∧
      ∀ n k, k ≤ max (2 * (2 * n + 25 + 5) + 3) (2 * (n + loss + 8) + 2) → ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ J n ^ k * J n / Real.sqrt (H a) ^ k) →
    (∀ i k a x ξ, x ∉ S → ψ i k a (x, ξ) = ψ i k a (y₀, ξ)) →
    (∀ i k, PrincipalJetBound (fun _ ↦ univ) 11 (ψ i k)) →
    (∀ i k m, PrincipalJetBound (fun _ : Ioi a₀ ↦ univ) (2 * (m + 5) + 1)
      (fun a p ↦ (Real.sqrt (H a) : ℂ) * ψ i k a (levelJetStretch (Real.sqrt (H a)) p))) →
    (∀ a > a₀, ∀ n : ℕ, ∃ (bs : Fin 3 → Sc) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ k x, bs k x = (B k (a, x) : ℂ)) ∧
      (∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ)) ∧
      (∀ k x, q₁ k x = (levelDisplacementLinear B g b k (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      let Ad := levelGapDriftDensity B a
      let Af := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
      let m := 2 * (2 * n + 25) + 5
      (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld ∧ (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf ∧
      (∫ z, Ad z * (1 + ‖z‖) ^ m) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) ∧
      (∫ z, Af z * (1 + ‖z‖) ^ m ∂Σ) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5)) →
    ∃ (Mp : ℕ → ℝ) (D : Fin 4 → ℕ → ℕ → ℝ), (∀ i, 0 ≤ Mp i) ∧ (∀ k i n, 0 ≤ D k i n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < A i) → (∀ i, 0 < t i) →
    ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    Monotone (fun i ↦ A i - Real.sqrt (A i)) →
    ∀ {x₀ : Space} {R₀ : ℝ} (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R₀)) (j : ℕ)
      (Smat : ℕ → ℝ → Mat) (Dsign : Fin 5 → ℕ → ℕ → ℝ), (∀ k i n, 0 ≤ Dsign k i n) →
      ∃ (p₁ p₂ : 𝓢(ST, ℂ)) (Q : ℕ → ℝ → Blocks),
      (∀ a y, p₁ (a, y) = (((H a)⁻¹ * (w : ST → ℝ) (a, y) : ℝ) : ℂ)) ∧
      (∀ a y, p₂ (a, y) = ((scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ)) ∧
      (∀ i a l k u,
        let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
        let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ (Smat i) χ 1
          (fun z ↦ levelScheduleMetric g z.1 z.2) H (levelGapFastPhase h δ) a) y₀
        Q i a l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u) ∧
      let N := delayedLevelCount A hs
      let F := smoothLevel (100 * δ) (δ / 32) A t j
      let f := weightedPhysicalGapLevel r H g B V b K width A F w
      let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels r H g
        (levelTransitionLo K width) (levelTransitionHi K width)) w
      let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume ^ 2 +
        lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      let μ := ((volume : Measure ℝ).restrict (Ioi a₀)).restrict {a | max j 1 ≤ N a}
      let z := fun a ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let sq := fun i a ↦ levelRamp (A i) (Real.sqrt (A i)) a ^ 2 * Real.exp (-F a) ^ 2 *
        H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖levelGapWeylBlock (Q i a) (z a)‖ ^ 2
      (∀ i, i + 1 = j ∨ i = j → Integrable (sq i) μ ∧
        (∫ a, sq i a ∂μ) ≤ 2 * ∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ) →
      let G := (if j = 0 then 0 else f (j - 1)) - f j
      let Cost := fun n ↦ 4 * (∑ i ∈ Finset.range (n + 2), 4 * Mp i ^ 2) * (2 * levelGapSignedStageBudget Dsign n) +
        4 * (8 * ∑ l ∈ Finset.range (n + 1), ∑ k, D k l (n + 1))
      (∀ n, 0 ≤ Cost n) ∧ lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a, Cost (N a - 1) * density a ∂μ := by
  intro H V ψ hsmall hjets he hlo hhi hcoef
  have hC₁ : 1 ≤ C := (show 1 ≤ 100 * Mgeo by linarith only [hMgeo]).trans hC
  have hCp := zero_lt_one.trans_le hC₁
  have hKlarge (i : ℕ) : 2 * C < K i := (lt_div_iff₀ hCp).mp (hK i)
  have hK₁ (i : ℕ) : 1 ≤ K i := (show 1 ≤ 2 * C by linarith only [hC₁]).trans (hKlarge i).le
  have hKp (i : ℕ) : 0 < K i := zero_lt_one.trans_le (hK₁ i)
  have hout (i : ℕ) : 0 < 2 * (C / 2) * K i - 1 := by
    rw [show 2 * (C / 2) = C by ring]
    have hk : 1 < K i := (show 1 ≤ 2 * C by linarith only [hC₁]).trans_lt (hKlarge i)
    exact sub_pos.mpr (hk.trans_le (le_mul_of_one_le_left (hKp i).le hC₁))
  have hgex (a x) (hx : x ∉ S) (k l) : g k l (a, x) = g k l (a, y₀) :=
    (hgout a x hx k l).trans (hgout a y₀ hy₀ k l).symm
  have hEll (z : ST) (ξ : Space) := (hell z.1 z.2 ξ).1
  have hHs := schedule_scale_smooth h δ
  have hV : ContDiff ℝ ∞ V :=
    ((((hHs.inv fun a ↦ (mul_pos hh (Real.exp_pos _) : 0 < H a).ne').pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh hδ))).comp contDiff_fst).add hW
  have hmetric (a : Ioi a₀) : ContDiff ℝ ∞ (levelScheduleMetric g a) := by
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ LevelMetric) 0).contDiff.comp
      (hjets a a.property).1
    convert hc using 1
    funext x
    change levelScheduleMetric g a x = iteratedDeriv 0 (fun t ↦ levelScheduleMetric g t x) a
    rw [iteratedDeriv_zero]
  choose Mp L Ext hMp hL hExt hIns using fun i ↦
    exists_uniform_gap_neighbor_insertion_of_common_jets (ι := Ioi a₀) hS hy₀ i hc
      (pow_pos (zero_lt_one.trans_le hMgeo) 2) (half_pos hCp) (hKp i) (hwid i) (hwK i) hJ₀ hJ
      (hout i) (by simpa only [show 2 * (C / 2) = C by ring] using hin i)
      (by simpa only [show 2 * (C / 2) = C by ring] using hup i)
      (h := fun _ ↦ h) (a := Subtype.val) (δ := δ) (b := b) (fun _ ↦ hh)
      (fun a ↦ ht₀.trans_lt a.property) (fun _ ↦ hB) (fun _ ↦ hg) (fun _ ↦ hBout)
      (fun _ ↦ hBj) (fun _ ↦ hBt) (fun _ ↦ hgj) (fun _ ↦ hWj) (fun a ↦ hell a)
      g₀ (fun a ↦ hHtail a (ht₀.trans_lt a.property)) hmetric
      (fun a x hx ↦ by
        unfold levelScheduleMetric
        apply congrArg _
        exact Matrix.ext fun k l ↦ hgex a x hx k l)
      (fun a k hk x ↦ metric_slice_jet_bound (fun _ _ ↦ rfl) (hjets a a.property).1
        ((hjets a a.property).2.1 k (hk.trans (by decide)) x))
      (fun a n k hk x ↦ metric_slice_jet_bound (fun _ _ ↦ rfl) (hjets a a.property).1
        ((hjets a a.property).2.2 n k ((show k ≤ 2 * (2 * n + 25 + 5) + 3 by omega).trans (Nat.le_max_left _ _)) x))
      (he i) (hlo i) (hhi i)
  choose Llow hLlow Elow hElow hLow using fun i ↦ exists_gap_hill_data_and_ordered_splits_of_moments
    (b := b) (h := h) (δ := δ) hS hy₀ i hh hc hMgeo hcM hC (hK₁ i) (hwid i) hJ₀ hJ
    hB hg hgex htime hell hBj hBt hgj hWj hLd hLf Ud Uf hUd g₀
  obtain ⟨D, hD, hrem⟩ := exists_scheduled_gap_realized_remainder_rows
    (W := W) (V₀ := V₀) (b := b) (J₀ := J₀) (r := r) (loss := loss) hS hy₀ hh hh₁.le hδ hr hc
    hC₁ hK hwid hwK hsep hB hg hW hV₀ hBout hgout hWout hEll hBj hBhi hHtail htime
    hM₀ hBs hgs hWs hbs hJ Mp L Llow Ext Elow hExt hLlow hElow
  refine ⟨Mp, D, hMp, hD, ?_⟩
  intro A t hA ht hs hmono x₀ R₀ w j Smat Dsign hDs
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := exists_physical_gap_schwartz_rows w.property.1 w.property.2.1 hB h δ
  obtain ⟨Q, hQ⟩ := exists_scheduled_gap_identity_square_blocks hS hy₀ hg hgout
    (δ := δ) hc hh hEll hwid hwK V₀ Smat
  refine ⟨p₁, p₂, Q, hp₁, hp₂, hQ (fun _ ↦ levelGapFastPhase h δ), ?_⟩
  intro N F f q density μ z sq hann G Cost
  let Bud n := 2 * levelGapSignedStageBudget Dsign n
  have hBud n : 0 ≤ Bud n := mul_nonneg two_pos.le
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hDs k l _)
  refine lpNorm_sq_scheduled_gap_commutator_le_of_stage_remainders (b := b) (Cw := C)
    hr hh hh₁ hδ.le ha₀ hg hc hEll hKp hwid hB hV hs hmono hA ht w j p₁ p₂ Q V₀ Smat y₀
    (fun _ ↦ levelGapFastPhase h δ) Mp Bud hMp hBud D hD hp₁ hp₂ (hQ (fun _ ↦ levelGapFastPhase h δ))
    (fun i hi ↦ ⟨(hann i hi).1, (hann i hi).2.trans_eq (by
      change 2 * (∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ) =
        ∫ a, (2 * levelGapSignedStageBudget Dsign (N a - 1)) * density a ∂μ
      simp_rw [mul_assoc, integral_const_mul])⟩) ?_
  intro i hi
  have hij : i ≤ j := hi.elim (fun e ↦ e ▸ Nat.le_succ i) le_of_eq
  filter_upwards [ae_restrict_of_ae (s := {a | max j 1 ≤ N a})
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi a₀) measurableSet_Ioi)] with a ha
  intro _
  let n := N a
  obtain ⟨hjet, hjet₀, hjet₁⟩ := hjets a ha
  obtain ⟨bs, q₂, q₁, q₀, hb, h₂, h₁, h₀, hd, hf, hdu, hfu⟩ := hcoef a ha n
  obtain ⟨hanc, hdom, hI⟩ := hIns i ⟨a, ha⟩ n q₂ q₁ q₀ h₂ h₁ h₀
  obtain ⟨hamp, ⟨J', N', hJm, hNm, hJp, hNp, hJi, hNi, hHill⟩, hLow'⟩ :=
    hLow i a (ht₀.trans_lt ha) (hHtail a (ht₀.trans_lt ha)).2 n hjet hjet₀
      (fun k hk x ↦ hjet₁ n k (hk.trans (Nat.le_max_left _ _)) x) bs q₂ q₁ q₀ hb h₂ h₁ h₀
      (fun d ↦ by
        cases d
        · simpa only [Bool.false_eq_true, ite_false, show (1 : Fin 2) ≠ 0 by decide] using hanc 1
        · simpa only [ite_true] using hanc 0)
      (fun d ↦ by
        cases d
        · simpa only [Bool.false_eq_true, ite_false, show (1 : Fin 2) ≠ 0 by decide] using hdom 1
        · simpa only [ite_true] using hdom 0) hd hf hdu hfu
  exact hrem ht (fun i ↦ (hA i).le) hs (ht₀.trans_lt ha) (ha₀.trans ha.le) (hsmall a ha).1 (hsmall a ha).2
    hjet (fun k hk x ↦ hjet₁ n k (hk.trans (Nat.le_max_right _ _)) x) w (100 * δ) i j hij p₁ p₂
    (hp₁ a) (hp₂ a) (Smat i) (levelGapFastPhase h δ) J' N' hJm hNm hJp hNp hJi hNi hamp
    (fun v₂ v₁ v₀ hv₂ hv₁ hv₀ ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := schwartz_neighbor_coefficients_unique h₂ hv₂ h₁ hv₁ h₀ hv₀
      refine ⟨hHill, hI, ?_⟩
      intro bs' s st hb' hs' hst'
      have heq : bs' = bs := funext fun k ↦ SchwartzMap.ext fun x ↦ (hb' k x).trans (hb k x).symm
      subst bs'
      exact hLow' w.property.1 s st hs' hst')

section RealizedPotential

local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Compare (9.2), for Lemma 9.4: the realized multiplication remainder is smooth, has the common
exterior support, and has spatial growth with reserve two. In particular its value and first two
spatial jets have common bounds before choosing the scale. -/
theorem exists_graph_join_realized_potential_spatial_jet_budgets
    {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) :
    let W := fun h ↦ graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    ∃ J : ℕ → ℝ, (∀ n, 0 ≤ J n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ContDiff ℝ ∞ (W h) ∧
      (∀ a x, x ∉ tsupport (graphSourceCutoff hr₀ hr₀r) → W h (a, x) = 0) ∧
      ∀ n a x, 0 ≤ a → ‖iteratedFDeriv ℝ n (fun y ↦ W h (a, y)) x‖ ≤
        J n * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  intro W
  obtain ⟨hscale, hs, hb⟩ := realized_potential_local_growth hData hw hε
  let I := Ioo (0 : ℝ) hTrial
  obtain ⟨hWs, hjet⟩ := exists_graph_global_potential_spatial_growth
    (ι := I) (h := Subtype.val) p 2 hη hr₀ hr₀r hδ (fun i ↦ i.property.1)
    (fun i ↦ hscale i i.property) (fun i ↦ hs i i.property)
    (fun n ↦ by
      obtain ⟨C, hC, hCb⟩ := hb n
      exact ⟨C, hC, fun i a x ha hx ↦ hCb i i.property a ha x hx⟩)
  choose J hJ hJb using hjet
  exact ⟨J, hJ, fun h hh ↦ ⟨hWs ⟨h, hh⟩,
    fun a x hx ↦ (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r p _ _ _ _
      (z := (a, x)) hx).2.2,
    fun n ↦ hJb n ⟨h, hh⟩⟩⟩

/-- Compare (9.3), for Lemma 9.4: the realized potential budgets give the high weighted moment
needed by the ordered displacement split, for the potential part of its coefficient. The next
available raw moment has order `4*n+56`, whose loss is exactly `2*n+30`. The budgets are fixed
before `h` and the delays.
-/
theorem exists_graph_join_realized_potential_ordered_high_moments
    {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) {Lc : ℝ} (hLc : 0 ≤ Lc) :
    let W := fun h ↦ graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
      ∀ (m : Sc) (c : ℂ), (∀ y, m y = (W h (a, y) : ℂ)) → ‖c‖ ≤ Lc →
      ∀ n : ℕ, (∫ z, ‖if z = 0 then c else (𝓕 m : Sc) z‖ * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
        D n * (sourceScheduleScale h δ a)⁻¹ ^ (2 * n + 25 + 5) := by
  intro W
  obtain ⟨L, U, hL, hU, hmom⟩ := exists_graph_join_realized_potential_moment_budgets
    hData hδ hη hr₀ hr₀r hw hε hLc
  refine ⟨fun n ↦ 2 ^ (2 * (2 * n + 25) + 5) * (L + U (n + 9)),
    fun n ↦ mul_nonneg (pow_nonneg two_pos.le _) (add_nonneg hL (hU _)), ?_⟩
  intro h hh a ha hHa m c hm hc n
  let H := sourceScheduleScale h δ a
  let F (z : Space) := ‖if z = 0 then c else (𝓕 m : Sc) z‖
  let k := 2 * (2 * n + 25) + 5
  let l := 4 * (n + 9 + 3) + 8
  have hkl : k ≤ l := by dsimp only [k, l]; omega
  have hH : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  obtain ⟨hlo, hhi⟩ := hmom h hh a ha hHa m c hm hc
  have hraw : (∫ z, ‖z‖ ^ l * F z ∂Σ) ≤ U (n + 9) * H⁻¹ ^ (2 * n + 25 + 5) := by
    have he : -((l : ℝ) + 4) / 2 = -(((2 * n + 25 + 5 : ℕ) : ℝ)) := by
      dsimp only [l]
      push_cast
      ring
    have h' := hhi (n + 9)
    change (∫ z, ‖z‖ ^ l * F z ∂Σ) ≤ U (n + 9) * H ^ (-((l : ℝ) + 4) / 2) at h'
    rwa [he, Real.rpow_neg hH.le, Real.rpow_natCast, ← inv_pow] at h'
  have hF (j : ℕ) : Integrable (fun z ↦ F z * (1 + ‖z‖) ^ j) Σ :=
    integrable_displacement_coefficient_moment m c j
  have hF₀ : Integrable F Σ := by simpa only [pow_zero, mul_one] using hF 0
  have hFl : Integrable (fun z ↦ ‖z‖ ^ l * F z) Σ := by
    apply (hF l).mono' (((continuous_norm.measurable.pow_const l).mul
      (measurable_const.ite (measurableSet_singleton _) (𝓕 m : Sc).continuous.measurable).norm).aestronglyMeasurable)
    exact .of_forall fun z ↦ by
      change ‖‖z‖ ^ l * F z‖ ≤ F z * (1 + ‖z‖) ^ l
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)), mul_comm (‖z‖ ^ l)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)
  have hle (z : Space) : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ l) := by
    by_cases hz : ‖z‖ ≤ 1
    · exact (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
        (show 1 + ‖z‖ ≤ 2 by linarith only [hz]) _).trans (le_mul_of_one_le_right (pow_nonneg two_pos.le _)
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)))
    · have hz' := le_of_not_ge hz
      calc
        _ ≤ (2 * ‖z‖) ^ k := pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
          (by linarith only [hz']) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hz' hkl).trans
            (le_add_of_nonneg_left zero_le_one)) (pow_nonneg two_pos.le _)
  have hpow : 1 ≤ H⁻¹ ^ (2 * n + 25 + 5) := one_le_pow₀ ((one_le_inv₀ hH).mpr hHa)
  change (∫ z, F z * (1 + ‖z‖) ^ k ∂Σ) ≤ _
  calc
    _ ≤ ∫ z, 2 ^ k * (F z + ‖z‖ ^ l * F z) ∂Σ := by
      apply integral_mono_ae (hF k) ((hF₀.add hFl).const_mul _)
      refine .of_forall fun z ↦ (mul_le_mul_of_nonneg_left (hle z) (norm_nonneg _)).trans_eq ?_
      change F z * (2 ^ k * (1 + ‖z‖ ^ l)) = 2 ^ k * (F z + ‖z‖ ^ l * F z)
      ring
    _ = 2 ^ k * ((∫ z, F z ∂Σ) + ∫ z, ‖z‖ ^ l * F z ∂Σ) := by
      rw [integral_const_mul, integral_add hF₀ hFl]
    _ ≤ 2 ^ k * (L * H⁻¹ ^ (2 * n + 25 + 5) + U (n + 9) * H⁻¹ ^ (2 * n + 25 + 5)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hlo.trans (le_mul_of_one_le_right hL hpow)) hraw)
        (pow_nonneg two_pos.le _)
    _ = _ := by rw [← add_mul, mul_assoc]

end RealizedPotential

end NLW

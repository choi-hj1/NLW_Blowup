module

public import NLW.Scalar.LevelGapEndpointClause

import all NLW.Scalar.LevelGapIntegratedCommutator
import all NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Acoustic.GraphTrialGeometricPotential
import NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapEndpointClause
import all NLW.Scalar.LevelGapTruncationFull
import all NLW.Scalar.LevelGapSymbolCurves
import NLW.Scalar.LevelGapEndpointAnnular
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUniformMetric
import NLW.Scalar.LevelGapTransportMoments
import Mathlib.Tactic.Positivity

/-! # Reduction of the plateau gap clause for Lemma 9.4

The reference tail is chosen independently of the schedule and the compact test.
The annular square estimate is used on that reference tail before restricting
back to the tail of the test. -/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)

/-- The upper transition fits within the high-frequency insertion margin
when the reciprocal lower ellipticity scale fits within `Mgeo`. -/
theorem level_gap_endpoint_upper_metric_margin {C Mgeo c : ℝ} {K width : ℕ → ℝ}
    (hc : 0 < c) (hM : 1 ≤ Mgeo) (hcM : 1 ≤ Mgeo * Real.sqrt c)
    (hC : 100 * Mgeo ≤ C) {i : ℕ} (hK : 1 ≤ K i) (hw : 0 < width i) :
    levelTransitionHi K width i ^ 2 < c * (C * K i - 1) ^ 2 := by
  have hKp := zero_lt_one.trans_le hK
  have hs : 100 ≤ C * Real.sqrt c := by
    calc
      100 = 100 * 1 := by ring
      _ ≤ 100 * (Mgeo * Real.sqrt c) := mul_le_mul_of_nonneg_left hcM (by norm_num)
      _ = (100 * Mgeo) * Real.sqrt c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
  have hC₂ : 2 ≤ C := by linarith only [hC, hM]
  have hCK : 2 ≤ C * K i := hC₂.trans
    (le_mul_of_one_le_right (by linarith only [hC₂]) hK)
  have hhalf : C * K i / 2 ≤ C * K i - 1 := by linarith only [hCK]
  have hlarge : 2 * K i < Real.sqrt c * (C * K i - 1) := by
    calc
      2 * K i < 50 * K i := mul_lt_mul_of_pos_right (by norm_num) hKp
      _ ≤ (C * Real.sqrt c) * K i / 2 := by
        linarith only [mul_le_mul_of_nonneg_right hs hKp.le]
      _ = Real.sqrt c * (C * K i / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (Real.sqrt_nonneg _)
  have hb := levelTransition_bounds hKp hw
  rw [← Real.sq_sqrt hc.le, ← mul_pow]
  exact pow_lt_pow_left₀ (hb.2.2.2.1.trans hlarge) (hKp.trans hb.2.2.1).le two_ne_zero

/-- The scheduled annular input for Lemma 9.4 (compare (9.22)), with the physical Weyl blocks and
the factor two in `integral_endpoint_gap_annular_square_le_of_row_costs`. The cost is chosen before
the schedules and the tests. -/
def LevelGapEndpointAnnularBound
    (aRef h δ r C b : ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (V : ST → ℝ) (V₀ : ℝ → ℝ) (y₀ : Space) (K width : ℕ → ℝ)
    (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Dsign : Fin 5 → ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ (A t : ℕ → ℝ), (∀ i, 0 < A i) → (∀ i, 0 < t i) →
    ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    Monotone (fun i ↦ A i - Real.sqrt (A i)) →
    ∀ (w : weightedLevelCompactTests (Ioi aRef ×ˢ closedBall (0 : Space) R)) (j : ℕ)
      (p₁ p₂ : 𝓢(ST, ℂ)) (Q : ℕ → ℝ → Blocks),
      let H := sourceScheduleScale h δ
      (∀ a y, p₁ (a, y) = (((H a)⁻¹ * (w : ST → ℝ) (a, y) : ℝ) : ℂ)) →
      (∀ a y, p₂ (a, y) = ((scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ)) →
      (∀ i a l k u,
        let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
        let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ (Smat i) χ 1
          (fun z ↦ levelScheduleMetric g z.1 z.2) H (levelGapFastPhase h δ) a) y₀
        Q i a l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u) →
      let N := delayedLevelCount A hs
      let F := smoothLevel (100 * δ) (δ / 32) A t j
      let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels r H g
        (levelTransitionLo K width) (levelTransitionHi K width)) w
      let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume ^ 2 +
        lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      let μ := ((volume : Measure ℝ).restrict (Ioi aRef)).restrict {a | max j 1 ≤ N a}
      let z := fun a ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let sq := fun i a ↦ levelRamp (A i) (Real.sqrt (A i)) a ^ 2 * Real.exp (-F a) ^ 2 *
        H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖levelGapWeylBlock (Q i a) (z a)‖ ^ 2
      ∀ i, i + 1 = j ∨ i = j → Integrable (sq i) μ ∧
        (∫ a, sq i a ∂μ) ≤ 2 * ∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ

private theorem level_gap_endpoint_weighted_neighbor_test
    {r R c δ aRef h b : ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A : ℕ → ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hr : 0 < r) (hh : 0 < h) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (w : weightedLevelCompactTests (Ioi aRef ×ˢ closedBall (0 : Space) R))
    (j : ℕ) (hK : ∀ i, 0 < K i) (hw : ∀ i, 0 < width i) :
    let f := weightedPhysicalGapLevel r (sourceScheduleScale h δ) g B V b K width A F w
    let G := (if j = 0 then 0 else f (j - 1)) - f j
    ContDiff ℝ ∞ G ∧ HasCompactSupport G := by
  intro f G
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) := weightedPhysicalGapLevel_test (δ := δ) (b := b) (A := A) hF hr hh hg hc
    hell hB hV w i (hK i) (hw i)
  by_cases hj : j = 0
  · simp only [G, hj, ite_true, zero_sub]
    exact ⟨(hf 0).1.neg, (hf 0).2.neg⟩
  · simp only [G, hj, ite_false]
    exact ⟨(hf (j - 1)).1.sub (hf j).1, (hf (j - 1)).2.sub (hf j).2⟩

/-- Section 9.2, Lemma 9.4: the scheduled annular square bound and common symbol budgets imply the
plateau gap clause. The symbol and signed stage costs are fixed on a reference tail, not on the
test's own tail. -/
theorem graphJoinPlateauGapClause_of_endpoint_annular_and_symbol_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ}
    {h δ b c r C Mgeo J₀ t₀ aRef η R cGap εwidth : ℝ} {n K width J : ℕ → ℝ} {loss : ℕ}
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c)
    (haRef : 0 ≤ aRef) (ht₀ : t₀ ≤ aRef) (hMgeo : 1 ≤ Mgeo) (hcM : 1 ≤ Mgeo * Real.sqrt c)
    (hC : 100 * Mgeo ≤ C) (hK : ∀ i, 2 < K i / C) (hwid : ∀ i, 0 < width i)
    (hwK : ∀ i, width i < K i) (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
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
    (hJ₀ : 1 ≤ J₀) (hJ : ∀ m, 1 ≤ J m)
    {Ld Lf : ℝ} (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf) (Ud Uf : ℕ → ℝ) (hUd : ∀ m, 0 ≤ Ud m)
    (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    let H := sourceScheduleScale h δ
    let V := graphJoinPhysicalPotential h δ W V₀
    let ψ (i : ℕ) (k : Fin 2) (a : Ioi aRef) (p : Space × Space) :=
      let rows := levelGapScaledPhysicalFreeRows h δ B g W b (levelTransitionLo K width i)
        (levelTransitionHi K width i) a p
      if k = 0 then rows.2 else rows.1
    (∀ a > aRef, H a ≤ Real.exp (-1) ∧ M₀ a ≤ J₀ * (H a ^ loss)⁻¹) →
    (∀ a > aRef,
      let jet := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet ∧ (∀ k ≤ 13, ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ J₀ ^ k * J₀) ∧
      ∀ m k, k ≤ max (2 * (2 * m + 25 + 5) + 3) (2 * (m + loss + 8) + 2) → ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ J m ^ k * J m / Real.sqrt (H a) ^ k) →
    (∀ i k a x ξ, x ∉ S → ψ i k a (x, ξ) = ψ i k a (y₀, ξ)) →
    (∀ i k, PrincipalJetBound (fun _ ↦ univ) 11 (ψ i k)) →
    (∀ i k m, PrincipalJetBound (fun _ : Ioi aRef ↦ univ) (2 * (m + 5) + 1)
      (fun a p ↦ (Real.sqrt (H a) : ℂ) * ψ i k a (levelJetStretch (Real.sqrt (H a)) p))) →
    (∀ a > aRef, ∀ n : ℕ, ∃ (bs : Fin 3 → Sc) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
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
    (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
      LevelGapEndpointAnnularBound aRef h δ r C b B g V V₀ y₀ K width Smat Dsign R) →
    GraphJoinPlateauGapClause B g V h δ b t₀ η R r C cGap εwidth n K width := by
  intro H V ψ hsmall hjets he hlo hhi hcoef hann
  obtain ⟨Dsign, hDs, hann⟩ := hann
  have hCp : 0 < C := by linarith only [hC, hMgeo]
  have hK₁ i : 1 ≤ K i := by
    have hk := (lt_div_iff₀ hCp).mp (hK i)
    linarith only [hC, hMgeo, hk]
  have hKp i := zero_lt_one.trans_le (hK₁ i)
  have hin i := level_gap_endpoint_lower_metric_margin hMgeo hC (hKp i) (hwid i)
  have hup i := level_gap_endpoint_upper_metric_margin hc hMgeo hcM hC (hK₁ i) (hwid i)
  have hVeq : V = fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z :=
    graphJoinPhysicalPotential_eq_levelGap h δ W V₀
  have hV : ContDiff ℝ ∞ V := by
    rw [hVeq]
    have hsH : ContDiff ℝ ∞ H := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
    exact ((((hsH.inv (fun _ ↦ (mul_pos hh (Real.exp_pos _)).ne')).pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh hδ))).comp contDiff_fst).add hW
  obtain ⟨Mp, D, hMp, hD, hestimate⟩ :=
    exists_scheduled_gap_commutator_bound_of_symbol_moments hS hy₀ hh hh₁ hδ hr hc haRef ht₀
      hMgeo hcM hC hK hwid hwK hsep hin hup hB hg hW hV₀ hBout hgout hWout hell hBj hBt hgj
      hWj hBhi hHtail htime hM₀ hBs hgs hWs hbs hJ₀ hJ hLd hLf Ud Uf hUd hsmall hjets he hlo hhi hcoef
  let Cost m := 4 * (∑ i ∈ Finset.range (m + 2), 4 * Mp i ^ 2) * (2 * levelGapSignedStageBudget Dsign m) +
    4 * (8 * ∑ l ∈ Finset.range (m + 1), ∑ k, D k l (m + 1))
  have hcost m : 0 ≤ Cost m := by
    have hp : 0 ≤ levelGapSignedStageBudget Dsign m :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hDs k l _
    have hd : 0 ≤ ∑ l ∈ Finset.range (m + 1), ∑ k, D k l (m + 1) :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _
    have hm : 0 ≤ ∑ i ∈ Finset.range (m + 2), 4 * Mp i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    dsimp only [Cost]
    positivity
  refine ⟨Cost, fun _ ↦ 0, fun _ ↦ 1, aRef, hcost, fun _ ↦ one_pos, ?_⟩
  intro A t hs ht hA hsepA _ _ _ a ha H' N _ _ kernels P Q Wplus Wminus w j q X Y gap G
  have ha' : aRef ≤ a := (le_max_right _ _).trans ha
  let wRef : weightedLevelCompactTests (Ioi aRef ×ˢ closedBall (0 : Space) R) :=
    ⟨w, w.property.1, w.property.2.1, w.property.2.2.trans
      (prod_mono (Ioi_subset_Ioi ha') Subset.rfl)⟩
  have hA' i : 0 < A i := (by norm_num : (0 : ℝ) < 4).trans (hA i)
  have hmono := monotone_level_gap_endpoint_start ht hsepA
  obtain ⟨p₁, p₂, qBlock, hp₁, hp₂, hQ, hest⟩ :=
    hestimate hA' ht hs hmono wRef j Smat Dsign hDs
  have hann' := hann A t hA' ht hs hmono wRef j p₁ p₂ qBlock hp₁ hp₂ hQ
  rw [hVeq] at hann'
  obtain ⟨_, hb⟩ := hest hann'
  rw [← hVeq] at hb
  let F := smoothLevel (100 * δ) (δ / 32) A t j
  let f := weightedPhysicalGapLevel r H g B V b K width A F wRef
  have heq : (if j = 0 then 0 else f (j - 1)) - f j = physicalLevelWeightedTest F G :=
    level_gap_endpoint_weighted_difference r h δ b g B V K width A t wRef j
  change lpNorm (weightedLevelTestFourier ((if j = 0 then 0 else f (j - 1)) - f j)) 2
      (sourceTailMeasure aRef) ^ 2 ≤ _ at hb
  have ⟨hG, hGc⟩ := level_gap_endpoint_weighted_neighbor_test (δ := δ) (b := b) (A := A)
    (contDiff_smoothLevel (100 * δ) (δ / 32) A t j) hr hh hg hc (fun z ξ ↦ (hell z.1 z.2 ξ).1)
    hB hV wRef j hKp hwid
  rw [heq] at hG hGc hb
  apply level_gap_endpoint_bound_later (h := h) (δ := δ) (b := b) (Cb := C) (t := t) (K := K)
    ha' hB hg hV hG hGc w hs kernels Cost j
  refine hb.trans_eq (integral_congr_ae (.of_forall fun s ↦ ?_))
  exact (mul_assoc _ _ _).symm

private theorem level_gap_endpoint_time_jet_budgets
    {aRef : ℝ} {ρ : ℝ → ℝ} {f : ST → ℝ} {N : WithTop ℕ} {j reserve : ℕ}
    (hf : ContDiff ℝ ∞ f) (hρ : ∀ a > aRef, 1 ≤ ρ a) (hj : j ≤ reserve)
    (hb : ∀ k : ℕ, (k : WithTop ℕ) ≤ N → ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x : Space,
      ‖iteratedFDeriv ℝ (k + j) f (a, x)‖ ≤ C * ρ a ^ (k + j - reserve)) :
    GraphAdjointGlobalJets aRef ρ N (graphAdjointTimeJet j f) := by
  obtain ⟨hs, hder⟩ := norm_iteratedFDeriv_graphAdjointTimeJet_le hf j
  have hb' (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x : Space,
      (k : WithTop ℕ) ≤ N →
      ‖iteratedFDeriv ℝ k (fun y ↦ graphAdjointTimeJet j f (a, y)) x‖ ≤ C * ρ a ^ k := by
    by_cases hk : (k : WithTop ℕ) ≤ N
    · obtain ⟨C, hC, hC'⟩ := hb k hk
      refine ⟨C, hC, fun a ha x _ ↦ ?_⟩
      exact (norm_iteratedFDeriv_graph_spatial_slice_le hs a x k).trans
        ((hder k (a, x)).trans ((hC' a ha x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) (by omega)) hC)))
    · exact ⟨0, le_rfl, fun _ _ _ hk' ↦ (hk hk').elim⟩
  choose J hJ hJb using hb'
  exact ⟨fun a _ ↦ hs.comp (contDiff_const.prodMk contDiff_id), J, hJ,
    fun k hk a ha x ↦ hJb k a ha x hk⟩

/-- Proof of Lemma 9.4: the two full physical principal rows, including their exterior identities,
follow from the coefficient time and space jets. -/
theorem level_gap_endpoint_principal_rows_of_time_jets
    {aRef b h δ c : ℝ} {K width : ℕ → ℝ}
    {S : Set Space} (hS : IsClosed S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} (hh : 0 < h) (hc : 0 < c)
    (hK : ∀ i, 0 < K i) (hw : ∀ i, 0 < width i)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ≤ 1)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBo : ∀ i a x, x ∉ S → B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (hell : ∀ a > aRef, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hWl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 100 W)
    (hBh : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (B i)))
    (hgh : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g i k)))
    (hWh : GraphAdjointGlobalJets aRef (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W) :
    let H := sourceScheduleScale h δ
    let ψ (i : ℕ) (k : Fin 2) (a : Ioi aRef) (p : Space × Space) :=
      let rows := levelGapScaledPhysicalFreeRows h δ B g W b (levelTransitionLo K width i)
        (levelTransitionHi K width i) a p
      if k = 0 then rows.2 else rows.1
    (∀ i k a x ξ, x ∉ S → ψ i k a (x, ξ) = ψ i k a (y₀, ξ)) ∧
    (∀ i k, PrincipalJetBound (fun _ ↦ univ) 11 (ψ i k)) ∧
    (∀ i k m, PrincipalJetBound (fun _ : Ioi aRef ↦ univ) (2 * (m + 5) + 1)
      (fun a p ↦ (Real.sqrt (H a) : ℂ) * ψ i k a (levelJetStretch (Real.sqrt (H a)) p))) := by
  intro H ψ
  have hpoly (a : Ioi aRef) := (principalJetBound_scheduled_displacement_polynomial
    (b := b) (n := 0) (H := H) (r := fun _ ↦ 1) (N := 0) (R := 0) le_rfl
    (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) le_rfl
    (fun a ha ↦ ⟨(mul_pos hh (Real.exp_pos _) : 0 < H a).le, hH a ha⟩) hB hg
    (W := W)
    (fun i ↦ by simpa only [inv_one, graphAdjointTimeJet, ite_true] using
      (hBl 0 (by decide) i).of_le (show (0 : WithTop ℕ) + 1 + 2 ≤ 99 by decide))
    (fun i ↦ by simpa only [inv_one] using
      (hBl 1 le_rfl i).of_le (show (0 : WithTop ℕ) + 1 + 2 ≤ 99 by decide))
    (fun i k ↦ by simpa only [inv_one, graphAdjointTimeJet, ite_true] using
      (hgl 0 i k).of_le (show (0 : WithTop ℕ) + 1 + 2 ≤ 99 by decide))
    (by simpa only [inv_one] using hWl.of_le (show (0 : WithTop ℕ) + 1 ≤ 100 by decide))).1 a
  have hone (p : Space × Space) : levelJetStretch 1 p = p := Prod.ext (one_smul ℝ p.1) rfl
  refine ⟨fun i k a x ξ hx ↦ ?_, ?_⟩
  · have he := levelGapScaledPhysicalFreeRows_eq_exterior hS hy₀ hg
      (fun a x hx j ↦ hBo j a x hx) hgo hWo h δ (levelTransitionLo K width i)
      (levelTransitionHi K width i) b a (by simpa only [hone] using hpoly a) x ξ hx
    simp only [ψ, he]
  · have hm (i : ℕ) (k : Fin 2) (m : ℕ) := by
      have hb := levelTransition_bounds (hK i) (hw i)
      have hlo := (half_pos (hK i)).le.trans hb.1.le
      have hhi := hb.2.1.trans hb.2.2.1
      exact principalJetBound_scheduled_free_rows_low_high (b := b) hh hlo hhi hc hH hB hg hell
        hBl hgl hWl hBh hgh hWh (decide (k = 0)) m
    refine ⟨fun i k ↦ ?_, fun i k m ↦ ?_⟩
    · simpa only [ψ, hone, one_mul, decide_eq_true_eq] using (hm i k 0).1
    · simpa only [ψ, decide_eq_true_eq] using (hm i k m).2

private theorem level_gap_endpoint_derived_coefficient_growth
    {aRef b : ℝ} {ρ : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hρ : ∀ a > aRef, 1 ≤ ρ a)
    (hB : ∀ i, GeoGrowth (Ioi aRef ×ˢ (univ : Set Space)) (fun (_ : Unit) z ↦ ρ z.1) 2
      (fun _ ↦ B i))
    (hg : ∀ i j, GeoGrowth (Ioi aRef ×ˢ (univ : Set Space)) (fun (_ : Unit) z ↦ ρ z.1) 2
      (fun _ ↦ g i j))
    (g₀ : Fin 3 → Fin 3 → ℝ) :
    let U := Ioi aRef ×ˢ (univ : Set Space)
    let R := fun (_ : Unit) (z : ST) ↦ ρ z.1
    (∀ i j, GeoGrowth U R 0 (fun _ z ↦ B i z * B j z - g i j z + g₀ i j)) ∧
    (∀ i, GeoGrowth U R 0 (fun _ ↦ levelDisplacementLinear B g b i)) ∧
    GeoGrowth U R 0 (fun _ ↦ levelDisplacementPotentialRemainder B (fun _ ↦ 0) b) := by
  intro U R
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hR (i : Unit) (z : ST) (hz : z ∈ U) : 1 ≤ R i z := hρ z.1 hz.1
  have hdx {F : ST → ℝ} {k : ℕ} (hF : GeoGrowth U R (k + 1) (fun _ ↦ F)) (i : Fin 3) :
      GeoGrowth U R k (fun _ ↦ physicalLevelSpatialDerivative i F) :=
    geo_partial ho hF i.succ
  have hdt {F : ST → ℝ} {k : ℕ} (hF : GeoGrowth U R (k + 1) (fun _ ↦ F)) :
      GeoGrowth U R k (fun _ ↦ physicalLevelTimeDerivative F) :=
    geo_partial ho hF 0
  have hB₁ i := geo_weaken (by decide : 1 ≤ 2) hR (hB i)
  have hB₀ i := geo_weaken (by decide : 0 ≤ 2) hR (hB i)
  have he := geo_sum ho hR Finset.univ (fun i _ ↦ hdx (hB i) i)
  have hT : GeoGrowth U R 1 (fun _ ↦ physicalLevelTransportCorrection B b) := by
    refine geo_congr ho (geo_add ho hR (geo_mul ho hR (geo_const hR (1 / 2)) he)
      (geo_const hR b)) (fun _ z _ ↦ ?_)
    unfold physicalLevelTransportCorrection
    ring
  have hT₀ := geo_weaken (by decide : 0 ≤ 1) hR hT
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact geo_weaken (by decide) hR
      (geo_add ho hR (geo_sub ho (geo_mul ho hR (hB i) (hB j)) (hg i j)) (geo_const hR _))
  · have hm := geo_sum ho hR Finset.univ
      (fun j _ ↦ geo_mul ho hR (hB₁ j) (hdx (hB i) j))
    have ht := geo_mul ho hR (geo_mul ho hR (geo_const hR 2) hT) (hB₁ i)
    have hd := geo_sum ho hR Finset.univ (fun j _ ↦ hdx (hg j i) j)
    exact geo_weaken (by decide) hR (geo_sub ho (geo_add ho hR (geo_add ho hR (hdt (hB i)) hm) ht) hd)
  · have hm := geo_sum ho hR Finset.univ (fun i _ ↦ geo_mul ho hR (hB₀ i) (hdx hT i))
    have hsq := geo_mul ho hR hT₀ hT₀
    refine geo_congr ho (geo_sub ho (geo_add ho hR (geo_add ho hR (hdt hT) hm) hsq)
      (geo_const hR (b ^ 2))) (fun _ z _ ↦ ?_)
    unfold levelDisplacementPotentialRemainder
    ring

private theorem level_gap_endpoint_coefficient_slice
    {S : Set Space} (hS : IsCompact S) {a : ℝ} {f : ST → ℝ}
    (hs : ContDiff ℝ ∞ (fun y ↦ f (a, y))) (ho : ∀ x ∉ S, f (a, x) = 0) :
    ∃ v : Sc, (∀ x, v x = (f (a, x) : ℂ)) ∧ tsupport (v : Space → ℂ) ⊆ S := by
  let u : Space → ℂ := fun x ↦ (f (a, x) : ℂ)
  have hu : tsupport u ⊆ S := closure_minimal (fun x hx ↦ by
    by_contra h
    exact hx (by simp only [u, ho x h, Complex.ofReal_zero])) hS.isClosed
  have hc : HasCompactSupport u := hS.of_isClosed_subset (isClosed_tsupport _) hu
  exact ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs), fun _ ↦ rfl, hu⟩

/-- Compare (9.3), for Lemma 9.4: the actual drift and all three displacement coefficients have
common moments. The reserve of two joint derivatives is spent on the lower coefficients before the
Fourier estimate; no extra inverse power of `H` is charged to the high displacement moment. -/
theorem exists_level_gap_endpoint_coefficient_moments
    {aRef b : ℝ} {H : ℝ → ℝ} {S : Set Space} (hS : IsCompact S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (g₀ : Fin 3 → Fin 3 → ℝ) (hH : ∀ a > aRef, H a ∈ Ioc (0 : ℝ) 1)
    (hBo : ∀ i a x, x ∉ S → B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBj : ∀ i k, ∃ J ≥ (0 : ℝ), ∀ a > aRef, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (B i) (a, x)‖ ≤ J * (H a ^ (-1 / 2 : ℝ)) ^ (k - 2))
    (hgj : ∀ i j k, ∃ J ≥ (0 : ℝ), ∀ a > aRef, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (g i j) (a, x)‖ ≤ J * (H a ^ (-1 / 2 : ℝ)) ^ (k - 2))
    (hWl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 W)
    (hWh : GraphAdjointGlobalJets aRef (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ W)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 9 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ i j, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 9 (g i j)) :
    ∃ Ld Lf : ℝ, ∃ Ud Uf : ℕ → ℝ, 0 ≤ Ld ∧ 0 ≤ Lf ∧ (∀ m, 0 ≤ Ud m) ∧
    ∀ a > aRef, ∀ n : ℕ, ∃ (bs : Fin 3 → Sc) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ k x, bs k x = (B k (a, x) : ℂ)) ∧
      (∀ k l x, q₂ k l x - (g₀ k l : ℂ) = ((B k (a, x) * B l (a, x) - g k l (a, x) : ℝ) : ℂ)) ∧
      (∀ k x, q₁ k x = (levelDisplacementLinear B g b k (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      let Ad := levelGapDriftDensity B a
      let Af := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
      let m := 2 * (2 * n + 25) + 5
      (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld ∧ (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf ∧
      (∫ z, Ad z * (1 + ‖z‖) ^ m) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) ∧
      (∫ z, Af z * (1 + ‖z‖) ^ m ∂Σ) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5) := by
  classical
  let ρ a := H a ^ (-1 / 2 : ℝ)
  let U := Ioi aRef ×ˢ (univ : Set Space)
  have hρ a ha : 1 ≤ ρ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hH a ha).1 (hH a ha).2 (by norm_num)
  have hBg i : GeoGrowth U (fun (_ : Unit) z ↦ ρ z.1) 2 (fun _ ↦ B i) :=
    ⟨fun _ ↦ (hB i).contDiffOn, fun k ↦ by
      obtain ⟨C, hC, hc⟩ := hBj i k
      exact ⟨C, hC, fun _ z hz ↦ hc z.1 hz.1 z.2⟩⟩
  have hgg i j : GeoGrowth U (fun (_ : Unit) z ↦ ρ z.1) 2 (fun _ ↦ g i j) :=
    ⟨fun _ ↦ (hg i j).contDiffOn, fun k ↦ by
      obtain ⟨C, hC, hc⟩ := hgj i j k
      exact ⟨C, hC, fun _ z hz ↦ hc z.1 hz.1 z.2⟩⟩
  obtain ⟨h₂, h₁, h₀⟩ := level_gap_endpoint_derived_coefficient_growth (b := b) hρ hBg hgg g₀
  let I := Fin 3 ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Unit))
  let F : I → ST → ℝ := Sum.elim B (Sum.elim (fun ij z ↦ B ij.1 z * B ij.2 z - g ij.1 ij.2 z + g₀ ij.1 ij.2)
    (Sum.elim (levelDisplacementLinear B g b) (fun _ ↦ levelDisplacementPotentialRemainder B W b)))
  have heq : levelDisplacementPotentialRemainder B W b =
      fun z ↦ levelDisplacementPotentialRemainder B (fun _ ↦ 0) b z + W z := by
    funext z
    simp only [levelDisplacementPotentialRemainder, add_zero]
  have hslice {f : ST → ℝ} (hf : GeoGrowth U (fun (_ : Unit) z ↦ ρ z.1) 0 (fun _ ↦ f)) :
      GraphAdjointGlobalJets aRef ρ ⊤ f := by
    have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
    choose D hD hDb using hf.2
    refine ⟨fun a ha ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_, D, hD, fun k _ a ha x ↦ ?_⟩
    · exact ((hf.1 ()).contDiffAt (ho.mem_nhds (show (a, x) ∈ U from ⟨ha, mem_univ _⟩))).comp x
        (contDiff_const.prodMk contDiff_id).contDiffAt
    · have hs := (hf.1 ()).contDiffAt (ho.mem_nhds (show (a, x) ∈ U from ⟨ha, mem_univ _⟩))
      have hbound := hDb k () (a, x) (show (a, x) ∈ U from ⟨ha, mem_univ _⟩)
      exact (norm_iteratedFDeriv_spatial_slice hs k).trans (by simpa only [Nat.sub_zero] using hbound)
  have hFH (i : I) : GraphAdjointGlobalJets aRef ρ ⊤ (F i) := by
    rcases i with i | ij | i | u
    · exact hslice (geo_weaken (by decide) (fun _ z hz ↦ hρ z.1 hz.1) (hBg i))
    · exact hslice (h₂ ij.1 ij.2)
    · exact hslice (h₁ i)
    · change GraphAdjointGlobalJets aRef ρ ⊤ (levelDisplacementPotentialRemainder B W b)
      rw [heq]
      have ht := jets_add (jets_zero_loss (hslice h₀)) (jets_zero_loss hWh)
      simpa only [RescaledJets, pow_zero, inv_one, one_mul] using ht
  have hBl₀ i : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 9 (B i) := by
    simpa only [graphAdjointTimeJet, ite_true] using hBl 0 (by decide) i
  obtain ⟨hl₁, hl₀⟩ := level_displacement_lower_jets (b := b) (N := 7)
    (fun _ _ ↦ le_rfl) hB hg hBl₀ (hBl 1 le_rfl) hgl hWl
  have hFL (i : I) : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 (F i) := by
    rcases i with i | ij | i | u
    · exact (hBl₀ i).of_le (by decide)
    · have hmul := jets_mul (jets_zero_loss ((hBl₀ ij.1).of_le (show (7 : WithTop ℕ) ≤ 9 by decide)))
        (jets_zero_loss ((hBl₀ ij.2).of_le (show (7 : WithTop ℕ) ≤ 9 by decide)))
      have hconst' : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 (fun _ ↦ g₀ ij.1 ij.2) := by
        refine ⟨fun _ _ ↦ contDiff_const, fun _ ↦ ‖g₀ ij.1 ij.2‖, fun _ ↦ norm_nonneg _, ?_⟩
        intro k _ a ha x
        cases k with
        | zero => simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, le_refl]
        | succ k => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, one_pow, mul_one]; exact norm_nonneg _
      have he := jets_add (jets_sub hmul (jets_zero_loss ((hgl ij.1 ij.2).of_le
        (show (7 : WithTop ℕ) ≤ 9 by decide)))) (jets_zero_loss hconst')
      simpa only [F, Sum.elim_inl, Sum.elim_inr, RescaledJets, Nat.zero_add, pow_zero, inv_one, one_mul] using he
    · simpa only [F, Sum.elim_inl, Sum.elim_inr, inv_one, one_mul] using hl₁ i
    · simpa only [F, Sum.elim_inr, one_pow, inv_one, one_mul] using hl₀
  have hFo (i : I) (a : ℝ) (x : Space) (hx : x ∉ S) : F i (a, x) = 0 := by
    rcases i with i | ij | i | u
    · exact hBo i a x hx
    · change B ij.1 (a, x) * B ij.2 (a, x) - g ij.1 ij.2 (a, x) + g₀ ij.1 ij.2 = 0
      rw [hBo _ _ _ hx, zero_mul, hgo _ _ hx, zero_sub, neg_add_cancel]
    · exact (level_displacement_lower_eq_zero_off hS.isClosed g₀ (fun a x hx i ↦ hBo i a x hx)
        hgo hWo b a x hx).1 i
    · exact (level_displacement_lower_eq_zero_off hS.isClosed g₀ (fun a x hx i ↦ hBo i a x hx)
        hgo hWo b a x hx).2
  choose JL hJL hJLb using fun i ↦ (hFL i).bounds
  choose JH hJH hJHb using fun i ↦ (hFH i).bounds
  let L := ∑ i : I, (JL i 0 + JL i 7)
  let J k := ∑ i : I, JH i k
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ add_nonneg (hJL i 0) (hJL i 7)
  have hJL0 i : JL i 0 ≤ L := (le_add_of_nonneg_right (hJL i 7)).trans
    (Finset.single_le_sum (fun j _ ↦ add_nonneg (hJL j 0) (hJL j 7)) (Finset.mem_univ i))
  have hJL7 i : JL i 7 ≤ L := (le_add_of_nonneg_left (hJL i 0)).trans
    (Finset.single_le_sum (fun j _ ↦ add_nonneg (hJL j 0) (hJL j 7)) (Finset.mem_univ i))
  obtain ⟨Ld, Lf, Ud, Uf, hLd, hLf, hUd, _, hmom⟩ :=
    exists_uniform_gap_ordered_coefficient_moments hS hL J g₀ b
  refine ⟨Ld, Lf, Ud, Uf, hLd, hLf, hUd, fun a ha n ↦ ?_⟩
  choose v hv hvs using fun i ↦ level_gap_endpoint_coefficient_slice hS ((hFH i).smooth a ha) (fun x ↦ hFo i a x)
  let bs i := v (.inl i)
  let q₂ (i j : Fin 3) := v (.inr (.inl (i, j)))
  let q₁ i := v (.inr (.inr (.inl i)))
  let q₀ := v (.inr (.inr (.inr ())))
  have hb (i : Fin 3) (x : Space) : bs i x = (B i (a, x) : ℂ) := hv _ x
  have hq₂ (i j : Fin 3) (x : Space) : q₂ i j x - (g₀ i j : ℂ) =
      ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ) := by
    change v (.inr (.inl (i, j))) x - _ = _
    rw [hv]
    change ((B i (a, x) * B j (a, x) - g i j (a, x) + g₀ i j : ℝ) : ℂ) - _ = _
    rw [Complex.ofReal_add, add_sub_cancel_right]
  refine ⟨bs, q₂, q₁, q₀, hb, hq₂, fun i x ↦ hv _ x, fun x ↦ hv _ x, ?_⟩
  have hbnd (i : I) (k : ℕ) (x : Space) := norm_iteratedFDeriv_ofReal_slice_eq ((hFH i).smooth a ha) (hv i) k x
  have hcoeff (i : I) : tsupport (v i : Space → ℂ) ⊆ S ∧ (∀ x, ‖v i x‖ ≤ L) ∧
      (∀ x, ‖iteratedFDeriv ℝ 7 (v i : Space → ℂ) x‖ ≤ L) ∧
      ∀ k x, ‖iteratedFDeriv ℝ k (v i : Space → ℂ) x‖ ≤ J k * H a ^ (-(k : ℝ) / 2) := by
    refine ⟨hvs i, fun x ↦ ?_, fun x ↦ ?_, fun k x ↦ ?_⟩
    · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := (v i : Space → ℂ)) (x := x), hbnd]
      exact (by simpa only [one_pow, mul_one] using hJLb i 0 (by decide) a ha x : _ ≤ JL i 0).trans (hJL0 i)
    · rw [hbnd]
      exact (by simpa only [one_pow, mul_one] using hJLb i 7 (by decide) a ha x : _ ≤ JL i 7).trans (hJL7 i)
    · rw [hbnd, show -(k : ℝ) / 2 = (-1 / 2 : ℝ) * k by ring,
        Real.rpow_mul (hH a ha).1.le, Real.rpow_natCast]
      exact (hJHb i k le_top a ha x).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hJH j k) (Finset.mem_univ i))
        (pow_nonneg (Real.rpow_nonneg (hH a ha).1.le _) _))
  obtain ⟨hd, hf, hhigh⟩ := hmom (hH a ha) bs q₂ q₁ q₀ hb (fun u hu ↦ by
    rcases hu with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact hcoeff (.inl i)
    · exact hcoeff (.inr (.inl (i, j)))
    · exact hcoeff (.inr (.inr (.inl i)))
    · exact hcoeff (.inr (.inr (.inr ()))))
  exact ⟨hd, hf, (hhigh n).1, (hhigh n).2⟩

open scoped Matrix Matrix.Norms.Elementwise

private theorem level_gap_endpoint_quadratic_derivative
    {Z : ℝ → Fin 2 → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {θ : ℝ}
    (hZ : HasDerivAt Z (A *ᵥ Z θ) θ) (hS : DifferentiableAt ℝ S θ) :
    HasDerivAt (fun t ↦ Z t ⬝ᵥ (S t *ᵥ Z t))
      (Z θ ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ Z θ)) θ := by
  have hZ' := hasDerivAt_pi.mp hZ
  have hS' i j := hasDerivAt_pi.mp (hasDerivAt_pi.mp hS.hasDerivAt i) j
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hZ' i).mul (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hS' i j).mul (hZ' j))
  apply hd.congr_deriv
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Pi.mul_apply]
  ring

/-- The oscillator's translation mode rules out a certified gap at zero.
Consequently a certified double-width interval at a positive center cannot
reach zero, so in particular its radial cutoff has width below its center. -/
theorem level_gap_endpoint_width_lt_center
    {p : ℕ} {P v : ℝ → ℝ} (hP₀ : 0 < P 0) (hP : ∀ θ, HasDerivAt P (v θ) θ)
    (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ) (hanti : Function.Antiperiodic P Real.pi)
    {K width : ℝ} (hK : 0 < K) {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S Real.pi)
    (hgap : ∀ k, |k - K| ≤ 2 * width → ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator (fun t ↦ (p : ℝ) * P t ^ (p - 1)))
        (0, 1) (k, θ)).PosDef) : 2 * width < K := by
  by_contra hn
  have hgap₀ := hgap 0 (by simpa only [zero_sub, abs_neg, abs_of_pos hK] using le_of_not_gt hn)
  let Z (t : ℝ) : Fin 2 → ℝ := ![v t, -(P t ^ p)]
  let V t := (p : ℝ) * P t ^ (p - 1)
  let A t := annularHillGenerator 0 (V t)
  have hZ t : HasDerivAt Z (A t *ᵥ Z t) t := by
    have h₀ : HasDerivAt (fun x ↦ Z x 0) ((A t *ᵥ Z t) 0) t := by
      simpa [Z, A, annularHillGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv t
    have h₁ : HasDerivAt (fun x ↦ Z x 1) ((A t *ᵥ Z t) 1) t := by
      apply ((hP t).pow p).neg.congr_deriv
      simp [Z, A, V, annularHillGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact hasDerivAt_pi.mpr (fun i ↦ Fin.cases h₀ (fun j ↦ Fin.cases h₁ (fun k ↦ k.elim0) j) i)
  have hVa : Function.Antiperiodic v Real.pi := by
    intro t
    have he : (fun x ↦ P (x + Real.pi)) = fun x ↦ -P x := funext hanti
    have hh := ((hP (t + Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi))
    have hh' : HasDerivAt (fun x ↦ P (x + Real.pi)) (v (t + Real.pi)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using hh
    exact (he ▸ hh').unique (hP t).neg
  have hDa t : -(P (t + Real.pi) ^ p) = - (-(P t ^ p)) := by
    have he : (fun x ↦ v (x + Real.pi)) = fun x ↦ -v x := funext hVa
    have hh := ((hv (t + Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi))
    have hh' : HasDerivAt (fun x ↦ v (x + Real.pi)) (-(P (t + Real.pi) ^ p)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using hh
    exact (he ▸ hh').unique (hv t).neg
  let E t := Z t ⬝ᵥ (S t *ᵥ Z t)
  have hEp : Function.Periodic E Real.pi := by
    intro t
    have hz : Z (t + Real.pi) = - Z t := by
      funext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
      · exact hVa t
      · exact hDa t
    dsimp only [E]
    rw [hz, hSp t, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hder t := level_gap_endpoint_quadratic_derivative (hZ t) (hS.differentiable (by simp) t)
  have hpos t (hz : Z t ≠ 0) : 0 < deriv E t := by
    have hp := (hgap₀ t).dotProduct_mulVec_pos hz
    rw [annularEnergyMatrix, levelGap_angle_fderiv hS] at hp
    change 0 < Z t ⬝ᵥ ((deriv S t + (A t)ᵀ * S t + S t * A t - 1) *ᵥ Z t) at hp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hp
    have hnon : 0 ≤ Z t ⬝ᵥ Z t := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [(hder t).deriv]
    linarith only [hp, hnon]
  have hm : Monotone E := monotone_of_deriv_nonneg (fun t ↦ (hder t).differentiableAt) fun t ↦ by
    by_cases hz : Z t = 0
    · rw [(hder t).deriv, hz, zero_dotProduct]
    · exact (hpos t hz).le
  have hm₀ : E (-Real.pi) = E 0 := by simpa only [neg_add_cancel] using (hEp (-Real.pi)).symm
  have hp₀ : E Real.pi = E 0 := by simpa only [zero_add] using hEp 0
  have he : E =ᶠ[nhds 0] fun _ ↦ E 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with t ht
    exact le_antisymm ((hm ht.2.le).trans_eq hp₀) (hm₀.symm.trans_le (hm ht.1.le))
  have hz₀ : Z 0 ≠ 0 := by
    intro hz
    have hp := congrFun hz 1
    exact (neg_ne_zero.mpr (pow_ne_zero _ hP₀.ne')) hp
  have hn₀ := hpos 0 hz₀
  rw [he.deriv_eq, deriv_const] at hn₀
  exact (lt_irrefl 0) hn₀

section Realized

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

private theorem level_gap_endpoint_realized_joint_budgets
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let H := sourceScheduleScale h δ
    (∀ i k, ∃ J ≥ (0 : ℝ), ∀ z : ST, k ≤ 102 → ‖iteratedFDeriv ℝ k (B i) z‖ ≤ J) ∧
    (∀ i j k, ∃ J ≥ (0 : ℝ), ∀ z : ST, k ≤ 102 → ‖iteratedFDeriv ℝ k (g i j) z‖ ≤ J) ∧
    (∀ i k, ∃ J ≥ (0 : ℝ), ∀ a ≥ 0, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (B i) (a, x)‖ ≤ J * (H a ^ (-1 / 2 : ℝ)) ^ (k - 2)) ∧
    (∀ i j k, ∃ J ≥ (0 : ℝ), ∀ a ≥ 0, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (g i j) (a, x)‖ ≤ J * (H a ^ (-1 / 2 : ℝ)) ^ (k - 2)) := by
  intro ψ B g H
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hf, hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  let L := graphTrialBallGraphChart eG
  have hscale h hh := (hrealize h hh).2.1
  obtain ⟨_, _, C, hC, hlow⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hr₀ hr₀r
    (half_pos hw) (half_pos hε) hscale hf hb
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨hBL, hg, _, _, _, hL, _, _⟩ := hlow h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ at hψ
  rw [hψ] at hBL hg hL
  let Pr (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hp (i : Fin 3) : ‖Pr i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ (PiLp.norm_apply_le x i).trans_eq (one_mul _).symm
  refine ⟨fun i k ↦ ⟨C, zero_le_one.trans hC, fun z hk ↦
    ((Pr i).norm_iteratedFDeriv_comp_left hBL.contDiffAt (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hp i)).trans (hL k hk z).1)⟩,
    fun i j k ↦ ⟨C, zero_le_one.trans hC, fun z hk ↦ (hL k hk z).2 i j⟩, ?_⟩
  ·
    obtain ⟨hψs, hψb⟩ := exists_graph_trial_uniform_joint_growth rate δ L 3
      (fun i hi ↦ (hf i hi).of_le (by decide)) (fun i hi k hk ↦ hb i hi k (hk.trans (by decide)))
    have hgeom (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
        w / 2 ≤ phaseGraphSlope 1 ψ z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand ψ z := by
      rw [← hψ]; rw [← hrad] at hz
      exact ⟨hmin ▸ (graph.slope_bounds z hz).1,
        hgap ▸ sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)⟩
    obtain ⟨hs, hBd⟩ := exists_graph_global_metric_joint_growth (ι := Unit) (h := fun _ ↦ h)
      (ψ := fun _ ↦ ψ) hη hr₀ hr₀r (half_pos hw) (pow_pos (half_pos hε) 2) hδ
      (fun _ ↦ hh.1) (fun _ ↦ hscale h hh) (fun _ ↦ hψs h hh.1)
      (fun k ↦ by
        obtain ⟨D, hD, hb⟩ := hψb k
        exact ⟨D, hD, fun _ a x ha ↦ hb h hh.1 a x (hscale h hh a ha)⟩)
      (fun _ z hz ↦ (hgeom z hz).1) (fun _ z hz ↦ (hgeom z hz).2)
    let F (z : ST) := (graphGlobalDrift t₀ η hr₀ hr₀r ψ z, levelScheduleMetric g z.1 z.2)
    have hF : ContDiff ℝ ∞ F := hs ()
    constructor
    · intro i k
      obtain ⟨D, hD, hD'⟩ := hBd k
      let L := (Pr i).comp (ContinuousLinearMap.fst ℝ Space LevelMetric)
      refine ⟨‖L‖ * D, mul_nonneg L.opNorm_nonneg hD, fun a ha x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ k (L ∘ F) (a, x)‖ ≤ _
      exact (L.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)).trans
        ((mul_le_mul_of_nonneg_left (hD' () a x ha) L.opNorm_nonneg).trans_eq (mul_assoc _ _ _).symm)
    · intro i j k
      obtain ⟨D, hD, hD'⟩ := hBd k
      let L := (Pr i).comp ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.snd ℝ Space LevelMetric))
      have he : g i j = L ∘ F := funext (levelScheduleMetric_apply_single_endpointAnnular g i j)
      refine ⟨‖L‖ * D, mul_nonneg L.opNorm_nonneg hD, fun a ha x ↦ ?_⟩
      rw [he]
      exact (L.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)).trans
        ((mul_le_mul_of_nonneg_left (hD' () a x ha) L.opNorm_nonneg).trans_eq (mul_assoc _ _ _).symm)

/-- Section 9.2, Lemma 9.4, realized plateau reduction. The geometric margin is chosen at fixed `h`
before the frequency weight and any schedule. For these margins the integrated annular bound is the
sole energy estimate needed to obtain the gap clause. -/
theorem exists_graph_join_plateau_gap_clause_of_endpoint_annular
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1)) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    ∃ (Mgeo : ℝ) (y₀ : Space), 1 ≤ Mgeo ∧ y₀ ∉ tsupport (graphSourceCutoff hr₀ hr₀r) ∧
    ∀ (rKernel Rcoeff C cGap εwidth : ℝ) (n K width : ℕ → ℝ)
      (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < rKernel → 100 * Mgeo ≤ C → (∀ i, 2 < K i / C) →
      (∀ i, 0 < width i ∧ width i < K i) →
      (∀ i j, i < j → 2 * C ^ 2 * K i < K j) →
      (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointAnnularBound t₀ h δ rKernel C b B g V V₀ y₀ K width Smat Dsign Rcoeff) →
      GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel C cGap εwidth n K width := by
  intro ψ B g W V₀ V b
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul (hData.1.pow _)
  have hHr (a : ℝ) (ha : 0 ≤ a) : sourceScheduleScale h δ a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha))).trans hh₁
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hh' := hh₁.trans_lt hexp
  let H := sourceScheduleScale h δ
  have hHtail (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh.1 (Real.exp_pos _), (hHr a (ht₀.trans ha.le)).trans hexp.le⟩
  obtain ⟨c, Mmetric, J₀, M₂, J, hc, hMmetric, hJ₀, hM₂, hJ, hBs, hgs, hell,
      hB, hg, hBj, hBt, hgj, htime, hjets⟩ :=
    exists_graph_join_plateau_gap_metric_jets hData hδ.le hη hr₀ hr₀r hw hε hh 0
  let Mgeo := max Mmetric (Real.sqrt c)⁻¹
  have hMgeo : 1 ≤ Mgeo := hMmetric.trans (le_max_left _ _)
  have hcM : 1 ≤ Mgeo * Real.sqrt c := by
    rw [← inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hell' (a : ℝ) (x ξ : Space) := And.intro (hell a x ξ).1
    ((hell a x ξ).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hMmetric) (le_max_left _ (Real.sqrt c)⁻¹) 2) (sq_nonneg _)))
  let S := tsupport (graphSourceCutoff hr₀ hr₀r)
  have hS := (graph_source_cutoff_spec hr₀ hr₀r).2.1.isCompact
  obtain ⟨y₀, hy₀norm⟩ := exists_norm_eq Space (hr₀.trans hr₀r).le
  have hy₀ : y₀ ∉ S := by
    intro hy
    have hlt := mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr₀ hr₀r).2.2.1 hy)
    exact (lt_irrefl r) (hy₀norm ▸ hlt)
  let g₀ (i j : Fin 3) : ℝ := if i = j then 1 else 0
  have hExterior (a : ℝ) (x : Space) (hx : x ∉ S) := graph_global_coefficients_eq_exterior
    (t₀ := t₀) (η := η) hr₀ hr₀r p ψ (graphJoinRealizedPotentialProfile rate eW R P wave h δ)
    H (P ∘ acousticFastPhase h δ) (z := (a, x)) hx
  have hBo i a x hx : B i (a, x) = 0 := congrArg (fun z : Space ↦ z i) (hExterior a x hx).1
  have hgo a x hx : ∀ i j, g i j (a, x) = g₀ i j := (hExterior a x hx).2.1
  have hWo a x hx : W (a, x) = 0 := (hExterior a x hx).2.2
  have hWl : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 100 W :=
    realized_potential_low_jets hData hδ hη hr₀ hr₀r hw hε hh
  obtain ⟨JW, hJW, hpot⟩ := exists_graph_join_realized_potential_spatial_jet_budgets hData
    hδ.le hη hr₀ hr₀r hw hε
  obtain ⟨hW, _, hWb⟩ := hpot h hh
  have hρ a ha : 1 ≤ H a ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hHtail a ha).1 (hHtail a ha).2 (by norm_num)
  have hWh : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W := by
    refine ⟨fun a _ ↦ hW.comp (contDiff_const.prodMk contDiff_id), JW, hJW, fun k _ a ha x ↦ ?_⟩
    have hb := hWb k a x (ht₀.trans ha.le)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) (Nat.sub_le _ _)) (hJW k))
  let M₀ := max M₂ (max (JW 0) ‖b‖)
  let J₀' := max J₀ M₀
  have hM₀ : 1 ≤ M₀ := hM₂.trans (le_max_left _ _)
  have hWs (z : ST) : ‖W z‖ ≤ M₀ := by
    have hb (a : ℝ) (ha : 0 ≤ a) : ‖W (a, z.2)‖ ≤ JW 0 := by
      simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hWb 0 a z.2 ha
    apply le_trans _ ((le_max_left (JW 0) ‖b‖).trans (le_max_right _ _))
    by_cases hz : 0 ≤ z.1
    · exact hb z.1 hz
    · have htime (a : ℝ) (ha : a ≤ 0) : graphCoefficientTime t₀ η a = t₀ + η := by
        unfold graphCoefficientTime
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith only [ht₀, hη, ha]) hη.le), mul_zero, add_zero]
      have he : W z = W (0, z.2) := by
        dsimp only [W, graphJoinRealizedTrialPotential, graphGlobalPotential, graphCoefficientTimeExtend]
        rw [htime z.1 (le_of_not_ge hz), htime 0 le_rfl]
      exact he ▸ hb 0 le_rfl
  obtain ⟨hBl', hgl', hBh', hgh'⟩ := level_gap_endpoint_realized_joint_budgets hData
    hδ.le hη hr₀ hr₀r hw hε hh
  have hBl j (hj : j ≤ 1) i : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hB i) (fun _ _ ↦ le_rfl) (by omega)
    intro k hk
    obtain ⟨D, hD, hb⟩ := hBl' i (k + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    rw [one_pow, mul_one]
    exact hb (a, x) (by have hk' : k ≤ 99 := WithTop.coe_le_coe.mp hk; omega)
  have hgl (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)) := by
    have hj : (j : ℕ) ≤ 2 := by omega
    apply level_gap_endpoint_time_jet_budgets (hg i k) (fun _ _ ↦ le_rfl) hj
    intro l hl
    obtain ⟨D, hD, hb⟩ := hgl' i k (l + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    rw [one_pow, mul_one]
    exact hb (a, x) (by have hl' : l ≤ 99 := WithTop.coe_le_coe.mp hl; omega)
  have hBh j (hj : j ≤ 1) i : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (B i)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hB i) hρ (by omega)
    intro k _
    obtain ⟨D, hD, hb⟩ := hBh' i (k + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    have hd := hb a (ht₀.trans ha.le) x
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hd
  have hgh (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (g i k)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hg i k) hρ (by omega)
    intro l _
    obtain ⟨D, hD, hb⟩ := hgh' i k (l + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    have hd := hb a (ht₀.trans ha.le) x
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hd
  obtain ⟨Ld, Lf, Ud, Uf, hLd, hLf, hUd, hcoef⟩ := exists_level_gap_endpoint_coefficient_moments
    (b := b) hS g₀ hHtail hBo hgo hWo hB hg
    (fun i k ↦ by obtain ⟨D, hD, hd⟩ := hBh' i k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (fun i j k ↦ by obtain ⟨D, hD, hd⟩ := hgh' i j k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (hWl.of_le (by decide)) (by simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hWh)
    (fun j hj i ↦ (hBl j hj i).of_le (by decide))
    (fun i j ↦ by
      simpa only [graphAdjointTimeJet, Fin.val_zero, ite_true] using (hgl 0 i j).of_le
        (show (9 : WithTop ℕ) ≤ 99 by decide))
  refine ⟨Mgeo, y₀, hMgeo, hy₀, fun rKernel Rcoeff C cGap εwidth n K width Smat hrK hC hK hwide hsep hann ↦ ?_⟩
  have hKp i : 0 < K i := by
    have hC' : 0 < C := by linarith only [hC, hMgeo]
    exact (mul_pos two_pos hC').trans ((lt_div_iff₀ hC').mp (hK i))
  obtain ⟨he, hlo, hhi⟩ := level_gap_endpoint_principal_rows_of_time_jets (b := b) (K := K) (width := width)
    hS.isClosed hy₀ hh.1 hc hKp (fun i ↦ (hwide i).1) (fun a ha ↦ (hHtail a ha).2) hB hg
    hBo hgo hWo (fun a _ x ξ ↦ by rw [levelScheduleMetric_sq]; simpa only [mul_assoc] using (hell a x ξ).1)
    hBl hgl hWl hBh hgh hWh
  apply graphJoinPlateauGapClause_of_endpoint_annular_and_symbol_moments
    (aRef := t₀) (loss := 0) (J₀ := J₀') (M₀ := fun _ ↦ M₀) (J := J)
    hS hy₀ hh.1 hh' hδ hrK hc ht₀ le_rfl hMgeo hcM hC hK (fun i ↦ (hwide i).1) (fun i ↦ (hwide i).2)
    hsep hB hg hW hV₀ hBo hgo hWo hell' hBj hBt hgj (hWl.of_le (by decide))
    (fun i ↦ by simpa only [graphAdjointTimeJet, ite_true] using hBh 0 (by decide) i)
    hHtail (fun x ↦ (htime x).of_le (by simp)) (fun _ ↦ hM₀)
    (fun i ↦ (hBs i).majorize (fun _ ↦ le_max_left _ _))
    (fun i j ↦ (hgs i j).majorize (fun _ ↦ le_max_left _ _)) hWs
    (fun _ ↦ (le_max_right (JW 0) ‖b‖).trans (le_max_right _ _))
    (hJ₀.trans (le_max_left _ _)) hJ hLd hLf Ud Uf hUd Smat
  · intro a ha
    exact ⟨hHr a (ht₀.trans ha.le), by simpa only [pow_zero, inv_one, mul_one] using le_max_right J₀ M₀⟩
  · intro a ha
    obtain ⟨hs, hlow, hhigh⟩ := hjets a (ht₀.trans ha.le)
    exact ⟨hs, fun k hk x ↦ (hlow k hk x).trans (mul_le_mul
      (pow_le_pow_left₀ (zero_le_one.trans hJ₀) (le_max_left J₀ M₀) k) (le_max_left J₀ M₀)
      (zero_le_one.trans hJ₀) (pow_nonneg (zero_le_one.trans (hJ₀.trans (le_max_left J₀ M₀))) _)), hhigh⟩
  · exact he
  · exact hlo
  · exact hhi
  · exact hcoef
  · exact hann

/-- Section 9.2, Lemma 9.4, for the enlarged endpoint plateau and its original test radius. At a
fixed scale, after choosing the geometric margin and exterior anchor, the signed annular bound
implies the gap clause. The width estimate is obtained from the exclusion of the zero Hill
frequency. -/
theorem graph_join_plateau_gap_clause_of_endpoint_annular
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hε : 0 < ε)
    (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1)) :
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hq hqr ψ z i
    let g := graphGlobalMatrix t₀ η hq hqr ψ
    let W := graphGlobalPotential t₀ η hq hqr p ψ
      (graphJoinRealizedPotentialProfile rate eW R P wave h δ) (sourceScheduleScale h δ)
      (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    let Rcoeff := r - (r - 1) / 8
    let rKernel := (r - 1) / 160
    ∃ (Mgeo : ℝ) (y₀ : Space), 1 ≤ Mgeo ∧ y₀ ∉ tsupport (graphSourceCutoff hq hqr) ∧
    ∀ (n wGap : ℕ → ℝ) (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (cGap strip : ℝ), 0 < cGap → (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
      (∀ i, ContDiff ℝ ∞ (Smat i) ∧ Function.Periodic (Smat i) Real.pi ∧
        ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
          (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) →
      ∀ (Cb : ℝ) (σ : ℕ → ℕ) (εwidth : ℝ), 100 * Mgeo ≤ Cb →
      let K := fun i ↦ n (σ i) / κ
      let width := fun i ↦ wGap (σ i) / κ
      (∀ i, 2 < K i / Cb) →
      (∀ i j, i < j → 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointAnnularBound t₀ h δ rKernel Cb b B g V V₀ y₀ K width (Smat ∘ σ) Dsign Rcoeff) →
      GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel Cb cGap εwidth (n ∘ σ) K width := by
  intro q hq hqr ψ B g W V₀ V b Rcoeff rKernel
  have hfast : (P ∘ acousticFastPhase h δ) = fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)) :=
    funext fun s ↦ congrArg P (acoustic_fast_phase_eq_inv_scale hδ.ne' s)
  have he : graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hq hqr p rate eG eW
      R base corr P wave h δ = W := by
    unfold graphJoinRealizedTrialPotential
    rw [hfast]
  obtain ⟨Mgeo, y₀, hMgeo, hy₀, hred⟩ := exists_graph_join_plateau_gap_clause_of_endpoint_annular
    hData hδ hη hq hqr (by norm_num) hε hh hh₁
  rw [he] at hred
  refine ⟨Mgeo, y₀, hMgeo, hy₀, ?_⟩
  intro n wGap Smat cGap strip hcGap hwidth hcert Cb σ εwidth hC K width hK hsep hann
  have hCp : 0 < Cb := by linarith only [hC, hMgeo]
  have hκ : 0 < κ := mul_pos two_pos Real.pi_pos
  have hKp i : 0 < K i := (mul_pos two_pos hCp).trans ((lt_div_iff₀ hCp).mp (hK i))
  have hosc₀ := hData.2.2.1
  have hP := hData.2.2.2.2.1
  have hv := hData.2.2.2.2.2.1
  have hanti := hData.2.2.2.2.2.2.2.1
  have hwide i : 0 < width i ∧ width i < K i := by
    have hn : 0 < n (σ i) := by simpa only [zero_mul] using (lt_div_iff₀ hκ).mp (hKp i)
    have hw := (mul_pos hcGap (Real.exp_pos _)).trans_le (hwidth (σ i))
    have hlt := level_gap_endpoint_width_lt_center hosc₀ hP hv hanti hn
      (hcert (σ i)).1 (hcert (σ i)).2.1 (hcert (σ i)).2.2
    exact ⟨div_pos hw hκ, div_lt_div_of_pos_right (by linarith only [hlt, hw]) hκ⟩
  have hsep' (i j : ℕ) (hij : i < j) : 2 * Cb ^ 2 * K i < K j := by
    have hp : 2 < 4 * ((p : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) p]
    exact (show 2 * Cb ^ 2 * K i < 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i from
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp (sq_pos_of_pos hCp)) (hKp i)).trans_le
      (hsep i j hij)
  exact hred rKernel Rcoeff Cb cGap εwidth (n ∘ σ) K width (Smat ∘ σ)
    (by dsimp only [rKernel]; linarith only [hr]) hC hK hwide hsep' hann

end Realized

end NLW

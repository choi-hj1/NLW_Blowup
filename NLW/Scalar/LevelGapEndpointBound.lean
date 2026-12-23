module

public import NLW.Scalar.LevelGapClauseReduction

import all NLW.Scalar.LevelGapClauseReduction
import all NLW.Scalar.LevelGapEndpointClause
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUniformMetric
import all NLW.Acoustic.GraphTrialGeometricPotential
public import NLW.Scalar.LevelGapEndpointRows

import NLW.Scalar.LevelGapEndpointRowCosts
import NLW.Scalar.LevelGapTransportMoments
import NLW.Scalar.LevelGapDriftSlowBound
import all NLW.Scalar.LevelGapEndpointCostAssembly
import all NLW.Scalar.LevelGapIntegratedCommutator
import all NLW.Scalar.LevelGapIntegratedSquares
import NLW.Scalar.WeylMetricGradient
import all NLW.Scalar.LevelGapHillMoments
import all NLW.Scalar.LevelGapUniformSymbol
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelGapSourceErrorBounds

/-! # The scheduled endpoint annulus (Lemma 9.4)

The annular input is only tested on schedules admitted by the plateau gap
clause. The frequency separation is that of the enlarged endpoint.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)

/-- Section 9.2, Lemma 9.4: the annular square bound on the actual endpoint schedules and separated
levels. The cost is fixed before the test and the schedule. -/
def LevelGapEndpointScheduledAnnularBound
    (p : ℕ) (aRef h δ r C b : ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (V : ST → ℝ) (V₀ : ℝ → ℝ) (y₀ : Space) (K width : ℕ → ℝ)
    (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Dsign : Fin 5 → ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  (∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) →
  ∀ (A t : ℕ → ℝ), (∀ i, 4 < A i) → (∀ i, 0 < t i) →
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

/-- The separation of the frequencies before (2.25), for Lemma 9.4: the enlarged endpoint frequency
separation implies the separation used by the transport, weight, slow and ordered rows. -/
theorem level_gap_endpoint_separation {p : ℕ} {C : ℝ} {K : ℕ → ℝ}
    (hC : 0 < C) (hK : ∀ i, 0 < K i)
    (hs : ∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j)
    (i j : ℕ) (hij : i < j) : 2 * C ^ 2 * K i < K j := by
  have hp : 2 < 4 * ((p : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) p]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp (sq_pos_of_pos hC))
    (hK i)).trans_le (hs i j hij)

/-- Almost-everywhere representations in a common shift kernel identify
bounded Weyl rows, not merely their values on the chosen test. -/
theorem levelGapWeylBlock_eq_of_ae_rows {Q Q' : Blocks} {σ : Measure Space}
    {q : Fin 2 → Fin 2 → Space → Space → ℂ}
    (hQ : ∀ k l (u : L²), Q k l u =ᵐ[volume] weylFourierOp σ (q k l) u)
    (hQ' : ∀ k l (u : L²), Q' k l u =ᵐ[volume] weylFourierOp σ (q k l) u) :
    levelGapWeylBlock Q = levelGapWeylBlock Q' := by
  have he : Q = Q' := by
    funext k l
    ext u : 1
    exact Lp.ext ((hQ k l u).trans (hQ' k l u).symm)
  rw [he]

/-- Section 9.2, Lemma 9.4: the plateau gap clause only uses the annular bound with `4 < A i`. The
stronger frequency separation is supplied by the enlarged endpoint, independently of the test
schedule. -/
theorem graphJoinPlateauGapClause_of_endpoint_scheduled_annular_and_symbol_moments
    {p : ℕ} {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ}
    {h δ b c r C Mgeo J₀ t₀ aRef η R cGap εwidth : ℝ} {n K width J : ℕ → ℝ} {loss : ℕ}
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c)
    (haRef : 0 ≤ aRef) (ht₀ : t₀ ≤ aRef) (hMgeo : 1 ≤ Mgeo) (hcM : 1 ≤ Mgeo * Real.sqrt c)
    (hC : 100 * Mgeo ≤ C) (hK : ∀ i, 2 < K i / C) (hwid : ∀ i, 0 < width i)
    (hwK : ∀ i, width i < K i)
    (hsep : ∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j)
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
    (∀ a > aRef, ∀ n : ℕ, ∃ (bs : Fin 3 → 𝓢(Space, ℂ)) (q₂ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
        (q₁ : Fin 3 → 𝓢(Space, ℂ)) (q₀ : 𝓢(Space, ℂ)),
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
      LevelGapEndpointScheduledAnnularBound p aRef h δ r C b B g V V₀ y₀ K width Smat Dsign R) →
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
      hMgeo hcM hC hK hwid hwK (level_gap_endpoint_separation hCp hKp hsep) hin hup
      hB hg hW hV₀ hBout hgout hWout hell hBj hBt hgj hWj hBhi hHtail htime hM₀ hBs hgs
      hWs hbs hJ₀ hJ hLd hLf Ud Uf hUd hsmall hjets he hlo hhi hcoef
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
  have hann' := hann hsep A t hA ht hs hmono wRef j p₁ p₂ qBlock hp₁ hp₂ hQ
  rw [hVeq] at hann'
  obtain ⟨_, hb⟩ := hest hann'
  rw [← hVeq] at hb
  let F := smoothLevel (100 * δ) (δ / 32) A t j
  let f := weightedPhysicalGapLevel r H g B V b K width A F wRef
  have heq : (if j = 0 then 0 else f (j - 1)) - f j = physicalLevelWeightedTest F G :=
    level_gap_endpoint_weighted_difference r h δ b g B V K width A t wRef j
  change lpNorm (weightedLevelTestFourier ((if j = 0 then 0 else f (j - 1)) - f j)) 2
      (sourceTailMeasure aRef) ^ 2 ≤ _ at hb
  have hf i : ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) :=
    weightedPhysicalGapLevel_test (δ := δ) (b := b) (A := A)
      (contDiff_smoothLevel (100 * δ) (δ / 32) A t j) hr hh hg hc
      (fun z ξ ↦ (hell z.1 z.2 ξ).1) hB hV wRef i (hKp i) (hwid i)
  have ⟨hG, hGc⟩ : ContDiff ℝ ∞ ((if j = 0 then 0 else f (j - 1)) - f j) ∧
      HasCompactSupport ((if j = 0 then 0 else f (j - 1)) - f j) := by
    by_cases hj : j = 0
    · simp only [hj, ite_true, zero_sub]
      exact ⟨(hf 0).1.neg, (hf 0).2.neg⟩
    · simp only [hj, ite_false]
      exact ⟨(hf (j - 1)).1.sub (hf j).1, (hf (j - 1)).2.sub (hf j).2⟩
  rw [heq] at hG hGc hb
  apply level_gap_endpoint_bound_later (h := h) (δ := δ) (b := b) (Cb := C) (t := t) (K := K)
    ha' hB hg hV hG hGc w hs kernels Cost j
  refine hb.trans_eq (integral_congr_ae (.of_forall fun s ↦ ?_))
  exact (mul_assoc _ _ _).symm

/-- Real symmetric spatial profiles give exactly Hermitian shift kernels,
including the Dirac part. -/
theorem levelGapPhysicalMatrixKernel_adjoint_eq
    (f : Space → Space → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Space)
    (hs : ∀ y ξ, (f y ξ).IsSymm) :
    (levelGapPhysicalMatrixKernel f y₀).adjoint = levelGapPhysicalMatrixKernel f y₀ := by
  have hm : Σ.map (fun z : Space ↦ -z) = Σ := by
    rw [Measure.map_add _ _ measurable_neg, (Measure.measurePreserving_neg (volume : Measure Space)).map_eq,
      Measure.map_dirac' measurable_neg, neg_zero]
  have ha (z ξ : Space) (k l : Fin 2) :
      conj ((levelGapPhysicalMatrixKernel f y₀).amplitude (-z) ξ l k) =
        (levelGapPhysicalMatrixKernel f y₀).amplitude z ξ k l := by
    change conj (levelGapShiftAmplitude (fun y ν ↦ (f y ν l k : ℂ))
      (fun ν ↦ (f y₀ ν l k : ℂ)) (-z) ξ) = _
    have hs' (y ν : Space) : f y ν l k = f y ν k l := (hs y ν).apply k l
    simp only [hs']
    exact conj_compactWeylShiftAmplitude_neg
      (fun t : Unit × Space ↦ (f y₀ t.2 k l : ℂ))
      (fun t : Unit × Space × Space ↦ (f t.2.1 t.2.2 k l : ℂ) - (f y₀ t.2.2 k l : ℂ))
      (fun _ _ ↦ Complex.conj_ofReal _) (fun _ _ _ ↦ by simp) () z ξ
  have he : gapMatrixAdjointAmplitude (levelGapPhysicalMatrixKernel f y₀).amplitude =
      (levelGapPhysicalMatrixKernel f y₀).amplitude := by
    funext z ξ
    ext k l
    exact ha z ξ k l
  unfold GapMatrixShiftKernel.adjoint
  rw [he]
  congr 1

/-- Proof of Lemma 9.4: the bounded Weyl realization of a symmetric real physical profile is
self-adjoint. The shift majorants are only needed for the Fourier adjoint formula. -/
theorem levelGapWeylBlock_inner_eq_of_symmetric_profile
    (f : Space → Space → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Space)
    (hs : ∀ y ξ, (f y ξ).IsSymm) (Q : Blocks) (E : Fin 2 → Fin 2 → Space → ℝ) :
    let a := levelGapPhysicalMatrixKernel f y₀
    (∀ k l (u : L²), Q k l u =ᵐ[volume] weylFourierOp a.measure
      (fun z ξ ↦ a.amplitude z ξ k l) u) →
    (∀ k l, Measurable (E k l)) → (∀ k l z, 0 ≤ E k l z) →
    (∀ k l, Integrable (E k l) a.measure) →
    (∀ k l, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ k l)) →
    (∀ k l z ξ, ‖a.amplitude z ξ k l‖ ≤ E k l z) →
    ∀ x y : WithLp 2 (L² × L²),
      inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y := by
  intro a hQ hEm hE hEi haM hEa x y
  have hax : (levelGapWeylBlock Q).adjoint x = levelGapWeylBlock Q x := by
    apply physical_gap_eq_of_fourier_rows
    let v (j : Fin 2) : Space → ℂ := Lp.fourierTransformₗᵢ Space ℂ (physicalGapRow x j)
    have hv (j : Fin 2) : Measurable (v j) := (Lp.stronglyMeasurable _).measurable
    intro i
    have had := fourier_physical_gap_weyl_block_adjoint a Q hQ E hEm hE hEi haM hEa
      x hv (fun _ ↦ .rfl) i
    rw [show a.adjoint = a from levelGapPhysicalMatrixKernel_adjoint_eq f y₀ hs] at had
    exact had.trans (fourier_physical_gap_weyl_block_rows a Q hQ x hv (fun _ ↦ .rfl) i).symm
  rw [← hax, ContinuousLinearMap.adjoint_inner_left]

/-- (9.4), for Lemma 9.4: the support window of the actual Weyl amplitude lies in the smaller
annulus used for the signed row bounds. -/
theorem level_gap_endpoint_amplitude_mem_annularBand
    {h δ a K w c M C : ℝ} {g : ST → LevelMetric} {V : ℝ → ℝ}
    {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {y₀ z ξ : Space} {j : Fin 3} {k l : Fin 2}
    (hH : sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ C) (hK : 2 < K / C)
    (hw : 0 < w) (hwK : w ≤ K / 2)
    (hell : ∀ y η, c * ‖η‖ ^ 2 ≤ levelMetricSq (g (a, y)) η ∧
      levelMetricSq (g (a, y)) η ≤ M ^ 2 * ‖η‖ ^ 2)
    (hq : levelGapPhysicalAmplitude V P (levelGapRadialCutoff (κ * K) (κ * w)) j g
      (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ k l a z ξ ≠ 0) :
    ξ ∈ annularBand (sourceScheduleScale h δ a) K (C / 2) := by
  by_contra hb
  have hχ : ∀ v ∉ Icc (κ * K - κ * w) (κ * K + κ * w),
      levelGapRadialCutoff (κ * K) (κ * w) v = 0 :=
    fun v hv ↦ image_eq_zero_of_notMem_tsupport fun hs ↦
      hv (tsupport_levelGapRadialCutoff_subset (mul_pos Real.two_pi_pos hw) hs)
  exact hq (levelGapPhysicalAmplitude_eq_zero hχ
    (fun y hy ↦ hb (level_gap_endpoint_window_mem_annularBand hH hc hM hcM hC hK hwK
      (hell y) hy)) y₀ k l z)

/-- Proof of Lemma 9.4: retaining four decay orders beyond the *even* moment order gives the sharp
lower-row exponent. The low envelope is taken separately, so its constant is independent of the high
order. -/
theorem exists_level_gap_shift_envelope_even_moment
    {ι : Type*} {S : Set Space} (hS : IsCompact S)
    {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ)
    {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ}
    (hf : ∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ))
    (hs : ∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ S)
    (hl : ∀ i n, n ≤ 10 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L)
    (hh : ∀ i n, n ≤ 2 * (m + 2) → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x ↦ f i x ξ - e i ξ) y‖ ≤ D)
    (hel : ∀ i ξ, ‖e i ξ‖ ≤ L) (heh : ∀ i ξ, ‖e i ξ‖ ≤ D) :
    let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
    ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
      (∀ i z ξ, ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ E z) ∧
      Integrable E Σ ∧ (∫ z, E z ∂Σ) ≤ compactFourierDecayConstant 5 S * L * I + L ∧
      Integrable (fun z ↦ ‖z‖ ^ (2 * m) * E z) Σ ∧
      (∫ z, ‖z‖ ^ (2 * m) * E z ∂Σ) ≤
        2 ^ (2 * m) * compactFourierDecayConstant (m + 2) S * D * I + D := by
  intro I
  let E₀ := levelGapShiftEnvelope 5 S L L
  let E₁ := levelGapShiftEnvelope (m + 2) S D D
  let E (z : Space) := min (E₀ z) (E₁ z)
  have hEm : Measurable E :=
    (measurable_levelGapShiftEnvelope _ _ _ _).min (measurable_levelGapShiftEnvelope _ _ _ _)
  have hE z : 0 ≤ E z :=
    le_min (levelGapShiftEnvelope_nonneg _ _ hL hL z) (levelGapShiftEnvelope_nonneg _ _ hD hD z)
  have hb i z ξ : ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ E z := by
    apply le_min
    · exact norm_levelGapShiftAmplitude_le hS (fun ξ ↦ (hf i ξ).of_le (by simp)) (hs i) (hl i) (hel i) z ξ
    · exact norm_levelGapShiftAmplitude_le hS (fun ξ ↦ (hf i ξ).of_le
        (show ((2 * (m + 2) : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)) (hs i) (hh i) (heh i) z ξ
  have h₀ := levelGapShiftEnvelope_moment (n := 5) (d := 0) (K := S) (by decide) hL hL
  have h₁ := levelGapShiftEnvelope_moment (n := m + 2) (d := 2 * m) (K := S) (by omega) hD hD
  have hmono {A : Space → ℝ} (d : ℕ) (hle : ∀ z, E z ≤ A z)
      (hi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) Σ) :
      Integrable (fun z ↦ E z * (1 + ‖z‖) ^ d) Σ ∧
      (∫ z, E z * (1 + ‖z‖) ^ d ∂Σ) ≤ ∫ z, A z * (1 + ‖z‖) ^ d ∂Σ := by
    have hm : Measurable (fun z ↦ E z * (1 + ‖z‖) ^ d) :=
      hEm.mul ((measurable_const.add continuous_norm.measurable).pow_const d)
    have hh z := mul_le_mul_of_nonneg_right (hle z) (by positivity : 0 ≤ (1 + ‖z‖) ^ d)
    have h := hi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hE z) (by positivity))]
      exact hh z)
    exact ⟨h, integral_mono h hi hh⟩
  obtain ⟨hi₀, hb₀⟩ := hmono 0 (fun _ ↦ min_le_left _ _) h₀.1
  obtain ⟨hi₁, hb₁⟩ := hmono (2 * m) (fun _ ↦ min_le_right _ _) h₁.1
  obtain ⟨hi, he⟩ := envelope_norm_moment_le hEm hE le_rfl hi₁
  simp only [pow_zero, mul_one, one_mul] at hi₀ hb₀ h₀
  exact ⟨E, hEm, hE, hb, hi₀, hb₀.trans h₀.2, hi, he.trans (hb₁.trans h₁.2)⟩

/-- Proof of Lemma 9.4: the actual scheduled Hill amplitude has a uniform zeroth moment and an order
`2 m` moment with loss `H⁻¹ ^ (m + 2)`. -/
theorem exists_scheduled_physical_hill_amplitude_even_moments
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l)
    {V : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V P χ j))
    (hper : ∀ v, Function.Periodic (fun θ ↦ levelGapProfiles V P χ j (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V P χ j (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ a y, y ∉ S → ∀ i j, g i j (a, y) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (y ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a y) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlo : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhi : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g i k)))
    (k k' : Fin 2) :
    ∃ (L : ℝ) (D : ℕ → ℝ), 0 ≤ L ∧ (∀ m, 0 ≤ D m) ∧ ∀ m a, s₀ < a →
      let H := sourceScheduleScale h δ
      let q := levelGapPhysicalAmplitude V P χ j (fun z ↦ levelScheduleMetric g z.1 z.2)
        H (levelGapFastPhase h δ) y₀ k k' a
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧ Integrable E Σ ∧ (∫ z, E z ∂Σ) ≤ L ∧
        Integrable (fun z ↦ ‖z‖ ^ (2 * m) * E z) Σ ∧
        (∫ z, ‖z‖ ^ (2 * m) * E z ∂Σ) ≤ D m * (H a)⁻¹ ^ (m + 2) := by
  let H := sourceScheduleScale h δ
  let θ := levelGapFastPhase h δ
  let F (q : ℝ × ℝ) := levelGapProfiles V P χ j (κ * Real.sqrt q.1, q.2) k k'
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_pi.mp (contDiff_pi.mp (contDiff_levelGapProfiles_sqrt hl hprof
      (fun v hv ϑ ↦ hs v (fun hv' ↦ (not_le_of_gt hv) hv'.1) ϑ)) k)) k'
  have hFp v : Function.Periodic (fun ϑ ↦ F (v, ϑ)) Real.pi :=
    fun ϑ ↦ congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A k k') (hper (κ * Real.sqrt v) ϑ)
  have hFz v (hv : (u / κ) ^ 2 < v) ϑ : F (v, ϑ) = 0 := by
    have huv : u < κ * Real.sqrt v := by
      exact ((div_lt_iff₀ Real.two_pi_pos).mp (Real.lt_sqrt_of_sq_lt hv)).trans_eq (mul_comm _ _)
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A k k')
      (hs _ (fun hv' ↦ (not_le_of_gt huv) hv'.2) ϑ)
  choose C₀ C₁ hC₀ hC₁ hJ using fun m ↦
    exists_uniform_hill_covector_slice_bounds hh hc hF hFp hFz hg hell hlo hhi 0 m (by decide)
  let L₀ := ∑ n ∈ Finset.range 11, C₀ 0 n
  let D₀ (m : ℕ) := ∑ n ∈ Finset.range (2 * (m + 2) + 1), C₁ m n
  let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  have hL₀ : 0 ≤ L₀ := Finset.sum_nonneg fun n _ ↦ hC₀ 0 n
  have hD₀ m : 0 ≤ D₀ m := Finset.sum_nonneg fun n _ ↦ hC₁ m n
  refine ⟨compactFourierDecayConstant 5 S * (2 * L₀) * I + 2 * L₀,
    fun m ↦ 2 ^ (2 * m) * compactFourierDecayConstant (m + 2) S * (2 * D₀ m) * I + 2 * D₀ m,
    ?_, ?_, ?_⟩
  · unfold compactFourierDecayConstant
    positivity
  · intro m
    have := hD₀ m
    unfold compactFourierDecayConstant
    positivity
  intro m a ha H' q
  let f (x ξ : Space) : ℂ := F (levelMetricSq (levelScheduleMetric g a x) (H a • ξ), θ a)
  have hf ξ : ContDiff ℝ ∞ (fun y ↦ f y ξ - f y₀ ξ) := by
    apply ContDiff.sub _ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp (hF.comp ((contDiff_levelMetricSq.comp
      ((contDiff_hill_schedule_metric_space hg a).prodMk contDiff_const)).prodMk contDiff_const))
  have hsup ξ : tsupport (fun y ↦ f y ξ - f y₀ ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra hys
    apply hy
    simp only [f, levelScheduleMetric_sq, hext a y hys, hext a y₀ hy₀, sub_self]
  have hL n (hn : n ≤ 10) y ξ : ‖iteratedFDeriv ℝ n (fun x ↦ f x ξ) y‖ ≤ L₀ :=
    ((hJ 0 a ha (θ a)).1 [] rfl (by simp) n hn y (H a • ξ)).trans
      (Finset.single_le_sum (fun k _ ↦ hC₀ 0 k) (Finset.mem_range.mpr (by omega)))
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hρ : 1 ≤ (Real.sqrt (H a))⁻¹ := (one_le_inv₀ (Real.sqrt_pos.mpr hHp)).2
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hH a ha))
  have hpow n (hn : n ≤ 2 * (m + 2)) :
      (Real.sqrt (H a))⁻¹ ^ n ≤ (H a)⁻¹ ^ (m + 2) := by
    refine (pow_le_pow_right₀ hρ hn).trans_eq ?_
    rw [pow_mul, inv_pow, Real.sq_sqrt hHp.le]
  have hD n (hn : n ≤ 2 * (m + 2)) y ξ :
      ‖iteratedFDeriv ℝ n (fun x ↦ f x ξ) y‖ ≤ D₀ m * (H a)⁻¹ ^ (m + 2) := by
    refine ((hJ m a ha (θ a)).2 [] rfl (by simp) n (by omega) y (H a • ξ)).trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (Finset.single_le_sum (fun k _ ↦ hC₁ m k) (Finset.mem_range.mpr (by omega)))
      (hpow n hn) (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _) (hD₀ m)
  have heL ξ : ‖f y₀ ξ‖ ≤ L₀ := by simpa only [norm_iteratedFDeriv_zero] using hL 0 (by decide) y₀ ξ
  have heD ξ : ‖f y₀ ξ‖ ≤ D₀ m * (H a)⁻¹ ^ (m + 2) := by
    simpa only [norm_iteratedFDeriv_zero] using hD 0 (Nat.zero_le _) y₀ ξ
  have hDb : 0 ≤ D₀ m * (H a)⁻¹ ^ (m + 2) :=
    mul_nonneg (hD₀ m) (pow_nonneg (inv_nonneg.mpr hHp.le) _)
  obtain ⟨E, hEm, hE, hEb, hi, hL', hi', hD'⟩ :=
    exists_level_gap_shift_envelope_even_moment (ι := Unit) (f := fun _ ↦ f) (e := fun _ ↦ f y₀)
      hS (mul_nonneg two_pos.le hL₀)
      (mul_nonneg two_pos.le hDb) m
      (fun _ ↦ hf) (fun _ ↦ hsup)
      (fun _ n hn y ξ ↦ norm_slow_sub_const_le n y (hL n hn y ξ) (heL ξ))
      (fun _ n hn y ξ ↦ norm_slow_sub_const_le n y (hD n hn y ξ) (heD ξ))
      (fun _ ξ ↦ (heL ξ).trans (by linarith only [hL₀]))
      (fun _ ξ ↦ (heD ξ).trans (le_mul_of_one_le_left hDb (by norm_num)))
  refine ⟨E, hEm, hE, hEb (), hi, hL', hi', hD'.trans_eq ?_⟩
  dsimp only [I, H']
  ring

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem levelGapPhysicalProfile_one_eq (V : ℝ → ℝ) (P P' : ℝ → Mat)
    (χ : ℝ → ℝ) (g : ST → LevelMetric) (H θ : ℝ → ℝ) (a : ℝ) :
    levelGapPhysicalProfile V P χ 1 g H θ a = levelGapPhysicalProfile V P' χ 1 g H θ a := by
  funext y ξ
  unfold levelGapPhysicalProfile levelGapProfiles
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Changing the certifying matrix does not change the identity-square
block in the statement of the scheduled annular estimate. -/
theorem LevelGapEndpointScheduledAnnularBound.congr_certificate
    {p : ℕ} {aRef h δ r C b R : ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V : ST → ℝ} {V₀ : ℝ → ℝ} {y₀ : Space} {K width : ℕ → ℝ}
    {Dsign : Fin 5 → ℕ → ℕ → ℝ} {Smat Smat' : ℕ → ℝ → Mat}
    (hb : LevelGapEndpointScheduledAnnularBound p aRef h δ r C b B g V V₀ y₀ K width Smat Dsign R) :
    LevelGapEndpointScheduledAnnularBound p aRef h δ r C b B g V V₀ y₀ K width Smat' Dsign R := by
  intro hsep A t hA ht hs hmono w j p₁ p₂ Q H hp₁ hp₂ hQ
  apply hb hsep A t hA ht hs hmono w j p₁ p₂ Q hp₁ hp₂
  intro i a l k u W
  dsimp only [W]
  rw [levelGapPhysicalProfile_one_eq V₀ (Smat i) (Smat' i)
    (levelGapRadialCutoff (κ * K i) (κ * width i))
    (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ) (levelGapFastPhase h δ) a]
  exact hQ i a l k u

/-- Section 9.2, Lemma 9.4: the actual scheduled annular estimate, with the frequency margins
required by the available lower-source row estimate. The signed costs are independent of the
schedule and the test. -/
theorem exists_level_gap_endpoint_scheduled_annular_bound
    {p : ℕ} {aRef h δ r C b c M R : ℝ} {S : Set Space} (hS : IsCompact S)
    {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    {W V : ST → ℝ} {V₀ : ℝ → ℝ} {K width : ℕ → ℝ} {Smat : ℕ → ℝ → Mat}
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (haRef : 0 ≤ aRef)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ≤ Real.exp (-1))
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ C)
    (hK : ∀ j, 2 < K j / C) (hk₀ : 100 * C < K 0)
    (hkg : ∀ j, 10 ^ 5 * C ^ 4 * K j < K (j + 1))
    (hwid : ∀ i, 0 < width i) (hwK : ∀ i, width i ≤ K i / 2)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hV : ContDiff ℝ ∞ V) (hsym : ∀ k l, g l k = g k l)
    (hBout : ∀ k a x, x ∉ S → B k (a, x) = 0)
    (hgout : ∀ a x, x ∉ S → ∀ k l, g k l (a, x) = g₀ k l)
    (hWout : ∀ a x, x ∉ S → W (a, x) = 0)
    (hVeq : ∀ a x, V (a, x) - (sourceScheduleScale h δ a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a) = W (a, x))
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ (∑ k, ∑ l, g k l z * ξ k * ξ l) ∧
      (∑ k, ∑ l, g k l z * ξ k * ξ l) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (hBl : ∀ k, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 (B k))
    (hBh : ∀ k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (hgl : ∀ (j : Fin 3) k l,
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g k l)))
    (hgh : ∀ (j : Fin 3) k l, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g k l)))
    (hgReserve : ∀ (k l : Fin 3) (n : ℕ), ∃ J ≥ (0 : ℝ), ∀ a > aRef, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ g k l (a, y)) x‖ ≤
        J * (sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ^ (n - 2))
    (hWl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 2 W)
    (hWh : GraphAdjointGlobalJets aRef (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    (hV₀ : ContDiff ℝ ∞ V₀) (hV₀p : Function.Periodic V₀ Real.pi)
    (hSmat : ∀ i, ContDiff ℝ ∞ (Smat i)) (hSp : ∀ i, Function.Periodic (Smat i) Real.pi)
    (hSsym : ∀ i θ, (Smat i θ).IsSymm)
    (hpos : ∀ i k, |k - κ * K i| ≤ 2 * (κ * width i) → ∀ θ,
      (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (hsep : ∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) :
    ∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i n, 0 ≤ Dsign k i n) ∧
      LevelGapEndpointScheduledAnnularBound p aRef h δ r C b B g V V₀ y₀ K width Smat Dsign R := by
  let H := sourceScheduleScale h δ
  let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
  let θ := levelGapFastPhase h δ
  let P (i : ℕ) (a : ℝ) := (2 : ℝ) • Smat i a
  let χ i := levelGapRadialCutoff (κ * K i) (κ * width i)
  let l i := κ * K i - κ * width i
  let u i := κ * K i + κ * width i
  have hCp : 0 < C := by linarith only [hC, hM]
  have hKp i : 0 < K i := (mul_pos two_pos hCp).trans ((lt_div_iff₀ hCp).mp (hK i))
  have hsep' := level_gap_endpoint_separation hCp hKp hsep
  have hHw a (ha : aRef < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), (hH a ha).trans (Real.exp_le_one_iff.mpr (by norm_num))⟩
  have hlog a (ha : aRef < a) : 1 ≤ Real.log (H a)⁻¹ := by
    have hb := Real.log_le_log (hHw a ha).1 (hH a ha)
    rw [Real.log_exp] at hb
    rw [Real.log_inv]
    linarith only [hb]
  have hell' a (_ : aRef < a) y ξ : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (a, y)) ξ := by
    rw [levelScheduleMetric_sq]
    exact (hell (a, y) ξ).1
  have hBl' k := (hBl k).of_le (show (3 : WithTop ℕ) ≤ 7 by decide)
  have hgl' (n : ℕ) (hn : (n : WithTop ℕ) ≤ 99) k l :
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) n (g k l) := by
    simpa only [graphAdjointTimeJet, Fin.val_zero, ite_true] using (hgl 0 k l).of_le hn
  have hgh' k l : GraphAdjointGlobalJets aRef (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (g k l) := by
    simpa only [graphAdjointTimeJet, Fin.val_zero, ite_true] using hgh 0 k l
  have hPw i : ContDiff ℝ ∞ (P i) := (hSmat i).const_smul 2
  have hPp i : Function.Periodic (P i) Real.pi := fun a ↦ congrArg ((2 : ℝ) • ·) (hSp i a)
  have hprof i := contDiff_levelGapProfiles_two_smul_endpointRows (mul_pos Real.two_pi_pos (hwid i))
    hV₀ hV₀p (hSmat i) (hSp i) (hpos i)
  have hper i j := periodic_levelGapProfiles (χ := χ i) (hPw i) hV₀p (hPp i) j
  have hwK' i : width i < K i := (hwK i).trans_lt (by linarith only [hKp i])
  have hl i : 0 < l i := sub_pos.mpr (mul_lt_mul_of_pos_left (hwK' i) Real.two_pi_pos)
  have hlu i : l i ≤ u i := by
    dsimp only [l, u]
    linarith only [mul_pos Real.two_pi_pos (hwid i)]
  have hχ i v (hv : v ∉ Icc (l i) (u i)) : χ i v = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs ↦ hv
      (tsupport_levelGapRadialCutoff_subset (mul_pos Real.two_pi_pos (hwid i)) hs)
  have hband i a (ha : aRef < a) y ξ
      (hξ : levelGapAngularRadius (m (a, y)) (H a) ξ ∈ Icc (l i) (u i)) :
      ξ ∈ annularBand (H a) (K i) (C / 2) :=
    level_gap_endpoint_window_mem_annularBand (hHw a ha) hc hM hcM hC (hK i) (hwK i)
      (fun η ↦ by rw [levelScheduleMetric_sq]; exact hell (a, y) η) hξ
  have hprofzero i j v (hv : v ∉ Icc (l i) (u i)) ϑ : levelGapProfiles V₀ (P i) (χ i) j (v, ϑ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχ i v hv) j ϑ
  have hC₂ : 2 ≤ C := by linarith only [hC, hM]
  have hC₁₀ : 10 ≤ C := by linarith only [hC, hM]
  have hexistsV : ∃ M, ∀ a, |V₀ a| ≤ M := by
    obtain ⟨Mv, hMv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).bddAbove_image
      hV₀.continuous.abs.continuousOn
    refine ⟨Mv, fun a ↦ ?_⟩
    let v := toIcoMod Real.pi_pos 0 a
    have he : V₀ a = V₀ v := by
      rw [← toIcoMod_add_toIcoDiv_zsmul Real.pi_pos 0 a]
      exact (hV₀p.zsmul (toIcoDiv Real.pi_pos 0 a)) v
    rw [he]
    exact hMv (mem_image_of_mem _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos a)))
  obtain ⟨Mv, hMv⟩ := hexistsV
  obtain ⟨Lg, Dg, hLg, hDg, hgMom⟩ := exists_level_gap_endpoint_generator_moments hS hy₀ hgout
    (hgl' 7 (by decide)) hgh' hHw hMv
  choose Dw hDw hwCost using fun i ↦ exists_level_gap_endpoint_weight_row_cost hS hy₀ hBout hgout
    hB hg hBl' hBh hgl hgh hh hh₁.le hδ.le hHw hc hell' i hC₂ hK hsep' (hl i) (hlu i)
    (hprof i 0) (hper i 0) (hχ i) (hband i)
  choose Dt hDt htCost using fun i ↦ exists_level_gap_endpoint_transport_row_cost hS hy₀ hBout hgout
    hB hg hBl hBh hgl hgh hh hh₁.le hδ.le hHw hc hell' i hC₂ hK hsep' (hl i) (hlu i)
    (hprof i 0) (hper i 0) (hχ i) (hband i)
  choose Do hDo hoCost using fun i ↦ exists_level_gap_endpoint_ordered_row_cost_of_generator_moments
    hS hy₀ hBout hgout hB hg hBl' hBh hgl hgh hh hh₁.le hδ.le hHw hc hell' i hC₂ hK hsep'
    (hl i) (hlu i) (hprof i) (hper i) (hχ i) (hband i) hLg hDg hgMom
  choose Ls Es hLs hEs hs₁ hs₂ hs₃ hs₄ hs₅ using fun i ↦ exists_level_gap_endpoint_slow_entry_jets
    hS.isClosed hg hy₀ hgout hgl hgh hHw hc hell' (hPw i) (hPp i) (hl i)
    (contDiff_levelGapRadialCutoff _ _) (hχ i)
  have hsCost i := exists_level_gap_endpoint_slow_row_cost_of_jets hS y₀ hBout hB hg hBl' hBh hh hh₁.le
    hδ.le hHw i hC₂ hK hsep' (hχ i) (hband i) (hLs i) (hs₁ i) (hs₂ i) (hs₃ i) (hs₄ i) (hs₅ i)
  choose Ds hDs hsCost using hsCost
  let idx n := 2 * (n + 3) + 4
  choose L D hL hD henv using fun (i : ℕ) (k l : Fin 2) ↦
    exists_scheduled_physical_hill_amplitude_even_moments hh hc (hl i) 0 (hprof i 0) (hper i 0)
      (hprofzero i 0) hS hy₀ hg hgout hell' (fun a ha ↦ (hHw a ha).2) hgl hgh k l
  -- Lower costs can be chosen separately at each level; their first index
  -- is then specialized to the same level.
  choose Du hDu huCost using fun i ↦ exists_level_gap_endpoint_lower_row_cost hS hB hg hV hBout
    hgout hWout hVeq hBl' hBh (hgl' 4 (by decide)) hgReserve hWl hWh hHw hh hh₁.le hδ.le hC₁₀ hKp
    (L₀ := ∑ e : Fin 2 × Fin 2, L i e.1 e.2)
    (D₀ := fun N ↦ ∑ e : Fin 2 × Fin 2, D i e.1 e.2 (idx N))
    (Finset.sum_nonneg fun e _ ↦ hL i e.1 e.2)
    (fun N ↦ Finset.sum_nonneg fun e _ ↦ hD i e.1 e.2 (idx N))
  let Cost (k : Fin 5) (i N : ℕ) := (![Do i N, Dt i N, Ds i N, Du i i N, Dw i N] : Fin 5 → ℝ) k
  have hCost k i N : 0 ≤ Cost k i N := by
    fin_cases k
    · exact hDo i N
    · exact hDt i N
    · exact hDs i N
    · exact hDu i i N
    · exact hDw i N
  refine ⟨Cost, hCost, ?_⟩
  intro _ A t hA ht hs hmono w j p₁ p₂ Q H' hp₁ hp₂ hQ N F q density μ z sq i hij
  have hA₀ k : 0 < A k := (by norm_num : (0 : ℝ) < 4).trans (hA k)
  obtain ⟨Q₀, Qf, Qs, Qr, Qc, ⟨hQ₀, hQc, hQr, hQf, hQs, _⟩, hrow⟩ :=
    exists_endpoint_gap_blocks_annular_square_le_of_row_costs (P := P i) hS hy₀ i j hij hh hh₁ hδ hc hB hg
      hV hsym hBout hgout (fun z ξ ↦ (hell z ξ).1) (hwid i) (hwK' i) hV₀ hV₀p (hSmat i) (hSp i)
      (hSsym i) (hpos i) rfl
  obtain ⟨b', g₁, d, u', _, _, hg₁sym, hg₁, hd₁, hd₂, hu₁, hu₂, _, _, _, v0, BQz, ps,
    hv0, hBQz, _, hps, hi⟩ := hrow A t r C b aRef R 0 haRef hs hmono hA₀ ht w p₁ p₂ hp₁ hp₂ Cost hCost
  have hblocks a : levelGapWeylBlock (Qc a) = levelGapWeylBlock (Q i a) := by
    let Wa := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ (P i) (χ i) 1 m H θ a) y₀
    have hr : ∀ k l (v : L²), Q i a k l v =ᵐ[volume] weylFourierOp Wa.measure
        (fun x ξ ↦ Wa.amplitude x ξ k l) v := by
      dsimp only [Wa]
      rw [levelGapPhysicalProfile_one_eq V₀ (P i) (Smat i) (χ i) m H θ a]
      exact hQ i a
    exact levelGapWeylBlock_eq_of_ae_rows (hQc a) hr
  have hout := hi (by
    intro a ha _ k
    have ha₀ := haRef.trans ha.le
    have hlga := hlog a ha
    let kern := levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)
    have hargs₁ y := hp₁ a y
    have hargs₂ y := hp₂ a y
    have hw := w.property.1
    have hwc := w.property.2.1
    fin_cases k
    · let Q3 : Fin 3 → Blocks := ![Q₀ a, Qc a, Qr a]
      have hQ3 (j : Fin 3) (k l : Fin 2) (v : L²) : Q3 j k l v =ᵐ[volume] weylFourierOp Σ
          (levelGapPhysicalAmplitude V₀ (P i) (χ i) j m H θ y₀ k l a) v := by
        fin_cases j
        · exact hQ₀ a k l v
        · exact hQc a k l v
        · exact hQr a k l v
      exact hoCost i ht (fun k ↦ (hA₀ k).le) hs a ha ha₀ hlga kern b hV hw hwc p₁ p₂ hargs₁ hargs₂
        (g₁ a) (hg₁sym a) (hg₁ a) Q3 (v0 a) (fun j ↦ ps j a) hQ3 (hv0 a) (hps a)
    · exact htCost i ht (fun k ↦ (hA₀ k).le) hs a ha ha₀ hlga kern b hV hw hwc p₁ p₂ hargs₁ hargs₂
        (Q₀ a) (d a) (BQz a) (hQ₀ a) (hd₁ a) (hd₂ a) (hBQz a)
    · exact hsCost i ht (fun k ↦ (hA₀ k).le) hs a ha ha₀ hlga kern b hV hw hwc p₁ p₂ hargs₁ hargs₂
        (Qs a) (hQs a)
    · let qA k l := levelGapPhysicalAmplitude V₀ (P i) (χ i) 0 m H θ y₀ k l a
      have hqm k l : Measurable (Function.uncurry (qA k l)) :=
        measurable_physical_hill_profile_amplitude (hl i) 0 (hprof i 0) (hprofzero i 0)
          hg a H θ y₀ k l
      let n := N a
      choose E hEm hE hEb hEi hEL hEmi hED using fun k l ↦ henv i k l (idx n) a ha
      have hfSym y ξ : (levelGapPhysicalProfile V₀ (P i) (χ i) 0 m H θ a y ξ).IsSymm :=
        ((hSsym i (θ a)).smul 2).smul ((χ i (levelGapAngularRadius (m (a, y)) (H a) ξ)) ^ 2)
      have hself := levelGapWeylBlock_inner_eq_of_symmetric_profile
        (levelGapPhysicalProfile V₀ (P i) (χ i) 0 m H θ a) y₀ hfSym (Q₀ a) E
        (hQ₀ a) hEm hE hEi hqm hEb
      have hRep k l y : (g k l (a, y) : ℂ) = (g₀ k l : ℂ) + g₁ a k l y := by
        simpa only [hgout a y₀ hy₀ k l] using hg₁ a k l y
      have hres := huCost i ht (fun k ↦ (hA₀ k).le) hs hk₀ hkg a ha ha₀ hlga i kern
        hw hwc p₁ p₂ hargs₁ hargs₂ (g₁ a) hRep (u' a)
      refine hres ?_ ?_ qA E (Q₀ a) hqm hEm hEb hEi (hQ₀ a) hself ?_ ?_ ?_ ?_
      · have he (y : Space) : levelPhysicalCoordinates (scalarSliceMap a y) = (a, y) := rfl
        simpa only [hVeq, he, show ∀ y : Space, (scalarSliceMap a y).1 = a from fun _ ↦ rfl] using hu₁ a
      · have he (y : Space) : levelPhysicalCoordinates (scalarSliceMap a y) = (a, y) := rfl
        simpa only [hVeq, he, show ∀ y : Space, (scalarSliceMap a y).1 = a from fun _ ↦ rfl] using hu₂ a
      · intro k l x ξ hq
        exact level_gap_endpoint_amplitude_mem_annularBand (hHw a ha) hc hM hcM hC (hK i)
          (hwid i) (hwK i) (fun y η ↦ by rw [levelScheduleMetric_sq]; exact hell (a, y) η) hq
      · intro k l
        exact (hEL k l).trans (Finset.single_le_sum (fun e _ ↦ hL i e.1 e.2) (Finset.mem_univ (k, l)))
      · intro k l
        simpa only [show 2 * idx n = 4 * (n + 3) + 8 by dsimp only [idx]; omega] using hEmi k l
      · intro k l
        have hp : (H a)⁻¹ ^ (idx n + 2) = H a ^ (-((↑(4 * (n + 3) + 8 : ℕ) : ℝ) + 4) / 2) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hHw a ha).1.le]
          congr 1
          push_cast [idx]
          ring
        have hm := (hED k l).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun e : Fin 2 × Fin 2 ↦ D i e.1 e.2 (idx n))
            (fun e _ ↦ hD i e.1 e.2 (idx n)) (Finset.mem_univ (k, l)))
          (pow_nonneg (inv_nonneg.mpr (hHw a ha).1.le) _))
        rw [hp] at hm
        simpa only [show 2 * idx n = 4 * (n + 3) + 8 by dsimp only [idx]; omega] using hm
    · exact hwCost i ht (fun k ↦ (hA₀ k).le) ((by norm_num : (1 : ℝ) ≤ 4).trans (hA i).le)
        hs a ha ha₀ hlga kern b hV hw hwc p₁ p₂ hargs₁ hargs₂ (Q₀ a) (hQ₀ a))
  simpa only [sq, hblocks] using hout

/-- Symmetrization does not change a positive definite Hill energy
certificate. The identity-square row is independent of the matrix used
in the certification, so this normalization does not change that block. -/
theorem level_gap_symmetrize_certificate {S : ℝ → Mat} {V : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) {k θ : ℝ}
    (hpos : (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    (annularEnergyMatrix ((fun t ↦ (1 / 2 : ℝ) • (S t + (S t)ᵀ)) ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef := by
  let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let A := annularHillGenerator k (V θ)
  let E := annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)
  have hSt : ContDiff ℝ ∞ (fun t ↦ (S t)ᵀ) := T.contDiff.comp hS
  have hd : deriv (fun t ↦ (S t)ᵀ) θ = (deriv S θ)ᵀ :=
    (T.hasFDerivAt.comp_hasDerivAt θ (hS.differentiable (by simp) θ).hasDerivAt).deriv
  have hE : E = deriv S θ + Aᵀ * S θ + S θ * A - 1 :=
    annularEnergyMatrix_levelGap_eq_endpointRows hS k θ
  have hEt : Eᵀ = (deriv S θ)ᵀ + Aᵀ * (S θ)ᵀ + (S θ)ᵀ * A - 1 := by
    rw [hE, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
    abel
  have hS' := (hS.add hSt).const_smul (1 / 2 : ℝ)
  have hd' : deriv (fun t ↦ (1 / 2 : ℝ) • (S t + (S t)ᵀ)) θ =
      (1 / 2 : ℝ) • (deriv S θ + deriv (fun t ↦ (S t)ᵀ) θ) :=
    (((hS.differentiable (by simp) θ).hasDerivAt.add
      (hSt.differentiable (by simp) θ).hasDerivAt).const_smul (1 / 2 : ℝ)).deriv
  rw [annularEnergyMatrix_levelGap_eq_endpointRows hS', hd', hd,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add]
  change ( (1 / 2 : ℝ) • (deriv S θ + (deriv S θ)ᵀ + Aᵀ * (S θ + (S θ)ᵀ) +
    (S θ + (S θ)ᵀ) * A) - 1).PosDef
  have heq : (1 / 2 : ℝ) • (deriv S θ + (deriv S θ)ᵀ + Aᵀ * (S θ + (S θ)ᵀ) +
      (S θ + (S θ)ᵀ) * A) - 1 = (1 / 2 : ℝ) • (E + Eᵀ) := by
    rw [hEt, hE, Matrix.mul_add, Matrix.add_mul]
    module
  rw [heq, show Eᵀ = E from hpos.1.isSymm, ← two_smul ℝ E, smul_smul]
  norm_num
  exact hpos

section Realized

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Proof of Lemma 9.4: the realized plateau coefficients supply all jet inputs of the signed
annular estimate. Only the frequency margins and the frozen Hill certificate are needed in addition
to realized ellipticity. -/
theorem exists_graph_join_realized_endpoint_scheduled_annular_bound
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hp : Odd p) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1))
    {Mg : ℝ} (hMg : 1 ≤ Mg) {y₀ : Space} (hy₀ : y₀ ∉ tsupport (graphSourceCutoff hr₀ hr₀r)) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∀ (rKernel Rcoeff C : ℝ) (K width : ℕ → ℝ) (Smat : ℕ → ℝ → Mat),
    100 * Mg ≤ C → (∀ i, 2 < K i / C) → 100 * C < K 0 →
    (∀ i, 10 ^ 5 * C ^ 4 * K i < K (i + 1)) →
    (∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) →
    (∀ i, 0 < width i) → (∀ i, width i ≤ K i / 2) →
    (∀ i, ContDiff ℝ ∞ (Smat i)) → (∀ i, Function.Periodic (Smat i) Real.pi) →
    (∀ i θ, (Smat i θ).IsSymm) →
    (∀ i k, |k - κ * K i| ≤ 2 * (κ * width i) → ∀ θ,
      (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) →
    ∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i n, 0 ≤ Dsign k i n) ∧
      LevelGapEndpointScheduledAnnularBound p t₀ h δ rKernel C b B g V V₀ y₀ K width Smat Dsign Rcoeff := by
  intro ψ B g W V₀ V b hup hlow rKernel Rcoeff C K width Smat hC hK hk₀ hkg hsep hwid hwK hSmat hSp hSsym hpos
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul (hData.1.pow _)
  have hV₀p : Function.Periodic V₀ Real.pi := by
    have heven : Even (p - 1) := by
      obtain ⟨m, hm⟩ := hp
      exact ⟨m, by rw [hm, Nat.add_sub_cancel, two_mul]⟩
    intro θ
    dsimp only [V₀]
    rw [hData.2.2.2.2.2.2.2.1 θ, heven.neg_pow]
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh.1 (Real.exp_pos _)
  have hHr (a : ℝ) (ha : 0 ≤ a) : H a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha))).trans hh₁
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hHtail (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨hHp a, (hHr a (ht₀.trans ha.le)).trans hexp.le⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hB, hg, _, _, _, _, _⟩ :=
    exists_graph_join_plateau_gap_metric_jets hData hδ.le hη hr₀ hr₀r hw hε hh 0
  have hMg₀ : 0 < Mg := zero_lt_one.trans_le hMg
  let c := (Mg ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hMg₀ 2)
  have hcM : 1 ≤ Mg * Real.sqrt c := by
    rw [Real.sqrt_inv, Real.sqrt_sq hMg₀.le, mul_inv_cancel₀ hMg₀.ne']
  have hell (z : ST) (ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j z * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j z * ξ i * ξ j) ≤ Mg ^ 2 * ‖ξ‖ ^ 2 :=
    ⟨(inv_mul_le_iff₀ (pow_pos hMg₀ 2)).mpr (hlow z ξ), hup z ξ⟩
  let S := tsupport (graphSourceCutoff hr₀ hr₀r)
  have hS := (graph_source_cutoff_spec hr₀ hr₀r).2.1.isCompact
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
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hHp a) (hHtail a ha).2 (by norm_num)
  have hWh : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W := by
    refine ⟨fun a _ ↦ hW.comp (contDiff_const.prodMk contDiff_id), JW, hJW, fun k _ a ha x ↦ ?_⟩
    have hb := hWb k a x (ht₀.trans ha.le)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) (Nat.sub_le _ _)) (hJW k))
  obtain ⟨hBl', hgl', hBh', hgh'⟩ := level_gap_endpoint_realized_joint_budgets hData
    hδ.le hη hr₀ hr₀r hw hε hh
  have hBl i : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 7 (B i) := by
    simpa only [graphAdjointTimeJet, ite_true] using
      (level_gap_endpoint_time_jet_budgets (N := 7) (j := 0) (reserve := 0) (hB i)
        (fun _ _ ↦ le_rfl) le_rfl (fun k hk ↦ by
          obtain ⟨D, hD, hb⟩ := hBl' i (k + 0)
          refine ⟨D, hD, fun a _ x ↦ ?_⟩
          rw [one_pow, mul_one]
          exact hb (a, x) (by have hk' : k ≤ 7 := WithTop.coe_le_coe.mp hk; omega)))
  have hBh i : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (B i) := by
    simpa only [graphAdjointTimeJet, ite_true] using
      (level_gap_endpoint_time_jet_budgets (N := ⊤) (j := 0) (reserve := 2) (hB i) hρ (by decide)
        (fun k _ ↦ by
          obtain ⟨D, hD, hb⟩ := hBh' i (k + 0)
          exact ⟨D, hD, fun a ha x ↦ by
            simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hb a (ht₀.trans ha.le) x⟩))
  have hgl (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)) := by
    have hj : (j : ℕ) ≤ 2 := by omega
    apply level_gap_endpoint_time_jet_budgets (hg i k) (fun _ _ ↦ le_rfl) hj
    intro l hl
    obtain ⟨D, hD, hb⟩ := hgl' i k (l + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    rw [one_pow, mul_one]
    exact hb (a, x) (by have hl' : l ≤ 99 := WithTop.coe_le_coe.mp hl; omega)
  have hgh (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (g i k)) := by
    have hj : (j : ℕ) ≤ 2 := by omega
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hg i k) hρ hj
    intro l _
    obtain ⟨D, hD, hb⟩ := hgh' i k (l + j)
    exact ⟨D, hD, fun a ha x ↦ by
      simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hb a (ht₀.trans ha.le) x⟩
  have hgReserve i j k : ∃ J ≥ (0 : ℝ), ∀ a > t₀, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y ↦ g i j (a, y)) x‖ ≤ J * (H a ^ (-(1 / 2) : ℝ)) ^ (k - 2) := by
    obtain ⟨D, hD, hb⟩ := hgh' i j k
    refine ⟨D, hD, fun a ha x ↦ (norm_iteratedFDeriv_graph_spatial_slice_le (hg i j) a x k).trans ?_⟩
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hb a (ht₀.trans ha.le) x
  have hV' : V = fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z :=
    graphJoinPhysicalPotential_eq_levelGap h δ W V₀
  have hV : ContDiff ℝ ∞ V := by
    rw [hV']
    have hsH : ContDiff ℝ ∞ H := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
    exact ((((hsH.inv (fun a ↦ (hHp a).ne')).pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh.1 hδ))).comp contDiff_fst).add hW
  exact exists_level_gap_endpoint_scheduled_annular_bound hS hy₀ hh.1 (hh₁.trans_lt hexp) hδ ht₀
    (fun a ha ↦ hHr a (ht₀.trans ha.le)) hc hMg hcM hC hK hk₀ hkg hwid hwK hB hg hV
    (fun k l ↦ funext (graph_global_matrix_symm hr₀ hr₀r ψ l k)) hBo hgo hWo
    (fun a x ↦ by rw [hV']; ring) hell hBl hBh hgl hgh hgReserve (hWl.of_le (by decide)) hWh
    hV₀ hV₀p hSmat hSp hSsym hpos hsep

/-- Proof of Lemma 9.4: the realized elliptic plateau reduction, with the annular estimate required
only on endpoint schedules. -/
theorem exists_graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1))
    {Mg : ℝ} (hMg : 1 ≤ Mg) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∃ y₀ : Space, y₀ ∉ tsupport (graphSourceCutoff hr₀ hr₀r) ∧
    ∀ (rKernel Rcoeff C cGap εwidth : ℝ) (n K width : ℕ → ℝ) (Smat : ℕ → ℝ → Mat),
      0 < rKernel → 100 * Mg ≤ C → (∀ i, 2 < K i / C) →
      (∀ i, 0 < width i ∧ width i < K i) →
      (∀ i j, i < j → 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) →
      (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointScheduledAnnularBound p t₀ h δ rKernel C b B g V V₀ y₀ K width Smat Dsign Rcoeff) →
      GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel C cGap εwidth n K width := by
  intro ψ B g W V₀ V b hup hlow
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
  obtain ⟨_, _, J₀, M₂, J, _, _, hJ₀, hM₂, hJ, hBs, hgs, _,
      hB, hg, hBj, hBt, hgj, htime, hjets⟩ :=
    exists_graph_join_plateau_gap_metric_jets hData hδ.le hη hr₀ hr₀r hw hε hh 0
  have hMg₀ : 0 < Mg := zero_lt_one.trans_le hMg
  let c := (Mg ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hMg₀ 2)
  have hcM : 1 ≤ Mg * Real.sqrt c := by
    rw [Real.sqrt_inv, Real.sqrt_sq hMg₀.le, mul_inv_cancel₀ hMg₀.ne']
  have hell (a : ℝ) (x ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ≤ Mg ^ 2 * ‖ξ‖ ^ 2 :=
    ⟨(inv_mul_le_iff₀ (pow_pos hMg₀ 2)).mpr (hlow (a, x) ξ), hup (a, x) ξ⟩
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
    exact ⟨D, hD, fun a ha x ↦ by
      simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hb a (ht₀.trans ha.le) x⟩
  have hgh (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (g i k)) := by
    have hj : (j : ℕ) ≤ 2 := by omega
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hg i k) hρ hj
    intro l _
    obtain ⟨D, hD, hb⟩ := hgh' i k (l + j)
    exact ⟨D, hD, fun a ha x ↦ by
      simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hb a (ht₀.trans ha.le) x⟩
  obtain ⟨Ld, Lf, Ud, Uf, hLd, hLf, hUd, hcoef⟩ := exists_level_gap_endpoint_coefficient_moments
    (b := b) hS g₀ hHtail hBo hgo hWo hB hg
    (fun i k ↦ by obtain ⟨D, hD, hd⟩ := hBh' i k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (fun i j k ↦ by obtain ⟨D, hD, hd⟩ := hgh' i j k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (hWl.of_le (by decide)) (by simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hWh)
    (fun j hj i ↦ (hBl j hj i).of_le (by decide))
    (fun i j ↦ by
      simpa only [graphAdjointTimeJet, Fin.val_zero, ite_true] using (hgl 0 i j).of_le
        (show (9 : WithTop ℕ) ≤ 99 by decide))
  refine ⟨y₀, hy₀, fun rKernel Rcoeff C cGap εwidth n K width Smat hrK hC hK hwide hsep hann ↦ ?_⟩
  have hKp i : 0 < K i := by
    have hC' : 0 < C := by linarith only [hC, hMg]
    exact (mul_pos two_pos hC').trans ((lt_div_iff₀ hC').mp (hK i))
  obtain ⟨he, hlo, hhi⟩ := level_gap_endpoint_principal_rows_of_time_jets (b := b) (K := K) (width := width)
    hS.isClosed hy₀ hh.1 hc hKp (fun i ↦ (hwide i).1) (fun a ha ↦ (hHtail a ha).2) hB hg
    hBo hgo hWo (fun a _ x ξ ↦ by rw [levelScheduleMetric_sq]; simpa only [mul_assoc] using (hell a x ξ).1)
    hBl hgl hWl hBh hgh hWh
  apply graphJoinPlateauGapClause_of_endpoint_scheduled_annular_and_symbol_moments
    (aRef := t₀) (loss := 0) (J₀ := J₀') (M₀ := fun _ ↦ M₀) (J := J)
    hS hy₀ hh.1 hh' hδ hrK hc ht₀ le_rfl hMg hcM hC hK (fun i ↦ (hwide i).1) (fun i ↦ (hwide i).2)
    hsep hB hg hW hV₀ hBo hgo hWo hell hBj hBt hgj (hWl.of_le (by decide))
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

/-- Section 9.2, Lemma 9.4, final wiring at the enlarged plateau. The first implication replaces the
unrestricted annular input by its restriction to endpoint schedules. The second supplies that input
on the stronger frequency margins of the selected reconstruction. -/
theorem graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hε : 0 < ε)
    (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1)) {Mg : ℝ} (hMg : 1 ≤ Mg) :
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
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∃ y₀ : Space, y₀ ∉ tsupport (graphSourceCutoff hq hqr) ∧
    ∀ (n wGap : ℕ → ℝ) (Smat : ℕ → ℝ → Mat)
      (cGap strip : ℝ), 0 < cGap → (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
      (∀ i, ContDiff ℝ ∞ (Smat i) ∧ Function.Periodic (Smat i) Real.pi ∧
        ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
          (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) →
      ∀ (Cb : ℝ) (σ : ℕ → ℕ) (εwidth : ℝ), 100 * Mg ≤ Cb →
      let K := fun i ↦ n (σ i) / κ
      let width := fun i ↦ wGap (σ i) / κ
      (∀ i, 2 < K i / Cb) →
      (∀ i j, i < j → 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      let Annular := ∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointScheduledAnnularBound p t₀ h δ rKernel Cb b B g V V₀ y₀ K width
          (Smat ∘ σ) Dsign Rcoeff
      (Annular → GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel Cb cGap εwidth
        (n ∘ σ) K width) ∧
      (Odd p → 100 * Cb < K 0 → (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) → Annular) := by
  intro q hq hqr ψ B g W V₀ V b Rcoeff rKernel hup hlow
  have hfast : (P ∘ acousticFastPhase h δ) = fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)) :=
    funext fun s ↦ congrArg P (acoustic_fast_phase_eq_inv_scale hδ.ne' s)
  have he : graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hq hqr p rate eG eW
      R base corr P wave h δ = W := by
    unfold graphJoinRealizedTrialPotential
    rw [hfast]
  obtain ⟨y₀, hy₀, hred⟩ := exists_graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic
    hData hδ hη hq hqr (by norm_num) hε hh hh₁ hMg hup hlow
  rw [he] at hred
  refine ⟨y₀, hy₀, ?_⟩
  intro n wGap Smat cGap strip hcGap hwidth hcert Cb σ εwidth hC K width hK hsep Annular
  have hCp : 0 < Cb := by linarith only [hC, hMg]
  have hKp i : 0 < K i := (mul_pos two_pos hCp).trans ((lt_div_iff₀ hCp).mp (hK i))
  have hwide i : 0 < width i ∧ 2 * width i < K i := by
    have hn : 0 < n (σ i) := by simpa only [zero_mul] using (lt_div_iff₀ Real.two_pi_pos).mp (hKp i)
    have hw := (mul_pos hcGap (Real.exp_pos _)).trans_le (hwidth (σ i))
    have hlt := level_gap_endpoint_width_lt_center hData.2.2.1 hData.2.2.2.2.1
      hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.2.1 hn
      (hcert (σ i)).1 (hcert (σ i)).2.1 (hcert (σ i)).2.2
    exact ⟨div_pos hw Real.two_pi_pos, by
      simpa only [K, width, mul_div_assoc] using div_lt_div_of_pos_right hlt Real.two_pi_pos⟩
  constructor
  · exact hred rKernel Rcoeff Cb cGap εwidth (n ∘ σ) K width (Smat ∘ σ)
      (by dsimp only [rKernel]; linarith only [hr]) hC hK
      (fun i ↦ ⟨(hwide i).1, by linarith only [(hwide i).1, (hwide i).2]⟩) hsep
  intro hp hk₀ hkg
  have hp₁ : (1 : ℝ) ≤ p := by
    obtain ⟨k, hk⟩ := hp
    exact_mod_cast (show 1 ≤ p by omega)
  have hkg' i : 10 ^ 5 * Cb ^ 4 * K i < K (i + 1) := calc
    _ = 10 ^ 5 * 1 * Cb ^ 4 * K i := by rw [mul_one]
    _ ≤ 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp₁ (by norm_num)) (pow_nonneg hCp.le _)) (hKp i).le
    _ < _ := hkg i
  let S i θ := (1 / 2 : ℝ) • (Smat (σ i) θ + (Smat (σ i) θ)ᵀ)
  have hS i : ContDiff ℝ ∞ (S i) := by
    let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hT : ContDiff ℝ ∞ (fun θ ↦ (Smat (σ i) θ)ᵀ) := T.contDiff.comp (hcert (σ i)).1
    exact ((hcert (σ i)).1.add hT).const_smul (1 / 2 : ℝ)
  have hSp i : Function.Periodic (S i) Real.pi := fun θ ↦ by
    dsimp only [S]
    rw [(hcert (σ i)).2.1 θ]
  have hSs i θ : (S i θ).IsSymm := by
    change (S i θ)ᵀ = S i θ
    simp only [S, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hpos i k (hk : |k - κ * K i| ≤ 2 * (κ * width i)) θ :
      (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef := by
    have hcenter : κ * K i = n (σ i) := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    have hrad : κ * width i = wGap (σ i) := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    rw [hcenter, hrad] at hk
    exact level_gap_symmetrize_certificate (hcert (σ i)).1 ((hcert (σ i)).2.2 k hk θ)
  have hb := exists_graph_join_realized_endpoint_scheduled_annular_bound
    hData hp hδ hη hq hqr (by norm_num) hε hh hh₁ hMg hy₀ hup hlow rKernel Rcoeff Cb K width S
    hC hK hk₀ hkg' hsep (fun i ↦ (hwide i).1) (fun i ↦ by linarith only [(hwide i).2]) hS hSp hSs hpos
  rw [he] at hb
  obtain ⟨Dsign, hDsign, hAnnular⟩ := hb
  exact ⟨Dsign, hDsign, hAnnular.congr_certificate⟩

end Realized

end NLW

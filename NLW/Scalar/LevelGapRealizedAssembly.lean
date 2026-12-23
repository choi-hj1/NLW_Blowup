module

public import NLW.Scalar.LevelGapPrincipalMoments
public import NLW.Scalar.LevelGapCombinedReconstruction
public import NLW.Scalar.LevelGapRealizedBudgets
public import NLW.Scalar.LevelGapRealizedMetricBudgets

import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUniformMetric

import all NLW.Scalar.LevelGapDisplacementEstimate
import all NLW.Scalar.LevelGapRealizedRows
import all NLW.Scalar.LevelGapUniformSymbol
import NLW.Scalar.LevelGapDriftSlowBound

import all NLW.Scalar.LevelGapPrincipalMoments
import NLW.Scalar.LevelLowerTimeJetEnvelopes
import Mathlib.Tactic.Positivity

/-! # Common jet budgets for the level gap in Lemma 9.4 -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "Σ" => (volume + Measure.dirac (0 : Space))

private theorem exists_common_principal_slice_envelope
    {ι I : Type*} {H : ι → ℝ} (hH : ∀ a, H a ∈ Ioc (0 : ℝ) 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space)
    (F : ι → I → Space → Space → ℂ)
    (hs : ∀ a i ξ, ContDiff ℝ ∞ (fun x ↦ F a i x ξ))
    (hc : ∀ a i ξ, tsupport (fun x ↦ F a i x ξ - F a i x₀ ξ) ⊆ S)
    (m : ℕ) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hlo : ∀ a i (n : ℕ), n ≤ 10 → ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ L)
    (hhi : ∀ a i (n : ℕ), n ≤ 2 * (m + 5) → ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ D / Real.sqrt (H a) ^ (n + 1)) :
    ∃ B T : ℝ, 0 ≤ B ∧ 0 ≤ T ∧ ∀ a,
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ i z ξ, ‖levelGapShiftAmplitude (F a i) (F a i x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ B ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ T * (H a)⁻¹ ^ (m + 6) := by
  let J := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hJ : 0 ≤ J := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 S * (2 * L) * J + 2 * L
  let C₁ := 2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * (2 * D) * J + 2 * D
  have hC₀ : 0 ≤ C₀ := by unfold C₀ compactFourierDecayConstant; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁ compactFourierDecayConstant; positivity
  refine ⟨C₀, C₁, hC₀, hC₁, fun a ↦ ?_⟩
  obtain ⟨hml, he₀⟩ := principal_anchored_jet_le (F a) x₀ 10 hL (hlo a)
  let E := D * (H a)⁻¹ ^ (m + 6)
  have hinv : 0 ≤ (H a)⁻¹ := inv_nonneg.mpr (hH a).1.le
  have hE : 0 ≤ E := mul_nonneg hD (pow_nonneg hinv _)
  have hb (i : I) (n : ℕ) (hn : n ≤ 2 * (m + 5)) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ E :=
    (hhi a i n hn x ξ).trans
      (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (principal_sqrt_pow_le (hH a) hn) hD)
  obtain ⟨hmh, he₁⟩ := principal_anchored_jet_le (F a) x₀ (2 * (m + 5)) hE hb
  have hE' : 2 * E = (2 * D * (H a)⁻¹) * (H a)⁻¹ ^ (m + 5) := by
    unfold E
    rw [show m + 6 = (m + 5) + 1 by omega, pow_succ]
    ac_rfl
  rw [hE'] at hmh he₁
  obtain ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT⟩ := exists_level_gap_shift_envelope_low_high
    (f := F a) (e := fun i ↦ F a i x₀) hS (hH a).1 (mul_nonneg two_pos.le hL)
    (mul_nonneg (mul_nonneg two_pos.le hD) hinv) m
    (fun i ξ ↦ (hs a i ξ).sub contDiff_const) (hc a) hml hmh he₀ he₁
  refine ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT.trans_eq ?_⟩
  change ((2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * (2 * D * (H a)⁻¹)) * J +
       2 * D * (H a)⁻¹) * (H a)⁻¹ ^ (m + 5) = C₁ * (H a)⁻¹ ^ (m + 6)
  rw [show (H a)⁻¹ ^ (m + 6) = (H a)⁻¹ ^ (m + 5) * (H a)⁻¹ by
    rw [show m + 6 = (m + 5) + 1 by omega]; exact pow_succ _ _]
  dsimp only [C₁]
  generalize (H a)⁻¹ = X
  generalize X ^ (m + 5) = Y
  ring

/-- Section 9.2, Lemma 9.4: the principal-row envelopes are uniform over an arbitrary family of
slices, in particular one indexed by reference scale and time. The high budget uses only the finite
stretched reserve. -/
theorem exists_common_principal_shift_envelope
    {ι : Type*} {H : ι → ℝ} (hH : ∀ a, H a ∈ Ioc (0 : ℝ) 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space)
    (f : ι → Space × Space → ℂ)
    (hext : ∀ a (x ξ : Space), x ∉ S → f a (x, ξ) = f a (x₀, ξ))
    (m : ℕ)
    (hlo : PrincipalJetBound (fun _ ↦ univ) 11 f)
    (hhi : PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun a p ↦ (Real.sqrt (H a) : ℂ) * f a (levelJetStretch (Real.sqrt (H a)) p))) :
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ a,
      let q := fun (x ξ : Space) ↦ f a (x, H a • ξ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H a * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ T * (H a)⁻¹ ^ (m + 6) := by
  have he (p : Space × Space) : levelJetStretch 1 p = p :=
    Prod.ext (one_smul ℝ p.1) rfl
  have hl : PrincipalJetBound (fun _ ↦ univ) (10 + 1)
      (fun a p ↦ (1 : ℂ) * f a (levelJetStretch 1 p)) := by
    simpa only [he, one_mul] using hlo
  obtain ⟨L, hL, hlo'⟩ := principalJetBound_to_covector_slices (fun _ ↦ one_pos) hl
  obtain ⟨D, hD, hhi'⟩ := principalJetBound_to_covector_slices
    (fun a ↦ Real.sqrt_pos.mpr (hH a).1) hhi
  let I := Unit ⊕ {v : Space | ‖v‖ ≤ 1}
  let F (a : ι) (i : I) (x ξ : Space) := i.elim (fun _ ↦ f a (x, ξ))
    (fun (v : {v : Space // ‖v‖ ≤ 1}) ↦ fderiv ℝ (f a) (x, ξ) (0, v.1))
  have hFs (a : ι) (i : I) (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ F a i x ξ) := by
    cases i with
    | inl _ => exact (hlo.1 a).comp (contDiff_id.prodMk contDiff_const)
    | inr v =>
      exact (((hlo.1 a).fderiv_right (by simp)).clm_apply contDiff_const).comp
        (contDiff_id.prodMk contDiff_const)
  have hFe (a : ι) (i : I) (x ξ : Space) (hx : x ∉ S) :
      F a i x ξ = F a i x₀ ξ := by
    cases i with
    | inl _ => exact hext a x ξ hx
    | inr v =>
      change fderiv ℝ (f a) (x, ξ) (0, v.1) = fderiv ℝ (f a) (x₀, ξ) (0, v.1)
      rw [← fderiv_principal_covector_slice (hlo.1 a), ← fderiv_principal_covector_slice (hlo.1 a)]
      congr 2
      funext η
      exact hext a x η hx
  have hFc (a : ι) (i : I) (ξ : Space) : tsupport (fun x ↦ F a i x ξ - F a i x₀ ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra h
    exact hx (sub_eq_zero.mpr (hFe a i x ξ h))
  have hb₀ (a : ι) (i : I) (n : ℕ) (hn : n ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ L := by
    cases i with
    | inl _ => simpa only [F, Sum.elim_inl, one_pow, div_one] using (hlo' a n hn).1 x ξ
    | inr v => simpa only [F, Sum.elim_inr, one_pow, div_one] using (hlo' a n hn).2 v.1 v.property x ξ
  have hb₁ (a : ι) (i : I) (n : ℕ) (hn : n ≤ 2 * (m + 5)) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ D / Real.sqrt (H a) ^ (n + 1) := by
    cases i with
    | inl _ => exact (hhi' a n hn).1 x ξ
    | inr v => exact (hhi' a n hn).2 v.1 v.property x ξ
  obtain ⟨B, T, hB, hT, henv⟩ := exists_common_principal_slice_envelope hH hS x₀ F hFs hFc m hL hD hb₀ hb₁
  refine ⟨B, T, hB, hT, fun a ↦ ?_⟩
  obtain ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT⟩ := henv a
  have hs (z ξ η : Space) :
      ‖levelGapShiftAmplitude (fun x ξ ↦ f a (x, ξ)) (fun ξ ↦ f a (x₀, ξ)) z η -
        levelGapShiftAmplitude (fun x ξ ↦ f a (x, ξ)) (fun ξ ↦ f a (x₀, ξ)) z ξ‖ ≤ A z * ‖η - ξ‖ :=
    norm_level_gap_shift_amplitude_sub_le (f := fun x ξ ↦ f a (x, ξ)) hS (hlo.1 a) x₀ (hext a) A
      (fun v hv z ξ ↦ by
        simp only [fderiv_principal_covector_slice (hlo.1 a)]
        exact hAb (Sum.inr ⟨v, hv⟩) z ξ) z ξ η
  refine ⟨A, hAm, hA, fun z ξ ↦ hAb (Sum.inl ()) z (H a • ξ), ?_, hAi, hAL, hAi', hAT⟩
  intro z ξ η
  have h := hs z (H a • η) (H a • ξ)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hH a).1.le, ← mul_assoc,
    mul_comm (A z) (H a)] at h
  exact h

/-- Proof of Lemma 9.4: common spatial bounds on the first three metric time jets control the
physical cutoff jets after the simultaneous change of scale. -/
theorem principalJetBound_common_cutoff_time_jet
    {ι : Type*} {δ lo hi c D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hD : 1 ≤ D) {h a r : ι → ℝ} (hh : ∀ i, 0 < h i) (hr : ∀ i, 0 < r i)
    {g : ι → Fin 3 → Fin 3 → ℝ × Space → ℝ}
    (hg : ∀ i j k, ContDiff ℝ ∞ (g i j k))
    (htime : ∀ i x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric (g i) t x))
    (hell : ∀ i x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric (g i) (a i) x) ξ)
    (n : ℕ)
    (hjet : ∀ i, ContDiff ℝ ∞ (fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
      (fun t ↦ levelScheduleMetric (g i) t x) (a i)))
    (hb : ∀ i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k
      (fun y (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric (g i) t y) (a i)) x‖ ≤ D ^ k * D / r i ^ k)
    (j : Fin 3) :
    PrincipalJetBound (fun _ ↦ univ) n (fun i p ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale (h i) δ) (g i) lo hi)
        ((a i, r i • p.1), (sourceScheduleScale (h i) δ (a i))⁻¹ • p.2) : ℂ)) := by
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hu : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  choose C hC hCb using fun k ↦ exists_levelPhysicalTimeJet_stretched_bounds hlo hhi hc hR hu hD δ k j
  let H (i : ι) := sourceScheduleScale (h i) δ
  let f (i : ι) (p : Space × Space) :=
    levelPhysicalTimeJet j (physicalLevelMetricComplement (H i) (g i) lo hi)
      ((a i, p.1), (H i (a i))⁻¹ • p.2)
  have hf (i : ι) : ContDiff ℝ ∞ (f i) :=
    (contDiff_levelPhysicalTimeJet
      (contDiff_physicalLevelMetricComplement (schedule_scale_smooth (h i) δ) (hg i) lo hi) j).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  refine ⟨fun i ↦ Complex.ofRealCLM.contDiff.comp ((hf i).comp (levelJetStretch (r i)).contDiff),
    ∑ k ∈ Finset.range (n + 1), C k, Finset.sum_nonneg fun k _ ↦ hC k, ?_⟩
  intro i k hk z _
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f i ∘ levelJetStretch (r i))) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((hf i).comp (levelJetStretch (r i)).contDiff).contDiffAt (by simp)]
  exact (hCb k (g i) (h i) (a i) (r i) (hh i) (hr i) (htime i) (hell i) (hjet i)
    (fun l hl ↦ hb i l (hl.trans hk)) z).trans
    (Finset.single_le_sum (fun l _ ↦ hC l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Proof of Lemma 9.4: lifting a coefficient with common half-scale spatial bounds to mixed
position-covector jets does not introduce scale-dependent constants. -/
theorem principalJetBound_common_coefficient
    {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 < r i) {n : ℕ}
    {f : ι → Space → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {J : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k)
    (hb : ∀ i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ J k / r i ^ k) :
    PrincipalJetBound (fun _ ↦ univ) n (fun i p ↦ (f i (r i • p.1) : ℂ)) := by
  let L (i : ι) : Space × Space →L[ℝ] Space := r i • ContinuousLinearMap.fst ℝ Space Space
  have hL (i : ι) : ‖L i‖ ≤ r i := by
    refine ContinuousLinearMap.opNorm_le_bound _ (hr i).le fun p ↦ ?_
    change ‖r i • p.1‖ ≤ r i * ‖p‖
    rw [norm_smul, Real.norm_of_nonneg (hr i).le, Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr i).le
  refine ⟨fun i ↦ Complex.ofRealCLM.contDiff.comp ((hf i).comp (L i).contDiff),
    ∑ k ∈ Finset.range (n + 1), J k, Finset.sum_nonneg fun k _ ↦ hJ k, ?_⟩
  intro i k hk p _
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f i ∘ L i)) p‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hf i).comp (L i).contDiff).contDiffAt (by simp),
    (L i).iteratedFDeriv_comp_right (hf i) p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (f i) (L i p)‖ * ‖L i‖ ^ k := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k (f i) (L i p)) (fun _ ↦ L i)
    _ ≤ (J k / r i ^ k) * r i ^ k :=
      mul_le_mul (hb i k hk (L i p)) (pow_le_pow_left₀ (norm_nonneg _) (hL i) _)
        (by positivity) (div_nonneg (hJ k) (pow_nonneg (hr i).le _))
    _ = J k := div_mul_cancel₀ _ (pow_ne_zero _ (hr i).ne')
    _ ≤ _ := Finset.single_le_sum (fun k _ ↦ hJ k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

open scoped SchwartzMap

local notation "Sc" => 𝓢(Space, ℂ)
local notation "κ" => (2 * Real.pi)

private def gapShiftMoment (m : ℕ) (F : Space → ℝ) : ℝ :=
  ∫ z, F z * (1 + ‖z‖) ^ m ∂Σ

private def gapCoefficientDensity (v : Sc) (c : ℂ) (z : Space) : ℝ :=
  ‖if z = 0 then c else (𝓕 v : Sc) z‖

private theorem gapShiftMoment_sum {I : Type*} (s : Finset I) (m : ℕ)
    (F : I → Space → ℝ) (hF : ∀ i ∈ s, Integrable (fun z ↦ F i z * (1 + ‖z‖) ^ m) Σ) :
    Integrable (fun z ↦ (∑ i ∈ s, F i z) * (1 + ‖z‖) ^ m) Σ ∧
    gapShiftMoment m (fun z ↦ ∑ i ∈ s, F i z) = ∑ i ∈ s, gapShiftMoment m (F i) := by
  simp only [gapShiftMoment, Finset.sum_mul]
  exact ⟨integrable_finsetSum s hF, integral_finsetSum s hF⟩

private theorem gap_displacement_moment_sum
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) (m : ℕ) :
    gapShiftMoment m (levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) =
      (∑ i, ∑ j, 8 * κ ^ 2 * gapShiftMoment m (gapCoefficientDensity (q₂ i j) (-(g₀ i j : ℂ)))) +
      (∑ i, κ * gapShiftMoment m (gapCoefficientDensity (q₁ i) 0)) +
      gapShiftMoment m (gapCoefficientDensity q₀ ((b ^ 2 : ℝ) : ℂ)) := by
  let F₂ i j z := (8 * κ ^ 2) * gapCoefficientDensity (q₂ i j) (-(g₀ i j : ℂ)) z
  let F₁ i z := κ * gapCoefficientDensity (q₁ i) 0 z
  let F₀ := gapCoefficientDensity q₀ ((b ^ 2 : ℝ) : ℂ)
  have hs₂ (i : Fin 3) := gapShiftMoment_sum Finset.univ m (F₂ i) (fun j _ ↦ by
    simp only [F₂]
    simpa only [gapCoefficientDensity, ← mul_assoc] using
      (integrable_displacement_coefficient_moment (q₂ i j) (-(g₀ i j : ℂ)) m).const_mul (8 * κ ^ 2))
  have hsQ := gapShiftMoment_sum Finset.univ m (fun i z ↦ ∑ j, F₂ i j z) (fun i _ ↦ (hs₂ i).1)
  have hsL := gapShiftMoment_sum Finset.univ m F₁ (fun i _ ↦ by
    simpa only [F₁, gapCoefficientDensity, mul_assoc] using
      (integrable_displacement_coefficient_moment (q₁ i) 0 m).const_mul κ)
  have hs₀ : Integrable (fun z ↦ F₀ z * (1 + ‖z‖) ^ m) Σ :=
    integrable_displacement_coefficient_moment q₀ ((b ^ 2 : ℝ) : ℂ) m
  have hsum : gapShiftMoment m (levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) =
      gapShiftMoment m (fun z ↦ ∑ i, ∑ j, F₂ i j z) +
      gapShiftMoment m (fun z ↦ ∑ i, F₁ i z) + gapShiftMoment m F₀ := by
    unfold gapShiftMoment
    change (∫ z, ((∑ i, ∑ j, F₂ i j z) + (∑ i, F₁ i z) + F₀ z) * (1 + ‖z‖) ^ m ∂Σ) = _
    simp only [add_mul]
    exact (integral_add (hsQ.1.add hsL.1) hs₀).trans
      (congrArg (· + _) (integral_add hsQ.1 hsL.1))
  have h₂ (i : Fin 3) := (hs₂ i).2
  rw [hsum, hsQ.2, hsL.2]
  simp only [h₂]
  simp only [gapShiftMoment, F₂, F₁, F₀, mul_assoc, integral_const_mul]

private theorem gap_drift_moment_sum {B : Fin 3 → ℝ × Space → ℝ} {a : ℝ}
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ)) (m : ℕ) :
    (∫ z, levelGapDriftDensity B a z * (1 + ‖z‖) ^ m) =
      κ * ∑ i, gapShiftMoment m (gapCoefficientDensity (bs i) 0) := by
  let F (i : Fin 3) := gapCoefficientDensity (bs i) 0
  have hs := gapShiftMoment_sum Finset.univ m F (fun i _ ↦ integrable_displacement_coefficient_moment (bs i) 0 m)
  have hv (i : Fin 3) : ⇑(𝓕 (bs i) : Sc) = 𝓕 (fun y ↦ (B i (a, y) : ℂ)) := by
    rw [SchwartzMap.fourier_coe, funext (hb i)]
  calc
    _ = ∫ z, κ * ((∑ i, F i z) * (1 + ‖z‖) ^ m) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0 : Space)] with z hz
      simp only [levelGapDriftDensity, F, gapCoefficientDensity, ite_eq_right hz, ← hv, mul_assoc]
    _ = κ * gapShiftMoment m (fun z ↦ ∑ i, F i z) := by
      rw [integral_const_mul]
      congr 1
      unfold gapShiftMoment
      rw [integral_add_measure hs.1.left_of_add_measure (integrable_dirac eNorm_lt_top), integral_dirac]
      simp [F, gapCoefficientDensity]
    _ = _ := by rw [hs.2]

/-- Section 9.2, Lemma 9.4: a common compact support and common low and scaled spatial jets of the
Schwartz coefficients supply all four drift and displacement moment bounds used by the ordered
Fourier splits. -/
theorem exists_uniform_gap_ordered_coefficient_moments
    {S : Set Space} (hS : IsCompact S) {L : ℝ} (hL : 0 ≤ L) (J : ℕ → ℝ)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) :
    ∃ Ld Lf : ℝ, ∃ Ud Uf : ℕ → ℝ,
      0 ≤ Ld ∧ 0 ≤ Lf ∧ (∀ n, 0 ≤ Ud n) ∧ (∀ n, 0 ≤ Uf n) ∧
      ∀ {H : ℝ}, H ∈ Ioc (0 : ℝ) 1 → ∀ {B : Fin 3 → ℝ × Space → ℝ} {a : ℝ}
        (bs : Fin 3 → Sc) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i y, bs i y = (B i (a, y) : ℂ)) →
      (∀ v : Sc, (∃ i, v = bs i) ∨ (∃ i j, v = q₂ i j) ∨ (∃ i, v = q₁ i) ∨ v = q₀ →
        tsupport (v : Space → ℂ) ⊆ S ∧ (∀ x, ‖v x‖ ≤ L) ∧
        (∀ x, ‖iteratedFDeriv ℝ 7 (v : Space → ℂ) x‖ ≤ L) ∧
        ∀ k x, ‖iteratedFDeriv ℝ k (v : Space → ℂ) x‖ ≤ J k * H ^ (-(k : ℝ) / 2)) →
      let Ad := levelGapDriftDensity B a
      let Af := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
      (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld ∧
      (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf ∧
      ∀ n : ℕ, let m := 2 * (2 * n + 25) + 5
        (∫ z, Ad z * (1 + ‖z‖) ^ m) ≤ Ud n * H⁻¹ ^ (2 * n + 25 + 5) ∧
        (∫ z, Af z * (1 + ‖z‖) ^ m ∂Σ) ≤ Uf n * H⁻¹ ^ (2 * n + 25 + 5) := by
  choose C D hC hD hc using fun c : ℂ ↦ exists_uniform_gap_coefficient_shift_moments hS hL
    (fun n ↦ J (2 * (2 * n + 25) + 5 + 2)) c
  let Cf (A : ℂ → ℝ) := (∑ i : Fin 3, ∑ j : Fin 3, 8 * κ ^ 2 * A (-(g₀ i j : ℂ))) +
    (∑ _i : Fin 3, κ * A 0) + A ((b ^ 2 : ℝ) : ℂ)
  let Cd (A : ℂ → ℝ) := κ * ∑ _i : Fin 3, A 0
  have hκ : 0 ≤ κ := mul_nonneg two_pos.le Real.pi_pos.le
  have hCf (A : ℂ → ℝ) (hA : ∀ c, 0 ≤ A c) : 0 ≤ Cf A := by
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (hA _)) (Finset.sum_nonneg fun i _ ↦ mul_nonneg hκ (hA _))) (hA _)
  have hCd (A : ℂ → ℝ) (hA : ∀ c, 0 ≤ A c) : 0 ≤ Cd A :=
    mul_nonneg hκ (Finset.sum_nonneg fun i _ ↦ hA _)
  refine ⟨Cd C, Cf C, fun n ↦ Cd (fun c ↦ D c n), fun n ↦ Cf (fun c ↦ D c n),
    hCd C hC, hCf C hC, fun n ↦ hCd _ (fun c ↦ hD c n), fun n ↦ hCf _ (fun c ↦ hD c n), ?_⟩
  intro H hH B a bs q₂ q₁ q₀ hb hv Ad Af
  have haux (m : ℕ) (A : ℂ → ℝ) (T : ℝ) (hT : 0 ≤ T)
      (hm : ∀ (v : Sc), (∃ i, v = bs i) ∨ (∃ i j, v = q₂ i j) ∨ (∃ i, v = q₁ i) ∨ v = q₀ →
        ∀ c, gapShiftMoment m (gapCoefficientDensity v c) ≤ A c * T) :
      (∫ z, Ad z * (1 + ‖z‖) ^ m) ≤ Cd A * T ∧ gapShiftMoment m Af ≤ Cf A * T := by
    change (∫ z, levelGapDriftDensity B a z * (1 + ‖z‖) ^ m) ≤ _ ∧
      gapShiftMoment m (levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) ≤ _
    rw [gap_drift_moment_sum bs hb, gap_displacement_moment_sum]
    dsimp only [Cd, Cf]
    constructor
    · rw [mul_assoc κ (∑ _i : Fin 3, A 0) T, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm _ (Or.inl ⟨i, rfl⟩) _) hκ
    · simp only [add_mul, Finset.sum_mul]
      exact add_le_add (add_le_add
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [mul_assoc (8 * κ ^ 2)]
          exact mul_le_mul_of_nonneg_left (hm _ (Or.inr (Or.inl ⟨i, j, rfl⟩)) _) (by positivity))
        (Finset.sum_le_sum fun i _ ↦ by
          rw [mul_assoc κ]
          exact mul_le_mul_of_nonneg_left (hm _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))) _) hκ))
        (hm _ (Or.inr (Or.inr (Or.inr rfl))) _)
  have hlow := haux 5 C 1 zero_le_one fun v hv' c ↦ by
    obtain ⟨hs, h₀, h₇, _⟩ := hv v hv'
    simpa only [gapShiftMoment, gapCoefficientDensity, mul_one] using (hc c hH v hs h₀ h₇).1
  refine ⟨by simpa only [mul_one] using hlow.1, by simpa only [gapShiftMoment, mul_one] using hlow.2, ?_⟩
  intro n m
  have hn := haux m (fun c ↦ D c n) (H⁻¹ ^ (2 * n + 25 + 5))
    (pow_nonneg (inv_nonneg.mpr hH.1.le) _) fun v hv' c ↦ by
      obtain ⟨hs, h₀, h₇, hJ⟩ := hv v hv'
      exact (hc c hH v hs h₀ h₇).2 n (hJ (m + 2))
  simpa only [gapShiftMoment] using hn

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Proof of Lemma 9.4: the two normalized projected-transport budgets for the ordered lower row
hold for the realized graph before the reference scale and the delays are chosen. -/
theorem exists_graph_join_realized_projected_transport_moments
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {K : ℕ → ℝ} {C : ℝ} (hK : ∀ i, 0 < K i) (hC : 0 < C) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ M₀ : ℝ, ∃ D : ℕ → ℕ → ℝ, 0 ≤ M₀ ∧ (∀ i n, 0 ≤ D i n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
        ∀ bs : Fin 3 → Sc, (∀ i y, bs i y = (B h i (a, y) : ℂ)) →
        (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z) ≤ M₀ ∧
        ∀ i n : ℕ,
          (K i / (2 * C) / 2)⁻¹ ^ (2 * n + 13) *
            (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z ^ (2 * n + 14)) *
            sourceScheduleScale h δ a ^ (n + 8) ≤ D i n := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  obtain ⟨S, Lb, J, hS, hLb, hJ, hyp⟩ :=
    exists_graph_join_realized_drift_gap_hypotheses rate eG eW base hData hδ hη hr hw hε
  obtain ⟨M₀, D, hM, hD, hmom⟩ := exists_uniform_gap_projected_transport_moments hS hLb hC hJ hK
  refine ⟨M₀, D, hM, hD, fun h hh a ha hH bs hb ↦ ?_⟩
  obtain ⟨hs, h₀, h₃, hj⟩ := hyp h hh a ha hH bs hb
  exact hmom (mul_pos hh.1 (Real.exp_pos _)) hH bs hs h₀ h₃ hj

private theorem norm_metric_time_jet_le_of_entries
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (k : ℕ) (x : Space) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (j : Fin 3) i l, ‖iteratedFDeriv ℝ k
      (fun y ↦ graphAdjointTimeJet j (g i l) (a, y)) x‖ ≤ C) :
    let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    ‖iteratedFDeriv ℝ k (fun y (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
      (fun t ↦ levelScheduleMetric g t y) a) x‖ ≤ ‖L‖ * C := by
  intro L₀ L
  let F (m : Fin 3) (y : Space) (i j : Fin 3) := graphAdjointTimeJet m (g i j) (a, y)
  let jet (y : Space) (m : Fin 3) := iteratedDeriv (m : ℕ) (fun t ↦ levelScheduleMetric g t y) a
  have hFs (m : Fin 3) : ContDiff ℝ ∞ (F m) := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    ((norm_iteratedFDeriv_graphAdjointTimeJet_le (hg i j) m).1).comp
      (contDiff_const.prodMk contDiff_id)
  have he (m : Fin 3) : (fun y ↦ jet y m) = L ∘ F m := by
    funext y
    let G (t : ℝ) (i j : Fin 3) := g i j (t, y)
    have hGs : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      (hg i j).comp (contDiff_id.prodMk contDiff_const)
    change iteratedDeriv (m : ℕ) (L ∘ G) a = L (F m y)
    rw [iteratedDeriv_uniform_gap_comp_left L hGs]
    congr 1
    funext i j
    let P : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)
    change P (iteratedDeriv (m : ℕ) G a) = graphAdjointTimeJet m (g i j) (a, y)
    rw [← iteratedDeriv_uniform_gap_comp_left P hGs]
    exact (graphAdjointTimeJet_eq_iteratedDeriv_slice (hg i j) m a y).symm
  have hj : ContDiff ℝ ∞ jet := contDiff_pi.mpr fun m ↦ (he m).symm ▸ L.contDiff.comp (hFs m)
  refine norm_iteratedFDeriv_uniform_gap_pi_le hj k x (mul_nonneg (norm_nonneg L) hC) fun m ↦ ?_
  rw [he m]
  refine (L.norm_iteratedFDeriv_comp_left (hFs m).contDiffAt (by simp)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_uniform_gap_pi_le (hFs m) k x hC fun i ↦
      norm_iteratedFDeriv_uniform_gap_pi_le ((contDiff_pi.mp (hFs m)) i) k x hC (hb m i))
    (norm_nonneg L)

/-- Proof of Lemma 9.4: the realized graph supplies common mixed principal cutoff jets both without
stretching at low order and at the half-scale stretch at any order, with no bound required on the
delays. -/
theorem principalJetBound_graph_join_realized_cutoff
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (n : ℕ) (j : Fin 3) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let g := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    let ι := Ioo (0 : ℝ) hTrial × Ici (0 : ℝ)
    PrincipalJetBound (fun _ : ι ↦ univ) 12 (fun i z ↦
      let H := sourceScheduleScale i.1 δ
      (levelPhysicalTimeJet j (physicalLevelMetricComplement H (g i.1) lo hi)
        ((i.2, z.1), (H i.2)⁻¹ • z.2) : ℂ)) ∧
    PrincipalJetBound (fun _ : ι ↦ univ) n (fun i z ↦
      let H := sourceScheduleScale i.1 δ
      (levelPhysicalTimeJet j (physicalLevelMetricComplement H (g i.1) lo hi)
        ((i.2, Real.sqrt (H i.2) • z.1), (H i.2)⁻¹ • z.2) : ℂ)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR g ι
  obtain ⟨_, _, c, _, _, _, _, hc, _, _, hmetric⟩ :=
    exists_graph_join_realized_metric_hill_hypotheses rate eG eW base hData hδ hη hr hw hε
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨D, hD, hjet⟩ := exists_graph_trial_all_metric_jets rate L hδ hη hrCoeff hrCoeffR
    (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1)
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi k hk ↦ hG103bd i hi k (hk.trans (by decide)))
  obtain ⟨_, _, C, hC, hglobal⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff hrCoeffR
    (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  let h (i : ι) : ℝ := i.1
  let a (i : ι) : ℝ := i.2
  have hpos (i : ι) : 0 < h i := i.1.property.1
  have hJ (i : ι) :
      (∀ x, ContDiff ℝ ∞ (fun t ↦ levelScheduleMetric (g (h i)) t x)) ∧
      (∀ l k, ContDiff ℝ ∞ (g (h i) l k)) ∧
      let jet := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric (g (h i)) t x) (a i)
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ n, ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ D n ^ k * D n / Real.sqrt (sourceScheduleScale (h i) δ (a i)) ^ k := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize (h i) i.1.property
    obtain ⟨ht, hj⟩ := hjet (h i) i.1.property graph hrad hmin.ge hgap.ge hψ
    obtain ⟨_, hg, _⟩ := hglobal (h i) i.1.property graph hrad hmin.ge hgap.ge hψ
    change graph.ψ = ψ (h i) at hψ
    rw [hψ] at ht hj hg
    obtain ⟨hs, hb⟩ := hj n (a i) i.2.property
    exact ⟨ht, hg, hs, fun k hk ↦ hb k (by omega)⟩
  have hell (i : ι) := (hmetric (h i) i.1.property (a i) i.2.property).2.2.1
  constructor
  · let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let A : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    let T := 1 + ‖A‖ * C
    have hT : 1 ≤ T := le_add_of_nonneg_right (mul_nonneg (norm_nonneg A) (zero_le_one.trans hC))
    have hb (i : ι) (k : ℕ) (hk : k ≤ 12) (x : Space) :
        ‖iteratedFDeriv ℝ k (fun y (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
          (fun t ↦ levelScheduleMetric (g (h i)) t y) (a i)) x‖ ≤ T ^ k * T / (1 : ℝ) ^ k := by
      obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize (h i) i.1.property
      obtain ⟨_, hg, _, _, _, _, _, hb⟩ := hglobal (h i) i.1.property graph hrad hmin.ge hgap.ge hψ
      change graph.ψ = ψ (h i) at hψ
      rw [hψ] at hg hb
      have hnorm := norm_metric_time_jet_le_of_entries hg (a i) k x (zero_le_one.trans hC)
        (fun j l m ↦ hb k j (by have hj := j.isLt; omega) l m (a i) x)
      calc
        _ ≤ ‖A‖ * C := hnorm
        _ ≤ T := le_add_of_nonneg_left zero_le_one
        _ ≤ _ := by rw [one_pow, div_one]; exact le_mul_of_one_le_left (zero_le_one.trans hT) (one_le_pow₀ hT)
    simpa only [one_smul] using principalJetBound_common_cutoff_time_jet
      (r := fun _ ↦ 1) hlo hhi hc hT hpos (fun _ ↦ one_pos)
      (fun i ↦ (hJ i).2.1) (fun i x ↦ ((hJ i).1 x).of_le (by simp)) hell
      12 (fun i ↦ (hJ i).2.2.1) hb j
  · exact principalJetBound_common_cutoff_time_jet hlo hhi hc (hD n) hpos
      (fun i ↦ Real.sqrt_pos.mpr (mul_pos (hpos i) (Real.exp_pos _)))
      (fun i ↦ (hJ i).2.1) (fun i x ↦ ((hJ i).1 x).of_le (by simp))
      hell n (fun i ↦ (hJ i).2.2.1) (fun i ↦ (hJ i).2.2.2) j

/-- Compare (9.2), for Lemma 9.4: the realized drift entries share common mixed jet budgets,
unscaled at low order and at the half-scale stretch at any order. -/
theorem principalJetBound_graph_join_realized_drift
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    (n : ℕ) (j : Fin 3) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let B := fun h j q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q j
    let ι := {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) hTrial ∧ 0 ≤ z.2 ∧ sourceScheduleScale z.1 δ z.2 ≤ 1}
    PrincipalJetBound (fun _ : ι ↦ univ) 12 (fun i z ↦ (B i.val.1 j (i.val.2, z.1) : ℂ)) ∧
    PrincipalJetBound (fun _ : ι ↦ univ) n (fun i z ↦
      (B i.val.1 j (i.val.2, Real.sqrt (sourceScheduleScale i.val.1 δ i.val.2) • z.1) : ℂ)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B ι
  obtain ⟨J, hJ, hjets⟩ :=
    exists_graph_join_realized_drift_scaled_jets rate eG eW base hData hδ hη hr hw hε
  let H (i : ι) := sourceScheduleScale i.val.1 δ i.val.2
  have hH (i : ι) : 0 < H i := mul_pos i.property.1.1 (Real.exp_pos _)
  have hs (i : ι) : ContDiff ℝ ∞ (fun x ↦ B i.val.1 j (i.val.2, x)) :=
    (hjets i.val.1 i.property.1).1 i.val.2 j
  constructor
  · rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _, _, _, _, _,
      hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
    obtain ⟨_, _, C, hC, hglobal⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff hrCoeffR
      (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
    have hb (i : ι) (k : ℕ) (hk : k ≤ 12) (x : Space) :
        ‖iteratedFDeriv ℝ k (fun y ↦ B i.val.1 j (i.val.2, y)) x‖ ≤ C / (1 : ℝ) ^ k := by
      obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize i.val.1 i.property.1
      obtain ⟨hBs, _, _, _, _, _, hBb, _⟩ := hglobal i.val.1 i.property.1 graph hrad hmin.ge hgap.ge hψ
      change graph.ψ = ψ i.val.1 at hψ
      rw [hψ] at hBs hBb
      rw [one_pow, div_one]
      exact (norm_iteratedFDeriv_graph_drift_component_le hBs i.val.2 x j k).trans
        (hBb k (hk.trans (by decide)) i.val.2 x)
    simpa only [one_smul] using principalJetBound_common_coefficient (r := fun _ ↦ 1)
      (fun _ ↦ one_pos) hs (J := fun _ ↦ C) (fun _ ↦ zero_le_one.trans hC) hb
  · refine principalJetBound_common_coefficient (r := fun i ↦ Real.sqrt (H i))
      (fun i ↦ Real.sqrt_pos.mpr (hH i)) hs hJ ?_
    intro i k hk x
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (hH i).le, ← Real.rpow_neg (hH i).le]
    rw [show -((1 / 2 : ℝ) * k) = -(k : ℝ) / 2 by ring]
    exact (hjets i.val.1 i.property.1).2 i.val.2 i.property.2.1 i.property.2.2 j k x

/-- Proof of Lemma 9.4: the stretched mixed jets of the actual cutoff and the two normalized
coefficient polynomials give global principal-row jets. The covector support allows the polynomial
bounds to be used only on a ball. -/
theorem principalJetBound_common_free_rows
    {ι : Type*} {δ b lo hi c R : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    {h a r : ι → ℝ} (hh : ∀ i, 0 < h i) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1)
    (hH : ∀ i, sourceScheduleScale (h i) δ (a i) ≤ 1)
    {B : ι → Fin 3 → ST → ℝ} {g : ι → Fin 3 → Fin 3 → ST → ℝ} {W : ι → ST → ℝ}
    (hg : ∀ i j k, ContDiff ℝ ∞ (g i j k))
    (hell : ∀ i x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric (g i) (a i) x) ξ)
    (n : ℕ) :
    let H := fun i ↦ sourceScheduleScale (h i) δ
    let U := fun _ : ι ↦ {z : Space × Space | ‖z.2‖ ≤ R}
    let q := fun i (j : Fin 3) (z : Space × Space) ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement (H i) (g i) lo hi)
        ((a i, z.1), (H i (a i))⁻¹ • z.2) : ℂ)
    let f := fun i ↦ levelGapScaledDriftPolynomial (H i) (B i) b (a i)
    let k := fun i ↦ levelGapScaledDisplacementPolynomial (H i) (B i) (g i) (W i) b (a i)
    let d := fun i ↦ levelGapScaledDriftPolynomial (H i) (B i) 0 (a i)
    (∀ j, PrincipalJetBound U (n + 1) (fun i ↦ q i j ∘ levelJetStretch (r i))) →
    PrincipalJetBound U (n + 1) (fun i ↦ f i ∘ levelJetStretch (r i)) →
    PrincipalJetBound U (n + 1) (fun i ↦ k i ∘ levelJetStretch (r i)) →
    PrincipalJetBound U n (fun i ↦ d i ∘ levelJetStretch (r i)) →
    ∀ isDisp : Bool, PrincipalJetBound (fun _ ↦ univ) n (fun i z ↦ (r i : ℂ) *
      (let row := levelGapScaledPhysicalFreeRows (h i) δ (B i) (g i) (W i) b lo hi (a i)
          (levelJetStretch (r i) z)
       if isDisp then row.2 else row.1)) := by
  intro H U q f k d hq hf hk hd isDisp
  have hpos (i : ι) : 0 < H i (a i) := mul_pos (hh i) (Real.exp_pos _)
  obtain ⟨hv, hd'⟩ := principalJetBound_levelGapScaledPrincipalRows
    (r := r) (H := fun i ↦ H i (a i)) (f := fun i z ↦ 2 * f i z) (g := k) (d := d)
    (fun i ↦ (hr i).le) hr₁ (fun i ↦ (hpos i).le) hH
    hq (hf.const_mul (b := fun _ ↦ (2 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl)) hk hd
    (fun i ↦ (contDiff_of_principal_jet_stretch (hr i) ((hq 0).1 i)).differentiable (by simp))
    (fun i ↦ (contDiff_const.mul (contDiff_of_principal_jet_stretch (hr i) (hf.1 i))).differentiable (by simp))
    (fun i ↦ (contDiff_of_principal_jet_stretch (hr i) (hk.1 i)).differentiable (by simp))
  have hz (i : ι) (z : Space × Space) (hz : R < ‖z.2‖) :
      levelGapScaledPhysicalFreeRows (h i) δ (B i) (g i) (W i) b lo hi (a i)
        (levelJetStretch (r i) z) = (0, 0) :=
    levelGapScaledPhysicalFreeRows_eq_zero_of_covector (hh i) hc hlo hhi hR hrad (hg i)
      (hell i) (B i) (W i) b _ hz
  cases isDisp
  · exact principal_jetBound_of_covector_support hv (fun i z hz' ↦ by
      change (r i : ℂ) * (levelGapScaledPhysicalFreeRows (h i) δ (B i) (g i) (W i) b lo hi (a i)
        (levelJetStretch (r i) z)).1 = 0
      rw [hz i z hz']; exact mul_zero _)
  · exact principal_jetBound_of_covector_support hd' (fun i z hz' ↦ by
      change (r i : ℂ) * (levelGapScaledPhysicalFreeRows (h i) δ (B i) (g i) (W i) b lo hi (a i)
        (levelJetStretch (r i) z)).2 = 0
      rw [hz i z hz']; exact mul_zero _)

/-- Section 9.2, Lemma 9.4: one local principal budget works at every active count. Taking the
minimum of the low and high envelopes retains both bounds without introducing any dependence on the
reference scale. -/
theorem exists_common_principal_fixed_local_moment
    {ι : Type*} {H : ι → ℝ} (hH : ∀ a, H a ∈ Ioc (0 : ℝ) 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space)
    (f : ι → Space × Space → ℂ)
    (hext : ∀ a (x ξ : Space), x ∉ S → f a (x, ξ) = f a (x₀, ξ))
    (hlo : PrincipalJetBound (fun _ ↦ univ) 11 f)
    (hhi : ∀ m, PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun a p ↦ (Real.sqrt (H a) : ℂ) * f a (levelJetStretch (Real.sqrt (H a)) p))) :
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧ ∀ a n,
      let q := fun (x ξ : Space) ↦ f a (x, H a • ξ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H a * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D n * (H a)⁻¹ ^ (2 * n + 25 + 6) := by
  have hm (m : ℕ) := exists_common_principal_shift_envelope hH hS x₀ f hext m hlo (hhi m)
  obtain ⟨L, _, hL, _, hlow⟩ := hm 0
  choose _ D _ hD hhigh using fun n : ℕ ↦ hm (2 * n + 25)
  refine ⟨L, D, hL, hD, ?_⟩
  intro a n q
  obtain ⟨A, hAm, hA, hAb, hAL, hAi, hA₀, _, _⟩ := hlow a
  obtain ⟨B, hBm, hB, hBb, hBL, _, _, hBi, hB₁⟩ := hhigh n a
  let E (z : Space) := min (A z) (B z)
  have hEL (z ξ η : Space) :
      ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
        H a * E z * ‖ξ - η‖ := by
    by_cases hh : A z ≤ B z
    · simpa only [E, min_eq_left hh] using hAL z ξ η
    · simpa only [E, min_eq_right (le_of_not_ge hh)] using hBL z ξ η
  obtain ⟨hE₀i, hE₀⟩ := integrable_gap_min_moment hAm hBm hA hB 5 hAi
  obtain ⟨hE₁i, hE₁⟩ := integrable_gap_min_moment hBm hAm hB hA (2 * (2 * n + 25) + 5) hBi
  refine ⟨E, hAm.min hBm, fun z ↦ le_min (hA z) (hB z), fun z ξ ↦ le_min (hAb z ξ) (hBb z ξ),
    hEL, hE₀i, hE₀.trans hA₀, ?_, ?_⟩
  · simpa only [E, min_comm] using hE₁i
  · simpa only [E, min_comm] using hE₁.trans hB₁

/-- A coefficient with `l` derivative losses becomes a common mixed jet
family after multiplication by `H^l`, provided the stretch dominates `H`. -/
theorem principalJetBound_common_scaled_coefficient
    {ι : Type*} {r H : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hH : ∀ i, H i ∈ Icc 0 (r i)) {n l : ℕ}
    {f : ι → Space → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {J : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k)
    (hb : ∀ i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ J k / r i ^ (k + l)) :
    PrincipalJetBound (fun _ ↦ univ) n (fun i z ↦ (H i ^ l * f i (r i • z.1) : ℝ)) := by
  let F (i : ι) (x : Space) := r i ^ l * f i x
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := contDiff_const.mul (hf i)
  have hFb (i : ι) (k : ℕ) (hk : k ≤ n) (x : Space) :
      ‖iteratedFDeriv ℝ k (F i) x‖ ≤ J k / r i ^ k := by
    change ‖iteratedFDeriv ℝ k (r i ^ l • f i) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hf i).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (pow_nonneg (hr i).le _)]
    refine (mul_le_mul_of_nonneg_left (hb i k hk x) (pow_nonneg (hr i).le _)).trans_eq ?_
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc, mul_comm (r i ^ l), mul_div_cancel_right₀ _ (pow_ne_zero _ (hr i).ne')]
  have hf' := principalJetBound_common_coefficient hr hF hJ hFb
  have hc (i : ι) : ‖(((H i / r i) ^ l : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (div_nonneg (hH i).1 (hr i).le) _)]
    exact pow_le_one₀ (div_nonneg (hH i).1 (hr i).le) ((div_le_one (hr i)).mpr (hH i).2)
  convert hf'.const_mul zero_le_one hc using 1
  funext i z
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold F
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (hr i).ne']

/-- The covector-linear polynomial has common mixed bounds on the scaled
ball, using just common spatial bounds for the drift entries. -/
theorem principalJetBound_common_drift_polynomial
    {ι : Type*} {a r : ι → ℝ} {n : ℕ}
    {H : ι → ℝ → ℝ} (hH : ∀ i, H i (a i) ∈ Icc 0 1) {R b : ℝ} (hR : 0 ≤ R)
    {B : ι → Fin 3 → ST → ℝ}
    (hB : ∀ j, PrincipalJetBound (fun _ ↦ univ) n (fun i z ↦ (B i j (a i, r i • z.1) : ℂ))) :
    PrincipalJetBound (fun _ : ι ↦ {z | ‖z.2‖ ≤ R}) n (fun i ↦
      levelGapScaledDriftPolynomial (H i) (B i) b (a i) ∘ levelJetStretch (r i)) := by
  let U : ι → Set (Space × Space) := fun _ ↦ {z | ‖z.2‖ ≤ R}
  have hsum := PrincipalJetBound.sum (U := U) Finset.univ fun j _ ↦
    ((hB j).restrict (fun _ ↦ subset_univ _)).mul
      (principal_jetBound_angular_covector (ι := ι) (n := n) hR j)
  have hb : PrincipalJetBound U n (fun i _ ↦ (H i (a i) : ℂ) * (b : ℂ)) := by
    refine principal_jetBound_constant _ (C := ‖(b : ℂ)‖) (norm_nonneg _) fun i ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hH i).2
  exact hsum.add hb

/-- Proof of Lemma 9.4: the three displacement coefficients and the spatial corrections in the Weyl
polynomial only need the indicated derivative-loss reserves. Each lost derivative is paid by its
physical-scale factor. -/
theorem principalJetBound_common_displacement_polynomial
    {ι : Type*} {a r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1)
    {n : ℕ} {H : ι → ℝ → ℝ} (hH : ∀ i, H i (a i) ∈ Icc 0 (r i))
    {R b : ℝ} (hR : 0 ≤ R) {B : ι → Fin 3 → ST → ℝ}
    {g : ι → Fin 3 → Fin 3 → ST → ℝ} {W : ι → ST → ℝ}
    {J : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k) :
    let C₂ := fun i j l (y : ST) ↦ B i j y * B i l y - g i j l y
    let C₁ := fun i ↦ levelDisplacementLinear (B i) (g i) b
    let C₀ := fun i ↦ levelDisplacementPotentialRemainder (B i) (W i) b
    let d := physicalLevelSpatialDerivative
    let Jet := fun l (f : ι → ST → ℝ) ↦
      (∀ i, ContDiff ℝ ∞ (fun x ↦ f i (a i, x))) ∧
      (∀ i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ f i (a i, y)) x‖ ≤ J k / r i ^ (k + l))
    (∀ j l, Jet 0 (fun i ↦ C₂ i j l)) →
    (∀ j l m, Jet 1 (fun i ↦ d m (C₂ i j l))) →
    (∀ j l m s, Jet 2 (fun i ↦ d m (d s (C₂ i j l)))) →
    (∀ j, Jet 1 (fun i ↦ C₁ i j)) → (∀ j, Jet 2 (fun i ↦ d j (C₁ i j))) → Jet 2 C₀ →
    PrincipalJetBound (fun _ : ι ↦ {z | ‖z.2‖ ≤ R}) n (fun i ↦
      levelGapScaledDisplacementPolynomial (H i) (B i) (g i) (W i) b (a i) ∘ levelJetStretch (r i)) := by
  intro C₂ C₁ C₀ d Jet h₂ h₂' h₂'' h₁ h₁' h₀
  let U : ι → Set (Space × Space) := fun _ ↦ {z | ‖z.2‖ ≤ R}
  let P (j : Fin 3) (z : Space × Space) := ((κ : ℝ) : ℂ) * (z.2 j : ℂ) * Complex.I
  let F (k : ℕ) (f : ι → ST → ℝ) (i : ι) (z : Space × Space) :=
    ((H i (a i) ^ k * f i (a i, r i • z.1) : ℝ) : ℂ)
  have hs (k : ℕ) (f : ι → ST → ℝ) (hf : Jet k f) : PrincipalJetBound U n (F k f) :=
    (principalJetBound_common_scaled_coefficient (l := k) hr hH hf.1 hJ hf.2).restrict
      (fun _ ↦ subset_univ _)
  have hP (j : Fin 3) : PrincipalJetBound U n (fun _ ↦ P j) := principal_jetBound_angular_covector hR j
  have hQ (j l : Fin 3) :=
    (((hs 0 _ (h₂ j l)).mul ((hP j).mul (hP l))).sub
      ((((hs 1 _ (h₂' j l j)).mul (hP l)).add ((hs 1 _ (h₂' j l l)).mul (hP j))).const_mul
        (b := fun _ ↦ (1 / 2 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl))).add
      ((hs 2 _ (h₂'' j l j l)).const_mul (b := fun _ ↦ (1 / 4 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl))
  have hL (j : Fin 3) := ((hs 1 _ (h₁ j)).mul (hP j)).sub
    ((hs 2 _ (h₁' j)).const_mul (b := fun _ ↦ (1 / 2 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl))
  have hb : PrincipalJetBound U n (fun i _ ↦ (H i (a i) : ℂ) ^ 2 * (b : ℂ) ^ 2) := by
    refine principal_jetBound_constant _ (C := ‖(b : ℂ)‖ ^ 2) (pow_nonneg (norm_nonneg _) _) fun i ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hH i).1]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (hH i).1 ((hH i).2.trans (hr₁ i)))
  have he (t : ℝ) (z : Space × Space) : levelJetStretch t z = (t • z.1, z.2) := rfl
  change PrincipalJetBound U n (fun i z ↦
    levelGapScaledDisplacementPolynomial (H i) (B i) (g i) (W i) b (a i) (levelJetStretch (r i) z))
  simpa only [levelGapScaledDisplacementPolynomial, he, F, P, C₀, C₁, C₂, d,
    pow_zero, pow_one, Complex.ofReal_mul, Complex.ofReal_pow, one_mul] using
    (((PrincipalJetBound.sum Finset.univ fun j _ ↦ PrincipalJetBound.sum Finset.univ fun l _ ↦ hQ j l).add
      (PrincipalJetBound.sum Finset.univ fun j _ ↦ hL j)).add (hs 2 C₀ h₀)).add hb

/-- Section 9.2, Lemma 9.4: the common stretched estimates give scale-uniform moments of the actual
free principal symbols. The compact exterior here is the common exterior of the physical
coefficients. -/
theorem exists_common_physical_principal_row_moments
    {ι : Type*} {h a : ι → ℝ} {δ b lo hi : ℝ}
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {B : ι → Fin 3 → ST → ℝ} {g : ι → Fin 3 → Fin 3 → ST → ℝ} {W : ι → ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} (hg : ∀ i j l, ContDiff ℝ ∞ (g i j l))
    (hBo : ∀ i t x, x ∉ S → ∀ j, B i j (t, x) = 0)
    (hgo : ∀ i t x, x ∉ S → ∀ j l, g i j l (t, x) = g₀ j l)
    (hWo : ∀ i t x, x ∉ S → W i (t, x) = 0)
    (isDisp : Bool) :
    let H := fun i ↦ sourceScheduleScale (h i) δ
    let f := fun i z ↦
      let row := levelGapScaledPhysicalFreeRows (h i) δ (B i) (g i) (W i) b lo hi (a i) z
      if isDisp then row.2 else row.1
    (∀ i, H i (a i) ∈ Ioc (0 : ℝ) 1) →
    (∀ i, ContDiff ℝ ∞ (levelGapScaledDisplacementPolynomial (H i) (B i) (g i) (W i) b (a i))) →
    PrincipalJetBound (fun _ ↦ univ) 11 f →
    (∀ m, PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun i z ↦ (Real.sqrt (H i (a i)) : ℂ) * f i (levelJetStretch (Real.sqrt (H i (a i))) z))) →
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧ ∀ i n,
      let q := fun (x ξ : Space) ↦ f i (x, H i (a i) • ξ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H i (a i) * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
          D n * (H i (a i))⁻¹ ^ (2 * n + 25 + 6) := by
  intro H f hH hks hlo hhi
  have hext (i : ι) (x ξ : Space) (hx : x ∉ S) : f i (x, ξ) = f i (x₀, ξ) := by
    have he := levelGapScaledPhysicalFreeRows_eq_exterior hS.isClosed hx₀ (hg i) (hBo i) (hgo i) (hWo i)
      (h i) δ lo hi b (a i) (hks i) x ξ hx
    simp only [f, he]
  exact exists_common_principal_fixed_local_moment hH hS x₀ f hext hlo hhi

end NLW

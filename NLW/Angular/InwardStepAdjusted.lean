module

public import NLW.Angular.InwardPhysicalStage
public import NLW.Angular.InwardFirstHeatBounds

import NLW.Angular.InwardResonanceStep
import NLW.Angular.InwardResidualFast
import NLW.Angular.InwardResidualHeat
import NLW.Angular.JetMultipliers
import NLW.Angular.UniformHeatJets
import NLW.Angular.EnvelopeWords
import NLW.Angular.HeatCausality
import NLW.Angular.LineRapid
import NLW.Angular.AdaptiveBuilder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The trace-adjusted order-two inward step -/

public section

open Set Metric MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

private theorem finite_jet_budget (n j : ℕ) (C : ℕ → ℕ → ℝ)
    (hC : ∀ k w, 0 ≤ C k w) :
    ∃ K ≥ (0 : ℝ), ∀ k ≤ n, ∀ w ≤ j, C k w ≤ K := by
  refine ⟨∑ k ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), C k w,
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun w _ => hC k w, ?_⟩
  intro k hk w hw
  exact (Finset.single_le_sum (fun r _ => hC k r) (Finset.mem_range_succ_iff.mpr hw)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun r _ => hC l r)
      (Finset.mem_range_succ_iff.mpr hk))

private theorem radial_potential_zero_succ_jet_le {a : ℝ} (c : ℕ → ℝ) (ℓ : ℝ)
    (k w : ℕ) (z : profileDomain a) :
    (radialPotentialCoeff a c ℓ 0).jetSeminorm (k + 1) w z ≤ |c 1 * ℓ / 2| := by
  let r := c 1 * ℓ / 2
  let L := Complex.ofRealCLM.comp (r • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have he : (fun x : ProfilePoint => (radialProfilePotentialCoeff c ℓ 0 x.1 : ℂ)) = (fun x => L x - (r : ℂ)) := by
    funext x
    simp [L, r, radialProfilePotentialCoeff]
    ring
  rw [radialPotentialCoeff, kappaZeroMode, jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin]
  change ‖iteratedFDerivWithin ℝ (k + 1)
    (fun x : ProfilePoint => (radialProfilePotentialCoeff c ℓ 0 x.1 : ℂ)) _ z‖ ≤ _
  have hL : ContDiff ℝ ∞ (fun x => L x - (r : ℂ)) := L.contDiff.sub contDiff_const
  rw [he, iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    (hL.contDiffAt.of_le (by simp)) z.property, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, LinearIsometryEquiv.norm_map]
  simp only [fderiv_sub_const, L.fderiv]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    change ‖((r * x.1 : ℝ) : ℂ)‖ ≤ |r| * ‖x‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _)
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply]
    change ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ProfilePoint)
      (ProfilePoint →L[ℝ] ℂ))‖ ≤ _
    exact (norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ProfilePoint)
      (ProfilePoint →L[ℝ] ℂ))).trans_le (abs_nonneg _)

/-- The normalized order-two successor has scale-one weighted jets for
both its corrected first coefficient and its divided second coefficient.
The slow input is used in both updates and in the principal division. -/
theorem exists_weighted_jetSeminorm_inward_step_two
    {ι : Type*} {a : ℝ} {D₁ : ι → ℝ} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAmp : ∀ u m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ B m)
    (hq : ∀ u (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ)
    (p : ∀ u, InitialProfile a (incidentLabels hN hΛ) (lam u))
    (V : ι → ℕ → SlowProfile a)
    (hV₀ : ∀ u m (z : profileDomain a) q, q ≠ 0 → V u m z q = 0)
    (hV : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      (V u 0).jetSeminorm n j z ≤ C * D₁ u ^ 2 / (1 + z.val.1 / D₁ u ^ 2) ^ b) :
    let A := incidentLabels hN hΛ
    let f := fun u => (p u).firstInwardInput
    let Gb := fun _ : ι => radialPotentialCoeff a c ℓ
    let Fa := fun u => inwardAxialPotentialUpdate A.P A.d Λ 2 (f u) (V u) (Gb u)
    let R := fun u => inwardResonantKnownResidual A ℓ 2 (f u) (V u) (Gb u)
    ∃ hR : ∀ u, RapidProfile a univ (R u).representative,
      let F' := fun u => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
        (Fa u) (V u) (Gb u) (IncidentLabels.incidentTransportVelocity hN hΛ
          (hlam u) (hcompact u) (hq u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1) (hR u))
      (∀ u y q, (F' u 1 - Fa u 1) ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
      (∀ u, nonresonantModes A.P A.d Λ (F' u 2) = F' u 2) ∧
      ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
        (F' u 1).jetSeminorm n j z ≤ C * D₁ u ^ 8 / (1 + z.val.1) ^ b ∧
        (F' u 2).jetSeminorm n j z ≤ C * D₁ u ^ 8 / (1 + z.val.1) ^ b := by
  intro A f Gb Fa R
  have ha₀ (_ : ι) : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  have hz₀ (u : ι) (z : profileDomain a) : 0 ≤ z.val.1 := (ha₀ u).trans z.property.1
  have hQ := exists_uniform_jetSeminorm_incident_qIn hN hΛ p (fun u => ha.1)
    hlam B hB hAmp hq
  have hF₀ (b n j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      (p u).F0.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)) := by
    obtain ⟨C, hC, hbound⟩ := hQ b n (j + 1)
    refine ⟨(A.d : ℝ) / 2 * C, mul_nonneg (by positivity) hC, fun u z => ?_⟩
    rw [(p u).F0_eq, mul_assoc]
    exact (jetSeminorm_radialPrimitive_le _ _ n j z).trans
      (mul_le_mul_of_nonneg_left (hbound u z) (by positivity))
  have hF₁ := exists_uniform_jetSeminorm_F1Nonresonant p ha₀ hF₀ hQ
  choose C₀ hC₀ hbound₀ using hF₀
  choose C₁ hC₁ hbound₁ using hF₁
  have hf (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ m < 2, ∀ k ≤ n, ∀ w ≤ j,
        (f u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b := by
    obtain ⟨K, hK, hle⟩ := finite_jet_budget n j (fun k w => C₀ b k w + C₁ b k w)
      (fun k w => add_nonneg (hC₀ b k w) (hC₁ b k w))
    refine ⟨K, hK, fun u z m hm k hk w hw => ?_⟩
    have hz := hz₀ u z
    have hzero := hbound₀ b k w u z
    have hone := hbound₁ b k w u z
    rw [abs_of_nonneg hz, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hzero hone
    have hscale : 1 ≤ D₁ u ^ (8 * m) := one_le_pow₀ (hD₁ u)
    have he : m = 0 ∨ m = 1 := by omega
    rcases he with rfl | rfl
    · simp only [f, InitialProfile.firstInwardInput, Function.update_of_ne (by decide : 0 ≠ 1),
        Function.update_self, mul_zero, pow_zero, mul_one]
      exact hzero.trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (hC₁ b k w)).trans (hle k hk w hw)) (by positivity))
    · simp only [f, InitialProfile.firstInwardInput, Function.update_self]
      exact hone.trans (div_le_div_of_nonneg_right
        (((le_add_of_nonneg_left (hC₀ b k w)).trans (hle k hk w hw)).trans
          (le_mul_of_one_le_right hK hscale)) (by positivity))
  choose CV hCV hVbound using hV
  have hv (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ m ≤ 2 - 2, ∀ k ≤ n, ∀ w ≤ j,
        (V u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m + 2) /
          (1 + z.val.1 / D₁ u ^ 2) ^ b := by
    obtain ⟨K, hK, hle⟩ := finite_jet_budget n j (fun k w => CV k w b)
      (fun k w => hCV k w b)
    refine ⟨K, hK, fun u z m hm k hk w hw => ?_⟩
    have hm₀ : m = 0 := by omega
    subst m
    exact (hVbound k w b u z).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle k hk w hw) (sq_nonneg _)) (by have := hz₀ u z; positivity))
  obtain ⟨hR, htrace, hpred⟩ := exists_uniform_weighted_jetSeminorm_inward_resonant_successor_at_pred
    (a := fun _ : ι => a) hN hΛ (fun _ => ha) hD₁ hlam hcompact B hAmp hq ℓ c (i := 2) (by decide) f V
    (fun u z q h => by
      change (p u).F0 z q = 0
      by_contra hn
      exact ((p u).support_F0 z hn).2.1 h)
    (fun u => (p u).profilePrincipal_F0_eq_zero)
    (fun u => by
      change nonresonantModes A.P A.d Λ (p u).F1Nonresonant = (p u).F1Nonresonant
      apply SlowProfile.ext
      intro z q
      rw [nonresonantModes_apply]
      by_cases hr : latticeInwardSymbol A.P A.d Λ q = 0
      · rw [indicator_of_notMem (not_not_intro hr), (p u).F1Nonresonant_apply_of_resonant z hr]
      · exact indicator_of_mem hr _)
    (fun u m _ => hV₀ u m) hf hv
  let fr (u : ι) := inwardResonantPotentialUpdate A.d 2 (Fa u)
    (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
      (hq u) (ha₀ u) (hR u))
  let fs (u : ι) := inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ 2 (fr u) (V u) (Gb u)
  have hfr (u : ι) (m : ℕ) (hm : m ≠ 1) : fr u m = f u m := by
    dsimp only [fr, Fa, inwardResonantPotentialUpdate, inwardAxialPotentialUpdate]
    rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hfirst (u : ι) : fs u 1 = fr u 1 :=
    inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (fr u) (V u) (Gb u) (by decide)
  let E (u : ι) := profileResidualCoeff (inwardProfileOperators a A.P A.d Λ)
    (kappa a) (ell a ℓ) 2 (fr u) (V u) (Gb u) -
      profilePrincipal (inwardProfileOperators a A.P A.d Λ) (fr u 2)
  have hsecond (u : ι) : fs u 2 = divInwardSymbol A.P A.d Λ A.P_pos A.d_pos (-E u) := by
    have hz : fr u 2 = 0 := (hfr u 2 (by decide)).trans rfl
    change inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ 2 (fr u) (V u) (Gb u) 2 = _
    rw [inwardPrincipalUpdate_self, hz, zero_add, inwardPrincipalCorrection]
    dsimp only [E]
    rw [hz]
    simp [profilePrincipal]
  refine ⟨hR, htrace, ?_, ?_⟩
  · intro u
    change nonresonantModes A.P A.d Λ (fs u 2) = fs u 2
    rw [hsecond]
    apply SlowProfile.ext
    intro z q
    rw [nonresonantModes_apply]
    by_cases hr : latticeInwardSymbol A.P A.d Λ q = 0
    · rw [indicator_of_notMem (not_not_intro hr), divInwardSymbol_apply_of_resonant _ _ _ _ _ _ z hr]
    · exact indicator_of_mem hr _
  have hp (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      (fr u 1).jetSeminorm n j z ≤ C * D₁ u ^ 8 / (1 + z.val.1) ^ b := by
    obtain ⟨C, hC, hb⟩ := hpred n j b
    refine ⟨C, hC, fun u z => ?_⟩
    have ht := hz₀ u z
    rw [le_div_iff₀ (by positivity), ← hfirst, mul_comm]
    exact hb u z
  choose CP hCP hPB using hp
  intro n j b
  let e := 6 + b
  obtain ⟨Pmax, hPmax, hPmax_le⟩ := finite_jet_budget (n + 2) (j + 4) (fun k w => CP k w e)
    (fun k w => hCP k w e)
  obtain ⟨FC, hFC, hFb⟩ := hf (n + 2) (j + 4) e
  obtain ⟨VC, hVC, hVb⟩ := hv (n + 2) (j + 3) e
  have hFC' : 0 ≤ FC + Pmax := add_nonneg hFC hPmax
  obtain ⟨K, hK, hdivide⟩ :=
    jetSeminorm_inward_nonresonant_correction_le (a := a)
      A.P A.d Λ 2 n j b A.P_pos A.d_pos (by decide) hFC' hVC (abs_nonneg (c 1 * ℓ / 2))
  refine ⟨CP n j b + K, add_nonneg (hCP n j b) hK, fun u z => ?_⟩
  have hz := hz₀ u z
  have hfrBound (m : ℕ) (hm : m < 2) (k : ℕ) (hk : k ≤ n + 2) (w : ℕ) (hw : w ≤ j + 4) :
      (fr u m).jetSeminorm k w z ≤ (FC + Pmax) * D₁ u ^ (8 * m) / (1 + z.val.1) ^ e := by
    by_cases h : m = 1
    · subst m
      exact (hPB k w e u z).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hPmax_le k hk w hw).trans (le_add_of_nonneg_left hFC))
          (by have := hD₁ u; positivity)) (by positivity))
    · rw [hfr u m h]
      exact (hFb u z m hm k hk w hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hPmax)
          (by have := hD₁ u; positivity)) (by positivity))
  have hGb₀ (m : ℕ) (y : profileDomain a) (q : WaveLattice) (h : q ≠ 0) : Gb u m y q = 0 := by
    simp only [Gb, radialPotentialCoeff_apply, latticeDelta, ite_eq_right h, mul_zero]
  have hradial (m : ℕ) (hm : m ≤ 2 - 2) (k : ℕ) (_ : k ≤ n + 1) (w : ℕ) (_ : w ≤ j + 3) :
      (Gb u m).jetSeminorm (k + 1) w z ≤ |c 1 * ℓ / 2| * (1 + z.val.1) ^ m := by
    have hm₀ : m = 0 := by omega
    subst m
    simpa only [pow_zero, mul_one] using radial_potential_zero_succ_jet_le c ℓ k w z
  have hnext := (hdivide ℓ (fr u) (V u) (Gb u) z hz (D₁ u) (hD₁ u) (hV₀ u) hGb₀
    hfrBound (hVb u z) hradial).2
  change (fs u 1).jetSeminorm n j z ≤ _ ∧ (fs u 2).jetSeminorm n j z ≤ _
  rw [hfirst, hsecond]
  constructor
  · exact (hPB n j b u z).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK)
        (by have := hD₁ u; positivity)) (by positivity))
  · rw [mul_div_assoc]
    exact hnext.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hCP n j b))
      (by have := hD₁ u; positivity))

private theorem inward_oscillatory_heat_source_two {N Λ : ℕ} {a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (z : profileDomain a) :
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2 z =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2) z 0 / 4 := by
  let D := inwardProfileOperators a A.P A.d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j => zeroMode (H j) (hH j)
  let R := profileVelocity D F H₀ Gb
  let Rb := profileVelocity D 0 H₀ Gb
  have hR₀ : truncateProfile 2 R 0 = 0 := by simp [truncateProfile, R, profileVelocity]
  have hRb₀ : truncateProfile 2 Rb 0 = 0 := by simp [truncateProfile, Rb, profileVelocity]
  have hR₁ : truncateProfile 2 R 1 = p.qIn := by
    rw [show truncateProfile 2 R 1 = R 1 by simp [truncateProfile],
      show R 1 = 2 * D.fast (F 0) from profileVelocity_one D F H₀ Gb, hF]
    exact p.two_mul_fastAxialDerivation_F0
  have hRb₁ : truncateProfile 2 Rb 1 = 0 := by
    rw [show truncateProfile 2 Rb 1 = Rb 1 by simp [truncateProfile],
      show Rb 1 = 2 * D.fast ((0 : ℕ → SlowProfile a) 0) from profileVelocity_one D 0 H₀ Gb]
    simp
  change inwardJointHeatSource 2 R Rb z = _
  rw [inwardJointHeatSource, logCoeff_two _ _ hR₀, logCoeff_two _ _ hRb₀, hR₁, hRb₁]
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_pow]
  rw [← Algebra.smul_def, Derivation.map_smul]
  let u := kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
  change SlowProfile.eval z ((1 / 2 : ℚ) • u) 0 / 2 = SlowProfile.eval z u 0 / 4
  rw [map_smul, RapidSeries.rat_smul_apply]
  push_cast
  ring

private theorem first_source_eq_of_incident_mean_deriv
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (P : InitialProfile a labels lam) (y : ℝ × ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    (heq : ∀ s > a, G s = (1 / 4) * deriv (fun t ↦ t ^ 2 *
      angularMean (fun θ ↦ NLW.qIn N Λ lam t y θ 0 ^ 2)) s)
    (t : ℝ) (ht : a ≤ t) :
    (G t : ℂ) = kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
      ⟨(t, y), ht, mem_univ _⟩ 0 / 4 := by
  let v := kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
  let V (s : ℝ) := v.representative (s, y) 0 / 4
  have hV : ContinuousOn V (Ici a) := by
    apply ContinuousOn.div_const
    exact (v.locallyRapid_representative.contDiffOn 0).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) (profileDomain a) from
        fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hzero (s : ℝ) (hs : s ∈ Ioi a) : (G s : ℂ) - V s = 0 := by
    let z : profileDomain a := ⟨(s, y), hs.le, mem_univ _⟩
    have hmem : Ici a ∈ nhds s := Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
    change (G s : ℂ) - v.representative z 0 / 4 = 0
    rw [v.representative_apply z, P.kappaDerivation_incident_square_apply_zero z 0,
      derivWithin_of_mem_nhds hmem, heq s hs]
    push_cast
    ring
  have hc : ContinuousWithinAt (fun s ↦ (G s : ℂ) - V s) (Ioi a) t :=
    (((Complex.ofRealCLM.continuous.comp hG).continuousOn.sub hV) t ht).mono Ioi_subset_Ici_self
  have hclosure : t ∈ closure (Ioi a) := by rwa [closure_Ioi]
  have hh : (G t : ℂ) - V t = 0 := hc.eq_const_of_mem_closure hclosure hzero
  change (G t : ℂ) - V t = 0 at hh
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  change (G t : ℂ) = v z 0 / 4
  rw [← v.representative_apply z]
  exact sub_eq_zero.mp hh

private theorem inward_slow_heat_source_two {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (t : ℝ) (y : Y) :
    inwardSlowHeatSource a c ℓ H 2 t y = 0 := by
  have htr (u : ℝ) :
      truncateProfile 2 (fun j => inwardScalarSlowVelocity a c ℓ H j u y) =
        truncateProfile 2 (fun j => (radialProfileVelocity c ℓ u j : ℂ)) := by
    funext j
    by_cases hj : j < 2
    · simp [truncateProfile, inwardScalarSlowVelocity, hj, Nat.not_le_of_gt hj]
    · simp [truncateProfile, hj]
  simp only [inwardSlowHeatSource, htr, sub_self]
  change derivWithin (Function.const ℝ (0 : ℂ)) (Ici a) t / 2 = 0
  simp only [derivWithin_const, Pi.zero_apply, zero_div]

private theorem first_heat_source_eq_taper_mul {N Λ : ℕ} {J D : ℝ}
    (lam : ℝ × ℝ → ℝ) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D) (t : ℝ) (y : UnitSphere) :
    firstHeatSource N Λ lam q hJ hD t y =
      inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y *
        projectedIncidentSource N Λ lam q J t y := by
  rw [firstHeatSource, chartTaperedSource, inwardPacketTaper]

private theorem projected_source_eq_square_coeff {N Λ : ℕ} {J a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere)
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (projectedIncidentSource N Λ lam q J t y : ℂ) =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ 0 / 4 := by
  let g : ℝ → Space → ℝ := projectedIncidentSource N Λ lam q J
  let w := frameProjection q (J • (y : Space))
  let line (s : ℝ) : ℝ × Space := (s, y)
  have hline : Continuous line := continuous_id.prodMk continuous_const
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    contDiff_projectedIncidentSource (N := N) (Λ := Λ) hlam q J
  have hG : Continuous (Function.uncurry g ∘ line) := hg.continuous.comp hline
  have htime (s : ℝ) (ht : a < s) : g s y = incidentHeatSource N Λ lam s w 0 :=
    (hs s ht w).symm
  change (g (t : ℝ) (y : Space) : ℂ) = _
  exact first_source_eq_of_incident_mean_deriv (G := fun s : ℝ => g s (y : Space))
    p w hG htime (t : ℝ) t.property

private theorem chart_source_two_eq_first {N Λ : ℕ} {J D a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y : ℂ) *
      inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ =
      (firstHeatSource N Λ lam q hJ hD t y : ℂ) := by
  let z : profileDomain a := ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩
  have hsquare := inward_oscillatory_heat_source_two (ℓ := ℓ) p c F hF H hH z
  have hid := projected_source_eq_square_coeff (J := J) p hlam q hs t y
  rw [hsquare, ← hid, first_heat_source_eq_taper_mul, Complex.ofReal_mul]

/-- At order two the physical packet forcing is the tapered first incident
heat source. Only the leading incident potential enters this identity. -/
theorem packet_source_two_eq_globalFirstHeatSource {N Λ : ℕ} {aStar J D d a ℓ : ℝ}
    {A : IncidentLabels N Λ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D)
    (p : ∀ i, InitialProfile a A (P.envelope i))
    (c : ℕ → ℝ) (F : Fin P.count → ℕ → SlowProfile a) (H : ℕ → InwardSmoothBackground a)
    (hF : ∀ i, F i 0 = (p i).F0)
    (hs : ∀ i (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ (P.envelope i) s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ (P.envelope i))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ F P.centers
      P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside 2 t y =
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD t y : ℂ) := by
  let V := fun j w => ((H j).value w : ℂ)
  let K := fun k j => inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt (V j)
  have hK (k : Fin P.count) (j : ℕ) : ContDiffOn ℝ ∞ (K k j) (profileDomain a) :=
    contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
  let B := fun i => firstHeatSource N Λ (P.envelope i) (P.centers i) P.radius_ge_one hD t (y : Space)
  let T := fun i => (inwardPacketTaper (P.centers i) P.taper_pos P.taper_lt y : ℂ) *
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ (F i) (K i) (hK i) 2
      ⟨(t, frameProjection (P.centers i) (J • (y : Space))), t.property, mem_univ _⟩
  change inwardSlowHeatSource a c ℓ (fun j (w : ℝ × UnitSphere) => V j (w.1, w.2)) 2 t y +
      ∑ i, T i = ((∑ i, B i : ℝ) : ℂ)
  rw [inward_slow_heat_source_two, zero_add, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact chart_source_two_eq_first (p i) (P.envelope_smooth i) (P.centers i) P.radius_ge_one
    hD c (F i) (hF i) (K i) (hK i) (hs i) t y


/-- The forced term and the homogeneous trace correction depend only on the
spherical source and on the initial spherical trace. -/
theorem angularHeatAdjusted_eq_on_timeSlab {a J D₁ : ℝ} {f g : ℝ → Space → ℝ}
    {F U V : Space → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (he : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y)
    (hUi : ∀ y : UnitSphere, U y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y)
    (hVi : ∀ y : UnitSphere, V y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a g a y)
    (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
    angularHeatAdjusted J D₁ a f F U t y = angularHeatAdjusted J D₁ a g F V t y := by
  have h := angularHeatAdjusted_congr_initial_extension (f := f) (J := J) (D₁ := D₁)
    (a := a) (F := F) hU hV (fun z =>
      (hUi z).trans ((angularHeatInverse_congr_on_timeSlab he le_rfl z).trans (hVi z).symm))
  rw [h, angularHeatAdjusted, angularHeatAdjusted, angularHeatInverse_congr_on_timeSlab he ht y]

/-- The actual first heat coefficient of a positive inward stage agrees
throughout the spherical slab with the trace-adjusted first incident
solution. Its cutoff charts therefore agree for any smooth representatives
of that solution. -/
theorem InwardPacketStage.first_heat_eq_adjusted {N Λ M : ℕ} {a aStar J D d D₁ : ℝ}
    {A : IncidentLabels N Λ} {P : InwardPacketData N Λ aStar J D d}
    {p : ∀ k, InitialProfile a A (P.envelope k)} {c : ℕ → ℝ}
    {F : Fin P.count → ℕ → SlowProfile a} {H : ℕ → InwardSmoothBackground a}
    (stage : InwardPacketStage P p c M F H D₁) (hM : 0 < M) (hD : 1 ≤ D)
    (hs : ∀ i (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ (P.envelope i) s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ (P.envelope i))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (G : InwardSmoothBackground a)
    (hG : inward_adjusted_heat_rule J D₁ P.correction 0
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) G) :
    (∀ t ≥ a, ∀ y : UnitSphere, (H 0).value (t, y) = G.value (t, y)) ∧
    ∀ k, (H 0).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside =
      G.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside := by
  obtain ⟨f, _, _, hf, hrule, _⟩ := stage.heat 0 hM
  obtain ⟨U, hU, hUi, hactual⟩ := hrule
  obtain ⟨V, hV, hVi, hmodel⟩ := hG
  have he (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      f t y = globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD t y :=
    Complex.ofReal_injective ((hf ⟨t, ht⟩ y).trans
      (packet_source_two_eq_globalFirstHeatSource P hD p c F H
        (fun k => (stage.defect k).leading) hs ⟨t, ht⟩ y))
  have hagree (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : (H 0).value (t, y) = G.value (t, y) :=
    (hactual t ht y).trans ((angularHeatAdjusted_eq_on_timeSlab hU hV he hUi hVi t ht y).trans
      (hmodel t ht y).symm)
  exact ⟨hagree, fun k => inwardBackgroundProfile_congr_sphere (P.centers k)
    P.chart_pos P.chart_lt P.chart_inside (H 0).smooth G.smooth hagree⟩

/-- On a packet's closed chord core the joint coefficient of the cutoff
chart is the value of the trace-adjusted spherical solution. -/
theorem InwardPacketData.first_adjusted_heat_chart_apply_on_core
    {N Λ : ℕ} {a aStar J D d D₁ : ℝ}
    (P : InwardPacketData N Λ aStar J D d) {f : ℝ → Space → ℝ}
    {G : InwardSmoothBackground a}
    (hG : inward_adjusted_heat_rule J D₁ P.correction 0 f G)
    (k : Fin P.count) (t : Ici a) (y : UnitSphere) (hy : dist y (P.centers k) ≤ 3 * D / J) :
    ∃ U : Space → ℝ, ContDiff ℝ ∞ U ∧
      (∀ z : UnitSphere, U z = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
      (G.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
        ⟨(t, frameProjection (P.centers k) (J • (y : Space))), t.property, mem_univ _⟩ 0 =
        (angularHeatAdjusted J D₁ a f P.correction U t y : ℂ) := by
  obtain ⟨U, hU, hUi, hval⟩ := hG
  refine ⟨U, hU, hUi, ?_⟩
  have hc := (mul_le_mul_of_nonneg_left hy (zero_le_one.trans P.radius_ge_one)).trans
    P.taper_inside.le
  exact (inwardBackgroundProfile_apply_zero_at_projection (P.centers k) P.chart_pos
    P.chart_lt P.chart_inside G.smooth t y hc).trans (congrArg Complex.ofReal (hval t t.property y))

section PhysicalPacketStep

variable {ι : Type*} {N Λ : ℕ} {a aStar d : ℝ}
variable (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)

local notation "hN₀" => (LT.lt.trans_le (Nat.zero_lt_succ 56033279) hN)
local notation "A" => incidentLabels hN₀ hΛ
local notation "ℓ" => ((aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N))

variable {J D D₁ : ι → ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
variable (hD : ∀ u, 1 ≤ D u)

local notation "source" => fun u => globalFirstHeatSource N Λ
  (InwardPacketData.centers (P u)) (InwardPacketData.envelope (P u))
  (InwardPacketData.radius_ge_one (P u)) (hD u)

/-- The weighted order-two step on physical packet charts uses the
trace-adjusted initial heat solution. It agrees with the first spherical
coefficient of every positive physical stage on the same packets. -/
theorem exists_weighted_inward_packet_step_adjusted
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (c : ℕ → ℝ)
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hd : 1 ≤ d)
    (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (henv : ∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m)
    (hcorr : ∀ u m x, ‖iteratedFDeriv ℝ m (fun y : Space => ((Λ : ℝ) ^ (2 : ℕ) * N) *
      (P u).correction y) x‖ ≤ B m * ((d / J u)⁻¹) ^ m)
    (hs : ∀ u k (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ ((P u).envelope k) s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ ((P u).envelope k))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (hquarter : ∀ u k (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4) :
    ∃ G : ι → InwardSmoothBackground a,
      let V := fun u k (_ : ℕ) => (G u).chart ((P u).centers k) (P u).chart_pos
        (P u).chart_lt (P u).chart_inside
      let F := fun u k => (p u k).firstInwardInput
      let Gb := radialPotentialCoeff a c ℓ
      let Fa := fun u k => inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2
        (F u k) (V u k) Gb
      let R := fun u k => inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      (∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (G u) ∧
        SolvesInwardSphericalHeat (J u) (source u) (G u)) ∧
      (∀ (u : ι) {M : ℕ} {Fphys : Fin (P u).count → ℕ → SlowProfile a}
        {Hphys : ℕ → InwardSmoothBackground a}, 0 < M →
        InwardPacketStage (P u) (p u) c M Fphys Hphys (D₁ u) →
        (∀ t ≥ a, ∀ y : UnitSphere, (Hphys 0).value (t, y) = (G u).value (t, y)) ∧
        ∀ k, (Hphys 0).chart ((P u).centers k) (P u).chart_pos
          (P u).chart_lt (P u).chart_inside = V u k 0) ∧
      (∀ n b, ∃ K ≥ (0 : ℝ), ∀ u m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
        ∀ t ≥ a, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m
            (fun s => (G u).value (s, x)) (Ici a) t) y| ≤
            K * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) ∧
      ∃ (ha₀ : 0 ≤ a)
        (hR : ∀ u k, RapidProfile a univ (R u k).representative),
        let F' := fun u k => inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ
          (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
            ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
        (∀ u k y q, (F' u k 1 - Fa u k 1) ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
        (∀ u k, nonresonantModes (IncidentLabels.P A) (IncidentLabels.d A) Λ (F' u k 2) = F' u k 2) ∧
        ∀ n j b : ℕ, ∃ K ≥ (0 : ℝ), ∀ u k (z : profileDomain a),
          (F' u k 1).jetSeminorm n j z ≤ K * D₁ u ^ 8 / (1 + z.val.1) ^ b ∧
          (F' u k 2).jetSeminorm n j z ≤ K * D₁ u ^ 8 / (1 + z.val.1) ^ b := by
  obtain ⟨L, hL, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  obtain ⟨T, hT, hsource⟩ := exists_globalFirstHeatSource_derivative_bounds
    (Nat.one_le_of_lt hN₀) (zero_lt_four.trans_le hΛ) C hC
  choose W hW hword using fun n => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B n
  obtain ⟨Q, hQ, hheat⟩ := exists_uniform_angularHeatAdjusted_jets
  let f := source
  have hapos : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  have hScale : 1 ≤ (Λ : ℝ) ^ 2 * N := by
    have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr))
      (Nat.one_le_cast.mpr (Nat.one_le_of_lt hN₀))
  have hf (u : ι) : ContDiff ℝ ∞ (Function.uncurry (f u)) :=
    contDiff_globalFirstHeatSource (P u).envelope_smooth (P u).radius_ge_one (hD u)
  have hSrc (u : ι) := hsource (P u).geometry (P u).radius_ge_one (hD u)
    (P u).envelope_smooth (henv u) a hapos
  have hdec (u : ι) : HasScaledSphereSourceDecay (J u) a 1 (f u) := by
    intro w b
    refine ⟨T w.length 0 b, hT _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using
      hSrc u t ht w.length 0 b 0 le_rfl w le_rfl y
  choose U hU hUi g hg hvalue hjets using fun u =>
    hheat (P u).radius_ge_one (hD₁ u) hapos ha.2 (hf u) (P u).correction_smooth (hdec u)
  let G (u : ι) : InwardSmoothBackground a := ⟨g u, hg u⟩
  have hrule (u : ι) : inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (f u) (G u) :=
    ⟨U u, hU u, hUi u, hvalue u⟩
  have hSphere (n b : ℕ) : ∃ K ≥ (0 : ℝ), ∀ u m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
      ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m
          (fun s => (G u).value (s, x)) (Ici a) t) y| ≤
          K * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b := by
    let M (m : ℕ) := max (W (n + 2 * (m - 1))) (T (n + 2 * max 1 m) m (b + 2))
    have hM (m : ℕ) : 0 ≤ M m := (hW _).trans (le_max_left _ _)
    obtain ⟨K, hK, hKle⟩ := finite_jet_budget n 0 (fun m _ => Q m b * M m)
      (fun m _ => mul_nonneg (hQ m b) (hM m))
    refine ⟨K, hK, fun u m w hw t ht y => ?_⟩
    have ht₀ := hapos.trans ht
    have hEq : (fun x : UnitSphere => iteratedDerivWithin m (fun s => (G u).value (s, x)) (Ici a) t) =
        (fun x : UnitSphere => iteratedDerivWithin m
          (fun s => angularHeatAdjusted (J u) (D₁ u) a (f u) (P u).correction (U u) s x) (Ici a) t) :=
      funext fun x => iteratedDerivWithin_congr (fun s hs => hvalue u s hs x) ht
    rw [hEq]
    refine (hjets u m n b (M m) (hM m) ?_ ?_ w (by omega) t ht y).trans ?_
    · intro v hv z
      exact (hword (n + 2 * (m - 1)) (P u).radius_ge_one hd hScale (P u).correction_smooth
        (fun k _ x => hcorr u k x) v hv z).trans (le_max_left _ _)
    · intro k hk v hv s hs z
      exact (hSrc u s hs _ _ (b + 2) k hk v hv z).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (hapos.trans hs)) _)))
    · rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (hKle m (by omega) 0 le_rfl) _ _ hK
      · split
        · exact le_rfl
        · exact one_le_pow₀ (hD₁ u)
      · split
        · positivity
        · exact zero_le_one
  refine ⟨G, fun u => ⟨hrule u, ?_⟩, ?_, hSphere, ?_⟩
  · have hb : 1 ≤ D₁ u ^ 2 := one_le_pow₀ (hD₁ u)
    exact inward_adjusted_heat_rule_solves (P u).correction_smooth
      (zero_lt_one.trans_le (P u).radius_ge_one) hapos hb zero_lt_one hb
      0 (f u) (G u) (hf u) (hdec u) (hrule u)
  · intro u M Fphys Hphys hM hstage
    exact hstage.first_heat_eq_adjusted hM (hD u) (hs u) (G u) (hrule u)
  let I := Σ u : ι, Fin (P u).count
  let V (x : I) : ℕ → SlowProfile a := fun _ =>
    (G x.1).chart ((P x.1).centers x.2) (P x.1).chart_pos (P x.1).chart_lt (P x.1).chart_inside
  have hv₀ (x : I) (m : ℕ) (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) :
      V x m z q = 0 := inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (G x.1).smooth z hq
  have hV (n j b : ℕ) : ∃ K ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
      (V x 0).jetSeminorm n j z ≤ K * D₁ x.1 ^ 2 / (1 + z.val.1 / D₁ x.1 ^ 2) ^ b := by
    obtain ⟨K, hK, hKle⟩ := hSphere n b
    refine ⟨L n * K, mul_nonneg (hL n) hK, fun x z => ?_⟩
    let W (t : ℝ) := K * D₁ x.1 ^ 2 / (1 + t / D₁ x.1 ^ 2) ^ b
    have hW₀ (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
      have ht₀ := hapos.trans ht
      dsimp only [W]
      positivity
    refine (hchart (hD x.1) (hJ x.1) ((P x.1).centers x.2) (G x.1).smooth
      (fun _ _ _ => rfl) W hW₀ n j (hKle x.1) z).trans_eq ?_
    dsimp only [W]
    rw [← mul_div_assoc, ← mul_assoc]
  let Amp (m : ℕ) := |245760 / ((Λ : ℝ) ^ 2 * N)| * C m
  have hAmp₀ (m : ℕ) : 0 ≤ Amp m := mul_nonneg (abs_nonneg _) (hC m)
  have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ ((P x.1).envelope x.2)) y‖ ≤ Amp m := by
    have he : incidentAmplitude N Λ ((P x.1).envelope x.2) =
        fun y => (245760 / ((Λ : ℝ) ^ 2 * N)) • (P x.1).envelope x.2 y := by
      funext y
      simp only [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (henv x.1 x.2 m y) (abs_nonneg _)
  have hq (x : I) := hquarter x.1 x.2
  obtain ⟨hR, htrace, hnonres, hbound⟩ := exists_weighted_jetSeminorm_inward_step_two
    (D₁ := fun x : I => D₁ x.1) hN₀ hΛ ha (fun x => hD₁ x.1)
    (fun x => (P x.1).envelope_smooth x.2) (fun x => (P x.1).envelope_compact x.2)
    Amp hAmp₀ hAmp hq ℓ c (fun x => p x.1 x.2) V hv₀ hV
  refine ⟨hapos, fun u k => hR ⟨u, k⟩,
    fun u k => htrace ⟨u, k⟩, fun u k => hnonres ⟨u, k⟩, fun n j b => ?_⟩
  obtain ⟨K, hK, hKbound⟩ := hbound n j b
  exact ⟨K, hK, fun u k => hKbound ⟨u, k⟩⟩

end PhysicalPacketStep

/-- A common late start gives both the exact first-source identity and the
quarter bound needed by the order-two chart transport, uniformly over
smooth incident envelopes valued in the unit interval. -/
theorem exists_inward_adjusted_step_start {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ a₀ ∈ Ico (1 / 2 : ℝ) 1, ∀ {a : ℝ}, a₀ ≤ a →
      ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc 0 1) →
        (∀ s > a, ∀ w, incidentHeatSource N Λ lam s w 0 =
          slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
            (incidentVelocity N Λ) (angularDamping N Λ) s w) ∧
        ∀ (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
          |angularTemporal N r * incidentAmplitude N Λ lam y *
            burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4 := by
  obtain ⟨δs, hδs, _, hdiag⟩ := exists_incident_heat_source_common_slab hN hΛ
  obtain ⟨δq, hδq, hquarter⟩ := exists_incident_line_quarter_slab hΛ hN
  let a₀ := max (1 / 2) (max (1 - δs) (1 - δq))
  refine ⟨a₀, ⟨le_max_left _ _, max_lt (by norm_num)
    (max_lt (sub_lt_self _ hδs) (sub_lt_self _ hδq))⟩, ?_⟩
  intro a ha lam hlam hrange
  have hSourceStart : 1 - δs ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hQuarterStart : 1 - δq ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  exact ⟨fun s hs w => ((hdiag lam hlam hrange).1 (s, w) 0 (hSourceStart.trans hs.le)).1,
    hquarter a hQuarterStart lam hrange⟩

/-- The physical first heat bounds supply an ambient background obeying the
degree-zero adjusted heat rule. Their mixed estimates are retained on the
background itself, with the scale cost only for zero time derivatives. -/
theorem exists_inward_adjusted_background_of_physical_data {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ a₀ ∈ Ico (0 : ℝ) 1, ∃ C : ℕ → ℕ → ℕ → ℝ, (∀ L m b, 0 ≤ C L m b) ∧
      ∀ {ε J d c : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d → 1 ≤ c →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        d ≤ D → 120 * D ≤ D₁ → D₁ ≤ J → a₀ ≤ a →
        ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
          AngularPacketGeometry (D / J) (d / J) p S →
          ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam target : Space → ℝ},
            ContDiff ℝ ∞ lam → ContDiff ℝ ∞ target →
            (∀ x, lam x ∈ Icc 0 1) →
            (∀ x, (∀ i, ∀ q ∈ S i, d / 10 ≤ dist x (J • (q : Space))) → lam x = 0) →
            (∀ i, (∫ x : PhysicalSphere J in
              angularCell (fun k => sphereDilation (zero_lt_one.trans_le hJ) (p k)) i,
                target (x : Space) ∂physicalSphereProb (zero_lt_one.trans_le hJ)) = 0) →
            (∀ (m : ℕ) (x : Space), ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (d⁻¹) ^ m ∧
              ‖iteratedFDeriv ℝ m (fun y => c * target y) x‖ ≤ B m * (d⁻¹) ^ m) →
            let f := globalFirstHeatSource N Λ p (fun i => frameChartEnvelope (p i) J D lam) hJ hD
            ∃ G : InwardSmoothBackground a,
              inward_adjusted_heat_rule J D₁ (fun z => target (J • z)) 0 f G ∧
              SolvesInwardSphericalHeat J f G ∧
              ∀ L m b (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                |scaledSphereWord J w (fun x => iteratedDerivWithin m
                  (fun s => G.value (s, x)) (Ici a) t) y| ≤
                  C L m b * (if m = 0 then D₁ ^ 2 else 1) * ((1 + t / D₁ ^ 2) ^ b)⁻¹ := by
  obtain ⟨a₀, ha₀, ha₀', _, _, _, _, _, _, C, hC, hheat⟩ :=
    exists_inward_first_heat_bounds hN hΛ B hB
  refine ⟨a₀, ⟨ha₀, ha₀'⟩, C, hC, ?_⟩
  intro ε J d c hε hε₁ hd hc D D₁ a hdD hDD₁ hD₁J hstart n hn p S hgeom hJ hD
    lam target hlam htarget hrange hfar hmean hphysical f
  obtain ⟨_, _, U, hU, hUi, _, ⟨g, hg, hval⟩, hsolve, _, _, hjets, _⟩ :=
    hheat hε hε₁ hd hc hdD hDD₁ hD₁J hstart hn hgeom hJ hD hlam htarget
      hrange hfar hmean hphysical
  refine ⟨⟨g, hg⟩, ⟨U, hU, hUi, hval⟩, ?_, ?_⟩
  · intro t y
    have h := (hsolve t t.property y).congr (fun s hs => hval s hs y) (hval t t.property y)
    rw [← funext (hval t t.property)] at h
    exact h
  · intro L m b w hw t ht y
    change |scaledSphereWord J w (fun x => iteratedDerivWithin m
      (fun s => g (s, x)) (Ici a) t) y| ≤ _
    rw [show (fun x : UnitSphere => iteratedDerivWithin m (fun s => g (s, x)) (Ici a) t) =
      (fun x : UnitSphere => iteratedDerivWithin m (fun s =>
        angularHeatAdjusted J D₁ a f (fun z => target (J • z)) U s x) (Ici a) t) from
        funext fun x => iteratedDerivWithin_congr (fun s hs => hval s hs x) ht]
    exact hjets L m b w hw t ht y

end NLW

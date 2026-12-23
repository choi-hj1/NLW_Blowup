module

public import NLW.Angular.InwardResonanceBounds
public import NLW.Angular.InwardResonanceTransport

import NLW.Angular.InwardFactorBounds
import NLW.Angular.InwardLogFast
import NLW.Angular.ProfileLinearBounds
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative inward resonant step

The earlier physical jets supply the known angular residual for characteristic
transport. The axial update is an algebraic primitive on the angular mean.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

private theorem inward_stage_update_eq {a : ℝ} {P d Λ i : ℕ}
    (F : ℕ → SlowProfile a)
    (h : nonresonantModes P d Λ (F (i - 1)) = F (i - 1)) :
    Function.update F (i - 1) (nonresonantModes P d Λ (F (i - 1))) = F := by
  rw [h]
  funext m
  by_cases hm : m = i - 1
  · subst m
    rw [Function.update_self]
  · rw [Function.update_of_ne hm]

private theorem slow_weight_univ_of_nonneg {a : ℝ} (z : profileDomain a)
    (hz : 0 ≤ z.val.1) (b s : ℕ) :
    profileSlowWeight univ b s z = (1 + z.val.1) ^ b := by
  rw [profileSlowWeight, Metric.infDist_zero_of_mem (mem_univ z.val.2),
    add_zero, one_pow, mul_one, abs_of_nonneg hz]

/-- The nonresonant degree-`i-1` potential and the earlier physical jets
control the actual angular transport correction at order `i ≥ 2`. The
correction has zero trace at the initial time and retains scale-one decay. -/
theorem exists_uniform_weighted_jetSeminorm_inward_angular_update
    {ι : Type*} {a D₁ : ι → ℝ} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardResonantKnownResidual A ℓ i (F u) (H u) (Gb u)
    (∀ u, profilePrincipal (inwardProfileOperators (a u) A.P A.d Λ) (F u 0) = 0) →
    (∀ u, nonresonantModes A.P A.d Λ (F u (i - 1)) = F u (i - 1)) →
    (∀ u m, m ≤ i - 2 → ∀ (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0) →
    (∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j,
        (F u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b) →
    (∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j,
        (H u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b) →
    ∃ hR : ∀ u, RapidProfile (a u) univ (R u).representative,
      let F' := fun u ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u)
        (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u))
      (∀ u y q, (F' u (i - 1) - Fa u (i - 1)) ⟨(a u, y), le_rfl, mem_univ _⟩ q = 0) ∧
      ∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
        (1 + z.val.1) ^ b * (F' u (i - 1) - Fa u (i - 1)).jetSeminorm n j z ≤
          C * D₁ u ^ (8 * (i - 1)) := by
  intro A Gb Fa R hIncident hnonres hH₀ hF hH
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  have hsource (n j b s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight univ b s z *
        (inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)).jetSeminorm n j z ≤
          C * D₁ u ^ (8 * (i - 1)) := by
    obtain ⟨CF, hCF, hFb⟩ := hF (n + 2) (j + 2) (2 * (i + 1) + b)
    obtain ⟨CH, hCH, hHb⟩ := hH (n + 2) (j + 1) (2 * (i + 1) + b)
    obtain ⟨C, hC, hbound⟩ :=
      exists_uniform_jetSeminorm_inwardKnownResonantResidual A.P_pos A.d_pos ℓ c F H hi ha₀ hD₁
        hIncident hH₀ n j b hCF hCH
        (fun u z m hm ↦ hFb u z m (by omega))
        (fun u z k hk w hw ↦ by rw [hnonres u]; exact hFb u z _ (by omega) k hk w hw) hHb
    refine ⟨C, hC, fun u z ↦ ?_⟩
    have hz := (ha₀ u).trans z.property.1
    have hweight : 0 < (1 + z.val.1) ^ b := by positivity
    rw [slow_weight_univ_of_nonneg z hz]
    have hjets := hbound u z
    rw [inward_stage_update_eq (F u) (hnonres u), ← mul_div_assoc] at hjets
    rw [mul_comm]
    exact (le_div_iff₀ hweight).mp hjets
  obtain ⟨hR, hinitial, hbounds⟩ :=
    exists_uniform_weighted_jetSeminorm_inward_resonant_correction (S := fun _ ↦ univ)
      hN hΛ ha hD₁ hlam hcompact B hAmp hquarter ℓ c hi F H hsource
  refine ⟨hR, hinitial, fun n j b ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbounds n j b 0
  refine ⟨C, hC, fun u z ↦ ?_⟩
  simpa only [slow_weight_univ_of_nonneg z ((ha₀ u).trans z.property.1)] using hbound u z

private theorem axial_label_symbol_eq_zero {P d Λ : ℕ} {q : WaveLattice}
    (hq : q ∈ meanOscillationModes) : latticeInwardSymbol P d Λ q = 0 := by
  have he : q.1 = 0 := hq.1
  simp [latticeInwardSymbol, planarNormSq, he, quadValue]

private theorem axial_mask_kappa_apply {a : ℝ} (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    kappaDerivation a (mask meanOscillationModes u) z q =
      mask meanOscillationModes (kappaDerivation a u) z q := by
  by_cases hq : q ∈ meanOscillationModes
  · rw [mask_apply, indicator_of_mem hq]
    change directionalDerivation (1, 0, 0) (mask meanOscillationModes u) z q = _
    rw [(mask meanOscillationModes u).directionalDerivation_apply_of_coefficient_eq (1, 0, 0) q
      (fun y ↦ u.representative y q) (fun y ↦ by
        rw [representative_apply, mask_apply, indicator_of_mem hq])]
    exact (directionalDerivation_apply (1, 0, 0) u z q).symm
  · rw [mask_apply, indicator_of_notMem hq]
    exact (mask meanOscillationModes u).directionalDerivation_apply_eq_zero (1, 0, 0) q
      (fun y ↦ by rw [mask_apply, indicator_of_notMem hq]) z

private theorem axial_mask_fast_apply {a : ℝ} (d : ℕ) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastAxialDerivation d (mask meanOscillationModes u) z q =
      mask meanOscillationModes (fastAxialDerivation d u) z q := by
  by_cases hq : q ∈ meanOscillationModes
  · rw [mask_apply, indicator_of_mem hq, fastAxialDerivation_apply, mask_apply,
      indicator_of_mem hq, ← fastAxialDerivation_apply]
  · rw [mask_apply, indicator_of_notMem hq, fastAxialDerivation_apply,
      mask_apply, indicator_of_notMem hq, mul_zero]

private theorem inward_axial_mask_residual_eq {a : ℝ} (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hnonres : nonresonantModes P d Λ (F (i - 1)) = F (i - 1))
    (hH : ∀ (y : profileDomain a) q, q ≠ 0 → H (i - 2) y q = 0)
    (hGb : ∀ (y : profileDomain a) q, q ≠ 0 → Gb (i - 2) y q = 0) :
    let O := inwardProfileOperators a P d Λ
    let L := logCoeff (kappa a) (profileVelocity O F H Gb)
    mask meanOscillationModes (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb) =
      mask meanOscillationModes
        (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * profileLaplacian O (F (i - 2)) -
          2 * kappaDerivation a (F (i - 2))) +
      kappaDerivation a (mask meanOscillationModes (L i)) +
      fastAxialDerivation d (mask meanOscillationModes (L (i + 1))) := by
  intro O L
  have hsub (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
      (u - v) z q = u z q - v z q := by
    change eval z (u - v) q = _
    rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]
  apply SlowProfile.ext
  intro z q
  simp only [SlowProfile.add_apply, axial_mask_kappa_apply, axial_mask_fast_apply, mask_apply]
  by_cases hq : q ∈ meanOscillationModes
  · have hq₀ : q ≠ 0 := fun he ↦ hq.2 (congrArg Prod.snd he)
    have hf (y : profileDomain a) : F (i - 1) y q = 0 := by
      rw [← hnonres, nonresonantModes_apply, indicator_of_notMem
        (show q ∉ {m | latticeInwardSymbol P d Λ m ≠ 0} from
          fun hm ↦ hm (axial_label_symbol_eq_zero hq))]
    have hLap : profileLaplacian O (profilePotential F H Gb (i - 2)) z q =
        profileLaplacian O (F (i - 2)) z q := by
      simp only [O, profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe, profilePotential,
        map_add, SlowProfile.add_apply, spatialDerivation₁, spatialDerivation₂,
        directionalDerivation_apply_eq_zero _
          (fun y ↦ directionalDerivation_apply_eq_zero _ (fun x ↦ hH x q hq₀) y),
        directionalDerivation_apply_eq_zero _
          (fun y ↦ directionalDerivation_apply_eq_zero _ (fun x ↦ hGb x q hq₀) y),
        zero_add]
    have hmix : profileMixed O (F (i - 1)) z q = 0 := by
      simp only [O, profileMixed, inwardProfileOperators, Derivation.coeFn_coe, two_mul,
        SlowProfile.add_apply, fastTemporalDerivation_apply, fastSpatialDerivation₁_apply,
        fastSpatialDerivation₂_apply, kappaDerivation, spatialDerivation₁, spatialDerivation₂,
        directionalDerivation_apply_eq_zero _ hf, mul_zero, add_zero]
    have hvel : profileVelocity O F H Gb i z q = (2 * kappaDerivation a (F (i - 2))) z q := by
      simp only [O, profileVelocity, ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega),
        profilePotential, inwardProfileOperators, Derivation.coeFn_coe, two_mul,
        SlowProfile.add_apply, map_add, fastAxialDerivation_apply, hf, kappaDerivation,
        directionalDerivation_apply_eq_zero _ (fun y ↦ hH y q hq₀),
        directionalDerivation_apply_eq_zero _ (fun y ↦ hGb y q hq₀), add_zero, zero_add, mul_zero]
    have hpr : profilePrincipal O (F i) z q = 0 := by
      change profilePrincipal (inwardProfileOperators a P d Λ) (F i) z q = 0
      rw [inward_profile_principal_apply, axial_label_symbol_eq_zero hq, Complex.ofReal_zero, zero_mul]
    have hforce : (if i = 2 then 2 * ell a ℓ else 0) z q = 0 := by
      split
      · rw [two_mul, SlowProfile.add_apply, ell_apply, latticeDelta, ite_eq_right hq₀,
          mul_zero, add_zero]
      · exact SlowProfile.zero_apply z q
    rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
    unfold profileResidualCoeff
    simp only [ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega), SlowProfile.add_apply, hsub,
      hpr, hmix, hforce, hvel, ← Algebra.smul_def, rat_smul_apply, hLap, zero_add, add_zero]
    change _ + kappaDerivation a (L i) z q + fastAxialDerivation d (L (i + 1)) z q - _ = _
    ring
  · simp only [indicator_of_notMem hq, add_zero]

private theorem inward_resonance_decay_le {x M : ℝ} (hx : 1 ≤ x) (hM : 0 ≤ M)
    {b B : ℕ} (hb : b ≤ B) : M / x ^ B ≤ M / x ^ b :=
  div_le_div_of_nonneg_left hM (pow_pos (zero_lt_one.trans_le hx) _) (pow_le_pow_right₀ hx hb)

private theorem inward_resonance_log_budget_nonneg (u n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget u n C := by
  unfold inwardLogBudget
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem jetSeminorm_axial_mask_residual_le
    {a : ℝ} (P d Λ : ℕ) (ℓ : ℝ) (c : ℕ → ℝ)
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hnonres : nonresonantModes P d Λ (F (i - 1)) = F (i - 1))
    (hH₀ : ∀ m ≤ i - 2, ∀ (y : profileDomain a) q, q ≠ 0 → H m y q = 0)
    (n j b : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D CF CH CG : ℝ} (hD : 1 ≤ D) (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG)
    (hF : ∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 2,
      (F m).jetSeminorm k w z ≤ CF * D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + b))
    (hH : ∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 1,
      (H m).jetSeminorm k w z ≤ CH * D ^ (8 * m + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * (i + 1) + b))
    (hGb : ∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 1,
      (radialVelocityCoeff a c ℓ m).jetSeminorm k w z ≤ CG * (1 + z.val.1) ^ m) :
    let O := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + CG
    (mask meanOscillationModes (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb)).jetSeminorm n j z ≤
      (3 * CF + inwardLogBudget i (n + 1) C + |(d : ℝ)⁻¹| * inwardLogBudget (i + 1) n C) *
        (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ b) := by
  intro O Gb C
  let W := D ^ (8 * (i - 1)) / (1 + z.val.1) ^ b
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have ht : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  have htD : 1 ≤ 1 + z.val.1 / D ^ 2 :=
    le_add_of_nonneg_right (div_nonneg hz (sq_nonneg _))
  have hnot : (0 : WaveLattice) ∉ meanOscillationModes := fun h ↦ h.2 rfl
  have hrad (m : ℕ) (y : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) :
      Gb m y q = 0 := by
    rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]
  have hlog (u : ℕ) (hu : u ≤ i + 1) (k : ℕ) (hk : k ≤ n + 1) (w : ℕ) (hw : w ≤ j + 1) :
      (mask meanOscillationModes (L u)).jetSeminorm k w z ≤ inwardLogBudget u k C * W := by
    let H' := truncateProfile (i - 1) H
    have hagree (m : ℕ) (hm : m ≤ i - 2) : H' m = H m := by
      change truncateProfile (i - 1) H m = H m
      rw [truncateProfile, ite_eq_left (show m < i - 1 by omega)]
    have hjoint (m : ℕ) (y : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : H' m y q = 0 := by
      by_cases hm : m ≤ i - 2
      · rw [hagree m hm, hH₀ m hm y q hq]
      · change (truncateProfile (i - 1) H m) y q = 0
        rw [truncateProfile, ite_eq_right (show ¬m < i - 1 by omega), SlowProfile.zero_apply]
    have hL : L u = logCoeff (kappa a) (profileVelocity O F H' Gb) u := by
      apply logCoeff_eq_of_agree_below (kappa a) (by simp [profileVelocity]) (by simp [profileVelocity])
      intro m hm
      unfold profileVelocity
      by_cases h₂ : 2 ≤ m
      · simp only [ite_eq_left h₂, profilePotential, hagree (m - 2) (by omega)]
      · simp only [ite_eq_right h₂]
    obtain ⟨hfast, hslow, _⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F H' 0
      u k w b z hz hD hCF hCH (CG := CG / 2) (by positivity)
      (fun m hm r hr p hp ↦ (hF m (by omega) r (by omega) p (by omega)).trans
        (inward_resonance_decay_le ht (by positivity) (by omega)))
      (fun m hm r hr ↦ (hagree m (by omega)).symm ▸
        (hH m (by omega) r (by omega) w hw).trans
          (inward_resonance_decay_le htD (by positivity) (by omega)))
      (fun m _ r _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; positivity)
    have hbudget : 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * (CG / 2) = C := by
      dsimp only [C]
      ring
    simp only [hbudget] at hfast hslow
    have hr (m : ℕ) (hm : m < u) (r : ℕ) (hr : r ≤ k) :
        (inwardVelocityFactor O F H' Gb m .radial).jetSeminorm r w z ≤
          C * (1 + z.val.1) ^ (m - 2) := by
      by_cases h₂ : 2 ≤ m
      · simp only [O, Gb, inwardVelocityFactor, profileVelocity, Pi.zero_apply, map_zero, mul_zero,
          ite_self, zero_add, profilePotential, add_zero, ite_eq_left h₂, inwardProfileOperators,
          Derivation.coeFn_coe, two_mul_kappaDerivation_radialPotentialCoeff]
        refine (hGb (m - 2) (by omega) r (hr.trans hk) w hw).trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ m .radial
          (show m < InwardFactor.minOrder .radial from Nat.lt_of_not_ge h₂), jetSeminorm_zero]
        positivity
    rw [hL]
    refine (jetSeminorm_mask_inward_logCoeff_le meanOscillationModes hnot O F H' Gb u k w b z hz
      hD hC hfast hslow hr
      (inwardVelocityFactor_apply_eq_zero_of_radialPotential P d Λ F H' c ℓ hjoint)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) (by positivity))
      (inward_resonance_log_budget_nonneg u k hC)
  have hprev (k : ℕ) (hk : k ≤ n + 2) :
      (F (i - 2)).jetSeminorm k j z ≤ CF * W := by
    refine (hF _ (by omega) k hk j (by omega)).trans
      ((inward_resonance_decay_le ht (by positivity) (show b ≤ 2 * (i + 1) + b by omega)).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) hCF) (by positivity)
  let f := F (i - 2)
  have hlin : (mask meanOscillationModes (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) *
      profileLaplacian O f - 2 * kappaDerivation a f)).jetSeminorm n j z ≤ (3 * CF) * W := by
    refine (jetSeminorm_mask_le _ _ n j z).trans ?_
    rw [sub_eq_add_neg, show -(2 * kappaDerivation a f) = (-2 : ℚ) • kappaDerivation a f by
      rw [show (-2 : ℚ) = -(2 : ℚ) by rfl, neg_smul, Algebra.smul_def, map_ofNat]]
    refine (jetSeminorm_add_le _ _ n j z).trans ?_
    rw [jetSeminorm_rat_smul, show ‖((-2 : ℚ) : ℂ)‖ = 2 by norm_num]
    refine (add_le_add ((jetSeminorm_inward_half_profileLaplacian_le P d Λ f n j z).trans
      (hprev (n + 2) le_rfl)) (mul_le_mul_of_nonneg_left
        ((jetSeminorm_kappaDerivation_le f n j z).trans (hprev (n + 1) (by omega))) zero_le_two)).trans_eq ?_
    ring
  have hκ := (jetSeminorm_kappaDerivation_le (mask meanOscillationModes (L i)) n j z).trans
    (hlog i (by omega) (n + 1) le_rfl j (by omega))
  have hx := (jetSeminorm_fastAxialDerivation_le d (mask meanOscillationModes (L (i + 1))) n j z).trans
    (mul_le_mul_of_nonneg_left (hlog (i + 1) le_rfl n (by omega) (j + 1) le_rfl) (abs_nonneg _))
  rw [inward_axial_mask_residual_eq P d Λ ℓ F H Gb hi hnonres (hH₀ _ le_rfl) (hrad _)]
  refine (jetSeminorm_add_le _ _ n j z).trans ((add_le_add
    ((jetSeminorm_add_le _ _ n j z).trans (add_le_add hlin hκ)) hx).trans_eq ?_)
  ring

/-- The algebraic correction at the nonzero axial modes retains scale-one
decay at order `i ≥ 2`. Joint heat modes do not contribute to the linear
axial projection. Their logarithmic products are paid for by an oscillatory
factor, and the axial primitive costs one lattice weight. -/
theorem exists_uniform_weighted_jetSeminorm_inward_axial_update
    {ι : Type*} {a D₁ : ι → ℝ} {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d)
    (ha : ∀ u, 0 ≤ a u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u))
    (hAngular : ∀ u (z : profileDomain (a u)) q, q.1 = 0 → F u 0 z q = 0)
    (hIncident : ∀ u, profilePrincipal (inwardProfileOperators (a u) P d Λ) (F u 0) = 0)
    (hnonres : ∀ u, nonresonantModes P d Λ (F u (i - 1)) = F u (i - 1))
    (hH₀ : ∀ u m, m ≤ i - 2 → ∀ (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0)
    (hF : ∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j,
        (F u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b)
    (hH : ∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j,
        (H u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b)
    (n j b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u (z : profileDomain (a u)),
      (1 + z.val.1) ^ b *
        (inwardAxialPotentialUpdate P d Λ i (F u) (H u) (radialPotentialCoeff (a u) c ℓ)
          (i - 1) - F u (i - 1)).jetSeminorm n j z ≤ K * D₁ u ^ (8 * (i - 1)) := by
  obtain ⟨CF, hCF, hFb⟩ := hF (n + 2) (j + 1 + 2) (2 * (i + 1) + b)
  obtain ⟨CH, hCH, hHb⟩ := hH (n + 2) (j + 1 + 1) (2 * (i + 1) + b)
  let R (m : ℕ) : ℝ :=
    |c (m / 2 + 1) * ℓ ^ (m / 2 + 1)| * (1 + (m / 2 : ℕ) : ℝ) ^ (n + 1)
  let CG := ∑ m ∈ Finset.range (i - 1), R m
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun m _ ↦ by dsimp only [R]; positivity
  let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + CG
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let K := 3 * CF + inwardLogBudget i (n + 1) C + |(d : ℝ)⁻¹| * inwardLogBudget (i + 1) n C
  have hK : 0 ≤ K := by
    have h₁ := inward_resonance_log_budget_nonneg i (n + 1) hC
    have h₂ := inward_resonance_log_budget_nonneg (i + 1) n hC
    dsimp only [K]
    positivity
  refine ⟨(d : ℝ) / 2 * K, by positivity, fun u z ↦ ?_⟩
  let Gb := radialPotentialCoeff (a u) c ℓ
  let O := inwardProfileOperators (a u) P d Λ
  let V := mask meanOscillationModes (profileResidualCoeff O (kappa (a u)) (ell (a u) ℓ) i
    (F u) (H u) Gb)
  have hz := (ha u).trans z.property.1
  have hGb₀ (y : profileDomain (a u)) (q : WaveLattice) (hq : q ≠ 0) :
      Gb (i - 2) y q = 0 := by
    rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]
  have hg (m : ℕ) (hm : m ≤ i - 2) (k : ℕ) (hk : k ≤ n + 1) (w : ℕ) :
      (radialVelocityCoeff (a u) c ℓ m).jetSeminorm k w z ≤ CG * (1 + z.val.1) ^ m := by
    refine (jetSeminorm_radialVelocityCoeff_poly_le c ℓ m k w z hz).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ R m := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hk) (abs_nonneg _)
      _ ≤ CG := Finset.single_le_sum (f := R)
        (fun m _ ↦ by dsimp only [R]; positivity) (Finset.mem_range.mpr (by omega))
  have hV : V.jetSeminorm n (j + 1) z ≤ K * (D₁ u ^ (8 * (i - 1)) / (1 + z.val.1) ^ b) :=
    jetSeminorm_axial_mask_residual_le P d Λ ℓ c (F u) (H u) hi (hnonres u) (hH₀ u)
      n (j + 1) b z hz (hD₁ u) hCF hCH hCG (hFb u z) (hHb u z) (fun m hm k hk w _ ↦ hg m hm k hk w)
  rw [inwardAxialPotentialUpdate_eq_add_axial_residual_primitive hP hd ℓ (F u) (H u) Gb hi
    (hAngular u) (hIncident u) (hH₀ u _ le_rfl) hGb₀, add_sub_cancel_left]
  change (1 + z.val.1) ^ b * (radialPrimitive d V).jetSeminorm n j z ≤ _
  have hweight : 0 < (1 + z.val.1) ^ b := by positivity
  have hweighted : (1 + z.val.1) ^ b * V.jetSeminorm n (j + 1) z ≤ K * D₁ u ^ (8 * (i - 1)) := by
    rw [mul_comm]
    exact (le_div_iff₀ hweight).mp (by simpa only [mul_div_assoc] using hV)
  refine (mul_le_mul_of_nonneg_left (jetSeminorm_radialPrimitive_le d V n j z) hweight.le).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hweighted (by positivity)

private theorem jetSeminorm_le_add_update_jets {a : ℝ} (g f f' : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    f'.jetSeminorm n j z ≤
      g.jetSeminorm n j z + (f - g).jetSeminorm n j z + (f' - f).jetSeminorm n j z := by
  have he : g + (f - g) + (f' - f) = f' := by abel
  calc
    _ = (g + (f - g) + (f' - f)).jetSeminorm n j z :=
      congrArg (fun v : SlowProfile a ↦ v.jetSeminorm n j z) he.symm
    _ ≤ _ := (jetSeminorm_add_le (g + (f - g)) (f' - f) n j z).trans
      (add_le_add (jetSeminorm_add_le g (f - g) n j z) le_rfl)

/-- The actual degree-`i-1` coefficient of the inward successor has
scale-one decay and scale cost `D₁^(8*(i-1))` for every slow jet and lattice
weight. The input at that degree is the previously computed nonresonant
part. The result controls the completed coefficient and includes the
homogeneous initial condition for its angular correction. -/
theorem exists_uniform_weighted_jetSeminorm_inward_resonant_successor_at_pred
    {ι : Type*} {a D₁ : ι → ℝ} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardResonantKnownResidual A ℓ i (F u) (H u) (Gb u)
    (∀ u (z : profileDomain (a u)) q, q.1 = 0 → F u 0 z q = 0) →
    (∀ u, profilePrincipal (inwardProfileOperators (a u) A.P A.d Λ) (F u 0) = 0) →
    (∀ u, nonresonantModes A.P A.d Λ (F u (i - 1)) = F u (i - 1)) →
    (∀ u m, m ≤ i - 2 → ∀ (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0) →
    (∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j,
        (F u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b) →
    (∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j,
        (H u m).jetSeminorm k w z ≤ C * D₁ u ^ (8 * m + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b) →
    ∃ hR : ∀ u, RapidProfile (a u) univ (R u).representative,
      let F' := fun u ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u)
        (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u))
      (∀ u y q, (F' u (i - 1) - Fa u (i - 1)) ⟨(a u, y), le_rfl, mem_univ _⟩ q = 0) ∧
      ∀ n j b : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ u (z : profileDomain (a u)),
        (1 + z.val.1) ^ b * (F' u (i - 1)).jetSeminorm n j z ≤ K * D₁ u ^ (8 * (i - 1)) := by
  intro A Gb Fa R hAngular hIncident hnonres hH₀ hF hH
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  obtain ⟨hR, hinitial, htransport⟩ := exists_uniform_weighted_jetSeminorm_inward_angular_update
    hN hΛ ha hD₁ hlam hcompact B hAmp hquarter ℓ c hi F H hIncident hnonres hH₀ hF hH
  refine ⟨hR, hinitial, fun n j b ↦ ?_⟩
  obtain ⟨CF, hCF, hprev⟩ := hF n j b
  obtain ⟨CA, hCA, haxial⟩ := exists_uniform_weighted_jetSeminorm_inward_axial_update
    A.P_pos A.d_pos ha₀ hD₁ ℓ c hi F H hAngular hIncident hnonres hH₀ hF hH n j b
  obtain ⟨CT, hCT, hangular⟩ := htransport n j b
  refine ⟨CF + CA + CT, by positivity, fun u z ↦ ?_⟩
  let g := F u (i - 1)
  let f := Fa u (i - 1)
  let f' := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u)
    (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u) (hquarter u) (ha₀ u) (hR u))
    (i - 1)
  let W := (1 + z.val.1) ^ b
  have hz := (ha₀ u).trans z.property.1
  have hW : 0 < W := by dsimp only [W]; positivity
  have hprev' : W * g.jetSeminorm n j z ≤ CF * D₁ u ^ (8 * (i - 1)) := by
    rw [mul_comm]
    exact (le_div_iff₀ hW).mp (hprev u z _ (by omega) n le_rfl j le_rfl)
  change W * f'.jetSeminorm n j z ≤ _
  refine (mul_le_mul_of_nonneg_left (jetSeminorm_le_add_update_jets g f f' n j z) hW.le).trans ?_
  simp only [mul_add, add_mul]
  exact add_le_add (add_le_add hprev' (haxial u z)) (hangular u z)

end

end NLW

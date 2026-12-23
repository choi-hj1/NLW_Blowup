module

public import NLW.Angular.InwardRealization
public import NLW.Angular.FirstNonresonant
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.InwardPhysicalHistory
import NLW.Angular.InwardFirstPhysical

/-! # Incident jets on closed slabs with varying lower endpoints -/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

private def earlierProfilePoint {b a : ℝ} (hba : b ≤ a)
    (z : profileDomain a) : profileDomain b :=
  ⟨z.val, hba.trans z.property.1, z.property.2⟩

private theorem profileDomain_subset_of_le {b a : ℝ} (hba : b ≤ a) :
    profileDomain a ⊆ profileDomain b :=
  fun _ hz => ⟨hba.trans hz.1, hz.2⟩

private theorem representative_eqOn_of_apply_eq {b a : ℝ} (hba : b ≤ a)
    {u : SlowProfile a} {v : SlowProfile b}
    (h : ∀ (z : profileDomain a) q, u z q = v (earlierProfilePoint hba z) q) :
    EqOn u.representative v.representative (profileDomain a) := by
  intro z hz
  funext q
  exact (u.representative_apply ⟨z, hz⟩ q).trans
    ((h ⟨z, hz⟩ q).trans (v.representative_apply (earlierProfilePoint hba ⟨z, hz⟩) q).symm)

private theorem jetSeminorm_eq_of_apply_eq {b a : ℝ} (hba : b ≤ a)
    {u : SlowProfile a} {v : SlowProfile b}
    (h : ∀ (z : profileDomain a) q, u z q = v (earlierProfilePoint hba z) q)
    (n j : ℕ) (z : profileDomain a) :
    u.jetSeminorm n j z = v.jetSeminorm n j (earlierProfilePoint hba z) := by
  unfold jetSeminorm profileJetSeminorm
  apply tsum_congr
  intro q
  rw [profile_jet_eq_of_eqOn (representative_eqOn_of_apply_eq hba h) n z.property q]
  rw [iteratedFDerivWithin_subset (profileDomain_subset_of_le hba)
    (uniqueDiffOn_profile_domain a) (uniqueDiffOn_profile_domain b)
    ((v.locallyRapid_representative.contDiffOn q).of_le (by simp)) z.property]
  rfl

private theorem directional_apply_eq_of_apply_eq {b a : ℝ} (hba : b ≤ a)
    {u : SlowProfile a} {v : SlowProfile b}
    (h : ∀ (z : profileDomain a) q, u z q = v (earlierProfilePoint hba z) q)
    (w : ProfilePoint) (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation w u z q = directionalDerivation w v (earlierProfilePoint hba z) q := by
  rw [directionalDerivation_apply, directionalDerivation_apply]
  have hz : UniqueDiffWithinAt ℝ (profileDomain a) z.val :=
    uniqueDiffOn_profile_domain a z.val z.property
  have he : EqOn (fun y => u.representative y q) (fun y => v.representative y q)
      (profileDomain a) :=
    fun y hy => congrFun (representative_eqOn_of_apply_eq hba h hy) q
  rw [fderivWithin_congr' he z.property]
  rw [fderivWithin_subset (profileDomain_subset_of_le hba) hz
    ((v.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z.val
      (profileDomain_subset_of_le hba z.property))]
  rfl

private theorem initialProfile_qIn_eq {N Λ : ℕ} {b a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (hba : b ≤ a)
    (p : InitialProfile b A lam) (p' : InitialProfile a A lam)
    (z : profileDomain a) (q : WaveLattice) :
    p'.qIn z q = p.qIn (earlierProfilePoint hba z) q :=
  (p'.qIn_apply z q).trans (p.qIn_apply (earlierProfilePoint hba z) q).symm

private theorem initialProfile_F0_eq {N Λ : ℕ} {b a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (hba : b ≤ a)
    (p : InitialProfile b A lam) (p' : InitialProfile a A lam)
    (z : profileDomain a) (q : WaveLattice) :
    p'.F0 z q = p.F0 (earlierProfilePoint hba z) q := by
  rw [p'.F0_eq, p.F0_eq, radialPrimitive_apply, radialPrimitive_apply]
  exact congrArg (fun f => latticeRadialPrimitive A.d f q)
    (funext (initialProfile_qIn_eq hba p p' z))

private theorem initialProfile_F1Nonresonant_eq {N Λ : ℕ} {b a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (hba : b ≤ a)
    (p : InitialProfile b A lam) (p' : InitialProfile a A lam)
    (z : profileDomain a) (q : WaveLattice) :
    p'.F1Nonresonant z q = p.F1Nonresonant (earlierProfilePoint hba z) q := by
  let z₀ := earlierProfilePoint hba z
  have hq : eval z p'.qIn = eval z₀ p.qIn :=
    RapidSeries.ext (initialProfile_qIn_eq hba p p' z)
  have hf (w : ProfilePoint) (m : WaveLattice) :
      directionalDerivation w p'.F0 z m = directionalDerivation w p.F0 z₀ m :=
    directional_apply_eq_of_apply_eq hba (initialProfile_F0_eq hba p p') w z m
  have ht : eval z (fastTemporalDerivation A.P (kappaDerivation a p'.F0)) =
      eval z₀ (fastTemporalDerivation A.P (kappaDerivation b p.F0)) := by
    apply RapidSeries.ext
    intro m
    change fastTemporalDerivation A.P (kappaDerivation a p'.F0) z m =
      fastTemporalDerivation A.P (kappaDerivation b p.F0) z₀ m
    rw [fastTemporalDerivation_apply, fastTemporalDerivation_apply]
    exact congrArg (_ * ·) (hf (1, 0) m)
  have hx : eval z (fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p'.F0)) =
      eval z₀ (fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ b p.F0)) := by
    apply RapidSeries.ext
    intro m
    change fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p'.F0) z m =
      fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ b p.F0) z₀ m
    rw [fastSpatialDerivation₁_apply, fastSpatialDerivation₁_apply]
    exact congrArg (_ * ·) (hf (0, (1, 0)) m)
  have hy : eval z (fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p'.F0)) =
      eval z₀ (fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ b p.F0)) := by
    apply RapidSeries.ext
    intro m
    change fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p'.F0) z m =
      fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ b p.F0) z₀ m
    rw [fastSpatialDerivation₂_apply, fastSpatialDerivation₂_apply]
    exact congrArg (_ * ·) (hf (0, (0, 1)) m)
  have ha : eval z (fastAxialDerivation A.d p'.qIn) =
      eval z₀ (fastAxialDerivation A.d p.qIn) := by
    apply RapidSeries.ext
    intro m
    change fastAxialDerivation A.d p'.qIn z m = fastAxialDerivation A.d p.qIn z₀ m
    rw [fastAxialDerivation_apply, fastAxialDerivation_apply, initialProfile_qIn_eq hba p p']
  have hk : eval z (kappa a) = eval z₀ (kappa b) := by
    apply RapidSeries.ext
    intro m
    change kappa a z m = kappa b z₀ m
    rw [kappa_apply, kappa_apply]
    rfl
  have hforcing : eval z (firstInwardForcing A.P A.d Λ p'.F0 p'.qIn) =
      eval z₀ (firstInwardForcing A.P A.d Λ p.F0 p.qIn) := by
    simp only [firstInwardForcing, profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
      two_mul, map_add, map_sub, map_mul, map_pow, hq, ht, hx, hy, ha, hk]
  rw [p'.F1Nonresonant_apply, p.F1Nonresonant_apply]
  exact congrArg (fun f : RapidSeries => -f q / (latticeInwardSymbol A.P A.d Λ q : ℂ)) hforcing

/-- Changing the lower endpoint preserves every jet of the canonical incident
velocity and its two input potentials at each common point of the closed slabs. -/
theorem InitialProfile.incident_jetSeminorm_eq_of_le {N Λ : ℕ} {b a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (hba : b ≤ a)
    (p : InitialProfile b A lam) (p' : InitialProfile a A lam)
    (n j : ℕ) (z : profileDomain a) :
    let z₀ : profileDomain b := ⟨z.val, hba.trans z.property.1, z.property.2⟩
    p'.qIn.jetSeminorm n j z = p.qIn.jetSeminorm n j z₀ ∧
      p'.F0.jetSeminorm n j z = p.F0.jetSeminorm n j z₀ ∧
      p'.F1Nonresonant.jetSeminorm n j z = p.F1Nonresonant.jetSeminorm n j z₀ := by
  exact ⟨jetSeminorm_eq_of_apply_eq hba (initialProfile_qIn_eq hba p p') n j z,
    jetSeminorm_eq_of_apply_eq hba (initialProfile_F0_eq hba p p') n j z,
    jetSeminorm_eq_of_apply_eq hba (initialProfile_F1Nonresonant_eq hba p p') n j z⟩

/-- A common earlier slab gives a single bound for each weighted jet order
of the incident inputs on every later slab. The distance is measured from
the support of the initial envelope. -/
theorem exists_uniform_weighted_firstInwardInput_jets_varying_start
    {ι : Type*} {N Λ : ℕ} {b : ℝ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {lam : ι → ℝ × ℝ → ℝ}
    (p₀ : ∀ u, InitialProfile b (incidentLabels hN hΛ) (lam u))
    (hb : 1 / 2 ≤ b) (hlam : ∀ u, ContDiff ℝ ∞ (lam u))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAmp : ∀ u m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ B m)
    (hq : ∀ u (k : AngularIndex N), ∀ t ≥ b, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (n j l s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ι → ℝ) (_ : ∀ u, b ≤ a u)
      (p : ∀ u, InitialProfile (a u) (incidentLabels hN hΛ) (lam u))
      (u : ι) (z : profileDomain (a u)),
      (p u).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(l : ℤ)) ∧
      profileSlowWeight (tsupport (lam u)) l s z * (p u).F0.jetSeminorm n j z ≤ C ∧
      profileSlowWeight (tsupport (lam u)) l s z * (p u).F1Nonresonant.jetSeminorm n j z ≤ C := by
  obtain ⟨K, hK, hQ⟩ :=
    exists_uniform_jetSeminorm_incident_qIn hN hΛ p₀ (fun _ => hb) hlam B hB hAmp hq l n j
  obtain ⟨L, _, hF⟩ :=
    exists_uniform_weighted_firstInwardInput_jets hN hΛ p₀ hb hlam B hB hAmp hq n j l s
  refine ⟨max K L, hK.trans (le_max_left _ _), fun a ha p u z => ?_⟩
  obtain ⟨hq', h₀, h₁⟩ := (p₀ u).incident_jetSeminorm_eq_of_le (ha u) (p u) n j z
  rw [hq', h₀, h₁]
  obtain ⟨hF₀, hF₁⟩ := hF u (earlierProfilePoint (ha u) z)
  exact ⟨(hQ u (earlierProfilePoint (ha u) z)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hF₀.trans (le_max_right _ _), hF₁.trans (le_max_right _ _)⟩

/-- The canonical incident jets of every packet chart have common bounds
for all choices of admissible starts and of the initial profiles at those starts.
Each chart retains the distance weight relative to its own envelope support. -/
theorem exists_uniform_weighted_packet_incident_jets_varying_start
    {ι : Type*} {N Λ : ℕ} {aStar d : ℝ} {J D : ι → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hEnv : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ b ∈ Ico (1 / 2 : ℝ) 1,
      (∀ u k (r : AngularIndex N), ∀ t ≥ b, ∀ y,
        |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
          burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4) ∧
      ∀ n j l s : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι → ℝ) (_ : ∀ u, b ≤ a u)
        (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
        (u : ι) (k : Fin (P u).count) (z : profileDomain (a u)),
        (p u k).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(l : ℤ)) ∧
        profileSlowWeight (tsupport ((P u).envelope k)) l s z *
          (p u k).F0.jetSeminorm n j z ≤ C ∧
        profileSlowWeight (tsupport ((P u).envelope k)) l s z *
          (p u k).F1Nonresonant.jetSeminorm n j z ≤ C := by
  intro hN₀ A
  obtain ⟨b₀, hb₀, hinit⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  let b := max (1 / 2 : ℝ) b₀
  have hb : b ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨le_max_left _ _, max_lt (by norm_num) hb₀.2⟩
  let I := Σ u : ι, Fin (P u).count
  let lam (x : I) := (P x.1).envelope x.2
  have hdata (x : I) := hinit b ⟨le_max_right _ _, hb.2⟩ (lam x)
    ((P x.1).envelope_smooth x.2) ((P x.1).envelope_range x.2)
    (fun m => ⟨B m, hB m, hEnv x.1 x.2 m⟩)
  have hq (x : I) (r : AngularIndex N) (t : ℝ) (ht : b ≤ t) (y : ℝ × ℝ) :
      |angularTemporal N r * incidentAmplitude N Λ (lam x) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4 :=
    (hdata x).1 r t ht y
  choose p₀ _ using fun x : I => (hdata x).2
  let amp : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam x)) y‖ ≤ ‖amp‖ * B m := by
    have he : incidentAmplitude N Λ (lam x) = fun y => amp • lam x y := by
      funext y
      simp only [incidentAmplitude, amp, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (hEnv x.1 x.2 m y) (norm_nonneg _)
  refine ⟨b, hb, fun u k => hq ⟨u, k⟩, fun n j l s => ?_⟩
  obtain ⟨C, hC, hjet⟩ := exists_uniform_weighted_firstInwardInput_jets_varying_start
    hN₀ hΛ p₀ hb.1 (fun x => (P x.1).envelope_smooth x.2)
    (fun m => ‖amp‖ * B m) (fun m => mul_nonneg (norm_nonneg _) (hB m)) hAmp hq n j l s
  exact ⟨C, hC, fun a ha p u k z =>
    hjet (fun x => a x.1) (fun x => ha x.1) (fun x => p x.1 x.2) ⟨u, k⟩ z⟩

end NLW

module

public import NLW.Angular.InwardHistorySupport
public import NLW.Angular.IncidentTransport

import NLW.Angular.InwardHistoryDefect
import NLW.Angular.JointSuccessor
import NLW.Angular.JetMultipliers
import NLW.Angular.LocalProfileJets

/-! # Fast start jets on an open exterior

Local vanishing of the incident coefficients within the slab implies that all
fast jets at the slab base vanish throughout a finite inward history.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

open SlowProfile

private theorem flat_add {a : ℝ} {f g : SlowProfile a} {z : profileDomain a}
    (hf : ∀ n j, f.jetSeminorm n j z = 0) (hg : ∀ n j, g.jetSeminorm n j z = 0)
    (n j : ℕ) : (f + g).jetSeminorm n j z = 0 := by
  apply le_antisymm _ (jetSeminorm_nonneg _ _ _ _)
  simpa only [hf n j, hg n j, add_zero] using jetSeminorm_add_le f g n j z

private theorem flat_radialPrimitive {a : ℝ} {f : SlowProfile a} {z : profileDomain a}
    (hd : ℕ) (hf : ∀ n j, f.jetSeminorm n j z = 0) (n j : ℕ) :
    (radialPrimitive hd f).jetSeminorm n j z = 0 := by
  apply le_antisymm _ (jetSeminorm_nonneg _ _ _ _)
  simpa only [hf n (j + 1), mul_zero] using jetSeminorm_radialPrimitive_le hd f n j z

/-- The normalized incident transport velocity is flat at the slab base on an
open set where the incident coefficients vanish locally and the forcing is flat. -/
theorem IncidentLabels.jetSeminorm_incidentTransportVelocity_eq_zero_of_eventuallyEq
    {N Λ : ℕ} {a : ℝ} {S E : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    {R : ProfilePoint → WaveLattice → ℂ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hE : IsOpen E)
    (hincident : ∀ y ∈ E,
      (fun x : ProfilePoint ↦ incidentCoefficients (incidentLabels hN hΛ) lam x.1 x.2)
        =ᶠ[𝓝[profileDomain a] (a, y)] 0)
    (hR : RapidProfile a S R)
    (hreal : ∀ x ∈ profileDomain a, LatticeConjSymmetric (R x))
    (hflat : ∀ y ∈ E, ∀ n q,
      iteratedFDerivWithin ℝ n (fun x ↦ R x q) (profileDomain a) (a, y) = 0)
    (y : ℝ × ℝ) (hy : y ∈ E) (n j : ℕ) :
    (IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR).jetSeminorm
      n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0 := by
  let A := incidentLabels hN hΛ
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
  let B := incidentTransportBackground hN hΛ hlam hcompact hquarter
  apply jetSeminorm_eq_zero_of_forall_coefficient_jet_eq_zero
  intro q
  by_cases hq : q ∈ A.nonzeroAngularResonances
  · let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    apply iteratedFDerivWithin_eq_zero_of_initial_transport hE
      (U.locallyRapid_representative.contDiffOn q) (g := fun x ↦ b • R x q)
      ((hR.1 q).const_smul b) (latticeVelocity Λ q.1) b _ _ _ n y hy
    · intro w hw
      filter_upwards [hincident w hw, self_mem_nhdsWithin] with x hx hxd
      let z : profileDomain a := ⟨x, hxd⟩
      have hb : B z = 0 := by
        ext p
        rw [incident_transport_background_apply hN hΛ hlam hcompact hquarter z]
        exact congrFun hx p
      have hprod : eval z (B * U) = 0 := by
        rw [map_mul, eval_apply, eval_apply, hb, zero_mul]
      have hcoupling : fastAxialDerivation A.d (B * U) z q = 0 := by
        rw [fastAxialDerivation_apply]
        change _ * eval z (B * U) q = 0
        rw [hprod, RapidSeries.zero_apply, mul_zero]
      have he := IncidentLabels.incident_transport_velocity_equation hN hΛ hlam hcompact
        hquarter ha hR hreal z hq
      change directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (x.1 : ℂ) ^ 2 * fastAxialDerivation A.d (B * U) z q = b * R x q at he
      rw [hcoupling, mul_zero, sub_zero, directionalDerivation_apply] at he
      rw [U.representative_apply z q]
      exact eq_sub_of_add_eq he
    · intro w _
      rw [U.representative_apply ⟨(a, w), le_rfl, mem_univ _⟩ q]
      exact IncidentLabels.incident_transport_velocity_initial hN hΛ hlam hcompact hquarter
        ha hR w q
    · intro w hw k
      change iteratedFDerivWithin ℝ k (b • fun x ↦ R x q) (profileDomain a) (a, w) = 0
      rw [iteratedFDerivWithin_const_smul_apply]
      · rw [hflat w hw k q, smul_zero]
      · exact (hR.1 q _ ⟨le_rfl, mem_univ _⟩).of_le (by simp)
      · exact uniqueDiffOn_profile_domain a
      · exact ⟨le_rfl, mem_univ _⟩
  · have hz : EqOn (fun x ↦ U.representative x q) (0 : ProfilePoint → ℂ)
        (profileDomain a) := by
      intro x hx
      let z : profileDomain a := ⟨x, hx⟩
      change U.representative z.val q = 0
      rw [U.representative_apply z q]
      by_contra hn
      exact hq (IncidentLabels.support_incident_transport_velocity hN hΛ hlam hcompact
        hquarter ha hR hreal z hn)
    rw [iteratedFDerivWithin_congr hz (show (a, y) ∈ profileDomain a from ⟨le_rfl, mem_univ _⟩),
      iteratedFDerivWithin_zero, Pi.zero_apply]


/-- The normalized axial, transport and principal updates send an input flat
on an open exterior with locally vanishing incident coefficients to an output flat there. -/
theorem InitialProfile.jetSeminorm_inward_resonant_successor_eq_zero_of_eventuallyEq
    {N Λ : ℕ} {a : ℝ} {E : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hE : IsOpen E)
    (hincident : ∀ y ∈ E,
      (fun x : ProfilePoint ↦ incidentCoefficients (incidentLabels hN hΛ) lam x.1 x.2)
        =ᶠ[𝓝[profileDomain a] (a, y)] 0)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ℕ → SlowProfile a) (hF₀ : F 0 = p.F0) (hzero : F i = 0)
    (hH : ∀ m (x : profileDomain a) q, q ≠ 0 → H m x q = 0)
    (hFsym : ∀ m < i, ∀ x : profileDomain a, LatticeConjSymmetric (F m x))
    (hHsym : ∀ m ≤ i - 2, ∀ x : profileDomain a, LatticeConjSymmetric (H m x))
    (hF : ∀ y ∈ E, ∀ m < i, ∀ n j,
      (F m).jetSeminorm n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0) :
    let A := incidentLabels hN hΛ
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ i F H Gb
    let R := inwardResonantKnownResidual A ℓ i F H Gb
    ∀ (hR : RapidProfile a univ R.representative)
      (y : ℝ × ℝ), y ∈ E → ∀ m ≤ i, ∀ n j,
      let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
      (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa H Gb U m).jetSeminorm n j
        ⟨(a, y), le_rfl, mem_univ _⟩ = 0 := by
  intro A Gb Fa R hR
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
  let Fr := inwardResonantPotentialUpdate A.d i Fa U
  have hprincipal : profilePrincipal (inwardProfileOperators a A.P A.d Λ) (F 0) = 0 := by
    rw [hF₀]
    exact p.profilePrincipal_F0_eq_zero
  have hAngular (x : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) : F 0 x q = 0 := by
    rw [hF₀]
    by_contra hn
    exact (p.support_F0 x hn).2.1 hq
  have hGb (m : ℕ) (x : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : Gb m x q = 0 := by
    rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]
  have hFa₀ : Fa i = 0 := (Function.update_of_ne (by omega) _ _).trans hzero
  have hFa (y : ℝ × ℝ) (hy : y ∈ E) (m : ℕ) (hm : m < i) (n j : ℕ) :
      (Fa m).jetSeminorm n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0 :=
    jetSeminorm_inward_axial_update_eq_zero A.P_pos A.d_pos hi ℓ F H Gb
      ⟨(a, y), le_rfl, mem_univ _⟩ ha hH hGb hAngular hprincipal hzero (hF y hy) hm n j
  have hRflat (y : ℝ × ℝ) (hy : y ∈ E) (n : ℕ) (q : WaveLattice) :
      iteratedFDerivWithin ℝ n (fun x ↦ R.representative x q) (profileDomain a) (a, y) = 0 := by
    apply coefficient_jet_eq_zero_of_jetSeminorm_eq_zero R
      ⟨(a, y), le_rfl, mem_univ _⟩ n 0 _ q
    have hr := jetSeminorm_mask_inward_known_residual_eq_zero A.P A.d Λ hi
      A.nonzeroAngularResonances (fun h ↦ h.1 rfl) ℓ Fa H Gb ⟨(a, y), le_rfl, mem_univ _⟩
      ha hH hGb (hFa y hy) n 0
    simpa only [R, inwardResonantKnownResidual, hFa₀, profilePrincipal, map_zero, mul_zero,
      add_zero, sub_zero] using hr
  have hreal (x : ProfilePoint) (hx : x ∈ profileDomain a) :
      LatticeConjSymmetric (R.representative x) := by
    rw [show R.representative x = (R ⟨x, hx⟩ : WaveLattice → ℂ) from
      funext (R.representative_apply ⟨x, hx⟩)]
    change LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i F H Gb ⟨x, hx⟩)
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c F H hi
      hprincipal hFsym hHsym _
  intro y hy m hm n j
  let z : profileDomain a := ⟨(a, y), le_rfl, mem_univ _⟩
  change (inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i Fr H Gb m).jetSeminorm n j z = 0
  have hFr (k : ℕ) (hk : k < i) (l w : ℕ) : (Fr k).jetSeminorm l w z = 0 := by
    by_cases he : k = i - 1
    · subst k
      change (Function.update Fa (i - 1) _ (i - 1)).jetSeminorm l w z = 0
      rw [Function.update_self]
      exact flat_add (hFa y hy _ (by omega)) (flat_radialPrimitive A.d
        (fun s v ↦ IncidentLabels.jetSeminorm_incidentTransportVelocity_eq_zero_of_eventuallyEq hN hΛ hlam hcompact
          hquarter ha hE hincident hR hreal hRflat y hy s v)) l w
    · change (Function.update Fa (i - 1) _ k).jetSeminorm l w z = 0
      rw [Function.update_of_ne he]
      exact hFa y hy k hk l w
  by_cases he : m = i
  · subst m
    exact jetSeminorm_inward_principal_update_eq_zero A.P_pos A.d_pos hi ℓ Fr H Gb z ha
      hH hGb ((Function.update_of_ne (by omega) _ _).trans hFa₀) hFr n j
  · rw [inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ Fr H Gb he]
    exact hFr m (by omega) n j


/-- Both canonical input coefficients are flat wherever the incident coefficients
vanish locally within the slab. -/
theorem InitialProfile.jetSeminorm_firstInwardInput_eq_zero_of_eventuallyEq
    {N Λ : ℕ} {a : ℝ} {A : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam) {y : ℝ × ℝ}
    (hincident : (fun x : ProfilePoint ↦ incidentCoefficients A lam x.1 x.2)
      =ᶠ[𝓝[profileDomain a] (a, y)] 0)
    {m : ℕ} (hm : m < 2) (n j : ℕ) :
    (p.firstInwardInput m).jetSeminorm n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0 := by
  let z : profileDomain a := ⟨(a, y), le_rfl, mem_univ _⟩
  have hq : p.qIn.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
    filter_upwards [hincident, self_mem_nhdsWithin] with x hx hxd
    funext q
    rw [p.qIn.representative_apply ⟨x, hxd⟩ q, p.qIn_apply]
    exact congrFun hx q
  have hF : p.F0.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
    filter_upwards [hq, self_mem_nhdsWithin] with x hx hxd
    funext q
    rw [p.F0.representative_apply ⟨x, hxd⟩ q, p.F0_eq, radialPrimitive_apply,
      latticeRadialPrimitive, ← p.qIn.representative_apply ⟨x, hxd⟩ q, hx]
    exact zero_div _
  have h1 : p.F1Nonresonant.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
    filter_upwards [hq, hF,
      profileDirectionalDerivative_eventuallyEq (1, 0, 0) hF,
      profileDirectionalDerivative_eventuallyEq (0, 1, 0) hF,
      profileDirectionalDerivative_eventuallyEq (0, 0, 1) hF, self_mem_nhdsWithin]
      with x hqx _ ht h₁ h₂ hxd
    let u : profileDomain a := ⟨x, hxd⟩
    have hder (v : ProfilePoint)
        (hv : profileDirectionalDerivative a v p.F0.representative x =
          profileDirectionalDerivative a v 0 x) : eval u (directionalDerivation v p.F0) = 0 := by
      ext q
      rw [eval_apply, RapidSeries.zero_apply, directionalDerivation_apply]
      simpa only [profileDirectionalDerivative, Pi.zero_apply, fderivWithin_const_apply,
        _root_.zero_apply] using congrFun hv q
    have hq' : eval u p.qIn = 0 := by
      ext q
      rw [eval_apply, RapidSeries.zero_apply, ← p.qIn.representative_apply u q]
      exact congrFun hqx q
    have he : eval u (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 := by
      have htime : eval u (fastTemporalDerivation A.P (kappaDerivation a p.F0)) = 0 := by
        ext q
        change fastTemporalDerivation A.P (kappaDerivation a p.F0) u q = 0
        rw [fastTemporalDerivation_apply]
        change _ * eval u (directionalDerivation (1, 0, 0) p.F0) q = 0
        rw [hder _ ht, RapidSeries.zero_apply, mul_zero]
      have hs₁ : eval u (fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p.F0)) = 0 := by
        ext q
        change fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p.F0) u q = 0
        rw [fastSpatialDerivation₁_apply]
        change _ * eval u (directionalDerivation (0, 1, 0) p.F0) q = 0
        rw [hder _ h₁, RapidSeries.zero_apply, mul_zero]
      have hs₂ : eval u (fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p.F0)) = 0 := by
        ext q
        change fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p.F0) u q = 0
        rw [fastSpatialDerivation₂_apply]
        change _ * eval u (directionalDerivation (0, 0, 1) p.F0) q = 0
        rw [hder _ h₂, RapidSeries.zero_apply, mul_zero]
      simp only [firstInwardForcing, profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
        map_add, map_sub, map_mul, htime, hs₁, hs₂, hq', mul_zero, zero_mul, sub_zero, add_zero]
    funext q
    rw [p.F1Nonresonant.representative_apply u q, p.F1Nonresonant_apply]
    change -(eval u (firstInwardForcing A.P A.d Λ p.F0 p.qIn)) q / _ = 0
    rw [he, RapidSeries.zero_apply, neg_zero, zero_div]
  have flat (f : SlowProfile a) (hf : f.representative =ᶠ[𝓝[profileDomain a] z.val] 0) :
      f.jetSeminorm n j z = 0 := by
    apply jetSeminorm_eq_zero_of_forall_coefficient_jet_eq_zero
    intro q
    rw [profile_jet_eq_of_eventuallyEq z.property hf n q]
    change iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) (profileDomain a) z.val = 0
    simp only [iteratedFDerivWithin_zero, Pi.zero_apply]
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact flat p.F0 hF
  · exact flat p.F1Nonresonant h1

namespace InwardSequenceStage

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable {p : ∀ u k, InitialProfile a (incidentLabels hN hΛ) ((P u).envelope k)}
variable {M : ℕ} {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}

/-- With the canonical order-two start, every fast jet at the slab base vanishes
on each open exterior where the corresponding incident coefficients vanish
locally within the slab. This includes each stage's partial top coefficient. -/
theorem History.fast_start_jetSeminorm_eq_zero
    (hist : History P D₁ hN hΛ p c ℓ M S) (ha : 0 ≤ a)
    {E : ∀ u, Fin (P u).count → Set (ℝ × ℝ)} (hE : ∀ u k, IsOpen (E u k))
    (hincident : ∀ u k, ∀ y ∈ E u k,
      (fun x : ProfilePoint ↦
        incidentCoefficients (incidentLabels hN hΛ) ((P u).envelope k) x.1 x.2)
        =ᶠ[𝓝[profileDomain a] (a, y)] 0)
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (H₀ : ι → InwardSmoothBackground a)
    (hinit :
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀) :
    ∀ r ≤ M, ∀ u k, ∀ y ∈ E u k, ∀ m n j,
      ((S r).fast u k m).jetSeminorm n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0 := by
  let A := incidentLabels hN hΛ
  let Gb := radialPotentialCoeff a c ℓ
  let V (r : ℕ) u k m := ((S r).slow u m).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  have hdef := hist.defect_stages P ha hc hrec hforcing hquarter hD hJ H₀ hinit
  suffices h : ∀ r ≤ M, ∀ u k, ∀ y ∈ E u k, ∀ m ≤ r + 2, ∀ n j,
      ((S r).fast u k m).jetSeminorm n j ⟨(a, y), le_rfl, mem_univ _⟩ = 0 by
    intro r hr u k y hy m n j
    by_cases hm : m ≤ r + 2
    · exact h r hr u k y hy m hm n j
    · rw [(hdef r hr u k).tail_zero m (Nat.lt_of_not_ge hm), jetSeminorm_zero]
  intro r
  induction r with
  | zero =>
    intro _ u k y hy m hm n j
    obtain ⟨hR, hS⟩ := hinit
    let U := fun u k ↦ IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hquarter u k) ha (hR u k)
    let V₀ := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (p u k).firstInwardInput (V₀ u k) Gb)
      (V₀ u k) Gb (U u k)
    change S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀ at hS
    have hG : (initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀).fast u k = G u k :=
      initial_fast_eq_order_two_successor P (p := p) (c := c) (ℓ := ℓ) H₀ U u k
    rw [hS, hG]
    obtain ⟨F, hF⟩ := (p u k).inward_joint_stage_one (hforcing u k) ℓ (V₀ u k) Gb
    have hprev := hF.to_defect_stage
    have hsym (l : ℕ) (_ : l < 2) (z : profileDomain a) :
        LatticeConjSymmetric ((p u k).firstInwardInput l z) := by
      rw [← hprev.eq_firstInwardInput]
      exact (hprev.regular l).2 z
    exact (p u k).jetSeminorm_inward_resonant_successor_eq_zero_of_eventuallyEq hN hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k)
      ha (hE u k) (hincident u k) ℓ c (by decide)
      (p u k).firstInwardInput (V₀ u k) rfl rfl
      (fun _ z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (H₀ u).smooth z hq)
      hsym (fun _ _ z ↦ inwardBackgroundProfile_conjSymmetric _ _ _ _ (H₀ u).smooth z)
      (fun w hw _ hl l b ↦
        (p u k).jetSeminorm_firstInwardInput_eq_zero_of_eventuallyEq (hincident u k w hw) hl l b)
      (hR u k) y hy m hm n j
  | succ r ih =>
    intro hr u k y hy m hm n j
    have step := hist.step r (by omega)
    obtain ⟨haStep, hq, hR, hup, _⟩ := step.fast_update
    let F := Function.update ((S r).fast u k) (r + 3) (0 : SlowProfile a)
    have hF (l : ℕ) (hl : l < r + 3) : F l = (S r).fast u k l :=
      Function.update_of_ne (ne_of_lt hl) _ _
    have hlead : F 0 = (p u k).F0 :=
      (hF 0 (by omega)).trans ((hist.bounds r (by omega)).leading u k)
    rw [hup u k]
    exact (p u k).jetSeminorm_inward_resonant_successor_eq_zero_of_eventuallyEq hN hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hq u k)
      haStep (hE u k) (hincident u k) ℓ c (by omega)
      F (V (r + 1) u k) hlead (Function.update_self _ _ _)
      (fun l z _ hne ↦ inwardBackgroundProfile_apply_of_ne_zero _ _ _ _
        ((S (r + 1)).slow u l).smooth z hne)
      (fun l hl z ↦ hF l hl ▸ ((hdef r (by omega) u k).regular l).2 z)
      (fun l _ z ↦ inwardBackgroundProfile_conjSymmetric _ _ _ _ ((S (r + 1)).slow u l).smooth z)
      (fun w hw l hl b s ↦ by rw [hF l hl]; exact ih (by omega) u k w hw l (by omega) b s)
      (hR u k) y hy m (by omega) n j

end InwardSequenceStage
end NLW

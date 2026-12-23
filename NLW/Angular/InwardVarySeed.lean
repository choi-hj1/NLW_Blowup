module

public import NLW.Angular.InwardSequence
public import NLW.Angular.InwardFirstPhysical
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.InwardHistoryDefect
import NLW.Angular.InwardOffSupportStep
import NLW.Angular.OffIncidentSolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform fast jets of the initial inward stage at varying starts -/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

private theorem uniform_bounded_orders {Q : ℕ → ℕ → ℝ → Prop}
    (hQ : ∀ l w, ∃ C ≥ (0 : ℝ), Q l w C)
    (hmono : ∀ l w {C E}, C ≤ E → Q l w C → Q l w E) (n j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ l ≤ n, ∀ w ≤ j, Q l w C := by
  choose C hC h using hQ
  let total := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), C l w
  refine ⟨total, Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun w _ => hC l w, ?_⟩
  intro l hl w hw
  exact hmono l w ((Finset.single_le_sum (fun v _ => hC l v)
    (Finset.mem_range_succ_iff.mpr hw)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun v _ => hC k v)
      (Finset.mem_range_succ_iff.mpr hl))) (h l w)

/-- The canonical order-two update preserves the uniform time and support-distance
weights of the incident potentials on slabs with varying starts. The completed
first coefficient and partial second coefficient both cost at most `D₁ ^ 8`. -/
theorem exists_uniform_weighted_order_two_jets_varying_start
    {ι : Type*} {N Λ : ℕ} {a D₁ : ι → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ u, InitialProfile (a u) (incidentLabels hN hΛ) (lam u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcpt : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ B m)
    (hq : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (hinput : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      profileSlowWeight (tsupport (lam u)) b s z * (p u).F0.jetSeminorm n j z ≤ C ∧
      profileSlowWeight (tsupport (lam u)) b s z * (p u).F1Nonresonant.jetSeminorm n j z ≤ C)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ∀ u, SlowProfile (a u))
    (hH₀ : ∀ u (z : profileDomain (a u)) q, q ≠ 0 → H u z q = 0)
    (hH : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      ∀ l ≤ n, ∀ w ≤ j, (H u).jetSeminorm l w z ≤ C * D₁ u ^ 2 / (1 + z.val.1 / D₁ u ^ 2) ^ b) :
    let A := incidentLabels hN hΛ
    let F := fun u => (p u).firstInwardInput
    let V := fun u (_ : ℕ) => H u
    let Gb := fun u => radialPotentialCoeff (a u) c ℓ
    let Fa := fun u => inwardAxialPotentialUpdate A.P A.d Λ 2 (F u) (V u) (Gb u)
    let R := fun u => inwardResonantKnownResidual A ℓ 2 (F u) (V u) (Gb u)
    ∀ (hR : ∀ u, RapidProfile (a u) univ (R u).representative) (n j b s : ℕ),
      let G := fun u => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fa u) (V u) (Gb u)
        (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u))
      ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)), ∀ l ≤ n, ∀ w ≤ j,
        profileSlowWeight (tsupport (lam u)) b s z * (G u 0).jetSeminorm l w z ≤ C ∧
        profileSlowWeight (tsupport (lam u)) b s z * (G u 1).jetSeminorm l w z ≤ C * D₁ u ^ 8 ∧
        profileSlowWeight (tsupport (lam u)) b s z * (G u 2).jetSeminorm l w z ≤ C * D₁ u ^ 8 := by
  intro A F V Gb Fa R hR
  let S := fun u => tsupport (lam u)
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  have hF₀ (u) : F u 0 = (p u).F0 := by simp [F, InitialProfile.firstInwardInput]
  have hF₁ (u) : F u 1 = (p u).F1Nonresonant := by simp [F, InitialProfile.firstInwardInput]
  have hF₂ (u) : F u 2 = 0 := by simp [F, InitialProfile.firstInwardInput]
  have hseed (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      ∀ m < 2, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (F u m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    obtain ⟨C, hC, hb⟩ := uniform_bounded_orders
      (fun l w => hinput l w b s)
      (fun _ _ {_ _} h hb u z => ⟨(hb u z).1.trans h, (hb u z).2.trans h⟩) n j
    refine ⟨C, hC, fun u z m hm l hl w hw => ?_⟩
    have h := hb l hl w hw u z
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [hF₀, Nat.mul_zero, pow_zero, mul_one]
      exact h.1
    · rw [hF₁, Nat.mul_one]
      exact h.2.trans (le_mul_of_one_le_right hC (one_le_pow₀ (hD u)))
  have hbackground (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      ∀ m ≤ 2 - 2, ∀ l ≤ n, ∀ w ≤ j, (V u m).jetSeminorm l w z ≤
        C * D₁ u ^ (8 * m + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b := by
    obtain ⟨C, hC, hb⟩ := hH n j b
    refine ⟨C, hC, fun u z m hm l hl w hw => ?_⟩
    have : m = 0 := by omega
    subst m
    exact hb u z l hl w hw
  obtain ⟨hRapid, hcorr⟩ := exists_uniform_spatial_jetSeminorm_inward_fast_corrections
    (a := a) (D := D₁) (S := S) hN hΛ (i := 2) le_rfl
    ha hD hlam hcpt B hAmp hq ℓ c F V
    (fun u z q hq₀ => by
      rw [hF₀]
      exact not_not.mp fun h => ((p u).support_F0 z h).2.1 hq₀)
    (fun u => hF₀ u ▸ (p u).profilePrincipal_F0_eq_zero)
    (fun u _ => hH₀ u) hseed hbackground
  let U := fun u => IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u) (ha₀ u) (hR u)
  let U' := fun u => IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u) (ha₀ u) (hRapid u)
  have hU (u) : U u = U' u := by
    apply SlowProfile.ext
    intro z q
    dsimp only [U, U']
    rw [IncidentLabels.incident_transport_velocity_apply, IncidentLabels.incident_transport_velocity_apply,
      IncidentLabels.off_incident_velocity_apply, IncidentLabels.off_incident_velocity_apply]
  let Fr := fun u => inwardResonantPotentialUpdate A.d 2 (Fa u) (U u)
  let G := fun u => inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fr u) (V u) (Gb u)
  have hFr (u) (m : ℕ) (hm : m ≠ 1) : Fr u m = F u m := by
    dsimp only [Fr, Fa, inwardResonantPotentialUpdate, inwardAxialPotentialUpdate]
    rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hG (u) (m : ℕ) (hm : m ≠ 2) : G u m = Fr u m :=
    inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (Fr u) (V u) (Gb u) hm
  have hcorr' (l w b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b s z * (Fa u 1 - F u 1).jetSeminorm l w z ≤ C * D₁ u ^ 8 ∧
      profileSlowWeight (S u) b s z * (G u 1 - Fa u 1).jetSeminorm l w z ≤ C * D₁ u ^ 8 := by
    obtain ⟨C, hC, hb⟩ := hcorr l w b s
    refine ⟨C, hC, fun u z => ?_⟩
    have he : G u = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
        (Fa u) (V u) (Gb u) (U' u) := by
      rw [← hU u]
      rfl
    rw [he]
    exact hb u z
  have hbefore (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      ∀ m < 2, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (Fr u m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    obtain ⟨C, hC, hb⟩ := hseed n j b s
    obtain ⟨E, hE, he⟩ := uniform_bounded_orders (fun l w => hcorr' l w b s)
      (fun _ _ {_ _} h he u z =>
        have hD₀ := pow_nonneg (zero_le_one.trans (hD u)) 8
        ⟨(he u z).1.trans (mul_le_mul_of_nonneg_right h hD₀),
          (he u z).2.trans (mul_le_mul_of_nonneg_right h hD₀)⟩) n j
    refine ⟨C + 2 * E, add_nonneg hC (mul_nonneg zero_le_two hE), fun u z m hm l hl w hw => ?_⟩
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [hFr u 0 (by decide)]
      exact (hb u z 0 (by decide) l hl w hw).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg zero_le_two hE)) (pow_nonneg (zero_le_one.trans (hD u)) _))
    · have hadd (f g : SlowProfile (a u)) : (g.jetSeminorm l w z) ≤
          f.jetSeminorm l w z + (g - f).jetSeminorm l w z := by
        simpa only [add_sub_cancel] using jetSeminorm_add_le f (g - f) l w z
      have H := mul_le_mul_of_nonneg_left
        ((hadd (Fa u 1) (G u 1)).trans (add_le_add (hadd (F u 1) (Fa u 1)) le_rfl))
        (zero_le_one.trans (one_le_profile_slow_weight (S u) b s z))
      rw [hG u 1 (by decide), mul_add, mul_add] at H
      have h := add_le_add (add_le_add (hb u z 1 (by decide) l hl w hw)
        (he l hl w hw u z).1) (he l hl w hw u z).2
      exact H.trans (h.trans_eq (by ring))
  intro n j b s
  change ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)), ∀ l ≤ n, ∀ w ≤ j,
    profileSlowWeight (S u) b s z * (G u 0).jetSeminorm l w z ≤ C ∧
    profileSlowWeight (S u) b s z * (G u 1).jetSeminorm l w z ≤ C * D₁ u ^ 8 ∧
    profileSlowWeight (S u) b s z * (G u 2).jetSeminorm l w z ≤ C * D₁ u ^ 8
  obtain ⟨C, hC, hb⟩ := hbefore n j b s
  obtain ⟨E, hE, he⟩ := uniform_bounded_orders
    (fun l w => exists_uniform_spatial_jetSeminorm_inward_principal_update
      (a := a) (D := D₁) (S := S) A.P_pos A.d_pos (Λ := Λ) (i := 2) le_rfl
      ha₀ hD ℓ c Fr V (fun u => (hFr u 2 (by decide)).trans (hF₂ u))
      (fun u _ => hH₀ u) hbefore hbackground l w b s)
    (fun _ _ {_ _} h he u z => (he u z).trans (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans (hD u)) _))) n j
  refine ⟨C + E, add_nonneg hC hE, fun u z l hl w hw => ?_⟩
  rw [hG u 0 (by decide), hG u 1 (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.mul_zero, pow_zero, mul_one] using
      (hb u z 0 (by decide) l hl w hw).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hE) (pow_nonneg (zero_le_one.trans (hD u)) _))
  · exact (hb u z 1 (by decide) l hl w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hE) (pow_nonneg (zero_le_one.trans (hD u)) _))
  · exact (he l hl w hw u z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) (pow_nonneg (zero_le_one.trans (hD u)) _))

namespace InwardSequenceStage

/-- The initial stages of singleton histories have common weighted fast jet
bounds through degree two. The incident input consists of the two weighted
potential bounds from `InwardVaryIncident`. The heat input consists of the
degree-zero chart bounds from `InwardVaryFirst`. The canonical stage identity
from `InwardVaryChoice` identifies the coefficients on each closed slab.
The distance weight uses the support of each chart's incident envelope. -/
theorem exists_uniform_weighted_fast_jets_of_varying_seed
    {ι : Type*} {N Λ : ℕ} {a J D D₁ d : ι → ℝ} {aStar : ℝ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (H₀ : ∀ u, InwardSmoothBackground (a u))
    {S₀ : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (ha₀ : ∀ u, 0 ≤ a u)
    (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (henv : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hseed : ∀ u,
      let A := incidentLabels hN hΛ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let Gb := radialPotentialCoeff (a u) c ℓ
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
        S₀ u = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hincident : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain (a u)),
      profileSlowWeight (tsupport ((P u).envelope k)) b s z * (p u k).F0.jetSeminorm n j z ≤ C ∧
      profileSlowWeight (tsupport ((P u).envelope k)) b s z *
        (p u k).F1Nonresonant.jetSeminorm n j z ≤ C)
    (hheat : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain (a u)),
      ((H₀ u).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt
        (P u).chart_inside).jetSeminorm n j z ≤
        C * D₁ u ^ 2 / (1 + z.val.1 / D₁ u ^ 2) ^ b) :
    ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S₀ u).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
  classical
  let I := Σ u : ι, Fin (P u).count
  let A := incidentLabels hN hΛ
  let lam (x : I) := (P x.1).envelope x.2
  let V (x : I) (_ : ℕ) := (H₀ x.1).chart ((P x.1).centers x.2)
    (P x.1).chart_pos (P x.1).chart_lt (P x.1).chart_inside
  let F (x : I) := (p x.1 x.2).firstInwardInput
  let Gb (x : I) := radialPotentialCoeff (a x.1) c ℓ
  choose hR hinit using hseed
  let U (x : I) := IncidentLabels.incidentTransportVelocity hN hΛ
    ((P x.1).envelope_smooth x.2) ((P x.1).envelope_compact x.2)
    (hquarter x.1 x.2) (ha₀ x.1) (hR x.1 x.2)
  let G (x : I) := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
    (inwardAxialPotentialUpdate A.P A.d Λ 2 (F x) (V x) (Gb x)) (V x) (Gb x) (U x)
  have hstage (u : ι) (k : Fin (P u).count) : (S₀ u).fast () k = G ⟨u, k⟩ := by
    rw [hinit u]
    exact initial_fast_eq_order_two_successor (fun _ : Unit ↦ P u) (p := fun _ ↦ p u)
      (c := c) (ℓ := ℓ) (fun _ ↦ H₀ u) (fun _ k' ↦ U ⟨u, k'⟩) () k
  let amp : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam x)) y‖ ≤ ‖amp‖ * B m := by
    have he : incidentAmplitude N Λ (lam x) = fun y ↦ amp • lam x y := by
      funext y
      simp only [incidentAmplitude, amp, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (henv x.1 x.2 m y) (norm_nonneg _)
  have hH (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (x : I) (z : profileDomain (a x.1)),
      ∀ l ≤ n, ∀ w ≤ j, (V x 0).jetSeminorm l w z ≤
        C * D₁ x.1 ^ 2 / (1 + z.val.1 / D₁ x.1 ^ 2) ^ b := by
    obtain ⟨C, hC, hb⟩ := uniform_bounded_orders
      (Q := fun l w C ↦ ∀ (x : I) (z : profileDomain (a x.1)),
        (V x 0).jetSeminorm l w z ≤ C * D₁ x.1 ^ 2 / (1 + z.val.1 / D₁ x.1 ^ 2) ^ b)
      (fun l w ↦ by
        obtain ⟨C, hC, h⟩ := hheat l w b
        exact ⟨C, hC, fun x z ↦ h x.1 x.2 z⟩)
      (fun _ _ {_ _} h hb x z ↦ by
        have ht := (ha₀ x.1).trans z.property.1
        exact (hb x z).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by positivity))) n j
    exact ⟨C, hC, fun x z l hl w hw ↦ hb l hl w hw x z⟩
  intro n j b s
  obtain ⟨C, hC, hG⟩ := exists_uniform_weighted_order_two_jets_varying_start
    (a := fun x : I ↦ a x.1) (D₁ := fun x ↦ D₁ x.1) hN hΛ (lam := lam)
    (fun x ↦ p x.1 x.2) (fun x ↦ ha x.1) (fun x ↦ hD₁ x.1)
    (fun x ↦ (P x.1).envelope_smooth x.2) (fun x ↦ (P x.1).envelope_compact x.2)
    (fun m ↦ ‖amp‖ * B m) hAmp (fun x ↦ hquarter x.1 x.2)
    (fun n j b s ↦ by
      obtain ⟨C, hC, h⟩ := hincident n j b s
      exact ⟨C, hC, fun x z ↦ h x.1 x.2 z⟩)
    c ℓ (fun x ↦ V x 0)
    (fun x z q hq ↦ inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (H₀ x.1).smooth z hq)
    hH (fun x ↦ hR x.1 x.2) n j b s
  refine ⟨C, hC, fun u k m hm l hl w hw z ↦ ?_⟩
  rw [hstage u k]
  obtain ⟨h₀, h₁, h₂⟩ := hG ⟨u, k⟩ z l hl w hw
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · simpa only [Nat.mul_zero, pow_zero, mul_one] using h₀
  · exact h₁
  · exact h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hD₁ u) (by decide : 8 ≤ 8 * 2)) hC)

end InwardSequenceStage

end NLW

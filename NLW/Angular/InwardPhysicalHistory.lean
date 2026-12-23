module

public import NLW.Angular.InwardHistoryDefect

import NLW.Angular.InwardHistoryDistance
import NLW.Angular.InwardHistoryStart
import NLW.Angular.InwardStepPhysical
import NLW.Angular.InwardOffSupportStep
import NLW.Angular.InwardResidualHeat
import NLW.Angular.OffIncidentSolution
import NLW.Angular.InwardFirstPhysical
import NLW.Angular.FirstOrderUniform
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite inward histories from balanced physical packets -/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile

private theorem jetSeminorm_eq_zero_of_eventually_zero {a : ℝ} (f : SlowProfile a)
    (z : profileDomain a) (h : f.representative =ᶠ[𝓝[profileDomain a] z.val] 0)
    (n j : ℕ) : f.jetSeminorm n j z = 0 := by
  unfold jetSeminorm profileJetSeminorm
  rw [← tsum_zero]
  apply tsum_congr
  intro q
  rw [profile_jet_eq_of_eventuallyEq z.property h n q]
  change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ)
    (profileDomain a) z.val‖ = 0
  rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

private theorem initial_germs_zero {N Λ : ℕ} {a : ℝ} {A : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam) (z : profileDomain a)
    (hz : ∀ k : AngularIndex N, z.val.2 - (z.val.1 - 1) • incidentVelocity N Λ k ∉ tsupport lam) :
    p.F0.representative =ᶠ[𝓝[profileDomain a] z.val] 0 ∧
      p.F1Nonresonant.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
  let U : Set ProfilePoint :=
    ⋂ k : AngularIndex N, (fun x : ProfilePoint =>
      x.2 - (x.1 - 1) • incidentVelocity N Λ k) ⁻¹' (tsupport lam)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun k =>
    (isClosed_closure : IsClosed (tsupport lam)).isOpen_compl.preimage (continuous_snd.sub
      ((continuous_fst.sub continuous_const).smul continuous_const))
  have hzU : z.val ∈ U := mem_iInter.mpr hz
  have hq (x : profileDomain a) (hx : x.val ∈ U) : p.qIn x = 0 := by
    ext q
    rw [p.qIn_apply, RapidSeries.zero_apply]
    have he := (incident_series_eq_zero_of_envelope_eq_zero A
      (fun k => image_eq_zero_of_notMem_tsupport (mem_iInter.mp hx k))).2.1
    exact congrFun he q
  have hF (x : profileDomain a) (hx : x.val ∈ U) :
      p.F0.representative =ᶠ[𝓝[profileDomain a] x.val] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx), self_mem_nhdsWithin] with y hy hya
    funext q
    rw [p.F0.representative_apply ⟨y, hya⟩ q, p.F0_eq, radialPrimitive_apply,
      hq ⟨y, hya⟩ hy, latticeRadialPrimitive]
    change (0 : ℂ) / _ = 0
    exact zero_div _
  refine ⟨hF z hzU, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU), self_mem_nhdsWithin] with y hy hya
  let x : profileDomain a := ⟨y, hya⟩
  have hdir (v : ProfilePoint) (q : WaveLattice) : directionalDerivation v p.F0 x q = 0 := by
    rw [directionalDerivation_apply]
    have he := congrFun ((profileDirectionalDerivative_eventuallyEq v
      (hF x hy)).eq_of_nhdsWithin hya) q
    simpa [profileDirectionalDerivative, fderivWithin_const_apply] using he
  have htime : eval x (fastTemporalDerivation A.P (kappaDerivation a p.F0)) = 0 := by
    ext q
    change fastTemporalDerivation A.P (kappaDerivation a p.F0) x q = 0
    rw [fastTemporalDerivation_apply]
    change _ * directionalDerivation (1, 0) p.F0 x q = 0
    rw [hdir, mul_zero]
  have h₁ : eval x (fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p.F0)) = 0 := by
    ext q
    change fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ a p.F0) x q = 0
    rw [fastSpatialDerivation₁_apply]
    change _ * directionalDerivation (0, (1, 0)) p.F0 x q = 0
    rw [hdir, mul_zero]
  have h₂ : eval x (fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p.F0)) = 0 := by
    ext q
    change fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ a p.F0) x q = 0
    rw [fastSpatialDerivation₂_apply]
    change _ * directionalDerivation (0, (0, 1)) p.F0 x q = 0
    rw [hdir, mul_zero]
  have he : eval x (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 := by
    simp only [firstInwardForcing, profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
      map_add, map_sub, map_mul, htime, h₁, h₂,
      show eval x p.qIn = 0 from hq x hy, mul_zero, zero_mul, sub_zero, add_zero]
  funext q
  rw [p.F1Nonresonant.representative_apply x q, p.F1Nonresonant_apply, Pi.zero_apply]
  change -(eval x (firstInwardForcing A.P A.d Λ p.F0 p.qIn)) q / _ = 0
  rw [he, RapidSeries.zero_apply, neg_zero, zero_div]

private theorem profileSlowWeight_le_of_incident_mem {N Λ : ℕ} {S : Set (ℝ × ℝ)}
    (z : ProfilePoint) (k : AngularIndex N) (b s : ℕ)
    (hz : z.2 - (z.1 - 1) • incidentVelocity N Λ k ∈ S) :
    profileSlowWeight S b s z ≤
      (∑ k : AngularIndex N, (1 + ‖incidentVelocity N Λ k‖) ^ s) *
        (1 + |z.1|) ^ (b + s) := by
  classical
  let v := incidentVelocity N Λ k
  have hdist := Metric.infDist_le_dist_of_mem (x := z.2) hz
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs] at hdist
  have ht : |z.1 - 1| ≤ 1 + |z.1| := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_one, add_comm] using abs_sub_le z.1 (0 : ℝ) 1
  have hb : 1 + Metric.infDist z.2 S ≤ (1 + ‖v‖) * (1 + |z.1|) := by
    have h := hdist.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg v))
    change Metric.infDist z.2 S ≤ (1 + |z.1|) * ‖v‖ at h
    linarith only [h, abs_nonneg z.1]
  calc
    _ ≤ (1 + |z.1|) ^ b * ((1 + ‖v‖) * (1 + |z.1|)) ^ s :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one Metric.infDist_nonneg) hb _) (by positivity)
    _ = (1 + ‖v‖) ^ s * (1 + |z.1|) ^ (b + s) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : AngularIndex N => (1 + ‖incidentVelocity N Λ i‖) ^ s)
        (fun i _ => by positivity) (Finset.mem_univ k)) (by positivity)

/-- Both canonical input coefficients have uniform time and distance weights
relative to the actual initial envelope supports. -/
theorem exists_uniform_weighted_firstInwardInput_jets {ι : Type*} {N Λ : ℕ} {a : ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ u, InitialProfile a (incidentLabels hN hΛ) (lam u))
    (ha : 1 / 2 ≤ a) (hlam : ∀ u, ContDiff ℝ ∞ (lam u))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAmp : ∀ u m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ B m)
    (hq : ∀ u (k : AngularIndex N), ∀ t ≥ a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (n j b s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      profileSlowWeight (tsupport (lam u)) b s z * (p u).F0.jetSeminorm n j z ≤ C ∧
      profileSlowWeight (tsupport (lam u)) b s z * (p u).F1Nonresonant.jetSeminorm n j z ≤ C := by
  classical
  let A := incidentLabels hN hΛ
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha
  have hQ := exists_uniform_jetSeminorm_incident_qIn hN hΛ p (fun _ => ha) hlam B hB hAmp hq
  have hF : ∀ b n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      (p u).F0.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)) := by
    intro b n j
    obtain ⟨C, hC, hjet⟩ := hQ b n (j + 1)
    have hd : 0 ≤ (A.d : ℝ) / 2 := by positivity
    refine ⟨(A.d : ℝ) / 2 * C, mul_nonneg hd hC, fun u z => ?_⟩
    rw [(p u).F0_eq, mul_assoc]
    exact (jetSeminorm_radialPrimitive_le _ _ n j z).trans
      (mul_le_mul_of_nonneg_left (hjet u z) hd)
  obtain ⟨C₀, hC₀, h₀⟩ := hF (b + s) n j
  obtain ⟨C₁, hC₁, h₁⟩ := exists_uniform_jetSeminorm_F1Nonresonant
    p (fun _ => ha₀) hF hQ (b + s) n j
  let V := ∑ k : AngularIndex N, (1 + ‖incidentVelocity N Λ k‖) ^ s
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨V * (C₀ + C₁), mul_nonneg hV (add_nonneg hC₀ hC₁), fun u z => ?_⟩
  by_cases hz : ∃ k : AngularIndex N, z.val.2 - (z.val.1 - 1) • incidentVelocity N Λ k ∈
      tsupport (lam u)
  · obtain ⟨k, hk⟩ := hz
    have hw := profileSlowWeight_le_of_incident_mem z.val k b s hk
    let X := (1 + |z.val.1|) ^ (b + s)
    have hX : 0 < X := by dsimp only [X]; positivity
    have bound (f : SlowProfile a) (C : ℝ)
        (hf : f.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(↑(b + s) : ℤ)))
        (hC : C ≤ C₀ + C₁) :
        profileSlowWeight (tsupport (lam u)) b s z * f.jetSeminorm n j z ≤ V * (C₀ + C₁) := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hf
      calc
        _ ≤ (V * X) * f.jetSeminorm n j z :=
          mul_le_mul_of_nonneg_right hw (f.jetSeminorm_nonneg n j z)
        _ ≤ (V * X) * (C / X) := mul_le_mul_of_nonneg_left hf (mul_nonneg hV hX.le)
        _ = V * C := by rw [mul_assoc, mul_div_cancel₀ _ hX.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hC hV
    exact ⟨bound _ _ (h₀ u z) (le_add_of_nonneg_right hC₁),
      bound _ _ (h₁ u z) (le_add_of_nonneg_left hC₀)⟩
  · obtain ⟨h₀, h₁⟩ := initial_germs_zero (p u) z (fun k hk => hz ⟨k, hk⟩)
    rw [jetSeminorm_eq_zero_of_eventually_zero _ z h₀,
      jetSeminorm_eq_zero_of_eventually_zero _ z h₁, mul_zero]
    exact ⟨mul_nonneg hV (add_nonneg hC₀ hC₁), mul_nonneg hV (add_nonneg hC₀ hC₁)⟩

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

/-- The normalized order-two successor preserves distance weights relative
to the initial envelope, with scale cost (D^8) at degrees one and two. -/
theorem exists_uniform_weighted_order_two_jets {ι : Type*} {N Λ : ℕ} {a : ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ u, InitialProfile a (incidentLabels hN hΛ) (lam u))
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (D : ι → ℝ) (hD : ∀ u, 1 ≤ D u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcpt : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAmp : ∀ u m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ B m)
    (hq : ∀ u (k : AngularIndex N), ∀ t ≥ a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ι → SlowProfile a)
    (hH₀ : ∀ u (z : profileDomain a) q, q ≠ 0 → H u z q = 0)
    (hH : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ l ≤ n, ∀ w ≤ j, (H u).jetSeminorm l w z ≤ C * D u ^ 2 / (1 + z.val.1 / D u ^ 2) ^ b) :
    let A := incidentLabels hN hΛ
    let F := fun u => (p u).firstInwardInput
    let V := fun u (_ : ℕ) => H u
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := fun u => inwardAxialPotentialUpdate A.P A.d Λ 2 (F u) (V u) Gb
    let R := fun u => inwardResonantKnownResidual A ℓ 2 (F u) (V u) Gb
    ∀ (hR : ∀ u, RapidProfile a univ (R u).representative) (n j b s : ℕ),
      let G := fun u => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fa u) (V u) Gb
        (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1) (hR u))
      ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a), ∀ l ≤ n, ∀ w ≤ j,
        profileSlowWeight (tsupport (lam u)) b s z * (G u 0).jetSeminorm l w z ≤ C ∧
        profileSlowWeight (tsupport (lam u)) b s z * (G u 1).jetSeminorm l w z ≤ C * D u ^ 8 ∧
        profileSlowWeight (tsupport (lam u)) b s z * (G u 2).jetSeminorm l w z ≤ C * D u ^ 8 := by
  intro A F V Gb Fa R hR
  let S := fun u => tsupport (lam u)
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  have hF₀ (u) : F u 0 = (p u).F0 := by simp [F, InitialProfile.firstInwardInput]
  have hF₁ (u) : F u 1 = (p u).F1Nonresonant := by simp [F, InitialProfile.firstInwardInput]
  have hF₂ (u) : F u 2 = 0 := by simp [F, InitialProfile.firstInwardInput]
  have hseed (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ m < 2, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (F u m).jetSeminorm l w z ≤ C * D u ^ (8 * m) := by
    obtain ⟨C, hC, hb⟩ := uniform_bounded_orders
      (fun l w => exists_uniform_weighted_firstInwardInput_jets hN hΛ p ha.1 hlam B hB hAmp hq l w b s)
      (fun _ _ {_ _} h hb u z => ⟨(hb u z).1.trans h, (hb u z).2.trans h⟩) n j
    refine ⟨C, hC, fun u z m hm l hl w hw => ?_⟩
    have h := hb l hl w hw u z
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [hF₀, Nat.mul_zero, pow_zero, mul_one]
      exact h.1
    · rw [hF₁, Nat.mul_one]
      exact h.2.trans (le_mul_of_one_le_right hC (one_le_pow₀ (hD u)))
  have hbackground (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ m ≤ 2 - 2, ∀ l ≤ n, ∀ w ≤ j, (V u m).jetSeminorm l w z ≤
        C * D u ^ (8 * m + 2) / (1 + z.val.1 / D u ^ 2) ^ b := by
    obtain ⟨C, hC, hb⟩ := hH n j b
    refine ⟨C, hC, fun u z m hm l hl w hw => ?_⟩
    have : m = 0 := by omega
    subst m
    exact hb u z l hl w hw
  obtain ⟨hRapid, hcorr⟩ := exists_uniform_spatial_jetSeminorm_inward_fast_corrections
    (a := fun _ => a) (D := D) (S := S) hN hΛ (i := 2) le_rfl
    (fun _ => ha) hD hlam hcpt B hAmp hq ℓ c F V
    (fun u z q hq₀ => by
      rw [hF₀]
      exact not_not.mp fun h => ((p u).support_F0 z h).2.1 hq₀)
    (fun u => hF₀ u ▸ (p u).profilePrincipal_F0_eq_zero)
    (fun u _ => hH₀ u) hseed hbackground
  let U := fun u => IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u) ha₀ (hR u)
  let U' := fun u => IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcpt u) (hq u) ha₀ (hRapid u)
  have hU (u) : U u = U' u := by
    apply SlowProfile.ext
    intro z q
    dsimp only [U, U']
    rw [IncidentLabels.incident_transport_velocity_apply, IncidentLabels.incident_transport_velocity_apply,
      IncidentLabels.off_incident_velocity_apply, IncidentLabels.off_incident_velocity_apply]
  let Fr := fun u => inwardResonantPotentialUpdate A.d 2 (Fa u) (U u)
  let G := fun u => inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fr u) (V u) Gb
  have hFr (u) (m : ℕ) (hm : m ≠ 1) : Fr u m = F u m := by
    dsimp only [Fr, Fa, inwardResonantPotentialUpdate, inwardAxialPotentialUpdate]
    rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hG (u) (m : ℕ) (hm : m ≠ 2) : G u m = Fr u m :=
    inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (Fr u) (V u) Gb hm
  have hcorr' (l w b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      profileSlowWeight (S u) b s z * (Fa u 1 - F u 1).jetSeminorm l w z ≤ C * D u ^ 8 ∧
      profileSlowWeight (S u) b s z * (G u 1 - Fa u 1).jetSeminorm l w z ≤ C * D u ^ 8 := by
    obtain ⟨C, hC, hb⟩ := hcorr l w b s
    refine ⟨C, hC, fun u z => ?_⟩
    have he : G u = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
        (Fa u) (V u) Gb (U' u) := by
      rw [← hU u]
      rfl
    rw [he]
    exact hb u z
  have hbefore (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      ∀ m < 2, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (Fr u m).jetSeminorm l w z ≤ C * D u ^ (8 * m) := by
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
    · have hadd (f g : SlowProfile a) : (g.jetSeminorm l w z) ≤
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
  change ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain a), ∀ l ≤ n, ∀ w ≤ j,
    profileSlowWeight (S u) b s z * (G u 0).jetSeminorm l w z ≤ C ∧
    profileSlowWeight (S u) b s z * (G u 1).jetSeminorm l w z ≤ C * D u ^ 8 ∧
    profileSlowWeight (S u) b s z * (G u 2).jetSeminorm l w z ≤ C * D u ^ 8
  obtain ⟨C, hC, hb⟩ := hbefore n j b s
  obtain ⟨E, hE, he⟩ := uniform_bounded_orders
    (fun l w => exists_uniform_spatial_jetSeminorm_inward_principal_update
      (a := fun _ => a) (D := D) (S := S) A.P_pos A.d_pos (Λ := Λ) (i := 2) le_rfl
      (fun _ => ha₀) hD ℓ c Fr V (fun u => (hFr u 2 (by decide)).trans (hF₂ u))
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

/-- Balanced packets with separated physical scales produce a common finite
inward history. On every eligible slab, the history has the adjusted first
heat coefficient, cancels the residual at all nonzero labels through each
stage order, and has uniform time and distance weights on the fast jets.
The spherical jets retain their heat-scale bounds in the history. -/
theorem exists_weighted_inward_packet_history_physical {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∀ (ι : Type*) (J D D₁ : ι → ℝ) (d : ℝ) (hd : 1 ≤ d) (hdD : ∀ u, d ≤ D u),
        (∀ u, 120 * D u ≤ D₁ u) → (∀ u, D₁ u ≤ J u) →
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d) (a₀ : ℝ),
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ ∀ a ∈ Ico a₀ 1,
          ∃ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
            (H₀ : ι → InwardSmoothBackground a)
            (S : ℕ → InwardSequenceStage a (fun u => (P u).count)),
            let source := fun u => globalFirstHeatSource N Λ (P u).centers (P u).envelope
              (P u).radius_ge_one (hd.trans (hdD u))
            let V := fun r u k m => ((S r).slow u m).chart ((P u).centers k)
              (P u).chart_pos (P u).chart_lt (P u).chart_inside
            InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S ∧
            (∀ r ≤ M, ∀ u, (S r).slow u 0 = H₀ u) ∧
            (∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (H₀ u) ∧
              SolvesInwardSphericalHeat (J u) (source u) (H₀ u)) ∧
            (∀ (u : ι) {L : ℕ} {Fphys : Fin (P u).count → ℕ → SlowProfile a}
              {Hphys : ℕ → InwardSmoothBackground a}, 0 < L →
              InwardPacketStage (P u) (p u) c L Fphys Hphys (D₁ u) →
              (∀ t ≥ a, ∀ y : UnitSphere, (Hphys 0).value (t, y) = (H₀ u).value (t, y)) ∧
              ∀ k, (Hphys 0).chart ((P u).centers k) (P u).chart_pos
                (P u).chart_lt (P u).chart_inside = V 0 u k 0) ∧
            (∀ r ≤ M, ∀ u k, InwardDefectStage (p u k) ℓ ((S r).fast u k)
              (V r u k) (radialPotentialCoeff a c ℓ) (r + 2)) ∧
            (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
              profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
                j ((S r).fast u k) (V r u k) (radialPotentialCoeff a c ℓ) z q = 0) ∧
            (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
              ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
                profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                  ((S r).fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) := by
  intro hN₀ A
  obtain ⟨aPhys, aStar, B, C, c, haPhys, haStar, haStar₁, hℓ, hBC, hc₀, hc₁, hrec, hphys⟩ :=
    exists_weighted_inward_packet_step_physical hN hΛ
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  refine ⟨aStar, c, haStar, haStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro ι J D D₁ d hd hdD hDD₁ hD₁J
  obtain ⟨P, _, henv, _, hstartPhys⟩ := hphys ι J D D₁ d hd hdD hDD₁ hD₁J
  have hscale u := inward_packet_history_scale_bounds hd (hdD u) (hDD₁ u) (hD₁J u)
  have hD (u : ι) := (hscale u).1
  have hJ (u : ι) := (hscale u).2.1
  have hD₁ (u : ι) := (hscale u).2.2
  obtain ⟨δ, hδ, hseq⟩ := InwardSequenceStage.exists_weighted_inward_packet_sequence
    hN hΛ c ℓ M hD hJ hD₁ P C henv
  let a₀ := max aPhys (1 - δ)
  refine ⟨P, a₀, ⟨haPhys.1.trans (le_max_left _ _), max_lt haPhys.2 (sub_lt_self 1 hδ)⟩, ?_⟩
  intro a ha
  have ha' : a ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨haPhys.1.trans ((le_max_left _ _).trans ha.1), ha.2.le⟩
  obtain ⟨p, H₀, hforcing, hheat, hagree, hslow, ha₀, hq, hR, _, hnr, _, hfast⟩ :=
    hstartPhys a ⟨(le_max_left _ _).trans ha.1, ha.2⟩
  let V := fun u k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun u k => (p u k).firstInwardInput
  let Gb := radialPotentialCoeff a c ℓ
  let Fa := fun u k => inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb
  let G := fun u k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fa u k) (V u k) Gb
    (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hq u k) ha₀ (hR u k))
  let F₁ := fun u k => G u k 1
  let F₂ := fun u k => G u k 2
  have hinit : InwardSequenceStage.Bounds P D₁ A p 0 (InwardSequenceStage.initial P p F₁ F₂ H₀) := by
    apply InwardSequenceStage.initial_bounds P D₁ p F₁ F₂ H₀ hnr _ hslow
    intro n j b
    obtain ⟨K, hK, hb⟩ := hfast n j b
    refine ⟨K, hK, fun u k l hl w hw z => ?_⟩
    have h := hb u k l hl w hw z
    have hz := ha₀.trans z.property.1
    refine ⟨h.1, h.2.1, h.2.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hD₁ u) (by decide)) hK
  obtain ⟨S, hS, hist⟩ := hseq ha' ((le_max_right _ _).trans ha.1) p F₁ F₂ H₀ hinit
  have hdefect := hist.defect_stages P ha₀ hc₀ hrec hforcing hq hD hJ H₀ ⟨hR, hS⟩
  have hzero (r : ℕ) (hr : r ≤ M) (u : ι) : (S r).slow u 0 = H₀ u :=
    ((hist.agree_completed P (Nat.zero_le r) hr).2 u 0 le_rfl).trans
      (congrArg (fun T => T.slow u 0) hS)
  refine ⟨p, H₀, S, hist, hzero, hheat, ?_, hdefect, ?_, ?_⟩
  · intro u L Fphys Hphys hL hstage
    obtain ⟨hvalue, hchart⟩ := hagree u hL hstage
    refine ⟨hvalue, fun k => ?_⟩
    change _ = ((S 0).slow u 0).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    rw [hzero 0 (Nat.zero_le M) u]
    exact hchart k
  · intro r hr u k j hj z q hq₀
    exact (hdefect r hr u k).residual_off_joint_zero j hj z q hq₀
  · have hpropagate := hist.exists_weighted_fast_jets_of_seed P
      (fun u k => tsupport ((P u).envelope k)) ha' hD hJ hD₁ C henv
    suffices hseed : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
        ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
          profileSlowWeight (tsupport ((P u).envelope k)) b s z *
            ((S 0).fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) by
      classical
      intro n j b s
      choose K hK hb using fun r : Fin (M + 1) =>
        hpropagate hseed r.val (Nat.le_of_lt_succ r.isLt) n j b s
      refine ⟨∑ r, K r, Finset.sum_nonneg fun r _ => hK r, ?_⟩
      intro r hr u k m hm l hl w hw z
      let stage : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      exact (hb stage u k m hm l hl w hw z).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun t _ => hK t) (Finset.mem_univ stage))
          (pow_nonneg (zero_le_one.trans (hD₁ u)) _))
    let I := Σ u : ι, Fin (P u).count
    let scale (x : I) := D₁ x.1
    let lam (x : I) := (P x.1).envelope x.2
    let H (x : I) := V x.1 x.2 0
    let amp : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
    have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam x)) y‖ ≤ ‖amp‖ * C m := by
      have he : incidentAmplitude N Λ (lam x) = fun y => amp • lam x y := by
        funext y
        simp only [incidentAmplitude, amp, smul_eq_mul, div_mul_eq_mul_div]
      rw [he, iteratedFDeriv_const_smul_apply'
        (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
      exact mul_le_mul_of_nonneg_left (henv x.1 x.2 m y) (norm_nonneg _)
    obtain ⟨L, hL, htransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
    have hH (n j b : ℕ) : ∃ K ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
        ∀ l ≤ n, ∀ w ≤ j, (H x).jetSeminorm l w z ≤
          K * scale x ^ 2 / (1 + z.val.1 / scale x ^ 2) ^ b := by
      obtain ⟨K, hK, hb⟩ := hslow n b
      let total := ∑ l ∈ Finset.range (n + 1), L l * K
      have hLK l : 0 ≤ L l * K := mul_nonneg (hL l) hK
      refine ⟨total, Finset.sum_nonneg fun l _ => hLK l, fun x z l hl w _ => ?_⟩
      let W (t : ℝ) := K * scale x ^ 2 / (1 + t / scale x ^ 2) ^ b
      have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
        have ht₀ := ha₀.trans ht
        dsimp only [W]
        positivity
      refine (htransfer (hD x.1) (hJ x.1) ((P x.1).centers x.2) (H₀ x.1).smooth
        (fun _ _ _ => rfl) W hW l w
          (fun m v hmv => hb x.1 m v (hmv.trans hl)) z).trans ?_
      have hz := ha₀.trans z.property.1
      dsimp only [W]
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ => hLK l) (Finset.mem_range_succ_iff.mpr hl))
        (sq_nonneg _)) (by positivity)
    have hH₀ (x : I) (z : profileDomain a) (q : WaveLattice) (hq₀ : q ≠ 0) : H x z q = 0 :=
      inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (H₀ x.1).smooth z hq₀
    have hseed := exists_uniform_weighted_order_two_jets hN₀ hΛ (fun x : I => p x.1 x.2)
      ha' scale (fun x => hD₁ x.1) (fun x => (P x.1).envelope_smooth x.2)
      (fun x => (P x.1).envelope_compact x.2) (fun m => ‖amp‖ * C m)
      (fun m => mul_nonneg (norm_nonneg _) (hBC m).2) hAmp (fun x => hq x.1 x.2)
      c ℓ H hH₀ hH (fun x => hR x.1 x.2)
    intro n j b s
    obtain ⟨K, hK, hb⟩ := hseed n j b s
    refine ⟨K, hK, fun u k m hm l hl w hw z => ?_⟩
    have h := hb (⟨u, k⟩ : I) z l hl w hw
    have he := InwardSequenceStage.initial_fast_eq_order_two_successor P (p := p)
      (c := c) (ℓ := ℓ) H₀ (fun u k =>
        IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
          ((P u).envelope_compact k) (hq u k) ha₀ (hR u k)) u k
    rw [hS, he]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · simpa only [Nat.mul_zero, pow_zero, mul_one] using h.1
    · exact h.2.1
    · exact h.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hD₁ u) (by decide)) hK)

end NLW

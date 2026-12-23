module

public import NLW.Angular.InwardVaryChoice

import NLW.Angular.InwardJointRecursion
import NLW.Angular.InwardStepPhysical
import NLW.Angular.InwardVaryIncident
import NLW.Angular.InwardVarySeed
import NLW.Angular.InwardVaryFirst
import NLW.Angular.InwardVarySharp
import NLW.Angular.InwardVaryInduction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform canonical inward histories at varying physical starts -/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- Balanced packets have canonical singleton histories at every sufficiently late
start. One budget at each choice of jet and weight orders works for all packet
indices, starts, and stages. The fast estimates include the partial top coefficient
and retain distance to the incident support. The sharp first fast bound holds
through time two, and the first slow time derivative is uniformly bounded on the
whole closed slab. -/
theorem exists_uniform_weighted_inward_singleton_histories_varying_start
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) : (by
  exact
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
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ (∀ u, 1 ≤ D u ∧ 12 * D u ≤ J u) ∧
          let I : Type _ := ι × {t : ℝ // t ∈ Ico a₀ 1}
          let a : I → ℝ := fun x => x.2.val
          let Q := fun x : I => P x.1
          ∃ (p : ∀ (x : I) k, InitialProfile (a x) A ((Q x).envelope k))
            (H₀ : ∀ x : I, InwardSmoothBackground (a x))
            (S : ∀ x : I, ℕ → InwardSequenceStage (a x) (fun _ : Unit => (Q x).count))
            (ha₀ : ∀ x : I, 0 ≤ a x)
            (hquarter : ∀ (x : I) k (j : AngularIndex N), ∀ t ∈ Ici (a x), ∀ y,
              |angularTemporal N j * incidentAmplitude N Λ ((Q x).envelope k) y *
                burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
            (∀ x : I,
              let packet := fun _ : Unit => Q x
              let source := globalFirstHeatSource N Λ (Q x).centers (Q x).envelope
                (Q x).radius_ge_one (hd.trans (hdD x.1))
              let V := fun r k m => ((S x r).slow () m).chart ((Q x).centers k)
                (Q x).chart_pos (Q x).chart_lt (Q x).chart_inside
              InwardSequenceStage.History packet (fun _ => D₁ x.1) hN₀ hΛ (fun _ => p x)
                c ℓ M (S x) ∧
              (let V₀ := fun k (_ : ℕ) => (H₀ x).chart ((Q x).centers k)
                 (Q x).chart_pos (Q x).chart_lt (Q x).chart_inside
               let F := fun k => (p x k).firstInwardInput
               let Gb := radialPotentialCoeff (a x) c ℓ
               let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V₀ k) Gb
               ∃ hR : ∀ k, RapidProfile (a x) univ (R k).representative,
                 let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                   (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V₀ k) Gb) (V₀ k) Gb
                   (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((Q x).envelope_smooth k)
                     ((Q x).envelope_compact k) (hquarter x k) (ha₀ x) (hR k))
                 S x 0 = InwardSequenceStage.initial packet (fun _ => p x)
                   (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ x)) ∧
              (∀ k, resonantModes A.P A.d Λ
                (firstInwardForcing A.P A.d Λ (p x k).F0 (p x k).qIn) = 0) ∧
              (∀ k (s : ℝ), a x < s → ∀ w,
                incidentHeatSource N Λ ((Q x).envelope k) s w 0 =
                  slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ ((Q x).envelope k))
                    (incidentVelocity N Λ) (angularDamping N Λ) s w) ∧
              (∀ r ≤ M, (S x r).slow () 0 = H₀ x) ∧
              (inward_adjusted_heat_rule (J x.1) (D₁ x.1) (Q x).correction 0 source (H₀ x) ∧
                SolvesInwardSphericalHeat (J x.1) source (H₀ x)) ∧
              (∀ r ≤ M, SolvesInwardSphericalHeat (J x.1)
                (inwardStepHeatSource (Q x) A c ℓ 2 ((S x r).fast ()) ((S x r).slow ()))
                ((S x r).slow () 0)) ∧
              (∀ r ≤ M, ∀ k, InwardDefectStage (p x k) ℓ ((S x r).fast () k)
                (V r k) (radialPotentialCoeff (a x) c ℓ) (r + 2)) ∧
              (∀ r ≤ M, ∀ k j, j ≤ r + 2 → ∀ (z : profileDomain (a x)) (q : WaveLattice), q ≠ 0 →
                profileResidualCoeff (inwardProfileOperators (a x) A.P A.d Λ)
                  (kappa (a x)) (ell (a x) ℓ) j ((S x r).fast () k) (V r k)
                  (radialPotentialCoeff (a x) c ℓ) z q = 0)) ∧
            (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
              (∀ r ≤ M, ∀ x k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a x),
                profileSlowWeight (tsupport ((Q x).envelope k)) b s z *
                  ((S x r).fast () k m).jetSeminorm l w z ≤ C * D₁ x.1 ^ (8 * m)) ∧
              (∀ r ≤ M, ∀ x m, m ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
                ∀ t ≥ a x, ∀ y : UnitSphere,
                  |scaledSphereWord (J x.1) w (fun v => iteratedDerivWithin l
                    (fun t' => ((S x r).slow () m).value (t', v)) (Ici (a x)) t) y| ≤
                    C * D₁ x.1 ^ (8 * m + 2) / (1 + t / D₁ x.1 ^ 2) ^ b)) ∧
            (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
              ∀ x r, r ≤ M → ∀ k (z : profileDomain (a x)),
                (kappaDerivation (a x) (((S x r).slow () 0).chart ((Q x).centers k)
                  (Q x).chart_pos (Q x).chart_lt (Q x).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
                (z.val.1 ≤ 2 → ((S x r).fast () k 1).jetSeminorm n j z ≤ Cfast))) := by
  classical
  intro hN₀ A
  obtain ⟨aPhys, aStar, B, C, c, haPhys, hStar, hStar₁, hℓ, hBC, hc₀, hc₁, hrec, hphys⟩ :=
    exists_weighted_inward_packet_step_physical hN hΛ
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  refine ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro ι J D D₁ d hd hdD hDD₁ hD₁J
  obtain ⟨P, hscale, henv, hcorr, hstart⟩ := hphys ι J D D₁ d hd hdD hDD₁ hD₁J
  have hD (u : ι) := (hscale u).1
  have hJ (u : ι) := (hscale u).2.1
  have hD₁ (u : ι) := (hscale u).2.2
  obtain ⟨δ, hδ, hseq⟩ := InwardSequenceStage.exists_weighted_inward_packet_sequence
    hN hΛ c ℓ M hD hJ hD₁ P C henv
  obtain ⟨b, hb, _, hincident⟩ := exists_uniform_weighted_packet_incident_jets_varying_start
    hN hΛ P C (fun m => (hBC m).2) henv
  let a₀ := max (max aPhys aDiag) (max (1 - δ) b)
  have ha₀ : a₀ ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨haPhys.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      max_lt (max_lt haPhys.2 haDiag.2) (max_lt (sub_lt_self 1 hδ) hb.2)⟩
  refine ⟨P, a₀, ha₀, fun u => ⟨hD u, hJ u⟩, ?_⟩
  let I : Type _ := ι × {t : ℝ // t ∈ Ico a₀ 1}
  let a (x : I) : ℝ := x.2.val
  let Q (x : I) := P x.1
  have haPhys' (x : I) : a x ∈ Ico aPhys 1 :=
    ⟨(le_max_left _ _).trans ((le_max_left _ _).trans x.2.property.1), x.2.property.2⟩
  have haDiag' (x : I) : aDiag ≤ a x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans x.2.property.1)
  have haSeq (x : I) : 1 - δ ≤ a x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans x.2.property.1)
  have haInc (x : I) : b ≤ a x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans x.2.property.1)
  have ha (x : I) : a x ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans x.2.property.1, x.2.property.2.le⟩
  choose p H hforcing hheat _ hslow hnonneg hq hR _ hnr _ hfast using
    fun x : I => hstart (a x) (haPhys' x)
  let V (x : I) (u : ι) (k : Fin (P u).count) (_ : ℕ) :=
    (H x u).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F (x : I) (u : ι) (k : Fin (P u).count) := (p x u k).firstInwardInput
  let Gb (x : I) := radialPotentialCoeff (a x) c ℓ
  let G (x : I) (u : ι) (k : Fin (P u).count) :=
    inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F x u k) (V x u k) (Gb x)) (V x u k) (Gb x)
      (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hq x u k) (hnonneg x) (hR x u k))
  let F₁ (x : I) := fun u k => G x u k 1
  let F₂ (x : I) := fun u k => G x u k 2
  have hinit (x : I) : InwardSequenceStage.Bounds P D₁ A (p x) 0
      (InwardSequenceStage.initial P (p x) (F₁ x) (F₂ x) (H x)) := by
    apply InwardSequenceStage.initial_bounds P D₁ (p x) (F₁ x) (F₂ x) (H x)
      (hnr x) _ (hslow x)
    intro n j b
    obtain ⟨K, hK, h⟩ := hfast x n j b
    refine ⟨K, hK, fun u k l hl w hw z => ?_⟩
    have hz := (hnonneg x).trans z.property.1
    obtain ⟨h₀, h₁, h₂⟩ := h u k l hl w hw z
    refine ⟨h₀, h₁, h₂.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hD₁ u) (by decide)) hK
  -- Select the packet at its own start using the common-slab history.
  choose T hT hHistory using fun x : I =>
    hseq (ha x) (haSeq x) (p x) (F₁ x) (F₂ x) (H x) (hinit x)
  let p' (x : I) := p x x.1
  let H₀ (x : I) := H x x.1
  let S (x : I) (r : ℕ) := (T x r).reindex (fun _ : Unit => x.1)
  have hist (x : I) := (hHistory x).reindex (fun _ : Unit => x.1)
  have hstage (x : I) : S x 0 = InwardSequenceStage.initial (fun _ : Unit => Q x)
      (fun _ => p' x) (fun _ k => G x x.1 k 1) (fun _ k => G x x.1 k 2) (fun _ => H₀ x) :=
    (congrArg (fun U => U.reindex (fun _ : Unit => x.1)) (hT x)).trans
      (InwardSequenceStage.reindex_initial P _ _ _ _ _)
  have hzero (x : I) (r : ℕ) (hr : r ≤ M) : (S x r).slow () 0 = H₀ x :=
    (((hist x).agree_completed (fun _ : Unit => Q x) (Nat.zero_le r) hr).2 () 0 le_rfl).trans
      (congrArg (fun U => U.slow () 0) (hstage x))
  have hdiag (x : I) (u : ι) (k : Fin (P u).count) :=
    (hdiagOnSlab (haDiag' x) ((P u).envelope k) ((P u).envelope_smooth k)
      ((P u).envelope_range k)).1
  refine ⟨p', H₀, S, hnonneg, fun x => hq x x.1, ?_, ?_⟩
  · intro x
    have hdefect := (hHistory x).defect_stages P (hnonneg x) hc₀ hrec (hforcing x)
      (hq x) hD hJ (H x) ⟨hR x, hT x⟩
    refine ⟨hist x, ⟨hR x x.1, hstage x⟩, hforcing x x.1, hdiag x x.1,
      hzero x, hheat x x.1, ?_, fun r hr => hdefect r hr x.1, ?_⟩
    · intro r hr
      exact (hHistory x).first_heat_equation P hD (fun u => by
        rw [hT x]
        exact (hheat x u).2) (hdiag x) hr x.1
    · intro r hr k j hj z q hq₀
      exact (hdefect r hr x.1 k).residual_off_joint_zero j hj z q hq₀
  · -- Apply the estimates to all packet and start pairs at once.
    obtain ⟨K, L, _, hK, hL, _, hfirst⟩ :=
      exists_uniform_inward_first_heat_jets_of_packet_data hN₀ hΛ B C (fun m => (hBC m).2)
    have hs := hfirst Q (fun x => ⟨hnonneg x, (ha x).2⟩) hd
      (fun x => hD x.1) (fun x => hJ x.1) (fun x => hD₁ x.1)
      (fun x => henv x.1) (fun x => hcorr x.1) H₀ (fun x => (hheat x x.1).1)
    have hfast₀ := InwardSequenceStage.exists_uniform_weighted_fast_jets_of_varying_seed
      Q p' H₀ (S₀ := fun x => S x 0) ha hnonneg (fun x => hD₁ x.1) C
      (fun x => henv x.1) (fun x => hq x x.1) (fun x => ⟨hR x x.1, hstage x⟩)
      (fun n j b s => by
        obtain ⟨E, hE, h⟩ := hincident n j b s
        exact ⟨E, hE, fun x k z => (h (fun _ => a x) (fun _ => haInc x) (p x) x.1 k z).2⟩)
      (fun n j b => ⟨L n b, hL n b, fun x k z => hs.2.1 n j b x k z⟩)
    have hslow₀ (n b : ℕ) : ∃ E ≥ (0 : ℝ), ∀ x l (w : List (Fin 3 × Fin 3)),
        l + w.length ≤ n → ∀ t ≥ a x, ∀ y : UnitSphere,
          |scaledSphereWord (J x.1) w (fun v => iteratedDerivWithin l
            (fun t' => ((S x 0).slow () 0).value (t', v)) (Ici (a x)) t) y| ≤
            E * D₁ x.1 ^ 2 / (1 + t / D₁ x.1 ^ 2) ^ b := by
      refine ⟨K n b, hK n b, fun x l w hw t ht y => ?_⟩
      rw [hzero x 0 (Nat.zero_le M)]
      have ht₀ := (hnonneg x).trans ht
      refine (hs.1 n b x l w hw t ht y).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (hK n b)) (by positivity))
      split
      · exact le_rfl
      · exact one_le_pow₀ (hD₁ x.1)
    refine ⟨InwardSequenceStage.History.exists_uniform_weighted_jets_of_varying_starts
      Q hist ha (fun x => hD x.1) (fun x => hJ x.1) (fun x => hD₁ x.1)
      C (fun x => henv x.1) (fun x k => tsupport ((Q x).envelope k)) hfast₀ hslow₀, ?_⟩
    apply InwardSequenceStage.exists_uniform_first_jets_of_varying_starts hN₀ hΛ c ℓ
      Q ha hnonneg (fun x => hD x.1) (fun x => hJ x.1) p' H₀ S hist C
      (fun m => (hBC m).2) (fun x => henv x.1) (fun x => hq x x.1)
      (fun x => ⟨hR x x.1, hstage x⟩)
      (fun n m => K ((m + 1) + n) 0) (fun n m => hK ((m + 1) + n) 0)
    intro x n m w hw t ht y
    simpa only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] using
      hs.1 ((m + 1) + n) 0 x (m + 1) w (Nat.add_le_add_left hw (m + 1)) t ht y

end NLW

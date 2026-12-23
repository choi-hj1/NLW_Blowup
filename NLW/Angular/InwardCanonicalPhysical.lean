module

public import NLW.Angular.InwardHistoryDefect

import NLW.Angular.InwardHistoryDistance
import NLW.Angular.InwardJointRecursion
import NLW.Angular.InwardPhysicalHistory
import NLW.Angular.InwardResidualHeat
import NLW.Angular.InwardStepPhysical

/-! # Canonical initialization of balanced inward histories

The physical history retains the exact order-two stage that initializes the
later recursion, together with the first forcing identities on the same slab.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- Balanced physical packets produce a finite inward history with the exact
canonical order-two start. On every eligible slab the same history carries
the resonant first-forcing cancellation, the diagonal incident source identity,
and the adjusted first spherical heat solution. The residual vanishes at all
nonzero labels through each stage order, and the fast jets have uniform time
and distance weights. -/
theorem exists_weighted_inward_packet_history_canonical_physical {N Λ : ℕ}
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
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ (∀ u, 1 ≤ D u ∧ 12 * D u ≤ J u) ∧
          ∀ a ∈ Ico a₀ 1,
          ∃ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
            (H₀ : ι → InwardSmoothBackground a)
            (S : ℕ → InwardSequenceStage a (fun u => (P u).count)) (ha₀ : 0 ≤ a)
            (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
              |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
                burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
            let source := fun u => globalFirstHeatSource N Λ (P u).centers (P u).envelope
              (P u).radius_ge_one (hd.trans (hdD u))
            let V := fun r u k m => ((S r).slow u m).chart ((P u).centers k)
              (P u).chart_pos (P u).chart_lt (P u).chart_inside
            InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S ∧
            (let V₀ := fun u k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
               (P u).chart_pos (P u).chart_lt (P u).chart_inside
             let F := fun u k => (p u k).firstInwardInput
             let Gb := radialPotentialCoeff a c ℓ
             let R := fun u k => inwardResonantKnownResidual A ℓ 2 (F u k) (V₀ u k) Gb
             ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
               let G := fun u k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                 (inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V₀ u k) Gb) (V₀ u k) Gb
                 (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                   ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
               S 0 = InwardSequenceStage.initial P p (fun u k => G u k 1) (fun u k => G u k 2) H₀) ∧
            (∀ u k, resonantModes A.P A.d Λ
              (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
            (∀ u k (s : ℝ), a < s → ∀ w,
              incidentHeatSource N Λ ((P u).envelope k) s w 0 =
                slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ ((P u).envelope k))
                  (incidentVelocity N Λ) (angularDamping N Λ) s w) ∧
            (∀ r ≤ M, ∀ u, (S r).slow u 0 = H₀ u) ∧
            (∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (H₀ u) ∧
              SolvesInwardSphericalHeat (J u) (source u) (H₀ u)) ∧
            (∀ r ≤ M, ∀ u, SolvesInwardSphericalHeat (J u)
              (inwardStepHeatSource (P u) A c ℓ 2 ((S r).fast u) ((S r).slow u)) ((S r).slow u 0)) ∧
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
  obtain ⟨aPhys, aStar, _, C, c, haPhys, haStar, haStar₁, hℓ, hBC, hc₀, hc₁, hrec, hphys⟩ :=
    exists_weighted_inward_packet_step_physical hN hΛ
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  refine ⟨aStar, c, haStar, haStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro ι J D D₁ d hd hdD hDD₁ hD₁J
  obtain ⟨P, hscale, henv, _, hstartPhys⟩ := hphys ι J D D₁ d hd hdD hDD₁ hD₁J
  have hD (u : ι) := (hscale u).1
  have hJ (u : ι) := (hscale u).2.1
  have hD₁ (u : ι) := (hscale u).2.2
  obtain ⟨δ, hδ, hseq⟩ := InwardSequenceStage.exists_weighted_inward_packet_sequence
    hN hΛ c ℓ M hD hJ hD₁ P C henv
  let a₀ := max aPhys (max aDiag (1 - δ))
  refine ⟨P, a₀, ⟨haPhys.1.trans (le_max_left _ _),
    max_lt haPhys.2 (max_lt haDiag.2 (sub_lt_self 1 hδ))⟩, fun u => ⟨hD u, hJ u⟩, ?_⟩
  intro a ha
  have haPhys' : aPhys ≤ a := (le_max_left _ _).trans ha.1
  have haDiag' : aDiag ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha.1)
  have haSeq : 1 - δ ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha.1)
  have ha' : a ∈ Icc (1 / 2 : ℝ) 1 := ⟨haPhys.1.trans haPhys', ha.2.le⟩
  have hdiag (u : ι) (k : Fin (P u).count) :=
    (hdiagOnSlab haDiag' ((P u).envelope k) ((P u).envelope_smooth k)
      ((P u).envelope_range k)).1
  obtain ⟨p, H₀, hforcing, hheat, hagree, hslow, ha₀, hq, hR, _, hnr, _, hfast⟩ :=
    hstartPhys a ⟨haPhys', ha.2⟩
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
  obtain ⟨S, hS, hist⟩ := hseq ha' haSeq p F₁ F₂ H₀ hinit
  have hdefect := hist.defect_stages P ha₀ hc₀ hrec hforcing hq hD hJ H₀ ⟨hR, hS⟩
  have hzero (r : ℕ) (hr : r ≤ M) (u : ι) : (S r).slow u 0 = H₀ u :=
    ((hist.agree_completed P (Nat.zero_le r) hr).2 u 0 le_rfl).trans
      (congrArg (fun T => T.slow u 0) hS)
  refine ⟨p, H₀, S, ha₀, hq, hist, ⟨hR, hS⟩, hforcing, hdiag, hzero, hheat, ?_,
    ?_, hdefect, ?_, ?_⟩
  · intro r hr
    exact hist.first_heat_equation P hD (fun u => by
      rw [hzero 0 (Nat.zero_le M) u]
      exact (hheat u).2) hdiag hr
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

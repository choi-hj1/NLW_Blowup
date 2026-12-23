module

public import NLW.Angular.InwardSelectedHeatTrace
public import NLW.Angular.InwardCoreResidual
public import NLW.Angular.InwardPhysicalExtension
public import NLW.Angular.InwardSlowEvaluatedRemainder

import NLW.Angular.InwardHistoryStart
import NLW.Angular.InwardJointRecursion
import NLW.Angular.InwardPhysicalScale
import NLW.Angular.InwardSlab
import NLW.Angular.InwardVaryFirst
import NLW.Angular.InwardVaryIncident
import NLW.Angular.InwardVaryInduction
import NLW.Angular.InwardVarySeed
import NLW.Angular.InwardVarySharp
import NLW.Angular.InwardRadialExact
import NLW.Radial.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Selected inward histories at the physical start

One packet selection and one adjusted history retain the leading angular margin,
the first heat trace, and the normalized fast seed at the rounded physical scales.
-/

public section

open Set Filter Metric
open scoped Topology ContDiff

namespace NLW

open SlowProfile InwardSequenceStage

/-- The packets selected by the leading sign estimate give one canonical history
at each rounded physical start. The same even truncation supplies the physical
phase extension and the slow logarithmic remainder. -/
theorem exists_inward_sign_history (n : ℕ) (accuracy : ℝ) :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage n accuracy ≤ r ∧ 1 ≤ m ∧ accuracy + 1 ≤ (m : ℝ) ∧
          c 0 = 1 ∧ c 1 = 2 ∧
          (∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          let I := Ioo (0 : ℝ) ε₀
          let ε : I → ℝ := Subtype.val
          let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
          let D := fun u => ε u ^ (-1 / 256 : ℝ)
          let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
          let K := fun u => radialCut (ε u)
          let L := fun u => ε u ^ 2 * ℓ
          ∃ exponent : I → ℕ,
            let α := fun u => 2 / ((exponent u : ℝ) - 1)
            let J := fun u => nullSphereRadius (α u * L u)
            (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
              |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
              0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
              ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u ∧
              a u ∈ Ico (1 / 2 : ℝ) 1 ∧ 4 ≤ K u) ∧
            ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
              (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
              (H₀ : ∀ u, InwardSmoothBackground (a u))
              (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
              (v : I → ℝ → ℝ)
              (hD : ∀ u, 1 ≤ D u)
              (ha₀ : ∀ u, 0 ≤ a u)
              (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
                |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
                  burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
              (∀ u, History (fun _ : Unit => P u) (fun _ => D₁ u)
                hN₀ hΛ (fun _ => p u) c ℓ r (S u)) ∧
              (∀ u,
                let V := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
                  (P u).chart_pos (P u).chart_lt (P u).chart_inside
                let F := fun k => (p u k).firstInwardInput
                let Gb := radialPotentialCoeff (a u) c ℓ
                let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
                ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
                  let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                    (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
                    (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                      ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
                  S u 0 = initial (fun _ : Unit => P u) (fun _ => p u)
                    (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u)) ∧
              (∀ u k, resonantModes A.P A.d Λ
                (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
              (∀ u s, s ≤ r → (S u s).slow () 0 = H₀ u) ∧
              (∀ u,
                let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
                  (P u).radius_ge_one (hD u)
                inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
                  SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
              (∀ u s, s ≤ r → SolvesInwardSphericalHeat (J u)
                (inwardStepHeatSource (P u) A c ℓ 2 ((S u s).fast ()) ((S u s).slow ()))
                ((S u s).slow () 0)) ∧
              (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
                (∀ q ≤ r, ∀ u k i, i ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
                  profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                    ((S u q).fast () k i).jetSeminorm l w z ≤ C * D₁ u ^ (8 * i)) ∧
                (∀ q ≤ r, ∀ u i, i ≤ q → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
                  ∀ t ≥ a u, ∀ y : UnitSphere,
                    |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
                      (fun t' => ((S u q).slow () i).value (t', x)) (Ici (a u)) t) y| ≤
                      C * D₁ u ^ (8 * i + 2) / (1 + t / D₁ u ^ 2) ^ b)) ∧
              (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
                ∀ u q, q ≤ r → ∀ k (z : profileDomain (a u)),
                  (kappaDerivation (a u) (((S u q).slow () 0).chart ((P u).centers k)
                    (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
                  (z.val.1 ≤ 2 → ((S u q).fast () k 1).jetSeminorm n j z ≤ Cfast)) ∧
              (∀ j, ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ r →
                ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ j → ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun z : UnitSphere =>
                    (P u).correction z - (J u ^ 2)⁻¹ * sphereLaplacian (fun x : UnitSphere =>
                      ((S u s).slow () 0).value (1, x)) z) y| ≤ C * ε u ^ (1 / 256 : ℝ)) ∧
              (∀ u k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                let x := frameProjection ((P u).centers k) (J u • (y : Space))
                let lam := (P u).envelope k
                2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + (P u).correction y / 2 -
                  (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                    fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                  -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2) ∧
              (∀ u, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
                deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
                ∀ t, t ≠ 0 → HasDerivAt (v u) (radialField (α u) t (v u t)) t) ∧
              (∀ u,
                let Gb := inwardRadialPotential (α u) (L u) (v u)
                let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici (a u) ×ˢ univ)
                let f := fun z : (ℝ × ℝ) × ℝ × Space => (S u r).physicalPotential (P u) A r
                  (ε u) (K u) Gb (z.2.1, J u • z.2.2, z.1)
                ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
                  (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j V) (iteratedFDerivWithin ℝ j f s) s) ∧
                  (∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  (∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  ∀ (Ω : ℝ × ℝ) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                    phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) =
                      (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                        (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
              ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧ ∀ u, ε u < η →
                ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                  (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
                  let Gb := inwardRadialPotential (α u) (L u) (v u)
                  ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space =>
                    exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (K u) Gb
                      z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ accuracy := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hΛlarge
  have hΛ := hΛ₀.trans hΛlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  have hN₁ : 1 ≤ N := Nat.one_le_of_lt hN₀
  have hC (j : ℕ) := (hBC j).2
  have hℓ : 0 < ℓ := by
    have hΛpos : 0 < Λ := zero_lt_four.trans_le hΛ
    dsimp only [ℓ]
    positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (max ((inwardCoreResidualStage n accuracy : ℝ) + 1) (accuracy + 1))
  have hstage : inwardCoreResidualStage n accuracy + 1 ≤ m := by
    exact_mod_cast (le_max_left _ _).trans hm
  have hm₁ : 1 ≤ m := by omega
  have hmA : accuracy + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm
  let r := 2 * m - 2
  have hr : inwardCoreResidualStage n accuracy ≤ r := by dsimp only [r]; omega
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  obtain ⟨δ, hδ, hscale⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_exists_odd_inward_envelope_scales hℓ hd)
  let I₁ := Ioo (0 : ℝ) δ
  have hs (u : I₁) := hscale u.property
  choose e heod hefive henear herest using fun u : I₁ => (hs u).2.2.2.2.2.2
  let D₀ : I₁ → ℝ := fun u => u.val ^ (-1 / 256 : ℝ)
  let D₁₀ : I₁ → ℝ := fun u => u.val ^ (-1 / 128 : ℝ)
  let J₀ : I₁ → ℝ := fun u => nullSphereRadius ((2 / ((e u : ℝ) - 1)) * (u.val ^ 2 * ℓ))
  have hdD (u : I₁) : d ≤ D₀ u := (hs u).2.2.2.1
  have hDD₁ (u : I₁) : 120 * D₀ u ≤ D₁₀ u := (hs u).2.2.2.2.2.1
  have hD₁J (u : I₁) : D₁₀ u ≤ J₀ u := (herest u).2.2
  have hg (u : I₁) := inward_packet_history_scale_bounds hd (hdD u) (hDD₁ u) (hD₁J u)
  choose Q henv hcorr hlead using fun u : I₁ =>
    hpackets hN₁ hΛlarge hd (hdD u) ((hDD₁ u).trans (hD₁J u))
  obtain ⟨a₀, ha₀, hhist⟩ := exists_weighted_inward_packet_history_adjusted
    hN hΛ Q B C hC c r hd (fun u => (hg u).1) (fun u => (hg u).2.1)
    (fun u => (hg u).2.2) henv hcorr
  obtain ⟨b, hb, _, hinc⟩ :=
    exists_uniform_weighted_packet_incident_jets_varying_start hN hΛ Q C hC henv
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨aInit, haInit, hinitial⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  let aMin := max a₀ (max b (max aDiag aInit))
  have haMin : aMin < 1 := max_lt ha₀.2 (max_lt hb.2 (max_lt haDiag.2 haInit.2))
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale haMin)
  let ε₀ := min δ δ'
  have hε₀ : 0 < ε₀ := lt_min hδ hδ'
  refine ⟨m, c, ε₀, hε₀, hℓ, hr, hm₁, hmA, hc₀, hc₁, hrec, ?_⟩
  intro I ε a D D₁ K L
  let i (u : I) : I₁ := ⟨ε u, u.property.1, u.property.2.trans_le (min_le_left _ _)⟩
  have hlate (u : I) : a u ∈ Ico aMin 1 ∧ 4 ≤ K u := by
    have h : (1 - ε u ^ (1 / 8 : ℝ)) ∈ Ico aMin 1 ∧ 4 ≤ ε u ^ (-(1 / 32 : ℝ)) :=
      hstart ⟨u.property.1, u.property.2.trans_le (min_le_right _ _)⟩
    simpa only [a, K, radialCut, neg_div] using h
  have haStart (u : I) : a u ∈ Icc a₀ 1 :=
    ⟨(le_max_left _ _).trans (hlate u).1.1, (hlate u).1.2.le⟩
  have ha (u : I) : a u ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans (haStart u).1, (haStart u).2⟩
  choose pp H T hist₀ hzero₀ hheat₀ _ hnonneg hq hR hseed₀ _ _
    using fun u : I => hhist (a u) (haStart u)
  refine ⟨fun u => e (i u), ?_⟩
  intro α J
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hs (i u)).2.1
  have hα (u : I) : 0 < α u := (herest (i u)).1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (herest (i u)).2.1
  refine ⟨fun u => ⟨heod (i u), hefive (i u), henear (i u), hα u, hround u,
    hε₁ u, hdD (i u), hDD₁ (i u), hD₁J (i u), ⟨(ha u).1, (hlate u).1.2⟩, (hlate u).2⟩, ?_⟩
  let P (u : I) := Q (i u)
  let p (u : I) := pp u (i u)
  let H₀ (u : I) := H u (i u)
  let S (u : I) (s : ℕ) := (T u s).reindex (fun _ : Unit => i u)
  have hist (u : I) := (hist₀ u).reindex (fun _ : Unit => i u)
  have hzero (u : I) (s : ℕ) (hs : s ≤ r) : (S u s).slow () 0 = H₀ u :=
    hzero₀ u s hs (i u)
  have hheat (u : I) := hheat₀ u (i u)
  have hD (u : I) := (hg (i u)).1
  have hJ (u : I) := (hg (i u)).2.1
  have hD₁ (u : I) := (hg (i u)).2.2
  have hquarter (u : I) := hq u (i u)
  have hseed (u : I) (k : Fin (P u).count) := hR u (i u) k
  have hstage₀ (u : I) :=
    (congrArg (fun U => U.reindex (fun _ : Unit => i u)) (hseed₀ u)).trans
      (reindex_initial Q _ _ _ _ _)
  have hdiag (u : I) (j : I₁) (k : Fin (Q j).count) :=
    (hdiagOnSlab (a := a u)
      ((le_max_left aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1.1)))
      ((Q j).envelope k) ((Q j).envelope_smooth k) ((Q j).envelope_range k)).1
  have hstepHeat (u : I) (s : ℕ) (hs : s ≤ r) :=
    (hist₀ u).first_heat_equation Q (fun j => (hg j).1)
      (fun j => by rw [hzero₀ u 0 (Nat.zero_le r) j]; exact (hheat₀ u j).2)
      (hdiag u) hs (i u)
  have hforcing (u : I) (k : Fin (P u).count) :
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0 := by
    have hstart' : a u ∈ Ico aInit 1 :=
      ⟨(le_max_right aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1.1)), (hlate u).1.2⟩
    obtain ⟨q, hq⟩ := (hinitial (a u) hstart' ((P u).envelope k)
      ((P u).envelope_smooth k) ((P u).envelope_range k)
      (fun j => ⟨C j, hC j, henv (i u) k j⟩)).2
    have he : (p u k).qIn = q.qIn := by
      apply SlowProfile.ext
      intro z w
      rw [(p u k).qIn_apply, q.qIn_apply]
    rwa [(p u k).F0_eq, he, ← q.F0_eq]
  obtain ⟨T₁, T₂, _, hT₁, hT₂, _, hfirst⟩ :=
    exists_uniform_inward_first_heat_jets_of_packet_data hN₀ hΛ B C hC
  have hbheat := hfirst P (fun u => ⟨hnonneg u, (ha u).2⟩) hd hD hJ hD₁
    (fun u => henv (i u)) (fun u => hcorr (i u)) H₀ (fun u => (hheat u).1)
  have hfast₀ := exists_uniform_weighted_fast_jets_of_varying_seed
    P p H₀ (S₀ := fun u => S u 0) ha hnonneg hD₁ C (fun u => henv (i u)) hquarter
    (fun u => ⟨hseed u, hstage₀ u⟩)
    (fun n j b' s => by
      obtain ⟨E, hE, hh⟩ := hinc n j b' s
      exact ⟨E, hE, fun u k z => (hh (fun _ => a u)
        (fun _ => (le_max_left b _).trans ((le_max_right a₀ _).trans (hlate u).1.1))
        (pp u) (i u) k z).2⟩)
    (fun n j b => ⟨T₂ n b, hT₂ n b, fun u k z => hbheat.2.1 n j b u k z⟩)
  have hslow₀ (n b : ℕ) : ∃ E ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
          (fun t' => ((S u 0).slow () 0).value (t', x)) (Ici (a u)) t) y| ≤
          E * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b := by
    refine ⟨T₁ n b, hT₁ n b, fun u l w hw t ht y => ?_⟩
    rw [hzero u 0 (Nat.zero_le r)]
    have ht₀ := (hnonneg u).trans ht
    refine (hbheat.1 n b u l w hw t ht y).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hT₁ n b)) (by positivity))
    split
    · exact le_rfl
    · exact one_le_pow₀ (hD₁ u)
  have hbounds := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ C (fun u => henv (i u)) (fun u k => tsupport ((P u).envelope k))
    hfast₀ hslow₀
  have hsharp := exists_uniform_first_jets_of_varying_starts hN₀ hΛ c ℓ
    P ha hnonneg hD hJ p H₀ S hist C hC (fun u => henv (i u)) hquarter
    (fun u => ⟨hseed u, hstage₀ u⟩)
    (fun n m => T₁ ((m + 1) + n) 0) (fun n m => hT₁ ((m + 1) + n) 0)
    (fun u n m w hw t ht y => by
      simpa only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] using
        hbheat.1 ((m + 1) + n) 0 u (m + 1) w (Nat.add_le_add_left hw (m + 1)) t ht y)
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (e (i u) : ℝ) := Nat.cast_lt.mpr (hefive (i u))
    have hden : 0 < (e (i u) : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv ho hz hd₀ hf hvb using fun u : I =>
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  let Gb (u : I) := inwardRadialPotential (α u) (L u) (v u)
  obtain ⟨W, hW, hword⟩ := exists_inward_selected_heatTrace_word_bound hN₁ hΛ B C hC
  refine ⟨P, p, H₀, S, v, hD, hnonneg, hquarter, hist,
    (fun u => ⟨hseed u, hstage₀ u⟩), hforcing, hzero, hheat, hstepHeat, hbounds, hsharp,
    ?_, (fun u => hlead (i u)), (fun u => ⟨hv u, ho u, hz u, hd₀ u, hf u⟩), ?_, ?_⟩
  · intro j
    refine ⟨W j, hW j, fun u s hs w hw y => ?_⟩
    rw [hzero u s hs]
    exact hword (hε u) (hε₁ u) hd (hDD₁ (i u)) (hD₁J (i u)) (P u) (hD u)
      (henv (i u)) (hcorr (i u)) (H₀ u) (hheat u).1 j w hw y
  · intro u
    have hGb : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
      (contDiffOn_inwardRadialPotential (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u)).mono
        (fun _ hs => (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).1.trans hs))
    exact (S u r).exists_contDiff_physicalPotential_phase_extension (P u) A r (ε u)
      (K u) hGb (fun k j hj =>
        ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) (hnonneg u) k hj)
  · obtain ⟨Cs, hCs, η, hη, hslow⟩ := exists_exteriorSlowModelRhsWithin_mixedJet_le
      hc₀ hrec hℓ hm₁ n accuracy hmA P hN₀ hΛ p S v ha
      (fun u => (hD₁ u).trans (hD₁J (i u))) hε hε₁ hα hαhalf hround hv
      (fun u t ht => by
        obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
        exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩)
      (fun u t ht => (hvb u t ht).2.2.2.2.2) hist
      (fun u => hstepHeat u r le_rfl)
      (fun q b => by
        obtain ⟨E, hE, _, hh⟩ := hbounds q 0 b 0
        exact ⟨E, hE, hh r le_rfl⟩)
    exact ⟨Cs, hCs, min ε₀ η, lt_min hε₀ hη, min_le_left _ _,
      fun u hu => hslow u (hu.trans_le (min_le_right _ _))⟩

end NLW

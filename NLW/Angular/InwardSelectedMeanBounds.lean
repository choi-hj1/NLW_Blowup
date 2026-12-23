module

public import NLW.Angular.InwardActualExteriorMean
public import NLW.Angular.InwardOpenCoreClosure
public import NLW.Angular.InwardPointwiseNormalSign

import all NLW.Angular.InwardSignHistory
import all NLW.Angular.InwardSelectedResidualBudget
import all NLW.Angular.InwardSelectedCollarTrace
import all NLW.Angular.InwardActualExteriorMean
import all NLW.Angular.InwardActualTrace
import all NLW.Angular.InwardExteriorTiltJets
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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mean bounds on selected inward histories -/

public section

open Set Filter Metric Polynomial
open scoped ContDiff Topology BigOperators

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

noncomputable section

private theorem exists_inward_packets_with_uniform_leading_margin_and_flux :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧
      4 ≤ Λ₀ ∧ 40 * (245760 : ℝ) ^ 2 * C 1 / aStar ≤ Λ₀ ∧ (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧
      ∀ {N Λ : ℕ}, 1 ≤ N → Λ₀ ≤ Λ →
        ∀ {J D d : ℝ}, 1 ≤ d → d ≤ D → 120 * D ≤ J →
          ∃ P : InwardPacketData N Λ aStar J D d,
            (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) ∧
            (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
              ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) ∧
            ∀ k (y : UnitSphere), dist y (P.centers k) ≤ 3 * D / J →
              let x := frameProjection (P.centers k) (J • (y : Space))
              let lam := P.envelope k
              2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) +
                angularEnvelopeFunctional N Λ (lam x) + P.correction y / 2 -
                (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                  fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2 := by
  obtain ⟨aStar, B, C, haStar, haStar₁, hBC, hcell⟩ := exists_inward_envelopes
  obtain ⟨L, hL⟩ := exists_nat_ge (40 * (245760 : ℝ) ^ 2 * C 1 / aStar)
  let Λ₀ := max 4 L
  refine ⟨aStar, B, C, Λ₀, haStar, haStar₁, le_max_left _ _, hL.trans (Nat.cast_le.mpr (le_max_right 4 L)), hBC, ?_⟩
  intro N Λ hN hΛ₀ J D d hd hdD hDJ
  have hΛ : 4 ≤ Λ := (le_max_left _ _).trans hΛ₀
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hlarge : 40 * (245760 : ℝ) ^ 2 * C 1 / aStar ≤ Λ :=
    hL.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hΛ₀))
  obtain ⟨_, _, hJ, hr, hrR, hB, hBC', hCJ, hrB, k, hk, centers, packets,
    lam, correction, hgeom, hsep, hlam, hdisj, hsmooth, hmean, hcount, hmass,
    hcore, hneighborhood, hfar, hsign, hjet, hFjet⟩ := hcell hN hΛr hd hdD hDJ
  let P : InwardPacketData N Λ aStar J D d :=
    ⟨k, hk, centers, packets, lam, correction, hgeom, hJ, hr, hrR, hB, hBC', hCJ, hrB, hsep,
      fun i => (hlam i).1, fun i => (hlam i).2.1, fun i => (hlam i).2.2.1,
      fun i => (hlam i).2.2.2.1, fun i => (hlam i).2.2.2.2, hdisj, hsmooth, hmean,
      hcount, hmass, hcore, hneighborhood, hfar, hsign⟩
  have henv (i : Fin P.count) (m : ℕ) (x : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (P.envelope i) x‖ ≤ C m :=
    (hjet i m x).trans (mul_le_of_le_one_right (hBC m).2
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
  exact ⟨P, henv, hFjet, P.leading_margin_of_envelope_jet hN hΛ haStar hlarge (fun k x => henv k 1 x)⟩

/-- The selected cubic residual histories retain a common envelope and
correction budget and uniform positive-time first-heat jets. -/
theorem exists_inward_sign_history_with_cubic_residual_and_heat_budgets (n : ℕ) (accuracy : ℝ) :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      40 * (245760 : ℝ) ^ 2 * C 1 / aStar ≤ Λ₀ ∧ (∀ j, 0 ≤ B j ∧ 0 ≤ C j) ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage n accuracy ≤ r ∧ 1 ≤ m ∧ accuracy + 1 ≤ (m : ℝ) ∧
          3 + ((n + 2 : ℕ) : ℝ) * (2 * n + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ) ∧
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
              (∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧ ∀ u, ε u < η →
                ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                  (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
                  let Gb := inwardRadialPotential (α u) (L u) (v u)
                  ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space =>
                    exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (K u) Gb
                      z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ accuracy) ∧
              (∀ u k j x, ‖iteratedFDeriv ℝ j ((P u).envelope k) x‖ ≤ C j) ∧
              (∀ u (y : UnitSphere), |((Λ : ℝ) ^ 2 * N) * (P u).correction y| ≤ B 0) ∧
              (∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
                ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
                    (fun s => ((S u r).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤ C) ∧
              (∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
              ∀ Dh ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
                ∀ k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                  ∀ {s : Set InwardIndependentPoint}, IsOpen s →
                  s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) →
                  (∀ w ∈ s, w.2.1 ≤ radialCut (ε u) / 4 ∧
                    ∃ y' : UnitSphere, dist y' ((P u).centers k) ≤ 3 * D u / J u ∧
                      w.2.2 = frameProjection ((P u).centers k) (J u • (y' : Space))) →
                  ∀ {V : Plane × ℝ × Space → ℝ} {GbExt : ℝ → ℝ} {Q : Phase → ℝ} {c₀ : ℝ},
                    ContDiff ℝ ∞ V → ContDiff ℝ ∞ GbExt → ContDiff ℝ ∞ Q →
                    let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
                    EqOn V (fun w ↦ (S u r).physicalPotential (P u) A r (ε u) (radialCut (ε u))
                      Gb (w.2.1, J u • w.2.2, w.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let G := inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ GbExt V
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ GbExt V
                    ContDiff ℝ ∞ (inwardInitialCorrector (ε u) c₀ N Λ R Q) →
                    (∀ z, R (inwardInitialHeight (ε u) c₀ N Λ R Q z, z) ≠ 0) →
                    let x := frameProjection ((P u).centers k) (J u • (y : Space))
                    let height (θ w : Plane) := (inwardInitialHeight (ε u) c₀ N Λ R Q (θ, w), (θ, w))
                    (∀ θ : Plane, (θ, (height θ x).1, x) ∈ s) →
                    (∀ (θ : Plane) (i : ℕ), 1 ≤ i → i ≤ n →
                      ‖iteratedFDeriv ℝ i (height θ) x‖ ≤ Dh ^ i) →
                    ‖iteratedFDeriv ℝ n (fun w ↦ angularMean (fun θ ↦
                      inwardInitialFlatModelResidual (ε u) ℓ N Λ G R (height θ w)) / ε u ^ 2) x‖ ≤ C * ε u := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hflux, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin_and_flux
  refine ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hflux, hBC, ?_⟩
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
  let depth : ℝ := 3 + ((n + 2 : ℕ) : ℝ) * (2 * n + 1 : ℕ)
  let stage := max (inwardCoreResidualStage n accuracy) (inwardCoreResidualStage n 3)
  obtain ⟨m, hm⟩ := exists_nat_ge (max ((stage : ℝ) + 1) (max (accuracy + 1) depth))
  have hstage : stage + 1 ≤ m := by
    exact_mod_cast ((le_max_left ((stage : ℝ) + 1) (max (accuracy + 1) depth)).trans hm)
  have hm₁ : 1 ≤ m := by omega
  have hmA : accuracy + 1 ≤ (m : ℝ) :=
    (le_max_left (accuracy + 1) depth).trans
      ((le_max_right ((stage : ℝ) + 1) (max (accuracy + 1) depth)).trans hm)
  have hdepth : depth ≤ ((m + 1 : ℕ) : ℝ) := calc
    depth ≤ max (accuracy + 1) depth := le_max_right _ _
    _ ≤ (m : ℝ) := (le_max_right ((stage : ℝ) + 1) _).trans hm
    _ ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  let r := 2 * m - 2
  have hrStage : stage ≤ r := by dsimp only [r]; omega
  have hr : inwardCoreResidualStage n accuracy ≤ r := (le_max_left _ _).trans hrStage
  have hrCore : inwardCoreResidualStage n 3 ≤ r := (le_max_right _ _).trans hrStage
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
  refine ⟨m, c, ε₀, hε₀, hℓ, hr, hm₁, hmA, hdepth, hc₀, hc₁, hrec, ?_⟩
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
    ?_, (fun u => hlead (i u)), (fun u => ⟨hv u, ho u, hz u, hd₀ u, hf u⟩), ?_, ?_,
    (fun u => henv (i u)), ?_, ?_, (fun u t ht => (hvb u t ht).2.2.2.2.2), ?_⟩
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
  · intro u y
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
      using hcorr (i u) 0 (y : Space)
  · intro n
    refine ⟨T₁ n 0, hT₁ n 0, fun u l hl w hw t ht y => ?_⟩
    rw [hzero u r le_rfl]
    simpa only [ite_eq_right (Nat.ne_of_gt hl), mul_one, pow_zero, div_one]
      using hbheat.1 n 0 u l w hw t ht y
  · intro Dh hDh
    exact History.exists_norm_iteratedFDerivWithin_inward_cubic_residual_mean_le
      (d := fun _ => d) P hist ha hc₀ hrec hforcing hquarter hD hJ hD₁ H₀
      (fun u => ⟨hseed u, hstage₀ u⟩) (fun u => (hheat u).2)
      (fun u k => hdiag u (i u) k) C (fun u => henv (i u)) hfast₀ hslow₀
      hℓ (fun u => by
        change ε u ^ (-1 / 256 : ℝ) = ε u ^ (-(1 / 256 : ℝ))
        rw [neg_div]) (fun u => by
        change ε u ^ (-1 / 128 : ℝ) = ε u ^ (-(1 / 128 : ℝ))
        rw [neg_div]) (fun _ => rfl)
      hm₁ n Dh hDh hdepth hrCore rfl v hε hε₁ hα hαhalf hround hv
      (fun u t ht => by
        obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
        exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩)
      (fun u t ht => (hvb u t ht).2.2.2.2.2)

/-- The sharp fast jets and the positive radial slow jets control the mixed
derivatives of the outer chart velocity relative to its radial background. -/
theorem InwardSequenceStage.History.exists_uniform_outer_core_velocity_comparison
    {ι : Type*} {a J D D₁ ε α K : ι → ℝ} {aStar d ℓ : ℝ} {N Λ r : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count)}
    (hist : ∀ u, History (fun _ : Unit => P u) (fun _ => D₁ u) hN hΛ
      (fun _ => p u) c ℓ r (S u))
    (hℓ : 0 < ℓ) (ha : ∀ u, 0 < a u) (hα : ∀ u, 0 < α u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hweighted : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ q ≤ r, ∀ u k m, m ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u q).fast () k m).jetSeminorm l w z ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m))
    (hsharpFast : ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u q, q ≤ r →
      ∀ k (z : profileDomain (a u)), z.val.1 ≤ 2 →
        ((S u q).fast () k 1).jetSeminorm n j z ≤ C)
    (hsharpSlow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u q, q ≤ r → ∀ k (z : profileDomain (a u)),
      (kappaDerivation (a u) (((S u q).slow () 0).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n 0 z ≤ C)
    (hslow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ q ≤ r, ∀ u m, m ≤ q →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x => iteratedDerivWithin l (fun s => ((S u q).slow () m).value (s, x))
            (Ici (a u)) t) y| ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2))
    (v g : ι → ℝ → ℝ) (V : ι → Plane × ℝ × Space → ℝ)
    (hv : ∀ u, ContDiff ℝ ∞ (v u)) (hg : ∀ u, ContDiff ℝ ∞ (g u))
    (hV : ∀ u, ContDiff ℝ ∞ (V u))
    (hgb : ∀ u, EqOn (g u) (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)) (Ici (a u)))
    (hVj : ∀ u (m : ℕ), EqOn (iteratedFDeriv ℝ m (V u))
      (iteratedFDerivWithin ℝ m (fun z : Plane × ℝ × Space =>
        (S u r).physicalPotential (P u) (incidentLabels hN hΛ) r (ε u) (K u)
          (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u))
          (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)))
      (univ ×ˢ (Ici (a u) ×ˢ univ))) :
    ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k t, a u ≤ t → t ≤ 2 → 0 < K u → t < K u / 4 →
      ∀ z : InwardTraceParameters, frameChartPlanarNorm z.1 ≤ 4 * D u →
        dist (frameChartDirection ((P u).centers k) (J u) z.1) ((P u).centers k) <
          3 * D u / J u →
        ∀ w : Fin n → InwardTraceParameters, (∀ i, ‖w i‖ ≤ 1) →
        let ρ := (Λ : ℝ) / ((incidentLabels hN hΛ).P : ℝ) / ε u
        ε u ^ j * |inwardActualTraceJet (a u)
          (fun y : ℝ × InwardTraceParameters =>
            inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ
              (g u) (V u) (y.1, (y.2.2, y.2.1)) - 2 * deriv (g u) y.1)
          j w t z| ≤ C * ε u := by
  let A := incidentLabels hN hΛ
  obtain ⟨_, hf⟩ := exists_uniform_fastTrace_sharp_jet_bound
    (P := P) (S := S) (ε := ε) hweighted hsharpFast hε A
  intro n j
  obtain ⟨Cf, hCf, hfast⟩ := hf (n + (j + 1))
  obtain ⟨Cs, hCs, hslow'⟩ := exists_uniform_chartSlow_velocity_coefficient_bounds
    (P := P) (S := S) hD hJ hε hε₁ hsharpSlow hslow n j
  refine ⟨2 * ((r + 1 : ℕ) : ℝ) * Cs + 2 * (Cf * (n + (j + 1) : ℕ) +
    ((r + 2 : ℕ) : ℝ) * Cf) + 2 * Cf, by positivity, ?_⟩
  intro u k t ht ht₂ hK htK z hz hcore w hw ρ
  have hD₀ := zero_lt_one.trans_le (hD u)
  have hDJ : 8 * D u < J u := by linarith only [hJ u, hD₀]
  have hL : 0 < ε u ^ 2 * ℓ := mul_pos (sq_pos_of_pos (hε u)) hℓ
  rw [inwardActualTraceJet_outer_sub_background_eq (ε := ε u) (P u) A hD₀ hDJ k
    (ha u) (hα u) hL (hg u) (hv u) (hV u) (hgb u) ht hz n j w]
  exact abs_inwardActualTraceJet_core_sub_radial_le (P u) A (S u r) r k
    (ha u) (hα u) hL (hε u) (hε₁ u) hCs hCf (hv u)
    (fun k m hm => ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) (ha u).le k hm)
    (hVj u) (t, z) ht hK htK (hz.trans_lt (by linarith only [hDJ, hD₀])) hcore n j w hw
    (fun m hm => hslow' r le_rfl u k m hm t ht z.1)
    (fun m hm => hfast r le_rfl u k m hm _ ⟨⟨ht, mem_univ _⟩, mem_univ _⟩ ht₂)

/-- The smooth extension of the normalized radial background has positive
velocity and a bounded radial derivative throughout the physical collar. -/
theorem eventually_inward_background_collar_velocity_bounds
    {ℓ : ℝ} (hℓ : 0 < ℓ) {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ e : ℝ in 𝓝[>] 0,
      ∀ α, 0 < α → α < 1 / 2 → |1 / α - e ^ 2 * ℓ * Real.exp (1 / e)| ≤ 1 / 2 →
      ∀ v, ContDiff ℝ ∞ v →
        (∀ t : ℝ, 0 < t → DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
          ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
            2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
        (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
        ∀ a ∈ Icc (1 / 2 : ℝ) 1, ∀ g, ContDiff ℝ ∞ g →
          EqOn g (inwardRadialPotential α (e ^ 2 * ℓ) v) (Ici a) →
          ∀ t ∈ Icc a 2, (1 / 4 : ℝ) ≤ 2 * deriv g t ∧ |2 * iteratedDeriv 2 g t| ≤ C := by
  obtain ⟨C, hC, hjet⟩ := eventually_inward_radial_ratio_deriv_bounds hc hc₁ hrec hℓ
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  filter_upwards [hjet, eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with e hjet hp he he₁
  intro α hα hα₁ hround v hv hode hcmp a ha g hg hgEq t ht
  let L := e ^ 2 * ℓ
  let R := fun t => radialRatio α L v (radialXi α L t)
  have hL : 0 < L := mul_pos (sq_pos_of_pos he) hℓ
  have hK : 1 ≤ radialCut e := by
    rw [radialCut, ← Real.rpow_zero e]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
  have hR (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ R s := by
    refine ((contDiffAt_radial_scaled_ratio hα hL hv hs).div contDiffAt_id hs.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with w hw
    exact (mul_div_cancel_left₀ _ (mem_Ioi.mp hw).ne').symm
  have heq : EqOn (fun s => 2 * deriv g s) R (Ici a) := by
    intro s hs
    have huniq := uniqueDiffOn_Ici a s hs
    have hd := (hasDerivAt_inwardRadialPotential hα hL hv
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.1.trans hs))).hasDerivWithinAt (s := Ici a)
    have hg' := ((hg.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt (s := Ici a)
    change 2 * deriv g s = R s
    rw [← hg'.derivWithin huniq, derivWithin_congr hgEq (hgEq hs), hd.derivWithin huniq]
    change 2 * (R s / 2) = R s
    ring
  have ht' : t ∈ Icc (1 / 2 : ℝ) 2 := ⟨ha.1.trans ht.1, ht.2⟩
  have htp : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht'.1
  have htR := (hp α hα hα₁ hround
    (abs_log_rounded_radial_scale_sub_inv_le hα hα₁ hL hround) v hode hcmp t
    ⟨ht'.1, by linarith only [ht'.2, hK]⟩).2.1
  have hlower : (1 / 4 : ℝ) ≤ R t := by
    have hRt : 0 < R t := (hp α hα hα₁ hround
      (abs_log_rounded_radial_scale_sub_inv_le hα hα₁ hL hround) v hode hcmp t
      ⟨ht'.1, by linarith only [ht'.2, hK]⟩).2.2.2.1
    have hm := mul_le_mul_of_nonneg_right ht.2 hRt.le
    change 1 < t * R t at htR
    linarith only [htR, hm]
  refine ⟨?_, ?_⟩
  · exact hlower.trans_eq (show 2 * deriv g t = R t from heq ht.1).symm
  · obtain ⟨hj₁, hj₂⟩ := hjet α hα hα₁ hround v hv hode hcmp
    have hD (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
        DifferentiableAt ℝ (deriv R) s :=
      ((hR s ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hs.1)).derivWithin
        (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by norm_num)
    have he₂ : iteratedDeriv 2 R = deriv (deriv R) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hmv := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      hD (fun s hs => by rw [Real.norm_eq_abs, ← he₂]; exact hj₂ s hs)
      (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) ht'
    have hdist : ‖t - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [ht'.1, ht'.2]
    have hdiff := hmv.trans (mul_le_of_le_one_right hC hdist)
    have hnear : |deriv R 1 + 1| ≤ C := hj₁.trans
      (mul_le_of_le_one_right hC (pow_le_one₀ he.le he₁.le))
    have hd : |deriv R t| ≤ 1 + 2 * C := by
      rw [Real.norm_eq_abs] at hdiff
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2,
        (abs_le.mp hnear).1, (abs_le.mp hnear).2]
    have hg' : ContDiff ℝ ∞ (deriv g) :=
      (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
    have heq' : 2 * iteratedDeriv 2 g t = deriv R t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← deriv_const_mul_field,
        ← ((contDiff_const.mul hg').differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici a t ht.1),
        derivWithin_congr heq (heq ht.1),
        ((hR t htp).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici a t ht.1)]
    simpa only [heq'] using hd

/-- The segment from quadratic to cubic height lies in the scaled velocity
collar. A radial derivative bound controls the velocity change from radius
one, and the collar margin controls its reciprocal. -/
theorem inward_initial_cubic_segment_velocity_bounds
    {ε c U L M : ℝ} {N Λ : ℕ} {R : Chart → ℝ} {Q : Phase → ℝ}
    (hε : 0 < ε) (hfit : ε * U ≤ 1) (hL : 0 ≤ L)
    (hR : ContDiff ℝ ∞ R)
    (hmargin : ∀ r, |r| ≤ 1 → ∀ z, (1 / 4 : ℝ) ≤ R (1 + ε * r, z))
    (hrad : ∀ r, |r| ≤ 1 → ∀ z, |fderiv ℝ R (1 + ε * r, z) (1, 0)| ≤ L)
    (z : Phase)
    (hone : |R (1, z)| ≤ M) (hquad : |Q z + c| ≤ U)
    (hcubic : |Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z| ≤ U)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let s := ε * (Q z + c + t * (ε * inwardInitialCorrector ε c N Λ R Q z))
    |s| ≤ 1 ∧ |(R (1 + ε * s, z))⁻¹| ≤ 4 ∧
      |R (1 + ε * s, z)| ≤ M + ε * L ∧
      |fderiv ℝ R (1 + ε * s, z) (1, 0)| ≤ L := by
  intro s
  let H := inwardInitialCorrector ε c N Λ R Q z
  have hc : |Q z + c + t * (ε * H)| ≤ U := by
    rw [show Q z + c + t * (ε * H) = (1 - t) * (Q z + c) +
      t * (Q z + c + ε * H) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hcubic ht.1)).trans_eq (by ring)
  have hs : |s| ≤ 1 := by
    dsimp only [s]
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hc hε.le).trans hfit
  have hp : 0 < R (1 + ε * s, z) := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hmargin s hs z)
  have hi : |(R (1 + ε * s, z))⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr hp), ← show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num]
    exact (inv_le_inv₀ hp (by norm_num)).mpr (hmargin s hs z)
  refine ⟨hs, hi, ?_, hrad s hs z⟩
  let f := fun r : ℝ => R (1 + ε * r, z)
  have hdf (r : ℝ) : HasDerivAt f (ε * fderiv ℝ R (1 + ε * r, z) (1, 0)) r := by
    have hg := ((hasDerivAt_id r).const_mul ε).const_add 1
    have hf := ((hR.differentiable (by simp) (1 + ε * r, z)).hasFDerivAt.comp_hasDerivAt
      r (hg.prodMk (hasDerivAt_const r z)))
    change HasDerivAt f (fderiv ℝ R (1 + ε * r, z) (ε * 1, 0)) r at hf
    rw [show ((ε * 1, 0) : Chart) = ε • ((1, 0) : Chart) by simp, map_smul] at hf
    exact hf
  have hb : ‖f s - f 0‖ ≤ ε * L * ‖s - 0‖ :=
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => (hdf r).differentiableAt)
      (fun r hr => by
        rw [(hdf r).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hrad r (abs_le.mpr hr) z) hε.le)
      (by norm_num) (abs_le.mp hs)
  have hsub : |R (1 + ε * s, z) - R (1, z)| ≤ ε * L := by
    have hb' := hb.trans (mul_le_of_le_one_right (mul_nonneg hε.le hL)
      (by simpa only [sub_zero, Real.norm_eq_abs] using hs))
    simpa only [f, mul_zero, add_zero, Real.norm_eq_abs] using hb'
  calc
    |R (1 + ε * s, z)| = |(R (1 + ε * s, z) - R (1, z)) + R (1, z)| := by
      rw [sub_add_cancel]
    _ ≤ |R (1 + ε * s, z) - R (1, z)| + |R (1, z)| := abs_add_le _ _
    _ ≤ M + ε * L := (add_le_add hsub hone).trans_eq (add_comm _ _)


/-- The same selected history gives the strict-core residual, the exterior
physical collar comparison, and the slow quadratic-height exterior expansion. -/
theorem exists_inward_sign_history_with_core_residual_exterior_collar (accuracy : ℝ) :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      40 * (245760 : ℝ) ^ 2 * C 1 / aStar ≤ Λ₀ ∧ (∀ j, 0 ≤ B j ∧ 0 ≤ C j) ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage 0 (max 2 accuracy) ≤ r ∧ 1 ≤ m ∧ max 2 accuracy + 1 ≤ (m : ℝ) ∧
          3 + (((0 : ℕ) + 2 : ℕ) : ℝ) * (2 * (0 : ℕ) + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ) ∧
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
              (∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧ ∀ u, ε u < η →
                ∀ k ≤ 0, ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                  (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
                  let Gb := inwardRadialPotential (α u) (L u) (v u)
                  ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space =>
                    exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (K u) Gb
                      z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ (max 2 accuracy)) ∧
              (∀ u k j x, ‖iteratedFDeriv ℝ j ((P u).envelope k) x‖ ≤ C j) ∧
              (∀ u (y : UnitSphere), |((Λ : ℝ) ^ 2 * N) * (P u).correction y| ≤ B 0) ∧
              (∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
                ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
                    (fun s => ((S u r).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤ C) ∧
              (∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
              let Gb := fun u => inwardRadialPotential (α u) (L u) (v u)
              ∃ (g : I → ℝ → ℝ) (V : I → Plane × ℝ × Space → ℝ),
                (∀ u, ContDiff ℝ ∞ (g u) ∧ EqOn (g u) (Gb u) (Ici (a u))) ∧
                (∀ u, ContDiff ℝ ∞ (V u) ∧ EqOn (V u)
                  (fun z => (S u r).physicalPotential (P u) A r (ε u) (K u) (Gb u)
                    (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) ∧
                  (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j (V u)) (iteratedFDerivWithin ℝ j
                    (fun z => (S u r).physicalPotential (P u) A r (ε u) (K u) (Gb u)
                      (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)))
                    (univ ×ˢ (Ici (a u) ×ˢ univ))) ∧
                  (∀ t x θ₂, Function.Periodic (fun θ₁ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  (∀ t x θ₁, Function.Periodic (fun θ₂ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  ∀ (Ω : Plane) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                    phaseGraphRadial (inwardPhaseGraph Ω (ε u) (V u)) (τ, t, (x : Space)) =
                      (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u)
                        (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
                ∃ η > (0 : ℝ), η ≤ ε₀ ∧
                  (∀ u, ε u < η → |2 * deriv (g u) 1 - 1| ≤ (9 * ℓ) * ε u ^ 2) ∧
                  (∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : Chart), |z.1| ≤ 1 →
                    frameChartPlanarNorm z.2.2 ≤ 4 * D u →
                    (∀ i q, q ∈ (P u).packets i → (d / 10 + 1) / J u ≤
                      dist (frameChartDirection ((P u).centers k) (J u) z.2.2) q) →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
                    let Q := fun y : Phase =>
                      angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y.2) y.1
                    ‖iteratedFDeriv ℝ n (fun y : Phase =>
                      (R (1, y) - (1 + ε u * fderiv ℝ Q y (angularTime N, 0))) / ε u ^ 2) z.2‖ ≤ C ∧
                    ‖iteratedFDeriv ℝ n (fun y : Chart =>
                      fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 (g u)
                        (1 + ε u * y.1)) z‖ ≤ C) ∧
                  (∀ j, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η →
                    ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ j → ∀ y : UnitSphere,
                    (∀ k q, q ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y q) →
                    let B := 1 + ε u ^ 2
                    let R := inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
                      (fun z : ℝ × Space => (S u r).sphereSlow (P u) r (ε u) (z.1, z.2, 0)))
                    |scaledSphereWord (J u) w (fun x => (R (B, (x : Space)) - B⁻¹) / ε u ^ 2 -
                      (2 * ℓ - aStar / ((Λ : ℝ) ^ 2 * N))) y| ≤ C * ε u ^ (1 / 256 : ℝ)) ∧
                  (∀ u, ε u < η → 8 < K u) ∧
                  (∀ u, ε u < η → ∀ t ∈ Icc (a u) 2, ∀ y : UnitSphere, ∀ θ : Plane,
                    1 / (2 * t) ≤ (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u)
                      (t, J u • (y : Space), θ)) ∧
                  (∀ (j : ℕ) (q : ℝ), ∃ C ≥ (0 : ℝ), ∀ u, ε u < η →
                    ∀ y : UnitSphere, ∀ t : ℝ, ∀ θ : Plane,
                      a u ≤ t → |t - 1| ≤ ε u ^ (1 / 8 : ℝ) → t / K u < 1 / 4 →
                      (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y p) →
                      ‖iteratedFDerivWithin ℝ j (fun z =>
                        (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u) z -
                          inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
                            ((S u r).physicalSlow (P u) r (ε u))) z)
                        (inwardSphereDomain (a u)) (t, J u • (y : Space), θ)‖ ≤ C * ε u ^ q) ∧
                  (∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : Chart),
                    |z.1| ≤ 1 → frameChartPlanarNorm z.2.2 ≤ 4 * D u →
                    dist (frameChartDirection ((P u).centers k) (J u) z.2.2)
                      ((P u).centers k) < 3 * D u / J u →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
                    ‖iteratedFDeriv ℝ n (fun y : Chart => fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) -
                      2 * iteratedDeriv 2 (g u) (1 + ε u * y.1)) z‖ ≤ C) ∧
                  (∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : InwardTraceParameters),
                    frameChartPlanarNorm z.1 ≤ 4 * D u →
                    dist (frameChartDirection ((P u).centers k) (J u) z.1)
                      ((P u).centers k) < 3 * D u / J u →
                    ∀ w : Fin n → InwardTraceParameters, (∀ i, ‖w i‖ ≤ 1) →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let R (w : ℝ × InwardTraceParameters) :=
                      inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
                        (w.1, (w.2.2, w.2.1))
                    let q (w : InwardTraceParameters) :=
                      fderiv ℝ (angularPotential N (incidentAmplitude N Λ ((P u).envelope k) w.1))
                        w.2 (angularTime N)
                    |inwardActualTraceJet (a u) R 0 w 1 z -
                      ((if n = 0 then 1 else 0) + ε u * iteratedFDeriv ℝ n q z w)| ≤ C * ε u ^ 2) ∧
                  (∃ W : ∀ u, Fin (P u).count → Chart → ℝ,
                    (∀ u k, ContDiff ℝ ∞ (W u k) ∧ EqOn (W u k)
                      (fun z : Chart => inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
                        ((S u r).physicalSlow (P u) r (ε u)))
                        (z.1, frameChart ((P u).centers k) (J u) z.2.2,
                          z.2.1 - ((Λ : ℝ) / (A.P : ℝ) / ε u) • z.2.2))
                      (Ici (a u) ×ˢ {z : Phase | frameChartPlanarNorm z.2 < 5 * D u})) ∧
                    ∀ (n : ℕ) (q : ℝ), ∃ C ≥ (0 : ℝ), ∀ u, ε u < η →
                      ∀ k (y : UnitSphere) (θ : Plane),
                      (∀ j p, p ∈ (P u).packets j → (d / 10 + 1) / J u ≤ dist y p) →
                      dist y ((P u).centers k) ≤ 4 * D u / J u →
                      let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                      let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
                      let x := frameProjection ((P u).centers k) (J u • (y : Space))
                      let b := 1 + ε u ^ 2
                      ‖iteratedFDeriv ℝ n (fun w : InwardTraceParameters =>
                        R (b, (w.2, w.1)) - W u k (b, (w.2, w.1))) (x, θ)‖ ≤ C * ε u ^ q) ∧
                  (∃ M ≥ (1 : ℝ), ∀ u, ε u < η → ∀ k (z : Phase),
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ (g u) (V u)
                    ∀ (Q : Phase → ℝ) (c₀ U : ℝ),
                      ε u * U ≤ 1 → |Q z + c₀| ≤ U →
                      |Q z + c₀ + ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z| ≤ U →
                      ∀ t ∈ Icc (0 : ℝ) 1,
                        let b := 1 + ε u ^ 2 * (Q z + c₀ +
                          t * (ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z))
                        b ∈ Ioo (a u) (min 2 (K u / 4)) ∧
                        |(R (b, z))⁻¹| ≤ 4 ∧ |R (b, z)| ≤ M ∧
                        |fderiv ℝ R (b, z) (1, 0)| ≤ M) ∧
                  ∀ U ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
                    ∀ k (y : UnitSphere), dist y ((P u).centers k) < 3 * D u / J u →
                      ∀ {V : Plane × ℝ × Space → ℝ} {GbExt : ℝ → ℝ} {Q : Phase → ℝ} {c₀ : ℝ},
                        ContDiff ℝ ∞ V → ContDiff ℝ ∞ GbExt → ContDiff ℝ ∞ Q →
                        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
                        EqOn V (fun w ↦ (S u r).physicalPotential (P u) A r (ε u) (radialCut (ε u))
                          Gb (w.2.1, J u • w.2.2, w.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) →
                        let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                        let G := inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ GbExt V
                        let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ GbExt V
                        ContDiff ℝ ∞ (inwardInitialCorrector (ε u) c₀ N Λ R Q) →
                        (∀ z, R (inwardInitialHeight (ε u) c₀ N Λ R Q z, z) ≠ 0) →
                        let x := frameProjection ((P u).centers k) (J u • (y : Space))
                        let B := inwardInitialHeight (ε u) c₀ N Λ R Q
                        (∀ θ, |Q (θ, x) + c₀ +
                          ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q (θ, x)| ≤ U) →
                        |angularMean (fun θ ↦ inwardInitialFlatModelResidual (ε u) ℓ N Λ G R
                          (B (θ, x), (θ, x))) / ε u ^ 2| ≤ C * ε u := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hflux, hBC, hselect⟩ :=
    exists_inward_sign_history_with_cubic_residual_and_heat_budgets 0 (max 2 accuracy)
  refine ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hflux, hBC, ?_⟩
  intro N Λ hN hΛlarge
  obtain ⟨hΛ, hs⟩ := hselect hN hΛlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  obtain ⟨m, c, ε₀, hε₀, hℓ, hr, hm, hA, hdepth, hc₀, hc₁, hrec, hstage⟩ := hs d hd
  refine ⟨m, c, ε₀, hε₀, hℓ, hr, hm, hA, hdepth, hc₀, hc₁, hrec, ?_⟩
  intro I ε a D D₁ K L
  obtain ⟨exponent, hscale, P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforce,
    hslow₀, hheat, hstep, hweighted, hsharp, htrace, hleading, hv, hV, hext, henv, hcorr,
    hheatJet, hcmp, hres⟩ := hstage
  refine ⟨exponent, hscale, P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforce,
    hslow₀, hheat, hstep, hweighted, hsharp, htrace, hleading, hv, hV, hext, henv, hcorr,
    hheatJet, hcmp, ?_⟩
  let r := 2 * m - 2
  let α := fun u : I => 2 / ((exponent u : ℝ) - 1)
  let J := fun u : I => nullSphereRadius (α u * L u)
  let Gb := fun u : I => inwardRadialPotential (α u) (L u) (v u)
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscale u).2.2.2.2.2.1
  have ha (u : I) : 0 < a u :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hscale u).2.2.2.2.2.2.2.2.2.1.1
  have hα (u : I) : 0 < α u := (hscale u).2.2.2.1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hscale u).2.2.2.2.1
  have hdD (u : I) : d ≤ D u := (hscale u).2.2.2.2.2.2.1
  have hD₁ (u : I) : 1 ≤ D₁ u := by
    have h : 120 * D u ≤ D₁ u := (hscale u).2.2.2.2.2.2.2.1
    calc
      1 ≤ D u := hD u
      _ ≤ 120 * D u := le_mul_of_one_le_left ((zero_le_one.trans (hD u)) : 0 ≤ D u) (by norm_num)
      _ ≤ D₁ u := h
  have hJ (u : I) : 12 * D u ≤ J u := by
    have h : 120 * D u ≤ D₁ u := (hscale u).2.2.2.2.2.2.2.1
    have hh : D₁ u ≤ J u := (hscale u).2.2.2.2.2.2.2.2.1
    exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 120)
      (zero_le_one.trans (hD u))).trans (h.trans hh)
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscale u).2.1
    exact (div_lt_iff₀ (by linarith only [hfive])).2 (by linarith only [hfive])
  have hRad (u : I) := radial_comparison_of_smooth_axis_solution (hα u)
    ((hαhalf u).trans (by norm_num)) (hv u).1 (hv u).2.2.1 (hv u).2.2.2.2
  have hGb (u : I) : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u).1).mono
      (fun _ ht => (ha u).trans_le ht)
  choose g hg hgEq _ using fun u => exists_contDiff_inward_packet_radial_background (hGb u)
  choose V hVs hVEq hVj hV₁ hV₂ hVphys using hV
  have hbound (i j s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ q ≤ 2 * m - 2,
      ∀ u k l, l ≤ q + 2 → ∀ i' ≤ i, ∀ j' ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u q).fast () k l).jetSeminorm i' j' z ≤ C * D₁ u ^ (8 * l) := by
    obtain ⟨C, hC, hb, _⟩ := hweighted i j 0 s
    exact ⟨C, hC, hb⟩
  have hsharp' (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ 2 * m - 2 →
      ∀ k (z : profileDomain (a u)),
        (kappaDerivation (a u) (((S u s).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm i 0 z ≤ C := by
    obtain ⟨_, C, _, hC, hb⟩ := hsharp i 0
    exact ⟨C, hC, fun u s hs k z => (hb u s hs k z).1⟩
  have hslow (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ s ≤ 2 * m - 2, ∀ u j, j ≤ s →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ i →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x => iteratedDerivWithin l (fun t' => ((S u s).slow () j).value (t', x))
            (Ici (a u)) t) y| ≤ C * D₁ u ^ (8 * j + 2) := by
    obtain ⟨C, hC, _, hb⟩ := hweighted i 0 0 0
    exact ⟨C, hC, fun s hs u j hj l w hw t ht y => by
      simpa only [pow_zero, div_one] using hb s hs u j hj l w hw t ht y⟩
  obtain ⟨η, hη, hbg, hjet⟩ :=
    InwardSequenceStage.History.exists_uniform_inward_exterior_collar_trace_bounds
      P hist hε hε₁ (zero_lt_one.trans_le hd) hdD hD hJ hc₀ hrec hforce hquarter H₀
      (fun u _ => hinit u) hD₁ (fun _ => by rw [neg_div]) hbound hℓ α v hα hαhalf hround
      (fun u => (hv u).1) (fun u t ht => (hRad u t ht).1) (fun u t ht => (hRad u t ht).2)
      ha hsharp' hslow g V (fun u => ⟨hg u, hgEq u⟩) (fun u => ⟨hVs u, hVEq u⟩)
  have hm₃ : 3 ≤ m := by
    exact_mod_cast (show (3 : ℝ) ≤ m from
      (show (3 : ℝ) ≤ max 2 accuracy + 1 by linarith only [le_max_left (2 : ℝ) accuracy]).trans hA)
  obtain ⟨δ, hδ, hslowExt⟩ := InwardSequenceStage.exists_taperedSlow_velocity_exterior_word_le
    hc₀ hc₁ hrec hℓ hm₃ P (fun u => S u r) v
    (fun u => Ico_subset_Icc_self (hscale u).2.2.2.2.2.2.2.2.2.1)
    hε hε₁ hα hαhalf hround (fun u => (hv u).1) (fun u t ht => (hRad u t ht).1)
    hcmp hD (fun u => by rw [hslow₀ u r le_rfl]; exact (hheat u).2)
    (fun j b => by
      obtain ⟨C, hC, _, hb⟩ := hweighted j 0 b 0
      exact ⟨C, hC, hb r le_rfl⟩)
  obtain ⟨δK, hδK, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_gt_atTop (8 : ℝ)))
  obtain ⟨Cw, hCw, hfast₁, hslow₁⟩ := hweighted 1 1 1 0
  obtain ⟨δv, hδv, hmargin⟩ := InwardSequenceStage.History.exists_physicalVelocity_collar_lower
    (d := fun _ => d) P hist (fun u => (hscale u).2.2.2.2.2.2.2.2.2.1.1)
    hℓ v hε hε₁ hα hαhalf hround (fun u => (hv u).1) (fun u t ht => (hRad u t ht).1)
    hcmp hCw hCw (fun u => hfast₁ r le_rfl u) (fun u m hm j hj t ht y => by
      simpa only [scaledSphereWord, List.length_nil, add_zero, pow_one] using
        hslow₁ r le_rfl u m hm j [] (by simpa using hj) t ht y)
  obtain ⟨δf, hδf, hphysical⟩ :=
    InwardSequenceStage.History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_jets
      P hist hε hε₁ (zero_lt_one.trans_le hd) hdD hD hJ hc₀ hrec hforce hquarter H₀
      (fun u _ => hinit u) hD₁ (fun _ => by rw [neg_div]) hbound K Gb hGb
  have hcore := InwardSequenceStage.History.exists_uniform_outer_core_velocity_comparison
    (ε := ε) (α := α) (K := K) P hist hℓ ha hα hε hε₁ hD hJ
    (fun n j b s => by
      obtain ⟨C, hC, hh, _⟩ := hweighted n j b s
      exact ⟨C, hC, hh⟩)
    (fun n j => by
      obtain ⟨C, _, hC, _, hh⟩ := hsharp n j
      exact ⟨C, hC, fun u q hq k z hz => (hh u q hq k z).2 hz⟩)
    hsharp' hslow v g V (fun u => (hv u).1) hg hVs hgEq hVj
  obtain ⟨Lr, hLr, hevent⟩ := eventually_inward_background_collar_velocity_bounds hℓ hc₀ hc₁ hrec
  obtain ⟨δb, hδb, hback⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hevent.and (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
  let η' := min (min ε₀ δb) (min η (min δ (min δK (min δv δf))))
  have hη' : 0 < η' := lt_min (lt_min hε₀ hδb) (lt_min hη (lt_min hδ (lt_min hδK (lt_min hδv hδf))))
  have heta {u : I} (hu : ε u < η') : ε u < η :=
    hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdelta {u : I} (hu : ε u < η') : ε u < δ :=
    hu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδK' {u : I} (hu : ε u < η') : ε u < δK :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hu).2).2).2).1
  have hδv' {u : I} (hu : ε u < η') : ε u < δv :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hu).2).2).2).2).1
  have hδf' {u : I} (hu : ε u < η') : ε u < δf :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hu).2).2).2).2).2
  have hδb' {u : I} (hu : ε u < η') : ε u < δb :=
    hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hK' (u : I) (hu : ε u < η') : 8 < K u := hcut ⟨hε u, hδK' hu⟩
  have hscaledCore : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η' → ∀ k (z : Chart),
      |z.1| ≤ 1 → frameChartPlanarNorm z.2.2 ≤ 4 * D u →
      dist (frameChartDirection ((P u).centers k) (J u) z.2.2)
        ((P u).centers k) < 3 * D u / J u →
      let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
      let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
      ‖iteratedFDeriv ℝ n (fun y : Chart => fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) -
        2 * iteratedDeriv 2 (g u) (1 + ε u * y.1)) z‖ ≤ C := by
    intro n
    choose C hC hc using fun j : Fin (n + 1) => hcore (n - j.val) (j.val + 1)
    let C₀ := ∑ j : Fin (n + 1), C j
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hC j
    refine ⟨(2 : ℝ) ^ n * C₀, by positivity, ?_⟩
    intro u hu k z hz hzD hzcore ρ R
    have hD₀ : 0 < D u := zero_lt_one.trans_le (hD u)
    have hDJ : 8 * D u < J u := (by linarith only [hD₀] : 8 * D u < 12 * D u).trans_le (hJ u)
    have hRs : ContDiff ℝ ∞ R :=
      contDiff_inwardPacketInitialVelocity (show 0 < 2 * D u by positivity)
        (by linarith only [hDJ]) _ _ (hg u) (hVs u)
    have ht := inward_packet_scaled_radius_mem_near_one (hε u) (hε₁ u) hz
    have hpow := Real.rpow_le_one (hε u).le (hε₁ u) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    have ht₂ : 1 + ε u * z.1 ≤ 2 := ht.2.trans (by linarith only [hpow])
    refine norm_iteratedFDeriv_inward_scaled_radial_sub_background_le_of_trace_jets
      hRs (hg u) (hε u) hC₀ z ht.1 n ?_
    intro j l hjl w hw
    let i : Fin (n + 1) := ⟨j, by omega⟩
    have hn : n - i.val = l := by dsimp only [i]; omega
    have hlocal := hc i
    rw [hn] at hlocal
    refine (hlocal u k _ ht.1 ht₂ (by linarith only [hK' u hu])
      (by linarith only [ht₂, hK' u hu]) (z.2.2, z.2.1) hzD hzcore w hw).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)) (hε u).le
  refine ⟨g, V, fun u => ⟨hg u, hgEq u⟩,
    fun u => ⟨hVs u, hVEq u, hVj u, hV₁ u, hV₂ u, hVphys u⟩,
    η', hη', (min_le_left _ _).trans (min_le_left _ _), (fun u hu => hbg u (heta hu)), ?_, ?_, hK', ?_, ?_, hscaledCore, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨C, hC, hh⟩ := hjet j
    exact ⟨C, hC, fun u hu => hh u (heta hu)⟩
  · intro j
    obtain ⟨A', hA', htr⟩ := htrace j
    obtain ⟨C, hC, hh⟩ := hslowExt j A' hA' (fun u w hw y => htr u r le_rfl w hw y)
    exact ⟨C, hC, fun u hu => hh u (hdelta hu)⟩
  · intro u hu t ht y θ
    exact hmargin u (hδv' hu) t ⟨ht.1, ht.2.trans (by linarith only [hK' u hu])⟩ y θ
  · intro j q
    obtain ⟨C, hC, hh⟩ := hphysical j q
    exact ⟨C, hC, fun u hu y t θ => hh u (hδf' hu).le r le_rfl y t θ⟩
  · obtain ⟨hfastSmooth, hfastBounds⟩ := exists_uniform_fastTrace_sharp_jet_bound
      (P := P) (S := S) (ε := ε)
      (fun n j b s => by
        obtain ⟨C, hC, hh, _⟩ := hweighted n j b s
        exact ⟨C, hC, hh⟩)
      (fun n j => by
        obtain ⟨C, _, hC, _, hh⟩ := hsharp n j
        exact ⟨C, hC, fun u q hq k z hz => (hh u q hq k z).2 hz⟩) hε A
    intro n
    obtain ⟨Cf, hCf, hf⟩ := exists_uniform_fastTrace_velocity_jet_bounds
      A hε hε₁ hfastSmooth hfastBounds n 0
    obtain ⟨Cs, hCs, hs⟩ := exists_uniform_chartSlow_velocity_coefficient_bounds
      (P := P) (S := S) hD hJ hε hε₁ hsharp' hslow n 0
    refine ⟨2 * ((r + 1 : ℕ) : ℝ) * Cs + Cf + 9 * ℓ, by positivity, ?_⟩
    intro u hu k z hz hcore w hw ρ R q
    have hD₀ : 0 < D u := zero_lt_one.trans_le (hD u)
    have hDJ : 8 * D u < J u := (by linarith only [hD₀] : 8 * D u < 12 * D u).trans_le (hJ u)
    have ha' : a u < 1 := (hscale u).2.2.2.2.2.2.2.2.2.1.2
    have hL : 0 < L u := mul_pos (sq_pos_of_pos (hε u)) hℓ
    have hcut := hK' u hu
    have hrapid (k : Fin (P u).count) (j : ℕ) (hj : j ≤ r + 2) :=
      ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) (ha u).le k hj
    have hRb : 2 * deriv (g u) 1 = radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) 1) := by
      have huniq := uniqueDiffOn_Ici (a u) 1 ha'.le
      have hd := (hasDerivAt_inwardRadialPotential (hα u) hL (hv u).1 zero_lt_one).hasDerivWithinAt
        (s := Ici (a u))
      have hgd := (((hg u).differentiable (by simp) 1).hasDerivAt).hasDerivWithinAt (s := Ici (a u))
      rw [← hgd.derivWithin huniq, derivWithin_congr (hgEq u) (hgEq u ha'.le),
        hd.derivWithin huniq]
      ring
    have hb : |radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) 1) - 1| ≤
        9 * ℓ * ε u ^ 2 := by rw [← hRb]; exact hbg u (heta hu)
    have hsplit := iteratedFDerivWithin_inwardActualChartVelocity_split (P u) A (S u r) r
      (ha u) (hα u) hL (hv u).1 hrapid (hVj u) k (1, z) ha'.le
      (by linarith only [hcut]) (by linarith only [hcut])
      (hz.trans_lt ((by linarith only [hD₀] : 4 * D u < 8 * D u).trans hDJ)) hcore n 0 w
    have hslow' := abs_chartSlow_velocity_jet_le (P u) (S u r) r k n 0
      (z := (1, z)) ha'.le w hw (fun m hm => hs r le_rfl u k m hm 1 ha'.le z.1) (hε u).le
    have hfast := (hf r le_rfl u k (1, z) ha'.le (by norm_num) w hw).1
    have hq := (History.fastTraceAxialJet_one_eq_incident hist hN u (ha u).le
      ha' r le_rfl k z n w).1
    simp only [sub_self, mul_zero, pow_zero, div_one] at hfast
    change fastTraceAxialJet (a := a u) (fastTrace (a := a) P A.d (S u r) k 0)
      0 w ((1, 0), z) = iteratedFDeriv ℝ n q z w at hq
    rw [hq] at hfast
    have heq := inwardActualTraceJet_inward_packet_initial_velocity_eq
      (a := a u) (ε := ε u) (P u) A (show 0 < 2 * D u by positivity)
      (by linarith only [hDJ]) k (hg u) (hVs u) (t := 1) (z := z)
      (show frameChartPlanarNorm z.1 < 3 * (2 * D u) from hz.trans_lt (by linarith only [hD₀])) 0 w
    change inwardActualTraceJet (a u) R 0 w 1 z =
      inwardActualTraceJet (a u) (inwardActualChartVelocity (P u) A (ε u) k (V u)) 0 w 1 z at heq
    rw [heq]
    unfold inwardActualTraceJet
    rw [hsplit]
    simp only [iteratedDeriv_zero]
    have hRadial :
        |(if n = 0 then radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) 1) else 0) -
          (if n = 0 then 1 else 0)| ≤ 9 * ℓ * ε u ^ 2 := by
      by_cases hn : n = 0
      · simpa only [ite_eq_left hn] using hb
      · simp only [ite_eq_right hn, sub_self, abs_zero]
        positivity
    exact (abs_trace_sub_le (abs_trace_split_le hslow' hfast) hRadial).trans_eq (by ring)
  · obtain ⟨W, hW, _⟩ := exists_uniform_inward_collar_slow_velocity_jets
      A P S hD hJ hε hε₁ hsharp' hslow g Gb hg hGb hgEq
    refine ⟨W, hW, ?_⟩
    let B (u : I) := 1 + ε u ^ 2
    let Rslow (u : I) := inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
      ((S u r).physicalSlow (P u) r (ε u)))
    let F (u : I) := (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u) - Rslow u
    have hB (u : I) : a u ≤ B u :=
      ((hscale u).2.2.2.2.2.2.2.2.2.1.2.le : a u ≤ 1).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have hFrapid (u : I) (k : Fin (P u).count) (j : ℕ) (hj : j ≤ r + 2) :=
      ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) (ha u).le k hj
    have hF (u : I) : ContDiffOn ℝ ∞ (F u) (inwardSphereDomain (a u)) := by
      have hs := contDiffOn_inwardTaperedGraph (K := K u) (hGb u)
        ((S u r).contDiffOn_physicalSlow (P u) r (ε u))
      exact ((S u r).contDiffOn_physicalVelocity (P u) A r (ε u) (K u) (hGb u)
        (hFrapid u)).sub (contDiffOn_const.mul ((hs.fderivWithin
          (uniqueDiffOn_inwardSphereDomain (a u)) (m := ∞) (by simp)).clm_apply contDiffOn_const))
    let Ind := Σ u : {u : I // ε u < η'}, Fin (P u.val).count
    have hambient (n : ℕ) (q : ℝ) :
        ∃ C ≥ 0, ∀ i : Ind, ∀ (y : UnitSphere) (θ : Plane),
          (∀ j p, p ∈ (P i.1.val).packets j → (d / 10 + 1) / J i.1.val ≤ dist y p) →
          ‖iteratedFDerivWithin ℝ n (F i.1.val) (inwardSphereDomain (a i.1.val))
            (B i.1.val, J i.1.val • (y : Space), θ)‖ ≤ C * ε i.1.val ^ q := by
      obtain ⟨C, hC, hh⟩ := hphysical n q
      refine ⟨C, hC, fun i y θ hy => ?_⟩
      have hnear : |B i.1.val - 1| ≤ ε i.1.val ^ (1 / 8 : ℝ) := by
        dsimp only [B]
        rw [add_sub_cancel_left, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge (hε i.1.val) (hε₁ i.1.val) (by norm_num)
      have hcut := hK' i.1.val i.1.property
      have hflat : B i.1.val / K i.1.val < 1 / 4 := by
        apply (div_lt_iff₀ (show 0 < K i.1.val by linarith only [hcut])).mpr
        have hsq : ε i.1.val ^ 2 ≤ 1 := pow_le_one₀ (hε i.1.val).le (hε₁ i.1.val)
        dsimp only [B]
        linarith only [hcut, hsq]
      exact hh i.1.val (hδf' i.1.property).le r le_rfl y (B i.1.val) θ
        (hB i.1.val) hnear hflat hy
    intro n q
    obtain ⟨C, hC, hxy⟩ := exists_rapid_packet_exterior_chart_jets
      (ε := fun i : Ind => ε i.1.val) (fun i : Ind => P i.1.val) (fun i => i.2)
      (fun i => hε i.1.val) (fun i => hε₁ i.1.val) (fun i => hJ i.1.val)
      (fun i => hB i.1.val) ((Λ : ℝ) / (A.P : ℝ))
      (fun i => F i.1.val) (fun i => hF i.1.val) hambient n q
    refine ⟨C, hC, ?_⟩
    intro u hu k y θ hy hk ρ R x b
    let i : Ind := ⟨⟨u, hu⟩, k⟩
    have hD₀ : 0 < D u := zero_lt_one.trans_le (hD u)
    have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
    have hDJ : 8 * D u < J u := (by linarith only [hD₀] : 8 * D u < 12 * D u).trans_le (hJ u)
    have hx : frameChartPlanarNorm x ≤ 4 * D u := by
      have hh := frameChart_planarNorm_le_chord ((P u).centers k) (J u) x
      rw [← dist_eq_norm, frameChart_frameProjection_of_mem_inward_taper (P u) k y hk,
        dist_smul₀, Real.norm_eq_abs, abs_of_pos hJ₀] at hh
      exact hh.trans (by rw [mul_comm]; exact (le_div_iff₀ hJ₀).mp hk)
    have he : (fun w : InwardTraceParameters => R (b, (w.2, w.1)) - W u k (b, (w.2, w.1)))
        =ᶠ[𝓝 (x, θ)] (fun w => F u (b, frameChart ((P u).centers k) (J u) w.1,
          w.2 - ρ • w.1)) := by
      have hp : ContinuousAt (Prod.fst : InwardTraceParameters → Plane) (x, θ) := continuous_fst.continuousAt
      filter_upwards [hp.eventually ((isOpen_frameChartDisk (show 0 ≤ 5 * D u by positivity)).mem_nhds
        (show x ∈ frameChartDisk (5 * D u) from hx.trans_lt (by linarith only [hD₀])))] with w hw
      have hR := inwardPacketInitialVelocity_outer_eq_physicalVelocity (P u) A (S u r) r k
        hD₀ hDJ (hGb u) (hg u) (hVs u) (hVEq u) (hFrapid u)
        (z := (b, (w.2, w.1))) (hB u) (show frameChartPlanarNorm w.1 < 5 * D u from hw).le
      have hW' := (hW u k).2 (show (b, (w.2, w.1)) ∈ Ici (a u) ×ˢ
        {z : Phase | frameChartPlanarNorm z.2 < 5 * D u} from ⟨hB u, hw⟩)
      change _ - _ = (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u)
          (b, frameChart ((P u).centers k) (J u) w.1, w.2 - ρ • w.1) -
        Rslow u (b, frameChart ((P u).centers k) (J u) w.1, w.2 - ρ • w.1)
      rw [show R (b, (w.2, w.1)) = _ from hR, hW']
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hxy i y θ hy hk
  · obtain ⟨Ccore, hCcore, hradCore⟩ := hscaledCore 0
    obtain ⟨Cext, hCext, hradExt⟩ := hjet 0
    obtain ⟨Cval, hCval, hvalCore⟩ := hcore 0 0
    let Cr := Lr + max Ccore Cext
    let Cv := 1 + 18 * ℓ + max Cval Cext
    have hCr : 0 ≤ Cr := add_nonneg hLr (hCcore.trans (le_max_left _ _))
    have hCv : 0 ≤ Cv := by
      dsimp only [Cv]
      linarith only [hℓ, hCval, le_max_left Cval Cext]
    refine ⟨1 + Cv + Cr, by linarith only [hCv, hCr], ?_⟩
    intro u hu k z ρ R Q c₀ U hfit hq hh t ht b
    have hD₀ : 0 < D u := zero_lt_one.trans_le (hD u)
    have hDJ : 8 * D u < J u := (by linarith only [hD₀] : 8 * D u < 12 * D u).trans_le (hJ u)
    have hDJ' : 4 * D u < J u := (by linarith only [hD₀] : 4 * D u < 8 * D u).trans hDJ
    have hbdata := hback ⟨hε u, hδb' hu⟩
    have he₁ : ε u < 1 := hbdata.2
    have hB := hbdata.1 (α u) (hα u) (hαhalf u) (hround u) (v u) (hv u).1
      (fun s hs => (hRad u s hs).1) (hcmp u) (a u)
      (Ico_subset_Icc_self (hscale u).2.2.2.2.2.2.2.2.2.1) (g u) (hg u) (hgEq u)
    have hta (r₀ : ℝ) (hr₀ : |r₀| ≤ 1) : 1 + ε u * r₀ ∈ Icc (a u) 2 := by
      have hh := inward_packet_scaled_radius_mem_near_one (hε u) (hε₁ u) hr₀
      have hp := Real.rpow_le_one (hε u).le (hε₁ u) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      exact ⟨hh.1, hh.2.trans (by linarith only [hp])⟩
    have hR : ContDiff ℝ ∞ R := contDiff_inwardPacketInitialVelocity hD₀ hDJ' _ _ (hg u) (hVs u)
    have hmarginR (s : ℝ) (hs : |s| ≤ 1) (w : Phase) : (1 / 4 : ℝ) ≤ R (1 + ε u * s, w) := by
      have hs' := hta s hs
      exact one_quarter_le_inwardPacketInitialVelocity_of_slab hD₀ hDJ' (hε u).ne'
        _ _ (hg u) (hVs u) (fun s hs => (hB s hs).1)
        (fun Ω τ s hs y => by
          rw [hVphys u Ω τ s hs.1 y]
          exact hmargin u (hδv' hu) s ⟨hs.1, hs.2.trans (by linarith only [hK' u hu])⟩ y _)
        _ hs' ⟨(ha u).trans_le hs'.1, hs'.2⟩
    have hradR (s : ℝ) (hs : |s| ≤ 1) (w : Phase) :
        |fderiv ℝ R (1 + ε u * s, w) (1, 0)| ≤ Cr := by
      dsimp only [R]
      rw [fderiv_inwardPacketInitialVelocity_eq_outer_blend hD₀ hDJ _ _ (hg u) (hVs u) (s, w)]
      refine (abs_add_le _ _).trans (add_le_add (hB _ (hta s hs)).2 ?_)
      dsimp only
      by_cases hw : frameChartPlanarNorm w.2 ≤ 4 * D u
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ inwardSpatialTaper _ _ from Real.smoothTransition.nonneg _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
        rcases (P u).collar_core_or_packet_exterior (hD u) (hdD u) hDJ k hw with hc | he
        · have hh := (hradCore u hu k (s, w) hs hw hc).trans (le_max_left Ccore Cext)
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hh
        · have hh := ((hradExt u (heta hu) k (s, w) hs hw he).2).trans (le_max_right Ccore Cext)
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hh
      · rw [inwardSpatialTaper_eq_zero hD₀ (le_of_not_ge hw), zero_mul, abs_zero]
        exact hCcore.trans (le_max_left _ _)
    have hvalR : |R (1, z)| ≤ Cv := by
      dsimp only [R]
      rw [inwardPacketInitialVelocity_eq_outer_blend hD₀ hDJ _ _ (hg u) (hVs u)]
      have hCmax : 0 ≤ max Cval Cext := hCval.trans (le_max_left _ _)
      refine ((abs_add_le _ _).trans (add_le_add (b := 1 + 9 * ℓ)
        (d := 9 * ℓ + max Cval Cext) ?_ ?_)).trans_eq (by dsimp only [Cv]; ring)
      · have hb := hbg u (heta hu)
        exact (calc
          |2 * deriv (g u) 1| ≤ |2 * deriv (g u) 1 - 1| + 1 := by
            simpa only [sub_add_cancel, abs_one] using
              abs_add_le (2 * deriv (g u) 1 - 1) 1
          _ ≤ (9 * ℓ) * ε u ^ 2 + 1 := add_le_add hb le_rfl
          _ ≤ 1 + 9 * ℓ := by
            have h := mul_le_of_le_one_right (show 0 ≤ 9 * ℓ by positivity)
              (pow_le_one₀ (hε u).le (hε₁ u) : ε u ^ 2 ≤ 1)
            linarith only [h])
      · dsimp only
        by_cases hz : frameChartPlanarNorm z.2 ≤ 4 * D u
        · rw [abs_mul, abs_of_nonneg (show 0 ≤ inwardSpatialTaper _ _ from Real.smoothTransition.nonneg _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
          rcases (P u).collar_core_or_packet_exterior (hD u) (hdD u) hDJ k hz with hc | he
          · have h := hvalCore u k 1 (hscale u).2.2.2.2.2.2.2.2.2.1.2.le (by norm_num)
              (by linarith only [hK' u hu]) (by linarith only [hK' u hu])
              (z.2, z.1) hz hc (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            have hh' : |inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ
                (g u) (V u) (1, z) - 2 * deriv (g u) 1| ≤ Cval := by
              simpa only [pow_zero, one_mul, inwardActualTraceJet, Nat.add_zero,
                iteratedFDerivWithin_zero_apply] using h.trans (mul_le_of_le_one_right hCval (hε₁ u))
            exact hh'.trans (by linarith only [hℓ, le_max_left Cval Cext])
          · have hzero := (P u).eventually_incident_quadratic_eq_zero k z (hz.trans_lt
              ((by linarith only [hD₀] : 4 * D u < 8 * D u).trans hDJ)) he
            have h := (hradExt u (heta hu) k (0, z) (by norm_num) hz he).1
            have hzero' : fderiv ℝ (fun y : Phase =>
                angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y.2) y.1)
                z (angularTime N, 0) = 0 := by
              rw [hzero.fderiv_eq]
              simp
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hzero', mul_zero, add_zero,
              abs_div, abs_of_nonneg (sq_nonneg (ε u))] at h
            have hv := ((div_le_iff₀ (sq_pos_of_pos (hε u))).mp h).trans
              (mul_le_of_le_one_right hCext (pow_le_one₀ (hε u).le (hε₁ u)))
            have hb := (hbg u (heta hu)).trans
              (mul_le_of_le_one_right (show 0 ≤ 9 * ℓ by positivity)
                (pow_le_one₀ (hε u).le (hε₁ u)))
            let W := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
            change |W (1, z) - 2 * deriv (g u) 1| ≤ _
            rw [show W (1, z) - 2 * deriv (g u) 1 =
              (W (1, z) - 1) + (1 - 2 * deriv (g u) 1) by ring]
            have hb' : |1 - 2 * deriv (g u) 1| ≤ 9 * ℓ := by rwa [abs_sub_comm]
            exact (abs_add_le _ _).trans ((add_le_add hv hb').trans
              (by linarith only [le_max_right Cval Cext]))
        · rw [inwardSpatialTaper_eq_zero hD₀ (le_of_not_ge hz), zero_mul, abs_zero]
          linarith only [hℓ, hCmax]
    obtain ⟨_, hinv, hv, hr⟩ := inward_initial_cubic_segment_velocity_bounds
      (N := N) (Λ := Λ) (c := c₀) (Q := Q) (hε u) hfit hCr hR hmarginR hradR z hvalR hq hh t ht
    have hA : |Q z + c₀ + t * (ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z)| ≤ U := by
      rw [show Q z + c₀ + t * (ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z) =
        (1 - t) * (Q z + c₀) + t * (Q z + c₀ + ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hh ht.1)).trans_eq (by ring)
    have hb' : b = 1 + ε u * (ε u * (Q z + c₀ +
        t * (ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q z))) := by dsimp only [b]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [one_mul] using inward_cubic_segment_mem_open_collar (hε u) he₁ hfit hA
        (hK' u hu).le (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    · rw [hb']
      exact hinv
    · rw [hb']
      exact hv.trans (by
        have h := mul_le_of_le_one_left hCr (hε₁ u)
        linarith only [h])
    · rw [hb']
      exact hr.trans (by linarith only [hCv])
  · intro U hU
    obtain ⟨C, hC, η, hη, hres⟩ := hres 0 le_rfl
    obtain ⟨δ, hδ, hK⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (8 : ℝ)))
    let η' := min η (min δ ((U + 1)⁻¹))
    have hU₁ : 0 < U + 1 := by linarith only [hU]
    refine ⟨C, hC, η', lt_min hη (lt_min hδ (inv_pos.mpr hU₁)), ?_⟩
    intro u hu k y hy V g Q c₀ hV hg hQ Gb heq ρ G R hH hvel x B hB
    have hε : 0 < ε u := u.property.1
    have hu₁ := hu.trans_le (min_le_right _ _)
    have huδ : ε u < δ := hu₁.trans_le (min_le_left _ _)
    have huU : ε u < (U + 1)⁻¹ := hu₁.trans_le (min_le_right _ _)
    have hmul : ε u * (U + 1) < 1 := (lt_div_iff₀ hU₁).mp (by simpa only [one_div] using huU)
    have hε₁ : ε u < 1 := by nlinarith only [hmul, mul_nonneg hε.le hU]
    have hfit : ε u * U ≤ 1 := by nlinarith only [hmul, hε]
    have hK₈ : 8 ≤ K u := hK ⟨hε, huδ⟩
    have hJ := (show (0 : ℝ) < 1 by norm_num).trans_le (P u).radius_ge_one
    have hDJ : 3 * D u < nullSphereRadius ((2 / ((exponent u : ℝ) - 1)) * L u) := by
      have hh : 120 * D u ≤ nullSphereRadius ((2 / ((exponent u : ℝ) - 1)) * L u) :=
        (hscale u).2.2.2.2.2.2.2.1.trans (hscale u).2.2.2.2.2.2.2.2.1
      exact (mul_lt_mul_of_pos_right (by norm_num : (3 : ℝ) < 120)
        ((show (0 : ℝ) < 1 by norm_num).trans_le (hD u))).trans_le hh
    have hheight (θ : Plane) : B (θ, x) ∈ Ioo (a u) (min 2 (K u / 4)) := by
      have h := inward_cubic_segment_mem_open_collar hε hε₁ hfit (hB θ) hK₈
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      have he : B (θ, x) = 1 + 1 * (ε u ^ 2 *
          (Q (θ, x) + c₀ + ε u * inwardInitialCorrector (ε u) c₀ N Λ R Q (θ, x))) := by
        dsimp only [B, inwardInitialHeight]
        ring
      rw [he]
      exact h
    obtain ⟨s, hs, hsrad, hslift, hsmem⟩ := exists_open_inward_core_height_set hJ hDJ
      ((P u).centers k) y hy B hheight
    have hh := hres u (hu.trans_le (min_le_left _ _)) k y hy.le hs hsrad hslift
      hV hg hQ heq hH hvel hsmem (fun _ i hi hj ↦ False.elim (by omega))
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hh



/-- For smooth periodic chart data with uniform scaled collar estimates,
the quadratic and cubic velocity denominators are positive. The round
normal-sign theorem then applies once the two local mean margins hold. -/
theorem eventually_inward_initial_round_tilt_neg_of_scaled_collar
    {N Λ loss : ℕ} (hN : 0 < N) {ℓ M L U γcore γext : ℝ}
    (hℓ : 0 < ℓ) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hcore : 0 < γcore) (hext : 0 < γext)
    {α c : ℝ → ℝ} {R : ℝ → Chart → ℝ} {Q : ℝ → Phase → ℝ}
    {X core : ℝ → Set Plane} :
    let J (ε : ℝ) := nullSphereRadius (α ε * (ε ^ 2 * ℓ))
    let H (ε : ℝ) := inwardInitialCorrector ε (c ε) N Λ (R ε) (Q ε)
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < α ε ∧ |1 / α ε - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 ∧
      |c ε| ≤ M ∧ ContDiff ℝ ∞ (R ε) ∧ ContDiff ℝ ∞ (Q ε) ∧ ContDiff ℝ ∞ (H ε) ∧
      InwardPhasePeriodic (Q ε) ∧ (∀ r, InwardPhasePeriodic (fun z => R ε (r, z))) ∧
      ε * U ≤ 1 ∧ (∀ z, |Q ε z + c ε| ≤ U ∧ |Q ε z + c ε + ε * H ε z| ≤ U) ∧
      (∀ r, |r| ≤ 1 → ∀ z, (1 / 4 : ℝ) ≤ R ε (1 + ε * r, z)) ∧
      (∀ r, |r| ≤ 1 → ∀ z, |fderiv ℝ (R ε) (1 + ε * r, z) (1, 0)| ≤ L) ∧
      ∀ x ∈ X ε, frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ ∧
        (∀ θ : Plane, |R ε (1, (θ, x))| ≤ M) ∧
        ∀ θ : Plane, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (Q ε) (θ, x)‖ ≤ M ∧
          ‖iteratedFDeriv ℝ j (H ε) (θ, x)‖ ≤ M) →
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε,
      (x ∈ core ε → γcore ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x) ∧
      (x ∉ core ε → γext ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x)) →
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε, ∀ θ : Plane,
      let z := (θ, 0) + inwardInitialPhaseLift ε N Λ x
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z ≤
        -(min γcore γext / 2) * ε ^ 2 ∧
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z < 0 := by
  intro J H hdata hmean
  have hML : 1 ≤ M + L := hM.trans (le_add_of_nonneg_right hL)
  refine eventually_inward_initial_round_tilt_neg (loss := loss) hN hℓ hML
    (A := 4) (by norm_num) hcore hext ?_ hmean
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), hdata] with ε he he₁ hd
  obtain ⟨ha, hround, hc, hR, hQ, hH, hQp, hRp, hfit, hheight, hmargin, hrad, hchart⟩ := hd
  have hε : 0 < ε := he
  have hpos (z : Phase) (v : ℝ) (hv : |v| ≤ U) :
      R ε (1 + ε ^ 2 * v, z) ≠ 0 := by
    have h := (mul_le_mul_of_nonneg_left hv hε.le).trans hfit
    rw [← abs_of_pos hε, ← abs_mul] at h
    have hp := hmargin (ε * v) h z
    rw [← mul_assoc, ← pow_two] at hp
    exact ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hp).ne'
  have hU₀ (z : Phase) := hpos z (Q ε z + c ε) (hheight z).1
  have hU (z : Phase) : R ε (inwardInitialHeight ε (c ε) N Λ (R ε) (Q ε) z, z) ≠ 0 := by
    have hb : inwardInitialHeight ε (c ε) N Λ (R ε) (Q ε) z =
        1 + ε ^ 2 * (Q ε z + c ε + ε * H ε z) := by
      dsimp only [inwardInitialHeight, H]
      ring
    rw [hb]
    exact hpos z _ (hheight z).2
  have hp := inward_packet_quadratic_normalized_tilt_periodic
    (ε := ε) (c := c ε) (P := 10 * N) (Λ := Λ) hQ hQp hRp
  have hlarge : M ≤ M + L := le_add_of_nonneg_right hL
  refine ⟨ha, hround, hc.trans hlarge, hR, hQ, hH, hU₀, hU, hp.1, hp.2, ?_⟩
  intro x hx
  obtain ⟨hgeom, hvalue, hj⟩ := hchart x hx
  refine ⟨hgeom, (fun θ j hj' => (hj θ j hj').1.trans hlarge),
    (fun θ j hj' => (hj θ j hj').2.trans hlarge), ?_⟩
  intro θ t ht
  obtain ⟨_, hinv, hvel, hder⟩ := inward_initial_cubic_segment_velocity_bounds
    (N := N) (Λ := Λ) (c := c ε) (Q := Q ε) hε hfit hL hR hmargin hrad (θ, x)
    (hvalue θ) (hheight (θ, x)).1 (hheight (θ, x)).2 t ht
  exact ⟨hinv, hvel.trans (add_le_add le_rfl (mul_le_of_le_one_left hL he₁.le)),
    hder.trans (le_add_of_nonneg_left (zero_le_one.trans hM))⟩

end

end NLW

module

public import NLW.Angular.InwardSelectedCoreMean
public import NLW.Angular.InwardSelectedResidualBudget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Open inward packet cores and closure of the mean bounds -/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage Polynomial

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

/-- A strict chart core point lifts to a strict spherical core point. -/
theorem exists_strict_inward_core_lift {J D : ℝ} (hJ : 0 < J) (hrJ : 3 * D < J)
    (p : UnitSphere) {x : Plane} (hx : dist (frameChart p J x) (J • (p : Space)) < 3 * D) :
    ∃ y : UnitSphere, dist y p < 3 * D / J ∧ x = frameProjection p (J • (y : Space)) := by
  have hn := frameChart_planarNorm_le_chord p J x
  rw [← dist_eq_norm] at hn
  have hd : x ∈ frameChartDisk J := hn.trans_lt (hx.trans hrJ)
  let y := frameChartDirection p J x
  have hy : J • (y : Space) = frameChart p J x := smul_frameChartDirection hJ p hd
  have hdist := dist_sphereDilation hJ y p
  change dist (J • (y : Space)) (J • (p : Space)) = J * dist y p at hdist
  rw [hy] at hdist
  refine ⟨y, (lt_div_iff₀ hJ).mpr ?_, ?_⟩
  · rwa [mul_comm, ← hdist]
  · rw [hy, frameProjection_frameChart]

/-- The strict radial and chordal inequalities give a single open set that
contains the full angle family of graph points over a strict core point.
Every point of this open set lifts to the spherical core. -/
theorem exists_open_inward_core_height_set {a J D K : ℝ}
    (hJ : 0 < J) (hrJ : 3 * D < J) (p y : UnitSphere)
    (hy : dist y p < 3 * D / J) (B : Phase → ℝ)
    (hB : ∀ θ : Plane, B (θ, frameProjection p (J • (y : Space))) ∈
      Ioo a (min 2 (K / 4))) :
    ∃ s : Set InwardIndependentPoint, IsOpen s ∧
      s ⊆ univ ×ˢ (Icc a 2 ×ˢ univ) ∧
      (∀ w ∈ s, w.2.1 ≤ K / 4 ∧
        ∃ y' : UnitSphere, dist y' p ≤ 3 * D / J ∧
          w.2.2 = frameProjection p (J • (y' : Space))) ∧
      ∀ θ : Plane,
        let x := frameProjection p (J • (y : Space))
        (θ, B (θ, x), x) ∈ s := by
  let t : Set Plane := {w | dist (frameChart p J w) (J • (p : Space)) < 3 * D}
  have ht : IsOpen t := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hn := frameChart_planarNorm_le_chord p J w
    rw [← dist_eq_norm] at hn
    have hd : w ∈ frameChartDisk J := hn.trans_lt (hw.trans hrJ)
    have hc := (contDiffAt_frameChart (n := ∞) p hd).continuousAt
    exact (hc.dist continuousAt_const).eventually (Iio_mem_nhds hw)
  have hchord : J * dist y p < 3 * D := by
    rw [mul_comm]
    exact (lt_div_iff₀ hJ).mp hy
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rw [dist_sphereDilation hJ]
    exact hchord.trans hrJ
  have hx : frameProjection p (J • (y : Space)) ∈ t := by
    change dist (frameChart p J (frameProjection p (J • (y : Space)))) (J • (p : Space)) < _
    rw [frameChart_frameProjection hhem]
    exact (dist_sphereDilation hJ y p).trans_lt hchord
  refine ⟨univ ×ˢ (Ioo a (min 2 (K / 4)) ×ˢ t),
    isOpen_univ.prod (isOpen_Ioo.prod ht), ?_, ?_, fun θ => ⟨mem_univ _, hB θ, hx⟩⟩
  · intro w hw
    exact ⟨mem_univ _, ⟨hw.2.1.1.le, (hw.2.1.2.trans_le (min_le_left _ _)).le⟩, mem_univ _⟩
  · intro w hw
    obtain ⟨y', hy', he⟩ := exists_strict_inward_core_lift hJ hrJ p hw.2.2
    exact ⟨(hw.2.1.2.trans_le (min_le_right _ _)).le, y', hy'.le, he⟩

/-- A bound on the cubic height coefficient puts the entire displacement
segment strictly inside the radial collar for the selected starting radius. -/
theorem inward_cubic_segment_mem_open_collar {ε K U A t : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hU : ε * U ≤ 1) (hA : |A| ≤ U)
    (hK : 8 ≤ K) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 + t * (ε ^ 2 * A) ∈ Ioo (1 - ε ^ (1 / 8 : ℝ)) (min 2 (K / 4)) := by
  have he : ε < ε ^ (1 / 8 : ℝ) := by
    calc
      ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ < ε ^ (1 / 8 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hε hε₁ (by norm_num)
  have hdisp : |t * (ε ^ 2 * A)| ≤ ε := calc
    |t * (ε ^ 2 * A)| = t * (ε * (ε * |A|)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos (sq_pos_of_pos hε)]
      ring
    _ ≤ t * (ε * (ε * U)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hε.le) hε.le) ht.1
    _ ≤ t * ε := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hε.le hU) ht.1
    _ ≤ ε := mul_le_of_le_one_left hε.le ht.2
  rw [min_eq_left (by linarith only [hK] : (2 : ℝ) ≤ K / 4)]
  exact ⟨by linarith only [(abs_le.mp hdisp).1, he],
    by linarith only [(abs_le.mp hdisp).2, hε₁]⟩


/-- The quadratic and cubic graph heights belong to the strict open radial
collar whenever the corresponding height coefficients fit in the scaled collar. -/
theorem inward_initial_heights_mem_open_collar
    {ε c K U : ℝ} {N Λ : ℕ} {R : Chart → ℝ} {Q : Phase → ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hK : 8 ≤ K) (hU : ε * U ≤ 1)
    (hquad : ∀ z, |Q z + c| ≤ U)
    (hcubic : ∀ z, |Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z| ≤ U) :
    ∀ z, 1 + ε ^ 2 * (Q z + c) ∈ Ioo (1 - ε ^ (1 / 8 : ℝ)) (min 2 (K / 4)) ∧
      inwardInitialHeight ε c N Λ R Q z ∈ Ioo (1 - ε ^ (1 / 8 : ℝ)) (min 2 (K / 4)) := by
  intro z
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hq := inward_cubic_segment_mem_open_collar hε hε₁ hU (hquad z) hK ht
  have hc := inward_cubic_segment_mem_open_collar hε hε₁ hU (hcubic z) hK ht
  rw [one_mul] at hq hc
  refine ⟨hq, ?_⟩
  rw [show inwardInitialHeight ε c N Λ R Q z =
    1 + ε ^ 2 * (Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z) by
      unfold inwardInitialHeight
      ring]
  exact hc

/-- The spherical reciprocal-radius margin and the background margin give
a uniform positive velocity bound at every height in the scaled collar.
In particular this applies at the quadratic and cubic heights, including
the values of the chart blend outside the strict core. -/
theorem inwardPacketInitialVelocity_ge_quarter_of_open_collar
    {D J ε K : ℝ} (hD : 0 < D) (hDJ : 4 * D < J) (hε : 0 < ε) (hε₁ : ε < 1)
    (hK : 8 ≤ K) (p : UnitSphere) (ρ : ℝ) {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hback : ∀ t ∈ Icc (1 - ε ^ (1 / 8 : ℝ)) 2, (1 / 4 : ℝ) ≤ 2 * deriv g t)
    (hphysical : ∀ (Ω : Plane) (τ t : ℝ), t ∈ Icc (1 - ε ^ (1 / 8 : ℝ)) 2 →
      ∀ y : UnitSphere, 1 / (2 * t) ≤ phaseGraphRadial (inwardPhaseGraph Ω ε V) (τ, t, (y : Space)))
    (z : Phase) (A t U : ℝ) (hU : ε * U ≤ 1) (hA : |A| ≤ U) (ht : t ∈ Icc 0 1) :
    (1 / 4 : ℝ) ≤ inwardPacketInitialVelocity p J D ρ g V (1 + t * (ε ^ 2 * A), z) := by
  have hrad := inward_cubic_segment_mem_open_collar hε hε₁ hU hA hK ht
  have hupper := (hrad.2.trans_le (min_le_left _ _)).le
  have hstart : (0 : ℝ) < 1 - ε ^ (1 / 8 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one hε.le hε₁ (by norm_num))
  exact one_quarter_le_inwardPacketInitialVelocity_of_slab hD hDJ hε.ne' p ρ hg hV
    hback hphysical _ ⟨hrad.1.le, hupper⟩ ⟨hstart.trans hrad.1, hupper⟩

/-- Bounds proved uniformly at strict spherical core points persist through
the boundary. The chart lift converts the strict chart points needed by
the closure theorem to spherical points where the open estimates apply. -/
theorem inwardInitialGamma_mem_Icc_on_closed_core_of_strict_sphere
    {J D ε c lo hi : ℝ} {N Λ : ℕ} {R : Chart → ℝ} {Q : Phase → ℝ}
    (hJ : 0 < J) (hD : 0 < D) (hrJ : 3 * D < J) (p y : UnitSphere) (hy : dist y p ≤ 3 * D / J)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (hcore : ∀ y' : UnitSphere, dist y' p < 3 * D / J →
      inwardInitialGamma J ε c N Λ R Q (frameProjection p (J • (y' : Space))) ∈ Icc lo hi) :
    inwardInitialGamma J ε c N Λ R Q (frameProjection p (J • (y : Space))) ∈ Icc lo hi := by
  apply inwardInitialGamma_mem_Icc_on_closed_core hJ (mul_pos (by norm_num) hD) hrJ p y hy hR hQ hH hU
  intro w hw
  obtain ⟨y', hy', he⟩ := exists_strict_inward_core_lift hJ hrJ p hw
  rw [he]
  exact hcore y' hy'

/-- The selected history's normalized mean residual is uniformly small
on the strict packet cores. The cubic height coefficient bound supplies the
open radial hypotheses, and the open chart has the required spherical lifts. -/
theorem exists_inward_sign_history_with_strict_core_residual (accuracy : ℝ) :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage 0 accuracy ≤ r ∧ 1 ≤ m ∧ accuracy + 1 ≤ (m : ℝ) ∧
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
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ accuracy) ∧
              (∃ C : ℕ → ℝ, ∀ u k j x, ‖iteratedFDeriv ℝ j ((P u).envelope k) x‖ ≤ C j) ∧
              (∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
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
  obtain ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, hselect⟩ :=
    exists_inward_sign_history_with_cubic_residual 0 accuracy
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hΛlarge
  obtain ⟨hΛ, hs⟩ := hselect hN hΛlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  obtain ⟨m, c, ε₀, hε₀, hℓ, hr, hm, hA, hdepth, hc₀, hc₁, hrec, hstage⟩ := hs d hd
  refine ⟨m, c, ε₀, hε₀, hℓ, hr, hm, hA, hdepth, hc₀, hc₁, hrec, ?_⟩
  intro I ε a D D₁ K L
  obtain ⟨exponent, hscale, P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforce,
    hzero, hheat, hstep, hweighted, htame, htrace, hleading, hv, hV, hext, henv, hcmp, hres⟩ := hstage
  refine ⟨exponent, hscale, P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforce,
    hzero, hheat, hstep, hweighted, htame, htrace, hleading, hv, hV, hext, henv, hcmp, ?_⟩
  intro U hU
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


/-- Uniform strict-core budgets give both endpoint bounds of the normalized
mean on the closed core. The six local error terms are evaluated only at
strict interior points, and the endpoint extension uses the same constants. -/
theorem eventually_inward_packet_closed_core_gamma_bounds
    {N Λ : ℕ} {aStar Benv CF Cflat Cr Ccurv Cd Cs : ℝ}
    (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (haStar : 0 < aStar) (hCs : 0 ≤ Cs)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * Benv / aStar ≤ Λ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {J D d c Gb : ℝ} (P : InwardPacketData N Λ aStar J D d),
        1 ≤ D → 12 * D ≤ J →
        ∀ {G R : Chart → ℝ} {Q : Phase → ℝ} {U : Space → ℝ} {H₀ : Plane → ℝ},
          ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ U →
          ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
          (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) → InwardPhasePeriodic Q →
          (∀ r, InwardPhasePeriodic (fun z => R (r, z))) →
          (∀ r, InwardPhasePeriodic (fun z => G (r, z))) →
          (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
          ∀ k,
          (∀ (y : UnitSphere), dist y (P.centers k) < 3 * D / J →
            let s := (Λ : ℝ) ^ 2 * N
            let ℓ := (aStar / 16) / s
            let x := frameProjection (P.centers k) (J • (y : Space))
            let W := fun w => angularMean (fun θ =>
              G (inwardInitialHeight ε c N Λ R Q (θ, w), (θ, w))) -
                (Gb + ε ^ 2 * (H₀ w + c / 2))
            let height := inwardInitialHeight ε c N Λ R Q
            let R₁ := fun z : Chart => fderiv ℝ R z (1, 0)
            let V (Y : Phase) (w : Plane) := angularMean (fun θ =>
              R (height (θ, w), (θ, w)) * fderiv ℝ height (θ, w) Y)
            let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
            let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
            (H₀ =ᶠ[𝓝 x] (fun z => U (J⁻¹ • frameChart (P.centers k) J z))) ∧
            ‖iteratedFDeriv ℝ 1 (P.envelope k) x‖ ≤ Benv ∧
            |s * P.correction y| ≤ CF ∧
            |angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, x) *
                R₁ (height (θ, x), (θ, x))) / ε ^ 2 -
                  inwardInitialGamma 0 ε c N Λ R Q x| ≤ Cflat * ε ∧
            |inwardInitialTangentialHessianError 0 ε c N Λ R Q x| ≤ Cflat * ε ∧
            |(fderiv ℝ (V Y₁) x (1, 0) + fderiv ℝ (V Y₂) x (0, 1)) / (2 * ε ^ 3) -
                inwardLeadingFluxDiv N Λ Q x / 2| ≤ Cflat * ε ∧
            |angularMean (fun θ => inwardInitialFlatModelResidual ε ℓ N Λ G R
                (height (θ, x), (θ, x))) / ε ^ 2| ≤ Cr * ε ∧
            |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x -
                inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q x| ≤ Ccurv * ε ∧
            |inwardRoundLaplacian J 1 W x (1, 0) (0, 1) x / (2 * ε ^ 2)| ≤
              Cd * ε ^ (59 / 64 : ℝ)) →
          (∀ z : UnitSphere, |P.correction z -
              (J ^ 2)⁻¹ * sphereLaplacian (fun w : UnitSphere => U w) z| ≤
                Cs * ε ^ (1 / 256 : ℝ)) →
          ContDiff ℝ 2 H₀ →
          (∀ w, (fun θ => Q (θ, w)) =
            angularPotential N (245760 * P.envelope k w / ((Λ : ℝ) ^ 2 * N))) →
          ∀ y : UnitSphere, dist y (P.centers k) ≤ 3 * D / J →
            inwardInitialGamma J ε c N Λ R Q (frameProjection (P.centers k) (J • (y : Space))) ∈
              Icc ((aStar / 4) / ((Λ : ℝ) ^ 2 * N))
                (((245760 : ℝ) ^ 3 / 2 + CF / 2 + aStar / 2) / ((Λ : ℝ) ^ 2 * N)) := by
  filter_upwards [eventually_inward_packet_core_gamma_bounds (CF := CF)
    (Cflat := Cflat) (Cr := Cr) (Ccurv := Ccurv) (Cd := Cd) hN hΛ haStar hCs hlarge]
    with ε hsmall
  intro J D d c Gb P hD hDJ G R Q U H₀ hG hR hQ hU hH hGR hQp hRp hGp hvel k
    hlocal hword hH₀ hform y hy
  have hD₀ := zero_lt_one.trans_le hD
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hshort : 3 * D < J := by linarith only [hD, hDJ]
  apply inwardInitialGamma_mem_Icc_on_closed_core_of_strict_sphere hJ hD₀ hshort
    (P.centers k) y hy hR hQ hH hvel
  intro z hz
  obtain ⟨hchart, henv, hCF, hn, hh, hf, hr, hc, hd⟩ := hlocal z hz
  exact hsmall P hD hDJ hG hR hQ hU hH hGR hQp hRp hGp hvel k z hz.le
    hH₀ hchart hform henv hCF hn hh hf hr hc hd hword


namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ ε : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- On the strict core the selected potential's physical extension supplies
the chart germ needed by the displaced heat trace estimate. The collar jets
control the displacement through two additional slow orders. -/
theorem History.exists_inward_displaced_heatTrace_laplacian_le_rpow_on_strict_core
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hslow : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤ C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (hfast : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) {U Vr V₀ Hbound : ℝ} (hU : 1 ≤ U) (hVr : 0 ≤ Vr) (hV₀ : 0 ≤ V₀)
    (hHbound : 0 ≤ Hbound) :
    ∃ C ≥ 0, ∀ u (k : Fin (P u).count) (y : UnitSphere) {K c₀ : ℝ} (Gb g : ℝ → ℝ)
      {V : Plane × ℝ × Space → ℝ} {Q : Phase → ℝ}, 4 ≤ K →
      dist y ((P u).centers k) < 3 * D u / J u →
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ V → ContDiff ℝ ∞ Q →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      let A := incidentLabels hN hΛ
      EqOn V (fun z : Plane × ℝ × Space =>
        (S u M).physicalPotential (P u) A M (ε u) K Gb
          (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) →
      let x := frameProjection ((P u).centers k) (J u • (y : Space))
      let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
      let G := inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ g V
      let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ g V
      let H := inwardInitialCorrector (ε u) c₀ N Λ R Q
      let B := inwardInitialHeight (ε u) c₀ N Λ R Q
      let Z := fun z => Q z + c₀ + ε u * H z
      let F := fun y => angularMean (fun θ => G (B (θ, y), (θ, y))) -
        (Gb 1 + ε u ^ 2 * (chartMatchingSlow P (S u M) k 0 y + c₀ / 2))
      ContDiff ℝ ∞ H →
      ε u * U ≤ 1 →
      (∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j Z z‖ ≤ U) →
      (∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j (fun y => R (1, y) - 1) z‖ ≤ V₀ * ε u) →
      (∀ r, |r| ≤ 1 → ∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j (fun p : Chart =>
        fderiv ℝ R (1 + ε u * p.1, p.2) (1, 0)) (r, z)‖ ≤ Vr) →
      (∀ θ : Plane, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j H (θ, x)‖ ≤ Hbound) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian (J u) 1 F y (1, 0) (0, 1) y / (2 * ε u ^ 2)) x‖ ≤
        C * ε u ^ (59 / 64 : ℝ) := by
  obtain ⟨C, hC, hdisp⟩ :=
    History.exists_inward_displaced_heatTrace_laplacian_le_rpow_of_collar
      P hist ha₀ ha hD hJ hε hε₁ hscale hslow hheat hfast n hU hVr hV₀ hHbound
  refine ⟨C, hC, ?_⟩
  intro u k y K c₀ Gb g V Q hK hy hg hV hQ hQm A hext x ρ G R H B Z F
    hH hfit hZ htrace hrad hHj
  have hD₀ := zero_lt_one.trans_le (hD u)
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  have hshort : 4 * D u < J u := by linarith only [hD u, hJ u]
  have hchord : J u * dist y ((P u).centers k) < 3 * D u := by
    rw [mul_comm]
    exact (lt_div_iff₀ hJ₀).mp hy
  have hhem : J u • (y : Space) ∈ frameChartHemisphere ((P u).centers k) (J u) := by
    apply mem_frameChartHemisphere_of_dist_lt hJ₀ ((P u).centers k) (sphereDilation hJ₀ y)
    rw [dist_sphereDilation hJ₀]
    linarith only [hchord, hshort, hD u]
  have hx : frameChartPlanarNorm x < 3 * D u := by
    have hn := frameChart_planarNorm_le_chord ((P u).centers k) (J u) x
    rw [← dist_eq_norm, frameChart_frameProjection hhem] at hn
    exact hn.trans_lt ((dist_sphereDilation hJ₀ y _).trans_lt hchord)
  have hchart := eventually_inward_packet_core_chart hD₀ (hJ u) ((P u).centers k) y hy
  have hloc (θ : Plane) := inwardPacketInitialPotential_eventuallyEq_history P u
    (S u M) k (ε u) K M (ha u) hD₀ g Gb V hext hx θ
  have hphys (θ : Plane) :
      ∀ᶠ w in 𝓝 x, G (1, (θ, w)) =
        (S u M).physicalPotential (P u) A M (ε u) K Gb
          (1, J u • (frameChartDirection ((P u).centers k) (J u) w : Space), θ - ρ • w) := by
    filter_upwards [hloc θ, hchart] with w hw hd
    rw [smul_frameChartDirection hJ₀ _ hd.1]
    exact hw
  exact hdisp u k x Gb hK
    (contDiff_inwardPacketInitialPotential hD₀ hshort _ _ hg hV)
    (contDiff_inwardPacketInitialVelocity hD₀ hshort _ _ hg hV) hQ
    (fun _ => rfl) hQm hH hchart hphys hfit hZ htrace hrad hHj

end InwardSequenceStage


/-- The physical collar margin transfers to the whole open residual germ.
Only strict core base points are used to construct the germ, while its
radial and chordal conditions give the uniform quarter bound. -/
theorem InwardSequenceStage.exists_open_inward_core_height_set_with_velocity
    {a aStar J D d ε K : ℝ} {N Λ r : ℕ} {Gb g : ℝ → ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (ha : 0 < a) (hD : 0 < D) (hDJ : 4 * D < J)
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hg : ContDiff ℝ ∞ g)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : Plane × ℝ × Space → ℝ} (hV : ContDiff ℝ ∞ V)
    (hext : EqOn V (fun w ↦ S.physicalPotential P A r ε K Gb (w.2.1, J • w.2.2, w.1))
      (univ ×ˢ (Ici a ×ˢ univ)))
    (hphys : ∀ t ∈ Icc a 2, ∀ (y : UnitSphere) (θ : Plane),
      1 / (2 * t) ≤ S.physicalVelocity P A r ε K Gb (t, J • (y : Space), θ))
    (k : Fin P.count) (y : UnitSphere) (hy : dist y (P.centers k) < 3 * D / J)
    (B : Phase → ℝ)
    (hB : ∀ θ : Plane, B (θ, frameProjection (P.centers k) (J • (y : Space))) ∈
      Ioo a (min 2 (K / 4))) :
    ∃ s : Set InwardIndependentPoint, IsOpen s ∧
      s ⊆ univ ×ˢ (Icc a 2 ×ˢ univ) ∧
      (∀ w ∈ s, w.2.1 ≤ K / 4 ∧
        ∃ y' : UnitSphere, dist y' (P.centers k) ≤ 3 * D / J ∧
          w.2.2 = frameProjection (P.centers k) (J • (y' : Space))) ∧
      (∀ θ : Plane, let x := frameProjection (P.centers k) (J • (y : Space))
        (θ, B (θ, x), x) ∈ s) ∧
      ∀ w ∈ s, (1 / 4 : ℝ) ≤ inwardPacketInitialVelocity (P.centers k) J D
        ((Λ : ℝ) / (A.P : ℝ) / ε) g V (w.2.1, (w.1, w.2.2)) := by
  have hJ := (show (0 : ℝ) < 1 by norm_num).trans_le P.radius_ge_one
  have hrJ : 3 * D < J := by linarith only [hD, hDJ]
  obtain ⟨s, hs, hrad, hlift, hmem⟩ :=
    exists_open_inward_core_height_set hJ hrJ (P.centers k) y hy B hB
  refine ⟨s, hs, hrad, hlift, hmem, ?_⟩
  intro w hw
  have ht := (hrad hw).2.1
  obtain ⟨_, y', hy', he⟩ := hlift w hw
  rw [he, S.inwardPacketInitialVelocity_eq_physicalVelocity_core P A
    hD hDJ hGb hg hF hV hext k y' hy' ht.1 w.1]
  exact ((le_div_iff₀ (mul_pos (by norm_num) (ha.trans_le ht.1))).mpr
    (by linarith only [ht.2])).trans (hphys _ ht y' _)

end NLW

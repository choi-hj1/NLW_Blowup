module

public import NLW.Angular.InwardSequence
public import NLW.Angular.InwardFirstPhysical
public import NLW.Angular.IncidentTransport
public import NLW.Angular.ProfileJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.InwardStartSupport
import NLW.Angular.InwardEndpointTaylor
import NLW.Angular.InwardIncidentExterior
import NLW.Angular.InwardHistoryDefect
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Exterior estimates on inward slabs with varying starts -/

public section

open Set
open NLW.SlowProfile

namespace NLW.InwardSequenceStage

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- The canonical inward histories have flat fast jets at their actual starts
on the open half-unit exterior. On the full slabs of radius `ε ^ (1 / 8)`
the distance-one exterior jets are bounded by any fixed power of `ε`.
The smallness threshold comes from the common maximum incident speed.
For fixed jet orders, weights and exponent, the bound is uniform over
parameters, stages and packets, including each partial top coefficient. -/
theorem History.exists_uniform_exterior_fast_jets_le_rpow
    {ν ι : Type*} {ε aStar : ν → ℝ} {J D d D₁ : ν → ι → ℝ} {N Λ M : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (P : ∀ v u, InwardPacketData N Λ (aStar v) (J v u) (D v u) (d v u))
    {p : ∀ v u k, InitialProfile (baseTime (ε v)) (incidentLabels hN hΛ)
      ((P v u).envelope k)}
    {c : ν → ℕ → ℝ} {ℓ : ν → ℝ}
    {S : ∀ v, ℕ → InwardSequenceStage (baseTime (ε v)) (fun u ↦ (P v u).count)}
    (hist : ∀ v, History (P v) (D₁ v) hN hΛ (p v) (c v) (ℓ v) M (S v))
    (hε : ∀ v, 0 < ε v) (hε₁ : ∀ v, ε v ≤ 1)
    (hc : ∀ v, c v 0 = 1)
    (hrec : ∀ v (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff (c v) n = c v n - (if n = 1 then 2 else 0))
    (hforcing : ∀ v u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p v u k).F0 (p v u k).qIn) = 0)
    (hquarter : ∀ v u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε v)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P v u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ v u, 1 ≤ D v u) (hJ : ∀ v u, 12 * D v u ≤ J v u)
    (H₀ : ∀ v, ι → InwardSmoothBackground (baseTime (ε v)))
    (hinit : ∀ v (ha : 0 ≤ baseTime (ε v)),
      let a := baseTime (ε v)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a (c v) (ℓ v)
      let V := fun u k (_ : ℕ) ↦ (H₀ v u).chart ((P v u).centers k)
        (P v u).chart_pos (P v u).chart_lt (P v u).chart_inside
      let F := fun u k ↦ (p v u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A (ℓ v) 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos (ℓ v) 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P v u).envelope_smooth k)
            ((P v u).envelope_compact k) (hquarter v u k) ha (hR u k))
        S v 0 = initial (P v) (p v) (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) (H₀ v))
    (hD₁ : ∀ v u, 1 ≤ D₁ v u) (hscale : ∀ v u, D₁ v u ≤ ε v ^ (-1 / 128 : ℝ))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ v r, r ≤ M → ∀ u k m, m ≤ r + 2 →
      ∀ z : profileDomain (baseTime (ε v)), |z.val.1 - 1| ≤ ε v ^ (1 / 8 : ℝ) →
        1 ≤ Metric.infDist z.val.2 (tsupport ((P v u).envelope k)) →
        profileSlowWeight (tsupport ((P v u).envelope k)) 0 s z *
          ((S v r).fast u k m).jetSeminorm n j z ≤ B * D₁ v u ^ (8 * m)) :
    ∃ ε₀ > (0 : ℝ),
      (∀ v, ε v ≤ ε₀ → ∀ r ≤ M, ∀ u k y,
        1 / 2 < Metric.infDist y (tsupport ((P v u).envelope k)) → ∀ m n j,
        ((S v r).fast u k m).jetSeminorm n j ⟨(baseTime (ε v), y), le_rfl, mem_univ _⟩ = 0) ∧
      (∀ (n j b s : ℕ) (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ v, ε v ≤ ε₀ →
        ∀ r ≤ M, ∀ u k m, ∀ z : profileDomain (baseTime (ε v)),
          |z.val.1 - 1| ≤ ε v ^ (1 / 8 : ℝ) →
          1 ≤ Metric.infDist z.val.2 (tsupport ((P v u).envelope k)) →
          profileSlowWeight (tsupport ((P v u).envelope k)) b s z *
            ((S v r).fast u k m).jetSeminorm n j z ≤ C * ε v ^ A) := by
  obtain ⟨ε₀, hε₀, hmove⟩ := exists_incident_window_threshold N Λ
  have ha (v : ν) : 0 ≤ baseTime (ε v) :=
    sub_nonneg.mpr (Real.rpow_le_one (hε v).le (hε₁ v) (by norm_num))
  have hflat (v : ν) (hv : ε v ≤ ε₀) :=
    (hist v).fast_start_jetSeminorm_eq_zero (P v) (ha v)
      (E := fun u k ↦ {y | 1 / 2 < Metric.infDist y (tsupport ((P v u).envelope k))})
      (fun _ _ ↦ isOpen_lt continuous_const (Metric.continuous_infDist_pt _))
      (fun u k y hy ↦ incident_coefficients_eventually_zero (incidentLabels hN hΛ)
        (sub_le_self _ (Real.rpow_nonneg (hε v).le _))
        (by simpa only [sub_sub_cancel] using hmove (ε v) ⟨(hε v).le, hv⟩) hy)
      (hc v) (hrec v) (hforcing v) (hquarter v) (hD v) (hJ v) (H₀ v) (hinit v (ha v))
  have htail (v : ν) (r : ℕ) (hr : r ≤ M) (u : ι) (k : Fin (P v u).count)
      (m : ℕ) (hm : r + 2 < m) : (S v r).fast u k m = 0 :=
    ((hist v).defect_stages (P v) (ha v) (hc v) (hrec v) (hforcing v) (hquarter v)
      (hD v) (hJ v) (H₀ v) (hinit v (ha v)) r hr u k).tail_zero m hm
  refine ⟨ε₀, hε₀, hflat, ?_⟩
  intro n j b s A
  let I := Σ v : {v : ν // ε v ≤ ε₀}, Σ u : ι, Fin (P v u).count × {r : ℕ // r ≤ M}
  let F (x : I) (m : ℕ) : SlowProfile (baseTime (ε x.1)) :=
    (S x.1 x.2.2.2).fast x.2.1 x.2.2.1 m
  let K (x : I) := tsupport ((P x.1 x.2.1).envelope x.2.2.1)
  let E (x : I) := {y | 1 ≤ Metric.infDist y (K x)}
  have hzero (x : I) (m : ℕ) (_ : m ≤ M + 2) (y : ℝ × ℝ) (hy : y ∈ E x)
      (i : ℕ) (q : WaveLattice) :
      iteratedFDerivWithin ℝ i (fun z ↦ (F x m).representative z q)
        (profileDomain (baseTime (ε x.1))) (baseTime (ε x.1), y) = 0 :=
    (F x m).coefficient_jet_eq_zero_of_jetSeminorm_eq_zero
      ⟨(baseTime (ε x.1), y), le_rfl, mem_univ _⟩ i 0
      (hflat x.1 x.1.property x.2.2.2 x.2.2.2.property x.2.1 x.2.2.1 y
        ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hy) m i 0) q
  have hbudget (i w t : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (x : I) m, m ≤ M + 2 →
      ∀ z : profileDomain (baseTime (ε x.1)), |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) →
        z.val.2 ∈ E x →
        profileSlowWeight (K x) 0 t z * (F x m).jetSeminorm i w z ≤
          B * D₁ x.1 x.2.1 ^ (8 * m) := by
    obtain ⟨B, hB, hB'⟩ := hbound i w t
    refine ⟨B, hB, ?_⟩
    intro x m _ z hz hy
    obtain ⟨v, u, k, r⟩ := x
    by_cases hm : m ≤ r.val + 2
    · exact hB' v r r.property u k m hm z hz hy
    · change _ * ((S v r).fast u k m).jetSeminorm i w z ≤ _
      rw [htail v r r.property u k m (Nat.lt_of_not_ge hm), SlowProfile.jetSeminorm_zero, mul_zero]
      exact mul_nonneg hB (pow_nonneg (zero_le_one.trans (hD₁ v u)) _)
  obtain ⟨C, hC, hC'⟩ := SlowProfile.exists_uniform_weighted_jetSeminorm_le_rpow_of_endpoint_inward_growth
    (D₁ := fun x : I ↦ D₁ x.1 x.2.1) (K := K) (E := E) F
    (fun x ↦ sub_le_self _ (Real.rpow_nonneg (hε x.1).le _))
    (fun _ ↦ (sub_sub_cancel _ _).le)
    (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) (fun x ↦ hD₁ x.1 x.2.1)
    (fun x ↦ hscale x.1 x.2.1) hzero hbudget n j b s A
  refine ⟨C, hC, ?_⟩
  intro v hv r hr u k m z hz hy
  by_cases hm : m ≤ M + 2
  · exact hC' ⟨⟨v, hv⟩, u, k, ⟨r, hr⟩⟩ m hm z hz hy
  · rw [htail v r hr u k m (by omega), SlowProfile.jetSeminorm_zero, mul_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (hε v).le _)

end NLW.InwardSequenceStage

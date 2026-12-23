module

public import NLW.Angular.InwardExteriorSlab
public import NLW.Angular.InwardSphereExterior
public import NLW.Angular.InwardSignedTilt

import NLW.Angular.InwardSignMean
import NLW.Angular.LayerProfileFast
import NLW.Angular.LayerFirst

import NLW.Angular.InwardStartSupport
import NLW.Angular.InwardEndpointTaylor
import NLW.Angular.InwardIncidentExterior
import NLW.Angular.InwardHistoryDefect
import all NLW.Angular.InwardSphereExterior
import NLW.Angular.FrameSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Exterior of the inward spherical packets -/

public section

open Set Metric Filter
open scoped Topology ContDiff
open NLW.SlowProfile

namespace NLW.InwardSequenceStage

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- Half-unit initial flatness gives rapid weighted slab jets at any fixed
distance threshold strictly above one half, on the region with the history
jet budget. In particular the threshold can be chosen to be three quarters. -/
theorem History.exists_uniform_exterior_fast_jets_le_rpow_of_half_lt
    {ν ι : Type*} {ε aStar : ν → ℝ} {J D d D₁ : ν → ι → ℝ} {N Λ M : ℕ}
    {σ : ℝ} (hσ : 1 / 2 < σ)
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
        σ ≤ Metric.infDist z.val.2 (tsupport ((P v u).envelope k)) →
        profileSlowWeight (tsupport ((P v u).envelope k)) 0 s z *
          ((S v r).fast u k m).jetSeminorm n j z ≤ B * D₁ v u ^ (8 * m)) :
    ∃ ε₀ > (0 : ℝ),
      (∀ v, ε v ≤ ε₀ → ∀ r ≤ M, ∀ u k y,
        1 / 2 < Metric.infDist y (tsupport ((P v u).envelope k)) → ∀ m n j,
        ((S v r).fast u k m).jetSeminorm n j ⟨(baseTime (ε v), y), le_rfl, mem_univ _⟩ = 0) ∧
      (∀ (n j b s : ℕ) (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ v, ε v ≤ ε₀ →
        ∀ r ≤ M, ∀ u k m, ∀ z : profileDomain (baseTime (ε v)),
          |z.val.1 - 1| ≤ ε v ^ (1 / 8 : ℝ) →
          σ ≤ Metric.infDist z.val.2 (tsupport ((P v u).envelope k)) →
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
  let E (x : I) := {y | σ ≤ Metric.infDist y (K x)}
  have hzero (x : I) (m : ℕ) (_ : m ≤ M + 2) (y : ℝ × ℝ) (hy : y ∈ E x)
      (i : ℕ) (q : WaveLattice) :
      iteratedFDerivWithin ℝ i (fun z ↦ (F x m).representative z q)
        (profileDomain (baseTime (ε x.1))) (baseTime (ε x.1), y) = 0 :=
    (F x m).coefficient_jet_eq_zero_of_jetSeminorm_eq_zero
      ⟨(baseTime (ε x.1), y), le_rfl, mem_univ _⟩ i 0
      (hflat x.1 x.1.property x.2.2.2 x.2.2.2.property x.2.1 x.2.2.1 y
        (hσ.trans_le hy) m i 0) q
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

namespace NLW

private theorem norm_frameChart_sub_sq (p : UnitSphere) (J : ℝ) (y x : ℝ × ℝ) :
    ‖frameChart p J y - frameChart p J x‖ ^ 2 = frameChartPlanarNorm (y - x) ^ 2 +
      (projectionChartHeight J !₂[y.1, y.2] - projectionChartHeight J !₂[x.1, x.2]) ^ 2 := by
  rw [← (sphereFrame p).norm_map (frameChart p J y - frameChart p J x), map_sub, frameChart,
    LinearIsometryEquiv.apply_symm_apply, frameChart, LinearIsometryEquiv.apply_symm_apply,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, frameChart_pair_norm_sq]
  rfl

/-- The chord between points in the closed `4D` and `2D` disks is controlled
by their Euclidean projected separation. -/
theorem norm_frameChart_sub_le_four_thirds (p : UnitSphere) {J D : ℝ} (hD : 0 < D)
    (hJ : 6 * D ≤ J) {y x : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 4 * D) (hx : frameChartPlanarNorm x ≤ 2 * D) :
    ‖frameChart p J y - frameChart p J x‖ ≤ (4 / 3 : ℝ) * frameChartPlanarNorm (y - x) := by
  let Y := projectionChartHeight J !₂[y.1, y.2]
  let X := projectionChartHeight J !₂[x.1, x.2]
  let u := frameChartPlanarNorm y
  let v := frameChartPlanarNorm x
  let w := frameChartPlanarNorm (y - x)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hsY : u ^ 2 + Y ^ 2 = J ^ 2 :=
    projection_chart_sphere_identity (hy.trans (by linarith only [hD, hJ]))
  have hsX : v ^ 2 + X ^ 2 = J ^ 2 :=
    projection_chart_sphere_identity (hx.trans (by linarith only [hD, hJ]))
  have hJ2 := pow_le_pow_left₀ (show 0 ≤ 6 * D by positivity) hJ 2
  have hYu : 4 * D ≤ Y := by
    by_contra! h
    nlinarith only [hsY, hJ2, pow_le_pow_left₀ hu hy 2,
      pow_le_pow_left₀ hY h.le 2, sq_pos_of_pos hD]
  have hXv : 5 * D ≤ X := by
    by_contra! h
    nlinarith only [hsX, hJ2, pow_le_pow_left₀ hv hx 2,
      pow_le_pow_left₀ hX h.le 2, sq_pos_of_pos hD]
  have hd : |u - v| ≤ w := by
    have he : (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) - !₂[x.1, x.2] =
        !₂[(y - x).1, (y - x).2] := by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    simpa only [u, v, w, he] using
      abs_norm_sub_norm_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) !₂[x.1, x.2]
  have hdiff : |Y - X| ≤ (2 / 3 : ℝ) * w := by
    have he : (Y - X) * (Y + X) = -(u - v) * (u + v) := by
      nlinarith only [hsY, hsX]
    have he' : |Y - X| * (Y + X) = |u - v| * (u + v) := by
      simpa only [abs_mul, abs_neg, abs_of_nonneg (add_nonneg hY hX),
        abs_of_nonneg (add_nonneg hu hv)] using congrArg abs he
    have hl : 9 * D * |Y - X| ≤ w * (6 * D) := calc
      _ ≤ |Y - X| * (Y + X) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith only [hYu, hXv]) (abs_nonneg _)
      _ = _ := he'
      _ ≤ _ := mul_le_mul hd (by linarith only [hy, hx]) (add_nonneg hu hv) hw
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left h (show 0 < 9 * D by positivity)
    nlinarith only [hl, hmul]
  have hs := norm_frameChart_sub_sq p J y x
  change _ = w ^ 2 + (Y - X) ^ 2 at hs
  have habs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs] at habs
  by_contra! h
  change (4 / 3 : ℝ) * w < _ at h
  nlinarith only [hs, habs, pow_lt_pow_left₀ h (by positivity : 0 ≤ (4 / 3 : ℝ) * w)
    two_ne_zero, sq_nonneg w]

private theorem norm_frameChart_sub_le_nineteen_tenths (p : UnitSphere) {J D : ℝ} (hD : 0 < D)
    (hJ : 6 * D ≤ J) {y x : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 4 * D) (hx : frameChartPlanarNorm x ≤ 2 * D) :
    ‖frameChart p J y - frameChart p J x‖ ≤ (19 / 10 : ℝ) * ‖y - x‖ := by
  have h := norm_frameChart_sub_le_four_thirds p hD hJ hy hx
  have h₁ : |(y - x).1| ≤ ‖y - x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ : |(y - x).2| ≤ ‖y - x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  have h₁s := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂s := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁s h₂s
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hplan := frameChart_pair_norm_sq (y - x)
  by_contra! hlt
  have hls := pow_lt_pow_left₀ hlt (by positivity : 0 ≤ (19 / 10 : ℝ) * ‖y - x‖) two_ne_zero
  nlinarith only [hsq, hls, hplan, h₁s, h₂s, sq_nonneg ‖y - x‖]

private theorem continuous_packet_frameChart (p : UnitSphere) (J : ℝ) :
    Continuous (frameChart p J) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : Continuous (fun y : ℝ × ℝ =>
      !₂[y.1, y.2, Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2))]) := by
    refine L.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · change Continuous fun y : ℝ × ℝ => Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2))
      exact Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
  convert (sphereFrame p).symm.continuous.comp h using 1
  exact funext (frameChart_eq p J)

private theorem continuous_packet_planarNorm : Continuous frameChartPlanarNorm := by
  have h : Continuous fun x : ℝ × ℝ => Real.sqrt (x.1 ^ 2 + x.2 ^ 2) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  convert h using 1
  funext x
  rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- A point in the spherical packet exterior is separated by a unit physical
chord from every point in the lifted support of the actual chart envelope. -/
theorem InwardPacketData.one_le_dist_frameChart_of_packet_exterior
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) {x : ℝ × ℝ} (hx : x ∈ tsupport (P.envelope k)) :
    1 ≤ dist (J • (v : Space)) (frameChart (P.centers k) J x) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  apply closure_minimal (s := Function.support (P.envelope k)) (t := {x |
    1 ≤ dist (J • (v : Space)) (frameChart (P.centers k) J x)}) ?_
    (isClosed_le continuous_const (continuous_const.dist (continuous_packet_frameChart _ _))) hx
  intro y hy
  have hyK : y ∈ tsupport (P.envelope k) := subset_closure hy
  have hyJ : frameChartPlanarNorm y ≤ J :=
    (P.envelope_disk k hyK).le.trans (by linarith only [hD, P.chart_inside])
  let h := frameChart (P.centers k) J y
  let w : UnitSphere := ⟨J⁻¹ • h, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), norm_frameChart _ hyJ,
      inv_mul_cancel₀ hJ.ne'])⟩
  have hw : J • (w : Space) = h := by
    change J • (J⁻¹ • h) = h
    rw [smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  have hwk : dist w (P.centers k) ≤ 3 * D / J := by
    have he := dist_sphereDilation hJ w (P.centers k)
    change dist (J • (w : Space)) (J • (P.centers k : Space)) = _ at he
    rw [hw] at he
    apply (le_div_iff₀ hJ).mpr
    rw [mul_comm, ← he]
    exact (P.envelope_inside_taper k y hyK).le
  change 1 ≤ dist (J • (v : Space)) h
  by_contra! hnear
  have hvw : J * dist v w < 1 := by
    have he := dist_sphereDilation hJ v w
    change dist (J • (v : Space)) (J • (w : Space)) = _ at he
    rw [hw] at he
    rwa [← he]
  have hwfar (i : Fin P.count) (q : UnitSphere) (hq : q ∈ P.packets i) :
      (d / J) / 10 ≤ dist w q := by
    have hvq := (div_le_iff₀ hJ).mp (hfar i q hq)
    have htri := mul_le_mul_of_nonneg_left (dist_triangle v w q) hJ.le
    have hl : d / 10 ≤ J * dist w q := by
      rw [mul_comm J] at hvw htri
      rw [mul_add] at htri
      linarith only [htri, hvq, hvw]
    rw [show (d / J) / 10 = (d / 10) / J by ring]
    exact (div_le_iff₀ hJ).mpr (by rwa [mul_comm])
  apply (Function.mem_support.mp hy)
  simpa only [hw, h, frameProjection_frameChart] using (P.outside_packets w hwfar).2 k hwk

/-- The unit physical gap gives a Euclidean projected separation of three
quarters on each active chart and a max-metric separation of ten nineteenths
from the topological support. -/
theorem InwardPacketData.projected_separation_of_packet_exterior
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hd : 0 < d) (hdD : d ≤ D) (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J) :
    let y := frameProjection (P.centers k) (J • (v : Space))
    (∀ x ∈ tsupport (P.envelope k), (3 / 4 : ℝ) ≤ frameChartPlanarNorm (y - x)) ∧
      (10 / 19 : ℝ) ≤ infDist y (tsupport (P.envelope k)) := by
  let y := frameProjection (P.centers k) (J • (v : Space))
  change (∀ x ∈ tsupport (P.envelope k), (3 / 4 : ℝ) ≤ frameChartPlanarNorm (y - x)) ∧ _
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD := hd.trans_le hdD
  have hchord : dist (J • (v : Space)) (J • (P.centers k : Space)) ≤ 4 * D := by
    change dist (sphereDilation hJ v) (sphereDilation hJ (P.centers k)) ≤ 4 * D
    rw [dist_sphereDilation, mul_comm]
    exact (le_div_iff₀ hJ).mp hactive
  have hchart : frameChart (P.centers k) J y = J • (v : Space) :=
    InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper P k v hactive
  have hy : frameChartPlanarNorm y ≤ 4 * D := by
    refine (frameChart_planarNorm_le_chord (P.centers k) J y).trans ?_
    rwa [hchart, ← dist_eq_norm]
  have hgap (x : ℝ × ℝ) (hx : x ∈ tsupport (P.envelope k)) :
      1 ≤ ‖frameChart (P.centers k) J y - frameChart (P.centers k) J x‖ := by
    rw [hchart, ← dist_eq_norm]
    exact P.one_le_dist_frameChart_of_packet_exterior v hfar k hx
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := norm_frameChart_sub_le_four_thirds (P.centers k) hD P.chart_inside.le hy
      (P.envelope_disk k hx).le
    linarith only [h, hgap x hx]
  · have hK : (tsupport (P.envelope k)).Nonempty := by
      obtain ⟨q, hq⟩ := P.packets_nonempty hd hdD k
      have he := (P.envelope_on_core k q hq q (by rw [dist_self]; positivity)).2
      exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
    apply (le_infDist hK).mpr
    intro x hx
    rw [dist_eq_norm]
    have h := norm_frameChart_sub_le_nineteen_tenths (P.centers k) hD P.chart_inside.le hy
      (P.envelope_disk k hx).le
    linarith only [h, hgap x hx]

/-- The actual envelope and lifted heat target have constant germs at every
active projection of the spherical packet exterior. This is the geometric
premise in the exterior identity for the angular sign. -/
theorem InwardPacketData.eventually_envelope_eq_zero_and_correction_eq_const
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J) :
    ∀ᶠ x in 𝓝 (frameProjection (P.centers k) (J • (v : Space))),
      P.envelope k x = 0 ∧
        P.correction (J⁻¹ • frameChart (P.centers k) J x) =
          -2 * (aStar / ((Λ : ℝ) ^ 2 * N)) := by
  let f := frameChart (P.centers k) J
  let y := frameProjection (P.centers k) (J • (v : Space))
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  have hfy : f y = J • (v : Space) :=
    InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper P k v hactive
  have hchord : dist (J • (v : Space)) (J • (P.centers k : Space)) < J := by
    change dist (sphereDilation hJ v) (sphereDilation hJ (P.centers k)) < J
    rw [dist_sphereDilation, mul_comm]
    exact ((le_div_iff₀ hJ).mp hactive).trans_lt (by linarith only [P.chart_inside, hD])
  have hyDisk := frameProjection_mem_disk
    (mem_frameChartHemisphere_of_dist_lt hJ (P.centers k) (sphereDilation hJ v) hchord)
  have hloc : ∀ᶠ x in 𝓝 y, frameChartPlanarNorm x < J :=
    (isOpen_lt continuous_packet_planarNorm continuous_const).eventually_mem hyDisk
  have hf : Continuous f := continuous_packet_frameChart _ _
  have hdists : ∀ᶠ x in 𝓝 y, ∀ i q, q ∈ P.packets i →
      d / 10 < dist (f x) (J • (q : Space)) := by
    refine eventually_all.mpr fun i => (eventually_all_finset (P.packets i)).mpr fun q hq => ?_
    apply (isOpen_lt continuous_const (hf.dist continuous_const)).eventually_mem
    change d / 10 < dist (f y) (J • (q : Space))
    rw [hfy]
    change d / 10 < dist (sphereDilation hJ v) (sphereDilation hJ q)
    rw [dist_sphereDilation, mul_comm]
    have h := (div_le_iff₀ hJ).mp (hfar i q hq)
    linarith only [h]
  filter_upwards [hloc, hdists] with x hx hd
  let w : UnitSphere := ⟨J⁻¹ • f x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), norm_frameChart _ hx.le,
      inv_mul_cancel₀ hJ.ne'])⟩
  have hw : J • (w : Space) = f x := by
    change J • (J⁻¹ • f x) = f x
    rw [smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  have hwo (i : Fin P.count) (q : UnitSphere) (hq : q ∈ P.packets i) :
      (d / J) / 10 ≤ dist w q := by
    change _ ≤ dist (J⁻¹ • f x) (q : Space)
    rw [dist_inv_smul_unit_center hJ, show (d / J) / 10 = (d / 10) / J by ring]
    exact div_le_div_of_nonneg_right (hd i q hq).le hJ.le
  refine ⟨?_, (P.outside_packets w hwo).1⟩
  by_contra hn
  have hxs : x ∈ tsupport (P.envelope k) := subset_closure (Function.mem_support.mpr hn)
  have hinner := P.envelope_inside_taper k x hxs
  have hwk : dist w (P.centers k) ≤ 3 * D / J := by
    change dist (J⁻¹ • f x) (P.centers k : Space) ≤ _
    rw [dist_inv_smul_unit_center hJ]
    exact div_le_div_of_nonneg_right hinner.le hJ.le
  have hz := (P.outside_packets w hwo).2 k hwk
  rw [hw, show f x = frameChart (P.centers k) J x from rfl, frameProjection_frameChart] at hz
  exact hn hz

namespace InwardSequenceStage

/-- The physical mixed jets of the patched fast potential are rapidly small
where the active charts satisfy the projected threshold of the history
estimate. The threshold itself is independent of the phase change. -/
theorem exists_norm_sphereCorrection_sub_slow_physical_jets_le_rpow_of_projected_exterior
    {ι : Type*} {ε J D : ι → ℝ} {aStar d σ : ℝ} {N Λ M : ℕ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
    (A : IncidentLabels N Λ)
    (S : ∀ i, ℕ → InwardSequenceStage (1 - ε i ^ (1 / 8 : ℝ))
      (fun _ : Unit ↦ (P i).count))
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1) (hD : ∀ i, 1 ≤ D i)
    (hF : ∀ i r, r ≤ M → ∀ k j, j ≤ r + 2 →
      RapidProfile (1 - ε i ^ (1 / 8 : ℝ)) univ ((S i r).fast () k j).representative)
    (hfast : ∀ n j : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i r, r ≤ M →
      ∀ k m, m ≤ r + 2 → ∀ z : profileDomain (1 - ε i ^ (1 / 8 : ℝ)),
        |z.val.1 - 1| ≤ ε i ^ (1 / 8 : ℝ) →
        σ ≤ infDist z.val.2 (tsupport ((P i).envelope k)) →
        ((S i r).fast () k m).jetSeminorm n j z ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i r, r ≤ M → ∀ z ∈ inwardSphereDomain (1 - ε i ^ (1 / 8 : ℝ)),
      |z.1 - 1| ≤ ε i ^ (1 / 8 : ℝ) →
      (∀ k : Fin (P i).count, dist z.2.1 (J i • ((P i).centers k : Space)) ≤ 4 * D i →
        σ ≤ infDist (frameProjection ((P i).centers k) z.2.1) (tsupport ((P i).envelope k))) →
      ‖iteratedFDerivWithin ℝ n (fun w ↦
        (S i r).sphereCorrection (P i) A r (ε i) (inwardSphereUnitCoordinates (J i) w) -
        (S i r).sphereSlow (P i) r (ε i) (inwardSphereUnitCoordinates (J i) w))
        (inwardSphereDomain (1 - ε i ^ (1 / 8 : ℝ))) z‖ ≤ C * ε i ^ q := by
  classical
  let a i := 1 - ε i ^ (1 / 8 : ℝ)
  let I := Σ i : ι, Fin (P i).count × {rj : ℕ × ℕ // rj.1 ≤ M ∧ rj.2 ≤ rj.1 + 2}
  let F (x : I) := (S x.1 x.2.2.val.1).fast () x.2.1 x.2.2.val.2
  let E (x : I) : Set (profileDomain (a x.1)) := {z |
    |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) ∧
      σ ≤ infDist z.val.2 (tsupport ((P x.1).envelope x.2.1))}
  have hjet (l j : ℕ) (b : ℝ) :
      ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z ∈ E x, (F x).jetSeminorm l j z ≤ C * ε x.1 ^ b := by
    obtain ⟨C, hC, h⟩ := hfast l j b
    exact ⟨C, hC, fun x z hz ↦ h x.1 _ x.2.2.property.1 _ _ x.2.2.property.2 z hz.1 hz.2⟩
  choose B hB hb using fun l : ℕ ↦ exists_norm_inwardSphereFastCoefficient_jets_le_rpow
    (ε := fun x : I ↦ ε x.1) F E (fun x ↦ (P x.1).centers x.2.1) A.d
    ((Λ : ℝ) / A.P) (fun x ↦ hF _ _ x.2.2.property.1 _ _ x.2.2.property.2)
    (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) hjet l q
  obtain ⟨K, hK, hk⟩ := exists_bound_physicalCutoff n
  let C := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * K * ((M + 3 : ℝ) * B (n - l))
  have hC : 0 ≤ C := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (mul_nonneg (by positivity) (hB _))
  refine ⟨C, hC, fun i r hr z hz hwin hout ↦ ?_⟩
  let s := inwardSphereDomain (a i)
  let f := inwardSphereUnitCoordinates (J i)
  have hf : ContinuousAt f z := (contDiff_inwardSphereUnitCoordinates _).continuous.continuousAt
  have he := Real.rpow_nonneg (hε i).le q
  have hJ := zero_lt_one.trans_le (P i).radius_ge_one
  have hdist (k : Fin (P i).count) :
      dist z.2.1 (J i • ((P i).centers k : Space)) =
        J i * dist (f z).2.1 ((P i).centers k : Space) := by
    unfold f inwardSphereUnitCoordinates
    simp only [dist_eq_norm, ← norm_smul_of_nonneg hJ.le, smul_sub,
      smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  by_cases hactive : ∃ k : Fin (P i).count,
      dist (f z).2.1 ((P i).centers k : Space) ≤ 4 * D i / J i
  · obtain ⟨k, houter⟩ := hactive
    have hout' := hout k ((hdist k).trans_le
      (by simpa only [mul_comm (J i)] using (le_div_iff₀ hJ).mp houter))
    have heq := ((S i r).sphereCorrection_eventuallyEq_add_taperedFast (P i) A r
      (ε i) k (f z) houter).comp_tendsto hf
    have hgerm : (fun w ↦ (S i r).sphereCorrection (P i) A r (ε i) (f w) -
        (S i r).sphereSlow (P i) r (ε i) (f w)) =ᶠ[𝓝 z]
          (S i r).sphereTaperedFast (P i) A r (ε i) k ∘ f := by
      filter_upwards [heq] with w hw
      exact (congrArg (fun y : ℝ ↦ y - (S i r).sphereSlow (P i) r (ε i) (f w)) hw).trans
        (add_sub_cancel_left _ _)
    rw [(hgerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hgerm.eq_of_nhds n,
      sphereTaperedFast_unitCoordinates_eq (P i) (S i r) A r (ε i) k
        (zero_lt_one.trans_le (hD i))]
    let g j := inwardSphereFastCoefficient ((S i r).fast () k j) A.d ((P i).centers k)
      1 ((Λ : ℝ) / A.P / ε i) (ε i)
    let G := fun w ↦ ∑ j ∈ Finset.range (r + 3), ε i ^ (j + 2) * g j w
    have hg (j : ℕ) (hj : j ∈ Finset.range (r + 3)) : ContDiffOn ℝ ∞ (g j) s :=
      (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _
        (hF i r hr k j (Finset.mem_range_succ_iff.mp hj)) _ _ _ _ _).1
    have hG : ContDiffOn ℝ ∞ G s := ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hg j hj)
    have hu := uniqueDiffOn_inwardSphereDomain (a i)
    have hGs (l : ℕ) : ‖iteratedFDerivWithin ℝ l G s z‖ ≤ ((M + 3 : ℝ) * B l) * ε i ^ q := by
      unfold G
      rw [iteratedFDerivWithin_fun_sum_apply hu hz (fun j hj ↦
        ((contDiffOn_const.mul (hg j hj)) z hz).of_le (by simp))]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B l * ε i ^ q)
        (fun j hj ↦ ?_)).trans ?_)
      · let x : I := ⟨i, k, ⟨(r, j), hr, Finset.mem_range_succ_iff.mp hj⟩⟩
        have hgj : ‖iteratedFDerivWithin ℝ l (g j) s z‖ ≤ B l * ε i ^ q :=
          hb l x z (show a i ≤ z.1 from hz.1) ⟨hwin, hout'⟩
        change ‖iteratedFDerivWithin ℝ l ((ε i ^ (j + 2)) • g j) s z‖ ≤ _
        rw [iteratedFDerivWithin_const_smul_apply ((hg j hj z hz).of_le (by simp)) hu hz,
          norm_smul, Real.norm_of_nonneg (pow_nonneg (hε i).le _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε i).le (hε₁ i))).trans hgj
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _)
          (mul_nonneg (hB _) he)
    change ‖iteratedFDerivWithin ℝ n (fun w ↦
      physicalCutoff (zero_lt_one.trans_le (hD i)) (J i • ((P i).centers k : Space)) w * G w) s z‖ ≤ _
    refine (norm_iteratedFDerivWithin_mul_le (contDiff_physicalCutoff _ _).contDiffOn
      hG hu hz (n := n) (by simp)).trans ?_
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [mul_assoc ((n.choose l : ℝ) * K)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk (hD i) _ l
      (Finset.mem_range_succ_iff.mp hl) z hz) (Nat.cast_nonneg _))
      (hGs _) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK)
  · have heq := ((S i r).sphereCorrection_eventuallyEq_sphereSlow (P i) A r
      (ε i) (f z) (fun k ↦ lt_of_not_ge fun h ↦ hactive ⟨k, h⟩)).comp_tendsto hf
    have hgerm : (fun w ↦ (S i r).sphereCorrection (P i) A r (ε i) (f w) -
        (S i r).sphereSlow (P i) r (ε i) (f w)) =ᶠ[𝓝 z] (0 : InwardSpherePoint → ℝ) := by
      filter_upwards [heq] with w hw
      exact sub_eq_zero.mpr hw
    rw [(hgerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hgerm.eq_of_nhds n]
    simpa only [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero] using mul_nonneg hC he


local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- At every point in the spherical packet exterior, the actual patched
potential and its radial velocity have rapidly small fast mixed jets. The jets are taken after both
the axial phase substitution and the spatial translation of the torus angles. -/
theorem History.exists_uniform_sphereCorrection_packet_exterior_jets
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : 0 < d) (hdD : ∀ u, d ≤ D u) (hDge : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m)) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ u, ε u ≤ δ → ∀ r ≤ M, ∀ (v : UnitSphere) (t : ℝ) (θ : ℝ × ℝ),
        baseTime (ε u) ≤ t → |t - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist v p) →
        ‖iteratedFDerivWithin ℝ n (fun w ↦
          (S u r).sphereCorrection (P u) (incidentLabels hN hΛ) r (ε u)
              (inwardSphereUnitCoordinates (J u) w) -
            (S u r).sphereSlow (P u) r (ε u) (inwardSphereUnitCoordinates (J u) w))
          (inwardSphereDomain (baseTime (ε u))) (t, J u • (v : Space), θ)‖ ≤ C * ε u ^ q ∧
        ‖iteratedFDerivWithin ℝ n (fun w ↦
          inwardSphereVelocity (baseTime (ε u)) ((S u r).sphereCorrection (P u)
            (incidentLabels hN hΛ) r (ε u)) (inwardSphereUnitCoordinates (J u) w) -
          inwardSphereVelocity (baseTime (ε u)) ((S u r).sphereSlow (P u) r (ε u))
            (inwardSphereUnitCoordinates (J u) w))
          (inwardSphereDomain (baseTime (ε u))) (t, J u • (v : Space), θ)‖ ≤ C * ε u ^ q := by
  obtain ⟨δ, hδ, _, hrapid⟩ := History.exists_uniform_exterior_fast_jets_le_rpow_of_half_lt
    (σ := 10 / 19) (by norm_num)
    hN hΛ (fun u (_ : Unit) ↦ P u) hist hε hε₁ (fun _ ↦ hc) (fun _ ↦ hrec)
    (fun u _ ↦ hforcing u) (fun u _ ↦ hquarter u) (fun u _ ↦ hDge u) (fun u _ ↦ hJ u)
    (fun u _ ↦ H₀ u) (fun u ha ↦ by
      obtain ⟨hR, he⟩ := hinit u ha
      exact ⟨fun _ k ↦ hR k, he⟩)
    (fun u _ ↦ hD₁ u) (fun u _ ↦ by simpa only [neg_div] using hscale u) (fun n j s ↦ by
      obtain ⟨B, hB, hb⟩ := hbound n j s
      exact ⟨B, hB, fun u r hr _ k m hm z _ _ ↦ hb r hr u k m hm n le_rfl j le_rfl z⟩)
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  let I := {u : ι // ε u ≤ δ}
  let A := incidentLabels hN hΛ
  have hF (u : I) (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count) (j : ℕ) (hj : j ≤ r + 2) :
      RapidProfile (baseTime (ε u)) univ ((S u r).fast () k j).representative := by
    have ha : 0 ≤ baseTime (ε u) :=
      sub_nonneg.mpr (Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num))
    exact (((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha k hj)
  have hfast (n j : ℕ) (q : ℝ) : ∃ C ≥ (0 : ℝ), ∀ (u : I) r, r ≤ M →
      ∀ k m, m ≤ r + 2 → ∀ z : profileDomain (baseTime (ε u)),
        |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        (10 / 19 : ℝ) ≤ infDist z.val.2 (tsupport ((P u).envelope k)) →
        ((S u r).fast () k m).jetSeminorm n j z ≤ C * ε u ^ q := by
    obtain ⟨C, hC, hb⟩ := hrapid n j 0 0 q
    refine ⟨C, hC, fun u r hr k m _ z ht hz ↦ ?_⟩
    simpa only [profileSlowWeight, pow_zero, mul_one, one_mul] using
      hb u u.property r hr () k m z ht hz
  choose C hC hb using fun m : ℕ ↦
    exists_norm_sphereCorrection_sub_slow_physical_jets_le_rpow_of_projected_exterior
      (ε := fun u : I ↦ ε u) (fun u : I ↦ P u) A (fun u ↦ S u)
      (fun u ↦ hε u) (fun u ↦ hε₁ u) (fun u ↦ hDge u) hF hfast m q
  have hC' : 0 ≤ 2 * C (n + 1) := mul_nonneg (by norm_num) (hC _)
  refine ⟨C n + 2 * C (n + 1), add_nonneg (hC n) hC', fun u hu r hr v t θ ht hwin hfar ↦ ?_⟩
  let z : InwardSpherePoint := (t, J u • (v : Space), θ)
  have hz : z ∈ inwardSphereDomain (baseTime (ε u)) := ⟨ht, mem_univ _⟩
  have hout (k : Fin (P u).count) (hk : dist z.2.1 (J u • ((P u).centers k : Space)) ≤ 4 * D u) :
      (10 / 19 : ℝ) ≤ infDist (frameProjection ((P u).centers k) z.2.1)
        (tsupport ((P u).envelope k)) := by
    have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
    change dist (sphereDilation hJ₀ v) (sphereDilation hJ₀ ((P u).centers k)) ≤ 4 * D u at hk
    rw [dist_sphereDilation, mul_comm] at hk
    exact ((P u).projected_separation_of_packet_exterior hd (hdD u) v hfar k
      ((le_div_iff₀ hJ₀).mpr hk)).2
  have hpow := Real.rpow_nonneg (hε u).le q
  refine ⟨(hb n ⟨u, hu⟩ r hr z hz hwin hout).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC') hpow), ?_⟩
  have ha : 0 ≤ baseTime (ε u) :=
    sub_nonneg.mpr (Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num))
  have hs := ((hist u).bounds r hr).contDiffOn_sphereCorrection (P u) (S u r) ha (ε u)
  have hv := norm_iteratedFDerivWithin_inwardSphereVelocity_sub_physical_le (J := J u)
    hs ((S u r).contDiffOn_sphereSlow (P u) r (ε u)) hz n
  refine hv.trans ((mul_le_mul_of_nonneg_left (hb (n + 1) ⟨u, hu⟩ r hr z hz hwin hout)
    (by norm_num)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC n)) hpow


end InwardSequenceStage

/-- Apply the exterior sign identity to the actual envelope and heat target
on an active projection chart. -/
theorem InwardPacketData.norm_iteratedFDeriv_angular_gamma_packet_exterior
    {N Λ : ℕ} {aStar J D d ℓ : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J)
    (Γ : ℝ × ℝ → ℝ) (m : ℕ) :
    let x := frameProjection (P.centers k) (J • (v : Space))
    let A := aStar / ((Λ : ℝ) ^ 2 * N)
    let F := fun y ↦ P.correction (J⁻¹ • frameChart (P.centers k) J y)
    let lam := P.envelope k
    ‖iteratedFDeriv ℝ m (fun y ↦ Γ y - (A - 2 * ℓ)) x‖ =
      ‖iteratedFDeriv ℝ m (fun y ↦ -Γ y -
        (2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F y / 2 -
          (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
            fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4)) x‖ :=
  norm_iteratedFDeriv_angular_gamma_exterior hN (by exact_mod_cast hΛ)
    ((P.envelope_smooth k).differentiable (by simp))
    (P.eventually_envelope_eq_zero_and_correction_eq_const v hfar k hactive) m

/-- On the unit radial slice, the actual angular corrector is precisely the
physical reconstruction of the centered temporal inverse of its normalized
tilt coefficients. The angular argument includes the chart phase shift. -/
theorem inwardInitialCorrector_eq_inwardSphereFastCoefficient
    {a ε c ρ : ℝ} {N Λ : ℕ} (ha : a ≤ 1) (p : UnitSphere)
    (R : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (Q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (f : SlowProfile a)
    (x : Space) (θ : ℝ × ℝ)
    (hcoeff : f.representative (1, frameProjection p x) =
      torusTiltLatticeCoeff (fun α ↦
        (inwardQuadraticNormalizedTilt ε c (10 * N) Λ
          (fun w ↦ R (w.1, (w.2.2, w.2.1))) (fun w ↦ Q (w.2, w.1))
          (frameProjection p x, α) : ℂ))) :
    inwardInitialCorrector ε c N Λ R Q (θ + ρ • frameProjection p x, frameProjection p x) =
      inwardSphereFastCoefficient (fastTemporalInverse (10 * N) (f - SlowProfile.angularMean f))
        1 p 1 ρ ε (1, x, θ) := by
  let z : profileDomain a := ⟨(1, frameProjection p x), ha, mem_univ _⟩
  rw [fastTemporalInverse_sub_angularMean, inwardSphereFastCoefficient, one_smul,
    sub_self, zero_div]
  change _ = (latticeReconstruct 1
    ((fastTemporalInverse (10 * N) f).representative z.val)
    (θ + ρ • frameProjection p x) 0).re
  rw [funext ((fastTemporalInverse (10 * N) f).representative_apply z),
    reconstruct_fastTemporalInverse, layerFastInverse]
  change _ = (latticeReconstruct 1
    (latticeTemporalPrimitive (10 * N) (f.representative (1, frameProjection p x)))
      (θ + ρ • frameProjection p x) 0).re
  rw [hcoeff]
  rfl

/-- Transfer exterior coefficient estimates for the quadratic height and
the exact normalized tilt to the actual height on the unit radial slice.
The angular shift is applied to both contributions at the same physical point. -/
theorem exists_norm_iteratedFDeriv_inwardInitialHeight_sub_const_le_rpow_of_source_jets
    {ι : Type*} {a ε c : ι → ℝ} {N Λ : ℕ} (μ : ℝ) (p : ι → UnitSphere)
    (E : ∀ i, Set (profileDomain (a i)))
    (Q : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (R : ι → ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (g f b : ∀ i, SlowProfile (a i))
    (ha : ∀ i, a i ≤ 1) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hg : ∀ i, RapidProfile (a i) univ (g i).representative)
    (hb : ∀ i, SlowProfile.angularMean (b i) = b i)
    (hf : ∀ i, RapidProfile (a i) univ (f i - b i).representative)
    (hgjet : ∀ n j : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ z ∈ E i,
      (g i).jetSeminorm n j z ≤ C * ε i ^ q)
    (hfjet : ∀ n j A : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ z ∈ E i,
      (f i - b i).jetSeminorm n j z ≤ C * ε i ^ A)
    (hgtrace : ∀ i y θ, Q i (θ, y) =
      (latticeReconstruct 1 ((g i).representative (1, y)) θ 0).re)
    (hftrace : ∀ i y, (f i).representative (1, y) =
      torusTiltLatticeCoeff (fun α ↦
        (inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
          (fun w ↦ R i (w.1, (w.2.2, w.2.1))) (fun w ↦ Q i (w.2, w.1)) (y, α) : ℂ)))
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i (x : Space × (ℝ × ℝ)),
      (⟨(1, frameProjection (p i) x.1), ha i, mem_univ _⟩ : profileDomain (a i)) ∈ E i →
      ‖iteratedFDeriv ℝ n (fun w : Space × (ℝ × ℝ) ↦
        inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i)
          (w.2 + (μ / ε i) • frameProjection (p i) w.1, frameProjection (p i) w.1) -
          (1 + ε i ^ 2 * c i)) x‖ ≤ C * ε i ^ q := by
  let Z := Space × (ℝ × ℝ)
  let t i := inwardSphereDomain (a i)
  let X (i : ι) : Set Z := {x |
    (⟨(1, frameProjection (p i) x.1), ha i, mem_univ _⟩ : profileDomain (a i)) ∈ E i}
  let k i := fastTemporalInverse (10 * N) (f i - SlowProfile.angularMean (f i))
  let G i := inwardSphereFastCoefficient (g i) 1 (p i) 1 (μ / ε i) (ε i)
  let H i := inwardSphereFastCoefficient (k i) 1 (p i) 1 (μ / ε i) (ε i)
  let F i : InwardSpherePoint → ℝ := ε i ^ 2 • G i + ε i ^ 3 • H i
  let L : Z →L[ℝ] InwardSpherePoint := ContinuousLinearMap.inr ℝ ℝ Z
  let j (x : Z) : InwardSpherePoint := (1, x)
  have hj : j = fun x ↦ (1, 0) + L x := by
    funext x
    change (1, x) = ((1 : ℝ) + 0, 0 + x)
    rw [add_zero, zero_add]
  have hlin : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hm (i : ι) : MapsTo j univ (t i) := fun _ _ ↦ ⟨ha i, mem_univ _⟩
  have hpartial (m : ℕ) (_ : 0 < m) : ∃ C ≥ (0 : ℝ), ∀ (i : ι) (x : Z),
      x ∈ X i → x ∈ (univ : Set Z) → ‖iteratedFDeriv ℝ m j x‖ ≤ C := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hderiv : fderiv ℝ j = fun _ : Z ↦ L := by
      funext x
      have h := L.hasFDerivAt (x := x)
      rw [hj]
      exact (h.const_add (1, 0)).fderiv
    refine ⟨‖iteratedFDeriv ℝ l (fun _ : Z ↦ L) 0‖, norm_nonneg _, fun i x hx hu ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hderiv]
    by_cases hl : l = 0
    · subst l
      exact le_rfl
    · rw [iteratedFDeriv_const_of_ne hl]
      exact le_rfl
  have hk (i : ι) : RapidProfile (a i) univ (k i).representative := by
    have hmean : fastTemporalInverse (10 * N) (b i) = 0 := by
      rw [← fastTemporalInverse_sub_angularMean, hb, sub_self, map_zero]
    have he : k i = fastTemporalInverse (10 * N) (f i - b i) := by
      dsimp only [k]
      rw [fastTemporalInverse_sub_angularMean, map_sub, hmean, sub_zero]
    rw [he]
    apply ((hf i).temporal_primitive (10 * N)).congr
    intro z hz
    let w : profileDomain (a i) := ⟨z, hz⟩
    funext l
    change (fastTemporalInverse (10 * N) (f i - b i)).representative w.val l =
      latticeTemporalPrimitive (10 * N) ((f i - b i).representative w.val) l
    rw [SlowProfile.representative_apply, fastTemporalInverse_apply,
      funext ((f i - b i).representative_apply w)]
  have hG i : ContDiffOn ℝ ∞ (G i) (t i) :=
    (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _ (hg i) _ _ _ _ _).1
  have hH i : ContDiffOn ℝ ∞ (H i) (t i) :=
    (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _ (hk i) _ _ _ _ _).1
  have hF i : ContDiffOn ℝ ∞ (F i) (t i) :=
    ((hG i).const_smul (ε i ^ 2)).add ((hH i).const_smul (ε i ^ 3))
  have hjets (m : ℕ) (r : ℝ) : ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ X i → x ∈ (univ : Set Z) →
      ‖iteratedFDerivWithin ℝ m (F i) (t i) (j x)‖ ≤ C * ε i ^ r := by
    obtain ⟨B, hB, hBg⟩ := exists_norm_inwardSphereFastCoefficient_jets_le_rpow
      g E p 1 μ hg hε hε₁ hgjet m r
    obtain ⟨K, hK, hKf⟩ := exists_norm_inward_normal_corrector_physical_jets_le_rpow
      E f b p (10 * N) 1 μ hε hε₁ hb hf hfjet m r
    refine ⟨B + K, add_nonneg hB hK, fun i x hx hu ↦ ?_⟩
    have hz := hm i hu
    have huniq := uniqueDiffOn_inwardSphereDomain (a i)
    have hG' := (hG i (j x) hz).of_le (show (m : ℕ∞ω) ≤ ∞ by simp)
    have hH' := (hH i (j x) hz).of_le (show (m : ℕ∞ω) ≤ ∞ by simp)
    dsimp only [F]
    have hG'' : ContDiffWithinAt ℝ m (ε i ^ 2 • G i) (t i) (j x) :=
      hG'.const_smul (ε i ^ 2)
    have hH'' : ContDiffWithinAt ℝ m (ε i ^ 3 • H i) (t i) (j x) :=
      hH'.const_smul (ε i ^ 3)
    rw [iteratedFDerivWithin_add_apply hG'' hH'' huniq hz,
      iteratedFDerivWithin_const_smul_apply hG' huniq hz,
      iteratedFDerivWithin_const_smul_apply hH' huniq hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (hε i).le 2),
      Real.norm_of_nonneg (pow_nonneg (hε i).le 3), add_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε i).le (hε₁ i))).trans
        (hBg i (j x) (ha i) hx))
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε i).le (hε₁ i))).trans
        (hKf i (j x) (ha i) hx))
  obtain ⟨C, hC, h⟩ := exists_norm_exterior_comp_jets_le_rpow ε hε
    (fun _ ↦ univ) t X F (fun _ ↦ j) (fun _ ↦ uniqueDiffOn_univ)
    (fun i ↦ uniqueDiffOn_inwardSphereDomain (a i)) hm hF
    (fun _ ↦ hlin.contDiffOn) hjets (fun m hm ↦ by
      simpa only [iteratedFDerivWithin_univ] using hpartial m hm) n q
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  have heq : (fun w : Z ↦ inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i)
      (w.2 + (μ / ε i) • frameProjection (p i) w.1, frameProjection (p i) w.1) -
      (1 + ε i ^ 2 * c i)) = F i ∘ j := by
    funext w
    let y := frameProjection (p i) w.1
    let θ := w.2 + (μ / ε i) • y
    have hQ : Q i (θ, y) = G i (j w) := by
      rw [hgtrace]
      simp only [G, j, inwardSphereFastCoefficient, one_smul, sub_self, zero_div, θ, y]
    have hC := inwardInitialCorrector_eq_inwardSphereFastCoefficient
      (ha i) (p i) (R i) (Q i) (f i) w.1 w.2 (hftrace i y) (ρ := μ / ε i)
    change inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i) (θ, y) = H i (j w) at hC
    change inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i) (θ, y) -
      (1 + ε i ^ 2 * c i) = ε i ^ 2 * G i (j w) + ε i ^ 3 * H i (j w)
    rw [inwardInitialHeight, hQ, hC]
    ring
  rw [heq]
  simpa only [iteratedFDerivWithin_univ] using h i x hx (mem_univ x)

/-- The quadratic graph is locally constant on the packet exterior. Its
actual normalized tilt there is exactly the reciprocal velocity evaluated
at the constant quadratic radius, together with the constant graph height. -/
theorem InwardPacketData.eventually_inwardQuadraticNormalizedTilt_eq_reciprocal
    {aStar J D d ε c : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J)
    (R : ℝ × InwardTraceParameters → ℝ) (θ : ℝ × ℝ) :
    let Q := fun y : InwardTraceParameters ↦
      angularPotential N (incidentAmplitude N Λ (P.envelope k) y.1) y.2
    let x := frameProjection (P.centers k) (J • (v : Space))
    let B := 1 + ε ^ 2 * c
    ∀ᶠ z in 𝓝 (x, θ),
      inwardQuadraticNormalizedTilt ε c (10 * N) Λ R Q z =
        (B - 1 / R (B, z)) / ε ^ 2 := by
  intro Q x B
  let H (z : InwardTraceParameters) := 1 + ε ^ 2 * (Q z + c)
  have he := P.eventually_envelope_eq_zero_and_correction_eq_const v hfar k hactive
  have hH : H =ᶠ[𝓝 (x, θ)] fun _ ↦ B := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually he] with z hz
    simp only [H, Q, B, incidentAmplitude, hz.1, mul_zero, zero_div, angularPotential,
      zero_mul, Finset.sum_const_zero, zero_add]
  filter_upwards [eventually_eventuallyEq_nhds.mpr hH] with z hz
  have hdH := hz.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ H z = fderiv ℝ (fun _ : InwardTraceParameters ↦ B) z at hdH
  rw [fderiv_const_apply] at hdH
  change inwardTiltOnGraph ε (10 * N) Λ R H z / ε ^ 2 = _
  rw [inwardTiltOnGraph, inwardTiltAngular]
  have hzero (w : InwardTraceParameters) : fderiv ℝ H z w = 0 := by
    rw [hdH]
    rfl
  simp only [inwardTraceDirectional, hzero, graphTilt,
    hz.eq_of_nhds, planarNormSq, zero_pow two_ne_zero, add_zero, zero_div, sub_zero]

/-- The sphere-wide tapered envelope vanishes as a germ throughout the
packet exterior, including where all the tapers are inactive. The actual
spherical heat target has its constant exterior germ at the same points. -/
theorem InwardPacketData.eventually_tapered_envelope_eq_zero_and_correction_eq_const
    {aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q) :
    ∀ᶠ w : UnitSphere in 𝓝 v,
      (∑ k, radialCutoff P.taper_pos P.taper_lt ((w : Space) - (P.centers k : Space)) *
        P.envelope k (frameProjection (P.centers k) (J • (w : Space)))) = 0 ∧
      P.correction w = -2 * (aStar / ((Λ : ℝ) ^ 2 * N)) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hloc : ∀ᶠ w in 𝓝 v, ∀ i q, q ∈ P.packets i → (d / J) / 10 ≤ dist w q := by
    refine eventually_all.mpr fun i ↦ (eventually_all_finset (P.packets i)).mpr fun q hq ↦ ?_
    have hmargin : (d / J) / 10 < (d / 10 + 1) / J := by
      rw [show (d / J) / 10 = (d / 10) / J by ring]
      exact div_lt_div_of_pos_right (lt_add_one _) hJ
    exact ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).eventually_mem
      (hmargin.trans_le (hfar i q hq))).mono fun _ hw ↦ hw.le
  filter_upwards [hloc] with w hw
  refine ⟨Finset.sum_eq_zero fun k _ ↦ ?_, (P.outside_packets w hw).1⟩
  by_cases hactive : dist w (P.centers k) ≤ 4 * D / J
  · suffices hz : P.envelope k (frameProjection (P.centers k) (J • (w : Space))) = 0 by
      rw [hz, mul_zero]
    by_contra hn
    have hxs := subset_closure (Function.mem_support.mpr hn)
    have hinner := P.envelope_inside_taper k _ hxs
    rw [InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper P k w hactive] at hinner
    change dist (sphereDilation hJ w) (sphereDilation hJ (P.centers k)) < 3 * D at hinner
    rw [dist_sphereDilation, mul_comm] at hinner
    exact hn ((P.outside_packets w hw).2 k ((lt_div_iff₀ hJ).mpr hinner).le)
  · have hf : 4 * D / J ≤ ‖(w : Space) - (P.centers k : Space)‖ := by
      rw [← dist_eq_norm]
      exact (le_of_not_ge hactive)
    rw [radialCutoff_eq_zero _ _ hf, zero_mul]

end NLW

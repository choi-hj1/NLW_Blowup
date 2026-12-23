module

public import NLW.Angular.InwardEnvelopes
public import NLW.Angular.InwardSlab

import NLW.Angular.FirstHeatSolution
import NLW.Angular.FirstInwardCancellation
import NLW.Angular.EnvelopeWords
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Inward coefficients at the rounded physical scales -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The balanced envelope, correction, and nested packet geometry used by
the inward recursion at physical chart scale `D` and packet spacing `d`. -/
structure InwardPacketData (N Λ : ℕ) (aStar J D d : ℝ) where
  /-- Number of charts. -/
  count : ℕ
  count_pos : 0 < count
  centers : Fin count → UnitSphere
  packets : Fin count → Finset UnitSphere
  envelope : Fin count → ℝ × ℝ → ℝ
  correction : Space → ℝ
  geometry : AngularPacketGeometry (D / J) (d / J) centers packets
  radius_ge_one : 1 ≤ J
  taper_pos : 0 < 3 * D / J
  taper_lt : 3 * D / J < 4 * D / J
  chart_pos : 0 < 5 * D
  chart_lt : 5 * D < 6 * D
  chart_inside : 6 * D < J
  taper_inside : J * (3 * D / J) < 5 * D
  taper_separated : Pairwise (fun i j => 3 * D / J + 4 * D / J ≤ dist (centers i) (centers j))
  envelope_smooth : ∀ i, ContDiff ℝ ∞ (envelope i)
  envelope_compact : ∀ i, HasCompactSupport (envelope i)
  envelope_disk : ∀ i, tsupport (envelope i) ⊆ frameChartDisk (2 * D)
  envelope_range : ∀ i y, envelope i y ∈ Icc 0 1
  envelope_inside_taper : ∀ i y, y ∈ tsupport (envelope i) →
    dist (frameChart (centers i) J y) (J • (centers i : Space)) < 3 * D
  charts_disjoint : Pairwise (fun i j => Disjoint (frameChartSupport (centers i) J (4 * D))
    (frameChartSupport (centers j) J (4 * D)))
  correction_smooth : ContDiff ℝ ∞ correction
  cell_mean_zero : ∀ i, (∫ y : UnitSphere in angularCell centers i, correction y ∂sphereProb) = 0
  packet_count : ∀ i, (D / d) ^ 2 ≤ ((packets i).card : ℝ) ∧
    ((packets i).card : ℝ) ≤ 9 * (D / d) ^ 2
  core_mass : ∀ i,
    let K := ⋃ q ∈ packets i, ball q ((d / J) / 20)
    K ⊆ angularCell centers i ∧ (D / J) ^ 2 / 1600 ≤ sphereProb.real K ∧
      sphereProb.real (angularCell centers i) ≤ 100 * (D / J) ^ 2
  envelope_on_core : ∀ i q, q ∈ packets i → ∀ y : UnitSphere, dist y q ≤ (d / J) / 20 →
    dist y (centers i) < 3 * D / J ∧ envelope i (frameProjection (centers i) (J • (y : Space))) = 1
  packet_neighborhood : ∀ i q, q ∈ packets i → ∀ y : UnitSphere, dist y q ≤ (d / 10 + 1) / J →
    frameChartPlanarNorm (frameProjection (centers i) (J • (y : Space))) < 3 * D ∧
      frameChart (centers i) J (frameProjection (centers i) (J • (y : Space))) = J • (y : Space) ∧
      ∀ j, i ≠ j → ∀ z ∈ frameChartSupport (centers j) J (4 * D),
        11 * D < dist (J • (y : Space)) (z : Space)
  outside_packets : ∀ y : UnitSphere, (∀ i q, q ∈ packets i → (d / J) / 10 ≤ dist y q) →
    correction y = -2 * (aStar / ((Λ : ℝ) ^ 2 * N)) ∧
    ∀ i, dist y (centers i) ≤ 3 * D / J →
      envelope i (frameProjection (centers i) (J • (y : Space))) = 0
  envelope_sign : ∀ i (y : UnitSphere), dist y (centers i) ≤ 3 * D / J →
    2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) + angularEnvelopeFunctional N Λ
      (envelope i (frameProjection (centers i) (J • (y : Space)))) + correction y / 2 ≤
      -(3 * aStar / 4) / ((Λ : ℝ) ^ 2 * N)

namespace InwardPacketData

/-- Each chart contains at least one packet. -/
theorem packets_nonempty {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hd : 0 < d) (hdD : d ≤ D) (i : Fin P.count) :
    (P.packets i).Nonempty := by
  apply Finset.card_pos.mp
  exact Nat.cast_pos.mp ((sq_pos_of_pos (div_pos (hd.trans_le hdD) hd)).trans_le (P.packet_count i).1)

/-- The union of the open packet cores has strictly positive spherical mass in each cell. -/
theorem core_mass_pos {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hD : 0 < D) (i : Fin P.count) :
    0 < sphereProb.real (⋃ q ∈ P.packets i, ball q ((d / J) / 20)) :=
  (div_pos (sq_pos_of_pos (div_pos hD (zero_lt_one.trans_le P.radius_ge_one)))
    (by norm_num)).trans_le (P.core_mass i).2.1

/-- The time-one incident wave at angle zero has the prescribed strictly positive
amplitude throughout each packet core. -/
theorem incident_wave_core_amplitude_pos {N Λ : ℕ} {aStar J D d δ : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hN : 0 < N) (hΛ : 0 < Λ)
    (i : Fin P.count) (k : AngularIndex N)
    (hw : IsIncidentWave N Λ δ (P.envelope i) k (incidentWave N Λ (P.envelope i) k))
    {q : UnitSphere} (hq : q ∈ P.packets i) {y : UnitSphere} (hy : dist y q ≤ (d / J) / 20) :
    0 < incidentWave N Λ (P.envelope i) k
      (1, frameProjection (P.centers i) (J • (y : Space)), 0) := by
  rw [hw.2.2.1, Real.cos_zero, mul_one, incidentAmplitude, (P.envelope_on_core i q hq y hy).2,
    mul_one]
  exact div_pos (by norm_num) (mul_pos (pow_pos (Nat.cast_pos.mpr hΛ) 2) (Nat.cast_pos.mpr hN))

end InwardPacketData

section Coefficients

variable {N Λ : ℕ} {aStar J D d a D₁ : ℝ} {A : IncidentLabels N Λ}
variable (P : InwardPacketData N Λ aStar J D d)

local notation "ℓ" => ((aStar / 16) / ((Λ : ℝ) ^ 2 * N))
local notation "r" => (3 * D / J)

/-- The actual first background's Laplacian discrepancy, measured with physical rotation words. -/
@[expose] noncomputable def inwardTraceError (J : ℝ) (F : Space → ℝ) (H : InwardSmoothBackground a)
    (w : List (Fin 3 × Fin 3)) (t : ℝ) (y : UnitSphere) : ℝ :=
  scaledSphereWord J w (fun z => F (z : Space) -
    (J ^ 2)⁻¹ * sphereLaplacian (fun x => H.value (t, x)) z) y

/-- Exact finite residual equations for a stage on the constructed charts. The
joint label at orders two and higher has precisely the flat-to-round correction. -/
structure InwardPacketStage (p : ∀ i, InitialProfile a A (P.envelope i))
    (c : ℕ → ℝ) (M : ℕ) (Fcoeff : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) (D₁ : ℝ) : Prop where
  defect : ∀ i, InwardDefectStage (p i) ℓ (Fcoeff i)
    (fun j => (H j).chart (P.centers i) P.chart_pos P.chart_lt P.chart_inside)
    (radialPotentialCoeff a c ℓ) (M + 1)
  slow_tail_zero : ∀ j ≥ M, (H j).value = 0
  rapid_background : ∀ j < M, HasRapidTimeJets a (sphere 0 1) (fun z => ((H j).value z : ℂ))
  heat : ∀ n < M, ∃ f : ℝ → Space → ℝ,
    ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J a 1 f ∧
    (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) =
      InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ
        Fcoeff P.centers P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside (n + 2) t y) ∧
    inward_adjusted_heat_rule J D₁ P.correction n f (H n) ∧ SolvesInwardSphericalHeat J f (H n)
  round_residual : ∀ n < M, ∀ i (t : Ici a) (y : UnitSphere), dist y (P.centers i) ≤ r →
    let w := frameProjection (P.centers i) (J • (y : Space))
    let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    let v := fun q => ((H n).value (t, J⁻¹ • frameChart (P.centers i) J q) : ℂ)
    profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
      (n + 2) (Fcoeff i)
      (fun j => (H j).chart (P.centers i) P.chart_pos P.chart_lt P.chart_inside)
      (radialPotentialCoeff a c ℓ) z 0 =
      2 * ((1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w)))
  filtered_trace : ∀ L : ℕ, 0 < M → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
    ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
      ∀ y : UnitSphere,
        (J ^ 2)⁻¹ * sphereLaplacian (fun z => (H 0).value (a, z)) y =
          P.correction y - zonalIntegral
            (zonalSum L (fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
            (fun z => P.correction z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) y

end Coefficients

private theorem inward_oscillatory_heat_source_two {N Λ : ℕ} {a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (z : profileDomain a) :
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2 z =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2) z 0 / 4 := by
  let D := inwardProfileOperators a A.P A.d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j => zeroMode (H j) (hH j)
  let R := profileVelocity D F H₀ Gb
  let Rb := profileVelocity D 0 H₀ Gb
  have hR₀ : truncateProfile 2 R 0 = 0 := by simp [truncateProfile, R, profileVelocity]
  have hRb₀ : truncateProfile 2 Rb 0 = 0 := by simp [truncateProfile, Rb, profileVelocity]
  have hR₁ : truncateProfile 2 R 1 = p.qIn := by
    rw [show truncateProfile 2 R 1 = R 1 by simp [truncateProfile],
      show R 1 = 2 * D.fast (F 0) from profileVelocity_one D F H₀ Gb, hF]
    exact p.two_mul_fastAxialDerivation_F0
  have hRb₁ : truncateProfile 2 Rb 1 = 0 := by
    rw [show truncateProfile 2 Rb 1 = Rb 1 by simp [truncateProfile],
      show Rb 1 = 2 * D.fast ((0 : ℕ → SlowProfile a) 0) from profileVelocity_one D 0 H₀ Gb]
    simp
  change inwardJointHeatSource 2 R Rb z = _
  rw [inwardJointHeatSource, logCoeff_two _ _ hR₀, logCoeff_two _ _ hRb₀, hR₁, hRb₁]
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_pow]
  rw [← Algebra.smul_def, Derivation.map_smul]
  let u := kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
  change SlowProfile.eval z ((1 / 2 : ℚ) • u) 0 / 2 = SlowProfile.eval z u 0 / 4
  rw [map_smul, RapidSeries.rat_smul_apply]
  push_cast
  ring

private theorem first_source_eq_of_incident_mean_deriv
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (P : InitialProfile a labels lam) (y : ℝ × ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    (heq : ∀ s > a, G s = (1 / 4) * deriv (fun t ↦ t ^ 2 *
      angularMean (fun θ ↦ NLW.qIn N Λ lam t y θ 0 ^ 2)) s)
    (t : ℝ) (ht : a ≤ t) :
    (G t : ℂ) = kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
      ⟨(t, y), ht, mem_univ _⟩ 0 / 4 := by
  let v := kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
  let V (s : ℝ) := v.representative (s, y) 0 / 4
  have hV : ContinuousOn V (Ici a) := by
    apply ContinuousOn.div_const
    exact (v.locallyRapid_representative.contDiffOn 0).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) (profileDomain a) from
        fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hzero (s : ℝ) (hs : s ∈ Ioi a) : (G s : ℂ) - V s = 0 := by
    let z : profileDomain a := ⟨(s, y), hs.le, mem_univ _⟩
    have hmem : Ici a ∈ nhds s := Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
    change (G s : ℂ) - v.representative z 0 / 4 = 0
    rw [v.representative_apply z, P.kappaDerivation_incident_square_apply_zero z 0,
      derivWithin_of_mem_nhds hmem, heq s hs]
    push_cast
    ring
  have hc : ContinuousWithinAt (fun s ↦ (G s : ℂ) - V s) (Ioi a) t :=
    (((Complex.ofRealCLM.continuous.comp hG).continuousOn.sub hV) t ht).mono Ioi_subset_Ici_self
  have hclosure : t ∈ closure (Ioi a) := by rwa [closure_Ioi]
  have hh : (G t : ℂ) - V t = 0 := hc.eq_const_of_mem_closure hclosure hzero
  change (G t : ℂ) - V t = 0 at hh
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  change (G t : ℂ) = v z 0 / 4
  rw [← v.representative_apply z]
  exact sub_eq_zero.mp hh

private theorem inward_slow_heat_source_two {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (t : ℝ) (y : Y) :
    inwardSlowHeatSource a c ℓ H 2 t y = 0 := by
  have htr (u : ℝ) :
      truncateProfile 2 (fun j => inwardScalarSlowVelocity a c ℓ H j u y) =
        truncateProfile 2 (fun j => (radialProfileVelocity c ℓ u j : ℂ)) := by
    funext j
    by_cases hj : j < 2
    · simp [truncateProfile, inwardScalarSlowVelocity, hj, Nat.not_le_of_gt hj]
    · simp [truncateProfile, hj]
  simp only [inwardSlowHeatSource, htr, sub_self]
  change derivWithin (Function.const ℝ (0 : ℂ)) (Ici a) t / 2 = 0
  simp only [derivWithin_const, Pi.zero_apply, zero_div]

private theorem first_heat_source_eq_taper_mul {N Λ : ℕ} {J D : ℝ}
    (lam : ℝ × ℝ → ℝ) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D) (t : ℝ) (y : UnitSphere) :
    firstHeatSource N Λ lam q hJ hD t y =
      inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y *
        projectedIncidentSource N Λ lam q J t y := by
  rw [firstHeatSource, chartTaperedSource, inwardPacketTaper]

private theorem projected_source_eq_square_coeff {N Λ : ℕ} {J a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere)
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (projectedIncidentSource N Λ lam q J t y : ℂ) =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ 0 / 4 := by
  let g : ℝ → Space → ℝ := projectedIncidentSource N Λ lam q J
  let w := frameProjection q (J • (y : Space))
  let line (s : ℝ) : ℝ × Space := (s, y)
  have hline : Continuous line := continuous_id.prodMk continuous_const
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    contDiff_projectedIncidentSource (N := N) (Λ := Λ) hlam q J
  have hG : Continuous (Function.uncurry g ∘ line) := hg.continuous.comp hline
  have htime (s : ℝ) (ht : a < s) : g s y = incidentHeatSource N Λ lam s w 0 :=
    (hs s ht w).symm
  change (g (t : ℝ) (y : Space) : ℂ) = _
  exact first_source_eq_of_incident_mean_deriv (G := fun s : ℝ => g s (y : Space))
    p w hG htime (t : ℝ) t.property

private theorem chart_source_two_eq_first {N Λ : ℕ} {J D a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y : ℂ) *
      inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ =
      (firstHeatSource N Λ lam q hJ hD t y : ℂ) := by
  let z : profileDomain a := ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩
  have hsquare := inward_oscillatory_heat_source_two (ℓ := ℓ) p c F hF H hH z
  have hid := projected_source_eq_square_coeff (J := J) p hlam q hs t y
  rw [hsquare, ← hid, first_heat_source_eq_taper_mul, Complex.ofReal_mul]

private theorem packet_source_two_eq_global_first {N Λ : ℕ} {aStar J D d a ℓ : ℝ}
    {A : IncidentLabels N Λ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D)
    (p : ∀ i, InitialProfile a A (P.envelope i))
    (c : ℕ → ℝ) (F : Fin P.count → ℕ → SlowProfile a) (H : ℕ → InwardSmoothBackground a)
    (hF : ∀ i, F i 0 = (p i).F0)
    (hs : ∀ i (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ (P.envelope i) s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ (P.envelope i))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ F P.centers
      P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside 2 t y =
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD t y : ℂ) := by
  let V := fun j w => ((H j).value w : ℂ)
  let K := fun k j => inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt (V j)
  have hK (k : Fin P.count) (j : ℕ) : ContDiffOn ℝ ∞ (K k j) (profileDomain a) :=
    contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
  let B := fun i => firstHeatSource N Λ (P.envelope i) (P.centers i) P.radius_ge_one hD t (y : Space)
  let T := fun i => (inwardPacketTaper (P.centers i) P.taper_pos P.taper_lt y : ℂ) *
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ (F i) (K i) (hK i) 2
      ⟨(t, frameProjection (P.centers i) (J • (y : Space))), t.property, mem_univ _⟩
  change inwardSlowHeatSource a c ℓ (fun j (w : ℝ × UnitSphere) => V j (w.1, w.2)) 2 t y +
      ∑ i, T i = ((∑ i, B i : ℝ) : ℂ)
  rw [inward_slow_heat_source_two, zero_add, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact chart_source_two_eq_first (p i) (P.envelope_smooth i) (P.centers i) P.radius_ge_one
    hD c (F i) (hF i) (K i) (hK i) (hs i) t y

/-- The rounding, balanced geometry, damped incident waves and exact finite recursion
are simultaneously realized for every sufficiently small positive epsilon. The chart
data and incident profiles are fixed before choosing the truncation order.
The first background satisfies the uniform Laplacian trace estimate at both endpoints. -/
theorem exists_inward_realization {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    {d : ℝ} (hd : 1 ≤ d) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (B C Ctrace : ℕ → ℝ), 0 < aStar ∧ aStar ≤ 1 ∧
      (∀ m, 0 ≤ B m ∧ 0 ≤ C m ∧ 0 ≤ Ctrace m) ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        let scale := (Λ : ℝ) ^ 2 * (N : ℝ)
        let ℓ := (aStar / 16) / scale
        let L := ε ^ 2 * ℓ
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        ε ≤ 1 ∧ d ≤ D ∧ 1 ≤ D₁ ∧ 120 * D ≤ D₁ ∧
        0 < ℓ ∧ 2 * ℓ < aStar / scale ∧
        ∃ exponent : ℕ, Odd exponent ∧ 5 < exponent ∧
          |(exponent : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
          let α : ℝ := 2 / ((exponent : ℝ) - 1)
          let J := nullSphereRadius (α * L)
          0 < α ∧ |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 ∧ D₁ ≤ J ∧
          ∃ P : InwardPacketData N Λ aStar J D d,
            (∀ i m y, ‖iteratedFDeriv ℝ m (P.envelope i) y‖ ≤ C m * (d⁻¹) ^ m) ∧
            (∀ m x, ‖iteratedFDeriv ℝ m (fun y => scale * P.correction y) x‖ ≤
              B m * ((d / J)⁻¹) ^ m) ∧
            (∀ i k, IsIncidentWave N Λ (ε ^ (1 / 8 : ℝ)) (P.envelope i) k
              (incidentWave N Λ (P.envelope i) k)) ∧
            ∃ c : ℕ → ℝ, 0 ≤ a ∧ a < 1 ∧ c 0 = 1 ∧ c 1 = 2 ∧
              (∀ j : ℕ, 0 < j →
                (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
              ∃ p : ∀ i, InitialProfile a A (P.envelope i),
                ∀ M : ℕ, ∃ Fcoeff H, InwardPacketStage P p c M Fcoeff H D₁ ∧
                  (0 < M → ∀ m (w : List (Fin 3 × Fin 3)), w.length ≤ m → ∀ y : UnitSphere,
                    |inwardTraceError J P.correction (H 0) w a y| ≤ Ctrace m * ε ^ (1 / 256 : ℝ) ∧
                    |inwardTraceError J P.correction (H 0) w 1 y| ≤ Ctrace m * ε ^ (1 / 256 : ℝ)) := by
  intro hN₀ A
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛr : (4 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  obtain ⟨aStar, B, C, haStar, haStar₁, hBC, henv⟩ := exists_inward_envelopes
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have hscale : 0 < (Λ : ℝ) ^ 2 * (N : ℝ) :=
    mul_pos (pow_pos ((by norm_num : (0 : ℝ) < 4).trans_le hΛr) 2) (Nat.cast_pos.mpr hN₀)
  have hℓ : 0 < ℓ := div_pos (div_pos haStar (by norm_num)) hscale
  obtain ⟨εs, hεs, hslab⟩ := exists_inward_coefficients_at_kappa0 hN hΛ
  obtain ⟨δ, hδ, hwave⟩ := exists_incident_wave_family hΛr hN
  obtain ⟨δf, hδf, _, hfirst⟩ := exists_incident_heat_source_common_slab hN hΛ
  choose W hW hword using fun m => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B m
  obtain ⟨T, hT, hsourceBound⟩ :=
    exists_globalFirstHeatSource_derivative_bounds hN₁ (zero_lt_four.trans_le hΛ) C (fun m => (hBC m).2)
  obtain ⟨K, hK, htraceBound⟩ := exists_inward_adjusted_heat_rule_trace_bound
  let δmin := min δ δf
  have hδmin : 0 < δmin := lt_min hδ hδf
  let Ctrace : ℕ → ℝ := fun m => K * (W (m + 2) + T (m + 4) 0 2)
  have hCtrace (m : ℕ) : 0 ≤ Ctrace m :=
    mul_nonneg hK.le (add_nonneg (hW _) (hT _ _ _))
  have hscale₁ : 1 ≤ (Λ : ℝ) ^ 2 * (N : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr))
      (Nat.one_le_cast.mpr hN₁)
  have hround := eventually_exists_odd_inward_envelope_scales hℓ hd
  obtain ⟨εr, hεr, hround_interval⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hround
  refine ⟨aStar, B, C, Ctrace, haStar, haStar₁, fun m => ⟨(hBC m).1, (hBC m).2, hCtrace m⟩,
    min εr (min εs (δmin ^ (8 : ℕ))), lt_min hεr (lt_min hεs (pow_pos hδmin 8)), ?_⟩
  intro ε hε scale ℓ' L D D₁ a
  have hr := hround_interval ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, hε₁, _, hdD, hD₁, hDD₁, exponent, hodd, hfive, hnear, hα, hrecip, hD₁J⟩ := hr
  let α : ℝ := 2 / ((exponent : ℝ) - 1)
  let J := nullSphereRadius (α * L)
  have hDJ : 120 * D ≤ J := hDD₁.trans hD₁J
  obtain ⟨hℓ', hℓA, hJ, hr, hrR, hDpos, hDC, hCJ, hrB, k, hk, centers, packets,
    lam, F, hgeom, hsep, hlam, hdisj, hF, hmean, hcount, hmass, hcore, hneighborhood,
    hfar, hsign, hjet, hFjet⟩ := henv hN₁ hΛr hd hdD hDJ
  let P : InwardPacketData N Λ aStar J D d :=
    ⟨k, hk, centers, packets, lam, F, hgeom, hJ, hr, hrR, hDpos, hDC, hCJ, hrB, hsep,
      fun i => (hlam i).1, fun i => (hlam i).2.1, fun i => (hlam i).2.2.1,
      fun i => (hlam i).2.2.2.1, fun i => (hlam i).2.2.2.2, hdisj, hF, hmean, hcount,
      hmass, hcore, hneighborhood, hfar, hsign⟩
  have hεδ : ε < δmin ^ (8 : ℕ) :=
    hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hroot : (δmin ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = δmin := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.pow_rpow_inv_natCast hδmin.le (show (8 : ℕ) ≠ 0 by decide)
  have hδ' := Real.rpow_lt_rpow hε.1.le hεδ (by norm_num : (0 : ℝ) < 1 / 8)
  rw [hroot] at hδ'
  have hδwave := hδ'.le.trans (min_le_left δ δf)
  have hδfirst := hδ'.le.trans (min_le_right δ δf)
  refine ⟨hε₁, hdD, hD₁, hDD₁, hℓ', hℓA, exponent, hodd, hfive, hnear, hα, hrecip,
    hD₁J, P, hjet, hFjet, ?_, ?_⟩
  · intro i j
    obtain ⟨hsmooth, heq, hinit, hperiod, hdamp⟩ :=
      hwave (P.envelope i) (P.envelope_smooth i) (P.envelope_range i) j
    have hsub : {x : ℝ × (ℝ × ℝ) × ℝ | 1 - ε ^ (1 / 8 : ℝ) ≤ x.1} ⊆
        {x | 1 - δ ≤ x.1} := fun _ hx => (sub_le_sub_left hδwave 1).trans hx
    exact ⟨hsmooth.mono hsub, fun x hx => heq x (hsub hx), hinit,
      fun t ht => hperiod t ((sub_le_sub_left hδwave 1).trans ht), hdamp⟩
  · have hεs' : ε ∈ Ioo (0 : ℝ) εs :=
      ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    obtain ⟨c, ha₀, ha₁, hc₀, hc₁, hc, p, hstage⟩ :=
      hslab ε hεs' hJ hD₁ ℓ' P.centers P.envelope P.envelope_smooth P.envelope_compact
        P.envelope_range P.correction P.correction_smooth P.taper_pos P.taper_lt
        P.chart_pos P.chart_lt P.chart_inside P.taper_inside P.taper_separated
    refine ⟨c, ha₀, ha₁, hc₀, hc₁, hc, p, fun M => ?_⟩
    obtain ⟨Fcoeff, H, hdef, htail, hrapid, hheat, hres, htrace⟩ := hstage M
    refine ⟨Fcoeff, H, ⟨hdef, htail, hrapid, hheat, hres, htrace⟩, ?_⟩
    intro hM m w hw y
    have hD : 1 ≤ D := hd.trans hdD
    let g := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
    have hjet' (i : Fin P.count) (j : ℕ) (x : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ j (P.envelope i) x‖ ≤ C j :=
      (hjet i j x).trans (mul_le_of_le_one_right (hBC j).2
        (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
    have hdiag (i : Fin P.count) (s : ℝ) (hs : a < s) (x : ℝ × ℝ) :
        incidentHeatSource N Λ (P.envelope i) s x 0 =
          slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ (P.envelope i))
            (incidentVelocity N Λ) (angularDamping N Λ) s x :=
      ((hfirst (P.envelope i) (P.envelope_smooth i) (P.envelope_range i)).1 (s, x) 0
        ((sub_le_sub_left hδfirst 1).trans hs.le)).1
    obtain ⟨f, hf, hdec, hmatch, hrule, _⟩ := hheat 0 hM
    have heq (t : ℝ) (ht : a ≤ t) : (fun z : UnitSphere => f t (z : Space)) =
        (fun z : UnitSphere => g t (z : Space)) := by
      funext z
      apply Complex.ofReal_injective
      exact (hmatch ⟨t, ht⟩ z).trans
        (packet_source_two_eq_global_first P hD p c Fcoeff H (fun i => (hdef i).leading)
          hdiag ⟨t, ht⟩ z)
    let bound := W (m + 2) + T (m + 4) 0 2
    have hbound : 0 ≤ bound := add_nonneg (hW _) (hT _ _ _)
    have htarget (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2) (z : UnitSphere) :
        |scaledSphereWord J v (fun x => P.correction (x : Space)) z| ≤ bound :=
      (hword (m + 2) P.radius_ge_one hd hscale₁ P.correction_smooth
        (fun j _ x => hFjet j x) v (hv.trans (Nat.add_le_add_right hw 2)) z).trans
          (le_add_of_nonneg_right (hT _ _ _))
    have hsource (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 4)
        (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
        |scaledSphereWord J v (fun x => f t (x : Space)) z| ≤ bound * ((1 + t) ^ 2)⁻¹ := by
      rw [heq t ht]
      have hg' := hsourceBound P.geometry P.radius_ge_one hD P.envelope_smooth hjet' a ha₀ t ht
        (m + 4) 0 2 0 le_rfl v (hv.trans (Nat.add_le_add_right hw 4)) z
      rw [iteratedDerivWithin_zero] at hg'
      exact hg'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hW _))
        (inv_nonneg.mpr (sq_nonneg _)))
    exact htraceBound (ε := ε) hε.1 hε₁ hDD₁ hD₁J P.count_pos P.geometry hf
      P.correction_smooth hdec P.cell_mean_zero hrule w hbound htarget hsource y

end NLW

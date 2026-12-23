module

public import NLW.Acoustic.OuterPhaseExpandPacket
public import NLW.Acoustic.OuterPhaseTerm
public import NLW.Acoustic.SeedTaperCoreResidual
public import NLW.Acoustic.VanishCloseRayGeomPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tapered inward potential near a point

Section 3.4, (3.31) and the proof of Theorem 2 (Section 6.4). On the orbit of the clock `a Ω / ε +
θ` and near a point with `κ > 1 - ε^(1/8)`, the inward potential with its radial taper is the radial
potential, plus `ε²` times the sum of the incident waves with their cutoffs if the point lies in the
ball of radius `4 D`, `D = d₁`, about a chart center, plus the slow coefficients and the fast
coefficients of higher order.
-/

public section

noncomputable section

open Filter Set Metric
open scoped BigOperators ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The two ways of writing the rates of the clock. -/
theorem seedTaperRates_eq_angularTime (N : ℕ) : seedTaperRates N = angularTime N := by
  unfold seedTaperRates angularTime
  push_cast
  rfl

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The spatial cutoff of the chart `k` as a function of the position `J y`. -/
@[expose] def outerPhaseExpandCut (u : H.Index) (k : Fin (H.packet u).count) (Y : Space) : ℝ :=
  radialCutoff (H.packet u).taper_pos (H.packet u).taper_lt
    (u.radius⁻¹ • Y - ((H.packet u).centers k : Space))

/-- The slow coefficients with the radial taper. -/
@[expose] def outerPhaseExpandSlowPart (u : H.Index) (q : Profile) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), inwardRadialCutoff (q.2.1 / radialCut u.eps) *
    (u.eps ^ (j + 2) * sphereJointNormalExtension
      (fun t (y : UnitSphere) ↦ ((H.stage u r).slow () j).value (t, y)) q.2)

/-- The point of the independent variables `κ`, `(κ - 1) / ε`, `y`, `Θ` in the chart `k`. -/
@[expose] def outerPhaseExpandPoint (u : H.Index) (k : Fin (H.packet u).count) (θ : Angles)
    (q : Profile) : (ℝ × ℝ) × InwardTraceParameters :=
  let y := frameProjection ((H.packet u).centers k) (u.radius • q.2.2)
  ((q.2.1, (q.2.1 - 1) / u.eps),
    (y, q.1 • (u.eps⁻¹ • seedTaperRates N) + θ + ((Λ : ℝ) / (10 * N) / u.eps) • y))

/-- The fast coefficients of the orders `1, …, r + 2` in the chart `k`, with both cutoffs. -/
@[expose] def outerPhaseExpandFastPart (u : H.Index) (k : Fin (H.packet u).count) (θ : Angles)
    (q : Profile) : ℝ :=
  ∑ j ∈ Finset.range (r + 2), u.eps ^ (j + 3) * (inwardRadialCutoff (q.2.1 / radialCut u.eps) *
    H.outerPhaseExpandCut u k (u.radius • q.2.2) *
      fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k (j + 1)
        (H.outerPhaseExpandPoint u k θ q))

private theorem slowPart_eq (u : H.Index) (q : Profile) (θ : Angles) :
    H.outerPhaseExpandSlowPart u q = inwardRadialCutoff (q.2.1 / radialCut u.eps) *
      (H.stage u r).physicalSlow (H.packet u) r u.eps (q.2.1, u.radius • q.2.2, θ) := by
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  rw [outerPhaseExpandSlowPart, physicalSlow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = _ * (_ * sphereJointNormalExtension _ (q.2.1, u.radius⁻¹ • u.radius • q.2.2))
  rw [smul_smul, inv_mul_cancel₀ hJ, one_smul]

private theorem tapered_eq (u : H.Index) (q : Profile) (θ : Angles) :
    H.tapered u (θ, q.2) = H.radialPotential u q.2.1 + H.outerPhaseExpandSlowPart u q +
      inwardRadialCutoff (q.2.1 / radialCut u.eps) *
        ((H.stage u r).sphereCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps (q.2.1, q.2.2, θ) -
          (H.stage u r).sphereSlow (H.packet u) r u.eps (q.2.1, q.2.2, θ)) := by
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  have h₁ : inwardGraphUnitCoordinates u.radius (q.2.1, u.radius • q.2.2, θ) = (q.2.1, q.2.2, θ) := by
    change (q.2.1, u.radius⁻¹ • u.radius • q.2.2, θ) = _
    rw [smul_smul, inv_mul_cancel₀ hJ, one_smul]
  rw [H.slowPart_eq u q θ]
  change _ + _ * (_ + ((H.stage u r).sphereCorrection _ _ r u.eps
    (inwardGraphUnitCoordinates u.radius (q.2.1, u.radius • q.2.2, θ)) -
      (H.stage u r).sphereSlow _ r u.eps
        (inwardGraphUnitCoordinates u.radius (q.2.1, u.radius • q.2.2, θ)))) = _
  rw [h₁]
  ring

private theorem continuous_clock (u : H.Index) (θ : Angles) : Continuous fun q : Profile ↦
    ((q.2.1, q.2.2, q.1 • (u.eps⁻¹ • seedTaperRates N) + θ) : InwardSpherePoint) := by
  fun_prop

/-- Near a point which is at distance more than `4 D / J` from all chart centers only the radial
potential and the slow coefficients remain. -/
theorem tapered_slice_eventuallyEq_slow (u : H.Index) (θ : Angles) {κ : ℝ} {n : UnitSphere}
    (hn : ∀ k, 4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers k : Space)) :
    rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) =ᶠ[𝓝 (0, κ, (n : Space))]
      fun q ↦ H.radialPotential u q.2.1 + H.outerPhaseExpandSlowPart u q := by
  have h₁ := (H.stage u r).sphereCorrection_eventuallyEq_sphereSlow (H.packet u)
    (incidentLabels hN hΛ) r u.eps
      (κ, (n : Space), (0 : ℝ) • (u.eps⁻¹ • seedTaperRates N) + θ) hn
  filter_upwards [(H.continuous_clock u θ).continuousAt.eventually h₁] with q hq
  change H.tapered u (q.1 • (u.eps⁻¹ • seedTaperRates N) + θ, q.2) = _
  rw [H.tapered_eq u q, hq, sub_self, mul_zero, add_zero]

/-- (3.31) near a point of the ball of radius `4 D / J` about the chart center `k`, for `κ > 1 -
ε^(1/8)`. -/
theorem tapered_slice_eventuallyEq (hN' : 56033280 ≤ N) (u : H.Index) (θ : Angles) {κ : ℝ}
    (hκ : u.start < κ) {n : UnitSphere} (k : Fin (H.packet u).count)
    (hn : dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius) :
    rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) =ᶠ[𝓝 (0, κ, (n : Space))]
      fun q ↦ H.radialPotential u q.2.1 + ∑ i : AngularIndex N, u.eps ^ 2 *
        outerPhaseProfile (outerPhaseExpandTerm u.radius (outerPhaseExpandPacket N Λ
          ((H.packet u).envelope k) (radialCut u.eps) (H.outerPhaseExpandCut u k)
            ((H.packet u).centers k) i))
          (fun q ↦ outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers k) i q +
            outerPhaseExpandConstant N Λ u.eps θ i) q +
        (H.outerPhaseExpandSlowPart u q + H.outerPhaseExpandFastPart u k θ q) := by
  have hN₁ : 1 ≤ N := hN
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  have h₁ := (H.stage u r).sphereCorrection_eventuallyEq_add_taperedFast (H.packet u)
    (incidentLabels hN hΛ) r u.eps k
      (κ, (n : Space), (0 : ℝ) • (u.eps⁻¹ • seedTaperRates N) + θ) hn
  have h₂ : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), u.start < q.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hκ)
  filter_upwards [(H.continuous_clock u θ).continuousAt.eventually h₁, h₂] with q hq hqκ
  change H.tapered u (q.1 • (u.eps⁻¹ • seedTaperRates N) + θ, q.2) = _
  rw [H.tapered_eq u q, hq, add_sub_cancel_left]
  set χ₀ := inwardRadialCutoff (q.2.1 / radialCut u.eps) with hχ₀
  set y := frameProjection ((H.packet u).centers k) (u.radius • q.2.2) with hy
  set Θ := q.1 • (u.eps⁻¹ • seedTaperRates N) + θ + ((Λ : ℝ) / (10 * N) / u.eps) • y with hΘ
  let T (j : ℕ) : ℝ := fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k j
    (H.outerPhaseExpandPoint u k θ q)
  have hP : ((incidentLabels hN hΛ).P : ℝ) = 10 * (N : ℝ) := by
    rw [(incidentLabels hN hΛ).P_eq]
    push_cast
    ring
  have hcut : H.outerPhaseExpandCut u k (u.radius • q.2.2) =
      radialCutoff (H.packet u).taper_pos (H.packet u).taper_lt
        (q.2.2 - ((H.packet u).centers k : Space)) := by
    rw [outerPhaseExpandCut, smul_smul, inv_mul_cancel₀ hJ, one_smul]
  set χ₁ := H.outerPhaseExpandCut u k (u.radius • q.2.2) with hχ₁
  have hfast : (H.stage u r).sphereTaperedFast (H.packet u) (incidentLabels hN hΛ) r u.eps k
      (q.2.1, q.2.2, q.1 • (u.eps⁻¹ • seedTaperRates N) + θ) =
        χ₁ * ∑ j ∈ Finset.range (r + 3), u.eps ^ (j + 2) * T j := by
    rw [sphereTaperedFast, ← hcut]
    refine congrArg (χ₁ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hP]
    rfl
  -- The coefficient of order zero is the sum of the waves.
  have hlead : T 0 = ∑ i : AngularIndex N, outerPhaseExpandPotential N Λ ((H.packet u).envelope k) i
      (q.2.1, y, outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers k) i q +
        outerPhaseExpandConstant N Λ u.eps θ i) := by
    have h₃ : (H.stage u r).fast () k 0 = (H.profile u k).F0 :=
      ((H.history u).bounds r le_rfl).leading () k
    have h₄ := re_reconstruct_leading (H.quarter u k) hN' hN hΛ ((H.packet u).envelope_smooth k)
      ((H.packet u).envelope_range k) (H.profile u k) hqκ.le y Θ ((q.2.1 - 1) / u.eps)
    change (latticeReconstruct (incidentLabels hN hΛ).d (((H.stage u r).fast () k 0).representative
      (q.2.1, y)) Θ ((q.2.1 - 1) / u.eps)).re = _
    rw [h₃, h₄]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [outerPhaseExpandLinear_add_constant hN₁, ← seedTaperRates_eq_angularTime]
  have hwaves : ∑ i : AngularIndex N, u.eps ^ 2 *
      outerPhaseProfile (outerPhaseExpandTerm u.radius (outerPhaseExpandPacket N Λ
        ((H.packet u).envelope k) (radialCut u.eps) (H.outerPhaseExpandCut u k)
          ((H.packet u).centers k) i))
        (fun q ↦ outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers k) i q +
          outerPhaseExpandConstant N Λ u.eps θ i) q = u.eps ^ 2 * (χ₀ * χ₁ * T 0) := by
    rw [hlead, Finset.mul_sum, Finset.mul_sum]
    rfl
  have hhigh : H.outerPhaseExpandFastPart u k θ q =
      ∑ j ∈ Finset.range (r + 2), u.eps ^ (j + 3) * (χ₀ * χ₁ * T (j + 1)) := rfl
  rw [hwaves, hhigh, hfast, Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (r + 2), χ₀ * (χ₁ * (u.eps ^ (j + 1 + 2) * T (j + 1))) =
      ∑ j ∈ Finset.range (r + 2), u.eps ^ (j + 3) * (χ₀ * χ₁ * T (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

end SeedTaperHistory

end NLW

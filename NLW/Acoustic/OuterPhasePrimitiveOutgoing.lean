module

public import NLW.Acoustic.OuterPhasePrimitiveInward
public import NLW.Acoustic.OuterPhaseExpandOutgoingTerm
import all NLW.Acoustic.OuterPhasePrimitiveInward
import NLW.Acoustic.OuterPhasePrimitiveCut
import NLW.Angular.OutgoingIncident
import NLW.Angular.OutgoingRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing waves of a history as a family

Section 4.1, (4.5) and Theorem 2(P5). The outgoing waves of all packet charts, with the spatial
cutoffs of the charts, form one finite family with the index set of the inward waves. The
frequencies in `κ` are `-λᵢ(κ) / ε`. At `κ = 1` the phases, the frequencies and the derivatives of
the profiles in the phase agree with those of the inward waves, whose radial frequency is `λᵢ(1)`,
and `qᵢ^in = qᵢ^out`, so that the two primitives agree there for a radial cutoff `K ≥ 4` (by
`outerPhasePrimitiveSum_eq_at_one` in `OuterPhasePrimitiveMain`). -/

public section

noncomputable section

open Filter Function Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The profile of an outgoing wave, the primitive with the spatial cutoff of its chart. -/
@[expose] def outerPhaseOutgoingProfile (u : H.Index) (x : H.OuterPhaseInwardIndex u)
    (z : ℝ × Space × ℝ) : ℝ :=
  H.outerPhaseExpandCut u x.1 z.2.1 *
    outerPhaseExpandOut N Λ ((H.packet u).envelope x.1) ((H.packet u).centers x.1) x.2 z

/-- The phase of an outgoing wave as a function of the time angles, of `κ` and of the direction. -/
@[expose] def outerPhaseOutgoingPhase (u : H.Index) (x : H.OuterPhaseInwardIndex u) (z : Seed) : ℝ :=
  H.outerPhaseInwardPhase u x z + outerPhaseExpandBend N Λ u.eps x.2 z.2.1

/-- The function `-ε κ Σ (μᵢ / nᵢ) qᵢ^out` of the history. -/
@[expose] def outerPhaseOutgoingPrimitive (u : H.Index) : Seed → ℝ :=
  outerPhasePrimitiveSum u.radius u.eps (fun κ ↦ κ)
    (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2)
      (fun x κ ↦ -outgoingAngularRoot N Λ x.2 κ)
        (H.outerPhaseOutgoingProfile u) (H.outerPhaseOutgoingPhase u)

/-- The outgoing phase on the orbit of the clock. -/
theorem outerPhaseOutgoingPhase_slice (hN' : 1 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u)
    (θ : Angles) : rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x) =
      outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers x.1) θ x.2 := by
  funext q
  have h := congrFun (H.outerPhaseInwardPhase_slice hN' u x θ) q
  change H.outerPhaseInwardPhase u x _ + outerPhaseExpandBend N Λ u.eps x.2 q.2.1 = _
  exact (congrArg (· + outerPhaseExpandBend N Λ u.eps x.2 q.2.1) h).trans (add_assoc _ _ _)

/-- The outgoing phases change by multiples of `2 π` over the periods of the time angles. -/
theorem outerPhaseOutgoingPhase_periodic (u : H.Index) (x : H.OuterPhaseInwardIndex u) (θ : Angles) (κ : ℝ)
    (y : Space) :
    (∃ k : ℤ, H.outerPhaseOutgoingPhase u x (θ + (2 * Real.pi, 0), κ, y) =
      H.outerPhaseOutgoingPhase u x (θ, κ, y) + k * (2 * Real.pi)) ∧
    ∃ k : ℤ, H.outerPhaseOutgoingPhase u x (θ + (0, 2 * Real.pi), κ, y) =
      H.outerPhaseOutgoingPhase u x (θ, κ, y) + k * (2 * Real.pi) := by
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := H.outerPhaseInwardPhase_periodic u x θ κ y
  refine ⟨⟨k, ?_⟩, ⟨k', ?_⟩⟩
  · change H.outerPhaseInwardPhase u x _ + _ = H.outerPhaseInwardPhase u x _ + _ + _
    rw [hk]
    exact add_right_comm _ _ _
  · change H.outerPhaseInwardPhase u x _ + _ = H.outerPhaseInwardPhase u x _ + _ + _
    rw [hk']
    exact add_right_comm _ _ _

/-- The outgoing profiles have the period `2 π` in the phase for `κ ≤ 1`. -/
theorem outerPhaseOutgoingProfile_periodic (hN' : 2457600 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u)
    {κ : ℝ} (hκ : κ ≤ 1) (Y : Space) :
    Function.Periodic (fun z ↦ H.outerPhaseOutgoingProfile u x (κ, Y, z)) (2 * Real.pi) := by
  have hΛ₀ : (0 : ℝ) < Λ := by exact_mod_cast (by norm_num : 0 < 4).trans_le hΛ
  have hn : angularTemporal N x.2 ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds (hN : 1 ≤ N) x.2).1).ne'
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ ((H.packet u).envelope x.1)) :=
    (contDiff_const.mul ((H.packet u).envelope_smooth x.1)).div_const _
  intro z
  have h := periodic_outgoingIncidentPrimitive hn hA (mem_outgoingPrimitiveRegion_of_angular
    (y := frameProjection ((H.packet u).centers x.1) Y) (θ := z) hN' hΛ₀
      ((H.packet u).envelope_range x.1) x.2 hκ) z
  change _ * _ = _ * _
  exact congrArg _ h

/-- The two frequencies in `κ` and the two phases agree at `κ = 1`. -/
theorem outerPhase_agree_at_one (u : H.Index) (x : H.OuterPhaseInwardIndex u) (θ : Angles) (y : Space) :
    outgoingAngularRoot N Λ x.2 1 = angularRadial N Λ x.2 ∧
      H.outerPhaseOutgoingPhase u x (θ, 1, y) = H.outerPhaseInwardPhase u x (θ, 1, y) := by
  refine ⟨outgoing_root_one _ _, ?_⟩
  change _ + outerPhaseExpandBend N Λ u.eps x.2 1 = _
  rw [outerPhaseExpandBend, sub_self, mul_zero, intervalIntegral.integral_same, sub_zero, zero_div,
    add_zero]

/-- The derivatives of the inward and of the outgoing profile in the phase agree at `κ = 1`, where
the radial cutoff at `K ≥ 4` is one. -/
theorem outerPhase_profile_agree_at_one (hN' : 2457600 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u)
    (hK : 4 ≤ radialCut u.eps) (Y : Space) (z : ℝ) :
    deriv (fun z ↦ H.outerPhaseOutgoingProfile u x (1, Y, z)) z =
      deriv (fun z ↦ H.outerPhaseInwardProfile u x (1, Y, z)) z := by
  have hN₁ : 1 ≤ N := hN
  have hΛ₀ : (0 : ℝ) < Λ := by exact_mod_cast (by norm_num : 0 < 4).trans_le hΛ
  set lam := (H.packet u).envelope x.1
  set y := frameProjection ((H.packet u).centers x.1) Y
  have hs : 0 < angularRadial N Λ x.2 :=
    (by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32).trans_le (angular_radial_bounds hN₁ (Λ : ℝ) x.2).1
  -- The inward side.
  have hshift : outerPhaseExpandShift N Λ lam x.2 1 y = 0 := by
    have h₁ : burgIntegral (angularDamping N Λ x.2) 1 = 0 := by
      unfold burgIntegral
      simp
    rw [outerPhaseExpandShift, h₁, mul_zero]
  have hburg : burgInverse (0, z) = z := by
    have h₁ := burg_inverse_spec 0 z
    rwa [zero_mul, add_zero] at h₁
  have hin : incidentWave N Λ lam x.2 (1, y, z) = incidentAmplitude N Λ lam y * Real.cos z := by
    rw [incidentWave_eq, hshift, hburg, outerPhaseExpandAmplitude, sub_self, zero_smul, sub_zero, mul_zero,
      Real.exp_zero, mul_one]
  have hcut : inwardRadialCutoff (1 / radialCut u.eps) = 1 :=
    inwardRadialCutoff_eq_one (one_div_le_one_div_of_le (by norm_num) hK)
  have h₁ : HasDerivAt (fun z ↦ H.outerPhaseInwardProfile u x (1, Y, z)) _ z :=
    (hasDerivAt_outerPhaseExpandPotential (N := N) (Λ := Λ) (lam := lam) (i := x.2) (κ := 1) (y := y)
      (by rw [hshift, abs_zero]; exact one_pos) z).const_mul
        (inwardRadialCutoff (1 / radialCut u.eps) * H.outerPhaseExpandCut u x.1 Y)
  -- The outgoing side.
  have h₂ := mul_deriv_outgoingAngularPrimitive (lam := lam) (y := y) (θ := z) hN' hΛ₀ ((H.packet u).envelope_smooth x.1)
    ((H.packet u).envelope_range x.1) x.2 (le_refl (1 : ℝ))
  have h₃ : outgoingRoot (angularTemporal N x.2) (planarNormSq (angularWaveVector N Λ x.2)) 1 =
      angularRadial N Λ x.2 := outgoing_root_one _ _
  have h₄ : deriv (fun z ↦ H.outerPhaseOutgoingProfile u x (1, Y, z)) z =
      H.outerPhaseExpandCut u x.1 Y * deriv (fun z ↦ outgoingAngularPrimitive N Λ lam x.2 (1, y, z)) z :=
    deriv_const_mul_field (v := fun z ↦ outgoingAngularPrimitive N Λ lam x.2 (1, y, z))
      (H.outerPhaseExpandCut u x.1 Y)
  rw [h₁.deriv, h₄, hcut, one_mul, hin]
  refine congrArg _ ?_
  dsimp only at h₂
  rw [h₃, outgoingIncidentWave_one] at h₂
  rw [← h₂]
  field_simp

end SeedTaperHistory

end NLW

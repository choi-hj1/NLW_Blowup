module

public import NLW.Acoustic.BaseFamilyOuterGlobalModes
public import NLW.Acoustic.BaseFamilyOuterGraphBackground
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing profile, its clock primitive and the leading potential

Section 4.1, (4.6), (4.8). On the lifted section with unit angle periods we define the outgoing
velocity `q`, the function `Q^out` and the leading outgoing potential `(κ - 1) / 2 + ε² ∑ᵢ F₀ᵢ` (the
first terms of (4.15)), summed over the packet charts, with the modes at the capped radius `c(κ)`.

For `0 ≤ s ≤ 3/2` the clock derivative of `Q^out` at `s` is `q` at `κ = 1 - s`
(`fderiv_outerGlobalPrimitive_clock`). For other `s` the function `Q^out` is only a
smooth extension: the extended velocity is `c'(κ) q^out (c κ)`, and the factor
`c'(κ)` is not contained in `Q^out`. With this factor the radial derivative of the
potential satisfies an identity at every radius: `2 ∂_κ G - 1 - ε q` is `2 ε²`
times an explicit sum of radial derivatives at fixed phase
(`two_mul_fderiv_outerGlobalPotential_radial`). The packet data are fixed, and no
bound of this sum is proved here.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology BigOperators

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × (ℝ × ℝ) × ℝ

/-- The clock vector of the incident lattice for angles of period one. -/
@[expose] def outerGlobalClock (N : ℕ) : Angles := (2 * Real.pi)⁻¹ • angularTime N

section Modes

variable {N Λ : ℕ} {η : ℝ}

/-- One outgoing wave `q_i^out` as a chart function. -/
@[expose] def outerGlobalWave (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) : Chart → ℝ :=
  outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i) (incidentAmplitude N Λ lam)

/-- The clock primitive of one outgoing wave as a chart function. -/
@[expose] def outerGlobalTimeMode (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Chart) :
    ℝ :=
  (-2 * outgoingAngularRoot N Λ i z.1 / angularTemporal N i) * outgoingAngularPrimitive N Λ lam i z

theorem contDiff_outerGlobal_incidentAmplitude {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) :
    ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
  (contDiff_const.mul hlam).div_const _

variable (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N) (hΛ : 0 < Λ) {lam : ℝ × ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (i : AngularIndex N)

include hadm hN hΛ hlam hrange

theorem outerGlobalRegular_wave : OuterGlobalRegular η (outerGlobalWave N Λ lam i) := by
  have hmem (κ : ℝ) (hκ : κ < 1 + 3 * η) (y φ) :=
    (interior_subset (hadm lam hlam hrange i κ hκ y φ)).2 φ
  exact ⟨fun κ hκ y φ => contDiffAt_outgoingIncidentWave
      (outerGlobal_frequencies_pos hN hΛ i).1.ne' (contDiff_outerGlobal_incidentAmplitude hlam)
        (hmem κ hκ y φ),
    fun κ hκ y => (outgoingIncidentWave_periodic_mean (hmem κ hκ y 0)).1⟩

theorem outerGlobalRegular_potential :
    OuterGlobalRegular η (outgoingAngularPrimitive N Λ lam i) := by
  obtain ⟨hn, hk⟩ := outerGlobal_frequencies_pos hN hΛ i
  exact ⟨fun κ hκ y φ => contDiffAt_outgoingIncidentPrimitive hn hk
      (contDiff_outerGlobal_incidentAmplitude hlam) (hadm lam hlam hrange i κ hκ y φ),
    fun κ hκ y => periodic_outgoingIncidentPrimitive hn.ne'
      (contDiff_outerGlobal_incidentAmplitude hlam) (hadm lam hlam hrange i κ hκ y 0)⟩

theorem outerGlobalRegular_timeMode : OuterGlobalRegular η (outerGlobalTimeMode N Λ lam i) := by
  have h := outerGlobalRegular_potential hadm hN hΛ hlam hrange i
  refine ⟨fun κ hκ y φ => ?_, fun κ hκ y φ => ?_⟩
  · unfold outerGlobalTimeMode
    refine ContDiffAt.mul ?_ (h.1 κ hκ y φ)
    exact (contDiffAt_const.mul ((hadm.contDiffAt_root hN i hκ).comp (κ, y, φ)
      contDiffAt_fst)).div_const _
  · exact congrArg (fun b => (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) * b)
      (h.2 κ hκ y φ)

/-- The phase derivative of the potential of one mode gives the wave. -/
theorem mul_deriv_outerGlobal_potential {κ : ℝ} (hκ : κ < 1 + 3 * η) (y : ℝ × ℝ) (φ : ℝ) :
    -2 * outgoingAngularRoot N Λ i κ *
      deriv (fun u => outgoingAngularPrimitive N Λ lam i (κ, y, u)) φ =
        outerGlobalWave N Λ lam i (κ, y, φ) := by
  obtain ⟨hn, hk⟩ := outerGlobal_frequencies_pos hN hΛ i
  exact mul_deriv_outgoingIncidentPrimitive hn hk
    (contDiff_outerGlobal_incidentAmplitude hlam) (hadm lam hlam hrange i κ hκ y φ)

end Modes

section Global

variable {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)

/-- The outgoing velocity profile on the lifted section. For radii in
`[-1/2, 1]` it is the sum of the outgoing waves over the charts. -/
@[expose] def outerGlobalVelocity (ε η : ℝ) (hη : 0 < η) (x : Phys) : ℝ :=
  deriv (outerGlobalCap η hη) x.1 *
    outerGlobalModeSum P ε η hη (fun k i => outerGlobalWave N Λ (P.envelope k) i) x

/-- The function `Q^out` on the undisplaced graph: the sum of the time modes at the
radius `1 - s`, capped. For `0 ≤ s ≤ 3/2` it is the clock primitive of the outgoing
velocity at `1 - s`; for other `s` it is a smooth extension. -/
@[expose] def outerGlobalPrimitive (ε η : ℝ) (hη : 0 < η) (x : Phys) : ℝ :=
  outerGlobalModeSum P ε η hη (fun k i => outerGlobalTimeMode N Λ (P.envelope k) i) (1 - x.1, x.2)

/-- The leading outgoing potential `(κ - 1) / 2 + ε² ∑ᵢ F₀ᵢ`, with the modes `F₀ᵢ` at
the capped radius. -/
@[expose] def outerGlobalPotential (ε η : ℝ) (hη : 0 < η) (x : Phys) : ℝ :=
  (x.1 - 1) / 2 + ε ^ 2 *
    outerGlobalModeSum P ε η hη (fun k i => outgoingAngularPrimitive N Λ (P.envelope k) i) x

variable {η : ℝ} (hη : 0 < η)

/-- For `-1/2 ≤ κ ≤ 1` the velocity is the chart sum of `q^out` at the actual
radius, with the translated angles. -/
theorem outerGlobalVelocity_eq (ε : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) (θ : Angles)
    (x : Space) :
    outerGlobalVelocity P ε η hη (κ, θ, x) =
      ∑ k, radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space)) *
        qOut N Λ (P.envelope k) ε κ (frameProjection (P.centers k) (J • x))
          ((2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) •
            frameProjection (P.centers k) (J • x)) := by
  simp only [outerGlobalVelocity, deriv_outerGlobalCap_eq_one hη hκ, one_mul, outerGlobalModeSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [qOut, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outerGlobalModePoint_eq]
  simp only [outerGlobalCap_eq hη hκ, outerGlobalChartMode, outerGlobalProjection_apply]
  rfl

/-- For `0 ≤ s ≤ 3/2` and `ε ≠ 0`, `Q^out` at `s` is the spherical outgoing primitive
of the packet construction at `-s / ε`, at the angle `2 π θ`. -/
theorem outerGlobalPrimitive_eq {ε : ℝ} (hε : ε ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 2))
    (θ : Angles) (x : Space) :
    outerGlobalPrimitive P ε η hη (s, θ, x) =
      layerSphericalOutgoingPrimitive P ε (-s / ε) x ((2 * Real.pi) • θ) := by
  have hκ : 1 - s ∈ Icc (-(1 / 2) : ℝ) 1 := by
    constructor <;> linarith only [hs.1, hs.2]
  have he : 1 + ε * (-s / ε) = 1 - s := by field_simp; ring
  simp only [outerGlobalPrimitive, outerGlobalModeSum, layerSphericalOutgoingPrimitive,
    outerExpansionSphereSum, layerActualOutgoingPrimitive, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [outerGlobalModePoint_eq]
  simp only [outerGlobalCap_eq hη hκ, outerGlobalChartMode, outerGlobalProjection_apply,
    outerGlobalTimeMode]

/-- The derivative of a chart function in the phase. -/
theorem fderiv_outerGlobalChartMode_phase (k : Fin P.count) {f : Chart → ℝ}
    (hf : OuterGlobalRegular η f) {κ : ℝ} (hκ : κ < 1 + 3 * η) (x : Space) (φ a : ℝ) :
    fderiv ℝ (outerGlobalChartMode P k f) (κ, x, φ) (0, 0, a) =
      a * (radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space)) *
        deriv (fun u => f (κ, outerGlobalProjection (P.centers k) J x, u)) φ) := by
  have hpath : HasDerivAt (fun u : ℝ => ((κ, x, u) : ℝ × Space × ℝ)) (0, 0, 1) φ :=
    (hasDerivAt_const φ κ).prodMk ((hasDerivAt_const φ x).prodMk (hasDerivAt_id' φ))
  have h1 := ((contDiffAt_outerGlobalChartMode P k hf hκ x φ).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt φ hpath
  have hslice : DifferentiableAt ℝ
      (fun u => f (κ, outerGlobalProjection (P.centers k) J x, u)) φ :=
    ((hf.1 κ hκ _ φ).differentiableAt (by simp)).comp φ (by fun_prop)
  have h2 := hslice.hasDerivAt.const_mul
    (radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space)))
  rw [show ((0, 0, a) : ℝ × Space × ℝ) = a • (0, 0, 1) by simp, map_smul, smul_eq_mul,
    h1.unique h2]

variable (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N) (hΛ : 0 < Λ)

include hadm hN hΛ

theorem contDiff_outerGlobalVelocity (ε : ℝ) :
    ContDiff ℝ ∞ (outerGlobalVelocity P ε η hη) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_outerGlobalCap hη)).2.comp contDiff_fst).mul
    (contDiff_outerGlobalModeSum P hη hadm hN (fun k i => outerGlobalRegular_wave hadm hN hΛ
      (P.envelope_smooth k) (P.envelope_range k) i) ε)

theorem contDiff_outerGlobalPrimitive (ε : ℝ) :
    ContDiff ℝ ∞ (outerGlobalPrimitive P ε η hη) :=
  (contDiff_outerGlobalModeSum P hη hadm hN (fun k i => outerGlobalRegular_timeMode hadm hN hΛ
    (P.envelope_smooth k) (P.envelope_range k) i) ε).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

theorem contDiff_outerGlobalPotential (ε : ℝ) :
    ContDiff ℝ ∞ (outerGlobalPotential P ε η hη) :=
  ((contDiff_fst.sub contDiff_const).div_const 2).add
    (contDiff_const.mul (contDiff_outerGlobalModeSum P hη hadm hN
      (fun k i => outerGlobalRegular_potential hadm hN hΛ
        (P.envelope_smooth k) (P.envelope_range k) i) ε))

/-- `Q^out` has unit periods in both angles. -/
theorem acousticPhysicalPeriodic_outerGlobalPrimitive (ε : ℝ) :
    AcousticPhysicalPeriodic (outerGlobalPrimitive P ε η hη) := by
  intro j x
  have h := acousticPhysicalPeriodic_outerGlobalModeSum P hη (fun k i =>
    outerGlobalRegular_timeMode hadm hN hΛ (P.envelope_smooth k) (P.envelope_range k) i) ε
      j (1 - x.1, x.2)
  have he : ((1 - (x + acousticPhysicalAnglePeriod j).1,
      (x + acousticPhysicalAnglePeriod j).2) : Phys) =
      (1 - x.1, x.2) + acousticPhysicalAnglePeriod j := by
    refine Prod.ext ?_ rfl
    simp [acousticPhysicalAnglePeriod]
  unfold outerGlobalPrimitive
  rw [he]
  exact h

/-- The leading potential has unit periods in both angles. -/
theorem acousticPhysicalPeriodic_outerGlobalPotential (ε : ℝ) :
    AcousticPhysicalPeriodic (outerGlobalPotential P ε η hη) := by
  intro j x
  have h := acousticPhysicalPeriodic_outerGlobalModeSum P hη (fun k i =>
    outerGlobalRegular_potential hadm hN hΛ (P.envelope_smooth k) (P.envelope_range k) i) ε j x
  have h1 : (x + acousticPhysicalAnglePeriod j).1 = x.1 := by simp [acousticPhysicalAnglePeriod]
  simp only [outerGlobalPotential, h1, h]

/-- The derivative of `Q` through the reflection `κ = 1 - s`. -/
theorem fderiv_outerGlobalPrimitive (ε : ℝ) (x v : Phys) :
    fderiv ℝ (outerGlobalPrimitive P ε η hη) x v =
      fderiv ℝ (outerGlobalModeSum P ε η hη
        (fun k i => outerGlobalTimeMode N Λ (P.envelope k) i)) (1 - x.1, x.2) (-v.1, v.2) := by
  have hd := (contDiff_outerGlobalModeSum P hη hadm hN (fun k i =>
    outerGlobalRegular_timeMode hadm hN hΛ (P.envelope_smooth k) (P.envelope_range k) i)
      ε).differentiable (by simp) (1 - x.1, x.2)
  have hr : HasFDerivAt (fun z : Phys => ((1 - z.1, z.2) : Phys))
      ((-ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × Space)).prod
        (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space))) x :=
    ((hasFDerivAt_fst (p := x)).const_sub (1 : ℝ)).prodMk (hasFDerivAt_snd (p := x))
  have h := hd.hasFDerivAt.comp x hr
  change fderiv ℝ (_ ∘ fun z : Phys => ((1 - z.1, z.2) : Phys)) x v = _
  rw [h.fderiv]
  rfl

/-- The defining property `D_Ω Q^out (s) = q^out (1 - s)`, at every graph
parameter with `1 - s` in `[-1/2, 1]`. -/
theorem fderiv_outerGlobalPrimitive_clock (ε : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 2))
    (θ : Angles) (x : Space) :
    fderiv ℝ (outerGlobalPrimitive P ε η hη) (s, θ, x) (0, outerGlobalClock N, 0) =
      outerGlobalVelocity P ε η hη (1 - s, θ, x) := by
  have hκ : 1 - s ∈ Icc (-(1 / 2) : ℝ) 1 := by
    constructor <;> linarith only [hs.1, hs.2]
  have hreg (k : Fin P.count) (i : AngularIndex N) := outerGlobalRegular_timeMode hadm hN hΛ
    (P.envelope_smooth k) (P.envelope_range k) i
  have hpreg (k : Fin P.count) (i : AngularIndex N) := outerGlobalRegular_potential hadm hN hΛ
    (P.envelope_smooth k) (P.envelope_range k) i
  rw [fderiv_outerGlobalPrimitive P hη hadm hN hΛ, neg_zero,
    fderiv_outerGlobalModeSum P hη hadm hN hreg]
  simp only [outerGlobalVelocity, deriv_outerGlobalCap_eq_one hη hκ, one_mul, outerGlobalModeSum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  have hd := (contDiffAt_outerGlobalChartMode_point P hη hreg ε k i (1 - s, θ, x)).differentiableAt
    (by simp)
  have h1 := fderiv_outerGlobalPhase_angle (contDiff_outerGlobalCap hη)
    (contDiff_outerGlobalRadialPhase hη hadm hN i) hd (outerGlobalClock N)
  refine Eq.trans h1 ?_
  have hlabel : ((2 * Real.pi) • outerGlobalLabel (angularLabel N i)) (outerGlobalClock N) =
      angularTemporal N i := by
    change (2 * Real.pi) * outerGlobalLabel (angularLabel N i)
      ((2 * Real.pi)⁻¹ • angularTime N) = _
    rw [map_smul, outerGlobalLabel_apply, angular_label_pair_time, smul_eq_mul,
      mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [hlabel]
  set z := outerGlobalModePoint P ε η hη k i (1 - s, θ, x) with hz
  have hz1 : z.1 < 1 + 3 * η := outerGlobalCap_lt hη _
  refine (fderiv_outerGlobalChartMode_phase P k (hreg k i) hz1 z.2.1 z.2.2 _).trans ?_
  have hn := (outerGlobal_frequencies_pos hN hΛ i).1.ne'
  have hw := mul_deriv_outerGlobal_potential hadm hN hΛ (P.envelope_smooth k)
    (P.envelope_range k) i hz1 (outerGlobalProjection (P.centers k) J z.2.1) z.2.2
  have hder : deriv (fun u => outerGlobalTimeMode N Λ (P.envelope k) i
      (z.1, outerGlobalProjection (P.centers k) J z.2.1, u)) z.2.2 =
      (-2 * outgoingAngularRoot N Λ i z.1 / angularTemporal N i) *
        deriv (fun u => outgoingAngularPrimitive N Λ (P.envelope k) i
          (z.1, outerGlobalProjection (P.centers k) J z.2.1, u)) z.2.2 := by
    simp only [outerGlobalTimeMode]
    exact deriv_const_mul_field _
  rw [hder, outerGlobalChartMode, ← hw]
  field_simp

/-- The radial derivative of the leading potential, for `ε ≠ 0` and at every radius:
`2 ∂_κ G - 1 - ε q` is `2 ε² c'(κ)` times the sum of the radial derivatives of the
modes at fixed phase. This is an identity for the capped profile, not an estimate. -/
theorem two_mul_fderiv_outerGlobalPotential_radial {ε : ℝ} (hε : ε ≠ 0) (x : Phys) :
    2 * fderiv ℝ (outerGlobalPotential P ε η hη) x (1, (0, 0), 0) - 1 -
        ε * outerGlobalVelocity P ε η hη x =
      2 * ε ^ 2 * ∑ k, ∑ i, deriv (outerGlobalCap η hη) x.1 *
        fderiv ℝ (outerGlobalChartMode P k (outgoingAngularPrimitive N Λ (P.envelope k) i))
          (outerGlobalModePoint P ε η hη k i x) (1, 0, 0) := by
  have hreg (k : Fin P.count) (i : AngularIndex N) := outerGlobalRegular_potential hadm hN hΛ
    (P.envelope_smooth k) (P.envelope_range k) i
  have hS := (contDiff_outerGlobalModeSum P hη hadm hN hreg ε).differentiable (by simp) x
  have hG : fderiv ℝ (outerGlobalPotential P ε η hη) x (1, (0, 0), 0) = 1 / 2 + ε ^ 2 *
      fderiv ℝ (outerGlobalModeSum P ε η hη
        (fun k i => outgoingAngularPrimitive N Λ (P.envelope k) i)) x (1, (0, 0), 0) := by
    have h1 : HasFDerivAt (fun z : Phys => (z.1 - 1) / 2)
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × Space)) x := by
      simpa only [div_eq_inv_mul] using! ((hasFDerivAt_fst (p := x)).sub_const (1 : ℝ)).const_mul
        (2 : ℝ)⁻¹
    have h2 := h1.add (hS.hasFDerivAt.const_mul (ε ^ 2))
    have h3 : HasFDerivAt (outerGlobalPotential P ε η hη) _ x := h2
    rw [h3.fderiv]
    change (2 : ℝ)⁻¹ * 1 + ε ^ 2 * _ = _
    exact congrArg₂ (fun a b : ℝ => a + b) (by norm_num) rfl
  rw [hG, fderiv_outerGlobalModeSum P hη hadm hN hreg, outerGlobalVelocity, outerGlobalModeSum]
  have hterm (k : Fin P.count) (i : AngularIndex N) :
      2 * ε ^ 2 * fderiv ℝ (fun z => outerGlobalChartMode P k
          (outgoingAngularPrimitive N Λ (P.envelope k) i) (outerGlobalModePoint P ε η hη k i z))
            x (1, (0, 0), 0) =
        ε * (deriv (outerGlobalCap η hη) x.1 * outerGlobalChartMode P k
          (outerGlobalWave N Λ (P.envelope k) i) (outerGlobalModePoint P ε η hη k i x)) +
        2 * ε ^ 2 * (deriv (outerGlobalCap η hη) x.1 *
          fderiv ℝ (outerGlobalChartMode P k (outgoingAngularPrimitive N Λ (P.envelope k) i))
            (outerGlobalModePoint P ε η hη k i x) (1, 0, 0)) := by
    have hd := (contDiffAt_outerGlobalChartMode_point P hη hreg ε k i x).differentiableAt
      (by simp)
    have h1 := fderiv_comp_outerGlobalPhasePoint (contDiff_outerGlobalCap hη)
      (contDiff_outerGlobalRadialPhase hη hadm hN i) hd (1, (0, 0), 0)
    refine (congrArg (fun b => 2 * ε ^ 2 * b) h1).trans ?_
    set z := outerGlobalModePoint P ε η hη k i x with hz
    have hz0 : z.1 = outerGlobalCap η hη x.1 := rfl
    have hz1 : z.1 < 1 + 3 * η := outerGlobalCap_lt hη _
    change 2 * ε ^ 2 * fderiv ℝ (outerGlobalChartMode P k
      (outgoingAngularPrimitive N Λ (P.envelope k) i)) z _ = _
    set c' := deriv (outerGlobalCap η hη) x.1 with hc'
    have hψ : deriv (outerGlobalRadialPhase N Λ η hη i) x.1 =
        outgoingAngularRoot N Λ i z.1 * c' := (hasDerivAt_outerGlobalRadialPhase hη i x.1).deriv
    have hv : ((c' * (1 : ℝ), (0 : Space),
        ((2 * Real.pi) • outerGlobalLabel (angularLabel N i)) ((0, 0) : ℝ × ℝ) +
          ε⁻¹ • ((((Λ : ℝ) / (10 * (N : ℝ))) • (outerGlobalLabel (angularLabel N i)).comp
            (outerGlobalProjection (P.centers k) J)) (0 : Space) -
              (1 : ℝ) • deriv (outerGlobalRadialPhase N Λ η hη i) x.1)) : ℝ × Space × ℝ) =
        c' • (1, 0, 0) + (0, 0, -(ε⁻¹ * (outgoingAngularRoot N Λ i z.1 * c'))) := by
      have h0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
      rw [h0, map_zero, map_zero, hψ]
      simp
    rw [hv, map_add, map_smul, smul_eq_mul]
    have hph := fderiv_outerGlobalChartMode_phase P k (hreg k i) hz1 z.2.1 z.2.2
      (-(ε⁻¹ * (outgoingAngularRoot N Λ i z.1 * c')))
    have hw := mul_deriv_outerGlobal_potential hadm hN hΛ (P.envelope_smooth k)
      (P.envelope_range k) i hz1 (outerGlobalProjection (P.centers k) J z.2.1) z.2.2
    change fderiv ℝ _ z _ = _ at hph
    rw [hph, outerGlobalChartMode, ← hw]
    field_simp
    ring
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin P.count)) = Finset.univ)
    fun k _ => Finset.sum_congr (rfl : (Finset.univ : Finset (AngularIndex N)) = Finset.univ)
      fun i _ => hterm k i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [← Finset.mul_sum]
  linear_combination hsum

end Global

end NLW

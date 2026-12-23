module

public import NLW.Acoustic.OuterPhaseExpandInward
import NLW.Angular.BurgersTheorem
import NLW.Angular.IncidentSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The leading coefficient of the inward series in real form

Section 3.5. On a slab on which the displacement of the characteristics is at most `1 / 4` the
prescribed incident waves have all properties of `IsIncidentWave`, and the real part of the leading
coefficient `F₀` (`G̃₀` in Proposition 3.9) is the sum of the potentials of the waves at the phases
`mᵢ · Θ + φᵢ - λᵢ x`.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {a : ℝ}

/-- The smallness of the characteristic displacement on `κ ≥ a`. -/
@[expose] def OuterPhaseExpandQuarter (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ i : AngularIndex N, ∀ κ ≥ a, ∀ y : ℝ × ℝ,
    |angularTemporal N i * incidentAmplitude N Λ lam y * burgIntegral (angularDamping N Λ i) κ| ≤ 1 / 4

theorem OuterPhaseExpandQuarter.shift (h : OuterPhaseExpandQuarter N Λ lam a) (i : AngularIndex N)
    {κ : ℝ} (hκ : a ≤ κ) (y : ℝ × ℝ) : |outerPhaseExpandShift N Λ lam i κ y| ≤ 1 / 4 := h i κ hκ _

/-- The incident waves on a slab with small displacement, for a smooth envelope with values in
`[0, 1]`. -/
theorem OuterPhaseExpandQuarter.isIncidentWave (h : OuterPhaseExpandQuarter N Λ lam a)
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (i : AngularIndex N) : IsIncidentWave N (Λ : ℝ) (1 - a) lam i (incidentWave N Λ lam i) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛR : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛR
  have hden : (0 : ℝ) < (Λ : ℝ) ^ 2 * N := mul_pos (pow_pos hΛpos 2) (Nat.cast_pos.mpr hN₁)
  obtain ⟨hb₁, hb₂⟩ := angular_damping_bounds hN₁ (Λ : ℝ) i
  obtain ⟨hn₁, hn₈⟩ := angular_temporal_bounds hN₁ i
  have hb : 0 < angularDamping N Λ i := (div_pos (pow_pos hΛpos 2) (by norm_num)).trans_le hb₁
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := (contDiff_const.mul hlam).div_const _
  have hamp (y : ℝ × ℝ) : |incidentAmplitude N Λ lam y| ≤ 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ)) := by
    rw [incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg (hr y).1]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hr y).2) hden.le
  have hsmall {κ : ℝ} (hκ : 1 - (1 - a) ≤ κ) (y : ℝ × ℝ) :
      |angularTemporal N i * incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
        burgIntegral (angularDamping N Λ i) κ| < 1 :=
    (h i κ (by linarith only [hκ]) _).trans_lt (by norm_num)
  obtain ⟨-, -, -, -, -, -, hdamp⟩ :=
    exists_incoming_burgWave (incidentVelocity N Λ i) hΛR hN hn₁ hn₈ hb₁ hb₂ ha hamp
  refine ⟨fun p hp ↦ (contDiffAt_burgWave ha (hsmall hp p.2.1)).contDiffWithinAt, fun p hp ↦
    fderiv_burgWave_apply_characteristic ha hb (hsmall hp p.2.1), burgWave_one _ _ _ _,
      fun κ hκ y ↦ ⟨periodic_burgWave (hsmall hκ y), integral_burgWave_eq_zero (hsmall hκ y)⟩, hdamp⟩

/-- The leading coefficient of the inward series, `F₀`, as a sum of explicit waves. -/
theorem re_reconstruct_leading (h : OuterPhaseExpandQuarter N Λ lam a) (hN : 56033280 ≤ N)
    (hN₀ : 0 < N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (p : InitialProfile a (incidentLabels hN₀ hΛ) lam) {κ : ℝ} (hκ : a ≤ κ) (y θ : ℝ × ℝ) (x : ℝ) :
    (latticeReconstruct (incidentLabels hN₀ hΛ).d (p.F0.representative (κ, y)) θ x).re =
      ∑ i : AngularIndex N, outerPhaseExpandPotential N Λ lam i
        (κ, y, angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x) := by
  let A := incidentLabels hN₀ hΛ
  have hN₁ : 1 ≤ N := hN₀
  have hΛpos : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < 4).trans_le hΛ)
  have hs (i : AngularIndex N) : angularRadial N Λ i ≠ 0 :=
    ((by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32).trans_le (angular_radial_bounds hN₁ Λ i).1).ne'
  have hsh (i : AngularIndex N) : |outerPhaseExpandShift N Λ lam i κ y| < 1 :=
    (h.shift i hκ y).trans_lt (by norm_num)
  let z : profileDomain a := ⟨(κ, y), ⟨hκ, mem_univ _⟩⟩
  have h₁ : p.F0.representative (κ, y) = p.F0 z := funext fun q ↦ p.F0.representative_apply z q
  have h₀ : latticeReconstruct A.d (p.F0.representative (κ, y)) =
      incidentPrimitive A lam κ y := (congrArg (latticeReconstruct A.d) h₁).trans (p.reconstruct_F0 z)
  have h₂ := incident_primitive_eq_sum hN₀ hΛ (fun i ↦ h.isIncidentWave hN hΛ hlam hr i)
    (κ := κ) (by linarith only [hκ]) y θ x
  dsimp only at h₂
  change (latticeReconstruct A.d (p.F0.representative (κ, y)) θ x).re = _
  rw [h₀, h₂, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [latticeRadialPrimitive_incidentLine A (hs i) (hsh i),
    lattice_reconstruct_line_wave_coefficients (A.angular_ne_zero i), Complex.ofReal_re,
    A.wave_lattice_phase_add_eq]
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_outerPhaseExpandPotential_angle (hsh i)).comp
      (contDiff_id.add contDiff_const))
  · intro t
    have h₃ := periodic_outerPhaseExpandPotential (hsh i) (t + angularOffset N i)
    beta_reduce
    rw [add_right_comm]
    exact congrArg _ h₃

end NLW

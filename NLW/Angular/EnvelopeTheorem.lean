module

public import NLW.Angular.Envelope
public import NLW.Angular.EnvelopeSign

import NLW.Angular.Disjoint
import NLW.Angular.EnvelopeDerivative
import NLW.Angular.PacketFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Balanced angular envelopes on the unit sphere -/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

/-- At every positive pair of packet scales, the unit sphere admits a smooth
envelope and a smooth cell-balanced correction with the physical damping
bound. The background constant and all derivative constants are uniform in the
scales and in the coherent-triple parameters. -/
theorem exists_angular_envelope :
    ∃ (a : ℝ) (B : ℕ → ℝ), 0 < a ∧ a ≤ 1 ∧ (∀ m, 0 ≤ B m) ∧
      ∀ {N : ℕ} {Λ D r : ℝ}, 1 ≤ N → 4 ≤ Λ → 0 < r → r ≤ D →
        let h := a / 16
        let c := 3 * a / 4
        let scale := Λ ^ 2 * (N : ℝ)
        let Astar := a / scale
        let ℓ := h / scale
        0 < ℓ ∧ 2 * ℓ < Astar ∧
        ∃ n : ℕ, 0 < n ∧
          ∃ (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere),
            AngularPacketGeometry D r p S ∧
            ∃ lam F : Space → ℝ, ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ F ∧
              (∀ x, lam x ∈ Icc 0 1) ∧
              (∀ x, (∀ i, ∀ q ∈ S i, r / 10 ≤ dist x (q : Space)) →
                lam x = 0 ∧ F x = -2 * Astar) ∧
              (∀ i, ∀ q ∈ S i, ∀ x, dist x (q : Space) ≤ r / 20 → lam x = 1) ∧
              (∀ i, (∫ x : UnitSphere in angularCell p i, F (x : Space) ∂sphereProb) = 0) ∧
              (∀ x : UnitSphere, 2 * ℓ + angularEnvelopeFunctional N Λ (lam (x : Space)) +
                F (x : Space) / 2 ≤ -c / scale) ∧
              ∀ (m : ℕ) (x : Space), ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (r⁻¹) ^ m ∧
                ‖iteratedFDeriv ℝ m (fun y => scale * F y) x‖ ≤ B m * (r⁻¹) ^ m := by
  let C : ℝ := 10 * (245760 : ℝ) ^ 2
  have hC : 0 ≤ C := by norm_num [C]
  obtain ⟨a, M, B, ha, ha₁, _, hB, hfamily⟩ := exists_balanced_packet_cutoff_family C hC
  let E := fun m => max (B m) (2 * |a| + (2 * |C + 1| + 1) * B m)
  refine ⟨a, E, ha, ha₁, fun m => (hB m).trans (le_max_left _ _), ?_⟩
  intro N Λ D r hN hΛ hr hrD h c scale Astar ℓ
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hscale : 0 < scale := mul_pos (pow_pos hΛpos _) (Nat.cast_pos.mpr hN)
  have hh : 0 < h := div_pos ha (by norm_num)
  have hlt : 2 * ℓ < Astar := by
    change 2 * (h / scale) < a / scale
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hscale
    dsimp [h]
    linarith only [ha]
  obtain ⟨n, hn, p, S, hgeom, lam, χ, η, b, hcut, hderiv, hb, hzero⟩ := hfamily hr hrD
  let F := fun x => angularCorrection S χ η a C b x / scale
  have hnormal : (fun x => scale * F x) = angularCorrection S χ η a C b :=
    funext fun x => mul_div_cancel₀ _ hscale.ne'
  refine ⟨div_pos hh hscale, hlt, n, hn, p, S, hgeom, angularEnvelope S lam, F,
    contDiff_angularEnvelope hcut, (contDiff_angularCorrection hcut a C b).div_const scale,
    angularEnvelope_mem_Icc hgeom hr hcut, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlam, hF⟩ := angularEnvelope_correction_of_far hcut a C b hx
    refine ⟨hlam, ?_⟩
    change angularCorrection S χ η a C b x / scale = -2 * (a / scale)
    rw [hF, mul_div_assoc]
  · intro i q hq x hx
    have heq : angularEnvelope S lam x = lam q x :=
      hgeom.sum_eq_of_mem_closedBall hr (fun _ w _ y hy => ((hcut w).vanish_outer y hy).1)
        hq (mem_closedBall.mpr (by linarith only [hr, hx]))
    rw [heq]
    exact (hcut q).lam_one_inner x hx
  · intro i
    have hcell : (∫ x : UnitSphere in angularCell p i,
        angularCorrection S χ η a C b (x : Space) ∂sphereProb) = 0 := by
      refine (setIntegral_congr_fun (measurableSet_angularCell p i) (fun x hx => ?_)).trans (hzero i)
      exact angularCorrection_eq_cell hgeom hr hcut a C b hx
    dsimp only [F]
    rw [integral_div, hcell, zero_div]
  · intro x
    obtain ⟨hJ₀, hJ₁, hJ⟩ := angular_envelope_bounds hN hΛ
    have hsmall : 2 * h ≤ a / 4 := by
      dsimp [h]
      linarith only [ha]
    have hsign := angularEnvelope_damping hgeom hr hcut hC hb
      (J := fun y => scale * angularEnvelopeFunctional N Λ y)
      (by rw [hJ₀, mul_zero]) hJ₁ (fun y hy => hJ y hy.1 hy.2) hsmall x
    have hsign' : 2 * h + scale * angularEnvelopeFunctional N Λ (angularEnvelope S lam x) +
        angularCorrection S χ η a C b x / 2 ≤ -(3 * a / 4) := hsign.trans_eq (by ring)
    exact angular_envelope_physical_sign hN hΛ hsign'
  · intro m x
    have hrnonneg : 0 ≤ (r⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr hr.le) _
    constructor
    · exact (norm_iteratedFDeriv_angularEnvelope_le hgeom hr hcut hB hderiv m x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hrnonneg)
    · rw [hnormal]
      exact (norm_iteratedFDeriv_angularCorrection_le hgeom hr hcut hB hderiv a C b hb m x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hrnonneg)

end NLW

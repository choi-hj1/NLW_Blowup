module

public import NLW.Acoustic.SeedTaperCoreResidual
import NLW.Angular.InwardExteriorCorrectedSign
import NLW.Angular.InwardExteriorResidual
import NLW.Angular.InwardGlobalSign
import NLW.Angular.InwardHistoryStart
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The model residual of the slow part away from the packets

Proposition 3.9. At distance at least `3 D`, `D = d₁`, from all packet centers and for `κ < K/4`,
with `K = κ_+` the radial cut, the model residual of the radial potential with the slow part of the
inward correction is at most a constant times a prescribed power of `ε`, if `d > 0`, `L₀ > 0`, `ε`
is small and the stage of the history is large enough.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

theorem radialPotential_contDiffOn (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiffOn ℝ ∞ (H.radialPotential u) (Ici u.start) :=
  (contDiffOn_inwardRadialPotential (H.scales u).alpha_pos (mul_pos (pow_pos u.eps_pos 2) hℓ)
    (H.slope_smooth u).1).mono
      fun _ hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hs)

/-- The envelopes of the packets do not vanish. -/
theorem tsupport_envelope_nonempty (hd : 0 < d) (u : H.Index) (k : Fin (H.packet u).count) :
    (tsupport ((H.packet u).envelope k)).Nonempty := by
  obtain ⟨q, hq⟩ := (H.packet u).packets_nonempty hd (H.scales u).d_le k
  have hval := ((H.packet u).envelope_on_core k q hq q (by
    rw [dist_self]
    exact div_nonneg (div_nonneg hd.le (zero_le_one.trans (H.packet u).radius_ge_one))
      (by norm_num))).2
  exact ⟨_, subset_tsupport _ (Function.mem_support.2 (by rw [hval]; exact one_ne_zero))⟩

/-- The model residual of the slow part of the inward potential for `κ < K/4` at
distance at least `3 D` from all packet centers. -/
theorem exists_slow_model_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 1 ≤ m)
    (hr : r = 2 * m - 2) (accuracy : ℝ) (hA : accuracy + 1 ≤ m) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
      ∀ κ, u.start < κ → κ < radialCut u.eps / 4 → ∀ y : UnitSphere,
        (∀ k, 3 * u.packetScale ≤ dist (u.radius • (y : Space))
          (u.radius • ((H.packet u).centers k : Space))) → ∀ (Ω : ℝ × ℝ) (t : ℝ),
        |acousticModelGraphRhs u.radius (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
          (inwardPhysicalTaperedGraph (radialCut u.eps) u.eps Ω (H.radialPotential u)
            ((H.stage u r).sphereSlow (H.packet u) r u.eps)) t κ y| ≤ C * u.eps ^ accuracy := by
  have hgb (u : H.Index) := inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20)
    (H.scales u).twenty_le (H.scales u).packet_le (H.scales u).loss_le
  have hs₁ (u : H.Index) : (1 : ℝ) ≤ u.radius := (hgb u).2.2.trans (H.scales u).loss_le
  subst hr
  obtain ⟨C₁, hC₁, h₁⟩ := exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_le
    (fun u : H.Index ↦ H.packet u) hN hΛ H.coeff (seedTaperEll N Λ aStar) H.profile H.stage
    (fun u ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1) (fun u ↦ u.eps_pos)
    (fun u ↦ (H.scales u).eps_le_one)
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 256 : ℝ) = -(1 / 256)))
    (fun u ↦ (hgb u).2.2)
    (fun u ↦ (congrArg (u.eps ^ ·) (by norm_num : (-1 / 128 : ℝ) = -(1 / 128))).le)
    (fun u ↦ (hgb u).2.1)
    (H.tsupport_envelope_nonempty hd) H.weighted H.history H.step_heat accuracy
  obtain ⟨C₂, hC₂, η, hη, h₂⟩ := exists_exteriorSlowModelRhsWithin_flat_mixedJet_le
    H.coeff_zero H.coeff_rec hℓ hm 0 accuracy hA (fun u : H.Index ↦ H.packet u) H.stage H.slope
    (fun u ↦ ⟨(H.start_mem u).1, (H.start_mem u).2.le⟩) hs₁ (fun u ↦ u.eps_pos)
    (fun u ↦ (H.scales u).eps_le_one) (fun u ↦ (H.scales u).alpha_pos)
    (fun u ↦ (H.scales u).alpha_lt) (fun u ↦ (H.scales u).round) (fun u ↦ (H.slope_smooth u).1)
    H.slope_ode H.slope_compare (fun q b ↦ by
      obtain ⟨C, hC, -, h⟩ := H.weighted q 0 b 0
      exact ⟨C, hC, fun u j hj l w hw t ht y ↦ h _ le_rfl u j hj l w hw t ht y⟩)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, η, hη, fun u hu κ hκ hκK y hy Ω t ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hJ : 0 < u.radius := zero_lt_one.trans_le (hs₁ u)
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  -- The exterior formula of the residual is small for all points of the sphere.
  have hext : |exteriorSlowModelRhs (H.packet u) (H.stage u (2 * m - 2)) H.coeff
      (seedTaperEll N Λ aStar) (2 * m - 2) u.eps (radialCut u.eps)
        (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 (H.radialPotential u) κ y| ≤
          C₂ * u.eps ^ accuracy := by
    have h3 := h₂ u hu 0 le_rfl κ ⟨hκ.le, by linarith only [hκK, hK]⟩ y
      (by rw [div_lt_iff₀ hK]; linarith only [hκK])
    dsimp only at h3
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h3
    rw [inv_smul_smul₀ hJ.ne', sphereNormalize_coe] at h3
    rwa [← exteriorSlowModelRhsWithin_eq_of_lt (H.packet u) (H.stage u (2 * m - 2))
      (H.radialPotential_contDiffOn hℓ u) H.coeff (seedTaperEll N Λ aStar) (2 * m - 2) u.eps
        (radialCut u.eps) hκ y]
  have hεA : 0 ≤ u.eps ^ accuracy := Real.rpow_nonneg hε.le _
  by_cases hk : ∃ k, dist (u.radius • (y : Space)) (u.radius • ((H.packet u).centers k : Space)) ≤
      4 * u.packetScale
  · obtain ⟨k, hk⟩ := hk
    have h3 := h₁ u (2 * m - 2) le_rfl k ⟨κ, hκ.le⟩ y (hy k) hk (radialCut u.eps)
      (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 Ω (H.radialPotential u) t
    have h4 : u.eps ^ (accuracy + 2) ≤ u.eps ^ accuracy :=
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only)
    have h5 := abs_le.1 (h3.trans (mul_le_mul_of_nonneg_left h4 hC₁))
    have h6 := abs_le.1 hext
    rw [add_mul]
    exact abs_le.2 ⟨by linarith only [h5.1, h6.1], by linarith only [h5.2, h6.2]⟩
  · push Not at hk
    have h3 := (H.history u).acousticModelGraphRhs_sphereSlow_eq_inwardSlowPatchedModelRhs
      (H.packet u) le_rfl (H.step_heat u _ le_rfl) u.eps (radialCut u.eps)
        (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 Ω (H.radialPotential u) t ⟨κ, hκ.le⟩ y
    have h4 := inwardSlowPatchedModelRhs_eq_exteriorSlowModelRhs (H.packet u)
      (incidentLabels hN hΛ) (H.stage u (2 * m - 2)) H.coeff (seedTaperEll N Λ aStar) (2 * m - 2)
        u.eps (radialCut u.eps) (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 (H.radialPotential u)
          ⟨κ, hκ.le⟩ y (fun k ↦ by
            have h5 := (hk k).le
            rw [dist_smul₀, Real.norm_of_nonneg hJ.le] at h5
            rw [div_le_iff₀ hJ, mul_comm (dist _ _)]
            exact h5)
    rw [h3, h4]
    refine hext.trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_left (mul_nonneg hC₁ hεA)

end SeedTaperHistory

end NLW

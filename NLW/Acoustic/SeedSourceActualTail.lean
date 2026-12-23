module

public import NLW.Acoustic.SeedTaperCoreResidual
public import NLW.Acoustic.SeedTaperSlab
public import NLW.Radial.WaveActualCoefficientJet
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.InwardScaledCoreResidual
import NLW.Angular.InwardHistoryStart
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward correction near the radial cut

Section 3.4, (3.30) and Section 6.1. The coefficients of the inward correction decay in `κ / D₁²`,
`D₁ = ε^(-1/128)`, faster than every power. So for `κ ≥ K/4`, with `K = κ_+ = ε^(-1/32)` the radial
cut, the correction with its radial taper is smaller than every power of `ε`, with two derivatives.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ

/-- One-sided derivatives at an interior point of the half space, as bounds of the derivatives. -/
theorem WaveActualJet.of_seedSourceWithin {a b : ℝ} {n : ℕ} {U : InwardSpherePoint → ℝ}
    {z : InwardSpherePoint} (hU : ContDiffOn ℝ ∞ U (inwardSphereDomain a)) (hz : a < z.1)
    (h : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k U (inwardSphereDomain a) z‖ ≤ b) :
    WaveActualJet n U z b := by
  have hn : ∀ᶠ w : InwardSpherePoint in 𝓝 z, inwardSphereDomain a ∈ 𝓝 w :=
    (continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)).mono fun w hw ↦
      mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hw) univ_mem) fun v hv ↦ ⟨hv.1.le, hv.2⟩
  refine ⟨hn.mono fun w hw ↦ hU.contDiffAt hw, fun k hk ↦ ?_⟩
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_inter (s := univ) hn.self_of_nhds,
    univ_inter]
  exact h k hk

/-- The bounds of order two in terms of the first and the second differential. -/
theorem WaveActualJet.seedSource_fderiv_le {b : ℝ} {U : InwardSpherePoint → ℝ}
    {z : InwardSpherePoint} (h : WaveActualJet 2 U z b) :
    ‖fderiv ℝ U z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ b := by
  have h1 := h.2 1 (by norm_num)
  have h2 := h.2 2 le_rfl
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h2
  exact ⟨h1, h2⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The scales at the radial cut: `κ / D₁²` is at least `ε^(-1/64) / 4` for `κ ≥ K/4`. -/
private theorem scale_le {u : H.Index} {κ : ℝ} (hκ : radialCut u.eps / 4 ≤ κ) (b : ℕ) :
    ((1 + κ / u.lossScale ^ 2) ^ (64 * b))⁻¹ ≤ 4 ^ (64 * b) * u.eps ^ b := by
  have hε := u.eps_pos
  have hD : u.lossScale ^ 2 = u.eps ^ (-1 / 64 : ℝ) := by
    rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hK : radialCut u.eps = u.eps ^ (-1 / 64 : ℝ) * u.eps ^ (-1 / 64 : ℝ) := by
    rw [← Real.rpow_add hε]
    change u.eps ^ (-1 / 32 : ℝ) = _
    norm_num
  have hp : 0 < u.eps ^ (-1 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  have h1 : u.eps ^ (-1 / 64 : ℝ) / 4 ≤ 1 + κ / u.lossScale ^ 2 := by
    rw [hD]
    have h2 : u.eps ^ (-1 / 64 : ℝ) / 4 ≤ κ / u.eps ^ (-1 / 64 : ℝ) := by
      rw [le_div_iff₀ hp]
      rw [hK] at hκ
      linarith only [hκ]
    linarith only [h2]
  have h3 : (u.eps ^ (-1 / 64 : ℝ) / 4) ^ (64 * b) = (4 ^ (64 * b) * u.eps ^ b)⁻¹ := by
    rw [div_pow, mul_inv, div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_natCast u.eps b, ← Real.rpow_neg hε.le]
    congr 1
    push_cast
    ring
  have h4 : 0 < 1 + κ / u.lossScale ^ 2 := (by positivity : 0 < u.eps ^ (-1 / 64 : ℝ) / 4).trans_le h1
  rw [inv_le_comm₀ (pow_pos h4 _) (by positivity), ← h3]
  exact pow_le_pow_left₀ (by positivity) h1 _

/-- Section 6.1: the derivatives through order two of the tapered inward correction in the
coordinates `(κ, J y, θ)` are at most `C ε ^ A` for `κ ≥ K/4`, `K = κ_+`, for every number `A`. The
constant is the same for all pairs of an `ε` and an odd exponent. -/
theorem exists_seedSource_tail (A : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u : H.Index, ∀ κ : ℝ, u.start < κ →
    radialCut u.eps / 4 ≤ κ → ∀ (y : UnitSphere) (θ : Angles),
      WaveActualJet 2 (fun z ↦ H.slabPotential u z - H.radialPotential u z.1)
        (κ, u.radius • (y : Space), θ) (C * u.eps ^ A) := by
  obtain ⟨Be, -, henv⟩ := H.envelope_bound
  have hgb (u : H.Index) := inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20)
    (H.scales u).twenty_le (H.scales u).packet_le (H.scales u).loss_le
  let q := 8 * (r + 2) + 2 + 2
  obtain ⟨C, hC, h⟩ := History.exists_inward_physical_correction_weighted_jet_bound
    (fun u : H.Index ↦ H.packet u) H.history (fun u ↦ ⟨(H.start_mem u).1, (H.start_mem u).2.le⟩)
    (fun u ↦ (hgb u).1) (fun u ↦ (hgb u).2.1) (fun u ↦ (hgb u).2.2) Be henv H.weighted_fast
    H.weighted_slow (ε := SeedTaperIndex.eps) (fun u ↦ u.eps_pos) (fun u ↦ (H.scales u).eps_le_one)
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 128 : ℝ) = -(1 / 128))) 2 (64 * (A + q))
  obtain ⟨D, hD, hcut⟩ := exists_smoothTransition_affine_jetLe 2
  refine ⟨2 ^ 2 * (4 ^ 2 * D * (C * 4 ^ (64 * (A + q)))), by positivity, fun u κ hκ hκK y θ ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hK : (1 : ℝ) ≤ radialCut u.eps :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hK₀ : 0 < radialCut u.eps := zero_lt_one.trans_le hK
  let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
  -- the correction
  have h1 : WaveActualJet 2 ((H.stage u r).physicalCorrection (H.packet u) (incidentLabels hN hΛ) r
      u.eps) z (C * 4 ^ (64 * (A + q)) * u.eps ^ A) := by
    refine WaveActualJet.of_seedSourceWithin (a := u.start)
      ((H.stage u r).contDiffOn_physicalCorrection _ _ _ _ fun k j hj ↦ H.rapid_fast u k hj) hκ
        fun k hk ↦ (h u r le_rfl κ hκ.le y θ k hk).trans ?_
    calc C * u.eps⁻¹ ^ q / (1 + κ / u.lossScale ^ 2) ^ (64 * (A + q)) =
          C * u.eps⁻¹ ^ q * ((1 + κ / u.lossScale ^ 2) ^ (64 * (A + q)))⁻¹ := div_eq_mul_inv _ _
      _ ≤ C * u.eps⁻¹ ^ q * (4 ^ (64 * (A + q)) * u.eps ^ (A + q)) :=
          mul_le_mul_of_nonneg_left (H.scale_le hκK _) (by positivity)
      _ = C * 4 ^ (64 * (A + q)) * u.eps ^ A * (u.eps⁻¹ * u.eps) ^ q := by
          rw [pow_add u.eps, mul_pow]
          generalize (4 : ℝ) ^ (64 * (A + q)) = X
          ring
      _ = _ := by rw [inv_mul_cancel₀ hε.ne', one_pow, mul_one]
  -- the taper
  have h2 : WaveActualJet 2 (fun w : InwardSpherePoint ↦ inwardRadialCutoff (w.1 / radialCut u.eps)) z
      (4 ^ 2 * D) := by
    have h3 := hcut (-(4 / radialCut u.eps)) 2 κ 4 (by
      rw [abs_neg, abs_of_pos (by positivity), div_le_iff₀ hK₀]
      linarith only [hK]) (by norm_num)
    refine WaveActualJet.of_iteratedDeriv (F := Space × Angles)
      (φ := fun t ↦ inwardRadialCutoff (t / radialCut u.eps)) (t := z)
      (Eventually.of_forall fun s ↦ (contDiff_inwardRadialCutoff.comp
        (contDiff_id.div_const _)).contDiffAt) fun j hj ↦ ?_
    have h4 : (fun t : ℝ ↦ inwardRadialCutoff (t / radialCut u.eps)) =
        fun t ↦ Real.smoothTransition (-(4 / radialCut u.eps) * t + 2) := by
      funext t
      refine congrArg Real.smoothTransition ?_
      ring
    rw [h4]
    exact h3.le j hj
  refine ((h2.mul h1).congr (Eventually.of_forall fun w ↦ ?_)).mono (le_of_eq (by
    generalize (4 : ℝ) ^ (64 * (A + q)) = X
    ring))
  change H.radialPotential u w.1 + inwardRadialCutoff (w.1 / radialCut u.eps) * _ -
    H.radialPotential u w.1 = _
  rw [add_sub_cancel_left]

end SeedTaperHistory

end NLW

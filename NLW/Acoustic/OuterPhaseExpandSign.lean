module

public import NLW.Acoustic.OuterPhaseExpandTapered
public import NLW.Acoustic.OuterSlowPackets
import NLW.Acoustic.OuterExactQuietGeom
import NLW.Angular.ChordAngle
import NLW.Angular.InwardSpherePatch
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The incident waves away from the packets

Proof of Theorem 2 (Section 6.4), the sign of `R_κ` on the set `𝒪` of the points at round distance
at least `d / 4` from all packet centers. The envelopes are supported near the balls of radius `d /
10`. A wave with a nonzero amplitude at a point of `𝒪` has moved by more than two units, so `κ - 1`
is at least `4 / (5 Λ)` and the wave has the factor `exp (-Λ / 320)`.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- A round distance `d / 4` between directions, measured at radius `J`, gives the chord
`(d / 10 + 3) / J` for `d ≥ 60`. -/
theorem outerPhaseExpand_chord_le {J : ℝ} (hJ : 0 < J) (hd : 60 ≤ d) {p q : UnitSphere}
    (h : d / 4 ≤ J * sphericalArc p q) : (d / 10 + 3) / J ≤ dist p q := by
  set a := sphericalArc p q with ha
  have h₀ : 0 ≤ a := sphericalArc_nonneg p q
  have h₁ : a ≤ Real.pi := sphericalArc_le_pi p q
  have hπ := Real.pi_pos
  have h₂ : 2 / Real.pi * (a / 2) ≤ Real.sin (a / 2) :=
    Real.mul_le_sin (by linarith only [h₀]) (by linarith only [h₁])
  have h₃ : dist p q = 2 * Real.sin (a / 2) := dist_eq_two_mul_sin_sphericalArc p q
  have h₄ : 2 / Real.pi * a ≤ dist p q := by
    rw [h₃]
    linarith only [h₂]
  have h₅ : 20 / 33 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hπ]
    linarith only [Real.pi_lt_d2]
  rw [div_le_iff₀ hJ]
  have h₆ : 20 / 33 * a ≤ dist p q := (mul_le_mul_of_nonneg_right h₅ h₀).trans h₄
  have h₇ := mul_le_mul_of_nonneg_left h₆ hJ.le
  linarith only [h₇, h, hd]

/-- The displacement of a wave with frequency scale `Λ` is at most two units while
`|κ - 1| ≤ 4 / (5 Λ)`. -/
theorem outerPhaseExpand_displacement_le (hN : 1 ≤ N) (i : AngularIndex N) {s : ℝ}
    (hs : |s| * Λ ≤ 4 / 5) : frameChartPlanarNorm (s • incidentVelocity N Λ i) ≤ 2 := by
  obtain ⟨⟨h₁, -⟩, -, h₂⟩ := angular_vector_bounds hN i
  have hn : 1 ≤ angularTemporal N i := (angular_temporal_bounds hN i).1
  have hn₀ : 0 < angularTemporal N i := zero_lt_one.trans_le hn
  set z := angularVector N i with hz
  set e := s * (1 / (2 * angularTemporal N i)) * Λ with he
  have hform : s • incidentVelocity N Λ i = (e * z.1, e * z.2) := by
    refine Prod.ext ?_ ?_
    · change s * (1 / (2 * angularTemporal N i) * (Λ * z.1)) = _
      ring
    · change s * (1 / (2 * angularTemporal N i) * (Λ * z.2)) = _
      ring
  have hinv : 1 / (2 * angularTemporal N i) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith only [hn])
  have he₁ : |e| ≤ 2 / 5 := by
    rw [he, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * angularTemporal N i)),
      abs_of_nonneg (Nat.cast_nonneg Λ : (0 : ℝ) ≤ Λ)]
    calc _ = |s| * Λ * (1 / (2 * angularTemporal N i)) := by ring
      _ ≤ 4 / 5 * (1 / 2) := mul_le_mul hs hinv (by positivity) (by norm_num)
      _ = _ := by norm_num
  have he₂ : e ^ 2 ≤ 4 / 25 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg e) he₁ 2).trans_eq (by norm_num)
  have hsq : frameChartPlanarNorm (s • incidentVelocity N Λ i) ^ 2 ≤ 2 ^ 2 := by
    change ‖(!₂[(s • incidentVelocity N Λ i).1, (s • incidentVelocity N Λ i).2] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ _
    rw [frameChart_pair_norm_sq, hform]
    rw [planarNormSq] at h₂
    calc (e * z.1) ^ 2 + (e * z.2) ^ 2 = e ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
      _ ≤ 4 / 25 * 20 := mul_le_mul he₂ h₂ (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero).mp hsq

/-- At the points of `𝒪`, for `d ≥ 60` and `κ ≥ 1 - 4 / (5 Λ)`, a wave with a nonzero amplitude at the foot of
its characteristic has moved by more than two units, so `κ - 1 > 4 / (5 Λ)`. -/
theorem SeedTaperHistory.outerPhaseExpand_move_of_far (H : SeedTaperHistory hN hΛ aStar d r) (hd : 60 ≤ d)
    (u : H.Index) {n : UnitSphere} (hn : n ∈ outerSlowCenters (H.packet u)) {κ : ℝ}
    (hκ : 1 - 4 / (5 * Λ) ≤ κ) {k : Fin (H.packet u).count}
    (hk : dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius)
    {i : AngularIndex N} (hamp : outerPhaseExpandAmplitude N Λ ((H.packet u).envelope k) i κ
      (frameProjection ((H.packet u).centers k) (u.radius • (n : Space))) ≠ 0) :
    4 / (5 * Λ) < κ - 1 := by
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ₁
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hD : 0 < u.packetScale := (by norm_num : (0 : ℝ) < 20).trans_le (H.scales u).twenty_le
  have hchart := InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper
    (H.packet u) k n hk
  have hy : frameChartPlanarNorm (frameProjection ((H.packet u).centers k) (u.radius • (n : Space))) ≤
      5 * u.packetScale := by
    refine (frameChart_planarNorm_le_chord ((H.packet u).centers k) u.radius _).trans ?_
    rw [hchart, ← smul_sub, norm_smul, Real.norm_of_nonneg hJ.le, ← dist_eq_norm]
    have h₁ := (le_div_iff₀ hJ).mp hk
    linarith only [h₁, hD]
  have hquiet := outerExactQuietAt_of_far (H.packet u) n
    (fun i q hq ↦ outerPhaseExpand_chord_le hJ hd (hn i q hq)) k hy hchart
  by_contra! hcon
  have habs : |κ - 1| * Λ ≤ 4 / 5 := by
    have h₁ : |κ - 1| ≤ 4 / (5 * (Λ : ℝ)) := abs_le.mpr ⟨by linarith only [hκ], hcon⟩
    calc |κ - 1| * (Λ : ℝ) ≤ 4 / (5 * (Λ : ℝ)) * (Λ : ℝ) := mul_le_mul_of_nonneg_right h₁ hΛ₀.le
      _ = _ := by field_simp
  have h₂ := hquiet.sub_notMem (outerPhaseExpand_displacement_le hN₁ i habs)
  refine hamp ?_
  rw [outerPhaseExpandAmplitude, incidentAmplitude, image_eq_zero_of_notMem_tsupport h₂, mul_zero,
    zero_div]

/-- At the points of `𝒪`, for `d ≥ 60` and `κ ≥ 1 - 4 / (5 Λ)`, only waves with the factor
`exp (-Λ / 320)` are seen. -/
theorem SeedTaperHistory.outerPhaseExpandSeen_of_far (H : SeedTaperHistory hN hΛ aStar d r) (hd : 60 ≤ d)
    (u : H.Index) {n : UnitSphere} (hn : n ∈ outerSlowCenters (H.packet u)) {κ : ℝ}
    (hκ : 1 - 4 / (5 * Λ) ≤ κ) :
    H.OuterPhaseExpandSeen u κ (Real.exp (-((Λ : ℝ) / 320))) n := by
  intro k hk i hamp
  have hN₁ : 1 ≤ N := hN
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by norm_num : 0 < 4).trans_le hΛ)
  have hmove := H.outerPhaseExpand_move_of_far hd u hn hκ hk hamp
  have hb := (angular_damping_bounds hN₁ (Λ : ℝ) i).1
  have h₁ : (Λ : ℝ) / 320 ≤ angularDamping N Λ i * (κ - 1) := by
    calc (Λ : ℝ) / 320 = (Λ : ℝ) ^ 2 / 256 * (4 / (5 * Λ)) := by
          field_simp
          norm_num
      _ ≤ _ := mul_le_mul hb hmove.le (by positivity) ((by positivity : (0 : ℝ) ≤ (Λ : ℝ) ^ 2 / 256).trans hb)
  have h₂ : Real.exp (-angularDamping N Λ i * (κ - 1)) ≤ Real.exp (-((Λ : ℝ) / 320)) :=
    Real.exp_le_exp.mpr (by linarith only [h₁])
  linarith only [h₂, Real.exp_pos (-((Λ : ℝ) / 320))]

/-- At the points of `𝒪`, for `d ≥ 60` and `|κ - 1| ≤ 4 / (5 Λ)`, no wave is seen. -/
theorem SeedTaperHistory.outerPhaseExpandSeen_zero (H : SeedTaperHistory hN hΛ aStar d r) (hd : 60 ≤ d)
    (u : H.Index) {n : UnitSphere} (hn : n ∈ outerSlowCenters (H.packet u)) {κ : ℝ}
    (hκ : 1 - 4 / (5 * Λ) ≤ κ) (hκ' : κ - 1 ≤ 4 / (5 * Λ)) : H.OuterPhaseExpandSeen u κ 0 n :=
  fun _ hk _ hamp ↦ absurd (H.outerPhaseExpand_move_of_far hd u hn hκ hk hamp) (not_lt.mpr hκ')

end NLW

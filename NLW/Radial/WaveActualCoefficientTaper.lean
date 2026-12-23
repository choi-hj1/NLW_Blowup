module

public import NLW.Radial.WaveActualCoefficientRadial
public import NLW.Radial.WavePacketActualSupport
public import NLW.Radial.WavePacketActualRegion

import all NLW.Radial.WavePacketActualCutoff
import all NLW.Radial.WavePacketActualSupport
import NLW.Angular.InwardRadialTaper
import all NLW.Angular.FrameChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The taper of a chart for the actual left cutoff

Lemma 6.2. The taper of a chart is `χ(κ) χ_K(κ)` times a function of the position in the chart which
is one for `|z| ≤ 3 d` and vanishes for `|z| ≥ 4 d`. The cutoff `χ` is the one of the large
coefficient.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The planar function which is one on the disk of radius `3` and vanishes outside radius `4`. -/
@[expose] noncomputable def waveActualBump : ContDiffBump (0 : Plane) :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- The taper `χ(κ) χ_K(κ)` with `κ = 1 + ε x`, times the planar function of `z / d`. -/
@[expose] noncomputable def waveActualTaper (ε K d : ℝ) (y : Space) : ℝ :=
  waveActualLeft ε (1 + ε * y 0) * inwardRadialCutoff ((1 + ε * y 0) / K) *
    waveActualBump (d⁻¹ • wavePacketAngular y)

private theorem taper_eq_ramps {ε : ℝ} (hε : 0 < ε) (K d : ℝ) : waveActualTaper ε K d =
    ramps waveActualBump (4 * ε ^ (7 / 8 : ℝ)) 3 (-(4 * ε / K)) (2 - 4 / K) d := by
  funext y
  rw [waveActualTaper, ramps, waveActualLeft_scaled hε, waveActualRight_scaled]

/-- For `0 < ε ≤ 1`, `K ≥ 1`, `d > 0` and `d⁻¹ ≤ ε^(7/8)`, the taper satisfies the conditions of
the wave test with a numerical constant. -/
theorem exists_isWavePacketTaper_waveActual : ∃ A ≥ (0 : ℝ), ∀ {ε K d : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
    1 ≤ K → 0 < d → d⁻¹ ≤ ε ^ (7 / 8 : ℝ) →
      IsWavePacketTaper A ε K d (waveActualTaper ε K d) := by
  obtain ⟨A, hA, h⟩ := ramps_jets waveActualBump.contDiff waveActualBump.hasCompactSupport 12
  refine ⟨A, hA, fun {ε K d} hε hK hd hdη => ?_⟩
  have hK₀ := zero_lt_one.trans_le hK
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
  have hle : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  have h₁ : 0 ≤ 4 * ε := by linarith only [hε.1]
  have h₂ : |-(4 * ε / K)| ≤ 8 * ε ^ (7 / 8 : ℝ) := by
    rw [abs_neg, abs_of_nonneg (div_nonneg h₁ hK₀.le)]
    exact (div_le_self h₁ hK).trans (by linarith only [hle, hη])
  refine
    { smooth := ?_
      bound := fun y => ?_
      jets := fun n hn y => ?_
      support := ?_ }
  · rw [taper_eq_ramps hε.1]
    exact contDiff_ramps waveActualBump.contDiff _ _ _ _ _
  · rw [taper_eq_ramps hε.1]
    exact abs_ramps_le (fun ζ => ⟨waveActualBump.nonneg, waveActualBump.le_one⟩) _ _ _ _ _ _
  · rw [taper_eq_ramps hε.1]
    exact h hη (by rw [abs_of_nonneg (by positivity)]; linarith only [hη]) h₂ hd
      (hdη.trans (by linarith only [hη])) n hn y
  · have hc := continuous_radius ε
    refine closure_minimal (s := Function.support (waveActualTaper ε K d)) (fun y hy => ?_)
      (((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).inter
        (isClosed_le wavePacketAngular.continuous.norm continuous_const))
    have h₃ := mul_ne_zero_iff.1 hy
    have h₄ := mul_ne_zero_iff.1 h₃.1
    refine ⟨⟨le_of_not_ge fun h₅ => h₄.1 (waveActualLeft_eq_zero hε.1 ?_),
      le_of_not_ge fun h₅ => h₄.2 (inwardRadialCutoff_eq_zero ?_)⟩, ?_⟩
    · have h₆ : 0 ≤ ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
      linarith only [h₅, h₆]
    · rw [le_div_iff₀ hK₀]
      linarith only [h₅]
    · have h₅ : d⁻¹ • wavePacketAngular y ∈ Metric.ball (0 : Plane) 4 :=
        waveActualBump.support_eq ▸ h₃.2
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le),
        inv_mul_lt_iff₀ hd, mul_comm] at h₅
      exact h₅.le

/-- The planar function is one for `|z| ≤ 3 d`. -/
theorem waveActualBump_eq_one {d : ℝ} (hd : 0 < d) {y : Space}
    (h : ‖wavePacketAngular y‖ ≤ 3 * d) : waveActualBump (d⁻¹ • wavePacketAngular y) = 1 := by
  refine waveActualBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le),
    inv_mul_le_iff₀ hd, mul_comm]
  exact h

section Sphere

variable {p w : UnitSphere} {R : ℝ}

/-- The planar norm of the chart coordinates of a point of the sphere. -/
@[expose] noncomputable def waveActualPlanar (p : UnitSphere) (R : ℝ) (w : UnitSphere) : ℝ :=
  ‖(!₂[(frameProjection p (R • (w : Space))).1, (frameProjection p (R • (w : Space))).2] : Plane)‖

/-- The chord distance and the planar distance from the center of a chart. -/
theorem waveActualPlanar_bounds (hR : 0 < R) (p w : UnitSphere) :
    waveActualPlanar p R w ≤ R * dist w p ∧ (0 < sphereFrame p (w : Space) 2 →
      (R * dist w p) ^ 2 ≤ 2 * waveActualPlanar p R w ^ 2) := by
  let t : ℝ := sphereFrame p (w : Space) 2
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hp : ‖(p : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have ht : t = ⟪(w : Space), (p : Space)⟫_ℝ := sphereFrame_vertical_eq_inner p w
  have ht₁ : t ≤ 1 := by
    rw [ht]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [hw, hp, one_mul]
  have hd : dist w p ^ 2 = 2 - 2 * t := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hw, hp, ← ht]
    ring
  have hs := frameProjection_norm_sq_add p (R • (w : Space))
  have h₂ : sphereFrame p (R • (w : Space)) 2 = R * t := by
    rw [map_smul]
    rfl
  rw [h₂, norm_smul, hw, mul_one, Real.norm_of_nonneg hR.le] at hs
  change waveActualPlanar p R w ^ 2 + (R * t) ^ 2 = R ^ 2 at hs
  constructor
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, hd]
    linarith only [hs, mul_nonneg (sq_nonneg R) (sq_nonneg (1 - t)), show R ^ 2 * (2 - 2 * t) =
      R ^ 2 - (R * t) ^ 2 + R ^ 2 * (1 - t) ^ 2 by ring]
  · intro h₀
    have h₃ : 0 ≤ R ^ 2 * ((1 - t) * t) :=
      mul_nonneg (sq_nonneg R) (mul_nonneg (sub_nonneg.2 ht₁) h₀.le)
    rw [mul_pow, hd]
    linarith only [hs, h₃, show R ^ 2 * (2 - 2 * t) = 2 * (R ^ 2 - (R * t) ^ 2) -
      2 * (R ^ 2 * ((1 - t) * t)) by ring]

/-- Points at chord distance less than one are on the hemisphere of the center. -/
theorem waveActual_sphereFrame_pos (h : dist w p < 1) : 0 < sphereFrame p (w : Space) 2 := by
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hp : ‖(p : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hd : dist w p ^ 2 = 2 - 2 * ⟪(w : Space), (p : Space)⟫_ℝ := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hw, hp]
    ring
  have h₁ : dist w p ^ 2 < 1 := pow_lt_one₀ dist_nonneg h two_ne_zero
  rw [sphereFrame_vertical_eq_inner]
  linarith only [hd, h₁]

theorem waveActual_mem_region_iff {r : ℝ} : w ∈ wavePacketRegion p R r ↔
    0 < sphereFrame p (w : Space) 2 ∧ waveActualPlanar p R w < r := Iff.rfl

theorem waveActual_norm_angular_coordinates (p : UnitSphere) (R x : ℝ) (w : UnitSphere) :
    ‖wavePacketAngular (wavePacketCoordinates p R (w, x))‖ = waveActualPlanar p R w := by
  have h : wavePacketAngular (wavePacketCoordinates p R (w, x)) =
      (!₂[(frameProjection p (R • (w : Space))).1, (frameProjection p (R • (w : Space))).2] :
        Plane) := by
    ext j
    fin_cases j <;> rfl
  rw [h, waveActualPlanar]

end Sphere

end NLW

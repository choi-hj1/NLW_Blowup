module

public import NLW.Acoustic.TiltedTimeRadii
import all NLW.Acoustic.OutwardFoliationConstraint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Straightening the tilted levels along the rays

(4.8), Lemma 6.5 and Theorem 3(i). The levels of a time function `τ` with the geometry `TiltedRadii`
are graphs over the spheres. The map `(θ, y) ↦ (θ, √τ(θ, y) y / ‖y‖)` carries them to the round
spheres. Along every ray `τ` is strictly increasing beyond the radius `ρ₀`, so the map is a
bijection from the region `τ > b` to the region `‖y‖ ^ 2 > b`, for a level `b` slightly below the
initial level `a`. This module contains the map, its inverse and their algebra; regularity is in
`TiltedShiftedStraighten`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The factor `√τ / ‖y‖` of the straightening map. -/
@[expose] def tiltedShiftedScale (τ : Slow → ℝ) (z : Slow) : ℝ := √(τ z) * ‖z.2‖⁻¹

/-- The straightening map: the angles and the direction are kept and the
radius is replaced by `√τ`. -/
@[expose] def tiltedShiftedMap (τ : Slow → ℝ) (z : Slow) : Slow :=
  (z.1, tiltedShiftedScale τ z • z.2)

/-- The radius beyond `ρ₀` at which `τ` takes the value `‖w.2‖ ^ 2` on the ray
through `w`. It is meaningful only when such a radius exists. -/
@[expose] def tiltedShiftedRadius (τ : Slow → ℝ) (ρ₀ : ℝ) (w : Slow) : ℝ :=
  Classical.epsilon fun r ↦ ρ₀ ≤ r ∧ τ (w.1, r • ‖w.2‖⁻¹ • w.2) = ‖w.2‖ ^ 2

/-- The inverse of the straightening map. It is an inverse only on its valid
level region `‖w.2‖ ^ 2 > b`, for a level `b` slightly below `a`. -/
@[expose] def tiltedShiftedInverse (τ : Slow → ℝ) (ρ₀ : ℝ) (w : Slow) : Slow :=
  (w.1, tiltedShiftedRadius τ ρ₀ w • ‖w.2‖⁻¹ • w.2)

private theorem tiltedShifted_norm_unit {y : Space} (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private theorem tiltedShifted_unit_smul {c : ℝ} (hc : 0 < c) (y : Space) :
    ‖c • y‖⁻¹ • c • y = ‖y‖⁻¹ • y := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- The norm of the straightened point is `√τ`. -/
theorem norm_tiltedShiftedMap {τ : Slow → ℝ} {z : Slow} (hz : z.2 ≠ 0) :
    ‖(tiltedShiftedMap τ z).2‖ = √(τ z) := by
  change ‖(√(τ z) * ‖z.2‖⁻¹) • z.2‖ = _
  rw [mul_smul, norm_smul, tiltedShifted_norm_unit hz, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Below a positive level the straightened point lies in the corresponding
ball, also on the axis and where `τ` is not positive. -/
theorem norm_tiltedShiftedMap_le {τ : Slow → ℝ} (z : Slow) :
    ‖(tiltedShiftedMap τ z).2‖ ≤ √(τ z) := by
  by_cases hz : z.2 = 0
  · simp [tiltedShiftedMap, hz]
  · exact (norm_tiltedShiftedMap hz).le

theorem tiltedShiftedMap_add {τ : Slow → ℝ} {d : Angles} (hτ : Periodic τ (d, 0)) (z : Slow) :
    tiltedShiftedMap τ (z + (d, 0)) = tiltedShiftedMap τ z + (d, 0) := by
  simp only [tiltedShiftedMap, tiltedShiftedScale, hτ z, Prod.snd_add, add_zero, Prod.fst_add,
    Prod.mk_add_mk]

theorem tiltedShiftedInverse_add {τ : Slow → ℝ} {d : Angles} (hτ : Periodic τ (d, 0)) (ρ₀ : ℝ)
    (w : Slow) : tiltedShiftedInverse τ ρ₀ (w + (d, 0)) = tiltedShiftedInverse τ ρ₀ w + (d, 0) := by
  have h (y : Space) : τ (w.1 + d, y) = τ (w.1, y) := by
    simpa only [Prod.mk_add_mk, add_zero] using hτ (w.1, y)
  simp only [tiltedShiftedInverse, tiltedShiftedRadius, Prod.snd_add, add_zero, Prod.fst_add, h,
    Prod.mk_add_mk]

namespace TiltedRadii

variable {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' : ℝ}

/-- Beyond the radius `ρ₀` the time function is strictly increasing on every
ray. -/
theorem strictMonoOn_ray (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (θ : Angles) {u : Space}
    (hu : ‖u‖ = 1) : StrictMonoOn (fun r : ℝ ↦ τ (θ, r • u)) (Ici ρ₀) := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ ↦ τ (θ, r • u)) (fderiv ℝ τ (θ, r • u) (0, u)) r := by
    have h₁ : HasDerivAt (fun r : ℝ ↦ ((θ, r • u) : Slow)) (0, u) r := by
      simpa only [one_smul] using (hasDerivAt_const r θ).prodMk
        ((hasDerivAt_id' r).smul_const u)
    exact ((H.smooth.differentiable (by simp)) (θ, r • u)).hasFDerivAt.comp_hasDerivAt r h₁
  refine strictMonoOn_of_deriv_pos (convex_Ici ρ₀)
    (fun r _ ↦ (hd r).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ici] at hr
  have hr0 : 0 < r := hρ₀.trans hr
  rw [(hd r).deriv]
  have h := H.radial (θ, r • u) (by
    change ρ₀ ≤ ‖r • u‖
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le]
    exact (le_of_lt hr))
  have he : ((0, r • u) : Slow) = r • ((0, u) : Slow) := by simp
  change 0 < fderiv ℝ τ (θ, r • u) (0, r • u) at h
  rw [he, map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h hr0.le

/-- The time function stays below a level `b < a` on the ball of radius
`ρ₀`. -/
theorem exists_level (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') :
    ∃ b, 0 < b ∧ b < a ∧ ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  obtain ⟨x, hx, hmax⟩ := (outwardFoliation_isCompact_shell 0 ρ₀).exists_isMaxOn
    ⟨((0, 0), 0), ⟨⟨by simp, by simp⟩, by simp [hρ₀.le]⟩⟩ H.smooth.continuous.continuousOn
  have hxa : max (τ x) 0 < a := max_lt (H.inside x hx.2.2) H.levels.1
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hxa
  refine ⟨b, (le_max_right _ _).trans_lt hb₁, hb₂, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hwz, he⟩ := outwardFoliation_reduce z
  rw [he τ H.periodic₁ H.periodic₂]
  exact ((isMaxOn_iff.mp hmax w ⟨hw.1, norm_nonneg _, by rwa [hwz]⟩).trans
    (le_max_left _ _)).trans_lt hb₁

/-- Every value above the level `b` is taken on every ray beyond `ρ₀`. -/
theorem exists_radius (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {b : ℝ}
    (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) (θ : Angles) {u : Space} (hu : ‖u‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) (hbs : b ≤ s ^ 2) : ∃ r, ρ₀ ≤ r ∧ τ (θ, r • u) = s ^ 2 := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hn {r : ℝ} (hr : 0 ≤ r) : ‖((θ, r • u) : Slow).2‖ = r := by
    change ‖r • u‖ = r
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  let r₁ : ℝ := max ρ₀ (max σ s)
  have hr₁ : ρ₀ ≤ r₁ := le_max_left _ _
  have h₁ : s ^ 2 ≤ τ (θ, r₁ • u) := by
    have hσ : σ ≤ r₁ := (le_max_left _ _).trans (le_max_right _ _)
    rw [H.sphere _ (by rw [hn (hρ₀.le.trans hr₁)]; exact hσ), hn (hρ₀.le.trans hr₁)]
    exact pow_le_pow_left₀ hs ((le_max_right _ _).trans (le_max_right _ _)) 2
  have hc : Continuous fun r : ℝ ↦ τ (θ, r • u) := H.smooth.continuous.comp (by fun_prop)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hr₁ hc.continuousOn
    ⟨(hb _ (hn hρ₀.le).le).le.trans hbs, h₁⟩
  exact ⟨r, hr.1, he⟩

/-- Beyond the radius `ρ₀` the inverse map undoes the straightening. -/
theorem inverse_map (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {z : Slow} (hz : ρ₀ ≤ ‖z.2‖)
    (hτ : 0 < τ z) : tiltedShiftedInverse τ ρ₀ (tiltedShiftedMap τ z) = z := by
  have hz0 : z.2 ≠ 0 := norm_pos_iff.mp ((H.radii.1.trans H.radii.2.1).trans_le hz)
  have hq : 0 < tiltedShiftedScale τ z :=
    mul_pos (Real.sqrt_pos.mpr hτ) (inv_pos.mpr (norm_pos_iff.mpr hz0))
  have hu : ‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2 = ‖z.2‖⁻¹ • z.2 :=
    tiltedShifted_unit_smul hq z.2
  have hzz : ‖z.2‖ • ‖z.2‖⁻¹ • z.2 = z.2 := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
  have hP : ρ₀ ≤ ‖z.2‖ ∧ τ ((tiltedShiftedMap τ z).1, ‖z.2‖ •
      ‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2) =
        ‖(tiltedShiftedMap τ z).2‖ ^ 2 := by
    rw [hu, hzz, norm_tiltedShiftedMap hz0, Real.sq_sqrt hτ.le]
    exact ⟨hz, rfl⟩
  have h : ρ₀ ≤ tiltedShiftedRadius τ ρ₀ (tiltedShiftedMap τ z) ∧ τ ((tiltedShiftedMap τ z).1,
      tiltedShiftedRadius τ ρ₀ (tiltedShiftedMap τ z) •
        ‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2) =
          ‖(tiltedShiftedMap τ z).2‖ ^ 2 :=
    Classical.epsilon_spec (p := fun r ↦ ρ₀ ≤ r ∧ τ ((tiltedShiftedMap τ z).1,
      r • ‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2) =
        ‖(tiltedShiftedMap τ z).2‖ ^ 2) ⟨_, hP⟩
  have hr : tiltedShiftedRadius τ ρ₀ (tiltedShiftedMap τ z) = ‖z.2‖ := by
    refine (H.strictMonoOn_ray z.1 (tiltedShifted_norm_unit hz0)).injOn h.1 hP.1 ?_
    have h' := h.2.trans hP.2.symm
    rw [hu] at h'
    exact h'
  refine Prod.ext rfl ?_
  change tiltedShiftedRadius τ ρ₀ (tiltedShiftedMap τ z) • _ = z.2
  rw [hr, hu, hzz]

/-- Above the level `b` the inverse map lands beyond `ρ₀`, on the level of `τ`
prescribed by the norm. -/
theorem inverse_spec (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) {w : Slow} (hw : b ≤ ‖w.2‖ ^ 2) :
    ρ₀ < ‖(tiltedShiftedInverse τ ρ₀ w).2‖ ∧ τ (tiltedShiftedInverse τ ρ₀ w) = ‖w.2‖ ^ 2 := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hw0 : w.2 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hw
    linarith [zero_pow (M₀ := ℝ) two_ne_zero]
  have h := Classical.epsilon_spec
    (H.exists_radius hb w.1 (tiltedShifted_norm_unit hw0) (norm_nonneg w.2) hw)
  have hτ : τ (tiltedShiftedInverse τ ρ₀ w) = ‖w.2‖ ^ 2 := h.2
  refine ⟨lt_of_not_ge fun hle ↦ ?_, hτ⟩
  exact absurd (hb _ hle) (not_lt.mpr (hτ ▸ hw))

/-- Above the level `b` the straightening undoes the inverse map. -/
theorem map_inverse (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) {w : Slow} (hw : b ≤ ‖w.2‖ ^ 2) :
    tiltedShiftedMap τ (tiltedShiftedInverse τ ρ₀ w) = w := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hw0 : w.2 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hw
    linarith [zero_pow (M₀ := ℝ) two_ne_zero]
  have h := Classical.epsilon_spec
    (H.exists_radius hb w.1 (tiltedShifted_norm_unit hw0) (norm_nonneg w.2) hw)
  have hr : 0 < tiltedShiftedRadius τ ρ₀ w := hρ₀.trans_le h.1
  refine Prod.ext rfl ?_
  change (√(τ (tiltedShiftedInverse τ ρ₀ w)) * ‖(tiltedShiftedInverse τ ρ₀ w).2‖⁻¹) •
    (tiltedShiftedInverse τ ρ₀ w).2 = w.2
  rw [(H.inverse_spec hb0 hb hw).2, Real.sqrt_sq (norm_nonneg _), mul_smul]
  change ‖w.2‖ • ‖tiltedShiftedRadius τ ρ₀ w • ‖w.2‖⁻¹ • w.2‖⁻¹ •
    tiltedShiftedRadius τ ρ₀ w • ‖w.2‖⁻¹ • w.2 = w.2
  rw [tiltedShifted_unit_smul hr, tiltedShifted_norm_unit hw0, inv_one, one_smul, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]

/-- A point outside the ball of radius `T ≥ σ` has time larger than `T ^ 2`. -/
theorem sq_lt_of_lt_norm (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {T : ℝ} (hT : σ ≤ T) {z : Slow}
    (hz : T < ‖z.2‖) : T ^ 2 < τ z := by
  rw [H.sphere z (hT.trans hz.le)]
  exact pow_lt_pow_left₀ hz (H.radii.2.2.2.2.2.1.le.trans hT) two_ne_zero

/-- A point with `ρ₀ ≤ ‖z.2‖ ≤ T`, where `T ≥ σ`, has time at most `T ^ 2`. -/
theorem le_sq_of_norm_le (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {T : ℝ} (hT : σ ≤ T)
    {z : Slow} (hρz : ρ₀ ≤ ‖z.2‖) (hz : ‖z.2‖ ≤ T) : τ z ≤ T ^ 2 := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hz0 : z.2 ≠ 0 := norm_pos_iff.mp (hρ₀.trans_le hρz)
  have h := (H.strictMonoOn_ray z.1 (tiltedShifted_norm_unit hz0)).monotoneOn hρz
    (hρz.trans hz) hz
  have hzz : ‖z.2‖ • ‖z.2‖⁻¹ • z.2 = z.2 := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hz
  have hn : ‖((z.1, T • ‖z.2‖⁻¹ • z.2) : Slow).2‖ = T := by
    change ‖T • ‖z.2‖⁻¹ • z.2‖ = T
    rw [norm_smul, tiltedShifted_norm_unit hz0, mul_one, Real.norm_of_nonneg hT0]
  rw [hzz] at h
  refine h.trans_eq ?_
  rw [H.sphere _ (by rw [hn]; exact hT), hn]

end TiltedRadii

end NLW

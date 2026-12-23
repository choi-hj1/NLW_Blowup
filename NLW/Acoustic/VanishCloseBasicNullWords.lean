module

public import NLW.Acoustic.VanishCloseBasicNullWord

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The derivatives of the cut test

Lemma 8.8. For a test `v` and its cut `v'` the five derivatives of order at most two with at most
one time derivative satisfy the bounds of `BasicNullWord` with a common constant. For the second
time derivative there is no coefficient, so the difference with the cut of the derivative is bounded
directly.

* `BasicNullPair.word_self`, `word_spatial`, `word_time`, `word_spatial_spatial`, `word_spatial_time`.
* `BasicNullPair.time_time`: the second time derivative.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier

/-- Differentiation of a symbol at the moving scale. -/
private theorem hasDerivAt_symbol {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (h δ t : ℝ) (ξ : Space) :
    HasDerivAt (fun s ↦ f (carrierScale h δ s • ξ))
      (-δ * fderiv ℝ f (carrierScale h δ t • ξ) (carrierScale h δ t • ξ)) t := by
  have hH : HasDerivAt (carrierScale h δ) (-δ * carrierScale h δ t) t := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ -δ * s) (-δ) t := by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    have h₂ := (h₁.exp).const_mul h
    refine h₂.congr_deriv ?_
    simp only [carrierScale]
    ring
  have h₃ := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hH.smul_const ξ))
  refine h₃.congr_deriv ?_
  rw [mul_smul, map_smul, Complex.real_smul]
  push_cast
  ring

/-- A spatial derivative of a word costs a factor of the bracket. -/
private theorem norm_spatial_le {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (i : Fin 3)
    (p : ST) : ‖Fo (scalarSpatialDeriv i w) p‖ ≤ scalarBracketFrequency p.2 * ‖Fo w p‖ := by
  rw [basicNull_fourier_spatialDeriv hw hc, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul_of_nonneg_right (coordinate_le_bracketFrequency p.2 i) (norm_nonneg _)

namespace BasicNullPair

variable {m : Space → ℂ} {B h δ : ℝ} {v v' : CT → ℂ} (S : BasicNullPair m B h δ v v')

include S

theorem carrier_pos (t : ℝ) : 0 < carrierScale h δ t := mul_pos S.scale_pos (Real.exp_pos _)

theorem carrier_le_one {t : ℝ} (ht : 0 < t) : carrierScale h δ t ≤ 1 :=
  (carrierScale_mem_Icc S.scale_pos.le S.damping ht.le).2.trans S.scale_le

theorem const_nonneg : 0 ≤ B := by
  have h := (norm_nonneg _).trans (S.symbol.small (EuclideanSpace.single 0 1))
  simpa using h

theorem density_nonneg (p : ST) : 0 ≤ basicNullDensity (carrierScale h δ) v p := by
  have h₁ := S.carrier_pos p.1
  have h₂ := one_le_bracketFrequency p.2
  unfold basicNullDensity
  positivity

/-- The time derivative of the cut. -/
theorem fourier_time (t : ℝ) (ξ : Space) :
    Fo (scalarTimeDeriv v') (t, ξ) = m (carrierScale h δ t • ξ) * Fo (scalarTimeDeriv v) (t, ξ) -
      δ * fderiv ℝ m (carrierScale h δ t • ξ) (carrierScale h δ t • ξ) * Fo v (t, ξ) := by
  have h₁ := hasDerivAt_scalarSpatialFourier_time S.smooth' S.compact' t ξ
  have h₂ := (hasDerivAt_symbol S.symbol.smooth h δ t ξ).mul
    (hasDerivAt_scalarSpatialFourier_time S.smooth S.compact t ξ)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun s ↦ S.fourier s ξ))
  rw [h₃]
  ring

/-- The second time derivative of the cut. -/
theorem fourier_time_time (t : ℝ) (ξ : Space) :
    Fo (scalarTimeDeriv (scalarTimeDeriv v')) (t, ξ) =
      m (carrierScale h δ t • ξ) * Fo (scalarTimeDeriv (scalarTimeDeriv v)) (t, ξ) -
        2 * δ * fderiv ℝ m (carrierScale h δ t • ξ) (carrierScale h δ t • ξ) *
          Fo (scalarTimeDeriv v) (t, ξ) +
        δ ^ 2 * fderiv ℝ (fun y ↦ fderiv ℝ m y y) (carrierScale h δ t • ξ) (carrierScale h δ t • ξ) *
          Fo v (t, ξ) := by
  have hm₁ : ContDiff ℝ ∞ fun y ↦ fderiv ℝ m y y :=
    (S.symbol.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hv := basicNull_smooth_time S.smooth
  have hvc := basicNull_compact_time S.compact
  have h₁ := hasDerivAt_scalarSpatialFourier_time (basicNull_smooth_time S.smooth')
    (basicNull_compact_time S.compact') t ξ
  have h₂ := (hasDerivAt_symbol S.symbol.smooth h δ t ξ).mul
    (hasDerivAt_scalarSpatialFourier_time hv hvc t ξ)
  have h₃ := (((hasDerivAt_symbol hm₁ h δ t ξ).const_mul (δ : ℂ)).mul
    (hasDerivAt_scalarSpatialFourier_time S.smooth S.compact t ξ))
  have h₄ := h₁.unique ((h₂.sub h₃).congr_of_eventuallyEq (.of_forall fun s ↦ S.fourier_time s ξ))
  rw [h₄]
  ring

/-- The radial derivatives of the symbol against the bracket. -/
theorem radial_le (t : ℝ) (ξ : Space) {f : Space → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ B * (‖x‖ / (1 + ‖x‖))) :
    ‖f (carrierScale h δ t • ξ)‖ ≤ B * min 1 (carrierScale h δ t * scalarBracketFrequency ξ) := by
  have hH := S.carrier_pos t
  refine (hf _).trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) S.const_nonneg)
  · rw [div_le_one (by positivity)]
    linarith only
  · rw [norm_smul, Real.norm_of_nonneg hH.le]
    exact (div_le_self (by positivity) (by linarith only [mul_nonneg hH.le (norm_nonneg ξ)])).trans
      (mul_le_mul_of_nonneg_left (norm_le_bracketFrequency ξ) hH.le)

theorem word_self : BasicNullWord m (carrierScale h δ) (basicNullDensity (carrierScale h δ) v) B (8 + δ) v v' := by
  have hδ := S.damping
  refine ⟨S.smooth, S.compact, S.smooth', S.compact', fun t ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · rw [S.fourier, sub_self, norm_zero]
    have := S.density_nonneg (t, ξ)
    have := S.const_nonneg
    positivity
  · have hQ := S.density_nonneg (t, ξ)
    rcases le_or_gt t 0 with ht | ht
    · rw [(S.time t ht ξ).1, norm_zero, mul_zero]
      positivity
    · have hw := (basicNullWeight_le (S.carrier_pos t) (S.carrier_le_one ht) ξ).1.trans (S.carrier_le_one ht)
      have hJ := one_le_bracketFrequency ξ
      have hH := S.carrier_pos t
      calc _ ≤ 1 * ‖Fo v (t, ξ)‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ ≤ scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
        _ ≤ 1 * basicNullDensity (carrierScale h δ) v (t, ξ) := by
          rw [one_mul]
          exact le_add_of_nonneg_right (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hQ

theorem word_spatial (i : Fin 3) : BasicNullWord m (carrierScale h δ) (basicNullDensity (carrierScale h δ) v) B
    (8 + δ) (scalarSpatialDeriv i v) (scalarSpatialDeriv i v') := by
  have hδ := S.damping
  refine ⟨basicNull_smooth_spatial S.smooth i, basicNull_compact_spatial S.compact i,
    basicNull_smooth_spatial S.smooth' i, basicNull_compact_spatial S.compact' i, fun t ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · rw [basicNull_fourier_spatialDeriv S.smooth' S.compact', basicNull_fourier_spatialDeriv S.smooth S.compact,
      S.fourier, show ∀ a b c : ℂ, a * (b * c) - b * (a * c) = 0 from fun _ _ _ ↦ by ring, norm_zero]
    have := S.density_nonneg (t, ξ)
    have := S.const_nonneg
    positivity
  · have hQ := S.density_nonneg (t, ξ)
    have hn := norm_spatial_le S.smooth S.compact i (t, ξ)
    rcases le_or_gt t 0 with ht | ht
    · rw [(S.time t ht ξ).1, norm_zero, mul_zero] at hn
      rw [le_antisymm hn (norm_nonneg _), mul_zero]
      positivity
    · have hw := (basicNullWeight_le (S.carrier_pos t) (S.carrier_le_one ht) ξ).1.trans (S.carrier_le_one ht)
      have hJ := one_le_bracketFrequency ξ
      have hH := S.carrier_pos t
      calc _ ≤ 1 * (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖) := mul_le_mul hw hn (norm_nonneg _) zero_le_one
        _ ≤ 1 * basicNullDensity (carrierScale h δ) v (t, ξ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) zero_le_one
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hQ

theorem word_spatial_spatial (i j : Fin 3) : BasicNullWord m (carrierScale h δ)
    (basicNullDensity (carrierScale h δ) v) B (8 + δ) (scalarSpatialDeriv i (scalarSpatialDeriv j v))
      (scalarSpatialDeriv i (scalarSpatialDeriv j v')) := by
  have hδ := S.damping
  have hs := basicNull_smooth_spatial S.smooth j
  have hc := basicNull_compact_spatial S.compact j
  have hs' := basicNull_smooth_spatial S.smooth' j
  have hc' := basicNull_compact_spatial S.compact' j
  refine ⟨basicNull_smooth_spatial hs i, basicNull_compact_spatial hc i,
    basicNull_smooth_spatial hs' i, basicNull_compact_spatial hc' i, fun t ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · rw [basicNull_fourier_spatialDeriv hs' hc', basicNull_fourier_spatialDeriv hs hc,
      basicNull_fourier_spatialDeriv S.smooth' S.compact', basicNull_fourier_spatialDeriv S.smooth S.compact,
      S.fourier, show ∀ a d b c : ℂ, a * (d * (b * c)) - b * (a * (d * c)) = 0 from fun _ _ _ _ ↦ by ring,
      norm_zero]
    have := S.density_nonneg (t, ξ)
    have := S.const_nonneg
    positivity
  · have hQ := S.density_nonneg (t, ξ)
    have hJ := one_le_bracketFrequency ξ
    have hn : ‖Fo (scalarSpatialDeriv i (scalarSpatialDeriv j v)) (t, ξ)‖ ≤
        scalarBracketFrequency ξ * (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖) :=
      (norm_spatial_le hs hc i (t, ξ)).trans (mul_le_mul_of_nonneg_left
        (norm_spatial_le S.smooth S.compact j (t, ξ)) (zero_le_one.trans hJ))
    rcases le_or_gt t 0 with ht | ht
    · rw [(S.time t ht ξ).1, norm_zero, mul_zero, mul_zero] at hn
      rw [le_antisymm hn (norm_nonneg _), mul_zero]
      positivity
    · have hw := (basicNullWeight_le (S.carrier_pos t) (S.carrier_le_one ht) ξ).2
      have hw₁ := hw.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 8))
      have hH := S.carrier_pos t
      calc _ ≤ basicNullWeight (carrierScale h δ t) ξ *
            (scalarBracketFrequency ξ * (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖)) :=
          mul_le_mul_of_nonneg_left hn (basicNullWeight_nonneg hH.le ξ)
        _ = basicNullWeight (carrierScale h δ t) ξ * scalarBracketFrequency ξ *
            (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖) := by ring
        _ ≤ 8 * 1 * (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖) :=
          mul_le_mul_of_nonneg_right hw₁ (by positivity)
        _ ≤ 8 * 1 * basicNullDensity (carrierScale h δ) v (t, ξ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hQ

/-- The time derivative of the cut differs from the cut of the time derivative by `δ B ‖v̂‖`. -/
theorem norm_time_sub_le (t : ℝ) (ξ : Space) :
    ‖Fo (scalarTimeDeriv v') (t, ξ) - m (carrierScale h δ t • ξ) * Fo (scalarTimeDeriv v) (t, ξ)‖ ≤
      δ * (B * ‖Fo v (t, ξ)‖) := by
  have hδ := S.damping
  have hB := S.const_nonneg
  rw [S.fourier_time, sub_sub_cancel_left, norm_neg]
  rcases le_or_gt t 0 with ht | ht
  · rw [(S.time t ht ξ).1, mul_zero, norm_zero, mul_zero, mul_zero]
  · have hr := (S.radial_le t ξ S.symbol.radial).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ, mul_assoc]
    rw [mul_one] at hr
    gcongr

theorem word_time : BasicNullWord m (carrierScale h δ) (basicNullDensity (carrierScale h δ) v) B
    (8 + δ) (scalarTimeDeriv v) (scalarTimeDeriv v') := by
  have hδ := S.damping
  have hB := S.const_nonneg
  refine ⟨basicNull_smooth_time S.smooth, basicNull_compact_time S.compact,
    basicNull_smooth_time S.smooth', basicNull_compact_time S.compact', fun t ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · have hQ := S.density_nonneg (t, ξ)
    have hJ := one_le_bracketFrequency ξ
    have hH := S.carrier_pos t
    refine (S.norm_time_sub_le t ξ).trans ?_
    have h₁ : ‖Fo v (t, ξ)‖ ≤ basicNullDensity (carrierScale h δ) v (t, ξ) :=
      (le_mul_of_one_le_left (norm_nonneg _) hJ).trans (le_add_of_nonneg_right (by positivity))
    refine mul_le_mul (by linarith only) (mul_le_mul_of_nonneg_left h₁ hB) (by positivity) (by positivity)
  · have hQ := S.density_nonneg (t, ξ)
    rcases le_or_gt t 0 with ht | ht
    · rw [(S.time t ht ξ).2, norm_zero, mul_zero]
      positivity
    · have hH := S.carrier_pos t
      have hH₁ := S.carrier_le_one ht
      have hJ := one_le_bracketFrequency ξ
      have hw : basicNullWeight (carrierScale h δ t) ξ ≤
          min 1 (carrierScale h δ t * scalarBracketFrequency ξ) :=
        (basicNullWeight_le hH hH₁ ξ).1.trans (le_min hH₁ (le_mul_of_one_le_right hH.le hJ))
      calc _ ≤ min 1 (carrierScale h δ t * scalarBracketFrequency ξ) * ‖Fo (scalarTimeDeriv v) (t, ξ)‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ ≤ 1 * basicNullDensity (carrierScale h δ) v (t, ξ) := by
          rw [one_mul]
          exact le_add_of_nonneg_left (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hQ

theorem word_spatial_time (i : Fin 3) : BasicNullWord m (carrierScale h δ)
    (basicNullDensity (carrierScale h δ) v) B (8 + δ) (scalarSpatialDeriv i (scalarTimeDeriv v))
      (scalarSpatialDeriv i (scalarTimeDeriv v')) := by
  have hδ := S.damping
  have hB := S.const_nonneg
  have hs := basicNull_smooth_time S.smooth
  have hc := basicNull_compact_time S.compact
  have hs' := basicNull_smooth_time S.smooth'
  have hc' := basicNull_compact_time S.compact'
  refine ⟨basicNull_smooth_spatial hs i, basicNull_compact_spatial hc i,
    basicNull_smooth_spatial hs' i, basicNull_compact_spatial hc' i, fun t ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · have hQ := S.density_nonneg (t, ξ)
    have hJ := one_le_bracketFrequency ξ
    have hH := S.carrier_pos t
    rw [basicNull_fourier_spatialDeriv hs' hc', basicNull_fourier_spatialDeriv hs hc,
      show ∀ a x b y : ℂ, a * x - b * (a * y) = a * (x - b * y) from fun _ _ _ _ ↦ by ring, norm_mul]
    have hc₁ : ‖((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I‖ ≤ scalarBracketFrequency ξ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.two_pi_pos]
      exact coordinate_le_bracketFrequency ξ i
    calc _ ≤ scalarBracketFrequency ξ * (δ * (B * ‖Fo v (t, ξ)‖)) :=
          mul_le_mul hc₁ (S.norm_time_sub_le t ξ) (norm_nonneg _) (by positivity)
      _ = δ * (B * (scalarBracketFrequency ξ * ‖Fo v (t, ξ)‖)) := by ring
      _ ≤ (8 + δ) * (B * basicNullDensity (carrierScale h δ) v (t, ξ)) := by
        refine mul_le_mul (by linarith only) (mul_le_mul_of_nonneg_left ?_ hB) (by positivity) (by positivity)
        exact le_add_of_nonneg_right (by positivity)
  · have hQ := S.density_nonneg (t, ξ)
    have hn := norm_spatial_le hs hc i (t, ξ)
    rcases le_or_gt t 0 with ht | ht
    · rw [(S.time t ht ξ).2, norm_zero, mul_zero] at hn
      rw [le_antisymm hn (norm_nonneg _), mul_zero]
      positivity
    · have hw := (basicNullWeight_le (S.carrier_pos t) (S.carrier_le_one ht) ξ).2
      have hH := S.carrier_pos t
      have hJ := one_le_bracketFrequency ξ
      calc _ ≤ basicNullWeight (carrierScale h δ t) ξ *
            (scalarBracketFrequency ξ * ‖Fo (scalarTimeDeriv v) (t, ξ)‖) :=
          mul_le_mul_of_nonneg_left hn (basicNullWeight_nonneg hH.le ξ)
        _ = basicNullWeight (carrierScale h δ t) ξ * scalarBracketFrequency ξ *
            ‖Fo (scalarTimeDeriv v) (t, ξ)‖ := by ring
        _ ≤ 8 * min 1 (carrierScale h δ t * scalarBracketFrequency ξ) * ‖Fo (scalarTimeDeriv v) (t, ξ)‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ ≤ 8 * basicNullDensity (carrierScale h δ) v (t, ξ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hQ

/-- The second time derivative of the cut and the cut of the second time derivative. -/
theorem time_time (t : ℝ) (ξ : Space) :
    ‖Fo (scalarTimeDeriv (scalarTimeDeriv v')) (t, ξ) -
        m (carrierScale h δ t • ξ) * Fo (scalarTimeDeriv (scalarTimeDeriv v)) (t, ξ)‖ ≤
      (2 * δ + δ ^ 2) * (B * basicNullDensity (carrierScale h δ) v (t, ξ)) := by
  have hδ := S.damping
  have hB := S.const_nonneg
  have hQ := S.density_nonneg (t, ξ)
  rw [S.fourier_time_time, sub_add, sub_sub_cancel_left, norm_neg]
  rcases le_or_gt t 0 with ht | ht
  · rw [(S.time t ht ξ).1, (S.time t ht ξ).2, mul_zero, mul_zero, sub_zero, norm_zero]
    positivity
  · have hJ := one_le_bracketFrequency ξ
    have hH := S.carrier_pos t
    have h₁ := S.radial_le t ξ S.symbol.radial
    have h₂ := (S.radial_le t ξ S.symbol.radial_two).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB)
    rw [mul_one] at h₂
    let a := ‖Fo v (t, ξ)‖
    let b := min 1 (carrierScale h δ t * scalarBracketFrequency ξ) * ‖Fo (scalarTimeDeriv v) (t, ξ)‖
    have ha : a ≤ basicNullDensity (carrierScale h δ) v (t, ξ) :=
      (le_mul_of_one_le_left (norm_nonneg _) hJ).trans (le_add_of_nonneg_right (by positivity))
    have hb : b ≤ basicNullDensity (carrierScale h δ) v (t, ξ) := le_add_of_nonneg_left (by positivity)
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ, Complex.norm_ofNat]
    calc _ ≤ 2 * δ * (B * min 1 (carrierScale h δ t * scalarBracketFrequency ξ)) *
            ‖Fo (scalarTimeDeriv v) (t, ξ)‖ + δ ^ 2 * B * ‖Fo v (t, ξ)‖ := by gcongr
      _ = 2 * δ * (B * b) + δ ^ 2 * (B * a) := by
        simp only [a, b]
        ring
      _ ≤ 2 * δ * (B * basicNullDensity (carrierScale h δ) v (t, ξ)) +
          δ ^ 2 * (B * basicNullDensity (carrierScale h δ) v (t, ξ)) := by gcongr
      _ = _ := by ring

end BasicNullPair

end NLW

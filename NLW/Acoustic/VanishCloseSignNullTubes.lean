module

public import NLW.Acoustic.VanishCloseSignGaps

/-! # Null ray tubes and satisfiability of the gap-window face data

Step 1 of the proof of Proposition 8.1 and Corollary 7.2.

* `nonempty_graphJoinRayTube_of_null`: a set of zero mass for both sign
  measures carries ray-tube data (empty base set; every identity is trivial).
  In particular tubes are needed only where the sign measures may charge the
  face, for instance not inside the instability bands.
* `GraphJoinPlateauLimitSymbols.nonempty_signGapFaceData_zero`: for the zero sign measures, the
  gap-window face data of `VanishCloseSignGaps` exist for any limiting symbols with class (i) box
  geometry of magnitude ratio at most `4`, with the windows `[2^(j+1), 2^(j+2)]`. Thus the weak-law,
  band, ratio and tube fields of `GraphJoinPlateauSignGapFaceData` are mutually consistent, and its
  geometric content is the box geometry of class (i) with bounded ratio, as in Proposition 7.1 with
  `C_p ≤ M`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology NNReal ENNReal

namespace NLW

local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A set of zero mass for both sign measures carries ray-tube data. -/
theorem nonempty_graphJoinRayTube_of_null {outer : ℝ} {p m : Measure (Carrier outer)}
    {D : Set (Carrier outer)} (hp : p D = 0) (hm : m D = 0) :
    Nonempty (GraphJoinRayTube outer p m D) := by
  have hp' : p.restrict D = 0 := Measure.restrict_eq_zero.mpr hp
  have hm' : m.restrict D = 0 := Measure.restrict_eq_zero.mpr hm
  exact ⟨{ n := 0
           eP := fun _ ↦ 0
           eM := fun _ ↦ 0
           measurable_eP := measurable_const
           measurable_eM := measurable_const
           K := ∅
           C := ∅
           A := fun _ ↦ AffineMap.const ℝ ℝ 0
           B := fun _ ↦ 0
           uP := fun _ ↦ 0
           uM := fun _ ↦ 0
           isCompact_K := isCompact_empty
           isCompact_C := isCompact_empty
           continuous_A := continuous_const
           continuousOn_B := continuousOn_const
           recover := fun _ _ hv ↦ by
             obtain ⟨_, _, h, -⟩ := hv
             exact absurd h (notMem_empty _)
           aemeasurable_uP := aemeasurable_const
           aemeasurable_uM := aemeasurable_const
           ae_mem_P := by
             rw [hp', Measure.map_zero, ae_zero]
             exact eventually_bot
           ae_mem_M := by
             rw [hm', Measure.map_zero, ae_zero]
             exact eventually_bot
           stationary := fun _ _ ↦ by
             simp only [hp', hm', Measure.map_zero, integral_zero_measure, add_zero]
           growth := fun _ _ _ _ _ hx ↦ absurd (hx (mem_univ 0)) (notMem_empty _) }⟩

private theorem vanishCloseSignNullTubes_window_ratio (j : ℕ) :
    (2 : ℝ) ^ (j + 1 + 1) + 1 / 2 ≤ 4 * ((2 : ℝ) ^ (j + 1) - 1 / 2) := by
  have h : (2 : ℝ) ≤ 2 ^ (j + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ one_le_two (by omega)
  rw [pow_succ]
  linarith only [h]

/-- Satisfiability of the gap-window face data: for the zero sign measures they
exist for any limiting symbols with class (i) box geometry of magnitude ratio at
most `4`. -/
theorem GraphJoinPlateauLimitSymbols.nonempty_signGapFaceData_zero {outer δ c : ℝ}
    (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hpaths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ 4 * lo → vanishCloseBoxGeometry L δ lo hi) :
    Nonempty (GraphJoinPlateauSignGapFaceData outer δ c 0 0) := by
  have hzero (s : Set (Carrier outer)) (g : (Carrier outer) → Fin 11 → ℝ)
      (ψ : (Carrier outer) → ℝ≥0) : logFaceRescaledMeasure (0 : Measure (Carrier outer)) s g ψ = 0 := by
    simp only [logFaceRescaledMeasure, Measure.restrict_zero, withDensity_zero_left, Measure.map_zero]
  exact ⟨{ symbols := L
           φ := fun _ ↦ 1
           measurable_band := measurable_const
           band_le_one := fun _ ↦ le_rfl
           band_law := fun _ _ ↦ by
             simp only [vanishCloseBandMeasure, hzero, integral_zero_measure, sub_zero,
               add_zero]
           M := 4
           one_le_threshold := by norm_num
           n := fun j ↦ 2 ^ (j + 1)
           w := fun _ ↦ 1 / 2
           width_pos := fun _ ↦ by norm_num
           width_lt_center := fun j ↦ by
             have h : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
             linarith only [h]
           monotone_center := fun i j hij ↦ pow_le_pow_right₀ one_le_two (by omega)
           unbounded_center := fun t ↦ by
             obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt t (one_lt_two : (1 : ℝ) < 2)
             exact ⟨j, hj.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ j))⟩
           window_ratio := vanishCloseSignNullTubes_window_ratio
           gap := fun _ ↦ by
             rw [add_zero, ae_zero]
             exact eventually_bot
           finite_law := fun _ _ _ _ _ _ ↦ by
             simp only [vanishCloseFiniteMeasure, hzero, integral_zero_measure, sub_zero,
               add_zero]
           paths := hpaths
           tubes := fun _ _ _ ↦ ⟨univ, univ_mem,
             nonempty_graphJoinRayTube_of_null (by simp) (by simp)⟩ }⟩

end NLW

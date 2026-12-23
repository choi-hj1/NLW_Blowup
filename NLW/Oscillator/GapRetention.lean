module

public import NLW.Oscillator.GapCenters
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quantitative bounds for retained gap centers -/

public section

namespace NLW

open Filter
open scoped Topology

variable {F : ℝ → ℝ} (hF : Continuous F) (hzero : F 0 = 1)
  (hderiv : ∀ x > 0, 1 / 2 ≤ deriv F x ∧ deriv F x ≤ 3 / 2)
  {η u₀ u₁ : ℝ} (hη : 0 < η) (h₀ : 0 < u₀) (h₀₁ : u₀ < u₁)

local notation "L" => Nat.floor (F (η * u₀))
local notation "H" => Nat.ceil (F (η * u₁))

/-- The unscaled positive frequency at a zero-based index of the retained label enumeration. -/
noncomputable def retainedGapCenter (j : ℕ) : ℝ :=
  gapCenter hF hzero hderiv ((retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁).2.1 j)

local notation "K" => retainedGapCenter hF hzero hderiv hη h₀ h₀₁

/-- Each retained center is positive and has the phase prescribed by its enumerated label. -/
theorem retained_gap_center_spec (j : ℕ) :
    0 < K j ∧ F (K j) = retainedGapLabel L H j :=
  gap_center_spec hF hzero hderiv _

/-- A positive gap center occurs in the enumeration exactly when its scaled frequency
belongs to one of the two retained bands. -/
theorem exists_retained_gap_center_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ j, K j = gapCenter hF hzero hderiv hn) ↔
      gapCenter hF hzero hderiv hn / η ≤ u₀ ∨ u₁ ≤ gapCenter hF hzero hderiv hn / η := by
  rw [← (retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁).2.2 n hn]
  have ⟨hpos, hphase⟩ := gap_center_spec hF hzero hderiv hn
  apply exists_congr
  intro j
  have ⟨hjpos, hjphase⟩ := retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ j
  constructor
  · intro heq
    rw [heq, hphase] at hjphase
    exact_mod_cast hjphase.symm
  · intro heq
    apply (gap_phase_strictMonoOn hF hderiv).injOn hjpos.le hpos.le
    rw [hjphase, hphase, heq]

include hF hzero hderiv hη h₀ in
private theorem two_le_low (hmesh : 8 ≤ η * u₀) : 2 ≤ L := by
  have h := (gap_phase_sub_bounds hF hderiv le_rfl (mul_pos hη h₀).le).1
  rw [hzero, sub_zero] at h
  exact Nat.le_floor (show (↑(2 : ℕ) : ℝ) ≤ F (η * u₀) by
    push_cast
    linarith only [h, hmesh])

/-- If the low band reaches unscaled frequency eight, the first retained label is two,
and its center is between two thirds and two. -/
theorem retained_gap_center_first_bounds (hmesh : 8 ≤ η * u₀) :
    2 / 3 ≤ K 0 ∧ K 0 ≤ 2 := by
  have hlabel : retainedGapLabel L H 0 = 2 := by
    unfold retainedGapLabel
    rw [ite_eq_left (two_le_low hF hzero hderiv hη h₀ hmesh)]
  obtain ⟨hpos, hphase⟩ := retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ 0
  obtain ⟨hl, hu⟩ := gap_phase_sub_bounds hF hderiv le_rfl hpos.le
  rw [hphase, hlabel, hzero, sub_zero] at hl hu
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

private theorem retained_gap_center_sub_bounds (j : ℕ) :
    (2 / 3) * ((retainedGapLabel L H (j + 1) : ℝ) - retainedGapLabel L H j) ≤
        K (j + 1) - K j ∧
      K (j + 1) - K j ≤
        2 * ((retainedGapLabel L H (j + 1) : ℝ) - retainedGapLabel L H j) := by
  have h := retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁
  exact gap_center_sub_bounds hF hzero hderiv (h.2.1 j) (h.2.1 (j + 1))
    (h.1.monotone (Nat.le_succ j))

/-- Consecutive retained centers are separated by at least two thirds. -/
theorem retained_gap_center_spacing (j : ℕ) : 2 / 3 ≤ K (j + 1) - K j := by
  have h := (retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁).1 (Nat.lt_succ_self j)
  have hstep : (retainedGapLabel L H j : ℝ) + 1 ≤ retainedGapLabel L H (j + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt h)
  linarith only [hstep, (retained_gap_center_sub_bounds hF hzero hderiv hη h₀ h₀₁ j).1]

private theorem retained_gap_label_succ_of_ne {low high j : ℕ} (hj : j + 2 ≠ low) :
    retainedGapLabel low high (j + 1) = retainedGapLabel low high j + 1 := by
  unfold retainedGapLabel
  split <;> split <;> omega

private theorem retained_gap_center_spacing_le_two {j : ℕ} (hj : j + 2 ≠ L) :
    K (j + 1) - K j ≤ 2 := by
  have h := (retained_gap_center_sub_bounds hF hzero hderiv hη h₀ h₀₁ j).2
  rw [retained_gap_label_succ_of_ne hj, Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

/-- Once the high band is reached, consecutive retained centers are at most two apart. -/
theorem retained_gap_center_tail_spacing {j : ℕ} (hj : L ≤ j + 1) :
    K (j + 1) - K j ≤ 2 :=
  retained_gap_center_spacing_le_two hF hzero hderiv hη h₀ h₀₁ (by omega)

private theorem retained_gap_center_jump_bounds {j : ℕ} (hj : j + 2 = L) :
    η * u₀ - 2 < K j ∧ K (j + 1) < η * u₁ + 2 := by
  have hl : retainedGapLabel L H j = L := by
    rw [retainedGapLabel, ite_eq_left hj.le, hj]
  have hh : retainedGapLabel L H (j + 1) = H := by
    have hindex : j + 1 + 2 = L + 1 := by omega
    rw [retainedGapLabel, hindex, ite_eq_right (Nat.not_succ_le_self L), Nat.sub_self, Nat.add_zero]
  obtain ⟨hpos, hFk⟩ := retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ j
  obtain ⟨hpos', hFk'⟩ := retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ (j + 1)
  rw [hl] at hFk
  rw [hh] at hFk'
  have hx₀ := mul_pos hη h₀
  have hx₁ := mul_pos hη (h₀.trans h₀₁)
  have hmono := gap_phase_strictMonoOn hF hderiv
  have hnonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
    have h := (gap_phase_sub_bounds hF hderiv le_rfl hx).1
    rw [hzero] at h
    linarith only [h, hx]
  have hleft : K j ≤ η * u₀ := (hmono.le_iff_le hpos.le hx₀.le).1
    (hFk.trans_le (Nat.floor_le (hnonneg hx₀.le)))
  have hright : η * u₁ ≤ K (j + 1) :=
    (hmono.le_iff_le hx₁.le hpos'.le).1 ((Nat.le_ceil _).trans_eq hFk'.symm)
  have h₀step := (gap_phase_sub_bounds hF hderiv hpos.le hleft).1
  have h₁step := (gap_phase_sub_bounds hF hderiv hx₁.le hright).1
  rw [hFk] at h₀step
  rw [hFk'] at h₁step
  have hceil := Nat.ceil_lt_add_one (hnonneg hx₁.le)
  exact ⟨by linarith only [h₀step, Nat.lt_floor_add_one (F (η * u₀))],
    by linarith only [h₁step, hceil]⟩

/-- Successive retained centers have ratio at most the larger of four and twice the
ratio of the high and low thresholds, uniformly in the scaling parameter. -/
theorem retained_gap_center_ratio_le (hmesh : 8 ≤ η * u₀) (j : ℕ) :
    K (j + 1) / K j ≤ max 4 (2 * (u₁ / u₀)) := by
  have hpos := (retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ j).1
  by_cases hj : j + 2 = L
  · apply le_trans _ (le_max_right _ _)
    rw [div_le_iff₀ hpos]
    obtain ⟨hl, hu⟩ := retained_gap_center_jump_bounds hF hzero hderiv hη h₀ h₀₁ hj
    have hx := mul_le_mul_of_nonneg_left h₀₁.le hη.le
    have hlow : (3 / 4) * (η * u₀) ≤ K j := by linarith only [hmesh, hl]
    have hupp : K (j + 1) ≤ (5 / 4) * (η * u₁) := by linarith only [hmesh, hu, hx]
    have hratio := div_pos (h₀.trans h₀₁) h₀
    have hmul : (u₁ / u₀) * (η * u₀) = η * u₁ := by
      rw [← mul_assoc, mul_comm (u₁ / u₀) η, mul_assoc, div_mul_cancel₀ _ h₀.ne']
    calc
      K (j + 1) ≤ (5 / 4) * (η * u₁) := hupp
      _ ≤ (3 / 2) * (η * u₁) := by linarith only [hx, hmesh]
      _ = (2 * (u₁ / u₀)) * ((3 / 4) * (η * u₀)) := by
        rw [← hmul]
        ring
      _ ≤ (2 * (u₁ / u₀)) * K j := mul_le_mul_of_nonneg_left hlow
        (mul_nonneg (by norm_num) hratio.le)
  · apply le_trans _ (le_max_left _ _)
    rw [div_le_iff₀ hpos]
    have hs := retained_gap_center_spacing_le_two hF hzero hderiv hη h₀ h₀₁ hj
    have h := (retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁).2.1 j
    have hl := (gap_center_bounds hF hzero hderiv h).1
    have hcast : (2 : ℝ) ≤ (retainedGapLabel L H j : ℝ) := by exact_mod_cast h
    change (2 / 3) * ((retainedGapLabel L H j : ℝ) - 1) ≤ K j at hl
    linarith only [hs, hl, hcast]

/-- The retained unscaled frequencies diverge to positive infinity. -/
theorem tendsto_retained_gap_center_atTop : Tendsto K atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * b / 2 + 1)
  filter_upwards [eventually_ge_atTop N] with j hj
  have h := retained_gap_label_spec hF hzero hderiv hη h₀.le h₀₁
  have hl := (gap_center_bounds hF hzero hderiv (h.2.1 j)).1
  change (2 / 3) * ((retainedGapLabel L H j : ℝ) - 1) ≤ K j at hl
  have hcast : (N : ℝ) ≤ retainedGapLabel L H j := by
    exact_mod_cast (hj.trans (h.1.id_le j))
  linarith only [hN, hcast, hl]

/-- Above the omitted band the successive frequency ratios converge to one. -/
theorem tendsto_retained_gap_center_ratio :
    Tendsto (fun j : ℕ => K (j + 1) / K j) atTop (𝓝 1) := by
  have hinv : Tendsto (fun j : ℕ => (K j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_retained_gap_center_atTop hF hzero hderiv hη h₀ h₀₁)
  have hu : Tendsto (fun j : ℕ => 1 + 2 / K j) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun j => ?_) ?_
  · have hpos := (retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ j).1
    have hs := retained_gap_center_spacing hF hzero hderiv hη h₀ h₀₁ j
    rw [le_div_iff₀ hpos, one_mul]
    linarith only [hs]
  · filter_upwards [eventually_ge_atTop L] with j hj
    have hpos := (retained_gap_center_spec hF hzero hderiv hη h₀ h₀₁ j).1
    have hs := retained_gap_center_tail_spacing hF hzero hderiv hη h₀ h₀₁
      (hj.trans (Nat.le_succ j))
    rw [div_le_iff₀ hpos, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith only [hs]

end NLW

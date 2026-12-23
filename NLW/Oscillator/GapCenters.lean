module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Gap centers and their scaled frequency labels -/

public section

namespace NLW

open Set

variable {F : ℝ → ℝ}

/-- The derivative bounds control phase increments on the closed positive half-line. -/
theorem gap_phase_sub_bounds (hF : Continuous F)
    (hderiv : ∀ x > 0, 1 / 2 ≤ deriv F x ∧ deriv F x ≤ 3 / 2)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / 2 ≤ F y - F x ∧ F y - F x ≤ (3 / 2) * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hd : DifferentiableOn ℝ F (Ioo x y) := by
    intro t ht
    have hp := (hderiv t (hx.trans_lt ht.1)).1
    exact (differentiableAt_of_deriv_ne_zero (by linarith only [hp])).differentiableWithinAt
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope F hlt hF.continuousOn hd
  have ⟨hl, hu⟩ := hderiv t (hx.trans_lt ht.1)
  rw [heq] at hl hu
  have hp := sub_pos.mpr hlt
  have hl' := (le_div_iff₀ hp).mp hl
  have hu' := (div_le_iff₀ hp).mp hu
  exact ⟨by linarith only [hl'], hu'⟩

/-- A phase satisfying the derivative bounds strictly increases on nonnegative frequencies. -/
theorem gap_phase_strictMonoOn (hF : Continuous F)
    (hderiv : ∀ x > 0, 1 / 2 ≤ deriv F x ∧ deriv F x ≤ 3 / 2) :
    StrictMonoOn F (Ici 0) := by
  intro x hx y _ hxy
  have h := (gap_phase_sub_bounds hF hderiv hx hxy.le).1
  linarith only [h, hxy]

variable (hF : Continuous F) (hzero : F 0 = 1)
  (hderiv : ∀ x > 0, 1 / 2 ≤ deriv F x ∧ deriv F x ≤ 3 / 2)

include hF hzero hderiv in
/-- Every integer label at least two determines a unique positive gap center. -/
theorem existsUnique_gap_center {n : ℕ} (hn : 2 ≤ n) :
    ∃! k : ℝ, 0 < k ∧ F k = n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 2 * ((n : ℝ) - 1) := by linarith only [hn']
  have hl := (gap_phase_sub_bounds hF hderiv le_rfl hb).1
  rw [hzero] at hl
  have hmem : (n : ℝ) ∈ Icc (F 0) (F (2 * ((n : ℝ) - 1))) := by
    rw [hzero]
    exact ⟨by linarith only [hn'], by linarith only [hl]⟩
  obtain ⟨k, hk, hFk⟩ := intermediate_value_Icc hb hF.continuousOn hmem
  have hkpos : 0 < k := by
    refine lt_of_le_of_ne hk.1 ?_
    intro heq
    rw [← heq, hzero] at hFk
    linarith only [hn', hFk]
  refine ⟨k, ⟨hkpos, hFk⟩, ?_⟩
  intro l hl
  exact (gap_phase_strictMonoOn hF hderiv).injOn hl.1.le hkpos.le (hl.2.trans hFk.symm)

/-- The positive real frequency with integer phase label n. -/
noncomputable def gapCenter {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  (existsUnique_gap_center hF hzero hderiv hn).exists.choose

/-- The center is positive and its phase equals its integer label. -/
theorem gap_center_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < gapCenter hF hzero hderiv hn ∧ F (gapCenter hF hzero hderiv hn) = n :=
  (existsUnique_gap_center hF hzero hderiv hn).exists.choose_spec

/-- Comparing a center with a nonnegative frequency is equivalent to comparing their phases. -/
theorem le_gap_center_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ gapCenter hF hzero hderiv hn ↔ F x ≤ n := by
  have ⟨hk, hFk⟩ := gap_center_spec hF hzero hderiv hn
  rw [← hFk]
  exact ((gap_phase_strictMonoOn hF hderiv).le_iff_le hx hk.le).symm

/-- Comparing a center with an upper threshold is equivalent to comparing their phases. -/
theorem gap_center_le_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    gapCenter hF hzero hderiv hn ≤ x ↔ (n : ℝ) ≤ F x := by
  have ⟨hk, hFk⟩ := gap_center_spec hF hzero hderiv hn
  rw [← hFk]
  exact ((gap_phase_strictMonoOn hF hderiv).le_iff_le hk.le hx).symm

/-- The size of a center is between two thirds and twice its label minus one. -/
theorem gap_center_bounds {n : ℕ} (hn : 2 ≤ n) :
    (2 / 3) * ((n : ℝ) - 1) ≤ gapCenter hF hzero hderiv hn ∧
      gapCenter hF hzero hderiv hn ≤ 2 * ((n : ℝ) - 1) := by
  have ⟨hk, hFk⟩ := gap_center_spec hF hzero hderiv hn
  have ⟨hl, hu⟩ := gap_phase_sub_bounds hF hderiv le_rfl hk.le
  rw [hFk, hzero, sub_zero] at hl hu
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- For any ordered pair of labels, the center spacing is bounded by multiples of their difference. -/
theorem gap_center_sub_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≤ n) :
    (2 / 3) * ((n : ℝ) - m) ≤
        gapCenter hF hzero hderiv hn - gapCenter hF hzero hderiv hm ∧
      gapCenter hF hzero hderiv hn - gapCenter hF hzero hderiv hm ≤ 2 * ((n : ℝ) - m) := by
  have ⟨hmpos, hFm⟩ := gap_center_spec hF hzero hderiv hm
  have hFn := (gap_center_spec hF hzero hderiv hn).2
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hk := (le_gap_center_iff hF hzero hderiv hn hmpos.le).2 (hFm.trans_le hmn')
  have ⟨hl, hu⟩ := gap_phase_sub_bounds hF hderiv hmpos.le hk
  rw [hFm, hFn] at hl hu
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- For the scaled frequency u = k / η, the first label reaching a positive threshold
t is the natural ceiling of F (η * t). -/
theorem le_scaled_gap_center_iff {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    {n : ℕ} (hn : 2 ≤ n) :
    t ≤ gapCenter hF hzero hderiv hn / η ↔ Nat.ceil (F (η * t)) ≤ n := by
  rw [le_div_iff₀ hη, mul_comm t η, le_gap_center_iff hF hzero hderiv hn
    (mul_pos hη ht).le, Nat.ceil_le]

/-- The last label at or below a nonnegative scaled frequency is given by the natural floor.
A floor below two means the lower band contains no positive center. -/
theorem scaled_gap_center_le_iff {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) :
    gapCenter hF hzero hderiv hn / η ≤ t ↔ n ≤ Nat.floor (F (η * t)) := by
  rw [div_le_iff₀ hη, mul_comm t η, gap_center_le_iff hF hzero hderiv hn
    (mul_nonneg hη.le ht), Nat.le_floor_iff' (by omega : n ≠ 0)]

private theorem gap_center_ceil_bounds {x : ℝ} (hx : 0 < x) :
    ∃ hn : 2 ≤ Nat.ceil (F x),
      x ≤ gapCenter hF hzero hderiv hn ∧ gapCenter hF hzero hderiv hn < x + 2 := by
  have hFx : 1 < F x := by
    rw [← hzero]
    exact gap_phase_strictMonoOn hF hderiv (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx.le hx
  have hn : 2 ≤ Nat.ceil (F x) := (Nat.add_one_le_ceil_iff (n := 1)).2 (by simpa using hFx)
  have hxk := (le_gap_center_iff hF hzero hderiv hn hx.le).2 (Nat.le_ceil _)
  have hl := (gap_phase_sub_bounds hF hderiv hx.le hxk).1
  rw [(gap_center_spec hF hzero hderiv hn).2] at hl
  have hu := Nat.ceil_lt_add_one (show 0 ≤ F x by linarith only [hFx])
  exact ⟨hn, hxk, by linarith only [hl, hu]⟩

/-- The integer phase label of the first center at or above the given dyadic target
in scaled frequency units. -/
@[expose] noncomputable def dyadicGapLabel (F : ℝ → ℝ) (η t : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (F (η * (t * 2 ^ j)))

/-- At each dyadic target the selected center lies less than 2 / η above the target.
All eligible labels reach the target exactly when they are at least the selected label. -/
theorem dyadic_gap_label_spec {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (j : ℕ) :
    ∃ hn : 2 ≤ dyadicGapLabel F η t j,
      t * 2 ^ j ≤ gapCenter hF hzero hderiv hn / η ∧
      gapCenter hF hzero hderiv hn / η < t * 2 ^ j + 2 / η ∧
      ∀ (n : ℕ) (hn' : 2 ≤ n),
        t * 2 ^ j ≤ gapCenter hF hzero hderiv hn' / η ↔ dyadicGapLabel F η t j ≤ n := by
  have htj : 0 < t * 2 ^ j := mul_pos ht (pow_pos (by norm_num) _)
  obtain ⟨hn, hl, hu⟩ := gap_center_ceil_bounds hF hzero hderiv (mul_pos hη htj)
  refine ⟨hn, ?_, ?_, fun n hn' => le_scaled_gap_center_iff hF hzero hderiv hη htj hn'⟩
  · rwa [le_div_iff₀ hη, mul_comm]
  · rw [div_lt_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne', mul_comm (t * 2 ^ j) η]
    exact hu

include hF hzero hderiv in
/-- Every positive dyadic target selects a label at least two. -/
theorem two_le_dyadic_gap_label {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (j : ℕ) :
    2 ≤ dyadicGapLabel F η t j := by
  obtain ⟨hn, _, _, _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht j
  exact hn

/-- The real scaled frequencies of the centers selected at dyadic targets. -/
noncomputable def dyadicScaledGapCenter {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (j : ℕ) : ℝ :=
  gapCenter hF hzero hderiv (two_le_dyadic_gap_label hF hzero hderiv hη ht j) / η

/-- The scaled center lies above its target, with an error smaller than 2 / η.
Multiplication by η recovers the real frequency with the specified integer phase label. -/
theorem dyadic_scaled_gap_center_spec {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (j : ℕ) :
    t * 2 ^ j ≤ dyadicScaledGapCenter hF hzero hderiv hη ht j ∧
      dyadicScaledGapCenter hF hzero hderiv hη ht j < t * 2 ^ j + 2 / η ∧
      F (η * dyadicScaledGapCenter hF hzero hderiv hη ht j) = dyadicGapLabel F η t j := by
  obtain ⟨_, hl, hu, _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht j
  refine ⟨hl, hu, ?_⟩
  unfold dyadicScaledGapCenter
  rw [mul_comm η, div_mul_cancel₀ _ hη.ne']
  exact (gap_center_spec hF hzero hderiv (two_le_dyadic_gap_label hF hzero hderiv hη ht j)).2

/-- When the first target is at least 4 / η, successive dyadic centers have ratios
between 4 / 3 and 5 / 2 in the scaled frequency u = k / η. -/
theorem dyadic_gap_center_ratio_bounds {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hmesh : 4 / η ≤ t) (j : ℕ)
    (hn : 2 ≤ dyadicGapLabel F η t j) (hn' : 2 ≤ dyadicGapLabel F η t (j + 1)) :
    (4 / 3) * (gapCenter hF hzero hderiv hn / η) ≤ gapCenter hF hzero hderiv hn' / η ∧
      gapCenter hF hzero hderiv hn' / η ≤ (5 / 2) * (gapCenter hF hzero hderiv hn / η) := by
  obtain ⟨_, hl, hu, _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht j
  obtain ⟨_, hl', hu', _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht (j + 1)
  have htarget : t ≤ t * 2 ^ j := le_mul_of_one_le_right ht.le
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ j)
  have hstep : t * (2 : ℝ) ^ (j + 1) = 2 * (t * 2 ^ j) := by rw [pow_succ]; ring
  rw [hstep] at hl' hu'
  have hmesh' : 2 / η + 2 / η ≤ t := by
    calc
      2 / η + 2 / η = 4 / η := by rw [← add_div]; norm_num
      _ ≤ t := hmesh
  exact ⟨by linarith only [hu, hl', htarget, hmesh'],
    by linarith only [hl, hu', htarget, hmesh']⟩

/-- The ratios of the real scaled frequencies are between 4 / 3 and 5 / 2
when the first target is at least 4 / η. -/
theorem dyadic_scaled_gap_center_ratio_bounds {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hmesh : 4 / η ≤ t) (j : ℕ) :
    (4 / 3) ≤ dyadicScaledGapCenter hF hzero hderiv hη ht (j + 1) /
        dyadicScaledGapCenter hF hzero hderiv hη ht j ∧
      dyadicScaledGapCenter hF hzero hderiv hη ht (j + 1) /
        dyadicScaledGapCenter hF hzero hderiv hη ht j ≤ (5 / 2) := by
  have hpos : 0 < dyadicScaledGapCenter hF hzero hderiv hη ht j :=
    (mul_pos ht (pow_pos (by norm_num : (0 : ℝ) < 2) j)).trans_le
      (dyadic_scaled_gap_center_spec hF hzero hderiv hη ht j).1
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact dyadic_gap_center_ratio_bounds hF hzero hderiv hη ht hmesh j
    (two_le_dyadic_gap_label hF hzero hderiv hη ht j)
    (two_le_dyadic_gap_label hF hzero hderiv hη ht (j + 1))

include hF hzero hderiv in
/-- The exact integer labels of the dyadic centers form a strictly increasing subsequence. -/
theorem dyadic_gap_label_strictMono {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hmesh : 4 / η ≤ t) : StrictMono (dyadicGapLabel F η t) := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨hn, _, _, _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht j
  obtain ⟨hn', _, _, _⟩ := dyadic_gap_label_spec hF hzero hderiv hη ht (j + 1)
  have hratio := (dyadic_gap_center_ratio_bounds hF hzero hderiv hη ht hmesh j hn hn').1
  have hp := div_pos (gap_center_spec hF hzero hderiv hn).1 hη
  have hlt : gapCenter hF hzero hderiv hn / η < gapCenter hF hzero hderiv hn' / η := by
    linarith only [hratio, hp]
  by_contra! hle
  have hs := (gap_center_sub_bounds hF hzero hderiv hn' hn hle).1
  have hcast : (dyadicGapLabel F η t (j + 1) : ℝ) ≤ dyadicGapLabel F η t j := by
    exact_mod_cast hle
  rw [div_lt_div_iff_of_pos_right hη] at hlt
  linarith only [hs, hcast, hlt]

/-- The spacing estimate in absolute value applies to labels in either order. -/
theorem abs_gap_center_sub_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (2 / 3) * |(n : ℝ) - m| ≤
        |gapCenter hF hzero hderiv hn - gapCenter hF hzero hderiv hm| ∧
      |gapCenter hF hzero hderiv hn - gapCenter hF hzero hderiv hm| ≤
        2 * |(n : ℝ) - m| := by
  suffices ordered : ∀ {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b), a ≤ b →
      (2 / 3) * |(b : ℝ) - a| ≤
          |gapCenter hF hzero hderiv hb - gapCenter hF hzero hderiv ha| ∧
        |gapCenter hF hzero hderiv hb - gapCenter hF hzero hderiv ha| ≤
          2 * |(b : ℝ) - a| by
    rcases le_total m n with hmn | hnm
    · exact ordered hm hn hmn
    · simpa only [abs_sub_comm (n : ℝ) m,
        abs_sub_comm (gapCenter hF hzero hderiv hn) (gapCenter hF hzero hderiv hm)] using
        ordered hn hm hnm
  intro a b ha hb hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlabel := sub_nonneg.mpr hab'
  have hs := gap_center_sub_bounds hF hzero hderiv ha hb hab
  have hk := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hlabel).trans hs.1
  rwa [abs_of_nonneg hlabel, abs_of_nonneg hk]

/-- Zero-based enumeration of labels from two through the low cutoff, followed by every
label starting at the high cutoff. If the low cutoff is one, the enumeration starts
at the high cutoff. -/
@[expose] def retainedGapLabel (low high j : ℕ) : ℕ :=
  if j + 2 ≤ low then j + 2 else high + (j + 2 - (low + 1))

/-- The retained labels enumerate precisely the centers with scaled frequency at or below
the low threshold or at or above the high threshold, in increasing order. -/
theorem retained_gap_label_spec {η u₀ u₁ : ℝ} (hη : 0 < η) (h₀ : 0 ≤ u₀) (h₀₁ : u₀ < u₁) :
    let low := Nat.floor (F (η * u₀))
    let high := Nat.ceil (F (η * u₁))
    StrictMono (retainedGapLabel low high) ∧
      (∀ j, 2 ≤ retainedGapLabel low high j) ∧
      ∀ (n : ℕ) (hn : 2 ≤ n),
        (∃ j, retainedGapLabel low high j = n) ↔
          gapCenter hF hzero hderiv hn / η ≤ u₀ ∨ u₁ ≤ gapCenter hF hzero hderiv hn / η := by
  intro low high
  have h₁ := h₀.trans_lt h₀₁
  have hphase := gap_phase_strictMonoOn hF hderiv
  have hlow' : 1 ≤ F (η * u₀) := by
    rw [← hzero]
    exact hphase.monotoneOn (show (0 : ℝ) ∈ Ici 0 from le_rfl) (mul_nonneg hη.le h₀)
      (mul_nonneg hη.le h₀)
  have hphase_lt : F (η * u₀) < F (η * u₁) :=
    hphase (mul_nonneg hη.le h₀) (mul_pos hη h₁).le (mul_lt_mul_of_pos_left h₀₁ hη)
  have hlow : 1 ≤ low := Nat.le_floor (by simpa using hlow')
  have hcut : low < high :=
    Nat.floor_lt_ceil_of_lt_of_pos hphase_lt (by linarith only [hlow', hphase_lt])
  refine ⟨?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro j
    unfold retainedGapLabel
    split <;> split <;> omega
  · intro j
    unfold retainedGapLabel
    split <;> omega
  · intro n hn
    rw [scaled_gap_center_le_iff hF hzero hderiv hη h₀ hn,
      le_scaled_gap_center_iff hF hzero hderiv hη h₁ hn]
    change (∃ j, retainedGapLabel low high j = n) ↔ n ≤ low ∨ high ≤ n
    constructor
    · rintro ⟨j, rfl⟩
      unfold retainedGapLabel
      split
      · exact Or.inl (by assumption)
      · exact Or.inr (Nat.le_add_right _ _)
    · rintro (hnlow | hhighn)
      · refine ⟨n - 2, ?_⟩
        have h : n - 2 + 2 = n := Nat.sub_add_cancel hn
        simp only [retainedGapLabel, h, ite_eq_left hnlow]
      · refine ⟨(low - 1) + (n - high), ?_⟩
        unfold retainedGapLabel
        rw [ite_eq_right (by omega)]
        omega

end NLW

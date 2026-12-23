module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.NormNum

/-! # Smooth radial cutoffs for angular packets -/

public section

open scoped ContDiff Topology

namespace NLW

/-- A real smooth bump evaluated at the distance from the origin in `Space`. -/
@[expose] noncomputable def radialCutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (x : Space) : ℝ :=
  let bump : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  bump ‖x‖

/-- The cutoff takes the same value at points of equal norm. -/
theorem radialCutoff_eq_of_norm_eq {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {x y : Space} (h : ‖x‖ = ‖y‖) : radialCutoff hr hrR x = radialCutoff hr hrR y := by
  unfold radialCutoff
  rw [h]

/-- The radial cutoff takes values in the closed unit interval. -/
theorem radialCutoff_mem_Icc {r R : ℝ} (hr : 0 < r) (hrR : r < R) (x : Space) :
    radialCutoff hr hrR x ∈ Set.Icc (0 : ℝ) 1 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  exact ⟨bump.nonneg, bump.le_one⟩

/-- The radial cutoff is one on the closed inner ball. -/
theorem radialCutoff_eq_one {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {x : Space} (hx : ‖x‖ ≤ r) : radialCutoff hr hrR x = 1 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  exact bump.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x)] using hx)

/-- The radial cutoff vanishes at and beyond the outer radius. -/
theorem radialCutoff_eq_zero {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {x : Space} (hx : R ≤ ‖x‖) : radialCutoff hr hrR x = 0 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  exact bump.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hx)

/-- The radial cutoff is smooth, including at the origin where it is locally constant. -/
theorem contDiff_radialCutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ ∞ (radialCutoff hr hrR) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hball : Metric.ball (0 : Space) r ∈ 𝓝 (0 : Space) := Metric.ball_mem_nhds 0 hr
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    refine Filter.mem_of_superset hball fun y hy => radialCutoff_eq_one hr hrR ?_
    have hy' : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact hy'.le
  · let bump : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
    exact bump.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- The packet envelope, the cutoff around its transition annulus, and the core bump.
The annular cutoff is an outer radial cutoff times the complement of an inner one. -/
theorem exists_packet_cutoffs {l m n p : ℝ} (hl : 0 < l) (hlm : l < m)
    (hmn : m < n) (hnp : n < p) :
    ∃ envelope χ η : Space → ℝ,
      (ContDiff ℝ ∞ envelope ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η) ∧
      (∀ x, envelope x ∈ Set.Icc (0 : ℝ) 1 ∧ χ x ∈ Set.Icc (0 : ℝ) 1 ∧
        η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, ‖x‖ = ‖y‖ → envelope x = envelope y ∧ χ x = χ y ∧ η x = η y) ∧
      (∀ x, ‖x‖ ≤ m → envelope x = 1) ∧ (∀ x, n ≤ ‖x‖ → envelope x = 0) ∧
      (∀ x, m ≤ ‖x‖ → ‖x‖ ≤ n → χ x = 1) ∧
      (∀ x, ‖x‖ ≤ l ∨ p ≤ ‖x‖ → χ x = 0) ∧
      (∀ x, ‖x‖ ≤ 1 / 60 → η x = 1) ∧ (∀ x, 1 / 30 ≤ ‖x‖ → η x = 0) := by
  have hm := hl.trans hlm
  have hn := hm.trans hmn
  have hcore : (0 : ℝ) < 1 / 60 := by norm_num
  have hcore' : (1 : ℝ) / 60 < 1 / 30 := by norm_num
  refine ⟨radialCutoff hm hmn,
    fun x => radialCutoff hn hnp x * (1 - radialCutoff hl hlm x),
    radialCutoff hcore hcore', ⟨contDiff_radialCutoff hm hmn, ?_,
      contDiff_radialCutoff hcore hcore'⟩, ?_, ?_,
    fun _ => radialCutoff_eq_one hm hmn, fun _ => radialCutoff_eq_zero hm hmn,
    ?_, ?_, fun _ => radialCutoff_eq_one hcore hcore', fun _ => radialCutoff_eq_zero hcore hcore'⟩
  · exact (contDiff_radialCutoff hn hnp).mul (contDiff_const.sub (contDiff_radialCutoff hl hlm))
  · intro x
    obtain ⟨houter_nonneg, houter_le⟩ := radialCutoff_mem_Icc hn hnp x
    obtain ⟨hinner_nonneg, hinner_le⟩ := radialCutoff_mem_Icc hl hlm x
    have hcomplement := sub_nonneg.mpr hinner_le
    refine ⟨radialCutoff_mem_Icc hm hmn x, ⟨mul_nonneg houter_nonneg hcomplement, ?_⟩,
      radialCutoff_mem_Icc hcore hcore' x⟩
    calc
      radialCutoff hn hnp x * (1 - radialCutoff hl hlm x) ≤
          1 * (1 - radialCutoff hl hlm x) := mul_le_mul_of_nonneg_right houter_le hcomplement
      _ = 1 - radialCutoff hl hlm x := one_mul _
      _ ≤ 1 := sub_le_self _ hinner_nonneg
  · intro x y hxy
    refine ⟨radialCutoff_eq_of_norm_eq hm hmn hxy, ?_, radialCutoff_eq_of_norm_eq hcore hcore' hxy⟩
    change radialCutoff hn hnp x * (1 - radialCutoff hl hlm x) =
      radialCutoff hn hnp y * (1 - radialCutoff hl hlm y)
    rw [radialCutoff_eq_of_norm_eq hn hnp hxy, radialCutoff_eq_of_norm_eq hl hlm hxy]
  · intro x hx₁ hx₂
    change radialCutoff hn hnp x * (1 - radialCutoff hl hlm x) = 1
    rw [radialCutoff_eq_one hn hnp hx₂, radialCutoff_eq_zero hl hlm hx₁, sub_zero, mul_one]
  · intro x hx
    change radialCutoff hn hnp x * (1 - radialCutoff hl hlm x) = 0
    rcases hx with hx | hx
    · rw [radialCutoff_eq_one hl hlm hx, sub_self, mul_zero]
    · rw [radialCutoff_eq_zero hn hnp hx, zero_mul]

end NLW

end
